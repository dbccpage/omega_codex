import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DecayStatements
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.AdelicVectors
import Gln.Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.AdelicData
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.CompactQuotient
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.L2
open AutomorphicRepresentationsGL
section gen
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H]
theorem exists_fd (Γ : Subgroup H) [Countable Γ] [DiscreteTopology Γ] :
    ∃ D : Set H, MeasurableSet D ∧ ∀ μ : Measure H, IsFundamentalDomain Γ D μ := by
  obtain ⟨O, hO, e⟩ := isOpen_induced_iff.1 (isOpen_discrete ({1} : Set Γ))
  have o1 : (1 : H) ∈ O := show (1 : Γ) ∈ Subtype.val ⁻¹' O from e ▸ rfl
  obtain ⟨V1, v1, v2⟩ := exists_nhds_split_inv (hO.mem_nhds o1)
  obtain ⟨W, hW, Wo, W1⟩ := mem_nhds_iff.1 v1
  obtain ⟨s, s1, s2, s3⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := (univ : Set H)) (f := fun x => (· * x⁻¹) ⁻¹' W)
    fun x _ => mem_nhdsWithin_of_mem_nhds ((Wo.preimage (continuous_mul_const _)).mem_nhds (by simpa using W1))
  have sn : s.Nonempty := by
    obtain ⟨x, hx, -⟩ := mem_iUnion₂.1 (s3 (mem_univ (1 : H)))
    exact ⟨x, hx⟩
  obtain ⟨x, rfl⟩ := s2.exists_eq_range sn
  let V : ℕ → Set H := fun k => (· * (x k)⁻¹) ⁻¹' W
  let T : ℕ → Set H := fun k => ⋃ γ : Γ, (γ.1 * ·) ⁻¹' V k
  have Vo : ∀ k, IsOpen (V k) := fun k => Wo.preimage (continuous_mul_const _)
  have To : ∀ k, IsOpen (T k) := fun k => isOpen_iUnion fun γ => (Vo k).preimage (continuous_const_mul _)
  have Ti : ∀ k (γ : Γ) u, γ.1 * u ∈ T k ↔ u ∈ T k := fun k γ u => by
    simp only [T, mem_iUnion, mem_preimage]
    exact ⟨fun ⟨a, ha⟩ => ⟨a * γ, by simpa [mul_assoc] using ha⟩,
      fun ⟨a, ha⟩ => ⟨a * γ⁻¹, by simpa [mul_assoc] using ha⟩⟩
  let E : Set H := ⋃ k, V k \ ⋃ j, ⋃ _ : j < k, T j
  have Em : MeasurableSet E := MeasurableSet.iUnion fun k => (Vo k).measurableSet.diff
    (isOpen_iUnion fun j => isOpen_iUnion fun _ => To j).measurableSet
  refine ⟨E, Em, fun μ => IsFundamentalDomain.mk' Em.nullMeasurableSet fun u => ?_⟩
  have ex : ∃ k, u ∈ T k := by
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := mem_iUnion₂.1 (s3 (mem_univ u))
    exact ⟨k, mem_iUnion.2 ⟨1, by simpa [V] using hk⟩⟩
  have key : ∀ γ : Γ, γ • u ∈ E → γ.1 * u ∈ V (Nat.find ex) := fun γ hγ => by
    obtain ⟨k, h1, h2⟩ := mem_iUnion.1 hγ
    have : Nat.find ex = k := (Nat.find_eq_iff ex).2 ⟨mem_iUnion.2 ⟨γ, h1⟩, fun j hj hh =>
      h2 (mem_iUnion₂.2 ⟨j, hj, (Ti j γ u).2 hh⟩)⟩
    rw [this]; exact h1
  obtain ⟨γ, hγ⟩ := mem_iUnion.1 (Nat.find_spec ex)
  refine ⟨γ, mem_iUnion.2 ⟨_, hγ, fun hh => ?_⟩, fun γ' h' => ?_⟩
  · obtain ⟨j, hj, hh⟩ := mem_iUnion₂.1 hh
    exact Nat.find_min ex hj ((Ti j γ u).1 hh)
  · have := v2 _ (hW (key γ' h')) _ (hW hγ)
    have : γ' / γ ∈ Subtype.val ⁻¹' O := by simpa [div_eq_mul_inv, mul_assoc] using this
    rw [e] at this
    exact div_eq_one.1 this
end gen
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
instance ΓR_count (k : ℕ) : Countable (ΓR K n k) := by
  have : ((ΓR K n k : Subgroup _) : Set (G K n)).Countable := by
    rw [ΓR, Subgroup.coe_map]; exact (Set.to_countable _).image _
  exact this.to_subtype
instance ΓR_disc (k : ℕ) : DiscreteTopology (ΓR K n k) := SymplecticTransfer.disc_of_inter fun C hC =>
  ((rat_finite hC).image (rationalToAdelicGL₄ K _)).subset (by rintro x ⟨hx, γ, -, rfl⟩; exact ⟨γ, hx, rfl⟩)
theorem exists_FD (k : ℕ) (μ : Measure (G K n)) : ∃ D, IsRationalFundamentalDomain k μ D :=
  let ⟨D, _, h⟩ := exists_fd (ΓR K n k); ⟨D, h μ⟩
theorem g1_right (μ : Measure (G1 K (Fin n))) [μ.IsHaarMeasure] : μ.IsMulRightInvariant := by
  obtain ⟨D, -, hD⟩ := exists_fd (Γ1 K (Fin n))
  exact WhittakerFunctionals.right_of_lattice μ (hD μ) (LocalHarmonicAnalysis.reductionTheoryStatement_numberField K n μ D inferInstance (hD μ)).1
def eU [NeZero n] : Multiplicative ℝ × LocalHarmonicAnalysis.StrongMultiplicityOne₂.GG K n ≃ₜ* G K n × Unit where
  toFun z := (LocalHarmonicAnalysis.StrongMultiplicityOne₂.eK K n z, ())
  invFun g := (LocalHarmonicAnalysis.StrongMultiplicityOne₂.eK K n).symm g.1
  left_inv z := by simp
  right_inv g := by simp
  map_mul' a b := by simp
  continuous_toFun := (LocalHarmonicAnalysis.StrongMultiplicityOne₂.eK K n).continuous.prodMk continuous_const
  continuous_invFun := (LocalHarmonicAnalysis.StrongMultiplicityOne₂.eK K n).symm.continuous.comp continuous_fst
theorem haar_right (μ : Measure (G K n)) [μ.IsHaarMeasure] : μ.IsMulRightInvariant := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton (G K 0) := by
      refine ⟨fun a b => Prod.ext (Prod.ext (funext fun w => ?_) (funext fun w => ?_)) ?_⟩ <;>
        exact Units.ext (Subsingleton.elim _ _)
    exact ⟨fun g => by rw [show (fun x : G K 0 => x * g) = id from funext fun _ => Subsingleton.elim _ _, Measure.map_id]⟩
  · haveI : NeZero n := ⟨hn.ne'⟩
    let μ1 : Measure (LocalHarmonicAnalysis.StrongMultiplicityOne₂.GG K n) := Measure.haar
    haveI := g1_right μ1
    have : SecondCountableTopology Unit := DiscreteTopology.secondCountableTopology_of_countable
    exact LocalHarmonicAnalysis.StrongMultiplicityOne₂.rightG μ1 μ eU
end RankinSelbergTheory.L2
