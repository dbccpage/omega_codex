import Gln.Functoriality.SmallRank.AutomorphicForms.AdelicDefinitionsGL2.FundamentalDomain
import Gln.Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.AdelicData
open NumberField MeasureTheory Filter Topology Set
open scoped Classical ENNReal Pointwise
noncomputable section
namespace ArtinSoluble.X.A12.GlEx
section gen
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H]
@[to_additive exists_add_fd]
theorem exists_fd (Γ : Subgroup H) [DiscreteTopology Γ] :
    ∃ D : Set H, ∀ μ : Measure H, IsFundamentalDomain Γ D μ := by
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
  refine ⟨E, fun μ => IsFundamentalDomain.mk' Em.nullMeasurableSet fun u => ?_⟩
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

@[to_additive exists_add_covol]
theorem exists_covol [LocallyCompactSpace H] (Γ : Subgroup H) (hd : DiscreteTopology Γ)
    (hc : ∃ C : Set H, IsCompact C ∧ ∀ x, ∃ γ ∈ Γ, γ * x ∈ C) :
    ∃ μ : Measure H, μ.IsHaarMeasure ∧ ∃ D, IsFundamentalDomain Γ D μ ∧ μ D = 1 := by
  obtain ⟨C, c1, c2⟩ := hc
  obtain ⟨D, hD⟩ := exists_fd Γ
  have : SecondCountableTopology Γ := IsEmbedding.subtypeVal.secondCountableTopology
  have : Countable Γ := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  obtain ⟨μ, _⟩ : ∃ μ : Measure H, μ.IsHaarMeasure := ⟨Measure.haar, inferInstance⟩
  have h0 : μ D ≠ 0 := (hD μ).measure_ne_zero (NeZero.ne μ)
  have h1 : μ D ≠ ⊤ := by
    refine ne_top_of_le_ne_top (c1.measure_lt_top (μ := μ)).ne ?_
    rw [(hD μ).measure_eq_tsum C]
    refine le_trans (measure_mono fun x hx => ?_) (measure_iUnion_le _)
    obtain ⟨γ, g1, g2⟩ := c2 x
    exact mem_iUnion.2 ⟨⟨γ, g1⟩⁻¹, ⟨_, g2, inv_mul_cancel_left γ x⟩, hx⟩
  exact ⟨(μ D)⁻¹ • μ, .smul _ (ENNReal.inv_ne_zero.2 h1) (ENNReal.inv_ne_top.2 h0), D, hD _, ENNReal.inv_mul_cancel h0 h1⟩
end gen

open GT.San
variable {k : Type} [Field k] [NumberField k]
local notation "𝔸" => AdeleRing (𝓞 k) k

theorem Xi_rat (q : k) : Xi (algebraMap k 𝔸 q) = LocalHarmonicAnalysis.FlathNumberField.φK k q := Prod.ext (Xi_alg q) rfl
theorem Xi_plus (a b : 𝔸) : Xi (a + b) = Xi a + Xi b := Prod.ext (Xi_add a b) rfl

variable (k) in
theorem disc : DiscreteTopology (Set.range (algebraMap k 𝔸)) := SymplecticTransfer.disc_of_inter fun C hC =>
  ((AutomorphicRepresentationsGL.K_discrete (hC.image Xi.continuous)).image (algebraMap k 𝔸)).subset (by
    rintro _ ⟨h, q, rfl⟩
    exact ⟨q, ⟨_, h, Xi_rat q⟩, rfl⟩)

variable (k) in
theorem cocpt : ∃ C : Set 𝔸, IsCompact C ∧ ∀ x, ∃ q, algebraMap k 𝔸 q + x ∈ C := by
  obtain ⟨C, c1, c2⟩ := LocalHarmonicAnalysis.FlathNumberField.cocompact_field_in_adeles (K := k)
  refine ⟨Xi ⁻¹' C, Xi.isCompact_preimage.2 c1, fun x => (c2 (Xi x)).imp fun q h => ?_⟩
  rwa [mem_preimage, Xi_plus, Xi_rat, add_comm]

open LocalHarmonicAnalysis.StrongMultiplicityOne₂
def trInf (x : InfiniteAdeleRing k) : ℝ := trI (F := k) (InfiniteAdeleRing.ringEquiv_mixedSpace k x)
theorem trInf_cont : Continuous (trInf (k := k)) :=
  Continuous.comp (g := trI (F := k)) (by unfold trI; fun_prop) continuous_ringEquiv_mixedSpace₂
theorem trInf_rat (q : k) : trInf (algebraMap k (InfiniteAdeleRing k) q) = (Algebra.trace ℚ k q : ℚ) := by
  rw [trInf, ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]; exact archimedeanTrace_rational q
theorem finiteAdditiveCharacter_algebraMap (q : k) : finiteAdeleAddChar (algebraMap k (AutomorphicRepresentationsGL.FiniteAdeles₄ k) q) = Circle.exp (2 * Real.pi * (-Algebra.trace ℚ k q : ℚ)) := by
  rw [finiteAdeleCharacter_eq_of_norm_sub_le (q := q) fun v => by simp [AutomorphicRepresentationsGL.ev_alg], ← map_neg]; rfl

variable (k) in
def std : AddChar 𝔸 Circle where
  toFun x := Circle.exp (2 * Real.pi * trInf x.1) * finiteAdeleAddChar x.2
  map_zero_eq_one' := by
    show Circle.exp (2 * Real.pi * trInf (0 : InfiniteAdeleRing k)) * finiteAdeleAddChar (0 : AutomorphicRepresentationsGL.FiniteAdeles₄ k) = 1
    rw [trInf, map_zero]; simp [trI]
  map_add_eq_mul' a b := by
    show Circle.exp (2 * Real.pi * trInf (a.1 + b.1)) * finiteAdeleAddChar (a.2 + b.2) = _
    rw [trInf, map_add, archimedeanTrace_add, mul_add, Circle.exp_add, AddChar.map_add_eq_mul, mul_mul_mul_comm]; rfl
theorem std_apply (x : 𝔸) : std k x = Circle.exp (2 * Real.pi * trInf x.1) * finiteAdeleAddChar x.2 := rfl
theorem std_cont : Continuous (std k) :=
  (Circle.exp.continuous.comp (continuous_const.mul (trInf_cont.comp continuous_fst))).mul (continuous_finiteAdeleCharacter.comp continuous_snd)
theorem std_rat (q : k) : std k (algebraMap k _ q) = 1 := by
  show Circle.exp (2 * Real.pi * trInf (algebraMap k _ q)) * finiteAdeleAddChar (algebraMap k (AutomorphicRepresentationsGL.FiniteAdeles₄ k) q) = 1
  rw [trInf_rat, finiteAdditiveCharacter_algebraMap, ← Circle.exp_add]; simp
theorem std_fin (x : 𝔸) (h : x.1 = 0) : std k x = finiteAdeleAddChar x.2 := by
  rw [std_apply, h, trInf, map_zero]; simp [trI]
end ArtinSoluble.X.A12.GlEx
