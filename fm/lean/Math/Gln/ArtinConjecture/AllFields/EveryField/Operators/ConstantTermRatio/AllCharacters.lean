import Gln.ArtinConjecture.AllFields.EveryField.Operators.ConstantTermRatio.CentralAction
import Gln.ArtinConjecture.AllFieldsProofs.Operators.KappaUniqueness.CongruenceSubgroups
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.ConstantTermRatio.W
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec ArtinAllFields.Cx.Lc
open ArtinSoluble.C.Rec (Pole)
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool) {N a b : ℕ}
  [NeZero N] [NeZero a] [NeZero b] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Site K E) {Λ : Type} [CommRing Λ] [IsLocalRing Λ]
  [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]

theorem exists_level_ker_subset_of_mem_nhds {V} (h : V ∈ 𝓝 (1 : (Z2 p)ˣ × (Z2 p)ˣ)) : ∃ (Q : Type) (_ : CommGroup Q) (_ : Fintype Q) (L : DiscreteQuotientSection (Z2 p)ˣ Q), ∀ z, L.sq.π z = 1 → z ∈ V := by
  obtain ⟨A, x, B, y, le⟩ := mem_nhds_prod_iff.1 h
  obtain ⟨U, k⟩ : ∃ U : OpenSubgroup (Z2 p)ˣ, (U : Set _) ⊆ A ∩ B := (KappaUniqueness.exists_congruenceSubgroup_subset (inter_mem x y)).elim fun n k => ⟨_, k n le_rfl⟩
  exact ⟨_ ⧸ U.toSubgroup, inferInstance, .ofFinite _, ⟨QuotientGroup.mk' _, Quotient.out, Quotient.out_eq, LocalMeasure.smooth_mk U⟩, fun z e =>
    le ⟨(k ((QuotientGroup.eq_one_iff z.1).1 (congrArg Prod.fst e))).1, (k ((QuotientGroup.eq_one_iff z.2).1 (congrArg Prod.snd e))).2⟩⟩

variable (ratio : ∀ (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ] [Algebra (Witt p) Λ]
  (ι : Λ →+* ℂ_[p]), IsEmb ι → (∀ z : Witt p, ι (algebraMap _ Λ z) = z) → ∀ ϰ ϰ' : (Z2 p)ˣ →* Λˣ, IsLocallyConstant ϰ → IsLocallyConstant ϰ' → ∃ c, IsUnit c ∧ IsRatio F s a b S ϰ ϰ' c)
include ratio

theorem graph (t : Finset (Dat F s a b)) (c : Dat F s a b → E.𝔸 (Witt p)) (h : ∀ z : (Z2 p)ˣ × (Z2 p)ˣ, ∑ d ∈ t, c d * (z • d).M S = 0) : ∑ d ∈ t, c d * d.R S = 0 := by
  obtain ⟨Q, _, _, L, le⟩ := exists_level_ker_subset_of_mem_nhds (t.eventually_all.2 fun d _ => d.fixed)
  have fx (d) (m : d ∈ t) : L.sq.Fix d := fun z e => le z e d m
  obtain ⟨Λ, _, _, _, _, _, _, _, ι, em, hw, root⟩ := exists_ring p (Monoid.exponent (Q × Q))
  have := em.inj.isDomain
  have : HasEnoughRootsOfUnity Λ (Monoid.exponent (Q × Q)) := ⟨root, inferInstance⟩
  have : Agree p Λ := ⟨fun x y e => em.inj ((em.z2 x).trans (e.trans (hw y).symm))⟩
  have inj : Injective (E.spec (algebraMap (Witt p) Λ)) := by
    rw [RingHom.injective_iff_ker_eq_bot, Edge.ker_spec, (RingHom.injective_iff_ker_eq_bot _).1 fun x y e => Subtype.ext (by rw [← hw, e, hw]), Ideal.map_bot]
  obtain ⟨n, n0, e⟩ := torsion_of_chars (Λ := Λ) (fun q => E.spec (algebraMap (Witt p) Λ) (∑ d ∈ t, c d * (L.sq.σ q • d).R S)) fun χ => by
    obtain ⟨k, -, r⟩ := ratio Λ ι em hw ((χ.comp (.inl ..)).comp L.π) ((χ.comp (.inr ..)).comp L.π) (L.sm.comp (χ.comp (.inl ..))) (L.sm.comp (χ.comp (.inr ..)))
    have sw (X : Dat F s a b → E.𝔸 (Witt p)) : ∑ q, (χ q).1 • E.spec (algebraMap (Witt p) Λ) (∑ d ∈ t, c d * X (L.sq.σ q • d)) =
        ∑ d ∈ t, E.spec (algebraMap (Witt p) Λ) (c d) * ∑ q, (χ q).1 • E.spec (algebraMap (Witt p) Λ) (X (L.sq.σ q • d)) := by
      simp only [map_sum, map_mul, Finset.smul_sum, Finset.mul_sum, mul_smul_comm]; exact Finset.sum_comm
    rw [sw (Dat.R S), Finset.sum_congr rfl fun d m => by rw [Dat.sum_R S d L χ (fx d m) r, mul_left_comm], ← Finset.mul_sum, ← sw (Dat.M S)]
    simp only [h, map_zero, smul_zero, Finset.sum_const_zero, mul_zero]
  rw [← map_nsmul, map_eq_zero_iff _ inj, Finset.sum_congr rfl fun d m => by rw [fx d m _ (L.sq.sec 1)], ← Nat.cast_smul_eq_nsmul (Witt p)] at e
  exact (Module.Flat.isSMulRegular_of_nonZeroDivisors (M := E.𝔸 (Witt p)) (mem_nonZeroDivisors_of_ne_zero ((Nat.cast_ne_zero (R := Witt p)).2 n0))).right_eq_zero_of_smul e

theorem main (row : ∀ β : Pole p (F.Idx a) × Pole p (F.Idx b), ∃ D, IsRow F s β D) :
    ∃ κ : Set ((Z2 p)ˣ × (Z2 p)ˣ) → E.𝔸 (Witt p), IsUnitDist κ ∧ ∀ d : Dat F s a b, HasAdicSumModPowers (fun α => d.D α • mv F s S 0 d.f α) (Cx.integ κ fun z => (z • d).M S) := by
  refine (exists_dist (Weak.p_mem (Witt p) E) ((algebraMap (Witt p) _).comp (algebraMap (Z2 p) (Witt p))) (Dat.M S) (Dat.R S) Dat.fixed (graph F s S ratio) fun V h => ?_).imp
    fun κ h => ⟨h.1, fun d => by rw [h.2]; exact d.weightedSum_centralAction S⟩
  obtain ⟨Q, _, _, L, le⟩ := exists_level_ker_subset_of_mem_nhds h
  refine ⟨_, _, inferInstance, L.sq, le, fun θ => ?_⟩
  obtain ⟨χ, k⟩ : ∃ χ : Q × Q →* (Witt p)ˣ, ∀ q, algebraMap _ (Witt p) (θ q).1 = χ q := ⟨(Units.map (algebraMap (Z2 p) (Witt p)).toMonoidHom).comp θ, fun _ => rfl⟩
  obtain ⟨c, v, r⟩ := ratio (Witt p) (Witt p).subtype ⟨WittRing.isPoint, Subtype.val_injective, fun _ => rfl⟩ (fun _ => rfl)
    ((χ.comp (.inl ..)).comp L.π) ((χ.comp (.inr ..)).comp L.π) (L.sm.comp (χ.comp (.inl ..))) (L.sm.comp (χ.comp (.inr ..)))
  obtain ⟨d, fx, u⟩ := Dat.exists_unit S L χ row
  have e := d.sum_R S L χ fx r
  have i (x) : E.spec (algebraMap (Witt p) (Witt p)) x = x := E.spec_id x
  simp only [i, Algebra.smul_def] at e u
  simp only [RingHom.comp_apply, k]
  exact ⟨d, fx, u, e ▸ v.mul u⟩

end ArtinAllFields.EF.Op.ConstantTermRatio.W
