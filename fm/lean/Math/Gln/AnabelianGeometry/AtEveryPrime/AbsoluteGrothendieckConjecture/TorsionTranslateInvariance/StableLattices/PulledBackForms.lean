import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.StableLattices.PulledBackForms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.StableLattices.AlgebraicForms

namespace AbsoluteGrothendieck.W72.Sex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} {π : M'.B →ₗ[ℤ_[p]] M.B}

theorem isHom_apply_pow_atEveryPrime {V : Subgroup X.F} {h : ℕ} {ab : X.F → Fin h → ℤ_[p]} (hab : ∀ i, IsHom p V fun y => ab y i)
    {v : X.F} (hv : v ∈ V) (n : ℕ) : ab (v ^ n) = n • ab v := by
  induction n with
  | zero => simp [abelianization_coords_map_one hab]
  | succ n ih => rw [pow_succ, isHom_apply_mul hab (V.pow_mem hv n) hv, ih, succ_nsmul]

theorem linearIndependent_formPullback₄_atEveryPrime {k : ℕ} (hVk : M.IsModPowerKernel k M'.V) (hπ : ∀ v ∈ M'.V, M.ab v = π (M'.ab v)) (z : PtAtEveryPrime M) :
    LinearIndependent ℂ_[p] fun j => formPullback π (z.c j) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hc : ∑ j, g j • z.c j = 0 := by
    apply form_ext₂
    intro b
    rw [form_zero_left₂]
    obtain ⟨v, hv, rfl⟩ := (isHom_and_surjective_abelianisation_atEveryPrime M).2 b
    have hw : v ^ (p ^ k) ∈ M'.V := by
      rw [hVk]
      refine ⟨M.V.pow_mem hv _, fun i => ?_⟩
      rw [isHom_apply_pow_atEveryPrime (isHom_and_surjective_abelianisation_atEveryPrime M).1 hv, Pi.smul_apply, nsmul_eq_mul]
      push_cast
      exact dvd_mul_right _ _
    have e1 : form (∑ j, g j • z.c j) (π (M'.ab (v ^ (p ^ k)))) = 0 := by
      have : formPullback π (∑ j, g j • z.c j) = ∑ j, g j • formPullback π (z.c j) := by
        change (formPullbackLin π) _ = ∑ j, g j • (formPullbackLin π) (z.c j)
        rw [map_sum]
        simp only [map_smul]
      rw [← formPullback_form, this, hg, form_zero_left₂]
    rw [← hπ _ hw, isHom_apply_pow_atEveryPrime (isHom_and_surjective_abelianisation_atEveryPrime M).1 hv, ← Nat.cast_smul_eq_nsmul ℤ_[p], form_smul_right₂] at e1
    have hne : GaussFieldAbelConverse.zc p ((p ^ k : ℕ) : ℤ_[p]) ≠ 0 := by
      rw [map_natCast]
      exact_mod_cast pow_ne_zero k (Fact.out : p.Prime).ne_zero
    exact (mul_eq_zero.mp e1).resolve_left hne
  exact Fintype.linearIndependent_iff.mp z.c_ind g hc

theorem isAlgebraicFormOnOpen_formPullback₄_atEveryPrime {k : ℕ} (A : ArithAtEveryPrime X) (hVk : M.IsModPowerKernel k M'.V) (hπ : ∀ v ∈ M'.V, M.ab v = π (M'.ab v))
    (z : PtAtEveryPrime M) (hz : z.Alg A) {U1 : Subgroup (padicAbsGaloisGroup p)} (hU1 : IsOpen (U1 : Set (padicAbsGaloisGroup p)))
    (hU1m : ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U1 → ∀ v ∈ M'.V, A.ρ1 u v ∈ M'.V) (j : Fin (M.d + 1)) :
    isAlgebraicFormOnOpenAtEveryPrime A M' U1 (formPullback π (z.c j)) := by
  obtain ⟨Uz, hUz, hUze⟩ := hz
  refine ⟨Uz ⊓ U1, hUz.inter hU1, inf_le_right, fun u hu v hv => ?_⟩
  have hv' := hU1m u (Subgroup.mem_inf.mp hu).2 v hv
  have hvM : v ∈ M.V := ((hVk v).mp hv).1
  rw [formPullback_form, formPullback_form, ← hπ _ hv', ← hπ _ hv]
  exact (hUze u (Subgroup.mem_inf.mp hu).1 v hvM).2 j

theorem conjQuotientFormAction_formPullback₃_atEveryPrime {k : ℕ} (hVk : M.IsModPowerKernel k M'.V) (hπ : ∀ v ∈ M'.V, M.ab v = π (M'.ab v))
    {hsym : ∀ v ∈ M.V, ∃ y : SymAtEveryPrime M' M', y.Conj v} (hnorm : ∀ v ∈ M.V, ∀ w, w ∈ M'.V ↔ v * w * v⁻¹ ∈ M'.V)
    [(M'.V.subgroupOf M.V).Normal] (z : PtAtEveryPrime M) (g : M.V ⧸ M'.V.subgroupOf M.V) (j : Fin (M.d + 1)) :
    conjQuotientFormActionAtEveryPrime hsym hnorm g (formPullback π (z.c j)) = formPullback π (z.c j) := by
  induction g using QuotientGroup.induction_on with
  | H v =>
    rw [conjQuotientFormAction_mk_atEveryPrime, formPullback_comp₂]
    congr 1
    apply LinearMap.ext
    intro a
    obtain ⟨x, hx, rfl⟩ := (isHom_and_surjective_abelianisation_atEveryPrime M').2 a
    have hxM : x ∈ M.V := ((hVk x).mp hx).1
    rw [LinearMap.comp_apply, conjLatticeMap_abelianisation_atEveryPrime _ x hx, ← hπ _ ((hnorm _ (v⁻¹).2 x).mp hx), ← hπ x hx,
      isHom_apply_conj₂ (isHom_and_surjective_abelianisation_atEveryPrime M).1 (v⁻¹).2 hxM]

end

end AbsoluteGrothendieck.W72.Sex
