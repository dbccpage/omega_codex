import Gln.ArtinConjecture.AllFieldsProofs.RepresentationTheory.BorelWeil.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.IntermediateStatements
import Gln.ArtinConjecture.AllFields.Lifts.Classicality.Control.BorelWeil.RegularFunctions
namespace ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl

theorem exists_highestWeight_rep {n : ℕ} {a : Fin (n + 1) → ℤ} (h : Antitone a) : ∃ (d : ℕ) (ξ : GL (Fin (n + 1)) ℂ →* WeilDeligneTheory.Mat d ℂ), DefiniteUnitaryGroup.IsHighestWeightRep a ξ := DefiniteUnitaryGroup.tHW _ a h

open Matrix BorelWeil₃ ArtinAllFieldsProofs.P3_11.BorelWeilPolynomials

theorem BorelWeil₃.eqv_iff {F : Type} [Field F] {N m : ℕ} {τ : Fin m → F →+* ℂ} {c f} :
    IsEqv τ c f ↔ ∀ x b : GL (Fin N) F, b.val.BlockTriangular id → f (x * b) = lam τ c b * f x := by
  refine ⟨fun h x b t => ?_, fun h => ⟨fun x n t o => by simp [h x n t, lam, o], fun x t d => h x t fun _ _ l => d (ne_of_gt l)⟩⟩
  have d := b.det_ne_zero
  rw [det_of_upperTriangular t] at d
  obtain ⟨a, ha⟩ : ∃ a : GL (Fin N) F, a.val = diagonal fun i => b.val i i := ⟨.mkOfDetNeZero _ (det_diagonal.trans_ne d), rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, a * n = b := ⟨_, mul_inv_cancel_left a b⟩
  have z i := Finset.prod_ne_zero_iff.1 d i (Finset.mem_univ i)
  have e i j : n.val i j = (b.val i i)⁻¹ * b.val i j := (eq_inv_mul_iff_mul_eq₀ (z i)).2 (by simpa [ha] using congrArg (·.val i j) hn)
  rw [show lam τ c b = lam τ c a by simp [lam, ha], ← hn, ← mul_assoc, h.1 _ n (fun i j l => by rw [e, t l, mul_zero]) fun i => by rw [e, inv_mul_cancel₀ (z i)],
    h.2 x a (ha ▸ isDiag_diagonal _)]

theorem borelWeil : ArtinAllFieldsProofs.P3_11.BorelWeil := by
  intro F _ _ N m τ inj c d ξ hw v ne hv f
  let Ξ (x : ComplexGLProduct₃ N m) : Matrix (∀ i, Fin (d i)) (∀ i, Fin (d i)) ℂ := of fun p q => ∏ i, ξ i (x i) (p i) (q i)
  have mul x y : Ξ (x * y) = Ξ x * Ξ y := by ext; simp only [Ξ, of_apply, Pi.mul_apply, map_mul, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]
  have ac x : act τ ξ x v = Ξ (up τ x) *ᵥ v := rfl
  have re p q : (Ξ · p q) ∈ reg N m := reg_prod (f := fun i x => ξ i (x i) (p i) (q i)) fun i => by
    obtain ⟨D, P, e⟩ := (hw i).1
    simpa [← e, GeneralLinearGroup.det_ne_zero] using reg_mul (reg_eval (fun z : Fin N × Fin N => reg_ent i z.1 z.2) (P (p i) (q i))) (pow_mem (reg_det i) D)
  clear_value Ξ
  obtain ⟨C, hC⟩ : ∃ C : Module.Dual ℂ ((∀ i, Fin (d i)) → ℂ) →ₗ[ℂ] ComplexGLProduct₃ N m → ℂ, ∀ ℓ x, C ℓ x = ℓ (Ξ x *ᵥ v) :=
    ⟨.pi fun x => Module.Dual.eval ℂ _ (Ξ x *ᵥ v), fun _ _ => rfl⟩
  have rg ℓ : C ℓ ∈ reg N m := by
    rw [show C ℓ = _ from funext fun x => (hC ℓ x).trans (LinearMap.pi_apply_eq_sum_univ ℓ _)]
    simp only [mulVec, dotProduct, smul_eq_mul]
    exact reg_sum fun p => reg_mul (reg_sum fun q => reg_mul (re p q) (reg_const _)) (reg_const _)
  simp only [ac, ← hC, eqv_iff] at hv ⊢
  have eq ℓ (x b : GL (Fin N) F) (t : b.val.BlockTriangular id) : C ℓ (up τ (x * b)) = lam τ c b * C ℓ (up τ x) := by
    simp only [hC, map_mul, mul, ← mulVec_mulVec, hv b t, mulVec_smul, map_smul, smul_eq_mul]
  have dt (x : GL (Fin N) F) i : τ i x.val.det = (up τ x i).val.det := (τ i).map_det _
  refine ⟨fun ⟨⟨D, P, e⟩, q⟩ => ?_, fun ⟨ℓ, e⟩ => ⟨?_, by simpa only [e] using eq ℓ⟩⟩
  swap
  · obtain ⟨D, P, h⟩ := exists_pol (rg ℓ)
    exact ⟨D, P, fun x => by simp only [e, dt]; exact h _⟩
  obtain ⟨g, r, hg⟩ : ∃ g ∈ reg N m, ∀ x, f x = g (up τ x) := by
    refine ⟨_, reg_mul (reg_eval (fun z : Fin m × Fin N × Fin N => reg_ent z.1 z.2.1 z.2.2) P) (pow_mem (reg_prod reg_det) D), fun x => ?_⟩
    simp only [dt, Pi.pow_apply, Finset.prod_inv_distrib, inv_pow] at e ⊢
    exact (eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => (up τ x i).det_ne_zero))).2 (e x)
  obtain ⟨ℓ, one⟩ := Module.Projective.exists_dual_eq_one ℂ ne
  have ch (b : GL (Fin N) F) t : C ℓ (up τ b) = lam τ c b := (hC _ _).trans ((congrArg ℓ (hv b t)).trans (by simp [one]))
  obtain ⟨l, rfl⟩ := translateSpan_le (U := LinearMap.range C) (f := C ℓ) (fun a => ⟨ℓ ∘ₗ (Ξ a).mulVecLin, funext fun x => by simp [hC, mul]⟩)
    (mem_translateSpan_of_borel_equivariant inj r (rg ℓ) (fun z => by simpa [z, lam] using ch 1 blockTriangular_one)
      (lift_eqv inj r (rg ℓ) fun x b t => by rw [← hg, ← hg, q x b t, ch b t]) (lift_eqv inj (rg ℓ) (rg ℓ) fun x b t => by rw [eq ℓ x b t, ch b t]))
  exact ⟨l, hg⟩

end ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl
