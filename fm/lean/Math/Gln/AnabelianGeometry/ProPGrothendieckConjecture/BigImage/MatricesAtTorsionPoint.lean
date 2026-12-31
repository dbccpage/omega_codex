import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.DiscFrameStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart05.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart02.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.InvariantTensors.InvariantTensor

noncomputable section
namespace ProPGrothendieck.BigImage₂
open Matrix Module AbsoluteGrothendieck.MultivariableSenOperator.Stmt ProPGrothendieck.CharacterVariety ProPGrothendieck.MonodromyTensorLemmas ProPGrothendieck.MonodromyTensorLemmas.D ProPGrothendieck.MonodromyTensorLemmas.M
open ProPGrothendieck.IR (ContinuousTwistedCocycles TwistedCoboundaries)
open ProPGrothendieck.MonodromyTensorLemmas.K (SelectionMatrix₃ WedgeMatrix₂)
open scoped MvPowerSeries.WithPiTopology Kronecker
section
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V] {r s : ℕ} {Z : Submodule k V} {θ : V →ₗ[k] Fin r → k}
theorem eq_mulVec_of_basis_lifts {z : Fin r → V} (h : ∀ l, z l ∈ Z ∧ θ (z l) = Pi.single l 1) (η : V →ₗ[k] Fin s → k) (o : ∀ c ∈ Z, θ c = 0 → η c = 0) : ∀ c ∈ Z, η c = (of fun a l => η (z l) a) *ᵥ θ c := fun c m => by
  have := o _ (sub_mem m (sum_mem (t := .univ) fun l _ => Z.smul_mem (θ c l) (h l).1)) (by simp only [map_sub, map_sum, map_smul, h]; exact sub_eq_zero.2 (pi_eq_sum_univ' _))
  rw [map_sub, sub_eq_zero] at this
  exact this.trans (funext fun a => by simp [mulVec, dotProduct, mul_comm])
theorem matrix_eq_of_mulVec_eq_on_surjective (t : Z.map θ = ⊤) {a b : Matrix (Fin s) (Fin r) k} (h : ∀ c ∈ Z, a *ᵥ θ c = b *ᵥ θ c) : a = b := toLin'.injective (LinearMap.ext fun v => let ⟨c, m, e⟩ := t.ge (Submodule.mem_top (x := v)); e ▸ h c m)
theorem exists_matrix_factor_of_ker_le (t : Z.map θ = ⊤) (η : V →ₗ[k] Fin s → k) (o : ∀ c ∈ Z, θ c = 0 → η c = 0) : ∃ a : Matrix (Fin s) (Fin r) k, ∀ c ∈ Z, η c = a *ᵥ θ c := by
  choose z h using fun l => t.ge (Submodule.mem_top (x := Pi.single l 1))
  exact ⟨_, eq_mulVec_of_basis_lifts h η o⟩
theorem exists_subquotient_coordinates₂ {R n : Type} [CommRing R] [Fintype n] [DecidableEq n] (ev : R →+* k) {ρ d : n → R} {c : Fin r → n} {i j} (ci : IsComplementIndexing c i j) (z : (ev ∘ d) ⬝ᵥ (ev ∘ ρ) = 0) : ∃ A B : Matrix (Fin r) n k, (∀ l, A *ᵥ B l = ev (ρ i * d j) • Pi.single l 1 ∧ (ev ∘ d) ⬝ᵥ B l = 0) ∧
    A *ᵥ (ev ∘ ρ) = 0 ∧ (∀ w, (ev ∘ d) ⬝ᵥ w = 0 → A *ᵥ w = 0 → ∃ t : k, t • ev ∘ ρ = ev (ρ i * d j) • w) ∧ ∀ b a l, (A *ᵥ b.map ev *ᵥ B l) a = ev (subquotientMatrix ρ d c i j b a l) := by
  obtain ⟨a1, a2⟩ := K.transpose_mul_eq_smul_one_sub_vecMulVec ci.1 ci.2.1 ci.2.2 z
  have mp : ∀ (u : n → R) i, Matrix.map (SelectionMatrix₃ R c i * WedgeMatrix₂ u : Matrix (Fin r) n R) ev = (SelectionMatrix₃ k c i * WedgeMatrix₂ (ev ∘ u) : Matrix (Fin r) n k) := fun u i => Matrix.ext fun a l => (congrArg ev (K.sm_mul_wm_apply c i a l)).trans (.trans (by simp [apply_ite ev]) (K.sm_mul_wm_apply c i a l).symm)
  have a0 : ∀ (u : n → k) i, (SelectionMatrix₃ k c i * WedgeMatrix₂ u) *ᵥ u = 0 := fun u i => by rw [← mulVec_mulVec, K.wm_mulVec_self, mulVec_zero]
  refine ⟨SelectionMatrix₃ k c i * WedgeMatrix₂ (ev ∘ ρ), SelectionMatrix₃ k c j * WedgeMatrix₂ (ev ∘ d), fun l => ⟨funext fun a => (congrFun (congrFun a1 a) l).trans (by simp [one_apply, Pi.single_apply]), (dotProduct_comm ..).trans (congrFun (a0 _ j) l)⟩, a0 _ i, fun w o e => ⟨ev (d j) * w i, ?_⟩, fun b a l => ?_⟩
  · have := congrArg (· *ᵥ w) a2
    simp only [← mulVec_mulVec w _ᵀ, e, mulVec_zero, sub_mulVec, vecMulVec_mulVec, o, smul_mulVec, one_mulVec] at this
    simpa [eq_sub_iff_add_eq, ← MulOpposite.op_mul] using this
  change _ = (subquotientMatrix ρ d c i j b).map ev a l
  rw [subquotientMatrix, Matrix.map_mul, Matrix.map_mul (M := b), transpose_map]
  erw [mp, mp, mulVec_mulVec]; rfl
theorem hasBigAdjointSpan_and_span_top_of_conj [CharZero k] {P : Matrix (Fin s) (Fin r) k} {Q : Matrix (Fin r) (Fin s) k} (q1 : Q * P = 1) (q2 : P * Q = 1) {I : Type} {ρ : I → _} {ρ' : I → Matrix (Fin s) (Fin s) k} (h : ∀ n, ρ n = Q * ρ' n * P) :
    (HasBigAdjointSpan (Set.range ρ) → HasBigAdjointSpan (Set.range ρ')) ∧ (Submodule.span k (Set.range ρ') = ⊤ → Submodule.span k (Set.range ρ) = ⊤) := by
  obtain rfl : r = s := by simpa [q1, q2] using trace_mul_comm Q P
  rw [funext h, Set.range_comp' (Q * · * P)]
  refine ⟨fun h => h.trans (le_of_eq_of_le ?_ (Submodule.finrank_map_le (LinearMap.mulLeftRight _ (Q ⊗ₖ Q.adjugateᵀ, P ⊗ₖ P.adjugateᵀ)) _)), fun h => eq_top_iff.2 fun M _ => ?_⟩
  · rw [Submodule.map_span, Set.image_image, Set.image_image]
    exact congrArg (fun f => finrank k (Submodule.span k (f '' _))) (funext fun x => by rw [LinearMap.mulLeftRight_apply, adjugate_mul_distrib, adjugate_mul_distrib, transpose_mul, transpose_mul, mul_kronecker_mul, mul_kronecker_mul])
  exact (Submodule.map_span (LinearMap.mulLeftRight _ (Q, P)) _).le ⟨P * M * Q, h.ge trivial, by simp [← mul_assoc, q1, mul_assoc M]⟩
end
theorem matricesAtTorsionPoint_holds : MatricesAtTorsionPoint := by
  intro p _ G _ _ _ W X N r c i j ev le ci t k0
  obtain ⟨n₀, lv⟩ := id t
  have b := ((coneFrameCocycles_holds p G W X).2.2.2.1 ev t).2
  obtain ⟨o1, -, -, o4, -, hx, -, -, o9, -⟩ := X.ok
  have f1 : ∀ e ∈ N, ∀ c ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp X.χ), c ∘ X.α e⁻¹ ∘ X.x = (X.J e).1.map ev *ᵥ (c ∘ X.x) := fun e m c z => (o9 e).2 _ ev lv.1 c (by rw [ringAction_eq_one_of_mem_ker X (le m)]; exact z)
  have f2 : ∀ e ∈ N, ∀ y, ev.toMonoidHom.comp X.χ (X.α e y) = ev.toMonoidHom.comp X.χ y := fun e m y => congrArg ev (by rw [(o4 _).1, (o4 y).2, show X.g e = 1 from le m, (o4 y).1]; rfl)
  have f3 : (fun u => ev.toMonoidHom.comp X.χ u - 1) ∘ X.x = ev ∘ X.ρ := funext fun i => by simp [X.hr]
  have f4 := character_sub_one_mem_cocycles (ψ := ev.toMonoidHom.comp X.χ) (lv.1.comp X.c)
  generalize ev.toMonoidHom.comp X.χ = ψ at *
  have f5 : ∀ c ∈ ContinuousTwistedCocycles ψ, (ev ∘ X.d) ⬝ᵥ c ∘ X.x = 0 := fun c m => (b _).2 ⟨c, ⟨m, rfl⟩, fun c' h => cocycle_ext_generators hx h.1 m h.2⟩
  have st : ∀ n : N, ∀ c ∈ ContinuousTwistedCocycles ψ, c ∘ X.α n⁻¹ ∈ ContinuousTwistedCocycles ψ := fun n c m => cocycle_comp_mulAut₃ m (X.ca _) (f2 _ (inv_mem n.2))
  obtain ⟨A, B, a1, a3, a2, a4⟩ := exists_subquotient_coordinates₂ ev ci (f3 ▸ f5 _ f4)
  choose z z1 z2 using fun l => ((b _).1 (a1 l).2).exists
  generalize ev (X.ρ i * X.d j) = κ at *
  obtain ⟨θ, hθ⟩ : ∃ θ : (X.U.Q → ℂ_[p]) →ₗ[ℂ_[p]] Fin r → ℂ_[p], ∀ c, θ c = κ⁻¹ • A *ᵥ (c ∘ X.x) := ⟨κ⁻¹ • A.mulVecLin ∘ₗ .funLeft _ _ X.x, fun _ => rfl⟩
  have z3 : ∀ l, z l ∈ ContinuousTwistedCocycles ψ ∧ θ (z l) = Pi.single l 1 := fun l => ⟨z1 l, by rw [hθ, z2, (a1 l).1, inv_smul_smul₀ k0]⟩
  have t1 : (ContinuousTwistedCocycles ψ).map θ = ⊤ := eq_top_iff.2 fun v _ => pi_eq_sum_univ' v ▸ sum_mem fun l _ => Submodule.smul_mem _ _ ⟨_, z3 l⟩
  have t2 : ∀ c ∈ ContinuousTwistedCocycles ψ, θ c = 0 ↔ c ∈ TwistedCoboundaries ψ := fun c m => ⟨fun o => (a2 _ (f5 c m) ((smul_eq_zero.1 (hθ c ▸ o)).resolve_left (inv_ne_zero k0))).elim fun t e =>
    Submodule.mem_span_singleton.2 ⟨κ⁻¹ * t, cocycle_ext_generators hx (Submodule.smul_mem _ _ f4) m (by rw [Pi.smul_comp, f3, mul_smul, e, inv_smul_smul₀ k0])⟩, fun o => by
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 o
      rw [map_smul, hθ, f3, a3, smul_zero, smul_zero]⟩
  have t3 := fun n : N => eq_mulVec_of_basis_lifts z3 (θ ∘ₗ .funLeft _ _ (X.α n⁻¹)) fun c m o => by
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 ((t2 c m).1 o)
    exact (congrArg θ (funext fun y => by simp [LinearMap.funLeft_apply, -map_inv, f2 _ (inv_mem n.2)])).trans o
  refine ⟨⟨⟨fun n => of fun a l => θ (z l ∘ X.α n⁻¹) a, matrix_eq_of_mulVec_eq_on_surjective t1 fun c m => (t3 1 c m).symm.trans (by simp)⟩, fun n n' => matrix_eq_of_mulVec_eq_on_surjective t1 fun c m => (t3 _ c m).symm.trans ?_⟩, continuous_matrix fun a l => ?_, ⟨θ, t1, fun c m => ⟨t2 c m, (t3 · c m)⟩⟩,
    fun n => Matrix.ext fun a l => ?_, fun r' ρ' ⟨θ', s1, s2⟩ => ?_⟩
  · rw [← mulVec_mulVec]
    exact ((congrArg θ (funext fun y => by simp [LinearMap.funLeft_apply])).trans (t3 n _ (st n' c m))).trans (congrArg _ (t3 n' c m))
  · simp only [MonoidHom.coe_mk, OneHom.coe_mk, of_apply, hθ]
    exact (continuous_apply a).comp ((continuous_const.matrix_mulVec (continuous_pi fun y => (IR.continuous_and_cocycle_of_mem_Zc₂ (z1 l)).1.comp (o1.comp (continuous_subtype_val.inv.prodMk continuous_const)))).const_smul κ⁻¹)
  · change κ • θ _ a = _
    rw [hθ, Function.comp_assoc, f1 _ n.2 _ (z1 l), z2, Pi.smul_apply, smul_inv_smul₀ k0, a4]; rfl
  obtain ⟨P, hP⟩ := exists_matrix_factor_of_ker_le t1 θ' fun c m o => (s2 c m).1.2 ((t2 c m).1 o)
  obtain ⟨Q, hQ⟩ := exists_matrix_factor_of_ker_le s1 θ fun c m o => (t2 c m).2 ((s2 c m).1.1 o)
  exact hasBigAdjointSpan_and_span_top_of_conj (P := P) (Q := Q) (matrix_eq_of_mulVec_eq_on_surjective t1 fun c m => by rw [← mulVec_mulVec, ← hP c m, ← hQ c m, one_mulVec]) (matrix_eq_of_mulVec_eq_on_surjective s1 fun c m => by rw [← mulVec_mulVec, ← hQ c m, ← hP c m, one_mulVec])
    fun n => matrix_eq_of_mulVec_eq_on_surjective t1 fun c m => (t3 n c m).symm.trans (by rw [← mulVec_mulVec, ← mulVec_mulVec, ← hP c m, ← (s2 c m).2, ← hQ _ (st n c m)]; rfl)
end ProPGrothendieck.BigImage₂
