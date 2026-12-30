import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.FiniteOrderPoints.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart05.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CharacterVarieties.Part02

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.S
open Module Matrix Submodule ProPGrothendieck.CharacterVariety ProPGrothendieck.MonodromyTensorLemmas.D
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
open scoped Classical
theorem card_le_add_two_of_radical (bl : DecomposableVectorStatement) {k I n : Type} [Field k] [CharZero k] [Fintype I] [Fintype n] [DecidableEq n] {r : ℕ} {ω : Matrix n n k} {A : (I → k) →ₗ[k] n → k} {δ : (I → k) →ₗ[k] (Fin (r + 1) → n) → k} (al : ωᵀ = -ω) (nd : ω.det ≠ 0) (δ0 : δ ≠ 0)
    (H : ∀ ξ, IsAlternatingDecomposableInKer (δ ξ) (A ξ) (A ξ ᵥ* ω)) (i : Function.Injective A) (c : Fintype.card n ≤ Fintype.card I + 1) {x y} (ni : A y ᵥ* ω ⬝ᵥ A x ≠ 0) (ra : ∀ ζ ≠ 0, (∀ η, A η ᵥ* ω ⬝ᵥ A ζ = 0) → ∃ ζ, (∀ η, A η ᵥ* ω ⬝ᵥ A ζ = 0) ∧ δ ζ ≠ 0) (r0 : r ≠ 0) : Fintype.card n ≤ r + 2 := by
  obtain ⟨rk, b⟩ := bl k I n r ω A δ al δ0 H
  obtain ⟨nz, ⟨S, hS⟩, b⟩ := b _ rfl
  have N := (Nondegenerate.of_det_ne_zero nd).toBilin'
  have L : ∀ v, v ∈ ω.toBilin'.orthogonal A.range ↔ ∀ η, A η ᵥ* ω ⬝ᵥ v = 0 := fun v => by simp [toBilin'_apply', dotProduct_mulVec]
  have an : ∀ u v, ω.toBilin' u v = -ω.toBilin' v u := fun u v => by rw [toBilin'_apply', toBilin'_apply', ← vecMul_transpose, al, vecMul_neg, dotProduct_neg, dotProduct_comm, dotProduct_mulVec]
  have oo := LinearMap.BilinForm.orthogonal_orthogonal N (fun u v o => (an v u).trans (neg_eq_zero.2 o)) A.range
  have f1 := LinearMap.BilinForm.finrank_orthogonal N A.range
  have f2 := (LinearMap.finrank_range_of_inj i).trans (finrank_fintype_fun_eq_card k)
  rw [f2, finrank_fintype_fun_eq_card] at f1
  generalize ω.toBilin'.orthogonal A.range = T at L oo f1
  have sp : ∀ v ∈ T, v ≠ 0 → (k ∙ v) = T := fun v m o => eq_of_le_of_finrank_le ((span_singleton_le_iff_mem ..).2 m) (by rw [finrank_span_singleton o]; omega)
  have S0 : DecomposableVectorSpace (δ x) ≠ ⊥ ⊔ k ∙ A x := fun e => by have := rk x (nz x ⟨y, ni⟩); rw [e, bot_sup_eq, finrank_span_singleton fun o => by simp [o] at ni] at this; omega
  obtain rfl | o := eq_or_ne T ⊥
  · refine hS.elim (fun ⟨u, v⟩ => (S0 ((Submodule.eq_bot_iff S).2 (fun v m => (L v).2 (u v m)) ▸ v x ⟨y, ni⟩)).elim) fun ⟨u, v⟩ => ?_
    have := (dotProductBilin k k (A x ᵥ* ω)).finrank_range_add_finrank_ker
    have := finrank_mono (show LinearMap.ker (dotProductBilin k k (A x ᵥ* ω)) ≤ _ from fun w m => (v x ⟨y, ni⟩ w).2 ⟨u (oo.le (by simp)), m⟩)
    have := (dotProductBilin k k (A x ᵥ* ω)).range.finrank_le
    simp only [rk x (nz x ⟨y, ni⟩), finrank_self, finrank_fintype_fun_eq_card] at *; omega
  obtain ⟨v, m, v0⟩ := T.exists_mem_ne_zero_of_ne_bot o
  obtain ⟨ζ, rfl⟩ := oo.le (show v ∈ _ from fun u q => by obtain ⟨a, rfl⟩ := mem_span_singleton.1 ((sp v m v0).ge q); simp [self_eq_neg.1 (an v v)])
  obtain ⟨ζ, u, v⟩ := ra ζ (fun o => v0 (by simp [o])) ((L _).1 m)
  have := finrank_mono (b ζ ⟨x, y, ni⟩ fun ξ q => hS.elim (fun ⟨s, t⟩ => (t ξ q).ge (mem_sup_left (let ⟨w, m, o⟩ := S.exists_mem_ne_zero_of_ne_bot fun e => S0 (e ▸ t x ⟨y, ni⟩)
    (span_singleton_le_iff_mem ..).2 m ((sp w ((L w).2 (s w m)) o).ge ((L _).2 u))))) fun ⟨s, t⟩ => (t ξ q _).2 ⟨s ⟨_, rfl⟩, u ξ⟩)
  rw [f2, rk ζ v] at this; omega
theorem linearForm_eq_sum_coeff {R k I : Type} [CommRing R] [Field k] [Fintype I] [DecidableEq I] (φ : R →+* MvPowerSeries I k) (ξ : I → k) (f : R) : K.lf φ 1 ξ f = ∑ i, ξ i * MvPowerSeries.coeff (.single i 1) (φ f) :=
  (Finset.sum_nbij (Finsupp.single · 1) (by simp) (Finsupp.single_left_injective one_ne_zero).injOn (fun e m => by
    simpa using Finsupp.range_single_one.ge ((Finsupp.degree_eq_sum e).trans (Finset.mem_finsuppAntidiag.1 m).1)) fun i _ => by simp [Finsupp.single_apply, mul_comm]).symm
theorem exists_linearMap_first_terms {R k I Y : Type} [CommRing R] [Field k] [Fintype I] [DecidableEq I] (φ : R →+* MvPowerSeries I k) (δ : Y → R) : ∃ L : (I → k) →ₗ[k] Y → k, ∀ ξ, K.lf φ 1 ξ ∘ δ = L ξ :=
  ⟨Fintype.linearCombination k fun i y => MvPowerSeries.coeff (.single i 1) (φ (δ y)), fun ξ => funext fun y => by simp [linearForm_eq_sum_coeff, Fintype.linearCombination_apply]⟩
section
variable {R n : Type} [CommRing R] [IsDomain R] [Fintype n] {ρ d : n → R} {F : Submodule R (n → R)} (sb : K.IsSaturatedBetween ρ d F)
include sb
theorem wedge_eq_zero_of_degree_one {δ : (Fin 1 → n) → R} (hF : ∀ w, w ∈ F ↔ We δ w) (pv : K.IsPrimitiveVector₂ δ) : ∀ w ∈ F, K.wg ρ w = 0 := by
    obtain ⟨s, o⟩ : ∃ s, δ s ≠ 0 := by_contra fun o => not_isUnit_zero (pv 0 (by simpa using o))
    have k : ∀ w ∈ F, ∀ i, w i * δ s = w (s 0) * δ fun _ => i := fun w m i => by
      simpa [Fin.sum_univ_succ, add_neg_eq_zero, show ![i, s 0] ∘ Fin.succ = s by ext j; fin_cases j; rfl, show ![i, s 0] ∘ Fin.succAbove 1 = fun _ => i by ext j; fin_cases j; rfl] using (hF w).1 m ![i, s 0]
    exact fun w m => funext fun i => mul_right_cancel₀ (mul_ne_zero o o) (by
      rw [K.wg, sub_mul, mul_mul_mul_comm, mul_mul_mul_comm (w _), k w m, k w m, k _ sb.1, k _ sb.1]; simp; ring)
theorem mem_of_dotProduct_eq_zero_of_finrank (d0 : d ≠ 0) (rk : Fintype.card n ≤ finrank R F + 1) (w) (q : d ⬝ᵥ w = 0) : w ∈ F := by_contra fun o => by
    obtain ⟨l, u⟩ := Function.ne_iff.1 d0
    have a := (LinearIndependent.pair_iff.2 fun (a b : R) (e : F.mkQ (a • w + b • Pi.single l 1) = 0) => have m := (Submodule.Quotient.mk_eq_zero _).1 e; have b0 : b = 0 := by simpa [q, show d l ≠ 0 from u] using (sb.2 _).1 m
      ⟨by_contra fun z => o ((sb.2 w).2 a z (by simpa [b0] using m)), b0⟩ : LinearIndependent _ ![F.mkQ w, F.mkQ (Pi.single l 1)]).fintype_card_le_finrank
    have := F.finrank_quotient_add_finrank
    simp only [finrank_fintype_fun_eq_card, Fintype.card_fin] at *; omega
end
variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] {W : GermWeightData p G} (X : Fd p W)
theorem tangent_form_similitude {t} (ht : t = fun l => (X.τ (X.x l)).toAdd) : (X.d = 0 → ∀ φ : Dual ℤ_[p] _, (zC p ∘ φ ∘ t) ᵥ* J _ _ = 0) ∧ ∀ e, ∃ u, ∀ φ ψ : Dual ℤ_[p] _, (zC p ∘ φ ∘ t) ᵥ* J _ _ ⬝ᵥ zC p ∘ ψ ∘ t = u * ((zC p ∘ φ ∘ X.g e ∘ t) ᵥ* J _ _ ⬝ᵥ zC p ∘ ψ ∘ X.g e ∘ t) := by
  obtain ⟨D, hD⟩ := (jet_statement_holds p X.h).1
  obtain ⟨ev, ⟨⟨cv, -⟩, e1⟩, -⟩ := existsUnique_point_of_character (p := p) (h := X.h) (n := 0) 1 (pow_one _)
  obtain ⟨-, -, -, o1, o2, -, o3, o4, o5, -⟩ := X.ok
  have k : ∀ φ (s : Fin X.U.g ⊕ Fin X.U.g → _) (b : Matrix _ (Fin X.U.g ⊕ Fin X.U.g) _), ev ∘ D φ ∘ ((th p ∘ s - 1) ᵥ* b) = (zC p ∘ φ ∘ s) ᵥ* b.map ev := fun φ s b => funext fun j => by
    simp [vecMul, dotProduct, (hD φ).2, continuous_eval_smul cv, e1, mul_comm]
  replace o3 : X.ρ = th p ∘ t - 1 := o3.trans (by ext1; simp [ht, (o1 _).1])
  refine ⟨fun z φ => map_J (Fin X.U.g) ev ▸ (k φ t _).symm.trans (by rw [← o3, ← o4, z]; ext; simp), fun e => ⟨ev (X.u e), fun φ ψ => ?_⟩⟩
  obtain ⟨a, b⟩ := (o5 e).1
  have s : X.σ e ∘ X.ρ = th p ∘ X.g e ∘ t - 1 := by ext1; simp [o3, ((o2 _).2.2 e).2]
  rw [s, ← vecMul_transpose, one_smul, o3, ← vecMul_one (th p ∘ t - 1)] at a
  rw [o4, show X.σ e ∘ (X.ρ ᵥ* J _ _) = (X.σ e ∘ X.ρ) ᵥ* J _ _ from funext fun j => ((X.σ e).toRingHom.map_vecMul ..).trans (by rw [map_J]; rfl), s, o3, vecMul_vecMul, ← vecMul_smul] at b
  replace a := congrArg (ev ∘ D ψ ∘ ·) a
  replace b := congrArg (ev ∘ D φ ∘ ·) b
  simp only [k] at a b
  simp only [Matrix.map_mul, map_J, Matrix.map_one _ ev.map_zero ev.map_one, vecMul_one, transpose_map, vecMul_transpose, Matrix.map_smul' _ _ _ ev.map_mul] at a b
  rw [← a, dotProduct_mulVec, vecMul_vecMul, b, vecMul_smul, smul_dotProduct, smul_eq_mul]
theorem exists_mem_radical₂ {ζ} (z0 : ζ ≠ 0) (h : ∀ η, Fintype.linearCombination ℂ_[p] X.a η ᵥ* J _ _ ⬝ᵥ Fintype.linearCombination ℂ_[p] X.a ζ = 0) {P : _ → Prop} (hB : ∀ B ≠ ⊤, IsPSaturated B → (∀ e, ∀ b ∈ B, X.g e b ∈ B) → ∃ ξ : Fin X.h → ℤ_[p], (∀ b ∈ B, ξ ⬝ᵥ b = 0) ∧ P (zC p ∘ ξ)) :
    ∃ ζ, (∀ η, Fintype.linearCombination ℂ_[p] X.a η ᵥ* J _ _ ⬝ᵥ Fintype.linearCombination ℂ_[p] X.a ζ = 0) ∧ P ζ := by
  obtain ⟨-, om⟩ := tangent_form_similitude X rfl
  generalize ht : (fun l => (X.τ (X.x l)).toAdd) = t at om
  have inj : Function.Injective (zC p) := (algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective
  have ha : X.a = fun i => zC p ∘ LinearMap.proj (R := ℤ_[p]) i ∘ t := ht ▸ rfl
  have hA : ∀ φ : Dual ℤ_[p] _, Fintype.linearCombination ℂ_[p] X.a (fun i => zC p (φ (Pi.single i 1))) = zC p ∘ φ ∘ t := fun φ => funext fun l => by
    simpa [ha, Fintype.linearCombination_apply, mul_comm] using (congrArg (zC p ∘ φ) (pi_eq_sum_univ' (t l))).symm
  let Γ : Matrix _ _ ℤ_[p] := fun i => ∑ l, ((t · i) ᵥ* J _ _) l • t l
  have hΓ : ∀ i (φ : Dual ℤ_[p] _), zC p (φ (Γ i)) = X.a i ᵥ* J _ _ ⬝ᵥ zC p ∘ φ ∘ t := fun i φ => by simp only [Γ, map_sum, map_smul, smul_eq_mul, map_mul, (zC p).map_vecMul, map_J, ha]; rfl
  clear_value Γ
  have al : ∀ v, (∀ i, X.a i ᵥ* J _ _ ⬝ᵥ v = 0) → ∀ η, Fintype.linearCombination ℂ_[p] X.a η ᵥ* J _ _ ⬝ᵥ v = 0 := fun v h η => by simp [Fintype.linearCombination_apply, sum_vecMul, smul_vecMul, sum_dotProduct, h]
  obtain ⟨ξ, u, v⟩ := hB (⨅ (φ : Dual ℤ_[p] _) (_ : ∀ i, φ (Γ i) = 0), LinearMap.ker φ) (fun o => by
      obtain ⟨ξ, u, v⟩ := exists_mulVec_eq_zero_iff.2 (inj (((zC p).map_det Γ).trans ((exists_mulVec_eq_zero_iff.1 ⟨ζ, z0, funext fun i => .trans (Finset.sum_congr rfl fun j _ => congrArg (· * _) (hΓ i (.proj j))) (by
        simpa [ha, Fintype.linearCombination_apply, dotProduct_sum, mul_comm, Pi.single_apply] using h (Pi.single i 1))⟩).trans (map_zero _).symm)))
      simp only [iInf_eq_top, LinearMap.ker_eq_top] at o
      exact u (funext fun j => by simpa using congr($(o ((dotProductBilin ℤ_[p] ℤ_[p]).flip ξ) (congrFun v)) (Pi.single j 1))))
    (fun a m => by simpa [hp.out.ne_zero] using m) fun e b m => by
      simp only [mem_iInf] at m ⊢
      refine fun φ h => m (φ ∘ₗ X.g e) fun i => inj ((hΓ i _).trans ?_)
      obtain ⟨u, q⟩ := om e⁻¹
      have := al _ (fun i => (hΓ i φ).symm.trans (by rw [h, map_zero])) fun j => zC p ((LinearMap.proj i ∘ₗ (X.g e⁻¹).toLinearMap) (Pi.single j 1))
      rw [ha, q, map_zero]; rw [hA] at this
      rw [show zC p ∘ (φ ∘ₗ (X.g e).toLinearMap) ∘ X.g e⁻¹ ∘ t = zC p ∘ φ ∘ t from funext fun l => congrArg (zC p ∘ φ) (by rw [map_inv]; exact (X.g e).apply_symm_apply _)]
      exact mul_eq_zero_of_right _ this
  refine ⟨_, al _ fun i => ?_, v⟩
  simpa [← hA, u (Γ i) (by simp +contextual)] using! (hΓ i (dotProductBilin ℤ_[p] ℤ_[p] ξ)).symm
theorem w6_of (fk : ConeFrameCocycles) (cl : StableModuleVectorLinearAtOne) (bl : DecomposableVectorStatement) : M.W6 := by
  intro p hp G _ _ _ W X le F sb st
  have g2 : 2 ≤ X.U.g := X.U.sf.1
  have ni := M.ni_of_genus_lt X fk (by omega)
  obtain ⟨r, δ, -, rk, hF, pv, -, -, -, -, dm, hB⟩ := cl p G W X F ni sb st
  obtain rfl | r0 := eq_or_ne r 0
  · exact .inl (wedge_eq_zero_of_degree_one sb hF pv)
  obtain ⟨L, hL⟩ := exists_linearMap_first_terms X.φ δ
  simp only [hL] at dm hB
  obtain ⟨-, i, j, n1⟩ := id ni
  exact .inr (mem_of_dotProduct_eq_zero_of_finrank sb (fun z => n1 ((congrArg (· ⬝ᵥ _) ((tangent_form_similitude X rfl).1 z (.proj i))).trans (zero_dotProduct _))) <| rk ▸ card_le_add_two_of_radical bl (A := Fintype.linearCombination _ X.a) (δ := L) (J_transpose ..) (isUnit_det_J ..).ne_zero (fun o => (hB ⊥ (have : Nonempty (Fin X.h) := ⟨i⟩; bot_ne_top) (by simp [IsPSaturated, hp.out.ne_zero]) (by simp)).elim fun ξ q => q.2 (by simp [o]))
    (fun ξ => dm ξ _ rfl) (linearIndependent_iff_injective_fintypeLinearCombination.1 ((fk p G W X).1 (fun k _ _ _ _ _ _ _ _ _ _ _ a _ _ => LinearIndependent k a) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ _ => h) ni)) (by simp; omega)
    (x := Pi.single j 1) (y := Pi.single i 1) (by simpa using n1) (fun ζ z0 h => exists_mem_radical₂ X z0 h hB) r0)
end ProPGrothendieck.MonodromyTensorLemmas.S
