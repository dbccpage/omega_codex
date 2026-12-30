import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Projectors.PolynomialAction
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
open scoped Classical TensorProduct IsMulCommutative
namespace ArtinAllFields.EF.MC.MainConjecturePropagation.Lw
open Polynomial
variable {A B H k V : Type} [CommRing A] [CommRing B] [CommRing H] [Field k] {N : ℕ}

def hor (t : ℕ → B) : ℕ → B[X]
  | 0 => C (t 0)
  | n + 1 => hor t n * X + C (t (n + 1))

theorem map_hor_eq_hor_comp (f : B →+* H) (t n) : (hor t n).map f = hor (fun i => f (t i)) n := by induction n <;> simp [hor, *]

theorem horner_succ_eq_X_sub_C_mul_add {t a : ℕ → B} {τ} (h : ∀ i, t i = a i - if i = 0 then 0 else a (i - 1) * τ) (n) : hor t (n + 1) = (X - C τ) * hor a n + C (a (n + 1)) := by
  induction n with
  | zero => simp [hor, h]; ring
  | succ n ih => rw [hor, ih, h]; simp [hor]; ring

theorem hor_coeff_prod_eq_prod_X_sub_C (δ : Fin N → B) : hor (∏ i, (1 - C (δ i) * X)).coeff N = ∏ i, (X - C (δ i)) := by
  induction N with
  | zero => simp [hor]
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, horner_succ_eq_X_sub_C_mul_add (a := (∏ i : Fin n, (1 - C (δ i.succ) * X)).coeff) (τ := δ 0), ih, coeff_eq_zero_of_natDegree_lt,
      map_zero, add_zero]
    · exact Nat.lt_succ_of_le ((natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun _ _ => by compute_degree).trans (by simp)))
    · rintro (_ | i) <;> simp [sub_mul, mul_assoc, mul_comm (δ 0)]

theorem eliminate (α : A →+* B) (ψ : B →+* k) (π : B →+* H) {t : ℕ → B} {a : ℕ → H} {τ} (h : ∀ i, π (t i) = a i - if i = 0 then 0 else a (i - 1) * τ)
    (top : a (N + 1) = 0) {δ : Fin (N + 1) → A} (val : ∀ i, ψ (t i) = ψ.comp α ((∏ i, (1 - C (δ i) * X)).coeff i)) {Q : A[X]} (mo : Q.Monic)
    (un : ∀ i, IsUnit (Q.eval (δ i))) : ∃ w, ψ w ≠ 0 ∧ Q.eval₂ (π.comp α) τ ∣ π w := by
  have root : (hor t (N + 1)).eval₂ π τ = 0 := by rw [← eval_map, map_hor_eq_hor_comp, horner_succ_eq_X_sub_C_mul_add h, top]; simp
  have co : IsCoprime (Q.map (ψ.comp α)) ((hor t (N + 1)).map ψ) := by
    rw [map_hor_eq_hor_comp, funext val, ← map_hor_eq_hor_comp, hor_coeff_prod_eq_prod_X_sub_C]
    refine IsCoprime.map (.prod_right fun i _ => ?_) (mapRingHom (ψ.comp α))
    obtain ⟨q, e⟩ := X_sub_C_dvd_sub_C_eval (p := Q) (a := δ i)
    obtain ⟨u, hu⟩ := ((un i).map C).exists_left_inv
    exact ⟨u, -u * q, by linear_combination u * e + hu⟩
  generalize hor t (N + 1) = P at root co
  obtain ⟨f, g, -, -, e⟩ := exists_mul_add_mul_eq_C_resultant (Q.map α) P (m := Q.natDegree) (n := (P.map ψ).natDegree + (P.natDegree + 1))
    natDegree_map_le (by omega) (by omega)
  replace e := congrArg (eval₂ π τ) e
  rw [eval₂_C, eval₂_add, eval₂_mul, eval₂_mul, root, zero_mul, add_zero, eval₂_map] at e
  refine ⟨_, ?_, _, e.symm⟩
  rw [← resultant_map_map, map_map, resultant_add_right_deg (hg := le_rfl), ← mo.natDegree_map (ψ.comp α), (mo.map _).coeff_natDegree, one_pow, one_mul]
  exact resultant_ne_zero _ _ co

variable (γ : A →+* k) (l : List V) {δ : V → Fin (N + 1) → A} {Q : V → A[X]} (mo : ∀ v, (Q v).Monic) (un : ∀ v i, IsUnit ((Q v).eval (δ v i)))
include mo un

theorem eliminate_list {𝓔 : Type} [Ring 𝓔] (β : A →+* 𝓔) (S : Subring (k × 𝓔)) (sc : ∀ r, (γ r, β r) ∈ S) (a : V → ℕ → 𝓔) (τ : V → 𝓔)
    (c₀ : ∀ r z, Commute (β r) z) (c₁ : ∀ v i w j, Commute (a v i) (a w j)) (c₂ : ∀ v i w, Commute (a v i) (τ w)) (c₃ : ∀ v w, Commute (τ v) (τ w))
    (top : ∀ v, a v (N + 1) = 0) (h : ∀ v ∈ l, ∀ i, (γ ((∏ i, (1 - C (δ v i) * X)).coeff i), a v i - if i = 0 then 0 else a v (i - 1) * τ v) ∈ S) :
    ∃ c z, c ≠ 0 ∧ (c, (l.map fun v => (Q v).eval₂ β (τ v)).prod * z) ∈ S := by
  obtain ⟨H, _, ι, β, a, τ, top', rfl, rfl, rfl⟩ : ∃ (H : Type) (_ : CommRing H) (ι : H →+* 𝓔) (β' : A →+* H) (a' : V → ℕ → H) (τ' : V → H),
      (∀ v, a' v (N + 1) = 0) ∧ β = ι.comp β' ∧ a = (fun v i => ι (a' v i)) ∧ τ = fun v => ι (τ' v) := by
    let s := {z | (∃ r, β r = z) ∨ (∃ v i, a v i = z) ∨ ∃ v, τ v = z}
    have := CompatibilityTheory.Subring.isMulCommutative_closure (s := s) (by
      rintro _ (⟨r, rfl⟩ | ⟨v, i, rfl⟩ | ⟨v, rfl⟩) _ (⟨r, rfl⟩ | ⟨w, j, rfl⟩ | ⟨w, rfl⟩)
      exacts [c₀ .., c₀ .., c₀ .., (c₀ ..).symm, c₁ .., c₂ .., (c₀ ..).symm, (c₂ ..).symm, c₃ ..])
    exact ⟨Subring.closure s, inferInstance, Subring.subtype _, β.codRestrict _ fun r => Subring.subset_closure (.inl ⟨r, rfl⟩),
      fun v i => ⟨_, Subring.subset_closure (.inr (.inl ⟨v, i, rfl⟩))⟩, fun v => ⟨_, Subring.subset_closure (.inr (.inr ⟨v, rfl⟩))⟩,
      fun v => Subtype.ext (top v), rfl, rfl, rfl⟩
  let B := S.comap ((RingHom.id k).prodMap ι)
  suffices ∃ w : B, w.1.1 ≠ 0 ∧ (l.map fun v => (Q v).eval₂ β (τ v)).prod ∣ w.1.2 by
    obtain ⟨w, ne, z, e⟩ := this
    have : (w.1.1, ι w.1.2) ∈ S := w.2
    exact ⟨_, ι z, ne, by simpa only [e, map_mul, map_list_prod, List.map_map, Function.comp_def, hom_eval₂] using this⟩
  induction l with
  | nil => exact ⟨1, one_ne_zero, one_dvd _⟩
  | cons v l ih =>
    obtain ⟨w, ne, d⟩ := ih fun v m => h v (.tail _ m)
    obtain ⟨w', ne', d'⟩ := eliminate ((γ.prod β).codRestrict B sc) ((RingHom.fst k H).comp B.subtype) ((RingHom.snd k H).comp B.subtype) (a := a v) (τ := τ v)
      (t := fun i => ⟨(γ ((∏ i, (1 - C (δ v i) * X)).coeff i), a v i - if i = 0 then 0 else a v (i - 1) * τ v), by simpa [B, apply_ite ι] using h v (.head _) i⟩)
      (fun _ => rfl) (top' v) (δ := δ v) (fun _ => rfl) (mo v) (un v)
    exact ⟨w' * w, mul_ne_zero ne' ne, mul_dvd_mul d' d⟩

variable {I L R : Type} {κ κ' : Type*} [CommRing L] [CommRing R] [IsLocalRing R] (f : A →+* R) (g : R →+* L) {M₁ M₂ M : I → ModuleCat.{0} L}
  (cr : ∀ i, M₁ i →ₗ[L] M₂ i →ₗ[L] M i) (op : ∀ i, κ → Module.End L (M i)) (val : κ → R)
open Sh.OperatorProjectors (act)

theorem exists_word (a : ∀ i, V → ℕ → Module.End L (M₁ i)) (τ : ∀ i, V → Module.End L (M₂ i)) (c₁ : ∀ i v j w j', Commute (a i v j) (a i w j'))
    (c₃ : ∀ i v w, Commute (τ i v) (τ i w)) (top : ∀ i v, a i v (N + 1) = 0)
    (h : ∀ v ∈ l, ∀ j, ∃ s, val s - f ((∏ i, (1 - C (δ v i) * X)).coeff j) ∈ IsLocalRing.maximalIdeal R ∧
      ∀ i x y, op i s (cr i x y) = cr i (a i v j x) y - if j = 0 then 0 else cr i (a i v (j - 1) x) (τ i v y)) :
    ∃ w, IsUnit (FreeAlgebra.lift R val w) ∧ ∀ i (F : Module.End L (M i)),
      (∀ x y, F (cr i x ((l.map fun v => aeval (τ i v) ((Q v).map (g.comp f))).prod y)) = 0) → ∀ x y, F (act g (op i) w (cr i x y)) = 0 := by
  let T (i) : ModuleCat L := .of L (M₁ i ⊗[L] M₂ i)
  obtain ⟨T, c, t, ℓ, r, ind, hc, hℓ, hr⟩ : ∃ (T : I → ModuleCat.{0} L) (c : ∀ i, T i →ₗ[L] M i) (t : ∀ i, M₁ i → M₂ i → T i)
      (ℓ : ∀ i, Module.End L (M₁ i) →ₐ[L] Module.End L (T i)) (r : ∀ i, Module.End L (M₂ i) →ₐ[L] Module.End L (T i)),
      (∀ i (Z : ModuleCat.{0} L) (u v : T i →ₗ[L] Z), (∀ x y, u (t i x y) = v (t i x y)) → u = v) ∧ (∀ i x y, c i (t i x y) = cr i x y) ∧
      (∀ i u x y, ℓ i u (t i x y) = t i (u x) y) ∧ ∀ i u x y, r i u (t i x y) = t i x (u y) :=
    ⟨T, fun i => TensorProduct.lift (cr i), fun _ x y => x ⊗ₜ y, fun _ => Module.End.rTensorAlgHom .., fun _ => Module.End.lTensorAlgHom ..,
      fun _ _ _ _ => TensorProduct.ext', fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  let S : Subring (IsLocalRing.ResidueField R × ∀ i, Module.End L (T i)) :=
    { carrier := {z | ∃ w, IsLocalRing.residue R (FreeAlgebra.lift R val w) = z.1 ∧ ∀ i u, act g (op i) w (c i u) = c i (z.2 i u)}
      one_mem' := ⟨1, by simp⟩
      zero_mem' := ⟨0, by simp⟩
      mul_mem' := fun ⟨w, a, b⟩ ⟨w', a', b'⟩ => ⟨w * w', by simp [a, b, a', b']⟩
      add_mem' := fun ⟨w, a, b⟩ ⟨w', a', b'⟩ => ⟨w + w', by simp [a, b, a', b']⟩
      neg_mem' := fun ⟨w, a, b⟩ => ⟨-w, by simp [a, b]⟩ }
  obtain ⟨_, z, ne, w, rfl, e⟩ := eliminate_list ((IsLocalRing.residue R).comp f) l mo un ((algebraMap L _).comp (g.comp f)) S
    (fun r => ⟨algebraMap R _ (f r), by simp⟩) (fun v j i => ℓ i (a i v j)) (fun v i => r i (τ i v)) (fun r z => funext fun i => Algebra.commutes (g (f r)) (z i))
    (fun _ _ _ _ => funext fun i => (c₁ ..).map (ℓ i)) (fun _ _ _ => funext fun i => ind i _ _ _ (by simp [hℓ, hr]))
    (fun _ _ => funext fun i => (c₃ ..).map (r i)) (fun v => funext fun i => by simp [top]) fun v m j => by
      obtain ⟨s, m, e⟩ := h v m j
      refine ⟨.ι R s, by rw [FreeAlgebra.lift_ι_apply]; exact Ideal.Quotient.eq.2 m, fun i => ?_⟩
      simp only [← LinearMap.comp_apply]
      refine LinearMap.congr_fun (ind i _ _ _ fun x y => ?_)
      by_cases n : j = 0 <;> simp [hc, hℓ, hr, e, n]
  refine ⟨w, (IsLocalRing.residue_ne_zero_iff_isUnit _).1 ne, fun i F z0 x y => ?_⟩
  have : (l.map fun v => (Q v).eval₂ ((algebraMap L (∀ i, Module.End L (T i))).comp (g.comp f)) fun i => r i (τ i v)).prod i =
      r i (l.map fun v => aeval (τ i v) ((Q v).map (g.comp f))).prod := by
    rw [Pi.list_prod_apply, map_list_prod, List.map_map, List.map_map]
    congr 2
    refine funext fun v => (hom_eval₂ _ _ (Pi.evalRingHom (fun i => Module.End L (T i)) i) _).trans ?_
    rw [Function.comp_apply, ← aeval_algHom_apply, aeval_def, eval₂_map]; rfl
  rw [← hc, e]
  simp only [Pi.mul_apply, this]
  generalize (List.prod _ : Module.End L (M₂ i)) = ε at z0 ⊢
  exact LinearMap.congr_fun (ind i _ (F ∘ₗ c i ∘ₗ r i ε) 0 (by simpa [hr, hc] using z0)) _

omit mo un [IsLocalRing R] in
theorem lift_word (op' : ∀ i, κ' → Module.End L (M₁ i)) (val' : κ' → R) (h : ∀ s', ∃ s, val s = val' s' ∧ ∀ i x y, op i s (cr i x y) = cr i (op' i s' x) y) (w') :
    ∃ w, FreeAlgebra.lift R val w = FreeAlgebra.lift R val' w' ∧ ∀ i x y, act g (op i) w (cr i x y) = cr i (act g (op' i) w' x) y := by
  refine FreeAlgebra.induction R κ' (fun r => ⟨algebraMap _ _ r, ?_⟩) (fun s => ?_) ?_ ?_ w'
  · simp
  · obtain ⟨s, h⟩ := h s; exact ⟨.ι R s, by simpa⟩
  · rintro _ _ ⟨w, a, b⟩ ⟨w', a', b'⟩; exact ⟨w * w', by simp [a, b, a', b']⟩
  · rintro _ _ ⟨w, a, b⟩ ⟨w', a', b'⟩; exact ⟨w + w', by simp [a, b, a', b']⟩

end ArtinAllFields.EF.MC.MainConjecturePropagation.Lw
