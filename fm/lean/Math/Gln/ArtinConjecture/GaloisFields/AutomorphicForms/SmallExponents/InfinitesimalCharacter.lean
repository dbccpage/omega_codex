import Gln.Functoriality.SmallRank.Statements.CuspForms.Defs
set_option autoImplicit false
open Matrix Complex
open scoped Classical

namespace ArtinGaloisProofs.e_small
section cap
variable {H : Type} [Group H] {n : ℕ}

theorem exp_map_star (A : Matrix (Fin n) (Fin n) ℂ) :
    ((Matrix.isUnit_exp A).unit : Matrix (Fin n) (Fin n) ℂ).map star = ((Matrix.isUnit_exp (A.map star)).unit : Matrix (Fin n) (Fin n) ℂ) := by
  simp only [IsUnit.unit_spec]
  have h1 : A.map star = Aᴴᵀ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [h1, Matrix.exp_transpose, Matrix.exp_conjTranspose]
  ext i j; simp [Matrix.conjTranspose_apply]

theorem conj_matrix_exp (X : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    RamanujanSelberg.cj n (Matrix.isUnit_exp ((t : ℂ) • X)).unit = (Matrix.isUnit_exp ((t : ℂ) • X.map star)).unit := by
  apply Units.ext
  have : ((t : ℂ) • X).map star = (t : ℂ) • X.map star := by ext i j; simp
  rw [← this, ← exp_map_star]
  rfl

theorem lie_derivative_comp_conj (j : GL (Fin n) ℂ →* H) (X : Matrix (Fin n) (Fin n) ℂ) (φ : H → ℂ) (g : H) :
    RamanujanSelberg.lie (j.comp (RamanujanSelberg.cj n)) X φ g = RamanujanSelberg.lie j (X.map star) φ g := by
  unfold RamanujanSelberg.lie
  congr 1
  funext t
  simp only [MonoidHom.coe_comp, Function.comp_apply, conj_matrix_exp]

theorem lie_star (j : GL (Fin n) ℂ →* H) (X : Matrix (Fin n) (Fin n) ℂ) (φ : H → ℂ) (g : H) :
    RamanujanSelberg.lie j X (star φ) g = star (RamanujanSelberg.lie j X φ g) := by
  unfold RamanujanSelberg.lie
  exact deriv.star

theorem lie_neg (j : GL (Fin n) ℂ →* H) (X : Matrix (Fin n) (Fin n) ℂ) (φ : H → ℂ) (g : H) :
    RamanujanSelberg.lie j (-X) φ g = -RamanujanSelberg.lie j X φ g := by
  unfold RamanujanSelberg.lie
  have : (fun t : ℝ => φ (g * j (Matrix.isUnit_exp ((t : ℂ) • -X)).unit)) =
      fun t : ℝ => (fun s : ℝ => φ (g * j (Matrix.isUnit_exp ((s : ℂ) • X)).unit)) (-t) := by
    funext t
    congr 3
    apply Units.ext
    simp
  rw [this]
  have h2 := deriv_comp_neg (f := fun s : ℝ => φ (g * j (Matrix.isUnit_exp ((s : ℂ) • X)).unit)) (x := (0 : ℝ))
  simpa using h2

theorem conj_conj_generalLinear (h : GL (Fin n) ℂ) : RamanujanSelberg.cj n (RamanujanSelberg.cj n h) = h := by
  apply Units.ext; ext a b; simp [RamanujanSelberg.cj]

theorem dE_star_eq_star_conj (j : GL (Fin n) ℂ →* H) (a b : Fin n) (φ : H → ℂ) (g : H) :
    RamanujanSelberg.elementaryLieDerivative j a b (star φ) g = star (RamanujanSelberg.elementaryLieDerivative (j.comp (RamanujanSelberg.cj n)) a b φ g) := by
  unfold RamanujanSelberg.elementaryLieDerivative
  rw [lie_star, lie_star, lie_derivative_comp_conj, lie_derivative_comp_conj]
  have e1 : (Matrix.single a b (1 : ℂ)).map star = Matrix.single a b 1 := by
    ext c d; by_cases h : a = c ∧ b = d <;> simp [h]
  have e2 : (Matrix.single a b (RCLike.I : ℂ)).map star = -(Matrix.single a b RCLike.I) := by
    ext c d; by_cases h : a = c ∧ b = d <;> simp [h]
  rw [e1, e2, lie_neg]
  simp only [RCLike.I_to_complex, Complex.star_def, map_div₀, map_sub, map_mul, map_neg, Complex.conj_I, map_natCast]
  ring

theorem fold_star (j : GL (Fin n) ℂ →* H) (u : ℂ) (σ : Equiv.Perm (Fin n)) (L : List (Fin n)) (φ : H → ℂ) :
    L.foldr (fun b f x => RamanujanSelberg.elementaryLieDerivative j (σ b) b f x + if σ b = b then (u + ((n : ℂ) - 1) / 2 - b.val) * f x else 0) (star φ) =
    star (L.foldr (fun b f x => RamanujanSelberg.elementaryLieDerivative (j.comp (RamanujanSelberg.cj n)) (σ b) b f x +
      if σ b = b then (star u + ((n : ℂ) - 1) / 2 - b.val) * f x else 0) φ) := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    simp only [List.foldr_cons]
    rw [ih]
    funext x
    rw [dE_star_eq_star_conj]
    simp only [Pi.star_apply]
    split_ifs
    · simp only [Complex.star_def, map_add, map_mul, map_sub, map_div₀, map_natCast, map_one, map_ofNat, Complex.conj_conj]
    · simp

theorem capelli_star (j : GL (Fin n) ℂ →* H) (u : ℂ) (φ : H → ℂ) (g : H) :
    RamanujanSelberg.capelli j u (star φ) g = star (RamanujanSelberg.capelli (j.comp (RamanujanSelberg.cj n)) (star u) φ g) := by
  unfold RamanujanSelberg.capelli
  simp_rw [fold_star]
  simp only [Pi.star_apply, Complex.star_def, map_sum, map_mul, map_intCast]

theorem smooth_star (j : GL (Fin n) ℂ →* H) {φ : H → ℂ} (h : RamanujanSelberg.SmoothAt (j.comp (RamanujanSelberg.cj n)) φ) :
    RamanujanSelberg.SmoothAt j (star φ) := by
  intro g
  obtain ⟨Φ, hΦ, hE⟩ := h g
  let S : ℂ →L[ℝ] ℂ := ((starL' ℝ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ)
  let M : (Fin n → Fin n → ℂ) →L[ℝ] (Fin n → Fin n → ℂ) :=
    ContinuousLinearMap.pi fun a => ContinuousLinearMap.pi fun b =>
      S.comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) b).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin n → ℂ) a))
  have hMa : ∀ x a b, M x a b = star (x a b) := fun x a b => rfl
  refine ⟨fun x => S (Φ (M x)), ?_, fun k => ?_⟩
  · have hM : Set.MapsTo M {x | (Matrix.of x).det ≠ 0} {x | (Matrix.of x).det ≠ 0} := by
      intro x hx
      simp only [Set.mem_setOf_eq] at hx ⊢
      have e : Matrix.of (M x) = (starRingEnd ℂ).mapMatrix (Matrix.of x) := by
        ext a b; simp [hMa]
      rw [e, ← RingHom.map_det]
      simpa using hx
    exact S.contDiff.comp_contDiffOn (hΦ.comp M.contDiff.contDiffOn hM)
  · have e : j k = (j.comp (RamanujanSelberg.cj n)) (RamanujanSelberg.cj n k) := by simp [conj_conj_generalLinear]
    show star (φ (g * j k)) = S (Φ (M k.val))
    rw [e, hE]
    have e2 : (RamanujanSelberg.cj n k).val = M k.val := by
      ext a b; refine Eq.trans ?_ (hMa k.val a b).symm; simp [RamanujanSelberg.cj, Complex.star_def]
    rw [e2]
    rfl

theorem infAt_star (j : GL (Fin n) ℂ →* H) {φ : H → ℂ} {l : Multiset ℂ} (h : RamanujanSelberg.InfAt (j.comp (RamanujanSelberg.cj n)) φ l) :
    RamanujanSelberg.InfAt j (star φ) (l.map star) := by
  refine ⟨by simp [h.1], smooth_star j h.2.1, fun u g => ?_⟩
  rw [capelli_star, h.2.2 (star u) g, Multiset.map_map]
  simp only [Pi.star_apply, Complex.star_def, map_mul, map_multiset_prod, Multiset.map_map, Function.comp_def,
    map_add, Complex.conj_conj]

theorem infAt_star' (j : GL (Fin n) ℂ →* H) {φ : H → ℂ} {l : Multiset ℂ} (h : RamanujanSelberg.InfAt j φ l) :
    RamanujanSelberg.InfAt (j.comp (RamanujanSelberg.cj n)) (star φ) (l.map star) := by
  apply infAt_star
  have e : (j.comp (RamanujanSelberg.cj n)).comp (RamanujanSelberg.cj n) = j := by ext k; simp [conj_conj_generalLinear]
  rwa [e]

theorem infAt_unique (j : GL (Fin n) ℂ →* H) {φ : H → ℂ} {l l' : Multiset ℂ} (h : RamanujanSelberg.InfAt j φ l)
    (h' : RamanujanSelberg.InfAt j φ l') (hφ : φ ≠ 0) : l = l' := by
  obtain ⟨g, hg⟩ : ∃ g, φ g ≠ 0 := by
    by_contra hc; exact hφ (funext fun g => not_not.1 fun h => hc ⟨g, h⟩)
  have hp : ∀ u : ℂ, (l.map (u + ·)).prod = (l'.map (u + ·)).prod := fun u =>
    mul_right_cancel₀ hg ((h.2.2 u g).symm.trans (h'.2.2 u g))
  let p : Multiset ℂ → Polynomial ℂ := fun m => ((m.map Neg.neg).map fun a => Polynomial.X - Polynomial.C a).prod
  have ev : ∀ m : Multiset ℂ, ∀ u, (p m).eval u = (m.map (u + ·)).prod := by
    intro m u; simp [p, Polynomial.eval_multiset_prod, Multiset.map_map]
  have hpp : p l = p l' := Polynomial.funext fun u => by rw [ev, ev, hp]
  have r := congrArg Polynomial.roots hpp
  simp only [p, Polynomial.roots_multiset_prod_X_sub_C] at r
  exact Multiset.map_injective neg_injective r
end cap
end ArtinGaloisProofs.e_small
