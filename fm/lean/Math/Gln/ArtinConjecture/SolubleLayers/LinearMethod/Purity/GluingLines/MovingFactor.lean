import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.GluingLines.PolynomialFunctions
namespace ArtinSoluble.L.Purity₂.GluingLines
open Polynomial Filter
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]

theorem lin_ev (x y : k) : ∀ᶠ u in cofinite, x ≠ 0 ∨ y ≠ 0 → x + u * y ≠ 0 :=
  (eventually_cofinite_ne (-x / y)).mono fun u h => by grind

theorem moving_root [IsAlgClosed k] {a b : V → k} (ha : IsPolynomialOnLines a) (hb : IsPolynomialOnLines b) {w d : V} {s : k} (ne : a (w + s • d) * b w ≠ a w * b (w + s • d))
    {P : k → Prop} (h : ∀ᶠ σ in cofinite, P σ) :
    ∀ᶠ u in cofinite, ∃ σ, P σ ∧ ∃ Q : k[X], ∀ s : k, a (w + s • d) + u * b (w + s • d) = (s - σ) * Q.eval s := by
  classical
  obtain ⟨A, p⟩ := ha w d; obtain ⟨B, q⟩ := hb w d
  obtain ⟨g, A, B, rfl, rfl, c⟩ : ∃ g A' B', A = g * A' ∧ B = g * B' ∧ IsUnit (gcd A' B') := ⟨_, extract_gcd A B⟩
  have p₀ := p 0; have q₀ := q 0
  simp only [zero_smul, add_zero] at p₀ q₀
  simp only [p, q, p₀, q₀, eval_mul] at ne ⊢
  filter_upwards [lin_ev (A.eval s - A.eval 0) (B.eval s - B.eval 0),
    (eventually_all_finite (eventually_cofinite.1 h)).2 fun σ _ => lin_ev (A.eval σ) (B.eval σ)] with u x y
  obtain ⟨σ, r⟩ := IsAlgClosed.exists_root (A + C u * B) fun z => x (by grind) (by
    have e := fun s => congrArg (eval s) (eq_C_of_degree_eq_zero z)
    simp only [eval_add, eval_mul, eval_C] at e
    linear_combination e s - e 0)
  obtain ⟨Q, e⟩ := dvd_iff_isRoot.2 r
  refine ⟨σ, by_contra fun n => y σ n (by simpa using aeval_ne_zero_of_isCoprime ((gcd_isUnit_iff _ _).1 c) σ) (by simpa using r), g * Q, fun s => ?_⟩
  have := congrArg (eval s) e
  simp at this ⊢; linear_combination g.eval s * this

def Plane (F₀ F : V → k) (w d d' : V) (μ₁₁ μ₁₂ μ₂₁ μ₂₂ U₁ U₂ : k) : Prop := ∃ c₀ c₁ c₂ : k, ∀ s s' : k,
  F (w + s • d + s' • d') * ((1 + s * μ₁₁) * (1 + s' * μ₂₂) - s * s' * μ₁₂ * μ₂₁) = F₀ (w + s • d + s' • d') *
    (c₀ * ((1 + s * μ₁₁) * (1 + s' * μ₂₂) - s * s' * μ₁₂ * μ₂₁) + c₁ * s * (U₁ + s' * (μ₂₂ * U₁ - μ₁₂ * U₂)) + c₂ * s' * (U₂ + s * (μ₁₁ * U₂ - μ₂₁ * U₁)))

theorem one_factor [IsAlgClosed k] {F₀ : V → k} {F : k → V → k} {𝒟 : Set V} (lp : IsPolynomialOnLines F₀) (o : F₀ 0 ≠ 0)
    (span : ∀ w, w ∈ AddSubmonoid.closure 𝒟)
    (plane : ∀ w, F₀ w ≠ 0 → ∀ d ∈ 𝒟, ∀ d' ∈ 𝒟, ∃ μ₁₁ μ₁₂ μ₂₁ μ₂₂ U₁ U₂, ∀ᶠ u in cofinite, F u w ≠ 0 ∧ Plane F₀ (F u) w d d' μ₁₁ μ₁₂ μ₂₁ μ₂₂ U₁ U₂)
    {a b : Bool → V → k} (h : ∀ l, IsPolynomialOnLines (a l) ∧ IsPolynomialOnLines (b l) ∧ ∃ w w', a l w * b l w' ≠ a l w' * b l w)
    (fac : ∀ u : k, ∃ H : V → k, IsPolynomialOnLines H ∧ ∀ w, F u w = (a true w + u * b true w) * (a false w + u * b false w) * H w) : False := by
  choose ha hb mv using h
  have nb : ∀ l y, ∀ᶠ w in zariskiGeneralPointFilter k V, b l (w + y) ≠ 0 := fun l y => by
    obtain ⟨w, ne⟩ : ∃ w, b l w ≠ 0 := by by_contra! z; simpa [z] using mv l
    exact ((hb l).shift y).ev (x := w - y) (by simpa)
  have gen : ∀ l y w, a l (w + y) * b l w ≠ a l w * b l (w + y) → ∀ᶠ w in zariskiGeneralPointFilter k V, a l (w + y) * b l w ≠ a l w * b l (w + y) :=
    fun l y w => (((ha l).shift y).mul (hb l)).ev_ne ((ha l).mul ((hb l).shift y))
  have dir : ∀ l, ∃ d ∈ 𝒟, ∃ w, a l (w + (1 : k) • d) * b l w ≠ a l w * b l (w + (1 : k) • d) := fun l => by
    by_contra! z
    have : ∀ y w, a l (w + y) * b l w = a l w * b l (w + y) := fun y => by
      induction span y using AddSubmonoid.closure_induction with
      | mem d hd => simpa using z d hd
      | zero => simp
      | add x y _ _ p q =>
        intro w; by_contra n
        obtain ⟨w, n, m⟩ := ((gen _ _ _ n).and (nb l x)).exists
        rw [← add_assoc] at n
        exact n (mul_left_cancel₀ m (by linear_combination b l w * q (w + x) + b l (w + x + y) * p w))
    obtain ⟨w, w', n⟩ := mv l
    exact n (by simpa using this (w - w') w')
  obtain ⟨d, hd, _, g⟩ := dir true; obtain ⟨d', hd', _, g'⟩ := dir false
  replace g := gen _ _ _ g; replace g' := gen _ _ _ g'
  have free : ∀ w (s : k), a true (w + s • d') * b true w = a true w * b true (w + s • d') := fun w s => by
    by_contra n
    obtain ⟨w, n, n', z⟩ := ((gen _ _ _ n).and (g'.and (lp.ev o))).exists
    obtain ⟨μ, _, _, _, U, _, pl⟩ := plane w z d' hd' d' hd'
    obtain ⟨u, ⟨nz, c₀, c₁, c₂, e⟩, ⟨σ, x, Q, q⟩, σ', x', Q', q'⟩ := (pl.and ((moving_root (ha _) (hb _) n (lp.cofinite z d')).and
      (moving_root (ha _) (hb _) n' (lp.cofinite z d')))).exists
    obtain ⟨H, lH, f⟩ := fac u
    obtain ⟨R, r⟩ := lH w d'; obtain ⟨P, p⟩ := lp w d'
    have cop : ∀ σ : k, F₀ (w + σ • d') ≠ 0 → IsCoprime (X - C σ) P := fun σ x =>
      (irreducible_X_sub_C σ).coprime_iff_not_dvd.2 (by rwa [dvd_iff_isRoot, IsRoot, ← p])
    have dv : (X - C σ) * (X - C σ') ∣ C (c₀ * μ + c₁ * U) * X + C c₀ :=
      ((cop σ x).mul_left (cop σ' x')).dvd_of_dvd_mul_left ⟨Q * Q' * R * (1 + X * C μ), Polynomial.funext fun s => by
        have := e s 0
        simp only [zero_smul, add_zero, f, q, q', r, p] at this
        simp; linear_combination -this⟩
    have := congrArg (eval 0) (eq_zero_of_dvd_of_natDegree_lt dv (natDegree_linear_le.trans_lt (by
      simp [natDegree_mul (X_sub_C_ne_zero σ) (X_sub_C_ne_zero σ')])))
    simp at this
    exact nz (by simpa [this] using e 0 0)
  obtain ⟨w, n, n', z, m⟩ := (g.and (g'.and ((lp.ev o).and (nb true 0)))).exists
  rw [add_zero] at m
  obtain ⟨μ₁₁, μ₁₂, μ₂₁, μ₂₂, U₁, U₂, pl⟩ := plane w z d hd d' hd'
  obtain ⟨u, ⟨nz, c₀, c₁, c₂, e⟩, ⟨σ, ⟨x, xb, x₁, x₂⟩, Q, q⟩, σ', ⟨y, y₁, y₂⟩, Q', q'⟩ := (pl.and ((moving_root (ha _) (hb _) n
    ((lp.cofinite z d).and (((hb _).cofinite m d).and ((lin_ev 1 μ₁₁).and (lin_ev U₂ (μ₁₁ * U₂ - μ₂₁ * U₁)))))).and
    (moving_root (ha _) (hb _) n' ((lp.cofinite z d').and ((lin_ev 1 μ₂₂).and (lin_ev U₁ (μ₂₂ * U₁ - μ₁₂ * U₂))))))).exists
  obtain ⟨H, -, f⟩ := fac u
  have van : ∀ s : k, F u (w + σ • d + s • d') = 0 := fun s => by
    rw [f, show a true (w + σ • d + s • d') + u * b true (w + σ • d + s • d') = 0 from
      mul_left_cancel₀ xb (by linear_combination free (w + σ • d) s + b true (w + σ • d + s • d') * q σ)]; simp
  have c : c₀ ≠ 0 := fun z => nz (by simpa [z] using e 0 0)
  obtain ⟨s, xs, s₀⟩ := ((lp.cofinite x d').and (eventually_cofinite_ne 0)).exists
  have E := fun s s' p q => (mul_eq_zero.1 ((e s s').symm.trans (mul_eq_zero_of_left p _))).resolve_left q
  have e₁ := E σ 0 (van 0) (by simpa using x); have e₂ := E σ s (van s) xs
  have e₃ := E 0 σ' (by simp [f, q']) (by simpa using y)
  have u₁ : U₁ ≠ 0 := fun z => mul_ne_zero c (x₁ (.inl one_ne_zero)) (by linear_combination e₁ - c₁ * σ * z)
  have u₂ : U₂ ≠ 0 := fun z => mul_ne_zero c (y₁ (.inl one_ne_zero)) (by linear_combination e₃ - c₂ * σ' * z)
  have e₄ : μ₁₂ * c₀ + c₂ * U₁ = 0 := mul_left_cancel₀ (mul_ne_zero s₀ (x₂ (.inl u₂)))
    (by linear_combination U₁ * e₂ - (U₁ + s * (μ₂₂ * U₁ - μ₁₂ * U₂)) * e₁)
  exact mul_ne_zero c (y₂ (.inl u₁)) (by linear_combination U₁ * e₃ - σ' * U₂ * e₄)

open Matrix Lin in
theorem exists_plane [Infinite k] {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (M : Matrix n m k) {Y : Submodule k (n → k)}
    {U} (hU : U ∈ Y) {w d d' : Matrix m n k} (ne : (1 + w * M).det ≠ 0) (hw : ∀ ξ ∈ Y, M *ᵥ w *ᵥ ξ ∈ Y)
    (hd : ∃ x e, M *ᵥ x ∈ Y ∧ ∀ ξ ∈ Y, d *ᵥ ξ = (e ⬝ᵥ ξ) • x) (hd' : ∃ x e, M *ᵥ x ∈ Y ∧ ∀ ξ ∈ Y, d' *ᵥ ξ = (e ⬝ᵥ ξ) • x) :
    ∃ μ₁₁ μ₁₂ μ₂₁ μ₂₂ U₁ U₂, ∀ (c : k) (v : m → k), Plane (fun w : Matrix m n k => (1 + w * M).det)
      (fun w => c * (1 + w * (M + vecMulVec U v)).det) w d d' μ₁₁ μ₁₂ μ₂₁ μ₂₂ U₁ U₂ := by
  have sol : ∀ z ∈ Y, ∃ y ∈ Y, (1 + M * w) *ᵥ y = z := fun z hz => by
    have inj := mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (det_one_add_mul_comm w M ▸ ne).isUnit)
    obtain ⟨y, e⟩ := LinearMap.surjective_of_injective (f := (1 + M * w).mulVecLin.restrict (p := Y) (q := Y) fun ξ h => by
      simpa [add_mulVec] using Y.add_mem h (hw ξ h)) (fun x y e => Subtype.ext (inj (congrArg Subtype.val e))) ⟨z, hz⟩
    exact ⟨y, y.2, congrArg Subtype.val e⟩
  obtain ⟨x, e, hx, p⟩ := hd; obtain ⟨x', e', hx', p'⟩ := hd'
  obtain ⟨z, hz, r⟩ := sol _ hU; obtain ⟨y, hy, q⟩ := sol _ hx; obtain ⟨y', hy', q'⟩ := sol _ hx'
  refine ⟨e ⬝ᵥ y, e ⬝ᵥ y', e' ⬝ᵥ y, e' ⬝ᵥ y', e ⬝ᵥ z, e' ⬝ᵥ z, fun c v =>
    ⟨c * (1 + v ⬝ᵥ w *ᵥ z), c * (v ⬝ᵥ x - v ⬝ᵥ w *ᵥ y), c * (v ⬝ᵥ x' - v ⬝ᵥ w *ᵥ y'), fun s s' => ?_⟩⟩
  generalize h₀ : (1 + s * e ⬝ᵥ y) * _ - _ = D, h₁ : e ⬝ᵥ z + s' * _ = Z, h₂ : e' ⬝ᵥ z + s * _ = Z', hW : w + s • d + s' • d' = W
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = D • z - (s * Z) • y - (s' * Z') • y' := ⟨_, rfl⟩
  have mem : ξ ∈ Y := hξ ▸ Y.sub_mem (Y.sub_mem (Y.smul_mem _ hz) (Y.smul_mem _ hy)) (Y.smul_mem _ hy')
  have a : e ⬝ᵥ ξ = Z := by simp [hξ, ← h₀, ← h₁, ← h₂]; ring
  have a' : e' ⬝ᵥ ξ = Z' := by simp [hξ, ← h₀, ← h₁, ← h₂]; ring
  have b : W *ᵥ ξ = w *ᵥ ξ + s • Z • x + s' • Z' • x' := by simp only [← hW, add_mulVec, smul_mulVec, p ξ mem, p' ξ mem, a, a']
  have key : (1 + M * W) *ᵥ ξ = D • U := by
    have : (1 + M * w) *ᵥ ξ = D • U - (s * Z) • M *ᵥ x - (s' * Z') • M *ᵥ x' := by simp only [hξ, mulVec_sub, mulVec_smul, r, q, q']
    simp only [add_mulVec, ← mulVec_mulVec, b, mulVec_add, mulVec_smul] at this ⊢
    linear_combination (norm := module) this
  have af := (isForm_det (0 : Matrix n n k) (1 : Matrix n n k) (1 : Matrix n n k)).affine (1 + M * W) U (v ᵥ* W) D
  simp only [zero_add, Matrix.one_mul, Matrix.mul_one] at af
  rw [← smul_vecMulVec, ← key, ← mul_vecMulVec, ← mul_one_add, det_mul, vecMulVec_eq Unit ξ, det_one_add_replicateCol_mul_replicateRow,
    ← dotProduct_mulVec, b, hξ] at af
  simp only [det_one_add_mul_comm W, Matrix.add_mul, vecMulVec_mul, ← add_assoc]
  simp only [mulVec_sub, mulVec_smul, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul] at af
  linear_combination -c * af

end ArtinSoluble.L.Purity₂.GluingLines
