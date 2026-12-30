import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.SkewPairs.FormalCurves
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Basic
namespace ArtinSoluble.G.Base
open Matrix Charts TrivSqZeroExt

variable {K ι Z τ : Type} [Field K] [Fintype ι] [DecidableEq ι] [Fintype Z] [DecidableEq Z] {c : ι → ι} {cZ : Z → Z}

def bar : DualNumber K →ₐ[K] DualNumber K := TrivSqZeroExt.map (-LinearMap.id)

@[simp] theorem fst_bar (x : DualNumber K) : (bar x).fst = x.fst := by simp [bar]
@[simp] theorem snd_bar (x : DualNumber K) : (bar x).snd = -x.snd := by simp [bar]
@[simp] theorem bar_bar (x : DualNumber K) : bar (bar x) = x := by ext <;> simp

def Herm (c : ι → ι) (G : Matrix ι ι (DualNumber K)) : Prop := ∀ i j, G (c j) (c i) = -bar (G i j)

theorem Herm.matrixResolventSlope {G : Matrix ι ι (DualNumber K)} (h : Herm c G) (hc : Function.Involutive c) {t : ι → K} (ht : ∀ i, t (c i) = -t i)
    (u : IsUnit (1 + diagonal (fun i => algebraMap K _ (t i)) * G).det) : Herm c (matrixResolventSlope G fun i => algebraMap K _ (t i)) := by
  have e := Sk.slope_swap ((Sk.matrixResolventSlope_eq_iff u).mp rfl)
  generalize hM : ArtinSoluble.G.matrixResolventSlope G _ = M at e ⊢
  have : M = .of fun i j => -bar (M (c j) (c i)) := hM.symm.trans ((Sk.matrixResolventSlope_eq_iff u).mpr (Matrix.ext fun i j => by
    have := congrArg (fun N : Matrix ι ι _ => -bar (N (c j) (c i))) e
    simp only [Matrix.add_apply] at this
    rw [mul_apply, ← hc.bijective.sum_comp, h, map_neg, neg_neg, bar_bar, map_add, neg_add, map_sum, ← Finset.sum_neg_distrib] at this
    rw [← this, Matrix.add_apply, mul_apply]
    refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
    simp only [mul_diagonal, of_apply, h _ _, ht, map_mul, map_neg, bar_bar, AlgHom.commutes]; ring))
  exact fun i j => (congrFun₂ this _ _).trans (by simp [hc _])

theorem dominant_linear [Infinite K] (G : Matrix ι ι K) (a b : τ → ι) (d : τ → τ) (r s : τ → K) (f : MvPolynomial τ K)
    (L : (τ → K) → τ → K) (hL : ∀ x k, L x k = r k * x k + s k * x (d k))
    (h : ∀ v, ∃ t : ι → K, L (fun k => (G * diagonal t * G) (a k) (b k)) = L v ∧
      ∀ x : K, (1 + diagonal (x • t) * G).det ≠ 0 → f.eval (L fun k => matrixResolventSlope G (x • t) (a k) (b k)) = 0) (y) : f.eval (L y) = 0 := by
  obtain ⟨g, hg⟩ : ∃ g : MvPolynomial τ K, ∀ {A : Type} [CommRing A] [Algebra K A] (x : τ → A), g.aeval x = f.aeval fun k => r k • x k + s k • x (d k) :=
    ⟨f.bind₁ fun k => r k • .X k + s k • .X (d k), fun x => by simp [MvPolynomial.aeval_bind₁]⟩
  have hg' : ∀ y, g.eval y = f.eval (L y) := fun y => by rw [funext (hL y)]; exact hg y
  rw [← hg']
  refine Sk.eval_eq_zero_of_curves g (fun k => G (a k) (b k)) (fun v => ?_) y
  obtain ⟨t, h1, h2⟩ := h (-v)
  have := Sk.aeval_curve (fun _ : Unit => G) (fun _ => t) (fun _ => ()) a b g fun x hx => (hg' _).trans (h2 x (hx ()))
  obtain ⟨F, hF⟩ : ∃ F : Matrix ι ι (PowerSeries K), Sk.curve G t =
      G.map PowerSeries.C - (.X : PowerSeries K) • ((G * diagonal t * G).map PowerSeries.C - (.X : PowerSeries K) • F) := by
    have e := eq_sub_of_add_eq ((Sk.matrixResolventSlope_eq_iff (M := Sk.curve G t) (Sk.unit_curve G t)).mp rfl)
    rw [show (diagonal fun i => (.X : PowerSeries K) * .C (t i)) = (.X : PowerSeries K) • (diagonal t).map PowerSeries.C by
      rw [diagonal_map (map_zero _), ← diagonal_smul]; rfl, Matrix.mul_smul, Matrix.smul_mul] at e
    have e' := e
    nth_rw 2 [e] at e'
    simp only [sub_mul, Matrix.smul_mul, Matrix.map_mul] at e' ⊢
    exact ⟨_, e'⟩
  refine ⟨fun k => F (a k) (b k), ?_⟩
  rw [← this, hg, hg]
  refine congrArg (MvPolynomial.aeval · f) (funext fun k => ?_)
  replace h1 := congrArg PowerSeries.C (congrFun h1 k)
  simp only [hL, Pi.neg_apply, map_add, map_mul, map_neg] at h1
  simp only [hF, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, PowerSeries.smul_eq_C_mul]
  linear_combination .X * h1

def blocks : Matrix ι ι (DualNumber K) →+* Matrix (ι ⊕ ι) (ι ⊕ ι) K :=
  .mk' ⟨⟨fun M => fromBlocks (M.map fst) 0 (M.map snd) (M.map fst), by ext (i | i) (j | j) <;> simp [one_apply, apply_ite fst, apply_ite snd]⟩,
    fun M N => by ext (i | i) (j | j) <;> simp [mul_apply, fst_sum, snd_sum, Finset.sum_add_distrib, add_comm]⟩
    fun M N => by ext (i | i) (j | j) <;> simp

def dualMinorCoeffs {A : Type} [CommRing A] (G : Matrix ι ι (DualNumber A)) : Finset ι ⊕ Finset ι → A :=
  Sum.elim (fun J => (pminor G J).fst) fun J => (pminor G J).snd

theorem dominant_dual [Infinite K] (h2 : (2 : K) ≠ 0) (hc : Function.Involutive c) (hZ : Function.Involutive cZ) {e : ι → Z}
    (he : ∀ i, e (c i) = cZ (e i)) {G : Matrix Z Z (DualNumber K)} (hG : Herm cZ G)
    (span : ∀ Y, Herm c Y → ∃ t : Z → K, (∀ z, t (cZ z) = -t z) ∧ (∀ i, t (e i) = 0) ∧ (G * diagonal (fun z => algebraMap K _ (t z)) * G).submatrix e e = Y)
    (g : MvPolynomial (Finset ι ⊕ Finset ι) ℤ)
    (h : ∀ t : Z → K, (∀ z, t (cZ z) = -t z) → (∀ i, t (e i) = 0) → IsUnit (ev (pminor G) fun z => algebraMap K _ (t z)) →
      g.aeval (dualMinorCoeffs ((matrixResolventSlope G fun z => algebraMap K _ (t z)).submatrix e e)) = 0) {H : Matrix ι ι (DualNumber K)} (hH : Herm c H) :
    g.aeval (dualMinorCoeffs H) = 0 := by
  let co : Matrix ι ι (DualNumber K) → Bool × ι × ι → K := fun M k => cond k.1 (M k.2.1 k.2.2).snd (M k.2.1 k.2.2).fst
  obtain ⟨f, hf⟩ : ∃ f : MvPolynomial (Bool × ι × ι) K, ∀ M, f.eval (co M) = g.aeval (dualMinorCoeffs M) := by
    let U : Matrix ι ι (DualNumber (MvPolynomial (Bool × ι × ι) K)) := .of fun i j => inl (.X (false, i, j)) + inr (.X (true, i, j))
    refine ⟨g.eval₂ (Int.castRingHom _) (dualMinorCoeffs U), fun M => ?_⟩
    let q : DualNumber (MvPolynomial (Bool × ι × ι) K) →+* DualNumber K :=
      .mk' ⟨⟨fun x => inl (x.fst.eval (co M)) + inr (x.snd.eval (co M)), by simp⟩, fun _ _ => by ext <;> simp⟩ fun _ _ => by ext <;> simp
    have hq : ∀ x, q x = inl (x.fst.eval (co M)) + inr (x.snd.eval (co M)) := fun _ => rfl
    have : ∀ J, q (pminor U J) = pminor M J := fun J => (q.map_det _).trans (congrArg det (by ext <;> simp [hq, U, co]))
    rw [MvPolynomial.eval₂_comp_left]
    exact congrArg₂ (MvPolynomial.eval₂ · · g) (RingHom.ext_int _ _) (by ext (J | J) <;> simp [dualMinorCoeffs, ← this, hq])
  let L : (Bool × ι × ι → K) → _ := fun x (k : Bool × ι × ι) => 2⁻¹ * x k + cond k.1 2⁻¹ (-2⁻¹) * x (k.1, c k.2.2, c k.2.1)
  have hL : ∀ {M}, Herm c M → L (co M) = co M := fun h => by ext ⟨_ | _, i, j⟩ <;> simp [L, co, h i j] <;> field_simp <;> ring
  have hb : ∀ M : Matrix Z Z (DualNumber K), (fun k : Bool × ι × ι => blocks M (cond k.1 Sum.inr Sum.inl (e k.2.1)) (.inl (e k.2.2))) = co (M.submatrix e e) :=
    fun M => by ext ⟨_ | _, i, j⟩ <;> rfl
  have hd : ∀ t : Z → K, diagonal (Sum.elim t t) = blocks (diagonal fun z => algebraMap K _ (t z)) := fun t => by
    change _ = fromBlocks _ _ _ _
    ext (i | i) (j | j) <;> simp [algebraMap_eq_inl, diagonal_apply, apply_ite fst, apply_ite snd]
  rw [← hf, ← hL hH]
  refine dominant_linear (blocks G) (fun k => cond k.1 Sum.inr Sum.inl (e k.2.1)) (fun k => .inl (e k.2.2)) _ _ _ f L (fun _ _ => rfl) (fun v => ?_) _
  obtain ⟨Y, hY, eY⟩ : ∃ Y, Herm c Y ∧ co Y = L v := ⟨.of fun i j => inl (L v (false, i, j)) + inr (L v (true, i, j)),
    fun i j => by ext <;> simp [L, hc _] <;> ring, by ext ⟨_ | _, i, j⟩ <;> simp [co]⟩
  obtain ⟨t, t1, t2, t3⟩ := span Y hY
  refine ⟨Sum.elim t t, by rw [hd, ← map_mul, ← map_mul, hb, t3, hL hY, eY], fun x hx => ?_⟩
  rw [show x • Sum.elim t t = Sum.elim (x • t) (x • t) by ext (_ | _) <;> rfl] at hx ⊢
  replace t1 : ∀ z, (x • t) (cZ z) = -(x • t) z := by simp [t1]
  have u : IsUnit (1 + diagonal (fun z => algebraMap K _ ((x • t) z)) * G).det := by
    rw [hd, ← map_mul, ← map_one blocks, ← map_add] at hx
    change (fromBlocks _ 0 _ _).det ≠ 0 at hx
    rw [det_fromBlocks_zero₁₂] at hx
    rw [isUnit_iff_isUnit_fst, ← fstHom_apply K, AlgHom.map_det]
    exact (left_ne_zero_of_mul hx).isUnit
  have m := congrArg blocks ((Sk.matrixResolventSlope_eq_iff u).mp rfl)
  rw [map_add, map_mul, map_mul, ← hd] at m
  rw [(Sk.matrixResolventSlope_eq_iff hx.isUnit).mpr m, hb, hL fun i j => by simpa only [submatrix_apply, he] using hG.matrixResolventSlope hZ t1 u _ _, hf]
  exact h _ t1 (by simp [t2]) (by rwa [ev_pminor])

theorem dom_quotient {O : Type} [CommRing O] [IsDomain O] {ζ : O} (hζ : ζ - 1 ≠ 0) {x y : Bool × τ → O} {a b : τ → O}
    (h : Dom (fun o : Option _ => o.elim ζ x) (·.elim ζ y)) (ha : ∀ J, x (true, J) = x (false, J) + (ζ - 1) * a J)
    (hb : ∀ J, y (true, J) = y (false, J) + (ζ - 1) * b J) : Dom (Sum.elim (fun J => x (false, J)) a) (Sum.elim (fun J => y (false, J)) b) := by
  intro g
  obtain ⟨n, f, e⟩ : ∃ (n : ℕ) (f : MvPolynomial (Option (Bool × τ)) ℤ), ∀ (x : Bool × τ → O) (a : τ → O), (∀ J, x (true, J) = x (false, J) + (ζ - 1) * a J) →
      f.aeval (·.elim ζ x) = (ζ - 1) ^ n * g.aeval (Sum.elim (fun J => x (false, J)) a) := by
    induction g using MvPolynomial.induction_on with
    | C r => exact ⟨0, .C r, by simp⟩
    | add g g' i i' =>
      obtain ⟨⟨n, f, e⟩, m, f', e'⟩ := And.intro i i'
      exact ⟨n + m, (.X none - 1) ^ m * f + (.X none - 1) ^ n * f', fun x a h => by simp [e x a h, e' x a h]; ring⟩
    | mul_X g J i =>
      obtain ⟨n, f, e⟩ := i
      rcases J with J | J
      · exact ⟨n, f * .X (some (false, J)), fun x a h => by simp [e x a h]; ring⟩
      · exact ⟨n + 1, f * (.X (some (true, J)) - .X (some (false, J))), fun x a h => by simp [e x a h, h]; ring⟩
  have := h f
  rwa [e x a ha, e y b hb, mul_dvd_mul_iff_left (pow_ne_zero _ hζ)] at this

end ArtinSoluble.G.Base
