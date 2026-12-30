import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Characters

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries
open scoped Matrix

theorem c1_clear {Λ F : Type} [CommRing Λ] [IsDomain Λ] [Field F] [Algebra Λ F] [IsFractionRing Λ F] {r : ℕ} (u : Matrix (Fin r) (Fin r) F) :
    ∃ (s : F) (a : Matrix (Fin r) (Fin r) Λ), s ≠ 0 ∧ a.map (algebraMap Λ F) = s • u := by
  obtain ⟨s, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors Λ) (fun q : Fin r × Fin r => u q.1 q.2)
  choose a ha using h
  refine ⟨algebraMap Λ F s, fun i j => a (i, j), IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.2, ?_⟩
  ext i j
  exact (ha (i, j)).trans (Algebra.smul_def _ _)

theorem c1_mul {R : Type} [CommRing R] {r : ℕ} (P a b : Matrix (Fin r) (Fin r) R) :
    P * a * P.adjugate * (P * b * P.adjugate) = P.det • (P * (a * b) * P.adjugate) := by
  have : P * a * P.adjugate * (P * b * P.adjugate) = P * a * (P.adjugate * P) * b * P.adjugate := by simp only [mul_assoc]
  rw [this, Matrix.adjugate_mul]; simp only [mul_assoc, Matrix.mul_smul, Matrix.smul_mul, mul_one]

theorem c1_off {R : Type} [CommRing R] [IsDomain R] {r : ℕ} {P a b : Matrix (Fin r) (Fin r) R} (h : P.det ≠ 0)
    (ha : (P * a * P.adjugate).IsDiag) (hb : (P * b * P.adjugate).IsDiag) : a * b = b * a := by
  have e : P * a * P.adjugate * (P * b * P.adjugate) = P * b * P.adjugate * (P * a * P.adjugate) := by
    rw [← ha.diagonal_diag, ← hb.diagonal_diag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    simp only [mul_comm]
  rw [c1_mul, c1_mul] at e
  have k : ∀ x : Matrix (Fin r) (Fin r) R, P.adjugate * (P.det • (P * x * P.adjugate)) * P = (P.det * P.det * P.det) • x := fun x => by
    have : P.adjugate * (P * x * P.adjugate) * P = (P.adjugate * P) * x * (P.adjugate * P) := by simp only [mul_assoc]
    rw [Matrix.mul_smul, Matrix.smul_mul, this, Matrix.adjugate_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul, smul_smul, mul_assoc]
  have e2 := congrArg (fun y => P.adjugate * y * P) e
  simp only [k] at e2
  exact smul_right_injective _ (mul_ne_zero (mul_ne_zero h h) h) e2

theorem c1_row {R : Type} [CommRing R] [IsDomain R] {r : ℕ} {P b : Matrix (Fin r) (Fin r) R} (h : P.det ≠ 0) {i j : Fin r} {c : R} (hc : c ≠ 0)
    (e : Matrix.single i j c * (P * b * P.adjugate) = P * b * P.adjugate * Matrix.single i j c) (k l : Fin r) :
    (P * b) j k * P j l = (P * b) j l * P j k := by
  set B := P * b * P.adjugate with hB
  have o : ∀ m, m ≠ j → B j m = 0 := fun m hm => by
    have := congrFun (congrFun e i) m
    rw [Matrix.single_mul_apply_same, Matrix.mul_single_apply_of_ne _ _ _ _ _ hm] at this
    exact (mul_eq_zero.1 this).resolve_left hc
  have q : ∀ m, P.det * (P * b) j m = B j j * P j m := fun m => by
    have : B * P = P.det • (P * b) := by rw [hB, mul_assoc, Matrix.adjugate_mul]; simp
    have := congrFun (congrFun this j) m
    rw [Matrix.mul_apply, Finset.sum_eq_single j (fun n _ hn => by rw [o n hn, zero_mul]) (by simp)] at this
    exact this.symm
  apply mul_left_cancel₀ h
  rw [← mul_assoc, ← mul_assoc, q, q]; ring

theorem c1_leaf {C : Type} [Field C] {r : ℕ} (K : DichotomyData C r) {A : Submodule K.F (Matrix (Fin r) (Fin r) K.F)} (sa : K.IsEventuallyStableMatrixSpace A)
    {a a' b : Matrix (Fin r) (Fin r) K.Λ} (ha : a.map (algebraMap _ K.F) ∈ A) (ha' : a'.map (algebraMap _ K.F) ∈ A)
    (hb : ∀ x : Matrix (Fin r) (Fin r) K.Λ, x.map (algebraMap _ K.F) ∈ A → x * b = b * x) {ζ γ P z} (L : K.IsLineWithRows ζ γ P z) {m n : Fin r}
    (hd : K.ev ζ ((a * a' - a' * a) m n) ≠ 0) : ∃ j, ∃ c : C, K.y ζ (z j) ᵥ* b.map (K.ev ζ) = c • K.y ζ (z j) := by
  have mm : ∀ x y : Matrix (Fin r) (Fin r) K.Λ, (x * y).map γ = x.map γ * y.map γ := fun x y => Matrix.map_mul (f := γ)
  have : ∃ x : Matrix (Fin r) (Fin r) K.Λ, x.map (algebraMap _ K.F) ∈ A ∧ ¬ (P * x.map γ * P.adjugate).IsDiag := by
    by_contra hn
    push Not at hn
    have e := c1_off L.det (hn a ha) (hn a' ha')
    rw [← mm, ← mm] at e
    have := congrFun (congrFun e m) n
    simp only [Matrix.map_apply] at this
    apply hd
    rw [← L.at0.1, Matrix.sub_apply, map_sub, this, sub_self, map_zero]
  obtain ⟨x, hx, hn⟩ := this
  simp only [Matrix.IsDiag, Pairwise, not_forall] at hn
  obtain ⟨i, j, ij, hn⟩ := hn
  obtain ⟨c, c0, hs⟩ := L.sa A sa _ rfl _ ⟨x, hx, rfl⟩ i j ij
  have e := Submodule.span_induction (p := fun w _ => w * (P * b.map γ * P.adjugate) = P * b.map γ * P.adjugate * w)
    (by rintro _ ⟨w, hw, rfl⟩; rw [c1_mul, c1_mul, ← mm, ← mm, hb w hw]) (by simp)
    (fun u v _ _ hu hv => by rw [add_mul, mul_add, hu, hv]) (fun t u _ hu => by rw [smul_mul_assoc, mul_smul_comm, hu]) hs
  have q := c1_row L.det (mul_ne_zero c0 hn) e
  have w : ∀ k, constantCoeff ((P * b.map γ) j k) = (K.y ζ (z j) ᵥ* b.map (K.ev ζ)) k := fun k => by
    simp only [Matrix.mul_apply, map_sum, map_mul, Matrix.vecMul, dotProduct, Matrix.map_apply, ← coeff_zero_eq_constantCoeff_apply, L.at0.1, L.at0.2]
  refine ⟨j, ?_⟩
  by_cases y0 : K.y ζ (z j) = 0
  · exact ⟨0, by simp [y0]⟩
  obtain ⟨l, hl⟩ := Function.ne_iff.1 y0
  refine ⟨(K.y ζ (z j) ᵥ* b.map (K.ev ζ)) l / K.y ζ (z j) l, funext fun k => ?_⟩
  have := congrArg constantCoeff (q k l)
  rw [map_mul, map_mul, w, w, ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, L.at0.2, L.at0.2] at this
  have hl' : K.y ζ (z j) l ≠ 0 := hl
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hl', this]

theorem c1_of (c0 : C0) : C1 := by
  rintro C _ _ r K ok A sa ⟨u, hu, u', hu', ne⟩ v v' hv
  obtain ⟨s, a, s0, ea⟩ := c1_clear (Λ := K.Λ) u
  obtain ⟨s', a', s0', ea'⟩ := c1_clear (Λ := K.Λ) u'
  obtain ⟨t, b, t0, eb⟩ := c1_clear (Λ := K.Λ) v
  obtain ⟨t', b', t0', eb'⟩ := c1_clear (Λ := K.Λ) v'
  have inj := Matrix.map_injective (m := Fin r) (n := Fin r) (IsFractionRing.injective K.Λ K.F)
  have back : ∀ {x y : Matrix (Fin r) (Fin r) K.Λ} {f g : K.F} {X Y}, f ≠ 0 → g ≠ 0 → x.map (algebraMap _ K.F) = f • X → y.map (algebraMap _ K.F) = g • Y →
      (x * y = y * x ↔ X * Y = Y * X) := fun {x y f g X Y} f0 g0 hx hy => by
    rw [← inj.eq_iff]
    simp only [Matrix.map_mul, hx, hy, smul_mul_smul_comm, mul_comm g f]
    exact (smul_right_injective _ (mul_ne_zero f0 g0)).eq_iff
  have nd : a * a' - a' * a ≠ 0 := fun h => ne ((back s0 s0' ea ea').1 (sub_eq_zero.1 h))
  obtain ⟨m, hm⟩ := Function.ne_iff.1 nd
  obtain ⟨n, hn⟩ := Function.ne_iff.1 hm
  obtain ⟨δ, δ0, hδ⟩ := ok.le
  have key : ∀ ζ, K.ev ζ δ ≠ 0 → K.ev ζ ((a * a' - a' * a) m n) ≠ 0 → ∀ x : Matrix (Fin r) (Fin r) K.Λ,
      (∀ w : Matrix (Fin r) (Fin r) K.Λ, w.map (algebraMap _ K.F) ∈ A → w * x = x * w) → ∃ c : C, ∀ z, K.y ζ z ᵥ* x.map (K.ev ζ) = c • K.y ζ z := fun ζ h1 h2 x hx => by
    refine c0 C r K ok ζ _ (frequently_iff.2 fun {S} hS => ?_)
    obtain ⟨γ, P, z, L, hz⟩ := (hδ ζ h1).2 S hS
    obtain ⟨j, hj⟩ := c1_leaf K sa (ea ▸ A.smul_mem s hu) (ea' ▸ A.smul_mem s' hu') hx L h2
    exact ⟨z j, hz j, hj⟩
  refine (back t0 t0' eb eb').1 (sub_eq_zero.1 (Matrix.ext fun i k => ?_))
  have := ok.van (fun i => δ * (a * a' - a' * a) m n * (b * b' - b' * b) i k) fun ζ z => by
    have e : K.y ζ z ⬝ᵥ (K.ev ζ ∘ fun i => δ * (a * a' - a' * a) m n * (b * b' - b' * b) i k) =
        K.ev ζ δ * K.ev ζ ((a * a' - a' * a) m n) * (K.y ζ z ᵥ* (b * b' - b' * b).map (K.ev ζ)) k := by
      simp only [Matrix.vecMul, dotProduct, Function.comp, map_mul, Matrix.map_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e]
    by_cases h1 : K.ev ζ δ = 0
    · simp [h1]
    by_cases h2 : K.ev ζ ((a * a' - a' * a) m n) = 0
    · rw [h2]; simp
    obtain ⟨c, hc⟩ := key ζ h1 h2 b fun w hw => (back one_ne_zero t0 (one_smul _ _).symm eb).2 (hv _ hw).1
    obtain ⟨c', hc'⟩ := key ζ h1 h2 b' fun w hw => (back one_ne_zero t0' (one_smul _ _).symm eb').2 (hv _ hw).2
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul, Matrix.vecMul_sub, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul,
      hc, hc', Matrix.smul_vecMul, Matrix.smul_vecMul, hc, hc', smul_comm, sub_self]
    simp
  exact (mul_eq_zero.1 (congrFun this i)).resolve_left (mul_ne_zero δ0 hn)
end ProPGrothendieck.HyperbolicCurves
