import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.RealTowers
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy.GaloisApproximation
open ArtinSoluble ArtinSoluble.L Gal ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

section

variable {m : ℕ} {R : Type} [CommRing R] {𝔫 I I' : Ideal R}

private abbrev red (J : Ideal R) : Mat m R →+* Mat m (R ⧸ J) := (Ideal.Quotient.mk J).mapMatrix

private theorem red_eq_zero {J : Ideal R} {a : Mat m R} : red J a = 0 ↔ ∀ i k, a i k ∈ J := by
  simp [← Matrix.ext_iff, Ideal.Quotient.eq_zero_iff_mem]

private theorem red_eq {J : Ideal R} {a b : Mat m R} : red J a = red J b ↔ ∀ i k, (a - b) i k ∈ J := by
  rw [← sub_eq_zero, ← map_sub, red_eq_zero]

private theorem red_le {J J' : Ideal R} (h : J ≤ J') {a b : Mat m R} (e : red J a = red J b) : red J' a = red J' b :=
  red_eq.2 fun i k => h (red_eq.1 e i k)

private theorem mem_smul_top {J : Ideal R} {a : Mat m R} : a ∈ J • (⊤ : Submodule R (Mat m R)) ↔ ∀ i k, a i k ∈ J := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine Submodule.smul_induction_on h (fun r hr x _ i k => ?_) (fun x y hx hy i k => ?_)
    · simpa using J.mul_mem_right (x i k) hr
    · simpa using J.add_mem (hx i k) (hy i k)
  · rw [Matrix.matrix_eq_sum_single a]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun k _ => ?_
    have e : Matrix.single i k (a i k) = a i k • Matrix.single i k (1 : R) := by simp
    rw [e]
    exact Submodule.smul_mem_smul (h i k) trivial

private theorem cong_red {J : Ideal R} {a b : Mat m R} (h : Cong (J • ⊤) a b) : red J a = red J b := by
  obtain ⟨e, he, rfl⟩ := h
  simp [red_eq_zero.2 (mem_smul_top.1 he), map_mul, map_add]

private theorem cong_of_eq {J : Ideal R} {a b w : Mat m R} (e : a = w * b) (h : red J w = 1) : Cong (J • ⊤) a b := by
  refine ⟨w - 1, mem_smul_top.2 (red_eq.1 (h.trans (map_one _).symm)), ?_⟩
  rw [e, add_sub_cancel]

private theorem cong_one {J : Ideal R} {a : Mat m R} (h : red J a = 1) : Cong (J • ⊤) a 1 :=
  cong_of_eq (mul_one a).symm h

private theorem red_mul_small (h𝔫 : 𝔫 * I ≤ I') {a b : Mat m R} (ha : red 𝔫 a = 0) (hb : red I b = 0) :
    red I' a * red I' b = 0 ∧ red I' b * red I' a = 0 := by
  rw [← map_mul, ← map_mul, red_eq_zero, red_eq_zero]
  refine ⟨fun i k => ?_, fun i k => ?_⟩ <;> rw [Matrix.mul_apply] <;> refine I'.sum_mem fun l _ => ?_
  · exact h𝔫 (Ideal.mul_mem_mul (red_eq_zero.1 ha _ _) (red_eq_zero.1 hb _ _))
  · rw [mul_comm]
    exact h𝔫 (Ideal.mul_mem_mul (red_eq_zero.1 ha _ _) (red_eq_zero.1 hb _ _))

private theorem red_absorb (h𝔫 : 𝔫 * I ≤ I') {a b : Mat m R} (ha : red 𝔫 a = 1) (hb : red I b = 0) :
    red I' a * red I' b = red I' b ∧ red I' b * red I' a = red I' b := by
  obtain ⟨h₁, h₂⟩ := red_mul_small (a := a - 1) h𝔫 (by rw [map_sub, ha, map_one, sub_self]) hb
  rw [map_sub, map_one] at h₁ h₂
  exact ⟨sub_eq_zero.1 (by rw [← h₁]; noncomm_ring), sub_eq_zero.1 (by rw [← h₂]; noncomm_ring)⟩

private theorem red_sq (hI𝔫 : I ≤ 𝔫) (h𝔫 : 𝔫 * I ≤ I') {a b : Mat m R} (ha : red I a = 0) (hb : red I b = 0) :
    red I' a * red I' b = 0 :=
  (red_mul_small h𝔫 (red_eq_zero.2 fun i k => hI𝔫 (red_eq_zero.1 ha i k)) hb).1

private theorem one_add_pow_sq {S : Type*} [Ring S] {a : S} (h : a * a = 0) (k : ℕ) : (1 + a) ^ k = 1 + k • a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, succ_nsmul, add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, h, smul_zero, add_zero]
    abel

private theorem red_transpose {J : Ideal R} (a : Mat m R) : red J a.transpose = (red J a).transpose := by
  simp [Matrix.transpose_map]

private theorem two_cancel (two : IsUnit (2 : R)) {a : Mat m (R ⧸ I')} (h : 2 • a = 0) : a = 0 := by
  have u : IsUnit (2 : R ⧸ I') := by simpa [map_ofNat] using two.map (Ideal.Quotient.mk I')
  ext i k
  have := congr_fun (congr_fun h i) k
  simpa [two_nsmul, ← two_mul, u.mul_right_eq_zero] using this

private abbrev fix₁ (f : R) (a : Mat m R) : Mat m R := f • a + (1 - f) • (1 : Mat m R)

private theorem fix₁_mul {f : R} (hf : f * f = f) (a b : Mat m R) : fix₁ f a * fix₁ f b = fix₁ f (a * b) := by
  have h₁ : f * (1 - f) = 0 := by linear_combination -hf
  have h₂ : (1 - f) * (1 - f) = 1 - f := by linear_combination hf
  simp only [fix₁, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add, smul_smul, hf, h₁, h₂,
    mul_comm (1 - f) f, zero_smul, add_zero, zero_add]

private theorem fix₁_isUnit {f k : R} (hf : f * f = f) {a : Mat m R} (hk : a.det * k = f) : IsUnit (fix₁ f a) := by
  refine (Matrix.isUnit_iff_isUnit_det _).2 ?_
  refine IsUnit.of_mul_eq_one ((fix₁ f (k • a.adjugate)).det) ?_
  rw [← Matrix.det_mul, fix₁_mul hf, mul_smul_comm, Matrix.mul_adjugate, smul_smul, mul_comm k, hk]
  have : fix₁ f (f • (1 : Mat m R)) = 1 := by
    rw [fix₁, smul_smul, hf, ← add_smul, add_sub_cancel, one_smul]
  rw [this, Matrix.det_one]

private theorem red_fix₁ {f : R} (hf : ∀ r ∈ I, (1 - f) * r ∈ I') {a : Mat m R} (ha : red I a = 1) :
    red I' (fix₁ f a) = red I' a := by
  refine red_eq.2 fun i k => ?_
  have e : fix₁ f a - a = (1 - f) • (1 - a) := by simp only [fix₁, smul_sub, sub_smul, one_smul]; abel
  rw [e, Matrix.smul_apply, smul_eq_mul]
  exact hf _ (red_eq.1 ((map_one _).trans ha.symm) i k)

end

theorem polar_mid {D : Setting p} {n : ℕ} {R : Type} [CommRing R] {𝔫 I I' : Ideal R} (hI : I' ≤ I) (hI𝔫 : I ≤ 𝔫) (h𝔫 : 𝔫 * I ≤ I') (two : IsUnit (2 : R))
    {x x' : 𝔾 p → Mat n R} (res : ∀ g ∈ D.k, ∀ i k, (x g - 1) i k ∈ 𝔫)
    (pol : ∀ g ∈ D.k, Cong (I • ⊤) (x (complexConjugation p * g * complexConjugation p) * (x g).transpose) 1)
    (lift : ∀ g ∈ D.k, Cong (I • ⊤) (x' g) (x g)) (cont' : IsLocallyConstant fun g : D.k => x' g)
    (mul' : ∀ g ∈ D.k, ∀ h ∈ D.k, Cong (I' • ⊤) (x' (g * h)) (x' g * x' h)) :
    ∃ x'' : 𝔾 p → Mat n R, IsLocallyConstant (fun g : D.k => x'' g) ∧ (∀ g ∈ D.k, Cong (I • ⊤) (x'' g) (x g)) ∧
      (∀ g ∈ D.k, ∀ h ∈ D.k, Cong (I' • ⊤) (x'' (g * h)) (x'' g * x'' h)) ∧
      (∀ g ∈ D.k, Cong (I' • ⊤) (x'' (complexConjugation p * g * complexConjugation p) * (x'' g).transpose) 1) ∧
      ∀ g ∈ D.k, Cong (I' • ⊤) (x' g) 1 → Cong (I' • ⊤) (x' (complexConjugation p * g * complexConjugation p)) 1 → Cong (I' • ⊤) (x'' g) 1 := by
  set c := complexConjugation p with hc
  let τ : 𝔾 p → 𝔾 p := fun g => c * g * c
  have hτk : ∀ g ∈ D.k, τ g ∈ D.k := fun g hg => by
    have h := D.galois_k.conj_mem c D.c_mem g hg
    rwa [inv_eq_of_mul_eq_one_right (complexConjugation_sq₂ (p := p))] at h
  have hττ : ∀ g, τ (τ g) = g := fun g => by
    simp only [τ, hc, ← mul_assoc, complexConjugation_sq₂, one_mul]
    rw [mul_assoc, complexConjugation_sq₂, mul_one]
  have hτmul : ∀ g h, τ (g * h) = τ g * τ h := fun g h => by
    have : complexConjugation p * g * complexConjugation p * (complexConjugation p * h * complexConjugation p) = complexConjugation p * g * (complexConjugation p * complexConjugation p) * h * complexConjugation p := by group
    simp only [τ, hc]
    rw [this, complexConjugation_sq₂, mul_one]
    simp only [mul_assoc]
  have x'n : ∀ g ∈ D.k, red 𝔫 (x' g) = 1 := fun g hg =>
    (red_le hI𝔫 (cong_red (lift g hg))).trans ((red_eq.2 (res g hg)).trans (map_one _))
  have x'nT : ∀ g ∈ D.k, red 𝔫 (x' g).transpose = 1 := fun g hg => by rw [red_transpose, x'n g hg, Matrix.transpose_one]
  obtain ⟨e₁, he₁, x'one⟩ := mul' 1 (one_mem _) 1 (one_mem _)
  rw [one_mul] at x'one
  obtain ⟨f, hf, hfI, hdet⟩ : ∃ f : R, f * f = f ∧ (∀ r ∈ I, (1 - f) * r ∈ I') ∧ ∀ g ∈ D.k, ∃ k, (x' g).det * k = f := by
    have hd := congrArg Matrix.det x'one
    rw [Matrix.det_mul, Matrix.det_mul] at hd
    refine ⟨(1 + e₁).det * (x' 1).det, ?_, fun r hr => h𝔫 (Ideal.mul_mem_mul ?_ hr), fun g hg => ?_⟩
    · linear_combination (-(1 + e₁).det) * hd
    · have he : red 𝔫 (1 + e₁) = 1 := (red_eq.2 fun i k => hI𝔫 (hI (by simpa using mem_smul_top.1 he₁ i k))).trans (map_one _)
      rw [← Ideal.Quotient.mk_eq_mk_iff_sub_mem, map_one, map_mul, RingHom.map_det, RingHom.map_det, he, x'n 1 (one_mem _),
        Matrix.det_one, mul_one]
    · obtain ⟨e₂, -, h₂⟩ := mul' g hg g⁻¹ (inv_mem hg)
      rw [mul_inv_cancel] at h₂
      refine ⟨(1 + e₁).det * (1 + e₂).det * (x' g⁻¹).det, ?_⟩
      rw [h₂, Matrix.det_mul, Matrix.det_mul]
      ring
  let U : 𝔾 p → Mat n R := fun g => fix₁ f (x' g)
  have hU : ∀ g ∈ D.k, IsUnit (U g) := fun g hg => (hdet g hg).elim fun k hk => fix₁_isUnit hf hk
  have Un : ∀ g ∈ D.k, red 𝔫 (U g) = 1 := fun g hg => by
    rw [← map_one (red (m := n) 𝔫)]
    refine red_eq.2 fun i k => ?_
    have e : U g - 1 = f • (x' g - 1) := by simp only [U, fix₁, smul_sub, sub_smul, one_smul]; abel
    rw [e, Matrix.smul_apply, smul_eq_mul]
    exact 𝔫.mul_mem_left f (red_eq.1 ((x'n g hg).trans (map_one _).symm) i k)
  let Q : 𝔾 p → Mat n R := fun g => x' g * (x' (τ g)).transpose
  let q : 𝔾 p → Mat n (R ⧸ I') := fun g => red I' (Q g - 1)
  have QI : ∀ g ∈ D.k, red I (Q g) = 1 := fun g hg => by
    have h := cong_red (pol g hg)
    rw [map_mul, map_one, red_transpose, ← cong_red (lift _ (hτk g hg)), ← cong_red (lift g hg), ← red_transpose, ← map_mul] at h
    have e : Q g = (x' (τ g) * (x' g).transpose).transpose := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [e, red_transpose, h, Matrix.transpose_one]
  have QI0 : ∀ g ∈ D.k, red I (Q g - 1) = 0 := fun g hg => by rw [map_sub, QI g hg, map_one, sub_self]
  have Qq : ∀ g, red I' (Q g) = 1 + q g := fun g => by simp only [q, map_sub, map_one, add_sub_cancel]
  have qq : ∀ g ∈ D.k, ∀ h ∈ D.k, q g * q h = 0 := fun g hg h hh => red_sq hI𝔫 h𝔫 (QI0 g hg) (QI0 h hh)
  have qmul : ∀ g ∈ D.k, ∀ h ∈ D.k, q (g * h) = q g + q h := fun g hg h hh => by
    have e : red I' (Q (g * h)) = red I' (x' g) * red I' (Q h) * red I' (x' (τ g)).transpose := by
      simp only [Q]
      rw [map_mul, red_transpose, hτmul, cong_red (mul' g hg h hh), cong_red (mul' _ (hτk g hg) _ (hτk h hh)),
        ← red_transpose, Matrix.transpose_mul, map_mul, map_mul, map_mul]
      noncomm_ring
    rw [Qq, Qq, mul_add, mul_one, (red_absorb h𝔫 (x'n g hg) (QI0 h hh)).1, add_mul,
      (red_absorb h𝔫 (x'nT _ (hτk g hg)) (QI0 h hh)).2, ← map_mul, Qq g] at e
    exact add_left_cancel (e.trans (add_assoc _ _ _))
  have q1 : q 1 = 0 := by simpa using qmul 1 (one_mem _) 1 (one_mem _)
  have qpow : ∀ g ∈ D.k, ∀ k : ℕ, q (g ^ k) = k • q g := fun g hg k => by
    induction k with
    | zero => simpa using q1
    | succ k ih => rw [pow_succ, qmul _ (pow_mem hg k) g hg, ih, succ_nsmul]
  have qτ : ∀ g, q (τ g) = (q g).transpose := fun g => by
    simp only [q, Q, ← red_transpose, hττ, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hτc : Continuous fun g : D.k => (⟨τ g, hτk g g.2⟩ : D.k) :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  have contP : IsLocallyConstant fun g : D.k => (x' g, x' (τ g)) := cont'.prodMk (cont'.comp_continuous hτc)
  have ord : ∀ g ∈ D.k, ∃ t : ℕ, (2 * t + 1) • q g = 0 := fun g hg => by
    have hfin : (Set.range fun h : D.k => q h).Finite :=
      (contP.comp fun z : Mat n R × Mat n R => red I' (z.1 * z.2.transpose - 1)).range_finite
    obtain ⟨a, -, b, -, ne, eq⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo
      (f := fun k : ℕ => q (g ^ k)) (fun k _ => Set.mem_range_self (⟨g ^ k, pow_mem hg k⟩ : D.k)) hfin
    wlog lt : a < b generalizing a b
    · exact this b a ne.symm eq.symm (lt_of_le_of_ne (not_lt.1 lt) ne.symm)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt lt
    rw [qpow g hg, qpow g hg, add_assoc, add_nsmul] at eq
    have h0 : (d + 1) • q g = 0 := by simpa using eq.symm
    clear eq ne lt
    induction hd : d + 1 using Nat.strong_induction_on generalizing d with
    | _ k ih =>
      subst hd
      rcases Nat.even_or_odd' (d + 1) with ⟨j, hj | hj⟩
      · obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        rw [hj, mul_smul] at h0
        exact ih (j + 1) (by omega) j (two_cancel two h0) rfl
      · exact ⟨j, hj ▸ h0⟩
  classical
  let t : Mat n (R ⧸ I') → ℕ := fun z => if h : ∃ t : ℕ, (2 * t + 1) • z = 0 then h.choose else 0
  let G : 𝔾 p → Mat n R := fun g => (U g * (U (τ g)).transpose) ^ t (q g)
  let s : 𝔾 p → Mat n (R ⧸ I') := fun g => t (q g) • q g
  have hs : ∀ g ∈ D.k, 2 • s g + q g = 0 := fun g hg => by
    have h := (ord g hg).choose_spec
    rw [add_nsmul, one_nsmul, mul_smul] at h
    simp only [s, t, dif_pos (ord g hg)]
    exact h
  have PQ : ∀ g, U g * (U (τ g)).transpose = fix₁ f (Q g) := fun g => by
    have e : (U (τ g)).transpose = fix₁ f (x' (τ g)).transpose := by simp [U, fix₁]
    rw [e, fix₁_mul hf]
  have hG : ∀ g ∈ D.k, IsUnit (G g) := fun g hg => by
    refine ((hU g hg).mul ?_).pow _
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact hU _ (hτk g hg)
  have GI' : ∀ g ∈ D.k, red I' (G g) = 1 + s g := fun g hg => by
    simp only [G, PQ, map_pow, red_fix₁ hfI (QI g hg), Qq]
    exact one_add_pow_sq (qq g hg g hg) _
  have GI : ∀ g ∈ D.k, red I (G g) = 1 := fun g hg => by
    simp only [G, map_pow, PQ, red_le hI (red_fix₁ hfI (QI g hg)), QI g hg, one_pow]
  have Gfix : ∀ g, ∃ z, G g = fix₁ f z := fun g => ⟨Q g ^ t (q g), by
    simp only [G, PQ]
    induction t (q g) with
    | zero => simp [fix₁, ← add_smul]
    | succ k ih => rw [pow_succ, ih, fix₁_mul hf, pow_succ]⟩
  have sadd : ∀ g ∈ D.k, ∀ h ∈ D.k, s (g * h) = s g + s h := fun g hg h hh => by
    refine sub_eq_zero.1 (two_cancel two ?_)
    rw [smul_sub, smul_add, eq_neg_of_add_eq_zero_left (hs _ (mul_mem hg hh)), eq_neg_of_add_eq_zero_left (hs g hg),
      eq_neg_of_add_eq_zero_left (hs h hh), qmul g hg h hh]
    abel
  have sτ : ∀ g ∈ D.k, s (τ g) = (s g).transpose := fun g hg => by
    refine sub_eq_zero.1 (two_cancel two ?_)
    rw [smul_sub, ← Matrix.transpose_smul, eq_neg_of_add_eq_zero_left (hs _ (hτk g hg)), eq_neg_of_add_eq_zero_left (hs g hg),
      qτ, Matrix.transpose_neg, sub_self]
  refine ⟨fun g => G g * x' g, ?_, fun g hg => ?_, fun g hg h hh => ?_, fun g hg => ?_, fun g hg e e' => ?_⟩
  · exact contP.comp fun z : Mat n R × Mat n R =>
      (fix₁ f z.1 * (fix₁ f z.2).transpose) ^ t (red I' (z.1 * z.2.transpose - 1)) * z.1
  · obtain ⟨e, he, hx⟩ := lift g hg
    refine cong_of_eq (w := G g * (1 + e)) (by show G g * x' g = G g * (1 + e) * x g; rw [hx, mul_assoc]) ?_
    rw [map_mul, GI g hg, map_add, map_one, red_eq_zero.2 (mem_smul_top.1 he), add_zero, one_mul]
  · obtain ⟨e, he, hx⟩ := mul' g hg h hh
    obtain ⟨u, hu⟩ := hU g hg
    let G' : Mat n R := U g * G h * ↑u⁻¹
    obtain ⟨z, hz⟩ := Gfix h
    let P : Mat n R := f • (1 : Mat n R) + (1 - f) • x' g
    have h₁ : f * (1 - f) = 0 := by linear_combination -hf
    have h₂ : (1 - f) * (1 - f) = 1 - f := by linear_combination hf
    have hxP : U g * P = x' g := by
      simp only [U, fix₁, P, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add, smul_smul, hf, h₁, h₂,
        mul_comm (1 - f) f, zero_smul, add_zero, zero_add, ← add_smul, add_sub_cancel, one_smul]
    have hPG : P * G h = G h * P := by
      simp only [hz, fix₁, P, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add, smul_smul, hf, h₁, h₂,
        mul_comm (1 - f) f, zero_smul, add_zero, zero_add]
    have comm : x' g * G h = G' * x' g := by
      calc x' g * G h = U g * (P * G h) := by rw [← mul_assoc, hxP]
        _ = U g * G h * (↑u⁻¹ * U g) * P := by rw [hPG, ← hu, Units.inv_mul, mul_one, mul_assoc]
        _ = G' * x' g := by rw [← hxP]; simp only [G', mul_assoc]
    have G'I' : red I' G' = 1 + s h := by
      have hsm : red I (G h - 1) = 0 := by rw [map_sub, GI h hh, map_one, sub_self]
      have hred : red I' (G h - 1) = s h := by rw [map_sub, GI' h hh, map_one, add_sub_cancel_left]
      obtain ⟨hl, hr⟩ := red_absorb h𝔫 (Un g hg) hsm
      rw [hred] at hl hr
      have hinv : red I' (U g) * red I' (↑u⁻¹ : Mat n R) = 1 := by rw [← map_mul, ← hu, Units.mul_inv, map_one]
      rw [map_mul, map_mul, GI' h hh, mul_add, mul_one, hl, add_mul, hinv]
      congr 1
      conv_lhs => rw [← hr, mul_assoc, hinv, mul_one]
    obtain ⟨K, hK⟩ : IsUnit (G g * G') := (hG g hg).mul (((hU g hg).mul (hG h hh)).mul (u⁻¹).isUnit)
    refine cong_of_eq (w := G (g * h) * (1 + e) * ↑K⁻¹) ?_ ?_
    · have : G g * x' g * (G h * x' h) = ↑K * (x' g * x' h) := by
        rw [hK, mul_assoc, ← mul_assoc (x' g), comm]
        simp only [mul_assoc]
      simp only [this, hx, mul_assoc, Units.inv_mul_cancel_left]
    · have hK' : red I' (G (g * h) * (1 + e)) = red I' (↑K : Mat n R) := by
        have ss : s g * s h = 0 := by simp only [s, smul_mul_assoc, mul_smul_comm, qq g hg h hh, smul_zero]
        rw [hK, map_mul, map_mul, map_add, map_one, red_eq_zero.2 (mem_smul_top.1 he), add_zero, mul_one,
          GI' _ (mul_mem hg hh), GI' g hg, G'I', sadd g hg h hh, add_mul, one_mul, mul_add, mul_one, ss, add_zero]
        abel
      rw [map_mul, hK', ← map_mul, Units.mul_inv, map_one]
  · refine cong_one ?_
    show red I' (G (τ g) * x' (τ g) * (G g * x' g).transpose) = 1
    have hQT : x' (τ g) * (x' g).transpose = Q (τ g) := by simp [Q, hττ]
    have hgk := hτk g hg
    rw [Matrix.transpose_mul, ← mul_assoc, mul_assoc (G (τ g)), hQT, map_mul, map_mul, red_transpose, GI' g hg, GI' _ hgk,
      Qq, Matrix.transpose_add, Matrix.transpose_one, ← sτ g hg]
    have ss : ∀ a b : ℕ, (a • q (τ g)) * (b • q (τ g)) = 0 := fun a b => by
      rw [smul_mul_assoc, mul_smul_comm, qq _ hgk _ hgk, smul_zero, smul_zero]
    have hsq : s (τ g) * q (τ g) = 0 := by simpa [s] using ss (t (q (τ g))) 1
    have hqs : q (τ g) * s (τ g) = 0 := by simpa [s] using ss 1 (t (q (τ g)))
    have hss : s (τ g) * s (τ g) = 0 := ss _ _
    calc (1 + s (τ g)) * (1 + q (τ g)) * (1 + s (τ g))
        = 1 + (2 • s (τ g) + q (τ g)) + s (τ g) * q (τ g) + q (τ g) * s (τ g) + s (τ g) * s (τ g)
          + s (τ g) * q (τ g) * s (τ g) := by noncomm_ring
      _ = 1 := by rw [hs _ hgk, hsq, hqs, hss, zero_mul]; simp
  · refine cong_one ?_
    have q0 : q g = 0 := by
      simp only [q, Q, τ, map_sub, map_mul, map_one, red_transpose, cong_red e, cong_red e', Matrix.transpose_one, mul_one, sub_self]
    show red I' (G g * x' g) = 1
    rw [map_mul, GI' g hg, cong_red e, map_one, mul_one, show s g = 0 by simp only [s, q0, smul_zero], add_zero]

end ArtinAllFields.EF.EveryFieldAutomorphy.GaloisApproximation
