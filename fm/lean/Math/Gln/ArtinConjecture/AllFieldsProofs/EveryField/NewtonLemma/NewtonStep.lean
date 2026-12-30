import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonLemma.Defs
import Gln.ArtinConjecture.AllFields.GaloisPoints.FramedLifting.Newton
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Levels
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonStep.Frames
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.NewtonLifting
open ArtinSoluble ArtinSoluble.L ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
open ArtinAllFieldsProofs.NewtonStepAlgebra
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem step {D : Setting p} {A : D.Cls} (hN : ¬ p ∣ n + 1) {R : Type} [CommRing R] [CA.IsCNL R] [Finite (IsLocalRing.ResidueField R)] (hp : ¬ IsUnit (p : R))
    {u : R} (hu : ¬ IsUnit u) {𝔟 I₀ : Ideal R} (h₀ : I₀ ≤ 𝔟) (inj : ∀ b ∈ 𝔟, u * b ∈ I₀ → b ∈ I₀) {S T : A.Level}
    (hST : S ≤ T) {P : Sol D.K n R} (hP : IsSolMod S.1 (Ideal.span {u ^ 7} * 𝔟 ⊔ I₀) P)
    (solv : KillsObstructionsModIdeal S.1 T.1 𝔟 (Ideal.span {u ^ 4} * 𝔟 ⊔ I₀) P.x (u ^ 3)) {δ : D.K.G → R} (hδ : ∀ g h, δ (g * h) = δ g * δ h)
    (hδu : ∀ g ∈ inertiaOff D.K.G T.1.set, δ g - 1 ∈ I₀) (hδc : ∀ (v : WildPrime D.K) (g : Dec v.1), (P.c v g).det - δ g ∈ I₀)
    {m : ℕ} (hm : 7 ≤ m) {Q : Sol D.K n R} (hQ : IsSolMod T.1 (Ideal.span {u ^ m} * 𝔟 ⊔ I₀) Q) (hQd : ∀ g, (Q.x g).det = δ g)
    (hQP : SolCong (Ideal.span {u ^ 4} * 𝔟 ⊔ I₀) Q P) :
    ∃ Q' : Sol D.K n R, IsSolMod T.1 (Ideal.span {u ^ (m + 1)} * 𝔟 ⊔ I₀) Q' ∧ (∀ g, (Q'.x g).det = δ g) ∧
      SolCong (Ideal.span {u ^ (m - 3)} * 𝔟 ⊔ I₀) Q' Q := by
  classical
  by_cases top : I₀ = ⊤
  · subst top
    exact ⟨Q, ⟨hQ.cont, fun _ _ _ _ => Ideal.mem_sup_right trivial, hQ.res, hQ.comp, fun _ _ _ _ => Ideal.mem_sup_right trivial,
      fun _ _ _ => Ideal.mem_sup_right trivial, hQ.η_res, hQ.η_zero, hQ.j_res, fun _ _ _ _ => Ideal.mem_sup_right trivial⟩, hQd,
      ⟨fun _ _ _ => Ideal.mem_sup_right trivial, fun _ _ => Ideal.mem_sup_right trivial, fun _ _ _ => Ideal.mem_sup_right trivial, rfl⟩⟩
  have h₀m : I₀ ≤ IsLocalRing.maximalIdeal R := IsLocalRing.le_maximalIdeal top
  have hu' : u ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal _).2 hu
  have hp' : (p : R) ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal _).2 hp
  have hN' : IsUnit ((n + 1 : ℕ) : R) := isUnit_natCast hN hp
  set Im := Ideal.span {u ^ m} * 𝔟 ⊔ I₀ with hIm
  set J := Ideal.span {u ^ 4} * 𝔟 ⊔ I₀ with hJ
  set I₁ := Ideal.span {u ^ (m + 1)} * 𝔟 ⊔ I₀ with hI₁
  set q := u ^ (m - 3) with hq
  set Iq := Ideal.span {q} * 𝔟 ⊔ I₀ with hIq
  have leu : ∀ {a b : ℕ}, a ≤ b → Ideal.span {u ^ b} * 𝔟 ⊔ I₀ ≤ Ideal.span {u ^ a} * 𝔟 ⊔ I₀ := fun h =>
    sup_le_sup_right (Ideal.mul_mono_left (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow u h))) _
  have lem : ∀ {a : ℕ}, 0 < a → Ideal.span {u ^ a} * 𝔟 ⊔ I₀ ≤ IsLocalRing.maximalIdeal R := fun h =>
    sup_le (Ideal.mul_le_left.trans ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.pow_mem_of_mem _ hu' _ h))) h₀m
  have Im_q : Im ≤ Iq := leu (by omega)
  have Iqm : Iq ≤ IsLocalRing.maximalIdeal R := lem (by omega)
  have Jb : J ≤ 𝔟 := sup_le Ideal.mul_le_right h₀
  have qb : ∀ {c : R}, c ∈ 𝔟 → q * c ∈ Iq := fun hc =>
    Ideal.mem_sup_left (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self q) hc)
  have up : ∀ {c : R}, c ∈ J → q * c ∈ I₁ := fun {c} hc => by
    obtain ⟨w, hw, i, hi, rfl⟩ := Submodule.mem_sup.1 hc
    obtain ⟨b, hb, rfl⟩ := Ideal.mem_span_singleton_mul.1 hw
    rw [mul_add, hq, ← mul_assoc, ← pow_add, show m - 3 + 4 = m + 1 by omega]
    exact add_mem (Ideal.mem_sup_left (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hb)) (Ideal.mem_sup_right (I₀.mul_mem_left _ hi))
  have up2 : ∀ {c : R}, c ∈ 𝔟 → q * q * c ∈ I₁ := fun {c} hc =>
    leu (show m + 1 ≤ (m - 3) + (m - 3) by omega) (Ideal.mem_sup_left (Ideal.mul_mem_mul (by
      rw [hq, ← pow_add]; exact Ideal.mem_span_singleton_self _) hc))
  have upq : ∀ {c : R}, c ∈ Iq → q * c ∈ I₁ := fun {c} hc => by
    obtain ⟨w, hw, i, hi, rfl⟩ := Submodule.mem_sup.1 hc
    obtain ⟨b, hb, rfl⟩ := Ideal.mem_span_singleton_mul.1 hw
    rw [mul_add, ← mul_assoc]
    exact add_mem (up2 hb) (Ideal.mem_sup_right (I₀.mul_mem_left _ hi))
  have JIq : J * Iq ≤ I₁ := Ideal.mul_le.2 fun a ha c hc => by
    obtain ⟨w, hw, i, hi, rfl⟩ := Submodule.mem_sup.1 hc
    obtain ⟨b, hb, rfl⟩ := Ideal.mem_span_singleton_mul.1 hw
    rw [mul_add, mul_left_comm]
    exact add_mem (up (J.mul_mem_right _ ha)) (Ideal.mem_sup_right (I₀.mul_mem_left _ hi))
  obtain ⟨x, xc, xd, xQ, xinv⟩ := exists_norm hN' (lem (show 0 < m by omega)) (isCont_iff_isEntrywiseAdicContinuous.1 hQ.cont) (fun g => res_cong (hQ.res g))
    hQ.mul hQ.unr hδ hQd hδu
  have eQ : ∀ g, rd Im (x g) = rd Im (Q.x g) := fun g => reduce_eq_iff_matrixCongruent.2 (xQ g)
  have xm : ∀ g, MatrixCongruent (IsLocalRing.maximalIdeal R) (x g) 1 := fun g => reduce_eq_iff_matrixCongruent.1
    ((reduce_eq_iff_matrixCongruent.2 (MIn.mono (xQ g) (lem (show 0 < m by omega)))).trans (reduce_eq_iff_matrixCongruent.2 (res_cong (hQ.res g))))
  have xmul : ∀ g h, MatrixCongruent Im (x (g * h)) (x g * x h) := fun g h => reduce_eq_iff_matrixCongruent.1 (by rw [map_mul, eQ, eQ, eQ, reduce_eq_iff_matrixCongruent.2 (hQ.mul g h), map_mul])
  have xP : ∀ g, MatrixCongruent J (x g) (P.x g) := fun g =>
    reduce_eq_iff_matrixCongruent.1 ((reduce_eq_iff_matrixCongruent.2 (MIn.mono (xQ g) (leu (show 4 ≤ m by omega)))).trans (reduce_eq_iff_matrixCongruent.2 (hQP.x g)))
  have xch : ∀ v : TamePrime D.K, MatrixCongruent Im (x (tau v.1)) (1 + ∑ i, Q.η v i • (x (frob v.1) - 1) ^ i.1) := fun v => reduce_eq_iff_matrixCongruent.1 (by
    rw [eQ, reduce_eq_iff_matrixCongruent.2 (hQ.chart v)]
    simp only [map_add, map_one, map_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => reduce_eq_iff_matrixCongruent.2 (by
      rw [mcong_iff, ← smul_sub]
      exact MIn.smul (pow_sub_pow_mem (reduce_eq_iff_matrixCongruent.1 (by rw [map_sub, map_sub, eQ]) : MIn Im ((Q.x (frob v.1) - 1) - (x (frob v.1) - 1))) i.1) _)))
  have deep : ∀ v : D.K.Prime, v ∈ T.1.primes → ¬ Wild v → Deep v := fun v h hv =>
    ArtinAllFields.EF.RankInduction₂.deep_of_mem ((T.2.mem _ (T.1.mem_primes.1 h)).resolve_left hv)
  have hsub : ∀ {v : D.K.Prime}, v ∈ S.1.primes → v ∈ T.1.primes := fun h => T.1.mem_primes.2 (hST (S.1.mem_primes.1 h))
  have exc : ∀ v : S.1.primes, ∃ c : D.K.G → Mat n R,
      (∀ a b : D.K.G, ↑a ∈ v.1.place.D → ↑b ∈ v.1.place.D → c (a * b) = c a * c b) ∧
      (∀ k : ℕ, DiscreteCohomology.SmoothOn v.1.place.D fun g => rd (IsLocalRing.maximalIdeal R ^ k) (c g)) ∧
      (∀ g : D.K.G, ↑g ∈ v.1.place.D → (c g).det - δ g ∈ I₀) ∧ (∀ g : D.K.G, ↑g ∈ v.1.place.D → MatrixCongruent Im (x g) (c g)) ∧
      (∀ h : Wild v.1, ∀ g : Dec v.1, c g * Q.j ⟨v, h⟩ = Q.j ⟨v, h⟩ * Q.c ⟨v, h⟩ g) ∧
      ∀ h : ¬ Wild v.1, ∃ η' : Fin (n + 1) → R, (∀ i, η' i - Q.η ⟨v, h⟩ i ∈ Im) ∧
        c (tau v.1) = 1 + ∑ i, η' i • (c (frob v.1) - 1) ^ i.1 := fun v => by
    by_cases h : Wild v.1
    · obtain ⟨c, a, b, d, e, f⟩ := exists_wild (x := x) (δ := δ) (I := Im) (I₀ := I₀) (hQ.j_res ⟨v, h⟩) (hQ.comp ⟨v, h⟩)
        (fun g => reduce_eq_iff_matrixCongruent.1 (by rw [map_mul, eQ, ← map_mul, reduce_eq_iff_matrixCongruent.2 (hQ.frame ⟨v, h⟩ g)])) (fun g => by rw [hQP.c]; exact hδc ⟨v, h⟩ g)
      exact ⟨c, a, b, d, e, fun _ => f, fun h' => (h' h).elim⟩
    · obtain ⟨c, η', a, b, d, e, f, g⟩ := exists_comp hN' (deep _ (hsub v.2) h) hp' xc xm xmul hδ xd
        (fun i => (IsLocalRing.mem_maximalIdeal _).2 (hQ.η_res ⟨v, h⟩ i)) (xch ⟨v, h⟩)
      exact ⟨c, a, b, fun g hg => by rw [d g hg, sub_self]; exact I₀.zero_mem, fun g hg => reduce_eq_iff_matrixCongruent.1 (reduce_eq_iff_matrixCongruent.2 (e g hg)).symm,
        fun h' => (h h').elim, fun _ => ⟨η', g, f⟩⟩
  choose c cmul csm cdet cx cW cD using exc
  choose ηS hηS cS using cD
  have hTS : ∀ w : ↥(T.1.primes \ S.1.primes), w.1 ∈ T.1.primes ∧ w.1 ∉ S.1.primes := fun w => Finset.mem_sdiff.1 w.2
  have nw : ∀ w : ↥(T.1.primes \ S.1.primes), ¬ Wild w.1 := fun w h => (hTS w).2 (Wild.mem h S.1)
  obtain ⟨f, U, e, obs, ef, eU, ee⟩ := exists_obstruction₂ (m := m) inj (by omega) h₀m (fun g hg w hw => T.2.stable g (D.K_le_F hg) w hw)
    (fun w => deep _ (hTS w).1 (nw w)) xc xm xinv xmul xP hδ xd cmul csm cdet cx
    (η := fun w => Q.η ⟨w.1, nw w⟩) (fun w => xch ⟨w.1, nw w⟩)
  obtain ⟨k₀, k₀sm, k₀b, kf, ku, ke⟩ := solv f U e obs
  choose M Mb kU using ku
  choose ζ ζb kE using ke
  obtain ⟨k, kc, kb, k₀k, kinv⟩ := exists_exact Jb k₀b k₀sm
  have ek : ∀ g, rd J (k g) = rd J (k₀ g) := fun g => reduce_eq_iff_matrixCongruent.2 (k₀k g)
  have eP : ∀ g, rd J (x g) = rd J (P.x g) := fun g => reduce_eq_iff_matrixCongruent.2 (xP g)
  have mup : ∀ {a : Mat n R}, MIn J a → MIn I₁ (q • a) := fun h i j => up (h i j)
  have mup2 : ∀ {a : Mat n R}, MIn 𝔟 a → MIn I₁ ((q * q) • a) := fun h i j => up2 (h i j)
  have mqb : ∀ {a : Mat n R}, MIn 𝔟 a → MIn Iq (q • a) := fun h i j => qb (h i j)
  have mI₀ : ∀ {a : Mat n R}, MIn I₀ a → MIn I₁ a := fun h => MIn.mono h le_sup_right
  have pw : u ^ m = q * u ^ 3 := by rw [hq, ← pow_add]; congr 1; omega
  let y : D.K.G → Mat n R := fun g => x g - q • k g
  have yx : ∀ g, MatrixCongruent Iq (y g) (x g) := fun g => by
    rw [mcong_iff, sub_sub_cancel_left]; exact MIn.neg (mqb (kb g))
  have ym : ∀ g, MatrixCongruent (IsLocalRing.maximalIdeal R) (y g) 1 := fun g =>
    reduce_eq_iff_matrixCongruent.1 ((reduce_eq_iff_matrixCongruent.2 (MIn.mono (yx g) Iqm)).trans (reduce_eq_iff_matrixCongruent.2 (xm g)))
  have yc : IsEntrywiseAdicContinuous y := fun N t => by
    filter_upwards [xc N t, kc N t] with t' a b i j
    show x t' i j - q * k t' i j - (x t i j - q * k t i j) ∈ _
    rw [show x t' i j - q * k t' i j - (x t i j - q * k t i j) = (x t' i j - x t i j) - q * (k t' i j - k t i j) by ring]
    exact sub_mem (a i j) (Ideal.mul_mem_left _ q (b i j))
  have familyParameter_inv_neg : ∀ a, ∀ g ∈ inertiaOff D.K.G T.1.set, MatrixCongruent I₀ (y (a * g)) (y a) := fun a g hg => by
    rw [mcong_iff]
    simp only [y, kinv a g hg, sub_sub_sub_cancel_right]
    exact xinv a g hg
  have arithmeticMulAction : ∀ g h, MatrixCongruent I₁ (y (g * h)) (y g * y h) := fun g h => by
    have hA : MIn J ((u ^ 3) • f g h - (x g * k h - k (g * h) + k g * x h)) := reduce_eq_zero_iff_entries_mem.1 (by
      simp only [map_sub, map_add, map_mul, reduce_eq_iff_matrixCongruent.2 (kf g h), ek, eP, sub_self])
    rw [mcong_iff, show y (g * h) - y g * y h = -((x g * x h - x (g * h) - u ^ m • f g h)
        + q • (u ^ 3 • f g h - (x g * k h - k (g * h) + k g * x h)) + (q * q) • (k g * k h)) by
      simp only [y, pw, sub_mul, mul_sub, smul_sub, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul]; abel]
    exact MIn.neg (MIn.add (MIn.add (mI₀ (ef g h)) (mup hA)) (mup2 (MIn.mul_left (kb h) _)))
  let W : S.1.primes → Mat n R := fun v => 1 - q • M v
  have Wq : ∀ v, MatrixCongruent Iq (W v) 1 := fun v => by rw [mcong_iff, sub_sub_cancel_left]; exact MIn.neg (mqb (Mb v))
  have Wm : ∀ v, IsUnit (W v).det := fun v => isUnit_det (MIn.mono (Wq v) Iqm)
  have yW : ∀ (v : S.1.primes) (g : D.K.G), ↑g ∈ v.1.place.D → MatrixCongruent I₁ (y g * W v) (W v * c v g) := fun v g hg => by
    have ec : rd J (c v g) = rd J (P.x g) := (reduce_eq_iff_matrixCongruent.2 (MIn.mono (cx v g hg) (leu (show 4 ≤ m by omega)))).symm.trans (eP g)
    have hA : MIn J (u ^ 3 • U v g - (k g + (x g * M v - M v * c v g))) := reduce_eq_zero_iff_entries_mem.1 (by
      simp only [map_sub, map_add, map_mul, reduce_eq_iff_matrixCongruent.2 (kU v g hg), ek, eP, ec, sub_self])
    rw [mcong_iff, show y g * W v - W v * c v g = (x g - c v g - u ^ m • U v g)
        + q • (u ^ 3 • U v g - (k g + (x g * M v - M v * c v g))) + (q * q) • (k g * M v) by
      simp only [y, W, pw, sub_mul, mul_sub, smul_sub, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one]; abel]
    exact MIn.add (MIn.add (mI₀ (eU v g hg)) (mup hA)) (mup2 (MIn.mul_left (Mb v) _))
  obtain ⟨l, lm, ld, lc, l1, lI⟩ := scale hN' yc ym (fun g => xd g ▸ det_res (xm g))
    (fun N t => (xc N t).mono fun t' h => by rw [← xd, ← xd]; exact MCong.det h)
  let z : D.K.G → Mat n R := fun g => l g • y g
  have lq : ∀ g, l g - 1 ∈ Iq := fun g => l1 Iq g (by rw [← xd]; exact MCong.det (yx g))
  have zy : ∀ {I : Ideal R} {g}, l g - 1 ∈ I → MatrixCongruent I (z g) (y g) := fun {I g} h => by
    rw [mcong_iff, show z g - y g = (l g - 1) • y g by rw [sub_smul, one_smul]]
    exact MIn.smul_mem h _
  have zx : ∀ g, MatrixCongruent Iq (z g) (x g) := fun g => reduce_eq_iff_matrixCongruent.1 ((reduce_eq_iff_matrixCongruent.2 (zy (lq g))).trans (reduce_eq_iff_matrixCongruent.2 (yx g)))
  have zm : ∀ g, MatrixCongruent (IsLocalRing.maximalIdeal R) (z g) 1 := fun g => reduce_eq_iff_matrixCongruent.1 ((reduce_eq_iff_matrixCongruent.2 (MIn.mono (zx g) Iqm)).trans (reduce_eq_iff_matrixCongruent.2 (xm g)))
  have ll : ∀ g h, l (g * h) - l g * l h ∈ I₁ := fun g h => by
    refine root_cong hN' (lm _) ?_ (B := (y g).det * (y h).det) ((isUnit_det (ym g)).mul (isUnit_det (ym h))) ?_
      (A := (y (g * h)).det) (by rw [← Matrix.det_mul]; exact MCong.det (arithmeticMulAction g h))
    · rw [show l g * l h - 1 = (l g - 1) * l h + (l h - 1) by ring]
      exact add_mem (Ideal.mul_mem_right _ _ (lm g)) (lm h)
    · have a := ld (g * h)
      have b := ld g
      have d := ld h
      rw [Matrix.det_smul, Fintype.card_fin] at a b d
      rw [a, hδ, ← b, ← d]; ring
  have zmul : ∀ g h, MatrixCongruent I₁ (z (g * h)) (z g * z h) := fun g h => by
    rw [mcong_iff, show z (g * h) - z g * z h = (l (g * h) - l g * l h) • y (g * h) + (l g * l h) • (y (g * h) - y g * y h) by
      simp only [z, sub_smul, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (l h)]; abel]
    exact MIn.add (MIn.smul_mem (ll g h) _) (MIn.smul (mcong_iff.1 (arithmeticMulAction g h)) _)
  have z1 : MatrixCongruent I₁ (z 1) 1 := one_of_idem (zm 1) (by have := zmul 1 1; rwa [mul_one] at this)
  have zunr : ∀ g ∈ inertiaOff D.K.G T.1.set, MatrixCongruent I₁ (z g) 1 := fun g hg => by
    have hy := familyParameter_inv_neg 1 g hg
    rw [one_mul] at hy
    have hl := lI I₀ g 1 hy (by rw [show δ g = δ (1 * g) by rw [one_mul], hδ, show δ 1 * δ g - δ 1 = δ 1 * (δ g - 1) by ring]; exact I₀.mul_mem_left _ (hδu g hg))
    have : MIn I₀ (z g - z 1) := by
      rw [show z g - z 1 = (l g - l 1) • y g + l 1 • (y g - y 1) by simp only [z, sub_smul, smul_sub]; abel]
      exact MIn.add (MIn.smul_mem hl _) (MIn.smul (mcong_iff.1 hy) _)
    exact reduce_eq_iff_matrixCongruent.1 ((reduce_eq_iff_matrixCongruent.2 (MIn.mono (mcong_iff.2 this) le_sup_right)).trans (reduce_eq_iff_matrixCongruent.2 z1))
  have zW : ∀ (v : S.1.primes) (g : D.K.G), ↑g ∈ v.1.place.D → MatrixCongruent I₁ (z g * W v) (W v * c v g) := fun v g hg => by
    have h1 : ((y g).det - δ g) * (W v).det ∈ I₁ := by
      have a := MCong.det (yW v g hg)
      rw [Matrix.det_mul, Matrix.det_mul] at a
      rw [show ((y g).det - δ g) * (W v).det = ((y g).det * (W v).det - (W v).det * (c v g).det) + (W v).det * ((c v g).det - δ g) by ring]
      exact add_mem a (Ideal.mem_sup_right (I₀.mul_mem_left _ (cdet v g hg)))
    refine reduce_eq_iff_matrixCongruent.1 ?_
    rw [map_mul, reduce_eq_iff_matrixCongruent.2 (zy (l1 I₁ g ((Ideal.mul_unit_mem_iff_mem _ (Wm v)).1 h1))), ← map_mul, reduce_eq_iff_matrixCongruent.2 (yW v g hg)]
  have exT : ∀ w : ↥(T.1.primes \ S.1.primes), ∃ η' : Fin (n + 1) → R, (∀ i, η' i - Q.η ⟨w.1, nw w⟩ i ∈ Iq) ∧
      MatrixCongruent I₁ (z (tau w.1)) (1 + ∑ i, η' i • (z (frob w.1) - 1) ^ i.1) := fun w => by
    set τ := tau w.1
    set φ := frob w.1
    set η : Fin (n + 1) → R := Q.η ⟨w.1, nw w⟩ with hη
    obtain ⟨ν, hν⟩ : ∃ ν, ν * l φ = 1 :=
      ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 (by
        rw [show IsLocalRing.residue R (l φ) = IsLocalRing.residue R 1 from Ideal.Quotient.eq.2 (lm φ), map_one]
        exact one_ne_zero) : IsUnit (l φ)).exists_left_inv
    have νq : ν - 1 ∈ Iq := by
      rw [show ν - 1 = -(ν * (l φ - 1)) by linear_combination hν]
      exact neg_mem (Iq.mul_mem_left _ (lq φ))
    obtain ⟨η', hη', he⟩ := exists_expand (l τ) ν fun i => η i + q * ζ w i
    refine ⟨η', fun i => ?_, ?_⟩
    · rw [show η' i - η i = (η' i - (η i + q * ζ w i)) + q * ζ w i by ring]
      exact add_mem (hη' Iq (lq τ) νq i) (qb (ζb w i))
    have ηJ : ∀ i, η i ∈ J := fun i => by
      have h := hQP.η ⟨w.1, nw w⟩ i
      rwa [hP.η_zero ⟨w.1, nw w⟩ (hTS w).2, Pi.zero_apply, sub_zero] at h
    have hA : MIn J (u ^ 3 • e w - (k τ + ∑ i, ζ w i • (x φ - 1) ^ i.1)) := reduce_eq_zero_iff_entries_mem.1 (by
      rw [map_sub, reduce_eq_iff_matrixCongruent.2 (kE w), map_add, map_add, ek, map_sum, map_sum, sub_eq_zero]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => reduce_eq_iff_matrixCongruent.2 (by
        rw [mcong_iff, ← smul_sub]
        exact MIn.smul (pow_sub_pow_mem (reduce_eq_iff_matrixCongruent.1 (by rw [map_sub, map_sub, eP]) : MIn J ((P.x φ - 1) - (x φ - 1))) i.1) _)))
    have dif : ∀ i : Fin (n + 1), MIn Iq ((x φ - 1) ^ i.1 - (y φ - 1) ^ i.1) := fun i => pow_sub_pow_mem (by
      rw [sub_sub_sub_cancel_right, sub_sub_cancel]; exact mqb (kb φ)) i.1
    have ych : MIn I₁ (y τ - (1 + ∑ i, (η i + q * ζ w i) • (y φ - 1) ^ i.1)) := by
      rw [show y τ - (1 + ∑ i, (η i + q * ζ w i) • (y φ - 1) ^ i.1) =
          (x τ - (1 + ∑ i, η i • (x φ - 1) ^ i.1) - u ^ m • e w) + q • (u ^ 3 • e w - (k τ + ∑ i, ζ w i • (x φ - 1) ^ i.1))
          + ∑ i, η i • ((x φ - 1) ^ i.1 - (y φ - 1) ^ i.1) + q • ∑ i, ζ w i • ((x φ - 1) ^ i.1 - (y φ - 1) ^ i.1) by
        simp only [y, pw, smul_sub, smul_add, smul_smul, add_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.smul_sum]; abel]
      exact MIn.add (MIn.add (MIn.add (mI₀ (ee w)) (mup hA))
        (MIn.sum fun i _ => fun a b => JIq (Ideal.mul_mem_mul (ηJ i) (dif i a b))))
        (fun a b => upq (MIn.sum (fun i _ => MIn.smul (dif i) (ζ w i)) a b))
    have ey : ν • (z φ - 1) + (ν - 1) • (1 : Mat n R) = y φ - 1 := by
      simp only [z, smul_sub, smul_smul, hν, one_smul, sub_smul]; abel
    rw [mcong_iff, ← he (z φ - 1), ey, ← smul_sub]
    exact MIn.smul ych _
  choose ηT hηT zT using exT
  let η' : TamePrime D.K → Fin (n + 1) → R := fun v =>
    if hS : v.1 ∈ S.1.primes then ηS ⟨v.1, hS⟩ v.2 else if hT : v.1 ∈ T.1.primes then ηT ⟨v.1, by simp [hS, hT]⟩ else Q.η v
  have ηq : ∀ v i, η' v i - Q.η v i ∈ Iq := fun v i => by
    simp only [η']
    split_ifs with hS hT
    · exact Im_q (hηS ⟨v.1, hS⟩ v.2 i)
    · exact hηT ⟨v.1, _⟩ i
    · simp
  let j' : WildPrime D.K → Mat n R := fun v => W ⟨v.1, Wild.mem v.2 S.1⟩ * Q.j v
  have jq : ∀ v, MatrixCongruent Iq (j' v) (Q.j v) := fun v => reduce_eq_iff_matrixCongruent.1 (by rw [map_mul, reduce_eq_iff_matrixCongruent.2 (Wq _), map_one, one_mul])
  refine ⟨⟨z, η', j', Q.c⟩, ⟨isCont_iff_isEntrywiseAdicContinuous.2 lc, zmul, fun g i j => (IsLocalRing.mem_maximalIdeal _).1 (zm g i j), hQ.comp, zunr,
    fun v => ?_, fun v i => ?_, fun v hv => ?_, fun v i j => ?_, fun v g => ?_⟩, ld, ⟨fun g => ?_, ηq, jq, rfl⟩⟩
  · show MatrixCongruent I₁ (z (tau v.1)) (1 + ∑ i, η' v i • (z (frob v.1) - 1) ^ i.1)
    simp only [η']
    split_ifs with hS hT
    · set V : S.1.primes := ⟨v.1, hS⟩
      obtain ⟨w, hw⟩ := ((Matrix.isUnit_iff_isUnit_det (W V)).2 (Wm V)).map (rd I₁)
      have conj : ∀ g : D.K.G, ↑g ∈ v.1.place.D → rd I₁ (z g) = ↑w * rd I₁ (c V g) * ↑w⁻¹ := fun g hg => by
        rw [Units.eq_mul_inv_iff_mul_eq, hw, ← map_mul, ← map_mul]; exact reduce_eq_iff_matrixCongruent.2 (zW V g hg)
      have hf : ∀ a : R, ∀ b : Mat n R, rd I₁ (a • b) = Ideal.Quotient.mk I₁ a • rd I₁ b := fun a b => by
        ext i j; simp [rd]
      refine reduce_eq_iff_matrixCongruent.1 ?_
      rw [conj _ (tau_mem v.2), cS V v.2]
      simp only [map_add, map_sum, map_one, map_pow, map_sub, hf, conj _ (frob_mem v.1), mul_add, add_mul, Finset.mul_sum, Finset.sum_mul,
        mul_smul_comm, smul_mul_assoc]
      rw [mul_one, Units.mul_inv]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => congrArg _ ?_)
      rw [← Units.conj_pow, mul_sub, sub_mul, mul_one, Units.mul_inv]
    · exact zT ⟨v.1, _⟩
    · have hi : tau v.1 ∈ inertiaOff D.K.G T.1.set := ⟨v.1.place, fun h => hT (T.1.mem_primes.2 h), (isTau_tau v.2).1.1.1⟩
      simpa [hQ.η_zero v hT] using zunr _ hi
  · show ¬ IsUnit (η' v i)
    refine (IsLocalRing.mem_maximalIdeal _).1 ?_
    rw [← sub_add_cancel (η' v i) (Q.η v i)]
    exact add_mem (Iqm (ηq v i)) ((IsLocalRing.mem_maximalIdeal _).2 (hQ.η_res v i))
  · show η' v = 0
    simp only [η', dif_neg (fun h => hv (hsub h) : v.1 ∉ S.1.primes), dif_neg hv, hQ.η_zero v hv]
  · refine (IsLocalRing.mem_maximalIdeal _).1 ?_
    exact (reduce_eq_iff_matrixCongruent.1 ((reduce_eq_iff_matrixCongruent.2 (MIn.mono (jq v) Iqm)).trans (reduce_eq_iff_matrixCongruent.2 (res_cong (hQ.j_res v))))) i j
  · show MatrixCongruent I₁ (z g * j' v) (j' v * Q.c v g)
    refine reduce_eq_iff_matrixCongruent.1 ?_
    rw [← mul_assoc, map_mul, reduce_eq_iff_matrixCongruent.2 (zW ⟨v.1, _⟩ g g.2), ← map_mul, mul_assoc, cW ⟨v.1, _⟩ v.2 g, ← mul_assoc]
  · exact reduce_eq_iff_matrixCongruent.1 ((reduce_eq_iff_matrixCongruent.2 (zx g)).trans (reduce_eq_iff_matrixCongruent.2 (MIn.mono (xQ g) Im_q)))

end ArtinAllFieldsProofs.NewtonLifting
