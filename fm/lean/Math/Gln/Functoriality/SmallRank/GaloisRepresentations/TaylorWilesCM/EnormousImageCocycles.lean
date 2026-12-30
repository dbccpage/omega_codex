import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.SmallExtensions
import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedPatching.InjectiveModulesPID
section

open scoped Matrix

noncomputable section
namespace DerivedPatching.CocycleAveragingTwoByTwo

section cob
variable {H Q k V : Type} [Group H] [Group Q] [Field k] [AddCommGroup V] [Module k V]

theorem cob [Finite Q] (Φ : H →* Q) (a : H → V →ₗ[k] V) (c : H → V)
    (hc : ∀ g h, c (g * h) = c g + a g (c h)) (hk : ∀ g, Φ g = 1 → c g = 0)
    (hn : (Nat.card Φ.range : k) ≠ 0) : ∃ m, ∀ g, c g = a g m - m := by
  classical
  haveI : Fintype Φ.range := Fintype.ofFinite _
  let sec : Φ.range → H := Function.surjInv Φ.rangeRestrict_surjective
  have hs : ∀ γ, Φ.rangeRestrict (sec γ) = γ := Function.surjInv_eq _
  have key : ∀ g γ, c (g * sec γ) = c (sec (Φ.rangeRestrict g * γ)) := by
    intro g γ
    have hv := hs (Φ.rangeRestrict g * γ)
    generalize sec (Φ.rangeRestrict g * γ) = v at hv
    have h1 : Φ (v⁻¹ * (g * sec γ)) = 1 := by
      have : Φ.rangeRestrict (v⁻¹ * (g * sec γ)) = 1 := by
        rw [map_mul, map_mul, map_inv, hv, hs]; group
      exact congrArg Subtype.val this
    have := hc v (v⁻¹ * (g * sec γ))
    rwa [mul_inv_cancel_left, hk _ h1, map_zero, add_zero] at this
  have hsum : ∀ g, (Nat.card Φ.range : k) • c g + a g (∑ γ, c (sec γ)) = ∑ γ, c (sec γ) := by
    intro g
    have h2 : ∑ γ, (c g + a g (c (sec γ))) = ∑ γ, c (sec γ) := by
      simp_rw [← hc, key]
      exact Equiv.sum_comp (Equiv.mulLeft (Φ.rangeRestrict g)) (fun γ => c (sec γ))
    rw [Finset.sum_add_distrib, ← map_sum] at h2
    rwa [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      ← Nat.cast_smul_eq_nsmul k] at h2
  generalize (Nat.card Φ.range : k) = n at hn hsum
  refine ⟨-n⁻¹ • ∑ γ, c (sec γ), fun g => ?_⟩
  rw [map_smul, eq_sub_of_add_eq' (hsum g)]
  simp [smul_sub, smul_smul, hn]

lemma prime_not_dvd_card_of_pow_eq_one [Finite Q] {l P : ℕ} (hl : l.Prime) (hP : ¬ l ∣ P) (h : ∀ x : Q, x ^ P = 1) :
    ¬ l ∣ Nat.card Q := fun hd => by
  have := Fact.mk hl
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' l hd
  exact hP (hx ▸ orderOf_dvd_of_pow_eq_one (h x))

lemma exists_w {l P : ℕ} (N : ℕ) (hl : l.Prime) (hP : ¬ l ∣ P) (hP0 : P ≠ 0) :
    ∃ t m, 1 + P * t = l ^ N * m := by
  have hco : Nat.Coprime (l ^ N) P := Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hl).2 hP)
  have h1 := Nat.ModEq.pow_totient hco
  have hpos : 0 < Nat.totient P := Nat.totient_pos.2 (Nat.pos_of_ne_zero hP0)
  have hge : 1 ≤ (l ^ N) ^ Nat.totient P := Nat.one_le_pow _ _ (pow_pos hl.pos _)
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hge).1 h1.symm
  refine ⟨t, (l ^ N) ^ (Nat.totient P - 1), ?_⟩
  rw [← pow_succ', Nat.sub_add_cancel hpos]
  omega
end cob

section mat
variable {K : Type} [Field K]

lemma inv_zero (h2 : (2 : K) ≠ 0) {t t' : K} {B Y : Matrix (Fin 2) (Fin 2) K} (ht : t ≠ t')
    (b0 : B 0 0 = 0) (b1 : B 1 1 = 0) (hb : B 0 1 ≠ 0) (hY : Y.trace = 0)
    (h1 : !![t, 0; 0, t'] * Y = Y * !![t, 0; 0, t']) (h3 : B * Y = Y * B) : Y = 0 := by
  have e1 := congrFun (congrFun h1 0) 1
  have e2 := congrFun (congrFun h1 1) 0
  have e3 := congrFun (congrFun h3 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, b0, b1] at e1 e2 e3
  simp at e1 e2
  rw [Matrix.trace_fin_two] at hY
  have y1 : Y 0 1 = 0 := by
    have : (t - t') * Y 0 1 = 0 := by linear_combination e1
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 ht)
  have y2 : Y 1 0 = 0 := by
    have : (t' - t) * Y 1 0 = 0 := by linear_combination e2
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 ht.symm)
  have y3 : Y 1 1 = Y 0 0 := by
    have : B 0 1 * (Y 1 1 - Y 0 0) = 0 := by
      rw [y1] at e3; simp at e3; linear_combination e3
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hb)
  have y4 : Y 0 0 = 0 := by
    have : 2 * Y 0 0 = 0 := by linear_combination hY + y3 * (-1 : K)
    exact (mul_eq_zero.1 this).resolve_left h2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [y1, y2, y4, y3]

lemma anti_pair {t t' : K} {B Y : Matrix (Fin 2) (Fin 2) K} (ht : t ≠ t')
    (b0 : B 0 0 = 0) (b1 : B 1 1 = 0) (hb : B 0 1 ≠ 0) (hb' : B 1 0 ≠ 0) (hY : Y 0 1 ≠ 0 ∨ Y 1 0 ≠ 0) :
    (B * Y).trace ≠ 0 ∨ ((B * !![t, 0; 0, t']) * Y).trace ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨e1, e2⟩ := hcon
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, b0, b1] at e1 e2
  simp at e1 e2
  have y1 : Y 0 1 = 0 := by
    have : B 1 0 * (t - t') * Y 0 1 = 0 := by linear_combination e2 - t' * e1
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero hb' (sub_ne_zero.2 ht))
  have y2 : Y 1 0 = 0 := by
    rw [y1] at e1; simp at e1; exact e1.resolve_left hb
  simp [y1, y2] at hY

lemma diag_tr {t t' : K} {Y : Matrix (Fin 2) (Fin 2) K} (ht : t ≠ t') (hY : Y.trace = 0) (hne : Y ≠ 0)
    (y1 : Y 0 1 = 0) (y2 : Y 1 0 = 0) : (!![t, 0; 0, t'] * Y).trace ≠ 0 := by
  rw [Matrix.trace_fin_two] at hY
  intro e
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at e
  simp at e
  have y3 : Y 0 0 = 0 := by
    have : (t - t') * Y 0 0 = 0 := by linear_combination e - t' * hY
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 ht)
  have y4 : Y 1 1 = 0 := by linear_combination hY - y3
  exact hne (by ext i j; fin_cases i <;> fin_cases j <;> simp [y1, y2, y3, y4])

lemma hasDistinctEigenvalues_of_antidiagonal (h2 : (2 : K) ≠ 0) {x : GL (Fin 2) K} (b0 : x.val 0 0 = 0) (b1 : x.val 1 1 = 0) : HasDistinctEigenvalues x := by
  have hd : x.val.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det _).1 x.isUnit |>.ne_zero
  intro e
  rw [Matrix.trace_fin_two, b0, b1] at e
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  simp at e
  exact (e.resolve_left h4) |> hd

lemma hasDistinctEigenvalues_of_diagonal {t t' : K} {x : GL (Fin 2) K} (hx : x.val = !![t, 0; 0, t']) (ht : t ≠ t') : HasDistinctEigenvalues x := by
  intro e
  rw [hx, Matrix.trace_fin_two, Matrix.det_fin_two] at e
  simp at e
  exact ht (sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 (by linear_combination e)))

variable {k : Type} [Field k] (ι : k →+* K) (X : GL (Fin 2) K)

lemma hasDistinctEigenvalues_of_conj_map {r : GL (Fin 2) k} (h : HasDistinctEigenvalues (X * Matrix.GeneralLinearGroup.map ι r * X⁻¹)) : HasDistinctEigenvalues r := by
  intro e
  apply h
  have h1 : (X * Matrix.GeneralLinearGroup.map ι r * X⁻¹).val = X.val * (r.val.map ι) * X⁻¹.val := rfl
  rw [h1, Matrix.trace_units_conj, Matrix.det_units_conj]
  have := congrArg ι e
  simpa [Matrix.trace, Matrix.diag, map_sum, RingHom.map_det, RingHom.mapMatrix_apply, map_ofNat] using this

lemma conj_l (r : GL (Fin 2) k) (x : Matrix (Fin 2) (Fin 2) k) :
    (X * Matrix.GeneralLinearGroup.map ι r * X⁻¹).val * (X.val * x.map ι * X⁻¹.val) =
      X.val * ((r.val * x).map ι) * X⁻¹.val := by
  rw [Matrix.map_mul]
  show X.val * (r.val.map ι) * X⁻¹.val * (X.val * x.map ι * X⁻¹.val) = _
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc X⁻¹.val, Units.inv_mul, Matrix.one_mul]

lemma conj_r (r : GL (Fin 2) k) (x : Matrix (Fin 2) (Fin 2) k) :
    (X.val * x.map ι * X⁻¹.val) * (X * Matrix.GeneralLinearGroup.map ι r * X⁻¹).val =
      X.val * ((x * r.val).map ι) * X⁻¹.val := by
  rw [Matrix.map_mul]
  show (X.val * x.map ι * X⁻¹.val) * (X.val * (r.val.map ι) * X⁻¹.val) = _
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc X⁻¹.val, Units.inv_mul, Matrix.one_mul]

lemma tr_map (r : GL (Fin 2) k) (x : Matrix (Fin 2) (Fin 2) k) :
    ((X * Matrix.GeneralLinearGroup.map ι r * X⁻¹).val * (X.val * x.map ι * X⁻¹.val)).trace =
      ι ((r.val * x).trace) := by
  rw [conj_l, Matrix.trace_units_conj]
  simp [Matrix.trace, Matrix.diag]

lemma tr_Y (x : Matrix (Fin 2) (Fin 2) k) (hx : x.trace = 0) : (X.val * x.map ι * X⁻¹.val).trace = 0 := by
  rw [Matrix.trace_units_conj]
  have := congrArg ι hx
  simpa [Matrix.trace, Matrix.diag] using this

lemma Y_ne {x : Matrix (Fin 2) (Fin 2) k} (hx : x ≠ 0) : X.val * x.map ι * X⁻¹.val ≠ 0 := fun e => hx <| by
  have h1 : x.map ι = 0 := by
    have := congrArg (fun Z => X⁻¹.val * Z * X.val) e
    simpa [Matrix.mul_assoc] using this
  ext i j
  exact ι.injective (by simpa using congrFun (congrFun h1 i) j)

lemma anti_ne (x : GL (Fin 2) K) (b0 : x.val 0 0 = 0) : x.val 0 1 ≠ 0 ∧ x.val 1 0 ≠ 0 := by
  have hd : x.val.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det _).1 x.isUnit |>.ne_zero
  rw [Matrix.det_fin_two, b0] at hd
  simp at hd
  exact hd

end mat
end DerivedPatching.CocycleAveragingTwoByTwo
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation PolarisedDeformation.df3

noncomputable section
namespace DerivedPatching.CocycleAveragingTwoByTwo
variable {l : ℕ} [hl : Fact l.Prime] {E : Cf l} {F M : Fld} {T : Finset (Ideal Zb)} {ρb : Rep 2 (kl l)}

lemma unip {K : Type} [Field K] [CharP K l] {x : GL (Fin 2) K} {p q : K} {e : ℕ}
    (hx : x.val = !![p, 0; 0, q]) (h : x ^ l ^ e = 1) : x = 1 := by
  have : ExpChar K l := ExpChar.prime hl.out
  have h1 : (x.val) ^ l ^ e = 1 := by rw [← Units.val_pow_eq_pow_val, h, Units.val_one]
  have h2 : !![p, 0; 0, q] = Matrix.diagonal ![p, q] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hx, h2, Matrix.diagonal_pow] at h1
  have e0 := congrFun (congrFun h1 0) 0
  have e1 := congrFun (congrFun h1 1) 1
  simp at e0 e1
  have hp : p = 1 := by
    have : (p - 1) ^ l ^ e = 0 := by rw [sub_pow_expChar_pow, e0, one_pow, sub_self]
    exact sub_eq_zero.1 (pow_eq_zero_iff (pow_ne_zero _ hl.out.ne_zero) |>.1 this)
  have hq : q = 1 := by
    have : (q - 1) ^ l ^ e = 0 := by rw [sub_pow_expChar_pow, e1, one_pow, sub_self]
    exact sub_eq_zero.1 (pow_eq_zero_iff (pow_ne_zero _ hl.out.ne_zero) |>.1 this)
  apply Units.ext
  rw [hx, hp, hq, Units.val_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp

lemma diagonal_mul_diagonal_val {K : Type} [Field K] {x y : GL (Fin 2) K} {p q p' q' : K} (hx : x.val = !![p, 0; 0, q])
    (hy : y.val = !![p', 0; 0, q']) : (x * y).val = !![p * p', 0; 0, q * q'] := by
  rw [Units.val_mul, hx, hy]; simp [Matrix.mul_fin_two]

variable (D : AdjointTraceZero₂ E F ρb)

def IsMonomialForm (M : Fld) (θ : G → (kl l)ˣ) (ρb : Rep 2 (kl l)) (X : GL (Fin 2) (kl l)) (s₀ : G) (F : Fld) : Prop :=
  ∀ g ∈ Gal F, (g ∈ Gal M → (X * ρb g * X⁻¹).val = !![(θ g : kl l), 0; 0, θ (s₀ * g * s₀⁻¹)]) ∧
    (g ∉ Gal M → (X * ρb g * X⁻¹).val 0 0 = 0 ∧ (X * ρb g * X⁻¹).val 1 1 = 0)

structure Hy (D : AdjointTraceZero₂ E F ρb) (M : Fld) (θ : G → (kl l)ˣ) (X : GL (Fin 2) (kl l)) (s₀ s g₁ y : G) : Prop where
  R : Rsi F T E ρb
  big : 11 < l
  qd : EllipticTateModule.IsQuadraticExtensionFld F M
  nrm : ∀ s ∈ Gal (kp F), ∀ g ∈ Gal M, s * g * s⁻¹ ∈ Gal M
  dg : IsMonomialForm M θ ρb X s₀ F
  s₀F : s₀ ∈ Gal F
  g₁m : g₁ ∈ Gal F ⊓ Gal (AutomorphyLiftingStatement.cyc l)
  g₁n : g₁ ∉ Gal M
  ym : y ∈ Gal M ⊓ Gal (AutomorphyLiftingStatement.cyc l)
  ord : l ≤ orderOf (θ y) + 1
  cj : ModularityOverCMFields.InducesComplexConjugation F s

variable {θ : G → (kl l)ˣ} {X : GL (Fin 2) (kl l)} {s₀ s g₁ y : G}

lemma rho_eq {g : G} (hg : g ∈ Gal F) : Matrix.GeneralLinearGroup.map D.ι (D.ρ g) = ρb g := D.ρ_eq g hg

lemma rho_hom (hR : Rsi F T E ρb) : IsHom (Gal F) D.ρ := fun a ha b hb => generalLinearGroup_map_injective₂ D.ι (by
  rw [map_mul, rho_eq D ((Gal F).mul_mem ha hb), rho_eq D ha, rho_eq D hb]; exact hR.ovr.1 a ha b hb)

lemma rho_pow (hR : Rsi F T E ρb) {g : G} (hg : g ∈ Gal F) (n : ℕ) : D.ρ (g ^ n) = D.ρ g ^ n := by
  induction n with
  | zero => simpa using (rho_hom D hR).one
  | succ n ih => rw [pow_succ, pow_succ, rho_hom D hR _ ((Gal F).pow_mem hg n) _ hg, ih]

lemma e_one {g : G} (hg : g ∈ Gal (AutomorphyLiftingStatement.cyc l)) : D.e g = 1 := by
  apply D.ι.injective
  rw [D.e_eq, map_one]
  obtain ⟨e, he, he'⟩ := eps_res (l := l) g
  have h1 : rs E (integralCyclotomicChar E g) = IsLocalRing.residue (Ol l) e := by
    simp only [rs, RingHom.comp_apply]
    congr 1
    exact Subtype.ext he.symm
  rw [h1, he', modCyclotomicCharacter_eq₂ (n := 1) fun z hz => by rw [pow_one]; exact PolarisedDeformation.df3.mem_Gal_cyc.1 hg z hz]
  simp

lemma fin_k (hR : Rsi F T E ρb) : Finite D.k := by
  have := (LocalLiftingRing.oEx l E hR.fd).1
  have hm : ∀ x, D.ι x ∈ (rs E).range := fun x => by rw [← D.rng]; exact ⟨x, rfl⟩
  exact Finite.of_injective (fun x => (⟨D.ι x, hm x⟩ : (rs E).range))
    fun x y h => D.ι.injective (congrArg Subtype.val h)

lemma two_ne (hR : Rsi F T E ρb) : (2 : kl l) ≠ 0 := by
  have : CharP (kl l) l := AutomorphicRepresentationsGL.LB.char_kl
  intro h
  have h2 := (CharP.cast_eq_zero_iff (kl l) l 2).1 (by exact_mod_cast h)
  have := Nat.le_of_dvd two_pos h2
  have := hR.big
  omega

variable {D} (h : Hy (T := T) D M θ X s₀ s g₁ y)
include h

lemma sq_mem {g : G} (hg : g ∈ Gal F) : g * g ∈ Gal M := by
  by_cases hM : g ∈ Gal M
  · exact (Gal M).mul_mem hM hM
  · exact h.qd.two g hg g hg hM hM

lemma gm_le : Gal M ≤ Gal F := Gal_anti h.qd.le

lemma s_conj {g : G} (hg : g ∈ Gal F) : s * g * s⁻¹ ∈ Gal F := cm_conj h.R.cm h.cj.1 hg
lemma s_conj' {g : G} (hg : g ∈ Gal F) : s⁻¹ * g * s ∈ Gal F := cm_conj' h.R.cm h.cj.1 hg

lemma unip_M {w : G} (hw : w ∈ Gal M) {e : ℕ} (he : D.ρ w ^ l ^ e = 1) : D.ρ w = 1 := by
  have : CharP (kl l) l := AutomorphicRepresentationsGL.LB.char_kl
  have hwF := gm_le h hw
  have h1 : (X * ρb w * X⁻¹) ^ l ^ e = 1 := by
    rw [conj_pow, ← rho_eq D hwF, ← map_pow, he, map_one, mul_one, mul_inv_cancel]
  have h2 := unip ((h.dg w hwF).1 hw) h1
  have h3 : ρb w = 1 := by simpa using h2
  exact generalLinearGroup_map_injective₂ D.ι (by rw [rho_eq D hwF, h3, map_one])

lemma exp_P : ∃ P : ℕ, ¬ l ∣ P ∧ 2 ∣ P ∧ P ≠ 0 ∧ ∀ g ∈ Gal F, D.ρ g ^ P = 1 := by
  have := fin_k D h.R
  have hc : Nat.card (GL (Fin 2) D.k) ≠ 0 := Nat.card_pos.ne'
  obtain ⟨e, o, ho, hoe⟩ := Nat.exists_eq_pow_mul_and_not_dvd hc l hl.out.ne_one
  have hl2 : ¬ l ∣ 2 := fun hd => by
    have := Nat.le_of_dvd two_pos hd; have := h.big; omega
  refine ⟨2 * o, fun hd => ((hl.out.dvd_mul).1 hd).elim hl2 ho, dvd_mul_right _ _, ?_, fun g hg => ?_⟩
  · rintro h0
    exact ho (by simp [(mul_eq_zero.1 h0).resolve_left two_ne_zero])
  have hw : (g * g) ^ o ∈ Gal M := (Gal M).pow_mem (sq_mem h hg) o
  have hgg : (g * g) ^ o = g ^ (2 * o) := by rw [pow_mul, pow_two]
  have := unip_M h hw (e := e) (by
    rw [hgg, rho_pow D h.R hg, ← pow_mul, show 2 * o * l ^ e = 2 * (l ^ e * o) by ring, ← hoe, pow_mul']
    rw [pow_card_eq_one', one_pow])
  rwa [hgg, rho_pow D h.R hg] at this

lemma lift_N (N : ℕ) {g : G} (hg : g ∈ Gal F ⊓ Gal (AutomorphyLiftingStatement.cyc l)) :
    ∃ g' ∈ Gal F ⊓ Gal (AutomorphyLiftingStatement.cyc (l ^ N)), D.ρ g' = D.ρ g ∧ D.ρ (s * g' * s⁻¹) = D.ρ (s * g * s⁻¹) := by
  obtain ⟨P, hP, -, hP0, hexp⟩ := exp_P h
  obtain ⟨t, m, ht⟩ := exists_w N hl.out hP hP0
  have key : ∀ {x : G}, x ∈ Gal F → D.ρ (x ^ (1 + P * t)) = D.ρ x := fun {x} hx => by
    rw [rho_pow D h.R hx, pow_add, pow_one, pow_mul, hexp x hx, one_pow, mul_one]
  refine ⟨g ^ (1 + P * t), ⟨(Gal F).pow_mem hg.1 _, ?_⟩, key hg.1, ?_⟩
  · have h1 : g ^ l ^ N ∈ Gal (AutomorphyLiftingStatement.cyc (l ^ (N + 1))) := pow_mem_cyc (e := 1) one_ne_zero
      (by have := h.big; omega) (by rw [pow_one]; exact hg.2)
    rw [ht, pow_mul]
    exact (Gal _).pow_mem (cyc_dvd (pow_dvd_pow l (Nat.le_succ N)) h1) m
  · rw [← conj_pow, key (s_conj h hg.1)]
end DerivedPatching.CocycleAveragingTwoByTwo
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation PolarisedDeformation.df3

noncomputable section
namespace DerivedPatching.CocycleAveragingTwoByTwo
variable {l : ℕ} [hl : Fact l.Prime] {E : Cf l} {F M : Fld} {T : Finset (Ideal Zb)} {ρb : Rep 2 (kl l)}
variable {D : AdjointTraceZero₂ E F ρb} {θ : G → (kl l)ˣ} {X : GL (Fin 2) (kl l)} {s₀ s g₁ y : G}
variable (h : Hy (T := T) D M θ X s₀ s g₁ y)
include h

lemma psi_mul {a b : G} (ha : a ∈ Gal F) (hb : b ∈ Gal F) :
    X * ρb (a * b) * X⁻¹ = (X * ρb a * X⁻¹) * (X * ρb b * X⁻¹) := by
  rw [h.R.ovr.1 a ha b hb]; group

lemma det_conj_eq_one_of_mem_cyclotomic {g : G} (hg : g ∈ Gal F ⊓ Gal (AutomorphyLiftingStatement.cyc l)) : (X * ρb g * X⁻¹).val.det = 1 := by
  show (X.val * (ρb g).val * X⁻¹.val).det = 1
  have := h.R.det g hg.1
  rw [← D.e_eq, e_one D hg.2, map_one, one_mul] at this
  rw [Matrix.det_units_conj, this]

lemma exists_conj_eq_diagonal_of_mem_Gal {w : G} (hw : w ∈ Gal M) : ∃ p q : kl l, p ≠ 0 ∧ q ≠ 0 ∧ (X * ρb w * X⁻¹).val = !![p, 0; 0, q] :=
  ⟨_, _, Units.ne_zero _, Units.ne_zero _, (h.dg w (gm_le h hw)).1 hw⟩

lemma y_F : y ∈ Gal F ⊓ Gal (AutomorphyLiftingStatement.cyc l) := ⟨gm_le h h.ym.1, h.ym.2⟩

lemma y_ne : ∃ t t' : kl l, t ≠ t' ∧ (X * ρb y * X⁻¹).val = !![t, 0; 0, t'] := by
  refine ⟨_, _, fun e => ?_, (h.dg y (y_F h).1).1 h.ym.1⟩
  have h1 := det_conj_eq_one_of_mem_cyclotomic h (y_F h)
  rw [(h.dg y (y_F h).1).1 h.ym.1, Matrix.det_fin_two] at h1
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_zero, sub_zero] at h1
  rw [← e] at h1
  have h2 : θ y ^ 2 = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, pow_two, h1, Units.val_one])
  have h3 := Nat.le_of_dvd two_pos (orderOf_dvd_of_pow_eq_one h2)
  have := h.ord; have := h.big
  omega

lemma hasDistinctEigenvalues_of_conj_residual {g : G} (hg : g ∈ Gal F) (hd : HasDistinctEigenvalues (X * ρb g * X⁻¹)) : HasDistinctEigenvalues (D.ρ g) :=
  hasDistinctEigenvalues_of_conj_map D.ι X (by rwa [rho_eq D hg])

lemma hasDistinctEigenvalues_of_not_mem_gal {g : G} (hg : g ∈ Gal F) (hn : g ∉ Gal M) : HasDistinctEigenvalues (D.ρ g) :=
  hasDistinctEigenvalues_of_conj_residual h hg (hasDistinctEigenvalues_of_antidiagonal (two_ne h.R) ((h.dg g hg).2 hn).1 ((h.dg g hg).2 hn).2)

lemma good_out {g : G} (hg : g ∈ Gal F) (hn : g ∉ Gal M) : HasDistinctEigenvalues (D.ρ g) ∧ HasDistinctEigenvalues (D.ρ (s * g * s⁻¹)) := by
  refine ⟨hasDistinctEigenvalues_of_not_mem_gal h hg hn, hasDistinctEigenvalues_of_not_mem_gal h (s_conj h hg) fun hm => hn ?_⟩
  simpa [mul_assoc] using h.nrm _ ((Gal _).inv_mem h.cj.1) _ hm

lemma good_in : ∃ g ∈ Gal M ⊓ Gal (AutomorphyLiftingStatement.cyc l), ∃ t t' : kl l, t ≠ t' ∧ (X * ρb g * X⁻¹).val = !![t, 0; 0, t'] ∧
    HasDistinctEigenvalues (X * ρb (s * g * s⁻¹) * X⁻¹) := by
  obtain ⟨t, t', ht, hy⟩ := y_ne h
  have hs := h.cj.1
  have m1 : s * y * s⁻¹ ∈ Gal M := h.nrm s hs y h.ym.1
  have m2 : s⁻¹ * y * s ∈ Gal M := by simpa using h.nrm s⁻¹ ((Gal _).inv_mem hs) y h.ym.1
  have c2 : s⁻¹ * y * s ∈ Gal (AutomorphyLiftingStatement.cyc l) := by simpa using cyc_normal (g := s⁻¹) h.ym.2
  obtain ⟨p₁, q₁, hp₁, hq₁, e₁⟩ := exists_conj_eq_diagonal_of_mem_Gal h m1
  obtain ⟨p₂, q₂, hp₂, hq₂, e₂⟩ := exists_conj_eq_diagonal_of_mem_Gal h m2
  have hb : s * (s⁻¹ * y * s) * s⁻¹ = y := by group
  by_cases c₁ : p₁ = q₁
  · by_cases c₂ : p₂ = q₂
    · have hF := gm_le h h.ym.1
      have hF' := gm_le h m2
      refine ⟨y * (s⁻¹ * y * s), ⟨(Gal M).mul_mem h.ym.1 m2, (Gal _).mul_mem h.ym.2 c2⟩, t * p₂, t' * q₂, ?_, ?_, ?_⟩
      · rw [← c₂]; exact fun e => ht (mul_right_cancel₀ hp₂ e)
      · rw [psi_mul h hF hF']; exact diagonal_mul_diagonal_val hy e₂
      · rw [show s * (y * (s⁻¹ * y * s)) * s⁻¹ = (s * y * s⁻¹) * y by group,
          psi_mul h (gm_le h m1) hF]
        refine hasDistinctEigenvalues_of_diagonal (diagonal_mul_diagonal_val e₁ hy) ?_
        rw [← c₁]; exact fun e => ht (mul_left_cancel₀ hp₁ e)
    · exact ⟨s⁻¹ * y * s, ⟨m2, c2⟩, p₂, q₂, c₂, e₂, by rw [hb]; exact hasDistinctEigenvalues_of_diagonal hy ht⟩
  · exact ⟨y, h.ym, t, t', ht, hy, hasDistinctEigenvalues_of_diagonal e₁ c₁⟩

lemma pick {Y : Matrix (Fin 2) (Fin 2) (kl l)} (hY : Y.trace = 0) (hne : Y ≠ 0) :
    ∃ σ ∈ Gal F ⊓ Gal (AutomorphyLiftingStatement.cyc l), HasDistinctEigenvalues (D.ρ σ) ∧ HasDistinctEigenvalues (D.ρ (s * σ * s⁻¹)) ∧ ((X * ρb σ * X⁻¹).val * Y).trace ≠ 0 := by
  by_cases hc : Y 0 1 ≠ 0 ∨ Y 1 0 ≠ 0
  · obtain ⟨t, t', ht, hy⟩ := y_ne h
    have hg := h.g₁m
    have hn := (h.dg g₁ hg.1).2 h.g₁n
    obtain ⟨n1, n2⟩ := anti_ne _ hn.1
    have hyF := y_F h
    rcases anti_pair ht hn.1 hn.2 n1 n2 hc with e | e
    · exact ⟨g₁, hg, (good_out h hg.1 h.g₁n).1, (good_out h hg.1 h.g₁n).2, e⟩
    · have hout : g₁ * y ∉ Gal M := fun hm => h.g₁n (by simpa using (Gal M).mul_mem hm ((Gal M).inv_mem h.ym.1))
      have hF := (Gal F).mul_mem hg.1 hyF.1
      refine ⟨g₁ * y, ⟨hF, (Gal _).mul_mem hg.2 hyF.2⟩, (good_out h hF hout).1, (good_out h hF hout).2, ?_⟩
      rw [psi_mul h hg.1 hyF.1, Units.val_mul, hy]; exact e
  · push Not at hc
    obtain ⟨g, hg, t, t', ht, e, hd⟩ := good_in h
    have hF := gm_le h hg.1
    refine ⟨g, ⟨hF, hg.2⟩, hasDistinctEigenvalues_of_conj_residual h hF (hasDistinctEigenvalues_of_diagonal e ht), hasDistinctEigenvalues_of_conj_residual h (s_conj h hF) hd, ?_⟩
    rw [e]; exact diag_tr ht hY hne hc.1 hc.2

lemma inv_Y {Y : Matrix (Fin 2) (Fin 2) (kl l)} (hY : Y.trace = 0)
    (hc : ∀ g ∈ Gal F ⊓ Gal (AutomorphyLiftingStatement.cyc l), (X * ρb g * X⁻¹).val * Y = Y * (X * ρb g * X⁻¹).val) : Y = 0 := by
  obtain ⟨t, t', ht, hy⟩ := y_ne h
  have hn := (h.dg g₁ h.g₁m.1).2 h.g₁n
  refine inv_zero (two_ne h.R) ht hn.1 hn.2 (anti_ne _ hn.1).1 hY ?_ (hc _ h.g₁m)
  rw [← hy]; exact hc _ (y_F h)
end DerivedPatching.CocycleAveragingTwoByTwo
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation PolarisedDeformation.df3

noncomputable section
namespace DerivedPatching.CocycleAveragingTwoByTwo
variable {l : ℕ} [hl : Fact l.Prime] {E : Cf l} {F M : Fld} {T : Finset (Ideal Zb)} {ρb : Rep 2 (kl l)}
variable {D : AdjointTraceZero₂ E F ρb} {θ : G → (kl l)ˣ} {X : GL (Fin 2) (kl l)} {s₀ s g₁ y : G}

def RestrictedRepHom (D : AdjointTraceZero₂ E F ρb) (hR : Rsi F T E ρb) : Gal F →* GL (Fin 2) D.k where
  toFun g := D.ρ g
  map_one' := (rho_hom D hR).one
  map_mul' g g' := rho_hom D hR g g.2 g' g'.2

def ConjugateRepHom (h : Hy (T := T) D M θ X s₀ s g₁ y) : Gal F →* GL (Fin 2) D.k where
  toFun g := D.ρ (s * g * s⁻¹)
  map_one' := by simpa using (rho_hom D h.R).one
  map_mul' g g' := by
    rw [← rho_hom D h.R _ (s_conj h g.2) _ (s_conj h g'.2)]
    congr 1
    show s * ((g : G) * g') * s⁻¹ = _
    group

def RepConjugateCyclotomicHom (h : Hy (T := T) D M θ X s₀ s g₁ y) : Gal F →* GL (Fin 2) D.k × GL (Fin 2) D.k × (ZMod (l ^ 1))ˣ :=
  (RestrictedRepHom D h.R).prod ((ConjugateRepHom h).prod ((kap l 1).comp (Gal F).subtype))

lemma tr_sl {k : Type} [Field k] (Z : sl2 k) : Z.1.trace = 0 := LinearMap.mem_ker.1 Z.2

section
variable (h : Hy (T := T) D M θ X s₀ s g₁ y)
include h

lemma eq_one_of_repConjugateCyclotomicHom {x : Gal F} (hx : RepConjugateCyclotomicHom h x = 1) :
    D.ρ x = 1 ∧ D.ρ (s * x * s⁻¹) = 1 ∧ (x : G) ∈ Gal (AutomorphyLiftingStatement.cyc l) := by
  refine ⟨congrArg Prod.fst hx, congrArg (fun z => z.2.1) hx, ?_⟩
  have h3 : (x : G) ∈ Gal (AutomorphyLiftingStatement.cyc (l ^ 1)) := mem_cyc_iff.2 (congrArg (fun z => z.2.2) hx)
  rwa [pow_one] at h3

lemma a_triv {x : G} (hF : x ∈ Gal F) (hc : x ∈ Gal (AutomorphyLiftingStatement.cyc l)) (h1 : D.ρ x = 1) (Z : sl2 D.k) :
    D.a' x Z = Z := by
  rw [D.tw x hF, e_one D hc, one_smul]
  apply Subtype.ext
  rw [D.inn x hF, h1]; simp

lemma card_k : (Nat.card (RepConjugateCyclotomicHom h).range : D.k) ≠ 0 := by
  have := fin_k D h.R
  have : CharP (kl l) l := AutomorphicRepresentationsGL.LB.char_kl
  have : CharP D.k l := (RingHom.charP_iff D.ι D.ι.injective l).2 inferInstance
  obtain ⟨P, hP, -, -, hexp⟩ := exp_P h
  have hn : ¬ l ∣ Nat.card (ZMod (l ^ 1))ˣ := fun hd => by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, pow_one, Nat.totient_prime hl.out] at hd
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hl.out.one_lt) hd
    have := hl.out.pos
    omega
  intro e
  rw [CharP.cast_eq_zero_iff D.k l] at e
  refine prime_not_dvd_card_of_pow_eq_one (P := P * Nat.card (ZMod (l ^ 1))ˣ) hl.out
    (fun hd => ((hl.out.dvd_mul).1 hd).elim hP hn) ?_ e
  rintro ⟨_, g, rfl⟩
  apply Subtype.ext
  show RepConjugateCyclotomicHom h g ^ (P * Nat.card (ZMod (l ^ 1))ˣ) = 1
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show D.ρ g ^ (P * _) = 1
    rw [pow_mul, hexp g g.2, one_pow]
  · show D.ρ (s * g * s⁻¹) ^ (P * _) = 1
    rw [pow_mul, hexp _ (s_conj h g.2), one_pow]
  · show kap l 1 g ^ (P * _) = 1
    rw [mul_comm, pow_mul, pow_card_eq_one', one_pow]

variable {c : Gal F → sl2 D.k} (hc : ∀ g g' : Gal F, c (g * g') = c g + D.a' g (c g'))
include hc

lemma c_one : c 1 = 0 := by
  have := hc 1 1
  rw [mul_one, show ((1 : Gal F) : G) = 1 from rfl, a_triv h (Gal F).one_mem (Gal _).one_mem
    (rho_hom D h.R).one] at this
  simpa using this

lemma c_conj (g x : Gal F) (hx : (x : G) ∈ Gal (AutomorphyLiftingStatement.cyc l)) (h1 : D.ρ x = 1) :
    c (g * x * g⁻¹) = D.a' g (c x) := by
  have e1 := hc g g⁻¹
  rw [mul_inv_cancel, c_one h hc] at e1
  rw [mul_assoc, hc, hc, a_triv h x.2 hx h1, map_add, add_left_comm, ← e1, add_zero]

lemma fix (g x : Gal F) (hx : (x : G) ∈ Gal (AutomorphyLiftingStatement.cyc l)) (h1 : D.ρ x = 1) (hK : c (g * x * g⁻¹ * x⁻¹) = 0) :
    D.a' g (c x) = c x := by
  have hu : (g * x * g⁻¹ : Gal F).1 ∈ Gal (AutomorphyLiftingStatement.cyc l) := cyc_normal hx
  have hr : D.ρ (g * x * g⁻¹ : Gal F).1 = 1 := by
    have : RestrictedRepHom D h.R (g * x * g⁻¹) = 1 := by
      rw [map_mul, map_mul, map_inv, show RestrictedRepHom D h.R x = 1 from h1]; simp
    exact this
  have e1 := hc x x⁻¹
  rw [mul_inv_cancel, c_one h hc, a_triv h x.2 hx h1] at e1
  rw [hc, a_triv h (g * x * g⁻¹ : Gal F).2 hu hr, c_conj h hc g x hx h1] at hK
  rw [eq_neg_of_add_eq_zero_right e1.symm] at hK
  exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact hK)

lemma van {N : ℕ} (hK : ∀ τ : Gal F, RepConjugateCyclotomicHom h τ = 1 → (τ : G) ∈ Gal (AutomorphyLiftingStatement.cyc (l ^ N)) → c τ = 0) (x : Gal F)
    (hx : RepConjugateCyclotomicHom h x = 1) : c x = 0 := by
  obtain ⟨h1, -, h3⟩ := eq_one_of_repConjugateCyclotomicHom h hx
  have hfix : ∀ g : Gal F, D.a' g (c x) = c x := fun g => fix h hc g x h3 h1 (hK _
    (by simp [map_mul, map_inv, hx]) (by
      rw [mem_cyc_iff]
      show kap l N ((g : G) * x * (g : G)⁻¹ * (x : G)⁻¹) = 1
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_cancel_comm, mul_inv_cancel]))
  by_contra hne
  refine Y_ne D.ι X (x := (c x).1) (fun e => hne (Subtype.ext e)) (inv_Y h (tr_Y D.ι X _ (tr_sl _)) fun g hg => ?_)
  have e := hfix ⟨g, hg.1⟩
  rw [D.tw g hg.1, e_one D hg.2, one_smul] at e
  have e' := congrArg Subtype.val e
  rw [D.inn g hg.1] at e'
  have hcomm : (D.ρ g).val * (c x).1 = (c x).1 * (D.ρ g).val := by
    conv_rhs => rw [← e']
    simp [Matrix.mul_assoc]
  rw [← rho_eq D hg.1, conj_l, conj_r, hcomm]

end

section
variable (h : Hy (T := T) D M θ X s₀ s g₁ y)
include h

lemma part1 (N : ℕ) : ∃ σ ∈ Gal F ⊓ Gal (AutomorphyLiftingStatement.cyc (l ^ N)), HasDistinctEigenvalues (D.ρ σ) ∧ HasDistinctEigenvalues (D.ρ (s * σ * s⁻¹)) := by
  obtain ⟨σ, hσ, e1, e2⟩ := lift_N h N h.g₁m
  have := good_out h h.g₁m.1 h.g₁n
  exact ⟨σ, hσ, e1 ▸ this.1, e2 ▸ this.2⟩

lemma part2 (N : ℕ) {c : Gal F → sl2 D.k} (hc : ∀ g g' : Gal F, c (g * g') = c g + D.a' g (c g'))
    (hnc : ¬ ∃ m, ∀ g : Gal F, c g = D.a' g m - m) :
    ∃ σ : Gal F, σ.1 ∈ Gal (AutomorphyLiftingStatement.cyc (l ^ N)) ∧ HasDistinctEigenvalues (D.ρ σ) ∧ HasDistinctEigenvalues (D.ρ (s * σ * s⁻¹)) ∧
      ((D.ρ σ).val * (c σ).1).trace ≠ 0 := by
  obtain ⟨τ, hτ, hτN, hτc⟩ : ∃ τ : Gal F, RepConjugateCyclotomicHom h τ = 1 ∧ (τ : G) ∈ Gal (AutomorphyLiftingStatement.cyc (l ^ N)) ∧ c τ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have := fin_k D h.R
    exact hnc (cob (RepConjugateCyclotomicHom h) (fun g => (D.a' g).toLinearMap) c hc (van h hc hcon) (card_k h))
  obtain ⟨t1, t2, t3⟩ := eq_one_of_repConjugateCyclotomicHom h hτ
  obtain ⟨σ₁, hσ₁, d1, d2, tr1⟩ := pick h (tr_Y D.ι X _ (tr_sl (c τ)))
    (Y_ne D.ι X (x := (c τ).1) fun e => hτc (Subtype.ext e))
  rw [← rho_eq D hσ₁.1, tr_map] at tr1
  have tr2 : ((D.ρ σ₁).val * (c τ).1).trace ≠ 0 := fun e => tr1 (by rw [e, map_zero])
  obtain ⟨σ₀, hσ₀, e1, e2⟩ := lift_N h N hσ₁
  rw [← e1] at d1 tr2
  rw [← e2] at d2
  by_cases hz : ((D.ρ σ₀).val * (c ⟨σ₀, hσ₀.1⟩).1).trace = 0
  · have r1 : D.ρ (τ * ⟨σ₀, hσ₀.1⟩ : Gal F) = D.ρ σ₀ := by
      have := (RestrictedRepHom D h.R).map_mul τ ⟨σ₀, hσ₀.1⟩
      rw [show RestrictedRepHom D h.R τ = 1 from t1, one_mul] at this
      exact this
    have r2 : D.ρ (s * (τ * ⟨σ₀, hσ₀.1⟩ : Gal F) * s⁻¹) = D.ρ (s * σ₀ * s⁻¹) := by
      have := (ConjugateRepHom h).map_mul τ ⟨σ₀, hσ₀.1⟩
      rw [show ConjugateRepHom h τ = 1 from t2, one_mul] at this
      exact this
    refine ⟨τ * ⟨σ₀, hσ₀.1⟩, (Gal _).mul_mem hτN hσ₀.2, r1 ▸ d1, r2 ▸ d2, ?_⟩
    rw [r1, hc, a_triv h τ.2 t3 t1]
    show ((D.ρ σ₀).val * ((c τ).1 + (c ⟨σ₀, hσ₀.1⟩).1)).trace ≠ 0
    rwa [Matrix.mul_add, Matrix.trace_add, hz, add_zero]
  · exact ⟨⟨σ₀, hσ₀.1⟩, hσ₀.2, d1, d2, hz⟩
end
end DerivedPatching.CocycleAveragingTwoByTwo

open DerivedPatching.CocycleAveragingTwoByTwo in
theorem DerivedPatching.G.enormousImage_holds : DerivedPatching.G.EnormousImage := by
  rintro l _ E F T ρb D hR hl - ⟨M, θ, hq, hn, ⟨X, s₀, hs₀, -, hdg⟩, ⟨g₁, hg₁, hg₁'⟩, ⟨y, hy, ho⟩⟩ N s hs
  have h : Hy (T := T) D M θ X s₀ s g₁ y := ⟨hR, hl, hq, hn, hdg, hs₀, hg₁, hg₁', hy, ho, hs⟩
  exact ⟨part1 h N, fun c hc hnc => part2 h N hc.1 hnc⟩

end
end
