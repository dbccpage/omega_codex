import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.HeckeTranslates.ThetaRecurrenceStatements
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.ProductsAndHeckeTranslates
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Homomorphisms

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Hecke
open Filter Topology Matrix ProP.Family ProP.Family.Varieties
open ProP.Count (Mat)
open Motives.Subvarieties (intCast_mul intCast_smul riemannForm_mul_self riemannForm_map)

variable {a b c g : ℕ} {R : Type} [CommRing R] {ι : ℂ ≃+* ℂ_[2]}

namespace Homomorphisms

theorem rosati_sub (φ ψ : Matrix (Fin (b + b)) (Fin (a + a)) R) : rosati (φ - ψ) = rosati φ - rosati ψ := by
  rw [eq_sub_iff_add_eq, ← rosati_add, sub_add_cancel]

theorem rosati_mul_eq_smul {T : Mat (g + g) R} {n : R} :
    rosati T * T = n • 1 ↔ Tᵀ * riemannForm R g * T = n • riemannForm R g := by
  refine ⟨fun h => by simp [← riemannForm_mul_rosati, mul_assoc, h], fun h => ?_⟩
  rw [mul_assoc] at h
  simp [rosati, mul_assoc, h, riemannForm_mul_self]

theorem rosati_mul_eq_one {T : Mat (g + g) R} (h : Tᵀ * riemannForm R g * T = riemannForm R g) :
    rosati T * T = 1 := by
  simpa using (rosati_mul_eq_smul (T := T) (n := 1)).2 (by simpa)

def Intertwines (y : Mat b R) (x : Mat a R) (φ φ' : Matrix (Fin b) (Fin a) ℤ) : Prop :=
  y * φ.map (Int.cast : ℤ → R) = φ'.map (Int.cast : ℤ → R) * x

namespace Intertwines
variable {x : Mat a R} {y : Mat b R} {z : Mat c R} {φ φ' : Matrix (Fin b) (Fin a) ℤ}

theorem mul {ψ ψ'} (k : Intertwines z y ψ ψ') (h : Intertwines y x φ φ') :
    Intertwines z x (ψ * φ) (ψ' * φ') := by
  rw [Intertwines, intCast_mul, intCast_mul, ← Matrix.mul_assoc, k, Matrix.mul_assoc, h, Matrix.mul_assoc]

theorem sub {ψ ψ'} (k : Intertwines y x ψ ψ') (h : Intertwines y x φ φ') :
    Intertwines y x (ψ - φ) (ψ' - φ') := by
  simp only [Intertwines, Matrix.map_sub _ (Int.cast_sub (R := R)), Matrix.mul_sub, Matrix.sub_mul]
  rw [h, k]

theorem adjoint {x : Mat (a + a) R} {y : Mat (b + b) R} {φ φ'} (h : Intertwines y x φ φ')
    (hx : rosati x * x = 1) (hy : rosati y * y = 1) : Intertwines x y (rosati φ) (rosati φ') := by
  have := congrArg (fun M => x * rosati M * y) h
  simp only [rosati_mul, Matrix.mul_assoc, hy, Matrix.mul_one] at this
  rw [Intertwines, rosati_map, rosati_map, this, ← Matrix.mul_assoc, mul_eq_one_comm.1 hx, Matrix.one_mul]

variable [IsDomain R] [CharZero R] {P P' Q Q' : Mat a ℤ} {n : ℤ}

theorem affine_iff (m : ℤ) (hn : n ≠ 0) :
    Intertwines x x (m • 1 + n • P) (m • 1 + n • P') ↔ Intertwines x x P P' := by
  simp only [Intertwines, Matrix.map_add _ (Int.cast_add (R := R)), intCast_smul]
  simp [mul_add, add_mul, hn]

theorem inv (h : Intertwines x x P P') (hn : n ≠ 0) (k : P * Q = n • 1) (k' : Q' * P' = n • 1) :
    Intertwines x x Q Q' := by
  have : Q'.map (Int.cast : ℤ → R) * x * (P * Q).map Int.cast =
      (Q' * P').map Int.cast * x * Q.map Int.cast := by
    simp only [intCast_mul, mul_assoc]
    rw [← mul_assoc x, h, mul_assoc]
  rw [k, k', intCast_smul] at this
  simpa [Intertwines, hn] using this.symm

omit [IsDomain R] in
theorem det_eq (h : Intertwines x x P P') (hx : IsUnit x.det) : P.det = P'.det :=
  Int.cast_injective (α := R) <| hx.mul_left_cancel <| by
    rw [Int.cast_det, Int.cast_det, ← det_mul, h, det_mul, mul_comm]

end Intertwines

structure IsCayley (Z M : Mat a ℤ) (D : ℕ) : Prop where
  odd : Odd D
  left : ((1 : ℤ) • 1 + (-16 : ℤ) • Z) * ((D : ℤ) • 1 + (1 : ℤ) • M) = (2 * D : ℤ) • 1
  right : ((D : ℤ) • 1 + (1 : ℤ) • M) * ((1 : ℤ) • 1 + (-16 : ℤ) • Z) = (2 * D : ℤ) • 1

theorem IsCayley.intertwines_iff [IsDomain R] [CharZero R] {Z Z' M M' : Mat a ℤ} {D : ℕ}
    (h : IsCayley Z M D) (h' : IsCayley Z' M' D) {x : Mat a R} :
    Intertwines x x M M' ↔ Intertwines x x Z Z' := by
  have hD : (2 * D : ℤ) ≠ 0 := by simp [h.odd.pos.ne']
  rw [← Intertwines.affine_iff (P := M) D one_ne_zero, ← Intertwines.affine_iff (P := Z) (n := -16) 1 (by simp)]
  exact ⟨fun k => k.inv hD h.right h'.left, fun k => k.inv hD h.left h'.right⟩

theorem IsCayley.isHom {Z M : Mat (g + g) ℤ} {D : ℕ} {Ω : Mat g ℂ} (h : IsCayley Z M D)
    (hΩ : IsPeriodMatrix Ω) (hZ : IsHom Ω Ω Z) : IsHom Ω Ω M := by
  rw [Motives.Subvarieties.isHom_iff hΩ hΩ, eq_comm] at hZ ⊢
  exact (h.intertwines_iff h).2 hZ

theorem exists_isCayley {Z : Mat (g + g) ℤ} (hZ : rosati Z = -Z) {D : ℕ}
    (hD : D = ((1 : ℤ) • 1 + (-16 : ℤ) • Z).det ^ 2) : ∃ M, IsCayley Z M D ∧ IsOddSymplectic M D := by
  have odd : Odd D := by
    rw [← Int.odd_coe_nat, hD, one_smul, det_one_add_smul]
    exact ((odd_one.add_even (.mul_left (by decide) _)).add_even (.mul_left (by decide) _)).pow
  obtain ⟨Q, hl, hr⟩ : ∃ Q, ((1 : ℤ) • 1 + (-16 : ℤ) • Z) * Q = (D : ℤ) • 1 ∧
      Q * ((1 : ℤ) • 1 + (-16 : ℤ) • Z) = (D : ℤ) • 1 := by
    generalize (1 : ℤ) • 1 + (-16 : ℤ) • Z = P at hD
    exact ⟨P.det • P.adjugate, by
      simp only [Matrix.mul_smul, Matrix.smul_mul, mul_adjugate, adjugate_mul, smul_smul, hD, sq, and_self]⟩
  refine ⟨(2 : ℤ) • Q - (D : ℤ) • 1, ⟨odd, ?_, ?_⟩, odd, ?_, Z * Q, ?_⟩
  · rw [one_smul ℤ (_ - _), add_sub_cancel, Matrix.mul_smul, hl, smul_smul]
  · rw [one_smul ℤ (_ - _), add_sub_cancel, Matrix.smul_mul, hr, smul_smul]
  · rw [← natCast_zsmul _ (D ^ 2), ← rosati_mul_eq_smul]
    have h₁ := congrArg (rosati Q * ·) hl
    have h₂ := congrArg (rosati · * Q) hl
    simp only [rosati_sub, rosati_add, rosati_smul, rosati_mul, rosati_one, hZ, mul_add, add_mul, mul_sub,
      sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul, mul_neg, neg_mul, mul_assoc] at h₁ h₂ ⊢
    linear_combination (norm := module) (2 : ℤ) • h₁ + (2 : ℤ) • h₂
  · simp only [add_mul, Matrix.smul_mul, one_mul] at hl
    linear_combination (norm := module) (2 : ℤ) • hl

theorem map_intCast {R' : Type} [CommRing R'] (f : R →+* R') (M : Mat a ℤ) :
    (M.map Int.cast).map f = M.map Int.cast := by
  ext; simp

theorem ext_of_toZModPow {l : ℕ} [Fact l.Prime] {M N : Mat a ℤ_[l]}
    (h : ∀ n, M.map (PadicInt.toZModPow n) = N.map (PadicInt.toZModPow n)) : M = N :=
  Matrix.ext fun i j => PadicInt.ext_of_toZModPow.1 fun n => congrFun₂ (h n) i j

theorem exists_eq_smul {N : ℤ} (hN : Odd N) {M : Mat a ℤ} (h : ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ n,
    l ^ n ∣ N.natAbs → M.map (Int.cast : ℤ → ZMod (l ^ n)) = 0) : ∃ K, M = N • K := by
  have H i j : N ∣ M i j := by
    refine Int.natAbs_dvd_natAbs.1 ((Nat.dvd_iff_prime_pow_dvd_dvd _ _).2 fun l n hl hn => ?_)
    obtain rfl | h0 := eq_or_ne n 0
    · simp
    have := Fact.mk hl
    exact Int.natCast_dvd.1 <| (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 <|
      congrFun₂ (h l (hN.natAbs.ne_two_of_dvd_nat ((dvd_pow_self l h0).trans hn)) n hn) i j
  choose K hK using H
  exact ⟨of K, Matrix.ext hK⟩

section regular
variable {ε : ℝ} {Ω Ω' : Mat g ℂ} {t : Transport ι ε Ω Ω'}

theorem weilPairing_rosati_mul_tate (ht : t.IsRegular) {l : ℕ} [hp : Fact l.Prime] (hl : l ≠ 2) :
    rosati (t.tate l) * t.tate l = 1 := by
  refine rosati_mul_eq_one (ext_of_toZModPow fun n => ?_)
  rw [← riemannForm_map ℤ_[l], Matrix.map_mul, Matrix.map_mul, transpose_map, map_intCast, ht.map_tate_of_ne_two l hl,
    ← transpose_map, ← intCast_mul, ← intCast_mul, ht.label_symplectic _ (hp.out.odd_of_ne_two hl).pow,
    riemannForm_map]

theorem exists_label_mul (ht : t.IsRegular) {M M'} {N : ℕ} (hN : Odd N)
    (h : ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → Intertwines (t.tate l) (t.tate l) M M') :
    ∃ K, t.label N * M = M' * t.label N + N • K := by
  simp only [← sub_eq_iff_eq_add', ← natCast_zsmul]
  refine exists_eq_smul (by simpa) fun l _ hl n hn => ?_
  rw [Matrix.map_sub _ Int.cast_sub, sub_eq_zero, intCast_mul, intCast_mul, ht.label_of_dvd _ _ hN hn]
  simpa only [Matrix.map_mul, map_intCast, ht.map_tate_of_ne_two l hl] using
    congrArg (·.map (PadicInt.toZModPow n)) (h l hl)

theorem eventually_le (h : 0 < ε) : ∀ᶠ δ in 𝓝[>] 0, δ ≤ ε := (eventually_le_nhds h).filter_mono nhdsWithin_le_nhds

theorem eventually_isRegular (regular : TransportsAreRegular ι) (hg : 0 < g) (hΩ : IsPeriodMatrix Ω) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ {Ω'} (t : Transport ι ε Ω Ω'), t.IsRegular :=
  let ⟨_, h, H⟩ := regular g Ω hg hΩ
  (eventually_le h).mono H

theorem eventually_skew (regular : TransportsAreRegular ι) (unitaries : UnitaryEndomorphismsAreHorizontal ι) (hg : 0 < g)
    (hΩ : IsPeriodMatrix Ω) {Z} (hZ : IsHom Ω Ω Z) (sZ : rosati Z = -Z) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ {Ω' Z'} (t : Transport ι ε Ω Ω'), IsHom Ω' Ω' Z' → rosati Z' = -Z' →
      (∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → Intertwines (t.tate l) (t.tate l) Z Z') →
      Intertwines t.deRham t.deRham Z Z' := by
  obtain ⟨D, hD⟩ := Int.eq_ofNat_of_zero_le (sq_nonneg ((1 : ℤ) • 1 + (-16 : ℤ) • Z).det)
  obtain ⟨M, C, hM⟩ := exists_isCayley sZ hD.symm
  obtain ⟨δ, hδ, H⟩ := unitaries g D M Ω hg hΩ hM (C.isHom hΩ hZ)
  filter_upwards [eventually_le hδ, eventually_isRegular regular hg hΩ] with ε hε reg Ω' Z' t hZ' sZ' h
  rw [((Intertwines.affine_iff 1 (by simp)).2 (h 3 (by simp))).det_eq
    (isUnit_det_of_left_inverse (weilPairing_rosati_mul_tate (reg t) (by simp)))] at hD
  obtain ⟨M', C', hM'⟩ := exists_isCayley sZ' hD.symm
  exact (C.intertwines_iff C').1 <| H Ω' (t.mono hε) M' hM' (C'.isHom t.isPeriodMatrix hZ') <|
    exists_label_mul (reg t) C.odd.pow fun l _ hl => (C.intertwines_iff C').2 (h l hl)

end regular

section products
variable (A : Mat a ℂ) (B : Mat b ℂ)

theorem snd_mul_inl : (product A B).snd * (product A B).inl = 0 := by
  ext; simp [product, mul_apply, one_apply]

theorem rosati_inr : rosati (product A B).inr = (product A B).snd := by
  have h : (product A B).snd * riemannForm ℤ (a + b) = riemannForm ℤ b * (product A B).snd := by
    rw [riemannForm_prod]; exact snd_mul_prodMatrix A B _ _
  rw [rosati, show (product A B).inrᵀ = (product A B).snd by simp [product], Matrix.mul_assoc, h]
  simp [← Matrix.mul_assoc, riemannForm_mul_self]

def skew (φ : Matrix (Fin (b + b)) (Fin (a + a)) ℤ) : Mat (a + b + (a + b)) ℤ :=
  (product A B).inr * φ * (product A B).fst - rosati ((product A B).inr * φ * (product A B).fst)

theorem rosati_skew (φ) : rosati (skew A B φ) = -skew A B φ := by
  rw [skew, rosati_sub, rosati_rosati, neg_sub]

theorem snd_mul_skew_mul_inl (φ) : (product A B).snd * skew A B φ * (product A B).inl = φ := by
  simp only [skew, rosati_mul, rosati_inr, Matrix.mul_assoc, Matrix.sub_mul, snd_mul_inl, Matrix.mul_zero,
    sub_zero, (product A B).fst_mul_inl, Matrix.mul_one]
  rw [← Matrix.mul_assoc, (product A B).snd_mul_inr, Matrix.one_mul]

variable {A B} in
theorem isHom_skew (h : IsPeriodMatrix (prod A B)) {φ} (hφ : IsHom A B φ) :
    IsHom (prod A B) (prod A B) (skew A B φ) :=
  have k := isHom_mul (isHom_mul (product A B).isHom_inr hφ) (product A B).isHom_fst
  isHom_sub k (isHom_rosati h h k)

end products
end Homomorphisms

open Homomorphisms in
theorem homsAreHorizontal (regular : TransportsAreRegular ι) (products : ProductFacts ι)
    (unitaries : UnitaryEndomorphismsAreHorizontal ι) : HomsAreHorizontal ι := by
  intro a b A B φ ha hb hA hB hφ
  have hP := isPeriodMatrix_prod hA hB
  refine (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := .Ioi 0) |>.and ?_).exists
  filter_upwards [eventually_mem_nhdsWithin, eventually_isRegular regular ha hA,
    eventually_isRegular regular hb hB, eventually_isRegular regular (by omega) hP,
    eventually_skew regular unitaries (by omega) hP (isHom_skew hP hφ) (rosati_skew A B φ)]
    with ε hε rA rB rP H A' B' x y φ' hφ' h
  obtain ⟨z, hz, label⟩ := products.transport hε hA hB x y
  have key := H z (isHom_skew z.isPeriodMatrix hφ') (rosati_skew A' B' φ') fun l _ hl => by
    have e : z.tate l = prodMatrix (x.tate l) (y.tate l) := ext_of_toZModPow fun n => by
      rw [prodMatrix_map, (rP z).map_tate_of_ne_two l hl, (rA x).map_tate_of_ne_two l hl, (rB y).map_tate_of_ne_two l hl, label]
      exact prodMatrix_map _ _ (Int.castRingHom (ZMod (l ^ n)))
    have k := (Intertwines.mul (prodMatrix_mul_inr A B (x.tate l) _) (h l hl)).mul
      (fst_mul_prodMatrix A B _ (y.tate l)).symm
    rw [← e] at k
    exact k.sub (k.adjoint (weilPairing_rosati_mul_tate (rP z) hl) (weilPairing_rosati_mul_tate (rP z) hl))
  rw [hz] at key
  rw [← snd_mul_skew_mul_inl A B φ, ← snd_mul_skew_mul_inl A' B' φ']
  exact (Intertwines.mul (snd_mul_prodMatrix A B _ _).symm key).mul (prodMatrix_mul_inl A B _ _)

end MainClauses.AnabelianReciprocity.ProP.Two.Hecke
