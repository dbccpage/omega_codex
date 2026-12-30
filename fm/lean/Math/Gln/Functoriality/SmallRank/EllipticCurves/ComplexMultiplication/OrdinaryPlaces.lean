import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.RationalEndomorphisms
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ChebotarevDegreeOne
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Main
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.DihedralCase
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField EllipticTateModule
open scoped Classical Matrix
noncomputable section
namespace TotallyRealModularity.X.G

theorem ordinaryDegreeOnePlaces_holds : OrdinaryDegreeOnePlaces := by
  intro k K W B hW kK fK
  have := hW.fd
  obtain ⟨-, -, -, tx, tl⟩ := EllipticTateModule.L.existenceProperty k W hW
  have f3 := (tx 3 (by norm_num)).1
  obtain ⟨B₀, hB₀⟩ := (EllipticTateModule.L.goodReductionBasics₂ k W hW).1
  obtain ⟨P, hm, off, hD, -, φ, hφ, hN⟩ := TotallyRealModularity.chebotarevDegreeOne_holds K (tf k W 3 ⊔ K) le_sup_right (fd_sup f3 fK) 1 (one_mem _)
    (B ∪ B₀ ∪ {2, 3})
  have φN : φ ∈ Gal (tf k W 3 ⊔ K) := by simpa using inv_mem hN
  obtain ⟨p, hp, pP⟩ := EllipticTateModule.GoodReductionValuationRing.exp hm
  have := hm
  have hl : loc k P ≤ Gal K := fun g hg => hD hg.1
  have q : normOfPlaceUnder k P = p := (EllipticTateModule.GoodReductionValuationRing.placeNorm_eq_of_local_le_gal (k := ⊥) bot_le fun g hg => Gal_anti kK (hD hg.1)).trans (card_bot hp hm pP)
  have hφk : IsFrob k P φ := ⟨Gal_anti kK hφ.1, by
    have e := EllipticTateModule.GoodReductionValuationRing.placeNorm_eq_of_local_le_gal kK hl
    intro x; have := hφ.2 x; unfold normOfPlaceUnder at e; rwa [e] at this⟩
  obtain ⟨a, ha⟩ := hB₀ P hm fun q h h' => off q (by simp [h]) h'
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have lP : ((3 : ℕ) : Zb) ∉ P := off 3 (by simp) (by norm_num)
  have p2 : ((2 : ℕ) : Zb) ∉ P := off 2 (by simp) (by norm_num)
  obtain ⟨⟨e, ρ, hT⟩, hh⟩ := tl 3
  have t := ((EllipticTateModule.L.tateModuleGoodReduction₂ 3 k W e ρ P a hW hT hm ha lP).2 φ hφk).1
  have d := ((hh e ρ hT).2.2.1 1 φ hφk.1).1 (by simpa using Gal_anti le_sup_left φN)
  have d2 : ((3 : ℕ) : ℤ_[3]) ^ 1 ∣ ((a - 2 : ℤ) : ℤ_[3]) := by
    convert dvd_add (d 0 0) (d 1 1) using 1
    simp only [Int.cast_sub, ← t, Matrix.trace_fin_two, Matrix.sub_apply, Matrix.one_apply_eq]; push_cast; ring
  have a0 : a ≠ 0 := fun c => by
    rw [PadicInt.pow_p_dvd_int_iff, c] at d2; norm_num at d2
  have b := ((EllipticTateModule.L.goodReductionBasics₂ k W hW).2 P a hm ha).2.2.1
  rw [q] at b
  have p5 : 5 ≤ p := by
    have h2 : p ≠ 2 := by rintro rfl; exact p2 pP
    have h3 : p ≠ 3 := by rintro rfl; exact lP pP
    have h4 : p ≠ 4 := by rintro rfl; norm_num at hp
    have := hp.two_le; omega
  have nd : ¬ (p : ℤ) ∣ a := fun c => by
    have := Int.le_of_dvd (by positivity) (pow_dvd_pow_of_dvd c 2)
    have : (5 : ℤ) ≤ p := by exact_mod_cast p5
    nlinarith
  exact ⟨P, p, a, φ, hm, fun q h => off q (by simp [h]), hp, pP, q, ha, hφk, Gal_anti le_sup_right φN, nd,
    b.lt_of_ne fun c => nd ((Nat.prime_iff_prime_int.1 hp).dvd_of_dvd_pow (c ▸ dvd_mul_left _ _))⟩


lemma minors_eq_zero_of_discr_ne_zero {F : Type} [Field F] [CharZero F] {p q r a b c d e f : F} (E1 : 2 * p * a + q * c + r * b = 0)
    (E2 : 2 * p * d + q * f + r * e = 0) (E3 : p * (b * f - c * e) + q * (c * d - a * f) + r * (a * e - b * d) = 0)
    (hD : p ^ 2 + q * r ≠ 0) : b * f - c * e = 0 ∧ a * e - b * d = 0 ∧ c * d - a * f = 0 := by
  have I : r * (a * e - b * d) - q * (c * d - a * f) = 0 := by linear_combination a * E2 - d * E1
  have II : 2 * p * (c * d - a * f) - r * (b * f - c * e) = 0 := by linear_combination c * E2 - f * E1
  have III : q * (b * f - c * e) - 2 * p * (a * e - b * d) = 0 := by linear_combination b * E2 - e * E1
  have u1 : b * f - c * e = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left hD
    linear_combination p * E3 + r * III + p * I
  have ru : r * (a * e - b * d) = 0 := by linear_combination (E3 + I - p * u1) / 2
  have qu : q * (c * d - a * f) = 0 := by linear_combination ru - I
  have pu2 : p * (a * e - b * d) = 0 := by linear_combination (q * u1 - III) / 2
  have pu3 : p * (c * d - a * f) = 0 := by linear_combination (II + r * u1) / 2
  refine ⟨u1, (mul_eq_zero.1 ?_).resolve_left hD, (mul_eq_zero.1 ?_).resolve_left hD⟩
  · linear_combination p * pu2 + q * ru
  · linear_combination p * pu3 + r * qu

lemma exists_proportional_of_minors_eq_zero {F : Type} [Field F] {a b c d e f : F} (h1 : b * f - c * e = 0) (h2 : a * e - b * d = 0)
    (h3 : c * d - a * f = 0) (h : d ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0) : ∃ y, a = y * d ∧ b = y * e ∧ c = y * f := by
  rcases h with h | h | h
  · exact ⟨a / d, by field_simp, by field_simp; linear_combination -h2, by field_simp; linear_combination h3⟩
  · exact ⟨b / e, by field_simp; linear_combination h2, by field_simp, by field_simp; linear_combination -h1⟩
  · exact ⟨c / f, by field_simp; linear_combination -h3, by field_simp; linear_combination h1, by field_simp⟩

lemma alg {F : Type} [Field F] [CharZero F] (S X Y : Matrix (Fin 2) (Fin 2) F) (hS : S.det ≠ 0) (h0 : S.trace = 0)
    (h1 : (S * X).trace = 0) (h2 : (S * Y).trace = 0) (h3 : (S * X * Y).trace = 0) (h4 : (S * Y * X).trace = 0)
    (hY : Y.trace ^ 2 ≠ 4 * Y.det) :
    ∃ y : F, (2 : F) • X - X.trace • 1 = y • ((2 : F) • Y - Y.trace • 1) := by
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at h0 h1 h2 h3 h4
  rw [Matrix.det_fin_two] at hS hY
  rw [Matrix.trace_fin_two] at hY
  have s : S 1 1 = -S 0 0 := by linear_combination h0
  rw [s] at h1 h2 h3 h4 hS
  obtain ⟨u1, u2, u3⟩ := minors_eq_zero_of_discr_ne_zero (p := S 0 0) (q := S 0 1) (r := S 1 0) (a := X 0 0 - X 1 1) (b := 2 * X 0 1)
    (c := 2 * X 1 0) (d := Y 0 0 - Y 1 1) (e := 2 * Y 0 1) (f := 2 * Y 1 0) (by linear_combination 2 * h1)
    (by linear_combination 2 * h2) (by linear_combination 2 * (h3 - h4)) (fun c => hS (by linear_combination -c))
  have nz : Y 0 0 - Y 1 1 ≠ 0 ∨ 2 * Y 0 1 ≠ 0 ∨ 2 * Y 1 0 ≠ 0 := by
    by_contra c
    simp only [not_or, not_not] at c
    obtain ⟨c1, c2, c3⟩ := c
    apply hY
    have : Y 0 1 = 0 := by linear_combination c2 / 2
    rw [this]; linear_combination (Y 0 0 - Y 1 1 + 0) * c1
  obtain ⟨y, e1, e2, e3⟩ := exists_proportional_of_minors_eq_zero u1 u2 u3 nz
  refine ⟨y, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.trace_fin_two]
  · linear_combination e1
  · linear_combination e2
  · linear_combination e3
  · linear_combination -e1


section tr
variable {l : ℕ} [Fact l.Prime] {F M : Fld} {W : WeierstrassCurve Qb}

lemma trace_eq_zero_of_notMem_gal (hO : IsEllipticCurveOver F W) (hQ : EllipticTateModule.IsQuadraticExtensionFld F M) {B : Finset ℕ}
    (hD : ∀ P : Ideal Zb, P.IsMaximal → Off B P → ¬ loc F P ≤ Gal M → GoodAt F W P 0)
    {e} {ρ : Rep 2 ℤ_[l]} (hρ : Tate F W e ρ) {g : G} (hg : g ∈ Gal F) (hg' : g ∉ Gal M) :
    (ρ g).val.trace = 0 := by
  classical
  have := hO.fd
  have := hQ.fd
  obtain ⟨-, -, -, ht, hl⟩ := EllipticTateModule.L.existenceProperty F W hO
  obtain ⟨hom, -, hdiv, -⟩ := (hl l).2 e ρ hρ
  refine EllipticTateModule.DihedralCaseInduction.dvd_zero_of fun n => ?_
  have hn : l ^ n ≠ 0 := pow_ne_zero _ (Fact.out : l.Prime).ne_zero
  obtain ⟨fT, gT, mT⟩ := ht (l ^ n) hn
  have hN : GalOver F (M ⊔ tf F W (l ^ n)) := ⟨hQ.le.trans le_sup_left, fun a ha b hb => by
    rw [Gal_sup] at hb ⊢
    exact ⟨EllipticTateModule.DihedralCaseInduction.QuadraticExtensionNormal.nrm hQ ha hb.1, gT.2 a ha b hb.2⟩⟩
  obtain ⟨P, hP, hB, -, φ, hφ, hφg⟩ := EllipticTateModule.L.cheb F _ inferInstance hN g hg
    (insert l (B.filter Nat.Prime)) (fun p hp => by
      rcases Finset.mem_insert.1 hp with rfl | h
      · exact Fact.out
      · exact (Finset.mem_filter.1 h).2)
  rw [Gal_sup] at hφg
  have hφM : φ ∉ Gal M := fun c => hg' (by simpa using mul_mem c hφg.1)
  have hG := hD P hP (fun p hp hp' => hB p (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hp, hp'⟩)))
    fun c => hφM (c (WeilDeligneTheory.frob_loc hφ))
  have h0 := ((EllipticTateModule.L.tateModuleGoodReduction₂ l F W e ρ P 0 hO hρ hP hG (hB l (Finset.mem_insert_self _ _))).2 φ hφ).1
  have hφF := hφ.1
  have hδ : φ⁻¹ * g ∈ Gal F := mul_mem (inv_mem hφF) hg
  have hd := (hdiv n _ hδ).1 (by simpa using hφg.2)
  have key : (ρ g).val = (ρ φ).val + (ρ φ).val * ((ρ (φ⁻¹ * g)).val - 1) := by
    rw [mul_sub, mul_one, add_sub_cancel, ← Units.val_mul, ← hom _ hφF _ hδ]; simp
  rw [key, Matrix.trace_add, h0]
  simp only [Int.cast_zero, zero_add, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  exact dvd_add (dvd_add (Dvd.dvd.mul_left (hd _ _) _) (Dvd.dvd.mul_left (hd _ _) _))
    (dvd_add (Dvd.dvd.mul_left (hd _ _) _) (Dvd.dvd.mul_left (hd _ _) _))
end tr

lemma tr_f {l : ℕ} [Fact l.Prime] (M : Matrix (Fin 2) (Fin 2) ℤ_[l]) :
    ((PadicInt.Coe.ringHom : ℤ_[l] →+* ℚ_[l]).mapMatrix M).trace = ((M.trace : ℤ_[l]) : ℚ_[l]) := by
  simp [Matrix.trace_fin_two]; rfl

lemma cr {l : ℕ} [Fact l.Prime] (x : ℤ_[l]) : PadicInt.Coe.ringHom x = (x : ℚ_[l]) := rfl

lemma c2 {l : ℕ} [Fact l.Prime] : ((2 : ℤ_[l]) : ℚ_[l]) = 2 := map_ofNat PadicInt.Coe.ringHom 2
lemma c4 {l : ℕ} [Fact l.Prime] : ((4 : ℤ_[l]) : ℚ_[l]) = 4 := map_ofNat PadicInt.Coe.ringHom 4

theorem dihedralTracelessProportional_holds : DihedralTracelessProportional := by
  intro l _ k K W e ρ B hW kK h2 hD hρ g hg g₀ hg₀ hY
  have := hW.fd
  have hQ := EllipticTateModule.DihedralCaseInduction.quadraticExtensionNormal_of_relfinrank hW.fd kK h2
  obtain ⟨s, hs, hs'⟩ := hQ.ne
  obtain ⟨hom, -⟩ := ((EllipticTateModule.L.existenceProperty k W hW).2.2.2.2 l).2 e ρ hρ
  let f : Matrix (Fin 2) (Fin 2) ℤ_[l] →+* Matrix (Fin 2) (Fin 2) ℚ_[l] :=
    (PadicInt.Coe.ringHom : ℤ_[l] →+* ℚ_[l]).mapMatrix
  have gk := Gal_anti kK hg
  have g0k := Gal_anti kK hg₀
  have T : ∀ h ∈ Gal K, (f (ρ s).val * f (ρ h).val).trace = 0 := fun h hh => by
    rw [← map_mul, ← Units.val_mul, ← hom s hs h (Gal_anti kK hh), tr_f,
      trace_eq_zero_of_notMem_gal hW hQ hD hρ (mul_mem hs (Gal_anti kK hh)) fun c => hs' (by simpa using mul_mem c (inv_mem hh))]
    simp
  have hS : (f (ρ s).val).det ≠ 0 := by
    rw [← RingHom.map_det]
    intro c; exact (Matrix.isUnits_det_units (ρ s)).ne_zero (PadicInt.coe_eq_zero.1 c)
  have h0 : (f (ρ s).val).trace = 0 := by rw [tr_f, trace_eq_zero_of_notMem_gal hW hQ hD hρ hs hs']; simp
  have h3 : (f (ρ s).val * f (ρ g).val * f (ρ g₀).val).trace = 0 := by
    rw [mul_assoc, ← map_mul f (ρ g).val, ← Units.val_mul, ← hom g gk g₀ g0k]; exact T _ (mul_mem hg hg₀)
  have h4 : (f (ρ s).val * f (ρ g₀).val * f (ρ g).val).trace = 0 := by
    rw [mul_assoc, ← map_mul f (ρ g₀).val, ← Units.val_mul, ← hom g₀ g0k g gk]; exact T _ (mul_mem hg₀ hg)
  have hY' : (f (ρ g₀).val).trace ^ 2 ≠ 4 * (f (ρ g₀).val).det := by
    rw [tr_f, ← RingHom.map_det]
    intro c
    apply hY
    simp only [cr] at c
    apply Subtype.ext
    show (((ρ g₀).val.trace ^ 2 : ℤ_[l]) : ℚ_[l]) = ((4 * (ρ g₀).val.det : ℤ_[l]) : ℚ_[l])
    rw [PadicInt.coe_mul, c4]; exact c
  obtain ⟨y, hy⟩ := alg _ _ _ hS h0 (T g hg) (T g₀ hg₀) h3 h4 hY'
  refine ⟨y, ?_⟩
  rw [tr_f, tr_f] at hy
  convert hy using 2 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [f, Matrix.trace_fin_two, cr, c2] <;> ring

end TotallyRealModularity.X.G
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField EllipticTateModule
open scoped Classical Matrix
noncomputable section
namespace TotallyRealModularity.X.G
section tors
variable {l : ℕ} [Fact l.Prime] {A : Type} [AddCommGroup A] {e : ℕ → Fin 2 → A}

lemma tor (h : Bas l e) (n : ℕ) (i : Fin 2) : l ^ n • e n i = 0 := by
  induction n with
  | zero => simp [h.zero]
  | succ n ih => rw [pow_succ, mul_smul, h.succ, ih]

lemma smul_eq_zsmul_of_torsion {n : ℕ} {P : A} (hP : l ^ n • P = 0) {a : ℕ} {b : ℤ} (h : (a : ZMod (l ^ n)) = b) : a • P = b • P := by
  have h' : ((a : ℤ) : ZMod (l ^ n)) = ((b : ℤ) : ZMod (l ^ n)) := by simpa using h
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h'.symm
  rw [← natCast_zsmul, show (a : ℤ) = b + (l ^ n : ℕ) * k by linear_combination hk, add_smul, mul_comm, ← smul_smul,
    natCast_zsmul, hP, smul_zero, add_zero]

lemma tateMatrix_linear_combination (h : Bas l e) {f g : A → A} {M M' : Matrix (Fin 2) (Fin 2) ℤ_[l]} (hf : Mx l e f M) (hg : Mx l e g M')
    (z w : ℤ) : Mx l e (fun P => z • f P + w • g P) ((z : ℤ_[l]) • M + (w : ℤ_[l]) • M') := by
  intro n j
  have := NeZero.mk (pow_ne_zero n (Fact.out : l.Prime).ne_zero)
  simp only
  rw [hf n j, hg n j, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul]
  refine (smul_eq_zsmul_of_torsion (tor h n i) ?_).symm
  simp [Matrix.add_apply, map_add, map_mul, ZMod.natCast_zmod_val]

end tors

lemma sqX {R : Type} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    ((2 : R) • M - M.trace • 1) * ((2 : R) • M - M.trace • 1) = (M.trace ^ 2 - 4 * M.det) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

lemma kill_of {A : Type} [AddCommGroup A] (F : A →+ A) {s : ℕ} (s0 : s ≠ 0)
    (h : ∀ l j : ℕ, l.Prime → l ^ j ∣ s → ∀ T : A, l ^ j • T = 0 → F T = 0) : ∀ T : A, s • T = 0 → F T = 0 := by
  suffices H : ∀ d, d ∣ s → ∀ T : A, d • T = 0 → F T = 0 from H s dvd_rfl
  intro d
  induction d using Nat.recOnPrimeCoprime with
  | zero => intro hd; exact absurd (Nat.eq_zero_of_zero_dvd hd) s0
  | prime_pow p n hp => exact h p n hp
  | coprime a b _ _ hab ha hb =>
    intro hd T hT
    have e1 : (1 : ℤ) = a * Nat.gcdA a b + b * Nat.gcdB a b := by
      rw [← Nat.gcd_eq_gcd_ab, hab.gcd_eq_one]; simp
    have za : F (a • T) = 0 := hb (Dvd.dvd.trans (Dvd.intro_left _ rfl) hd) _ (by rw [smul_smul, mul_comm, hT])
    have zb : F (b • T) = 0 := ha (Dvd.dvd.trans (Dvd.intro _ rfl) hd) _ (by rw [smul_smul, hT])
    calc F T = F (((a : ℤ) * Nat.gcdA a b + b * Nat.gcdB a b) • T) := by rw [← e1, one_smul]
      _ = Nat.gcdA a b • F (a • T) + Nat.gcdB a b • F (b • T) := by
        rw [add_smul, map_add, mul_comm (a : ℤ), mul_comm (b : ℤ), mul_smul, mul_smul, map_zsmul F (Nat.gcdA a b),
          map_zsmul F (Nat.gcdB a b), natCast_zsmul, natCast_zsmul]
      _ = 0 := by rw [za, zb, smul_zero, smul_zero, add_zero]


structure Pl (k K : Fld) (W : WeierstrassCurve Qb) (P : Ideal Zb) (p : ℕ) (a : ℤ) (φ : G) : Prop where
  m : P.IsMaximal
  pr : p.Prime
  mem : (p : Zb) ∈ P
  q : normOfPlaceUnder k P = p
  good : GoodAt k W P a
  fr : IsFrob k P φ
  gal : φ ∈ Gal K
  nd : ¬ (p : ℤ) ∣ a
  lt : a ^ 2 < 4 * p

lemma notin {P : Ideal Zb} {p l : ℕ} (hm : P.IsMaximal) (hp : p.Prime) (pP : (p : Zb) ∈ P) (hl : l.Prime)
    (ne : l ≠ p) : (l : Zb) ∉ P := fun c =>
  ne ((Nat.prime_dvd_prime_iff_eq hp hl).1 (Int.natCast_dvd_natCast.1 ((int_mem hp hm pP l).1 (by exact_mod_cast c)))).symm

def TracelessPartDoubled {l : ℕ} [Fact l.Prime] (ρ : Rep 2 ℤ_[l]) (g : G) : Matrix (Fin 2) (Fin 2) ℤ_[l] :=
  (2 : ℤ_[l]) • (ρ g).val - (ρ g).val.trace • 1

lemma frobenius_trace_det_tracelessSq {l : ℕ} [Fact l.Prime] {k K : Fld} {W : WeierstrassCurve Qb} {e} {ρ : Rep 2 ℤ_[l]} (hW : IsEllipticCurveOver k W)
    (hρ : Tate k W e ρ) {P p a φ} (h : Pl k K W P p a φ) (lp : l ≠ p) :
    (ρ φ).val.trace = a ∧ (ρ φ).val.det = p ∧ TracelessPartDoubled ρ φ * TracelessPartDoubled ρ φ = ((a ^ 2 - 4 * p : ℤ) : ℤ_[l]) • 1 := by
  obtain ⟨t, d, -⟩ := (EllipticTateModule.L.tateModuleGoodReduction₂ l k W e ρ P a hW hρ h.m h.good (notin h.m h.pr h.mem Fact.out lp)).2 φ h.fr
  rw [h.q] at d
  refine ⟨t, d, ?_⟩
  rw [TracelessPartDoubled, sqX, t, d]; push_cast; rfl

lemma exists_tracelessPart_eq_smul {l : ℕ} [Fact l.Prime] {k K : Fld} {W : WeierstrassCurve Qb} {e} {ρ : Rep 2 ℤ_[l]} {B : Finset ℕ}
    (hW : IsEllipticCurveOver k W) (kK : k ≤ K) (h2 : k.relfinrank K = 2)
    (hD : ∀ P : Ideal Zb, P.IsMaximal → Off B P → ¬ loc k P ≤ Gal K → GoodAt k W P 0) (hρ : Tate k W e ρ)
    {P p a φ P' p' a' φ'} (h : Pl k K W P p a φ) (h' : Pl k K W P' p' a' φ') (lp : l ≠ p) (lp' : l ≠ p') :
    ∃ y : ℚ_[l], (TracelessPartDoubled ρ φ).map (fun z : ℤ_[l] => (z : ℚ_[l])) = y • (TracelessPartDoubled ρ φ').map (fun z : ℤ_[l] => (z : ℚ_[l])) := by
  obtain ⟨t', d', -⟩ := frobenius_trace_det_tracelessSq hW hρ h' lp'
  refine dihedralTracelessProportional_holds l k K W e ρ B hW kK h2 hD hρ φ h.gal φ' h'.gal ?_
  rw [t', d']
  intro c
  have : ((a' ^ 2 : ℤ) : ℤ_[l]) = ((4 * p' : ℤ) : ℤ_[l]) := by push_cast; exact c
  exact h'.lt.ne (Int.cast_injective this)

lemma eq_sq_mul_of_traceless_proportional {l : ℕ} [Fact l.Prime] {X X' : Matrix (Fin 2) (Fin 2) ℤ_[l]} {y : ℚ_[l]} {d d' : ℤ}
    (hy : X.map (fun z : ℤ_[l] => (z : ℚ_[l])) = y • X'.map (fun z : ℤ_[l] => (z : ℚ_[l])))
    (hX : X * X = (d : ℤ_[l]) • 1) (hX' : X' * X' = (d' : ℤ_[l]) • 1) : (d : ℚ_[l]) = y ^ 2 * d' := by
  let f : Matrix (Fin 2) (Fin 2) ℤ_[l] →+* Matrix (Fin 2) (Fin 2) ℚ_[l] :=
    (PadicInt.Coe.ringHom : ℤ_[l] →+* ℚ_[l]).mapMatrix
  have hy' : f X = y • f X' := hy
  have h1 : f (X * X) = y ^ 2 • f (X' * X') := by
    rw [map_mul, map_mul, hy', smul_mul_smul_comm, sq]
  rw [hX, hX'] at h1
  have := congrFun (congrFun h1 0) 0
  simpa [f, cr] using this

lemma intg {l : ℕ} [Fact l.Prime] {X X' : Matrix (Fin 2) (Fin 2) ℤ_[l]} {y : ℚ_[l]} {d d' : ℤ}
    (hy : X.map (fun z : ℤ_[l] => (z : ℚ_[l])) = y • X'.map (fun z : ℤ_[l] => (z : ℚ_[l])))
    (hX : X * X = (d : ℤ_[l]) • 1) (hX' : X' * X' = (d' : ℤ_[l]) • 1) (hd' : d' ≠ 0) {c s u : ℤ}
    (hc : c ^ 2 * d = s ^ 2 * u ^ 2 * d') : ∃ ε : ℤ, (c : ℤ_[l]) • X = ((ε * s * u : ℤ) : ℤ_[l]) • X' := by
  have r := eq_sq_mul_of_traceless_proportional hy hX hX'
  have d0 : (d' : ℚ_[l]) ≠ 0 := Int.cast_ne_zero.2 hd'
  have hc' : ((c ^ 2 * d : ℤ) : ℚ_[l]) = ((s ^ 2 * u ^ 2 * d' : ℤ) : ℚ_[l]) := by rw [hc]
  push_cast at hc'
  rw [r] at hc'
  have e : ((c : ℚ_[l]) * y) ^ 2 = ((s * u : ℤ) : ℚ_[l]) ^ 2 := by
    push_cast; exact mul_right_cancel₀ d0 (by linear_combination hc')
  have key : ∃ ε : ℤ, (c : ℚ_[l]) * y = ((ε * s * u : ℤ) : ℚ_[l]) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 e with h | h
    · exact ⟨1, by push_cast at h ⊢; linear_combination h⟩
    · exact ⟨-1, by push_cast at h ⊢; linear_combination h⟩
  obtain ⟨ε, hε⟩ := key
  refine ⟨ε, ?_⟩
  ext i j
  apply Subtype.ext
  have e1 := congrFun (congrFun hy i) j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at e1
  show ((c * X i j : ℤ_[l]) : ℚ_[l]) = ((((ε * s * u : ℤ) : ℤ_[l]) * X' i j : ℤ_[l]) : ℚ_[l])
  rw [PadicInt.coe_mul, PadicInt.coe_mul, PadicInt.coe_intCast, PadicInt.coe_intCast, e1, ← hε]
  ring

end TotallyRealModularity.X.G
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField EllipticTateModule
open scoped Classical Matrix
noncomputable section
namespace TotallyRealModularity.X.G

lemma frobenius_combination_kills_torsion {l : ℕ} [Fact l.Prime] {k K : Fld} {W : WeierstrassCurve Qb} {e} {ρ : Rep 2 ℤ_[l]} (hW : IsEllipticCurveOver k W)
    (hρ : Tate k W e ρ) {P p a φ} (h : Pl k K W P p a φ) (lp : l ≠ p) {c n₀ ε u : ℤ} {s j : ℕ} (hls : l ^ j ∣ s)
    {X' : Matrix (Fin 2) (Fin 2) ℤ_[l]} (hZ : (c : ℤ_[l]) • TracelessPartDoubled ρ φ = ((ε * s * u : ℤ) : ℤ_[l]) • X') :
    ∀ T : Pt W, l ^ j • T = 0 → (n₀ * s - c * a) • T + (2 * c) • act W φ T = 0 := by
  have φk := h.fr.1
  obtain ⟨t, -, -⟩ := frobenius_trace_det_tracelessSq hW hρ h lp
  have hb := hρ.1
  have TA := (EllipticTateModule.ta l (Pt W)).2 e hb
  have hmx := tateMatrix_linear_combination hb TA.2.1 (hρ.2 φ φk) (n₀ * s - c * a) (2 * c)
  let F : Pt W →+ Pt W := AddMonoidHom.mk' (fun T => (n₀ * s - c * a) • T + (2 * c) • act W φ T)
    (fun P Q => by rw [(EllipticTateModule.L.existenceProperty k W hW).1 φ φk P Q, smul_add, smul_add]; abel)
  have iff := TA.2.2.2.1 F _ j 0 hmx
  intro T hT
  have := (iff.2 fun i i' => ?_) T hT
  · simpa [F] using this
  have e1 := congrFun (congrFun hZ i) i'
  simp only [TracelessPartDoubled, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, t] at e1
  have hd : ((l : ℤ_[l]) ^ j) ∣ (s : ℤ_[l]) := by exact_mod_cast Nat.cast_dvd_cast (α := ℤ_[l]) hls
  have : (((n₀ * s - c * a : ℤ) : ℤ_[l]) • (1 : Matrix (Fin 2) (Fin 2) ℤ_[l]) + ((2 * c : ℤ) : ℤ_[l]) • (ρ φ).val -
      ((0 : ℤ) : ℤ_[l]) • 1) i i' = (s : ℤ_[l]) * ((n₀ : ℤ_[l]) * (1 : Matrix (Fin 2) (Fin 2) ℤ_[l]) i i' +
        (ε * u : ℤ_[l]) * X' i i') := by
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast at e1 ⊢
    linear_combination e1
  rw [this]
  exact Dvd.dvd.mul_right hd _

theorem gal_aux : GaloisFrobeniusCombinationOnTorsion := by
  intro k W hW ⟨K, kK, h2, B₁, hD⟩
  have := hW.fd
  have fK := (EllipticTateModule.DihedralCaseInduction.quadraticExtensionNormal_of_relfinrank hW.fd kK h2).fd
  obtain ⟨P₀, p₀, a₀, φ₀, m₀, -, pr₀, mem₀, q₀, g₀, f₀, ga₀, nd₀, lt₀⟩ := ordinaryDegreeOnePlaces_holds k K W ∅ hW kK fK
  have h0 : Pl k K W P₀ p₀ a₀ φ₀ := ⟨m₀, pr₀, mem₀, q₀, g₀, f₀, ga₀, nd₀, lt₀⟩
  obtain ⟨P₁, p₁, a₁, φ₁, m₁, off₁, pr₁, mem₁, q₁, g₁, f₁, ga₁, nd₁, lt₁⟩ := ordinaryDegreeOnePlaces_holds k K W {p₀} hW kK fK
  have h1 : Pl k K W P₁ p₁ a₁ φ₁ := ⟨m₁, pr₁, mem₁, q₁, g₁, f₁, ga₁, nd₁, lt₁⟩
  have p10 : p₁ ≠ p₀ := fun e => off₁ p₀ (by simp) pr₀ (e ▸ mem₁)
  have sq1 : ∀ {P p a φ}, Pl k K W P p a φ → ∃ t : ℤ, (a ^ 2 - 4 * p) * (a₀ ^ 2 - 4 * p₀) = t * t := by
    intro P p a φ h
    refine sq_aux _ {p, p₀} fun l _ hl => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    obtain ⟨e, ρ, hρ⟩ := ((EllipticTateModule.L.existenceProperty k W hW).2.2.2.2 l).1
    obtain ⟨y, hy⟩ := exists_tracelessPart_eq_smul hW kK h2 hD hρ h h0 hl.1 hl.2
    have r := eq_sq_mul_of_traceless_proportional hy (frobenius_trace_det_tracelessSq hW hρ h hl.1).2.2 (frobenius_trace_det_tracelessSq hW hρ h0 hl.2).2.2
    exact ⟨y * ((a₀ ^ 2 - 4 * p₀ : ℤ) : ℚ_[l]), by push_cast at r ⊢; rw [r]; ring⟩
  obtain ⟨t₁, ht₁⟩ := sq1 h1
  set D₀ : ℤ := a₀ ^ 2 - 4 * p₀ with hD₀
  have D₀n : D₀ < 0 := by linarith [lt₀]
  have t₁0 : t₁ ≠ 0 := by rintro rfl; nlinarith [lt₁]
  set c : ℤ := 2 * t₁ * D₀ with hc
  set D : ℤ := 4 * t₁ ^ 2 * D₀ with hDD
  have Dn : D < 0 := by have : 0 < t₁ ^ 2 := by positivity
                        nlinarith
  set n₀ : ℤ := 1 - 2 * D with hn₀
  set N : ℕ := (n₀ ^ 2 - D).toNat with hNN
  have hN : (N : ℤ) = n₀ ^ 2 - D := Int.toNat_of_nonneg (by nlinarith)
  refine ⟨N, ?_, ?_, fun B => ?_⟩
  · rw [← Int.odd_coe_nat, hN]
    exact ⟨2 * D ^ 2 - 2 * D - 2 * t₁ ^ 2 * D₀, by rw [hn₀, hDD]; ring⟩
  · rintro ⟨r, hr⟩
    have hr' : (r : ℤ) * r = n₀ ^ 2 - D := by rw [← hN]; exact_mod_cast hr.symm
    have n0 : 0 < n₀ := by omega
    have h1' : n₀ < r := by nlinarith
    nlinarith
  obtain ⟨P, p, a, φ, hm, off, pr, mem, q, good, fr, ga, nd, lt⟩ :=
    ordinaryDegreeOnePlaces_holds k K W (B ∪ {p₀, p₁} ∪ D₀.natAbs.primeFactors ∪ N.primeFactors) hW kK fK
  have h : Pl k K W P p a φ := ⟨hm, pr, mem, q, good, fr, ga, nd, lt⟩
  have nB : ∀ x ∈ B ∪ {p₀, p₁} ∪ D₀.natAbs.primeFactors ∪ N.primeFactors, x ≠ p :=
    fun x hx e => off x hx (e ▸ pr) (e ▸ mem)
  have pp0 : p₀ ≠ p := nB _ (by simp)
  have pp1 : p₁ ≠ p := nB _ (by simp)
  have pD0 : ¬ (p : ℤ) ∣ D₀ := fun d => nB p (by
    simp [Nat.mem_primeFactors, pr, Int.natCast_dvd.1 d, D₀n.ne]) rfl
  have N0 : N ≠ 0 := by
    intro h0; rw [h0] at hN; push_cast at hN; nlinarith
  have pN : ¬ p ∣ N := fun d => nB p (by simp [Nat.mem_primeFactors, pr, d, N0]) rfl
  obtain ⟨t, ht⟩ := sq1 h
  have t0 : t ≠ 0 := by rintro rfl; nlinarith
  set s := t.natAbs with hss
  have hs : (s : ℤ) ^ 2 = t ^ 2 := Int.natAbs_sq t
  have s0 : s ≠ 0 := by omega
  have pS : ¬ p ∣ s := fun hd => by
    have : (p : ℤ) ∣ t * t := dvd_mul_of_dvd_left (Int.natCast_dvd.2 hd) _
    rw [← ht] at this
    have hp := Nat.prime_iff_prime_int.1 pr
    rcases hp.dvd_or_dvd this with h' | h'
    · apply nd; apply hp.dvd_of_dvd_pow (n := 2)
      have : (p : ℤ) ∣ 4 * p := dvd_mul_left _ _
      simpa using dvd_add h' this
    · exact pD0 h'
  refine ⟨P, p, a, n₀ * s - c * a, 2 * c, s, φ, hm, fun x hx => off x (by simp [hx]), pr, mem, q, good, fr,
    fun hd => ((Nat.Prime.dvd_mul pr).1 hd).elim pS pN, ?_, ?_⟩
  · rw [hN]
    linear_combination (-4 * t₁ ^ 2 * D₀) * ht + (4 * t₁ ^ 2 * D₀) * hs
  have φk := fr.1
  let F : Pt W →+ Pt W := AddMonoidHom.mk' (fun T => (n₀ * s - c * a) • T + (2 * c) • act W φ T)
    (fun P Q => by rw [(EllipticTateModule.L.existenceProperty k W hW).1 φ φk P Q, smul_add, smul_add]; abel)
  refine kill_of F s0 fun l j hl hls T hT => ?_
  have := Fact.mk hl
  rcases Nat.eq_zero_or_pos j with rfl | jp
  · rw [pow_zero, one_smul] at hT; subst hT
    show (n₀ * s - c * a) • (0 : Pt W) + (2 * c) • act W φ 0 = 0
    rw [show act W φ 0 = 0 from rfl]; simp
  have lp : l ≠ p := fun e => pS (e ▸ (dvd_pow_self l jp.ne').trans hls)
  obtain ⟨e, ρ, hρ⟩ := ((EllipticTateModule.L.existenceProperty k W hW).2.2.2.2 l).1
  by_cases l0 : l = p₀
  · have l1 : l ≠ p₁ := l0 ▸ p10.symm
    obtain ⟨y, hy⟩ := exists_tracelessPart_eq_smul hW kK h2 hD hρ h h1 lp l1
    obtain ⟨ε, hε⟩ := intg hy (frobenius_trace_det_tracelessSq hW hρ h lp).2.2 (frobenius_trace_det_tracelessSq hW hρ h1 l1).2.2 (by nlinarith) (c := c) (s := s)
      (u := 2 * D₀) (by linear_combination (4 * t₁ ^ 2 * D₀) * ht - (4 * s ^ 2 * D₀) * ht₁ - (4 * t₁ ^ 2 * D₀) * hs)
    exact frobenius_combination_kills_torsion hW hρ h lp hls hε T hT
  · obtain ⟨y, hy⟩ := exists_tracelessPart_eq_smul hW kK h2 hD hρ h h0 lp l0
    obtain ⟨ε, hε⟩ := intg hy (frobenius_trace_det_tracelessSq hW hρ h lp).2.2 (frobenius_trace_det_tracelessSq hW hρ h0 l0).2.2 D₀n.ne (c := c) (s := s)
      (u := 2 * t₁) (by linear_combination (4 * t₁ ^ 2 * D₀) * ht - (4 * t₁ ^ 2 * D₀) * hs)
    exact frobenius_combination_kills_torsion hW hρ h lp hls hε T hT

end TotallyRealModularity.X.G

namespace TotallyRealModularity.X
theorem sq : SquareOfLocallySquare := G.sq_aux
theorem dihedralTracelessProportional_holds₂ : DihedralTracelessProportional := G.dihedralTracelessProportional_holds
theorem ordinaryDegreeOnePlaces_holds₂ : OrdinaryDegreeOnePlaces := G.ordinaryDegreeOnePlaces_holds
theorem gal : GaloisFrobeniusCombinationOnTorsion := G.gal_aux
end TotallyRealModularity.X

end
end
