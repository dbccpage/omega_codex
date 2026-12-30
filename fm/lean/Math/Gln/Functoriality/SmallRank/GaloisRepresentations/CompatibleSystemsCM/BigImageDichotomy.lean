import Gln.Functoriality.SmallRank.GaloisRepresentations.CompatibleSystemsCM.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.DihedralCase
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.Dickson
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.CrystallineInertia
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.FrobeniusPolynomials
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.SplitPrimes
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.ResidualSystem
import Gln.Functoriality.SmallRank.GaloisRepresentations.CompatibleSystemsCM.HeckeCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.CompatibleSystemsCM.DiagonalCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.CompatibleSystemsCM.Modularity
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial
open EllipticTateModule (SplC ez um md zO normOfPlaceUnder IsQuadraticExtensionFld)
open EllipticTateModule.ResidualFullImage TotallyRealModularity.ResidualImagePowerSums TotallyRealModularity.G TotallyRealModularity.ResidualCompatibleSystem EllipticTateModule.BigImagePersistence
noncomputable section
namespace DerivedPatching.K

theorem compatible_system_dichotomy : FullOrReducibleImageDichotomy := by
  intro k M N a B b D hnD
  have hI := EllipticTateModule.ine
  have hfd : FiniteDimensional ℚ k := D.cm.1.to_finiteDimensional
  have hM := D.fM
  obtain ⟨C, hC⟩ := inU 1 5 one_pos
  obtain ⟨NK, hNK, hher⟩ := WeilDeligneTheory.hermite k B 2 hfd
  have hb : ∀ K : Fld, ∃ b' : ℕ, IsQuadraticExtensionFld k K →
      ∀ (l : ℕ) [Fact l.Prime] (lam : M →+* ℚ_[l]) (ρ : Rep 2 ℤ_[l]), b' < l → CrystallineSystemMemberOddWeight 1 k M a B lam ρ →
      (∀ P : Ideal Zb, P.IsMaximal → Off B P → Ine P ⊓ Gal k ≤ Gal K) →
      (∀ g ∈ Gal k, g ∉ Gal K → (md ρ g).val.trace = 0) → False := fun K => by
    by_cases h : IsQuadraticExtensionFld k K
    · obtain ⟨b', hb'⟩ := false_of_dihedral_trace_zero (u := 1) hI hfd hM D.int h.fd fun x => hnD ⟨K, h, B, x⟩
      exact ⟨b', fun _ => hb'⟩
    · exact ⟨0, fun a1 => (h a1).elim⟩
  choose bK hbK using hb
  obtain ⟨bm, hbm⟩ := ((fin_fld NK hNK).image bK).bddAbove
  refine ⟨C + 7 + bm, fun l fl lam hl hspk ρ mb => ?_⟩
  have hmd := TotallyRealModularity.ResidualCompatibleSystem.isHom_md (hom_of mb.rep)
  have hO := fun (P : Ideal Zb) (hP : P.IsMaximal) (hlP : (l : Zb) ∈ P) =>
    hC l k P ρ (by omega) hfd hP hlP (hspk P hP hlP)
      ⟨fun x hx y hy => mb.rep.1 x hx.2 y hy.2, mb.rep.2.mono fun x hx => hx.2⟩ (mb.cr P hP hlP).1 (mb.cr P hP hlP).2
  obtain ⟨P, hP, hlP⟩ := AutomorphyLiftingStatement.exists_over fl.out
  obtain ⟨⟨g₀, hg₀, ho₀, -⟩, -⟩ := hO P hP hlP
  have hIk : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Ine P ≤ Gal k := fun P x y =>
    (Ine_le_Dec P).trans (hspk P x y)
  rcases dicksonTrichotomy_holds l (zmodCastToCharField l) (img hmd) (by omega) ⟨md ρ g₀, ⟨g₀, hIk P hP hlP hg₀, rfl⟩, ho₀⟩ with hi | ⟨X, hX⟩ | dd
  · exact Or.inl fun s hs => by
      obtain ⟨g, hg, e⟩ := hi s hs
      exact ⟨g, hg, e⟩
  · exact Or.inr ⟨ρ, mb, X, fun g hg => by rw [red_zR_eq_map_jz]; exact hX _ ⟨g, hg, rfl⟩⟩
  · exfalso
    obtain ⟨hnl, H₀, hle, h2, htr, hin2⟩ := dd
    have hin : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ x ∈ Ine P, md ρ x ∈ H₀ := fun P hP hlP x hx => by
      obtain ⟨⟨g₁, hg₁, ho, hpw⟩, -⟩ := hO P hP hlP
      have t := tr_ne _ (ho 2 two_pos (by norm_num))
      have gH := hin2 _ ⟨g₁, hIk P hP hlP hg₁, rfl⟩ t
      obtain ⟨j, e⟩ := hpw (fun d => hnl (d.trans (card_img hmd (hIk P hP hlP)))) x hx
      rw [e]
      exact pow_mem gH j
    obtain ⟨K, qK, k2, hun, had⟩ := exK mb hfd hmd h2 hle htr hin
    have hKN : K ≤ NK := hher K qK.fd qK.le k2.le hun
    have := hbm (Set.mem_image_of_mem bK hKN)
    exact hbK K qK l lam ρ (by omega) mb hun had

end DerivedPatching.K
end
end
section
open Matrix Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DerivedPatching.CompatibleSystemDichotomy
open ModularityOverCMFields.FrobeniusPolynomialPairs
section
variable {R S : Type} [CommRing R] [CommRing S]
def eR (p t x y m : R) : R := p * (t ^ 2 - 1) ^ 2 - m * t * (t ^ 2 + 1) + t ^ 2 * (x ^ 2 + y ^ 2)
def remainingConditionsProduct (p x y : R) : R := ((p + 1) ^ 2 - x ^ 2) * eR p p x y (x * y) * eR p p x y (-(x * y)) *
  eR p (p ^ 2) x y (x * y) * eR p (p ^ 2) x y (-(x * y))
def zR' (p x y : R) : R := (x ^ 2 - 4 * p) * remainingConditionsProduct p x y

theorem map_remainingConditionsProduct (f : R →+* S) (p x y : R) : f (remainingConditionsProduct p x y) = remainingConditionsProduct (f p) (f x) (f y) := by
  simp [remainingConditionsProduct, eR]

theorem map_auxConditionPolynomial (f : R →+* S) (p x y : R) : f (zR' p x y) = zR' (f p) (f x) (f y) := by
  simp [zR', map_remainingConditionsProduct, map_ofNat]
end

theorem gen_of {K : Type} [Field K] {A B A' B' x y p : K} (hp : p ≠ 0) (h : zR' p x y ≠ 0) (h1 : A + B = x)
    (h2 : A * B = p) (h3 : A' + B' = y) (h4 : A' * B' = p) :
    A ≠ B ∧ A ≠ p * B ∧ A * A' ≠ p ^ 2 * (B * B') ∧ A * A' ≠ p ^ 4 * (B * B') := by
  simp only [zR', remainingConditionsProduct, mul_ne_zero_iff, ne_eq] at h
  obtain ⟨z1, ⟨⟨⟨z2, z3⟩, z4⟩, z5⟩, z6⟩ := h
  refine ⟨fun c => z1 ?_, fun c => z2 (first_eq hp h1 h2 c), fun c => ?_, fun c => ?_⟩
  · subst c h1 h2; ring
  · rcases second_eq (t := p) hp h1 h2 h3 h4 c with e | e
    · exact z3 e
    · exact z4 e
  · rcases second_eq (t := p ^ 2) hp h1 h2 h3 h4 (by rw [c]; ring) with e | e
    · exact z5 e
    · exact z6 e

variable {l : ℕ} [Fact l.Prime]
def fR (l : ℕ) [Fact l.Prime] : ℤ_[l] →+* kl l := (IsLocalRing.residue (Ol l)).comp (EllipticTateModule.zO l)

theorem scaled_charpoly_roots_sum_and_prod {m n : Matrix (Fin 2) (Fin 2) ℤ_[l]} {q : ℕ} {T : ℤ_[l]} (h : m * n = 1) (ht : m.trace = T) (hd : m.det = q)
    {α β : kl l} (hc : (n.map (fR l)).charpoly = (X - C α) * (X - C β)) :
    (q : kl l) * α + q * β = fR l T ∧ ((q : kl l) * α) * (q * β) = q := by
  obtain ⟨h1, h2⟩ := roots_add_mul_of_charpoly_eq hc
  have t1 : (n.map (fR l)).trace = fR l n.trace := by simp [Matrix.trace_fin_two]
  have d1 : (n.map (fR l)).det = fR l n.det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  rw [t1] at h1
  rw [d1] at h2
  have i1 := trace_mul_det_of_mul_eq_one h
  have i2 : m.det * n.det = 1 := by rw [← det_mul, h, det_one]
  rw [ht] at i1
  rw [hd] at i2
  have j1 := congrArg (fR l) i1
  have j2 := congrArg (fR l) i2
  simp only [map_mul, map_natCast, map_one] at j1 j2
  exact ⟨by linear_combination (q : kl l) * h1 + (q : kl l) * (-j1) + fR l T * j2,
    by linear_combination (q : kl l) ^ 2 * h2 + (q : kl l) * j2⟩

theorem ev {R S : Type} [CommRing R] [CommRing S] (g : R →+* S) (P : ℤ[X]) (x : R) :
    g (eval₂ (Int.castRingHom R) x P) = eval₂ (Int.castRingHom S) (g x) P := by
  rw [hom_eval₂]
  congr 1
  exact RingHom.ext_int _ _

theorem red_ne {M : Type} [Field M] [CharZero M] (z : M) (hz : IsIntegral ℤ z) (h0 : z ≠ 0) :
    ∃ c : ℕ, ∀ (l : ℕ) [Fact l.Prime] (lam : M →+* ℚ_[l]) (E : ℤ_[l]), c < l → (E : ℚ_[l]) = lam z → fR l E ≠ 0 := by
  have hc : (minpoly ℤ z).coeff 0 ≠ 0 := by
    have := minpoly.coeff_zero_ne_zero (hz.tower_top : IsIntegral ℚ z) h0
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hz, coeff_map] at this
    intro e
    simp [e] at this
  refine ⟨((minpoly ℤ z).coeff 0 ^ 2).toNat, fun l _ lam E hl e c => ?_⟩
  have a0 : eval₂ (Int.castRingHom M) z (minpoly ℤ z) = 0 := minpoly.aeval ℤ z
  have w0 : eval₂ (Int.castRingHom ℤ_[l]) E (minpoly ℤ z) = 0 := by
    apply Subtype.ext
    have := ev (PadicInt.Coe.ringHom (p := l)) (minpoly ℤ z) E
    refine this.trans ?_
    have e' : PadicInt.Coe.ringHom E = lam z := e
    rw [e', ← ev lam, a0, map_zero]
    rfl
  have w1 := ev (fR l) (minpoly ℤ z) E
  rw [w0, map_zero, c, eval₂_at_zero] at w1
  have p0 : 0 < (minpoly ℤ z).coeff 0 ^ 2 := by positivity
  refine nz (l := l) p0 ?_ (by push_cast; rw [← eq_intCast (Int.castRingHom (kl l)), ← w1]; simp)
  have := Int.toNat_of_nonneg p0.le
  omega

theorem res_posR (p t a b m : ℝ) (hp : 0 < p) (ht : 2 ≤ t) (ha : a ^ 2 ≤ 4 * p) (hb : b ^ 2 ≤ 4 * p)
    (hm : m = a * b ∨ m = -(a * b)) : 0 < eR p t a b m := by
  unfold eR
  have m2 : m ^ 2 = a ^ 2 * b ^ 2 := by rcases hm with rfl | rfl <;> ring
  have m3 : m ^ 2 ≤ (4 * p) ^ 2 := by
    rw [m2]; nlinarith [sq_nonneg a, sq_nonneg b]
  have m4 : |m| ≤ 4 * p := abs_le_of_sq_le_sq m3 (by linarith)
  obtain ⟨m5, m6⟩ := abs_le.1 m4
  have n1 : 2 * m ≤ a ^ 2 + b ^ 2 := by
    rcases hm with rfl | rfl <;> nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]
  have t0 : 0 ≤ t := by linarith
  have h1 : t ^ 2 * (2 * m) ≤ t ^ 2 * (a ^ 2 + b ^ 2) := mul_le_mul_of_nonneg_left n1 (by positivity)
  have h2 : (4 * p - m) * (t * (t - 1) ^ 2) ≥ 0 := mul_nonneg (by linarith) (by positivity)
  have h3 : 0 < p * (t - 1) ^ 4 := by
    have : 0 < t - 1 := by linarith
    positivity
  nlinarith

theorem w_posR {p r r' : ℝ} (hp : 2 ≤ p) (h : r ^ 2 ≤ 4 * p) (h' : r' ^ 2 ≤ 4 * p) : remainingConditionsProduct p r r' ≠ 0 := by
  have a1 := res_posR p p r r' (r * r') (by linarith) hp h h' (.inl rfl)
  have a2 := res_posR p p r r' (-(r * r')) (by linarith) hp h h' (.inr rfl)
  have t2 : 2 ≤ p ^ 2 := by nlinarith
  have a3 := res_posR p (p ^ 2) r r' (r * r') (by linarith) t2 h h' (.inl rfl)
  have a4 := res_posR p (p ^ 2) r r' (-(r * r')) (by linarith) t2 h h' (.inr rfl)
  have a0 : (p + 1) ^ 2 - r ^ 2 ≠ 0 := by nlinarith [sq_nonneg (p - 1)]
  simp only [remainingConditionsProduct, mul_ne_zero_iff]
  exact ⟨⟨⟨⟨a0, a1.ne'⟩, a2.ne'⟩, a3.ne'⟩, a4.ne'⟩

theorem z_ne {M : Type} [Field M] (s : M →+* ℂ) {q : ℕ} (hq : 2 ≤ q) {x y : M} {r r' : ℝ} (hx : s x = r) (hy : s y = r')
    (h : r ^ 2 ≤ 4 * q) (h' : r' ^ 2 ≤ 4 * q) (hz : x ^ 2 ≠ 4 * (q : M)) : zR' (q : M) x y ≠ 0 := by
  refine mul_ne_zero (sub_ne_zero.2 hz) fun c => ?_
  have e := map_remainingConditionsProduct s (q : M) x y
  rw [c, map_zero, hx, hy, map_natCast] at e
  have e2 := map_remainingConditionsProduct Complex.ofRealHom (q : ℝ) r r'
  simp only [Complex.ofRealHom_eq_coe, map_natCast] at e2
  rw [← e2] at e
  exact w_posR (by exact_mod_cast hq) h h' (by exact_mod_cast e.symm)

theorem real_of {w : ℂ} {q : ℕ} (hq : 0 < q) (h : ∀ α : ℂ, α ^ 2 - w * α + (q : ℂ) = 0 → ‖α‖ = √(q : ℝ)) :
    ∃ r : ℝ, w = r ∧ r ^ 2 ≤ 4 * q := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (w ^ 2 - 4 * q) two_pos
  have root : ((w + d) / 2) ^ 2 - w * ((w + d) / 2) + (q : ℂ) = 0 := by linear_combination (1 / 4 : ℂ) * hd
  generalize (w + d) / 2 = α at root
  have n := h α root
  have n2 : Complex.normSq α = q := by
    rw [Complex.normSq_eq_norm_sq, n, Real.sq_sqrt (by positivity)]
  have c1 : α * (starRingEnd ℂ) α = q := by rw [Complex.mul_conj, n2]; simp
  have a0 : α ≠ 0 := fun e => by
    rw [e] at c1
    have : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    exact this (by simpa using c1.symm)
  have wα : w = α + (starRingEnd ℂ) α := by
    apply mul_left_cancel₀ a0
    linear_combination -root - c1
  refine ⟨2 * α.re, by rw [wα, Complex.add_conj], ?_⟩
  rw [Complex.normSq_apply] at n2
  nlinarith [mul_self_nonneg α.im]

end DerivedPatching.CompatibleSystemDichotomy
end
end
section
noncomputable section
namespace DerivedPatching.CompatibleSystemDichotomy

theorem no_rat {n : ℕ} (h : ¬ IsSquare n) (r : ℚ) : r ^ 2 ≠ n := fun e =>
  h (Rat.isSquare_natCast_iff.1 ⟨r, by rw [← e, sq]⟩)

theorem no_sq {q q' : ℕ} (hq : q.Prime) (hq' : q'.Prime) (ne : q ≠ q') : ¬ IsSquare (q * q') := by
  rintro ⟨w, e⟩
  obtain ⟨c, rfl⟩ := (hq.dvd_mul.1 (e ▸ Dvd.intro _ rfl : q ∣ w * w)).elim id id
  have e2 : q' = q * (c * c) := Nat.eq_of_mul_eq_mul_left hq.pos (by rw [e]; ring)
  exact ne ((Nat.prime_dvd_prime_iff_eq hq hq').1 (e2 ▸ Dvd.intro _ rfl))

variable {M : Type} [Field M] [Algebra ℚ M]

theorem lin_of [CharZero M] {q : ℕ} {z y : M} (hz : z ^ 2 = q) (hy : y ∈ Algebra.adjoin ℚ {z}) :
    ∃ u v : ℚ, y = (u : M) + v * z := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact ⟨0, 1, by simp [Set.mem_singleton_iff.1 hx]⟩
  | algebraMap r => exact ⟨r, 0, by simp [eq_ratCast]⟩
  | add x y _ _ hx hy =>
    obtain ⟨u, v, rfl⟩ := hx
    obtain ⟨u', v', rfl⟩ := hy
    exact ⟨u + u', v + v', by push_cast; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u, v, rfl⟩ := hx
    obtain ⟨u', v', rfl⟩ := hy
    exact ⟨u * u' + v * v' * q, u * v' + v * u', by push_cast; linear_combination (v : M) * v' * hz⟩

theorem eq_of_adj [CharZero M] [FiniteDimensional ℚ M] {q q' : ℕ} (hq : q.Prime) (hq' : q'.Prime) {z z' : M}
    (hz : z ^ 2 = q) (hz' : z' ^ 2 = q') (h : IntermediateField.adjoin ℚ {z} = IntermediateField.adjoin ℚ {z'}) :
    q = q' := by
  by_contra ne
  have m : z' ∈ Algebra.adjoin ℚ {z} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (IsAlgebraic.of_finite ℚ z)]
    show z' ∈ IntermediateField.adjoin ℚ {z}
    rw [h]
    exact IntermediateField.mem_adjoin_simple_self ℚ z'
  obtain ⟨u, v, e⟩ := lin_of hz m
  have s : (q' : M) = ((u ^ 2 + v ^ 2 * q : ℚ) : M) + ((2 * u * v : ℚ) : M) * z := by
    rw [← hz', e]; push_cast; linear_combination (v : M) ^ 2 * hz
  by_cases w : 2 * u * v = 0
  · rw [w] at s
    simp only [Rat.cast_zero, zero_mul, add_zero] at s
    have s' : (q' : ℚ) = u ^ 2 + v ^ 2 * q := by exact_mod_cast s
    rcases mul_eq_zero.1 w with w | w
    · have u0 : u = 0 := by simpa using w
      refine no_rat (no_sq hq hq' ne) (v * q) ?_
      rw [u0] at s'
      push_cast
      rw [s']
      ring
    · subst w
      exact no_rat hq'.prime.irreducible.not_isSquare u (by rw [s']; ring)
  · refine no_rat hq.prime.irreducible.not_isSquare ((q' - (u ^ 2 + v ^ 2 * q)) / (2 * u * v)) ?_
    have wM : ((2 * u * v : ℚ) : M) ≠ 0 := by exact_mod_cast w
    have : (((q' - (u ^ 2 + v ^ 2 * q)) / (2 * u * v) : ℚ) : M) = z := by
      rw [Rat.cast_div, div_eq_iff wM, Rat.cast_sub, Rat.cast_natCast, s]
      ring
    have t : (((((q' : ℚ) - (u ^ 2 + v ^ 2 * q)) / (2 * u * v)) ^ 2 : ℚ) : M) = ((q : ℚ) : M) := by
      rw [Rat.cast_pow, this, hz]; simp
    exact_mod_cast t

theorem sq_fin [CharZero M] [FiniteDimensional ℚ M] : {q : ℕ | q.Prime ∧ ∃ z : M, z ^ 2 = q}.Finite := by
  have : Finite (IntermediateField ℚ M) :=
    (Field.exists_primitive_element_iff_finite_intermediateField ℚ M).1 ⟨inferInstance, Field.exists_primitive_element ℚ M⟩
  choose! g hg using fun q (h : q ∈ {q : ℕ | q.Prime ∧ ∃ z : M, z ^ 2 = q}) => h.2
  refine Set.Finite.of_injOn (f := fun q => IntermediateField.adjoin ℚ {g q}) (t := Set.univ) (fun _ _ => trivial)
    (fun q h q' h' e => eq_of_adj h.1 h'.1 (hg q h) (hg q' h') e) Set.finite_univ
end DerivedPatching.CompatibleSystemDichotomy
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial
open EllipticTateModule (SplC ez um md zO normOfPlaceUnder IsQuadraticExtensionFld)
open TotallyRealModularity.G (CrystallineSystemMemberOddWeight repOverIntegralClosure)
set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching.CompatibleSystemDichotomy
open ModularityOverCMFields.FrobeniusPolynomialPairs

theorem cop {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : q ≠ p) {P : Ideal Zb} (hP : P.IsMaximal) (hpP : (p : Zb) ∈ P) :
    (q : Zb) ∉ P := fun hqP => by
  obtain ⟨u, v, e⟩ : IsCoprime (q : ℤ) (p : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hq hp).2 ne)
  refine hP.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  have e2 := congrArg (Int.cast : ℤ → Zb) e
  push_cast at e2
  rw [← e2]
  exact P.add_mem (P.mul_mem_left _ hqP) (P.mul_mem_left _ hpP)

theorem ex_q {k : Fld} (M : Type) [Field M] [Algebra ℚ M] [CharZero M] [FiniteDimensional ℚ M]
    (hk : FiniteDimensional ℚ k) (B : Finset ℕ) :
    ∃ q : ℕ, q.Prime ∧ SplC q k ∧ q ∉ B ∧ ∀ z : M, z ^ 2 ≠ q := by
  obtain ⟨c, h⟩ := (EllipticTateModule.sel EllipticTateModule.L.cheb).1 k B hk
  obtain ⟨m, hm⟩ := (sq_fin (M := M)).bddAbove
  obtain ⟨q, hq, bq, sq, -⟩ := h (B.sup id + m)
  refine ⟨q, hq, sq, fun e => ?_, fun z e => ?_⟩
  · have : q ≤ B.sup id := Finset.le_sup (f := id) e
    omega
  · have : q ≤ m := hm ⟨hq, z, e⟩
    omega

def tS (M : Type) [Field M] (q : ℕ) : Set M := {x | IsIntegral ℤ x ∧ ∀ φ : M →+* ℂ, ∃ r : ℝ, φ x = r ∧ r ^ 2 ≤ 4 * q}

theorem finite_tS (M : Type) [Field M] [NumberField M] (q : ℕ) : (tS M q).Finite := by
  refine (Embeddings.finite_of_norm_le M ℂ (4 * q + 1)).subset fun x hx => ⟨hx.1, fun φ => ?_⟩
  obtain ⟨r, e, h⟩ := hx.2 φ
  rw [e, Complex.norm_real, Real.norm_eq_abs]
  exact abs_le.2 ⟨by nlinarith [sq_nonneg (r + 1)], by nlinarith [sq_nonneg (r - 1)]⟩

theorem bd {M : Type} [Field M] [NumberField M] {q : ℕ} (hq : 2 ≤ q) (hz : ∀ z : M, z ^ 2 ≠ q) (p : M × M) :
    ∃ c : ℕ, p.1 ∈ tS M q → p.2 ∈ tS M q → ∀ (l : ℕ) [Fact l.Prime] (lam : M →+* ℚ_[l]) (T T' : ℤ_[l]), c < l →
      (T : ℚ_[l]) = lam p.1 → (T' : ℚ_[l]) = lam p.2 → zR' (q : kl l) (fR l T) (fR l T') ≠ 0 := by
  by_cases h : p.1 ∈ tS M q ∧ p.2 ∈ tS M q
  swap
  · exact ⟨0, fun a b => absurd ⟨a, b⟩ h⟩
  obtain ⟨x, y⟩ := p
  obtain ⟨⟨ix, hx⟩, iy, hy⟩ := h
  let R := integralClosure ℤ M
  let z : R := zR' (q : R) ⟨x, ix⟩ ⟨y, iy⟩
  have ze : (z : M) = zR' (q : M) x y := by
    have := map_auxConditionPolynomial (algebraMap R M) (q : R) ⟨x, ix⟩ ⟨y, iy⟩
    simpa using this
  obtain ⟨s⟩ : Nonempty (M →+* ℂ) := inferInstance
  obtain ⟨r, e, h⟩ := hx s
  obtain ⟨r', e', h'⟩ := hy s
  have z0 : (z : M) ≠ 0 := by
    rw [ze]
    refine z_ne s hq e e' h h' fun c => hz (x / 2) ?_
    rw [div_pow, c]
    ring
  obtain ⟨c, hc⟩ := red_ne (z : M) z.2 z0
  refine ⟨c, fun _ _ l _ lam T T' hl t t' => ?_⟩
  have := hc l lam (zR' (q : ℤ_[l]) T T') hl (by
    have a := map_auxConditionPolynomial (PadicInt.Coe.ringHom (p := l)) (q : ℤ_[l]) T T'
    rw [ze, map_auxConditionPolynomial lam]
    refine a.trans ?_
    rw [map_natCast, map_natCast]
    exact congrArg₂ _ t t')
  rwa [map_auxConditionPolynomial, map_natCast] at this

variable {l : ℕ} [Fact l.Prime] {k M N : Fld} {a : Ideal Zb → M} {B : Finset ℕ} {b q : ℕ} {Q : Ideal Zb}

theorem off_of (hq : q.Prime) (qB : q ∉ B) (mQ : Q.IsMaximal) (qQ : (q : Zb) ∈ Q) : Off B Q := fun p m hp =>
  cop hq hp (fun e => qB (e ▸ m)) mQ qQ

theorem mem_split_prime_trace_set (D : K.Dat k M N a B b) (hk : FiniteDimensional ℚ k) (hq : q.Prime) (sq : SplC q k) (qB : q ∉ B)
    (mQ : Q.IsMaximal) (qQ : (q : Zb) ∈ Q) : a Q ∈ tS M q := by
  have e := q_over sq hq hk mQ qQ
  refine ⟨D.int Q, fun φ => real_of hq.pos fun α r => ?_⟩
  have := D.pure Q mQ (off_of hq qB mQ qQ) φ α (by rw [e]; exact r)
  rwa [e] at this

theorem dat {lam : M →+* ℚ_[l]} {ρ : Rep 2 ℤ_[l]} (hk : FiniteDimensional ℚ k) (hq : q.Prime) (sq : SplC q k) (qB : q ∉ B)
    (hl : q < l) (mb : CrystallineSystemMemberOddWeight 1 k M a B lam ρ) (mQ : Q.IsMaximal) (qQ : (q : Zb) ∈ Q) {s : G} (fs : IsFrob k Q s) :
    (((ρ s⁻¹).val.trace : ℤ_[l]) : ℚ_[l]) = lam (a Q) ∧ (ρ s⁻¹).val * (ρ s).val = 1 ∧ (ρ s⁻¹).val.det = q ∧
      Unram k Q ρ := by
  have lQ : (l : Zb) ∉ Q := cop hq Fact.out (by omega) mQ qQ
  have F := mb.frob Q mQ (off_of hq qB mQ qQ) lQ
  have h1 : ρ s⁻¹ * ρ s = 1 := by
    rw [← TotallyRealModularity.ResidualCompatibleSystem.hom_of mb.rep _ (inv_mem fs.1) _ fs.1, inv_mul_cancel, TotallyRealModularity.ResidualImagePowerSums.rho_one (TotallyRealModularity.ResidualCompatibleSystem.hom_of mb.rep)]
  refine ⟨F.2 s fs, congrArg Units.val h1, ?_, F.1⟩
  rw [TotallyRealModularity.ResidualCompatibleSystem.det_frob hk mb mQ lQ fs, q_over sq hq hk mQ qQ, pow_one]
end DerivedPatching.CompatibleSystemDichotomy
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open DerivedPatching.CompatibleSystemDichotomy ModularityOverCMFields.AlgebraicHeckeCharacter
theorem DerivedPatching.K.compatible_system_two_characters : DerivedPatching.K.AlgebraicCharacterGivesHeckePair := by
  intro k M N _ _ a B B' b Φ μ D h s
  obtain ⟨σ, hσ⟩ := ext_emb s
  have pr := pure_wt' D σ s hσ h
  have H := algebraic_character_of_frobenius_root_character h
  have al := alg_A σ H
  have al' := alg_B σ H
  have bin : ∀ τ, wt σ Φ τ = 0 ∨ wt σ Φ τ = 1 := fun τ => by
    unfold wt; split_ifs <;> simp
  have pr' : ∀ τ, (1 - wt σ Φ τ) + (1 - wt σ Φ (AutomorphicRepresentationsGL.conjugation₂ τ)) = 1 := fun τ => by linarith [pr τ]
  have uχ : (EllipticTateModule.UnitaryHeckeCharacterCM.hf (etaA σ H)).cusp.Unitary := AutomorphicRepresentationsGL.Hecke.unitary_of _ (TotallyRealModularity.Ch.hf_norm al pr)
  have uχ' : (EllipticTateModule.UnitaryHeckeCharacterCM.hf (heckeCharacterOfAlgebraicMulAbsInv σ H)).cusp.Unitary := AutomorphicRepresentationsGL.Hecke.unitary_of _ (TotallyRealModularity.Ch.hf_norm al' pr')
  have hi := EllipticTateModule.UnitaryHeckeCharacterCM.inducedSumInfinitesimalChar_holds.2 k _ _ _ al al' bin pr
  obtain ⟨φ, c, i, st⟩ := exists_cuspForm_of_unitary_rank_one _ uχ
  obtain ⟨φ', c', i', st'⟩ := exists_cuspForm_of_unitary_rank_one _ uχ'
  refine ⟨φ, φ', c, c', fun τ => ?_, B', fun P v hP hO hv => ?_⟩
  · have e := hi τ
    simp only [BaseChangeAndInduction.isobaricInfinitesimalCharacter, Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.singleton_bind] at e
    obtain ⟨x, hx⟩ := Multiset.card_eq_one.1 (ModularityOverCMFields.RankTwoSumDichotomy.inf_count (i τ))
    obtain ⟨y, hy⟩ := Multiset.card_eq_one.1 (ModularityOverCMFields.RankTwoSumDichotomy.inf_count (i' τ))
    refine ⟨x, y, hx ▸ i τ, hy ▸ i' τ, ?_⟩
    have e2 : ({x} : Multiset ℂ) + {y} = {1 / 2, -1 / 2} := by rw [← hx, ← hy]; exact e
    rw [← e2]
    rfl
  · obtain rfl : v = (PolarisedDeformation.pt k P hP).v := HeightOneSpectrum.ext (hv.trans (PolarisedDeformation.pt k P hP).ov)
    obtain ⟨u, u', m, t⟩ := good' σ h hP hO
    rw [hσ] at t
    have w := normalized_roots_mul_eq_one_and_add_eq (EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.q_pos k P hP) m t
    have s1 := PolarisedDeformation.quotientKrullDim.satake_heckeChar_eq_singleton _ (EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.hf_unr u)
    have s2 := PolarisedDeformation.quotientKrullDim.satake_heckeChar_eq_singleton _ (EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.hf_unr u')
    rw [EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.hf_unif, EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.qv_pt_eq_qP P hP] at s1 s2
    refine ⟨_, _, s1 ▸ st _ (EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.sph_hf (EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.hf_unr u)),
      s2 ▸ st' _ (EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.sph_hf (EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.hf_unr u')), w.1, ?_⟩
    rw [q_eq]
    exact w.2

open EllipticTateModule (SplC) in
theorem DerivedPatching.K.bigImageDichotomy_auxiliary_holds : DerivedPatching.K.PurityGivesGenericity := by
  intro k M N a B b D
  obtain ⟨nk, -⟩ := D.cm
  have hk : FiniteDimensional ℚ k := nk.to_finiteDimensional
  have fM := D.fM
  have nM : NumberField M := { to_finiteDimensional := fM }
  obtain ⟨q, hq, sq, qB, hz⟩ := ex_q M hk B
  have q2 := hq.two_le
  choose c hc using bd q2 hz
  have Fm : ∀ {Q : Ideal Zb}, Q.IsMaximal → (q : Zb) ∈ Q → a Q ∈ (finite_tS M q).toFinset := fun mQ qQ =>
    (Set.Finite.mem_toFinset _).2 (mem_split_prime_trace_set D hk hq sq qB mQ qQ)
  refine ⟨((finite_tS M q).toFinset ×ˢ (finite_tS M q).toFinset).sup c + q ^ 12, fun l _ lam hl ρ mb => ?_⟩
  have b0 : q ≤ q ^ 12 := Nat.le_self_pow (by norm_num) _
  have b1 : 1 < q ^ 12 := by omega
  have p0 : (q : kl l) ≠ 0 := by
    have := ModularityOverCMFields.FrobeniusPolynomialPairs.nz (l := l) (R := q) (by exact_mod_cast hq.pos) (by exact_mod_cast (by omega : q < l))
    exact_mod_cast this
  refine ⟨q, hq, by omega, sq, fun e => ?_, fun Q Q' s s' mQ mQ' qQ qQ' fs fs' => ⟨fun g hg => ?_, fun α β α' β' h1 h2 => ?_⟩⟩
  · refine ModularityOverCMFields.FrobeniusPolynomialPairs.nz (l := l) (R := (q : ℤ) ^ 12 - 1) (by
      have : (1 : ℤ) < (q : ℤ) ^ 12 := by exact_mod_cast b1
      omega) (by
      have : ((q ^ 12 : ℕ) : ℤ) < l := by exact_mod_cast (by omega : q ^ 12 < l)
      push_cast at this
      omega) (by push_cast; rw [e]; ring)
  · obtain ⟨σ, hσ⟩ := WeilDeligneTheory.ex_frob k Q
    have U := (dat hk hq sq qB (by omega) mb mQ qQ hσ).2.2.2
    have e : ρ g = 1 := U g ⟨hg, sq Q mQ qQ (Ideal.inertia_le_stabilizer Q hg)⟩
    show Matrix.GeneralLinearGroup.map _ (TotallyRealModularity.G.repOverIntegralClosure ρ g) = 1
    simp [TotallyRealModularity.G.repOverIntegralClosure, e]
  · obtain ⟨t1, i1, d1, -⟩ := dat hk hq sq qB (by omega) mb mQ qQ fs
    obtain ⟨t2, i2, d2, -⟩ := dat hk hq sq qB (by omega) mb mQ' qQ' fs'
    have Z := hc (a Q, a Q') (mem_split_prime_trace_set D hk hq sq qB mQ qQ) (mem_split_prime_trace_set D hk hq sq qB mQ' qQ') l lam _ _ (by
      have : c (a Q, a Q') ≤ ((finite_tS M q).toFinset ×ˢ (finite_tS M q).toFinset).sup c :=
        Finset.le_sup (f := c) (Finset.mem_product.2 ⟨Fm mQ qQ, Fm mQ' qQ'⟩)
      omega) t1 t2
    obtain ⟨r1, r2⟩ := scaled_charpoly_roots_sum_and_prod i1 rfl d1 h1
    obtain ⟨r3, r4⟩ := scaled_charpoly_roots_sum_and_prod i2 rfl d2 h2
    have g := gen_of p0 Z r1 r2 r3 r4
    exact ⟨fun c => g.1 (by rw [c]), fun c => g.2.1 (by rw [c]), fun c => g.2.2.1 (by linear_combination (q : kl l) ^ 2 * c),
      fun c => g.2.2.2 (by linear_combination (q : kl l) ^ 2 * c)⟩
end
end
section

namespace DerivedPatching
theorem sysOf (h : ModularityOverCMFields.WithoutGenericity.FontaineMazurOfRamanujanBound) : CompatibleSystemModularity.RankTwoCompatibleSystemModularityCM := K.sysOfM h K.compatible_system_dichotomy K.diagonal_characters_system K.compatible_system_two_characters K.bigImageDichotomy_auxiliary_holds
theorem sysOf' (h : ModularityOverCMFields.WithoutGenericity.FontaineMazurCrystallineCMSplit) : CompatibleSystemModularity.RankTwoCompatibleSystemModularityCM :=
  sysOf (h.imp fun _ h p _ F _ _ ι r a b c d e _ => h p F ι r a b c d e)
end DerivedPatching
end
