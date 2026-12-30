import Gln.Functoriality.SmallRank.LinearAlgebra.CharacteristicPolynomial.TracesOfPowers
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.Statements
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.TameLogarithm
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.SphericalAtGoodPlaces
section

open LocalGlobalTorsion LocalGlobalTorsion.T LocalGlobalTorsion.T.TracePowerSums CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing

namespace DerivedPatching.TraceCoefficientReduction
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {T : CompleteNoetherianLocalAlgebra E}

theorem residue_pow₂ {a : T.R} {c : kl l} (h : Rsd T a c) (n : ℕ) : Rsd T (a ^ n) (c ^ n) := by
  induction n with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ n ih => rw [pow_succ, pow_succ]; exact hasResidue_mul ih h

theorem tr_of {R : Type} [CommRing R] {M : Matrix (Fin 4) (Fin 4) R} {a a' c c' : R}
    (h : M.charpoly = (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C a') *
      (Polynomial.X - Polynomial.C c) * (Polynomial.X - Polynomial.C c')) (n : ℕ) (h0 : 0 < n) (h5 : n < 5) :
    (M ^ n).trace = a ^ n + a' ^ n + c ^ n + c' ^ n := by
  obtain ⟨a1, a2, a3, a4⟩ := trace_pow_four_of_charpoly_split M ![a, a', c, c'] (by simpa [Fin.prod_univ_four] using h)
  simp only [Fin.sum_univ_four] at a1 a2 a3 a4
  interval_cases n
  · simpa using a1
  · simpa using a2
  · simpa using a3
  · simpa using a4

theorem ev2 {R : Type} [CommRing R] [Nontrivial R] (M : Matrix (Fin 2) (Fin 2) R) (s : R) :
    M.charpoly.eval s = s ^ 2 - M.trace * s + M.det := by
  rw [Matrix.charpoly_fin_two]; simp
end DerivedPatching.TraceCoefficientReduction

namespace LocalGlobalTorsion.T
open DerivedPatching.TraceCoefficientReduction in
theorem ihOf2_holds : IhOf2 := by
  intro l _ E k T X J x t r val ρ₁ ρ₂ g D b S F Bk hg hc hne hun
  obtain ⟨_, fd, _, hl⟩ := S
  obtain ⟨B, _, u, v, c, vi⟩ := exists_inj T fd
  have lp : l.Prime := Fact.out
  have h2 : IsUnit (2 : T.R) := by
    simpa using unit_nat (n := 2) T ((Nat.coprime_primes Nat.prime_two lp).2 (by omega))
  have h3 : IsUnit (3 : T.R) := by
    simpa using unit_nat (n := 3) T ((Nat.coprime_primes Nat.prime_three lp).2 (by omega))
  obtain ⟨A, hA⟩ : ∃ A, A = (ρ₁ g).val := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = (ρ₂ g).val := ⟨_, rfl⟩
  obtain ⟨sv, hsv⟩ : ∃ sv : ℕ → T.R, ∀ n, sv n = t (g ^ n) - x (D 0) ^ n - x (D 1) ^ n := ⟨_, fun _ => rfl⟩
  have tj : ∀ j, ∃ c2 c3 : Ol l, residue _ c2 = b ∧ residue _ c3 = b ∧ ∀ n, 0 < n → n < 5 →
      (r j (g ^ n)).val.trace = val j (D 0) ^ n + val j (D 1) ^ n + c2 ^ n + c3 ^ n := fun j => by
    obtain ⟨c2, c3, r2, r3, h⟩ := hc j
    refine ⟨c2, c3, r2, r3, fun n h0 h5 => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [hpow (F.rep j).1 hg m, Units.val_pow_eq_pow_val]
    exact tr_of h _ h0 h5
  obtain ⟨R3, R4⟩ := rels F u v c vi hg (D 0) (D 1) sv hsv fun j => by
    obtain ⟨c2, c3, _, _, h⟩ := tj j
    exact ⟨c2, c3, h⟩
  obtain ⟨d, hd⟩ : ∃ d, 2 * d = sv 1 ^ 2 - sv 2 :=
    ⟨↑h2.unit⁻¹ * (sv 1 ^ 2 - sv 2), by rw [← mul_assoc, h2.mul_val_inv, one_mul]⟩
  have e2 : sv 2 = sv 1 ^ 2 - 2 * d := by linear_combination hd
  have e3 : sv 3 = sv 1 ^ 3 - 3 * sv 1 * d := h2.mul_left_cancel (by rw [R3, e2]; ring)
  have e4 : sv 4 = sv 1 ^ 4 - 4 * sv 1 ^ 2 * d + 2 * d ^ 2 := h2.mul_left_cancel (by rw [R4, e2]; ring)
  have q : ∀ n, 0 < n → (A ^ n).trace + (C ^ n).trace = x (D 0) ^ n + x (D 1) ^ n + sv n := fun n h0 => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have e1 : (ρ₁ (g ^ (m + 1))).val = A ^ (m + 1) := by rw [hpow Bk.h₁ hg m, hA]; simp
    have e2 : (ρ₂ (g ^ (m + 1))).val = C ^ (m + 1) := by rw [hpow Bk.h₂ hg m, hC]; simp
    rw [← e1, ← e2, ← Bk.tr _ (pow_mem hg _), hsv]
    ring
  have q1 : A.trace + C.trace = x (D 0) + x (D 1) + sv 1 := by simpa using q 1 (by omega)
  have q2 := q 2 (by omega)
  have q3 := q 3 (by omega)
  have q4 := q 4 (by omega)
  rw [t2p, t2p, e2] at q2
  rw [t3p, t3p, e3] at q3
  rw [t4p, t4p, e4] at q4
  obtain ⟨E2, E3, E4⟩ := coef h2 h3 q1 q2 q3 q4
  obtain ⟨j⟩ : Nonempty J := by
    by_contra hJ
    have h := F.clo B u v c 1 fun j => (hJ ⟨j⟩).elim
    have h1 : v 1 = v 0 := by simpa using h
    exact one_ne_zero (vi h1)
  obtain ⟨c2, c3, r2, r3, hj⟩ := tj j
  have m0 := F.mx j (D 0)
  have m1 := F.mx j (D 1)
  have Rn : ∀ n, 0 < n → n < 5 → Rsd T (sv n) (b ^ n + b ^ n) := fun n h0 h5 => by
    have h := hasResidue_sub (hasResidue_sub (F.mt j _ (pow_mem hg n)) (residue_pow₂ m0 n)) (residue_pow₂ m1 n)
    rw [← hsv, hj n h0 h5] at h
    simp only [map_add, map_pow, r2, r3] at h
    convert h using 1
    ring
  obtain ⟨o, _, ro⟩ := Rn 1 (by omega) (by omega)
  have u2 : IsUnit (2 : OE E) := unit_iff.2 fun hh => by
    have h := T.lam 2 hh
    rw [map_ofNat] at h
    exact (mem_maximalIdeal _).1 h h2
  obtain ⟨w, hw⟩ : ∃ w : OE E, 2 * w = o := ⟨↑u2.unit⁻¹ * o, by rw [← mul_assoc, u2.mul_val_inv, one_mul]⟩
  have rw' : rs E w = b := by
    have n2 : (2 : kl l) ≠ 0 := by
      have h := (u2.map (rs E)).ne_zero
      rwa [map_ofNat] at h
    refine mul_left_cancel₀ n2 ?_
    rw [← map_ofNat (rs E) 2, ← map_mul, hw, ro, map_ofNat]
    ring
  have Rβ : Rsd T (algebraMap _ T.R w) b := ⟨w, by simp, rw'⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = residue T.R (algebraMap _ T.R w) := ⟨_, rfl⟩
  have s1 : residue T.R (sv 1) = β + β := by
    rw [hβ, ← map_add]
    exact (residue_eq_iff_of_hasResidue (Rn 1 (by omega) (by omega)) (hasResidue_add Rβ Rβ)).2 (by simp)
  have sd : residue T.R d = β ^ 2 := by
    have e := (residue_eq_iff_of_hasResidue (hasResidue_sub (hasResidue_sq (Rn 1 (by omega) (by omega))) (Rn 2 (by omega) (by omega)))
      (hasResidue_add (hasResidue_sq Rβ) (hasResidue_sq Rβ))).2 (by ring)
    rw [← hd, map_mul, map_add, map_pow, map_ofNat, ← hβ] at e
    have n2 : (2 : ResidueField T.R) ≠ 0 := by
      have h := (h2.map (residue T.R)).ne_zero
      rwa [map_ofNat] at h
    exact mul_left_cancel₀ n2 (by rw [e]; ring)
  have M1 := congrArg (residue T.R) q1
  have M2 := congrArg (residue T.R) E2
  have M3 := congrArg (residue T.R) E3
  have M4 := congrArg (residue T.R) E4
  simp only [map_add, map_mul, s1, sd] at M1 M2 M3 M4
  have ua : β ^ 2 - residue T.R A.trace * β + residue T.R A.det ≠ 0 := by
    have h := (hun w rw').map (residue T.R)
    rw [← hA, ev2] at h
    simp only [map_add, map_sub, map_mul, map_pow, ← hβ] at h
    exact h.ne_zero
  obtain ⟨ht, hdd⟩ := red_unit M1 M2 M3 M4 ua
  have U : ∀ {y : T.R} {α : kl l}, Rsd T y α → α ≠ b → IsUnit (y ^ 2 - C.trace * y + C.det) := fun hy ha => by
    rw [← residue_ne_zero_iff_isUnit]
    simp only [map_add, map_sub, map_mul, map_pow, ht, hdd]
    have hn : residue T.R _ ≠ β := fun e => ha ((residue_eq_iff_of_hasResidue hy Rβ).1 (e.trans hβ))
    have h := pow_ne_zero 2 (sub_ne_zero.2 hn)
    convert h using 1
    ring
  obtain ⟨f1, f2⟩ := fin2 q1 E2 E3 E4 (U m0 (hne 0 j)) (U m1 (hne 1 j))
  rw [← hA, Matrix.charpoly_fin_two, f1, f2]
  simp only [map_add, map_mul]
  ring

end LocalGlobalTorsion.T
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace DerivedPatching.TameLocalGalois
variable {l : ℕ} [Fact l.Prime]

theorem root_mem {z : Ql l} {n : ℕ} (hn : 0 < n) (h : z ^ n = 1) : z ∈ Ol l := by
  have h1 : (Valued.v z : NNReal) ^ n = 1 := by rw [← map_pow, h, map_one]
  have h2 := (pow_eq_one_iff_of_nonneg zero_le hn.ne').1 h1
  exact (Valuation.mem_valuationSubring_iff _ _).2 h2.le

theorem local_galois_field : LocalGlobalTorsion.T.RootOfUnityExtension := by
  intro l _ E n hfd hn
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero (n : Ql l) := ⟨Nat.cast_ne_zero.2 hn.ne'⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Ql l) n
  have hi : IsIntegral ℚ_[l] z := Algebra.IsIntegral.isIntegral z
  have : FiniteDimensional ℚ_[l] (IntermediateField.adjoin ℚ_[l] {z}) :=
    IntermediateField.adjoin.finiteDimensional hi
  refine ⟨E ⊔ IntermediateField.adjoin ℚ_[l] {z}, le_sup_left, inferInstance,
    ⟨z, ?_, root_mem hn hz.pow_eq_one⟩, ?_⟩
  · exact (le_sup_right : _ ≤ E ⊔ IntermediateField.adjoin ℚ_[l] {z})
      (IntermediateField.mem_adjoin_simple_self _ z)
  · refine IsPrimitiveRoot.of_map_of_injective (f := (OE _).subtype) ?_ Subtype.val_injective
    exact hz

theorem local_galois_integral : LocalGlobalTorsion.T.TriangularDiagonalIntegral := by
  intro l _ r X g hT i
  set M := (cj X (gen r) g).val with hM
  have e1 : M = X.val * ((r g).val.map (algebraMap (Ol l) (Ql l))) * (X⁻¹).val := by
    rw [hM]; simp only [cj, Units.val_mul]; rfl
  have hc : M.charpoly = ((r g).val.charpoly).map (algebraMap (Ol l) (Ql l)) := by
    rw [← Matrix.charpoly_map, e1, Matrix.coe_units_inv, Matrix.charpoly_units_conj]
  have h0 : M.charpoly.IsRoot (M i i) := by
    rw [Matrix.charpoly_of_isUpperTriangular M hT, Polynomial.IsRoot, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hi : IsIntegral (Ol l) (M i i) := ⟨_, (r g).val.charpoly_monic, by
    rw [Polynomial.eval₂_eq_eval_map, ← hc]; exact h0⟩
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
  rw [← hy]; exact y.2

theorem residue_primitiveRoot_ne_one₂ {E : Cf l} {n : ℕ} {ζ : OE E} (hn : n.Prime) (hl : n ≠ l) (hz : IsPrimitiveRoot ζ n) :
    rs E ζ ≠ 1 := fun e => by
  have : CharP (kl l) l := AutomorphicRepresentationsGL.LB.char_kl
  have h0 := congrArg (rs E) (hz.geom_sum_eq_zero hn.one_lt)
  simp only [map_sum, map_pow, e, one_pow, map_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h0
  exact hl ((Nat.prime_dvd_prime_iff_eq Fact.out hn).1 ((CharP.cast_eq_zero_iff (kl l) l n).1 h0)).symm

end DerivedPatching.TameLocalGalois
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open LocalGlobalTorsion

noncomputable section
namespace DerivedPatching.TameLocalGalois
variable {l : ℕ} [Fact l.Prime]

theorem val_unit {F : Fld} [NumberField F] {w : Pl F} {y : Fv w} (h : Valued.v (y - 1) < 1) : Valued.v y = 1 := by
  have := Valuation.map_one_add_of_lt (v := Valued.v) h
  rwa [add_sub_cancel] at this

theorem unit_part {F : Fld} [NumberField F] {w : Pl F} {ϖ : (Fv w)ˣ} (hϖ : TameTaylorWilesSystems.Unif ϖ) {y : Fv w} (hy : y ≠ 0) :
    Valued.v (y * (ϖ : Fv w) ^ WithZero.log (Valued.v y)) = 1 := by
  have h0 : Valued.v y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  rw [map_mul, map_zpow₀, show Valued.v (ϖ : Fv w) = WithZero.exp (-1 : ℤ) from hϖ, ← WithZero.exp_zsmul]
  nth_rw 1 [← WithZero.exp_log h0]
  rw [← WithZero.exp_add, smul_eq_mul]
  simp

theorem local_galois_character : LocalGlobalTorsion.T.TameCharacterExists := by
  intro l _ E F _ w n ζ hn hl hq hz
  have hq1 : 1 ≤ Ideal.absNorm w.asIdeal :=
    Nat.pos_of_ne_zero fun e0 => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 e0)
  obtain ⟨lg, hadd, hone, hsurj⟩ := TameTaylorWilesSystems.TaylorWilesLevels.tameLog F w n hn.pos ((Nat.modEq_iff_dvd' hq1).1 hq.symm)
  obtain ⟨ϖ, hϖ⟩ := TameTaylorWilesSystems.IntegralEigenvalues₂.exists_unif w
  have : Fact (1 < n) := ⟨hn.one_lt⟩
  have : NeZero n := ⟨hn.ne_zero⟩
  let c : (OE E)ˣ := (hz.isUnit hn.ne_zero).unit
  have hc : c ^ n = 1 := Units.ext (by simpa [c] using hz.pow_eq_one)
  let u : Fv w → Fv w := fun y => y * (ϖ : Fv w) ^ WithZero.log (Valued.v y)
  have hu : ∀ y, y ≠ 0 → Valued.v (u y) = 1 := fun y hy => unit_part hϖ hy
  have hu1 : ∀ y, Valued.v y = 1 → u y = y := fun y hy => by simp [u, hy]
  have hum : ∀ y z, y ≠ 0 → z ≠ 0 → u (y * z) = u y * u z := fun y z hy hz' => by
    simp only [u]
    rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hz'),
      zpow_add₀ ϖ.ne_zero]
    ring
  refine ⟨fun y => c ^ (lg (u y)).val, fun y => by rw [← pow_mul, mul_comm, pow_mul, hc, one_pow],
    fun y z hy hz' => ?_, fun y hy => ?_, ?_⟩
  · beta_reduce
    rw [hum y z hy hz', hadd _ _ (hu y hy) (hu z hz'), ZMod.val_add, ← pow_add, ← pow_eq_pow_mod _ hc]
  · beta_reduce
    rw [hu1 y (val_unit hy), hone y hy]; simp
  · obtain ⟨y, hy, hy1⟩ := hsurj 1
    refine ⟨y, hy, ?_⟩
    beta_reduce
    rw [hu1 y hy, hy1, ZMod.val_one, pow_one]
    exact residue_primitiveRoot_ne_one₂ hn hl hz

variable {E E' : Cf l} {F : Fld} [NumberField F]

theorem loc_mul (θ : RC F (OE E')) (v : Pl F) {y z : Fv v} (hy : y ≠ 0) (hz : z ≠ 0) :
    θ.loc v (y * z) = θ.loc v y * θ.loc v z := by
  simp only [RC.loc, dif_neg hy, dif_neg hz, dif_neg (mul_ne_zero hy hz)]
  rw [← map_mul, ← Prod.snd_mul, ← AutomorphicRepresentationsGL.localIdeleInclusion_mul]
  congr 3
  exact Units.ext rfl

theorem base_tame [IsCMField F] {D : PGL2HeckeData F E} (hD : D.Ok) (θ : RC F (OE E')) (σ : D.S →+* Ol l)
    (hθ : ∀ v y, Valued.v (y - 1) < 1 → θ.loc v y = 1) (v : Pl F) (i : Fin 2) :
    TameTaylorWilesSystems.IsTameChar v fun y => ((θ.loc v y : OE E') : Ql l) * σ (D.d v i y) := by
  obtain ⟨t1, t2, t3⟩ := hD.tame v i
  refine ⟨?_, fun x y hx hy => ?_, fun x hx => ?_⟩
  · beta_reduce
    rw [hθ v 1 (by simp), t1]; simp
  · beta_reduce
    have h0 : ∀ {a : Fv v}, Valued.v a = 1 → a ≠ 0 := fun h e => by simp [e] at h
    rw [loc_mul θ v (h0 hx) (h0 hy), t2 x y hx hy]
    simp only [Units.val_mul, map_mul, MulMemClass.coe_mul]
    ring
  · beta_reduce
    rw [hθ v x hx, t3 x hx]; simp

theorem dual_tame {w v : Pl F} {χ : Fv v → Ql l} (h : TameTaylorWilesSystems.IsTameChar v χ) (κ : Fv w ≃+* Fv v)
    (hκ : ∀ z, Valued.v (κ z) = Valued.v z) : TameTaylorWilesSystems.IsTameChar w fun y => (χ (κ y))⁻¹ := by
  obtain ⟨t1, t2, t3⟩ := h
  refine ⟨by simp [t1], fun x y hx hy => ?_, fun x hx => ?_⟩
  · beta_reduce
    rw [map_mul, t2 _ _ ((hκ x).trans hx) ((hκ y).trans hy), mul_inv]
  · beta_reduce
    rw [t3 _ (by rw [← map_one κ, ← map_sub, hκ]; exact hx), inv_one]

theorem local_galois_tame : LocalGlobalTorsion.T.LocalCharactersTame := by
  intro l _ E E' F _ _ D θ σ w κ hD hκ hθ
  refine ⟨fun i => ?_, fun v y z hy hz => loc_mul θ v hy hz⟩
  fin_cases i
  · exact base_tame hD θ σ hθ w 0
  · exact base_tame hD θ σ hθ w 1
  · exact dual_tame (base_tame hD θ σ hθ _ 1) κ hκ
  · exact dual_tame (base_tame hD θ σ hθ _ 0) κ hκ

end DerivedPatching.TameLocalGalois
end
end
section

theorem LocalGlobalTorsion.T.local_galois_field_holds : LocalGlobalTorsion.T.RootOfUnityExtension := DerivedPatching.TameLocalGalois.local_galois_field
theorem LocalGlobalTorsion.T.local_galois_character_holds : LocalGlobalTorsion.T.TameCharacterExists := DerivedPatching.TameLocalGalois.local_galois_character
theorem LocalGlobalTorsion.T.local_galois_integral_holds : LocalGlobalTorsion.T.TriangularDiagonalIntegral := DerivedPatching.TameLocalGalois.local_galois_integral
theorem LocalGlobalTorsion.T.local_galois_tame_holds : LocalGlobalTorsion.T.LocalCharactersTame := DerivedPatching.TameLocalGalois.local_galois_tame

end
section

open CharactersWithLocalConditions LocalLiftingRing NumberField
open AutomorphyLiftingStatement hiding Pl
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace DerivedPatching
namespace PrimeOneModFiftyThree

theorem ex_char {K : Type*} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) (ϖ : Kˣ)
    (hϖ : v (ϖ : K) = WithZero.exp (-1 : ℤ)) {M : ℕ} (lg : K → ZMod M)
    (hadd : ∀ x y, v x = 1 → v y = 1 → lg (x * y) = lg x + lg y) :
    ∃ χ : Kˣ →* Multiplicative (ZMod M), ∀ y : Kˣ, v (y : K) = 1 → χ y = Multiplicative.ofAdd (lg y) := by
  have hv0 : ∀ y : Kˣ, v (y : K) ≠ 0 := fun y => (Valuation.ne_zero_iff v).2 y.ne_zero
  let n : Kˣ → ℤ := fun y => WithZero.log (v (y : K))
  let e : Kˣ → Kˣ := fun y => y * ϖ ^ n y
  have hn : ∀ x y, n (x * y) = n x + n y := fun x y => by
    simp only [n, Units.val_mul, map_mul]
    exact WithZero.log_mul (hv0 x) (hv0 y)
  have he1 : ∀ y, v (e y : K) = 1 := fun y => by
    have h : v (y : K) = WithZero.exp (n y) := (WithZero.exp_log (hv0 y)).symm
    simp only [e, Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀, hϖ]
    rw [h, ← WithZero.exp_zsmul, ← WithZero.exp_add]
    simp
  have hem : ∀ x y, e (x * y) = e x * e y := fun x y => by
    simp only [e, hn, zpow_add]
    exact mul_mul_mul_comm _ _ _ _
  refine ⟨MonoidHom.mk' (fun y => Multiplicative.ofAdd (lg (e y))) fun x y => ?_, fun y hy => ?_⟩
  · rw [hem, Units.val_mul, hadd _ _ (he1 x) (he1 y), ofAdd_add]
  · have : n y = 0 := by simp [n, hy]
    simp [e, this]

theorem exists_tame_ramified_character_zmod_53 {F : Fld} [NumberField F] (q : Pl F) (h : LocalGlobalTorsion.qw q ≡ 1 [MOD 53]) :
    ∃ χ : (Fv q)ˣ →* Multiplicative (ZMod 53), (∀ y : (Fv q)ˣ, Valued.v ((y : Fv q) - 1) < 1 → χ y = 1) ∧
      ∃ u : (Fv q)ˣ, Valued.v (u : Fv q) = 1 ∧ χ u ≠ 1 := by
  have hq1 : 1 ≤ LocalGlobalTorsion.qw q := Nat.pos_of_ne_zero fun e0 => q.ne_bot (Ideal.absNorm_eq_zero_iff.1 e0)
  obtain ⟨lg, hadd, hone, hsurj⟩ := TameTaylorWilesSystems.TaylorWilesLevels.tameLog F q 53 (by norm_num) ((Nat.modEq_iff_dvd' hq1).1 h.symm)
  obtain ⟨ϖ, hϖ⟩ := TameTaylorWilesSystems.IntegralEigenvalues₂.exists_unif q
  obtain ⟨χ, hχ⟩ := ex_char Valued.v ϖ hϖ lg hadd
  obtain ⟨y, hy, hy1⟩ := hsurj 1
  have hy0 : y ≠ 0 := fun e0 => by rw [e0, map_zero] at hy; exact zero_ne_one hy
  refine ⟨χ, fun y hy => ?_, Units.mk0 y hy0, hy, ?_⟩
  · have h1 : Valued.v (y : Fv q) = 1 := by
      have := Valuation.map_one_add_of_lt Valued.v hy
      simpa using this
    rw [hχ y h1, hone _ hy, ofAdd_zero]
  · rw [hχ (Units.mk0 y hy0) hy, Units.val_mk0, hy1]
    exact fun e => absurd (Multiplicative.ofAdd.injective e) (by decide)
end PrimeOneModFiftyThree
end DerivedPatching
end
end
