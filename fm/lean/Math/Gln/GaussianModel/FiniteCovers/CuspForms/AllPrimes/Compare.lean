import Gln.GaussianModel.FiniteCovers.CuspForms.AllPrimes.FiniteExtensionFactoring
import Gln.GaussianModel.FiniteCovers.CuspForms.AllPrimes.HeckeTwistedZeta
import Gln.GaussianModel.FiniteCovers.CuspForms.AllPrimes.ProjectiveLineFixedPoints
import Gln.GaussianModel.FiniteCovers.CuspForms.AllPrimes.Twists
import Gln.GaussianModel.Foundations.ArtinReciprocity.DirichletRayClassCharacters
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

noncomputable section
namespace FiniteCoverTheory.Forms.AllPrimesCuspForms
open NumberField IsDedekindDomain Finset GaussianFoundations.Statement
open Filter (cofinite)
open GaussianFoundations.HeckeCharacters₂ (Power size isPrimePow_absNorm)
open RankTwoForms.Statement (Eigenform)
open scoped Classical

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] {f : Eigenform F} {v : HeightOneSpectrum (𝓞 F)}
  {ρ : Gal(L/F) →* GL (Fin 2) ℂ} {m n : ℕ} {ζ : L} {Q : Ideal (𝓞 L)} [Q.IsPrime] {g : Gal(L/F)}

def residue (a : ZMod m) (x : Power F) : ℂ := if a = size x then 1 else 0

theorem exists_residue (l : 1 < m) (c : v.asIdeal.absNorm.Coprime m) (a : (ZMod m)ˣ) :
    ∃ 𝔫, ¬v.asIdeal ∣ 𝔫 ∧ residue a.1 ∈ Submodule.span ℂ (values '' {φ : Hecke F | φ.𝔪 ∣ 𝔫}) := by
  have := NeZero.of_gt l
  choose φ _ _ away e using fun χ : DirichletCharacter ℂ m => ((GaussianFoundations.Artin.ray_absNorm (F := F) l).comp χ.toMonoidHom).exists_hecke
  replace e (χ) (x : Power F) : values (φ χ) x = χ (size x) := by
    rw [size, Nat.cast_pow, map_pow, values]
    by_cases k : GaussianFoundations.Artin.Away m x.1.asIdeal
    · rw [e χ _ k]; rfl
    · rw [(φ χ).eq_zero _ (mt (away χ _).1 k), χ.map_nonunit (mt (ZMod.isUnit_iff_coprime ..).1 k)]
  refine ⟨∏ χ, (φ χ).𝔪, v.prime.not_dvd_finsetProd fun χ _ => Automorphic.isCoprime_place.1 ((away χ _).2 c), ?_⟩
  rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℂ) |>.2 (Nat.totient_pos.2 l.pos).ne'),
    show (m.totient : ℂ) • residue a.1 = ∑ χ : DirichletCharacter ℂ m, χ a.1⁻¹ • values (φ χ) by
      ext x; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e, DirichletCharacter.sum_char_inv_mul_char_eq ℂ a.isUnit, residue, mul_boole]]
  exact sum_mem fun χ k => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, dvd_prod_of_mem (fun χ => (φ χ).𝔪) k, rfl⟩)

omit [NumberField F] in
theorem IsFrob.autToPow [NeZero m] (h : IsFrob Q n g) (z : IsPrimitiveRoot ζ m) (o : (m : 𝓞 L) ∉ Q) : (z.autToPow F g : ZMod m) = n := by
  have : NeZero (m : 𝓞 L ⧸ Q) := ⟨by simpa using mt Ideal.Quotient.eq_zero_iff_mem.1 o⟩
  have p : IsPrimitiveRoot (Ideal.Quotient.mk Q z.toInteger) m := Polynomial.isRoot_cyclotomic_iff.1 <| by
    simpa using (z.toInteger_isPrimitiveRoot.isRoot_cyclotomic (NeZero.pos m)).map (f := Ideal.Quotient.mk Q)
  have e := Ideal.Quotient.eq.2 (h z.toInteger)
  rwa [← show z.toInteger ^ _ = g • z.toInteger from RingOfIntegers.ext (z.autToPow_spec F g), map_pow, map_pow,
    (p.isOfFinOrder (NeZero.ne m)).pow_eq_pow_iff_modEq, ← p.eq_orderOf, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val] at e

def cross (φ : Gal(L/F) → ℂ) (x : Power F) : ℂ := ∑ Q : x.1.asIdeal.primesOver (𝓞 L), Q.1.inertiaDeg (𝓞 F) * ∑ g ∈ frobeniusPowerElements F Q.1 (size x), φ g

variable [IsGalois F L]

theorem cross_known (H : Subgroup Gal(L/F)) {ψ : Hecke F} (c : IsCoprime v.asIdeal ψ.𝔪) : cross (fun g => if g ∈ H then 1 else 0) * values ψ ∈ known v := by
  let E := IntermediateField.fixedField H
  convert (known v).smul_mem (Nat.card Gal(L/E)) (zeta_known E c) using 1
  rw [← smul_mul_assoc]
  congr 1 with x
  simp only [cross, sum_boole, ← card_frobeniusPowerElements_fixed, Pi.smul_apply, push_one, smul_eq_mul]
  exact_mod_cast (sum_card_tower x.1.asIdeal (E := E) (L := L) x.2).trans (mul_comm ..)

theorem cross_sub (φ : Gal(L/F) → ℂ) (z : ℂ) (x : Power F) : cross φ x - Nat.card Gal(L/F) * z = cross (φ · - z) x := by
  simp [cross, ← sum_card_frobeniusPowerElements x.1.asIdeal x.2, mul_sub, sum_mul, mul_assoc, size, -Nat.card_eq_fintype_card]

theorem Fits.trace (h : Fits f ρ v) [Q.LiesOver v.asIdeal] {k : ℕ+} (e : IsFrob Q (size (v, k)) g) : (ρ g).1.trace = traces f (v, k) := by
  obtain ⟨σ, s⟩ := exists_frob Q v.asIdeal
  obtain ⟨i, rfl⟩ := mul_right_surjective (σ ^ (k : ℕ)) g
  rw [map_mul, (h Q i).1 ((s.pow k).mul_iff.1 (by rwa [one_mul])), one_mul, map_pow, Units.val_pow_eq_pow_val]
  exact ((h Q σ).2 s).elim trace_pow k

variable (large : ∀ᶠ w in cofinite, Fits f ρ w) (out : ¬v.asIdeal ∣ f.level)
include large out

theorem sum_traces (l : 1 < m) (z : IsPrimitiveRoot ζ m) (c : v.asIdeal.absNorm.Coprime m) (k : ℕ+) (o : ∀ g, ρ g ^ orderOf (size (v, k) : ZMod m) = 1)
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal] : ∑ g ∈ frobeniusPowerElements F Q (size (v, k)), ((ρ g).1.trace - traces f (v, k)) = 0 := by
  have := NeZero.of_gt l
  obtain ⟨a, e⟩ := (ZMod.isUnit_iff_coprime (size (v, k)) m).2 (c.pow_left _)
  rw [← e, orderOf_units] at o
  obtain ⟨𝔫, prime, span⟩ := exists_residue l c a
  obtain ⟨ψ, un, form⟩ := form_known out prime
  have twist (b) (h : ∀ φ : Hecke F, φ.𝔪 ∣ 𝔫 → b * values (ψ * φ) ∈ known v) : b * values ψ * residue a.1 ∈ known v :=
    (Submodule.span_le (p := (known v).comap (LinearMap.mulLeft ℂ (b * values ψ)))).2 (Set.forall_mem_image.2 fun φ d => by simpa [values_mul, mul_assoc] using h φ d) span
  let H (A) := (Subgroup.zpowers (A, a)).comap (ρ.prod (z.autToPow F))
  have mem (x : Power F) (e : a.1 = size x) (Q : x.1.asIdeal.primesOver (𝓞 L)) (g) (k : g ∈ frobeniusPowerElements F Q.1 (size x)) (h) : g ∈ H (ρ h) ↔ ρ g = ρ h := by
    have : z.autToPow F g = a := Units.ext (((mem_frobs.1 k).autToPow z ((((ZMod.isUnit_iff_coprime ..).1 (e ▸ a.isUnit)).cast (R := 𝓞 L)).elim fun _ ⟨_, e⟩ k =>
      Q.1.one_notMem (e ▸ add_mem (Q.1.mul_mem_left _ (by
        simpa [size] using Q.1.pow_mem_of_mem ((Q.1.mem_of_liesOver _ _).1 x.1.asIdeal.absNorm_mem) _ x.2.pos)) (Q.1.mul_mem_left _ k)))).trans e.symm)
    simp only [H, Subgroup.mem_comap, MonoidHom.prod_apply, this, Subgroup.mem_zpowers_iff, Prod.pow_mk, Prod.mk.injEq]
    refine ⟨fun ⟨j, p, q⟩ => ?_, fun e => ⟨1, by simp [e]⟩⟩
    rw [← p, zpow_eq_zpow_iff_modEq.2 ((zpow_eq_zpow_iff_modEq.1 (q.trans (zpow_one a).symm)).of_dvd (mod_cast orderOf_dvd_of_pow_eq_one (o h))), zpow_one]
  have sum (x : Power F) (e : a.1 = size x) : cross (fun g => (ρ g).1.trace) x = ∑ A ∈ univ.image ρ, A.1.trace * cross (fun g => if g ∈ H A then 1 else 0) x := by
    simp only [cross, mul_sum, sum_comm (s := univ.image ρ)]
    refine sum_congr rfl fun Q _ => sum_congr rfl fun g k => ?_
    rw [sum_eq_single_of_mem (ρ g) (by simp) (forall_mem_image.2 fun h _ n => by simp [mem x e Q g k, n.symm])]
    simp [mem x e Q g k, mul_comm]
  have key : (fun x => cross (fun g => (ρ g).1.trace - traces f x) x) * values ψ * residue a.1 ∈ known v := by
    convert sub_mem (sum_mem fun A (_ : A ∈ univ.image ρ) => (known v).smul_mem A.1.trace (twist _ fun φ d => cross_known (H A)
      (Hecke.coprime_inf.2 ⟨un, Automorphic.isCoprime_place.2 fun k => prime (k.trans d)⟩))) ((known v).smul_mem (Nat.card Gal(L/F)) (twist _ form)) using 1
    ext x
    simp only [Pi.mul_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← sum_mul, ← sub_mul]
    by_cases e : a.1 = size x
    · rw [← sum x e, cross_sub]
    · simp [residue, e]
  have := rigid key (large.mono fun w h k => mul_eq_zero_of_left (mul_eq_zero_of_left
    (sum_eq_zero fun Q _ => mul_eq_zero_of_right _ (sum_eq_zero fun g m => sub_eq_zero.2 (h.trace (mem_frobs.1 m)))) _) _) k
  replace := eq_zero_of_ne_zero_of_mul_right_eq_zero (pow_ne_zero _ (ψ.ne_zero_iff.2 ⟨v.ne_bot, un⟩))
    (eq_zero_of_ne_zero_of_mul_right_eq_zero (by simp [residue, e]) this)
  simp only [cross] at this
  rw [sum_congr rfl fun R _ => by rw [sum_frobeniusPowerElements_eq R.1 v.asIdeal Q fun g h => by rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, Matrix.trace_units_conj]],
    ← sum_mul] at this
  exact eq_zero_of_ne_zero_of_mul_left_eq_zero (mod_cast (sum_pos (fun _ _ => Ideal.inertiaDeg_pos ..) univ_nonempty).ne') this

theorem fits_of_root (p : 0 < n) (o : ∀ g, ρ g ^ n = 1) (z : IsPrimitiveRoot ζ m) (e : v.asIdeal.absNorm ^ (2 * n) = m + 1) : Fits f ρ v := by
  intro Q _ _
  have big := (isPrimePow_absNorm v).one_lt
  have l : 2 ^ (2 * 1) ≤ m + 1 := by rw [← e]; gcongr <;> omega
  have sum (k : ℕ+) (d : (k : ℕ) ∣ 2) := sum_traces large out (by omega) z (.coprime_dvd_left (e ▸ dvd_pow_self _ (by omega)) (by simp)) k (fun g => by
    have h := pow_orderOf_eq_one (size (v, k) : ZMod m)
    generalize orderOf (size (v, k) : ZMod m) = j at h
    rw [← Nat.cast_pow, size, ← pow_mul, ← sub_eq_zero, ← Nat.cast_pred (pow_pos big.pos _), ZMod.natCast_eq_zero_iff, Nat.eq_sub_of_add_eq e.symm,
      ← Nat.gcd_eq_left_iff_dvd, Nat.pow_sub_one_gcd_pow_sub_one] at h
    obtain ⟨i, rfl⟩ := Nat.dvd_of_mul_dvd_mul_left two_pos ((Nat.gcd_eq_left_iff_dvd.1 (Nat.pow_right_injective big
      (Nat.sub_one_cancel (pow_pos big.pos _) (pow_pos big.pos _) h))).trans (mul_dvd_mul_right d j))
    rw [pow_mul, o, one_pow]) Q
  let M (n) := ∑ g ∈ frobeniusPowerElements F Q n, (ρ g).1
  have mul {n g} (h : IsFrob Q n g) (m) : M m * ρ g = M (m * n) := by simp [M, ← h.sum, sum_mul]
  have ne : (Q.ramificationIdx (𝓞 F) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Q.ramificationIdx_pos _).ne'
  have card := pow_one v.asIdeal.absNorm ▸ card_frobeniusPowerElements Q v.asIdeal 1
  replace sum (k : ℕ+) (d : (k : ℕ) ∣ 2) : (M (v.asIdeal.absNorm ^ (k : ℕ))).trace = Q.ramificationIdx (𝓞 F) * traces f (v, k) := by
    simpa [M, size, card_frobeniusPowerElements, sub_eq_zero] using sum k d
  have one : (M v.asIdeal.absNorm).trace = Q.ramificationIdx (𝓞 F) * (f.α v + f.β v) := by simpa [traces] using sum 1 (one_dvd _)
  have det : (M v.asIdeal.absNorm).det = Q.ramificationIdx (𝓞 F) ^ 2 * (f.α v * f.β v) := by
    have two : (M v.asIdeal.absNorm * M v.asIdeal.absNorm).trace = Q.ramificationIdx (𝓞 F) * (Q.ramificationIdx (𝓞 F) * (f.α v ^ 2 + f.β v ^ 2)) := by
      rw [mul_sum, sum_congr rfl fun g m => mul (mem_frobs.1 m) _, sum_const, card, Matrix.trace_smul, nsmul_eq_mul, ← sq]
      exact congrArg _ (sum 2 dvd_rfl)
    have e (A : Matrix (Fin 2) (Fin 2) ℂ) : A.det = (A.trace ^ 2 - (A * A).trace) / 2 := by simp [Matrix.mul_apply, Matrix.trace_fin_two, Matrix.det_fin_two]; ring
    rw [e, one, two]; ring
  have unit : IsUnit (M v.asIdeal.absNorm) := by
    rw [Matrix.isUnit_iff_isUnit_det, det]; exact (mul_ne_zero (pow_ne_zero _ ne) (norm_ne_zero_iff.1 (by simp [ramanujan out]))).isUnit
  have un (g) (h : IsFrob Q 1 g) : ρ g = 1 := Units.ext (unit.mul_left_cancel (by simp [mul h]))
  refine fun g => ⟨un g, fun h => ?_⟩
  have : M v.asIdeal.absNorm = (Q.ramificationIdx (𝓞 F) : ℂ) • (ρ g).1 := by
    rw [← card, h.card, Nat.cast_smul_eq_nsmul, ← sum_const, ← one_mul v.asIdeal.absNorm, ← mul h, sum_mul]
    exact sum_congr rfl fun i m => by simp [un i (mem_frobs.1 m)]
  rw [this, Matrix.trace_smul] at one
  rw [this, Matrix.det_smul] at det
  exact ⟨mul_left_cancel₀ ne one, mul_left_cancel₀ (pow_ne_zero _ ne) det⟩

end FiniteCoverTheory.Forms.AllPrimesCuspForms
