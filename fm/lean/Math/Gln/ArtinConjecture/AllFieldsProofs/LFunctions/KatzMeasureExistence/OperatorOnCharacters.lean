import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureExistence.RayClassOperator

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000

noncomputable section

open ArtinSoluble ArtinSoluble.Z Filter Topology IsDedekindDomain ArtinAllFieldsLemmas.TateLocalFunctionalEquation
open ArtinAllFieldsProofs.Z (localAdditiveCharacter)
open ArtinAllFieldsProofs.Z.X (quasiCharacterFun)
open scoped Classical Pointwise

namespace ArtinAllFieldsLemmas.KatzMeasureSigmaExistence.RayClassOperator

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ Qb} [NumberField K] {ι : ℂ →+* ℂ_[p]} {v : QPlace}

theorem norm_natCast (m : ℕ) (h : ¬ p ∣ m) : ‖(m : ℂ_[p])‖ = 1 := by
  have e : ‖(m : ℚ_[p])‖ = 1 := Padic.norm_natCast_eq_one_iff.2 ((Fact.out : p.Prime).coprime_iff_not_dvd.2 h)
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', e]

theorem norm_nrm (hv : v.char ≠ p) : ‖(ArtinAllFieldsProofs.Z.nrm K (C.Zeta.pl K v) : ℂ_[p])‖ = 1 := by
  refine norm_natCast _ fun h => hv ?_
  rw [ArtinAllFieldsProofs.Z.nrm, C.Zeta.FunctionalEquation₂.absNorm_eq] at h
  exact ((Nat.prime_dvd_prime_iff_eq Fact.out v.char_prime).1 ((Fact.out : p.Prime).dvd_of_dvd_pow h)).symm

theorem norm_idx (hv : v.char ≠ p) (n : ℕ) : ‖ι (idx (C.Zeta.pl K v) n)‖ = 1 := by
  rw [Int.idx_eq, map_pow, map_natCast, norm_pow, norm_nrm hv, one_pow]

theorem norm_sd (hv : v.char ≠ p) : ‖ι (sd (C.Zeta.pl K v))‖ = 1 := by
  have e := congrArg (fun z => ‖ι z‖) (ArtinAllFieldsLemmas.LocalFourierInversion.selfDual_sq (w := C.Zeta.pl K v))
  simp only [map_mul, map_pow, map_natCast, norm_mul, norm_pow, map_one, norm_one] at e
  rw [show ‖((Ideal.absNorm (C.Zeta.pl K v).asIdeal : ℕ) : ℂ_[p])‖ = 1 from norm_nrm hv, one_pow, mul_one] at e
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 e

variable {ϖ : AdelicSymplecticBasics.Fv K (C.Zeta.pl K v)} (hϖ : Valued.v ϖ = WithZero.exp (-1 : ℤ))
  (hι : ∀ n : ℕ, ‖ι (idx (C.Zeta.pl K v) n)‖ = 1) {S : Set QPlace} {f : GQ → ℂ_[p]}
include hϖ hι

theorem A_inertia (hf : IsFn (C.Zeta.grp K) S f) {d : ℤ} (hd : ∀ x ∈ B (C.Zeta.pl K v) d, localAdditiveCharacter (C.Zeta.pl K v) x = 1)
    {g : GQ} (hg : g ∈ C.Zeta.grp K) {i : GQ} (hi : i ∈ C.Zeta.grp K) (hI : i ∈ v.I) :
    A ι v ϖ d f (g * i) = A ι v ϖ d f g := by
  have I' : i ∈ WeilDeligneTheory.LocalInertiaGroup K v.ideal := ⟨hI, hi⟩
  have W := (WeilDeligneTheory.weil.le (Z.PadicHeckeCharacter.pt K v)).1 I'
  let z : (Z.PadicHeckeCharacter.pt K v).W := ⟨i, W⟩
  have hn : ‖(Z.PadicHeckeCharacter.recip K v z).val‖ = 1 := by
    rw [Z.PadicHeckeCharacter.norm_recip, show WeilDeligneTheory.deg K v.ideal z.1 = 0 from (WeilDeligneTheory.weil.ker (Z.PadicHeckeCharacter.pt K v) _ W).1.2 I', zpow_zero]
  have hu : Valued.v (Z.PadicHeckeCharacter.recip K v z).val = 1 :=
    le_antisymm (Valued.toNormedField.norm_le_one_iff.1 hn.le) (Valued.toNormedField.one_le_norm_iff.1 hn.ge)
  have triv : ∀ x, Valued.v x = 1 → localAdditiveCharacter (C.Zeta.pl K v) (-ϖ ^ d * x) = 1 := fun x hx => hd _ <| by
    rw [mem_B, map_mul, Valuation.map_neg, Tate.v_pow hϖ d, hx, mul_one]
  simp only [A, if_pos hg, if_pos (mul_mem hg hi)]
  rw [← (Int.I_unit hι hu (good_ker hϖ hf d hg)).2]
  congr 1; funext x
  simp only [ker, hN]
  by_cases hx : Valued.v x = 1
  · have hux : Valued.v ((Z.PadicHeckeCharacter.recip K v z).val * x) = 1 := by rw [map_mul, hu, hx, one_mul]
    simp only [if_pos hx, if_pos hux, triv x hx, triv _ hux, mul_one, map_one]
    have x0 : x ≠ 0 := fun k => by simp [k] at hx
    have y0 : ϖ ^ d * x ≠ 0 := mul_ne_zero (pow_ne hϖ d) x0
    obtain ⟨a, ea, la⟩ := lift_eq v (Units.mk0 _ y0)
    obtain ⟨b, eb, lb⟩ := lift_eq v (Units.mk0 (ϖ ^ d * ((Z.PadicHeckeCharacter.recip K v z).val * x)) (mul_ne_zero (pow_ne hϖ d) (by simpa using x0)))
    rw [Units.val_mk0] at la lb
    rw [la, lb, mul_assoc]
    refine lift_congr hf v (z := z * a) (z' := b) ?_ hg
    rw [map_mul, ea, eb]
    ext
    simp only [Units.val_mul, Units.val_mk0]
    ring
  · have hux : ¬ Valued.v ((Z.PadicHeckeCharacter.recip K v z).val * x) = 1 := by rwa [map_mul, hu, one_mul]
    simp only [if_neg hx, if_neg hux, zero_mul]

theorem isFn_A_last (hf : IsFn (C.Zeta.grp K) S f) {d : ℤ} (hd : ∀ x ∈ B (C.Zeta.pl K v) d, localAdditiveCharacter (C.Zeta.pl K v) x = 1) :
    IsFn (C.Zeta.grp K) (S \ primeOf (C.Zeta.grp K) v) (A ι v ϖ d f) where
  cont := (isFn_A hϖ hι hf d).cont
  comm := (isFn_A hϖ hι hf d).comm
  unr := fun u hu g hg i hi hI => by
    by_cases m : u ∈ S
    · obtain ⟨a, ha, rfl⟩ : u ∈ primeOf (C.Zeta.grp K) v := not_not.1 fun k => hu ⟨m, k⟩
      rw [QPlace.mem_I_smul] at hI
      have hi' : a⁻¹ * i * a ∈ C.Zeta.grp K := mul_mem (mul_mem (inv_mem ha) hi) ha
      rw [show i = a * (a⁻¹ * i * a) * a⁻¹ by group,
        ReciprocityContinuity.conj_eq (isFn_A hϖ hι hf d) hg ha hi', A_inertia hϖ hι hf hd hg hi' hI]
    · exact (isFn_A hϖ hι hf d).unr u m g hg i hi hI

theorem A_char {η : AutomorphicRepresentationsGL.Hecke K} {χ : GQ → ℂ_[p]} (hχ : IsChar (C.Zeta.grp K) S χ) (av : IsPadicAvatar₂ ι η χ)
    (hv : v.char ≠ p) (N : ℤ) {g : GQ} (hg : g ∈ C.Zeta.grp K) :
    A ι v ϖ N χ g = χ g * ι (quasiCharacterFun (η.loc (C.Zeta.pl K v)) ϖ ^ N * Tate.J (η.loc (C.Zeta.pl K v)) ϖ N) := by
  set c := η.loc (C.Zeta.pl K v)
  obtain ⟨M, hM1, hM⟩ : ∃ M : ℤ, 1 ≤ M ∧ ∀ y ∈ B (C.Zeta.pl K v) M, quasiCharacterFun c (1 + y) = 1 := exists_level c (Loc.loc_lc η _)
  have sc : IsSchwartzWithLevels (Tate.shellIntegrandOnUnits c ϖ N) := by
    convert sc_psi (Tate.sc_units (c := c) hM1 hM) (-ϖ ^ N) using 1
    funext x
    simp only [Tate.shellIntegrandOnUnits]; split_ifs <;> simp [mul_comm]
  have supp : ∀ x, (quasiCharacterFun c ϖ ^ N • Tate.shellIntegrandOnUnits c ϖ N) x ≠ 0 → x ∈ B (C.Zeta.pl K v) 0 := fun x hx => by
    by_cases k : Valued.v x = 1
    · simp [mem_B, k]
    · simp [Tate.shellIntegrandOnUnits, k] at hx
  have e : ker ι v ϖ χ N g = χ g • fun x => ι ((quasiCharacterFun c ϖ ^ N • Tate.shellIntegrandOnUnits c ϖ N) x) := by
    funext x
    simp only [ker, hN, Pi.smul_apply, smul_eq_mul, Tate.shellIntegrandOnUnits]
    by_cases hx : Valued.v x = 1
    · have x0 : x ≠ 0 := fun k => by simp [k] at hx
      have y0 : ϖ ^ N * x ≠ 0 := mul_ne_zero (pow_ne hϖ N) x0
      obtain ⟨a, ea, la⟩ := lift_eq v (Units.mk0 _ y0)
      rw [Units.val_mk0] at la
      have ϖ0 : ϖ ≠ 0 := fun h => WithZero.exp_ne_zero ((hϖ.symm.trans (by rw [h, map_zero])) : WithZero.exp (-1 : ℤ) = 0)
      simp only [if_pos hx, la, neg_mul, hχ.mul g hg a (Z.PadicHeckeCharacter.mem_grp a), av.loc v hv a, ea]
      rw [← Tate.cfun_zpow_of_ne_zero ϖ0, show ((c (Units.mk0 _ y0) : ℂˣ) : ℂ) = quasiCharacterFun c (ϖ ^ N * x) by rw [quasiCharacterFun, dif_neg y0], quasiCharacterFun_mul c]
      simp only [map_mul]; ring
    · simp [hx]
  simp only [A, if_pos hg]
  rw [e, Int.I_smul hι _ (Int.good_iota (sc.smul _) supp), Int.I_iota hι (sc.smul _) supp]
  congr 2
  rw [Tate.J, ← mean_smul _ sc]

end ArtinAllFieldsLemmas.KatzMeasureSigmaExistence.RayClassOperator
