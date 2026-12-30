import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.BigImage
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.SplitPrimes
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.StableLattice
section
open scoped Matrix Pointwise Classical nonZeroDivisors
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial
open EllipticTateModule (SplC ez um md zO normOfPlaceUnder IsQuadraticExtensionFld IsOpenKernelHom)
open EllipticTateModule.ResidualFullImage TotallyRealModularity.ResidualImagePowerSums TotallyRealModularity.G EllipticTateModule.BigImagePersistence
noncomputable section
namespace TotallyRealModularity.ResidualCompatibleSystem
variable {l : ℕ} [Fact l.Prime]

theorem zO_injective : Function.Injective (zO l) := fun a b e =>
  Subtype.ext ((algebraMap ℚ_[l] (Ql l)).injective (congrArg (fun x : Ol l => (x : Ql l)) e))

theorem generalLinearGroup_map_jz_injective : Function.Injective (Matrix.GeneralLinearGroup.map (n := Fin 2) (zO l)) := fun a b e =>
  Units.ext (Matrix.ext fun i j => zO_injective (by
    have : (Matrix.GeneralLinearGroup.map (n := Fin 2) (zO l) a).val i j =
      (Matrix.GeneralLinearGroup.map (n := Fin 2) (zO l) b).val i j := by rw [e]
    exact this))

theorem hom_of {H : Subgroup G} {ρ : Rep 2 ℤ_[l]} (h : IsRep H (repOverIntegralClosure ρ)) : IsHom H ρ := fun a ha b hb =>
  generalLinearGroup_map_jz_injective (by rw [map_mul]; exact h.1 a ha b hb)

theorem cont_of {H : Subgroup G} {ρ : Rep 2 ℤ_[l]} (h : IsRep H (repOverIntegralClosure ρ)) :
    ContinuousOn (fun g => (ρ g).val) H := by
  have iso : Isometry (fun x : ℤ_[l] => algebraMap ℚ_[l] (Ql l) (x : ℚ_[l])) := Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_algebraMap']; rfl
  refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
  refine iso.isEmbedding.isInducing.continuousOn_iff.2 ?_
  exact (continuous_id.matrix_elem i j).comp_continuousOn h.2

theorem red_zR_eq_map_jz (ρ : Rep 2 ℤ_[l]) (g : G) : red (repOverIntegralClosure ρ) g = Matrix.GeneralLinearGroup.map (zmodCastToCharField l) (md ρ g) :=
  Units.ext (Matrix.ext fun i j => f_eq _)

theorem isHom_md {H : Subgroup G} {ρ : Rep 2 ℤ_[l]} (h : IsHom H ρ) : IsHom H (md ρ) := fun a ha b hb => by
  show Matrix.GeneralLinearGroup.map _ _ = _
  rw [h a ha b hb]; exact map_mul _ _ _

theorem exists_finite_md_eq_one₂ {k : Fld} {ρ : Rep 2 ℤ_[l]} (h : IsHom (Gal k) ρ) (hc : ContinuousOn (fun g => (ρ g).val) (Gal k)) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gal k ⊓ Gal N, md ρ g = 1 := by
  have fz : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : Gal k, (g : G) ∈ Gal N →
      g ∈ {g : Gal k | ∀ i j, ‖((ρ g).val - 1) i j‖ < 1} := by
    have c : Continuous fun g : Gal k => (ρ g).val := hc.domRestrict
    refine EllipticTateModule.ImaginaryQuadraticHeckeChar.small_N (IsOpen.mem_nhds ?_ fun i j => by simp [rho_one h])
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt ((c.sub continuous_const).matrix_elem i j).norm continuous_const
  obtain ⟨N, hN, fz⟩ := fz
  refine ⟨N, hN, fun g hg => Units.ext (Matrix.ext fun i j => ?_)⟩
  have h0 : PadicInt.toZMod (((ρ g).val - 1) i j) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod]
    exact PadicInt.mem_nonunits.2 (fz ⟨g, hg.1⟩ hg.2 i j)
  rw [Matrix.sub_apply, map_sub, sub_eq_zero] at h0
  rw [reductionMod_val, Matrix.map_apply, h0]
  by_cases e : i = j
  · subst e; simp
  · simp [e]

theorem cyclotomicMod_mul (a b : G) : ez l (a * b) = ez l a * ez l b := map_mul (cyclotomicCharacter Qb l) a.toRingEquiv b.toRingEquiv

variable {u : ℕ} {k M : Fld} {a : Ideal Zb → M} {B : Finset ℕ} {lam : M →+* ℚ_[l]} {ρ : Rep 2 ℤ_[l]}

theorem det_inv (mb : CrystallineSystemMemberOddWeight u k M a B lam ρ) {g : G} (hg : g ∈ Gal k) :
    (ρ g⁻¹).val.det = (ez l g : ℤ_[l]) ^ u := by
  have h1 : ρ g⁻¹ * ρ g = 1 := by
    rw [← hom_of mb.rep _ (inv_mem hg) _ hg, inv_mul_cancel, rho_one (hom_of mb.rep)]
  have h2 : (ρ g⁻¹).val.det * (ρ g).val.det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, h1]; simp
  have h3 := mb.det g hg
  calc (ρ g⁻¹).val.det = (ρ g⁻¹).val.det * ((ρ g).val.det * (ez l g : ℤ_[l]) ^ u) := by rw [h3, mul_one]
    _ = _ := by rw [← mul_assoc, h2, one_mul]

theorem det_frob (hk : FiniteDimensional ℚ k) (mb : CrystallineSystemMemberOddWeight u k M a B lam ρ) {P : Ideal Zb} {φ : G} (hP : P.IsMaximal)
    (lP : (l : Zb) ∉ P) (hφ : IsFrob k P φ) : (ρ φ⁻¹).val.det = ((normOfPlaceUnder k P ^ u : ℕ) : ℤ_[l]) := by
  rw [det_inv mb hφ.1, ez_eq_qP_of_isFrob hk hP lP hφ]; push_cast; rfl

theorem ps_tr {R : Type} [CommRing R] (h : Matrix (Fin 2) (Fin 2) R) :
    ∀ n, (h ^ n).trace = ps h.trace h.det n
  | 0 => by simp [ps]
  | 1 => by simp [ps]
  | n + 2 => by
    have ch : h ^ 2 = h.trace • h - h.det • 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring
    have e : h ^ (n + 2) = h.trace • h ^ (n + 1) - h.det • h ^ n := by
      rw [pow_add h n 2, ch, mul_sub, Matrix.mul_smul, Matrix.mul_smul, mul_one, ← pow_succ]
    rw [e, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, ps_tr h (n + 1), ps_tr h n]
    rfl

theorem ex_P (hk : FiniteDimensional ℚ k) (mb : CrystallineSystemMemberOddWeight u k M a B lam ρ) {m : ℕ} {g : G} (hg : g ∈ Gal k)
    (ho : (md ρ g ^ m).val.trace ^ 2 ≠ 4 * (md ρ g ^ m).val.det) :
    ∃ P : Ideal Zb, P.IsMaximal ∧ Off B P ∧
      ps (a P) ((normOfPlaceUnder k P ^ u : ℕ) : M) m ^ 2 ≠ 4 * ((normOfPlaceUnder k P ^ u : ℕ) : M) ^ m := by
  by_contra hn
  simp only [not_exists, not_and, not_not] at hn
  have c : Continuous fun g : Gal k => (ρ g).val := (cont_of mb.rep).domRestrict
  have hZ : IsClosed {g : Gal k | ps (ρ g).val.trace (ρ g).val.det m ^ 2 = 4 * (ρ g).val.det ^ m} :=
    isClosed_eq ((ps_cont c.matrix_trace c.matrix_det m).pow 2) (continuous_const.mul (c.matrix_det.pow m))
  have := hk
  have all := EllipticTateModule.ImaginaryQuadraticHeckeChar.mem_of_isClosed_of_frobenius_inv_mem (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) (insert l (B.filter Nat.Prime))
    (by simp +contextual [(Fact.out : l.Prime)]) hZ fun P hP off φ hφ => by
      have ho : Off B P := fun p h h' => off p (by simp [h, h'])
      have lP := off l (by simp)
      have e := congrArg lam (hn P hP ho)
      simp only [Set.mem_ofPred_eq, InvMemClass.coe_inv]
      rw [det_frob hk mb hP lP hφ]
      refine (show Function.Injective (PadicInt.Coe.ringHom (p := l)) from Subtype.val_injective) ?_
      rw [map_pow, ps_map, map_mul, map_pow, map_natCast, ← (mb.frob P hP ho lP).2 φ hφ, map_ofNat] at e
      rw [map_pow, ps_map, map_mul, map_pow, map_natCast, map_ofNat]
      exact e
  have := all (⟨g, hg⟩ : Gal k)
  simp only [Set.mem_ofPred_eq] at this
  have e := congrArg PadicInt.toZMod this
  refine ho ?_
  rw [map_pow, ps_map, map_mul, map_pow, map_ofNat, ← trace_md, ← det_md₂] at e
  rw [Units.val_pow_eq_pow_val, ps_tr, Matrix.det_pow]
  exact e

theorem unit_pow' {A : Type} [Group A] (x : A) {L q p b c N : ℕ} (hp : p.Prime) (L0 : 0 < L) (hL : x ^ L = 1)
    (h : x ^ (q * p ^ b) = 1) (hc : ¬ p ^ c ∣ L) (hM : q * p ^ c ∣ N) : x ^ N = 1 := by
  have hd1 := orderOf_dvd_of_pow_eq_one h
  have hd2 : orderOf x ∣ L := orderOf_dvd_of_pow_eq_one hL
  have d0 : orderOf x ≠ 0 := fun e => L0.ne' (Nat.eq_zero_of_zero_dvd (e ▸ hd2))
  obtain ⟨j, d, hd, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd d0 p hp.ne_one
  have hj : j < c := by
    by_contra hj
    exact hc (((pow_dvd_pow p (not_lt.1 hj)).trans (e ▸ Dvd.intro _ rfl)).trans hd2)
  have hcop : Nat.Coprime d (p ^ b) := Nat.Coprime.pow_right _
    ((Nat.Prime.coprime_iff_not_dvd hp).2 hd).symm
  have hdq : d ∣ q := hcop.dvd_of_dvd_mul_right ((Dvd.intro_left _ e.symm).trans hd1)
  refine orderOf_dvd_iff_pow_eq_one.1 (Dvd.dvd.trans ?_ hM)
  rw [e, mul_comm q]
  exact Nat.mul_dvd_mul (pow_dvd_pow p hj.le) hdq

theorem jz_pow_prime_eq_self (z : ZMod l) : zmodCastToCharField l z ^ l = zmodCastToCharField l z := by rw [← map_pow, ZMod.pow_card]

theorem root_pow {x : kl l} {t d : ZMod l} (h : x ^ 2 - zmodCastToCharField l t * x + zmodCastToCharField l d = 0) (d0 : d ≠ 0) :
    x ^ (l ^ 2 - 1) = 1 := by
  have l1 : 1 ≤ l := (Fact.out : l.Prime).one_le
  have x0 : x ≠ 0 := fun e => d0 ((map_eq_zero (zmodCastToCharField l)).1 (by rw [e] at h; simpa using h))
  have fr : (x ^ l) ^ 2 - zmodCastToCharField l t * x ^ l + zmodCastToCharField l d = 0 := by
    have := congrArg (frobenius (kl l) l) h
    simp only [map_add, map_sub, map_mul, map_pow, frobenius_def, map_zero] at this
    simpa [jz_pow_prime_eq_self] using this
  have ff : (x ^ l - x) * (x ^ l - (zmodCastToCharField l t - x)) = 0 := by linear_combination fr - h
  have s : l ^ 2 - 1 = (l - 1) * (l + 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring_nf; omega
  rcases mul_eq_zero.1 ff with e | e
  · have e1 : x ^ (l - 1) = 1 := by
      apply mul_right_cancel₀ x0
      rw [← pow_succ, Nat.sub_add_cancel l1, one_mul, sub_eq_zero.1 e]
    rw [s, pow_mul, e1, one_pow]
  · have e1 : x ^ (l + 1) = zmodCastToCharField l d := by
      rw [pow_succ, sub_eq_zero.1 e]; linear_combination -h
    rw [s, mul_comm, pow_mul, e1, ← map_pow, ZMod.pow_card_sub_one_eq_one d0, map_one]

theorem not_dvd2 {c p : ℕ} (hp : p.Prime) (l1 : 1 < l) (h4 : 4 * p ∣ l - 1) (hc : ¬ p ^ c ∣ l - 1) :
    ¬ p ^ (c + 1) ∣ l ^ 2 - 1 := by
  intro d
  obtain ⟨t, ht⟩ := h4
  have e : l ^ 2 - 1 = (l - 1) * 2 * (1 + 2 * p * t) := by
    have : l = 4 * p * t + 1 := by omega
    rw [ht, this]
    have : (4 * p * t + 1) ^ 2 - 1 = 4 * p * t * (4 * p * t + 2) := by
      rw [show (4 * p * t + 1) ^ 2 = 4 * p * t * (4 * p * t + 2) + 1 by ring]; simp
    rw [this]; ring
  have cop : Nat.Coprime (p ^ (c + 1)) (1 + 2 * p * t) := by
    refine Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h => hp.one_lt.ne' ?_)
    have : p ∣ 1 := (Nat.dvd_add_left (Dvd.intro _ (by ring : p * (2 * t) = 2 * p * t))).1 h
    exact Nat.dvd_one.1 this
  rw [e] at d
  have d2 := cop.dvd_of_dvd_mul_right d
  by_cases p2 : p = 2
  · subst p2
    rw [pow_succ] at d2
    exact hc (Nat.dvd_of_mul_dvd_mul_right (by norm_num) d2)
  · have c2 : Nat.Coprime (p ^ (c + 1)) 2 := Nat.Coprime.pow_left _
      ((Nat.coprime_primes hp Nat.prime_two).2 p2)
    exact hc ((pow_dvd_pow p (Nat.le_succ c)).trans (c2.dvd_of_dvd_mul_right d2))

theorem dvd_sub_one_of_splC_cyc {n : ℕ} (hs : SplC l (cyc n)) (h0 : 0 < n) (hn : ¬ l ∣ n) : n ∣ l - 1 := by
  have lp : l.Prime := Fact.out
  obtain ⟨P, hP, hl⟩ := AutomorphyLiftingStatement.exists_over lp
  obtain ⟨φ, hφ⟩ := EllipticTateModule.ine.2.2.1 ⊥ P inferInstance hP
  have : NeZero n := ⟨h0.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb n
  have e1 := EllipticTateModule.Se.frob_root hP lp hl hφ hn hζ.pow_eq_one 1
  have hd := (EllipticTateModule.ine.2.2.2 ⊥ ⊥ P φ inferInstance inferInstance hP hφ).1.1
  have e2 : φ ζ = ζ := mem_Gal.1 (hs P hP hl hd) ζ (IntermediateField.subset_adjoin _ _ hζ.pow_eq_one)
  rw [pow_one, pow_one, e2] at e1
  have z0 : ζ ≠ 0 := hζ.ne_zero h0.ne'
  refine (hζ.pow_eq_one_iff_dvd _).1 (mul_right_cancel₀ z0 ?_)
  rw [← pow_succ, Nat.sub_add_cancel lp.one_le, one_mul, ← e1]
end TotallyRealModularity.ResidualCompatibleSystem
end
end
section
open scoped Matrix Pointwise Classical nonZeroDivisors
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial
open EllipticTateModule (SplC ez um md zO normOfPlaceUnder IsQuadraticExtensionFld IsOpenKernelHom)
open EllipticTateModule.ResidualFullImage TotallyRealModularity.ResidualImagePowerSums TotallyRealModularity.G EllipticTateModule.BigImagePersistence
noncomputable section
namespace TotallyRealModularity.ResidualCompatibleSystem
variable {l : ℕ} [Fact l.Prime]

theorem cp2 {R : Type} [CommRing R] [Nontrivial R] {m : Matrix (Fin 2) (Fin 2) R} {w : R}
    (h : m.charpoly = (Polynomial.X - 1) * (Polynomial.X - Polynomial.C w)) : m.trace = 1 + w ∧ m.det = w := by
  rw [Matrix.charpoly_fin_two] at h
  have e0 := congrArg (Polynomial.eval 0) h
  have e1 := congrArg (Polynomial.eval 1) h
  simp at e0 e1
  exact ⟨by linear_combination e0 - e1, e0⟩

def cj (Y : GL (Fin 2) (kl l)) (s : GL (Fin 2) (ZMod l)) : GL (Fin 2) (kl l) :=
  Y * Matrix.GeneralLinearGroup.map (zmodCastToCharField l) s * Y⁻¹

theorem conjCoeffChange_mul (Y : GL (Fin 2) (kl l)) (s t : GL (Fin 2) (ZMod l)) : cj Y (s * t) = cj Y s * cj Y t := by
  simp only [cj, map_mul]; group

theorem conjCoeffChange_one (Y : GL (Fin 2) (kl l)) : cj Y 1 = 1 := by simp [cj]

theorem conjCoeffChange_trace (Y : GL (Fin 2) (kl l)) (s : GL (Fin 2) (ZMod l)) : (cj Y s).val.trace = zmodCastToCharField l s.val.trace := by
  rw [cj, Units.val_mul, Units.val_mul, Matrix.trace_units_conj, Matrix.trace_fin_two, Matrix.trace_fin_two, map_add]
  rfl

theorem conjCoeffChange_det (Y : GL (Fin 2) (kl l)) (s : GL (Fin 2) (ZMod l)) : (cj Y s).val.det = zmodCastToCharField l s.val.det := by
  rw [cj, Units.val_mul, Units.val_mul, Matrix.det_units_conj, Matrix.det_fin_two, Matrix.det_fin_two, map_sub, map_mul, map_mul]
  rfl

def eu (l u : ℕ) [Fact l.Prime] : ℤ_[l]ˣ →* (kl l)ˣ :=
  (powMonoidHom u).comp (invMonoidHom.comp ((Units.map (zmodCastToCharField l).toMonoidHom).comp (um l)))

theorem coe_eu_eq_jz (u : ℕ) (v : ℤ_[l]ˣ) : ((eu l u v : (kl l)ˣ) : kl l) = zmodCastToCharField l (((um l v)⁻¹ ^ u : (ZMod l)ˣ) : ZMod l) := by
  show (((Units.map (zmodCastToCharField l).toMonoidHom (um l v))⁻¹ ^ u : (kl l)ˣ) : kl l) = _
  rw [← map_inv, ← map_pow]; rfl

variable {u : ℕ} {k M : Fld} {a : Ideal Zb → M} {B : Finset ℕ} {lam : M →+* ℚ_[l]} {ρ : Rep 2 ℤ_[l]}

theorem noB (hI : EllipticTateModule.T.AbelianInertiaImages) (hR : EllipticTateModule.T.CyclotomicPowerReciprocity) (mb : CrystallineSystemMemberOddWeight u k M a B lam ρ) (hfd : FiniteDimensional ℚ k) (hsp : SplC l k)
    {P₀ : Ideal Zb} {h N c m : ℕ} {π : 𝓞 k} (hm : m = 2 * N * h)
    (hP₀ : P₀.IsMaximal) (hg : Off B P₀) (hl₀ : (l : Zb) ∉ P₀)
    (hspan : Ideal.span {π} = P₀.under (𝓞 k) ^ h)
    (hA : ∀ (T : Finset (k →+* ℚ_[l])) (w : (k →+* ℚ_[l]) → ℤ_[l]) (A : ℤ_[l]),
      (∀ τ, ((w τ : ℤ_[l]) : ℚ_[l]) = τ π) → (A : ℚ_[l]) = lam (a P₀) →
      PadicInt.toZMod ((∏ τ ∈ T, w τ ^ (2 * N * u)) ^ 2 - ps A ((normOfPlaceUnder k P₀ ^ u : ℕ) : ℤ_[l]) m * (∏ τ ∈ T, w τ ^ (2 * N * u)) +
        ((normOfPlaceUnder k P₀ ^ u : ℕ) : ℤ_[l]) ^ m) ≠ 0)
    (hMB : ∀ p ∈ B, p.Prime → ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → (normOfPlaceUnder k P - 1) * p ^ c ∣ N)
    (hc : ∀ p ∈ B, p.Prime → ¬ p ^ c ∣ l ^ 2 - 1) (Y : GL (Fin 2) (kl l))
    (st : ∀ g ∈ Gal k, (cj Y (md ρ g)).val 1 0 = 0)
    (hcp : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ g ∈ Ine P, (md ρ g).val.charpoly =
      (Polynomial.X - 1) * (Polynomial.X - Polynomial.C (((um l (ez l g))⁻¹ ^ u : (ZMod l)ˣ) : ZMod l))) : False := by
  have hρ := hom_of mb.rep
  have hmd := isHom_md hρ
  let r : G → GL (Fin 2) (kl l) := fun g => cj Y (md ρ g)
  have hrh : IsHom (Gal k) r := fun x hx y hy => by
    show cj Y _ = _
    rw [hmd x hx y hy, conjCoeffChange_mul]
  let χ : G → (kl l)ˣ := fun g => if h : (r g).val 0 0 = 0 then 1 else Units.mk0 _ h
  have hχ : ∀ g ∈ Gal k, (χ g : kl l) = (r g).val 0 0 := fun g hg => by
    have h0 : (r g).val 0 0 ≠ 0 := fun e => (r g).det_ne_zero (by
      rw [Matrix.det_fin_two, e, st g hg]; simp)
    simp [χ, h0]
  have hh : IsHom (Gal k) χ := fun x hx y hy => Units.ext (by
    have sy : (r y).val 1 0 = 0 := st y hy
    rw [Units.val_mul, hχ _ (mul_mem hx hy), hχ _ hx, hχ _ hy, hrh x hx y hy, Units.val_mul, Matrix.mul_apply,
      Fin.sum_univ_two, sy, mul_zero, add_zero])
  have hF : IsOpenKernelHom (Gal k) χ := by
    obtain ⟨N, a, b⟩ := exists_finite_md_eq_one₂ hρ (cont_of mb.rep)
    exact ⟨hh, N, a, fun g hg => Units.ext (by
      rw [hχ g hg.1]
      show (cj Y (md ρ g)).val 0 0 = _
      rw [b g hg, conjCoeffChange_one]; simp)⟩
  let e : G → (kl l)ˣ := fun g => eu l u (ez l g)
  have he : IsHom (Gal k) e := fun x _ y _ => by
    show eu l u _ = _
    rw [cyclotomicMod_mul, map_mul]
  have hIk : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Ine P ≤ Gal k := fun P a b =>
    (Ine_le_Dec P).trans (hsp P a b)
  have key : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ g ∈ Ine P, χ g = 1 ∨ χ g = e g := by
    intro P hP hl g hg
    have hk := hIk P hP hl hg
    have t := tri (st g hk)
    obtain ⟨c1, c2⟩ := cp2 (hcp P hP hl g hg)
    rw [conjCoeffChange_trace, conjCoeffChange_det, c1, c2, ← hχ g hk] at t
    have : ((χ g : kl l) - 1) * ((χ g : kl l) - (e g : kl l)) = 0 := by
      show _ * (_ - ((eu l u (ez l g) : (kl l)ˣ) : kl l)) = 0
      rw [coe_eu_eq_jz]
      rw [map_add, map_one] at t
      linear_combination t
    rcases mul_eq_zero.1 this with h | h
    · exact .inl (Units.ext (sub_eq_zero.1 h))
    · exact .inr (Units.ext (sub_eq_zero.1 h))
  have dich : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
      (∀ g ∈ Ine P, χ g = e g) ∨ ∀ g ∈ Ine P, χ g = 1 := by
    intro P hP hl
    by_contra hn
    push Not at hn
    obtain ⟨⟨g, hg, h1⟩, y, hy, h2⟩ := hn
    have hgk := hIk P hP hl hg
    have hyk := hIk P hP hl hy
    have a1 := (key P hP hl g hg).resolve_right h1
    have a2 := (key P hP hl y hy).resolve_left h2
    rcases key P hP hl _ (mul_mem hg hy) with a3 | a3
    · rw [hh _ hgk _ hyk, a1, one_mul] at a3; exact h2 a3
    · rw [hh _ hgk _ hyk, he _ hgk _ hyk, a1, a2, one_mul] at a3
      exact h1 (a1.trans (mul_eq_right.1 a3.symm).symm)
  let Mt : (k →+* ℚ_[l]) → Ideal Zb → Prop := fun τ P => P.IsMaximal ∧ (l : Zb) ∈ P ∧
    ∀ x : 𝓞 k, x ∈ P.under (𝓞 k) ↔ ‖τ x‖ < 1
  let n : (k →+* ℚ_[l]) → ℤ := fun τ => if ∃ P, Mt τ P ∧ ∀ g ∈ Ine P, χ g = e g then 1 else 0
  have hin : ∀ (τ : k →+* ℚ_[l]) (P : Ideal Zb), P.IsMaximal → (l : Zb) ∈ P →
      (∀ x : 𝓞 k, x ∈ P.under (𝓞 k) ↔ ‖τ x‖ < 1) → ∀ g ∈ Ine P, χ g = eu l u (ez l g) ^ n τ := by
    intro τ P hP hl hx g hg
    by_cases hc : ∃ P, Mt τ P ∧ ∀ g ∈ Ine P, χ g = e g
    · have : n τ = 1 := if_pos hc
      rw [this, zpow_one]
      obtain ⟨Q, ⟨hQ, hlQ, hxQ⟩, hall⟩ := hc
      have := hP.isPrime
      have := hQ.isPrime
      obtain ⟨t, ht, rfl⟩ := trans_primes k Q P (Ideal.ext fun x => by rw [hxQ, hx])
      have hgk := hIk _ hP hl hg
      have := hall _ (mem_Ine_smul.1 hg)
      rwa [hom_conj hh ht hgk, hom_conj he ht hgk] at this
    · have : n τ = 0 := if_neg hc
      rw [this, zpow_zero]
      exact (dich P hP hl).resolve_left (fun h => hc ⟨P, ⟨hP, hl, hx⟩, h⟩) g hg
  have l1 : 1 < l := (Fact.out : l.Prime).one_lt
  have hroot : ∀ g ∈ Gal k, χ g ^ (l ^ 2 - 1) = 1 := fun g hg => Units.ext (by
    have t := tri (st g hg)
    rw [conjCoeffChange_trace, conjCoeffChange_det, ← hχ g hg] at t
    have := root_pow t (md ρ g).det_ne_zero
    rw [Units.val_pow_eq_pow_val, this, Units.val_one])
  have hout : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal k, χ g ^ N = 1 := by
    intro P hP hl g hg
    by_cases ho : Off B P
    · have : χ g = 1 := Units.ext (by
        rw [hχ g hg.2]
        show (cj Y (md ρ g)).val 0 0 = _
        have : md ρ g = 1 := by
          show Matrix.GeneralLinearGroup.map _ _ = 1
          rw [(mb.frob P hP ho hl).1 g hg, map_one]
        rw [this, conjCoeffChange_one]; simp)
      rw [this, one_pow]
    · simp only [Off, not_forall, not_not] at ho
      obtain ⟨p', hB, hp', hm'⟩ := ho
      obtain ⟨b, hb⟩ := hI.1 k _ χ p' P hfd hp' hP hm' ⟨fun x hx y hy => hh x hx.2 y hy.2, by
        obtain ⟨-, N, a, b⟩ := hF
        exact ⟨N, a, fun g hg => b g ⟨hg.1.2, hg.2⟩⟩⟩ g hg
      exact unit_pow' _ hp' (Nat.sub_pos_of_lt (Nat.one_lt_pow two_ne_zero l1)) (hroot g hg.2) hb (hc p' hB hp')
        (hMB p' hB hp' P hP hm')
  obtain ⟨φ, hφ⟩ := hI.2.2.1 k P₀ hfd hP₀
  obtain ⟨w, hw, hrec⟩ := hR l k (kl l)ˣ (eu l u) χ n N h π P₀ φ hfd hsp hF hin hout hP₀ hl₀ hφ hspan
  have := fin_emb (l := l) k hfd
  have := Fintype.ofFinite (k →+* ℚ_[l])
  let T : Finset (k →+* ℚ_[l]) := Finset.univ.filter fun τ => n τ = 1
  have hprod : χ φ ^ (2 * N * h) = ∏ τ ∈ T, eu l u (w τ) ^ (2 * N) := by
    rw [hrec, finprod_eq_prod_of_fintype, Finset.prod_filter]
    refine Finset.prod_congr rfl fun τ _ => ?_
    by_cases h1 : n τ = 1
    · rw [if_pos h1, h1, mul_one]; norm_cast
    · have h0 : n τ = 0 := by
        by_contra h2; simp only [n] at h1 h2; split_ifs at h1 h2 <;> simp_all
      rw [if_neg h1, h0]; simp
  have hinv : χ φ⁻¹ = (χ φ)⁻¹ := by
    have := hh φ hφ.1 _ (inv_mem hφ.1)
    rw [mul_inv_cancel, EllipticTateModule.ResidualFullImage.hom_one hh] at this
    exact eq_inv_of_mul_eq_one_right this.symm
  have hx := tri (st _ (inv_mem hφ.1))
  have f1 := (mb.frob P₀ hP₀ hg hl₀).2 φ hφ
  have f2 := det_frob hfd mb hP₀ hl₀ hφ
  set A : ℤ_[l] := (ρ φ⁻¹).val.trace with hAd
  let f : ℤ_[l] →+* kl l := (zmodCastToCharField l).comp PadicInt.toZMod
  have ft : (cj Y (md ρ φ⁻¹)).val.trace = f A := by rw [conjCoeffChange_trace, trace_md]; rfl
  have fd : (cj Y (md ρ φ⁻¹)).val.det = f ((normOfPlaceUnder k P₀ ^ u : ℕ) : ℤ_[l]) := by rw [conjCoeffChange_det, det_md₂, f2]; rfl
  rw [ft, fd, ← hχ _ (inv_mem hφ.1), hinv] at hx
  obtain ⟨e3, e4⟩ := ps_root hx m
  refine hA T (fun τ => (w τ : ℤ_[l])) A hw f1 ?_
  have e2 : f (∏ τ ∈ T, (w τ : ℤ_[l]) ^ (2 * N * u)) = (((χ φ)⁻¹ : (kl l)ˣ) : kl l) ^ m := by
    rw [hm, ← Units.val_pow_eq_pow_val, inv_pow, hprod, ← Finset.prod_inv_distrib, Units.coe_prod, map_prod]
    refine Finset.prod_congr rfl fun τ _ => ?_
    have : (eu l u (w τ) ^ (2 * N))⁻¹ = Units.map (zmodCastToCharField l).toMonoidHom (um l (w τ)) ^ (2 * N * u) := by
      show (((Units.map (zmodCastToCharField l).toMonoidHom (um l (w τ)))⁻¹ ^ u) ^ (2 * N))⁻¹ = _
      rw [inv_pow, inv_pow, inv_inv, ← pow_mul, mul_comm u]
    rw [this, map_pow, Units.val_pow_eq_pow_val]
    rfl
  refine (zmodCastToCharField l).injective ?_
  rw [map_zero]
  show f _ = 0
  rw [map_add, map_sub, map_mul, map_pow, map_pow, e2, ps_map, e3]
  rw [e4, mul_pow]
  ring
end TotallyRealModularity.ResidualCompatibleSystem
end
end
