import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.PotentiallyCrystallineLift
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.UnitResidues
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.DivisionPolynomialFamily
import Gln.Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.TameRelation
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
section
open scoped Matrix Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField PadicInt Filter
open EllipticTateModule (IsOpenKernelHom IsValuationRingOf ez zO)
open TotallyRealModularity.P.H (zp)
noncomputable section
namespace TotallyRealModularity.H.r
variable {l : ℕ} [hl : Fact l.Prime] {ζ y y' y'' : ℕ → Qb}
def zn (ζ : ℕ → Qb) (n : ℕ) (κ : ℤ_[l]) : Qb := ζ n ^ (toZModPow n κ).val
lemma padicCyclotomic_mul (g h : G) : ez l (g * h) = ez l g * ez l h := map_mul (cyclotomicCharacter Qb l) g.toRingEquiv h.toRingEquiv
lemma zn_add_eq_mul (m : IsCompatibleRootsOfUnity₂ l ζ) (n : ℕ) (a b : ℤ_[l]) : zn ζ n (a + b) = zn ζ n a * zn ζ n b := by
  rw [zn, map_add, ZMod.val_add, ← pow_eq_pow_mod _ (m n).1.pow_eq_one, pow_add]; rfl
lemma galois_zn_eq_zn_ez_mul (m : IsCompatibleRootsOfUnity₂ l ζ) (n : ℕ) (g : G) (a : ℤ_[l]) : g (zn ζ n a) = zn ζ n ((ez l g : ℤ_[l]) * a) := by
  have hs : g (ζ n) = _ := cyclotomicCharacter.spec l (L := Qb) (n := n) g.toRingEquiv (ζ n) (m n).1.pow_eq_one
  rw [zn, zn, map_mul, ZMod.val_mul, ← pow_eq_pow_mod _ (m n).1.pow_eq_one, map_pow, hs, pow_mul]; rfl
lemma zn_ne_zero (m : IsCompatibleRootsOfUnity₂ l ζ) (n : ℕ) (a : ℤ_[l]) : zn ζ n a ≠ 0 :=
  pow_ne_zero _ ((m n).1.ne_zero (pow_ne_zero _ hl.out.ne_zero))
lemma toZModPow_eq_of_zn_eq (m : IsCompatibleRootsOfUnity₂ l ζ) {n : ℕ} {a b : ℤ_[l]} (h : zn ζ n a = zn ζ n b) : toZModPow n a = toZModPow n b :=
  ZMod.val_injective _ ((m n).1.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h)
lemma exists_eq_zn_of_pow_succ (m : IsCompatibleRootsOfUnity₂ l ζ) {z : ℕ → Qb} (z0 : z 0 = 1) (hz : ∀ n, z (n + 1) ^ l = z n) :
    ∃ κ : ℤ_[l], ∀ n, z n = zn ζ n κ := by
  have p : ∀ n, z n ^ l ^ n = 1 := fun n => by
    induction n with
    | zero => simpa using z0
    | succ n ih => rw [pow_succ', pow_mul, hz, ih]
  choose a a1 a2 using fun n => (m n).1.eq_pow_of_pow_eq_one (p n)
  have d : ∀ i, (l : ℤ) ^ i ∣ (a (i + 1) : ℤ) - a i := fun i => by
    have e : ζ i ^ a (i + 1) = ζ i ^ a i := by rw [a2, ← hz, ← a2, ← (m i).2, ← pow_mul, ← pow_mul, mul_comm]
    have z0 := (m i).1.ne_zero (pow_ne_zero _ hl.out.ne_zero)
    have := ((m i).1.zpow_eq_one_iff_dvd ((a (i + 1) : ℤ) - a i)).1 (by
      rw [zpow_sub₀ z0, zpow_natCast, zpow_natCast, e, div_self (pow_ne_zero _ z0)])
    exact_mod_cast this
  refine ⟨ofIntSeq _ (isCauSeq_padicNorm_of_pow_dvd_sub (fun n => (a n : ℤ)) l d), fun n => ?_⟩
  rw [zn, toZModPow_ofIntSeq_of_pow_dvd_sub (fun n => (a n : ℤ)) l d, Int.cast_natCast, ZMod.val_cast_of_lt (a1 n), a2]
def Sys (l : ℕ) (y : ℕ → Qb) : Prop := y 0 ≠ 0 ∧ ∀ n, y (n + 1) ^ l = y n
lemma Sys.ne (s : Sys l y) (n : ℕ) : y n ≠ 0 := by
  induction n with
  | zero => exact s.1
  | succ n ih => exact fun e => ih (by rw [← s.2, e, zero_pow hl.out.ne_zero])
lemma sys_ex {x : Qb} (h : x ≠ 0) : ∃ y, Sys l y ∧ y 1 = x := by
  choose r hr using fun z : Qb => IsAlgClosed.exists_pow_nat_eq z hl.out.pos
  refine ⟨fun n => Nat.casesOn n (x ^ l) fun n => r^[n] x, ⟨pow_ne_zero _ h, fun n => ?_⟩, rfl⟩
  cases n with
  | zero => rfl
  | succ n => show r^[n + 1] x ^ l = r^[n] x; rw [Function.iterate_succ_apply', hr]
lemma mu_ex : ∃ ζ, IsCompatibleRootsOfUnity₂ l ζ := by
  obtain ⟨w, hw⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb l
  obtain ⟨y, s, e⟩ := sys_ex (l := l) (hw.ne_zero hl.out.ne_zero)
  have p : ∀ n, y (n + 1) ^ l ^ n = w := fun n => by
    induction n with
    | zero => simpa using e
    | succ n ih => rw [pow_succ', pow_mul, s.2, ih]
  refine ⟨y, fun n => ⟨?_, s.2 n⟩⟩
  cases n with
  | zero => rw [← s.2, e, hw.pow_eq_one]; simp
  | succ n =>
    rw [← orderOf_eq_prime_pow (x := y (n + 1)) (by rw [p]; exact hw.ne_one hl.out.one_lt)
      (by rw [pow_succ, pow_mul, p, hw.pow_eq_one])]
    exact IsPrimitiveRoot.orderOf _
def kp (l : ℕ) [Fact l.Prime] (ζ : ℕ → Qb) (g : G) (y y' : ℕ → Qb) : ℤ_[l] :=
  Classical.epsilon fun κ => ∀ n, g (y n) = zn ζ n κ * y' n
lemma kummerCocycle_spec₄ (m : IsCompatibleRootsOfUnity₂ l ζ) (s : Sys l y) (s' : Sys l y') {g : G} (e : g (y 0) = y' 0) (n : ℕ) :
    g (y n) = zn ζ n (kp l ζ g y y') * y' n := by
  refine Classical.epsilon_spec (p := fun κ : ℤ_[l] => ∀ n, g (y n) = zn ζ n κ * y' n) ?_ n
  obtain ⟨κ, h⟩ := exists_eq_zn_of_pow_succ m (z := fun n => g (y n) / y' n) (by simp [e, s'.1])
    fun n => by rw [div_pow, ← map_pow, s.2, s'.2]
  exact ⟨κ, fun n => by rw [← h, div_mul_cancel₀ _ (s'.ne n)]⟩
lemma kummerCocycle_mul₄ (m : IsCompatibleRootsOfUnity₂ l ζ) (s : Sys l y) (s' : Sys l y') (s'' : Sys l y'') {g h : G} (e : h (y 0) = y' 0)
    (e' : g (y' 0) = y'' 0) : kp l ζ (g * h) y y'' = kp l ζ g y' y'' + (ez l g : ℤ_[l]) * kp l ζ h y y' := by
  refine ext_of_toZModPow.1 fun n => toZModPow_eq_of_zn_eq m (mul_right_cancel₀ (s''.ne n) ?_)
  rw [← kummerCocycle_spec₄ m s s'' (by rw [← e', ← e]; rfl), AlgEquiv.mul_apply, kummerCocycle_spec₄ m s s' e, map_mul, kummerCocycle_spec₄ m s' s'' e',
    galois_zn_eq_zn_ez_mul m, zn_add_eq_mul m]
  ring
lemma pow_dvd_kp_of_fixed (m : IsCompatibleRootsOfUnity₂ l ζ) (s : Sys l y) {g : G} {n : ℕ} (e0 : g (y 0) = y 0) (e : g (y n) = y n) :
    (l : ℤ_[l]) ^ n ∣ kp l ζ g y y := by
  have := kummerCocycle_spec₄ m s s e0 n
  rw [e, eq_comm, mul_eq_right₀ (s.ne n)] at this
  rw [← Ideal.mem_span_singleton, ← ker_toZModPow, RingHom.mem_ker, toZModPow_eq_of_zn_eq m (b := 0) (by rw [this, zn]; simp), map_zero]
lemma zn_one_eq_zp_toZMod (a : ℤ_[l]) : zn ζ 1 a = zp (ζ 1) (toZMod a) := by
  have : (toZModPow 1 a).val < l := by simpa using ZMod.val_lt (toZModPow 1 a)
  rw [zn, zp, ← MoretBaillyTheory.WeierstrassNormalFormTorsion.val_toZModPow_one, ZMod.val_cast_of_lt this]
def EventuallyNearOne (D : Subgroup G) (p : G → Prop) : Prop := ∀ᶠ g in 𝓝 (1 : G), g ∈ D → p g
lemma nr_iff {D : Subgroup G} {p : G → Prop} :
    EventuallyNearOne D p ↔ ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ D ⊓ Gal N, p g :=
  (krullTopology_mem_nhds_one_iff ℚ Qb _).trans (exists_congr fun _ => and_congr_right fun _ =>
    ⟨fun h _ a => h a.2 a.1, fun h g a b => h g ⟨b, a⟩⟩)
lemma nr_fix (D : Subgroup G) (x : Qb) : EventuallyNearOne D fun g => g x = x :=
  Eventually.mono (((stabilizer_isOpen_of_isIntegral (K := ℚ) x)).mem_nhds (one_mem _)) fun _ h _ => h
lemma EventuallyNearOne.and {D : Subgroup G} {p q : G → Prop} (a : EventuallyNearOne D p) (b : EventuallyNearOne D q) : EventuallyNearOne D fun g => p g ∧ q g :=
  (Eventually.and a b).mono fun _ h m => ⟨h.1 m, h.2 m⟩
lemma EventuallyNearOne.mono {D : Subgroup G} {p q : G → Prop} (a : EventuallyNearOne D p) (b : ∀ g ∈ D, p g → q g) : EventuallyNearOne D q :=
  Eventually.mono a fun g h m => b g m (h m)
lemma nr_all {D : Subgroup G} {T : Type} [Finite T] {p : T → G → Prop} (a : ∀ t, EventuallyNearOne D (p t)) : EventuallyNearOne D fun g => ∀ t, p t g :=
  (eventually_all.2 a).mono fun _ h m t => h t m
lemma residue_padicInt (a : ℤ_[l]) : residue _ (zO l a) = ((toZMod a).val : kl l) := by
  have := toZMod_spec a
  rw [maximalIdeal_eq_span_p, Ideal.mem_span_singleton, ZMod.cast_eq_val] at this
  obtain ⟨d, e⟩ := this
  have l0 : residue (Ol l) l = 0 := LocalLiftingRing.res_eq_zero.2 (by simpa using LocalLiftingRing.norm_natCast_lt_one_and_ne_zero.1)
  conv_lhs => rw [sub_eq_iff_eq_add.1 e]
  simp only [map_add, map_mul, map_natCast] at l0 ⊢
  rw [l0, zero_mul, zero_add]
def eo (l : ℕ) [Fact l.Prime] (g : G) : Ol l := zO l (ez l g)
structure Good (ζ : ℕ → Qb) (D : Subgroup G) (P : Ideal Zb) (ψ : G → (Ol l)ˣ) (c : G → Ol l) : Prop where
  twistedCocycle₃ : ∀ g ∈ D, ∀ h ∈ D, c (g * h) = c g + eo l g * ψ g * c h
  cont : ∀ n : ℕ, EventuallyNearOne D fun g => (l : Ol l) ^ n ∣ c g
  kum : ∃ (I : Type) (_ : Fintype I) (y : I → ℕ → Qb) (κ : I → G → ℤ_[l]) (a : I → Ol l),
    (∀ i, Sys l (y i) ∧ ∀ O, IsValuationRingOf O P → O.valuation (y i 0) = 1) ∧
    EventuallyNearOne D fun g => (∀ i n, g (y i n) = zn ζ n (κ i g) * y i n) ∧ c g = ∑ i, a i * zO l (κ i g)
variable {D : Subgroup G} {D' : Subgroup D}
def ot (t : D ⧸ D') : G := (t.out : D)
lemma cosetRep_mem (t : D ⧸ D') : ot t ∈ D := t.out.2
lemma cosetRep_smul (g : D) (t : D ⧸ D') : ∃ h : D, h ∈ D' ∧ ot (g • t) = g * ot t * h := by
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul D' (g * t.out)
  exact ⟨h, h.2, by rw [← MulAction.Quotient.mk_smul_out, ot, smul_eq_mul, e]; rfl⟩
def ac (g : G) (t : D ⧸ D') : D ⧸ D' := if h : g ∈ D then (⟨g, h⟩ : D) • t else t
lemma ac_eq (g : D) (t : D ⧸ D') : ac g t = g • t := dif_pos g.2
lemma nr_ac (op : EventuallyNearOne D fun g => ∀ h : g ∈ D, ⟨g, h⟩ ∈ D') (t : D ⧸ D') : EventuallyNearOne D fun g => ac g t = t := by
  have c : Continuous fun g : G => (ot t)⁻¹ * g⁻¹ * ot t := by fun_prop
  refine Eventually.mono ((c.tendsto' 1 1 (by simp)).eventually op) fun g h m => ?_
  have m' := mul_mem (mul_mem (inv_mem (cosetRep_mem t)) (inv_mem m)) (cosetRep_mem t)
  refine (ac_eq ⟨g, m⟩ t).trans ?_
  rw [← MulAction.Quotient.mk_smul_out]
  refine (QuotientGroup.eq.2 ?_).trans t.out_eq'
  convert h m' m' using 1
  ext1; simp [ot]
theorem transfer [Fintype (D ⧸ D')] {P : Ideal Zb} (hP : P.IsMaximal) (le : D ≤ Dec P) (m : IsCompatibleRootsOfUnity₂ l ζ) (s : Sys l y)
    (op : EventuallyNearOne D fun g => ∀ h : g ∈ D, ⟨g, h⟩ ∈ D') (fx : ∀ h : D, h ∈ D' → (h : G) (y 0) = y 0) {ψ : G → (Ol l)ˣ}
    (hψ : IsHom D ψ) (t1 : ∀ h : D, h ∈ D' → ψ h = 1) (n1 : ∃ g ∈ D, ψ g ≠ 1) (b : Ol l) :
    ∃ (c : G → Ol l) (k : D → D ⧸ D' → ZMod l), Good ζ D P ψ c ∧ ∀ g : D,
      (∀ t, (g : G) (ot t (y 1)) = zp (ζ 1) (k g t) * ot (g • t) (y 1)) ∧
      residue _ (c g) = ∑ t, residue _ (b * ψ (ot (g • t))) * ((k g t).val : kl l) := by
  let Y : D ⧸ D' → ℕ → Qb := fun t n => ot t (y n)
  have sY : ∀ t, Sys l (Y t) := fun t => ⟨by simpa [Y] using s.1, fun n => by simp only [Y]; rw [← map_pow, s.2]⟩
  have eY : ∀ (g : D) t, (g : G) (Y t 0) = Y (g • t) 0 := fun g t => by
    obtain ⟨h, a, e⟩ := cosetRep_smul g t
    simp only [Y, e, AlgEquiv.mul_apply, fx h a]
  let a : D ⧸ D' → Ol l := fun t => b * ψ (ot t)
  have ea : ∀ (g : D) t, a (g • t) = ψ g * a t := fun g t => by
    obtain ⟨h, i, e⟩ := cosetRep_smul g t
    simp only [a, e]
    rw [hψ _ (mul_mem g.2 (cosetRep_mem t)) _ h.2, hψ _ g.2 _ (cosetRep_mem t), t1 h i]; push_cast; ring
  have sa : ∑ t, a t = 0 := by
    obtain ⟨g, i, n⟩ := n1
    have := Equiv.sum_comp (MulAction.toPerm (⟨g, i⟩ : D)) a
    simp only [MulAction.toPerm_apply, ea, ← Finset.mul_sum] at this
    by_contra s0
    exact n (Units.ext ((mul_eq_right₀ s0).1 this))
  let κ : G → D ⧸ D' → ℤ_[l] := fun g t => kp l ζ g (Y t) (Y (ac g t))
  have fa : EventuallyNearOne D fun g => ∀ t : D ⧸ D', ac g t = t := nr_all (nr_ac op)
  refine ⟨fun g => ∑ t, a (ac g t) * zO l (κ g t), fun g t => toZMod (κ g t), ⟨fun g hg h hh => ?_, fun n => ?_, ?_⟩,
    fun g => ⟨fun t => ?_, ?_⟩⟩
  · lift g to D using hg
    lift h to D using hh
    have := Equiv.sum_comp (MulAction.toPerm h) fun t => a (g • t) * zO l (kp l ζ g (Y t) (Y (g • t)))
    simp only [κ, ← Subgroup.coe_mul, ac_eq, Finset.mul_sum]
    rw [← this, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Subgroup.coe_mul, mul_smul, kummerCocycle_mul₄ m (sY t) (sY _) (sY _) (eY h t) (eY g _), MulAction.toPerm_apply, ea g, map_add,
      map_mul, eo]
    ring
  · refine (fa.and (nr_all fun t => (nr_fix D (Y t 0)).and (nr_fix D (Y t n)))).mono fun g _ h =>
      Finset.dvd_sum fun t _ => Dvd.dvd.mul_left ?_ _
    have := map_dvd (zO l) (pow_dvd_kp_of_fixed m (sY t) (h.2 t).1 (h.2 t).2)
    simpa [κ, h.1 t] using this
  · let o : D ⧸ D' := (1 : D)
    refine ⟨D ⧸ D', inferInstance, fun t n => Y t n / Y o n, fun t g => κ g t - κ g o, a, fun t =>
      ⟨⟨div_ne_zero (sY t).1 (sY o).1, fun n => by rw [div_pow, (sY t).2, (sY o).2]⟩, fun O hO => ?_⟩,
      fa.mono fun g hg h => ⟨fun t n => ?_, ?_⟩⟩
    · simp only [Y, map_div₀, TotallyRealModularity.P.U.val_dec hP hO (le (cosetRep_mem _))]
      exact div_self ((map_ne_zero _).2 s.1)
    · have k : ∀ t, g (Y t n) = zn ζ n (κ g t) * Y t n := fun t => by
        have := kummerCocycle_spec₄ m (sY t) (sY _) (eY ⟨g, hg⟩ t) n
        rw [← ac_eq] at this
        simpa only [κ, h t] using this
      have e := zn_add_eq_mul m n (κ g t - κ g o) (κ g o)
      rw [sub_add_cancel] at e
      have := zn_ne_zero m n (κ g o)
      rw [map_div₀, k, k, e]; field_simp
    · simp only [h, map_sub, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sa, zero_mul, sub_zero]
  · rw [← zn_one_eq_zp_toZMod]
    simpa only [κ, ac_eq] using kummerCocycle_spec₄ m (sY t) (sY _) (eY g t) 1
  · simp only [map_sum, ac_eq, map_mul (residue _) (a _), residue_padicInt]; rfl
end TotallyRealModularity.H.r
end
end
section
open scoped Matrix Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField PadicInt Filter
open EllipticTateModule (IsOpenKernelHom IsValuationRingOf ez zO)
open TotallyRealModularity.P.H (zp)
noncomputable section
namespace TotallyRealModularity.H.r
variable {l : ℕ} [hl : Fact l.Prime] {ζ : ℕ → Qb}
lemma cont_of {D : Subgroup G} {f : G → Ql l}
    (h : ∀ g ∈ D, ∀ n : ℕ, EventuallyNearOne D fun h => ‖f (g * h) - f g‖ ≤ ‖(l : Ql l)‖ ^ n) : ContinuousOn f D := fun g hg => by
  refine Metric.tendsto_nhds.2 fun e he => ?_
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one he (LocalLiftingRing.norm_natCast_lt_one_and_ne_zero (l := l)).1
  have c : Continuous fun x : G => g⁻¹ * x := by fun_prop
  refine eventually_nhdsWithin_iff.2 (((c.tendsto' g 1 (by simp)).eventually (h g hg n)).mono fun x a m => ?_)
  have := a (mul_mem (inv_mem hg) m)
  simp only [mul_inv_cancel_left] at this
  rw [dist_eq_norm]; exact this.trans_lt hn
lemma fz_nr {A : Type} [Monoid A] {D : Subgroup G} {r : G → A} (h : IsOpenKernelHom D r) : EventuallyNearOne D fun g => r g = 1 := nr_iff.2 h.2
lemma fz_cont {D : Subgroup G} {μ : G → (Ol l)ˣ} (h : IsOpenKernelHom D μ) : ContinuousOn (fun g => ((μ g : Ol l) : Ql l)) D :=
  cont_of fun g hg n => (fz_nr h).mono fun x hx e => by rw [h.1 g hg x hx, e]; simp
lemma nle (x : Ol l) : ‖(x : Ql l)‖ ≤ 1 := mem_padicClosureIntegers_iff_norm_le_one₂.1 x.2
lemma Good.cn {D : Subgroup G} {P ψ} {c : G → Ol l} (h : Good ζ D P ψ c) : ContinuousOn (fun g => (c g : Ql l)) D :=
  cont_of fun g hg n => (h.cont n).mono fun x hx ⟨d, e⟩ => by
    rw [h.twistedCocycle₃ g hg x hx, e, ← mul_assoc, mul_right_comm]
    push_cast
    rw [add_sub_cancel_left, norm_mul, norm_pow]
    exact mul_le_of_le_one_left (by positivity) (by simpa using nle (eo l g * (ψ g : Ol l) * d))
def eu (l : ℕ) [Fact l.Prime] (g : G) : (Ol l)ˣ := Units.map (zO l).toMonoidHom (ez l g)
lemma coe_cyclotomicUnit (g : G) : (eu l g : Ol l) = eo l g := rfl
lemma coe_eo_eq_eps (g : G) : (eo l g : Ql l) = eps l g := rfl
lemma cyclotomicUnit_mul (g h : G) : eu l (g * h) = eu l g * eu l h := by rw [eu, padicCyclotomic_mul, map_mul]; rfl
def sg (μ ψ : G → (Ol l)ˣ) (c : G → Ol l) : Rep 2 (Ol l) := fun g => Matrix.GeneralLinearGroup.mk''
  !![μ g, μ g * c g * ((eu l g * ψ g)⁻¹ : (Ol l)ˣ); 0, μ g * ((eu l g * ψ g)⁻¹ : (Ol l)ˣ)] (by
    rw [Matrix.det_fin_two_of, mul_zero, sub_zero]; exact (μ g * (μ g * (eu l g * ψ g)⁻¹)).isUnit)
lemma val_triangularRep (μ ψ : G → (Ol l)ˣ) (c : G → Ol l) (g : G) : (sg μ ψ c g).val =
  !![(μ g : Ol l), μ g * c g * ((eu l g * ψ g)⁻¹ : (Ol l)ˣ); 0, μ g * ((eu l g * ψ g)⁻¹ : (Ol l)ˣ)] := rfl
lemma uinv (u : (Ol l)ˣ) : (((u⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) = ((u : Ol l) : Ql l)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by exact_mod_cast congrArg (fun x : Ol l => (x : Ql l)) u.inv_mul)
lemma unit_coe_ne_zero (u : (Ol l)ˣ) : ((u : Ol l) : Ql l) ≠ 0 := by exact_mod_cast u.ne_zero
lemma val_generic_triangularRep (μ ψ : G → (Ol l)ˣ) (c : G → Ol l) (g : G) : (gen (sg μ ψ c) g).val =
    !![((μ g : Ol l) : Ql l), (μ g : Ol l) * c g * (eps l g * (ψ g : Ol l))⁻¹; 0, (μ g : Ol l) * (eps l g * (ψ g : Ol l))⁻¹] := by
  have : (((eu l g * ψ g)⁻¹ : (Ol l)ˣ) : Ol l) = (eps l g * (ψ g : Ol l))⁻¹ := uinv _
  rw [← this]
  ext i j; fin_cases i <;> fin_cases j <;> rfl
lemma isRep_triangularRep {D : Subgroup G} {P} {μ ψ : G → (Ol l)ˣ} {c : G → Ol l} (h : Good ζ D P ψ c) (hμ : IsOpenKernelHom D μ) (hψ : IsOpenKernelHom D ψ) :
    IsRep D (sg μ ψ c) := by
  refine ⟨fun a ha b hb => Units.ext ?_, ?_⟩
  · have e : ((eu l (a * b) * ψ (a * b))⁻¹ : (Ol l)ˣ) = (eu l a * ψ a)⁻¹ * (eu l b * ψ b)⁻¹ := by
      rw [cyclotomicUnit_mul, hψ.1 a ha b hb, ← _root_.mul_inv, mul_mul_mul_comm]
    have i : eo l a * ψ a * ((eu l a * ψ a)⁻¹ : (Ol l)ˣ) = 1 := (eu l a * ψ a).mul_inv
    rw [Units.val_mul, val_triangularRep, val_triangularRep, val_triangularRep, e, hμ.1 a ha b hb, h.twistedCocycle₃ a ha b hb, Matrix.mul_fin_two, Units.val_mul,
      Units.val_mul]
    generalize (((eu l a * ψ a)⁻¹ : (Ol l)ˣ) : Ol l) = x at *
    generalize (((eu l b * ψ b)⁻¹ : (Ol l)ˣ) : Ol l) = y at *
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp
    · linear_combination ((μ a : Ol l) * μ b * c b * y) * i
    · ring
  · have i : ContinuousOn (fun g => (eps l g * (ψ g : Ol l))⁻¹) D :=
      ((GaloisComparison.eps_cont l).continuousOn.mul (fz_cont hψ)).inv₀ fun g _ => mul_ne_zero (unit_coe_ne_zero (eu l g)) (unit_coe_ne_zero _)
    simp only [val_generic_triangularRep]
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    fin_cases i <;> fin_cases j
    exacts [fz_cont hμ, ((fz_cont hμ).mul h.cn).mul i, continuousOn_const, (fz_cont hμ).mul i]
lemma lift_GL (W : GL (Fin 2) (kl l)) : ∃ X : GL (Fin 2) (Ol l), Matrix.GeneralLinearGroup.map (residue _) X = W := by
  choose m hm using fun i j => residue_surjective (W.val i j)
  have e : (residue (Ol l)).mapMatrix (Matrix.of m) = W.val := by ext i j; exact hm i j
  refine ⟨Matrix.GeneralLinearGroup.mk'' (Matrix.of m) ((residue_ne_zero_iff_isUnit _).1 ?_), Units.ext e⟩
  rw [RingHom.map_det, e]; exact (Matrix.isUnit_iff_isUnit_det _).1 W.isUnit |>.ne_zero
theorem assemble (K : KummerUnitExtensionsCrystalline) (l2 : l ≠ 2) {F : Fld} {P : Ideal Zb} (t : At l F P) (m : IsCompatibleRootsOfUnity₂ l ζ) {μ ψ : G → (Ol l)ˣ}
    {c : G → Ol l} (h : Good ζ (loc F P) P ψ c) (hμ : IsOpenKernelHom (loc F P) μ) (hψ : IsOpenKernelHom (loc F P) ψ) {w : G → ℤ_[l]ˣ}
    (hd : ∀ g ∈ loc F P, zO l (w g) * μ g ^ 2 = ψ g) {ρb : Rep 2 (kl l)} (W : GL (Fin 2) (kl l))
    (hW : ∀ g ∈ loc F P, ρb g = W * red (sg μ ψ c) g * W⁻¹) : ∃ σ, IsPotCrystallineLocalLift w F P ρb σ := by
  obtain ⟨X, rfl⟩ := lift_GL W
  have r := isRep_triangularRep h hμ hψ
  have r' := isRep_conjRep₂ r X
  obtain ⟨I, _, y, κ, a, hy, n⟩ := h.kum
  obtain ⟨N, fN, hN⟩ := nr_iff.1 (n.and ((fz_nr hμ).and (fz_nr hψ)))
  have fF := t.1
  have t' : At l (F ⊔ N) P := ⟨inferInstance, t.2⟩
  have le : loc (F ⊔ N) P ≤ loc F P := loc_mono le_sup_left
  have hN' := fun g (hg : g ∈ loc (F ⊔ N) P) => hN g ⟨le hg, IntermediateField.fixingSubgroup_antitone le_sup_right hg.2⟩
  have k := K l (F ⊔ N) P ζ I y κ a (sg μ ψ c) l2 t'.1 t.2.1 t.2.2 m
    (fun i => ⟨⟨(hy i).1.1, (hy i).1.2, fun g hg => (hN' g hg).1.1 i⟩, (hy i).2⟩) (r.mono le) fun g hg => by
      obtain ⟨⟨-, e⟩, e1, e2⟩ := hN' g hg
      rw [val_generic_triangularRep, e, e1, e2]; simp
  have L := PadicHodge.laws'
  have k' := L.res 2 l _ _ P _ _ t' t' le_rfl (r.mono le) (r'.mono le)
    ⟨Matrix.GeneralLinearGroup.map (algebraMap _ _) X, fun g _ => by simp [gen, cj]⟩
  refine ⟨cj X (sg μ ψ c), ⟨r', fun g hg => ?_⟩, fun g hg => ?_, fun _ => ⟨⟨_, le_sup_left, t'.1, k'.1 k.1⟩,
    L.desc 2 l _ _ P _ _ t t' le_sup_left r' (fun _ _ _ _ _ => rfl) (k'.1 k.1) (k'.2 _ k.2)⟩, fun n => (n t.2.2).elim⟩
  · rw [hW g hg]; simp [red, cj]
  · have hg' : g ∈ loc F P := ⟨Ideal.inertia_le_stabilizer P hg.1, hg.2⟩
    have : gen (cj X (sg μ ψ c)) g = Matrix.GeneralLinearGroup.map (algebraMap _ _) X * gen (sg μ ψ c) g *
      (Matrix.GeneralLinearGroup.map (algebraMap _ _) X)⁻¹ := by simp [gen, cj]
    rw [this, Units.val_mul, Units.val_mul, Matrix.det_units_conj, val_generic_triangularRep, Matrix.det_fin_two_of, ← hd g hg']
    have a1 : eps l g ≠ 0 := unit_coe_ne_zero (eu l g)
    have a2 := unit_coe_ne_zero (μ g)
    have a3 : ((zO l (w g) : Ol l) : Ql l) ≠ 0 := unit_coe_ne_zero (Units.map (zO l).toMonoidHom (w g))
    change eps l g * ((zO l (w g) : Ol l) : Ql l) * _ = 1
    push_cast; field_simp; ring
end TotallyRealModularity.H.r
end
end
