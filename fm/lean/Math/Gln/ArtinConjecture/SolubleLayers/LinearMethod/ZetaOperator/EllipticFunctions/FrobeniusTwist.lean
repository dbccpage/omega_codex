import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.TraceDuality
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.GroupLaw
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Action
noncomputable section
open Filter Topology PowerSeries
namespace ArtinSoluble.L.Op.EllipticFunctions.Deuring₂
open C.Rec Loc
variable {p : ℕ} [hp : Fact p.Prime] (𝔈 : Curve p) (s : Bool) {ς : ℂ_[p] ≃+* ℂ_[p]}

theorem pp (n : ℤ) (b : PInvertedNaturals p) : ppow p (-n) * (ppow p n * b) = b :=
  Subtype.ext (show (p : ℚ) ^ (-n) * (p ^ n * b) = b by rw [zpow_neg, inv_mul_cancel_left₀ (zpow_ne_zero _ (NeZero.ne _))])

theorem pp' (b : PInvertedNaturals p) : ppow p 1 * (ppow p (-1) * b) = b := by rw [mul_left_comm, pp]

def sc : PInvertedNaturals p ≃+ PInvertedNaturals p := ⟨⟨(ppow p 1 * ·), (ppow p (-1) * ·), pp 1, pp'⟩, mul_add _⟩

section
variable (F : IsFrob ς)
include F

theorem frob_tsum {I : Type} (f : I → ℂ_[p]) : ς (∑' i, f i) = ∑' i, ς (f i) :=
  (AddMonoidHomClass.isometry_of_norm ς F.norm).isClosedEmbedding.map_tsum f

theorem frob_e2 (c : Q2 p) : ς (e2 s c) = e2 (!s) c := by
  have fix := (Padic.denseRange_ratCast p).equalizer ((AddMonoidHomClass.isometry_of_norm ς F.norm).continuous.comp (continuous_algebraMap ℚ_[p] ℂ_[p]))
    (continuous_algebraMap ℚ_[p] ℂ_[p]) (funext fun q => by simp only [Function.comp_apply, map_ratCast])
  have d (z : ℂ_[p]) (h : z ^ p ^ 2 = z) : ς z = z ^ p := by
    have l : ‖z‖ ≤ 1 := not_lt.1 fun l => (lt_self_pow₀ l (Nat.one_lt_pow two_ne_zero hp.1.one_lt)).ne (by rw [← norm_pow, h])
    obtain ⟨a, ha, -, e⟩ := Tower₄.exists_teich (u := ς z) two_pos (by rw [← map_pow, h])
    obtain ⟨b, hb, -, f⟩ := Tower₄.exists_teich (u := z ^ p) two_pos (by rw [pow_right_comm, h])
    rw [← e, ← f, Tower₄.eq_of_mem_Fb_of_norm_sharp_sub_lt ha hb (by rw [e, f]; exact F.pow z l)]
  have k (c : Q2 p) (h : c ^ p ^ 2 = c) : ς (e2 s c) = e2 (!s) c := by
    rw [d _ (by rw [← map_pow, h]), e2_teich _ h, e2_teich _ h, ← pow_mul, ← pow_succ]
    cases s
    · change _ ^ p ^ 2 = _ ^ 1; rw [← map_pow, h, pow_one]
    · rfl
  refine DFunLike.congr_fun (IntermediateField.adjoin_algHom_ext ℚ_[p] (φ₁ := (⟨ς, congrFun fix⟩ : ℂ_[p] →ₐ[ℚ_[p]] ℂ_[p]).comp (e2 s)) (φ₂ := e2 (!s))
    fun x h => k _ (Subtype.ext (?_ : x ^ p ^ 2 = x))) c
  rw [← pow_sub_one_mul (NeZero.ne (p ^ 2)), (Polynomial.mem_nthRootsFinset (Nat.sub_pos_of_lt (Nat.one_lt_pow two_ne_zero hp.1.one_lt)) _).1 h, one_mul]

theorem frobenius_symbol_scalePole {Y : Type} {D : Disc p Unit Y} {ψ : Y → Y} (su : Function.Surjective ψ) (T : ∀ x i b, D.T (ψ x) i (sc b) = ς (D.T x i b)) {P P'}
    (h : P ∈ Tr.sys D) (h' : P' ∈ Tr.sys D) (e : ∀ x, P' (ψ x) = ς (P x)) (c) : Tr.sy D P' (scalePole 1 c) = ς (Tr.sy D P c) := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨a, A, n⟩ := Disc.IsSys.exists_near h hε
  have m := n.2.1 () ()
  have S := Disc.isSeries_coeff (Disc.mem_hol m)
  let E : (Unit → PInvertedNaturals p) ≃ (Unit → PInvertedNaturals p) := .piCongrRight fun _ => sc.toEquiv
  have sum (x) : HasSum (fun b => ς (D.coeff (A () ()) (E.symm b)) * D.mon b (ψ x)) (ς (A () () x)) :=
    E.hasSum_iff.1 (((S.sum x).map ς (AddMonoidHomClass.isometry_of_norm ς F.norm).continuous).congr_fun fun b => by
      simp only [Function.comp_apply, E.symm_apply_apply, map_mul, Disc.mon, map_prod, ← T]; rfl)
  obtain ⟨B, S'⟩ : ∃ B, D.IsSeries (fun b => ς (D.coeff (A () ()) (E.symm b))) B := by
    refine ⟨_, fun ρ r0 r1 => ?_, fun x => Summable.hasSum ((su x).elim fun y e => e ▸ (sum y).summable)⟩
    refine ((S.conv (ρ ^ p) (pow_pos r0 _) (pow_lt_one₀ r0.le r1 hp.1.ne_zero)).comp E.symm.injective.tendsto_cofinite).congr (E.surjective.forall.2 fun b => ?_)
    rw [Function.comp_apply, F.norm, E.symm_apply_apply, ← Real.rpow_natCast_mul r0.le]
    simp [deg, E, sc, ppow]
  have v (x) := (S'.sum (ψ x)).unique (sum x)
  have m' : B ∈ D.int := S'.mem fun _ => (F.norm _).trans_le (Disc.coeff_mem IsRingOfIntegersOfClosed.closed m _)
  have n' : D.Near (fun _ => P') ε (scalePole 1 a) (.of fun _ _ => B) := ⟨hε.le, fun _ _ => m', fun i => su.forall.2 fun x => by
    simpa [Disc.pows, Matrix.mulVec, dotProduct, v, e, ← T, sc, scalePole] using (F.norm _).trans_le (n.2.2 i x)⟩
  have k : D.mul B (.single (scalePole 1 a)) (scalePole 1 c) = ς (D.mul (A () ()) (.single a) c) := by
    rw [← (Symb.hasSum_mul m _ _).tsum_eq, ← (Symb.hasSum_mul m' _ _).tsum_eq, ← E.tsum_eq, frob_tsum F, S'.coeff_eq]
    refine tsum_congr fun b => ?_
    have : (scalePole 1 c).add (E b) = scalePole 1 a ↔ c.add b = a := by
      simp only [Pole.ext_iff, funext_iff]
      exact forall_congr' fun i => (sc.map_add (c.e i) (b i)).symm.congr_left.trans (sc.injective.eq_iff (b := a.e i))
    simp only [E.symm_apply_apply, Symb.single_apply, this, map_mul, apply_ite ς, map_one, map_zero]
    classical exact congrArg _ (if_congr this rfl rfl)
  simpa [k, dist_eq_norm, Tr.sy] using Ser.sub_le' ((Symb.apply_le _ (scalePole 1 c)).trans (Disc.IsSys.norm_inv_sub h' n'))
    ((F.norm _).trans_le ((Symb.apply_le _ c).trans (Disc.IsSys.norm_inv_sub h n)))

theorem exists_tw : ∃ ψ : 𝔈.X → 𝔈.X, Function.Surjective ψ ∧ (∀ x b, 𝔈.D.T (ψ x) () (sc b) = ς (𝔈.D.T x () b)) ∧
    (∀ x, lev 𝔈 false (ψ x) = ς (lev 𝔈 true x)) ∧ ∃ v : Q2 p, ∀ a, ς (tor 𝔈 true a) = tor 𝔈 false (v * a) := by
  have ex (f : ℂ_[p] ≃+* ℂ_[p]) (h : ∀ x, ‖f x‖ = ‖x‖) (n x) : ∃ y, ∀ b, 𝔈.D.T y () b = f (𝔈.D.T x () (ppow p n * b)) :=
    (𝔈.D.surj (fun _ => f.toMonoidHom.compAddChar ((𝔈.D.T x ()).compAddMonoidHom (.mulLeft (ppow p n))))
      fun _ => (h _).trans_lt (Tr.T_lt (D := 𝔈.D) (scalePole n Symb.onePole) x)).imp fun y e b => by rw [e]; rfl
  choose ψ T using ex ς F.norm (-1)
  have T' (x n) : 𝔈.D.T (ψ x) () (ppow p n) = ς (𝔈.D.T x () (ppow p (-1 + n))) := by
    rw [T]; congr 2; exact Subtype.ext (zpow_add₀ (NeZero.ne (p : ℚ)) _ _).symm
  have q0 (x) : 𝔈.q false (ψ x) = ς (𝔈.q true x) := by
    simp only [𝔈.q_eq, quasiLog₂, frob_tsum F, T', map_mul, map_zpow₀, map_natCast, rot, Nat.cast_one, Nat.cast_zero, neg_add_cancel_left, zero_add]
  have q1 (x) : 𝔈.q true (ψ x) = ς (𝔈.q false x) / p := by
    rw [𝔈.q_eq, 𝔈.q_eq, quasiLog₂, quasiLog₂, ← (Equiv.addRight (1 : ℤ)).tsum_eq, frob_tsum F, ← tsum_div_const]
    refine tsum_congr fun i => ?_
    simp only [Equiv.coe_addRight, T', map_mul, map_zpow₀, map_natCast, neg_add', zpow_sub_one₀ (NeZero.ne (p : ℂ_[p])), rot]
    ring_nf
  have lin (a : Q2 p) (x) : ψ (a • x) = a • ψ x := 𝔈.ext_q fun s => by
    cases s <;> simp only [q0, q1, 𝔈.q_smul, ς.map_mul, frob_e2 _ F, Bool.not_true, Bool.not_false, mul_div]
  have l (x) : lev 𝔈 false (ψ x) = ς (lev 𝔈 true x) := by
    refine Cv.lev_eq _ _ ((F.norm _).trans_lt ((range_lev 𝔈 true).le ⟨x, rfl⟩)) ?_ ?_
    · rw [T', ← map_sub, F.norm]; exact (lev_spec 𝔈 true x).1
    · rw [q0, ← Cv.hondaLog_levelPoint]; simp only [P.Honda.lg, frob_tsum F, map_div₀, map_pow, map_natCast]
  obtain ⟨v, e⟩ := (𝔈.zeros false).near (𝔈.D.rad (ψ (𝔈.ξ true))) ((CauchyFormula.rad_eq _).trans_lt (𝔈.D.lt _ _)) (pure (ψ (𝔈.ξ true))) (eventually_pure.2 le_rfl) fun _ => by
    rw [← ς.map_zero, ← (𝔈.q_ξ_eq_zero true true).2 rfl, ← q0]; exact tendsto_pure_nhds _ _
  have e : ψ (𝔈.ξ true) = v • 𝔈.ξ false := 𝔈.D.inj (by ext i b; exact tendsto_nhds_unique (tendsto_pure_nhds (𝔈.D.T · i b) _) (e i b))
  refine ⟨ψ, fun y => (ex ς.symm (fun x => by rw [← F.norm, ς.apply_symm_apply]) 1 y).imp fun x h => 𝔈.D.inj ?_,
    fun x b => (T _ _).trans (congrArg _ (congrArg _ (pp 1 b))), l, v, fun a => by rw [tor, ← l, lin, e, smul_smul, mul_comm, tor]⟩
  ext ⟨⟩ b
  rw [T, h, ς.apply_symm_apply]; exact congrArg _ (pp' b)

theorem frob_cls : ∃ (v : Q2 p) (A : ℂ_[p]), ‖v‖ = 1 ∧ A ≠ 0 ∧ ∀ L : M p Unit →L[ℂ_[p]] ℂ_[p], (∀ a, L (.single (scalePole 1 a)) = ς (L (.single a))) →
    ∀ a r, L (univariateClassicalVector 𝔈 false (ball 0 (v * a)) r 0) = A ^ (r + 1) * ς (L (univariateClassicalVector 𝔈 true (ball 0 a) r 0)) := by
  obtain ⟨ψ, su, T, l, v, t⟩ := exists_tw 𝔈 F
  obtain ⟨A, A0, eA⟩ : ∃ A ≠ 0, ς (𝔈.per true true) = 𝔈.per false false * A :=
    ⟨_, div_ne_zero ((map_ne_zero ς).2 (𝔈.per_ne_zero true true)) (𝔈.per_ne_zero false false), (mul_div_cancel₀ _ (𝔈.per_ne_zero _ _)).symm⟩
  refine ⟨v, A, ?_, A0, fun L hL a r => ?_⟩
  · have z (s a) : tor 𝔈 s a = 0 ↔ ‖a‖ ≤ 1 := by
      rw [tor, ← lev_zero 𝔈 s, lev_eq_iff]; simp only [zero_add, (𝔈.zeros s).inj.eq_iff, exists_eq_right']
    have z (a : Q2 p) : ‖v‖ * ‖a‖ ≤ 1 ↔ ‖a‖ ≤ 1 := by rw [← norm_mul, ← z false, ← t, _root_.map_eq_zero, z]
    have v0 : 0 < ‖v‖ := (norm_nonneg _).lt_of_ne' fun h => by
      have := (z (p : Q2 p)⁻¹).1 (by rw [h, zero_mul]; exact zero_le_one)
      rw [norm_inv, LF.norm_p p (Q2 p), inv_inv] at this; exact hp.1.one_lt.not_ge (mod_cast this)
    have a := z 1
    have b := z v⁻¹
    rw [norm_one, mul_one] at a
    rw [norm_inv, inv_le_one₀ v0] at b
    exact le_antisymm (a.2 le_rfl) (b.1 mul_inv_le_one)
  choose h le R using fun s => Tr.exists_res 𝔈 s (L := L) ⟨norm_nonneg L, L.le_opNorm⟩ 0
  have J (s a) : L (univariateClassicalVector 𝔈 s (ball 0 a) r 0) = jet 𝔈 s (h s) r a := by simp [(R s).jet (le s).conv]
  obtain ⟨Φ, c⟩ : ∃ Φ : ℂ_[p]⟦X⟧ →+* ℂ_[p]⟦X⟧, ∀ g n, coeff n (Φ g) = ς (coeff n g) := ⟨PowerSeries.map ς, fun _ _ => rfl⟩
  have D (g) : Φ (CompatibilityTheory.PowerSeries.derivative _ g) = CompatibilityTheory.PowerSeries.derivative _ (Φ g) := by ext; simp [c, coeff_derivative]
  have S (a : ℂ_[p]) (g) : Φ (a • g) = ς a • Φ g := by ext; simp [c]
  have G : Φ (HondaQuasiLog₂ p 0) = HondaQuasiLog₂ p 0 := by ext; rw [c, HondaQuasiLog₂, coeff_mk]; split_ifs <;> simp
  have G0 : constantCoeff (CompatibilityTheory.PowerSeries.derivative _ (HondaQuasiLog₂ p 0)) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_derivative, HondaQuasiLog₂, coeff_mk, dif_pos ⟨0, rfl⟩]; simp [hp.1.ne_zero]
  have I : Φ (CompatibilityTheory.PowerSeries.derivative _ (HondaQuasiLog₂ p 0))⁻¹ = (CompatibilityTheory.PowerSeries.derivative _ (HondaQuasiLog₂ p 0))⁻¹ := (PowerSeries.eq_inv_iff_mul_eq_one G0).2 (by
    simpa only [map_mul, map_one, D, G] using congrArg Φ (PowerSeries.inv_mul_cancel _ G0))
  have e : h false * CompatibilityTheory.PowerSeries.derivative _ (HondaQuasiLog₂ p 0) = A • Φ (h true * CompatibilityTheory.PowerSeries.derivative _ (HondaQuasiLog₂ p 0)) := by
    refine PowerSeries.ext fun k => mul_left_cancel₀ (𝔈.per_ne_zero false false) ?_
    let E : Pole p Unit ≃ Pole p Unit := ⟨scalePole 1, scalePole (-1), fun _ => Pole.ext (funext fun _ => pp 1 _), fun _ => Pole.ext (funext fun _ => pp' _)⟩
    rw [coeff_smul, c, smul_eq_mul, ← mul_assoc, ← eA, ← map_mul, ← R, ← R, ← Tr.pair_eq, ← Tr.pair_eq L (Tr.sy _ _), M.pair, M.pair, ← E.tsum_eq, frob_tsum F]
    refine tsum_congr fun a => (congrArg₂ (· * ·) (hL a) ?_).trans (ς.map_mul _ _).symm
    exact frobenius_symbol_scalePole F (D := 𝔈.disc Unit) su.comp_left (fun x i => T (x i)) (pow_mem (Tr.level 𝔈 _ 0).sys _) (pow_mem (Tr.level 𝔈 _ 0).sys _)
      (fun x => by simp [Tr.un, l]) a
  have e (r) : (der 𝔈 false)^[r] (h false) = A ^ (r + 1) • Φ ((der 𝔈 true)^[r] (h true)) := by
    induction r with
    | zero =>
      rw [map_mul, D, G, ← smul_mul_assoc] at e
      simpa using mul_right_cancel₀ (ne_zero_of_map G0) e
    | succ r ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, der, der, S, map_mul, I, D, Derivation.map_smul, smul_mul_assoc, smul_smul, smul_smul,
        map_inv₀, eA, pow_succ A (r + 1), mul_inv_rev, mul_assoc, mul_inv_cancel_left₀ A0, mul_comm (A ^ _)]
  rw [J, J, jet, jet, e, ev_smul, ← t]
  simp only [ev, frob_tsum F, c, map_mul, map_pow]

end

theorem isUnit_diag {u : Q2 p} (h : u ≠ 0) : IsUnit (Matrix.diagonal fun _ : Unit => u) := Matrix.isUnit_diagonal.2 (Pi.isUnit_iff.2 fun _ => h.isUnit)

theorem pull_univariateClassicalVector {Ψ : Q2 p → ℂ_[p]} (h : IsCc Ψ) {u : Q2 p} (u0 : u ≠ 0) (r : ℕ) :
    𝔈.pull (.diagonal fun _ => u) (univariateClassicalVector 𝔈 s Ψ r 0) = (e2 s u)⁻¹ ^ (r + 1) • univariateClassicalVector 𝔈 s (fun x => Ψ (u * x)) r 0 := by
  have e : linSubst ((Matrix.diagonal fun _ : Unit => u)⁻¹.transpose.map (e2 s)) (.X () ^ r) = (e2 s u)⁻¹ ^ r • MvPolynomial.X () ^ r := by
    rw [map_pow, ← smul_pow]; simp [linSubst]
  simp only [univariateClassicalVector, pow_zero]
  rw [Curve.pull_cls (Tr.ok 𝔈 s (g := fun _ => 1) h (one_mem _)) (isUnit_diag u0), e, map_smul, smul_smul, pow_succ', Matrix.det_unique]
  simp only [Function.comp_def, Matrix.mulVec_diagonal, Matrix.diagonal_apply_eq]

theorem eq_of_period (L L' : M p Unit →L[ℂ_[p]] ℂ_[p]) {c : ℂ_[p]} (c0 : c ≠ 0)
    (H : ∀ a, ∀ r ≥ 2, L' (univariateClassicalVector 𝔈 s (ball 0 a) r 0) = c ^ (r + 1) * L (univariateClassicalVector 𝔈 s (ball 0 a) r 0)) {r} (hr : 3 ≤ r) (a) :
    L' (univariateClassicalVector 𝔈 s (ball 0 a) r 0) = L (univariateClassicalVector 𝔈 s (ball 0 a) r 0) := by
  obtain _ | r := r
  · omega
  obtain ⟨N, e⟩ : ∃ N : M p Unit →L[ℂ_[p]] ℂ_[p], ∀ α, N α = L' α - c ^ (r + 1) * L α := ⟨L' - c ^ (r + 1) • L, fun _ => rfl⟩
  obtain ⟨h, le, R⟩ := Tr.exists_res 𝔈 s (L := N) ⟨norm_nonneg N, N.le_opNorm⟩ 0
  have J (r a) : jet 𝔈 s h r a = N (univariateClassicalVector 𝔈 s (ball 0 a) r 0) := by simp [R.jet le.conv]
  have b : Bdd ((der 𝔈 s)^[r] h) := Set.MapsTo.iterate (f := der 𝔈 s) (s := {g | Bdd g}) (fun g ⟨B, b⟩ => ⟨B * 1 / ‖𝔈.per s s‖, (le_der_iff 𝔈 s).2 fun n => by
    rw [mul_div_cancel₀ _ (norm_ne_zero_iff.2 (𝔈.per_ne_zero s s)), coeff_derivative, ← Nat.cast_add_one]
    exact norm_mul_le_of_le (b _) (natCast_mem (C.Rec.padicComplexIntegers₄ p) _)⟩) r ⟨_, le⟩
  have z : (der 𝔈 s)^[r] h = 0 := PowerSeries.ext fun n => norm_le_zero_iff.1
    (b.le_of_tor 𝔈 s (fun a => norm_le_zero_iff.2 ((J r a).trans (by rw [e, H a r (by omega), sub_self]))) n)
  have z : jet 𝔈 s h (r + 1) a = 0 := by rw [jet, Function.iterate_succ_apply', z]; simp [der, ev]
  rw [J, e, H a _ (by omega), sub_eq_zero, mul_eq_mul_right_iff, pow_succ, mul_eq_left₀ (pow_ne_zero _ c0)] at z
  rw [H a _ (by omega)]
  obtain z | z := z <;> simp [z]

end ArtinSoluble.L.Op.EllipticFunctions.Deuring₂
