import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.OperatorStatements
import Gln.AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.FamilyForm
import Gln.AnabelianGeometry.Foundations.Ordinarity.Characters.Statements

universe u

namespace PadicSections
namespace O
open PadicSections.B

variable {q : ℕ}

theorem deg_sub_hDiv {k F : Type u} [Field k] [Field F] [Algebra k F] (D E : HDiv k F) :
    (D - E).deg = D.deg - E.deg := map_sub (degHom k F) D E

theorem cartierTrace_inj {k F : Type u} [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F]
    (hq : q.Prime) (hk : ∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) (hF : IsFunField k F)
    {g : ℤ} (hg : IsGenus k F g) (hg2 : 2 ≤ g) (hgq : g < (q : ℤ)) (m : FrobeniusModel q k F)
    (hCart : CartierFacts.{u} q) (hRR : RiemannRochForForms.{u} q) (hFin : FrobeniusPowFixedPlacesFinite.{u} q)
    (hDeg1 : PlacesDegreeOne.{u} q) (hConst : UnitFunctionIsConstant.{u} q) (hPD : PrincipalDivisorDegreeZero₅.{u} q)
    (hMove : MovingLemma.{u} q) (hPiEx : AutActsOnForms.{u} q) (hDat : FrobeniusDatumExists.{u} q)
    (hPsW : TwistedCartierPoleBound.{u} q) (hLin : TwistedCartierLinear.{u} q) (hSurj : TwistedActionSurjective.{u} q) (hClassStatement₃ : CartierInjectiveClassInvariant.{u} q)
    (hDim : FormSectionsDimNonprincipal.{u} q) (hMonodromySquareDet : DetEqCharCoef.{u} q)
    (X : HDiv k F) (hXd : X.deg = 0) (hXp : X ∉ Prin k F) (hXk : m.InKer X)
    (hc : m.cCoef g (m.ch (-(HDiv.push m.pi.inv X))) ≠ 0)
    (C : KaehlerDifferential k F →+ KaehlerDifferential k F) (hC : IsCartier q C)
    (D'' : HDiv k F) (hD'' : D'' - ((q : ℤ) ^ (m.s - 1)) • X ∈ Prin k F) :
    ∀ ω ∈ BoundedPoleForms k F ((q : ℤ) • D''), C ω = 0 → ω = 0 := by
  obtain ⟨D, a, hT⟩ := hDat k F hq hk hF g hg hg2 hgq m hCart hMove hFin X hXk
  have hDp : D ∉ Prin k F := by
    intro h
    apply hXp
    have := (Prin k F).sub_mem h hT.cls
    simpa using this
  have hDd : D.deg = 0 := by
    obtain ⟨f, hf0, hf⟩ := hT.cls
    have := hPD k F hq hk hF g hg hg2 hgq m f (D - X) hf0 hf
    rw [deg_sub_hDiv] at this
    omega
  have hS := hFin k F hq hk hF g hg hg2 hgq m 1 one_pos
  set S := hS.toFinset with hSdef
  have hSmem : ∀ V, V ∈ S ↔ HPlace.push m.pi V = V := by
    intro V
    simp [S, Set.Finite.mem_toFinset]
  have hoff : ∀ V ∈ S, D V = 0 := fun V hV =>
    hT.off 1 V one_pos (by omega) (by simpa using (hSmem V).1 hV)
  obtain ⟨P, hP⟩ := hPiEx k F hq hk hF g hg hg2 hgq m m.pi
  obtain ⟨P', hP'⟩ := hPiEx k F hq hk hF g hg hg2 hgq m m.pi.inv
  have hQPositive : 0 < m.Q := pow_pos hq.pos _
  have hmaps : ∀ ω ∈ BoundedPoleForms k F D, TwistedCartierOperator C P m.s a ω ∈ BoundedPoleForms k F D := by
    intro ω hω
    have h1 : InL (((0 : ℕ) : ℤ) • ReducedDivisorOfFinset₃ S) (1 : F) := by
      intro V t _
      simp
    have := hPsW k F hq hk hF g hg hg2 hgq m hCart C P hC hP S hSmem D a hT.ne hT.div hoff 0 1 h1 0 ω
      (by simpa using hω)
    have h0 : (0 + 0 + m.Q - 1) / m.Q = 0 := Nat.div_eq_of_lt (by omega)
    rw [h0] at this
    simpa using this
  obtain ⟨L, hL⟩ := hLin k F hq hk hF g hg hg2 hgq m C P a D hC hP hmaps
  have hdet := hMonodromySquareDet k F hq hk hF g hg hg2 hgq m C P hC hP X D a hT hDd hDp L hL
  haveI : FiniteDimensional k (BoundedPoleForms k F D) :=
    (hDim k F hq hk hF g hg hg2 hgq m hRR hPD D hDd hDp).1
  have hunit : IsUnit (-L) := (LinearMap.isUnit_iff_isUnit_det (-L)).2 (isUnit_iff_ne_zero.2 (hdet ▸ hc))
  have hinj : Function.Injective L := by
    have h2 := (Module.End.isUnit_iff (-L)).1 hunit
    intro x y hxy
    apply h2.1
    simp [hxy]
  intro ω hω hCω
  have hcls : ((q : ℤ) ^ (m.s - 1)) • D - D'' ∈ Prin k F := by
    have h1 := (Prin k F).zsmul_mem hT.cls ((q : ℤ) ^ (m.s - 1))
    have h2 := (Prin k F).sub_mem h1 hD''
    convert h2 using 1
    rw [smul_sub]
    abel
  refine hClassStatement₃ k F hq hk hF g hg hg2 hgq m hCart C hC (((q : ℤ) ^ (m.s - 1)) • D) D'' hcls ?_ ω hω hCω
  intro η hη hCη
  have hs := m.s_pos
  have hQ : ((m.Q : ℕ) : ℤ) • D = (q : ℤ) • (((q : ℤ) ^ (m.s - 1)) • D) := by
    rw [smul_smul, ← pow_succ']
    congr 1
    simp only [FrobeniusModel.Q]
    push_cast
    congr 1
    omega
  have hη' : η ∈ BoundedPoleForms k F ((m.Q : ℤ) • D) := by rw [hQ]; exact hη
  obtain ⟨ω0, hω0, hPω0⟩ := hSurj k F hq hk hF g hg hg2 hgq m hCart P P' hP hP' D a hT.ne hT.div η hη'
  have hL0 : L ⟨ω0, hω0⟩ = 0 := by
    apply Subtype.ext
    rw [hL]
    simp only [TwistedCartierOperator, hPω0, ZeroMemClass.coe_zero]
    obtain ⟨t, ht⟩ : ∃ t, m.s = t + 1 := ⟨m.s - 1, by omega⟩
    rw [ht, Function.iterate_succ_apply, hCη]
    exact Function.iterate_fixed (map_zero C) t
  have := hinj (hL0.trans (map_zero L).symm)
  have hω00 : ω0 = 0 := by simpa using congrArg Subtype.val this
  rw [← hPω0, hω00, smul_zero, map_zero]

theorem inKer_zsmul {k F : Type u} [Field k] [Field F] [Algebra k F] (m : FrobeniusModel q k F)
    (X : HDiv k F) (n : ℤ) (h : m.InKer X) : m.InKer (n • X) := by
  unfold FrobeniusModel.InKer at *
  have := (Prin k F).zsmul_mem h n
  convert this using 1
  rw [map_zsmul, smul_sub, ← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, mul_comm]

theorem pic0ClassOfDegZero_zsmul {k F : Type u} [Field k] [Field F] [Algebra k F] (X : HDiv k F) (hX : X.deg = 0)
    (n : ℤ) (h : (n • X).deg = 0) : Pic0ClassOfDegZero (n • X) h = n • Pic0ClassOfDegZero X hX := by
  unfold Pic0ClassOfDegZero
  exact (map_zsmul (QuotientAddGroup.mk' ((Prin k F).addSubgroupOf (DegreeZeroDivisors k F))) n ⟨X, hX⟩)

theorem zsmul_mem_eigenclasses {k F : Type u} [Field k] [Field F] [Algebra k F] (m : FrobeniusModel q k F)
    (x : PicardZero k F) (hx : x ∈ m.A) (n : ℤ) : n • x ∈ m.A := by
  obtain ⟨h1, h2⟩ := hx
  refine ⟨?_, ?_⟩
  · rw [← natCast_zsmul, smul_smul, mul_comm, ← smul_smul, natCast_zsmul, h1, smul_zero]
  · rw [map_zsmul, h2, ← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, mul_comm]

theorem sign_mul_pow_smul_not_mem_principal {k F : Type u} [Field k] [Field F] [Algebra k F] (M : HDiv k F) (N : ℕ)
    (hcop : N.Coprime q) (hNM : N • M ∈ Prin k F) (hnp : M ∉ Prin k F) (r : ℕ) (ε : ℤ)
    (hε : ε = 1 ∨ ε = -1) : (ε * (q : ℤ) ^ r) • M ∉ Prin k F := by
  intro h
  apply hnp
  have hc : Nat.Coprime (q ^ r) N := (Nat.Coprime.pow_left r hcop.symm)
  have hg := Nat.gcd_eq_gcd_ab (q ^ r) N
  rw [hc.gcd_eq_one] at hg
  have h1 : ((q : ℤ) ^ r) • M ∈ Prin k F := by
    rcases hε with rfl | rfl
    · simpa using h
    · have := (Prin k F).neg_mem h
      simpa [neg_smul] using this
  have h2 : (N : ℤ) • M ∈ Prin k F := by rw [natCast_zsmul]; exact hNM
  have := (Prin k F).add_mem ((Prin k F).zsmul_mem h1 (Nat.gcdA (q ^ r) N))
    ((Prin k F).zsmul_mem h2 (Nat.gcdB (q ^ r) N))
  rw [smul_smul, smul_smul, ← add_smul] at this
  convert this using 1
  rw [show Nat.gcdA (q ^ r) N * (q : ℤ) ^ r + Nat.gcdB (q ^ r) N * (N : ℤ) = 1 by
    push_cast at hg; linarith]
  simp

theorem cartierTrace_of_stages (hCart : CartierFacts.{u} q) (hRR : RiemannRochForForms.{u} q) (hFin : FrobeniusPowFixedPlacesFinite.{u} q)
    (hDeg1 : PlacesDegreeOne.{u} q) (hConst : UnitFunctionIsConstant.{u} q) (hPD : PrincipalDivisorDegreeZero₅.{u} q)
    (hMove : MovingLemma.{u} q) (hPiEx : AutActsOnForms.{u} q) (hDat : FrobeniusDatumExists.{u} q)
    (hPsW : TwistedCartierPoleBound.{u} q) (hLin : TwistedCartierLinear.{u} q) (hSurj : TwistedActionSurjective.{u} q) (hClassStatement₃ : CartierInjectiveClassInvariant.{u} q)
    (hDim : FormSectionsDimNonprincipal.{u} q) (hMonodromySquareDet : DetEqCharCoef.{u} q) (hPiInvC : CharCoefFrobeniusPow.{u} q)
    (hGFin : FrobeniusFixedClassesFinite.{u} q) (hcCoef : CharSumEqEffectiveDivisorSum.{u} q) (hcMq : CharSumNsmulCharEqPow.{u} q)
    (hcMneg : CharSumNegEqUnitMul.{u} q) : EigenclassTraceFormula.{u} q := by
  intro k F _ _ _ _ _ hq hk hF g hg hg2 hgq m N M hMd hN hcop hNM hker hnp hA hc
  unfold CartierInjectiveOnOrbit
  intro C hC i sgn hsgn D'' hD''
  have hG := hGFin k F hq hk hF g hg m
  have hφ : 0 < N.totient := Nat.totient_pos.2 hN
  have hs := m.s_pos
  set r := i + N.totient * m.s + 1 - m.s with hr
  have hexp : m.s - 1 + r = i + N.totient * m.s := by
    have : m.s ≤ N.totient * m.s := Nat.le_mul_of_pos_left _ hφ
    omega
  have hdegε : ∀ ε : ℤ, ((ε * (q : ℤ) ^ r) • M).deg = 0 := fun ε => by
    rw [show ((ε * (q : ℤ) ^ r) • M).deg = degHom k F ((ε * (q : ℤ) ^ r) • M) from rfl, map_zsmul]
    simp [show degHom k F M = M.deg from rfl, hMd]
  have hcM : m.cM g (Pic0ClassOfDegZero M hMd) ≠ 0 := by
    rw [← hcCoef k F hq hk hF g hg m hG M hMd hA]; exact hc
  have hMq' : ∀ t : ℕ, m.cM g (((q : ℤ) ^ t) • Pic0ClassOfDegZero M hMd) = m.cM g (Pic0ClassOfDegZero M hMd) ^ (q ^ t) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hmem := zsmul_mem_eigenclasses m _ hA ((q : ℤ) ^ t)
      calc m.cM g (((q : ℤ) ^ (t + 1)) • Pic0ClassOfDegZero M hMd)
          = m.cM g (q • (((q : ℤ) ^ t) • Pic0ClassOfDegZero M hMd)) := by
            rw [pow_succ', ← smul_smul, natCast_zsmul]
        _ = m.cM g (((q : ℤ) ^ t) • Pic0ClassOfDegZero M hMd) ^ q := hcMq k F hq hk hF g m hG _ hmem
        _ = _ := by rw [ih, ← pow_mul, pow_succ]
  have hcε : ∀ ε : ℤ, (ε = 1 ∨ ε = -1) → m.cCoef g (m.ch ((ε * (q : ℤ) ^ r) • M)) ≠ 0 := by
    intro ε hε
    have hmem : Pic0ClassOfDegZero ((ε * (q : ℤ) ^ r) • M) (hdegε ε) ∈ m.A := by
      rw [pic0ClassOfDegZero_zsmul M hMd _ _]; exact zsmul_mem_eigenclasses m _ hA _
    rw [hcCoef k F hq hk hF g hg m hG _ _ hmem, pic0ClassOfDegZero_zsmul M hMd _ _]
    rcases hε with rfl | rfl
    · rw [one_mul, hMq' r]; exact pow_ne_zero _ hcM
    · obtain ⟨u, hu, hu'⟩ := hcMneg k F hq hk hF g hg m hG _ (zsmul_mem_eigenclasses m _ hA ((q : ℤ) ^ r))
      rw [show ((-1 : ℤ) * (q : ℤ) ^ r) • Pic0ClassOfDegZero M hMd = -(((q : ℤ) ^ r) • Pic0ClassOfDegZero M hMd) by
        rw [neg_one_mul, neg_smul], hu', hMq' r]
      exact mul_ne_zero hu (pow_ne_zero _ hcM)
  have hQ0 : m.Q ≠ 0 := (pow_pos hq.pos _).ne'
  have hcX : m.cCoef g (m.ch (-(HDiv.push m.pi.inv ((sgn * (q : ℤ) ^ r) • M)))) ≠ 0 := by
    have hk' := inKer_zsmul m M (-(sgn * (q : ℤ) ^ r)) hker
    have h1 := hPiInvC k F hq hk hF g hg hg2 hgq m hCart hConst hMove _ hk'
    rw [neg_smul, map_neg] at h1
    intro h0
    rw [h0, zero_pow hQ0] at h1
    apply hcε (-sgn) (by rcases hsgn with rfl | rfl <;> simp)
    rw [neg_mul, neg_smul]
    exact h1.symm
  have hmod : (N : ℤ) ∣ (q : ℤ) ^ (N.totient * m.s) - 1 := by
    have h := Nat.ModEq.pow_totient hcop.symm
    have h2 := h.pow m.s
    rw [one_pow, ← pow_mul] at h2
    have := Nat.modEq_iff_dvd.mp h2.symm
    push_cast at this
    exact this
  obtain ⟨t, ht⟩ := hmod
  have hNM' : (N : ℤ) • M ∈ Prin k F := by rw [natCast_zsmul]; exact hNM
  have hp : (q : ℤ) ^ (m.s - 1) * (sgn * (q : ℤ) ^ r) = sgn * (q : ℤ) ^ i * (q : ℤ) ^ (N.totient * m.s) := by
    rw [mul_left_comm, ← pow_add, hexp, pow_add]; ring
  have e : (q : ℤ) ^ (m.s - 1) * (sgn * (q : ℤ) ^ r) = sgn * (q : ℤ) ^ i + (sgn * (q : ℤ) ^ i * t) * N := by
    rw [hp, show (q : ℤ) ^ (N.totient * m.s) = N * t + 1 by linarith]; ring
  have hcls : D'' - ((q : ℤ) ^ (m.s - 1)) • ((sgn * (q : ℤ) ^ r) • M) ∈ Prin k F := by
    have key : D'' - ((q : ℤ) ^ (m.s - 1)) • ((sgn * (q : ℤ) ^ r) • M) =
        (D'' - (sgn * (q : ℤ) ^ i) • M) - (sgn * (q : ℤ) ^ i * t) • ((N : ℤ) • M) := by
      rw [smul_smul, smul_smul, e, add_smul]; abel
    rw [key]
    exact (Prin k F).sub_mem hD'' ((Prin k F).zsmul_mem hNM' _)
  exact cartierTrace_inj hq hk hF hg hg2 hgq m hCart hRR hFin hDeg1 hConst hPD hMove hPiEx hDat hPsW hLin hSurj
    hClassStatement₃ hDim hMonodromySquareDet _ (hdegε sgn) (sign_mul_pow_smul_not_mem_principal M N hcop hNM hnp r sgn hsgn) (inKer_zsmul m M _ hker) hcX C hC
    D'' hcls

end O
end PadicSections
