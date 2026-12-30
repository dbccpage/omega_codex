import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Irreducibility.ScalarStabilizer
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Irreducibility.PeriodPairingVanishing
noncomputable section
open Classical Pointwise
namespace PadicSections.G.FunctionFieldLanglands.B2
open DoubleCosetMass Cv.WhittakerUnfolding

theorem cuspForm_irreducibility_of_howeVectors : FiniteCuspDataOfLevel → CuspFormOrthogonalUnlessDual → HoweMeanOnPartOfBadSet → ScL → DoubleCosetMass.MassLevelChange → DoubleCosetMass.M0 → G0 → G1 → CuspFormsFiniteSupport → Lo.ZMu → Irr1 := by
  intro cl ot hv sl lv m0 g0 g1 fs zm ka K Om _ _ _ _ gen K1 om1 ψ k fr sq S v A t χ φ₀ φ₀' hsq hS E0 E0' T0 T0'
  by_contra! h0
  obtain ⟨K0, om, wd, hK⟩ := ((g1 ka K Om gen K1 om1 ψ k fr).2 S).1
  replace fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ := ⟨fr.1, fr.2.1, fr.2.2.1, fr.2.2.2.1, wd, fr.2.2.2.2.2⟩
  have fr' : IsGlobalCharacterFrame ka K Om gen K0 om ψ⁻¹ := ⟨fr.1, fr.2.1, fr.2.2.1, fr.2.2.2.1, wd, inv_ne_one.2 fr.2.2.2.2.2⟩
  have := fr.1
  have := fr.2.2.1
  have : ∀ V : P ka K, ∃ π : Kˣ, B.IsUnif V (π : K) := fun V => by
    obtain ⟨t, ht⟩ := wd.2.2.1 V
    exact ⟨Units.mk0 t fun h => B.Voc_unif_ne_zero V ht (by simp [h]), ht⟩
  choose pi hpi using this
  obtain ⟨m₁, H1⟩ := hv ka K Om gen K0 om ψ k fr sq pi S _ A φ₀ hpi hK (S.subset_insert v) E0
  obtain ⟨m₂, H2⟩ := hv ka K Om gen K0 om ψ⁻¹ k fr' sq pi S _ _ φ₀' hpi hK (S.subset_insert v) E0'
  obtain ⟨φ, ⟨N, c1, ⟨x, ax, nx⟩, e1⟩, w1, s1⟩ := H1 (m₁ + m₂ + 1) (by omega)
  obtain ⟨φ', E2, w2, s2⟩ := H2 (m₁ + m₂ + 1) (by omega)
  have lf := (g1 ka K Om gen K0 om ψ k fr).1
  have dV : 1 ≤ v.deg := by
    obtain ⟨a, ψ', b, -⟩ := lf v _ (hpi v)
    have := b.1
    exact Nat.pos_of_ne_zero fun e => (Finite.one_lt_card (α := Lo.κ v.1)).ne' (by rw [a, e, pow_zero])
  obtain ⟨N₀, C0, -⟩ := E0
  obtain ⟨N₀', C0', -⟩ := E0'
  obtain ⟨z, e, hE, az, cz, dz, z1, z2⟩ : ∃ (z : Fam ka K (k + 1)) (e : ℕ), 1 ≤ e ∧ IsAdelicFamily z ∧ z ∈ Subgroup.center _ ∧ IsDeg z e ∧
      (∀ g, IsAdelicFamily g → φ₀ (z * g) = φ₀ g) ∧ ∀ g, IsAdelicFamily g → φ₀' (z * g) = φ₀' g := by
    obtain ⟨M, hM, eM⟩ := C0.2.2.2.1
    obtain ⟨e, he, ee⟩ := C0'.2.2.2.1
    have cz : ∀ n, (CentralElementAtPlace v (pi v) n : Fam ka K (k + 1)) ∈ Subgroup.center _ := fun n => Subgroup.mem_center_iff.2 fun g => (centralElementAtPlace_mul_comm _ _ _ _).symm
    have ez : ∀ e M : ℕ, (CentralElementAtPlace v (pi v) (e * M) : Fam ka K (k + 1)) = CentralElementAtPlace v (pi v) e ^ M := fun e M => by
      rw [CentralElementAtPlace, CentralElementAtPlace, zpow_mul, zpow_natCast, map_pow, Pi.mulSingle_pow]
    have az := isAdelicFamily_centralElementAtPlace (k := k + 1) v (pi v)
    refine ⟨_, M * (k + 1) * v.deg * e, Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hM k.succ_pos) dV) he, az (e * M), cz _, ?_,
      fun g hg => by rw [ez, eM g _ hg (az _) (cz _)], fun g hg => by rw [mul_comm (e : ℤ), ez, ee g _ hg (az _) (cz _)]⟩
    convert isDeg_centralElementAtPlace (k := k + 1) v _ (hpi v) (e * M) using 1
    push_cast; ring
  have zc := Subgroup.mem_center_iff.1 cz
  have zf : ∀ g, IsAdelicFamily g → φ (z * g) = φ g := fun g hg => by
    simpa [zc] using span_translates_apply_mul_eq_mul (a := 1) s1 (fun h _ => (zc h).symm) (fun g hg => by rw [zc, z1 g hg, one_mul]) g hg
  have cm : ∀ y h, IsSupportedOnPlaces₂ S h → (Pi.mulSingle v y * h : Fam ka K (k + 1)) = h * Pi.mulSingle v y := fun y h hh => funext fun W => by
    by_cases e : W = v
    · subst e; simp [hh W hS]
    · simp [e]
  have c0 := isC0_of_isFiniteOrderCuspForm c1
  have Z : PeriodPairingVanishes e (φ * φ') := by
    obtain ⟨_, c2, -⟩ := E2
    rw [mul_comm]
    refine periodPairingVanishes_of_mem_span g0 fs lv fr (isC0_of_isFiniteOrderCuspForm c2) ?_ s1
    rintro _ ⟨h, hh, rfl⟩
    obtain ⟨_, ch⟩ := cuspForm_right_translate g0 fr (isC0_of_isFiniteOrderCuspForm C0) (ad_of_onS hh)
    rw [mul_comm]
    refine periodPairingVanishes_of_mem_span g0 fs lv fr ch ?_ s2
    rintro _ ⟨y, hy, rfl⟩
    have o : IsSupportedOnPlaces₂ S (y⁻¹ * h) := fun V hV => by simp [hh V hV, hy V hV]
    obtain ⟨L, cL⟩ := cuspForm_right_translate g0 fr (isC0_of_isFiniteOrderCuspForm C0) (ad_of_onS o)
    have au := isLeftRightInvariantOfLevel_mul (au_top_add_level (isC0_au_top cL) C0'.1) (add_comm L N₀' ▸ au_top_add_level (au_top_of_isFiniteOrderCuspForm C0') cL.1)
    have pe : HasPeriodicDegreeIntegrals _ e _ := ⟨hE, au, itg_add_deg_of_central_invariant g0 fs fr m0 cL au az cz dz fun g hg => by
      simp only [Pi.mul_apply, mul_assoc z, z1 _ (adelic_mul hg (ad_of_onS o)), z2 g hg]⟩
    convert periodPairingVanishes_translate g0 fs lv fr m0 cL pe (h0 _ _ _ o pe) (ad_of_onS hy) using 1
    funext g
    simp [mul_assoc]
  obtain ⟨n, f, f', A', E, -, du, sp, pr⟩ := cl ka K Om gen K0 om ψ k fr sq _ _ _ hsq c0.1 hE az cz dz
  obtain ⟨c, hc⟩ := sp φ c0 zf
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((hc x ax).symm.trans_ne nx)
  obtain ⟨-, cf, zi, ei⟩ := pr i
  have nz : ∑ d ∈ Finset.range e, DegreeClassIntegral N d (φ * f' i) ≠ 0 := by
    simp only [degreeClassIntegral_linear_combination fs fr (isC0_of_isFiniteOrderCuspForm cf) f c hc]
    rw [Finset.sum_comm]
    simpa [← Finset.mul_sum, du] using left_ne_zero_of_mul hi
  have au' := isLeftRightInvariantOfLevel_mul (isC0_au_top c0) (au_top_of_isFiniteOrderCuspForm cf)
  obtain ⟨F, cF, r, ⟨a, ha, it⟩, eF⟩ := exists_projection_preserving_eigAt g0 fs lv fr c0 cf ax nx
  have sc : ∀ c : Om, (∀ g, IsAdelicFamily g → F g = c * φ' g) → False := fun c hc => by
    have := sum_itg_eq_zero_of_periodPairingVanishes g0 fs lv fr c0 (periodPairingVanishes_linear_combination g0 fs lv fr c0 Z Z c 0 (by simpa using hc)) (isLeftRightInvariantOfLevel_mul (isC0_au_top c0) (au_top_of_isFiniteOrderCuspForm cF))
    simp only [it, ← Finset.mul_sum] at this
    exact mul_ne_zero ha nz this
  have kx : ∀ V, ∀ y ∈ Kx (k + 1) V, ∀ W, (Pi.mulSingle V y : Fam ka K (k + 1)) W ∈ Kx (k + 1) W := fun V y hy W =>
    ((kn_placeInclusionGL_iff_mem_Kg (N := 0) rfl y).2 hy W).1
  refine (sl ka K Om gen K0 om ψ⁻¹ k fr' sq pi S v A.inv _ t t χ⁻¹ φ' F hsq hpi hK hS (by omega) E2 ⟨_, cF, ?_, fun V hV => ⟨(e1 V hV).1, ?_⟩⟩ w2 ?_
    ⟨T0'.1, T0'.2.1, T0'.2.2.1, fun g hg y hy p _ => span_translates_apply_mul_eq_mul s2 (cm y) (fun g hg => T0'.2.2.2 g hg y hy p False.elim) g hg⟩
    ⟨T0'.1, T0'.2.1, T0'.2.2.1, fun g hg y hy p _ => ?_⟩).elim sc
  · by_contra! H
    exact sc 0 fun g hg => by rw [H g hg, zero_mul]
  · have q := (ei V (e1 V hV).1).2.1
    have := ot ka K Om gen K0 om ψ _ fr sq _ _ φ (f' i) V _ _ hsq c0 (au_top_of_isFiniteOrderCuspForm cf) (e1 V hV).1 (e1 V hV).2 q
      ⟨hE, au', itg_add_deg_of_central_invariant g0 fs fr m0 c0 au' az cz dz fun g hg => congrArg₂ (· * ·) (zf g hg) (zi g hg).2⟩ nz
    refine eF sq V _ (e1 V hV).1 (by rw [this] at q; exact q) fun t ht n => ?_
    obtain ⟨-, ψ', lo, -⟩ := lf V t ht
    exact (finite_cosets_length_and_inv_length zm lo n).1
  · intro V hV g hg y hy
    rw [← r _ _ (kx V y hy.1) (fun g hg => w1 V hV g hg y hy) g hg, ← mul_assoc, AddChar.inv_apply, ← AddChar.map_add_eq_mul,
      neg_add_cancel, AddChar.map_zero_eq_one, one_mul]
  · rw [← r _ _ (kx v y hy) (span_translates_apply_mul_eq_mul s1 (cm y) fun g hg => T0.2.2.2 g hg y hy p False.elim) g hg, ← mul_assoc, AddChar.inv_apply, ← AddChar.map_add_eq_mul,
      neg_add_cancel, AddChar.map_zero_eq_one, one_mul]
end PadicSections.G.FunctionFieldLanglands.B2
