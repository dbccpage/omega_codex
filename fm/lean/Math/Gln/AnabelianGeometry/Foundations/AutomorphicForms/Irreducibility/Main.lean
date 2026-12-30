import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Irreducibility.PeriodPairingVanishing
noncomputable section
open Classical Pointwise
namespace PadicSections.G.FunctionFieldLanglands.B2
open DoubleCosetMass Cv.WhittakerUnfolding

theorem irreducibility_holds : HoweVectorEigenformProperty → Howe → G1 → DoubleCosetMass.MassLevelChange → DoubleCosetMass.M0 → G0 → CuspFormsFiniteSupport → Irr := by
  intro ih hw g1 lv m0 g0 fs ka K Om _ _ _ _ gen K1 om1 ψ k fr sq S A φ₀ φ₀' hsq E0 E0'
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
  obtain ⟨m₁, H1⟩ := (hw ka K Om gen K0 om ψ k fr sq pi S A hsq hpi hK).2 φ₀ E0
  obtain ⟨m₂, H2⟩ := (hw ka K Om gen K0 om ψ⁻¹ k fr' sq pi S _ hsq hpi hK).2 φ₀' E0'
  obtain ⟨φ, E1, w1, s1⟩ := H1 (m₁ + m₂ + 1) (by omega)
  obtain ⟨φ', E2, w2, s2⟩ := H2 (m₁ + m₂ + 1) (by omega)
  have := FunctionFieldLFunctionRoots.infPl_holds ka K fr.2.1
  obtain ⟨v⟩ : Nonempty (P ka K) := inferInstance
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
  have zf' : ∀ g, IsAdelicFamily g → φ' (z * g) = φ' g := fun g hg => by
    simpa [zc] using span_translates_apply_mul_eq_mul (a := 1) s2 (fun h _ => (zc h).symm) (fun g hg => by rw [zc, z2 g hg, one_mul]) g hg
  obtain ⟨N, c1, -⟩ := id E1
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
  obtain ⟨M, au, Z⟩ := Z
  exact ih ka K Om gen K0 om ψ k fr sq pi S A _ M e φ φ' hsq hpi hK (by omega) E1 E2 w1 w2
    ⟨hE, au, itg_add_deg_of_central_invariant g0 fs fr m0 c0 au az cz dz fun g hg => congrArg₂ (· * ·) (zf g hg) (zf' g hg)⟩ Z
end PadicSections.G.FunctionFieldLanglands.B2
