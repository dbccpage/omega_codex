import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorSpecialisation.Part02
import Gln.AnabelianGeometry.Foundations.Curves.DivisorSpecialisation.Part03
import Gln.AnabelianGeometry.Foundations.Curves.DivisorSpecialisation.PrincipalStatement
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

theorem eq_zero_of_nonneg_of_deg_eq_zero {K L : Type} [Field K] [Field L] [Algebra K L] (hdeg1 : ∀ V : HPlace K L, V.deg = 1)
    {E : HDiv K L} (hE : 0 ≤ E) (h0 : E.deg = 0) : E = 0 := by
  have hEv : ∀ R, 0 ≤ E R := fun R => by have := hE R; simpa using this
  have hs : ∑ R ∈ E.support, E R = 0 := by
    have e : E.deg = ∑ R ∈ E.support, E R * (R.deg : ℤ) := rfl
    rw [e] at h0; simpa [hdeg1] using h0
  ext R
  by_cases hR : R ∈ E.support
  · simpa using (Finset.sum_eq_zero_iff_of_nonneg (fun R _ => hEv R)).1 hs R hR
  · simpa using hR

theorem principalOfReductionsPrincipal_of_constantReduction (hCR : ConstantReductionOfDivisors) (hA : DivisorOfReduction) : PrincipalOfReductionsPrincipal := by
  intro k F K L L' _ _ _ _ _ _ _ _ _ _ hy hL' ι D hdeg hinf
  have hy0 := hy
  obtain ⟨hk, hK, hF, hL, hCS, hc, hW, hQ⟩ := hy
  haveI := hk; haveI := hK
  by_contra hD
  obtain ⟨⟨g, hg⟩, huF, hdivF, -, hinfF, hdeg1F, -⟩ := PadicSections.V.CBaseT_base k F hF
  obtain ⟨⟨g', hg'⟩, huL, hdivL, -, -, hdeg1L, -⟩ := PadicSections.V.CBaseT_base K L hL
  haveI := hinfF
  obtain ⟨o⟩ : Nonempty (HPlace k F) := inferInstance
  obtain ⟨o', ho, -⟩ := (hW o).1
  obtain ⟨gr, hgr, -⟩ := riemannRoch_exists_section_basePointFree hL
  set N : ℤ := (gr : ℤ) with hNdef
  have hdegN : (gr : ℤ) ≤ HDiv.deg (N • Finsupp.single o' (1:ℤ) - D) := by
    rw [divisor_deg_sub₄, Finsupp.smul_single, smul_eq_mul, mul_one, divisor_deg_single₃, hdeg1L, hdeg]; simp [N]
  obtain ⟨f, Ef, hf, hEf⟩ := hgr (N • Finsupp.single o' (1:ℤ) - D) hdegN
  set E := Ef + (N • Finsupp.single o' (1:ℤ) - D) with hEdef
  have hE : 0 ≤ E := hEf
  have hNE : N • Finsupp.single o' (1:ℤ) - E = D - Ef := by rw [hEdef]; abel
  obtain ⟨X, hX, hXC⟩ := reductionDimensionBound_of_divisorOfReduction hCR hA k F K L hy0 o o' ho N E hE
  have hl0 : Module.finrank K (LSp (N • Finsupp.single o' (1:ℤ) - E)) = 0 := by
    rw [hNE]
    have hbot : LSp (D - Ef) = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro h hh; by_contra h0
      obtain ⟨Eh, hEh⟩ := hdivL h h0
      have h1 : 0 ≤ Eh + (D - Ef) := (mem_riemannRochSpace_iff_nonneg huL hEh).1 (PadicSections.G.mem_riemannRochSpace_iff_inL₃.1 hh)
      have h2 : (Eh + (D - Ef)).deg = 0 := by
        rw [divisor_deg_add₄, divisor_deg_sub₄, hdeg, PadicSections.K.deg_principal_eq_zero K L hL Eh ⟨h, h0, hEh⟩,
          PadicSections.K.deg_principal_eq_zero K L hL Ef ⟨f, hf.1, hf.2⟩]; simp
      have h3 := eq_zero_of_nonneg_of_deg_eq_zero hdeg1L h1 h2
      apply hD
      have h4 : D = Ef - Eh := by
        calc D = (Eh + (D - Ef)) + Ef - Eh := by abel
          _ = Ef - Eh := by rw [h3]; abel
      rw [h4]; exact (Prin K L).sub_mem ⟨f, hf.1, hf.2⟩ ⟨h, h0, hEh⟩
    rw [hbot, finrank_bot]
  have devissage_on_support_dimension := existsRationalValuationOver k L' K hk hK hL' ι X hX
  rw [Filter.eventually_cofinite] at devissage_on_support_dimension
  obtain ⟨U, hUS, hUg⟩ := (hinf.diff devissage_on_support_dimension).nonempty
  simp only [Set.mem_setOf_eq, not_not] at hUg
  obtain ⟨V, hV, hVU, hVX⟩ := hUg
  have h1 := (hCR k K F L hk hK hF hL hCS hc V hV.1 hV.2.1 hV.2.2).1
  choose r hr using fun R => (h1 R).exists
  have hr' : ∀ R P, IsCompositePlace V R P ↔ r R = P := fun R P => ⟨fun h => (h1 R).unique (hr R) h, fun h => h ▸ hr R⟩
  have hro : r o' = o := (hr' o' o).1 (LtL_Z2c_cm_o hy0 hV ho)
  set E' := E.mapDomain r with hE'def
  have hC := hXC V hV hVX E' ((divisor_reduction_iff_eq_mapDomain V r hr' E E').2 rfl)
  rw [hl0] at hC
  have hrD : D.mapDomain r ∈ Prin k F := hUS V hV hVU _ ((divisor_reduction_iff_eq_mapDomain V r hr' D _).2 rfl)
  obtain ⟨fb, Db, hfb, hRdb⟩ := hA k F K L hy0 V hV f Ef hf
  have hDb : Db = Ef.mapDomain r := (divisor_reduction_iff_eq_mapDomain V r hr' Ef Db).1 hRdb
  have hP : N • Finsupp.single o (1:ℤ) - E' ∈ Prin k F := by
    have e : N • Finsupp.single o (1:ℤ) - E' = D.mapDomain r - Db := by
      rw [hDb, hE'def, hEdef, Finsupp.mapDomain_add, Finsupp.mapDomain_sub, Finsupp.smul_single N o' (1:ℤ),
        Finsupp.mapDomain_single, hro, Finsupp.smul_single N o (1:ℤ)]
      abel
    rw [e]; exact (Prin k F).sub_mem hrD ⟨fb, hfb.1, hfb.2⟩
  obtain ⟨h, h0, hh⟩ := (Prin k F).neg_mem hP
  have hin : h ∈ LSp (N • Finsupp.single o (1:ℤ) - E') :=
    PadicSections.G.mem_riemannRochSpace_iff_inL₃.2 ((mem_riemannRochSpace_iff_nonneg huF hh).2 (le_of_eq (neg_add_cancel _).symm))
  haveI : FiniteDimensional k (LSp (N • Finsupp.single o (1:ℤ) - E')) := (hg.1 _).1
  have hpos : 0 < Module.finrank k (LSp (N • Finsupp.single o (1:ℤ) - E')) :=
    Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨h, hin⟩, fun e => h0 (congrArg Subtype.val e)⟩
  omega
end PadicSections.G.LocalCurveModels
