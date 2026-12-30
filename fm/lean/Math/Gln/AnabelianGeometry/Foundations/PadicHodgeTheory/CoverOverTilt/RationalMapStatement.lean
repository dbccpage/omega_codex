import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CoverOverTilt.LiftOnClasses
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CoverOverTilt.TeichmullerSet
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

def RationalMapKeepsNearOrigin : Prop := ∀ (l : ℕ) (κ B : Type) [Field κ] [NormedField B] [Algebra κ B] (a : κ), l.Prime → l ≠ 2 →
  CharP κ l → IsAlgClosed κ → PadicSections.V.IsAlgebraicOverFiniteField κ → IsCompleteUltrametricRing B → IsAlgClosed B → IsLegendreParameter a → a ^ l ^ 2 = a →
  ∀ δ, IsRationalEndomorphism (algebraMap κ B a) (Set.range (algebraMap κ B)) δ → ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
    ∀ p ∈ NearOriginSubgroup (algebraMap κ B a) ρ, δ p ∈ NearOriginSubgroup (algebraMap κ B a) ρ

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_tiltedEllipticCover (hM0 : M0) (hL0 : L0) (hL2 : L2) (hW2 : W2) (hN1 : N1) (hN4 : N4) (hG1 : G1) (hG2 : G2)
    (hT2 : T2) (hRE : RationalMapKeepsNearOrigin) {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R]
    {P : HeightTwoPeriodRing k ρ f R} {Ω κ : Type} [Field Ω] [Field κ] {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} (E : El P b a ε) :
    ∃ (B : Type) (_ : NormedField B) (_ : Algebra κ B), Nonempty (TiltedEllipticCover E B) := by
  obtain ⟨B, nB, aB, sh, fl, hTt⟩ := hG2 l Ω κ b
  have hρl : (l : ℝ)⁻¹ ≤ ρ := P.ul.2.2.1
  have hρ1 : ρ < 1 := P.ul.2.2.2.1
  have hl : l.Prime := Fact.out
  have hρ0 : 0 < ρ := lt_of_lt_of_le (inv_pos.2 (by exact_mod_cast hl.pos)) hρl
  have htt := hTt ρ hρl
  obtain ⟨hch, hκac, hFb⟩ := residue_field_alg_closure_of hM0 l Ω κ b
  obtain ⟨⟨hUl, hBac, hNsh, hNfl, -⟩, hiv1, hiv2⟩ := htt
  have : IsUltrametricDist B := hUl.1
  have : CharP B l := charP_of_injective_algebraMap (algebraMap κ B).injective l
  obtain ⟨KB, nKB, CB, ψ, hCι, hψ, hψb⟩ := exists_cover_over_tilt hM0 hL0 hL2 hW2 hN1 b E.toSv sh fl (hTt ρ hρl)
  obtain ⟨hl2, hS, -, -, ⟨c0, hc0j, hc0r⟩, hW, -⟩ := E.ok
  have hιa : CB.ι E.la = algebraMap κ B a := by rw [hCι E.la c0 hc0j, hc0r]
  have hOk := hS.1
  have ha1 : ‖algebraMap κ B a‖ = 1 := norm_algebraMap_eq_one_of_pow_sq_eq_self a hOk.2.1 hS.2.1
  have ha2 : ‖algebraMap κ B a - 1‖ = 1 := by
    have := norm_algebraMap_eq_one_of_pow_sq_eq_self (B := B) (a - 1) (sub_ne_zero.2 hOk.2.2) (by rw [sub_pow_char_pow, hS.2.1, one_pow])
    simpa using this
  have h2 : ‖(2 : B)‖ = 1 := norm_two_eq_one_of_charP hl2
  have key : ∀ t : B, CB.ι E.la = t → ‖t‖ = 1 → ‖t - 1‖ = 1 → (∃ γ, ReadsClassesAsPointsNearZero CB t γ) ∧
      ∀ δ < (1 : ℝ), ∀ (p p' : Pt t) x y x' y', HasAffineCoordinates₂ p x y → HasAffineCoordinates₂ p' x' y' → ‖x‖ ≤ 1 → 0 ≤ δ →
        (p - p' ∈ NearOriginSubgroup t δ ↔ ‖x - x'‖ ≤ δ ∧ ‖y - y'‖ ≤ δ) := by
    rintro t rfl h1 h1'
    exact hG1 (IntegerSubring₃ k) B KB E.D CB E.la hW hBac h2 h1 h1'
  obtain ⟨⟨γ, hGa⟩, hD2⟩ := key _ hιa ha1 ha2
  have hno : ∀ δ : ℝ, 0 ≤ δ → δ < 1 → ∀ T : Pt (algebraMap κ B a), HasAffineCoordinates₂ T 0 0 → T ∉ NearOriginSubgroup (algebraMap κ B a) δ :=
    fun δ hδ0 hδ T hT => origin_not_mem_Eb_of_lt_one h2 ha1 ha2 hD2 hδ0 hδ T hT
  have hΓ : E.D.Γ = {(0, 0)} := hW.1
  let β : E.toSv.Z →+ ℕ → Pt (algebraMap κ B a) := (SystemPointsHom CB γ hGa).comp ψ
  have hβinj : Function.Injective β := (systemPointsHom_injective CB γ hGa).comp hψb.1
  have hβr : ∀ y, y ∈ Set.range β ↔ y ∈ CompatibleDivisionSequences l _ ∧ ∀ n, y n ∈ NearOriginSubgroup _ 1 := by
    intro y; rw [← mem_range_systemPointsHom CB γ hGa y]
    constructor
    · rintro ⟨z, rfl⟩; exact ⟨ψ z, rfl⟩
    · rintro ⟨g, rfl⟩; obtain ⟨z, rfl⟩ := hψb.2 g; exact ⟨z, rfl⟩
  obtain ⟨⟨I1, J1, hQu⟩, -⟩ := hT2 l κ B a ε hl hch hκac hFb hBac hS
  let I' : Fin 2 → AddMonoid.End (Pt (algebraMap κ B a)) := ![I1, J1]
  have hIre : ∀ s, IsRationalEndomorphism (algebraMap κ B a) (Set.range (algebraMap κ B)) (I' s) := by
    intro s; fin_cases s
    · exact hQu.1
    · exact hQu.2.1
  have hIE : ∀ s (ρ' : ℝ), 0 < ρ' → ρ' ≤ 1 → ∀ p ∈ NearOriginSubgroup (algebraMap κ B a) ρ', I' s p ∈ NearOriginSubgroup (algebraMap κ B a) ρ' :=
    fun s ρ' h0 h1 => hRE l κ B a hl hl2 hch hκac hFb hUl hBac hOk hS.2.1 (I' s) (hIre s) ρ' h0 h1
  have hmem : ∀ s z, ∃ z', β z' = fun n => I' s (β z n) := by
    intro s z
    have : (fun n => I' s (β z n)) ∈ Set.range β := by
      rw [hβr]
      obtain ⟨hsy, hEb⟩ := (hβr (β z)).1 ⟨z, rfl⟩
      refine ⟨(mem_compatibleSystems_iff _).2 fun n => ?_, fun n => hIE s 1 one_pos le_rfl _ (hEb n)⟩
      rw [← map_nsmul, (mem_compatibleSystems_iff _).1 hsy n]
    exact this
  choose Iz hIz using hmem
  have hIz' : ∀ s z n, β (Iz s z) n = I' s (β z n) := fun s z n => congrFun (hIz s z) n
  let Ia : Fin 2 → E.toSv.Z →+ E.toSv.Z := fun s => {
    toFun := Iz s
    map_zero' := hβinj (by funext n; simp only [hIz', map_zero, Pi.zero_apply])
    map_add' := fun x y => hβinj (by funext n; simp only [hIz', map_add, Pi.add_apply]) }
  have hlC : ‖(l : ℂ_[l])‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[l] ℂ_[l]), norm_algebraMap']; exact Padic.norm_p_lt_one
  have hlK : ‖(l : E.K)‖ < 1 := by
    rw [← map_natCast E.C.c, singleDisc_norm_const E.C.toLr]; exact hlC
  have hMd : E.C.toCe.IsFilteredModule l := E.V.md.2.1
  have hlin := ((hN4 l E.K E.C.toCe hlK).2 E.K E.C.toCe hlK).2
  have hGρ1 : CB.toCe.G ρ ≤ CB.toCe.G 1 := AddSubgroup.closure_mono
    (fun u ⟨u', ⟨h1, h2⟩, e⟩ => ⟨u', ⟨h1, h2.trans hρ1.le⟩, e⟩)
  have hct : ∀ s, E.C.toCe.IsRadiusContinuous E.C.toCe (Ia s) := by
    intro s
    refine ⟨ρ, hρ0, ρ, hρ1, fun x n hx => ?_⟩
    obtain ⟨w, hw1, hwρ, hxw⟩ := exists_eq_class_pt_of_mem_filtration hN1 E.C hΓ hρ0.le hx
    have hB1 := lift_sub_class_pt_mem_filtration E.C CB fl hNfl ψ hψ x n hw1 hxw
    have hflw : ‖fl w‖ ≤ ρ := ((hNfl.2 w 0 hw1.le (by simp)).1).trans (max_le hwρ le_rfl)
    have hclB : CB.toCe.cl (CB.pt 0 (fl w)) ∈ CB.toCe.G ρ :=
      AddSubgroup.subset_closure ⟨_, ⟨lt_of_le_of_lt (norm_pt_sub_one_le₂ CB.toLr 0 (fl w)) (lt_of_le_of_lt hflw hρ1),
        (norm_pt_sub_one_le₂ CB.toLr 0 (fl w)).trans hflw⟩, rfl⟩
    have hatB : CB.toCe.at (ψ x) n ∈ CB.toCe.G ρ := by
      have := add_mem hB1 hclB; rwa [sub_add_cancel] at this
    have himgρ := hGa.2.2.1 ρ hρ0.le
    have hEb : β x n ∈ NearOriginSubgroup (algebraMap κ B a) ρ := by
      show _ ∈ (NearOriginSubgroup (algebraMap κ B a) ρ : Set (Pt (algebraMap κ B a))); rw [← himgρ]; exact ⟨_, hatB, rfl⟩
    have hIEb := hIE s ρ hρ0 hρ1.le _ hEb
    rw [← hIz'] at hIEb
    have hI2 : β (Iz s x) n ∈ (NearOriginSubgroup (algebraMap κ B a) ρ : Set (Pt (algebraMap κ B a))) := hIEb
    rw [← himgρ] at hI2
    obtain ⟨g, hg, hge⟩ := hI2
    have hatI : CB.toCe.at (ψ (Iz s x)) n = g := hGa.1 ((ψ (Iz s x)).1 n).2 (hGρ1 hg) hge.symm
    obtain ⟨v, hv1, hve⟩ := exists_eq_class_pt_of_mem_filtration_one hN1 E.C hΓ ((Iz s x).1 n).2
    have hB2 := lift_sub_class_pt_mem_filtration E.C CB fl hNfl ψ hψ (Iz s x) n hv1 hve
    rw [hatI] at hB2
    obtain ⟨w', hw'1, hw'ρ, hgw'⟩ := exists_eq_class_pt_of_mem_filtration hN1 CB hΓ hρ0.le hg
    have hflv1 : ‖fl v‖ < 1 := lt_of_le_of_lt ((hNfl.2 v 0 hv1.le (by simp)).1) (max_lt hv1 hρ1)
    rw [hgw'] at hB2
    have hd := (class_pt_sub_mem_filtration_iff hN1 CB hΓ hw'1 hflv1 hρ0.le).1 hB2
    have hflv : ‖fl v‖ ≤ ρ := by
      have e : fl v = w' - (w' - fl v) := by ring
      rw [e]; exact (norm_sub_le_max_of_ultrametric₂ _ _).trans (max_le hw'ρ hd)
    have hvρ : ‖v‖ ≤ ρ := by rw [← hiv2 v, (hiv1 _).1]; exact hflv
    have hve' : E.C.toCe.at (Iz s x) n = E.C.toCe.cl (E.C.pt 0 v) := hve
    show E.C.toCe.at (Iz s x) n ∈ E.C.toCe.G ρ
    rw [hve']
    exact AddSubgroup.subset_closure ⟨_, ⟨lt_of_le_of_lt (norm_pt_sub_one_le₂ E.C.toLr 0 v) hv1,
      (norm_pt_sub_one_le₂ E.C.toLr 0 v).trans hvρ⟩, rfl⟩
  let I : Fin 2 → Module.End ℚ_[l] E.toSv.Z := fun s =>
    { toFun := Ia s, map_add' := (Ia s).map_add
      map_smul' := fun c x => by rw [RingHom.id_apply]; exact hlin (Ia s) hMd hMd (hct s) c x }
  refine ⟨B, nB, aB, ⟨⟨sh, fl, β, I', I, ⟨hTt ρ hρl, hQu, fun s z n => hIz' s z n⟩, ⟨hβinj, fun y => hβr y, ?_⟩⟩⟩⟩
  intro z n w hw hzw
  have hB1 := lift_sub_class_pt_mem_filtration E.C CB fl hNfl ψ hψ z n hw hzw
  obtain ⟨w', hw'1, hw'e⟩ := exists_eq_class_pt_of_mem_filtration_one hN1 CB hΓ ((ψ z).1 n).2
  have hflw1 : ‖fl w‖ < 1 := lt_of_le_of_lt ((hNfl.2 w 0 hw.le (by simp)).1) (max_lt hw hρ1)
  have hcat : CB.toCe.at (ψ z) n = CB.toCe.cl (CB.pt 0 w') := hw'e
  rw [hcat] at hB1
  have hd := (class_pt_sub_mem_filtration_iff hN1 CB hΓ hw'1 hflw1 hρ0.le).1 hB1
  show ‖tc (γ (CB.toCe.at (ψ z) n)) - fl w‖ ≤ ρ
  rw [hcat, local_parameter_class_pt CB γ hGa hno hw'1]; exact hd

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
theorem cover_over_tilt_of_rationalMapKeepsNearOrigin (hG0 : G0) (hG1 : G1) (hC1 : C1) (hM0 : M0) (hL0 : L0) (hL2 : L2) (hW2 : W2) (hN1 : N1) (hN4 : N4)
    (hG2 : G2) (hT2 : T2) (hRE : RationalMapKeepsNearOrigin) : G3 := by
  intro l _ Ω κ _ _ b a ε hl hS
  exact ⟨TeichmullerAdjoinField l, fun k ρ f R _ P => ⟨fun hk => nonempty_supersingularLift_of_teichmullerAdjoinField_le hG0 hG1 hC1 b a ε hl hS k ρ f R P hk,
    fun E => exists_tiltedEllipticCover hM0 hL0 hL2 hW2 hN1 hN4 hG1 hG2 hT2 hRE E⟩⟩

end PadicSections.G.LocalCurveModels
