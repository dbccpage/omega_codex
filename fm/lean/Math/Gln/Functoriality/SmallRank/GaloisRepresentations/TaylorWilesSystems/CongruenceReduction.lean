import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.Congruence
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.IrreducibleConstituents
set_option linter.unusedSectionVars false
namespace AutomorphyLifting
section
open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR
open _root_.TameTaylorWilesSystems
export _root_.TameTaylorWilesSystems (Adm Fv Gd Iso Pl)
noncomputable section
namespace CongruenceIsotypicEigenvalues
open _root_.TameTaylorWilesSystems.SphericalAtGoodPlaces
variable {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {a : ℕ} {Γ : Type} [Group Γ]
  {U : Subgroup Γ} (D : Fac F L T a Γ U)
variable {l : ℕ} [Fact l.Prime] {Δ : Subgroup Γ} {E : Cf l} {ι : Type} [Fintype ι] [DecidableEq ι]
  {τ : Γ → Matrix ι ι (OE E)}
theorem S_le_Iso' (𝒜 : Aut D Δ E τ) {Q : Finset (Pl L)} {b : Pl L → Fin a → ℕ}
    {χ : ∀ w : Pl L, Fin a → Fv w → Ql l} (hQ : Adm F T Q b χ) {w : Pl L} (hw : Gd F T w)
    (hap : ∀ w' ∈ Q, Apart F w w') :
    D.S Δ (fun g => (τ g).map (↑)) Q b χ ≤ Iso (D.tr w (Ql l) ι) (Kx w a) 1 :=
  S_le_Iso D (by simp [𝒜.rep.1]) (fun w hw g h => by simp only [𝒜.inv w hw g h]) hQ hw hap
theorem eig (𝒜 : Aut D Δ E τ) {Q : Finset (Pl L)} {b : Pl L → Fin a → ℕ}
    {χ : ∀ w : Pl L, Fin a → Fv w → Ql l} (hQ : Adm F T Q b χ) (x : 𝒜.X) {w : Pl L}
    (hw : Gd F T w) (hap : ∀ w' ∈ Q, Apart F w w') {P : Ideal Zb} (hP : Ov w P) {ϖ : (Fv w)ˣ}
    (hϖ : Unif ϖ) {φ : G} (hφ : IsFrob L P φ) {f : Γ → ι → Ql l}
    (hf : f ∈ 𝒜.V x ⊓ D.S Δ (fun g => (τ g).map (↑)) Q b χ) :
    hkR (D.tr w (Ql l) ι) (Kx w a) (Kx w a) 1 (diagonalPowerOnSet ϖ (firstS a 1)) f =
      (gen (𝒜.r x) φ⁻¹).val.trace • f := by
  have hI : f ∈ 𝒜.V x ⊓ Iso (D.tr w (Ql l) ι) (Kx w a) 1 := ⟨hf.1, S_le_Iso' D 𝒜 hQ hw hap hf.2⟩
  by_cases h0 : f = 0
  · subst h0; simp
  · exact (𝒜.sph x w P hw hP ((Submodule.ne_bot_iff _).2 ⟨f, hI, h0⟩)).2 ϖ φ hϖ hφ f hI
end CongruenceIsotypicEigenvalues
end
end LR
end
section
open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR
open _root_.TameTaylorWilesSystems
export _root_.TameTaylorWilesSystems (Adm AlgebraicForms₃ Fv Pl Small)
noncomputable section
namespace CongruenceBaseChange
open _root_.TameTaylorWilesSystems.FormsBaseChangeConditions
open _root_.TameTaylorWilesSystems.SphericalAtGoodPlaces hiding S_le_Iso' eig
open _root_.AutomorphyLifting.LR.CongruenceIsotypicEigenvalues _root_.TameTaylorWilesSystems.CgF _root_.TameTaylorWilesSystems.IntegralTwistedLevel _root_.TameTaylorWilesSystems.ReducedTraces _root_.TameTaylorWilesSystems.IntegralEigenvalues₂
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {a : ℕ}
  {Γ : Type} [Group Γ] {U Δ : Subgroup Γ} (D : Fac F L T a Γ U) {ι : Type} [Fintype ι] [DecidableEq ι]
theorem span_residue_basis_eq_forms (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) {σ : Γ → Matrix ι ι (OE E)} (𝒜 : Aut D Δ E σ) {Q : Finset (Pl L)}
    {b : Pl L → Fin a → ℕ} {χ : ∀ w : Pl L, Fin a → Fv w → Ql l} (hQ : Adm F T Q b χ) :
    ∃ (d : ℕ) (bs : Fin d → Γ → ι → Ol l),
      (LinearIndependent (Ql l) (fun i => pf (Ol l).subtype (bs i)) ∧
        Submodule.span (Ql l) (Set.range fun i => pf (Ol l).subtype (bs i)) =
          D.S Δ (fun g => (σ g).map (↑)) Q b χ) ∧
      (LinearIndependent (kl l) (fun i => pf (residue (Ol l)) (bs i)) ∧
        Submodule.span (kl l) (Set.range fun i => pf (residue (Ol l)) (bs i)) =
          AlgebraicForms₃ Δ (D.lev Q b) fun g => (τO D Q b χ (fun g => (σ g).map (↑)) g).map (residue (Ol l))) := by
  have hRep : RepOn (D.lev Q b) (τO D Q b χ (fun g => (σ g).map (↑))) :=
    repOn_τO D hQ (fun g _ => hint σ g) (by simp [𝒜.rep.1])
      (fun x hx y hy => by simp only [𝒜.rep.2 x hx y hy, map_coe_matrix_mul])
  have hSmall : Small (Ol l) Δ (D.lev Q b) :=
    IntegralTwistedLevel.small_sub (LocalLiftingRing.coefficientRingInclusion₂ E) inf_le_left (lev_fin D hQ) 𝒜.small
  obtain ⟨d, bs, hbs⟩ := hFm Γ (Ol l) ι Δ (D.lev Q b) _ hRep hSmall
  refine ⟨d, bs, ⟨(hbs (Ql l) (Ol l).subtype).1, ?_⟩, hbs (kl l) (residue (Ol l))⟩
  rw [(hbs (Ql l) (Ol l).subtype).2, S_eq]
  exact Fm_congr_of_eq_on_level fun u hu => map_τO D hQ (fun g _ => hint σ g) hu
end CongruenceBaseChange
end
end LR
end
section
open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR
open _root_.TameTaylorWilesSystems
export _root_.TameTaylorWilesSystems (Gd Pl hk)
open _root_.TameTaylorWilesSystems.SphericalAtGoodPlaces hiding S_le_Iso' eig
open _root_.TameTaylorWilesSystems.FormsBaseChangeConditions hiding span_residue_basis_eq_algebraicForms
open _root_.AutomorphyLifting.LR.CongruenceIsotypicEigenvalues _root_.TameTaylorWilesSystems.CgF _root_.TameTaylorWilesSystems.IntegralTwistedLevel _root_.TameTaylorWilesSystems.ReducedTraces _root_.TameTaylorWilesSystems.IntegralEigenvalues₂ _root_.AutomorphyLifting.LR.CongruenceBaseChange
theorem cong (hFm : T.FormsFiniteFreeBaseChange) (hSD : TaylorWilesLevels.SplitDense) : T.Cong := by
  intro l a _ E F L _ T Γ _ U Δ D ι _ _ τ τ' 𝒜 𝒜' Q b χ χ' hCM hE hl hττ' hQ hQ' hχχ' x hOcc
  obtain ⟨d, bs, ⟨-, hsp⟩, hlik, hspk⟩ := span_residue_basis_eq_forms D hFm 𝒜 hQ
  obtain ⟨d', bs', ⟨-, hsp'⟩, -, hspk'⟩ := span_residue_basis_eq_forms D hFm 𝒜' hQ'
  have hkeq := residual_algebraicForms_eq D (Δ := Δ) hQ hQ' hττ' hχχ'
  by_contra hno
  push Not at hno
  obtain ⟨f, hf, hf0⟩ := (Submodule.ne_bot_iff _).1 hOcc
  have hfS : f ∈ Submodule.span (Ql l) (Set.range fun i => pf (Ol l).subtype (bs i)) := hsp ▸ hf.2
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hfS
  obtain ⟨i1, hi1⟩ : ∃ i, c i ≠ 0 := by
    by_contra h; push Not at h; apply hf0; rw [← hc]; simp [h]
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ (fun i => ‖c i‖) ⟨i1, Finset.mem_univ _⟩
  have hc0 : c i0 ≠ 0 := by
    intro h; apply hi1; have := hi0 i1 (Finset.mem_univ _); rw [h, norm_zero] at this
    exact norm_le_zero_iff.1 this
  let e : Fin d → Ol l := fun i => ⟨c i / c i0, mem_padicClosureIntegers_iff_norm_le_one₂.2 (by
    rw [norm_div]; exact div_le_one_of_le₀ (hi0 i (Finset.mem_univ _)) (norm_nonneg _))⟩
  let ft : Γ → ι → Ol l := ∑ i, e i • bs i
  have hft : pf (Ol l).subtype ft = (c i0)⁻¹ • f := by
    rw [← hc, Finset.smul_sum, mapCoeff_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pf_smul, smul_smul]; congr 1; simp [e, div_eq_mul_inv, mul_comm]
  set fb := pf (residue (Ol l)) ft with hfbdef
  have hfb_sum : fb = ∑ i, residue (Ol l) (e i) • pf (residue (Ol l)) (bs i) := by
    rw [hfbdef, mapCoeff_sum]; exact Finset.sum_congr rfl fun i _ => pf_smul _ _ _
  have hfb0 : fb ≠ 0 := by
    intro h0
    have h1 := Fintype.linearIndependent_iff.1 hlik (fun i => residue (Ol l) (e i))
      (by rw [← hfb_sum]; exact h0) i0
    have he : e i0 = 1 := Subtype.ext (by simp [e, div_self hc0])
    rw [he, map_one] at h1; exact one_ne_zero h1
  have hfbk : fb ∈ Submodule.span (kl l) (Set.range fun i => pf (residue (Ol l)) (bs' i)) := by
    rw [hspk', ← hkeq, ← hspk, hfb_sum]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨k, hk⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hfbk
  choose kt hkt using fun i => residue_surjective (k i)
  let ft' : Γ → ι → Ol l := ∑ i, kt i • bs' i
  have hft'k : pf (residue (Ol l)) ft' = fb := by
    rw [← hk, mapCoeff_sum]; exact Finset.sum_congr rfl fun i _ => by rw [pf_smul, hkt]
  have hF' : pf (Ol l).subtype ft' ∈ D.S Δ (fun g => (τ' g).map (↑)) Q b χ' := by
    rw [← hsp', mapCoeff_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [pf_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.1 (𝒜'.span Q b χ' hQ' hF')
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).1 hs
  set s' := s.filter fun y => (μ y : Γ → ι → Ql l) ≠ 0
  have hμ' : ∑ y ∈ s', (μ y : Γ → ι → Ql l) = pf (Ol l).subtype ft' := by
    rw [Finset.sum_filter_ne_zero]; exact hμ
  have hdat : ∀ y : s', ∃ (w : Pl L) (P : Ideal Zb) (φ : G), Gd F T w ∧ Ov w P ∧
      (∀ w' ∈ Q, Apart F w w') ∧ IsFrob L P φ ∧
      (red (𝒜'.r y) φ⁻¹).val.trace ≠ (red (𝒜.r x) φ⁻¹).val.trace := fun y => by
    have hy := Finset.mem_filter.1 y.2
    exact frob_sep hSD hCM (𝒜.cont x) (𝒜'.cont y) Q
      (hno y ((Submodule.ne_bot_iff _).2 ⟨μ y, (μ y).2, hy.2⟩))
  choose W P Φ hW hP hAp hΦ htr using hdat
  choose ϖ hϖ using fun w : Pl L => IntegralEigenvalues₂.exists_unif w
  let lam : s' → Ol l := fun y => (𝒜'.r y (Φ y)⁻¹).val.trace
  let mu : s' → Ol l := fun y => (𝒜.r x (Φ y)⁻¹).val.trace
  let OpQ : s' → Module.End (Ql l) (Γ → ι → Ql l) := fun y =>
    hkR (D.tr (W y) (Ql l) ι) (Kx (W y) a) (Kx (W y) a) 1 (diagonalPowerOnSet (ϖ (W y)) (firstS a 1)) -
      ((lam y : Ol l) : Ql l) • 1
  let OpO : s' → Module.End (Ol l) (Γ → ι → Ol l) := fun y =>
    hkR (D.tr (W y) (Ol l) ι) (Kx (W y) a) (Kx (W y) a) 1 (diagonalPowerOnSet (ϖ (W y)) (firstS a 1)) - lam y • 1
  let OpK : s' → Module.End (kl l) (Γ → ι → kl l) := fun y =>
    hkR (D.tr (W y) (kl l) ι) (Kx (W y) a) (Kx (W y) a) 1 (diagonalPowerOnSet (ϖ (W y)) (firstS a 1)) -
      residue (Ol l) (lam y) • 1
  let lst := s'.attach.toList
  have cQ : ∀ y v, pf (Ol l).subtype (OpO y v) = OpQ y (pf (Ol l).subtype v) := fun y v => by
    simp only [OpO, OpQ, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
    rw [mapCoeff_sub, mapCoeff_heckeOperator_spherical, pf_smul]; rfl
  have cK : ∀ y v, pf (residue (Ol l)) (OpO y v) = OpK y (pf (residue (Ol l)) v) := fun y v => by
    simp only [OpO, OpK, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
    rw [mapCoeff_sub, mapCoeff_heckeOperator_spherical, pf_smul]
  have hE0 : (lst.map OpQ).prod (pf (Ol l).subtype ft') = 0 := by
    rw [← hμ', map_sum]
    refine Finset.sum_eq_zero fun y0 hy0 => ?_
    have hmem : (μ y0 : Γ → ι → Ql l) ∈ 𝒜'.V y0 ⊓ D.S Δ (fun g => (τ' g).map (↑)) Q b χ' := (μ y0).2
    rw [prod_eig lst OpQ (fun y => (gen (𝒜'.r y0) (Φ y)⁻¹).val.trace - ((lam y : Ol l) : Ql l)) _
      fun y _ => ?_]
    · rw [List.prod_eq_zero, zero_smul]
      refine List.mem_map.2 ⟨⟨y0, hy0⟩, Finset.mem_toList.2 (Finset.mem_attach _ _), ?_⟩
      simp only [lam, trace_gen, sub_self]
    · simp only [OpQ, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
      rw [eig D 𝒜' hQ' y0 (hW y) (hAp y) (hP y) (hϖ _) (hΦ y) hmem, sub_smul]
  have hE1 : (lst.map OpO).prod ft' = 0 := by
    apply mapCoeff_injective₂ (Ol l).subtype Subtype.val_injective
    rw [semiconj_list_prod_end _ lst OpO OpQ cQ, hE0, mapCoeff_zero]
  have hEK : (lst.map OpK).prod fb = 0 := by
    rw [← hft'k, ← semiconj_list_prod_end _ lst OpO OpK cK, hE1, mapCoeff_zero]
  have hTO : ∀ y : s', hkR (D.tr (W y) (Ol l) ι) (Kx (W y) a) (Kx (W y) a) 1
      (diagonalPowerOnSet (ϖ (W y)) (firstS a 1)) ft = mu y • ft := fun y => by
    apply mapCoeff_injective₂ (Ol l).subtype Subtype.val_injective
    rw [mapCoeff_heckeOperator_spherical, pf_smul, hft, map_smul, eig D 𝒜 hQ x (hW y) (hAp y) (hP y) (hϖ _) (hΦ y) hf,
      trace_gen, smul_comm]
    rfl
  have hK : (lst.map OpK).prod fb =
      (lst.map fun y => residue (Ol l) (mu y) - residue (Ol l) (lam y)).prod • fb := by
    refine prod_eig lst OpK _ fb fun y _ => ?_
    simp only [OpK, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
    rw [hfbdef, ← mapCoeff_heckeOperator_spherical, hTO y, pf_smul, sub_smul]
  rw [hK] at hEK
  refine smul_ne_zero ?_ hfb0 hEK
  refine List.prod_ne_zero fun h0 => ?_
  obtain ⟨y, -, hy⟩ := List.mem_map.1 h0
  apply htr y
  rw [trace_red, trace_red]
  exact (sub_eq_zero.1 hy).symm
end LR
end
section
namespace LR
open _root_.TameTaylorWilesSystems
theorem congruence_of_formsFreeBaseChange₂ (hFm : T.FormsFiniteFreeBaseChange) : T.Cong := cong hFm TaylorWilesLevels.splitDense
end LR
end
section
open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR
open _root_.TameTaylorWilesSystems
export _root_.TameTaylorWilesSystems (Adm AlgebraicForms₃ Fv Iso Pl)
noncomputable section
namespace CongruenceReductionIso
open _root_.TameTaylorWilesSystems.ReductionIsomorphism
open _root_.TameTaylorWilesSystems.SphericalAtGoodPlaces hiding S_le_Iso' eig
open _root_.TameTaylorWilesSystems.FormsBaseChangeConditions hiding span_residue_basis_eq_algebraicForms
open _root_.TameTaylorWilesSystems.IwahoriCharacters _root_.TameTaylorWilesSystems.IntegralUnitriangular₂ _root_.AutomorphyLifting.LR.CongruenceIsotypicEigenvalues _root_.TameTaylorWilesSystems.CgF _root_.TameTaylorWilesSystems.IntegralTwistedLevel _root_.TameTaylorWilesSystems.ReducedTraces _root_.TameTaylorWilesSystems.IntegralEigenvalues₂ _root_.AutomorphyLifting.LR.CongruenceBaseChange _root_.TameTaylorWilesSystems.HeckeOperatorCongruence
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {a : ℕ}
  {Γ : Type} [Group Γ] {U Δ : Subgroup Γ} (D : Fac F L T a Γ U) {ι : Type} [Fintype ι] [DecidableEq ι]
theorem scale (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) {τ : Γ → Matrix ι ι (OE E)} (𝒜 : Aut D Δ E τ) {Q : Finset (Pl L)}
    {b : Pl L → Fin a → ℕ} {χ : ∀ w : Pl L, Fin a → Fv w → Ql l} (hQ : Adm F T Q b χ)
    {f : Γ → ι → Ql l} (hf : f ∈ D.S Δ (fun g => (τ g).map (↑)) Q b χ) (hf0 : f ≠ 0) :
    ∃ (ft : Γ → ι → Ol l) (c : Ql l), c ≠ 0 ∧ pf (Ol l).subtype ft = c • f ∧
      pf (residue (Ol l)) ft ≠ 0 ∧ pf (residue (Ol l)) ft ∈
        AlgebraicForms₃ Δ (D.lev Q b) (fun g => (τO D Q b χ (fun g => (τ g).map (↑)) g).map (residue (Ol l))) := by
  obtain ⟨d, bs, ⟨-, hsp⟩, hlik, hspk⟩ := span_residue_basis_eq_forms D hFm 𝒜 hQ
  have hfS : f ∈ Submodule.span (Ql l) (Set.range fun i => pf (Ol l).subtype (bs i)) := hsp ▸ hf
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hfS
  obtain ⟨i1, hi1⟩ : ∃ i, c i ≠ 0 := by
    by_contra h; push Not at h; apply hf0; rw [← hc]; simp [h]
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ (fun i => ‖c i‖) ⟨i1, Finset.mem_univ _⟩
  have hc0 : c i0 ≠ 0 := by
    intro h; apply hi1; have := hi0 i1 (Finset.mem_univ _); rw [h, norm_zero] at this
    exact norm_le_zero_iff.1 this
  let e : Fin d → Ol l := fun i => ⟨c i / c i0, mem_padicClosureIntegers_iff_norm_le_one₂.2 (by
    rw [norm_div]; exact div_le_one_of_le₀ (hi0 i (Finset.mem_univ _)) (norm_nonneg _))⟩
  refine ⟨∑ i, e i • bs i, (c i0)⁻¹, inv_ne_zero hc0, ?_, ?_, ?_⟩
  · rw [← hc, Finset.smul_sum, mapCoeff_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pf_smul, smul_smul]; congr 1; simp [e, div_eq_mul_inv, mul_comm]
  · intro h0
    rw [mapCoeff_sum] at h0
    have h1 := Fintype.linearIndependent_iff.1 hlik (fun i => residue (Ol l) (e i))
      (by rw [← h0]; exact Finset.sum_congr rfl fun i _ => (pf_smul _ _ _).symm) i0
    have he : e i0 = 1 := Subtype.ext (by simp [e, div_self hc0])
    rw [he, map_one] at h1; exact one_ne_zero h1
  · rw [← hspk, mapCoeff_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [pf_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
theorem red_iso {τ : Γ → Matrix ι ι (OE E)} (𝒜 : Aut D Δ E τ) {Q : Finset (Pl L)}
    {b : Pl L → Fin a → ℕ} {χ : ∀ w : Pl L, Fin a → Fv w → Ql l} (hQ : Adm F T Q b χ) {w : Pl L}
    (hwQ : w ∈ Q) (hχ1 : ∀ j y, Valued.v y = 1 → ‖χ w j y - 1‖ < 1) :
    AlgebraicForms₃ Δ (D.lev Q b) (fun g => (τO D Q b χ (fun g => (τ g).map (↑)) g).map (residue (Ol l))) ≤
      Iso (D.tr w (kl l) ι) (Par w (b w)) 1 := by
  intro f hf
  rw [IwahoriCharacters.mem_Iso]
  intro h hh
  have hw := (hQ.1 w hwQ).1
  have hu := i_mem_lev_at D hQ hwQ hh
  have hτ : τ (D.i w h) = 1 := by have := 𝒜.inv w hw 1 h; rwa [one_mul, 𝒜.rep.1] at this
  have hone : (τO D Q b χ (fun g => (τ g).map (↑)) (D.i w h)).map (residue (Ol l)) = 1 := by
    ext i j
    have h1 : ((τO D Q b χ (fun g => (τ g).map (↑)) (D.i w h) i j : Ol l) : Ql l) =
        tw D Q b χ (fun g => (τ g).map (↑)) (D.i w h) i j :=
      congrFun (congrFun (map_τO D hQ (fun g _ => hint τ g) hu) i) j
    rw [tw, coef_at D hQ hwQ h, hτ] at h1
    simp only [Matrix.map_apply]
    have hc := norm_blockChar_sub_one_lt_one (hQ.1 w hwQ).2.2.2 hχ1 (Subgroup.inv_mem _ hh)
    by_cases e : i = j
    · subst e
      rw [Matrix.one_apply_eq, ← map_one (residue (Ol l)), res_eq_iff, h1]
      simpa using hc
    · rw [Matrix.one_apply_ne e, ← map_zero (residue (Ol l)), res_eq_iff, h1]
      simp [e]
  ext x i
  have k2 := hf.2 _ hu x
  simp only at k2
  rw [hone, Matrix.one_mulVec] at k2
  simp [Fac.tr, k2]
end CongruenceReductionIso
end
end LR
end
end AutomorphyLifting
