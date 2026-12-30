import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.HeckeCharacterFamily
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.SupportTransport
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open PolarisedDeformation (Fd Spl Far FieldTower₃ IsUnitaryConjSelfDual clP)
namespace gg
section ch
variable {K : Fld} [NumberField K]
def ch1 (w₀ : AutomorphicTensorProduct.Pl K) (c : Chr (ptV K w₀)) (w : AutomorphicTensorProduct.Pl K) : Chr (ptV K w) :=
  if h : w = w₀ then h ▸ c else 1
theorem ch1_self (w₀ : AutomorphicTensorProduct.Pl K) (c : Chr (ptV K w₀)) : ch1 w₀ c w₀ = c := dif_pos rfl
theorem ch1_ne {w₀ w : AutomorphicTensorProduct.Pl K} (c : Chr (ptV K w₀)) (h : w ≠ w₀) : ch1 w₀ c w = 1 := dif_neg h
theorem continuous_and_isOfFinOrder_ch1 {w₀ : AutomorphicTensorProduct.Pl K} {c : Chr (ptV K w₀)} (hc : Continuous c) (hf : IsOfFinOrder c) (w : AutomorphicTensorProduct.Pl K) :
    Continuous (ch1 w₀ c w) ∧ IsOfFinOrder (ch1 w₀ c w) := by
  by_cases h : w = w₀
  · subst h; rw [ch1_self]; exact ⟨hc, hf⟩
  · rw [ch1_ne c h]; exact ⟨continuous_const, IsOfFinOrder.one⟩
end ch
section pl
variable {k k₁ K' : Fld} [NumberField k] [NumberField k₁] [NumberField K'] [IsCMField k] [IsCMField k₁] [IsCMField K']
abbrev vp (K : Fld) [NumberField K] (P : Ideal Zb) (hP : P.IsMaximal) : AutomorphicTensorProduct.Pl K := (PolarisedDeformation.pt K P hP).v
def TT (h : k ≤ K') (v : AutomorphicTensorProduct.Pl k) (w₁ : AutomorphicTensorProduct.Pl K') : Finset (AutomorphicTensorProduct.Pl K') := BaseChangeAndInduction.ov h v ∪ {w₁}
theorem mem_TT {h : k ≤ K'} {v : AutomorphicTensorProduct.Pl k} {w₁ w : AutomorphicTensorProduct.Pl K'} : w ∈ TT h v w₁ ↔ und h w = v ∨ w = w₁ := by
  simp [TT, AutomorphicTensorProduct.mem_placesOver₅, or_comm]
theorem far_ne {P P₁ : Ideal Zb} (hP : P.IsMaximal) (h₁ : P₁.IsMaximal) (far : Far P P₁) (h : k ≤ K') :
    und h (vp K' P₁ h₁) ≠ (vp k P hP) ∧ und h (vp K' P₁ h₁) ≠ cv (vp k P hP) := by
  obtain ⟨p, pp, hp⟩ := pg.ex_prime (vp k P hP)
  have a : (p : Zb) ∈ P := (LB.mem_pt (k := k) (hP := hP)).1 hp
  have b : (p : Zb) ∉ P₁ := far p pp a
  have c : ∀ u : AutomorphicTensorProduct.Pl k, und h (vp K' P₁ h₁) = u → (p : 𝓞 k) ∈ u.asIdeal → False := fun u e m => by
    rw [PolarisedDeformation.ke.under_place_point_of_le] at e
    subst e
    exact b ((LB.mem_pt (k := k) (hP := h₁)).1 m)
  refine ⟨fun e => c _ e hp, fun e => c _ e ?_⟩
  rw [conjPlace_asIdeal_eq_comap]
  rw [Ideal.mem_comap, map_natCast]
  exact hp
theorem conj_place_not_mem_placeSet {P P₁ : Ideal Zb} (hP : P.IsMaximal) (h₁ : P₁.IsMaximal) (far : Far P P₁) (h : k ≤ K') (l : k₁ ≤ K')
    (sk : Spl k P) (s₁ : Spl k₁ P₁) : ∀ w ∈ TT h (vp k P hP) (vp K' P₁ h₁),
      cv w ∉ TT h (vp k P hP) (vp K' P₁ h₁) := by
  have sv := (PolarisedDeformation.ke.spl_iff k P hP).1 sk
  have sw : AutomorphicTensorProduct.Split (vp K' P₁ h₁) := split_of_split_placeBelow l _ (by
    rw [PolarisedDeformation.ke.under_place_point_of_le]; exact (PolarisedDeformation.ke.spl_iff k₁ P₁ h₁).1 s₁)
  obtain ⟨f1, f2⟩ := far_ne (K' := K') hP h₁ far h
  intro w hw hc
  rw [mem_TT] at hw hc
  rcases hw with hw | rfl
  · rcases hc with hc | hc
    · rw [placeBelow_conjPlace, hw] at hc; exact sv hc
    · apply f2; rw [← hc, placeBelow_conjPlace, hw]
  · rcases hc with hc | hc
    · rw [placeBelow_conjPlace] at hc
      apply f2; rw [← hc, conjPlace_conjPlace₂]
    · exact sw hc
theorem spl_or {P P₁ : Ideal Zb} (hP : P.IsMaximal) (h₁ : P₁.IsMaximal) (h : k ≤ K') (l : k₁ ≤ K') (hk : k ≤ k₁)
    (sk : Spl k P) (s₁ : Spl k₁ P₁) {ρ : Hecke K'}
    (hρ : ∀ w ∉ TT h (vp k P hP) (vp K' P₁ h₁), cv w ∉ TT h (vp k P hP) (vp K' P₁ h₁) →
      ρ.Unr w ∨ IsDegreeOneUnramified w) (Q : Ideal Zb) (hQ : Q.IsMaximal) : Spl k₁ Q ∨ PolarisedDeformation.Sph ρ.cusp Q := by
  have sv := (PolarisedDeformation.ke.spl_iff k P hP).1 sk
  have hs : ∀ w ∈ TT h (vp k P hP) (vp K' P₁ h₁), AutomorphicTensorProduct.Split (und l w) := fun w hw => by
    rcases mem_TT.1 hw with e | rfl
    · refine split_of_split_placeBelow hk _ ?_
      rw [(AutomorphicTensorProduct.placeUnder_trans hk l w).symm.trans e]
      exact sv
    · rw [PolarisedDeformation.ke.under_place_point_of_le]; exact (PolarisedDeformation.ke.spl_iff k₁ P₁ h₁).1 s₁
  by_cases a : (vp K' Q hQ) ∈ TT h (vp k P hP) (vp K' P₁ h₁)
  · left
    have := hs _ a
    rwa [PolarisedDeformation.ke.under_place_point_of_le, ← PolarisedDeformation.ke.spl_iff] at this
  by_cases b : cv (vp K' Q hQ) ∈ TT h (vp k P hP) (vp K' P₁ h₁)
  · left
    have := hs _ b
    rw [placeBelow_conjPlace, PolarisedDeformation.ke.under_place_point_of_le] at this
    exact (PolarisedDeformation.ke.spl_iff k₁ Q hQ).2 fun e => this (congrArg cv e)
  rcases hρ _ a b with u | d
  · exact Or.inr ⟨hQ, LocalCoefficients.Lift.sph_of u⟩
  · refine Or.inl fun g hg => Gal_anti l (d Q ⟨hQ, _, rfl, (PolarisedDeformation.pt K' Q hQ).ov⟩ hg.1)
end pl
section reg
variable {L₁ L K' k₁ : Fld} [NumberField L₁] [NumberField L] [NumberField K']
theorem reg_ex (A : GaloisWeilCharacterProperties) (R : ExistsRegularChar) {P₁ : Ideal Zb} (h₁ : P₁.IsMaximal) (t : L₁ ≤ L) (nor : PolarisedDeformation.da.Nor L₁ L)
    (le : k₁ ≤ K') (le' : K' ≤ L) (dec : AutomorphyLiftingStatement.loc k₁ P₁ ≤ Gal L₁) (inf : Gal K' ⊓ Gal L₁ ≤ Gal L) :
    ∃ χ : Chr (PolarisedDeformation.pt K' P₁ h₁), Continuous χ ∧ IsOfFinOrder χ ∧ ∀ g ∈ AutomorphyLiftingStatement.loc L₁ P₁, g ∉ Gal L →
      ∃ a ∈ Ine P₁ ⊓ Gal L, chQ _ χ (g⁻¹ * a * g) ≠ chQ _ χ a := by
  obtain ⟨χ, c, f, r⟩ := R (PolarisedDeformation.pt L₁ P₁ h₁) (PolarisedDeformation.pt L P₁ h₁) ⟨t, rfl⟩ fun g hg a ha =>
    Subgroup.mem_inf.2 ⟨(Dec P₁).mul_mem ((Dec P₁).mul_mem hg.1 ha.1) ((Dec P₁).inv_mem hg.1), nor g hg.2 a ha.2⟩
  have eD : (PolarisedDeformation.pt L P₁ h₁).D = (PolarisedDeformation.pt K' P₁ h₁).D :=
    le_antisymm (fun g hg => ⟨hg.1, Gal_anti le' hg.2⟩)
      fun g hg => ⟨hg.1, inf ⟨hg.2, dec ⟨hg.1, Gal_anti le hg.2⟩⟩⟩
  obtain ⟨eW, eI⟩ := ga.congr (y := PolarisedDeformation.pt L P₁ h₁) (y' := PolarisedDeformation.pt K' P₁ h₁) rfl eD
  have ic : IC (PolarisedDeformation.pt L P₁ h₁) 1 (chQ _ χ) :=
    ((A (PolarisedDeformation.pt L P₁ h₁) 1 1 (chQ _ χ) 0).2.1 (((A (PolarisedDeformation.pt L P₁ h₁) 1 1 0 0).2.2.2.2.1 χ χ c).1)).2.1
  obtain ⟨μ, cμ, e⟩ := (A (PolarisedDeformation.pt K' P₁ h₁) 1 1 (chQ _ χ) 0).2.2.2.2.2.2.1 ((eI 1 _).1 ic)
  refine ⟨μ, cμ, ?_, fun g hg gn => ?_⟩
  · obtain ⟨N, hN, p⟩ := pow_of_fin f
    exact fin_of_pow hN fun g hg => by rw [← e]; exact p g (eW ▸ hg)
  · obtain ⟨a, ha, n⟩ := r g hg fun m => gn m.2
    exact ⟨a, ha, by rwa [← e]⟩
theorem exists_inertia_hq_conj_ne {P₁ : Ideal Zb} (h₁ : P₁.IsMaximal) (ρ : Hecke K') (χ : Chr (PolarisedDeformation.pt K' P₁ h₁))
    (hu : ∀ u : (PolarisedDeformation.pt K' P₁ h₁).Kˣ, ‖(u : (PolarisedDeformation.pt K' P₁ h₁).K)‖ = 1 → ρ.loc (vp K' P₁ h₁) u = χ u)
    (le' : K' ≤ L) (nor : PolarisedDeformation.da.Nor L₁ L)
    (r : ∀ g ∈ AutomorphyLiftingStatement.loc L₁ P₁, g ∉ Gal L → ∃ a ∈ Ine P₁ ⊓ Gal L, chQ _ χ (g⁻¹ * a * g) ≠ chQ _ χ a) :
    ∀ g ∈ AutomorphyLiftingStatement.loc L₁ P₁, g ∉ Gal L → ∃ a ∈ Ine P₁ ⊓ Gal L, hq ρ P₁ (g⁻¹ * a * g) ≠ hq ρ P₁ a := fun g hg gn => by
  obtain ⟨a, ha, n⟩ := r g hg gn
  have i1 : a ∈ LocalInertiaGroup K' P₁ := ⟨ha.1, Gal_anti le' ha.2⟩
  have m : g⁻¹ * a * g ∈ Gal L := by
    simpa using nor g⁻¹ (inv_mem hg.2) a ha.2
  have i2 : g⁻¹ * a * g ∈ LocalInertiaGroup K' P₁ := ⟨by simpa using PolarisedDeformation.hf.conj_mem_inertia_of_mem_decomposition₆ (inv_mem hg.1) ha.1, Gal_anti le' m⟩
  refine ⟨a, ha, ?_⟩
  rw [hq_eq_chQ ρ h₁, chQ_eq_on_inertia_of_eq_on_units (x := PolarisedDeformation.pt K' P₁ h₁) hu i1, chQ_eq_on_inertia_of_eq_on_units (x := PolarisedDeformation.pt K' P₁ h₁) hu i2]
  exact n
end reg
end gg
end LocalLanglandsCorrespondence
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open PolarisedDeformation (Fd Spl Far FieldTower₃ IsUnitaryConjSelfDual clP)
open gg
theorem genG_of_nonNormalInduction (I : AutomorphicTensorProduct.In) (A : GaloisWeilCharacterProperties) (h1 : InducedLocalCharSum) (h3 : InducedEulerFactors) (F : GlobalFieldsForExtension) (C : Chars) (R : ExistsRegularChar) (N : HarrisTaylorNonNormalInduction) : GlobalFamilyGenerates := by
  intro k _ P hP fk sk y θ₀ n le ic npos hn
  obtain ⟨k₁, L₁, L, K', P₁, pk, far, hD⟩ := F k P hP y fk sk le
  obtain ⟨fk₁, hk₁⟩ := PolarisedDeformation.ke.fieldTower_isUnramifiedCMField_and_le pk.t1 pk.fd
  obtain ⟨fL₁, hL₁⟩ := PolarisedDeformation.ke.fieldTower_isUnramifiedCMField_and_le pk.t2 fk₁
  obtain ⟨fL, hL⟩ := PolarisedDeformation.ke.fieldTower_isUnramifiedCMField_and_le pk.t3 fL₁
  have : NumberField K' := PolarisedDeformation.da.nf pk.fd'
  have : NumberField k₁ := PolarisedDeformation.da.nf fk₁
  have : NumberField L₁ := PolarisedDeformation.da.nf fL₁
  have : NumberField L := PolarisedDeformation.da.nf fL
  obtain ⟨cK, -⟩ := PolarisedDeformation.fd_cm K' pk.fd'
  obtain ⟨ck, -⟩ := PolarisedDeformation.fd_cm k fk
  obtain ⟨ck₁, -⟩ := PolarisedDeformation.fd_cm k₁ fk₁
  have h : k ≤ K' := hk₁.trans pk.le
  obtain ⟨eW, eI⟩ := ga.congr (y := y) (y' := PolarisedDeformation.pt K' P hP) le.2.symm hD.symm
  obtain ⟨χ₀, c₀, rfl⟩ := (A (PolarisedDeformation.pt K' P hP) 1 1 θ₀ 0).2.2.2.2.2.2.1 ((eI 1 θ₀).1 ic)
  have f₀ : IsOfFinOrder χ₀ := fin_of_pow npos fun g hg => hn g (eW ▸ hg)
  obtain ⟨χ₁, c₁, f₁, r₁⟩ := reg_ex A R pk.max hL pk.nor pk.le pk.le' pk.dec pk.inf
  have tok := conj_place_not_mem_placeSet hP pk.max far h pk.le sk pk.spl
  obtain ⟨m, mi, ma⟩ := exists_m (K := K')
  have cθ : ∀ w ∈ TT h (vp k P hP) (vp K' P₁ pk.max), cv w ∉ TT h (vp k P hP) (vp K' P₁ pk.max) ∧
      Continuous (ch1 (vp K' P₁ pk.max) χ₁ w) ∧ IsOfFinOrder (ch1 (vp K' P₁ pk.max) χ₁ w) :=
    fun w hw => ⟨tok w hw, continuous_and_isOfFinOrder_ch1 c₁ f₁ w⟩
  have cξ : ∀ w ∈ TT h (vp k P hP) (vp K' P₁ pk.max), cv w ∉ TT h (vp k P hP) (vp K' P₁ pk.max) ∧
      Continuous (ch1 (vp K' P hP) χ₀ w) ∧ IsOfFinOrder (ch1 (vp K' P hP) χ₀ w) :=
    fun w hw => ⟨tok w hw, continuous_and_isOfFinOrder_ch1 c₀ f₀ w⟩
  obtain ⟨θ, uθ, sθ, iθ, lθ, oθ⟩ := (C K' _ _ cθ).1 m ma
  obtain ⟨ξ, fξ, uξ, sξ, lξ, oξ⟩ := (C K' _ _ cξ).2
  have ux : UH ξ := AutomorphicTensorProduct.Ar.unitary_hecke_of_finite_order fξ
  have e₀ : und h (vp K' P hP) = vp k P hP := PolarisedDeformation.ke.under_place_point_of_le k K' P hP h
  have ne : vp K' P hP ≠ vp K' P₁ pk.max := fun e => (far_ne (K' := K') hP pk.max far h).1 (e ▸ e₀)
  have m₀ : vp K' P hP ∈ TT h (vp k P hP) (vp K' P₁ pk.max) := mem_TT.2 (Or.inl e₀)
  have m₁ : vp K' P₁ pk.max ∈ TT h (vp k P hP) (vp K' P₁ pk.max) := mem_TT.2 (Or.inr rfl)
  obtain ⟨z, hz⟩ := unr_nu (x := PolarisedDeformation.pt K' P hP) (μ := θ.loc (vp K' P hP)) fun u hu =>
    (lθ _ m₀ u hu).trans (by rw [ch1_ne _ ne]; rfl)
  have uθξ := unitaryHecke_mul uθ ux
  have lθ₁ : ∀ u : (PolarisedDeformation.pt K' P₁ pk.max).Kˣ, ‖(u : (PolarisedDeformation.pt K' P₁ pk.max).K)‖ = 1 →
      θ.loc (vp K' P₁ pk.max) u = χ₁ u := fun u hu => (lθ _ m₁ u hu).trans (by rw [ch1_self]; rfl)
  have lξ₁ : ξ.loc (vp K' P₁ pk.max) = 1 := (lξ _ m₁).trans (ch1_ne _ ne.symm)
  have lμ₁ : ∀ u : (PolarisedDeformation.pt K' P₁ pk.max).Kˣ, ‖(u : (PolarisedDeformation.pt K' P₁ pk.max).K)‖ = 1 →
      (θ.mul ξ).loc (vp K' P₁ pk.max) u = χ₁ u := fun u hu => by
    have e2 : ξ.loc (vp K' P₁ pk.max) u = 1 := by rw [lξ₁]; rfl
    rw [LocalCoefficients.Lift.mul_loc, e2, lθ₁ u hu, mul_one]
  have o₂ : ∀ w ∉ TT h (vp k P hP) (vp K' P₁ pk.max), cv w ∉ TT h (vp k P hP) (vp K' P₁ pk.max) →
      (θ.mul ξ).Unr w ∨ IsDegreeOneUnramified w := fun w a b => by
    rcases oθ w a b with u | d
    · rcases oξ w a b with u' | d
      · exact Or.inl (unr_mul u u')
      · exact Or.inr d
    · exact Or.inr d
  obtain ⟨B₁, u₁, W₁⟩ := N k k₁ L₁ L K' P₁ h θ m pk uθ sθ mi iθ
    (spl_or hP pk.max h pk.le hk₁ sk pk.spl oθ) (exists_inertia_hq_conj_ne pk.max θ χ₁ lθ₁ pk.le' pk.nor r₁)
  obtain ⟨B₂, u₂, W₂⟩ := N k k₁ L₁ L K' P₁ h (θ.mul ξ) m pk uθξ (conjSelfDual_mul sθ sξ uθ ux) mi
    (fun φ => inf_mul fξ φ (iθ φ)) (spl_or hP pk.max h pk.le hk₁ sk pk.spl o₂)
    (exists_inertia_hq_conj_ne pk.max _ χ₁ lμ₁ pk.le' pk.nor r₁)
  obtain ⟨p, q, hp, hq', e⟩ := core I A h1 h3 hP h θ ξ uθ uθξ u₁ W₁ u₂ W₂ hz fun w a b => by
    have := lξ w (mem_TT.2 (Or.inl a))
    exact this.trans (ch1_ne _ b)
  have hqξ : hq ξ P = chQ (PolarisedDeformation.pt K' P hP) χ₀ := by
    rw [hq_eq_chQ ξ hP]
    exact congrArg _ ((lξ _ m₀).trans (ch1_self _ _))
  refine ⟨p, q, hp, hq', ?_⟩
  rw [hqξ] at e
  rw [eW]
  exact e
theorem spanG_of_genG (G : GlobalFamilyGenerates) (P : GlobalFamilyGammaProperty) (S : BrauerInductionSpan₂) : GlobalFamilySpans :=
  fun k _ Q hQ a b => S _ _ _ (P k Q hQ) (G k Q hQ a b)
end LocalLanglandsCorrespondence
end
end
