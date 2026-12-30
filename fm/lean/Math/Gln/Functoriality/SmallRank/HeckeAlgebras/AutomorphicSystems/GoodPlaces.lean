import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.SphericalHeckeOperators
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.SphericalHeckeOperators
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.PlaceRepresentatives
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.TaylorWilesPlaces
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.SphericalAtGoodPlaces
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.IdempotentFactorisation
import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.GammaVerticalStrips
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems.SphericalHeckeEigenvalues₂
noncomputable section
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {K : Fld} [NumberField K] {T : Finset (Ideal Zb)}

theorem good_off (hFd : PolarisedDeformation.Fd K) (hT : ∀ P ∈ T, P.IsMaximal) (𝒢 : DefiniteUnitaryGroupDatum l a K T) (Q : Finset (Pl K)) :
    ∃ B : Finset ℕ, ∀ (P : Ideal Zb) (hP : P.IsMaximal), Off B P → PolarisedDeformation.Spl K P →
      Good 𝒢 Q (PolarisedDeformation.pt K P hP).v ∧ Ov (PolarisedDeformation.pt K P hP).v P := by
  obtain ⟨c⟩ := TameTaylorWilesSystems.UnitaryDatumConstruction₂.placesAndPrimesCM_holds K hFd
  have hd := TameTaylorWilesSystems.UnitaryDatumConstruction₂.dict K hFd
  have hOv : ∀ (w : Pl K) P, Ov w P ↔ ∃ hP : P.IsMaximal, (PolarisedDeformation.pt K P hP).v = w := hd.2.1
  have hex : ∀ w : Pl K, ∃ P, Ov w P := hd.2.2.1
  have hSpl : ∀ (w : Pl K) P, Ov w P → (PolarisedDeformation.Spl K P ↔ AutomorphyLiftingStatement.conjPlace K w ≠ w) := hd.2.2.2.2.1
  have hmem : ∀ (p : ℕ) (w : Pl K) P, Ov w P → ((p : Zb) ∈ P ↔ (p : 𝓞 K) ∈ w.asIdeal) := hd.2.2.2.2.2.1
  let Pw : Pl K → Ideal Zb := fun w => Classical.choose (hex w)
  have hPw : ∀ w, Ov w (Pw w) := fun w => Classical.choose_spec (hex w)
  refine ⟨insert l ((Q.image fun w => PolarisedDeformation.df3.pr (Pw w)) ∪ T.image PolarisedDeformation.df3.pr), fun P hP hoff hspl => ?_⟩
  have hBp : ∀ p ∈ insert l ((Q.image fun w => PolarisedDeformation.df3.pr (Pw w)) ∪ T.image PolarisedDeformation.df3.pr), p.Prime := by
    intro p hp
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact Fact.out
    rcases Finset.mem_union.1 hp with hp | hp
    · obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hp; exact PolarisedDeformation.df3.prime_pr _
    · obtain ⟨P', -, rfl⟩ := Finset.mem_image.1 hp; exact PolarisedDeformation.df3.prime_pr _
  set w := (PolarisedDeformation.pt K P hP).v
  have hw : Ov w P := (hOv w P).2 ⟨hP, rfl⟩
  have same : ∀ P'', Ov w P'' → ∀ p : ℕ, (p : Zb) ∈ P'' ↔ (p : Zb) ∈ P := fun P'' h p =>
    (hmem p w P'' h).trans (hmem p w P hw).symm
  have offw : ∀ P'', Ov w P'' → ∀ p ∈ insert l ((Q.image fun w => PolarisedDeformation.df3.pr (Pw w)) ∪ T.image PolarisedDeformation.df3.pr),
      (p : Zb) ∉ P'' := fun P'' h p hp hm => hoff p hp (hBp p hp) ((same P'' h p).1 hm)
  refine ⟨⟨fun P'' h => ⟨fun P' hP' => (PolarisedDeformation.df3.not_same (hT P' hP')
      (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hP'))) (offw P'' h)).1,
      (hSpl w P'' h).2 ((hSpl w P hw).1 hspl)⟩, fun hq => ?_, fun w' hw' P₁ P₂ h₁ h₂ hs => ?_, fun hl => ?_⟩, hw⟩
  · have hm := PolarisedDeformation.df3.proj_mem₂ (hPw w).1
    exact offw (Pw w) (hPw w) _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ hq))) hm
  · have hm := PolarisedDeformation.df3.proj_mem₂ (hPw w').1
    have h2 : ((PolarisedDeformation.df3.pr (Pw w') : ℕ) : Zb) ∈ P₂ :=
      (hmem _ w' P₂ h₂).2 ((hmem _ w' (Pw w') (hPw w')).1 hm)
    exact offw P₁ h₁ _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hw')))
      ((PolarisedDeformation.mh1.same_nat hs).2 h2)
  · exact offw P hw l (Finset.mem_insert_self _ _) ((hmem l w P hw).2 hl)
end
end SphericalHeckeEigenvalues₂
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems.SphericalHeckeEigenvalues₂
noncomputable section
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {K : Fld} [NumberField K] {T : Finset (Ideal Zb)}
  (𝒢 : DefiniteUnitaryGroupDatum l a K T) {π' : AutomorphicRepresentationsGL.Cusp K (Fin a)} {ι : Ql l ≃+* ℂ} {wt : (K →+* ℂ) → Fin a → ℤ}
  (𝒟 : UnitaryFormsDatum 𝒢 ι wt π') {Q : Finset (Pl K)} {J : ∀ w : Pl K, Subgroup (Gv w a)} {η : ∀ w : Pl K, Gv w a → Ql l}

theorem translate_eq_self_of_good (hA : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) T Q J η) {w : Pl K} (hw : Good 𝒢 Q w) {f : GlobalFunctionSpace₂ 𝒢 𝒟}
    (hf : f ∈ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J η) (h : Gv w a) (hh : h ∈ Kx w a) : 𝒢.D.tr w (Ql l) _ h f = f := by
  obtain ⟨h1, h2⟩ := lev_h1 𝒢 𝒟 hA hw h hh
  funext x
  have : levelCoefficientSystem 𝒢 𝒟.ξ Q η (𝒢.D.i w h) *ᵥ f (x * 𝒢.D.i w h) = f x := hf.2 _ h1 x
  rwa [h2, Matrix.one_mulVec] at this

theorem sph_of (hA : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) T Q J η) {w : Pl K} (hw : Good 𝒢 Q w) (x : 𝒟.X)
    (hx : 𝒟.V x ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J η ≠ ⊥) : ((𝒟.π x).loc w).Sph := by
  obtain ⟨f, hf, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hx
  obtain ⟨z, hz, z0⟩ := loc_sph 𝒢 𝒟 x hw.gd hw.nl (RankinSelbergTheory.GammaVerticalStrips.good (𝒟.π x) w).1 hf.1 h0
    fun h hh => translate_eq_self_of_good 𝒢 𝒟 hA hw hf.2 h hh
  refine ⟨z, z0, fun k hk => ?_⟩
  rw [← UnitaryFormTowers.maximalCompact_eq_integralGL₃] at hk
  have := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hz k) hk
  simpa [sub_eq_zero] using this

def lam (x : 𝒟.X) (w : Pl K) (j : ℕ) : Ql l :=
  ι.symm ((SymplecticTransfer.δnh w (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj a j)) : ℂ) * (AutomorphicTensorProduct.sat ((𝒟.π x).loc w)).esymm j)

theorem sphericalDoubleCosetOperator_eq_smul (hA : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) T Q J η) {w : Pl K} (hw : Good 𝒢 Q w) {ϖ : (Fv w)ˣ} (hϖ : Unif ϖ)
    {j : ℕ} (hj : j ≤ a) (x : 𝒟.X) {f : GlobalFunctionSpace₂ 𝒢 𝒟} (hf : f ∈ 𝒟.V x ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J η) :
    Th 𝒢.D w (Ql l) _ (diagonalPowerOnSet ϖ (firstS a j)) f = lam 𝒢 𝒟 x w j • f := by
  by_cases h0 : f = 0
  · rw [h0, map_zero, smul_zero]
  have hs := sph_of 𝒢 𝒟 hA hw x (fun hb => h0 ((Submodule.eq_bot_iff _).1 hb f hf))
  exact loc_eig 𝒢 𝒟 x hw.gd hw.nl (RankinSelbergTheory.GammaVerticalStrips.good (𝒟.π x) w).1 hf.1 (fun h hh => translate_eq_self_of_good 𝒢 𝒟 hA hw hf.2 h hh)
    _ _ fun z hz => spherical_hecke_eq_esymm_satake (RankinSelbergTheory.GammaVerticalStrips.good (𝒟.π x) w) hs hϖ hj hz

theorem sphericalDoubleCosetOperator_mem_integralForms (hA : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) T Q J η) (hη : ∀ w ∈ Q, ∀ g ∈ J w, ‖η w g‖ ≤ 1) {w : Pl K}
    (hw : Good 𝒢 Q w) (g : Gv w a) {f} (hf : f ∈ AlgebraicForms₃ 𝒢.Δ (𝒢.D.levelAtPlaces Q J) (τO 𝒢 𝒟 Q η)) :
    Th 𝒢.D w (Ol l) _ g f ∈ AlgebraicForms₃ 𝒢.Δ (𝒢.D.levelAtPlaces Q J) (τO 𝒢 𝒟 Q η) := by
  refine Th_mem 𝒢.D w _ _ _ hw.gd g (fun h hh => ?_) (fun u hu => ?_) hf
  · obtain ⟨h1, h2⟩ := lev_h1 𝒢 𝒟 hA hw h hh
    refine ⟨h1, Matrix.map_injective Subtype.val_injective ?_⟩
    show (τO 𝒢 𝒟 Q η _).map (algebraMap (Ol l) (Ql l)) = (1 : Matrix _ _ (Ol l)).map (algebraMap (Ol l) (Ql l))
    rw [τO_gen 𝒢 𝒟 hη h1, h2, Matrix.map_one _ (map_zero _) (map_one _)]
  · obtain ⟨h1, h2, h3⟩ := lev_h2 𝒢 𝒟.ξ 𝒟.ξ1 hA hw u hu
    exact ⟨h1, h2, by simp only [τO, h3]⟩
end
end SphericalHeckeEigenvalues₂
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems.SphericalHeckeEigenvalues₂
noncomputable section
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {K : Fld} [NumberField K] {T : Finset (Ideal Zb)}
  (𝒢 : DefiniteUnitaryGroupDatum l a K T) {π' : AutomorphicRepresentationsGL.Cusp K (Fin a)} {ι : Ql l ≃+* ℂ} {wt : (K →+* ℂ) → Fin a → ℤ}
  (𝒟 : UnitaryFormsDatum 𝒢 ι wt π') {Q : Finset (Pl K)} {J : ∀ w : Pl K, Subgroup (Gv w a)}

theorem τO_entry {η : ∀ w : Pl K, Gv w a → Ql l} (hη : ∀ w ∈ Q, ∀ g ∈ J w, ‖η w g‖ ≤ 1) {u : 𝒢.Γ}
    (hu : u ∈ 𝒢.D.levelAtPlaces Q J) (i j) : ((τO 𝒢 𝒟 Q η u i j : Ol l) : Ql l) = levelCoefficientSystem 𝒢 𝒟.ξ Q η u i j := by
  have := congrFun (congrFun (τO_gen 𝒢 𝒟 hη hu) i) j
  simpa using this

theorem Fm_resT_eq_of_norm_sub_lt_one {η η' : ∀ w : Pl K, Gv w a → Ql l}
    (hη : ∀ w ∈ Q, ∀ g ∈ J w, ‖η w g‖ ≤ 1 ∧ ‖η' w g‖ ≤ 1 ∧ ‖η w g - η' w g‖ < 1) :
    AlgebraicForms₃ 𝒢.Δ (𝒢.D.levelAtPlaces Q J) (resT (τO 𝒢 𝒟 Q η)) = AlgebraicForms₃ 𝒢.Δ (𝒢.D.levelAtPlaces Q J) (resT (τO 𝒢 𝒟 Q η')) := by
  refine Fm_eq_of_eq_on_subgroup fun u hu => ?_
  ext i j
  simp only [Matrix.map_apply]
  rw [TameTaylorWilesSystems.ReducedTraces.res_eq_iff, τO_entry 𝒢 𝒟 (fun w hw g hg => (hη w hw g hg).1) hu,
    τO_entry 𝒢 𝒟 (fun w hw g hg => (hη w hw g hg).2.1) hu, levelCoefficientSystem, levelCoefficientSystem, Matrix.smul_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul, ← sub_mul, norm_mul]
  obtain ⟨huU, huJ⟩ := (mem_levelSubgroup₂ 𝒢 Q J u).1 hu
  have hp := TameTaylorWilesSystems.CgF.prod_congr_norm Q (fun w => η w (𝒢.D.p w u⁻¹)) (fun w => η' w (𝒢.D.p w u⁻¹))
    fun w hw => hη w hw _ (by rw [map_inv]; exact inv_mem (huJ w hw))
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (tau_norm 𝒢 𝒟 huU _ _)) hp.2.2

theorem congA : CongruenceBetweenLevelCharacters := by
  intro l a _ K _ T ι π' 𝒢 wt 𝒟 Q J η η' ha hFd hTm hA hA' hS hη x hx
  have hη1 : ∀ w ∈ Q, ∀ g ∈ J w, ‖η w g‖ ≤ 1 := fun w hw g hg => (hη w hw g hg).1
  have hη2 : ∀ w ∈ Q, ∀ g ∈ J w, ‖η' w g‖ ≤ 1 := fun w hw g hg => (hη w hw g hg).2.1
  obtain ⟨B⟩ := Bas.ex TameTaylorWilesSystems.T.formsFreeBaseChange_holds (repOn_τO 𝒢 𝒟 hA hη1) hS
  obtain ⟨B'⟩ := Bas.ex TameTaylorWilesSystems.T.formsFreeBaseChange_holds (repOn_τO 𝒢 𝒟 hA' hη2) hS
  choose ϖ hϖ using fun w : Pl K => TameTaylorWilesSystems.IntegralEigenvalues₂.exists_unif w
  obtain ⟨f₀, hf₀, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hx
  obtain ⟨x', hx', hc⟩ := congH 𝒢.D (J := {p : Pl K × ℕ // Good 𝒢 Q p.1 ∧ p.2 ≤ a}) (fun p => p.1.1)
    (fun p => diagonalPowerOnSet (ϖ p.1.1) (firstS a p.1.2)) B B'
    (fun p f hf => sphericalDoubleCosetOperator_mem_integralForms 𝒢 𝒟 hA hη1 p.2.1 _ hf) (fun p f hf => sphericalDoubleCosetOperator_mem_integralForms 𝒢 𝒟 hA' hη2 p.2.1 _ hf)
    𝒟.V (fun x p => lam 𝒢 𝒟 x p.1.1 p.1.2) 𝒟.V (fun x p => lam 𝒢 𝒟 x p.1.1 p.1.2)
    (fun x p f hf => sphericalDoubleCosetOperator_eq_smul 𝒢 𝒟 hA p.2.1 (hϖ _) p.2.2 x ⟨hf.1, algebraicForms_genericCoefficients_eq 𝒢 𝒟 hη1 ▸ hf.2⟩)
    (fun x p f hf => sphericalDoubleCosetOperator_eq_smul 𝒢 𝒟 hA' p.2.1 (hϖ _) p.2.2 x ⟨hf.1, algebraicForms_genericCoefficients_eq 𝒢 𝒟 hη2 ▸ hf.2⟩)
    (fun f hf => by rw [algebraicForms_genericCoefficients_eq 𝒢 𝒟 hη2] at hf ⊢; exact 𝒟.span Q J η' hA' hf)
    (fun f hf h0 => ⟨LinearMap.id, h0, Fm_resT_eq_of_norm_sub_lt_one 𝒢 𝒟 hη ▸ hf⟩)
    x f₀ ⟨hf₀.1, (algebraicForms_genericCoefficients_eq 𝒢 𝒟 hη1).symm ▸ hf₀.2⟩ h0
  refine ⟨x', (algebraicForms_genericCoefficients_eq 𝒢 𝒟 hη2) ▸ hx', ?_⟩
  obtain ⟨Bp, hBp⟩ := good_off hFd hTm 𝒢 Q
  refine ⟨Bp, fun P hP hoff hspl i => ?_⟩
  obtain ⟨hg, hov⟩ := hBp P hP hoff hspl
  refine cg_place ι ha hP hov rfl (RankinSelbergTheory.GammaVerticalStrips.good _ _) (sph_of 𝒢 𝒟 hA hg x hx) (RankinSelbergTheory.GammaVerticalStrips.good _ _)
    (sph_of 𝒢 𝒟 hA' hg x' ((algebraicForms_genericCoefficients_eq 𝒢 𝒟 hη2) ▸ hx')) (fun j hj => ?_) i
  rw [norm_sub_rev]
  exact hc ⟨((PolarisedDeformation.pt K P hP).v, j), hg, hj⟩
end
end SphericalHeckeEigenvalues₂
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems.SphericalHeckeEigenvalues₂
noncomputable section
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {K : Fld} [NumberField K] {T : Finset (Ideal Zb)}
  (𝒢 : DefiniteUnitaryGroupDatum l a K T) {π' : AutomorphicRepresentationsGL.Cusp K (Fin a)} {ι : Ql l ≃+* ℂ} {wt : (K →+* ℂ) → Fin a → ℤ}
  (𝒟 : UnitaryFormsDatum 𝒢 ι wt π') {Q : Finset (Pl K)} {J : ∀ w : Pl K, Subgroup (Gv w a)}

def residualCoefficients (g : 𝒢.Γ) : Matrix (Fin 𝒢.n) (Fin 𝒢.n) (kl l) := (toO (𝒢.ρ g)).map (residue (Ol l))

theorem residualCoefficients_apply (g : 𝒢.Γ) (i j) : residualCoefficients 𝒢 g i j = residue (Ol l) ⟨𝒢.ρ g i j, mem_padicClosureIntegers_iff_norm_le_one₂.2 (rho_norm 𝒢 g i j)⟩ := by
  simp [residualCoefficients, toO, dif_pos (rho_norm 𝒢 g)]

theorem resT_eq {η : ∀ w : Pl K, Gv w a → Ql l}
    (hη : ∀ w ∈ Q, ∀ g ∈ J w, ‖η w g‖ ≤ 1 ∧ ‖η w g - 1‖ < 1)
    (hξ : ∀ u ∈ 𝒢.D.levelAtPlaces Q J, ∀ i j, ‖(𝒟.ξ u - 1) i j‖ < 1) {u : 𝒢.Γ} (hu : u ∈ 𝒢.D.levelAtPlaces Q J) :
    resT (τO 𝒢 𝒟 Q η) u = Matrix.kroneckerMap (· * ·) (residualCoefficients 𝒢 u) (1 : Matrix (Fin 𝒟.d) (Fin 𝒟.d) (kl l)) := by
  ext ⟨i, e⟩ ⟨i', e'⟩
  obtain ⟨huU, huJ⟩ := (mem_levelSubgroup₂ 𝒢 Q J u).1 hu
  have hp := TameTaylorWilesSystems.CgF.prod_congr_norm Q (fun w => η w (𝒢.D.p w u⁻¹)) (fun _ => (1 : Ql l))
    fun w hw => ⟨(hη w hw _ (by rw [map_inv]; exact inv_mem (huJ w hw))).1, by simp,
      (hη w hw _ (by rw [map_inv]; exact inv_mem (huJ w hw))).2⟩
  simp only [Finset.prod_const_one] at hp
  have h1 : (1 : Matrix (Fin 𝒟.d) (Fin 𝒟.d) (kl l)) e e' =
      residue (Ol l) ((1 : Matrix (Fin 𝒟.d) (Fin 𝒟.d) (Ol l)) e e') := by
    by_cases h : e = e' <;> simp [Matrix.one_apply, h]
  simp only [Matrix.map_apply, Matrix.kroneckerMap_apply, residualCoefficients_apply, h1, ← map_mul]
  rw [TameTaylorWilesSystems.ReducedTraces.res_eq_iff, τO_entry 𝒢 𝒟 (fun w hw g hg => (hη w hw g hg).1) hu]
  push_cast
  rw [levelCoefficientSystem, Matrix.smul_apply, smul_eq_mul, DefiniteUnitaryGroupDatum.τ, Matrix.kroneckerMap_apply]
  set c := ∏ w ∈ Q, η w (𝒢.D.p w u⁻¹)
  set r := 𝒢.ρ u i i'
  set s := 𝒟.ξ u e e'
  set t := ((1 : Matrix (Fin 𝒟.d) (Fin 𝒟.d) (Ol l)) e e' : Ql l)
  have ht : ‖s - t‖ < 1 := by
    have := hξ u hu e e'
    simp only [Matrix.sub_apply] at this
    convert this using 3; by_cases h : e = e' <;> simp [t, Matrix.one_apply, h]
  have hr : ‖r‖ ≤ 1 := rho_norm 𝒢 u i i'
  have hs : ‖s‖ ≤ 1 := xi_norm 𝒢 𝒟 huU e e'
  have e1 : c * (r * s) - r * t = (c - 1) * (r * s) + r * (s - t) := by ring
  rw [e1]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
  · rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _)
      (by rw [norm_mul]; exact mul_le_one₀ hr (norm_nonneg _) hs)) hp.2.2
  · rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hr) ht

section cmap
variable {k : Type} [Field k] {n d d' : ℕ}
def componentTransfer (e₀ : Fin d) (e₁ : Fin d') : (Fin n × Fin d → k) →ₗ[k] (Fin n × Fin d' → k) where
  toFun v p := if p.2 = e₁ then v (p.1, e₀) else 0
  map_add' v v' := by funext p; split_ifs <;> simp [*]
  map_smul' c v := by funext p; split_ifs <;> simp [*]

theorem kron_one_mulVec (A : Matrix (Fin n) (Fin n) k) (v : Fin n × Fin d → k) :
    Matrix.kroneckerMap (· * ·) A (1 : Matrix (Fin d) (Fin d) k) *ᵥ v = fun p => ∑ i', A p.1 i' * v (i', p.2) := by
  funext ⟨i, e⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
  refine Finset.sum_congr rfl fun i' _ => ?_
  simp [mul_ite]

theorem componentTransfer_kronecker_mulVec (e₀ : Fin d) (e₁ : Fin d') (A : Matrix (Fin n) (Fin n) k) (v : Fin n × Fin d → k) :
    componentTransfer e₀ e₁ (Matrix.kroneckerMap (· * ·) A (1 : Matrix (Fin d) (Fin d) k) *ᵥ v) =
      Matrix.kroneckerMap (· * ·) A (1 : Matrix (Fin d') (Fin d') k) *ᵥ componentTransfer e₀ e₁ v := by
  rw [kron_one_mulVec, kron_one_mulVec]
  funext ⟨i, e⟩
  simp only [componentTransfer, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs <;> simp
end cmap
end
end SphericalHeckeEigenvalues₂
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems.SphericalHeckeEigenvalues₂
noncomputable section

theorem congB : CongruenceBetweenCoefficientSystems := by
  intro l a _ K _ T ι π' 𝒢 wt wt' 𝒟 𝒟' Q J η η' ha hFd hTm hA hA' hS hη hξ x hx
  have hη1 : ∀ w ∈ Q, ∀ g ∈ J w, ‖η w g‖ ≤ 1 := fun w hw g hg => (hη w hw g hg).1
  have hη2 : ∀ w ∈ Q, ∀ g ∈ J w, ‖η' w g‖ ≤ 1 := fun w hw g hg => (hη w hw g hg).2.1
  obtain ⟨B⟩ := Bas.ex TameTaylorWilesSystems.T.formsFreeBaseChange_holds (repOn_τO 𝒢 𝒟 hA hη1) hS
  obtain ⟨B'⟩ := Bas.ex TameTaylorWilesSystems.T.formsFreeBaseChange_holds (repOn_τO 𝒢 𝒟' hA' hη2) hS
  choose ϖ hϖ using fun w : Pl K => TameTaylorWilesSystems.IntegralEigenvalues₂.exists_unif w
  have r1 := fun u hu => resT_eq 𝒢 𝒟 (η := η) (fun w hw g hg => ⟨(hη w hw g hg).1, (hη w hw g hg).2.2.1⟩)
    (fun u hu => (hξ u hu).1) (u := u) hu
  have r2 := fun u hu => resT_eq 𝒢 𝒟' (η := η') (fun w hw g hg => ⟨(hη w hw g hg).2.1, (hη w hw g hg).2.2.2⟩)
    (fun u hu => (hξ u hu).2) (u := u) hu
  have hΦ : ∀ f ∈ AlgebraicForms₃ 𝒢.Δ (𝒢.D.levelAtPlaces Q J) (resT (τO 𝒢 𝒟 Q η)), f ≠ 0 →
      ∃ φ : (Fin 𝒢.n × Fin 𝒟.d → kl l) →ₗ[kl l] (Fin 𝒢.n × Fin 𝒟'.d → kl l),
        (fun x => φ (f x)) ≠ 0 ∧ (fun x => φ (f x)) ∈ AlgebraicForms₃ 𝒢.Δ (𝒢.D.levelAtPlaces Q J) (resT (τO 𝒢 𝒟' Q η')) := by
    intro f hf h0
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 h0
    obtain ⟨p₀, hp₀⟩ := Function.ne_iff.1 hx₀
    let e₁ : Fin 𝒟'.d := ⟨0, 𝒟'.pos⟩
    refine ⟨componentTransfer p₀.2 e₁, fun h => hp₀ ?_, ⟨fun δ hδ y => by simp only [hf.1 δ hδ], fun u hu y => ?_⟩⟩
    · have := congrFun (congrFun h x₀) (p₀.1, e₁)
      simpa [componentTransfer] using this
    · have := hf.2 u hu y
      simp only at this ⊢
      rw [r1 u hu] at this
      rw [r2 u hu, ← componentTransfer_kronecker_mulVec, this]
  obtain ⟨f₀, hf₀, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hx
  obtain ⟨x', hx', hc⟩ := congH 𝒢.D (J := {p : Pl K × ℕ // Good 𝒢 Q p.1 ∧ p.2 ≤ a}) (fun p => p.1.1)
    (fun p => diagonalPowerOnSet (ϖ p.1.1) (firstS a p.1.2)) B B'
    (fun p f hf => sphericalDoubleCosetOperator_mem_integralForms 𝒢 𝒟 hA hη1 p.2.1 _ hf) (fun p f hf => sphericalDoubleCosetOperator_mem_integralForms 𝒢 𝒟' hA' hη2 p.2.1 _ hf)
    𝒟.V (fun x p => lam 𝒢 𝒟 x p.1.1 p.1.2) 𝒟'.V (fun x p => lam 𝒢 𝒟' x p.1.1 p.1.2)
    (fun x p f hf => sphericalDoubleCosetOperator_eq_smul 𝒢 𝒟 hA p.2.1 (hϖ _) p.2.2 x ⟨hf.1, algebraicForms_genericCoefficients_eq 𝒢 𝒟 hη1 ▸ hf.2⟩)
    (fun x p f hf => sphericalDoubleCosetOperator_eq_smul 𝒢 𝒟' hA' p.2.1 (hϖ _) p.2.2 x ⟨hf.1, algebraicForms_genericCoefficients_eq 𝒢 𝒟' hη2 ▸ hf.2⟩)
    (fun f hf => by rw [algebraicForms_genericCoefficients_eq 𝒢 𝒟' hη2] at hf ⊢; exact 𝒟'.span Q J η' hA' hf)
    hΦ x f₀ ⟨hf₀.1, (algebraicForms_genericCoefficients_eq 𝒢 𝒟 hη1).symm ▸ hf₀.2⟩ h0
  refine ⟨x', (algebraicForms_genericCoefficients_eq 𝒢 𝒟' hη2) ▸ hx', ?_⟩
  obtain ⟨Bp, hBp⟩ := good_off hFd hTm 𝒢 Q
  refine ⟨Bp, fun P hP hoff hspl i => ?_⟩
  obtain ⟨hg, hov⟩ := hBp P hP hoff hspl
  refine cg_place ι ha hP hov rfl (RankinSelbergTheory.GammaVerticalStrips.good _ _) (sph_of 𝒢 𝒟 hA hg x hx) (RankinSelbergTheory.GammaVerticalStrips.good _ _)
    (sph_of 𝒢 𝒟' hA' hg x' ((algebraicForms_genericCoefficients_eq 𝒢 𝒟' hη2) ▸ hx')) (fun j hj => ?_) i
  rw [norm_sub_rev]
  exact hc ⟨((PolarisedDeformation.pt K P hP).v, j), hg, hj⟩
end
end SphericalHeckeEigenvalues₂
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems.SphericalHeckeEigenvalues₂
noncomputable section
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {K : Fld} [NumberField K] {T : Finset (Ideal Zb)}

theorem pt_v {P : Ideal Zb} (hP : P.IsMaximal) {w : Pl K} (h : Ov w P) : (PolarisedDeformation.pt K P hP).v = w :=
  HeightOneSpectrum.ext h.2

theorem isCompact_maximalCompact₅ {w : Pl K} : IsCompact (Kx w a : Set (Gv w a)) := by
  rw [UnitaryFormTowers.maximalCompact_eq_integralGL₃]; exact SymplecticTransfer.integralGLSubgroup_compact

theorem v_le_of_norm {w : Pl K} {x : Fv w} {m : ℕ} (h : ‖x‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ m) :
    Valued.v x ≤ WithZero.exp (-(m : ℤ)) := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨k, hk⟩ : ∃ k : ℤ, Valued.v x = WithZero.exp k :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx)).symm⟩
  rw [SymplecticTransfer.norm_of_val w hk, inv_pow, ← zpow_natCast, ← zpow_neg] at h
  rw [hk, WithZero.exp_le_exp]
  exact (zpow_le_zpow_iff_right₀ (SymplecticTransfer.one_lt_residueCard₇ w)).1 h

theorem principalCongruenceSubgroupGL_le₂ {w : Pl K} (m : ℕ) : SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin a) m ≤ PrincipalCongruenceSubgroup₅ w a m := fun g hg => by
  obtain ⟨h1, h2⟩ := SymplecticTransfer.mem_principalCongruenceSubgroupGL_iff.1 hg
  refine Subgroup.subset_closure ⟨by rw [UnitaryFormTowers.maximalCompact_eq_integralGL₃]; exact h1, fun i j => v_le_of_norm (h2 i j)⟩

theorem isOpen_principalCongruenceSubgroup {w : Pl K} (m : ℕ) : IsOpen (PrincipalCongruenceSubgroup₅ w a m : Set (Gv w a)) :=
  Subgroup.isOpen_mono (principalCongruenceSubgroupGL_le₂ m) (SymplecticTransfer.principalCongruenceSubgroupGL_open m)

variable (𝒢 : DefiniteUnitaryGroupDatum l a K T) {π' : AutomorphicRepresentationsGL.Cusp K (Fin a)} {ι : Ql l ≃+* ℂ} {wt : (K →+* ℂ) → Fin a → ℤ}
  (𝒟 : UnitaryFormsDatum 𝒢 ι wt π') {Q : Finset (Pl K)} {J : ∀ w : Pl K, Subgroup (Gv w a)} {η : ∀ w : Pl K, Gv w a → Ql l}

theorem act_eq_self_of_mem_maximalCompact (hA : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) T Q J η) {w : Pl K} (hgd : Gd (PolarisedDeformation.kp K) T w)
    (hap : ∀ w' ∈ Q, Apart (PolarisedDeformation.kp K) w w') {f : GlobalFunctionSpace₂ 𝒢 𝒟} (hf : f ∈ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J η)
    (h : Gv w a) (hh : h ∈ Kx w a) : 𝒢.D.act 𝒟.ξ w h f = f := by
  have p1 : ∀ w' ∈ Q, 𝒢.D.p w' (𝒢.D.i w h) = 1 := fun w' hw' =>
    𝒢.D.po w w' hgd (hA.1 w' hw').1 (hap w' hw') h
  have hm : 𝒢.D.i w h ∈ 𝒢.D.levelAtPlaces Q J :=
    (mem_levelSubgroup₂ 𝒢 Q J _).2 ⟨𝒢.D.iU w hgd h hh, fun w' hw' => by rw [p1 w' hw']; exact one_mem _⟩
  have e : ∏ w' ∈ Q, η w' (𝒢.D.p w' (𝒢.D.i w h)⁻¹) = 1 :=
    Finset.prod_eq_one fun w' hw' => by rw [map_inv, p1 w' hw', inv_one]; exact (hA.1 w' hw').2.2.1
  funext x
  have : levelCoefficientSystem 𝒢 𝒟.ξ Q η (𝒢.D.i w h) *ᵥ f (x * 𝒢.D.i w h) = f x := hf.2 _ hm x
  rw [levelCoefficientSystem, e, one_smul, DefiniteUnitaryGroupDatum.τ, rho_i 𝒢 w hgd] at this
  simpa [Fac.act, sh] using this

theorem sphOut : SphOut := by
  intro l a _ K _ T ι π' 𝒢 wt 𝒟 Q J η x w P hA hx hgd hap hov
  obtain ⟨f, hf, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hx
  obtain ⟨z, hz, z0⟩ := exists_local_isotypic_ne_zero 𝒢 𝒟 x hgd (RankinSelbergTheory.GammaVerticalStrips.good (𝒟.π x) w).1 (Kx w a) isCompact_maximalCompact₅ 1
    (by simp only [MonoidHom.one_apply, Set.setOf_true]; exact isOpen_univ) hf.1 h0 fun h => by rw [act_eq_self_of_mem_maximalCompact 𝒢 𝒟 hA hgd hap hf.2 h h.2]; simp
  refine ⟨hov.1, ?_⟩
  rw [pt_v hov.1 hov]
  refine ⟨z, z0, fun k hk => ?_⟩
  rw [← UnitaryFormTowers.maximalCompact_eq_integralGL₃] at hk
  simpa using hz ⟨k, hk⟩

theorem isoQ : LocalIsotypicVectorOfOccurrence := by
  intro l a _ K _ T ι π' 𝒢 wt 𝒟 Q J η x w hA hx hw hJc
  obtain ⟨f, hf, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hx
  obtain ⟨hgd, hJK, h1, hmul, m, hKc, hKc1⟩ := hA.1 w hw
  have hinv : ∀ h ∈ J w, η w h * η w h⁻¹ = 1 := fun h hh => by
    rw [← hmul _ hh _ (inv_mem hh), mul_inv_cancel, h1]
  let η' : J w →* ℂˣ :=
    { toFun := fun k => Units.mk0 (ι (η w k)) fun e => by
        have := hinv k k.2; rw [(map_eq_zero_iff ι ι.injective).1 e, zero_mul] at this; exact zero_ne_one this
      map_one' := by ext; simp [h1]
      map_mul' := fun k k' => by ext; simp [hmul _ k.2 _ k'.2] }
  have hη' : IsOpen {k | η' k = 1} := by
    have hsub : (PrincipalCongruenceSubgroup₅ w a m).subgroupOf (J w) ≤ η'.ker := fun k hk => by
      rw [MonoidHom.mem_ker]; ext; simp [η', hKc1 _ (Subgroup.mem_subgroupOf.1 hk)]
    have := Subgroup.isOpen_mono hsub ((isOpen_principalCongruenceSubgroup m).preimage continuous_subtype_val)
    have e : {k | η' k = 1} = (η'.ker : Set (J w)) := by ext k; exact MonoidHom.mem_ker.symm
    rw [e]; exact this
  have hact : ∀ h : J w, 𝒢.D.act 𝒟.ξ w h f = ι.symm (η' h : ℂ) • f := fun h => by
    have p1 : ∀ w' ∈ Q, w' ≠ w → 𝒢.D.p w' (𝒢.D.i w h) = 1 := fun w' hw' ne =>
      𝒢.D.po w w' hgd (hA.1 w' hw').1 (hA.2 w hw w' hw' ne.symm) h
    have hm : 𝒢.D.i w h ∈ 𝒢.D.levelAtPlaces Q J := (mem_levelSubgroup₂ 𝒢 Q J _).2 ⟨𝒢.D.iU w hgd h (hJK h.2), fun w' hw' => by
      by_cases e : w' = w
      · subst e; rw [𝒢.D.pi w' hgd]; exact h.2
      · rw [p1 w' hw' e]; exact one_mem _⟩
    have e : ∏ w' ∈ Q, η w' (𝒢.D.p w' (𝒢.D.i w h)⁻¹) = η w (h : Gv w a)⁻¹ := by
      rw [Finset.prod_eq_single w (fun w' hw' ne => by rw [map_inv, p1 w' hw' ne, inv_one]; exact (hA.1 w' hw').2.2.1)
        (fun h' => absurd hw h'), map_inv, 𝒢.D.pi w hgd]
    have key : ∀ x, η w (h : Gv w a)⁻¹ • (𝒢.D.act 𝒟.ξ w h f x) = f x := fun x => by
      have : levelCoefficientSystem 𝒢 𝒟.ξ Q η (𝒢.D.i w h) *ᵥ f (x * 𝒢.D.i w h) = f x := hf.2.2 _ hm x
      rw [levelCoefficientSystem, e, DefiniteUnitaryGroupDatum.τ, rho_i 𝒢 w hgd, Matrix.smul_mulVec] at this
      simpa [Fac.act, sh] using this
    have hv : ι.symm (η' h : ℂ) = η w h := by simp [η']
    rw [hv]
    funext x
    rw [Pi.smul_apply, ← key x, smul_smul, hinv _ h.2, one_smul]
  obtain ⟨z, hz, z0⟩ := exists_local_isotypic_ne_zero 𝒢 𝒟 x hgd (RankinSelbergTheory.GammaVerticalStrips.good (𝒟.π x) w).1 (J w) hJc η' hη' hf.1 h0 hact
  exact ⟨z, z0, fun h hh => hz ⟨h, hh⟩⟩
end
end SphericalHeckeEigenvalues₂
end TameTaylorWilesSystems
end
