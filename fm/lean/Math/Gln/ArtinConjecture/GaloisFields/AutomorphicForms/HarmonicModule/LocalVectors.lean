import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicModule.Constituents
set_option autoImplicit false
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange UnitaryBaseChange.UnitaryDescentAscent
open UnitaryTraceFormula (StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev)
open LocallySymmetricDeRham (IsIsotypicVector pullLev)
open LocallySymmetricDeRham.LevelFixedVectors (fin_vec eqv_alg inv_alg inherit iso_congr mem_of_phi tensor line sub_alg split_of alg_eqv alg_eqv')
open ArtinGalois.ArchimedeanStandardDatum (LatticeDatumChoices₃ GeneralLinearDatum₂ GiN ForallGeneralLinearData VectorStatementTotallyComplex loI)
open scoped ArtinGalois.ArchimedeanStandardDatum
open AutomorphicCohomology (GfN eN KfN pulledBackGeneralLinearLevel)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.HarmonicModuleConstituents
attribute [local instance] loI
section grp
variable {G : Type} [Group G]
def isoF (L : Level ℂ G) (M : Rp G) (y : M.Y) : Subgroup G where
  carrier := {x | ∃ h : x ∈ L.K, M.π x y = (L.χ ⟨x, h⟩ : ℂ) • y}
  mul_mem' := by
    rintro a b ⟨ha, ea⟩ ⟨hb, eb⟩
    refine ⟨L.K.mul_mem ha hb, ?_⟩
    have e : L.χ ⟨a * b, L.K.mul_mem ha hb⟩ = L.χ ⟨a, ha⟩ * L.χ ⟨b, hb⟩ := by rw [← map_mul]; rfl
    rw [e, map_mul, Module.End.mul_apply, eb, map_smul, ea, Units.val_mul, mul_comm, mul_smul]
  one_mem' := by
    refine ⟨one_mem _, ?_⟩
    have e : L.χ ⟨1, one_mem _⟩ = 1 := map_one _
    rw [e]; simp
  inv_mem' := by
    rintro a ⟨ha, ea⟩
    refine ⟨inv_mem ha, ?_⟩
    have e : L.χ ⟨a⁻¹, inv_mem ha⟩ = (L.χ ⟨a, ha⟩)⁻¹ := by rw [← map_inv]; rfl
    rw [e]
    have h1 : M.π a⁻¹ (M.π a y) = y := by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
    rw [ea, map_smul] at h1
    generalize L.χ ⟨a, ha⟩ = c at h1
    calc M.π a⁻¹ y = ((c⁻¹ * c : ℂˣ) : ℂ) • M.π a⁻¹ y := by simp
      _ = ((c⁻¹ : ℂˣ) : ℂ) • (c : ℂ) • M.π a⁻¹ y := by rw [Units.val_mul, mul_smul]
      _ = _ := by rw [h1]
end grp
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {n : ℕ} [LG (ArtinGalois.ArchimedeanStandardDatum.GiN E n)] [LG (GfN E n)] {l : ArtinGalois.RCt.WeightWithModels E (n + 1)}
abbrev inc (w : Pl E) : GLv (Fin (n + 1)) w →* GfN E n := UnitaryTraceFormula.MatrixAlgebraLatticeDatum.placeInclusion (n := n) w
abbrev cpt (v : Pl E) (x : GfN E n) : GLv (Fin (n + 1)) v := SimpleTraceFormula.cp v (e0 E (n + 1) x)
theorem cpt_mul (v : Pl E) (x y : GfN E n) : cpt v (x * y) = cpt v x * cpt v y := by
  simp only [cpt, map_mul]
theorem cpt_inv (v : Pl E) (x : GfN E n) : cpt v x⁻¹ = (cpt v x)⁻¹ := by
  simp only [cpt, map_inv]
theorem cpt_inc (w : Pl E) (a) : cpt w (inc (n := n) w a) = a := prw_placeInclusion w a
theorem cpt_inc_ne {u w : Pl E} (h : u ≠ w) (a) : cpt u (inc (n := n) w a) = 1 := cp_placeInclusion h a
theorem equiv_placeInclusion_eq_localGL (w : Pl E) (a) : eN E n (inc w a) = localToAdelicGL w a := e0_placeInclusion w a
theorem phi_inc (w : Pl E) (z : MonoidAlgebra ℂ (GLv (Fin (n + 1)) w)) :
    LocallySymmetricDeRham.LevelFixedVectors.phi (eN E n) (MonoidAlgebra.mapDomain (inc w) z) = MonoidAlgebra.mapDomain (localToAdelicGL w) z := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp [MonoidAlgebra.mapDomain]
  | add x y hx hy => rw [MonoidAlgebra.mapDomain_add, map_add, hx, hy, MonoidAlgebra.mapDomain_add]
  | single h c =>
    rw [MonoidAlgebra.mapDomain_single, LocallySymmetricDeRham.LevelFixedVectors.phi_single, MonoidAlgebra.mapDomain_single, equiv_placeInclusion_eq_localGL]
theorem inc_mem {L : Level ℂ (GLa E (n + 1))} {w : Pl E} {a} (h : localToAdelicGL w a ∈ L.K) : inc (n := n) w a ∈ (pulledBackGeneralLinearLevel L).K := by
  show eN E n (inc w a) ∈ L.K
  rw [equiv_placeInclusion_eq_localGL]; exact h
theorem chi_inc {L : Level ℂ (GLa E (n + 1))} {w : Pl E} {a} (h : localToAdelicGL w a ∈ L.K) :
    (pulledBackGeneralLinearLevel L).χ ⟨inc w a, inc_mem h⟩ = L.χ ⟨localToAdelicGL w a, h⟩ := by
  show L.χ (MonoidHom.subgroupComap (eN E n) L.K ⟨_, _⟩) = _
  exact congrArg L.χ (Subtype.ext (equiv_placeInclusion_eq_localGL w a))
theorem loc_mem {J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)} {w : Pl E} {a} (ha : a ∈ J w) : localToAdelicGL w a ∈ prodGL J := by
  refine Subgroup.mem_iInf.2 fun u => ?_
  show ArithmeticGroupCohomology.localComponentGL u (localToAdelicGL w a) ∈ J u
  have e2 : ArithmeticGroupCohomology.localComponentGL u (localToAdelicGL w a) = cpt u (inc (n := n) w a) := by rw [← equiv_placeInclusion_eq_localGL]; rfl
  rw [e2]
  by_cases h : u = w
  · subst h; rwa [cpt_inc]
  · rw [cpt_inc_ne h]; exact one_mem _
theorem fix_all (F : Subgroup (GfN E n)) (S₀ : Finset (Pl E))
    (T : ∀ x, (∀ v ∈ S₀, cpt v x = 1) → (∀ v, cpt v x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (n + 1))) → x ∈ F) (S₁ : Finset (Pl E)) :
    ∀ x, (∀ v ∈ S₁, inc v (cpt v x) ∈ F) → (∀ v ∉ S₁, (v ∈ S₀ → cpt v x = 1) ∧ cpt v x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (n + 1))) → x ∈ F := by
  induction S₁ using Finset.induction_on with
  | empty =>
    intro x _ h
    exact T x (fun v hv => (h v (by simp)).1 hv) fun v => (h v (by simp)).2
  | insert w S hw ih =>
    intro x h1 h2
    have hc : ∀ v, v ≠ w → cpt v ((inc w (cpt w x))⁻¹ * x) = cpt v x := fun v hv => by
      rw [cpt_mul, cpt_inv, cpt_inc_ne hv, inv_one, one_mul]
    have hw1 : cpt w ((inc w (cpt w x))⁻¹ * x) = 1 := by
      rw [cpt_mul, cpt_inv, cpt_inc, inv_mul_cancel]
    have := ih ((inc w (cpt w x))⁻¹ * x) (fun v hv => by
        rw [hc v (fun e => hw (e ▸ hv))]
        exact h1 v (Finset.mem_insert_of_mem hv)) fun v hv => by
      by_cases e : v = w
      · subst e; rw [hw1]; exact ⟨fun _ => rfl, one_mem _⟩
      · rw [hc v e]; exact h2 v (by simp [e, hv])
    have h3 := F.mul_mem (h1 w (Finset.mem_insert_self _ _)) this
    rwa [mul_inv_cancel_left] at h3
def HasLocalIntertwiners (u : GeneralLinearDatum₂ l) (Pi : Cusp E (Fin (n + 1))) (N : Submodule ℂ u.M.Y) : Prop := ∀ w, ∃ j : (Pi.loc w).Y →ₗ[ℂ] u.M.Y, j ≠ 0 ∧ (∀ y, j y ∈ N) ∧
  ∀ a y, j ((Pi.loc w).π a y) = u.M.π (inc w a) (j y)
theorem hasLocalIntertwiners_of_le_part (u : GeneralLinearDatum₂ l) {Zs Pi} (hc : u.d.cor Zs Pi) {N} (hN : IsIrreducibleSubrepresentation u.M N) (hZ : N ≤ part u.d.g u.i Zs) : HasLocalIntertwiners u Pi N := fun w => by
  obtain ⟨j, a, b, c⟩ := u.spectralCorrespondence₂.loc Zs Pi hc N hN ⟨1, fun y hy => ⟨hZ hy, fun h => h, fun x => rfl⟩⟩ w
  refine ⟨j, a, b, fun g y => ?_⟩
  have := c (inc w g) (fun v hv => cpt_inc_ne hv g) y
  rwa [show SimpleTraceFormula.cp w (e0 E (n + 1) (inc w g)) = g from cpt_inc w g] at this
theorem split_of_hasLocalIntertwiners (u : GeneralLinearDatum₂ l) {Pi : Cusp E (Fin (n + 1))} {N} (hN : IsIrreducibleSubrepresentation u.M N) (hL : HasLocalIntertwiners u Pi N) (w : Pl E) :
    LocallySymmetricDeRham.LevelFixedVectors.Split (LocA.invariantSubrepresentation₂ u.M N hN.2.1) (inc w) (Pi.loc w).π := by
  obtain ⟨j, a, b, c⟩ := hL w
  exact split_of (spl' u.d w) u.M N hN u.harm.hm _ (LocalHarmonicAnalysis.locAll.1 E (n + 1) Pi w).1.1.2 j a b c
theorem loc_vec (u : GeneralLinearDatum₂ l) {L : Level ℂ (GLa E (n + 1))} {Pi : Cusp E (Fin (n + 1))} {N} (hN : IsIrreducibleSubrepresentation u.M N) (hL : HasLocalIntertwiners u Pi N)
    {Y} (hY : Y ∈ N) (Y0 : Y ≠ 0) (hI : IsIsotypicVector (pulledBackGeneralLinearLevel L) u.M Y) (w : Pl E) : ∃ y : (Pi.loc w).Y, y ≠ 0 ∧
      (∀ g (h : localToAdelicGL w g ∈ L.K), (Pi.loc w).π g y = (L.χ ⟨localToAdelicGL w g, h⟩ : ℂ) • y) ∧
      ∀ z (s : ℂ), u.M.π.asAlgebraHom (MonoidAlgebra.mapDomain (inc w) z) Y = s • Y → (Pi.loc w).π.asAlgebraHom z y = s • y := by
  obtain ⟨m, ι, q, h1, h2, h3⟩ := split_of_hasLocalIntertwiners u hN hL w ⟨Y, hY⟩
  obtain ⟨a, ha⟩ : ∃ a, q a ⟨Y, hY⟩ ≠ 0 := by
    by_contra hh
    have hh' : ∀ a, q a ⟨Y, hY⟩ = 0 := fun a => by
      by_contra h'
      exact hh ⟨a, h'⟩
    have : (⟨Y, hY⟩ : N) = 0 := by rw [← h3]; simp [hh']
    exact Y0 (congrArg Subtype.val this)
  refine ⟨_, ha, fun g h => ?_, fun z s e => ?_⟩
  · rw [← h2, ← chi_inc h, ← map_smul]
    congr 1
    exact Subtype.ext (hI ⟨inc w g, inc_mem h⟩)
  · rw [← alg_eqv' (h2 a), ← map_smul]
    congr 1
    exact Subtype.ext ((sub_alg _ _ _ _ _).trans e)
end ArtinGaloisProofs.HarmonicModuleConstituents
