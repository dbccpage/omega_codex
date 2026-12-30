import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.FlagInduction
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.LocalEmbeddings
import Gln.Functoriality.SmallRank.LFunctions.UnitaryUnfolding.PlaceByPlace
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelEisenstein.MaximalCompactSubgroups
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.ZetaIntegralNonvanishing₂
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct eC jG)
section fin
variable {H : Type} [Group H] {S : Set H} {f g : H → ℂ}
theorem finite_under_of_translates_mem (W : Submodule ℂ (H → ℂ)) [FiniteDimensional ℂ W] (h : ∀ k ∈ S, rt k f ∈ W) : AutomorphicRepresentationsGL.IsRightTranslationFinite S f :=
  Submodule.finiteDimensional_of_le (Submodule.span_le.2 (by rintro _ ⟨k, a, rfl⟩; exact h k a))
theorem finite_under_mul (a : AutomorphicRepresentationsGL.IsRightTranslationFinite S f) (b : AutomorphicRepresentationsGL.IsRightTranslationFinite S g) : AutomorphicRepresentationsGL.IsRightTranslationFinite S (f * g) := by
  unfold AutomorphicRepresentationsGL.IsRightTranslationFinite at a b
  have : FiniteDimensional ℂ _ := Module.Finite.iff_fg.2 ((Module.Finite.iff_fg.1 a).mul (Module.Finite.iff_fg.1 b))
  exact finite_under_of_translates_mem (Submodule.span ℂ ((fun k => rt k f) '' S) * Submodule.span ℂ ((fun k => rt k g) '' S)) fun k hk =>
    Submodule.mul_mem_mul (m := rt k f) (n := rt k g) (Submodule.subset_span ⟨k, hk, rfl⟩) (Submodule.subset_span ⟨k, hk, rfl⟩)
theorem finite_under_star (a : AutomorphicRepresentationsGL.IsRightTranslationFinite S f) : AutomorphicRepresentationsGL.IsRightTranslationFinite S (star f) := by
  let L : (H → ℂ) →ₛₗ[starRingEnd ℂ] (H → ℂ) := (starLinearEquiv ℂ).toLinearMap
  have : FiniteDimensional ℂ _ := Module.Finite.iff_fg.2 ((Module.Finite.iff_fg.1 a).map L)
  exact finite_under_of_translates_mem ((Submodule.span ℂ ((fun k => rt k f) '' S)).map L) fun k hk => ⟨_, Submodule.subset_span ⟨k, hk, rfl⟩, rfl⟩
theorem finite_under_of_right_invariant (h : ∀ k ∈ S, ∀ x, f (x * k) = f x) : AutomorphicRepresentationsGL.IsRightTranslationFinite S f :=
  finite_under_of_translates_mem (ℂ ∙ f) fun k hk => by rw [show rt k f = f from funext (h k hk)]; exact Submodule.mem_span_singleton_self f
end fin
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
abbrev RC (E : Type) [Field E] := AutomorphicRepresentationsGL.CP E → ℂ
instance : Invertible (2 : RC E) := ⟨fun _ => 2⁻¹, funext fun _ => by simp, funext fun _ => by simp⟩
def ρC : AdeleRingProduct E →+* RC E := (RingHom.snd _ _).comp (RingHom.fst _ _)
theorem ρC_star (x : AdeleRingProduct E) : ρC (star x) = star (ρC x) := rfl
theorem ρC_cont : Continuous (ρC : AdeleRingProduct E → RC E) := continuous_snd.comp continuous_fst
abbrev evC (w : AutomorphicRepresentationsGL.CP E) : RC E →+* ℂ := Pi.evalRingHom _ w
def unitaryToComplexPlaces : AdelicUnitaryNN E n →* EvenUnitaryGroup n (RC E) := mapH ρC ρC_star
theorem continuous_rH : Continuous (unitaryToComplexPlaces : AdelicUnitaryNN E n → _) := continuous_unitaryGroupMap ρC_star (evenFormMatrix_map _) ρC_cont
section jU
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def jM : Matrix ι ι (RC E) →* Matrix ι ι (AdeleRingProduct E) :=
  Pl.complexPlacesMatrixHom.comp (MonoidHom.pi fun w => (evC w).mapMatrix.toMonoidHom)
theorem map_eC_jM (M : Matrix ι ι (RC E)) (w) : (jM M).map (eC w) = M.map (evC w) := Pl.infiniteMatrixEmbedding_map_complexEval _ w
theorem map_prA_jM_eq_one (M : Matrix ι ι (RC E)) (v : V E) : (jM M).map (prA v) = 1 := Pl.infiniteMatrixEmbedding_map_adeleProjection _ v
def jU {S : Matrix ι ι (AdeleRingProduct E)} {S' : Matrix ι ι (RC E)} (hS : S.map ρC = S') : UG S' →* UG S :=
  ((Units.map jM).comp (UG S').subtype).codRestrict _ fun g => by
    show jM (UnitaryLift.mat g) * S * (jM (UnitaryLift.mat g))ᴴ = S
    refine Pl.mat_ext (fun w => ?_) fun v => ?_
    · have e : S.map (eC w) = S'.map (evC w) := by rw [← hS]; rfl
      rw [Matrix.map_mul, Matrix.map_mul, conjTranspose_map _ (eC_map_star w), map_eC_jM, e, ← Matrix.map_mul,
        ← conjTranspose_map (evC w) (fun _ => rfl), ← Matrix.map_mul, mat_form]
    · rw [Matrix.map_mul, Matrix.map_mul, conjTranspose_map _ (adeleProjection_star v), map_prA_jM_eq_one]; simp
variable {S : Matrix ι ι (AdeleRingProduct E)} {S' : Matrix ι ι (RC E)} (hS : S.map ρC = S')
theorem continuous_unitaryArchimedeanEmbedding (h : S * S = 1) : Continuous (jU hS) := by
  refine continuous_unitaryGroup_of_continuous_mat h (continuous_pi fun a => continuous_pi fun b => ?_)
  show Continuous fun x : UG S' => (((fun _ => (1 : Matrix ι ι ℝ) a b, UnitaryLift.mat x a b), (1 : Matrix ι ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) a b) : AdeleRingProduct E)
  exact (continuous_const.prodMk (UnitaryLift.mat_entry_cont a b)).prodMk continuous_const
theorem jU_mem_radU {wt} {g : UG S'} (h : g ∈ unitaryUnipotentRadical S' wt) : jU hS g ∈ unitaryUnipotentRadical S wt := by
  rw [UnitaryLift.mem_unitaryRadical_iff] at h ⊢
  intro a b hab
  show (((fun _ => (1 : Matrix ι ι ℝ) a b, UnitaryLift.mat g a b), (1 : Matrix ι ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) a b) : AdeleRingProduct E) = _
  rw [h a b hab]
  by_cases e : a = b <;> simp [e, one_apply] <;> rfl
end jU
def archimedeanEmbeddingG : GG n (RC E) →* AdelicOddUnitary E n := jU (oddFormMatrix_map ρC)
def archimedeanEmbeddingH : EvenUnitaryGroup n (RC E) →* AdelicUnitaryNN E n := jU (evenFormMatrix_map ρC)
theorem emb_archimedeanEmbeddingH (h : EvenUnitaryGroup n (RC E)) : emb (archimedeanEmbeddingH h) = archimedeanEmbeddingG (emb h) := unitaryGroup_ext_mat (Pl.mat_ext (fun w => by
    show (fromBlocks (jM (UnitaryLift.mat h)) 0 0 1).map _ = (jM (fromBlocks (UnitaryLift.mat h) 0 0 1)).map _
    rw [map_eC_jM, fromBlocks_map, fromBlocks_map, map_eC_jM]; simp) fun v => by
    show (fromBlocks (jM (UnitaryLift.mat h)) 0 0 1).map _ = (jM (fromBlocks (UnitaryLift.mat h) 0 0 1)).map _
    rw [map_prA_jM_eq_one, fromBlocks_map, map_prA_jM_eq_one]; simp)
theorem archimedeanEmbeddingH_mem (h : EvenUnitaryGroup n (RC E)) : archimedeanEmbeddingH h ∈ ArchimedeanPartUnitaryNN E n := by
  show emb _ ∈ ArchimedeanUnitarySubgroup E n
  rw [emb_archimedeanEmbeddingH]; exact Pl.mem_archimedeanSubgroup_iff₂.2 fun v => unitaryGroup_ext_mat (map_prA_jM_eq_one _ v)
theorem archimedeanEmbeddingH_retraction {y : AdelicUnitaryNN E n} (h : y ∈ ArchimedeanPartUnitaryNN E n) : archimedeanEmbeddingH (unitaryToComplexPlaces y) = y := unitaryGroup_ext_mat (Pl.mat_ext (fun w => map_eC_jM _ w) fun v => by
  have : emb (evenFinitePlaceProjection v y) = 1 := (mapOddUnitary_emb _ _ y).symm.trans (Pl.mem_archimedeanSubgroup_iff₂.1 h v)
  have e : evenFinitePlaceProjection v y = 1 := UnitaryLift.emb_injective (by rw [this, map_one])
  exact (map_prA_jM_eq_one _ v).trans (congrArg UnitaryLift.mat e).symm)
theorem rH_archimedeanEmbeddingH (h : EvenUnitaryGroup n (RC E)) : unitaryToComplexPlaces (archimedeanEmbeddingH h) = h := unitaryGroup_ext_mat rfl
theorem fin_mem (x : AdelicUnitaryNN E n) : (archimedeanEmbeddingH (unitaryToComplexPlaces x))⁻¹ * x ∈ FinitePartUnitaryNN E n := Pl.mem_finiteAdelicSubgroup.2 fun w => by
  have : archimedeanProjection w (emb (archimedeanEmbeddingH (unitaryToComplexPlaces x))) = archimedeanProjection w (emb x) := by
    exact (mapOddUnitary_emb _ _ _).trans ((congrArg emb (unitaryGroup_ext_mat (map_eC_jM _ w))).trans (mapOddUnitary_emb (eC w) (eC_map_star w) x).symm)
  show archimedeanProjection w (emb _) = 1
  rw [map_mul, map_inv, map_mul, map_inv, this, inv_mul_cancel]
theorem argN_archimedeanEmbeddingG (ν : GG n (RC E)) : UnitaryLift.whittakerArgument (archimedeanEmbeddingG ν) = (((0, UnitaryLift.whittakerArgument ν), 0) : AdeleRingProduct E) := Pl.adele_ext_components₂ (fun w => by
    rw [← whittakerArg_mapOddUnitary (eC w) (eC_map_star w), show oddUnitaryMap (eC w) (eC_map_star w) (archimedeanEmbeddingG ν) = oddUnitaryMap (evC w) (fun _ => rfl) ν from
      unitaryGroup_ext_mat (map_eC_jM _ w)]; exact whittakerArg_mapOddUnitary (evC w) _ ν) fun v => by
  rw [← whittakerArg_mapOddUnitary (prA v) (adeleProjection_star v), show oddUnitaryMap (prA v) (adeleProjection_star v) (archimedeanEmbeddingG ν) = 1 from unitaryGroup_ext_mat (map_prA_jM_eq_one _ v), UnitaryLift.whittakerArg_one₂]
  exact (map_zero (prf v)).symm
def chr (ψ : UnramifiedTraceCharacter E) : E5.Chr (RC E) where
  f t := ψ.χ ((0, t), 0)
  add s t := by rw [← AddChar.map_add_eq_mul]; simp
  norm t := ψ.ps.nrm _
  cont := ψ.ps.cont.comp (by fun_prop)
  nd t ht := by
    by_contra h
    push Not at h
    have := ψ.ps.nd ((0, t), 0) fun y => by rw [← h y.1.2]; congr 1; ext <;> simp [mul_comm]
    exact ht (congrArg (fun x : AdeleRingProduct E => x.1.2) this)
  hf := ⅟2
  two := invOf_mul_self _
def BottomRowBlock (h : EvenUnitaryGroup n (RC E)) : Matrix (Fin n) (EvenUnitaryIndex n) (RC E) := (UnitaryLift.mat h).submatrix Sum.inr id
theorem Bt_mul_eq_mul_mat (g h : EvenUnitaryGroup n (RC E)) : BottomRowBlock (g * h) = BottomRowBlock g * UnitaryLift.mat h := by ext i j; simp [BottomRowBlock, mul_apply]
theorem Bt_parabolic_mul (a : GL (Fin n) (RC E)) (b) (h : EvenUnitaryGroup n (RC E)) : BottomRowBlock (UnitaryLift.mH a * UnitaryLift.nH b * h) = (a⁻¹).valᴴ * BottomRowBlock h := by
  rw [Bt_mul_eq_mul_mat]; refine Matrix.ext fun i j => ?_
  rw [BottomRowBlock, mat_siegelLevi_mul_siegelUnipotent]; simp [BottomRowBlock, mul_apply, -Matrix.coe_units_inv]
def Δ (h : EvenUnitaryGroup n (RC E)) : RC E := (BottomRowBlock h * (BottomRowBlock h)ᴴ).det
theorem Δ_ne (h : EvenUnitaryGroup n (RC E)) (w) : Δ h w ≠ 0 := by
  have e : Δ h w = ((BottomRowBlock h).map (evC w) * ((BottomRowBlock h).map (evC w))ᴴ).det := by
    rw [← conjTranspose_map (evC w) (fun _ => rfl), ← Matrix.map_mul]; exact (evC w).map_det _
  rw [e]
  refine (PosDef.mul_conjTranspose_self _ fun x y hxy => ?_).det_pos.ne'
  have k : (BottomRowBlock h).map (evC w) * (UnitaryLift.mat h⁻¹).map (evC w) = (BottomRowBlock (1 : EvenUnitaryGroup n (RC E))).map (evC w) := by
    rw [← Matrix.map_mul, ← Bt_mul_eq_mul_mat, mul_inv_cancel]
  have := congrArg (· ᵥ* (UnitaryLift.mat h⁻¹).map (evC w)) hxy
  simp only [vecMul_vecMul, k] at this
  funext i
  simpa [BottomRowBlock, vecMul, dotProduct, one_apply, apply_ite (fun t : RC E => t w)] using congrFun this (.inr i)
theorem Δ_K (x : AdelicUnitaryNN E n) {k : AdelicUnitaryNN E n} (hk : k ∈ AdelicMaximalCompactH E n) : Δ (unitaryToComplexPlaces (x * k)) = Δ (unitaryToComplexPlaces x) := by
  have : UnitaryLift.mat (unitaryToComplexPlaces k) * (UnitaryLift.mat (unitaryToComplexPlaces k))ᴴ = 1 := by
    ext i j w
    have := congrFun (congrFun ((LocalHarmonicAnalysis.FlathNumberField.mem_adelicMaximalCompact_iff.1 (UnitaryWhittaker.mem_unitaryAdelicMaximalCompact_iff.1 hk)).1.2 w) i) j
    simp only [mul_apply, one_apply, Finset.sum_apply, apply_ite (fun t : RC E => t w)] at this ⊢
    exact this
  rw [Δ, map_mul, Bt_mul_eq_mul_mat, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (UnitaryLift.mat _), this, Matrix.one_mul, Δ]
variable (c : EvenUnitaryGroup n (RC E))
def cT (h : EvenUnitaryGroup n (RC E)) : RC E := (Δ h)⁻¹ * star (UnitaryLift.mat (h * c)).toBlocks₂₁.det
def T1 (h : EvenUnitaryGroup n (RC E)) : RC E := cT c h * (UnitaryLift.mat (h * c)).toBlocks₂₁.det
def T2 (h : EvenUnitaryGroup n (RC E)) (p : Fin n × Fin n) : RC E :=
  cT c h * ((UnitaryLift.mat (h * c)).toBlocks₂₁.adjugate * (UnitaryLift.mat (h * c)).toBlocks₂₂) p.1 p.2
theorem T_P (a : GL (Fin n) (RC E)) (b) (h : EvenUnitaryGroup n (RC E)) :
    T1 c (UnitaryLift.mH a * UnitaryLift.nH b * h) = T1 c h ∧ T2 c (UnitaryLift.mH a * UnitaryLift.nH b * h) = T2 c h := by
  have e := Bt_parabolic_mul a b (h * c)
  have e1 : (UnitaryLift.mat (UnitaryLift.mH a * UnitaryLift.nH b * h * c)).toBlocks₂₁ = (a⁻¹).valᴴ * (UnitaryLift.mat (h * c)).toBlocks₂₁ :=
    Matrix.ext fun i j => by rw [mul_assoc]; exact congrFun (congrFun e i) (.inl j)
  have e2 : (UnitaryLift.mat (UnitaryLift.mH a * UnitaryLift.nH b * h * c)).toBlocks₂₂ = (a⁻¹).valᴴ * (UnitaryLift.mat (h * c)).toBlocks₂₂ :=
    Matrix.ext fun i j => by rw [mul_assoc]; exact congrFun (congrFun e i) (.inr j)
  have hd : ∀ w, (a⁻¹).valᴴ.det w ≠ 0 := fun w => by
    have : IsUnit (a⁻¹).valᴴ.det := by rw [det_conjTranspose]; exact ((Matrix.isUnit_iff_isUnit_det _).1 (a⁻¹).isUnit).star
    exact (this.map (evC w)).ne_zero
  have e3 : Δ (UnitaryLift.mH a * UnitaryLift.nH b * h) = (a⁻¹).valᴴ.det * Δ h * star (a⁻¹).valᴴ.det := by
    rw [Δ, Bt_parabolic_mul, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (BottomRowBlock h), det_mul, det_mul, det_conjTranspose (a⁻¹).valᴴ, mul_assoc, Δ]
  have e4 : cT c (UnitaryLift.mH a * UnitaryLift.nH b * h) * (a⁻¹).valᴴ.det = cT c h := by
    rw [cT, cT, e1, e3, det_mul]
    generalize (a⁻¹).valᴴ.det = d at hd
    funext w
    have := hd w; have := Δ_ne h w; have : star (d w) ≠ 0 := star_ne_zero.2 (hd w)
    simp only [Pi.mul_apply, Pi.inv_apply, star_mul', Pi.star_apply]; field_simp
  refine ⟨by rw [T1, T1, e1, det_mul, ← mul_assoc, e4], funext fun p => ?_⟩
  rw [T2, T2, e1, e2, adjugate_mul_distrib, Matrix.mul_assoc, ← Matrix.mul_assoc _ (a⁻¹).valᴴ, adjugate_mul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, e4]
def ContinuousKFiniteSubring (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) : Subring (AdelicUnitaryNN E n → RC E) where
  carrier := {G | Continuous G ∧ ∀ w, AutomorphicRepresentationsGL.IsRightTranslationFinite (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n)) fun x => G x w}
  mul_mem' a b := ⟨a.1.mul b.1, fun w => finite_under_mul (a.2 w) (b.2 w)⟩
  add_mem' a b := ⟨a.1.add b.1, fun w => UnfoldingPlaceByPlace.finU_add (a.2 w) (b.2 w)⟩
  one_mem' := ⟨continuous_const, fun w => finite_under_of_right_invariant fun _ _ _ => rfl⟩
  zero_mem' := ⟨continuous_const, fun w => finite_under_of_right_invariant fun _ _ _ => rfl⟩
  neg_mem' a := ⟨a.1.neg, fun w => by have := UnfoldingPlaceByPlace.finU_smul (-1) (a.2 w); rw [neg_one_smul] at this; exact this⟩
theorem QR_star {G} (h : G ∈ ContinuousKFiniteSubring E n) : star G ∈ ContinuousKFiniteSubring E n := ⟨h.1.star, fun w => finite_under_star (h.2 w)⟩
theorem QR_ent (i j) : (fun x => UnitaryLift.mat (unitaryToComplexPlaces x * c) i j) ∈ ContinuousKFiniteSubring E n := by
  refine ⟨(UnitaryLift.mat_entry_cont i j).comp (continuous_rH.mul continuous_const), fun w => ?_⟩
  have : FiniteDimensional ℂ (Submodule.span ℂ (range fun l (x : AdelicUnitaryNN E n) => UnitaryLift.mat (unitaryToComplexPlaces x) i l w)) :=
    .span_of_finite _ (finite_range _)
  refine finite_under_of_translates_mem (Submodule.span ℂ (range fun l (x : AdelicUnitaryNN E n) => UnitaryLift.mat (unitaryToComplexPlaces x) i l w)) fun k _ => ?_
  have : rt k (fun x => UnitaryLift.mat (unitaryToComplexPlaces x * c) i j w) = ∑ l, UnitaryLift.mat (unitaryToComplexPlaces k * c) l j w • fun x : AdelicUnitaryNN E n => UnitaryLift.mat (unitaryToComplexPlaces x) i l w := by
    funext x; simp only [rt, map_mul, mul_assoc]; rw [UnitaryLift.mat_mul, mul_apply]; simp [mul_comm]
  rw [this]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
theorem QR_det {M : AdelicUnitaryNN E n → Matrix (Fin n) (Fin n) (RC E)} (h : ∀ i j, (fun x => M x i j) ∈ ContinuousKFiniteSubring E n) :
    (fun x => (M x).det) ∈ ContinuousKFiniteSubring E n := by
  have : (fun x => (M x).det) = ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : AdelicUnitaryNN E n → RC E) *
      ∏ i, fun x => M x (σ i) i := by funext x; simp [det_apply']
  rw [this]
  exact Subring.sum_mem _ fun σ _ => mul_mem (intCast_mem _ _) (Subring.prod_mem _ fun i _ => h _ _)
theorem comp_retraction_mem_continuousKFiniteSubring : (fun x => cT c (unitaryToComplexPlaces x)) ∈ ContinuousKFiniteSubring E n := by
  refine mul_mem (a := fun x => (Δ (unitaryToComplexPlaces x))⁻¹) ⟨?_, fun w => finite_under_of_right_invariant fun k hk x => by simp only [Δ_K x hk]⟩
    (QR_star (QR_det (M := fun x => (UnitaryLift.mat (unitaryToComplexPlaces x * c)).toBlocks₂₁) fun i j => QR_ent c _ _))
  have b : Continuous fun x : AdelicUnitaryNN E n => BottomRowBlock (unitaryToComplexPlaces x) := continuous_matrix fun i j => (UnitaryLift.mat_entry_cont _ _).comp continuous_rH
  exact continuous_pi fun w => ((continuous_apply w).comp (b.matrix_mul b.matrix_conjTranspose).matrix_det).inv₀
    fun x => Δ_ne _ w
theorem QR_T1 : (fun x => T1 c (unitaryToComplexPlaces x)) ∈ ContinuousKFiniteSubring E n :=
  mul_mem (comp_retraction_mem_continuousKFiniteSubring c) (QR_det (M := fun x => (UnitaryLift.mat (unitaryToComplexPlaces x * c)).toBlocks₂₁) fun i j => QR_ent c _ _)
theorem QR_T2 (p) : (fun x => T2 c (unitaryToComplexPlaces x) p) ∈ ContinuousKFiniteSubring E n := by
  refine mul_mem (comp_retraction_mem_continuousKFiniteSubring c) ?_
  have : (fun x => ((UnitaryLift.mat (unitaryToComplexPlaces x * c)).toBlocks₂₁.adjugate * (UnitaryLift.mat (unitaryToComplexPlaces x * c)).toBlocks₂₂) p.1 p.2) =
      ∑ l, (fun x => ((UnitaryLift.mat (unitaryToComplexPlaces x * c)).toBlocks₂₁.updateRow l (Pi.single p.1 1)).det) *
        fun x => UnitaryLift.mat (unitaryToComplexPlaces x * c) (.inr l) (.inr p.2) := by
    funext x; simp only [mul_apply, adjugate_apply, Finset.sum_apply, Pi.mul_apply]; rfl
  rw [this]
  refine Subring.sum_mem _ fun l _ => mul_mem (QR_det fun i j => ?_) (QR_ent c _ _)
  simp only [updateRow_apply]
  split_ifs
  · exact ⟨continuous_const, fun w => finite_under_of_right_invariant fun _ _ _ => rfl⟩
  · exact QR_ent c _ _
end UnitaryWhittaker.ZetaIntegralNonvanishing₂
