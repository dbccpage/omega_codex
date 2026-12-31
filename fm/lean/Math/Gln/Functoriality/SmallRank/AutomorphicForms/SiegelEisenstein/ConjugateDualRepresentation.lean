import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelEisenstein.Defs
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.EvenMatrixIdentities
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelEisenstein.MaximalCompactSubgroups
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.SmoothedCuspidalDecay
import Gln.Functoriality.SmallRank.LFunctions.UnitaryUnfolding.PlaceByPlace
import Gln.Functoriality.SmallRank.LFunctions.Unfolding.ContragredientInvolution
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelEisenstein.LeviData
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelEisenstein.ParabolicDoubleCosets
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.Basic
import Gln.Functoriality.SmallRank.AutomorphicForms.GenuineSections.DualWhittakerModels
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.CuspFormProjection
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelEisenstein.HeckeOperators
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.ConjugateDualRepresentation
open SymplecticTransfer UnitaryLift
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG AdelicMaximalCompact₂ eC eV eR jG_tG_eq_self tG_jG_eq_self)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
def AdelicRingNorm (y : AdeleRingProduct E) : ℝ := (∏ w, |eR w y|) * (∏ w, ‖eC w y‖ ^ 2) * ∏ᶠ v, ‖eV v y‖
theorem Nm_star_eq (y : AdeleRingProduct E) : AdelicRingNorm (star y) = AdelicRingNorm y := by
  have : (∏ᶠ v : Pl E, ‖eV v (star y)‖) = ∏ᶠ v : Pl E, ‖eV v y‖ := by
    simp only [CuspidalAdmissibility.norm_eV_star]
    exact finprod_comp_equiv (Function.Involutive.toPerm cP conjPlace_conjPlace₆) (f := fun v => ‖eV v y‖)
  simp only [AdelicRingNorm, this, eC_map_star, norm_star]
  congr 2
theorem adL_tG_eq_norm_det (g : GL (Fin n) (AdeleRingProduct E)) : adL (tG g) = AdelicRingNorm g.val.det := by
  simp only [adL, AutomorphicRepresentationsGL.abI, AutomorphicRepresentationsGL.adelicDet, AdelicRingNorm, tG]
  congr 1
  · congr 1
    · exact Fintype.prod_congr _ _ fun w => isEmptyElim w
    · refine Fintype.prod_congr _ _ fun w => ?_
      congr 2
      exact (RingHom.map_det (eC w) g.val).symm
  · refine finprod_congr fun v => ?_
    congr 1
    show AutomorphicRepresentationsGL.ev v (g.val.map (RingHom.snd _ _)).det = eV v g.val.det
    rw [show (g.val.map (RingHom.snd (ArchimedeanCompletionProduct E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))).det = (RingHom.snd (ArchimedeanCompletionProduct E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) g.val.det from
      (RingHom.map_det _ _).symm]
    rfl
theorem adL_stA (a : LA E n) : adL (stA a) = (adL a)⁻¹ := by
  rw [stA, adL_tG_eq_norm_det, UnitaryLift.det_outerInvolution, Nm_star_eq, ← adL_tG_eq_norm_det, ← map_inv, tG_jG_eq_self, adL, AutomorphicRepresentationsGL.adelicDet_inv, AutomorphicRepresentationsGL.ideleNorm_inv, adL]
theorem stA_mem_G1 (g : L1 E n) : stA g.1 ∈ AutomorphicRepresentationsGL.G1 E (Fin n) :=
  AutomorphicRepresentationsGL.mem_normOneSubgroup.2 (by show adL _ = 1; rw [adL_stA, AutomorphicRepresentationsGL.mem_normOneSubgroup.1 g.2 |> (show adL g.1 = 1 from ·), inv_one])
def conjugateDualInvolution : L1 E n ≃ₜ* L1 E n where
  toFun g := ⟨stA g.1, stA_mem_G1 g⟩
  invFun g := ⟨stA g.1, stA_mem_G1 g⟩
  left_inv _ := Subtype.ext (CuspidalAdmissibility.leviInvolution_involutive _)
  right_inv _ := Subtype.ext (CuspidalAdmissibility.leviInvolution_involutive _)
  map_mul' _ _ := Subtype.ext (CuspidalAdmissibility.leviInvolution_mul _ _)
  continuous_toFun := (UnitaryHeckeSmoothing.continuous_leviInvolution.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (UnitaryHeckeSmoothing.continuous_leviInvolution.comp continuous_subtype_val).subtype_mk _
theorem conjugateDualInvolution_val (g : L1 E n) : (conjugateDualInvolution g).1 = stA g.1 := rfl
theorem conjugateDualInvolution_involutive (g : L1 E n) : conjugateDualInvolution (conjugateDualInvolution g) = g := Subtype.ext (CuspidalAdmissibility.leviInvolution_involutive _)
theorem conjugateDualInvolution_mem_rational {x : L1 E n} (hx : x ∈ AutomorphicRepresentationsGL.Γ1 E (Fin n)) : conjugateDualInvolution x ∈ AutomorphicRepresentationsGL.Γ1 E (Fin n) := by
  obtain ⟨γ, e⟩ := Subgroup.mem_subgroupOf.1 hx
  refine Subgroup.mem_subgroupOf.2 ⟨stU γ, ?_⟩
  rw [conjugateDualInvolution_val, ← e, UnfoldingPlaceByPlace.stA_ratG]
theorem mem_radA_iff_rad_jG {wt : Fin n → ℤ} {u : LA E n} : u ∈ AutomorphicRepresentationsGL.adelicUnipotentRadical E (Fin n) wt ↔ Rad wt (jG u).val := by
  rw [AutomorphicRepresentationsGL.mem_adelicUnipotentRadical]
  refine ⟨fun ⟨h1, h2, h3⟩ a b hab => Prod.ext (Prod.ext (funext fun w => isEmptyElim w) (funext fun w => ?_)) ?_,
    fun h => ⟨fun w => isEmptyElim w, fun w a b hab => ?_, fun a b hab => ?_⟩⟩
  · refine (h2 w a b hab).trans ?_
    rcases eq_or_ne a b with rfl | e <;> simp [Matrix.one_apply, *]
  · refine (h3 a b hab).trans ?_
    rcases eq_or_ne a b with rfl | e <;> simp [Matrix.one_apply, *]
  · have := congrArg (fun y : AdeleRingProduct E => y.1.2 w) (h a b hab)
    refine this.trans ?_
    rcases eq_or_ne a b with rfl | e <;> simp [Matrix.one_apply, *]
  · have := congrArg (fun y : AdeleRingProduct E => y.2) (h a b hab)
    refine this.trans ?_
    rcases eq_or_ne a b with rfl | e <;> simp [Matrix.one_apply, *]
theorem isClosed_radA_levi (wt : Fin n → ℤ) : IsClosed (AutomorphicRepresentationsGL.adelicUnipotentRadical E (Fin n) wt : Set (LA E n)) := by
  have : (AutomorphicRepresentationsGL.adelicUnipotentRadical E (Fin n) wt : Set (LA E n)) = {u | ∀ a b, wt a ≤ wt b → (jG u).val a b = (1 : Matrix _ _ (AdeleRingProduct E)) a b} :=
    Set.ext fun u => mem_radA_iff_rad_jG
  rw [this]
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
    isClosed_eq ((SymplecticTransfer.gl_entry_cont a b).comp LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.continuous) continuous_const
theorem stA_mem_radA {wt wt' : Fin n → ℤ} (h : ∀ i j, wt' i ≤ wt' j → wt j.rev ≤ wt i.rev) {u : LA E n}
    (hu : u ∈ AutomorphicRepresentationsGL.adelicUnipotentRadical E (Fin n) wt) : stA u ∈ AutomorphicRepresentationsGL.adelicUnipotentRadical E (Fin n) wt' := by
  refine mem_radA_iff_rad_jG.2 ?_
  rw [stA, jG_tG_eq_self]
  intro i j hij
  have e1 : ∀ (a : GL (Fin n) (AdeleRingProduct E)) i j, (stU a).val i j = star ((a⁻¹).val j.rev i.rev) := fun a i j => rfl
  rw [e1, (mem_radA_iff_rad_jG.1 hu).inv (Units.inv_mul _) _ _ (h i j hij)]
  rcases eq_or_ne i j with rfl | e
  · simp
  · have : j.rev ≠ i.rev := fun h => e (Fin.rev_injective h).symm
    simp [Matrix.one_apply, e, this]
instance locallyCompact_radical_normOne (c : Fin n) : LocallyCompactSpace ((AutomorphicRepresentationsGL.adelicUnipotentRadical E (Fin n) fun a => if a ≤ c then 1 else 0).subgroupOf
    (AutomorphicRepresentationsGL.G1 E (Fin n))) :=
  SymplecticTransfer.locallyCompactSpace_closed_subgroup ((isClosed_radA_levi _).preimage continuous_subtype_val)
abbrev ρ1 (π : AutomorphicRepresentationsGL.Cusp E (Fin n)) : Submodule ℂ (L1 E n → ℂ) := π.1.map AutomorphicRepresentationsGL.res1
def σd (π : AutomorphicRepresentationsGL.Cusp E (Fin n)) (du : Bool) : Submodule ℂ (L1 E n → ℂ) :=
  if du then E6.pull conjugateDualInvolution (ρ1 π) else ρ1 π
theorem star_cusp {μ : Measure (L1 E n)} [μ.IsHaarMeasure] {D : Set (L1 E n)} (hD : IsFundamentalDomain (AutomorphicRepresentationsGL.Γ1 E (Fin n)) D μ)
    {ρ : Submodule ℂ (L1 E n → ℂ)} (hρ : CuspRep (AutomorphicRepresentationsGL.Γ1 E (Fin n)) (AutomorphicRepresentationsGL.𝒩 E (Fin n)) μ D ρ) :
    CuspRep (AutomorphicRepresentationsGL.Γ1 E (Fin n)) (AutomorphicRepresentationsGL.𝒩 E (Fin n)) μ D (E6.pull conjugateDualInvolution ρ) := by
  refine E6.cusp_θ hD conjugateDualInvolution_involutive (fun x hx => conjugateDualInvolution_mem_rational hx) ?_ hρ
  rintro _ ⟨c, ⟨b, hb⟩, rfl⟩
  have hb' : (c : ℕ) < b := hb
  have := b.2
  let c' : Fin n := ⟨n - 2 - c, by omega⟩
  have k : ∀ c c' : Fin n, (c : ℕ) + c' + 2 = n → ∀ u : LA E n,
      u ∈ AutomorphicRepresentationsGL.adelicUnipotentRadical E (Fin n) (fun a => if a ≤ c then 1 else 0) →
      stA u ∈ AutomorphicRepresentationsGL.adelicUnipotentRadical E (Fin n) (fun a => if a ≤ c' then 1 else 0) := fun c c' e u hu => by
    have h : ∀ i j : Fin n, (if i ≤ c' then 1 else 0 : ℤ) ≤ (if j ≤ c' then 1 else 0) →
        (if j.rev ≤ c then 1 else 0 : ℤ) ≤ (if i.rev ≤ c then 1 else 0) := fun i j => by
      have := i.2; have := j.2
      simp only [Fin.le_def, Fin.val_rev]
      split_ifs <;> omega
    exact stA_mem_radA h hu
  refine ⟨_, ⟨c', ⟨⟨n - 1, by omega⟩, by simp only [Fin.lt_def, c']; omega⟩, rfl⟩, inferInstance, inferInstance,
    fun u => ⟨k c c' (by simp only [c']; omega) _, fun h => ?_⟩⟩
  have := k c' c (by simp only [c']; omega) _ h
  exact Subgroup.mem_subgroupOf.2 (CuspidalAdmissibility.leviInvolution_involutive u.1 ▸ this)
end UnitaryWhittaker.ConjugateDualRepresentation
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.ConjugateDualRepresentation
open SymplecticTransfer UnitaryLift
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG AdelicMaximalCompact₂ eC eV eR jG_tG_eq_self tG_jG_eq_self mem_adelicMaximalCompact_iff)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem mem_KA_of_jG_mem_KK {κ : LA E n} (h : jG κ ∈ AdelicMaximalCompact₂ E (Fin n)) : κ ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic E n := by
  obtain ⟨⟨-, h2⟩, h3⟩ := mem_adelicMaximalCompact_iff.1 h
  refine AutomorphicRepresentationsGL.Loc.mem_adelicMaximalCompact.2 ⟨fun w => isEmptyElim w, fun w => AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.2 ?_, AutomorphicRepresentationsGL.Loc.mem_Kf.2 fun v => h3 v⟩
  have : (κ.1.2 w).val * (κ.1.2 w).valᴴ = 1 := h2 w
  exact mul_eq_one_comm.1 this
theorem stA_mem_maximalCompact {κ : LA E n} (h : κ ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic E n) : stA κ ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic E n :=
  mem_KA_of_jG_mem_KK (by rw [stA, jG_tG_eq_self]; exact CuspidalAdmissibility.starUnit_mem_maximalCompact (CuspidalAdmissibility.jG_mem_KK h))
def LeviMaximalCompact₅ (E : Type) [Field E] [NumberField E] (n : ℕ) : Subgroup (L1 E n) := (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic E n).subgroupOf _
theorem mem_KL {κ : L1 E n} : κ ∈ LeviMaximalCompact₅ E n ↔ κ.1 ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic E n := Subgroup.mem_subgroupOf
instance KLc : CompactSpace (LeviMaximalCompact₅ E n) := isCompact_iff_compactSpace.1
  (AutomorphicRepresentationsGL.isClosed_normOneSubgroup.isClosedEmbedding_subtypeVal.isCompact_preimage AutomorphicRepresentationsGL.Loc.isCompact_adelicMaximalCompact₄)
def MaximalCompactToNormOne (κ : AutomorphicRepresentationsGL.StandardMaximalCompactAdelic E n) : LeviMaximalCompact₅ E n := ⟨⟨κ.1, AutomorphicRepresentationsGL.Loc.KA_le_G1 AutomorphicRepresentationsGL.heckeAbs κ.2⟩, κ.2⟩
def stK (κ : LeviMaximalCompact₅ E n) : LeviMaximalCompact₅ E n := ⟨conjugateDualInvolution κ.1, mem_KL.2 (stA_mem_maximalCompact (mem_KL.1 κ.2))⟩
theorem apply_pj_of_central {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} (descentField1 : AutomorphicRepresentationsGL.Cen π.1 0) {ψ} (hψ : ψ ∈ π.1) (a : LA E n) :
    ψ (AutomorphicRepresentationsGL.pj a).1 = ψ a := by
  rw [AutomorphicRepresentationsGL.Cen.eq descentField1 hψ a]; simp
theorem exists_finiteDimensional_of_compactType {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} (descentField1 : AutomorphicRepresentationsGL.Cen π.1 0) (T : Submodule ℂ (LeviMaximalCompact₅ E n → ℂ)) [FiniteDimensional ℂ T] :
    ∃ W : Submodule ℂ (L1 E n → ℂ), FiniteDimensional ℂ W ∧ ∀ φ ∈ ρ1 π,
      (∀ a, (fun κ : LeviMaximalCompact₅ E n => φ (a * κ.1)) ∈ T) → φ ∈ W := by
  let T' := T.map (LinearMap.funLeft ℂ ℂ (MaximalCompactToNormOne (E := E) (n := n)))
  obtain ⟨W, h1, h2⟩ := CuspidalAdmissibility.cuspidal_representation_admissible π T'
  refine ⟨W.map AutomorphicRepresentationsGL.res1, inferInstance, ?_⟩
  rintro _ ⟨ψ, hψ, rfl⟩ hT
  refine Submodule.mem_map_of_mem (h2 _ ⟨hψ, fun a => ?_⟩)
  refine ⟨_, hT (AutomorphicRepresentationsGL.pj a), funext fun κ => ?_⟩
  have := apply_pj_of_central descentField1 hψ (a * κ.1)
  rw [AutomorphicRepresentationsGL.normOneProj_mul, Subgroup.coe_mul, AutomorphicRepresentationsGL.normOneProj_coe ⟨κ.1, AutomorphicRepresentationsGL.Loc.KA_le_G1 AutomorphicRepresentationsGL.heckeAbs κ.2⟩] at this
  exact this
theorem adm {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} (descentField1 : AutomorphicRepresentationsGL.Cen π.1 0) (du : Bool) (T : Submodule ℂ (LeviMaximalCompact₅ E n → ℂ)) [FiniteDimensional ℂ T] :
    ∃ W : Submodule ℂ (L1 E n → ℂ), FiniteDimensional ℂ W ∧ ∀ φ ∈ σd π du,
      (∀ a, (fun κ : LeviMaximalCompact₅ E n => φ (a * κ.1)) ∈ T) → φ ∈ W := by
  cases du
  · exact exists_finiteDimensional_of_compactType descentField1 T
  · obtain ⟨W, h1, h2⟩ := exists_finiteDimensional_of_compactType descentField1 (T.map (LinearMap.funLeft ℂ ℂ (stK (E := E) (n := n))))
    refine ⟨W.map (LinearMap.funLeft ℂ ℂ conjugateDualInvolution), inferInstance, fun φ hφ hT => ?_⟩
    refine ⟨φ ∘ conjugateDualInvolution, h2 _ hφ fun a => ⟨_, hT (conjugateDualInvolution a), funext fun κ => ?_⟩, funext fun g => ?_⟩
    · show φ (conjugateDualInvolution a * conjugateDualInvolution κ.1) = φ (conjugateDualInvolution (a * κ.1))
      rw [map_mul]
    · show φ (conjugateDualInvolution (conjugateDualInvolution g)) = φ g
      rw [conjugateDualInvolution_involutive]
theorem σd_ext {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} (descentField1 : AutomorphicRepresentationsGL.Cen π.1 0) {du : Bool} {c} (hc : c ∈ σd π du) :
    ∃ ψ ∈ π.1, ∀ a : LA E n, c (AutomorphicRepresentationsGL.pj a) = ψ (if du then stA a else a) := by
  cases du
  · obtain ⟨ψ, hψ, rfl⟩ := hc
    exact ⟨ψ, hψ, fun a => apply_pj_of_central descentField1 hψ a⟩
  · obtain ⟨ψ, hψ, e⟩ := hc
    refine ⟨ψ, hψ, fun a => ?_⟩
    have e' : ∀ g : L1 E n, c g = ψ (conjugateDualInvolution g).1 := fun g => by
      have := congrFun e (conjugateDualInvolution g)
      rw [LinearMap.funLeft_apply, conjugateDualInvolution_involutive] at this
      exact this.symm
    have e2 : stA (AutomorphicRepresentationsGL.pj a).1 = AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (AutomorphicRepresentationsGL.tG a)) * stA a := by
      show stA (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (-AutomorphicRepresentationsGL.tG a)) * a) = _
      rw [CuspidalAdmissibility.leviInvolution_mul]
      congr 1
      exact (CuspidalAdmissibility.leviInvolution_leviCentral _).trans (by rw [neg_neg]; rfl)
    have := descentField1 ψ hψ (AutomorphicRepresentationsGL.tG a) (stA a)
    rw [zero_mul, Complex.exp_zero, one_mul] at this
    rw [e', conjugateDualInvolution_val, e2, this]
    rfl
end UnitaryWhittaker.ConjugateDualRepresentation
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.Lw
open SymplecticTransfer UnitaryLift EisensteinContinuation.L UnitaryWhittaker.SiegelLeviData UnitaryWhittaker.SiegelBruhatDecomposition
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG AdelicMaximalCompact₂)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {π : AutomorphicRepresentationsGL.Cusp E (Fin n)}
abbrev AdelicUnipotentRadical₅ (E : Type) [Field E] [NumberField E] [IsCMField E] {n : ℕ} (w : EvenUnitaryIndex n → ℤ) : Subgroup (AdelicUnitaryNN E n) :=
  unitaryUnipotentRadical (EvenFormMatrix n (AdeleRingProduct E)) w
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem zf {w w' : EvenUnitaryIndex n → ℤ} (hle : AdelicUnipotentRadical₅ E w ≤ AdelicUnipotentRadical₅ E w')
    (hn : ∀ x ∈ AdelicUnipotentRadical₅ E w', ∀ u ∈ AdelicUnipotentRadical₅ E w, x⁻¹ * u * x ∈ AdelicUnipotentRadical₅ E w) {ν F ν' F'}
    (q : IsQ (ΓH E n) (AdelicUnipotentRadical₅ E w) ν F) (q' : IsQ (ΓH E n) (AdelicUnipotentRadical₅ E w') ν' F') {D : AdelicUnitaryNN E n → ℂ}
    (c : Continuous D) (hD : ∀ γ ∈ ΓH E n, γ ∈ AdelicUnipotentRadical₅ E w' → ∀ g, D (γ * g) = D g)
    (h0 : ∀ y, ∫ e in F, D (e.1 * y) ∂ν = 0) (g) : ∫ z in F', D (z.1 * g) ∂ν' = 0 := by
  have := locallyCompactSpace_closed_subgroup (H := (AdelicUnipotentRadical₅ E w).subgroupOf (AdelicUnipotentRadical₅ E w')) ((isClosed_unipotentRadical w).preimage continuous_subtype_val)
  let φ : AdelicUnipotentRadical₅ E w ≃ₜ* (AdelicUnipotentRadical₅ E w).subgroupOf (AdelicUnipotentRadical₅ E w') :=
    { (Subgroup.subgroupOfEquivOfLe hle).symm with
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  have := q'.1
  have cc : Continuous fun z : AdelicUnipotentRadical₅ E w' => D (z.1 * g) := by fun_prop
  have := q.1
  have q2 : IsQ ((ΓH E n).subgroupOf (AdelicUnipotentRadical₅ E w')) ((AdelicUnipotentRadical₅ E w).subgroupOf (AdelicUnipotentRadical₅ E w'))
      (ν.map φ.toHomeomorph) (φ.toHomeomorph '' F) := by
    obtain ⟨K, hK, hE⟩ := q.2.2.2
    refine ⟨φ.isHaarMeasure_map ν, q.2.1.image_of_equiv φ.toHomeomorph.toEquiv ?_
      ⟨fun γ => ⟨φ.symm γ.1, γ.2⟩, fun γ => ⟨φ γ.1, γ.2⟩, fun γ => rfl, fun γ => rfl⟩ (fun γ u => rfl), ?_,
      φ '' K, hK.image φ.continuous, Set.image_mono hE⟩
    · exact (MeasurePreserving.symm φ.toHomeomorph.toMeasurableEquiv
        ⟨φ.toHomeomorph.measurable, rfl⟩).quasiMeasurePreserving
    · rw [φ.toHomeomorph.measurableEmbedding.map_apply, φ.toHomeomorph.injective.preimage_image, q.2.2.1]
  refine zero_fd q'.2.1 q2 (fun δ _ u => ⟨fun h => ?_, fun h => ?_⟩)
    cc.measurable (fun δ h z => by simpa [mul_assoc] using hD _ h δ.2 _) (q'.integrableOn cc) fun y => ?_
  · simpa [Subgroup.mem_subgroupOf] using hn _ (inv_mem δ.2) _ h
  · simpa [mul_assoc, Subgroup.mem_subgroupOf] using hn _ δ.2 _ h
  · rw [φ.toHomeomorph.measurableEmbedding.setIntegral_map, φ.toHomeomorph.injective.preimage_image,
      ← h0 (y.1 * g)]
    exact integral_congr_ae (.of_forall fun e => congrArg D (mul_assoc _ _ _))
instance Rc_LC (c : Fin n) : LocallyCompactSpace (MaximalParabolicRadical₃ (E := E) c) :=
  locallyCompactSpace_closed_subgroup ((ConjugateDualRepresentation.isClosed_radA_levi _).preimage continuous_subtype_val)
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem avg_eq {c : Fin n} {w} (h1 : AdelicUnipotentRadical₅ E w ≤ AdelicUnipotentRadical₅ E (wl (m1 c)))
    (h2 : ∀ r ∈ AutomorphicRepresentationsGL.adelicUnipotentRadical E (Fin n) (m0 c), mA r ∈ AdelicUnipotentRadical₅ E w) {ν F ν' F'} (q : IsQ (ΓH E n) (AdelicUnipotentRadical₅ E w) ν F)
    (q' : IsQ (AutomorphicRepresentationsGL.Γ1 E (Fin n)) (MaximalParabolicRadical₃ c) ν' F') {G : AdelicUnitaryNN E n → ℂ} (cG : Continuous G)
    (hP : ∀ γ ∈ ΓH E n, γ ∈ AdelicUnipotentRadical₅ E (wl (m1 c)) → ∀ g, G (γ * g) = G g)
    (hL : ∀ (δ : GL (Fin n) E) g, G (mA (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n) δ) * g) = G g)
    (hU : ∀ u ∈ SiegelUnipotentRadical n (AdeleRingProduct E), ∀ g, G (u * g) = G g) (g) :
    ∫ z in F, G (z.1 * g) ∂ν = ∫ r in F', G (mA r.1.1 * g) ∂ν' := by
  have := q.1; have := q'.1; have := q.prob; have := q'.prob
  obtain ⟨K, hK, hE⟩ := q.2.2.2
  obtain ⟨K', hK', hE'⟩ := q'.2.2.2
  have cm : Continuous fun r : MaximalParabolicRadical₃ (E := E) c => mA r.1.1 := continuous_adelicSiegelLevi₂.comp (by fun_prop)
  have e1 : ∀ r : MaximalParabolicRadical₃ (E := E) c, ∫ z in F, G (z.1 * (mA r.1.1 * g)) ∂ν = ∫ z in F, G (z.1 * g) ∂ν := fun r => by
    simpa [mul_assoc] using q.integral_mul_right (f := fun z => G (z.1 * g))
      (fun γ hγ u => by simpa [mul_assoc] using hP _ hγ (h1 γ.2) _) ⟨_, h2 _ r.2⟩
  have e2 : ∀ z : AdelicUnipotentRadical₅ E w, ∫ r in F', G (z.1 * (mA r.1.1 * g)) ∂ν' = ∫ r in F', G (mA r.1.1 * g) ∂ν' :=
    fun z => by
    obtain ⟨x, hx, u, hu, e⟩ := dec (h1 z.2)
    have a : tG x ∈ AutomorphicRepresentationsGL.adelicUnipotentRadical E (Fin n) (m0 c) := rad_iff_mem_adelicRadical.1 (by rwa [LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self])
    rw [← q'.integral_mul_right (f := fun r => G (mA r.1.1 * g)) (fun γ hγ u => by
      obtain ⟨δ, hδ⟩ := AutomorphicRepresentationsGL.mem_Γ1.1 hγ
      show G (mA (γ.1.1 * u.1.1) * g) = _
      rw [map_mul, ← hδ, mul_assoc]
      exact hL δ _) ⟨⟨tG x, adelicRadical_mem_normOne a⟩, a⟩]
    refine integral_congr_ae (.of_forall fun r => ?_)
    show G (z.1 * (mA r.1.1 * g)) = G (mA (r.1.1 * tG x) * g)
    have em : mA (tG x) = UnitaryLift.mH x := by rw [mA_eq_mH_jG, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self]
    have ec : r.1.1 * tG x = tG x * r.1.1 := adelicRadical_mul_comm r.2 a
    rw [ec, e, ← hU _ (mH_conj_mem_UH x hu) (mA (tG x * r.1.1) * g), map_mul, em]
    congr 1; group
  have sw := integral_integral_swap (μ := ν.restrict F) (ν := ν'.restrict F')
    (f := fun z r => G (z.1 * (mA r.1.1 * g))) (by
      rw [Measure.prod_restrict]
      exact ((show Continuous fun p : AdelicUnipotentRadical₅ E w × MaximalParabolicRadical₃ (E := E) c => G (p.1.1 * (mA p.2.1.1 * g)) from
        cG.comp ((continuous_subtype_val.comp continuous_fst).mul ((cm.comp continuous_snd).mul
          continuous_const))).continuousOn.integrableOn_compact (hK.prod hK')).mono_set (Set.prod_mono hE hE'))
  simpa [e1, e2] using sw.symm
instance FirstCountable_adelicUnitaryNN : FirstCountableTopology (AdelicUnitaryNN E n) :=
  TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _
theorem continuous_cP (S : Setup π) {φ : AdelicUnitaryNN E n → ℂ} (hφ : Continuous φ) : Continuous (siegelConstantTerm S φ) :=
  ConstantTermBlocks.SymplecticTransfer.IsQ.cont (S.q ⟨n, S.hn, le_rfl⟩) (f := fun y u => φ (u.1 * y))
    (hφ.comp ((continuous_subtype_val.comp continuous_snd).mul continuous_fst))
theorem cP_mul_left_of_mem_UH (S : Setup π) {φ : AdelicUnitaryNN E n → ℂ} (hφ : ∀ γ ∈ ΓH E n, ∀ x, φ (γ * x) = φ x) {u : AdelicUnitaryNN E n}
    (hu : u ∈ SiegelUnipotentRadical n (AdeleRingProduct E)) (g : AdelicUnitaryNN E n) : siegelConstantTerm S φ (u * g) = siegelConstantTerm S φ g := by
  simpa [SiegelLeviData.siegelConstantTerm, mul_assoc] using ConstantTermBlocks.SymplecticTransfer.IsQ.right (S.q ⟨n, S.hn, le_rfl⟩) (f := fun z => φ (z * g))
    (fun γ a b u => by simpa [mul_assoc] using hφ γ a _) hu
theorem cP_mul_left_of_rational_mem_RU (S : Setup π) {φ : AdelicUnitaryNN E n → ℂ} (hφ : ∀ γ ∈ ΓH E n, ∀ x, φ (γ * x) = φ x) {c : Fin n} {γ : AdelicUnitaryNN E n}
    (h1 : γ ∈ ΓH E n) (h2 : γ ∈ AdelicUnipotentRadical₅ E (wl (m1 c))) (g : AdelicUnitaryNN E n) : siegelConstantTerm S φ (γ * g) = siegelConstantTerm S φ g := by
  obtain ⟨p, rfl⟩ := mem_ΓH.1 h1
  obtain ⟨a, -, ha⟩ := siegelParabolicOverRing_levi_decomposition (rationalEmbedding_mem_siegelParabolic_iff.1 (mem_siegelParabolicOverRing_of_mem_radical h2))
  have e : iH p = mA (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n) a) * iH ((UnitaryLift.mH a)⁻¹ * p) := by
    rw [map_mul, map_inv, rationalEmbedding_siegelLevi, mA_eq_mH_jG, LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map, mul_inv_cancel_left]
  rw [e, mul_assoc, cP_mA_rational_mul S hφ, cP_mul_left_of_mem_UH S hφ (iH_rad ha)]
theorem wl_m1_le_of_wtB_le (c : Fin n) (a b : EvenUnitaryIndex n) (h : wtB n a ≤ wtB n b) : wl (m1 c) a ≤ wl (m1 c) b := by
  rcases a with a | a <;> rcases b with b | b <;> have := a.2 <;> have := b.2 <;>
    simp only [wtB, wl, m1, m0, Sum.elim_inl, Sum.elim_inr, Fin.le_def] at h ⊢ <;> split_ifs <;> omega
theorem Q_le (c : Fin n) : AdelicUnipotentRadical₅ E (maximalParabolicWeight n (c + 1)) ≤ AdelicUnipotentRadical₅ E (wl (m1 c)) := fun g hg =>
  mem_unipotentRadical_iff_rad.2 (EisensteinContinuation.L.UnipotentRadical.mono' (mem_unipotentRadical_iff_rad.1 hg) (by
    rintro (a | a) (b | b) h <;> simp only [maximalParabolicWeight, wl, m1, m0, Sum.elim_inl, Sum.elim_inr, Fin.le_def] at h ⊢ <;>
      split_ifs at h ⊢ <;> omega))
theorem mA_mem_maximalParabolic_radical {c : Fin n} {r : LA E n} (hr : r ∈ AutomorphicRepresentationsGL.adelicUnipotentRadical E (Fin n) (m0 c)) : mA r ∈ AdelicUnipotentRadical₅ E (maximalParabolicWeight n (c + 1)) :=
  mem_unipotentRadical_iff_rad.2 (EisensteinContinuation.L.UnipotentRadical.mono' (mem_unipotentRadical_iff_rad.1 (adelicSiegelLevi_mem_radical_iff.2 hr)) (by
    rintro (a | a) (b | b) h <;> simp only [maximalParabolicWeight, wl, m0, Sum.elim_inl, Sum.elim_inr, Fin.le_def] at h ⊢ <;>
      split_ifs at h ⊢ <;> omega))
theorem up_of {c : Fin n} {x : AdelicUnitaryNN E n} (hx : x ∈ AdelicUnipotentRadical₅ E (wl (m1 c))) : Up (unitaryDatumH E n).wt x := fun a b h => by
  have e := mem_unipotentRadical_iff_rad.1 hx a b (wl_m1_le_of_wtB_le c a b h.le)
  refine e.trans (one_apply_ne fun e' => ?_)
  subst e'
  exact lt_irrefl _ h
theorem conj_mem_maximalParabolic_radical {c : Fin n} {j : ℕ} (hj : j ≤ n) {x u : AdelicUnitaryNN E n} (hx : x ∈ AdelicUnipotentRadical₅ E (wl (m1 c))) (hu : u ∈ AdelicUnipotentRadical₅ E (maximalParabolicWeight n j)) :
    x⁻¹ * u * x ∈ AdelicUnipotentRadical₅ E (maximalParabolicWeight n j) := by
  let _ : LinearOrder (EvenUnitaryIndex n) := LinearOrder.lift' (Fintype.equivFin (EvenUnitaryIndex n)) (Fintype.equivFin _).injective
  have := UnitaryCuspidalDecay.conj_rad (unitaryDatumH E n) (j := j) hj (up_of hx) (Z := u.1) (by
    rw [unitaryDatumH_wQ n j hj]; exact mem_unipotentRadical_iff_rad.1 hu)
  rw [unitaryDatumH_wQ n j hj] at this
  exact mem_unipotentRadical_iff_rad.2 this
theorem exists_q2 (hM : StMeas (unitaryDatumH E n)) (c : Fin n) :
    ∃ ν F, IsQ (ΓH E n) (AdelicUnipotentRadical₅ E (wl (m1 c))) ν F := by
  refine (hM.2.2.2.2 (wl (m1 c)) (fun i => ?_) (wl_m1_le_of_wtB_le c)).1
  rcases i with i | i <;> simp [unitaryDatumH, wl]
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem constantTerm_cuspidal_on_levi (hM : StMeas (unitaryDatumH E n)) (S : Setup π) {ψ : AdelicUnitaryNN E n → ℂ} (cψ : Continuous ψ)
    (hψ : ∀ γ ∈ ΓH E n, ∀ x, ψ (γ * x) = ψ x) {c : Fin n} (hj : (c : ℕ) + 1 ≤ n) {ν1 F1}
    (q1 : IsQ (ΓH E n) (AdelicUnipotentRadical₅ E (maximalParabolicWeight n (c + 1))) ν1 F1)
    (h0 : ∀ y, ∫ e in F1, ψ (e.1 * y) ∂ν1 = 0) {ν' F'} (q' : IsQ (AutomorphicRepresentationsGL.Γ1 E (Fin n)) (MaximalParabolicRadical₃ c) ν' F') (g) :
    ∫ r in F', siegelConstantTerm S ψ (mA r.1.1 * g) ∂ν' = 0 := by
  have a1 := continuous_cP S cψ
  have q := S.q ⟨n, S.hn, le_rfl⟩
  obtain ⟨ν2, F2, q2⟩ := exists_q2 hM c
  have z1 := zf (Q_le c) (fun x hx u hu => conj_mem_maximalParabolic_radical hj hx hu) q1 q2 cψ (fun γ a b => hψ γ a) h0 g
  have z2 := zf (w := maximalParabolicWeight n n) (U_le c) (fun x hx u hu => conj_mem_maximalParabolic_radical le_rfl hx hu) q q2 (D := fun g => ψ g - siegelConstantTerm S ψ g)
    (cψ.sub a1) (fun γ a b g => by simp only [hψ γ a, cP_mul_left_of_rational_mem_RU S hψ a b]) (fun y => by
      have := q.prob
      rw [integral_sub (q.integrableOn (by fun_prop)) (q.integrableOn (by fun_prop))]
      have e : ∀ u : unitaryUnipotentRadical (EvenFormMatrix n (AdeleRingProduct E)) (maximalParabolicWeight n n), SiegelLeviData.siegelConstantTerm S ψ (u.1 * y) = SiegelLeviData.siegelConstantTerm S ψ y := fun u => cP_mul_left_of_mem_UH S hψ u.2 y
      simp only [e, integral_const]
      simp [SiegelLeviData.siegelConstantTerm]) g
  rw [integral_sub (q2.integrableOn (by fun_prop)) (q2.integrableOn (by fun_prop)), z1, zero_sub, neg_eq_zero,
    avg_eq le_rfl (fun r hr => ?_) q2 q' a1 (fun γ a b => cP_mul_left_of_rational_mem_RU S hψ a b) (fun δ g => cP_mA_rational_mul S hψ δ g)
      (fun u hu g => cP_mul_left_of_mem_UH S hψ hu g)] at z2
  · exact z2
  · exact Q_le c (mA_mem_maximalParabolic_radical hr)
end UnitaryWhittaker.Lw
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.ConjugateDualRepresentation
open SymplecticTransfer UnitaryLift SiegelLeviData
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG AdelicMaximalCompact₂ eC eV eR jG_tG_eq_self tG_jG_eq_self mem_adelicMaximalCompact_iff)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} {f : AdelicUnitaryNN E n → ℂ}
theorem T_cont (hf : Continuous f) {τ} (h : τ ∈ 𝒯 f) : Continuous τ := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨p, rfl⟩ := h
    exact hf.comp ((continuous_const.mul continuous_subtype_val).mul continuous_const)
  | zero => exact continuous_zero
  | add _ _ _ _ a b => exact a.add b
  | smul z _ _ a => exact a.const_smul z
theorem resM_mA_mul {Φ : AdelicUnitaryNN E n → ℂ} (hn : 1 ≤ n)
    (h5 : ∀ t x, Φ (siegelSplitCentreElement t * x) = (Real.exp ((n : ℝ) / 2 * t) : ℝ) * Φ x) (a : LA E n) (x : AdelicUnitaryNN E n) :
    restrictToSiegelLevi Φ (mA a * x) = ((adL a ^ ((n : ℝ) / 2) : ℝ) : ℂ) • rt (AutomorphicRepresentationsGL.pj a) (restrictToSiegelLevi Φ x) := funext fun b => by
  set t := AutomorphicRepresentationsGL.tG a with ht
  have e : b.1 * a = CuspidalAdmissibility.realScalarLeviElement n t * (b * AutomorphicRepresentationsGL.pj a).1 := by
    conv_lhs => rw [← AutomorphicRepresentationsGL.adelicScalar_mul_normOneProj a]
    rw [← mul_assoc, ← AutomorphicRepresentationsGL.adelicScalar_comm, mul_assoc]; rfl
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hf0 : (Module.finrank ℚ E : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  have h1 := h5 (t * (n * Module.finrank ℚ E)) (mA (b * AutomorphicRepresentationsGL.pj a).1 * x)
  rw [CuspidalAdmissibility.zH_eq_mA_zL, mul_div_cancel_right₀ _ (mul_ne_zero hn0 hf0)] at h1
  have h2 : adL a ^ ((n : ℝ) / 2) = Real.exp ((n : ℝ) / 2 * (t * (n * Module.finrank ℚ E))) := by
    have := AutomorphicRepresentationsGL.exp_logNormDet a
    rw [Fintype.card_fin, CuspidalAdmissibility.degree_eq_finrank_rat] at this
    rw [adL, ← this, ← Real.exp_mul]
    congr 1; ring
  simp only [restrictToSiegelLevi, rt, Pi.smul_apply, smul_eq_mul]
  rw [h2, ← h1, ← mul_assoc, ← map_mul, e, map_mul, mul_assoc]
theorem rn_U {Φ : AdelicUnitaryNN E n → ℂ} (h3 : ∀ u ∈ SiegelUnipotentRadical n (AdeleRingProduct E), ∀ x, Φ (u * x) = Φ x) {v} (hv : v ∈ SiegelUnipotentRadical n (AdeleRingProduct E)) (x : AdelicUnitaryNN E n) :
    restrictToSiegelLevi Φ (v * x) = restrictToSiegelLevi Φ x := funext fun b => by
  have := h3 _ (Hh.mA_conj_mem_UH b.1 hv) (mA b.1 * x)
  simp only [restrictToSiegelLevi]
  rw [← this]
  congr 1
  group
def aQ (q : Hh.AdelicSiegelParabolic E n) : LA E n := tG (Hh.lQ q)
theorem continuous_aQ : Continuous (aQ : Hh.AdelicSiegelParabolic E n → LA E n) := Hh.continuous_toLevi₂.comp Hh.continuous_siegelLeviProjection
theorem exists_eq_mA_aQ_mul (q : Hh.AdelicSiegelParabolic E n) : ∃ v ∈ SiegelUnipotentRadical n (AdeleRingProduct E), q.1 = mA (aQ q) * v := by
  obtain ⟨a, u, hu, e⟩ := Hh.par q.2
  have : aQ q = a := by
    obtain ⟨B, hB⟩ := Hh.mat_mA_mul_eq_fromBlocks a hu
    have : Hh.lQ q = jG a := Units.ext (by
      show (UnitaryLift.mat q.1).toBlocks₁₁ = _
      rw [e, hB]; rfl)
    rw [aQ, this, tG_jG_eq_self]
  exact ⟨u, hu, this ▸ e⟩
theorem build (hI : HasIwasawaDecomposition₂ (unitaryDatumH E n)) (hn : 1 ≤ n) (descentField1 : AutomorphicRepresentationsGL.Cen π.1 0) (hfin : AutomorphicRepresentationsGL.IsRightTranslationFinite (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n)) f)
    (hfc : Continuous f) {du : Bool} (hσ : ∀ c ∈ σd π du, Continuous c)
    {Φ : AdelicUnitaryNN E n → ℂ} (hΦ : Φ ∈ 𝒢 f) (h3 : ∀ u ∈ SiegelUnipotentRadical n (AdeleRingProduct E), ∀ x, Φ (u * x) = Φ x)
    (h5 : ∀ t x, Φ (siegelSplitCentreElement t * x) = (Real.exp ((n : ℝ) / 2 * t) : ℝ) * Φ x)
    (G : Submodule ℂ ((L1 E n → ℂ) × (L1 E n → ℂ))) (g0 : ∀ u, (0, u) ∈ G → u = 0)
    (gr : ∀ c u a, (c, u) ∈ G → (rt a c, rt a u) ∈ G) (gs : ∀ c u, (c, u) ∈ G → u ∈ σd π du)
    (ex' : ∀ k : AdelicMaximalCompactH E n, ∃ u, (restrictToSiegelLevi Φ k.1, u) ∈ G) : ∃ w ∈ 𝒲 π f du, ∀ x, (restrictToSiegelLevi Φ x, restrictToSiegelLevi w x) ∈ G := by
  have all : ∀ x, ∃ u, (restrictToSiegelLevi Φ x, u) ∈ G := fun x => by
    obtain ⟨a, v, hv, k, hk, rfl⟩ := Hh.exists_siegel_iwasawa_decomposition hI x
    obtain ⟨u, hu⟩ := ex' ⟨k, hk⟩
    rw [mul_assoc, resM_mA_mul hn h5, rn_U h3 hv]
    exact ⟨_, G.smul_mem _ (gr _ _ _ hu)⟩
  choose u hu using all
  have uq : ∀ x v, (restrictToSiegelLevi Φ x, v) ∈ G → u x = v := fun x v hv =>
    sub_eq_zero.1 (g0 _ (by simpa using G.sub_mem (hu x) hv))
  have lin : ∀ {ι : Type} (s : Finset ι) (c : ι → ℂ) (y : ι → AdelicUnitaryNN E n) x,
      restrictToSiegelLevi Φ x = ∑ i ∈ s, c i • restrictToSiegelLevi Φ (y i) → u x = ∑ i ∈ s, c i • u (y i) := fun s c y x e => uq _ _ (by
    have := G.sum_mem (t := s) fun i _ => G.smul_mem (c i) (hu (y i))
    convert this using 1
    exact Prod.ext (by simpa [Prod.fst_sum] using e) (by simp [Prod.snd_sum]))
  have um : ∀ a x, u (mA a * x) = ((adL a ^ ((n : ℝ) / 2) : ℝ) : ℂ) • rt (AutomorphicRepresentationsGL.pj a) (u x) := fun a x =>
    uq _ _ (by rw [resM_mA_mul hn h5]; exact G.smul_mem _ (gr _ _ _ (hu x)))
  set w : AdelicUnitaryNN E n → ℂ := fun x => u x 1 with hw
  have wm : ∀ a x, w (mA a * x) = ((adL a ^ ((n : ℝ) / 2) : ℝ) : ℂ) * u x (AutomorphicRepresentationsGL.pj a) := fun a x => by
    simp [hw, um, rt]
  have wr : ∀ x, restrictToSiegelLevi w x = u x := fun x => funext fun b => by
    rw [restrictToSiegelLevi, wm, AutomorphicRepresentationsGL.normOneProj_coe, show adL b.1 = 1 from AutomorphicRepresentationsGL.mem_normOneSubgroup.1 b.2]
    simp
  have wn : ∀ v ∈ SiegelUnipotentRadical n (AdeleRingProduct E), ∀ x, w (v * x) = w x := fun v hv x => by
    simp only [hw, uq (v * x) (u x) (by rw [rn_U h3 hv]; exact hu x)]
  obtain ⟨k, τ, c, h1, h2⟩ := UnitaryHeckeSmoothing.compactTranslateSpan_lagrange_interpolation hfin
  have xp : ∀ (x : AdelicUnitaryNN E n) (κ : AdelicMaximalCompactH E n), restrictToSiegelLevi Φ (x * κ.1) =
      ∑ p ∈ Finset.univ.sigma fun j => (c j).support, (c p.1 p.2 * τ p.1 κ) • restrictToSiegelLevi Φ (x * p.2.1) := fun x κ =>
    funext fun a => by
      have := congrFun (h2 _ (hΦ.2 (mA a.1 * x))) κ
      simp only [onK, UnitaryHeckeSmoothing.onK, mul_assoc] at this
      simp only [restrictToSiegelLevi, this, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sigma, Finsupp.sum,
        Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have ux : ∀ x κ, u (x * (κ : AdelicMaximalCompactH E n).1) =
      ∑ p ∈ Finset.univ.sigma fun j => (c j).support, (c p.1 p.2 * τ p.1 κ) • u (x * p.2.1) := fun x κ =>
    lin _ _ _ _ (xp x κ)
  have we : HasCompactTypeInTranslateSpan f w := fun x => by
    have : onK w x = ∑ j, ((c j).sum fun k' a => a * w (x * k'.1)) • τ j := funext fun κ => by
      simp only [onK, hw, ux x κ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sigma, Finsupp.sum,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [this]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (h1 j)
  have wc : Continuous w := by
    refine E4.continuous_of_continuous_mul_compact (P := (Hh.AdelicSiegelParabolic E n : Set (AdelicUnitaryNN E n))) (K := (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n))) Hh.isClosed_adelicSiegelParabolic hI.1 (fun g => ?_) ?_
    · obtain ⟨a, v, hv, k', hk, rfl⟩ := Hh.exists_siegel_iwasawa_decomposition hI g
      exact ⟨k', hk, by rw [mul_inv_cancel_right]; exact Hh.P_mem a hv⟩
    have cτ : ∀ j, Continuous (τ j) := fun j => T_cont hfc (h1 j)
    refine Continuous.congr (f := fun q : Set.Elem (Hh.AdelicSiegelParabolic E n : Set (AdelicUnitaryNN E n)) × Set.Elem (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n)) =>
      ((adL (aQ q.1) ^ ((n : ℝ) / 2) : ℝ) : ℂ) * ∑ p ∈ Finset.univ.sigma fun j => (c j).support,
        (c p.1 p.2 * τ p.1 q.2) * u (1 * p.2.1) (AutomorphicRepresentationsGL.pj (aQ q.1))) ?_ fun q => ?_
    · have c1 : Continuous fun q : Set.Elem (Hh.AdelicSiegelParabolic E n : Set (AdelicUnitaryNN E n)) × Set.Elem (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n)) => aQ q.1 :=
        continuous_aQ.comp continuous_fst
      refine (Complex.continuous_ofReal.comp ((UnitaryHeckeSmoothing.continuous_absDet₂.comp c1).rpow_const fun q =>
        .inl (UnitaryHeckeSmoothing.absDet_pos₂ _).ne')).mul (continuous_finsetSum _ fun p _ => ?_)
      exact (continuous_const.mul ((cτ p.1).comp continuous_snd)).mul
        ((hσ _ (gs _ _ (hu _))).comp (AutomorphicRepresentationsGL.continuous_normOneProj.comp c1))
    · obtain ⟨v, hv, e⟩ := exists_eq_mA_aQ_mul q.1
      have e0 : restrictToSiegelLevi Φ (v * q.2.1) = restrictToSiegelLevi Φ (1 * q.2.1) := by rw [rn_U h3 hv, one_mul]
      have e1 : u (v * q.2.1) = u (1 * q.2.1) := uq _ _ (e0 ▸ hu _)
      show _ = w (q.1.1 * q.2.1)
      rw [e, mul_assoc, wm, e1, ux 1 q.2]
      simp [Finset.sum_apply]
  refine ⟨w, Submodule.subset_span ⟨⟨wc, UnitaryHeckeSmoothing.levelThetaFixedPoints_fd hfin we, wn, fun x => ?_⟩, we⟩, fun x => wr x ▸ hu x⟩
  obtain ⟨ψ, hψ, e⟩ := σd_ext descentField1 (gs _ _ (hu x))
  exact ⟨ψ, hψ, fun a => by rw [wm, e]⟩
end UnitaryWhittaker.ConjugateDualRepresentation
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.ConjugateDualRepresentation
open SymplecticTransfer UnitaryLift SiegelLeviData EisensteinContinuation.D
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG AdelicMaximalCompact₂ eC eV eR jG_tG_eq_self tG_jG_eq_self mem_adelicMaximalCompact_iff)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} {f : AdelicUnitaryNN E n → ℂ}
abbrev LeviL2Classes (S : Setup π) := ContinuousInvariantL2 (AutomorphicRepresentationsGL.Γ1 E (Fin n)) S.μL S.DL
theorem right_inv (S : Setup π) : S.μL.IsMulRightInvariant :=
  have := S.haarL
  WhittakerFunctionals.right_of_lattice S.μL S.fdL ((LocalHarmonicAnalysis.reductionTheoryStatement_numberField E n) S.μL S.DL S.haarL S.fdL).1
def ComponentProjectionGraph (S : Setup π) (σ σ' : Submodule ℂ (L1 E n → ℂ)) (h : σ ⊔ σ' ≤ LeviL2Classes S) :
    Submodule ℂ ((L1 E n → ℂ) × (L1 E n → ℂ)) where
  carrier := {p | p.1 ∈ LeviL2Classes S ∧ p.2 ∈ σ ∧ ∃ u' ∈ σ', ∀ χ ∈ σ ⊔ σ', innerProductOn S.μL S.DL (p.1 - (p.2 + u')) χ = 0}
  zero_mem' := ⟨zero_mem _, zero_mem _, 0, zero_mem _, fun χ _ => by simp [innerProductOn]⟩
  add_mem' := by
    rintro a b ⟨a1, a2, u, a3, a4⟩ ⟨b1, b2, v, b3, b4⟩
    have := S.haarL
    have := right_inv S
    refine ⟨add_mem a1 b1, add_mem a2 b2, u + v, add_mem a3 b3, fun χ hχ => ?_⟩
    have := innerProductOn_add_left (sub_mem a1 (h (Submodule.add_mem_sup a2 a3))).2.2
      (sub_mem b1 (h (Submodule.add_mem_sup b2 b3))).2.2 (h hχ).2.2
    rw [a4 χ hχ, b4 χ hχ, add_zero] at this
    rw [← this]; congr 1; simp only [Prod.fst_add, Prod.snd_add]; abel
  smul_mem' := by
    rintro c a ⟨a1, a2, u, a3, a4⟩
    have := S.haarL
    have := right_inv S
    refine ⟨Submodule.smul_mem _ c a1, Submodule.smul_mem _ c a2, c • u, Submodule.smul_mem _ c a3, fun χ hχ => ?_⟩
    have := innerProductOn_smul_left (μ := S.μL) (D := S.DL) c (a.1 - (a.2 + u)) χ
    rw [a4 χ hχ, mul_zero] at this
    rw [← this]; congr 1; simp [smul_sub]
theorem build_Gr (hI : HasIwasawaDecomposition₂ (unitaryDatumH E n)) (hn : 1 ≤ n) (S : Setup π) (hfin : AutomorphicRepresentationsGL.IsRightTranslationFinite (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n)) f)
    (hfc : Continuous f) {du : Bool} {σ' : Submodule ℂ (L1 E n → ℂ)}
    (h : σd π du ⊔ σ' ≤ LeviL2Classes S) (r : IsRightInvariantSpace (σd π du)) (r' : IsRightInvariantSpace σ') (hd : σd π du ⊓ σ' = ⊥) {Φ : AdelicUnitaryNN E n → ℂ} (hΦ : Φ ∈ 𝒢 f)
    (h3 : ∀ u ∈ SiegelUnipotentRadical n (AdeleRingProduct E), ∀ x, Φ (u * x) = Φ x)
    (h5 : ∀ t x, Φ (siegelSplitCentreElement t * x) = (Real.exp ((n : ℝ) / 2 * t) : ℝ) * Φ x)
    (hc : ∀ x, restrictToSiegelLevi Φ x ∈ LeviL2Classes S)
    (pr : ∀ k : AdelicMaximalCompactH E n, ∃ u ∈ σd π du ⊔ σ', ∀ χ ∈ σd π du ⊔ σ', innerProductOn S.μL S.DL (restrictToSiegelLevi Φ k.1 - u) χ = 0) :
    (∀ u, (0, u) ∈ ComponentProjectionGraph S (σd π du) σ' h → u = 0) ∧ ∃ w ∈ 𝒲 π f du, ∀ x, (restrictToSiegelLevi Φ x, restrictToSiegelLevi w x) ∈ ComponentProjectionGraph S (σd π du) σ' h := by
  have := S.haarL
  have := right_inv S
  have g0 : ∀ u, (0, u) ∈ ComponentProjectionGraph S (σd π du) σ' h → u = 0 := by
    rintro u ⟨-, a2, v, a3, a4⟩
    have m := neg_mem (Submodule.add_mem_sup a2 a3)
    have := eq_zero_of_innerProductOn_self_eq_zero S.fdL (h m) (by simpa using a4 _ m)
    have e : u = -v := eq_neg_of_add_eq_zero_left (neg_eq_zero.1 this)
    have : u ∈ σd π du ⊓ σ' := ⟨a2, e ▸ neg_mem a3⟩
    simpa [hd] using this
  refine ⟨g0, build hI hn S.cen hfin hfc (fun c hc' => (h (Submodule.mem_sup_left hc')).1) hΦ h3 h5 _ g0 ?_
    (fun c u a => a.2.1) fun k => ?_⟩
  · rintro c u a ⟨a1, a2, v, a3, a4⟩
    refine ⟨rightTranslation_mem_continuousL2 S.fdL a1 a, r a _ a2, rt a v, r' a _ a3, fun χ hχ => ?_⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hχ
    have m := Submodule.add_mem_sup (r a⁻¹ _ hx) (r' a⁻¹ _ hy)
    have := innerProductOn_rightTranslation S.fdL (sub_mem a1 (h (Submodule.add_mem_sup a2 a3))) (h m) a
    rw [a4 _ m] at this
    rw [← this]; congr 1; funext g; simp [rt]
  · obtain ⟨u, hu, e⟩ := pr k
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hu
    exact ⟨x, hc _, hx, y, hy, e⟩
end UnitaryWhittaker.ConjugateDualRepresentation
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.ConjugateDualRepresentation
open SymplecticTransfer UnitaryLift SiegelLeviData EisensteinContinuation.D
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG AdelicMaximalCompact₂ eC eV eR jG_tG_eq_self tG_jG_eq_self mem_adelicMaximalCompact_iff)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} {f : AdelicUnitaryNN E n → ℂ}
def RestrictToLeviCompact (k : AdelicMaximalCompactH E n) : (AdelicMaximalCompactH E n → ℂ) →ₗ[ℂ] (LeviMaximalCompact₅ E n → ℂ) :=
  LinearMap.funLeft ℂ ℂ fun κ : LeviMaximalCompact₅ E n => (⟨mA κ.1.1, CuspidalAdmissibility.mA_mem_adelicMaximalCompact (mem_KL.1 κ.2)⟩ * k : AdelicMaximalCompactH E n)
theorem res_type {Φ : AdelicUnitaryNN E n → ℂ} (he : HasCompactTypeInTranslateSpan f Φ) (k : AdelicMaximalCompactH E n) (a : L1 E n) :
    (fun κ : LeviMaximalCompact₅ E n => restrictToSiegelLevi Φ k.1 (a * κ.1)) ∈ (𝒯 f).map (RestrictToLeviCompact k) :=
  ⟨_, he (mA a.1), funext fun κ => by
    show Φ (mA a.1 * (mA κ.1.1 * k.1)) = Φ (mA (a * κ.1).1 * k.1)
    rw [← mul_assoc, ← map_mul]; rfl⟩
theorem σd_mem (φ) (hφ : φ ∈ π.1) (du : Bool) :
    (fun a : L1 E n => φ (if du then stA a.1 else a.1)) ∈ σd π du := by
  cases du
  · exact ⟨φ, hφ, rfl⟩
  · exact ⟨φ, hφ, funext fun a => by
      show φ a.1 = φ (stA (stA a.1))
      rw [CuspidalAdmissibility.leviInvolution_involutive]⟩
theorem proj (hI : HasIwasawaDecomposition₂ (unitaryDatumH E n)) (hn : 1 ≤ n) (S : Setup π) {du : Bool} (hf : Sec π du f)
    (hW : 𝒲 π f false ⊔ 𝒲 π f true ≤ S.𝒟 f) {Φ : AdelicUnitaryNN E n → ℂ} (hΦ : Φ ∈ S.𝒟 f)
    (h5 : ∀ t x, Φ (siegelSplitCentreElement t * x) = (Real.exp ((n : ℝ) / 2 * t) : ℝ) * Φ x) :
    ∃ w ∈ 𝒲 π f false ⊔ 𝒲 π f true, ∀ x, restrictToSiegelLevi (Φ - w) x ∈ S.𝒵 := by
  have := S.haarL
  have := right_inv S
  have hT := CuspidalAdmissibility.T_fd hf.2.1
  have hT : FiniteDimensional ℂ (𝒯 f) := hT
  have hρ : CuspRep (AutomorphicRepresentationsGL.Γ1 E (Fin n)) (AutomorphicRepresentationsGL.𝒩 E (Fin n)) S.μL S.DL (σd π false) := S.cusp
  have hρ' : CuspRep (AutomorphicRepresentationsGL.Γ1 E (Fin n)) (AutomorphicRepresentationsGL.𝒩 E (Fin n)) S.μL S.DL (σd π true) := star_cusp S.fdL S.cusp
  obtain ⟨p1, p2, p3⟩ := D_props hΦ
  set ρ := σd π false
  set ρ' := σd π true
  have le : ρ ⊔ ρ' ≤ LeviL2Classes S := sup_le (fun φ h => mem_continuousL2_of_mem_cuspidal (hρ.1.1 h)) fun φ h => mem_continuousL2_of_mem_cuspidal (hρ'.1.1 h)
  have pr : ∀ k : AdelicMaximalCompactH E n, ∃ u ∈ ρ ⊔ ρ', ∀ χ ∈ ρ ⊔ ρ', innerProductOn S.μL S.DL (restrictToSiegelLevi Φ k.1 - u) χ = 0 := fun k => by
    obtain ⟨u, hu, e⟩ := proj_abs S.fdL (LeviMaximalCompact₅ E n) hρ.1 hρ'.1 (by
      rintro σ (rfl | rfl) T hTf
      exacts [adm S.cen false T, adm S.cen true T]) (mem_continuousL2_of_mem_cuspidal (p3 k.1).1) _ (res_type p1.2 k)
    exact ⟨u, hu, fun χ hχ => by rw [innerProductOn_conj_symm, e χ hχ, map_zero]⟩
  have main : ∃ w ∈ 𝒲 π f false ⊔ 𝒲 π f true, ∀ x, ∀ χ ∈ ρ ⊔ ρ',
      innerProductOn S.μL S.DL (restrictToSiegelLevi Φ x - restrictToSiegelLevi w x) χ = 0 := by
    have ci : ClosedInv (AutomorphicRepresentationsGL.Γ1 E (Fin n)) (AutomorphicRepresentationsGL.𝒩 E (Fin n)) S.μL S.DL (ρ ⊓ ρ') := ⟨fun φ h => hρ.1.1 h.1,
      fun g φ h => ⟨hρ.1.2.1 g φ h.1, hρ'.1.2.1 g φ h.2⟩, fun φ h a =>
        ⟨hρ.1.2.2 φ h fun e he => (a e he).imp fun _ b => ⟨b.1.1, b.2⟩,
          hρ'.1.2.2 φ h fun e he => (a e he).imp fun _ b => ⟨b.1.2, b.2⟩⟩⟩
    rcases hρ.2.2 _ inf_le_left ci with e | e
    · have le' : ρ' ⊔ ρ ≤ LeviL2Classes S := sup_comm ρ ρ' ▸ le
      obtain ⟨-, w1, a1, a2⟩ := build_Gr hI hn S hf.2.1 hf.1 le hρ.1.2.1 hρ'.1.2.1 e p1 p2 h5
        (fun x => mem_continuousL2_of_mem_cuspidal (p3 x).1) pr
      obtain ⟨g0, w2, b1, b2⟩ := build_Gr hI hn S hf.2.1 hf.1 le' hρ'.1.2.1 hρ.1.2.1 (inf_comm ρ ρ' ▸ e) p1 p2 h5
        (fun x => mem_continuousL2_of_mem_cuspidal (p3 x).1) (sup_comm ρ ρ' ▸ pr)
      refine ⟨w1 + w2, Submodule.add_mem_sup a1 b1, fun x => ?_⟩
      obtain ⟨c1, c2, v, c3, c4⟩ := a2 x
      have m : (restrictToSiegelLevi Φ x, v) ∈ ComponentProjectionGraph S ρ' ρ le' := ⟨c1, c3, _, c2, fun χ hχ => by
        rw [add_comm]; exact c4 χ (sup_comm ρ' ρ ▸ hχ)⟩
      have : restrictToSiegelLevi w2 x = v := sub_eq_zero.1 (g0 _ (by simpa using Submodule.sub_mem _ (b2 x) m))
      rw [resM_add, this]; exact c4
    · have e' : ρ ⊔ ρ' = ρ' ⊔ ⊥ := by rw [sup_bot_eq, sup_eq_right, ← e]; exact inf_le_right
      obtain ⟨-, w2, b1, b2⟩ := build_Gr hI hn S hf.2.1 hf.1 (e' ▸ le) hρ'.1.2.1 (fun g φ h => by
        rw [Submodule.mem_bot] at h ⊢; rw [h]; rfl) (inf_bot_eq _) p1 p2 h5 (fun x => mem_continuousL2_of_mem_cuspidal (p3 x).1) (e' ▸ pr)
      refine ⟨w2, Submodule.mem_sup_right b1, fun x => ?_⟩
      obtain ⟨-, -, v, c3, c4⟩ := b2 x
      rw [(Submodule.mem_bot ℂ).1 c3, add_zero] at c4
      exact e' ▸ c4
  obtain ⟨w, hw, e⟩ := main
  have wD : w ∈ S.𝒟 f := hW hw
  refine ⟨w, hw, fun x => ?_⟩
  obtain ⟨-, -, q⟩ := D_props (sub_mem hΦ wD)
  obtain ⟨q1, q2⟩ := q x
  have k : ∀ χ ∈ ρ ⊔ ρ', innerProductOn S.μL S.DL χ (restrictToSiegelLevi (Φ - w) x) = 0 := fun χ hχ => by
    rw [innerProductOn_conj_symm, resM_sub, e x χ hχ, map_zero]
  refine ⟨q1, q2, fun φ hφ du' => ?_⟩
  cases du'
  · exact k _ (Submodule.mem_sup_left (σd_mem φ hφ false))
  · exact k _ (Submodule.mem_sup_right (σd_mem φ hφ true))
theorem orth (S : Setup π) (hW : 𝒲 π f false ⊔ 𝒲 π f true ≤ S.𝒟 f) :
    ∀ w ∈ 𝒲 π f false ⊔ 𝒲 π f true, ∀ x, ∀ c ∈ S.𝒵, ∫ a in S.DL, restrictToSiegelLevi w x a * starRingEnd ℂ (c a) ∂S.μL = 0 := by
  have := S.haarL
  have := right_inv S
  have key : ∀ w ∈ 𝒲 π f false ⊔ 𝒲 π f true, w ∈ S.𝒟 f ∧
      ∀ x, ∀ c ∈ S.𝒵, innerProductOn S.μL S.DL (restrictToSiegelLevi w x) c = 0 := CuspidalAdmissibility.W_ind
    ⟨zero_mem _, fun x c _ => by simp [innerProductOn, restrictToSiegelLevi]⟩
    (fun a b ⟨a1, a2⟩ ⟨b1, b2⟩ => ⟨add_mem a1 b1, fun x c hc => by
      rw [resM_add, innerProductOn_add_left ((D_props a1).2.2 x).1.2.2.1 ((D_props b1).2.2 x).1.2.2.1 hc.1.2.2.1, a2 x c hc, b2 x c hc,
        add_zero]⟩)
    (fun z a ⟨a1, a2⟩ => ⟨Submodule.smul_mem _ z a1, fun x c hc => by
      rw [resM_smul, innerProductOn_smul_left, a2 x c hc, mul_zero]⟩)
    (fun du w hw he => ⟨hW (by
      cases du
      · exact Submodule.mem_sup_left (Submodule.subset_span ⟨hw, he⟩)
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨hw, he⟩)), fun x c hc => by
      obtain ⟨φ, hφ, e⟩ := hw.2.2.2 x
      have := hc.2.2 φ hφ du
      rw [← this]
      refine integral_congr_ae (.of_forall fun a => ?_)
      show w (mA a.1 * x) * _ = _
      rw [e, show adL a.1 = 1 from AutomorphicRepresentationsGL.mem_normOneSubgroup.1 a.2]
      simp⟩)
  exact fun w hw => (key w hw).2
end UnitaryWhittaker.ConjugateDualRepresentation
namespace UnitaryWhittaker
theorem leviRestrictionOrthogonal_holds : LeviRestrictionOrthogonal := by
  intro hB E _ _ _ n hU hn hSt π S du f hf hfd hW
  have hI : HasIwasawaDecomposition₂ (unitaryDatumH E n) := hB.1 E (UnitaryLift.EvenUnitaryIndex n) _ (unitaryDatumH E n) hU
  have hr : ∀ (Φ : AdelicUnitaryNN E n → ℂ) x, (S.data f).res Φ x = restrictToSiegelLevi Φ x := fun Φ x => funext fun a => one_mul _
  refine ⟨fun w hw x c hc => ?_, fun Φ hΦ h5 => ?_⟩
  · rw [hr]; exact ConjugateDualRepresentation.orth S hW w hw x c hc
  · obtain ⟨w, hw, e⟩ := ConjugateDualRepresentation.proj hI hn S hf hW hΦ h5
    exact ⟨w, hw, fun x => by rw [hr]; exact e x⟩
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.Lw
open SymplecticTransfer UnitaryLift LocalHarmonicAnalysis.CuspFormDecay EisensteinContinuation.K UnitaryWhittaker.SiegelLeviData
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG AdelicMaximalCompact₂ aT adK KD IsNormOneEmbedding AD)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {π : AutomorphicRepresentationsGL.Cusp E (Fin n)}
abbrev mL (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) : L1 E n →* AdelicUnitaryNN E n :=
  mA.comp (AutomorphicRepresentationsGL.G1 E (Fin n)).subtype
theorem rapid_convolution (hn : 1 ≤ n) (μ : Measure (AdelicUnitaryNN E n)) [μ.IsHaarMeasure] {h Φ : AdelicUnitaryNN E n → ℂ}
    (hh : h ∈ UnitaryTestFunctions (EvenFormMatrix n (AdeleRingProduct E))) (hΦ : Continuous Φ) (x : AdelicUnitaryNN E n)
    (hinv : ∀ γ ∈ AutomorphicRepresentationsGL.Γ1 E (Fin n), ∀ a : L1 E n, cv μ h Φ (mA (γ * a).1 * x) = cv μ h Φ (mA a.1 * x))
    (hz : Cuspidal (AutomorphicRepresentationsGL.Γ1 E (Fin n)) (AutomorphicRepresentationsGL.𝒩 E (Fin n)) fun a : L1 E n => cv μ h Φ (mA a.1 * x))
    (hloc : ∀ K2 : Set (AdelicUnitaryNN E n), IsCompact K2 → ∃ (A0 : ℝ) (p : ℕ), 0 ≤ A0 ∧ ∀ g : L1 E n,
      ∫⁻ z in K2, ‖Φ (mA g.1 * x * z)‖ₑ ∂μ ≤ ENNReal.ofReal (A0 * ht (mA g.1).1 ^ p)) :
    Rapid fun a : L1 E n => cv μ h Φ (mA a.1 * x) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨χ, P, X, hN⟩ := setupX (E := E) (n := n)
  intro r
  obtain ⟨N, hN'⟩ := exists_nat_ge (-r)
  obtain ⟨B, hB⟩ := rapidAbs μ (mL E n) (j := normOneGLInclusion E n) (fun a => rfl) (continuous_adelicSiegelLevi₂.comp continuous_subtype_val) X P
    (HasDifferenceKernelEstimate.test μ hh) hΦ x hinv (fun c0 hc ν Q q a => hz _ (hN c0 hc) ν Q q a) hloc N
  refine ⟨B, fun a => ?_⟩
  have k := hB a
  have k' : ‖cv μ h Φ (mA a.1 * x)‖ * leviQuotientHeight a ^ N ≤ B := k
  have p1 : 1 ≤ leviQuotientHeight a := one_le_nrmL (fun g => AdelicUnitaryHeight.one_le_ht g) a
  have p0 : 0 < leviQuotientHeight a := by linarith
  have B0 : 0 ≤ B := le_trans (by positivity) k'
  have e : ‖cv μ h Φ (mA a.1 * x)‖ = (‖cv μ h Φ (mA a.1 * x)‖ * leviQuotientHeight a ^ N) * leviQuotientHeight a ^ (-(N : ℝ)) := by
    rw [Real.rpow_neg p0.le, Real.rpow_natCast]
    field_simp
  show ‖cv μ h Φ (mA a.1 * x)‖ ≤ _
  rw [e]
  calc _ ≤ B * leviQuotientHeight a ^ (-(N : ℝ)) := mul_le_mul_of_nonneg_right k' (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le p1 (by linarith)) B0
theorem lint_bd {K : Set (AdelicUnitaryNN E n)} (hK : IsCompact K) (μ : Measure (AdelicUnitaryNN E n)) [μ.IsHaarMeasure] {F : AdelicUnitaryNN E n → ℂ} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ z ∈ K, ‖F z‖ ≤ C) : ∫⁻ z in K, ‖F z‖ₑ ∂μ ≤ ENNReal.ofReal (C * (μ K).toReal) := by
  calc ∫⁻ z in K, ‖F z‖ₑ ∂μ ≤ ∫⁻ z in K, ENNReal.ofReal C ∂μ :=
        setLIntegral_mono' hK.measurableSet fun z hz => by
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (h z hz)
    _ = ENNReal.ofReal C * μ K := setLIntegral_const _ _
    _ = _ := by rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_toReal hK.measure_lt_top.ne]
theorem gen_D (hn : 1 ≤ n) (sH : SiegelHeightProperties E n) (S : Setup π) {f : AdelicUnitaryNN E n → ℂ} {du : Bool} {w' h : AdelicUnitaryNN E n → ℂ}
    (hh : h ∈ UnitaryTestFunctions (EvenFormMatrix n (AdeleRingProduct E))) (hw' : Continuous w')
    (hw : Sec π du (cv S.μ h w')) (he : HasCompactTypeInTranslateSpan f (cv S.μ h w'))
    (hb : ∃ B, ∀ x, ‖w' x‖ ≤ B * Real.exp ((n : ℝ) / 2 * Real.log (hH x))) : cv S.μ h w' ∈ S.𝒟 f := by
  have := S.haar
  have := S.haarL
  have hρ : CuspRep (AutomorphicRepresentationsGL.Γ1 E (Fin n)) (AutomorphicRepresentationsGL.𝒩 E (Fin n)) S.μL S.DL (ConjugateDualRepresentation.σd π du) := by
    cases du
    · exact S.cusp
    · exact ConjugateDualRepresentation.star_cusp S.fdL S.cusp
  refine Submodule.subset_span ⟨⟨hw.1, he⟩, hw.2.2.1, fun x => ?_⟩
  obtain ⟨φ, hφ, e⟩ := hw.2.2.2 x
  have c2 : restrictToSiegelLevi (cv S.μ h w') x ∈ S.C2L := by
    have : restrictToSiegelLevi (cv S.μ h w') x = fun a : L1 E n => φ (if du then stA a.1 else a.1) := funext fun a => by
      show cv S.μ h w' (mA a.1 * x) = _
      rw [e, adL_val_eq_one]; simp
    rw [this]; exact hρ.1.1 (ConjugateDualRepresentation.σd_mem φ hφ du)
  refine ⟨c2, rapid_convolution hn S.μ hh hw' x c2.2.1 c2.2.2.2 fun K2 hK2 => ?_⟩
  obtain ⟨B, hB⟩ := hb
  have hc : Continuous fun z => Real.exp ((n : ℝ) / 2 * Real.log (hH (x * z))) :=
    Real.continuous_exp.comp (continuous_const.mul (Real.continuousOn_log.comp_continuous
      (sH.1.comp (continuous_const.mul continuous_id)) fun z => (sH.2.1 _).ne'))
  obtain ⟨M, hMb⟩ := hK2.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|B| * |M| * (S.μ K2).toReal, 0, by positivity, fun g => ?_⟩
  rw [pow_zero, mul_one]
  refine lint_bd hK2 S.μ (by positivity) fun z hz => ?_
  have k := hB (mA g.1 * x * z)
  have e' : hH (mA g.1 * x * z) = hH (x * z) := by rw [mul_assoc]; exact siegelHeight_normOne_levi_mul sH g _
  rw [e'] at k
  have h2 := hMb z hz
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at h2
  refine k.trans ?_
  calc _ ≤ |B| * Real.exp ((n : ℝ) / 2 * Real.log (hH (x * z))) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_left (h2.trans (le_abs_self _)) (abs_nonneg _)
theorem W_le (hn : 1 ≤ n) (sH : SiegelHeightProperties E n) (S : Setup π) {f : AdelicUnitaryNN E n → ℂ} (Hk : (S.data f).Hecke)
    (fd : FiniteDimensional ℂ (S.data f).𝒲)
    (hbd : ∀ w ∈ (S.data f).𝒲, ∃ B, ∀ x, ‖w x‖ ≤ B * Real.exp ((S.data f).ρ * (S.data f).H x)) :
    (S.data f).𝒲 ≤ (S.data f).𝒟 := by
  have WG : (S.data f).𝒲 ≤ 𝒢 f := sup_le
    (Submodule.span_le.2 fun w h => ⟨h.1.1, h.2⟩) (Submodule.span_le.2 fun w h => ⟨h.1.1, h.2⟩)
  have fl0 : ∀ w : AdelicUnitaryNN E n → ℂ, (S.data f).flatSection 0 w = w := fun w => funext fun x => by
    simp [EisensteinContinuation.Data.flatSection, EisensteinContinuation.Data.mulHeightFunction]
  obtain ⟨h, hinj⟩ := Hk.inv 0
  have mem : ∀ w ∈ (S.data f).𝒲, (S.data f).R h w ∈ (S.data f).𝒲 := fun w hw => by
    have := Hk.W h 0 w hw
    simpa only [neg_zero, fl0] using this
  let T : (S.data f).𝒲 →ₗ[ℂ] (S.data f).𝒲 :=
    { toFun := fun w => ⟨(S.data f).R h w.1, mem _ w.2⟩
      map_add' := fun a b => Subtype.ext (Hk.add h _ (WG a.2) _ (WG b.2))
      map_smul' := fun c a => Subtype.ext (Hk.smul h c a.1) }
  have Ti : Function.Injective T := (injective_iff_map_eq_zero T).2 fun w hw => Subtype.ext (by
    have e : (S.data f).R h w.1 = 0 := congrArg Subtype.val hw
    exact hinj w.1 w.2 (.inl (by rw [fl0]; exact e)))
  have Ts := LinearMap.injective_iff_surjective.1 Ti
  have key : ∀ du, ∀ w, Sec π du w → HasCompactTypeInTranslateSpan f w → w ∈ (S.data f).𝒲 → w ∈ (S.data f).𝒟 := fun du w h1 h2 h3 => by
    obtain ⟨w', e⟩ := Ts ⟨w, h3⟩
    have e' : LocalHarmonicAnalysis.CuspFormDecay.cv S.μ h.1 w'.1 = w := congrArg Subtype.val e
    subst e'
    exact gen_D hn sH S h.2.1 (WG w'.2).1 h1 h2 (hbd _ w'.2)
  refine sup_le (Submodule.span_le.2 fun w hw => key false w hw.1 hw.2 ?_)
    (Submodule.span_le.2 fun w hw => key true w hw.1 hw.2 ?_)
  · exact Submodule.mem_sup_left (Submodule.subset_span hw)
  · exact Submodule.mem_sup_right (Submodule.subset_span hw)
end UnitaryWhittaker.Lw
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.Lw
open SymplecticTransfer UnitaryLift LocalHarmonicAnalysis.CuspFormDecay EisensteinContinuation.K UnitaryWhittaker.SiegelLeviData UnitaryWhittaker.UnitaryHeckeSmoothing
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG AdelicMaximalCompact₂)
section gen
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {nrm : H → ℝ} {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
theorem loc_wt (N : IsQuotientNormFunction Γ nrm) (hD : IsFundamentalDomain Γ D μ) {K : Set H} (hK : IsCompact K) (r : ℝ) :
    ∃ B r' : ℝ, 0 ≤ B ∧ ∀ φ : H → ℂ, Continuous φ → (∀ γ ∈ Γ, ∀ g, φ (γ * g) = φ g) →
    MemLp (weightAux nrm r φ) 2 (μ.restrict D) → ∀ g, ∫⁻ y in K, ‖φ (g * y)‖ₑ ∂μ ≤
      ENNReal.ofReal (B * (eLpNorm (weightAux nrm r φ) 2 (μ.restrict D)).toReal * nrm g ^ r') := by
  obtain ⟨B, r', B0, hB⟩ := key_L1 (μ := μ) N hD hK
  obtain ⟨c, c0, hc⟩ := N.rpow hK r
  refine ⟨c * B, r + r', by positivity, fun φ hφ hi hL g => ?_⟩
  have p := N.pos g
  have b := hB r φ hφ hi hL g
  have pt : ∀ y ∈ K, ‖φ (g * y)‖ₑ ≤ ENNReal.ofReal (c * nrm g ^ r) * ‖weightAux nrm r φ (g * y)‖ₑ := fun y hy => by
    rw [← ofReal_norm (φ _), ← ofReal_norm (weightAux _ _ _ _), ← ENNReal.ofReal_mul (by positivity), norm_eq_norm_wtc_mul_rpow N r φ (g * y)]
    refine ENNReal.ofReal_le_ofReal ?_
    exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right (hc g y hy) (norm_nonneg _))
  calc _ ≤ ∫⁻ y in K, ENNReal.ofReal (c * nrm g ^ r) * ‖weightAux nrm r φ (g * y)‖ₑ ∂μ :=
        setLIntegral_mono' hK.measurableSet pt
    _ = ENNReal.ofReal (c * nrm g ^ r) * ∫⁻ y in K, ‖weightAux nrm r φ (g * y)‖ₑ ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul_right b _
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.rpow_add p]
      ring
end gen
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {π : AutomorphicRepresentationsGL.Cusp E (Fin n)}
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem lintegral_enorm_cP_le_height_pow (S : Setup π) {φ : AdelicUnitaryNN E n → ℂ} (hφ : Continuous φ) {K2 : Set (AdelicUnitaryNN E n)} (hK2 : IsCompact K2) {C r1 : ℝ}
    (C0 : 0 ≤ C) (hl : ∀ g, ∫⁻ y in K2, ‖φ (g * y)‖ₑ ∂S.μ ≤ ENNReal.ofReal (C * unitaryQuotientHeight g ^ r1)) (r0 : 0 ≤ r1) (x : AdelicUnitaryNN E n) :
    ∃ (A0 : ℝ) (p : ℕ), 0 ≤ A0 ∧ ∀ g : L1 E n, ∫⁻ z in K2, ‖siegelConstantTerm S φ (mA g.1 * x * z)‖ₑ ∂S.μ ≤
      ENNReal.ofReal (A0 * ht (mA g.1).1 ^ p) := by
  have := S.haar
  have q := S.q ⟨n, S.hn, le_rfl⟩
  have := q.1
  have fin := ConstantTermBlocks.SymplecticTransfer.IsQ.fin q
  obtain ⟨K, hK, hFK⟩ := q.2.2.2
  obtain ⟨M, hM⟩ := (hK.image continuous_subtype_val).exists_bound_of_continuousOn
    (AdelicUnitaryHeight.ht_cont.comp continuous_subtype_val).continuousOn
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℝ, c1 = max 1 |M| * ht x.1 := ⟨_, rfl⟩
  have x1 := AdelicUnitaryHeight.one_le_ht x.1
  have c11 : 1 ≤ c1 := by
    rw [hc1]; exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) x1
  refine ⟨C * c1 ^ ⌈r1⌉₊, ⌈r1⌉₊, by positivity, fun g => ?_⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ht (mA g.1).1 := ⟨_, rfl⟩
  have T1 : 1 ≤ T := hT ▸ AdelicUnitaryHeight.one_le_ht _
  rw [← hT]
  have hu : ∀ u ∈ S.F ⟨n, S.hn, le_rfl⟩, ∫⁻ z in K2, ‖φ (u.1 * (mA g.1 * x * z))‖ₑ ∂S.μ ≤
      ENNReal.ofReal (C * c1 ^ ⌈r1⌉₊ * T ^ ⌈r1⌉₊) := fun u hu => by
    have h0 := hl (u.1 * (mA g.1 * x))
    simp only [mul_assoc] at h0 ⊢
    refine h0.trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left ?_ C0
    have u1 : ht u.1.1 ≤ max 1 |M| := (le_abs_self _).trans
      (((le_abs_self _).trans (by simpa using hM _ ⟨u, hFK hu, rfl⟩)).trans (le_abs_self _) |>.trans (le_max_right _ _))
    have hh : unitaryQuotientHeight (u.1 * (mA g.1 * x)) ≤ c1 * T := by
      refine (nrmH_le_ht _).trans ?_
      have a1 := AdelicUnitaryHeight.ht_mul u.1.1 (mA g.1 * x).1
      have a2 := AdelicUnitaryHeight.ht_mul (mA g.1).1 x.1
      have a3 := AdelicUnitaryHeight.one_le_ht u.1.1
      rw [hc1, hT]
      calc ht (u.1 * (mA g.1 * x)).1 ≤ ht u.1.1 * ht (mA g.1 * x).1 := a1
        _ ≤ max 1 |M| * (ht (mA g.1).1 * ht x.1) := mul_le_mul u1 a2 (by linarith [AdelicUnitaryHeight.one_le_ht (mA g.1 * x).1]) (by positivity)
        _ = _ := by ring
    have p1 := one_le_nrmH (u.1 * (mA g.1 * x))
    have ct1 : 1 ≤ c1 * T := one_le_mul_of_one_le_of_one_le c11 T1
    calc unitaryQuotientHeight (u.1 * (mA g.1 * x)) ^ r1 ≤ (c1 * T) ^ r1 := Real.rpow_le_rpow (by linarith) hh r0
      _ ≤ (c1 * T) ^ ((⌈r1⌉₊ : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le ct1 (Nat.le_ceil r1)
      _ = _ := by rw [Real.rpow_natCast, mul_pow]
  have hmeas : Measurable fun p : AdelicUnitaryNN E n × unitaryUnipotentRadical (EvenFormMatrix n (AdeleRingProduct E)) (maximalParabolicWeight n n) => ‖φ (p.2.1 * (mA g.1 * x * p.1))‖ₑ :=
    ((hφ.comp ((continuous_subtype_val.comp continuous_snd).mul (continuous_const.mul continuous_fst))).measurable).enorm
  calc ∫⁻ z in K2, ‖siegelConstantTerm S φ (mA g.1 * x * z)‖ₑ ∂S.μ
      ≤ ∫⁻ z in K2, ∫⁻ u in S.F ⟨n, S.hn, le_rfl⟩, ‖φ (u.1 * (mA g.1 * x * z))‖ₑ ∂S.ν ⟨n, S.hn, le_rfl⟩ ∂S.μ :=
        lintegral_mono fun z => enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ u in S.F ⟨n, S.hn, le_rfl⟩, ∫⁻ z in K2, ‖φ (u.1 * (mA g.1 * x * z))‖ₑ ∂S.μ ∂S.ν ⟨n, S.hn, le_rfl⟩ :=
        lintegral_lintegral_swap hmeas.aemeasurable
    _ ≤ ∫⁻ u in S.F ⟨n, S.hn, le_rfl⟩, ENNReal.ofReal (C * c1 ^ ⌈r1⌉₊ * T ^ ⌈r1⌉₊) ∂S.ν ⟨n, S.hn, le_rfl⟩ :=
        lintegral_mono_ae ((ae_restrict_mem₀ q.2.1.nullMeasurableSet).mono hu)
    _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ, q.2.2.1, mul_one]
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem constantTerm_convolution_mem_leviSpace (hHt : StHt E (EvenUnitaryIndex n)) (hM : StMeas (unitaryDatumH E n)) (S : Setup π) {f : AdelicUnitaryNN E n → ℂ} {du : Bool} (hf : Sec π du f)
    (Hk : (S.data f).Hecke) (h : (S.data f).ℋ) (r : ℝ) (φ : AdelicUnitaryNN E n → ℂ) (hφ : (S.data f).InWeightedL2 r φ)
    (hQ : ∀ j ≠ (S.data f).p, (S.data f).constantTerm₂ j ((S.data f).R h φ) = 0) :
    (S.data f).constantTerm₂ (S.data f).p ((S.data f).R h φ) ∈ (S.data f).𝒟 := by
  have := S.haar
  have := S.haarL
  have : S.μ.IsMulRightInvariant := (hM.2.2.2.1 S.μ S.haar).1
  have N := nd hHt hM
  have hD : IsFundamentalDomain (ΓH E n) S.D S.μ := S.fd
  obtain ⟨ψ, hψd⟩ : ∃ ψ, ψ = LocalHarmonicAnalysis.CuspFormDecay.cv S.μ h.1 φ := ⟨_, rfl⟩
  have ψC : ψ ∈ 𝒞 f := hψd ▸ Hk.mem_C h φ hφ.1
  have φc : Continuous φ := hφ.1.1.1
  have φi := hφ.1.2
  have ψi := ψC.2
  have e2 : siegelConstantTerm S ψ = cv S.μ h.1 (siegelConstantTerm S φ) := by
    have := Hk.ct h (S.data f).p φ hφ.1
    rw [constantTerm_eq_cP, constantTerm_eq_cP] at this
    rw [hψd]; exact this
  show (S.data f).constantTerm₂ (S.data f).p (LocalHarmonicAnalysis.CuspFormDecay.cv S.μ h.1 φ) ∈ S.𝒟 f
  rw [← hψd, constantTerm_eq_cP]
  have hT : FiniteDimensional ℂ (𝒯 f) := CuspidalAdmissibility.T_fd hf.2.1
  refine Submodule.subset_span ⟨?_, fun u hu x => cP_mul_left_of_mem_UH S ψi hu x, fun x => ?_⟩
  · have := CuspidalAdmissibility.constantTerm_mem_of_finiteDimensional (S.q ⟨n, S.hn, le_rfl⟩) ψC.1 hT
    have e : siegelConstantTerm S ψ = fun x => ∫ u, 1 * ψ (u.1 * x) ∂((S.ν ⟨n, S.hn, le_rfl⟩).restrict (S.F ⟨n, S.hn, le_rfl⟩)) :=
      funext fun x => by simp [SiegelLeviData.siegelConstantTerm]
    rw [e]; exact this
  have cuz : Cuspidal (AutomorphicRepresentationsGL.Γ1 E (Fin n)) (AutomorphicRepresentationsGL.𝒩 E (Fin n)) (restrictToSiegelLevi (siegelConstantTerm S ψ) x) := by
    rintro _ ⟨c, ⟨b, hb⟩, rfl⟩ ν' F' q' g
    have hb' : (c : ℕ) < b := hb
    have := b.2
    have hj : (c : ℕ) + 1 ≤ n := by omega
    have hne : (⟨c + 1, by omega, hj⟩ : PositiveIndexUpTo n) ≠ (S.data f).p := fun e => by
      have : (c : ℕ) + 1 = n := congrArg Subtype.val e
      omega
    have z := hQ _ hne
    have h0 : ∀ y, ∫ e in S.F ⟨c + 1, by omega, hj⟩, ψ (e.1 * y) ∂S.ν ⟨c + 1, by omega, hj⟩ = 0 := fun y => by
      have k0 : (S.data f).constantTerm₂ ⟨c + 1, by omega, hj⟩ ψ y = 0 := by
        rw [hψd]; exact congrFun z y
      have k1 : (S.data f).constantTerm₂ ⟨c + 1, by omega, hj⟩ ψ y =
          ∫ e in S.F ⟨c + 1, by omega, hj⟩, ψ (e.1 * y) ∂S.ν ⟨c + 1, by omega, hj⟩ := by
        simp only [EisensteinContinuation.Data.constantTerm₂, Setup.data, one_mul]; rfl
      exact k1.symm.trans k0
    have k := constantTerm_cuspidal_on_levi hM S ψC.1.1 ψi hj (S.q ⟨c + 1, by omega, hj⟩) h0 (ν' := ν') (F' := F') q' (mA g.1 * x)
    refine Eq.trans (integral_congr_ae (.of_forall fun u => ?_)) k
    show siegelConstantTerm S ψ (mA (u.1 * g).1 * x) = siegelConstantTerm S ψ (mA u.1.1 * (mA g.1 * x))
    rw [Subgroup.coe_mul, map_mul, mul_assoc]
  have hΓ : ∀ γ ∈ AutomorphicRepresentationsGL.Γ1 E (Fin n), ∀ a, restrictToSiegelLevi (siegelConstantTerm S ψ) x (γ * a) = restrictToSiegelLevi (siegelConstantTerm S ψ) x a := fun γ hγ a => by
    obtain ⟨δ, hδ⟩ := AutomorphicRepresentationsGL.mem_Γ1.1 hγ
    show siegelConstantTerm S ψ (mA (γ * a).1 * x) = siegelConstantTerm S ψ (mA a.1 * x)
    rw [Subgroup.coe_mul, map_mul, ← hδ, mul_assoc]
    exact cP_mA_rational_mul S ψi δ _
  have eG : restrictToSiegelLevi (siegelConstantTerm S ψ) x = fun a : L1 E n => cv S.μ h.1 (siegelConstantTerm S φ) (mA a.1 * x) := funext fun a => congrFun e2 _
  have ra : Rapid (restrictToSiegelLevi (siegelConstantTerm S ψ) x) := by
    rw [eG]
    refine rapid_convolution S.hn S.μ h.2.1 (continuous_cP S φc) x (fun γ hγ a => ?_) (eG ▸ cuz) fun K2 hK2 => ?_
    · have := hΓ γ hγ a
      rwa [eG] at this
    · obtain ⟨B, r', B0, hB⟩ := loc_wt (μ := S.μ) N hD hK2 r
      refine lintegral_enorm_cP_le_height_pow S φc hK2 (C := B * (eLpNorm (weightAux unitaryQuotientHeight r φ) 2 (S.μ.restrict S.D)).toReal) (r1 := |r'|)
        (by positivity) (fun g => ?_) (abs_nonneg _) x
      refine (hB φ φc φi hφ.2 g).trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (one_le_nrmH g) (le_abs_self _)) (by positivity)
  have c := continuous_cP_mA_mul S ψC.1.1 x
  refine ⟨⟨c, hΓ, ?_, cuz⟩, ra⟩
  obtain ⟨B, hB⟩ := ra 0
  have := fin S
  exact MemLp.of_bound c.aestronglyMeasurable B (.of_forall fun a => (hB a).trans_eq (by simp))
end UnitaryWhittaker.Lw
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer UnitaryLift SiegelLeviData Lw
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂)
theorem tLevi' : SiegelLeviProperty := by
  intro hB E _ _ _ n hU hn hs π S du f hf hfd hbd
  have Hk := tHecke hB E n hU hn hs π S du f hf hfd hbd
  have hHt : StHt E (EvenUnitaryIndex n) := hB.2.2.1 E (EvenUnitaryIndex n)
  have hM : StMeas (unitaryDatumH E n) := hB.2.2.2.1 E (EvenUnitaryIndex n) (EvenFormMatrix n (AdeleRingProduct E)) (unitaryDatumH E n) hU
  have hW := Lw.W_le hn hs S Hk hfd hbd
  obtain ⟨orth, proj⟩ := leviRestrictionOrthogonal_holds hB E n hU hn hs π S du f hf hfd hW
  have hr : ∀ (Φ : AdelicUnitaryNN E n → ℂ) x, (S.data f).res Φ x = restrictToSiegelLevi Φ x := fun Φ x => funext fun a => one_mul _
  refine ⟨SiegelLeviData.fin S, one_le_nrmL hHt.1, (measurable_nrmL hHt.2.2.1).aemeasurable.restrict, fun a => by simp [Setup.data], ?_, ?_, ?_, orth, hW,
    ?_, ?_, ?_, Lw.constantTerm_convolution_mem_leviSpace hHt hM S hf Hk, proj⟩
  · intro φ hφ x
    rw [hr, constantTerm_eq_cP]
    exact (continuous_cP_mA_mul S hφ.1.1 x).aestronglyMeasurable
  · intro r x
    obtain ⟨C, r', h⟩ := norm_cP_mA_mul_le S x r
    refine ⟨C, r', fun φ hφ B hb a => ?_⟩
    rw [hr, constantTerm_eq_cP]
    exact h φ hφ.1.1 hφ.2 B hb a
  · intro c hc
    exact ⟨hc.1.1.aestronglyMeasurable, hc.2.1⟩
  · intro s Φ hΦ
    exact log_siegelHeight_mul_mem_setup hs (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)) hΦ
  · intro Φ hΦ x
    rw [hr]
    exact ((D_props hΦ).2.2 x).1.1.aestronglyMeasurable
  · intro Φ hΦ h0
    exact D_inj hΦ fun x => by rw [← hr]; exact h0 x
end UnitaryWhittaker
end
end
