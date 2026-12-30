import Gln.Functoriality.Statements.Statements.LanglandsQuotients.IrreducibilityStatements
import Gln.Functoriality.Statements.RealGroups.StandardModules.ParabolicGenerators
import Gln.Functoriality.Statements.AutomorphicForms.InducedModules.ArchimedeanSpan
import Gln.Functoriality.Statements.AutomorphicForms.IrreducibleQuotient.Main
import Gln.Functoriality.Statements.AutomorphicForms.InducedModules.SmoothFiniteFunctions
import Gln.Functoriality.Statements.Adeles.ParabolicSubgroups.IwasawaDecomposition
import Gln.Functoriality.Statements.Adeles.ParabolicSubgroups.PlaceRestriction
import Gln.Functoriality.Statements.AutomorphicForms.InducedModules.Slices
import Gln.Functoriality.Statements.AutomorphicForms.InducedModules.LieStable
import Gln.Functoriality.Statements.AutomorphicForms.FiniteVectors.InvariantPairing
section
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.ArchimedeanIrreducibilityStep
theorem simple_criterion_operator_family (hA : AbstractSimpleModuleCriterion) {I L Y : Type} [AddCommGroup L] [Module ℂ L] [AddCommGroup Y] [Module ℂ Y]
    (a : I → Module.End ℂ L) (b : I → Module.End ℂ Y) (ZL : Submodule ℂ L) (Z : Submodule ℂ Y) (B 𝒦 : Set I)
    (H : Set (L →ₗ[ℂ] Y)) (hH : ∀ α ∈ H, ∀ i x, α (a i x) = b i (α x)) (nt : Nontrivial L)
    (sim : ∀ U : Submodule ℂ L, (∀ i, ∀ x ∈ U, a i x ∈ U) → U = ⊥ ∨ U = ⊤)
    (sch : ∀ T : L →ₗ[ℂ] L, (∀ i x, T (a i x) = a i (T x)) → ∃ c : ℂ, ∀ x, T x = c • x)
    (spn : ∀ U : Submodule ℂ Y, (∀ α ∈ H, ∀ x, α x ∈ U) → U = ⊤) (hz : ∀ α ∈ H, ∀ x ∈ ZL, α x ∈ Z)
    (hB : ∀ i ∈ B, (∀ x ∈ ZL, a i x ∈ ZL) ∧ ∀ y ∈ Z, b i y ∈ Z)
    (s2 : ∀ U : Submodule ℂ L, ZL ≤ U → (∀ i ∈ B, ∀ x ∈ U, a i x ∈ U) → U = ZL ∨ U = ⊤)
    (c2 : ∀ T : L →ₗ[ℂ] L, (∀ x ∈ ZL, T x ∈ ZL) → (∀ i ∈ B, ∀ x, T (a i x) - a i (T x) ∈ ZL) →
      ∃ c : ℂ, ∀ x, T x - c • x ∈ ZL)
    (nz : ∀ W ≤ Z, (∀ i, ∀ y ∈ W, b i y ∈ W) → W = ⊥) (nk : ∀ x, (∀ k ∈ 𝒦, a k x ∈ ZL) → x = 0)
    (V : Submodule ℂ Y) (hV : ∀ i, ∀ y ∈ V, b i y ∈ V) (f : Y) (hf : ∀ k ∈ 𝒦, b k f ∈ V ⊔ Z) : f ∈ V := by
  let A := FreeAlgebra ℂ I
  letI mL : Module A L := Module.compHom L (FreeAlgebra.lift ℂ a).toRingHom
  letI mY : Module A Y := Module.compHom Y (FreeAlgebra.lift ℂ b).toRingHom
  have eL (r : A) (x : L) : r • x = FreeAlgebra.lift ℂ a r x := rfl
  have eY (r : A) (x : Y) : r • x = FreeAlgebra.lift ℂ b r x := rfl
  have iL (i) (x : L) : (FreeAlgebra.ι ℂ i : A) • x = a i x := by rw [eL, FreeAlgebra.lift_ι_apply]
  have iY (i) (x : Y) : (FreeAlgebra.ι ℂ i : A) • x = b i x := by rw [eY, FreeAlgebra.lift_ι_apply]
  haveI tL : IsScalarTower ℂ A L := ⟨fun c r x => by rw [eL, eL, map_smul]; rfl⟩
  haveI tY : IsScalarTower ℂ A Y := ⟨fun c r x => by rw [eY, eY, map_smul]; rfl⟩
  have eq (α) (h : α ∈ H) (r : A) : ∀ x, α (r • x) = r • α x := by
    induction r using FreeAlgebra.induction with
    | grade0 c => intro x; rw [algebraMap_smul, algebraMap_smul, map_smul]
    | grade1 i => intro x; rw [iL, iY, hH α h]
    | mul r s h1 h2 => intro x; rw [mul_smul, mul_smul, h1, h2]
    | add r s h1 h2 => intro x; rw [add_smul, add_smul, map_add, h1, h2]
  have st (r : A) : ∀ y ∈ V, r • y ∈ V := by
    induction r using FreeAlgebra.induction with
    | grade0 c => intro x h; rw [algebraMap_smul]; exact V.smul_mem c h
    | grade1 i => intro x h; rw [iY]; exact hV i x h
    | mul r s h1 h2 => intro x h; rw [mul_smul]; exact h1 _ (h2 _ h)
    | add r s h1 h2 => intro x h; rw [add_smul]; exact add_mem (h1 _ h) (h2 _ h)
  let up (α : H) : L →ₗ[A] Y := { toFun := α.1, map_add' := α.1.map_add, map_smul' := eq α.1 α.2 }
  let V' : Submodule A Y := { V.toAddSubmonoid with smul_mem' := fun r y h => st r y h }
  haveI : IsSimpleModule A L := by
    refine { toIsSimpleOrder := { eq_bot_or_eq_top := fun U => ?_ } }
    rcases sim (U.restrictScalars ℂ) (fun i x h => iL i x ▸ U.smul_mem _ h) with h | h
    · exact .inl ((Submodule.restrictScalars_eq_bot_iff _ _ _).1 h)
    · exact .inr ((Submodule.restrictScalars_eq_top_iff _ _ _).1 h)
  refine hA A L Y ZL Z (FreeAlgebra.ι ℂ '' B) (FreeAlgebra.ι ℂ '' 𝒦) (Set.range up)
    (fun T => sch (T.restrictScalars ℂ) fun i x => ?_) ?_ ?_ ?_ (fun U h1 h2 => s2 U h1 fun i hi x hx => ?_)
    (fun T h1 h2 => c2 T h1 fun i hi x => ?_) (fun W h => ?_) (fun x h => nk x fun k hk => ?_) V' f ?_
  · rw [← iL, ← iL]; exact T.map_smul _ _
  · refine (Submodule.restrictScalars_eq_top_iff ℂ _ _).1 (spn _ fun α h x => ?_)
    exact Submodule.mem_iSup_of_mem (up ⟨α, h⟩) (Submodule.mem_iSup_of_mem ⟨_, rfl⟩ ⟨x, rfl⟩)
  · rintro _ ⟨α, rfl⟩; exact hz α.1 α.2
  · rintro _ ⟨i, hi, rfl⟩; simp only [iL, iY]; exact hB i hi
  · exact iL i x ▸ h2 _ ⟨i, hi, rfl⟩ x hx
  · rw [← iL, ← iL]; exact h2 _ ⟨i, hi, rfl⟩ x
  · exact (Submodule.restrictScalars_eq_bot_iff ℂ _ _).1 (nz _ h fun i y hy => iY i y ▸ W.smul_mem _ hy)
  · exact iL k x ▸ h _ ⟨k, hk, rfl⟩
  · rintro _ ⟨i, hi, rfl⟩; rw [iY]; exact hf i hi
theorem simple_criterion_operator_family_submodule (hA : AbstractSimpleModuleCriterion) {I X X' F : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup X'] [Module ℂ X']
    [AddCommGroup F] [Module ℂ F] (a : I → X →ₗ[ℂ] X) (b : I → F →ₗ[ℂ] F) (L : Submodule ℂ X) (E : X →ₗ[ℂ] X')
    (Y W Z : Submodule ℂ F) (B 𝒦 : Set I) (H : Set (X →ₗ[ℂ] F))
    (sL : ∀ i, ∀ x ∈ L, a i x ∈ L) (sY : ∀ i, ∀ x ∈ Y, b i x ∈ Y) (sW : ∀ i, ∀ x ∈ W, b i x ∈ W)
    (WZ : W ≤ Z) (ZY : Z ≤ Y)
    (hH : ∀ α ∈ H, ∀ x ∈ L, α x ∈ Y ∧ (E x = 0 → α x ∈ Z) ∧ ∀ i, α (a i x) = b i (α x)) (nt : L ≠ ⊥)
    (sim : ∀ U ≤ L, (∀ i, ∀ x ∈ U, a i x ∈ U) → U = ⊥ ∨ U = L)
    (sch : ∀ T : X →ₗ[ℂ] X, (∀ x ∈ L, T x ∈ L ∧ ∀ i, T (a i x) = a i (T x)) → ∃ c : ℂ, ∀ x ∈ L, T x = c • x)
    (spn : Y ≤ Submodule.span ℂ {φ | ∃ α ∈ H, φ ∈ L.map α})
    (hB : ∀ i ∈ B, (∀ x ∈ L, E x = 0 → E (a i x) = 0) ∧ ∀ y ∈ Z, b i y ∈ Z)
    (s2 : ∀ U ≤ L, (∀ i ∈ B, ∀ x ∈ U, a i x ∈ U) → U.map E = ⊥ ∨ U.map E = L.map E)
    (c2 : ∀ T : X' →ₗ[ℂ] X', (∀ x ∈ L, ∃ y ∈ L, T (E x) = E y ∧ ∀ i ∈ B, T (E (a i x)) = E (a i y)) →
      ∃ c : ℂ, ∀ x ∈ L, T (E x) = c • E x)
    (nz : ∀ U ≤ Z, (∀ i, ∀ y ∈ U, b i y ∈ U) → U ≤ W) (nk : ∀ x ∈ L, (∀ k ∈ 𝒦, E (a k x) = 0) → x = 0)
    (V : Submodule ℂ F) (VY : V ≤ Y) (hV : ∀ i, ∀ y ∈ V, b i y ∈ V) (f : F) (fY : f ∈ Y)
    (hf : ∀ k ∈ 𝒦, b k f ∈ V ⊔ Z) : f ∈ V ⊔ W := by
  let W' := W.comap Y.subtype
  let b' (i) : Y →ₗ[ℂ] Y := (b i).restrict (sY i)
  let q := W'.mkQ
  let mp (U : Submodule ℂ F) : Submodule ℂ (Y ⧸ W') := (U.comap Y.subtype).map q
  have mm (U : Submodule ℂ F) (y : Y) : q y ∈ mp U ↔ y.1 ∈ U ⊔ W := by
    constructor
    · rintro ⟨z, hz, e⟩
      have : (z - y).1 ∈ W := (Submodule.Quotient.eq W').1 e
      have := sub_mem (Submodule.mem_sup_left (T := W) hz) (Submodule.mem_sup_right (S := U) this)
      simpa using this
    · intro h
      obtain ⟨u, hu, w, hw, e⟩ := Submodule.mem_sup.1 h
      refine ⟨y - ⟨w, ZY (WZ hw)⟩, by show y.1 - w ∈ U; rw [← e]; simpa using hu, (Submodule.Quotient.eq W').2 ?_⟩
      show y.1 - w - y.1 ∈ W
      simpa using hw
  have mZ (y : Y) : q y ∈ mp Z ↔ y.1 ∈ Z := by rw [mm, sup_eq_left.2 WZ]
  have su (y) : ∃ z, q z = y := W'.mkQ_surjective y
  let E' := E ∘ₗ L.subtype
  refine (mm V ⟨f, fY⟩).1 (simple_criterion_operator_family hA (fun i => (a i).restrict (sL i)) (fun i => W'.mapQ W' (b' i) fun y h => sW i _ h)
    (LinearMap.ker E') (mp Z) B 𝒦 {β | ∃ α, ∃ h : α ∈ H, β = q ∘ₗ α.restrict fun x hx => (hH α h x hx).1}
    ?_ (Submodule.nontrivial_iff_ne_bot.2 nt) (fun U h => ?_) (fun T h => ?_) (fun U h => ?_) ?_ (fun i hi => ⟨?_, ?_⟩)
    (fun U h1 h2 => ?_) (fun T h1 h2 => ?_) (fun U h1 h2 => ?_) (fun x h => Subtype.ext (nk _ x.2 h)) _ ?_ _ ?_)
  · rintro _ ⟨α, h, rfl⟩ i x
    exact congrArg q (Subtype.ext ((hH α h x x.2).2.2 i))
  · rcases sim (U.map L.subtype) (L.map_subtype_le U) (by rintro i _ ⟨x, hx, rfl⟩; exact ⟨_, h i x hx, rfl⟩) with e | e
    · exact .inl (Submodule.map_injective_of_injective L.injective_subtype (by rw [e, Submodule.map_bot]))
    · exact .inr (Submodule.map_injective_of_injective L.injective_subtype (by rw [e, Submodule.map_subtype_top]))
  · obtain ⟨T', e⟩ := (L.subtype ∘ₗ T).exists_extend
    have e (x : L) : T' x = T x := LinearMap.congr_fun e x
    obtain ⟨c, hc⟩ := sch T' fun x hx => ⟨e ⟨x, hx⟩ ▸ (T _).2, fun i =>
      (e ⟨_, sL i x hx⟩).trans ((congrArg Subtype.val (h i ⟨x, hx⟩)).trans (congrArg (a i) (e ⟨x, hx⟩).symm))⟩
    exact ⟨c, fun x => Subtype.ext ((e x).symm.trans (hc x x.2))⟩
  · refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨y, rfl⟩ := su y
    have : Y ≤ (U.comap q).map Y.subtype := spn.trans (Submodule.span_le.2 (by
      rintro _ ⟨α, hα, x, hx, rfl⟩; exact ⟨⟨_, (hH α hα x hx).1⟩, h _ ⟨α, hα, rfl⟩ ⟨x, hx⟩, rfl⟩))
    obtain ⟨z, hz, e⟩ := this y.2
    exact Subtype.ext e ▸ hz
  · rintro _ ⟨α, h, rfl⟩ x hx
    exact (mZ _).2 ((hH α h x x.2).2.1 hx)
  · exact fun x hx => (hB i hi).1 x x.2 hx
  · rintro _ ⟨y, hy, rfl⟩; exact ⟨b' i y, (hB i hi).2 _ hy, rfl⟩
  · rcases s2 (U.map L.subtype) (L.map_subtype_le U)
      (by rintro i hi _ ⟨x, hx, rfl⟩; exact ⟨_, h2 i hi x hx, rfl⟩) with e | e
    · exact .inl (le_antisymm (fun x hx => (Submodule.eq_bot_iff _).1 e _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩) h1)
    · refine .inr (eq_top_iff.2 fun x _ => ?_)
      obtain ⟨_, ⟨y, hy, rfl⟩, e'⟩ : E x ∈ (U.map L.subtype).map E := e ▸ ⟨x, x.2, rfl⟩
      have : x - y ∈ U := h1 (by show E' (x - y) = 0; rw [map_sub]; exact sub_eq_zero.2 e'.symm)
      simpa using add_mem this hy
  · obtain ⟨s, hs⟩ := E'.rangeRestrict.exists_rightInverse_of_surjective E'.range_rangeRestrict
    obtain ⟨T', e⟩ := (E' ∘ₗ T ∘ₗ s).exists_extend
    have e (x : L) : T' (E x) = E (T x) := by
      refine (LinearMap.congr_fun e ⟨_, x, rfl⟩).trans ?_
      have : E' (T (s ⟨_, x, rfl⟩ - x)) = 0 := h1 _ (by
        show E' _ = 0
        rw [map_sub]; exact sub_eq_zero.2 (congrArg Subtype.val (LinearMap.congr_fun hs ⟨_, x, rfl⟩)))
      rw [map_sub, map_sub] at this
      exact sub_eq_zero.1 this
    obtain ⟨c, hc⟩ := c2 T' fun x hx => ⟨_, (T ⟨x, hx⟩).2, e ⟨x, hx⟩, fun i hi => (e ⟨_, sL i x hx⟩).trans (by
      have : E' _ = 0 := h2 i hi ⟨x, hx⟩
      rw [map_sub] at this
      exact sub_eq_zero.1 this)⟩
    refine ⟨c, fun x => ?_⟩
    show E' _ = 0
    rw [map_sub, map_smul]
    exact sub_eq_zero.2 ((e x).symm.trans (hc x x.2))
  · have := nz ((U.comap q).map Y.subtype) (by rintro _ ⟨y, hy, rfl⟩; exact (mZ y).1 (h1 hy))
      (by rintro i _ ⟨y, hy, rfl⟩; exact ⟨b' i y, h2 i _ hy, rfl⟩)
    refine (Submodule.eq_bot_iff _).2 fun y hy => ?_
    obtain ⟨y, rfl⟩ := su y
    exact (Submodule.Quotient.mk_eq_zero W').2 (this ⟨y, hy, rfl⟩)
  · rintro i _ ⟨y, hy, rfl⟩; exact ⟨b' i y, hV i _ hy, rfl⟩
  · intro k hk
    obtain ⟨u, hu, z, hz, e⟩ := Submodule.mem_sup.1 (hf k hk)
    exact Submodule.mem_sup.2 ⟨q ⟨u, VY hu⟩, ⟨_, hu, rfl⟩, q ⟨z, ZY hz⟩, ⟨_, hz, rfl⟩,
      (q.map_add _ _).symm.trans (congrArg q (Subtype.ext e))⟩
end InducedModule.ArchimedeanIrreducibilityStep
end
end
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule
namespace ArchimedeanIrreducibilityStep
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.BadulescuRenardClassification (PrincipalSeriesSubmodule₂ iwasawa_decomposition₂ ex_P InP)
open AutomorphicRepresentation (HasLeviBlocks)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent IsAdelicLieCompactSubmodule)
open RamanujanSelberg (GK)
open LocalHarmonicAnalysis.Lr.P (InducedFromLeviSubmodule tn E)
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ} {π : ∀ i, Cusp K (Fin (m i))}
  {C : Subgroup (GK K (∑ i, m i))} {φ : Fa K (∑ i, m i)}
theorem mem_van : φ ∈ inducedVanishingOn π C ↔ φ ∈ globalInducedModule π ∧ ∀ k ∈ C, slc (rt k φ) = 0 := by
  simp only [inducedVanishingOn, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]; rfl
theorem van_of (h : φ ∈ globalInducedModule π) (e : ∀ y, ∀ k ∈ C, φ (adelicBlockDiagonal₂ y * k) = 0) : φ ∈ inducedVanishingOn π C :=
  mem_van.2 ⟨h, fun k hk => funext fun y => by
    show (dlt y)⁻¹ * φ (adelicBlockDiagonal₂ y * k) = 0
    rw [e y k hk, mul_zero]⟩
theorem i0 : InducedModuleBasicProperties := asI0 grp finC
theorem van_lev (h : ∀ i, 0 < m i) (le : C ≤ StandardMaximalCompactAdelic K _) (hφ : φ ∈ inducedVanishingOn π C) {p p' y y'} (q : HasAdelicLeviComponent p y) (q' : HasAdelicLeviComponent p' y') {k}
    (hk : k ∈ C) : φ (p * p' * k) = 0 := by
  rw [((i0 K r m h π).2.1 φ hφ.1 k (le hk)).2.2 _ _ ((grp K r m).2.2.2.2.2.2.1 _ _ _ _ q q'), (mem_van.1 hφ).2 k hk]
  simp
variable {𝕜 : Type} [RCLike 𝕜] {J : ∀ n, GLn n 𝕜 →* GK K n} {R : ∀ n, GK K n →* GLn n 𝕜}
theorem van_B (h : ∀ i, 0 < m i) (P : PlaceInclusionData J R fun n => UnitaryMaximalCompact 𝕜 (Fin n)) (le : C ≤ StandardMaximalCompactAdelic K _) (hφ : φ ∈ inducedVanishingOn π C) (y) {k k'}
    (e : R _ k = 1) (hk : k * k' ∈ C) {b l} (q : InP (blks h) (blockOrderIso h) l b) : φ (adelicBlockDiagonal₂ y * k * J _ b * k') = 0 := by
  rw [mul_assoc (adelicBlockDiagonal₂ y), ← P.commuteOfEqOne₂ _ _ _ e, ← mul_assoc, mul_assoc _ k]
  exact van_lev h le hφ ((grp K r m).2.1 y) (P.levJ r m _ _ ((ArchimedeanSpan.inParabolic_blocks_iff_levi h l b).1 q)) hk
theorem van_J (h : ∀ i, 0 < m i) (P : PlaceInclusionData J R fun n => UnitaryMaximalCompact 𝕜 (Fin n)) (le : C ≤ StandardMaximalCompactAdelic K _)
    (hJ : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin (∑ i, m i)), J _ k ∈ C) (hφ : φ ∈ inducedVanishingOn π C) (y) {k} (hk : k ∈ C) (a) :
    φ (adelicBlockDiagonal₂ y * k * J _ a) = 0 := by
  obtain ⟨b, κ, hκ, hb, e⟩ := iwasawa_decomposition₂ (R _ k * a)
  obtain ⟨l, q, -⟩ := ex_P (β := blks h) (blockOrderIso h) hb
  have := van_B h P le hφ y (k := k * (J _ (R _ k))⁻¹) (k' := J _ κ) (by rw [map_mul, map_inv, P.sec, mul_inv_cancel])
    (mul_mem (mul_mem hk (inv_mem (hJ _ (P.kR _ _ (le hk))))) (hJ _ hκ)) q
  rw [mul_assoc _ (J _ b), ← map_mul, ← e, map_mul] at this
  simpa [mul_assoc] using this
theorem lieD_eq_zero_of_vanish {H : Type} [Group H] {n : ℕ} {j : GLn n 𝕜 →* H} {X} {f : H → ℂ} {g} (e : ∀ t, f (g * j (matrixExpGL X t)) = 0) :
    lieDerivativeAlong j X f g = 0 := by simp [lieDerivativeAlong, e]
theorem step (hA : AbstractSimpleModuleCriterion) (hT : TensorProductSimple) (h : ∀ i, 0 < m i) (v : ArchimedeanSpan.Env J R) {M} (D : ArchimedeanLocalData h π J M)
    (sp : globalInducedModule π ≤ Submodule.span ℂ {φ | ∃ T,
      IsArchimedeanModuleMap (J _) (InducedFromLeviSubmodule (β := blks h) (blockOrderIso h) (tn (β := blks h) M)) (globalInducedModule π) T ∧
      (∀ F ∈ InducedFromLeviSubmodule (β := blks h) (blockOrderIso h) (tn (β := blks h) M), E (β := blks h) (blockOrderIso h) F = 0 →
        ∀ k ∈ StandardMaximalCompactAdelic K _, R _ k = 1 → slc (rt k (T F)) = 0) ∧ φ ∈ (InducedFromLeviSubmodule (β := blks h) (blockOrderIso h) (tn (β := blks h) M)).map T})
    (s : Simp (InducedFromLeviSubmodule (β := blks h) (blockOrderIso h) (tn (β := blks h) M))) (le : C ≤ StandardMaximalCompactAdelic K _)
    (hJ : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin (∑ i, m i)), J _ k ∈ C) (V) (VY : V ≤ globalInducedModule π) (sV : IsAdelicLieCompactSubmodule V) (f) (hf : f ∈ globalInducedModule π)
    (hk : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin (∑ i, m i)), rt (J _ k) f ∈ V ⊔ inducedVanishingOn π (C ⊓ (R _).ker)) : f ∈ V ⊔ inducedVanishingOn π C := by
  obtain ⟨hM, χ, P, Φ, d1, d2, -, d3, d4⟩ := D
  have P := v.plc
  have gk := isGK_induced_tensor (β := blks h) (blockOrderIso h) fun i => (hM i).1.1
  have ir := irr_quo d1 d2 gk d3 d4 s
  obtain ⟨a, A⟩ := exAct gk
  choose D hD using fun X => TypeSpaceFiniteDim.exists_linearMap_eq_lieDeriv (J (∑ i, m i)) X (globalInducedModule π) fun φ hφ g => by
    have := (AutomorphicRepresentationsGL.Loc.hasDerivAt_lD_of_smoothG (v.sm _ φ (((i0 K r m h π).1 φ).1 hφ).1 g) X 1).differentiableAt
    simp only [one_mul] at this
    exact this.hasDerivAt
  let b : Gen 𝕜 (∑ i, m i) → Fa K (∑ i, m i) →ₗ[ℂ] Fa K (∑ i, m i) := Sum.elim (fun k => Loc.rtL (J _ k.1)) D
  have st (U) (l : U ≤ globalInducedModule π) (sU : IsAdelicLieCompactSubmodule U) : ∀ i, ∀ x ∈ U, b i x ∈ U
    | .inl k, x, hx => AutomorphicRepComparison.InvariantPairing.isCompactStable_of_adelicSubmodule sU _ (P.kJ _ _ k.2) x hx
    | .inr X, x, hx => by
      show D X x ∈ U
      rw [hD X x (l hx)]; exact v.st _ U sU x hx X
  have sY := st _ le_rfl (asSt grp finC placeStructure_holds i0 K r m h π)
  have le' : C ⊓ (R _).ker ≤ StandardMaximalCompactAdelic K _ := inf_le_left.trans le
  refine simple_criterion_operator_family_submodule hA a b _ (E (β := blks h) (blockOrderIso h)) (globalInducedModule π) (inducedVanishingOn π C) (inducedVanishingOn π (C ⊓ (R _).ker))
    {i | IsParabolicGenerator (β := blks h) (blockOrderIso h) i} (Set.range .inl)
    {T | IsArchimedeanModuleMap (J _) (InducedFromLeviSubmodule (β := blks h) (blockOrderIso h) (tn (β := blks h) M)) (globalInducedModule π) T ∧
      (∀ F ∈ InducedFromLeviSubmodule (β := blks h) (blockOrderIso h) (tn (β := blks h) M), E (β := blks h) (blockOrderIso h) F = 0 →
        ∀ k ∈ StandardMaximalCompactAdelic K _, R _ k = 1 → slc (rt k (T F)) = 0)}
    (A.st gk) sY (fun i x hx => van_of (sY i x hx.1) fun y k hk => ?_)
    (fun x hx => mem_van.2 ⟨hx.1, fun k hk => (mem_van.1 hx).2 k hk.1⟩) inf_le_left
    (fun T t x hx => ⟨(t.1 x hx).1, fun e => mem_van.2 ⟨(t.1 x hx).1, fun k hk => t.2 x hx e k (le hk.1) hk.2⟩, fun i => ?_⟩)
    s.1 (A.sim ir) (A.schur_of_irreducible_lieCompactModule ir) (sp.trans (Submodule.span_mono fun φ ⟨T, t1, t2, t3⟩ => ⟨T, ⟨t1, t2⟩, t3⟩))
    (fun i hi => ⟨A.zl i hi, fun x hx => van_of (sY i x hx.1) fun y k hk => ?_⟩)
    (A.s2 hT fun i => (hM i).1) (A.c2 hT (fun i => (hM i).1) s.1)
    (fun U l sU x hx => mem_van.2 ⟨(l hx).1, fun k hk => ?_⟩) A.nk V VY (st V VY sV) f hf ?_
  · rcases i with κ | X
    · exact van_J h P le hJ hx y hk κ.1
    · show D X x _ = 0
      rw [hD X x hx.1]; exact lieD_eq_zero_of_vanish fun t => van_J h P le hJ hx y hk _
  · rcases i with κ | X
    · rw [A.kk]; exact (t.1 x hx).2.1 _ κ.2
    · show _ = D X _
      rw [A.dd _ _ hx, hD X _ (t.1 x hx).1]; exact (t.1 x hx).2.2 X
  · have z {c l} (q : InP (blks h) (blockOrderIso h) l c) : x (adelicBlockDiagonal₂ y * k * J _ c) = 0 := by
      have := van_B h P le' hx y (k' := 1) hk.2 (by rwa [mul_one]) q
      rwa [mul_one] at this
    rcases i with κ | X
    · obtain ⟨l, q⟩ := hi
      exact z q
    · show D X x _ = 0
      rw [hD X x hx.1]; exact lieD_eq_zero_of_vanish fun t => let ⟨l, q⟩ := hi t; z q
  · have c := P.kR _ _ (le hk)
    have := (mem_van.1 (l (sU (.inl ⟨_, c⟩) x hx))).2 (k * (J _ (R _ k))⁻¹)
      ⟨C.mul_mem hk (C.inv_mem (hJ _ c)), by
        show R _ _ = 1
        rw [map_mul, map_inv, P.sec, mul_inv_cancel]⟩
    rw [← this]
    congr 1
    funext g
    show x (g * k) = x (g * (k * (J _ (R _ k))⁻¹) * J _ (R _ k))
    simp [mul_assoc]
  · rintro _ ⟨k, rfl⟩; exact hk k.1 k.2
end ArchimedeanIrreducibilityStep
theorem asSta : ArchimedeanStepImplication := fun hA hT hI K _ _ r m h π =>
  ⟨fun w M D s C le hJ V VY sV f hf hk => ArchimedeanIrreducibilityStep.step hA hT h ((ArchimedeanSpan.env finC placeStructure_holds).1 w) D ((hI K r m h π).1 w M
      fun i => ⟨(D.1 i).1.1, (D.1 i).2⟩) s le hJ V VY sV f hf hk,
    fun w M D s C le hJ V VY sV f hf hk => ArchimedeanIrreducibilityStep.step hA hT h ((ArchimedeanSpan.env finC placeStructure_holds).2 w) D ((hI K r m h π).2 w M
      fun i => ⟨(D.1 i).1.1, (D.1 i).2⟩) s le hJ V VY sV f hf hk⟩
end InducedModule
end
end
