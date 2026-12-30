import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.CompactSubgroupsHaarMeasures
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.ParabolicSubgroups
import Gln.Functoriality.SmallRank.PadicGroups.WhittakerTensorProducts.MultilinearImages
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.Statements02
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.FixedUniformiser
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Fl
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
abbrev LocalGLFunctions (n : ℕ) (w : Ov v) := GL (Fin n) (Fv E w.1) → ℂ
def ins (w : Ov v) : GL (Fin n) (Fv E w.1) →* LocalSiegelLevi n v :=
  (glE (Fin n) v).symm.toMonoidHom.comp (MonoidHom.mulSingle (fun u : Ov v => GL (Fin n) (Fv E u.1)) w)
theorem placeComponent_placeInsertion (w u : Ov v) (g : GL (Fin n) (Fv E w.1)) :
    gw u (ins w g) = Pi.mulSingle (M := fun u : Ov v => GL (Fin n) (Fv E u.1)) w g u := by
  change gw u ((glE (Fin n) v).symm (Pi.mulSingle w g)) = _
  rw [semilocalGLEquivPi_symm_apply, placeComponent_mkGL]
theorem placeComponent_placeInsertion_self (w : Ov v) (g : GL (Fin n) (Fv E w.1)) : gw w (ins w g) = g := by
  rw [placeComponent_placeInsertion, Pi.mulSingle_eq_same]
theorem placeComponent_placeInsertion_of_ne {w u : Ov v} (h : u ≠ w) (g : GL (Fin n) (Fv E w.1)) : gw u (ins w g) = 1 := by
  rw [placeComponent_placeInsertion, Pi.mulSingle_eq_of_ne h]
theorem tensorOverPlaces_apply (W : ∀ w : Ov v, LocalGLFunctions n w) (a : LocalSiegelLevi n v) : tensorOverPlaces W a = ∏ w, W w (gw w a) := rfl
theorem rt_tensorOverPlaces₃ (W : ∀ w : Ov v, LocalGLFunctions n w) (a : LocalSiegelLevi n v) :
    rt a (tensorOverPlaces W) = tensorOverPlaces fun w => rt (gw w a) (W w) := by
  funext g; simp [tensorOverPlaces, rt, map_mul]
theorem tensorOverPlaces_one (W : ∀ w : Ov v, LocalGLFunctions n w) : tensorOverPlaces W 1 = ∏ w, W w 1 := by simp [tensorOverPlaces]
theorem tensorOverPlaces_update (W : ∀ w : Ov v, LocalGLFunctions n w) (w : Ov v) (f : LocalGLFunctions n w) (a : LocalSiegelLevi n v) :
    tensorOverPlaces (Function.update W w f) a = f (gw w a) * ∏ u ∈ Finset.univ \ {w}, W u (gw u a) := by
  classical
  have e : ∀ u, Function.update W w f u (gw u a) = Function.update (fun u => W u (gw u a)) w (f (gw w a)) u :=
    fun u => Function.apply_update (fun u (F : LocalGLFunctions n u) => F (gw u a)) W w f u
  simp only [tensorOverPlaces, e]
  rw [Finset.prod_update_of_mem (Finset.mem_univ w)]
def tensorLinearAt (W : ∀ w : Ov v, LocalGLFunctions n w) (w : Ov v) : LocalGLFunctions n w →ₗ[ℂ] FnL n v where
  toFun f := tensorOverPlaces (Function.update W w f)
  map_add' f g := funext fun a => by simp only [tensorOverPlaces_update, Pi.add_apply]; ring
  map_smul' c f := funext fun a => by
    simp only [tensorOverPlaces_update, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
theorem tenL_apply_eq_tensorOverPlaces_update (W : ∀ w : Ov v, LocalGLFunctions n w) (w : Ov v) (f : LocalGLFunctions n w) :
    tensorLinearAt W w f = tensorOverPlaces (Function.update W w f) := rfl
theorem rightTranslate_placeInsertion_tensorOverPlaces (W : ∀ w : Ov v, LocalGLFunctions n w) (w : Ov v) (f : LocalGLFunctions n w) (g : GL (Fin n) (Fv E w.1)) :
    rt (ins w g) (tensorOverPlaces (Function.update W w f)) = tensorOverPlaces (Function.update W w (rt g f)) := by
  rw [rt_tensorOverPlaces₃]; congr 1; funext u
  by_cases h : u = w
  · subst h; simp [placeComponent_placeInsertion_self]
  · simp [placeComponent_placeInsertion_of_ne h, Function.update_of_ne h, rightTranslate_one₃]
theorem eval_superdiagonalSum (w : Ov v) (M : Matrix (Fin n) (Fin n) (SemilocalCompletion v)) : evO w (supA M) = supA (M.map (evO w)) := by
  classical
  simp only [supA, map_sum, apply_ite (evO w), map_zero, Matrix.map_apply]
theorem superdiagonalSum_one₄ {A : Type} [CommRing A] : supA (1 : Matrix (Fin n) (Fin n) A) = 0 := by
  classical
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split_ifs with h
  · exact one_apply_ne (ne_of_lt h.lt)
  · rfl
theorem psiA_supA_placeInsertion (ψ : Psi v) (w : Ov v) (u : GL (Fin n) (Fv E w.1)) :
    semilocalAddChar₂ ψ (supA (ins w u).val) = (ψ w (supA u.val) : ℂ) := by
  classical
  rw [semilocalAddChar₂, Finset.prod_eq_single w]
  · rw [eval_superdiagonalSum, ← placeComponent_val, placeComponent_placeInsertion_self]
  · intro u' _ h
    rw [eval_superdiagonalSum, ← placeComponent_val, placeComponent_placeInsertion_of_ne h, Units.val_one, superdiagonalSum_one₄, AddChar.map_zero_eq_one, Circle.coe_one]
  · simp
theorem uniT_placeInsertion {w : Ov v} {u : GL (Fin n) (Fv E w.1)} (h : UniT u) : UniT (ins w u) :=
  unitriangular_iff_components.2 fun u' => by
    by_cases e : u' = w
    · subst e; rwa [placeComponent_placeInsertion_self]
    · rw [placeComponent_placeInsertion_of_ne e]; exact UniT.one
end UnitaryLift.Fl
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Fl
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem tensorOverPlaces_update_apply [DecidableEq (Ov v)] (W : ∀ w : Ov v, LocalGLFunctions n w) (w : Ov v) (f : LocalGLFunctions n w) (a : LocalSiegelLevi n v) :
    tensorOverPlaces (Function.update W w f) a = f (gw w a) * ∏ u ∈ Finset.univ \ {w}, W u (gw u a) := by
  have e : ∀ u, Function.update W w f u (gw u a) = Function.update (fun u => W u (gw u a)) w (f (gw w a)) u :=
    fun u => Function.apply_update (fun u (F : LocalGLFunctions n u) => F (gw u a)) W w f u
  simp only [tensorOverPlaces, e]
  rw [Finset.prod_update_of_mem (Finset.mem_univ w)]
def tensorMultilinear (n : ℕ) (v : V E) : MultilinearMap ℂ (fun w : Ov v => LocalGLFunctions n w) (FnL n v) where
  toFun := tensorOverPlaces
  map_update_add' X w f g := funext fun a => by simp only [tensorOverPlaces_update_apply, Pi.add_apply]; ring
  map_update_smul' X w c f := funext fun a => by simp only [tensorOverPlaces_update_apply, Pi.smul_apply, smul_eq_mul]; ring
theorem tenM_apply_eq_tensorOverPlaces (X : ∀ w : Ov v, LocalGLFunctions n w) : tensorMultilinear n v X = tensorOverPlaces X := rfl
theorem multilinear_mem_span_image {ι : Type} [Fintype ι] {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    {X : Type} [AddCommGroup X] [Module ℂ X] (T : MultilinearMap ℂ V X) (s : ∀ i, Set (V i)) (Y : ∀ i, V i)
    (hY : ∀ i, Y i ∈ Submodule.span ℂ (s i)) : T Y ∈ Submodule.span ℂ (T '' {x | ∀ i, x i ∈ s i}) := by
  suffices H : ∀ S : Finset ι, ∀ Y : ∀ i, V i, (∀ i ∈ S, Y i ∈ Submodule.span ℂ (s i)) → (∀ i ∉ S, Y i ∈ s i) →
      T Y ∈ Submodule.span ℂ (T '' {x | ∀ i, x i ∈ s i}) from H Finset.univ Y (fun i _ => hY i) (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun Y _ h => Submodule.subset_span ⟨Y, fun i => h i (Finset.notMem_empty i), rfl⟩
  | insert i S hi ih =>
    intro Y h1 h2
    have base : ∀ y ∈ s i, T (Function.update Y i y) ∈ Submodule.span ℂ (T '' {x | ∀ i, x i ∈ s i}) := by
      intro y hy
      refine ih _ (fun j hj => ?_) (fun j hj => ?_)
      · rw [Function.update_of_ne (fun e : j = i => hi (by rw [← e]; exact hj))]; exact h1 j (Finset.mem_insert_of_mem hj)
      · by_cases e : j = i
        · subst e; simpa using hy
        · rw [Function.update_of_ne e]; exact h2 j (by simp [e, hj])
    have key : ∀ y ∈ Submodule.span ℂ (s i), T (Function.update Y i y) ∈ Submodule.span ℂ (T '' {x | ∀ i, x i ∈ s i}) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy => exact base y hy
      | zero => rw [T.map_update_zero]; exact zero_mem _
      | add a b _ _ ha hb => rw [T.map_update_add]; exact add_mem ha hb
      | smul c a _ ha => rw [T.map_update_smul]; exact Submodule.smul_mem _ _ ha
    simpa using key (Y i) (h1 i (Finset.mem_insert_self i S))
theorem tensorOverPlaces_mem {P : ∀ w : Ov v, Submodule ℂ (LocalGLFunctions n w)} {X : ∀ w : Ov v, LocalGLFunctions n w} (h : ∀ w, X w ∈ P w) :
    tensorOverPlaces X ∈ PlaceTensorSpan P := Submodule.subset_span ⟨X, h, rfl⟩
theorem whittaker_functional_unique_tensor (ψ : Psi v) (P : ∀ w : Ov v, Submodule ℂ (LocalGLFunctions n w))
    (hU : ∀ w (L : LocalGLFunctions n w →ₗ[ℂ] ℂ), (∀ u, UniT u → ∀ W ∈ P w, L (rt u W) = (ψ w (supA u.val) : ℂ) * L W) →
      ∃ c : ℂ, ∀ W ∈ P w, L W = c * W 1)
    (hne : ∀ w, ∃ W ∈ P w, W 1 ≠ 0)
    (lam : FnL n v →ₗ[ℂ] ℂ) (hl : ∀ u, UniT u → ∀ W ∈ PlaceTensorSpan P, lam (rt u W) = semilocalAddChar₂ ψ (supA u.val) * lam W) :
    ∃ c : ℂ, ∀ W ∈ PlaceTensorSpan P, lam W = c * W 1 := by
  choose f0 hf0 hf1 using hne
  have one : ∀ (X : ∀ w, LocalGLFunctions n w), (∀ w, X w ∈ P w) → ∀ w,
      lam (tensorOverPlaces X) = X w 1 / f0 w 1 * lam (tensorOverPlaces (Function.update X w (f0 w))) := by
    intro X hX w
    obtain ⟨c, hc⟩ := hU w (lam ∘ₗ tensorLinearAt X w) fun u hu W hW => by
      simp only [LinearMap.comp_apply, tenL_apply_eq_tensorOverPlaces_update]
      rw [← rightTranslate_placeInsertion_tensorOverPlaces, hl _ (uniT_placeInsertion hu) _ (tensorOverPlaces_mem fun u' => ?_), psiA_supA_placeInsertion]
      by_cases e : u' = w
      · subst e; simpa using hW
      · simpa [Function.update_of_ne e] using hX u'
    have h1 := hc (X w) (hX w)
    have h2 := hc (f0 w) (hf0 w)
    simp only [LinearMap.comp_apply, tenL_apply_eq_tensorOverPlaces_update, Function.update_eq_self] at h1 h2
    rw [h1, h2]; field_simp [hf1 w]
  have ind : ∀ S : Finset (Ov v), ∀ X : ∀ w, LocalGLFunctions n w, (∀ w, X w ∈ P w) →
      lam (tensorOverPlaces X) = (∏ w ∈ S, X w 1 / f0 w 1) * lam (tensorOverPlaces (S.piecewise f0 X)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro X _; simp
    | insert w S hw ih =>
      intro X hX
      have hY : ∀ u, S.piecewise f0 X u ∈ P u := fun u => by
        by_cases h : u ∈ S
        · rw [Finset.piecewise_eq_of_mem _ _ _ h]; exact hf0 u
        · rw [Finset.piecewise_eq_of_notMem _ _ _ h]; exact hX u
      rw [ih X hX, one _ hY w, Finset.piecewise_eq_of_notMem _ _ _ hw, ← Finset.piecewise_insert,
        Finset.prod_insert hw]
      ring
  refine ⟨lam (tensorOverPlaces f0) / ∏ w, f0 w 1, fun W hW => ?_⟩
  induction hW using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨X, hX, rfl⟩ := hx
    rw [ind Finset.univ X hX, Finset.piecewise_univ, tensorOverPlaces_one, Finset.prod_div_distrib]
    ring
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, ha, hb, Pi.add_apply]; ring
  | smul c a _ ha => rw [map_smul, ha, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
end UnitaryLift.Fl
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Fl
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
structure IsGoodWhittakerSpace {w : Pl E} (ψ : AddChar (Fv E w) Circle) (P : Submodule ℂ (GL (Fin n) (Fv E w) → ℂ)) : Prop where
  rinv : IsRightInvariantSpace P
  sm : ∀ W ∈ P, FSmooth W
  wh : ∀ W ∈ P, IsWhittakerFunctionGL ψ W
  fd : ∀ m, 0 < m → ∃ X : Submodule ℂ (GL (Fin n) (Fv E w) → ℂ), FiniteDimensional ℂ X ∧
    ∀ W ∈ P, (∀ j ∈ PrincipalCongruenceSubgroupGL w (Fin n) m, rt j W = W) → W ∈ X
  uniq : ∀ L : (GL (Fin n) (Fv E w) → ℂ) →ₗ[ℂ] ℂ, (∀ u, UniT u → ∀ W ∈ P, L (rt u W) = ψ (supA u.val) * L W) →
    ∃ c : ℂ, ∀ W ∈ P, L W = c * W 1
  ne : ∃ W ∈ P, W 1 ≠ 0
  fg : ∃ S : Finset (GL (Fin n) (Fv E w) → ℂ), (∀ W ∈ S, W ∈ P) ∧
    Submodule.span ℂ {W | ∃ a, ∃ W' ∈ S, W = rt a W'} = P
def ProductCongruenceSubgroup (n : ℕ) (v : V E) (m : ℕ) : Subgroup (LocalSiegelLevi n v) := ⨅ w : Ov v, (PrincipalCongruenceSubgroupGL w.1 (Fin n) m).comap (gw w)
theorem mem_productCongruenceSubgroup {m : ℕ} {g : LocalSiegelLevi n v} : g ∈ ProductCongruenceSubgroup n v m ↔ ∀ w, gw w g ∈ PrincipalCongruenceSubgroupGL w.1 (Fin n) m := by
  simp [ProductCongruenceSubgroup, Subgroup.mem_iInf]
theorem isCompact_productCongruenceSubgroup (m : ℕ) : IsCompact (ProductCongruenceSubgroup n v m : Set (LocalSiegelLevi n v)) := by
  have e : (ProductCongruenceSubgroup n v m : Set (LocalSiegelLevi n v)) = (glE (Fin n) v) ⁻¹' Set.pi Set.univ fun w => (PrincipalCongruenceSubgroupGL w.1 (Fin n) m : Set _) := by
    ext g; simp [mem_productCongruenceSubgroup]
  rw [e]
  exact (glE (Fin n) v).toHomeomorph.isCompact_preimage.2 (isCompact_univ_pi fun w => principalCongruenceSubgroupGL_compact m)
theorem exists_productCongruenceSubgroup_subset {U : Set (LocalSiegelLevi n v)} (hU : U ∈ 𝓝 1) : ∃ m, 0 < m ∧ ∀ g ∈ ProductCongruenceSubgroup n v m, g ∈ U := by
  have h1 : (glE (Fin n) v).symm ⁻¹' U ∈ 𝓝 (1 : ∀ w : Ov v, GL (Fin n) (Fv E w.1)) :=
    (glE (Fin n) v).symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hU)
  rw [nhds_pi, Filter.mem_pi] at h1
  obtain ⟨I, -, t, ht, hts⟩ := h1
  choose m hm using fun w => exists_principalCongruenceSubgroupGL (ht w)
  refine ⟨∑ w, m w + 1, by omega, fun g hg => ?_⟩
  have le : ∀ w, m w ≤ ∑ w, m w + 1 := fun w =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)).trans (Nat.le_succ _)
  have := hts (show glE (Fin n) v g ∈ I.pi t from fun w _ => hm w _ (principalCongruenceSubgroupGL_anti (le w) (mem_productCongruenceSubgroup.1 hg w)))
  simpa using this
theorem rightInvariant_placeTensorSpan {P : ∀ w : Ov v, Submodule ℂ (LocalGLFunctions n w)} (h : ∀ w, IsRightInvariantSpace (P w)) : IsRightInvariantSpace (PlaceTensorSpan P) :=
  isRightInvariantSpace_span fun a f hf => by
    obtain ⟨X, hX, rfl⟩ := hf
    rw [rt_tensorOverPlaces₃]; exact Submodule.subset_span ⟨_, fun w => h w _ _ (hX w), rfl⟩
theorem smooth_tensorOverPlaces {X : ∀ w : Ov v, LocalGLFunctions n w} (h : ∀ w, FSmooth (X w)) : FSmooth (tensorOverPlaces X) := by
  refine smooth_iff_exists_open_subgroup.2 ⟨⨅ w, (stab (X w)).comap (gw w), ?_, fun j hj => ?_⟩
  · rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun w => (h w).preimage (continuous_semilocalGLComponent w)
  · rw [rt_tensorOverPlaces₃]; congr 1; funext w
    exact (Subgroup.mem_iInf.1 hj w : _)
theorem whL_tensorOverPlaces {ψ : Psi v} {X : ∀ w : Ov v, LocalGLFunctions n w} (h : ∀ w, IsWhittakerFunctionGL (ψ w) (X w)) : WhL ψ (tensorOverPlaces X) := by
  intro u hu a
  simp only [tensorOverPlaces_apply, map_mul, semilocalAddChar₂]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [h w _ (unitriangular_iff_components.1 hu w), eval_superdiagonalSum, placeComponent_val]
theorem isWhittaker_of_mem_placeTensorSpan {ψ : Psi v} {P : ∀ w : Ov v, Submodule ℂ (LocalGLFunctions n w)} (h : ∀ w, ∀ W ∈ P w, IsWhittakerFunctionGL (ψ w) W)
    {W} (hW : W ∈ PlaceTensorSpan P) : WhL ψ W := by
  induction hW using Submodule.span_induction with
  | mem x hx => obtain ⟨X, hX, rfl⟩ := hx; exact whL_tensorOverPlaces fun w => h w _ (hX w)
  | zero => intro u _ a; simp
  | add x y _ _ hx hy => intro u hu a; simp [hx u hu a, hy u hu a, mul_add]
  | smul c x _ hx => intro u hu a; simp [hx u hu a, mul_left_comm]
theorem fSmooth_of_mem_PV {P : ∀ w : Ov v, Submodule ℂ (LocalGLFunctions n w)} (h : ∀ w, ∀ W ∈ P w, FSmooth W) {W} (hW : W ∈ PlaceTensorSpan P) :
    FSmooth W :=
  smooth_of_mem_span (by rintro _ ⟨X, hX, rfl⟩; exact smooth_tensorOverPlaces fun w => h w _ (hX w)) hW
end UnitaryLift.Fl
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Fl
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem smooth_rep {H : Type} [Group H] [TopologicalSpace H] {P : Submodule ℂ (H → ℂ)} (hR : IsRightInvariantSpace P)
    (h : ∀ W ∈ P, FSmooth W) : Smooth hR.rep := fun W => by
  have : FSmooth W.1 := h _ W.2
  unfold FSmooth at this
  convert this using 2; ext g; simp [Subtype.ext_iff]
variable {P : ∀ w : Ov v, Submodule ℂ (LocalGLFunctions n w)}
def tensorOnSubspaces (hR : ∀ w, IsRightInvariantSpace (P w)) : MultilinearMap ℂ (fun w => P w) (PlaceTensorSpan P) :=
  ((tensorMultilinear n v).compLinearMap fun w => (P w).subtype).codRestrict _ fun x => tensorOverPlaces_mem fun w => (x w).2
theorem tenP_coe_eq_tensorOverPlaces (hR : ∀ w, IsRightInvariantSpace (P w)) (x : ∀ w, P w) : (tensorOnSubspaces hR x).1 = tensorOverPlaces fun w => (x w).1 := rfl
theorem mem_span_range_tenP (hR : ∀ w, IsRightInvariantSpace (P w)) {W} (hW : W ∈ PlaceTensorSpan P) :
    (⟨W, hW⟩ : PlaceTensorSpan P) ∈ Submodule.span ℂ (Set.range (tensorOnSubspaces hR)) := by
  induction hW using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨X, hX, rfl⟩ := hx
    exact Submodule.subset_span ⟨fun w => ⟨X w, hX w⟩, rfl⟩
  | zero => exact zero_mem _
  | add x y hx hy a b => exact add_mem a b
  | smul c x hx a => exact Submodule.smul_mem _ c a
theorem admissible_placeTensorSpan (h : ∀ w, IsRightInvariantSpace (P w)) (hs : ∀ w, ∀ W ∈ P w, FSmooth W)
    (hfd : ∀ w m, 0 < m → ∃ X : Submodule ℂ (LocalGLFunctions n w), FiniteDimensional ℂ X ∧
      ∀ W ∈ P w, (∀ j ∈ PrincipalCongruenceSubgroupGL w.1 (Fin n) m, rt j W = W) → W ∈ X)
    (J : Subgroup (LocalSiegelLevi n v)) (hJ : IsOpen (J : Set (LocalSiegelLevi n v))) :
    ∃ X : Submodule ℂ (FnL n v), FiniteDimensional ℂ X ∧ ∀ W ∈ PlaceTensorSpan P, (∀ j ∈ J, rt j W = W) → W ∈ X := by
  obtain ⟨m, hm, hmJ⟩ := exists_productCongruenceSubgroup_subset (n := n) (v := v) (hJ.mem_nhds J.one_mem)
  have fdw : ∀ w, FiniteDimensional ℂ (fx (h w).rep (PrincipalCongruenceSubgroupGL w.1 (Fin n) m)) := fun w => by
    obtain ⟨X, hX, hXm⟩ := hfd w m hm
    refine FiniteDimensional.of_injective (V₂ := X)
      { toFun := fun x => ⟨x.1.1, hXm _ x.1.2 fun j hj => congrArg Subtype.val (x.2 j hj)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } fun x y e => by have := congrArg Subtype.val e; exact Subtype.ext (Subtype.ext this)
  have hR := rightInvariant_placeTensorSpan h
  have sY := smooth_rep hR fun W hW => fSmooth_of_mem_PV hs hW
  have hT : Eqv (fun w => (h w).rep) hR.rep (tensorOnSubspaces h) fun w => ins w := by
    intro x w k y
    apply Subtype.ext
    have e : ∀ y' : P w, (fun u => (Function.update x w y' u).1) = Function.update (fun u => (x u).1) w y'.1 :=
      fun y' => funext fun u => Function.apply_update (fun u (p : P u) => p.1) x w y' u
    simp only [tenP_coe_eq_tensorOverPlaces, IsRightInvariantSpace.rep_val, e, rightTranslate_placeInsertion_tensorOverPlaces]
  have hJ' : ∀ w : Ov v, ∀ k ∈ PrincipalCongruenceSubgroupGL w.1 (Fin n) m, ins w k ∈ ProductCongruenceSubgroup n v m := fun w k hk => mem_productCongruenceSubgroup.2 fun u => by
    by_cases e : u = w
    · subst e; rwa [placeComponent_placeInsertion_self]
    · rw [placeComponent_placeInsertion_of_ne e]; exact one_mem _
  have hK : ∀ j ∈ ProductCongruenceSubgroup n v m, ∃ k : ∀ w : Ov v, GL (Fin n) (Fv E w.1), (∀ w, k w ∈ PrincipalCongruenceSubgroupGL w.1 (Fin n) m) ∧
      ∀ y, hR.rep j (tensorOnSubspaces h y) = tensorOnSubspaces h fun w => (h w).rep (k w) (y w) := fun j hj =>
    ⟨fun w => gw w j, mem_productCongruenceSubgroup.1 hj, fun y => Subtype.ext (by simp only [IsRightInvariantSpace.rep_val, tenP_coe_eq_tensorOverPlaces, rt_tensorOverPlaces₃])⟩
  refine ⟨(Submodule.span ℂ (tensorOnSubspaces h '' {x | ∀ w, x w ∈ fx (h w).rep (PrincipalCongruenceSubgroupGL w.1 (Fin n) m)})).map (PlaceTensorSpan P).subtype,
    ?_, fun W hW hWJ => ?_⟩
  · have := fd_span (T := tensorOnSubspaces h) fun w => fx (h w).rep (PrincipalCongruenceSubgroupGL w.1 (Fin n) m)
    infer_instance
  · refine ⟨⟨W, hW⟩, fixed_span sY (isCompact_productCongruenceSubgroup m) (fun w => smooth_rep (h w) (hs w))
      (fun w => principalCongruenceSubgroupGL_compact m) hT hJ' hK (mem_span_range_tenP h hW)
      (fun j hj => Subtype.ext (hWJ j (hmJ j hj))), rfl⟩
theorem placeTensorSpan_finitely_generated (hR : ∀ w, IsRightInvariantSpace (P w)) (hg : ∀ w, ∃ S : Finset (LocalGLFunctions n w), (∀ W ∈ S, W ∈ P w) ∧
      Submodule.span ℂ {W | ∃ a, ∃ W' ∈ S, W = rt a W'} = P w) :
    ∃ S : Finset (FnL n v), Submodule.span ℂ {W | ∃ a, ∃ W' ∈ S, W = rt a W'} = PlaceTensorSpan P := by
  choose S hS1 hS2 using hg
  refine ⟨(Fintype.piFinset S).image tensorOverPlaces, le_antisymm (Submodule.span_le.2 ?_) ?_⟩
  · rintro _ ⟨a, _, hW', rfl⟩
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.1 hW'
    exact rightInvariant_placeTensorSpan hR a _ (tensorOverPlaces_mem fun w => hS1 w _ (Fintype.mem_piFinset.1 hX w))
  · rw [PlaceTensorSpan, Submodule.span_le]
    rintro _ ⟨X, hX, rfl⟩
    have := multilinear_mem_span_image (tensorMultilinear n v) (fun w => {W | ∃ a, ∃ W' ∈ S w, W = rt a W'}) X fun w => by rw [hS2 w]; exact hX w
    refine Submodule.span_mono ?_ this
    rintro _ ⟨Y, hY, rfl⟩
    choose a W' hW' e using hY
    refine ⟨semilocalGLOfComponents a, tensorOverPlaces W', Finset.mem_image.2 ⟨W', Fintype.mem_piFinset.2 hW', rfl⟩, ?_⟩
    rw [tenM_apply_eq_tensorOverPlaces, rt_tensorOverPlaces₃]; congr 1; funext w; rw [e w, placeComponent_mkGL]
theorem good_placeTensorSpan {ψ : Psi v} (h : ∀ w, IsGoodWhittakerSpace (ψ w) (P w)) : IsAdmissibleWhittakerSpace ψ (PlaceTensorSpan P) where
  rinv := rightInvariant_placeTensorSpan fun w => (h w).rinv
  sm _ hW := fSmooth_of_mem_PV (fun w => (h w).sm) hW
  wh _ hW := isWhittaker_of_mem_placeTensorSpan (fun w => (h w).wh) hW
  adm J hJ := admissible_placeTensorSpan (fun w => (h w).rinv) (fun w => (h w).sm) (fun w => (h w).fd) J hJ
  uniq lam hl := whittaker_functional_unique_tensor ψ P (fun w L hL => (h w).uniq L hL) (fun w => (h w).ne) lam hl
  ne := by
    choose W0 hW0 h1 using fun w => (h w).ne
    intro e
    have := tensorOverPlaces_mem (P := P) hW0
    rw [e, Submodule.mem_bot] at this
    have := congrFun this 1
    rw [tensorOverPlaces_one, Pi.zero_apply, Finset.prod_eq_zero_iff] at this
    obtain ⟨w, -, hw⟩ := this
    exact h1 w hw
  fg := placeTensorSpan_finitely_generated (fun w => (h w).rinv) fun w => (h w).fg
end UnitaryLift.Fl
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Fl
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
def WhittakerDualMap (n : ℕ) (v : V E) : FnL n v →ₗ[ℂ] FnL n v := LinearMap.funLeft ℂ ℂ fun a => dSign n (SemilocalCompletion v) * stU a
theorem DU_apply_eq_dualU (W : FnL n v) : WhittakerDualMap n v W = dualWhittakerFunction₂ W := rfl
theorem dualWhittakerSpace_eq_map (P : Submodule ℂ (FnL n v)) : dualWhittakerSpace P = P.map (WhittakerDualMap n v) := rfl
theorem dualWhittakerFunction_injective : Function.Injective (dualWhittakerFunction₂ : FnL n v → FnL n v) := fun W W' h => funext fun a => by
  have := congrFun (congrArg dualWhittakerFunction₂ h) (sgU n (SemilocalCompletion v) * a)
  simpa only [dualFunction_dualFunction, ← mul_assoc, centralSign_mul_self, one_mul] using this
theorem dualWhittakerFunction_rightTranslate (x : LocalSiegelLevi n v) (W : FnL n v) : dualWhittakerFunction₂ (rt x W) = rt (stU x) (dualWhittakerFunction₂ W) := by
  rw [rightTranslate_dualU, outerInvolution_outerInvolution]
theorem dualInvolution_dSign : stU (dSign n (SemilocalCompletion v)) = dSign n (SemilocalCompletion v) * sgU n (SemilocalCompletion v) := by
  have := signDiagonal_mul_outerInvolution (n := n) (A := SemilocalCompletion v)
  calc stU (dSign n (SemilocalCompletion v)) = (dSign n (SemilocalCompletion v))⁻¹ * (dSign n (SemilocalCompletion v) * stU (dSign n (SemilocalCompletion v))) := by group
    _ = _ := by rw [this, dSign_inv]
theorem dualInvolution_conj_dSign (u : LocalSiegelLevi n v) : stU (dSign n (SemilocalCompletion v) * u * (dSign n (SemilocalCompletion v))⁻¹) =
    dSign n (SemilocalCompletion v) * stU u * (dSign n (SemilocalCompletion v))⁻¹ := by
  rw [outerInvolution_mul, outerInvolution_mul, outerInvolution_inv, dualInvolution_dSign]
  calc dSign n (SemilocalCompletion v) * sgU n (SemilocalCompletion v) * stU u * (dSign n (SemilocalCompletion v) * sgU n (SemilocalCompletion v))⁻¹
      = dSign n (SemilocalCompletion v) * (sgU n (SemilocalCompletion v) * stU u) * (sgU n (SemilocalCompletion v))⁻¹ * (dSign n (SemilocalCompletion v))⁻¹ := by group
    _ = dSign n (SemilocalCompletion v) * (stU u * sgU n (SemilocalCompletion v)) * (sgU n (SemilocalCompletion v))⁻¹ * (dSign n (SemilocalCompletion v))⁻¹ := by rw [centralSign_comm]
    _ = _ := by group
theorem isWhittaker_dualWhittakerFunction (hok : IsUnramifiedAdditiveDatum ψ) {W : FnL n v} (h : WhL ψ W) : WhL ψ (dualWhittakerFunction₂ W) := fun u hu a => by
  have e : dSign n (SemilocalCompletion v) * stU (u * a) =
      (dSign n (SemilocalCompletion v) * stU u * (dSign n (SemilocalCompletion v))⁻¹) * (dSign n (SemilocalCompletion v) * stU a) := by rw [outerInvolution_mul]; group
  show W _ = _ * W _
  rw [e, h _ (dual_uni hu).1, (dual_uni hu).2, semilocalChar_star hok]
theorem good_dualWhittakerSpace (hok : IsUnramifiedAdditiveDatum ψ) {P : Submodule ℂ (FnL n v)} (h : IsAdmissibleWhittakerSpace ψ P) : IsAdmissibleWhittakerSpace ψ (dualWhittakerSpace P) where
  rinv a W' hW' := by
    obtain ⟨W, hW, rfl⟩ := hW'
    show rt a (dualWhittakerFunction₂ W) ∈ _
    rw [rightTranslate_dualU]; exact ⟨_, h.rinv _ _ hW, rfl⟩
  sm W' hW' := by obtain ⟨W, hW, rfl⟩ := hW'; exact FSmooth.dualU (h.sm W hW)
  wh W' hW' := by obtain ⟨W, hW, rfl⟩ := hW'; exact isWhittaker_dualWhittakerFunction hok (h.wh W hW)
  adm J hJ := by
    obtain ⟨X, hX, hXW⟩ := h.adm (J.comap starInverseHom) (hJ.preimage continuous_outerInvolution)
    refine ⟨X.map (WhittakerDualMap n v), inferInstance, fun W' hW' hJW => ?_⟩
    obtain ⟨W, hW, rfl⟩ := hW'
    refine ⟨W, hXW W hW fun j hj => dualWhittakerFunction_injective ?_, rfl⟩
    have := hJW (stU j) hj
    change rt (stU j) (dualWhittakerFunction₂ W) = dualWhittakerFunction₂ W at this
    rwa [rightTranslate_dualU, outerInvolution_outerInvolution] at this
  uniq lam hl := by
    let d := dSign n (SemilocalCompletion v)
    obtain ⟨c, hc⟩ := h.uniq (lam ∘ₗ WhittakerDualMap n v ∘ₗ rtL d) fun u hu W hW => by
      simp only [LinearMap.comp_apply, DU_apply_eq_dualU]
      have e : rt d (rt u W) = rt (d * u * d⁻¹) (rt d W) := by rw [← rightTranslate_mul₂, ← rightTranslate_mul₂]; group
      show lam (dualWhittakerFunction₂ (rt d (rt u W))) = _ * lam (dualWhittakerFunction₂ (rt d W))
      rw [e, dualWhittakerFunction_rightTranslate, dualInvolution_conj_dSign, hl _ (dual_uni hu).1 (dualWhittakerFunction₂ (rt d W)) ⟨rt d W, h.rinv _ _ hW, rfl⟩, (dual_uni hu).2,
        semilocalChar_star hok]
    refine ⟨c, fun W' hW' => ?_⟩
    obtain ⟨W, hW, e⟩ := hW'
    have e' : dualWhittakerFunction₂ W = W' := e
    subst e'
    have := hc (rt d⁻¹ W) (h.rinv _ _ hW)
    simp only [LinearMap.comp_apply, DU_apply_eq_dualU] at this
    rw [show rtL d (rt d⁻¹ W) = W by rw [show rtL d (rt d⁻¹ W) = rt d (rt d⁻¹ W) from rfl, ← rightTranslate_mul₂, mul_inv_cancel,
      rightTranslate_one₃]] at this
    rw [this]
    simp only [rt, one_mul, dualWhittakerFunction₂, outerInvolution_one, mul_one, d, dSign_inv]
  ne := by
    obtain ⟨W, hW, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.ne
    intro e
    have := (Submodule.eq_bot_iff _).1 e (dualWhittakerFunction₂ W) ⟨W, hW, rfl⟩
    exact hne (dualWhittakerFunction_injective (this.trans (funext fun a => by simp [dualWhittakerFunction₂])).symm |>.symm)
  fg := by
    obtain ⟨S, hS⟩ := h.fg
    refine ⟨S.image dualWhittakerFunction₂, ?_⟩
    rw [dualWhittakerSpace_eq_map, ← hS, Submodule.map_span]
    congr 1
    ext W'
    constructor
    · rintro ⟨a, W', hW', rfl⟩
      obtain ⟨W, hWS, rfl⟩ := Finset.mem_image.1 hW'
      exact ⟨rt (stU a) W, ⟨stU a, W, hWS, rfl⟩, by rw [DU_apply_eq_dualU, dualWhittakerFunction_rightTranslate, outerInvolution_outerInvolution]⟩
    · rintro ⟨_, ⟨a, W, hW, rfl⟩, rfl⟩
      exact ⟨stU a, dualWhittakerFunction₂ W, Finset.mem_image_of_mem _ hW, by rw [DU_apply_eq_dualU, dualWhittakerFunction_rightTranslate]⟩
end UnitaryLift.Fl
end
end
