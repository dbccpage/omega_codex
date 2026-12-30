import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.SmoothIwasawa
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.ComplexStandardModules
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.IteratedInduction
section
open Matrix MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.P
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc
theorem rep {X X' : Type} {s : Finset (X × (X → ℂ))} {w : X → ℂ} (h : w = ∑ t ∈ s, w t.1 • t.2)
    (T : (X → ℂ) →ₗ[ℂ] (X' → ℂ)) (x) : T w x = ∑ t ∈ s, w t.1 * T t.2 x := by
  conv_lhs => rw [h]
  simp
theorem avg {X X' Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] (U : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ U] (a : Y → X → ℂ)
    (h : ∀ y, a y ∈ U) (c : ∀ x, Continuous fun y => a y x) : (fun x => ∫ y, a y x ∂μ) ∈ U ∧
      ∀ (T : (X → ℂ) →ₗ[ℂ] (X' → ℂ)) x, T (fun x => ∫ y, a y x ∂μ) x = ∫ y, T (a y) x ∂μ := by
  obtain ⟨s, h1, h2⟩ := interp U
  have k : ∀ (z : X × (X → ℂ) → ℂ), ∫ y, ∑ t ∈ s, a y t.1 * z t ∂μ = ∑ t ∈ s, (∫ y, a y t.1 ∂μ) * z t := fun z => by
    rw [integral_finsetSum _ fun t _ => ((c t.1).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).mul_const _]
    simp only [integral_mul_const]
  have e : (fun x => ∫ y, a y x ∂μ) = ∑ t ∈ s, (∫ y, a y t.1 ∂μ) • t.2 := funext fun x => by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← k]
    congr 1; funext y; exact rep (h2 _ (h y)) LinearMap.id x
  refine ⟨e ▸ U.sum_mem fun t ht => U.smul_mem _ (h1 t ht), fun T x => ?_⟩
  simp only [e, fun y => rep (h2 _ (h y)) T x, k]; simp
theorem dif {X X' : Type} (U : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ U] (a : ℝ → X → ℂ) (h : ∀ t, a t ∈ U)
    {a' : X → ℂ} (d : ∀ x, HasDerivAt (fun t => a t x) (a' x) 0) : a' ∈ U ∧
      ∀ (T : (X → ℂ) →ₗ[ℂ] (X' → ℂ)) x, HasDerivAt (fun t => T (a t) x) (T a' x) 0 := by
  obtain ⟨s, h1, h2⟩ := interp U
  have k : ∀ (z : X × (X → ℂ) → ℂ), HasDerivAt (fun y => ∑ t ∈ s, a y t.1 * z t) (∑ t ∈ s, a' t.1 * z t) 0 :=
    fun z => HasDerivAt.fun_sum fun t _ => (d t.1).mul_const _
  have e : a' = ∑ t ∈ s, a' t.1 • t.2 := funext fun x => by
    have := d x
    simp only [fun y => show a y x = _ from rep (h2 _ (h y)) LinearMap.id x] at this
    simpa using this.unique (k _)
  refine ⟨e ▸ U.sum_mem fun t ht => U.smul_mem _ (h1 t ht), fun T x => ?_⟩
  simp only [fun y => rep (h2 _ (h y)) T x, rep e T x]; exact k _
theorem exists_tensor_operator_pi {r : ℕ} {X : Fin r → Type} (T : ∀ i, (X i → ℂ) →ₗ[ℂ] (X i → ℂ)) :
    ∃ TT : ((∀ i, X i) → ℂ) →ₗ[ℂ] ((∀ i, X i) → ℂ), ∀ φ : ∀ i, X i → ℂ,
      TT (fun l => ∏ i, φ i (l i)) = fun l => ∏ i, T i (φ i) (l i) := by
  classical
  have k (S : Finset (Fin r)) : ∃ TT : ((∀ i, X i) → ℂ) →ₗ[ℂ] ((∀ i, X i) → ℂ), ∀ φ : ∀ i, X i → ℂ,
      TT (fun l => ∏ i, φ i (l i)) = fun l => ∏ i, (if i ∈ S then T i (φ i) else φ i) (l i) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨LinearMap.id, by simp⟩
    | insert i S hi ih =>
      obtain ⟨TT, e⟩ := ih
      let A : ((∀ i, X i) → ℂ) →ₗ[ℂ] ((∀ i, X i) → ℂ) := LinearMap.pi fun l =>
        LinearMap.proj (l i) ∘ₗ T i ∘ₗ LinearMap.funLeft ℂ ℂ (Function.update l i)
      refine ⟨A ∘ₗ TT, fun φ => funext fun l => ?_⟩
      rw [LinearMap.comp_apply, e]
      change T i (fun y => ∏ j, (if j ∈ S then T j (φ j) else φ j) (Function.update l i y j)) (l i) = _
      have : (fun y => ∏ j, (if j ∈ S then T j (φ j) else φ j) (Function.update l i y j)) =
          (∏ j ∈ Finset.univ.erase i, (if j ∈ insert i S then T j (φ j) else φ j) (l j)) • φ i := funext fun y => by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self, if_neg hi, mul_comm]
        congr 1
        exact Finset.prod_congr rfl fun j hj => by
          have := Finset.ne_of_mem_erase hj
          simp [this]
      rw [this, map_smul, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), if_pos (Finset.mem_insert_self _ _), mul_comm]
      rfl
  simpa using k Finset.univ
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
abbrev sK (f : G 𝕜 n → ℂ) := Submodule.span ℂ ((fun k => rt k f) '' UnitaryMaximalCompact 𝕜 (Fin n))
theorem sK_le_of_rt_mem {P : Submodule ℂ (G 𝕜 n → ℂ)} {f} (h : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), rt k f ∈ P) : sK f ≤ P :=
  Submodule.span_le.2 (by rintro _ ⟨k, hk, rfl⟩; exact h k hk)
theorem sec {P M : Submodule ℂ (G 𝕜 n → ℂ)} (hP : IsGK P) (hM : IsGK M) {T} (t : IsGKModuleMap (MonoidHom.id _) P M T)
    (on : ∀ w ∈ M, ∃ f ∈ P, T f = w) : ∃ S : (G 𝕜 n → ℂ) →ₗ[ℂ] (G 𝕜 n → ℂ), ∀ w ∈ M, S w ∈ P ∧ T (S w) = w ∧
      ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), S (rt k w) = rt k (S w) := by
  classical
  obtain ⟨s', hs'⟩ := (T.restrict fun f hf => (t f hf).1).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 fun w => let ⟨f, a, b⟩ := on w.1 w.2; ⟨⟨f, a⟩, Subtype.ext b⟩)
  obtain ⟨s, hs⟩ := (P.subtype ∘ₗ s').exists_extend
  have s1 (w) (hw : w ∈ M) : s w ∈ P ∧ T (s w) = w := by
    rw [show s w = (s' ⟨w, hw⟩).1 from LinearMap.congr_fun hs ⟨w, hw⟩]
    exact ⟨(s' _).2, congrArg Subtype.val (LinearMap.congr_fun hs' ⟨w, hw⟩)⟩
  let a (w : G 𝕜 n → ℂ) (k : MaximalCompactGL 𝕜 n) := rt k.1 (s (rt k.1⁻¹ w))
  have A (w) (hw : w ∈ M) : (∀ x, Continuous fun k => a w k x) ∧
      ∃ U ≤ P, FiniteDimensional ℂ U ∧ ∀ k, a w k ∈ U := by
    have : FiniteDimensional ℂ (sK w) := (hM w hw).2.1
    obtain ⟨q, h1, h2⟩ := interp (sK w)
    have m (t) (ht : t ∈ q) := hP _ (s1 _ (sK_le_of_rt_mem (hM w hw).2.2.1 (h1 t ht))).1
    have e (k : MaximalCompactGL 𝕜 n) : a w k = ∑ t ∈ q, w (t.1 * k.1⁻¹) • rt k.1 (s t.2) := funext fun x => by
      rw [Finset.sum_apply]; exact rep (h2 _ (rightTranslate_mem_span_translates w (inv_mem k.2))) (rtL k.1 ∘ₗ s) x
    have : ∀ t : q, FiniteDimensional ℂ (sK (s t.1.2)) := fun t => (m t t.2).2.1
    refine ⟨fun x => ?_, ⨆ t : q, sK (s t.1.2), iSup_le fun t => sK_le_of_rt_mem (m t t.2).2.2.1, inferInstance, fun k => ?_⟩
    · simp only [e, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rt]
      have := G.continuous_of_smoothG (hM w hw).1
      exact continuous_finsetSum _ fun t ht => by have := G.continuous_of_smoothG (m t ht).1; fun_prop
    · rw [e]
      exact Submodule.sum_mem _ fun t ht => Submodule.smul_mem _ _
        (Submodule.mem_iSup_of_mem ⟨t, ht⟩ (rightTranslate_mem_span_translates _ k.2))
  have := isProbabilityMeasure_hm (MaximalCompactGL 𝕜 n)
  have := hm_isHaarMeasure (MaximalCompactGL 𝕜 n)
  let S' : M →ₗ[ℂ] (G 𝕜 n → ℂ) :=
    { toFun := fun w x => ∫ k, a w k x ∂hm _
      map_add' := fun u w => funext fun x => by
        have i (w : M) : Integrable (fun k => a w k x) (hm _) :=
          ((A _ w.2).1 x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        rw [Pi.add_apply, ← integral_add (i u) (i w)]
        congr 1; funext k
        exact congrFun ((rtL k.1 ∘ₗ s ∘ₗ rtL k.1⁻¹).map_add u w) x
      map_smul' := fun c w => funext fun x => by
        rw [RingHom.id_apply, Pi.smul_apply, ← integral_smul]
        congr 1; funext k
        exact congrFun ((rtL k.1 ∘ₗ s ∘ₗ rtL k.1⁻¹).map_smul c w) x }
  obtain ⟨S, hS⟩ := S'.exists_extend
  have e (w) (hw : w ∈ M) : S w = fun x => ∫ k, a w k x ∂hm _ := LinearMap.congr_fun hS ⟨w, hw⟩
  refine ⟨S, fun w hw => ?_⟩
  obtain ⟨c, U, le, _, mem⟩ := A w hw
  obtain ⟨v1, v2⟩ := avg (X' := G 𝕜 n) (hm _) U _ mem c
  refine ⟨e w hw ▸ le v1, funext fun x => ?_, fun c hc => funext fun x => ?_⟩
  · have (k : MaximalCompactGL 𝕜 n) : T (a w k) x = w x := by
      have := s1 _ ((hM w hw).2.2.1 _ (inv_mem k.2))
      rw [(t _ this.1).2.1 k k.2, this.2]; simp [rt]
    rw [e w hw, v2]; simp [this]
  · rw [e _ ((hM w hw).2.2.1 c hc), e w hw]
    simp only [rt]
    rw [← integral_mul_left_eq_self _ (⟨c, hc⟩ : MaximalCompactGL 𝕜 n)]
    congr 1; funext k
    simp only [a, ← Loc.rightTranslate_mul_eq]; simp [rt, mul_assoc]
end LocalHarmonicAnalysis.Lr.P
end
end
section
open Matrix MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.P
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.ShintaniLocalBaseChange LocalHarmonicAnalysis.Lr.B
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {β : SymplecticTransfer.Blocks n} {m : Fin β.r → ℕ} (o : ∀ i, Fin (m i) ≃o β.B i)
def E : (G 𝕜 n → ℂ) →ₗ[ℂ] (LeviProductGL 𝕜 m → ℂ) where
  toFun f l := (dl β l)⁻¹ * f (lev o l)
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _
theorem E_ap (f : G 𝕜 n → ℂ) (l) : E o f l = (dl β l)⁻¹ * f (lev o l) := rfl
def IsUnipotentRadicalInvariant₂ (f : G 𝕜 n → ℂ) : Prop := ∀ l p, InP β o l p → ∀ g, f (p * g) = f (lev o l * g)
def InducedFromLeviSubmodule (A : Submodule ℂ (LeviProductGL 𝕜 m → ℂ)) : Submodule ℂ (G 𝕜 n → ℂ) where
  carrier := {f | SmoothG f ∧ IsRightTranslationFinite (UnitaryMaximalCompact 𝕜 (Fin n)) f ∧ IsUnipotentRadicalInvariant₂ o f ∧ ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), E o (rtL k f) ∈ A}
  zero_mem' := ⟨smoothG_const 0, BadulescuRenardClassification.finiteUnder_of_rightTranslate_mem ⊥ fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => by simp⟩
  add_mem' := fun {f g} a b => ⟨smoothG_add₂ a.1 b.1, by
    have := a.2.1; have := b.2.1
    unfold IsRightTranslationFinite at *
    exact BadulescuRenardClassification.finiteUnder_of_rightTranslate_mem (_ ⊔ _) fun k hk => Submodule.add_mem_sup (rightTranslate_mem_span_translates f hk) (rightTranslate_mem_span_translates g hk),
    fun l p h x => by simp only [Pi.add_apply, a.2.2.1 l p h, b.2.2.1 l p h],
    fun k hk => by rw [map_add, map_add]; exact add_mem (a.2.2.2 k hk) (b.2.2.2 k hk)⟩
  smul_mem' := fun c f a => ⟨smoothG_smul c a.1, by
    have := a.2.1
    unfold IsRightTranslationFinite at *
    exact BadulescuRenardClassification.finiteUnder_of_rightTranslate_mem _ fun k hk => Submodule.smul_mem _ c (rightTranslate_mem_span_translates f hk),
    fun l p h x => by simp only [Pi.smul_apply, a.2.2.1 l p h],
    fun k hk => by rw [map_smul, map_smul]; exact A.smul_mem c (a.2.2.2 k hk)⟩
variable {o} {A B : Submodule ℂ (LeviProductGL 𝕜 m → ℂ)} {f f' : G 𝕜 n → ℂ}
theorem IsUnipotentRadicalInvariant₂.ev (h : IsUnipotentRadicalInvariant₂ o f) {l p} (q : InP β o l p) (k) : f (p * k) = dl β l * E o (rtL k f) l := by
  rw [h l p q, E_ap, mul_inv_cancel_left₀ (leviModulus_ne_zero l)]; rfl
theorem IsUnipotentRadicalInvariant₂.ext (h : IsUnipotentRadicalInvariant₂ o f) (h' : IsUnipotentRadicalInvariant₂ o f') (e : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), E o (rtL k f) = E o (rtL k f')) : f = f' :=
  funext fun g => by
    obtain ⟨p, k, hk, hp, rfl⟩ := iwasawa_decomposition₂ g
    obtain ⟨l, pl, -⟩ := ex_P o hp
    rw [h.ev pl, h'.ev pl, e k hk]
theorem rt_mem_inducedFromLevi (h : f ∈ InducedFromLeviSubmodule o A) {k} (hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) : rt k f ∈ InducedFromLeviSubmodule o A :=
  ⟨smoothG_rightTranslate h.1 k, finiteUnder_rightTranslate h.2.1 hk, fun l p q g => by simp only [rt, mul_assoc, h.2.2.1 l p q], fun c hc => by
    have := h.2.2.2 _ (mul_mem hc hk)
    rwa [show rtL (c * k) f = rtL c (rt k f) from Loc.rightTranslate_mul_eq _ _ _] at this⟩
theorem Id_E (h : f ∈ InducedFromLeviSubmodule o A) : E o f ∈ A := by
  have := h.2.2.2 1 (one_mem _)
  rwa [show rtL 1 f = f from funext fun g => congrArg f (mul_one g)] at this
theorem ind_eq (P : ∀ i, Submodule ℂ (G 𝕜 (m i) → ℂ)) :
    ind β (fun i => ⟨m i, P i⟩) o = InducedFromLeviSubmodule o (leviTensor fun i => ⟨m i, P i⟩) := by
  refine le_antisymm (Submodule.span_le.2 fun f h => ⟨h.1, h.2.1, fun l p q g => ?_, fun k hk => ?_⟩)
    fun f h => Submodule.subset_span ⟨h.1, h.2.1, fun k hk => ⟨_, h.2.2.2 k hk, fun l p q => h.2.2.1.ev q k⟩⟩
  · obtain ⟨b, k, hk, hb, rfl⟩ := iwasawa_decomposition₂ g
    obtain ⟨l', pl, -⟩ := ex_P o hb
    obtain ⟨F, -, e⟩ := h.2.2 k hk
    rw [← mul_assoc, ← mul_assoc, e _ _ (q.mul pl), e _ _ ((lev_P o l).mul pl)]
  · obtain ⟨F, a, e⟩ := h.2.2 k hk
    convert a using 1
    funext l
    exact (congrArg _ (e l _ (lev_P o l))).trans (inv_mul_cancel_left₀ (leviModulus_ne_zero l) _)
theorem inP_unique {l l' : LeviProductGL 𝕜 m} {p} (h : InP β o l p) (h' : InP β o l' p) : l = l' :=
  funext fun i => Units.ext (Matrix.ext fun a b => (h.2 i a b).symm.trans (h'.2 i a b))
theorem inP_inv {l : LeviProductGL 𝕜 m} {p} (h : InP β o l p) : InP β o l⁻¹ p⁻¹ := by
  have := p.invertible
  obtain ⟨l', q⟩ := ex_P' o (p := p⁻¹) fun a b e => by
    rw [Matrix.coe_units_inv]
    exact blockTriangular_inv_of_blockTriangular (b := β.blk) (fun _ _ => h.1 _ _) e
  have := inP_unique (h.mul q) (by simpa using lev_P o (1 : LeviProductGL 𝕜 m))
  rwa [inv_eq_of_mul_eq_one_right this]
theorem mem_KU_of_inP {c : LeviProductGL 𝕜 m} {t} (h : InP β o c t) (k : t ∈ UnitaryMaximalCompact 𝕜 (Fin n)) (i) : c i ∈ UnitaryMaximalCompact 𝕜 (Fin (m i)) := mem_unitaryMaximalCompact.2 (by
  have : (c i).valᴴ = (c i)⁻¹.val := Matrix.ext fun a b => by
    rw [conjTranspose_apply, ← h.2, ← conjTranspose_apply, ← K_inv k]; exact (inP_inv h).2 i a b
  rw [this, Units.inv_mul])
variable (o) in
def lP (g : G 𝕜 n) : LeviProductGL 𝕜 m := (ex_P o (bP_blockTriangular g)).choose
theorem inP_lP_bP (g : G 𝕜 n) : InP β o (lP o g) (bP g) := (ex_P o (bP_blockTriangular g)).choose_spec.1
theorem smooth_comp_of_smooth_entries {k : ℕ} {φ : G 𝕜 k → ℂ} (h : SmoothG φ) {θ : G 𝕜 n → G 𝕜 k} (hθ : ∀ a b, Lr.B.IsSmoothInEntries₂ fun g => (θ g).val a b) :
    Lr.B.IsSmoothInEntries₂ fun g => φ (θ g) := by
  have := smoothG_comp_mul_right h 1 hθ
  simp only [mul_one] at this; exact this
theorem smS {ι A : Type} [NormedCommRing A] [NormedAlgebra ℝ A] (s : Finset ι) {f : ι → G 𝕜 n → A} (h : ∀ i ∈ s, Lr.B.IsSmoothInEntries₂ (f i)) :
    Lr.B.IsSmoothInEntries₂ fun g => ∑ i ∈ s, f i g := by
  choose! F h e using h
  exact ⟨fun x => ∑ i ∈ s, F i x, ContDiffOn.sum h, fun g => Finset.sum_congr rfl fun i hi => e i hi g⟩
theorem sm_lP_entry (i a b) : Lr.B.IsSmoothInEntries₂ fun g : G 𝕜 n => (lP o g i).val a b := by
  have (g : G 𝕜 n) : (bP g).val = g.val * (iwasawaCompactPart g).valᴴ := by
    rw [← K_inv (kP_mem_KK g), ← Units.val_mul, ← eq_mul_inv_of_mul_eq (eq_bP_mul_kP g).symm]
  simp only [← (inP_lP_bP _).2, this, mul_apply, conjTranspose_apply]
  exact smS _ fun c _ => (Lr.B.IsSmoothInEntries₂.of (F := fun x => x _ c) (by fun_prop)).mul ((sm_kP_entry _ _).comp' contDiff_star_rclike)
variable (o) in
def Φ (TT : (LeviProductGL 𝕜 m → ℂ) →ₗ[ℂ] (LeviProductGL 𝕜 m → ℂ)) : (G 𝕜 n → ℂ) →ₗ[ℂ] (G 𝕜 n → ℂ) :=
  LinearMap.pi fun g => dl β (lP o g) • LinearMap.proj (lP o g) ∘ₗ TT ∘ₗ E o ∘ₗ rtL (iwasawaCompactPart g)
variable (o) in
structure Dat (A B : Submodule ℂ (LeviProductGL 𝕜 m → ℂ)) (TT : (LeviProductGL 𝕜 m → ℂ) →ₗ[ℂ] (LeviProductGL 𝕜 m → ℂ)) : Prop where
  mem : ∀ F ∈ A, TT F ∈ B
  eqv : ∀ F ∈ A, ∀ c : LeviProductGL 𝕜 m, (∀ i, c i ∈ UnitaryMaximalCompact 𝕜 (Fin (m i))) → TT (rtL c F) = rtL c (TT F)
  sm : ∀ F ∈ B, Lr.B.IsSmoothInEntries₂ fun g => F (lP o g)
variable {TT : (LeviProductGL 𝕜 m → ℂ) →ₗ[ℂ] (LeviProductGL 𝕜 m → ℂ)} (D : Dat o A B TT)
include D
theorem key (h : f ∈ InducedFromLeviSubmodule o A) {l p k} (q : InP β o l p) (hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) :
    Φ o TT f (p * k) = dl β l * TT (E o (rtL k f)) l := by
  change dl β _ * TT (E o (rtL _ f)) _ = _
  have e := eq_bP_mul_kP (p * k)
  have q' := inP_lP_bP (o := o) (p * k)
  have hk' := kP_mem_KK (p * k)
  generalize lP o (p * k) = l', bP (p * k) = p', iwasawaCompactPart (p * k) = k' at *
  have e2 : k' = p'⁻¹ * p * k := by rw [mul_assoc, e]; simp
  have c := (inP_inv q').mul q
  have cK := mem_KU_of_inP c (by rw [eq_mul_inv_of_mul_eq e2.symm]; exact mul_mem hk' (inv_mem hk))
  have d1 : dl β (l'⁻¹ * l) = 1 := Finset.prod_eq_one fun i _ => detNormPow_eq_one_of_mem_maximalCompact _ (cK i)
  have : E o (rtL k' f) = rtL (l'⁻¹ * l) (E o (rtL k f)) := funext fun x => by
    change _ * f (_ * k') = (dl β (x * _))⁻¹ * f (lev o (x * _) * k)
    rw [leviModulus_mul, d1, mul_one, e2, ← mul_assoc, h.2.2.1 _ _ ((lev_P o x).mul c)]
  rw [this, D.eqv _ (h.2.2.2 k hk) _ cK, ← mul_one (dl β l'), ← d1, ← leviModulus_mul]
  change dl β _ * TT _ (l' * (l'⁻¹ * l)) = _
  rw [mul_inv_cancel_left]
theorem inducedMap_rt_comm (h : f ∈ InducedFromLeviSubmodule o A) {c} (hc : c ∈ UnitaryMaximalCompact 𝕜 (Fin n)) : Φ o TT (rt c f) = rt c (Φ o TT f) := funext fun g => by
  obtain ⟨p, k, hk, hp, rfl⟩ := iwasawa_decomposition₂ g
  obtain ⟨l, pl, -⟩ := ex_P o hp
  rw [rt, mul_assoc, key D h pl (mul_mem hk hc), key D (rt_mem_inducedFromLevi h hc) pl hk]
  exact congrArg (fun x => dl β l * TT (E o x) l) (Loc.rightTranslate_mul_eq _ _ _).symm
theorem E_Φ (h : f ∈ InducedFromLeviSubmodule o A) {k} (hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) : E o (rtL k (Φ o TT f)) = TT (E o (rtL k f)) := funext fun l =>
  (congrArg _ (key D h (lev_P o l) hk)).trans (inv_mul_cancel_left₀ (leviModulus_ne_zero l) _)
theorem E_Φ1 (h : f ∈ InducedFromLeviSubmodule o A) : E o (Φ o TT f) = TT (E o f) := by
  have := E_Φ D h (one_mem _)
  rwa [show ∀ f : G 𝕜 n → ℂ, rtL 1 f = f from fun f => funext fun g => congrArg f (mul_one g),
    show ∀ f : G 𝕜 n → ℂ, rtL 1 f = f from fun f => funext fun g => congrArg f (mul_one g)] at this
theorem Φ_mem (h : f ∈ InducedFromLeviSubmodule o A) : Φ o TT f ∈ InducedFromLeviSubmodule o B := by
  have : FiniteDimensional ℂ (sK f) := h.2.1
  refine ⟨?_, BadulescuRenardClassification.finiteUnder_of_rightTranslate_mem ((sK f).map (Φ o TT)) fun k hk => ⟨_, rightTranslate_mem_span_translates f hk, inducedMap_rt_comm D h hk⟩, fun l p q g => ?_,
    fun k hk => E_Φ D h hk ▸ D.mem _ (h.2.2.2 k hk)⟩
  · obtain ⟨s, h1, h2⟩ := interp (sK f)
    have : Φ o TT f = fun g => (∏ i, nuCpow (β.rho i) (lP o g i)) * ∑ t ∈ s, f (t.1 * iwasawaCompactPart g) * TT (E o t.2) (lP o g) :=
      funext fun g => congrArg (dl β (lP o g) * ·) (rep (h2 _ (rightTranslate_mem_span_translates f (kP_mem_KK g))) (TT ∘ₗ E o) (lP o g))
    rw [this]
    refine Lr.B.IsSmoothInEntries₂.mul (Lr.B.IsSmoothInEntries₂.prod _ fun i => smooth_comp_of_smooth_entries (smoothG_nuCpow _) (sm_lP_entry i)) (smS _ fun t ht => Lr.B.IsSmoothInEntries₂.mul (smooth_comp_of_smooth_entries h.1 fun a b => ?_)
      (D.sm _ (D.mem _ (Id_E (sK_le_of_rt_mem (fun _ => rt_mem_inducedFromLevi h) (h1 t ht))))))
    simp only [Units.val_mul, mul_apply]
    exact smS _ fun c _ => (Lr.B.IsSmoothInEntries₂.of (F := fun _ => _) contDiff_const).mul (sm_kP_entry _ _)
  · obtain ⟨b, k, hk, hb, rfl⟩ := iwasawa_decomposition₂ g
    obtain ⟨l', pl, -⟩ := ex_P o hb
    rw [← mul_assoc, ← mul_assoc, key D h (q.mul pl) hk, key D h ((lev_P o l).mul pl) hk]
end LocalHarmonicAnalysis.Lr.P
end
end
section
open Matrix MeasureTheory Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.P
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.ShintaniLocalBaseChange LocalHarmonicAnalysis.Lr.B
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem exp_s (a b : Fin n) (z : 𝕜) (t : ℝ) : (matrixExpGL (single a b z) t).val =
    1 + single a b (if a = b then NormedSpace.exp (t * z) - 1 else t * z) := by
  split_ifs with h
  · subst h
    rw [expG_val, smul_single, ← diagonal_single, Matrix.exp_diagonal]
    ext x y
    by_cases e : x = y
    · subst e
      by_cases e : x = a
      · subst e; simp [Pi.coe_exp]
      · simp [Pi.coe_exp, e, Ne.symm e]
    · rw [diagonal_apply_ne _ e, Matrix.add_apply, one_apply_ne e, single_apply_of_ne _ _ _ _ _ (fun h => e (h.1.symm.trans h.2)),
        add_zero]
  · rw [expG_val, NormedSpace.exp_eq_tsum 𝕜]
    simp only
    rw [tsum_eq_sum (s := range 2) fun m hm => ?_]
    · simp [sum_range_succ, RCLike.real_smul_eq_coe_mul]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ m from not_lt.1 (mt mem_range.2 hm))
      rw [pow_add, sq, smul_single, single_mul_single_of_ne _ _ _ _ (Ne.symm h)]; simp
theorem sk_K {Y : Matrix (Fin n) (Fin n) 𝕜} (h : Yᴴ = -Y) (t : ℝ) : matrixExpGL Y t ∈ UnitaryMaximalCompact 𝕜 (Fin n) := mem_unitaryMaximalCompact.2 (by
  have : ((t : 𝕜) • Y)ᴴ = ((-t : ℝ) : 𝕜) • Y := by simp [h]
  rw [expG_val, ← Matrix.exp_conjTranspose, this, ← expG_val, ← expG_val, ← Units.val_mul, ← expG_add]
  simp [expG_zero])
variable {β : SymplecticTransfer.Blocks n} {m : Fin β.r → ℕ} (o : ∀ i, Fin (m i) ≃o β.B i)
theorem lev_exp (i) (a b : Fin (m i)) (z : 𝕜) (t) :
    lev o (Pi.mulSingle i (matrixExpGL (single a b z) t)) = matrixExpGL (single (o i a).1 (o i b).1 z) t := Units.ext (by
  ext x y
  rw [exp_s, Matrix.add_apply]
  by_cases e : β.blk x = β.blk y
  · obtain ⟨j, x, rfl⟩ := ex_o o x
    obtain ⟨j', y, rfl⟩ := ex_o o y
    obtain rfl : j = j' := by rwa [blk_o, blk_o] at e
    rw [lev_same]
    by_cases e : j = i
    · subst e
      simp [exp_s, one_apply, single_apply, Subtype.val_inj]
    · rw [Pi.mulSingle_eq_of_ne e, single_apply_of_ne _ _ _ _ _ fun h => e (by rw [← blk_o o j x, ← h.1, blk_o])]
      simp [one_apply, Subtype.val_inj]
  · rw [lev_ne o _ e, one_apply_ne (by rintro rfl; exact e rfl), single_apply_of_ne _ _ _ _ _ fun h => e (by
      rw [← h.1, ← h.2, blk_o, blk_o]), add_zero])
theorem exp_N {a b} (h : β.blk a < β.blk b) (z : 𝕜) (t) : InP β o 1 (matrixExpGL (single a b z) t) := by
  have ne : a ≠ b := by rintro rfl; exact h.false
  refine ⟨fun x y e => ?_, fun i x y => ?_⟩
  · rw [exp_s, Matrix.add_apply, one_apply_ne (by rintro rfl; exact e.false), single_apply_of_ne _ _ _ _ _ (by
      rintro ⟨rfl, rfl⟩; exact (h.trans e).false), add_zero]
  · rw [exp_s, Matrix.add_apply, single_apply_of_ne _ _ _ _ _ (by
      rintro ⟨rfl, rfl⟩; rw [blk_o, blk_o] at h; exact h.false)]
    simp [one_apply, Subtype.val_inj]
variable {o} {A B : Submodule ℂ (LeviProductGL 𝕜 m → ℂ)} {f : G 𝕜 n → ℂ} {TT : (LeviProductGL 𝕜 m → ℂ) →ₗ[ℂ] (LeviProductGL 𝕜 m → ℂ)}
def IsBlockDerivative (i) (Y : Matrix (Fin (m i)) (Fin (m i)) 𝕜) (F F' : LeviProductGL 𝕜 m → ℂ) : Prop :=
  ∀ l, HasDerivAt (fun t => F (l * Pi.mulSingle i (matrixExpGL Y t))) (F' l) 0
theorem E_N (h : IsUnipotentRadicalInvariant₂ o f) {a b} (e : β.blk a < β.blk b) (z : 𝕜) : E o (lD (single a b z) f) = 0 := funext fun l => by
  have : lD (single a b z) f (lev o l) = 0 := lD_eq_of_hasDerivAt (by
    have this (t) : f (lev o l * matrixExpGL (single a b z) t) = f (lev o l) := by
      simpa using h _ _ ((lev_P o l).mul (exp_N o e z t)) 1
    simp only [this]
    exact hasDerivAt_const _ _)
  rw [E_ap, this]; simp
theorem E_L {i} {a b : Fin (m i)} {z : 𝕜} {F'} (h : IsBlockDerivative i (single a b z) (E o f) F') :
    E o (lD (single (o i a).1 (o i b).1 z) f) = lD (single a b z) (nuCpow (β.rho i)) 1 • E o f + F' := funext fun l => by
  have := ((hasDerivAt_lD_of_smoothG (smoothG_nuCpow (𝕜 := 𝕜) (β.rho i)) (single a b z) 1).mul (h l)).const_mul (dl β l)
  have e : lD (single (o i a).1 (o i b).1 z) f (lev o l) = _ := lD_eq_of_hasDerivAt (this.congr_of_eventuallyEq (.of_forall fun t => by
    simp only [Pi.mul_apply]
    rw [← lev_exp, ← map_mul, one_mul, ← mul_assoc, ← leviModulus_mulSingle, ← leviModulus_mul, E_ap,
      mul_inv_cancel_left₀ (leviModulus_ne_zero _)]))
  rw [E_ap, e, inv_mul_cancel_left₀ (leviModulus_ne_zero _)]
  simp [expG_zero]
def Lie (A : Submodule ℂ (LeviProductGL 𝕜 m → ℂ)) (TT : (LeviProductGL 𝕜 m → ℂ) →ₗ[ℂ] (LeviProductGL 𝕜 m → ℂ)) : Prop :=
  ∀ F ∈ A, ∀ i Y, ∃ F' ∈ A, IsBlockDerivative i Y F F' ∧ IsBlockDerivative i Y (TT F) (TT F')
variable (D : Dat o A B TT) (H : Lie A TT)
include D H
theorem lie_eval_lD_mem_and_map_eq (h : f ∈ InducedFromLeviSubmodule o A) (X) : E o (lD X f) ∈ A ∧ TT (E o (lD X f)) = E o (lD X (Φ o TT f)) := by
  have h' := Φ_mem D h
  let Q (X) := E o (lD X f) ∈ A ∧ TT (E o (lD X f)) = E o (lD X (Φ o TT f))
  have ad (X Y) (a : Q X) (b : Q Y) : Q (X + Y) := by
    simp only [Q]
    rw [show lD (X + Y) f = lD X f + lD Y f from (lX h.1).map_add X Y,
      show lD (X + Y) (Φ o TT f) = lD X _ + lD Y _ from (lX h'.1).map_add X Y, map_add, map_add, map_add, a.2, b.2]
    exact ⟨add_mem a.1 b.1, rfl⟩
  have z : Q 0 := by
    simp only [Q]
    rw [show lD 0 f = 0 from (lX h.1).map_zero, show lD 0 (Φ o TT f) = 0 from (lX h'.1).map_zero]; simp
  have N {a b} (e : β.blk a < β.blk b) (z : 𝕜) : Q (single a b z) := by
    simp only [Q, E_N h.2.2.1 e, E_N h'.2.2.1 e]; simp
  have S (Y) (e : Yᴴ = -Y) : Q Y := by
    have : FiniteDimensional ℂ (sK f) := h.2.1
    obtain ⟨a, b⟩ := dif (X' := G 𝕜 n) (sK f) (fun t => rt (matrixExpGL Y t) f) (fun t => rightTranslate_mem_span_translates f (sk_K e t)) (hasDerivAt_lD_of_smoothG h.1 Y)
    have a := sK_le_of_rt_mem (fun _ => rt_mem_inducedFromLevi h) a
    refine ⟨Id_E a, ?_⟩
    rw [← E_Φ1 D a]; congr 1; funext g
    have := b (Φ o TT) g
    simp only [fun t => inducedMap_rt_comm D h (sk_K e t)] at this
    exact (lD_eq_of_hasDerivAt this).symm
  rw [matrix_eq_sum_single X]
  refine sum_induction _ Q ad z fun a _ => sum_induction _ Q ad z fun b _ => ?_
  generalize X a b = z
  rcases lt_trichotomy (β.blk a) (β.blk b) with e | e | e
  · exact N e z
  · obtain ⟨j, a, rfl⟩ := ex_o o a
    obtain ⟨j', b, rfl⟩ := ex_o o b
    obtain rfl : j = j' := by rwa [blk_o, blk_o] at e
    obtain ⟨F', a1, a2, a3⟩ := H _ (Id_E h) j (single a b z)
    rw [← E_Φ1 D h] at a3
    simp only [Q]
    rw [E_L a2, E_L a3, map_add, map_smul, E_Φ1 D h]
    exact ⟨add_mem (A.smul_mem _ (Id_E h)) a1, rfl⟩
  · rw [← sub_add_cancel (single a b z) (single b a (star z))]
    exact ad _ _ (S _ (by simp [conjTranspose_single])) (N e _)
theorem lie_lD_mem_induced_and_inducedMap_lD (h : f ∈ InducedFromLeviSubmodule o A) (X) : lD X f ∈ InducedFromLeviSubmodule o A ∧ Φ o TT (lD X f) = lD X (Φ o TT f) := by
  have ni {f : G 𝕜 n → ℂ} (h : IsUnipotentRadicalInvariant₂ o f) : IsUnipotentRadicalInvariant₂ o (lD X f) := fun l p q g => by simp only [lieDerivativeAlong, mul_assoc, h l p q]
  have k1 (k) (hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) := lie_eval_lD_mem_and_map_eq D H (rt_mem_inducedFromLevi h hk) (k.val * X * (k⁻¹).val)
  have a : lD X f ∈ InducedFromLeviSubmodule o A := ⟨smoothG_lieDerivative h.1 X, finiteUnder_lieDerivative h.1 h.2.1 X, ni h.2.2.1, fun k hk => by
    have := (k1 k hk).1
    rwa [← rt_lD_eq_lD_conj] at this⟩
  refine ⟨a, (Φ_mem D a).2.2.1.ext (ni (Φ_mem D h).2.2.1) fun k hk => ?_⟩
  have := (k1 k hk).2
  rw [inducedMap_rt_comm D h hk, ← rt_lD_eq_lD_conj, ← rt_lD_eq_lD_conj] at this
  exact (E_Φ D a hk).trans this
theorem isGK_inducedFromLevi : IsGK (InducedFromLeviSubmodule o A) := fun _ h => ⟨h.1, h.2.1, fun _ => rt_mem_inducedFromLevi h, fun X => (lie_lD_mem_induced_and_inducedMap_lD D H h X).1⟩
theorem isLieCompactModuleMap_inducedMap : IsGKModuleMap (MonoidHom.id _) (InducedFromLeviSubmodule o A) (InducedFromLeviSubmodule o B) (Φ o TT) := fun _ h =>
  ⟨Φ_mem D h, fun _ => inducedMap_rt_comm D h, fun X g => (lie_lD_mem_induced_and_inducedMap_lD D H h X).2 ▸ hasDerivAt_lD_of_smoothG (Φ_mem D h).1 X g⟩
end LocalHarmonicAnalysis.Lr.P
end
end
section
open Matrix MeasureTheory Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.P
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.ShintaniLocalBaseChange LocalHarmonicAnalysis.Lr.B
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {β : SymplecticTransfer.Blocks n} {m : Fin β.r → ℕ} (o : ∀ i, Fin (m i) ≃o β.B i)
  {P M : ∀ i, Submodule ℂ (G 𝕜 (m i) → ℂ)}
abbrev tn (P : ∀ i, Submodule ℂ (G 𝕜 (m i) → ℂ)) : Submodule ℂ (LeviProductGL 𝕜 m → ℂ) := leviTensor fun i => ⟨m i, P i⟩
theorem tn_induction {p : (LeviProductGL 𝕜 m → ℂ) → Prop} (h : ∀ φ : ∀ i, G 𝕜 (m i) → ℂ, (∀ i, φ i ∈ P i) → p fun l => ∏ i, φ i (l i))
    (z : p 0) (a : ∀ x y, p x → p y → p (x + y)) (s : ∀ (c : ℂ) x, p x → p (c • x)) : ∀ F ∈ tn P, p F := fun F hF => by
  induction hF using Submodule.span_induction with
  | mem _ e => obtain ⟨φ, e, rfl⟩ := e; exact h φ e
  | zero => exact z
  | add _ _ _ _ x y => exact a _ _ x y
  | smul c _ _ x => exact s c _ x
theorem prod_mem_tn {φ : ∀ i, G 𝕜 (m i) → ℂ} (h : ∀ i, φ i ∈ P i) : (fun l : LeviProductGL 𝕜 m => ∏ i, φ i (l i)) ∈ tn P :=
  Submodule.subset_span ⟨φ, h, rfl⟩
variable {T : ∀ i, (G 𝕜 (m i) → ℂ) →ₗ[ℂ] (G 𝕜 (m i) → ℂ)} {TT : (LeviProductGL 𝕜 m → ℂ) →ₗ[ℂ] (LeviProductGL 𝕜 m → ℂ)}
theorem dat (hM : ∀ i, IsGK (M i)) (h : ∀ i, ∀ f ∈ P i, T i f ∈ M i ∧ ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin (m i)), T i (rt k f) = rt k (T i f))
    (e : ∀ φ : ∀ i, G 𝕜 (m i) → ℂ, TT (fun l => ∏ i, φ i (l i)) = fun l => ∏ i, T i (φ i) (l i)) :
    Dat o (tn P) (tn M) TT where
  mem := tn_induction (fun φ a => e φ ▸ prod_mem_tn fun i => (h i _ (a i)).1) (by simp)
    (fun x y a b => by rw [map_add]; exact add_mem a b) fun c x a => by rw [map_smul]; exact Submodule.smul_mem _ c a
  eqv := tn_induction (fun φ a c hc => by
      rw [e]
      refine (e fun i => rt (c i) (φ i)).trans (funext fun l => prod_congr rfl fun i _ => ?_)
      rw [(h i _ (a i)).2 _ (hc i)]; rfl) (by simp)
    (fun x y a b c hc => by simp only [map_add, a c hc, b c hc]) fun _ x a c hc => by simp only [map_smul, a c hc]
  sm := tn_induction (fun φ a => Lr.B.IsSmoothInEntries₂.prod _ fun i => smooth_comp_of_smooth_entries (hM i _ (a i)).1 (sm_lP_entry i)) (smoothG_const 0)
    (fun _ _ a b => smoothG_add₂ a b) fun c _ a => smoothG_smul c a
theorem isBlockDerivative_prod (φ : ∀ i, G 𝕜 (m i) → ℂ) (i) (Y) {ψ} (h : ∀ g, HasDerivAt (fun t => φ i (g * matrixExpGL Y t)) (ψ g) 0) :
    IsBlockDerivative i Y (fun l => ∏ j, φ j (l j)) fun l => ∏ j, Function.update φ i ψ j (l j) := fun l => by
  refine (((h (l i)).mul_const (∏ j ∈ univ.erase i, φ j (l j))).congr_of_eventuallyEq
    (.of_forall fun t => ?_)).congr_deriv (Eq.symm ?_)
  · simp only
    rw [← mul_prod_erase _ _ (mem_univ i), Pi.mul_apply, Pi.mulSingle_eq_same]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne (ne_of_mem_erase hj), mul_one]
  · simp only
    rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
theorem lie (hP : ∀ i, IsGK (P i)) (h : ∀ i, IsGKModuleMap (MonoidHom.id _) (P i) (M i) (T i))
    (e : ∀ φ : ∀ i, G 𝕜 (m i) → ℂ, TT (fun l => ∏ i, φ i (l i)) = fun l => ∏ i, T i (φ i) (l i)) : Lie (tn P) TT :=
  tn_induction (fun φ a i Y => ⟨_, prod_mem_tn (φ := Function.update φ i (lD Y (φ i))) fun j => by
      by_cases c : j = i
      · subst c; rw [Function.update_self]; exact (hP _ _ (a j)).2.2.2 Y
      · rw [Function.update_of_ne c]; exact a j, isBlockDerivative_prod φ i Y (hasDerivAt_lD_of_smoothG (hP _ _ (a i)).1 Y), by
      rw [e, e]
      convert isBlockDerivative_prod (fun j => T j (φ j)) i Y ((h i _ (a i)).2.2 Y) using 4 with l j
      by_cases c : j = i
      · subst c; simp only [Function.update_self]
      · simp only [Function.update_of_ne c]⟩)
    (fun i Y => ⟨0, zero_mem _, fun _ => hasDerivAt_const _ _, by rw [map_zero]; exact fun _ => hasDerivAt_const _ _⟩)
    (fun x y a b i Y => let ⟨_, a1, a2, a3⟩ := a i Y; let ⟨_, b1, b2, b3⟩ := b i Y
      ⟨_, add_mem a1 b1, fun l => (a2 l).add (b2 l), by rw [map_add, map_add]; exact fun l => (a3 l).add (b3 l)⟩)
    fun c x a i Y => let ⟨_, a1, a2, a3⟩ := a i Y
      ⟨_, Submodule.smul_mem _ c a1, fun l => (a2 l).const_mul c, by
        rw [map_smul, map_smul]; exact fun l => (a3 l).const_mul c⟩
theorem ind_onto (hP : ∀ i, IsGK (P i)) (hM : ∀ i, IsIrreducibleAdmissibleLieKModule (M i)) (h : ∀ i, Maps (MonoidHom.id _) (P i) (M i)) :
    IsGK (ind β (fun i => ⟨m i, P i⟩) o) ∧ ∃ Φ, IsGKModuleMap (MonoidHom.id _) (ind β (fun i => ⟨m i, P i⟩) o)
      (ind β (fun i => ⟨m i, M i⟩) o) Φ ∧ ∀ y ∈ ind β (fun i => ⟨m i, M i⟩) o,
        ∃ f ∈ ind β (fun i => ⟨m i, P i⟩) o, Φ f = y := by
  choose T t t0 using h
  choose S s using fun i => sec (hP i) (hM i).1 (t i) (G.onto (hP i) (hM i) (t i) (t0 i))
  obtain ⟨TT, e⟩ := exists_tensor_operator_pi T
  obtain ⟨SS, e'⟩ := exists_tensor_operator_pi S
  have D := dat o (fun i => (hM i).1) (fun i f hf => ⟨(t i f hf).1, (t i f hf).2.1⟩) e
  have D' := dat o hP (fun i f hf => ⟨(s i f hf).1, (s i f hf).2.2⟩) e'
  have H := lie hP t e
  rw [ind_eq, ind_eq]
  refine ⟨isGK_inducedFromLevi D H, _, isLieCompactModuleMap_inducedMap D H, fun y hy => ⟨_, Φ_mem D' hy, ?_⟩⟩
  refine (Φ_mem D (Φ_mem D' hy)).2.2.1.ext hy.2.2.1 fun k hk => ?_
  rw [E_Φ D (Φ_mem D' hy) hk, E_Φ D' hy hk]
  exact tn_induction (p := fun F => TT (SS F) = F) (fun φ a => by
      rw [e', e]; exact funext fun l => prod_congr rfl fun i _ => by rw [(s i _ (a i)).2.1]) (by simp)
    (fun x y a b => by simp only [map_add, a, b]) (fun c x a => by simp only [map_smul, a]) _ (hy.2.2.2 k hk)
theorem ind_le {χ : Fin n → 𝕜 → ℂ} (h : ∀ i, P i ≤ PrincipalSeriesSubmodule₂ fun a => χ (o i a).1) : ind β (fun i => ⟨m i, P i⟩) o ≤ PrincipalSeriesSubmodule₂ χ :=
  Submodule.span_le.2 fun f hf => (stage1 o (C := fun _ => ⊤) (fun _ _ _ => ⟨fun _ => trivial, fun _ => trivial⟩)
    ⟨hf.1, hf.2.1, fun k hk => let ⟨F, a, b⟩ := hf.2.2 k hk
      ⟨F, Submodule.span_mono (by rintro _ ⟨φ, c, rfl⟩; exact ⟨φ, fun i => ⟨h i (c i), trivial⟩, rfl⟩) a, b⟩⟩).1
theorem maps_iso {P M X : Submodule ℂ (G 𝕜 n → ℂ)} (hM : IsIrreducibleAdmissibleLieKModule M) (i : IsGKModuleIso M X) {Φ}
    (h : IsGKModuleMap (MonoidHom.id _) P X Φ) (on : ∀ y ∈ X, ∃ f ∈ P, Φ f = y) : Maps (MonoidHom.id _) P M := by
  obtain ⟨T, t, b⟩ := i
  obtain ⟨g, hg⟩ := (T ∘ₗ M.subtype).exists_leftInverse_of_injective (
    (Submodule.eq_bot_iff _).2 fun x hx => Subtype.ext (b.injOn x.2 M.zero_mem (hx.trans T.map_zero.symm)))
  have e (x) (hx : x ∈ M) : (M.subtype ∘ₗ g) (T x) = x :=
    congrArg Subtype.val (LinearMap.congr_fun hg ⟨x, hx⟩)
  obtain ⟨x, hx, x0⟩ := (Submodule.ne_bot_iff _).1 hM.2.1
  obtain ⟨f, hf, q⟩ := on _ (t x hx).1
  refine ⟨(M.subtype ∘ₗ g) ∘ₗ Φ, fun y hy => ?_, f, hf, by rwa [LinearMap.comp_apply, q, e x hx]⟩
  obtain ⟨x, hx, q⟩ := b.surjOn (h y hy).1
  simp only [LinearMap.comp_apply (M.subtype ∘ₗ g)]
  refine ⟨by rwa [← q, e x hx], fun k hk => ?_, fun Y g => ?_⟩
  · rw [(h y hy).2.1 k hk, ← q, ← (t x hx).2.1 k hk, e x hx, e _ ((hM.1 x hx).2.2.1 k hk)]; rfl
  · have : Φ (lD Y y) = T (lD Y x) := funext fun z => ((h y hy).2.2 Y z).unique (q ▸ (t x hx).2.2 Y z)
    rw [this, ← q, e x hx, e _ ((hM.1 x hx).2.2.2 Y)]
    exact hasDerivAt_lD_of_smoothG (hM.1 x hx).1 Y g
end LocalHarmonicAnalysis.Lr.P
end
end
