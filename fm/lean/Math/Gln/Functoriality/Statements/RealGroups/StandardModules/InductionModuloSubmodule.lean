import Gln.Functoriality.Statements.Statements.LanglandsQuotients.InfinitePlaces
section
open Matrix MeasureTheory Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.InducedModuloSubmodule
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.ShintaniLocalBaseChange LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.B LocalHarmonicAnalysis.Lr.P
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem exists_equivariant_average_mod_submodule {P M : Submodule ℂ (G 𝕜 n → ℂ)} (hP : IsGK P) (hM : IsGK M) (s : (G 𝕜 n → ℂ) →ₗ[ℂ] (G 𝕜 n → ℂ))
    (s1 : ∀ w ∈ M, s w ∈ P) : ∃ S : (G 𝕜 n → ℂ) →ₗ[ℂ] (G 𝕜 n → ℂ), ∀ w ∈ M, S w ∈ P ∧
      (∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), S (rt k w) = rt k (S w)) ∧ ∀ (W : Submodule ℂ (G 𝕜 n → ℂ)) y,
        (∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), rt k (s (rt k⁻¹ w)) - y ∈ W) → S w - y ∈ W := by
  classical
  let a (w : G 𝕜 n → ℂ) (k : MaximalCompactGL 𝕜 n) := rt k.1 (s (rt k.1⁻¹ w))
  have A (w) (hw : w ∈ M) : (∀ x, Continuous fun k => a w k x) ∧
      ∃ U ≤ P, FiniteDimensional ℂ U ∧ ∀ k, a w k ∈ U := by
    have : FiniteDimensional ℂ (sK w) := (hM w hw).2.1
    obtain ⟨q, h1, h2⟩ := interp (sK w)
    have m (t) (ht : t ∈ q) := hP _ (s1 _ (sK_le_of_rt_mem (hM w hw).2.2.1 (h1 t ht)))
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
  have i (w) (hw : w ∈ M) (x) : Integrable (fun k => a w k x) (hm _) :=
    ((A _ hw).1 x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let S' : M →ₗ[ℂ] (G 𝕜 n → ℂ) :=
    { toFun := fun w x => ∫ k, a w k x ∂hm _
      map_add' := fun u w => funext fun x => by
        rw [Pi.add_apply, ← integral_add (i _ u.2 x) (i _ w.2 x)]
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
  obtain ⟨v1, -⟩ := avg (X' := G 𝕜 n) (hm _) U _ mem c
  refine ⟨e w hw ▸ le v1, fun c hc => funext fun x => ?_, fun W y h => ?_⟩
  · rw [e _ ((hM w hw).2.2.1 c hc), e w hw]
    simp only [rt]
    rw [← integral_mul_left_eq_self _ (⟨c, hc⟩ : MaximalCompactGL 𝕜 n)]
    congr 1; funext k
    simp only [a, ← Loc.rightTranslate_mul_eq]; simp [rt, mul_assoc]
  · have : FiniteDimensional ℂ ↥((U ⊔ Submodule.span ℂ {y}) ⊓ W) := Submodule.finiteDimensional_of_le inf_le_left
    obtain ⟨v, -⟩ := avg (X' := G 𝕜 n) (hm _) ((U ⊔ Submodule.span ℂ {y}) ⊓ W) (fun k => a w k - y)
      (fun k => ⟨sub_mem (Submodule.mem_sup_left (mem k)) (Submodule.mem_sup_right (Submodule.mem_span_singleton_self y)),
        h k k.2⟩) fun x => (c x).sub continuous_const
    have v2 : _ ∈ W := v.2
    convert v2 using 1
    funext x
    simp only [Pi.sub_apply]
    rw [integral_sub (i w hw x) (integrable_const _), e w hw]; simp
theorem rightTranslate_rightTranslate_inv (k : G 𝕜 n) (w : G 𝕜 n → ℂ) : rt k (rt k⁻¹ w) = w := funext fun x => by simp [rt]
theorem rightTranslate_sub₂ (k : G 𝕜 n) (w v : G 𝕜 n → ℂ) : rt k (w - v) = rt k w - rt k v := rfl
theorem exists_equivariant_section_mod {Q M W : Submodule ℂ (G 𝕜 n → ℂ)} (hQ : IsGK Q) (hM : IsGK M) (hW : IsGK W)
    {A : (G 𝕜 n → ℂ) →ₗ[ℂ] (G 𝕜 n → ℂ)} (hA : ∀ q ∈ Q, ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), A (rt k q) = rt k (A q))
    (on : ∀ w ∈ M, ∃ q ∈ Q, w - A q ∈ W) : ∃ S : (G 𝕜 n → ℂ) →ₗ[ℂ] (G 𝕜 n → ℂ), ∀ w ∈ M, S w ∈ Q ∧
      (∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), S (rt k w) = rt k (S w)) ∧ w - A (S w) ∈ W := by
  let Z : Submodule ℂ (Q × M) := W.comap (M.subtype ∘ₗ LinearMap.snd ℂ Q M - A ∘ₗ Q.subtype ∘ₗ LinearMap.fst ℂ Q M)
  obtain ⟨s', hs'⟩ := (LinearMap.snd ℂ Q M ∘ₗ Z.subtype).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 fun w => let ⟨q, a, b⟩ := on w.1 w.2; ⟨⟨(⟨q, a⟩, w), b⟩, rfl⟩)
  obtain ⟨s, hs⟩ := (Q.subtype ∘ₗ LinearMap.fst ℂ Q M ∘ₗ Z.subtype ∘ₗ s').exists_extend
  have s1 (w) (hw : w ∈ M) : s w ∈ Q ∧ w - A (s w) ∈ W := by
    rw [show s w = (s' ⟨w, hw⟩).1.1.1 from LinearMap.congr_fun hs ⟨w, hw⟩]
    refine ⟨Subtype.property _, ?_⟩
    have h1 : (s' ⟨w, hw⟩).1.2.1 - A (s' ⟨w, hw⟩).1.1.1 ∈ W := (s' ⟨w, hw⟩).2
    rwa [show (s' ⟨w, hw⟩).1.2.1 = w from congrArg Subtype.val (LinearMap.congr_fun hs' ⟨w, hw⟩)] at h1
  obtain ⟨S, h⟩ := exists_equivariant_average_mod_submodule hQ hM s fun w hw => (s1 w hw).1
  refine ⟨S, fun w hw => ⟨(h w hw).1, (h w hw).2.1, ?_⟩⟩
  have := (h w hw).2.2 (W.comap A) (s w) fun k hk => by
    have a := s1 _ ((hM w hw).2.2.1 _ (inv_mem hk))
    have b := (hW _ a.2).2.2.1 k hk
    rw [rightTranslate_sub₂, rightTranslate_rightTranslate_inv, ← hA _ a.1 k hk] at b
    have := sub_mem (s1 w hw).2 b
    rw [Submodule.mem_comap, map_sub]
    convert this using 1; abel
  rw [Submodule.mem_comap, map_sub] at this
  convert sub_mem (s1 w hw).2 this using 1; abel
theorem lD_add_of_smoothG {f g : G 𝕜 n → ℂ} (a : SmoothG f) (b : SmoothG g) (X) : lD X (f + g) = lD X f + lD X g :=
  (lL X).map_add ⟨f, a⟩ ⟨g, b⟩
theorem strict {N P Q : Submodule ℂ (G 𝕜 n → ℂ)} (hN : IsGK N) (hP : IsGK P) (hQ : IsGK Q) (le : N ≤ P)
    (h : HasNonzeroMapToQuotient N P Q) : ∃ A : (G 𝕜 n → ℂ) →ₗ[ℂ] (G 𝕜 n → ℂ), (∃ q ∈ Q, A q ∉ N) ∧ ∀ q ∈ Q, A q ∈ P ∧
      (∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), A (rt k q) = rt k (A q)) ∧ ∀ X, A (lD X q) - lD X (A q) ∈ N := by
  obtain ⟨T, ⟨q0, a0, b0⟩, t⟩ := h
  obtain ⟨A, h⟩ := exists_equivariant_average_mod_submodule hP hQ T fun q hq => (t q hq).1
  have d (q) (hq : q ∈ Q) : A q - T q ∈ N := (h q hq).2.2 N _ fun k hk => by
    have := neg_mem ((t _ ((hQ q hq).2.2.1 _ (inv_mem hk))).2.1 k hk)
    rwa [rightTranslate_rightTranslate_inv, neg_sub] at this
  refine ⟨A, ⟨q0, a0, fun c => b0 (by simpa using sub_mem c (d q0 a0))⟩, fun q hq => ⟨(h q hq).1, (h q hq).2.1, fun X => ?_⟩⟩
  have e : lD X (A q) = lD X (A q - T q) + lD X (T q) := by
    rw [← lD_add_of_smoothG (hN _ (d q hq)).1 (hP _ (t q hq).1).1, sub_add_cancel]
  have := sub_mem (add_mem (d _ ((hQ q hq).2.2.2 X)) ((t q hq).2.2 X)) ((hN _ (d q hq)).2.2.2 X)
  rw [e]; convert this using 1; abel
theorem isGK_sup_map_of_equivariant_mod {N P Q : Submodule ℂ (G 𝕜 n → ℂ)} (hN : IsGK N) (hP : IsGK P) (hQ : IsGK Q) (le : N ≤ P)
    {A : (G 𝕜 n → ℂ) →ₗ[ℂ] (G 𝕜 n → ℂ)} (h : ∀ q ∈ Q, A q ∈ P ∧
      (∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), A (rt k q) = rt k (A q)) ∧ ∀ X, A (lD X q) - lD X (A q) ∈ N) :
    N ⊔ Q.map A ≤ P ∧ IsGK (N ⊔ Q.map A) := by
  have l : N ⊔ Q.map A ≤ P := sup_le le (by rintro _ ⟨q, hq, rfl⟩; exact (h q hq).1)
  refine ⟨l, fun f hf => ⟨(hP f (l hf)).1, (hP f (l hf)).2.1, ?_⟩⟩
  obtain ⟨x, hx, _, ⟨q, hq, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hf
  refine ⟨fun k hk => ?_, fun X => ?_⟩
  · exact Submodule.add_mem_sup ((hN x hx).2.2.1 k hk) ⟨_, (hQ q hq).2.2.1 k hk, (h q hq).2.1 k hk⟩
  · have := Submodule.add_mem_sup (sub_mem ((hN x hx).2.2.2 X) ((h q hq).2.2 X))
      (Submodule.mem_map_of_mem (f := A) ((hQ q hq).2.2.2 X))
    change lD X _ ∈ _
    rw [lD_add_of_smoothG (hN x hx).1 (hP _ (h q hq).1).1]
    convert this using 1; abel
end InducedModule.InducedModuloSubmodule
end
end
section
open Matrix MeasureTheory Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace InducedModule.InducedModuloSubmodule
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.ShintaniLocalBaseChange LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.B LocalHarmonicAnalysis.Lr.P
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {β : SymplecticTransfer.Blocks n} {m : Fin β.r → ℕ} {o : ∀ i, Fin (m i) ≃o β.B i}
variable {A B W : Submodule ℂ (LeviProductGL 𝕜 m → ℂ)} {f : G 𝕜 n → ℂ} {TT : (LeviProductGL 𝕜 m → ℂ) →ₗ[ℂ] (LeviProductGL 𝕜 m → ℂ)}
def CommutesWithLieModulo (A W : Submodule ℂ (LeviProductGL 𝕜 m → ℂ)) (TT : (LeviProductGL 𝕜 m → ℂ) →ₗ[ℂ] (LeviProductGL 𝕜 m → ℂ)) : Prop :=
  ∀ F ∈ A, ∀ i Y, ∃ F' ∈ A, ∃ F'', IsBlockDerivative i Y F F' ∧ IsBlockDerivative i Y (TT F) F'' ∧ TT F' - F'' ∈ W
theorem Id_mono (h : A ≤ B) : InducedFromLeviSubmodule o A ≤ InducedFromLeviSubmodule o B := fun _ a => ⟨a.1, a.2.1, a.2.2.1, fun k hk => h (a.2.2.2 k hk)⟩
theorem Id_sub {g} (h : f ∈ InducedFromLeviSubmodule o ⊤) (h' : g ∈ InducedFromLeviSubmodule o ⊤)
    (e : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), E o (rtL k f) - E o (rtL k g) ∈ W) : f - g ∈ InducedFromLeviSubmodule o W :=
  let a := sub_mem h h'
  ⟨a.1, a.2.1, a.2.2.1, fun k hk => by rw [map_sub, map_sub]; exact e k hk⟩
variable (D : Dat o A B TT) (H : CommutesWithLieModulo A W TT)
include D H
theorem restrict_lieDeriv_commutator_mem (h : f ∈ InducedFromLeviSubmodule o A) (X) : E o (lD X f) ∈ A ∧ TT (E o (lD X f)) - E o (lD X (Φ o TT f)) ∈ W := by
  have h' := Φ_mem D h
  let Q (X) := E o (lD X f) ∈ A ∧ TT (E o (lD X f)) - E o (lD X (Φ o TT f)) ∈ W
  have ad (X Y) (a : Q X) (b : Q Y) : Q (X + Y) := by
    simp only [Q]
    rw [show lD (X + Y) f = lD X f + lD Y f from (lX h.1).map_add X Y,
      show lD (X + Y) (Φ o TT f) = lD X _ + lD Y _ from (lX h'.1).map_add X Y, map_add, map_add, map_add,
      add_sub_add_comm]
    exact ⟨add_mem a.1 b.1, add_mem a.2 b.2⟩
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
    have : Φ o TT (lD Y f) = lD Y (Φ o TT f) := funext fun g => by
      have := b (Φ o TT) g
      simp only [fun t => inducedMap_rt_comm D h (sk_K e t)] at this
      exact (lD_eq_of_hasDerivAt this).symm
    rw [← E_Φ1 D a, this, sub_self]; exact zero_mem _
  rw [matrix_eq_sum_single X]
  refine sum_induction _ Q ad z fun a _ => sum_induction _ Q ad z fun b _ => ?_
  generalize X a b = z
  rcases lt_trichotomy (β.blk a) (β.blk b) with e | e | e
  · exact N e z
  · obtain ⟨j, a, rfl⟩ := ex_o o a
    obtain ⟨j', b, rfl⟩ := ex_o o b
    obtain rfl : j = j' := by rwa [blk_o, blk_o] at e
    obtain ⟨F', a1, F'', a2, a3, a4⟩ := H _ (Id_E h) j (single a b z)
    rw [← E_Φ1 D h] at a3
    simp only [Q]
    rw [E_L a2, E_L a3, map_add, map_smul, E_Φ1 D h, add_sub_add_left_eq_sub]
    exact ⟨add_mem (A.smul_mem _ (Id_E h)) a1, a4⟩
  · rw [← sub_add_cancel (single a b z) (single b a (star z))]
    exact ad _ _ (S _ (by simp [conjTranspose_single])) (N e _)
theorem induced_lieDeriv_commutator_mem (h : f ∈ InducedFromLeviSubmodule o A) (X) : Φ o TT (lD X f) - lD X (Φ o TT f) ∈ InducedFromLeviSubmodule o W := by
  have ni {f : G 𝕜 n → ℂ} (h : IsUnipotentRadicalInvariant₂ o f) : IsUnipotentRadicalInvariant₂ o (lD X f) := fun l p q g => by simp only [lieDerivativeAlong, mul_assoc, h l p q]
  have k1 (k) (hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) := restrict_lieDeriv_commutator_mem D H (rt_mem_inducedFromLevi h hk) (k.val * X * (k⁻¹).val)
  have a : lD X f ∈ InducedFromLeviSubmodule o A := ⟨smoothG_lieDerivative h.1 X, finiteUnder_lieDerivative h.1 h.2.1 X, ni h.2.2.1, fun k hk => by
    have := (k1 k hk).1
    rwa [← rt_lD_eq_lD_conj] at this⟩
  have h' := Φ_mem D h
  refine Id_sub (Id_mono le_top (Φ_mem D a)) ⟨smoothG_lieDerivative h'.1 X, finiteUnder_lieDerivative h'.1 h'.2.1 X, ni h'.2.2.1, fun _ _ => trivial⟩
    fun k hk => ?_
  have := (k1 k hk).2
  rw [inducedMap_rt_comm D h hk, ← rt_lD_eq_lD_conj, ← rt_lD_eq_lD_conj] at this
  rw [E_Φ D a hk]; exact this
end InducedModule.InducedModuloSubmodule
end
end
section
open Matrix MeasureTheory Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.InducedModuloSubmodule
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.ShintaniLocalBaseChange LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.B LocalHarmonicAnalysis.Lr.P
open Function (update)
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {β : SymplecticTransfer.Blocks n} {m : Fin β.r → ℕ} {o : ∀ i, Fin (m i) ≃o β.B i}
  {P : ∀ i, Submodule ℂ (G 𝕜 (m i) → ℂ)} {c : Fin β.r} {M M' N Q : Submodule ℂ (G 𝕜 (m c) → ℂ)}
def pu (c : Fin β.r) (φ : ∀ i, G 𝕜 (m i) → ℂ) (ψ : G 𝕜 (m c) → ℂ) : LeviProductGL 𝕜 m → ℂ := fun l => ∏ j, update φ c ψ j (l j)
abbrev tu (P : ∀ i, Submodule ℂ (G 𝕜 (m i) → ℂ)) (c : Fin β.r) (M : Submodule ℂ (G 𝕜 (m c) → ℂ)) := tn (update P c M)
theorem updateProduct_apply (φ : ∀ i, G 𝕜 (m i) → ℂ) (ψ l) : pu c φ ψ l = ψ (l c) * ∏ j ∈ univ.erase c, φ j (l j) := by
  rw [pu, ← mul_prod_erase _ _ (mem_univ c), Function.update_self]
  congr 1
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
theorem productUpdate_sub_eq (φ : ∀ i, G 𝕜 (m i) → ℂ) (ψ ψ') : pu c φ ψ - pu c φ ψ' = pu c φ (ψ - ψ') :=
  funext fun l => by simp only [Pi.sub_apply, updateProduct_apply, sub_mul]
theorem updateProduct_mem_updateTensor {φ : ∀ i, G 𝕜 (m i) → ℂ} {ψ} (h : ∀ j, j ≠ c → φ j ∈ P j) (h' : ψ ∈ M) : pu c φ ψ ∈ tu P c M :=
  prod_mem_tn (φ := update φ c ψ) fun j => by
    by_cases e : j = c
    · subst e; rwa [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne e, Function.update_of_ne e]; exact h j e
theorem tu_induction {p : (LeviProductGL 𝕜 m → ℂ) → Prop} (h : ∀ (φ : ∀ i, G 𝕜 (m i) → ℂ) ψ, (∀ j, j ≠ c → φ j ∈ P j) → ψ ∈ M → p (pu c φ ψ))
    (z : p 0) (a : ∀ x y, p x → p y → p (x + y)) (s : ∀ (c : ℂ) x, p x → p (c • x)) : ∀ F ∈ tu P c M, p F :=
  tn_induction (fun φ b => by
    have := h φ (φ c) (fun j e => by have := b j; rwa [Function.update_of_ne e] at this)
      (by have := b c; rwa [Function.update_self] at this)
    unfold pu at this
    rwa [Function.update_eq_self] at this) z a s
theorem map_mem_of_forall_updateProduct {W : Submodule ℂ (LeviProductGL 𝕜 m → ℂ)} (L : (LeviProductGL 𝕜 m → ℂ) →ₗ[ℂ] (LeviProductGL 𝕜 m → ℂ))
    (h : ∀ (φ : ∀ i, G 𝕜 (m i) → ℂ) ψ, (∀ j, j ≠ c → φ j ∈ P j) → ψ ∈ M → L (pu c φ ψ) ∈ W) : ∀ F ∈ tu P c M, L F ∈ W :=
  tu_induction h (by simp) (fun _ _ a b => by rw [map_add]; exact add_mem a b) fun _ _ a => by
    rw [map_smul]; exact W.smul_mem _ a
theorem tu_le_tu_of_le (h : M ≤ M') : tu P c M ≤ tu P c M' := map_mem_of_forall_updateProduct LinearMap.id fun _ _ a b => updateProduct_mem_updateTensor a (h b)
theorem exD (hP : ∀ i, IsGK (P i)) (hM : IsGK M') {A : (G 𝕜 (m c) → ℂ) →ₗ[ℂ] (G 𝕜 (m c) → ℂ)}
    (h : ∀ w ∈ M, A w ∈ M' ∧ ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin (m c)), A (rt k w) = rt k (A w)) :
    ∃ TT, Dat o (tu P c M) (tu P c M') TT ∧ ∀ φ ψ, TT (pu c φ ψ) = pu c φ (A ψ) := by
  let T : ∀ i, (G 𝕜 (m i) → ℂ) →ₗ[ℂ] (G 𝕜 (m i) → ℂ) := update (fun _ => LinearMap.id) c A
  have t1 : T c = A := Function.update_self _ _ _
  have t2 (j) (e : j ≠ c) : T j = LinearMap.id := Function.update_of_ne e _ _
  obtain ⟨TT, e⟩ := exists_tensor_operator_pi T
  refine ⟨TT, dat o (fun j => ?_) (fun j => ?_) e, fun φ ψ => (e _).trans (funext fun l => prod_congr rfl fun j _ => ?_)⟩
  · by_cases e : j = c
    · subst e; rwa [Function.update_self]
    · rw [Function.update_of_ne e]; exact hP j
  · by_cases e : j = c
    · subst e; rw [Function.update_self, Function.update_self, t1]; exact h
    · rw [Function.update_of_ne e, Function.update_of_ne e, t2 j e]; exact fun f a => ⟨a, fun _ _ => rfl⟩
  · by_cases e : j = c
    · subst e; rw [Function.update_self, Function.update_self, t1]
    · rw [Function.update_of_ne e, Function.update_of_ne e, t2 j e]; rfl
theorem deriv_updateProduct_same (φ : ∀ i, G 𝕜 (m i) → ℂ) {ψ} (h : SmoothG ψ) (Y) : IsBlockDerivative c Y (pu c φ ψ) (pu c φ (lD Y ψ)) := by
  have := isBlockDerivative_prod (update φ c ψ) c Y (ψ := lD Y ψ) (by rw [Function.update_self]; exact hasDerivAt_lD_of_smoothG h Y)
  rwa [Function.update_idem] at this
theorem deriv_updateProduct_of_ne (φ : ∀ i, G 𝕜 (m i) → ℂ) (ψ) {i} (e : i ≠ c) (h : SmoothG (φ i)) (Y) :
    IsBlockDerivative i Y (pu c φ ψ) (pu c (update φ i (lD Y (φ i))) ψ) := by
  have := isBlockDerivative_prod (update φ c ψ) i Y (ψ := lD Y (φ i)) (by rw [Function.update_of_ne e]; exact hasDerivAt_lD_of_smoothG h Y)
  rwa [Function.update_comm e.symm] at this
theorem commutesWithLieModulo_updateTensor (hP : ∀ i, IsGK (P i)) (hQ : IsGK Q) {A : (G 𝕜 (m c) → ℂ) →ₗ[ℂ] (G 𝕜 (m c) → ℂ)}
    (h : ∀ q ∈ Q, A q ∈ P c ∧ ∀ X, A (lD X q) - lD X (A q) ∈ N) {TT : (LeviProductGL 𝕜 m → ℂ) →ₗ[ℂ] (LeviProductGL 𝕜 m → ℂ)}
    (e : ∀ φ ψ, TT (pu c φ ψ) = pu c φ (A ψ)) : CommutesWithLieModulo (tu P c Q) (tu P c N) TT :=
  tu_induction (fun φ ψ a b i Y => by
      by_cases x : i = c
      · subst x
        refine ⟨_, updateProduct_mem_updateTensor a ((hQ _ b).2.2.2 Y), _, deriv_updateProduct_same φ (hQ _ b).1 Y, e _ _ ▸ deriv_updateProduct_same φ (hP _ _ (h _ b).1).1 Y, ?_⟩
        rw [e, productUpdate_sub_eq]; exact updateProduct_mem_updateTensor a ((h _ b).2 Y)
      · refine ⟨_, updateProduct_mem_updateTensor (fun j y => ?_) b, _, deriv_updateProduct_of_ne φ ψ x (hP _ _ (a i x)).1 Y,
          e _ _ ▸ deriv_updateProduct_of_ne φ _ x (hP _ _ (a i x)).1 Y, by rw [e, sub_self]; exact zero_mem _⟩
        by_cases z : j = i
        · subst z; rw [Function.update_self]; exact (hP _ _ (a j x)).2.2.2 Y
        · rw [Function.update_of_ne z]; exact a j y)
    (fun i Y => ⟨0, zero_mem _, 0, fun _ => hasDerivAt_const _ _, by rw [map_zero]; exact fun _ => hasDerivAt_const _ _,
      by simp⟩)
    (fun x y a b i Y => let ⟨_, a1, _, a2, a3, a4⟩ := a i Y; let ⟨_, b1, _, b2, b3, b4⟩ := b i Y
      ⟨_, add_mem a1 b1, _, fun l => (a2 l).add (b2 l), by rw [map_add]; exact fun l => (a3 l).add (b3 l), by
        have := add_mem a4 b4
        rwa [← add_sub_add_comm, ← map_add] at this⟩)
    fun s x a i Y => let ⟨_, a1, _, a2, a3, a4⟩ := a i Y
      ⟨_, Submodule.smul_mem _ s a1, _, fun l => (a2 l).const_mul s, by
        rw [map_smul]; exact fun l => (a3 l).const_mul s, by
        have := Submodule.smul_mem _ s a4
        rwa [smul_sub, ← map_smul] at this⟩
theorem exMax {V : Submodule ℂ (G 𝕜 n → ℂ)} :
    ∃ N, Maximal (· ∈ {M | M ≤ P c ∧ IsGK M ∧ InducedFromLeviSubmodule o (tu P c M) ≤ V}) N := by
  refine (zorn_le_nonempty₀ {M | M ≤ P c ∧ IsGK M ∧ InducedFromLeviSubmodule o (tu P c M) ≤ V} (fun s hs ch y hy => ⟨sSup s, ⟨sSup_le fun M h => (hs h).1, fun f hf => ?_, fun f hf => ?_⟩,
    fun z => le_sSup⟩) ⊥ ⟨bot_le, ?_, fun f hf => ?_⟩).imp fun _ h => h.2
  · obtain ⟨M, a, b⟩ := (Submodule.mem_sSup_of_directed ⟨y, hy⟩ ch.directedOn).1 hf
    have := (hs a).2.1 f b
    exact ⟨this.1, this.2.1, fun k hk => le_sSup a (this.2.2.1 k hk), fun X => le_sSup a (this.2.2.2 X)⟩
  · have : FiniteDimensional ℂ (sK f) := hf.2.1
    have fg : ((sK f).map (E o)).FG := (Module.Finite.iff_fg).1 inferInstance
    obtain ⟨_, ⟨M, a, rfl⟩, b⟩ := (Submodule.fg_iff_compact _).1 fg (tu P c '' s) _ ⟨_, y, hy, rfl⟩
      (ch.directedOn.mono_comp fun _ _ => tu_le_tu_of_le) (isLUB_sSup _) (by
        rintro _ ⟨g, hg, rfl⟩
        refine map_mem_of_forall_updateProduct LinearMap.id (fun φ ψ u v => ?_) _ (Id_E (sK_le_of_rt_mem (fun _ => rt_mem_inducedFromLevi hf) hg))
        obtain ⟨M, a, b⟩ := (Submodule.mem_sSup_of_directed ⟨y, hy⟩ ch.directedOn).1 v
        exact (show tu P c M ≤ sSup (tu P c '' s) from le_sSup (Set.mem_image_of_mem _ a)) (updateProduct_mem_updateTensor u b))
    exact (hs a).2.2 ⟨hf.1, hf.2.1, hf.2.2.1, fun k hk => b ⟨_, rightTranslate_mem_span_translates f hk, rfl⟩⟩
  · rintro _ rfl
    exact ⟨smoothG_const 0, BadulescuRenardClassification.finiteUnder_of_rightTranslate_mem ⊥ fun _ _ => rfl, fun _ _ => rfl, fun X => (lL X).map_zero⟩
  · rw [hf.2.2.1.ext (InducedFromLeviSubmodule o ⊥).zero_mem.2.2.1 fun k hk => ?_]
    · exact zero_mem _
    · rw [map_zero, map_zero]
      refine map_mem_of_forall_updateProduct (W := ⊥) LinearMap.id ?_ _ (hf.2.2.2 k hk)
      rintro φ _ - rfl
      exact funext fun l => by simp [updateProduct_apply]
end InducedModule.InducedModuloSubmodule
namespace InducedModule
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.P InducedModule.InducedModuloSubmodule
theorem indRed : IndRed := by
  intro 𝕜 _ n β m o P c hP V hV gV
  obtain ⟨N, ⟨le, gN, iN⟩, mx⟩ := exMax (o := o) (P := P) (c := c) (V := V)
  have tP : tu P c (P c) = tn P := by rw [tu, Function.update_eq_self]
  refine ⟨N, lt_of_le_of_ne le (by rintro rfl; rw [tP] at iN; exact hV.not_ge iN), gN, fun Q gQ h => ?_⟩
  obtain ⟨A, ⟨q, hq, q0⟩, hA⟩ := strict gN (hP c) gQ le h
  obtain ⟨l', g'⟩ := isGK_sup_map_of_equivariant_mod gN (hP c) gQ le hA
  obtain ⟨S, hS⟩ := exists_equivariant_section_mod gQ g' gN (fun q hq => (hA q hq).2.1) fun w hw => by
    obtain ⟨x, hx, _, ⟨q, hq, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hw
    exact ⟨q, hq, by simpa using hx⟩
  obtain ⟨TT, D, e⟩ := exD (o := o) hP (hP c) fun q hq => ⟨(hA q hq).1, (hA q hq).2.1⟩
  obtain ⟨SS, D', e'⟩ := exD (o := o) hP gQ fun w hw => ⟨(hS w hw).1, (hS w hw).2.1⟩
  have H := commutesWithLieModulo_updateTensor hP gQ (fun q hq => ⟨(hA q hq).1, (hA q hq).2.2⟩) e
  refine ⟨Φ o TT, ?_, fun f hf => ⟨tP ▸ Φ_mem D hf, fun k hk => ?_, fun X => iN (induced_lieDeriv_commutator_mem D H hf X)⟩⟩
  · by_contra! z
    refine q0 (mx ⟨l', g', fun f hf => ?_⟩ le_sup_left (Submodule.mem_sup_right ⟨q, hq, rfl⟩))
    have a := Φ_mem D' hf
    have := iN (Id_sub (Id_mono le_top hf) (Id_mono le_top (Φ_mem D a)) fun k hk => by
      rw [E_Φ D a hk, E_Φ D' hf hk]
      refine map_mem_of_forall_updateProduct (LinearMap.id - TT ∘ₗ SS) (fun φ ψ u v => ?_) _ (hf.2.2.2 k hk)
      rw [LinearMap.sub_apply, LinearMap.comp_apply, e', e, LinearMap.id_apply, productUpdate_sub_eq]
      exact updateProduct_mem_updateTensor u (hS _ v).2.2)
    simpa using add_mem this (z _ a)
  · rw [inducedMap_rt_comm D hf hk]; exact sub_self (SymplecticTransfer.rt k (Φ o TT f)) ▸ zero_mem V
end InducedModule
end
end
