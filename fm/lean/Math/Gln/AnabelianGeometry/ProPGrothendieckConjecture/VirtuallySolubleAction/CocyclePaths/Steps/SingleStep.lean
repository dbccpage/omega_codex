import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CocyclePaths.Lemmas.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.StableFamilies.ParametricLinearSystems
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Cocycles.SplittingSwapLemmas

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule
open scoped Classical
section
variable {C E A B : Type} [Field C] [AddCommGroup E] [Module C E]
theorem span_eq_top_iff_exists_det_ne_zero [FiniteDimensional C E] {d : ℕ} (hd : finrank C E = d) (e : A → E) (l : B → Dual C E) :
    (span C (Set.range e) = ⊤ → (∀ x, (∀ b, l b x = 0) → x = 0) → ∃ (a : Fin d → A) (b : Fin d → B), (Matrix.of fun i j => l (b i) (e (a j))).det ≠ 0) ∧
    ∀ (a : Fin d → A) (b : Fin d → B), (Matrix.of fun i j => l (b i) (e (a j))).det ≠ 0 → span C (Set.range e) = ⊤ := by
  refine ⟨fun h s => ?_, fun a b h => eq_top_iff.2 ((LinearIndependent.span_eq_top_of_card_eq_finrank' (b := e ∘ a) (Fintype.linearIndependent_iff.2 fun g o => congrFun
    (Matrix.eq_zero_of_mulVec_eq_zero h (funext fun i => by simpa [Matrix.mulVec, dotProduct, mul_comm] using congrArg (l (b i)) o))) (by simp [hd])).ge.trans (span_mono (Set.range_comp_subset_range _ _)))⟩
  obtain rfl : finrank C (span C (Set.range e)) = d := by rw [h, finrank_top, hd]
  obtain ⟨f, m, -, li⟩ := exists_fun_fin_finrank_span_eq C (Set.range e)
  choose a ha using m
  exact ⟨a, exists_det_ne_zero_of_dotProduct_injective (fun b j => l b (e (a j))) fun σ o => funext (Fintype.linearIndependent_iff.1 li σ (s _ fun b => by simpa [dotProduct, mul_comm, ha] using o b))⟩
variable (B Z : Submodule C E) (w : A → End C E)
def isIrreducibleBetween : Prop := ∀ W, B ≤ W → W ≤ Z → (∀ a, ∀ c ∈ W, w a c ∈ W) → W = B ∨ W = Z
variable {w} in
theorem list_prod_apply_mem (h : ∀ a, ∀ c ∈ Z, w a c ∈ Z) (L : List A) : ∀ c ∈ Z, (L.map w).prod c ∈ Z := by
  induction L with
  | nil => simp
  | cons a L i => exact fun c m => by rw [List.map_cons, List.prod_cons]; exact h _ _ (i c m)
variable {B Z w}
theorem exists_apply_not_mem_of_isIrreducibleBetween [FiniteDimensional C Z] (le : B ≤ Z) (d : finrank C B + 2 ≤ finrank C Z) (h : isIrreducibleBetween B Z w) : ∃ a, ∃ c ∈ Z, w a c ∉ B := by
  by_contra! n
  have := finiteDimensional_of_le le
  obtain ⟨c, m, o⟩ := SetLike.exists_of_lt (le.lt_of_ne (by rintro rfl; omega))
  have l := sup_le le ((span_singleton_le_iff_mem c Z).2 m)
  obtain e | e := h _ le_sup_left l fun a x k => mem_sup_left (n a x (l k))
  · exact o (e.le (mem_sup_right (mem_span_singleton_self c)))
  · have := finrank_add_le_finrank_add_finrank B (span C {c})
    rw [e, finrank_span_singleton (by rintro rfl; exact o (zero_mem _))] at this
    omega
theorem isIrreducibleBetween_iff_det_ne_zero (p : ℕ) [Fact p.Prime] [IsAlgClosed C] [CharZero C] [FiniteDimensional C Z] (le : B ≤ Z) (hZ : ∀ a, ∀ c ∈ Z, w a c ∈ Z) (hB : ∀ a, ∀ c ∈ B, w a c ∈ B) {S T : Type} (s : S → E) (hs : ∀ i, s i ∈ Z)
    (l : T → Dual C E) (hl : ∀ t, ∀ c ∈ B, l t c = 0) {m : ℕ} (hm : finrank C (Z.map B.mkQ) = m) :
    (Z ≤ span C (Set.range s) → (∀ c, (∀ t, l t c = 0) → c ∈ B) → isIrreducibleBetween B Z w → ∃ (a : Fin (m * m) → List A) (b : Fin (m * m) → S × T), (Matrix.of fun i j => l (b i).2 (((a j).map w).prod (s (b i).1))).det ≠ 0) ∧
    ∀ (a : Fin (m * m) → List A) (b : Fin (m * m) → S × T), (Matrix.of fun i j => l (b i).2 (((a j).map w).prod (s (b i).1))).det ≠ 0 → isIrreducibleBetween B Z w := by
  obtain ⟨π, σ, a1, a2, a3⟩ : ∃ (π : E →ₗ[C] Z.map B.mkQ) (σ : Z.map B.mkQ →ₗ[C] E), (∀ u, σ u ∈ Z) ∧ (∀ u, π (σ u) = u) ∧ ∀ c ∈ Z, π c = 0 ↔ c ∈ B := by
    obtain ⟨f, hf⟩ := (Z.map B.mkQ).subtype.exists_leftInverse_of_injective (ker_subtype _)
    obtain ⟨g, hg⟩ := (B.mkQ.submoduleMap Z).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (LinearMap.submoduleMap_surjective _ _))
    have k : ∀ c : Z, f (B.mkQ c) = B.mkQ.submoduleMap Z c := fun c => LinearMap.congr_fun hf (B.mkQ.submoduleMap Z c)
    exact ⟨f ∘ₗ B.mkQ, Z.subtype ∘ₗ g, fun u => (g u).2, fun u => (k _).trans (LinearMap.congr_fun hg u), fun c o => (Eq.congr_left (k ⟨c, o⟩)).trans (Subtype.ext_iff.trans (Quotient.mk_eq_zero B))⟩
  have a4 : ∀ c ∈ Z, σ (π c) - c ∈ B := fun c o => (a3 _ (sub_mem (a1 _) o)).1 (by rw [map_sub, a2, sub_self])
  let e := fun L : List A => π ∘ₗ (L.map w).prod ∘ₗ σ
  have k : ∀ L, ∀ c ∈ Z, e L (π c) = π ((L.map w).prod c) := fun L c o => sub_eq_zero.1 (by
    have := list_prod_apply_mem B hB L _ (a4 c o)
    exact ((map_sub π _ _).symm.trans (congrArg π (map_sub _ _ _).symm)).trans ((a3 _ (le this)).2 this))
  have q := span_eq_top_iff_exists_det_ne_zero (d := m * m) (by rw [finrank_linearMap, hm]) e fun b : S × T => l b.2 ∘ₗ σ ∘ₗ LinearMap.applyₗ (π (s b.1))
  have r : ∀ L (b : S × T), (l b.2 ∘ₗ σ ∘ₗ LinearMap.applyₗ (π (s b.1))) (e L) = l b.2 ((L.map w).prod (s b.1)) := fun L b =>
    (congrArg (fun u => l b.2 (σ u)) (k L _ (hs _))).trans (sub_eq_zero.1 ((map_sub _ _ _).symm.trans (hl _ _ (a4 _ (list_prod_apply_mem Z hZ L _ (hs _))))))
  simp only [r] at q
  refine ⟨fun sp se ir => q.1 ?_ fun φ o => LinearMap.ext fun u => ?_, fun a b d W l1 l2 st => or_iff_not_imp_left.2 fun n => l2.antisymm fun z o => ?_⟩
  · have := auxiliaryStatement_holds₃ p C Unit _ 1 (Algebra.adjoin C (Set.range e)) (.of_card (n := 0) (by simp)) (by simp) fun W st =>
      (ir (Z ⊓ W.comap π) (fun c o => ⟨le o, show π c ∈ W from (a3 c (le o)).2 o ▸ zero_mem _⟩) inf_le_left fun a c o => ⟨hZ a c o.1, by
        have := (st _ o.2).1 _ (Algebra.subset_adjoin ⟨[a], rfl⟩)
        rwa [k _ c o.1, List.map_singleton, List.prod_singleton] at this⟩).imp
      (fun o => eq_bot_iff.2 fun u n => (a2 u).symm.trans ((a3 _ (a1 u)).2 (o.le ⟨a1 u, show π _ ∈ W by rwa [a2]⟩))) fun o => eq_top_iff.2 fun u _ => a2 u ▸ (o.ge (a1 u)).2
    refine eq_top_iff.2 (((congrArg Subalgebra.toSubmodule this).symm.trans (Algebra.adjoin_eq_span _ _)).le.trans (span_mono fun φ o => ?_))
    induction o using Submonoid.closure_induction with
    | mem _ o => exact o
    | one => exact ⟨[], LinearMap.ext a2⟩
    | mul _ _ _ _ u v =>
      obtain ⟨L, rfl⟩ := u
      obtain ⟨L', rfl⟩ := v
      exact ⟨L ++ L', LinearMap.ext fun u => ((k L _ (list_prod_apply_mem Z hZ L' _ (a1 u))).trans (by simp [e])).symm⟩
  · rw [← a2 u]
    exact (span_le (p := LinearMap.ker (φ ∘ₗ π))).2 (by rintro _ ⟨i, rfl⟩; exact (a2 _).symm.trans ((a3 _ (a1 _)).2 (se _ fun t => o (i, t)))) (sp (a1 u))
  · obtain ⟨c, m, n⟩ := SetLike.exists_of_lt (l1.lt_of_ne' n)
    obtain ⟨f, hf⟩ := Projective.exists_dual_eq_one C (mt (a3 c (l2 m)).1 n)
    obtain ⟨c', m', t⟩ := (span_le (p := (W.map π).comap (LinearMap.applyₗ (π c)))).2 (by rintro _ ⟨L, rfl⟩; exact ⟨_, list_prod_apply_mem W st L c m, (k L c (l2 m)).symm⟩) ((q.2 a b d).ge (mem_top (x := f.smulRight (π z))))
    simpa using add_mem (l1 ((a3 _ (sub_mem o (l2 m'))).1 (by simp [t, hf]))) m'
def reverseOrderedProduct (τ : ℕ → End C E) (m : ℕ) : End C E := ((List.range m).map τ).reverse.prod
theorem reverseOrderedProduct_succ (τ : ℕ → End C E) (m : ℕ) : reverseOrderedProduct τ (m + 1) = τ m * reverseOrderedProduct τ m := by simp [reverseOrderedProduct, List.range_succ]
theorem reverseOrderedProduct_congr {τ τ' : ℕ → End C E} {m : ℕ} (h : ∀ i < m, τ i = τ' i) : reverseOrderedProduct τ m = reverseOrderedProduct τ' m := by rw [reverseOrderedProduct, reverseOrderedProduct, List.map_congr_left fun i o => h i (List.mem_range.1 o)]
theorem reverseOrderedProduct_apply_mem {τ : ℕ → End C E} (M : ℕ → Submodule C E) {m : ℕ} (h : ∀ i < m, ∀ c ∈ M i, τ i c ∈ M (i + 1)) : ∀ c ∈ M 0, reverseOrderedProduct τ m c ∈ M m := by
  induction m with
  | zero => simp [reverseOrderedProduct]
  | succ m i => exact fun c o => reverseOrderedProduct_succ τ m ▸ h m m.lt_succ_self _ (i (fun j l => h j (by omega)) c o)
theorem reverseOrderedProduct_mem_span_products {I : Type} (i₀ : I) {τ : ℕ → End C E} (t : ℕ → I → End C E) (M : ℕ → Submodule C E) {m : ℕ} (h : ∀ i < m, (∀ a, ∀ c ∈ M i, t i a c ∈ M (i + 1)) ∧ τ i ∈ (M i).compatibleMaps ⊥ ⊔ span C (Set.range (t i)))
    {c} (o : c ∈ M 0) : reverseOrderedProduct τ m c ∈ span C (Set.range fun ι : ℕ → I => reverseOrderedProduct (fun i => t i (ι i)) m c) := by
  induction m with
  | zero => exact subset_span ⟨fun _ => i₀, rfl⟩
  | succ m i =>
    rw [reverseOrderedProduct_succ, End.mul_apply]
    refine mem_comap.1 (span_le.2 ?_ (i fun j l => h j (by omega)))
    rintro _ ⟨ι, rfl⟩
    refine (sup_le (c := comap (LinearMap.applyₗ (reverseOrderedProduct (fun i => t i (ι i)) m c)) (span C (Set.range fun ι : ℕ → I => reverseOrderedProduct (fun i => t i (ι i)) (m + 1) c))) (fun f n => bot_le (a := span C _) (n (reverseOrderedProduct_apply_mem M (fun j l => (h j (by omega)).1 _) c o))) (span_le.2 ?_)) (h m m.lt_succ_self).2
    rintro _ ⟨a, rfl⟩
    refine subset_span ⟨Function.update ι m a, ?_⟩
    simp only [reverseOrderedProduct_succ, Function.update_self]
    rw [reverseOrderedProduct_congr (τ' := fun i => t i (ι i)) fun j l => by rw [Function.update_of_ne l.ne]]; rfl
theorem sum_smul_bilinear_eq_zero_of_sum_mul_eq_zero {K V : Type} (b : K →₀ C) (f g : K → V → C) (h : ∀ x y, (b.sum fun k a => a * (f k x * g k y)) = 0) (S : (V → C) →ₗ[C] (V → C) →ₗ[C] E) : (b.sum fun k a => a • S (f k) (g k)) = 0 := by
  let e := Basis.ofVectorSpace C (V → C)
  have h1 : ∀ i, ∑ k ∈ b.support, (b k * e.repr (f k) i) • g k = 0 := fun i => funext fun y => by
    have := congrArg (e.coord i) (show ∑ k ∈ b.support, (b k * g k y) • f k = 0 from funext fun x => by simpa [Finsupp.sum, mul_comm, mul_left_comm, mul_assoc] using h x y)
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  have h2 : ∀ k ∈ b.support, b k • S (f k) (g k) = ∑ i ∈ b.support.biUnion fun k => (e.repr (f k)).support, S (e i) ((b k * e.repr (f k) i) • g k) := fun k m => by
    conv_lhs => rw [← e.linearCombination_repr (f k), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem (fun k => (e.repr (f k)).support) m) _ (by simp)]
    simp [Finset.smul_sum, mul_smul]
  rw [Finsupp.sum, Finset.sum_congr rfl h2, Finset.sum_comm]
  exact Finset.sum_eq_zero fun i _ => by rw [← map_sum, h1, map_zero]
end
variable {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] {N : Set (V → V)} {ψ χ : Pt p V} {v : V → ℂ_[p]} {T : End ℂ_[p] (V → ℂ_[p])}
variable (p N) in
def consistsOfCharacterFixingHoms : Prop := ∀ k ∈ N, Continuous k ∧ (∀ u v, k (u * v) = k u * k v) ∧ ∀ φ : Pt p V, Continuous φ → ∀ y, φ (k y) = φ y
theorem coboundaries_le_cocycles₄ (c : Continuous χ) : TwistedCoboundaries χ ≤ ContinuousTwistedCocycles χ := (span_singleton_le_iff_mem _ _).2 (mem_continuousTwistedCocycles_iff₂.2 ⟨c.sub continuous_const, fun u v => by simp only [map_mul]; ring⟩)
theorem cocycles_stable_of_characterFixingHoms (hN : consistsOfCharacterFixingHoms p N) (c : Continuous χ) : IsStableCocycleSubmodule N χ (ContinuousTwistedCocycles χ) := ⟨coboundaries_le_cocycles₄ c, le_rfl, fun k m d o => mem_continuousTwistedCocycles_iff₂.2 ⟨(mem_continuousTwistedCocycles_iff₂.1 o).1.comp (hN k m).1, fun u v => by simp [(hN k m).2.1, (mem_continuousTwistedCocycles_iff₂.1 o).2, (hN k m).2.2 _ c]⟩⟩
theorem directionStep_properties (hN : consistsOfCharacterFixingHoms p N) (c1 : Continuous ψ) (c2 : Continuous χ) (hv : v ∈ ContinuousTwistedCocycles ψ) (h : T ∈ DirectionSteps N ψ χ v) : (∀ c ∈ ContinuousTwistedCocycles χ, (∃ s, IsCupProductPrimitive₂ ψ χ v c s) → T c ∈ ContinuousTwistedCocycles (ψ * χ)) ∧ (∀ c ∈ TwistedCoboundaries χ, T c = 0) ∧
    ∀ A C' C D, HasInvariantPrimitives N ψ χ A C' C D → v ∈ A → C ≤ ContinuousTwistedCocycles χ → ∀ c ∈ C, T c ∈ D := by
  obtain ⟨b, ⟨⟨b1, -⟩, b2⟩, h⟩ := h
  refine ⟨fun c m ⟨s, o⟩ => h c m s o ▸ mem_continuousTwistedCocycles_iff₂.2 ⟨?_, fun x y => ?_⟩, fun c m => ?_, fun A C' C D ⟨S, q⟩ a l c m => ?_⟩
  · exact (continuous_finsetSum _ fun k n => (o.1.comp (hN k (b1 n)).1).const_smul (b k)).congr fun y => (Finset.sum_apply ..).symm
  · rw [← add_zero (_ + _), ← mul_zero (χ x), ← b2 v hv c m x y]
    simp only [Finsupp.sum, Finset.sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k n => ?_
    simp only [Pi.smul_apply, Function.comp_apply, (hN k (b1 n)).2.1, o.2, (hN k (b1 n)).2.2 _ c1, (hN k (b1 n)).2.2 _ c2, smul_eq_mul, MonoidHom.mul_apply]
    ring
  · obtain ⟨t, rfl⟩ := mem_bc_iff_smul.1 m
    by_cases z : ⇑χ - 1 = 0
    · simp [z]
    obtain ⟨y, z⟩ := Function.ne_iff.1 z
    rw [map_smul, h _ (coboundaries_le_cocycles₄ c2 (sub_one_mem_coboundaries₂ χ)) (v * χ) ⟨(mem_continuousTwistedCocycles_iff₂.1 hv).1.mul c2, fun x y => by simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply, map_mul, (mem_continuousTwistedCocycles_iff₂.1 hv).2]; ring⟩]
    refine smul_eq_zero_of_right _ (funext fun x => mul_right_cancel₀ z ?_)
    rw [Pi.zero_apply, zero_mul, ← mul_zero (χ x), ← b2 v hv _ (coboundaries_le_cocycles₄ c2 (sub_one_mem_coboundaries₂ χ)) x y]
    simp only [Finsupp.sum, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k n => ?_
    simp only [Pi.smul_apply, Function.comp_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, (hN k (b1 n)).2.2 _ c2, smul_eq_mul]
    ring
  · rw [h c (l m) _ (q v a c m).1, ← neg_mem_iff, ← zero_sub, ← sum_smul_bilinear_eq_zero_of_sum_mul_eq_zero b (v ∘ ·) (c ∘ ·) (b2 v hv c (l m)) S, Finsupp.sum, Finsupp.sum, ← Finset.sum_sub_distrib]
    exact sum_mem fun k n => smul_sub (b k) _ (S v c ∘ k) ▸ smul_mem _ _ ((q v a c m).2.2.2 k (b1 n)).1
end ProPGrothendieck.VirtuallySolubleAction
