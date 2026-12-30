import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.TraceFormGram

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Module Submodule Finsupp Matrix
open scoped Kronecker
variable {C Γ X E : Type} [Field C] [Group Γ] [AddCommGroup X] [Module C X] [AddCommGroup E] [Module C E]
def finsuppConvolution (b b' : Γ →₀ C) : Γ →₀ C := b.sum fun g s => b'.sum fun h t => single (g * h) (s * t)
theorem linearCombination_convolution (f : Γ → E) (b b' : Γ →₀ C) : linearCombination C f (finsuppConvolution b b') = b.sum fun g s => b'.sum fun h t => (s * t) • f (g * h) := by
  simp only [finsuppConvolution, map_finsuppSum, linearCombination_single]
theorem linearCombination_convolution_of_mul {A : Type} [Ring A] [Algebra C A] {f : Γ → A} (h : ∀ g k, f (g * k) = f g * f k) (b b' : Γ →₀ C) : linearCombination C f (finsuppConvolution b b') = linearCombination C f b * linearCombination C f b' := by
  rw [linearCombination_convolution]
  simp only [h, linearCombination_apply, Finsupp.sum, Finset.sum_mul_sum, smul_mul_smul_comm]
theorem linearCombination_convolution_of_antiMul {A : Type} [Ring A] [Algebra C A] {f : Γ → A} (h : ∀ g k, f (g * k) = f k * f g) (b b' : Γ →₀ C) : linearCombination C f (finsuppConvolution b b') = linearCombination C f b' * linearCombination C f b := by
  rw [linearCombination_convolution]
  simp only [h, linearCombination_apply, Finsupp.sum, Finset.sum_mul_sum, smul_mul_smul_comm]
  exact Finset.sum_comm.trans (by simp only [mul_comm (b _)])
variable (P : Γ → End C X)
def rAn : Prop := P 1 = 1 ∧ ∀ g k, P (g * k) = P k * P g
def isGroupInvariantSubmodule (S : Submodule C X) : Prop := ∀ g, ∀ c ∈ S, P g c ∈ S
def annihilatesSubquotient (S' S : Submodule C X) (b : Γ →₀ C) : Prop := ∀ c ∈ S, linearCombination C P b c ∈ S'
def isSimpleSubquotient (S' S : Submodule C X) : Prop := isGroupInvariantSubmodule P S' ∧ isGroupInvariantSubmodule P S ∧ S' < S ∧ ∀ T, isGroupInvariantSubmodule P T → S' < T → T ≤ S → T = S
variable {P} {S' S T' T : Submodule C X}
omit [Group Γ] in
theorem r_ap (b : Γ →₀ C) (c : X) : linearCombination C P b c = b.sum fun g s => s • P g c := by simp [linearCombination_apply, Finsupp.sum]
omit [Group Γ] in
theorem isGroupInvariantSubmodule.kl (h : isGroupInvariantSubmodule P S) (b) : annihilatesSubquotient P S S b := fun c m => r_ap (P := P) b c ▸ sum_mem fun g _ => smul_mem _ _ (h g c m)
omit [Group Γ] in
theorem exists_isSimpleSubquotient_of_invariant (J : Submodule C X → Submodule C X → Prop) (sp : ∀ S' T S, isGroupInvariantSubmodule P S' → isGroupInvariantSubmodule P T → isGroupInvariantSubmodule P S → S' ≤ T → T ≤ S → J S' S → J S' T ∨ J T S) (ne : ∀ S, ¬ J S S) (n : ℕ) :
    ∀ S' S : Submodule C X, FiniteDimensional C S → finrank C S - finrank C S' = n → isGroupInvariantSubmodule P S' → isGroupInvariantSubmodule P S → S' ≤ S → J S' S → ∃ T' T, S' ≤ T' ∧ T ≤ S ∧ isSimpleSubquotient P T' T ∧ J T' T := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S' S f e a b l j
    by_cases h : ∀ T, isGroupInvariantSubmodule P T → S' < T → T ≤ S → T = S
    · exact ⟨S', S, le_rfl, le_rfl, ⟨a, b, l.lt_of_ne fun o => ne S (o ▸ j), h⟩, j⟩
    obtain ⟨T, t, l1, l2, o⟩ : ∃ T, isGroupInvariantSubmodule P T ∧ S' < T ∧ T ≤ S ∧ T ≠ S := by simpa using h
    have : FiniteDimensional C T := finiteDimensional_of_le l2
    have := finrank_lt_finrank_of_lt l1
    have := finrank_lt_finrank_of_lt (l2.lt_of_ne o)
    rcases sp S' T S a t b l1.le l2 j with k | k
    · obtain ⟨U', U, u1, u2, u⟩ := ih _ (by omega) S' T ‹_› rfl a t l1.le k
      exact ⟨U', U, u1, u2.trans l2, u⟩
    · obtain ⟨U', U, u1, u2, u⟩ := ih _ (by omega) T S f rfl t b l2 k
      exact ⟨U', U, l1.le.trans u1, u2, u⟩
omit [Group Γ] in
theorem r_top [FiniteDimensional C S] (a : isGroupInvariantSubmodule P S') (b : isGroupInvariantSubmodule P S) (l : S' < S) : ∃ T', S' ≤ T' ∧ isSimpleSubquotient P T' S := by
  obtain ⟨T', T, u, -, s, rfl, -⟩ := exists_isSimpleSubquotient_of_invariant (P := P) (fun T' T => T = S ∧ T' ≠ S) (fun _ T _ _ _ _ _ _ j => (em (T = S)).imp (⟨·, j.2⟩) (⟨j.1, ·⟩)) (fun _ j => j.2 j.1) _ S' S ‹_› rfl a b l.le ⟨rfl, l.ne⟩
  exact ⟨T', u, s⟩
variable (an : rAn P)
include an
theorem exists_sub_linearCombination_mem_of_simple (h : isSimpleSubquotient P S' S) (I : Submodule C (Γ →₀ C)) (i : ∀ g, ∀ b ∈ I, finsuppConvolution b (single g 1) ∈ I) {w} (m : w ∈ S) (o : ∃ b ∈ I, linearCombination C P b w ∉ S') {c} (k : c ∈ S) : ∃ b ∈ I, c - linearCombination C P b w ∈ S' := by
  let Y := I.map ((LinearMap.applyₗ w).comp (linearCombination C P))
  have := h.2.2.2 (S' ⊔ Y) (fun g x o => by
    obtain ⟨y, a, _, ⟨b, k, rfl⟩, rfl⟩ := mem_sup.1 o
    rw [map_add]
    exact add_mem_sup (h.1 g y a) ⟨_, i g b k, by simp [linearCombination_convolution_of_antiMul an.2]⟩) (left_lt_sup.2 fun l => o.elim fun b k => k.2 (l ⟨b, k.1, rfl⟩)) (sup_le h.2.2.1.le (by rintro _ ⟨b, -, rfl⟩; exact h.2.1.kl b w m))
  obtain ⟨y, a, _, ⟨b, k', rfl⟩, rfl⟩ := mem_sup.1 (this.ge k)
  exact ⟨b, k', by simpa using a⟩
theorem r_one (h : isSimpleSubquotient P S' S) : ¬ annihilatesSubquotient P S' S (single 1 1) := fun k => h.2.2.1.not_ge fun c m => by simpa [an.1] using k c m
theorem r_spl (h : isSimpleSubquotient P S' S) {Φ : Γ → End C E} (an' : rAn Φ) {M₁ M₂ M₃ : Submodule C E} (s : isGroupInvariantSubmodule Φ M₂) (k : ∀ b, annihilatesSubquotient Φ M₃ M₁ b → annihilatesSubquotient P S' S b) :
    (∀ b, annihilatesSubquotient Φ M₃ M₂ b → annihilatesSubquotient P S' S b) ∨ ∀ b, annihilatesSubquotient Φ M₂ M₁ b → annihilatesSubquotient P S' S b := by
  refine or_iff_not_imp_right.2 fun n a' k' c m => ?_
  obtain ⟨a, ka, w, mw, nw⟩ : ∃ a, annihilatesSubquotient Φ M₂ M₁ a ∧ ∃ w ∈ S, linearCombination C P a w ∉ S' := by simpa [annihilatesSubquotient] using n
  obtain ⟨x, -, hx⟩ := exists_sub_linearCombination_mem_of_simple an h ⊤ (fun _ _ _ => trivial) (h.2.1.kl a w mw) ⟨single 1 1, trivial, by simpa [an.1] using nw⟩ m
  have := k (finsuppConvolution (finsuppConvolution a x) a') (fun e o => by rw [linearCombination_convolution_of_antiMul an'.2, linearCombination_convolution_of_antiMul an'.2]; exact k' _ (s.kl x _ (ka e o))) w mw
  rw [linearCombination_convolution_of_antiMul an.2, linearCombination_convolution_of_antiMul an.2] at this
  simpa using add_mem (h.1.kl a' _ hx) this
theorem jordanHolder_exists_simple_annihilates_iff (h : isSimpleSubquotient P T' T) [FiniteDimensional C S] (a : isGroupInvariantSubmodule P S') (b : isGroupInvariantSubmodule P S) (l : S' ≤ S) (k : ∀ b, annihilatesSubquotient P S' S b → annihilatesSubquotient P T' T b) : ∃ B' B, S' ≤ B' ∧ B ≤ S ∧ isSimpleSubquotient P B' B ∧ ∀ b, annihilatesSubquotient P B' B b ↔ annihilatesSubquotient P T' T b := by
  classical
  obtain ⟨B', B, l1, l2, s, j⟩ := exists_isSimpleSubquotient_of_invariant (P := P) (fun B' B => ∀ b, annihilatesSubquotient P B' B b → annihilatesSubquotient P T' T b) (fun _ _ _ _ t _ _ _ => r_spl an h an t) (fun S j => r_one an h (j _ fun c m => by simpa [an.1])) _ S' S ‹_› rfl a b l k
  refine ⟨B', B, l1, l2, s, fun e => ⟨j e, fun ke => by_contra fun n => ?_⟩⟩
  let I : Submodule C (Γ →₀ C) := (T.compatibleMaps T').comap (linearCombination C P)
  have ind : ∀ t : Finset X, ↑t ⊆ (B : Set X) → ∃ u, u - single 1 1 ∈ I ∧ ∀ c ∈ t, linearCombination C P u c ∈ B' := fun t => by
    induction t using Finset.induction_on with
    | empty => exact fun _ => ⟨single 1 1, by simp, by simp⟩
    | insert v t _ ih =>
      intro o
      rw [Finset.coe_insert, Set.insert_subset_iff] at o
      obtain ⟨u, u1, u2⟩ := ih o.2
      by_cases z : linearCombination C P u v ∈ B'
      · exact ⟨u, u1, by simpa [z] using u2⟩
      have mw := s.2.1.kl u v o.1
      obtain ⟨c, mc, nc⟩ : ∃ c ∈ B, linearCombination C P e c ∉ B' := by simpa [annihilatesSubquotient] using n
      obtain ⟨x, -, hx⟩ := exists_sub_linearCombination_mem_of_simple an s ⊤ (fun _ _ _ => trivial) mw ⟨single 1 1, trivial, by simpa [an.1] using z⟩ mc
      obtain ⟨i, mi, hi⟩ := exists_sub_linearCombination_mem_of_simple an s I (fun g b k c m => show linearCombination C P _ c ∈ T' by rw [linearCombination_convolution_of_antiMul an.2]; exact h.1.kl _ _ (k m)) mw
        ⟨finsuppConvolution x e, fun c m => show linearCombination C P _ c ∈ T' by rw [linearCombination_convolution_of_antiMul an.2]; exact ke _ (h.2.1.kl x c m), fun q => nc (by rw [linearCombination_convolution_of_antiMul an.2] at q; simpa using add_mem (s.1.kl e _ hx) q)⟩ mw
      refine ⟨u - finsuppConvolution u i, ?_, fun c m => ?_⟩
      · rw [sub_right_comm]
        exact sub_mem u1 fun c m => show linearCombination C P _ c ∈ T' by rw [linearCombination_convolution_of_antiMul an.2]; exact mi (h.2.1.kl u c m)
      rw [map_sub, linearCombination_convolution_of_antiMul an.2]
      rcases Finset.mem_insert.1 m with rfl | m
      exacts [hi, sub_mem (u2 c m) (s.1.kl i _ (u2 c m))]
  have : FiniteDimensional C B := finiteDimensional_of_le l2
  obtain ⟨t, ht⟩ := (fg_iff_finiteDimensional B).2 this
  obtain ⟨u, u1, u2⟩ := ind t (ht ▸ subset_span)
  have ku : u ∈ I := fun c m => j u (fun c m => (span_le (p := B'.comap (linearCombination C P u))).2 u2 (ht.ge m)) c m
  exact r_one an h fun c m => (show single 1 1 ∈ I by simpa using sub_mem ku u1) m
theorem exists_matrices_of_subquotient [IsAlgClosed C] (h : isSimpleSubquotient P S' S) [FiniteDimensional C S] : ∃ (n : ℕ) (α : Γ →* Matrix (Fin (n + 1)) (Fin (n + 1)) C) (l : Fin (n + 1) → X) (f : Fin (n + 1) → X →ₗ[C] C), span C (Set.range α) = ⊤ ∧ (∀ i, l i ∈ S) ∧
    (∀ g i j, α g i j = f j (P g (l i))) ∧ ∀ u ∈ S, (u ∈ S' ↔ ∀ j, f j u = 0) ∧ u - ∑ j, f j u • l j ∈ S' ∧ ∀ g j, f j (P g u) = ∑ i, f i u * α g i j := by
  let M := S.map S'.mkQ
  obtain ⟨w, w1, w2⟩ := SetLike.exists_of_lt h.2.2.1
  have : Nontrivial M := ⟨⟨_, w, w1, rfl⟩, 0, fun e => w2 ((Quotient.mk_eq_zero _).1 (congrArg Subtype.val e))⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.2 (finrank_pos (R := C) (M := M))
  let e := finBasisOfFinrankEq C M hn
  obtain ⟨q, hq⟩ := M.subtype.exists_leftInverse_of_injective M.ker_subtype
  replace hq : ∀ x : M, q x = x := DFunLike.congr_fun hq
  choose l l1 l2 using fun i => (e i).2
  let f : Fin (n + 1) → X →ₗ[C] C := fun j => e.coord j ∘ₗ q ∘ₗ S'.mkQ
  have f0 : ∀ u ∈ S', ∀ j, f j u = 0 := fun u m j => by simp [f, (Quotient.mk_eq_zero _).2 m]
  have f1 : ∀ i j, f j (l i) = (1 : Matrix _ _ C) i j := fun i j => by
    simp only [f, LinearMap.comp_apply, l2, hq, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, one_apply]
  have f2 : ∀ u ∈ S, u - ∑ j, f j u • l j ∈ S' := fun u m => by
    have := congrArg M.subtype (e.sum_repr ⟨_, u, m, rfl⟩)
    rw [← Quotient.mk_eq_zero, ← mkQ_apply, map_sub, map_sum, sub_eq_zero]
    refine this.symm.trans ((map_sum ..).trans (Finset.sum_congr rfl fun j _ => ?_))
    rw [map_smul, map_smul, l2, ← hq ⟨_, u, m, rfl⟩]; rfl
  have f3 : ∀ u ∈ S, ∀ g j, f j (P g u) = ∑ i, f i u * f j (P g (l i)) := fun u m g j => by simpa [sub_eq_zero] using f0 _ (h.1 g _ (f2 u m)) j
  let α : Γ →* Matrix (Fin (n + 1)) (Fin (n + 1)) C := ⟨⟨fun g => of fun i j => f j (P g (l i)), Matrix.ext fun i j => by simp [an.1, f1]⟩, fun g k => Matrix.ext fun i j => show f j (P (g * k) (l i)) = _ by
    rw [an.2]; exact f3 _ (h.2.1 g _ (l1 i)) k j⟩
  have f4 : ∀ u ∈ S, (∀ j, f j u = 0) → u ∈ S' := fun u m o => by simpa [o] using f2 u m
  refine ⟨n, α, l, f, ?_, l1, fun _ _ _ => rfl, fun u m => ⟨⟨f0 u, f4 u m⟩, f2 u m, f3 u m⟩⟩
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) C ≃ₗ[C] End C (Fin (n + 1) → C) := (transposeLinearEquiv _ _ C C).trans toLin'
  have hL : ∀ a v, L a v = v ᵥ* a := fun a v => mulVec_transpose a v
  have := IR.span_eq_top_of_irreducible_monoid (S := L '' Set.range α) ⟨_, ⟨1, rfl⟩, LinearMap.ext fun v => by simp [hL]⟩ (by
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩ _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨_, ⟨k * g, rfl⟩, LinearMap.ext fun v => by simp [hL]⟩) fun W s => by
      have su : ∀ v : Fin (n + 1) → C, ∑ i, v i • l i ∈ S ∧ LinearMap.pi f (∑ i, v i • l i) = v := fun v => ⟨sum_mem fun i _ => smul_mem _ _ (l1 i), funext fun j => by simp [f1, one_apply]⟩
      have le : S' ≤ S ⊓ W.comap (LinearMap.pi f) := fun u m => ⟨h.2.2.1.le m, show _ ∈ W from (funext (f0 u m) : LinearMap.pi f u = 0) ▸ W.zero_mem⟩
      refine le.eq_or_lt.imp (fun o => eq_bot_iff.2 fun v m => (su v).2.symm.trans (funext (f0 _ (o.ge ⟨(su v).1, show _ ∈ W by rwa [(su v).2]⟩)))) fun o => eq_top_iff.2 fun v _ => ?_
      have := (h.2.2.2 (S ⊓ W.comap (LinearMap.pi f)) (fun g c m => ⟨h.2.1 g c m.1, show _ ∈ W from (funext (f3 c m.1 g) : LinearMap.pi f (P g c) = LinearMap.pi f c ᵥ* α g) ▸ hL _ _ ▸ s _ ⟨_, ⟨g, rfl⟩, rfl⟩ _ m.2⟩) o inf_le_left).ge (su v).1
      exact (su v).2 ▸ this.2
  rwa [← LinearEquiv.coe_coe, span_image, Submodule.map_eq_top_iff] at this
end ProPGrothendieck.VirtuallySolubleAction
