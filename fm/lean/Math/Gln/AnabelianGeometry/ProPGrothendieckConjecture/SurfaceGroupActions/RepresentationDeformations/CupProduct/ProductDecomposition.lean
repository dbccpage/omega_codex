import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CupProduct.StableLevelsDefs

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.B

section
variable {Q A : Type} [Group Q] [AddCommGroup A]

theorem iteratedDifference_sub₅ (l : List Q) (g h : Q → A) : IteratedDifference₂ l (g - h) = IteratedDifference₂ l g - IteratedDifference₂ l h := by
  induction l with
  | nil => rfl
  | cons x l ih => funext y; simp only [IteratedDifference₂, ih, Pi.sub_apply]; abel

theorem iteratedDifference_add₄ (l : List Q) (g h : Q → A) : IteratedDifference₂ l (g + h) = IteratedDifference₂ l g + IteratedDifference₂ l h := by
  induction l with
  | nil => rfl
  | cons x l ih => funext y; simp only [IteratedDifference₂, ih, Pi.add_apply]; abel

theorem iteratedDifference_zero₅ (l : List Q) : IteratedDifference₂ l (0 : Q → A) = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => funext y; simp only [IteratedDifference₂, ih, Pi.zero_apply, sub_self]

theorem iteratedDifference_smul₂ {R : Type} [Monoid R] [DistribMulAction R A] (l : List Q) (r : R) (g : Q → A) :
    IteratedDifference₂ l (r • g) = r • IteratedDifference₂ l g := by
  induction l with
  | nil => rfl
  | cons x l ih => funext y; simp only [IteratedDifference₂, ih, Pi.smul_apply, smul_sub]

theorem dl_append (l m : List Q) (h : Q → A) : IteratedDifference₂ (l ++ m) h = IteratedDifference₂ l (IteratedDifference₂ m h) := by
  induction l with
  | nil => rfl
  | cons x l ih => funext y; simp only [List.cons_append, IteratedDifference₂, ih]

theorem iteratedDifference_mul_right₃ (l : List Q) (x : Q) (g : Q → A) :
    IteratedDifference₂ l (fun y => g (y * x)) = fun y => IteratedDifference₂ l g (y * x) := by
  induction l with
  | nil => rfl
  | cons a l ih => funext y; simp only [IteratedDifference₂, ih, mul_assoc]

theorem iteratedDifference_mul_left₂ (l : List Q) (q : Q) (g : Q → A) :
    IteratedDifference₂ l (fun y => g (q * y)) = fun y => IteratedDifference₂ (l.map fun x => q * x * q⁻¹) g (q * y) := by
  induction l with
  | nil => rfl
  | cons a l ih => funext y; simp only [IteratedDifference₂, List.map_cons, ih, mul_assoc, inv_mul_cancel_left]

theorem iteratedDifference_comp_inv_eq_zero (N : Subgroup Q) (hN : N.Normal) (l : List Q) : ∀ g : Q → A, (∀ x ∈ l, x ∈ N) →
    (∀ m : List Q, m.length = l.length → (∀ x ∈ m, x ∈ N) → IteratedDifference₂ m g = 0) →
      IteratedDifference₂ l (fun y => g y⁻¹) = 0 := by
  induction l using List.reverseRecOn with
  | nil =>
    intro g _ h
    have h0 : g = 0 := h [] rfl (by simp)
    subst h0
    rfl
  | append_singleton l x ih =>
    intro g hl h
    have hx : x ∈ N := hl x (by simp)
    rw [dl_append]
    have e : IteratedDifference₂ [x] (fun y => g y⁻¹) = fun y => (fun z => g (z * x⁻¹) - g z) y⁻¹ := by
      funext y
      simp only [IteratedDifference₂, mul_inv_rev]
    rw [e]
    refine ih (fun z => g (z * x⁻¹) - g z) (fun z hz => hl z (List.mem_append_left _ hz))
      fun m hm hmN => ?_
    rw [show (fun z => g (z * x⁻¹) - g z) = (fun z => g (z * x⁻¹)) - g from rfl, iteratedDifference_sub₅, iteratedDifference_mul_right₃]
    funext z
    have hk : ∀ n ∈ N, ∀ z, IteratedDifference₂ m g (n * z) = IteratedDifference₂ m g z := fun n hn z => by
      have := congrFun (h (n :: m) (by simp [hm]) (List.forall_mem_cons.2 ⟨hn, hmN⟩)) z
      simp only [IteratedDifference₂, Pi.zero_apply] at this
      exact sub_eq_zero.mp this
    have := hk (z * x⁻¹ * z⁻¹) (hN.conj_mem _ (N.inv_mem hx) z) z
    rw [inv_mul_cancel_right] at this
    simp only [Pi.sub_apply, Pi.zero_apply, this, sub_self]
end

def actionStableCore {p : ℕ} [Fact p.Prime] (X : Fr p) (O : Subgroup X.Q) : Subgroup X.Q :=
  ⨅ e : X.E, O.comap (X.κ e).toMonoidHom

theorem mem_actionStableCore_iff {p : ℕ} [Fact p.Prime] {X : Fr p} {O : Subgroup X.Q} {q : X.Q} :
    q ∈ actionStableCore X O ↔ ∀ e, X.κ e q ∈ O := by
  simp [actionStableCore]

section
variable {p : ℕ} [Fact p.Prime] {X : Fr p}

theorem polynomialOnSubgroup_add {N : Subgroup X.Q} {c : ℕ} {g h : X.F} (hg : IsKilledByAugmentationPower N c g) (hh : IsKilledByAugmentationPower N c h) :
    IsKilledByAugmentationPower N c (g + h) :=
  ⟨hg.1.add hh.1, fun l hl hm => by rw [iteratedDifference_add₄, hg.2 l hl hm, hh.2 l hl hm, add_zero]⟩

theorem polynomialOnSubgroup_smul {N : Subgroup X.Q} {c : ℕ} (r : ℚ_[p]) {g : X.F} (hg : IsKilledByAugmentationPower N c g) :
    IsKilledByAugmentationPower N c (r • g) :=
  ⟨hg.1.const_smul r, fun l hl hm => by rw [iteratedDifference_smul₂, hg.2 l hl hm, smul_zero]⟩

theorem polynomialOnSubgroup_sum {N : Subgroup X.Q} {c : ℕ} {ι : Type} (s : Finset ι) (g : ι → X.F)
    (h : ∀ i ∈ s, IsKilledByAugmentationPower N c (g i)) : IsKilledByAugmentationPower N c (∑ i ∈ s, g i) :=
  Finset.sum_induction g (IsKilledByAugmentationPower N c) (fun _ _ => polynomialOnSubgroup_add) ⟨continuous_zero, fun l _ _ => iteratedDifference_zero₅ l⟩ h
end

theorem dc : LogarithmConvergenceBounds → StableLevelsAndProductFunctions := by
  intro hAN p _ X O hO
  have hmem : ∀ q, q ∈ actionStableCore X O ↔ ∀ e, X.κ e q ∈ O := fun q => mem_actionStableCore_iff
  have hN : (actionStableCore X O).Normal := ⟨fun n hn y => (hmem _).2 fun e => by
    have h1 : X.κ (X.j y) n = y * n * y⁻¹ := by rw [(X.inn 1 y).2.1, MulAut.conj_apply]
    have := (hmem n).1 hn (e * X.j y)
    rwa [map_mul, MulAut.mul_apply, h1] at this⟩
  have hst : ∀ e, ∀ q ∈ actionStableCore X O, X.κ e q ∈ actionStableCore X O := fun e q hq => (hmem _).2 fun e' => by
    have := (hmem q).1 hq (e' * e)
    rwa [map_mul, MulAut.mul_apply] at this
  have hP : ∀ e ∈ (Set.univ : Set X.E), ∀ᶠ z : X.Q × X.E in nhds ((1 : X.Q), e),
      X.κ z.2 z.1 ∈ (O : Set X.Q) :=
    fun e _ => ((X.con.2.2.comp continuous_swap).continuousAt (x := ((1 : X.Q), e))).eventually_mem
      (hO.mem_nhds (by simp))
  have hev := isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun q e => X.κ e q ∈ (O : Set X.Q)) hP
  have hNo : IsOpen (actionStableCore X O : Set X.Q) :=
    Subgroup.isOpen_of_mem_nhds _ (g := 1)
      (Filter.mem_of_superset hev fun q hq => (hmem q).2 fun e => hq e (Set.mem_univ e))
  refine ⟨actionStableCore X O, fun q hq => ?_, hNo, hN, hst, fun h => ?_, fun c f hf => ?_⟩
  · have := (hmem q).1 hq 1
    rwa [map_one, MulAut.one_apply] at this
  · subst h
    exact eq_top_iff.2 fun q _ => (hmem q).2 fun e => Subgroup.mem_top _
  have hl : ∀ q, IsKilledByAugmentationPower (actionStableCore X O) c fun y => f (q * y) := fun q =>
    ⟨hf.1.comp (continuous_const.mul continuous_id), fun l hl hm => by
      have h0 : IteratedDifference₂ (l.map fun x => q * x * q⁻¹) f = 0 :=
        hf.2 _ (by rw [List.length_map, hl]) fun z hz => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
          exact hN.conj_mem x (hm x hx) q
      rw [iteratedDifference_mul_left₂, h0]
      rfl⟩
  have hr : ∀ q, IsKilledByAugmentationPower (actionStableCore X O) c fun y => f (y * q) := fun q =>
    ⟨hf.1.comp (continuous_id.mul continuous_const), fun l hl hm => by
      rw [iteratedDifference_mul_right₃, hf.2 l hl hm]
      rfl⟩
  have hi : IsKilledByAugmentationPower (actionStableCore X O) c fun y => f y⁻¹ :=
    ⟨hf.1.comp continuous_inv, fun l hl hm => iteratedDifference_comp_inv_eq_zero _ hN l f hm fun m hm' hmN => hf.2 m (hm'.trans hl) hmN⟩
  obtain ⟨d, ρ, φ, _, hli, hsp, hcb⟩ := ((hAN p X).2 (actionStableCore X O) c hNo).2.2
  have hspan : Submodule.span ℚ_[p] (Set.range fun x : X.Q => fun i => φ i x) = ⊤ := by
    by_contra hne
    obtain ⟨F, hF0, hFle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    apply hF0
    have hsum : ∑ i, (F fun j => if i = j then (1 : ℚ_[p]) else 0) • φ i = 0 := by
      funext x
      have hx : F (fun i => φ i x) = 0 := LinearMap.mem_ker.1 (hFle (Submodule.subset_span ⟨x, rfl⟩))
      rw [LinearMap.pi_apply_eq_sum_univ] at hx
      simp only [smul_eq_mul] at hx
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans hx
    have hz := Fintype.linearIndependent_iff.1 hli _ hsum
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.pi_apply_eq_sum_univ, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun i _ => by
      simp only [show (F fun j => if i = j then (1 : ℚ_[p]) else 0) = 0 from hz i, smul_zero]
  have ha : ∀ k : Fin d, ∃ a : X.Q →₀ ℚ_[p], ∀ i,
      (a.sum fun x r => r * φ i x) = if i = k then 1 else 0 := by
    intro k
    have hk : (Pi.single k 1 : Fin d → ℚ_[p]) ∈
        Submodule.span ℚ_[p] (Set.range fun x : X.Q => fun i => φ i x) := by
      rw [hspan]; exact Submodule.mem_top
    obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hk
    refine ⟨a, fun i => ?_⟩
    have := congrFun ha i
    simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at this
    simpa only [Finsupp.sum] using this
  choose a ha using ha
  refine ⟨fun q => ⟨hl q, hr q⟩, hi, d, fun k => cb φ (Pi.single k 1),
    fun k => (a k).sum fun x r => r • fun y => f (x * y), fun k => ⟨hcb hst _, ?_⟩, fun x y => ?_⟩
  · simp only [Finsupp.sum]
    exact polynomialOnSubgroup_sum _ _ fun x _ => polynomialOnSubgroup_smul _ (hl x)
  · obtain ⟨w, hw⟩ := hsp _ (hr y)
    have hw' : ∀ x, f (x * y) = ∑ i, φ i x • w i := fun x => congrFun hw x
    have hv : ∀ k, ((a k).sum fun x r => r • fun y => f (x * y)) y = w k := fun k => by
      simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, hw']
      calc _ = ∑ i, ((a k).sum fun x r => r * φ i x) • w i := by
            simp only [Finsupp.sum, Finset.smul_sum, smul_smul, Finset.sum_smul]
            exact Finset.sum_comm
        _ = w k := by
            simp only [ha, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [hv, cb]
    rw [hw' x]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.single_apply, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [smul_mul_assoc, one_mul]

end ProPGrothendieck.SurfaceGroupOuterActions.B
