import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.DoubleDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.AffineCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ShapiroIsomorphism
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.TateWeights

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Topology Matrix ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SeriesGrowthTranscendence
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open ProPGrothendieck.SurfaceGroupOuterActions.K (HasWeightsZeroOneAlong)
section
variable {p : ℕ} [Fact p.Prime] {D : Type} [Group D] [TopologicalSpace D] {ι ι' ι'' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype ι''] [DecidableEq ι'']
structure wdCo (O : Subgroup D) (x : ι → D) (n : D → ι → ℚ_[p]) : Prop where
  mem : ∀ i, x i ∈ O
  con : ContinuousOn n O
  add : ∀ a ∈ O, ∀ b ∈ O, n (a * b) = n a + n b
  one : ∀ i, n (x i) = Pi.single i 1
  gen : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → ∀ u ∈ O, l u = ∑ k, algebraMap ℚ_[p] ℂ_[p] (n u k) * l (x k)
theorem cocycle_one_iff_continuousOn_and_additive {O : Subgroup D} {l : D → ℂ_[p]} : NodalCurveWithGroup.IsCharacterCocyclePair O 1 l ↔ ContinuousOn l O ∧ ∀ a ∈ O, ∀ b ∈ O, l (a * b) = l a + l b := by
  have : ContinuousOn (1 : D → ℂ_[p]) O := continuousOn_const
  simp [NodalCurveWithGroup.IsCharacterCocyclePair, this]
omit [TopologicalSpace D] in
theorem additive_conj_eq₂ {A : Type} [AddCommGroup A] {O : Subgroup D} {l : D → A} (h : ∀ a ∈ O, ∀ b ∈ O, l (a * b) = l a + l b) {s u : D} (hs : s ∈ O) (hu : u ∈ O) :
    l (s * u * s⁻¹) = l u := by
  have := h _ (O.mul_mem (O.mul_mem hs hu) (O.inv_mem hs)) _ hs
  rw [inv_mul_cancel_right, h _ hs _ hu, add_comm] at this
  exact (add_right_cancel this).symm
def homOfRationalCoordinates (n : D → ι → ℚ_[p]) : (ι → ℂ_[p]) →ₗ[ℂ_[p]] (D → ℂ_[p]) where
  toFun w u := ∑ k, algebraMap ℚ_[p] ℂ_[p] (n u k) * w k
  map_add' a b := by funext u; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c a := by funext u; simp [Finset.mul_sum, mul_left_comm]
def wdM (x : ι' → D) (n : D → ι → ℚ_[p]) (α : D → D) : Matrix ι' ι ℚ_[p] := Matrix.of fun i => n (α (x i))
omit [Group D] [TopologicalSpace D] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] in
theorem mulVec_eq_homOfRationalCoordinates (x : ι' → D) (n : D → ι → ℚ_[p]) (α : D → D) (w : ι → ℂ_[p]) (i : ι') : (bc (wdM x n α) *ᵥ w) i = homOfRationalCoordinates n w (α (x i)) := rfl
omit [Group D] [TopologicalSpace D] [DecidableEq ι] in
theorem wd_sL (n : D → ι → ℚ_[p]) (σ : padicAbsGaloisGroup p) (w : ι → ℂ_[p]) (u : D) : homOfRationalCoordinates n (fun i => σ • w i) u = σ • homOfRationalCoordinates n w u := by
  have : ∀ a, galoisExtendCompletion σ (algebraMap ℚ_[p] ℂ_[p] a) = algebraMap ℚ_[p] ℂ_[p] a := padicAbsGalois_smul_algebraMap σ
  change ∑ k, _ * galoisExtendCompletion σ _ = galoisExtendCompletion σ (∑ k, _)
  simp only [map_sum, map_mul, this]
variable {O O' : Subgroup D} {x : ι → D} {n : D → ι → ℚ_[p]} {x' : ι' → D} {n' : D → ι' → ℚ_[p]}
theorem cocycle_homOfRationalCoordinates (h : wdCo O x n) (w : ι → ℂ_[p]) : NodalCurveWithGroup.IsCharacterCocyclePair O 1 (homOfRationalCoordinates n w) := by
  refine cocycle_one_iff_continuousOn_and_additive.2 ⟨continuousOn_finsetSum _ fun k _ => ?_, fun a ha b hb => ?_⟩
  · exact ((continuous_algebraMap _ _).comp_continuousOn ((continuous_apply k).comp_continuousOn h.con)).mul continuousOn_const
  · simp [homOfRationalCoordinates, h.add a ha b hb, add_mul, Finset.sum_add_distrib]
theorem homOfRationalCoordinates_apply_generator (h : wdCo O x n) (w : ι → ℂ_[p]) (i : ι) : homOfRationalCoordinates n w (x i) = w i := by
  simp [homOfRationalCoordinates, h.one, Pi.single_apply]
omit [Group D] [TopologicalSpace D] in
theorem homOfRationalCoordinates_single (n : D → ι → ℚ_[p]) (k : ι) (u : D) : homOfRationalCoordinates n (Pi.single k 1) u = algebraMap ℚ_[p] ℂ_[p] (n u k) := by
  simp [homOfRationalCoordinates, Pi.single_apply]
theorem cocycle_one_comp {l : D → ℂ_[p]} (h : NodalCurveWithGroup.IsCharacterCocyclePair O 1 l) (α : D →* D) (c : Continuous α) (m : ∀ u ∈ O', α u ∈ O) : NodalCurveWithGroup.IsCharacterCocyclePair O' 1 (l ∘ α) :=
  cocycle_one_iff_continuousOn_and_additive.2 ⟨(cocycle_one_iff_continuousOn_and_additive.1 h).1.comp c.continuousOn m, fun a ha b hb => by simpa using (cocycle_one_iff_continuousOn_and_additive.1 h).2 _ (m a ha) _ (m b hb)⟩
theorem wd_row (h : wdCo O x n) (h' : wdCo O' x' n') (α : D →* D) (c : Continuous α) (m : ∀ u ∈ O', α u ∈ O) {u : D} (hu : u ∈ O') :
    n (α u) = n' u ᵥ* wdM x' n α := by
  funext k
  apply (algebraMap ℚ_[p] ℂ_[p]).injective
  have := h'.gen _ (cocycle_one_comp (cocycle_homOfRationalCoordinates h (Pi.single k 1)) α c m) u hu
  simp only [Function.comp, homOfRationalCoordinates_single] at this
  simp [this, vecMul, dotProduct, wdM]
omit [Fintype ι''] [DecidableEq ι''] in
theorem wd_mul (h : wdCo O x n) (h' : wdCo O' x' n') (α : D →* D) (c : Continuous α) (m : ∀ u ∈ O', α u ∈ O) (y : ι'' → D) (β : D → D) (hb : ∀ i, β (y i) ∈ O') :
    wdM y n' β * wdM x' n α = wdM y n (α ∘ β) := by
  ext i k
  exact (congrFun (wd_row h h' α c m (hb i)) k).symm
theorem wd_id (h : wdCo O x n) {α : D → D} (e : ∀ i, n (α (x i)) = n (x i)) : wdM x n α = 1 := by
  ext i k
  simp [wdM, e, h.one, Pi.single_apply, one_apply, eq_comm]
end
theorem wd_co {p : ℕ} [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (O : Subgroup Y.Q) (o : IsOpen (O : Set Y.Q)) :
    ∃ (h : ℕ) (x : Ix h → Y.Q) (n : Y.Q → Ix h → ℚ_[p]), Y.IsSurfaceSystemOf O x ∧ wdCo O x n := by
  classical
  obtain ⟨h, x, hx⟩ := (systemsCocyclesSecondHomology_holds p Y O).1 o
  obtain ⟨-, a, b, c⟩ := (systemsCocyclesSecondHomology_holds p Y O).2 h x hx
  choose! n hn using c
  have ex : ∀ w, ∃ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l ∧ l ∘ x = w := fun w => by
    obtain ⟨ψ, l, z, e, e'⟩ := (a 1 0 (by simp) w).1 (by simp [sy])
    have := (b ψ l 1 0 z (cocycle_one_iff_continuousOn_and_additive.2 ⟨continuousOn_const, by simp⟩) e).1
    exact ⟨l, cocycle_one_iff_continuousOn_and_additive.2 ⟨z.2.1, fun u hu v hv => by simpa [this hu] using (z.2.2.2 u hu v hv).2⟩, e'⟩
  choose l hl el using fun k => ex (Pi.single k 1)
  have m : ∀ i, x i ∈ O := fun i => by obtain ⟨-, z, e, -⟩ := hx; exact e i ▸ (z i).2
  have e : ∀ k, ∀ u ∈ O, algebraMap ℚ_[p] ℂ_[p] (n u k) = l k u := fun k u hu => by
    have : ∀ i, l k (x i) = (Pi.single k 1 : Ix h → ℂ_[p]) i := congrFun (el k)
    rw [hn u hu _ (hl k)]
    simp only [this, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl
  refine ⟨h, x, fun u k => n u k, hx, m, continuousOn_pi.2 fun k => ?_, fun u hu v hv => funext fun k => ?_, fun i => funext fun k => ?_, fun l hl u hu => hn u hu l hl⟩
  · rw [(algebraMap_isometry ℚ_[p] ℂ_[p]).isEmbedding.isInducing.continuousOn_iff]
    exact (cocycle_one_iff_continuousOn_and_additive.1 (hl k)).1.congr (e k)
  · apply (algebraMap ℚ_[p] ℂ_[p]).injective
    rw [Pi.add_apply, map_add, e k _ hu, e k _ hv, e k _ (O.mul_mem hu hv), (cocycle_one_iff_continuousOn_and_additive.1 (hl k)).2 u hu v hv]
  · apply (algebraMap ℚ_[p] ℂ_[p]).injective
    rw [e k _ (m i)]
    refine (congrFun (el k) i).trans ?_
    by_cases q : i = k <;> simp [q, eq_comm]
theorem wd_open {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    (f : G →* H) (c : Continuous f) (o : IsOpen (f.range : Set H)) : IsOpenMap f := by
  have c' : Continuous f.rangeRestrict := c.subtype_mk _
  exact o.isOpenMap_subtype_val.comp (MonoidHom.isOpenQuotientMap_of_isQuotientMap (c'.isClosedMap.isQuotientMap c' f.rangeRestrict_surjective)).isOpenMap
theorem wd_orb {G E : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] (j : G →* E) (κ : E →* MulAut G)
    (c : Continuous j) (i : Function.Injective j) (h : ∀ e q, j (κ e q) = e * j q * e⁻¹) : Continuous fun z : E × G => κ z.1 z.2 := by
  rw [(c.isClosedEmbedding i).isInducing.continuous_iff]
  have : (j ∘ fun z : E × G => κ z.1 z.2) = fun z => z.1 * j z.2 * z.1⁻¹ := funext fun z => h _ _
  rw [this]
  fun_prop
theorem wd_ext {p : ℕ} [Fact p.Prime] {Q D : Type} [Group Q] [TopologicalSpace Q] [Group D] [TopologicalSpace D] (r : D →* Q) (c : Continuous r) (O : Subgroup Q) (ψ : O → ℂ_[p])
    (hc : Continuous ψ) (ha : ∀ u v, ψ (u * v) = ψ u + ψ v) : ∃ l, NodalCurveWithGroup.IsCharacterCocyclePair (O.comap r) 1 l ∧ ∀ u (v : O), r u = v → l u = ψ v := by
  classical
  refine ⟨fun u => if h : r u ∈ O then ψ ⟨r u, h⟩ else 0, cocycle_one_iff_continuousOn_and_additive.2 ⟨?_, fun a ha' b hb => ?_⟩, fun u v e => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : Continuous fun y : O.comap r => ψ ⟨r y, y.2⟩ := hc.comp ((c.comp continuous_subtype_val).subtype_mk _)
    refine this.congr fun y => ?_
    change _ = dite (r y ∈ O) _ _
    rw [dif_pos (show r y ∈ O from y.2)]
  · rw [dif_pos (show r a ∈ O from ha'), dif_pos (show r b ∈ O from hb), dif_pos (show r (a * b) ∈ O from Subgroup.mul_mem _ ha' hb), ← ha]
    congr 1
    exact Subtype.ext (map_mul r a b)
  · simp only [e, v.2, dif_pos]
def wdU {G R : Type} [Monoid G] [Ring R] (B : G → R) (h : ∀ a b, B (a * b) = B a * B b) : G →* R where
  toFun a := B a + (1 - B 1)
  map_one' := by simp
  map_mul' a b := by simp [mul_add, add_mul, mul_sub, sub_mul, ← h]
end ProPGrothendieck.MarkedSurfaceGroups
