import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.KTheory.Defs
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.HomologyTheories.Defs
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.CharacteristicClass.RealisationPoints
noncomputable section
namespace ArtinAllFields.ComplexKTheory.Bary
open CategoryTheory Simplicial ArtinAllFields.Tr RealisationPoints Topology

variable {Γ G : Type} [Group Γ] [Group G] {m n : ℕ}

def homogeneousSimplex (γ : Fin (n + 1) → Γ) : (B Γ) _⦋n⦌ := SingleObj.differenceFunctor γ

def arrow (x : (B Γ) _⦋n⦌) {i j : Fin (n + 1)} (h : i ≤ j) : Γ :=
  CategoryTheory.Functor.map (C := Fin (n + 1)) (D := SingleObj Γ) x (homOfLE h)

theorem arrow_smp_eq_mul_inv (γ : Fin (n + 1) → Γ) {i j} (h : i ≤ j) : arrow (homogeneousSimplex γ) h = γ j * (γ i)⁻¹ := rfl

theorem arrow_ext {x y : (B Γ) _⦋n⦌} (H : ∀ i j (h : i ≤ j), arrow x h = arrow y h) : x = y :=
  Functor.hext (C := Fin (n + 1)) (D := SingleObj Γ) (fun _ => rfl) fun i j f => heq_of_eq (H i j f.le)

def edge (x : (B Γ) _⦋n⦌) (i : Fin (n + 1)) : Γ := arrow x (Fin.zero_le i)

theorem edge_res (f : Fin (m + 1) →o Fin (n + 1)) (x : (B Γ) _⦋n⦌) (i) : edge (res f x) i * edge x (f 0) = edge x (f i) :=
  (CategoryTheory.Functor.map_comp (C := Fin (n + 1)) (D := SingleObj Γ) x (homOfLE (Fin.zero_le (f 0)))
    (homOfLE (f.2 (Fin.zero_le i)))).symm

theorem edge_map (s : G →* Γ) (x : (B G) _⦋n⦌) (i) : edge ((ClassifyingSpaceMap s).app _ x) i = s (edge x i) := rfl

section
variable {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]

theorem exists_bary (γ : ι → Γ) : ∃ g : C(stdSimplex ℝ ι, SSet.toTop.obj (B Γ)),
    ∀ n (e : Fin (n + 1) →o ι) s, g (stdSimplex.map e s) = pt (homogeneousSimplex (γ ∘ e)) s := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨.const _ (pt (n := 0) (homogeneousSimplex 1) (stdSimplex.vertex 0)), fun n e => h.elim (e 0)⟩
  obtain ⟨N, hN⟩ := Nat.exists_eq_add_one_of_ne_zero (Fintype.card_ne_zero (α := ι))
  have o := Fintype.orderIsoFinOfCardEq ι hN
  obtain ⟨δ, rfl⟩ : ∃ δ, δ ∘ o.symm = γ := ⟨γ ∘ o, by ext; simp⟩
  refine ⟨⟨_, (continuous_pt (homogeneousSimplex δ)).comp (stdSimplex.continuous_map o.symm)⟩, fun n e s => ?_⟩
  rw [ContinuousMap.coe_mk, Function.comp_apply, stdSimplex.map_comp_apply]
  exact (pt_res ⟨_, o.symm.monotone.comp e.2⟩ _ _).symm

def bary (γ : ι → Γ) : C(stdSimplex ℝ ι, SSet.toTop.obj (B Γ)) := (exists_bary γ).choose

theorem bary_eq (γ : ι → Γ) (e : Fin (n + 1) →o ι) (s) : bary γ (stdSimplex.map e s) = pt (homogeneousSimplex (γ ∘ e)) s :=
  (exists_bary γ).choose_spec ..

theorem bary_map (γ : κ → Γ) {f : ι → κ} (hf : Monotone f) (t) : bary γ (stdSimplex.map f t) = bary (γ ∘ f) t := by
  obtain ⟨n, e, s, -, -, rfl⟩ := exists_interior t
  rw [stdSimplex.map_comp_apply, bary_eq _ e]
  exact bary_eq γ ⟨_, hf.comp e.2⟩ s

theorem bary_congr {γ δ : ι → Γ} {t : stdSimplex ℝ ι} (c : Γ) (h : ∀ i, t i ≠ 0 → γ i * c = δ i) : bary γ t = bary δ t := by
  obtain ⟨n, e, s, -, hs, rfl⟩ := exists_interior t
  have := fun i => h (e i) ((RealisationPoints.map_ne_zero _ _ _).2 ⟨i, rfl, (hs i).ne'⟩)
  rw [bary_eq, bary_eq]
  exact congrArg (pt · s) (arrow_ext fun i j _ => by simp [arrow_smp_eq_mul_inv, ← this, mul_assoc])

theorem map_bary (s : G →* Γ) (γ : ι → G) (t) : SSet.toTop.map (ClassifyingSpaceMap s) (bary γ t) = bary (s ∘ γ) t := by
  obtain ⟨n, e, r, -, -, rfl⟩ := exists_interior t
  rw [bary_eq, bary_eq, map_pt]
  exact congrArg (pt · r) (arrow_ext fun i j _ => map_mul_inv s (γ (e j)) (γ (e i)))

theorem continuous_bary {Y : Type} [TopologicalSpace Y] {t : Y → stdSimplex ℝ ι} (ht : Continuous t) (γ : Y → ι → Γ)
    (h : ∀ y, ∀ᶠ w in 𝓝 y, ∃ c, ∀ i, t w i ≠ 0 → γ y i * c = γ w i) : Continuous fun y => bary (γ y) (t y) :=
  continuous_iff_continuousAt.2 fun y => ((bary (γ y)).2.comp ht).continuousAt.congr ((h y).mono fun _ ⟨c, hc⟩ => bary_congr c hc)

end

variable {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y'] (c : Cocycle Γ Y)

scoped instance order : LinearOrder c.ι := LinearOrder.lift' _ (Fintype.equivFin c.ι).injective

def weight : C(Y, stdSimplex ℝ c.ι) :=
  ⟨fun y => ⟨fun i => c.φ i y ^ 2, fun _ => sq_nonneg _, c.sum_sq y⟩, Continuous.subtype_mk (by fun_prop) _⟩

theorem weight_ne {y i} (h : weight c y i ≠ 0) : c.φ i y ≠ 0 := (pow_ne_zero_iff two_ne_zero).1 h

theorem exists_base (y : Y) : ∃ i, c.φ i y ≠ 0 :=
  let ⟨i, _, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((c.sum_sq y).trans_ne one_ne_zero); ⟨i, weight_ne c h⟩

def base (y : Y) : c.ι := (exists_base c y).choose

theorem base_ne (y : Y) : c.φ (base c y) y ≠ 0 := (exists_base c y).choose_spec

theorem base_near (y : Y) : ∀ᶠ w in 𝓝 y, c.φ (base c y) w ≠ 0 := (c.φ _).2.continuousAt.eventually_ne (base_ne c y)

def classifyingMap : C(Y, SSet.toTop.obj (B Γ)) :=
  ⟨_, continuous_bary (weight c).continuous (fun y i => c.z i (base c y)) fun y => (base_near c y).mono fun w hw =>
    ⟨_, fun i hi => c.mul w i _ _ (weight_ne c hi) hw (base_ne c w)⟩⟩

theorem classifyingSpaceMap_comp_cmap (s : Γ →* G) : (SSet.toTop.map (ClassifyingSpaceMap s)).hom.comp (classifyingMap c) = classifyingMap (c.map s) :=
  ContinuousMap.ext fun y => map_bary s _ (weight c y)

theorem cmap_homotopic_comp_of_isPull {f : C(Y', Y)} {c' : Cocycle Γ Y'} (h : c'.IsPull f c) : (classifyingMap c').Homotopic ((classifyingMap c).comp f) := by
  obtain ⟨b, hb⟩ := h
  let l (y : Y') := stdSimplex.map (toLex ∘ Sum.inl : _ → c'.ι ⊕ₗ c.ι) (weight c' y)
  let r (y : Y') := stdSimplex.map (toLex ∘ Sum.inr : _ → c'.ι ⊕ₗ c.ι) (weight c (f y))
  have hl : Continuous l := (stdSimplex.continuous_map _).comp (weight c').2
  have hr : Continuous r := (stdSimplex.continuous_map _).comp ((weight c).comp f).2
  let t (q : unitInterval × Y') : stdSimplex ℝ (c'.ι ⊕ₗ c.ι) := ⟨(1 - q.1.1) • (l q.2).1 + q.1.1 • (r q.2).1,
    convex_stdSimplex _ _ (l q.2).2 (r q.2).2 (sub_nonneg.2 q.1.2.2) q.1.2.1 (sub_add_cancel ..)⟩
  have ht : Continuous t := Continuous.subtype_mk (by clear_value t l r; fun_prop) _
  let γ (y : Y') (i : c'.ι ⊕ₗ c.ι) : Γ := Sum.elim b c.z (ofLex i) (base c (f y))
  refine ⟨⟨⟨_, continuous_bary ht (fun q => γ q.2) fun q => ?_⟩, fun y => ?_, fun y => ?_⟩⟩
  · filter_upwards [((f.continuous.comp continuous_snd).tendsto q).eventually (base_near c (f q.2))] with w hw
    refine ⟨c.z (base c (f q.2)) (base c (f w.2)), fun i hi => ?_⟩
    have : l w.2 i ≠ 0 ∨ r w.2 i ≠ 0 := by
      by_contra! h
      exact hi (show (1 - w.1.1) * l w.2 i + w.1.1 * r w.2 i = 0 by rw [h.1, h.2]; ring)
    rcases this with h | h <;> obtain ⟨j, rfl, hj⟩ := (RealisationPoints.map_ne_zero _ _ _).1 h <;> replace hj := weight_ne _ hj
    · have := hb w.2 j j _ _ hj hj hw (base_ne c _)
      rw [mul_eq_left.1 (c'.mul _ j j j hj hj hj), one_mul] at this
      exact this.symm
    · exact c.mul _ j _ _ hj hw (base_ne c _)
  · have : t (0, y) = l y := Subtype.ext (by simp [t])
    refine (congrArg (bary (γ y)) this).trans ((bary_map _ Sum.Lex.inl_mono _).trans
      (bary_congr (b (base c' y) (base c (f y))) fun i hi => ?_).symm)
    have h := base_ne c (f y)
    have := hb y i _ _ _ (weight_ne _ hi) (base_ne c' y) h h
    rwa [mul_eq_left.1 (c.mul _ _ _ _ h h h), mul_one] at this
  · have : t (1, y) = r y := Subtype.ext (by simp [t])
    exact (congrArg (bary (γ y)) this).trans (bary_map _ Sum.Lex.inr_mono _)

end ArtinAllFields.ComplexKTheory.Bary
