import Gln.GaussianModel.Cohomology.GenericBundles.CokernelPresentation
import Gln.GaussianModel.Cohomology.GenericBundles.HeartRanksSieve

noncomputable section

namespace GaussianCohomology.Angles

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes FormsAsCovers.Hall.Angles.Free Formula Preadditive

theorem exists_system {A ι κ : Type} [Ring A] [Fintype ι] [Fintype κ] {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {X P Q Y : D} (α : Operates A X) (v : X ⟶ Q) {m : P ⟶ Q} {q : Q ⟶ Y} (t : IsTri m q)
    (a : ι → (P ⟶ X)) (b : ι → (X ⟶ P)) (c : κ → (Q ⟶ X)) (d : κ → (X ⟶ Q)) (ab : ∑ i, a i ≫ b i = 𝟙 _) (cd : ∑ k, c k ≫ d k = 𝟙 _)
    (hv : ∀ k, ∃ w, α.act w = v ≫ c k) (hm : ∀ i k, ∃ w, α.act w = b i ≫ m ≫ c k) : ∃ s, Detects α s (v ≫ q) := by
  choose x hx using hv
  choose y hy using hm
  refine ⟨⟨fun i : Option ι => i.elim 1 0, .of fun i => i.elim x (-y)⟩, fun Z z => ⟨fun ⟨w, h, k⟩ => ?_, fun h => ?_⟩⟩
  · obtain rfl : w none = z := by simpa using k
    have e (k) : (w none ≫ v) ≫ c k = ((∑ i, w (some i) ≫ b i) ≫ m) ≫ c k := by simpa [hx, hy, sum_comp, add_neg_eq_zero] using h k
    replace e := Finset.sum_congr (s₁ := .univ) rfl fun k _ => e k =≫ d k
    simp only [Category.assoc _ (c _), ← comp_sum, cd, Category.comp_id] at e
    simp [reassoc_of% e, t.zero]
  · obtain ⟨w, e⟩ := t.lift (z ≫ v) (by simpa)
    refine ⟨(·.elim z (w ≫ a ·)), fun k => ?_, by simp⟩
    simpa [hx, hy, sum_comp, comp_sum, add_neg_eq_zero, reassoc_of% e] using w ≫= ab.symm =≫ (m ≫ c k)

variable {V G : Type} [Fintype V] [DecidableEq V] [AddCommGroup G] [DecidableEq G] [PartialOrder G] [IsOrderedAddMonoid G] {ω : V → G} [GradedRing (Deg ω)]
  [Height ω] {A : Type} [Fintype A] [DecidableEq A] {deg : A → G} {r : ℕ} {𝔸 : Axes (Deg ω) r} [Cells 𝔸] {R : Type} [Ring R] [Norm R] [Neumann R]

theorem scalar_surjective (f : unit R ⟶ unit R) : ∃ c, scalar c = f :=
  ⟨f.hom.hom (1 : R), ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext_ring (one_smul R _)))⟩

theorem exists_formula [LocallyFiniteOrder G] {a a' : A} (l : ∀ b, deg a ≤ deg b) (h : -deg a = -deg a' + 𝔸.h) {Y} (u : (frame deg 𝔸 R).G.obj (unit R) ⟶ Y) :
    ∃ (t : _) (Y' : _) (u' : _ ⟶ Y'), Detects (frame deg 𝔸 R).words t u' ∧ ∀ F, IsGood (-deg a') F → ∀ {Z} (w : Z ⟶ _), F.r (w ≫ u') = F.r (w ≫ u) := by
  obtain ⟨_, -, rel⟩ := exists_relations (𝔸 := 𝔸) (R := R) l h
  obtain ⟨W, T, v, m, Y', p, e, space, -, sq, ex⟩ := rel _ Y u
  obtain ⟨C, q, t⟩ := IsTri.cone m
  obtain ⟨n, x, y, xy⟩ : ∃ (n : ℕ) (x : Fin n → (_ ⟶ (O 𝔸 R (-deg a)).obj (unit R))) (y : _ → _), ∑ i, x i ≫ y i = 𝟙 ((O 𝔸 R (-deg a)).obj W) := by
    obtain ⟨S, i, s, null⟩ := exists_hull W
    obtain ⟨n, x, y, xy⟩ := exists_basis s
    have := isIso_O 𝔸 (-deg a) null
    exact ⟨n, fun k => (O 𝔸 R _).map i ≫ (O 𝔸 R _).map (x k), fun k => (O 𝔸 R _).map (y k) ≫ inv ((O 𝔸 R _).map i), by
      simpa [sum_comp, comp_sum] using (O 𝔸 R (-deg a)).map i ≫= (O 𝔸 R _).congr_map xy =≫ inv ((O 𝔸 R _).map i)⟩
  obtain ⟨_, c, d, cd⟩ := exists_basis space
  obtain ⟨s, k⟩ := exists_system (frame deg 𝔸 R).words ((frame deg 𝔸 R).G.map v) t (x · ≫ biproduct.ι (fun a => (O 𝔸 R (-deg a)).obj (unit R)) a) (biproduct.π _ a ≫ y ·)
    ((frame deg 𝔸 R).G.map <| c ·) ((frame deg 𝔸 R).G.map <| d ·) (by simpa using xy)
    ((fun Φ : Frame R _ _ => show ∑ k, Φ.G.map (c k) ≫ Φ.G.map (d k) = 𝟙 _ by simpa using Φ.G.congr_map cd) (frame deg 𝔸 R))
    (fun k => let ⟨z, e⟩ := scalar_surjective (v ≫ c k); ⟨.of (.inl z), (Operates.free_of ..).trans (((frame deg 𝔸 R).G.congr_map e).trans (Functor.map_comp ..))⟩)
    fun i k => by
      rw [Category.assoc]
      refine lowest_induction (P := fun f => ∃ w, (frame deg 𝔸 R).words.act w = f) ⟨inferInstance, inferInstance⟩ l ?_ (fun v o => ?_) _
      · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, map_add ..⟩
      · obtain ⟨z, rfl⟩ := scalar_surjective v
        exact ⟨.of (.inl z) * .of (.inr o), by rw [Operates.mul, Frame.words, Operates.free_of, Operates.free_of]; rfl⟩
  refine ⟨s, _, _, k, fun F g Z w => ?_⟩
  rw [← F.comp_inj (w ≫ u) (ex F g).2, Category.assoc, ← sq, ← Category.assoc, ← Category.assoc]
  exact add_left_cancel (((F.isExact t).desc _).symm.trans ((ex F g).1.desc _))

end GaussianCohomology.Angles
