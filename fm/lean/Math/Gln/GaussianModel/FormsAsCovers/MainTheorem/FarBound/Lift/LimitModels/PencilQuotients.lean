import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.LimitModels.RelatedTypes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.RelatedLifts

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Far.Lift.Worlds
open CategoryTheory Limits RamanujanBound FormsAsCovers.Language GenericFibreTheory.Rational
open Hall (act act_comp)

section
variable {C : Type*} [Category C] [Abelian C] [SemiLength C] {U X X' Y Y' P P' Q Q' : C} {p : U ⟶ X} {p' : U ⟶ X'} {γ x : ℝ}

theorem keeps_iff {e e'} : Keeps p p' (𝟙 X) e (𝟙 X') e' γ ↔ imageInvarianceDefectLeak p p' e e' ≤ γ := by
  refine ⟨fun ⟨_, k, l, _, _, a, b, c, d, _⟩ => ?_, fun _ => let ⟨W, k, l, a, b, _⟩ := exists_keep p p' e e'; ⟨W, k, l, k ≫ p, k ≫ p', by simp [a, b]; linarith⟩⟩
  exact (imageInvarianceDefectLeak_le k l (by simp [reassoc_of% a, b]) (by simp [reassoc_of% c, d])).trans (by linarith)

theorem keeps_push {a b : P ⟶ X} {a' b' : P' ⟶ X'} {φ : X ⟶ Y} {φ' : X' ⟶ Y'} {e e'} (u : a ≫ φ ≫ e = b ≫ φ) (u' : a' ≫ φ' ≫ e' = b' ≫ φ') :
    Keeps p p' a b a' b' γ → imageInvarianceDefectLeak (p ≫ φ) (p' ≫ φ') e e' ≤ γ := fun ⟨W, k, l, w, w', i, j, i', j', big⟩ =>
  keeps_iff.1 ⟨W, k, l, w ≫ a ≫ φ, w' ≫ a' ≫ φ', by simpa [reassoc_of% i, reassoc_of% j, reassoc_of% i', reassoc_of% j', u, u']⟩

theorem keeps_pull (φ : Y ⟶ X) (ψ : Q ⟶ P) {a b : P ⟶ X} {a' b' : P' ⟶ X'} {c d} (u : c ≫ φ = ψ ≫ a) (v : d ≫ φ = ψ ≫ b) (le : γ + isoError φ + isoError ψ ≤ x) :
    Keeps p p' a b a' b' γ → Keeps (pullback.fst p φ ≫ p') (pullback.snd p φ) a' b' c d x := by
  rintro ⟨W, k, l, w, w', i, j, i', j', big⟩
  let m := pullback.lift (f := p) (g := φ) (pullback.fst w ψ ≫ k) (pullback.snd w ψ ≫ c) (by simp [i, u, pullback.condition_assoc])
  refine ⟨_, m, pullback.lift (pullback.fst w ψ ≫ l) (pullback.snd w ψ ≫ d) (by simp [j, v, pullback.condition_assoc]), pullback.fst w ψ ≫ w', pullback.snd w ψ,
    by simp [m, i'], by simp [j'], by simp [m], by simp, ?_⟩
  have e := rank_comp_le_left m (pullback.fst p φ)
  have y := isoError_pullback (.of_hasPullback w ψ)
  rw [pullback.lift_fst] at e; rw [isoError_eq] at y
  linarith [rank_sylvester (pullback.fst w ψ) k, rank_le_src (pullback.fst w ψ), le_of_abs_le (abs_len_sub_le (pullback.fst p φ)), isoError_pullback (.of_hasPullback p φ)]

theorem exists_pulled (φ : Y ⟶ X) (φ' : Y' ⟶ X') (h₁ : isoError p ≤ γ) (h₂ : isoError p' ≤ γ) (h₃ : isoError φ ≤ γ) (h₄ : isoError φ' ≤ γ) :
    ∃ (W : C) (q : W ⟶ Y) (q' : W ⟶ Y'), isoError q ≤ 7 * γ ∧ isoError q' ≤ 7 * γ ∧ ∀ {P P' e e'} {a b : P ⟶ Y} {a' b' : P' ⟶ Y'}, a ≫ φ ≫ e = b ≫ φ →
      a' ≫ φ' ≫ e' = b' ≫ φ' → isoError a ≤ γ → isoError a' ≤ γ → imageInvarianceDefectLeak p p' e e' ≤ γ → Keeps q q' a b a' b' (7 * γ) := by
  let k := pullback.fst p φ ≫ p'
  have := isoError_nonneg p
  refine ⟨_, pullback.fst k φ' ≫ pullback.snd p φ, pullback.snd k φ', ?_, ?_, fun {_ _ _ _ a _ a' _} u u' _ _ l =>
    keeps_pull φ' (a' ≫ φ') (γ := 4 * γ) (by simp) (by simp [u']) (by linarith [isoError_comp_le a' φ'])
      (keeps_pull φ (a ≫ φ) (by simp) (by simp [u]) (by linarith [isoError_comp_le a φ]) (keeps_iff.2 l))⟩
  · grw [isoError_comp_le, isoError_pullback (.of_hasPullback k φ'), isoError_pullback (IsPullback.of_hasPullback p φ).flip]; linarith
  · grw [isoError_pullback (IsPullback.of_hasPullback k φ').flip, isoError_comp_le, isoError_pullback (.of_hasPullback p φ)]; linarith

theorem isoError_f {A : Type} {X Y : Ops A C} (f : X ⟶ Y) : isoError f.f = isoError f := by simp only [isoError_eq, Ops.len_eq, Ops.rank_eq]

end

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  [NeZero r] {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {A : Rich 𝔸} {D : Support A} {β : Bridge A} {F : 𝔸.Mod R} {t T : 𝔸.Mod R → ℝ}
  {w e γ : ℝ} {X X' Y Y' Z : Ops (Sym A) (Spaces R)}

def nearOf (n : D.Near Y.e F e) (φ : X ⟶ Y) (l : e + isoError φ ≤ γ) : D.Near X.e F γ :=
  have l := isoError_eq φ.f ▸ isoError_f φ ▸ l
  have _ := rank_le_src φ.f; have _ := rank_le_tgt φ.f
  have onto {W} {f : Y.obj ⟶ W} (k : len (cokernel f) ≤ e) : len (cokernel (φ.f ≫ f)) ≤ γ := by rw [len_cokernel] at k ⊢; linarith [rank_sylvester φ.f f]
  ⟨φ.f ≫ n.fst, φ.f ≫ n.snd, n.has, fun k m => by linarith [n.reg k m], by rw [φ.comm_assoc, n.row], by simp [φ.comm_assoc, n.sec],
    fun f m => by simp only [Category.assoc, φ.comm_assoc, n.frac f m], n.onto.imp onto onto,
    by linarith [φ.comm .row ▸ rank_sylvester (X.e .row) φ.f, rank_comp_le_right φ.f (Y.e .row), n.inj, rank_sylvester φ.f n.snd]⟩

theorem length_le_of_epi (h : D.IsTest t) (n : D.Near Z.e F e) (q : Z ⟶ Y) [Epi q] (φ : X ⟶ Y) : D.length t X ≤ D.length t Y + huge r * (2 * e + isoError φ) := by
  let f := pullback.lift (f := q) (g := φ) (kernel.ι q) 0 (by simp)
  have a := h.isSylvester.comp f (pullback.fst q φ)
  rw [pullback.lift_fst, h.isSylvester.coker (shortExact_kernel q).gIsCokernel] at a
  change _ ≤ _ + D.length t Y at a
  linarith [h.isSylvester.mono (cokernel.desc f (pullback.snd q φ) (pullback.lift_snd ..)) inferInstance, neg_le_of_abs_le (n.abs_le h),
    le_of_abs_le ((nearOf n _ (add_le_add le_rfl (isoError_pullback (.of_hasPullback q φ)))).abs_le h)]

def wordPoly (i : B × List (Frac A)) : FreeRing (Sym A) := i.2.foldr (fun f e => e * .of (.frac f)) (.of (.sec i.1))

theorem act_wordPoly (i) : act (poly X.e) (wordPoly i) = wordOp X.e i := by
  obtain ⟨x, l⟩ := i
  induction l with
  | nil => exact poly_of ..
  | cons _ _ ih => exact (act_comp ..).symm.trans (congrArg₂ _ (poly_of ..) ih)

variable (β) in
def preservedPolynomials : Set (FreeRing (Sym A)) :=
  insert (.of .row) {y | ∃ (ι : Type) (_ : Fintype ι) (i : ι → Arrows β.charts), (∀ k, (i k).1.2.length ≤ β.length) ∧ ∑ k, wordPoly (i k).1 = y}

theorem passes {b b' : β.ApproximatingLocalClass T w} {δ} (test : β.far.IsTest T) (small : w ∈ Set.Icc 0 (huge r)⁻¹) (pos : 0 < γ) (x : b.Holds X.e γ) (x' : b'.Holds X'.e γ)
    (φ : X ⟶ Y) (φ' : X' ⟶ Y') (u : isoError φ ≤ γ) (u' : isoError φ' ≤ γ) (v : b.D.length b.t X ≤ b.D.length b.t Y + γ)
    (v' : b'.D.length b'.t X' ≤ b'.D.length b'.t Y' + γ) {𝓐} (sub : preservedPolynomials β ⊆ 𝓐) (le : δ ≤ γ) :
    Passes δ (10 * huge r * γ) 𝓐 (b.D.length b.t) (b'.D.length b'.t) Y Y' := by
  intro U p p' tie
  have more {b : β.ApproximatingLocalClass T w} {X : Ops (Sym A) (Spaces R)} : b.Holds X.e γ → b.Holds X.e (7 * γ) := fun ⟨F, ⟨n⟩, k, _⟩ =>
    ⟨F, ⟨nearOf n (𝟙 X) (by rw [isoError_of_isIso]; linarith)⟩, k, by linarith⟩
  obtain ⟨W, k, k', a, a', pull⟩ := exists_pulled φ.f φ'.f (tie.1.trans le) (tie.2.trans le) (isoError_f φ ▸ u) (isoError_f φ' ▸ u')
  have old (y) (m : y ∈ preservedPolynomials β) : imageInvarianceDefectLeak k k' (act (poly X.e) y) (act (poly X'.e) y) ≤ 7 * γ := keeps_iff.1 <|
    pull (by simp [poly_comm φ.comm]) (by simp [poly_comm φ'.comm]) ((isoError_of_isIso _).trans_le pos.le) ((isoError_of_isIso _).trans_le pos.le) ((tie.3 y (sub m)).trans le)
  obtain ⟨V, H, H', l, l', Z, q, q', c, c', keep⟩ := Bridge.exists_related_lifts test small (by positivity) (more x) (more x')
    ⟨a, a', by simpa using old _ (.inl rfl), @fun ι f i n => by simpa only [map_sum, act_wordPoly] using old (∑ k, wordPoly (i k).1) (.inr ⟨ι, f, i, n, rfl⟩)⟩
  have big : γ ≤ huge r * γ := le_mul_of_one_le_left pos.le (by linarith [le_huge (r := r) (n := 0)])
  have error {b : β.ApproximatingLocalClass T w} {H : _ ⥤ V.V} (l : Lifts H (b.D.length b.t)) {X Y} (φ : X ⟶ Y) (u : isoError φ ≤ γ) :
      isoError (H.map φ) ≤ b.D.length b.t X - b.D.length b.t Y + 2 * (huge r * γ) := by
    have := (b.test.length_le (cokernel φ)).trans (mul_le_mul_of_nonneg_left (le_of_add_le_of_nonneg_right u (len_nonneg _)) huge_pos.le)
    rw [isoError_eq, l.len, l.len, l.rank]; linarith
  refine ⟨V, H, H', l, l', Z, q ≫ H.map φ, q' ≫ H'.map φ', by grw [isoError_comp_le, error l φ u]; linarith, by grw [isoError_comp_le, error l' φ' u']; linarith, fun e e' h => ?_⟩
  obtain ⟨P, f, g, i⟩ : ∃ (P : _) (f g : P ⟶ X), IsPullback f g (φ ≫ e) φ := ⟨_, _, _, .of_hasPullback ..⟩
  obtain ⟨P', f', g', i'⟩ : ∃ (P : _) (f g : P ⟶ X'), IsPullback f g (φ' ≫ e') φ' := ⟨_, _, _, .of_hasPullback ..⟩
  have j := (isoError_f _).trans_le ((isoError_pullback i).trans u); have j' := (isoError_f _).trans_le ((isoError_pullback i').trans u')
  exact (keeps_push (by simpa using H.congr_map i.w) (by simpa using H'.congr_map i'.w)
    (keep f g f' g' (by linarith) (by linarith) (pull congr($(i.w).f) congr($(i'.w).f) j j' (h.trans le)))).trans (by linarith)

end FormsAsCovers.Summit.Far.Lift.Worlds
