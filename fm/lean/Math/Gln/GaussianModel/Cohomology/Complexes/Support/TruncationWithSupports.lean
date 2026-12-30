import Gln.GaussianModel.Cohomology.Complexes.Support.Nilpotence
import Gln.GaussianModel.Cohomology.Complexes.StandardConditions.Main

noncomputable section
namespace GaussianCohomology.Cut
open CategoryTheory Limits Function Filter Real RamanujanBound RamanujanBound.Variety Cx

section
variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {σ : Slicing D} {T : D ⥤ D} {θ : ℝ} {A B E : D}

theorem factor_lo (s : T ⟶ 𝟭 D) (r : σ.Raises σ T.obj π) (a : σ.below θ A) (b : σ.above (θ + π) B) (u : T.obj E ⟶ A ⊞ B) (v : A ⊞ B ⟶ E)
    (e : u ≫ v = s.app E) : ∃ (u : T.obj (σ.lo θ E) ⟶ A) (v : A ⟶ σ.lo θ E), u ≫ v = s.app _ := by
  have l := r (σ.below_lo θ E)
  refine ⟨T.map (σ.loι θ E) ≫ u ≫ biprod.fst, a.lift (biprod.inl ≫ v), (σ.isTri θ E).cancel_left (l.perp ((σ.above_hi θ E).shift (θ := θ + π) (-1))) ?_⟩
  have z : T.map (σ.loι θ E) ≫ u ≫ biprod.fst ≫ biprod.inl = T.map (σ.loι θ E) ≫ u := biprod.hom_ext _ _ (by simp) ((l.perp b le_rfl _).trans (l.perp b le_rfl _).symm)
  refine .trans ?_ (s.naturality (σ.loι θ E))
  simp [reassoc_of% z, ← e]

theorem factor_hi (s : T ⟶ 𝟭 D) (r : σ.Raises σ T.obj π) (a : σ.below θ A) (b : σ.above (θ + π) B) (u : T.obj E ⟶ A ⊞ B) (v : A ⊞ B ⟶ E)
    (e : u ≫ v = s.app E) [T.CommShift ℤ] [T.IsTriangulated] : ∃ (u : T.obj (σ.hi θ E) ⟶ B) (v : B ⟶ σ.hi θ E), u ≫ v = s.app _ := by
  have l := r (σ.below_lo θ E)
  have t := (σ.isTri θ E).map T
  obtain ⟨w, h⟩ := t.desc (u ≫ biprod.snd) (l.perp b le_rfl _)
  refine ⟨w, biprod.inr ≫ v ≫ σ.hiπ θ E, t.cancel_right ((l.shift (θ := θ) 1).perp (σ.above_hi θ E)) ?_⟩
  have z : biprod.snd ≫ biprod.inr ≫ v ≫ σ.hiπ θ E = v ≫ σ.hiπ θ E :=
    biprod.hom_ext' _ _ ((a.perp (σ.above_hi θ E) le_rfl _).trans (a.perp (σ.above_hi θ E) le_rfl _).symm) (by simp)
  refine .trans ?_ (s.naturality (σ.hiπ θ E)).symm
  simp [reassoc_of% h, z, ← e]

end

variable {k : Type} [Field k] {X : Variety k} [X.Projective] {R : Type} [Ring R] [Norm R] [Neumann R] [Algebra k R]
  {σ : Slicing (FiniteComplexes X R)} {A B E F : FiniteComplexes X R} {J : Ideal X.A} {a b : ℝ}

def Gentle (σ : Slicing (FiniteComplexes X R)) (g : X.G) : Prop := σ.Turns σ (FinPart.map (twist X R g)).obj (1 / 10)

def Respects (σ : Slicing (FiniteComplexes X R)) (J : Ideal X.A) : Prop :=
  ∀ ⦃I : Ideal X.A⦄, (∀ s : X.Form, s.val ∈ J → Gentle σ s.deg → Gentle σ (-s.deg) → s.val ∈ I) → J ≤ I

namespace Respects
variable (r : Respects σ J) {f : A ⟶ E} {g : E ⟶ B}
include r

theorem cancel_left (t : IsTri f g) {u : F ⟶ A} (p : σ.below a F) (q : σ.above b B) (h : J ≤ ann (u.hom ≫ f.hom))
    (l : a + 1 / 10 ≤ b + π := by linarith [two_le_pi]) : J ≤ ann u.hom := r fun s m _ c => mem_ann.2 <| kills_iff_mulFormInto.2 <|
  congrArg InducedCategory.Hom.hom <| t.cancel_left ((c.below p).perp (q.shift (θ := b + π) (-1)))
    (u := ObjectProperty.homMk (mulFormInto s F.obj ≫ u.hom)) (v := 0) <|
      .trans (b := 0) (ObjectProperty.hom_ext _ ((Category.assoc ..).trans (kills_iff_mulFormInto.1 (mem_ann.1 (h m))))) zero_comp.symm

theorem cancel_right (t : IsTri f g) {u : B ⟶ F} (p : σ.below a A) (q : σ.above b F) (h : J ≤ ann (g.hom ≫ u.hom))
    (l : a + 1 / 10 ≤ b + π := by linarith [two_le_pi]) : J ≤ ann u.hom := r fun s m c _ => mem_ann.2 <| kills_iff_times.2 <|
  congrArg InducedCategory.Hom.hom <| t.cancel_right ((p.shift (θ := a - π) 1).perp (c.above q))
    (u := ObjectProperty.homMk (u.hom ≫ (times R s).app F.obj)) (v := 0) <|
      .trans (b := 0) (ObjectProperty.hom_ext _ ((Category.assoc ..).symm.trans (kills_iff_times.1 (mem_ann.1 (h m))))) comp_zero.symm

theorem lo (t : σ.Cuts a A E B) (h : J ≤ ann (𝟙 E.obj)) : J ≤ ann (𝟙 A.obj) :=
  have ⟨_, _, T⟩ := t.isExt; r.cancel_left T (u := 𝟙 A) t.below t.above (h.trans (ann_tgt_le _))

theorem hi (t : σ.Cuts a A E B) (h : J ≤ ann (𝟙 E.obj)) : J ≤ ann (𝟙 B.obj) :=
  have ⟨_, _, T⟩ := t.isExt; r.cancel_right T (u := 𝟙 B) t.below t.above (h.trans (ann_src_le _))

theorem slice (l : a ≤ b) (h : ∀ {F G} (u : F ⟶ E) (v : E ⟶ G), σ.below b F → σ.above a G → J ≤ ann (u ≫ v).hom) : J ≤ ann (𝟙 (σ.slice a b E).obj) := by
  obtain ⟨G, v, t⟩ := IsTri.cone (σ.loι a (σ.lo b E) ≫ σ.loι b E)
  obtain ⟨i, _, o, e, -⟩ := (σ.isTri a _).exists_octahedron (σ.isTri b E) t
  have := h (σ.loι b E) v (σ.below_lo ..) (o.isExt.above₂ (σ.above_hi ..) (σ.above_hi b E).mono)
  rw [← e] at this
  exact r.cancel_right (σ.isTri a _) (u := 𝟙 _) (σ.below_lo ..) (σ.above_hi ..) ((r.cancel_left o (σ.below_lo ..) (σ.above_hi ..) this).trans (ann_le_right ..))

end Respects

abbrev scale (r v : ℕ) : Scale r := ⟨1 / 10, by norm_num, le_rfl, 0, v⟩

theorem Polar.eventually_standard {r : ℕ} [NeZero r] (S : Polar X r) : ∀ᶠ v in atTop, ∀ (R : Type) [Ring R] [Norm R] [Neumann R] [Algebra k R],
    ∃ σ : Stability (FiniteComplexes X R), S.Standard (scale r v) σ :=
  have ⟨m, h⟩ := S.exists_regular
  eventually_atTop.2 ((exists_standard r m).imp fun _ e v => e S h (scale r v))

theorem eventually_gentle (g : X.G) : ∀ᶠ v in atTop, ∀ {R : Type} [Ring R] [Norm R] [Neumann R] [Algebra k R] {σ : Stability (FiniteComplexes X R)},
    (polar X).Standard (scale _ v) σ → Gentle σ.toSlicing g :=
  eventually_atTop.2 (((polar X).eventually_turns g).imp fun _ e v l R _ _ _ _ σ => e (scale _ v) l R σ)

theorem eventually_respects (J : Ideal X.A) [X.Homog J] : ∀ᶠ v in atTop, ∀ {R : Type} [Ring R] [Norm R] [Neumann R] [Algebra k R] {σ : Stability (FiniteComplexes X R)},
    (polar X).Standard (scale _ v) σ → Respects σ.toSlicing J := by
  obtain ⟨n, s, rfl⟩ := exists_forms (IsNoetherian.noetherian J)
  filter_upwards [eventually_all.2 fun i => eventually_gentle (s i).deg, eventually_all.2 fun i => eventually_gentle (-(s i).deg)] with v p q R _ _ _ _ σ h I m
  exact Ideal.span_le.2 (Set.range_subset_iff.2 fun i => m _ (Ideal.subset_span ⟨i, rfl⟩) (p i h) (q i h))

theorem exists_esize_hi_le (s : Scale (X.width + 1)) : ∃ C : ℕ, ∀ {R : Type} [Ring R] [Norm R] [Neumann R] [Algebra k R] {σ : Stability (FiniteComplexes X R)},
    (polar X).Standard s σ → ∀ θ E, esize (σ.hi θ E).obj ≤ C * esize E.obj := by
  refine ⟨⌈s.C * s.C⌉₊, fun {R _ _ _ _ σ} h θ E => ?_⟩
  have := s.one_le_C; have := E.norm_nonneg
  have : ‖σ.hi θ E‖ ≤ ⌈s.C * s.C⌉₊ * ‖E‖ := (h.size_le _).trans (by grw [σ.mass_hi_le, h.mass_le, ← Nat.le_ceil, mul_assoc]; rfl)
  simpa [FinPart.ofReal_norm] using ENNReal.ofReal_le_ofReal this

variable (X) in
theorem exists_cut_supp : ∃ N : ℕ, ∀ (J : Ideal X.A) [X.Homog J], ∃ C : ℕ, ∀ {R : Type} [Ring R] [Norm R] [Neumann R] [Algebra k R] {E : Cx X R} (n : ℤ),
    isFin _ E → (∀ j, |j - n| ≤ N → J ≤ annAt E j) → ∃ A B, IsExt A E B ∧ isFin _ A ∧ isFin _ B ∧ esize B ≤ C * esize E ∧
      (∀ j > n + N, A.ExactAt j) ∧ (∀ j < n - N, B.ExactAt j) ∧
      (∀ j ≥ n, X.supp ((H X R j).obj A) ⊆ X.zeros J) ∧ (∀ j ≤ n, X.supp ((H X R j).obj B) ⊆ X.zeros J) ∧ ∀ j ≤ n + N, J ^ (2 * N) ≤ annAt B j := by
  obtain ⟨w, hw⟩ : ∃ w, w = X.width + 2 := ⟨_, rfl⟩
  refine ⟨3 * w, fun J _ => ?_⟩
  obtain ⟨v, ex, r⟩ := ((polar X).eventually_standard.and (eventually_respects (J ^ (2 * (3 * w))))).exists
  refine (exists_esize_hi_le (X := X) (scale _ v)).imp fun C c R _ _ _ _ E n f z => ?_
  obtain ⟨E, rfl⟩ : ∃ F : FiniteComplexes X R, F.obj = E := ⟨⟨E, f⟩, rfl⟩
  obtain ⟨σ, h⟩ := ex R
  have step {i j : ℤ} (l : i + w ≤ j) : (i + (X.width + 1 : ℕ)) * π + 1 / 10 ≤ j * π := by
    have : (i + (X.width + 2) : ℝ) ≤ j := mod_cast hw ▸ l
    push_cast; nlinarith [two_le_pi]
  have lo {F} {i : ℤ} (p : σ.below (i * π) F) (j : ℤ) (l : i + w ≤ j) := h.exactAt_of_below p j (by dsimp only; linarith [step l])
  have hi {F} {i : ℤ} (p : σ.above (i * π) F) (j : ℤ) (l : j + w ≤ i) := h.exactAt_of_above p j (step l)
  have le {a b : ℤ} (l : a ≤ b) : a * π ≤ b * π := by gcongr
  have kill (a b : ℤ) (l : n - 2 * w ≤ a ∧ a ≤ b ∧ b ≤ n + 2 * w) := (r h).slice (E := E) (le l.2.1) fun u v p q =>
    pow_le_ann (a := n - 3 * w) (b := n + 3 * w) _ (by omega) (fun j _ _ => z j (by grind)) u.hom v.hom (fun j _ => lo p j (by omega))
      fun j _ => hi q j (by omega)
  have mid a b j l := (supp_subset_zeros ((kill a b l).trans (ann_le_annihilator _ j))).trans (zeros_pow (by omega)).le
  have null {F : Cx X R} {j : ℤ} (h : ∀ i, j - (X.width + 1) ≤ i → i ≤ j → F.ExactAt i) : X.supp ((H X R j).obj F) ⊆ X.zeros J :=
    supp_subset_zeros fun _ _ => Module.mem_annihilator.2 fun _ => H_eq_zero h _
  have ext {A B C : FiniteComplexes X R} {j} : IsExt A B C → X.supp ((H X R j).obj B.obj) ⊆ X.supp ((H X R j).obj A.obj) ∪ X.supp ((H X R j).obj C.obj) :=
    fun ⟨_, _, t⟩ => supp_subset_of_exact (H_exact (FinPart.isTri_iff.1 t) j)
  refine ⟨_, _, FinPart.isExt_iff.1 (σ.isExt (n * π) E), (σ.lo _ E).2, (σ.hi _ E).2, c h _ E, fun j _ => lo (σ.below_lo ..) j (by omega),
    fun j _ => hi (σ.above_hi ..) j (by omega), fun j _ => ?_, fun j _ => ?_, fun j _ => ?_⟩
  · exact (ext (σ.cuts_lo (le (a := n - 2 * w) (by omega)) E).isExt).trans
      (Set.union_subset (null fun i _ _ => lo (σ.below_lo ..) i (by omega)) (mid _ _ _ (by omega)))
  · exact (ext (σ.cuts_hi (le (b := n + 2 * w) (by omega)) E).isExt).trans
      (Set.union_subset (mid _ _ _ (by omega)) (null fun i _ _ => hi (σ.above_hi ..) i (by omega)))
  by_cases l : j ≤ n + w
  · rw [← annAt₁₂ (FinPart.isExt_iff.1 (σ.cuts_hi (le (a := n) (b := n + 2 * w) (by omega)) E).isExt) (hi (σ.above_hi ..) _ (by omega)) (hi (σ.above_hi ..) _ (by omega))]
    exact (kill _ _ (by omega)).trans (ann_le_annAt ..)
  · rw [← annAt₂₃ (FinPart.isExt_iff.1 (σ.isExt (n * π) E)) (lo (σ.below_lo ..) _ (by omega)) (lo (σ.below_lo ..) _ (by omega))]
    exact (Ideal.pow_le_self (by omega)).trans (z j (by grind))

end GaussianCohomology.Cut
