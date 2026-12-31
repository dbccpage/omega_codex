import Gln.GaussianModel.ArthurParameters.Tower.Matching.Links
import Gln.GaussianModel.Ramanujan.Averaging.RoofCube

namespace ArthurParameters.Tower.Match

open RamanujanBound CategoryTheory Limits Variety GrMod Polynomial Average

variable {k K : Type} [Field k] [Field K] [Algebra k K] {P X : Variety k} [X.Projective] {C D : LenCat K} {s n : ℕ} {L : Fin s → X.System (Fin 2)} {I : Ideal X.A}
  {Γ Ω N : Type} [Group Γ] [MeasurableSpace Ω] [MulAction Γ Ω] {π : P.Covering Γ} {𝒞 : Colours Ω} [𝒞.Invariant Γ] {f : Variety.Map X P} {Q : π.Patch}

variable (L) in
structure Edge {R : Fin s → ℕ} (A : Means n C D R) (t : Fin s → Fin n → K) {J : (Fin s → Fin n) → π.ColChart 𝒞 f C} (h : ∀ a, (J a).P = Q)
    (Λ : A.Links fun a => (J a).S.obj 0) (S : Finset X.G) (g : ∀ b a, Fin s → N → ((J a).S.obj b ⟶ (J a).S.obj 0)) (e : Arrow s) where
  W : π.ColChart 𝒞 f D
  patch : W.P = Q
  src : W.S ⟶ ((A.mean e.src).chart Q J h).S
  tgt : W.S ⟶ ((A.mean e.tgt).chart Q J h).S
  onRoots (i) : i ≠ e.dir → OnRoots (L i) (∏ x ∈ A.A i (e.src i), (.X - .C (t i x))) W.M
  rel : ∀ b ∈ S, IsRelation (src.app b).f (tgt.app b).f (fun x => ((A.mean e.src).map fun a => (g b a e.dir x).f) ≫ Λ.φ _ _)
    fun x => (A.mean e.tgt).map fun a => (g b a e.dir x).f

variable (𝒞) in
theorem exists_edges [f.Linear] [X.Homog I] (fin : FiniteOver L I) (le : Q.J.map f.ring ≤ I) (S : Finset X.G) :
    ∃ (N : Type) (_ : Finite N), ∀ {K : Type} [Field K] [Algebra k K] {C : LenCat K} {n} (t : Fin s → Fin n → K) {J : _ → π.ColChart 𝒞 f C} (h : ∀ a, (J a).P = Q),
      (∀ a, IsJets L I (J a).M) → (∀ i a, OnRoots (L i) (.X - .C (t i (a i))) (J a).M) → ∃ g : ∀ b a, Fin s → N → ((J a).S.obj b ⟶ (J a).S.obj 0),
      (∀ b a i, ∃ x, IsIso (g b a i x)) ∧ ∀ {D R} (A : Means n C D R) Λ e, Nonempty (Edge L A t h Λ S g e) := by
  choose m fr unit edge using fun i => exists_edge L I fin i S
  refine ⟨∀ i, Fin (m i + 1), inferInstance, fun {K _ _ C n} t J h jets roots => ?_⟩
  have jets' (a) : IsJets L I (J a).S := .of_map _ (jets a)
  refine ⟨fun b a i x => (jets' a).frac (fr i b (x i)), fun b a i => ⟨0, (jets' a).isIso_frac (unit i b)⟩, fun {D R} A Λ e => ?_⟩
  let T (c) := (A.mean c).chart Q J h
  have big (c) : IsJets L I (T c).S := .of_map (Coloured.forget 𝒞 D) ((A.mean c).isJets jets)
  have scalar (c) : Scalar K (T c).S := fun b x => Coloured.hom_ext (.trans (by rw [Map.Linear.commutes]; rfl) ((T c).scalar b x))
  have on (c i) : OnRoots (L i) (∏ x ∈ A.A i (c i), (.X - .C (t i x))) (T c).S := (onRoots_map (Coloured.forget 𝒞 D)).1
    ((A.mean c).onRoots (roots i) fun a z => eval_prod_eq_zero _ (A.mem c a z i))
  have coord (c i) {u : (T c).S.obj 0 ⟶ _} (e : IsCoord (L i) (T c).S u) : u.f = (A.mean c).map fun a => t i (a i) • 𝟙 _ := by
    have := (on c i 0).1
    exact (cancel_mono ((T c).S.act 0 (0 + (L i).deg) ((L i).val 0)).f).1 (congr($(e).f).trans ((A.mean c).isCoord (roots i) 0).symm)
  obtain ⟨W, u, v, sat, sc, kills, lies, rel⟩ := edge e.dir (big e.src) (big e.tgt) (scalar _) (scalar _) ⟨Λ.φ _ _, Λ.coloured _ _⟩
    fun i n _ _ a b => Coloured.hom_ext <| by
      rw [Coloured.comp_f, Coloured.comp_f, coord _ _ a, coord _ _ b]
      exact Λ.linear (fun a => t i (a i)) e.isEdge (by simp [n])
  refine ⟨⟨Q, W, saturated_mod sat _ _, fun a b x i => congr($(kills a b _ (le (Ideal.mem_map_of_mem _ i))).f),
    fun b x => by rw [Map.Linear.commutes]; exact congr($(sc b x).f)⟩, rfl, u, v,
    fun i n => (onRoots_map _).2 (lies i n _ (on _ i) (e.isEdge.eq i n ▸ on e.tgt i)), fun b hb => ?_⟩
  have frac (c) (r : Frac L I b) : ((big c).frac r).f = (A.mean c).map fun a => ((jets' a).frac r).f := by
    have := (big c).isIso (a := 0) (b := r.deg) (by simpa using r.den_mem) r.unit
    refine (cancel_mono ((T c).S.act 0 r.deg r.den).f).1 (congr($((big c).frac_eq (f := r).1 rfl).f).symm.trans ?_)
    exact (congrArg (A.mean c).map (funext fun a => congr($((jets' a).frac_eq (f := r).1 rfl).f))).trans
      ((A.mean c).map_comp (fun a => ((jets' a).frac r).f) fun a => ((J a).S.act 0 r.deg r.den).f)
  simp only [← frac]
  exact ((rel b hb).map (Coloured.forget 𝒞 D)).comp (Function.surjective_eval (β := fun i => Fin (m i + 1)) e.dir)

end ArthurParameters.Tower.Match
