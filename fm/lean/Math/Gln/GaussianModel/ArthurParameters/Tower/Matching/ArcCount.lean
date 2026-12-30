import Gln.GaussianModel.ArthurParameters.Tower.Matching.Cube
import Gln.GaussianModel.ArthurParameters.Tower.Matching.LocalEquations02Network
import Gln.GaussianModel.ArthurParameters.Tower.Matching.Edges

namespace ArthurParameters.Tower.Match

open RamanujanBound CategoryTheory Limits Variety Average GrMod Spectator

noncomputable section

variable {k K : Type} [Field k] [Field K] {C D : LenCat K}

theorem relation_iff {A N : Type} [Fintype A] {M M' : Mean A C D} {U V Y Z : A → C} {W T : D} {p : W ⟶ M.obj Y} {p' : W ⟶ M'.obj Y} {f : ∀ a, N → (Y a ⟶ Z a)}
    {φ} (h : IsRelation p p' (fun x => M.map (f · x) ≫ φ) fun x => M'.map (f · x)) (u : ∀ a, U a ⟶ V a) (v : ∀ a, V a ⟶ Y a) (x : T ⟶ _) (y : T ⟶ _) :
    (∃ w, w ≫ p = x ≫ M.map u ≫ M.map v ∧ w ≫ p' = y ≫ M'.map u ≫ M'.map v) ↔
      ∀ n, x ≫ M.map (fun a => (u a ≫ v a) ≫ f a n) ≫ φ = y ≫ M'.map fun a => (u a ≫ v a) ≫ f a n := by
  simp only [Mean.map_comp, Category.assoc]
  exact ⟨fun ⟨w, a, b⟩ n => by simpa [reassoc_of% a, reassoc_of% b] using w ≫= h.eq n, fun e => h.lift _ _ (by simpa)⟩

variable [Algebra k K] {P : Variety k} [P.Projective] [P.Integral] {r q : ℕ} {𝔏 ℜ : (base k r).Alg} {Γ Ω : Type} [Group Γ] [MeasurableSpace Ω] [MulAction Γ Ω]
  {π : P.Covering Γ} {𝒞 : Colours Ω} [𝒞.Invariant Γ] {B : P.Params} [B.Good π.I] {R : Roots B} {β : B.generic.CMBound} {b : ℕ}
  {d : P.Point → P.Mod → ℝ} (G : Graph (horizontal B π.I) q)

@[reducible] def parts {A ι : Type} [Fintype A] (M : Average.Corner R.s → Mean A C D) {w} (L : A → Lifts π 𝒞 R 𝔏 β b d w C) (J : ι → Spectator.Sheaf 𝔏) {Q}
    {V : Arrow R.s → ι → π.ColChart 𝒞 (R.toBase q) D} (h : ∀ e g, (V e g).P = Q)
    (src : ∀ e g, (V e g).S ⟶ (cornerChart (M e.src) (arcs L (J g)) G Q).S)
    (tgt : ∀ e g, (V e g).S ⟶ (cornerChart (M e.tgt) (arcs L (J g)) G Q).S) : Parts (R.toBase q) D R.s 𝒞 Q J where
  Φ c := corners (M c) L G
  smul c := corners_smul (M c) L G
  scalar c := scalar_corners (M c) L G
  exact c := leftExact_corners (M c) L G
  saturated c N := (lies_corners (M c) L G N).saturated.mono (Set.subset_univ _)
  atlas c N := cornerAtlas (M c) (l := arcs L N) G fun a => (L a).generic N
  isHom c := isHom_corners (M c) L G
  T c g := cornerChart (M c) (arcs L (J g)) G Q
  V := V
  T_patch _ _ := rfl
  V_patch := h
  τ c g := cornerJet (M c) (arcs L (J g)) G Q
  knows c _ := knows_cornerJet (M c) G _ Q
  src := src
  tgt := tgt

section

variable {A : Type} [Fintype A] {w : ℝ} (L : A → Lifts π 𝒞 R 𝔏 β b d w C) (Q : π.Patch) (a : A) (x : (R.stage q).G)

theorem chart_obj (N) : ((arcs L N a).chart G Q).S.obj x = ((jets (L a) Q).obj N).obj (R.δ G x) := Eq.refl _

theorem injective_jet (N) (h : Function.Injective (ap ((toJets (L a) Q N).app (R.δ G x)))) : Function.Injective (ap (((arcs L N a).jet G Q).app x)) := h

theorem gives_jet {l m} {ν : Net l} {Δ : Finset Γ} {c N} {J : ν.G → _} (u : Fin m → ∀ g, N ⟶ J g) (h : ν.Gives Δ c (fun g => ((jets (L a) Q).obj (J g)).obj (R.δ G x))
    fun μ g => ((formal (L a)).map (u μ g)).app (R.δ G x) ≫ (toJets (L a) Q _).app (R.δ G x)) :
    ν.Gives Δ c (fun g => ((arcs L (J g) a).chart G Q).S.obj x) fun μ g => (arcMap L G (u μ g) a).app x ≫ ((arcs L (J g) a).jet G Q).app x := h

theorem detects_arcs {N : BimoduleSheaf 𝔏 ℜ} {j j₀ l m s} (W : Network N (b + j₀) l m s) (le : j ≤ j₀) (y)
    (z : ∀ μ g, ap ((arcMap L G (jetHom j W μ g) a).app x) y = 0) : y = 0 := detects_formal W le (L a) (R.δ G x) y z

theorem corners_jet (M : Mean A C D) {N J} (u : N ⟶ J) : ((corners M L G).map u ≫ cornerJet M (arcs L J) G Q).app x =
    (M.map fun a => (arcMap L G u a).app x) ≫ M.map fun a => ((arcs L J a).jet G Q).app x := Eq.refl _

end

theorem near_parts {n l m j₁ : ℕ} {s w : ℝ} {X : Type} {ρ} (A : Means n C D ρ) (L : (Fin R.s → Fin n) → Lifts π 𝒞 R 𝔏 β b d w C) {N : BimoduleSheaf 𝔏 ℜ}
    (W : Network N (b + j₁) l m s) {Q t S} {Λ : ∀ g, A.Links fun a => ((arcs L (jetSheaf W g) a).chart G Q).S.obj 0}
    {fr : ∀ g b a, Fin R.s → X → (((arcs L (jetSheaf W g) a).chart G Q).S.obj b ⟶ ((arcs L (jetSheaf W g) a).chart G Q).S.obj 0)}
    (E : ∀ e g, Edge (R.lines q) A t (Q := Q) (J := fun a => (arcs L (jetSheaf W g) a).chart G Q) (fun _ => rfl) (Λ g) S (fr g) e) {j x i η} (mem : x ∈ S)
    (close : letI f (i) (y : Fin m × X) (g a) :=
        ((arcMap L G (jetHom j W y.1 g) a).app x ≫ ((arcs L (jetSheaf W g) a).jet G Q).app x) ≫ (fr g x a i y.2).f
      Close (fun c => (A.mean c).obj fun a => ((arcs L (N.twist j) a).sheaf G).obj x)
        (fun e _ u v => ∀ y g, u ≫ (A.mean _).map (f e.dir y g) ≫ (Λ g).φ _ _ = v ≫ (A.mean _).map (f e.dir y g)) i η) :
    (parts G A.mean L (jetSheaf W) (fun e g => (E e g).patch) (fun e g => (E e g).src) fun e g => (E e g).tgt).Near j x i η :=
  ⟨fun e g _ => ((E e g).rel x mem).ext, fun faces ext rel => close faces ext fun v T y z => (rel v T y z).trans <|
    (forall₂_congr fun g μ => relation_iff ((E v g).rel x mem) (fun a => (arcMap L G (jetHom j W μ g) a).app x)
      (fun a => ((arcs L (jetSheaf W g) a).jet G Q).app x) y z).trans ⟨fun h n g => h g n.1 n.2, fun h g μ n => h (μ, n) g⟩⟩

variable (𝔏 ℜ 𝒞 R β b d) in
theorem exists_parts [𝒞.FiniteEntropy Γ] {p : ℕ} (𝔽 : Fld p) [IsHard 𝔽.L] (S : Finset (R.stage q).G) (j₀ l m : ℕ) (s : ℝ) (η : Fin R.s → (Fin R.s → ℕ) → ℝ)
    (pos : ∀ i ρ, 0 < η i ρ) (dep : ∀ i ρ ρ', (∀ l < i, ρ l = ρ' l) → η i ρ = η i ρ') :
    ∃ Q ρ n, ∀ {K : Type} [Field K] [Algebra k K] {C : LenCat K}, C.Over 𝔽 → ∀ (t : Fin R.s → Fin n → K) {N : BimoduleSheaf 𝔏 ℜ} {w} (W : Network N (b + j₀) l m (s * w))
      (L : (Fin R.s → Fin n) → Lifts π 𝒞 R 𝔏 β b d w C), 0 < w → (∀ a i, (L a).a i = t i (a i)) →
      ∃ (D : LenCat K) (A : Means n C D ρ) (V : Arrow R.s → W.G → π.ColChart 𝒞 (R.toBase q) D) (h : ∀ e g, (V e g).P = Q) (src : _) (tgt : _), D.Over 𝔽 ∧
        (∀ e g, ∀ i ≠ e.dir, OnRoots (R.lines q i) (∏ x ∈ A.A i (e.src i), (.X - .C (t i x))) (V e g).M) ∧
        ∀ j ≤ j₀, ∀ a ∈ S, ∀ i, (parts G A.mean L (jetSheaf W) h src tgt).Near j a i (η i ρ) := by
  classical
  obtain ⟨z, hz⟩ := B.exists_maximal π.I
  obtain ⟨e, Δ, c, gives⟩ := exists_gives b j₀ l m 𝔏 ℜ 𝒞 R β d hz ((insert 0 S).image (R.δ G)) s
  obtain ⟨X, _, edges⟩ := exists_edges 𝒞 (f := R.toBase q) (Q := patch hz e) (R.finiteOver_jetIdeal (G := G) hz (e + 1)) le_sup_left S
  obtain ⟨ρ, n, links⟩ := exists_links 𝒞 𝔽 l (Set.Iic j₀ × S) (Fin m × X) Δ c η pos dep
  refine ⟨patch hz e, ρ, n, fun {K _ _ C} hC t N w W L hw arc => ?_⟩
  replace gives (a) := Finset.forall_mem_image.1 (gives W (L a) hw)
  choose fr unit edge using fun g => edges t (J := fun a => (arcs L (jetSheaf W g) a).chart G (patch hz e)) (fun _ => rfl)
    (fun a => ((arcs L _ a).onFibre_sec (patch hz e) |>.lies G).isJets fun _ _ x h =>
      ((arcs L _ a).chart G (patch hz e)).kills _ _ _ ((patch hz e).homog.out _ h))
    fun i a => arc a i ▸ ((arcs L _ a).onFibre_sec (patch hz e)).onRoots G i
  obtain ⟨D, A, Λ, hD, close⟩ := links (net W) hC (fun g a => ((arcs L (jetSheaf W g) a).chart G (patch hz e)).S.obj 0)
    (fun x a => ((arcs L (N.twist x.1) a).sheaf G).obj x.2)
    (fun x a i y g => ((arcMap L G (jetHom x.1 W y.1 g) a).app x.2 ≫ ((arcs L (jetSheaf W g) a).jet G (patch hz e)).app x.2) ≫ (fr g x.2 a i y.2).f)
    (fun g a => (congrArg _ (chart_obj G L _ a 0 _)).trans_le ((gives a (Finset.mem_insert_self ..)).2.1 g))
    (fun x a => (gives_jet G L _ a x.2 _ ((gives a (Finset.mem_insert_of_mem x.2.2)).2.2 x.1 x.1.2)).comp (fun y : Fin R.s × Fin m × X => y.2.1)
      fun y g => fr g x.2 a y.1 y.2.2)
    fun x a i y z => detects_arcs G L a x.2 W x.1.2 y fun μ g => by
      obtain ⟨v, _⟩ := unit g x.2 a i
      have key {U V Y Z : C} {f : U ⟶ V} {g : V ⟶ Y} {h : Y ⟶ Z} (m : Mono h) (i : Function.Injective (ap g)) {y} (z : ap ((f ≫ g) ≫ h) y = 0) : ap f y = 0 := by
        rwa [ap_comp, ap_comp, map_eq_zero_iff _ ((ModuleCat.mono_iff_injective _).1 inferInstance), map_eq_zero_iff _ i] at z
      exact key ((Coloured.forget 𝒞 C).map_mono (fr g x.2 a i v)) (injective_jet G L _ a x.2 _ ((gives a (Finset.mem_insert_of_mem x.2.2)).1 _)) (z (μ, v) g)
  have E (e g) := (edge g A (Λ g) e).some
  exact ⟨D, A, fun e g => (E e g).W, fun e g => (E e g).patch, fun e g => (E e g).src, fun e g => (E e g).tgt, hD, fun e g => (E e g).onRoots,
    fun j le a ha i => near_parts G A L W E ha (close (⟨j, le⟩, ⟨a, ha⟩) i)⟩

end

end ArthurParameters.Tower.Match
