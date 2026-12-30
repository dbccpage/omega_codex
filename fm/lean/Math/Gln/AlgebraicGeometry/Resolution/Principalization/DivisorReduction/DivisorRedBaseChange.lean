import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupGlobal
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Derivations.OrderComap
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedShape
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStep
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepRules
import Gln.AlgebraicGeometry.Resolution.Principalization.KollarAlgorithm
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

private theorem cons_take_succ_inj {α : Type*} (j : ℕ) (a b : α) (t₁ t₂ : List α)
    (h : List.take (j + 1) (a :: t₁) = List.take (j + 1) (b :: t₂)) :
    a = b ∧ List.take j t₁ = List.take j t₂ :=
  Eq.mp (List.cons.injEq a (List.take j t₁) b (List.take j t₂)) h

private theorem get_eq_get_of_take_succ_eq_aux {α : Type*} :
    ∀ (j : ℕ) (l₁ l₂ : List α), List.take (j + 1) l₁ = List.take (j + 1) l₂ →
      ∀ (h₁ : j < l₁.length) (h₂ : j < l₂.length), l₁.get ⟨j, h₁⟩ = l₂.get ⟨j, h₂⟩ := by
  intro j
  induction j with
  | zero =>
    intro l₁ l₂ htake h₁ h₂
    cases l₁ with
    | nil => exact absurd h₁ (Nat.not_lt_zero 0)
    | cons a t₁ =>
      cases l₂ with
      | nil => exact absurd h₂ (Nat.not_lt_zero 0)
      | cons b t₂ => exact (cons_take_succ_inj 0 a b t₁ t₂ htake).1
  | succ j ih =>
    intro l₁ l₂ htake h₁ h₂
    cases l₁ with
    | nil => exact absurd h₁ (Nat.not_lt_zero (j + 1))
    | cons a t₁ =>
      cases l₂ with
      | nil => exact absurd h₂ (Nat.not_lt_zero (j + 1))
      | cons b t₂ =>
        exact ih t₁ t₂ (cons_take_succ_inj (j + 1) a b t₁ t₂ htake).2
          (Nat.lt_of_succ_lt_succ h₁) (Nat.lt_of_succ_lt_succ h₂)

theorem get_eq_get_of_take_succ_eq {α : Type*} (l₁ l₂ : List α) (j : ℕ)
    (htake : List.take (j + 1) l₁ = List.take (j + 1) l₂)
    (h₁ : j < l₁.length) (h₂ : j < l₂.length) :
    l₁.get ⟨j, h₁⟩ = l₂.get ⟨j, h₂⟩ :=
  get_eq_get_of_take_succ_eq_aux j l₁ l₂ htake h₁ h₂

private theorem nontrivialPart_map_comap {X Y : Scheme.{u}} (f : Y ⟶ X)
    (l : List X.IdealSheafData) :
    MarkedTriple.nontrivialPart (l.map fun D => D.comap f) =
      MarkedTriple.nontrivialPart ((MarkedTriple.nontrivialPart l).map fun D => D.comap f) := by
  unfold MarkedTriple.nontrivialPart
  induction l with
  | nil => simp
  | cons D l ih =>
    by_cases hD : D = ⊤
    · subst hD
      simp [AlgebraicGeometry.Scheme.IdealSheafData.comap_top, ih]
    · simp [List.filter_cons, hD, ih]

theorem MarkedTriple.BoundaryEquiv.comap {X Y : Scheme.{u}} (f : Y ⟶ X)
    {E E' : List X.IdealSheafData} (h : MarkedTriple.BoundaryEquiv E E') :
    MarkedTriple.BoundaryEquiv (E.map fun D => D.comap f) (E'.map fun D => D.comap f) := by
  rw [MarkedTriple.boundaryEquiv_iff] at h ⊢
  rw [nontrivialPart_map_comap f E, nontrivialPart_map_comap f E', h]

private theorem nontrivialPart_cons_congr {X : Scheme.{u}} {a : X.IdealSheafData}
    {s t : List X.IdealSheafData}
    (h : MarkedTriple.nontrivialPart s = MarkedTriple.nontrivialPart t) :
    MarkedTriple.nontrivialPart (a :: s) = MarkedTriple.nontrivialPart (a :: t) := by
  simp only [MarkedTriple.nontrivialPart] at h
  simp only [MarkedTriple.nontrivialPart]
  rw [List.filter_cons, List.filter_cons, h]

private theorem nontrivialPart_of_cons_eq {X : Scheme.{u}} {a : X.IdealSheafData}
    {s t : List X.IdealSheafData}
    (h : MarkedTriple.nontrivialPart (a :: s) = MarkedTriple.nontrivialPart (a :: t)) :
    MarkedTriple.nontrivialPart s = MarkedTriple.nontrivialPart t := by
  simp only [MarkedTriple.nontrivialPart] at h
  simp only [MarkedTriple.nontrivialPart]
  rw [List.filter_cons, List.filter_cons] at h
  split_ifs at h with hp
  · simpa using h
  · exact h

private theorem nontrivialPart_eraseIdx_eq {X : Scheme.{u}} (j : ℕ) :
    ∀ E E' : List X.IdealSheafData,
      MarkedTriple.nontrivialPart E = MarkedTriple.nontrivialPart E' →
      List.take (j + 1) E = List.take (j + 1) E' →
      MarkedTriple.nontrivialPart (E.eraseIdx j) = MarkedTriple.nontrivialPart (E'.eraseIdx j) := by
  induction j with
  | zero =>
    intro E E' h htake
    cases E with
    | nil =>
      cases E' with
      | nil => rfl
      | cons b t => simp at htake
    | cons a s =>
      cases E' with
      | nil => simp at htake
      | cons b t =>
        rw [List.take_succ_cons, List.take_succ_cons, List.cons.injEq] at htake
        obtain ⟨hab, -⟩ := htake
        subst hab
        exact nontrivialPart_of_cons_eq h
  | succ j ih =>
    intro E E' h htake
    cases E with
    | nil =>
      cases E' with
      | nil => rfl
      | cons b t => simp at htake
    | cons a s =>
      cases E' with
      | nil => simp at htake
      | cons b t =>
        rw [List.take_succ_cons, List.take_succ_cons, List.cons.injEq] at htake
        obtain ⟨hab, htl⟩ := htake
        subst hab
        exact nontrivialPart_cons_congr (ih s t (nontrivialPart_of_cons_eq h) htl)

theorem MarkedTriple.BoundaryEquiv.eraseIdx {X : Scheme.{u}} {E E' : List X.IdealSheafData}
    (h : MarkedTriple.BoundaryEquiv E E') (j : ℕ)
    (htake : List.take (j + 1) E = List.take (j + 1) E') :
    MarkedTriple.BoundaryEquiv (E.eraseIdx j) (E'.eraseIdx j) :=
  (MarkedTriple.boundaryEquiv_iff _ _).2
    (nontrivialPart_eraseIdx_eq j E E' ((MarkedTriple.boundaryEquiv_iff _ _).1 h) htake)

theorem surjective_of_isPullback {X Y S S' : Scheme.{u}} (σ : S ⟶ X) (σ' : S' ⟶ Y) (φ : Y ⟶ X)
    (ψ : S' ⟶ S) [AlgebraicGeometry.Surjective φ] (hpb : IsPullback σ' ψ φ σ) :
    AlgebraicGeometry.Surjective ψ := by
  have hφ : AlgebraicGeometry.Surjective φ := inferInstance
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb hφ

namespace DivisorRedStep

private theorem ker_subschemeι_le_ker_comp {X Y : Scheme.{u}} (h : Y ⟶ X) (D : X.IdealSheafData)
    (D' : Y.IdealSheafData) (hD : D' = D.comap h) :
    Scheme.Hom.ker D.subschemeι ≤ Scheme.Hom.ker (D'.subschemeι ≫ h) := by
  subst hD
  rw [AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι, AlgebraicGeometry.Scheme.Hom.ker_comp,
    AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι]
  exact AlgebraicGeometry.Scheme.IdealSheafData.le_map_comap D h

private theorem exists_inducedHom {X Y : Scheme.{u}} (h : Y ⟶ X) (D : X.IdealSheafData)
    (D' : Y.IdealSheafData) (hD : D' = D.comap h) :
    ∃ g : D'.subscheme ⟶ D.subscheme,
      g ≫ D.subschemeι = D'.subschemeι ≫ h ∧
        ∀ I₀ : X.IdealSheafData,
          (I₀.comap D.subschemeι).comap g = (I₀.comap h).comap D'.subschemeι := by
  have hsq : AlgebraicGeometry.IsClosedImmersion.lift D.subschemeι (D'.subschemeι ≫ h)
      (ker_subschemeι_le_ker_comp h D D' hD) ≫ D.subschemeι = D'.subschemeι ≫ h :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac ..
  refine ⟨AlgebraicGeometry.IsClosedImmersion.lift D.subschemeι (D'.subschemeι ≫ h)
      (ker_subschemeι_le_ker_comp h D D' hD), hsq, fun I₀ => ?_⟩
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, hsq,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_comp]

def inducedHom {X Y : Scheme.{u}} (h : Y ⟶ X) (D : X.IdealSheafData) (D' : Y.IdealSheafData)
    (hD : D' = D.comap h) : D'.subscheme ⟶ D.subscheme :=
  (exists_inducedHom h D D' hD).choose

theorem inducedHom_comp {X Y : Scheme.{u}} (h : Y ⟶ X) (D : X.IdealSheafData)
    (D' : Y.IdealSheafData) (hD : D' = D.comap h) :
    inducedHom h D D' hD ≫ D.subschemeι = D'.subschemeι ≫ h :=
  (exists_inducedHom h D D' hD).choose_spec.1

theorem comap_inducedHom {X Y : Scheme.{u}} (h : Y ⟶ X) (D : X.IdealSheafData)
    (D' : Y.IdealSheafData) (hD : D' = D.comap h) (I₀ : X.IdealSheafData) :
    (I₀.comap D.subschemeι).comap (inducedHom h D D' hD) = (I₀.comap h).comap D'.subschemeι :=
  (exists_inducedHom h D D' hD).choose_spec.2 I₀

private theorem map_comap_comap_subschemeι {X Y : Scheme.{u}} (h : Y ⟶ X)
    (D : X.IdealSheafData) (D' : Y.IdealSheafData) (hD : D' = D.comap h)
    (M : List X.IdealSheafData) :
    ((M.map fun I => I.comap h).map fun I => I.comap D'.subschemeι)
      = (M.map fun I => I.comap D.subschemeι).map fun I => I.comap (inducedHom h D D' hD) := by
  induction M with
  | nil => rfl
  | cons I t ih =>
    simp only [List.map_cons]
    rw [comap_inducedHom h D D' hD I, ih]

theorem boundaryEquiv_comap_subschemeι {X Y : Scheme.{u}} (h : Y ⟶ X) (D : X.IdealSheafData)
    (D' : Y.IdealSheafData) (hD : D' = D.comap h) (M : List X.IdealSheafData)
    (M' : List Y.IdealSheafData)
    (hM : MarkedTriple.BoundaryEquiv M' (M.map fun I => I.comap h)) :
    MarkedTriple.BoundaryEquiv (M'.map fun I => I.comap D'.subschemeι)
      ((M.map fun I => I.comap D.subschemeι).map fun I => I.comap (inducedHom h D D' hD)) := by
  rw [← map_comap_comap_subschemeι h D D' hD M]
  exact hM.comap D'.subschemeι

def orderComponentsIdeal {X : Scheme.{u}} (I : X.IdealSheafData) (m : ℕ) (D : X.IdealSheafData) :
    X.IdealSheafData :=
  @dite X.IdealSheafData
    (IsOpen {x : ↥D.subscheme | connectedComponent x ⊆ ⇑D.subschemeι ⁻¹' coSupport I m})
    (Classical.propDecidable _)
    (fun hop =>
      Scheme.Hom.ker
        (Scheme.Opens.ι
            ({ carrier := {x : ↥D.subscheme |
                  connectedComponent x ⊆ ⇑D.subschemeι ⁻¹' coSupport I m},
                is_open' := hop } : D.subscheme.Opens) ≫
          D.subschemeι))
    (fun _ => ⊤)

theorem preIdeal_eq_orderComponentsIdeal (T : MarkedTriple.{u}) (j : ℕ)
    (hj : j < T.boundary.length) :
    preIdeal T j hj = orderComponentsIdeal T.ideal T.mult (T.boundary.get ⟨j, hj⟩) := by
  unfold orderComponentsIdeal
  split_ifs with h
  · exact preIdeal_eq_ker T j hj h
  · exact preIdeal_eq_top T j hj h

structure BaseChangeFacts : Prop where
  comap_ne_top : ∀ (X Y : Scheme.{u}) (h : Y ⟶ X) [AlgebraicGeometry.Surjective h]
    (Z : X.IdealSheafData), Z ≠ ⊤ → Z.comap h ≠ ⊤
  coSupport_comap : ∀ (T : MarkedTriple.{u}), T.Valid →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.structMap = q →
      ∀ m : ℕ, coSupport (T.ideal.comap h) m = ⇑h ⁻¹' coSupport T.ideal m
  isPullback_inducedHom : ∀ (X Y : Scheme.{u}) (h : Y ⟶ X) (D : X.IdealSheafData)
    (D' : Y.IdealSheafData) (hD : D' = D.comap h),
      IsPullback (inducedHom h D D' hD) D'.subschemeι D.subschemeι h
  smooth_of_isPullback : ∀ (X Y S S' : Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y) (φ : Y ⟶ X)
    (ψ : S' ⟶ S), IsPullback σ' ψ φ σ → AlgebraicGeometry.Smooth φ → AlgebraicGeometry.Smooth ψ
  lowerIdealPre_comap : ∀ (T : MarkedTriple.{u}), T.Valid →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.structMap = q →
      ∀ (E' : List Y.IdealSheafData),
        MarkedTriple.BoundaryEquiv (T.pullbackAlong Y q h).boundary E' →
        ∀ (j : ℕ) (hj : j < T.boundary.length) (hjE : j < E'.length),
          List.take (j + 1) E' = List.take (j + 1) (T.pullbackAlong Y q h).boundary →
          ((T.pullbackAlong Y q h).withBoundary E').Valid →
          T.OrderBounded →
          preIdeal ((T.pullbackAlong Y q h).withBoundary E') j hjE = (preIdeal T j hj).comap h →
            lowerIdealPre ((T.pullbackAlong Y q h).withBoundary E') j hjE =
              (lowerIdealPre T j hj).comap h
  lowerBdryPre_boundaryEquiv : ∀ (T : MarkedTriple.{u}), T.Valid →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.structMap = q →
      ∀ (E' : List Y.IdealSheafData),
        MarkedTriple.BoundaryEquiv (T.pullbackAlong Y q h).boundary E' →
        ∀ (j : ℕ) (hj : j < T.boundary.length) (hjE : j < E'.length),
          List.take (j + 1) E' = List.take (j + 1) (T.pullbackAlong Y q h).boundary →
          ((T.pullbackAlong Y q h).withBoundary E').Valid →
          T.OrderBounded →
          preIdeal ((T.pullbackAlong Y q h).withBoundary E') j hjE = (preIdeal T j hj).comap h →
            MarkedTriple.BoundaryEquiv
              (List.take (E'.length - 1)
                ((lowerBdryPre ((T.pullbackAlong Y q h).withBoundary E') j hjE).eraseIdx j))
              (List.map (fun D => D.comap h)
                (List.take (T.boundary.length - 1) ((lowerBdryPre T j hj).eraseIdx j)))
  preIdeal_comap : ∀ (T : MarkedTriple.{u}), T.Valid →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.structMap = q →
      ∀ (E' : List Y.IdealSheafData),
        MarkedTriple.BoundaryEquiv (T.pullbackAlong Y q h).boundary E' →
        ∀ (j : ℕ) (hj : j < T.boundary.length) (hjE : j < E'.length),
          List.take (j + 1) E' = List.take (j + 1) (T.pullbackAlong Y q h).boundary →
          ((T.pullbackAlong Y q h).withBoundary E').Valid →
            preIdeal ((T.pullbackAlong Y q h).withBoundary E') j hjE = (preIdeal T j hj).comap h

def lowerBaseChange (T : MarkedTriple.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData) (Y : Scheme.{u})
    (h : Y ⟶ T.scheme) (D' : Y.IdealSheafData) (hD : D' = (T.boundary.get ⟨j, hj⟩).comap h) :
    D'.subscheme ⟶ (lowerTriple T j hj I₀ E₀).scheme :=
  inducedHom h (T.boundary.get ⟨j, hj⟩) D' hD

theorem isPullback_lowerBaseChange (hbc : BaseChangeFacts.{u}) (T : MarkedTriple.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (I₀ : T.scheme.IdealSheafData)
    (E₀ : List T.scheme.IdealSheafData) (Y : Scheme.{u}) (h : Y ⟶ T.scheme)
    (D' : Y.IdealSheafData) (hD : D' = (T.boundary.get ⟨j, hj⟩).comap h) :
    IsPullback (lowerBaseChange T j hj I₀ E₀ Y h D' hD) D'.subschemeι
      (T.boundary.get ⟨j, hj⟩).subschemeι h :=
  hbc.isPullback_inducedHom _ _ h _ D' hD

theorem get_eq_comap (T : MarkedTriple.{u}) (j : ℕ) (hj : j < T.boundary.length) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) (E' : List Y.IdealSheafData)
    (hjE : j < E'.length)
    (htake : List.take (j + 1) E' = List.take (j + 1) (T.pullbackAlong Y q h).boundary) :
    E'.get ⟨j, hjE⟩ = (T.boundary.get ⟨j, hj⟩).comap h := by
  have hb : (T.pullbackAlong Y q h).boundary = List.map (fun D => D.comap h) T.boundary :=
    MarkedTriple.pullbackAlong_boundary T Y q h
  have htake' : List.take (j + 1) E' =
      List.take (j + 1) (List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary) := by
    rw [htake, hb]
    rfl
  have hlen : j < (List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary).length := by
    simpa using hj
  rw [get_eq_get_of_take_succ_eq E'
    (List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary) j htake' hjE hlen]
  simp

private theorem orderComponentsIdeal_congr {X : Scheme.{u}} (I : X.IdealSheafData) (m : ℕ)
    {D D' : X.IdealSheafData} (hD : D = D') :
    orderComponentsIdeal I m D = orderComponentsIdeal I m D' := by
  rw [hD]

theorem preIdeal_withBoundary (T : MarkedTriple.{u}) (j : ℕ) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) (E' : List Y.IdealSheafData)
    (hjE : j < E'.length) (hj' : j < (T.pullbackAlong Y q h).boundary.length)
    (htake : List.take (j + 1) E' = List.take (j + 1) (T.pullbackAlong Y q h).boundary) :
    preIdeal ((T.pullbackAlong Y q h).withBoundary E') j hjE =
      preIdeal (T.pullbackAlong Y q h) j hj' := by
  have hget : E'.get ⟨j, hjE⟩ = ((T.pullbackAlong Y q h).boundary).get ⟨j, hj'⟩ :=
    get_eq_get_of_take_succ_eq E' ((T.pullbackAlong Y q h).boundary) j htake hjE hj'
  rw [preIdeal_eq_orderComponentsIdeal ((T.pullbackAlong Y q h).withBoundary E') j hjE,
    preIdeal_eq_orderComponentsIdeal (T.pullbackAlong Y q h) j hj']
  exact orderComponentsIdeal_congr _ _ hget

theorem comap_ne_top_of_surjective (hbc : BaseChangeFacts.{u}) {X Y : Scheme.{u}} (h : Y ⟶ X)
    [AlgebraicGeometry.Surjective h] (Z : X.IdealSheafData) (hZ : Z ≠ ⊤) : Z.comap h ≠ ⊤ :=
  hbc.comap_ne_top _ _ h Z hZ

theorem coSupport_withBoundary (hbc : BaseChangeFacts.{u}) (T : MarkedTriple.{u}) (hV : T.Valid)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.structMap = q) (E' : List Y.IdealSheafData)
    (m : ℕ) :
    coSupport ((T.pullbackAlong Y q h).withBoundary E').ideal m = ⇑h ⁻¹' coSupport T.ideal m :=
  hbc.coSupport_comap T hV Y q h hq m

theorem lowerIdealTop_withBoundary (T : MarkedTriple.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) (E' : List Y.IdealSheafData) :
    lowerIdealTop ((T.pullbackAlong Y q h).withBoundary E') = (lowerIdealTop T).comap h := by
  have h1 : ((T.pullbackAlong Y q h).withBoundary E').ideal = (T.pullbackAlong Y q h).ideal :=
    MarkedTriple.withBoundary_ideal (T.pullbackAlong Y q h) E'
  have h2 : (T.pullbackAlong Y q h).ideal = T.ideal.comap h :=
    MarkedTriple.pullbackAlong_ideal T Y q h
  simp [lowerIdealTop, h1, h2]
  exact AlgebraicGeometry.Scheme.IdealSheafData.comap_id ..

private theorem take_eraseIdx_self {α : Type*} (l : List α) (j : ℕ) (hj : j < l.length) :
    List.take (l.length - 1) (l.eraseIdx j) = l.eraseIdx j := by
  refine List.take_of_length_le ?_
  have h2 := List.length_eraseIdx_add_one hj
  omega

theorem boundaryEquiv_lowerBdryTop (T : MarkedTriple.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    (E' : List Y.IdealSheafData)
    (hBE : MarkedTriple.BoundaryEquiv (T.pullbackAlong Y q h).boundary E')
    (htake : List.take (j + 1) E' = List.take (j + 1) (T.pullbackAlong Y q h).boundary)
    (hjE : j < E'.length) :
    MarkedTriple.BoundaryEquiv
      (List.take (E'.length - 1)
        ((lowerBdryTop ((T.pullbackAlong Y q h).withBoundary E')).eraseIdx j))
      (List.map (fun D => D.comap h)
        (List.take (T.boundary.length - 1) ((lowerBdryTop T).eraseIdx j))) := by
  have hpb : List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary
      = ((T.pullbackAlong Y q h).boundary : List Y.IdealSheafData) :=
    (MarkedTriple.pullbackAlong_boundary T Y q h).symm
  have hBE' : MarkedTriple.BoundaryEquiv
      (List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary) E' :=
    (MarkedTriple.boundaryEquiv_iff _ _).2
      ((congrArg (fun l : List Y.IdealSheafData => MarkedTriple.nontrivialPart l) hpb).trans
        ((MarkedTriple.boundaryEquiv_iff _ _).1 hBE))
  have htake' : List.take (j + 1) E'
      = List.take (j + 1) (List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary) :=
    htake.trans (congrArg (fun l : List Y.IdealSheafData => List.take (j + 1) l) hpb.symm)
  have hmid : MarkedTriple.nontrivialPart (E'.eraseIdx j)
      = MarkedTriple.nontrivialPart
        ((List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary).eraseIdx j) :=
    (MarkedTriple.boundaryEquiv_iff _ _).1 (hBE'.symm.eraseIdx j htake')
  have hmap : (List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary).eraseIdx j
      = List.map (fun D : T.scheme.IdealSheafData => D.comap h) (T.boundary.eraseIdx j) :=
    List.eraseIdx_map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary j
  have hA0 : ((lowerBdryTop ((T.pullbackAlong Y q h).withBoundary E')) : List Y.IdealSheafData)
      = E' :=
    (lowerBdryTop_eq ((T.pullbackAlong Y q h).withBoundary E')).trans
      (MarkedTriple.withBoundary_boundary (T.pullbackAlong Y q h) E')
  have hLeq : List.take (E'.length - 1)
        (((lowerBdryTop ((T.pullbackAlong Y q h).withBoundary E')) :
          List Y.IdealSheafData).eraseIdx j)
      = E'.eraseIdx j :=
    (congrArg (fun l : List Y.IdealSheafData =>
        List.take (E'.length - 1) (l.eraseIdx j)) hA0).trans
      (take_eraseIdx_self E' j hjE)
  have hCeq : List.take (T.boundary.length - 1) ((lowerBdryTop T).eraseIdx j)
      = T.boundary.eraseIdx j :=
    (congrArg (fun l : List T.scheme.IdealSheafData =>
        List.take (T.boundary.length - 1) (l.eraseIdx j)) (lowerBdryTop_eq T)).trans
      (take_eraseIdx_self T.boundary j hj)
  exact (MarkedTriple.boundaryEquiv_iff _ _).2
    (((congrArg (fun l : List Y.IdealSheafData => MarkedTriple.nontrivialPart l) hLeq).trans
        (hmid.trans
          (congrArg (fun l : List Y.IdealSheafData => MarkedTriple.nontrivialPart l) hmap))).trans
      (congrArg (fun l : List T.scheme.IdealSheafData =>
          MarkedTriple.nontrivialPart
            (List.map (fun D : T.scheme.IdealSheafData => D.comap h) l)) hCeq.symm))

theorem preIdeal_withBoundary_comap (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hfacts : DivisorRedStepFacts hres blowupOfNoetherianIsNoetherian) (j : ℕ)
    (T : MarkedTriple.{u}) (hV : T.Valid) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h]
    (hq : h ≫ T.structMap = q) (E' : List Y.IdealSheafData)
    (htake : List.take (j + 1) E' = List.take (j + 1) (T.pullbackAlong Y q h).boundary)
    (hV' : (T.pullbackAlong Y q h).Valid) (hj : j < T.boundary.length) (hjE : j < E'.length)
    (hj' : j < (T.pullbackAlong Y q h).boundary.length) :
    preIdeal ((T.pullbackAlong Y q h).withBoundary E') j hjE = (preIdeal T j hj).comap h :=
  (preIdeal_withBoundary T j Y q h E' hjE hj' htake).trans
    (hfacts.preIdeal_pullbackAlong T hV Y q h hq hV' j hj hj')

theorem isBlowup_id_comap_preIdeal (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hfacts : DivisorRedStepFacts hres blowupOfNoetherianIsNoetherian) (j : ℕ)
    (T : MarkedTriple.{u}) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base))
    (h : Y ⟶ T.scheme) (E' : List Y.IdealSheafData)
    (hV' : ((T.pullbackAlong Y q h).withBoundary E').Valid) (hj : j < T.boundary.length)
    (hjE : j < E'.length)
    (heq : preIdeal ((T.pullbackAlong Y q h).withBoundary E') j hjE = (preIdeal T j hj).comap h) :
    IsBlowup (𝟙 Y) ((preIdeal T j hj).comap h) := by
  rw [← heq]
  exact hfacts.isBlowup_id_preIdeal _ hV' j hjE

private theorem heq_toBlowupSeq_of_eq (L : Principalization.{u}) {S₁ S₂ : MarkedTriple.{u}}
    (hS : S₁ = S₂) : HEq (L S₁).toBlowupSeq (L S₂).toBlowupSeq := by
  cases hS
  exact HEq.refl _

private theorem isStrictPullbackSeq_of_heq {X' X : Scheme.{u}} (φ : X' ⟶ X) (B : BlowupSeq X)
    {B₁ B₂ : BlowupSeq X'} (hB : HEq B₁ B₂) (h : IsStrictPullbackSeq φ B₁ B) :
    IsStrictPullbackSeq φ B₂ B := by
  have hB' : B₁ = B₂ := eq_of_heq hB
  rw [← hB']
  exact h

theorem isStrictPullbackSeq_lowerTop (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hfacts : DivisorRedStepFacts hres blowupOfNoetherianIsNoetherian) (n : ℕ)
    (L O : Principalization.{u}) (hL : IsMaxOrderRedSpec (fun d => d < n) L O) (j : ℕ)
    (hbc : BaseChangeFacts.{u}) (T : MarkedTriple.{u}) (hV : T.Valid) (hdim : T.dim ≤ n)
    (hO : T.OrderBounded) (hDB : T.DBalanced hV.locallyOfFiniteType)
    (hj : j < T.boundary.length) (hcs : (coSupport T.ideal T.mult).Nonempty) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h]
    [AlgebraicGeometry.Surjective h] (hq : h ≫ T.structMap = q) (E' : List Y.IdealSheafData)
    (hBE : MarkedTriple.BoundaryEquiv (T.pullbackAlong Y q h).boundary E')
    (htake : List.take (j + 1) E' = List.take (j + 1) (T.pullbackAlong Y q h).boundary)
    (hV' : ((T.pullbackAlong Y q h).withBoundary E').Valid)
    (hdim' : ((T.pullbackAlong Y q h).withBoundary E').dim ≤ n)
    (hO' : ((T.pullbackAlong Y q h).withBoundary E').OrderBounded)
    (hDB' : ((T.pullbackAlong Y q h).withBoundary E').DBalanced hV'.locallyOfFiniteType)
    (hjE : j < E'.length)
    (hcs' : (coSupport ((T.pullbackAlong Y q h).withBoundary E').ideal T.mult).Nonempty)
    (hZ : preIdeal T j hj = ⊤)
    (hZ' : preIdeal ((T.pullbackAlong Y q h).withBoundary E') j hjE = ⊤) :
    IsStrictPullbackSeq
      (lowerBaseChange T j hj (lowerIdealTop T) (lowerBdryTop T) Y h (E'.get ⟨j, hjE⟩)
        (get_eq_comap T j hj Y q h E' hjE htake))
      (L (lowerTop ((T.pullbackAlong Y q h).withBoundary E') j hjE)).toBlowupSeq
      (L (lowerTop T j hj)).toBlowupSeq := by
  have hD : E'.get ⟨j, hjE⟩ = (T.boundary.get ⟨j, hj⟩).comap h :=
    get_eq_comap T j hj Y q h E' hjE htake
  have hpb : IsPullback
      (lowerBaseChange T j hj (lowerIdealTop T) (lowerBdryTop T) Y h (E'.get ⟨j, hjE⟩) hD)
      (E'.get ⟨j, hjE⟩).subschemeι (T.boundary.get ⟨j, hj⟩).subschemeι h :=
    isPullback_lowerBaseChange hbc T j hj (lowerIdealTop T) (lowerBdryTop T) Y h
      (E'.get ⟨j, hjE⟩) hD
  have hsm : AlgebraicGeometry.Smooth
      (lowerBaseChange T j hj (lowerIdealTop T) (lowerBdryTop T) Y h (E'.get ⟨j, hjE⟩) hD) :=
    hbc.smooth_of_isPullback T.scheme Y (T.boundary.get ⟨j, hj⟩).subscheme
      (E'.get ⟨j, hjE⟩).subscheme (T.boundary.get ⟨j, hj⟩).subschemeι
      (E'.get ⟨j, hjE⟩).subschemeι h
      (lowerBaseChange T j hj (lowerIdealTop T) (lowerBdryTop T) Y h (E'.get ⟨j, hjE⟩) hD)
      hpb.flip inferInstance
  have hsj : AlgebraicGeometry.Surjective
      (lowerBaseChange T j hj (lowerIdealTop T) (lowerBdryTop T) Y h (E'.get ⟨j, hjE⟩) hD) :=
    surjective_of_isPullback (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, hjE⟩).subschemeι h
      (lowerBaseChange T j hj (lowerIdealTop T) (lowerBdryTop T) Y h (E'.get ⟨j, hjE⟩) hD)
      hpb.flip
  have hq₀ : (lowerBaseChange T j hj (lowerIdealTop T) (lowerBdryTop T) Y h
        (E'.get ⟨j, hjE⟩) hD) ≫ (lowerTop T j hj).structMap
      = (E'.get ⟨j, hjE⟩).subschemeι ≫ q := by
    have key : inducedHom h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, hjE⟩) hD ≫
        ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structMap)
          = (E'.get ⟨j, hjE⟩).subschemeι ≫ q := by
      rw [← Category.assoc, inducedHom_comp, Category.assoc, hq]
    exact key
  have hideal : ((lowerTop T j hj).ideal).comap
        (lowerBaseChange T j hj (lowerIdealTop T) (lowerBdryTop T) Y h (E'.get ⟨j, hjE⟩) hD)
      = (lowerIdealTop ((T.pullbackAlong Y q h).withBoundary E')).comap
          (E'.get ⟨j, hjE⟩).subschemeι := by
    rw [lowerIdealTop_withBoundary T Y q h E']
    exact comap_inducedHom h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, hjE⟩) hD (lowerIdealTop T)
  have hTriple : ((lowerTop T j hj).pullbackAlong (E'.get ⟨j, hjE⟩).subscheme
        ((E'.get ⟨j, hjE⟩).subschemeι ≫ q)
        (lowerBaseChange T j hj (lowerIdealTop T) (lowerBdryTop T) Y h
          (E'.get ⟨j, hjE⟩) hD)).withBoundary
        ((lowerTop ((T.pullbackAlong Y q h).withBoundary E') j hjE).boundary)
      = lowerTop ((T.pullbackAlong Y q h).withBoundary E') j hjE :=
    congrArg
      (fun J => T.subst (E'.get ⟨j, hjE⟩).subscheme ((E'.get ⟨j, hjE⟩).subschemeι ≫ q) J
        ((lowerTop ((T.pullbackAlong Y q h).withBoundary E') j hjE).boundary)) hideal
  have hBE₀ : MarkedTriple.BoundaryEquiv
      (((lowerTop T j hj).pullbackAlong (E'.get ⟨j, hjE⟩).subscheme
          ((E'.get ⟨j, hjE⟩).subschemeι ≫ q)
          (lowerBaseChange T j hj (lowerIdealTop T) (lowerBdryTop T) Y h
            (E'.get ⟨j, hjE⟩) hD)).boundary)
      ((lowerTop ((T.pullbackAlong Y q h).withBoundary E') j hjE).boundary) := by
    rw [MarkedTriple.pullbackAlong_boundary]
    exact (boundaryEquiv_comap_subschemeι h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, hjE⟩) hD
      (List.take (T.boundary.length - 1) ((lowerBdryTop T).eraseIdx j))
      (List.take (E'.length - 1)
        ((lowerBdryTop ((T.pullbackAlong Y q h).withBoundary E')).eraseIdx j))
      (boundaryEquiv_lowerBdryTop T j hj Y q h E' hBE htake hjE)).symm
  have hValid₀ : (((lowerTop T j hj).pullbackAlong (E'.get ⟨j, hjE⟩).subscheme
        ((E'.get ⟨j, hjE⟩).subschemeι ≫ q)
        (lowerBaseChange T j hj (lowerIdealTop T) (lowerBdryTop T) Y h
          (E'.get ⟨j, hjE⟩) hD)).withBoundary
        ((lowerTop ((T.pullbackAlong Y q h).withBoundary E') j hjE).boundary)).Valid := by
    rw [hTriple]
    exact hfacts.valid_lowerTop ((T.pullbackAlong Y q h).withBoundary E') hV' hO' hDB' j hjE hZ'
  have hdim₀ : (((lowerTop T j hj).pullbackAlong (E'.get ⟨j, hjE⟩).subscheme
        ((E'.get ⟨j, hjE⟩).subschemeι ≫ q)
        (lowerBaseChange T j hj (lowerIdealTop T) (lowerBdryTop T) Y h
          (E'.get ⟨j, hjE⟩) hD)).withBoundary
        ((lowerTop ((T.pullbackAlong Y q h).withBoundary E') j hjE).boundary)).dim < n := by
    rw [hTriple]
    exact lt_of_lt_of_le
      (hfacts.lowerTriple_dim_lt ((T.pullbackAlong Y q h).withBoundary E') hV' hcs' j hjE
        (lowerIdealTop ((T.pullbackAlong Y q h).withBoundary E'))
        (lowerBdryTop ((T.pullbackAlong Y q h).withBoundary E'))) hdim'
  have hmain := hL.smooth_pullback_strict (lowerTop T j hj)
    (hfacts.valid_lowerTop T hV hO hDB j hj hZ)
    (lt_of_lt_of_le (hfacts.lowerTriple_dim_lt T hV hcs j hj (lowerIdealTop T) (lowerBdryTop T))
      hdim)
    (E'.get ⟨j, hjE⟩).subscheme ((E'.get ⟨j, hjE⟩).subschemeι ≫ q)
    (lowerBaseChange T j hj (lowerIdealTop T) (lowerBdryTop T) Y h (E'.get ⟨j, hjE⟩) hD)
    hq₀ ((lowerTop ((T.pullbackAlong Y q h).withBoundary E') j hjE).boundary) hBE₀ hValid₀ hdim₀
  exact isStrictPullbackSeq_of_heq _ _ (heq_toBlowupSeq_of_eq L hTriple) hmain

theorem isStrictPullbackSeq_lowerPre (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hfacts : DivisorRedStepFacts hres blowupOfNoetherianIsNoetherian) (n : ℕ)
    (L O : Principalization.{u}) (hL : IsMaxOrderRedSpec (fun d => d < n) L O) (j : ℕ)
    (hbc : BaseChangeFacts.{u}) (T : MarkedTriple.{u}) (hV : T.Valid) (hdim : T.dim ≤ n)
    (hO : T.OrderBounded) (hDB : T.DBalanced hV.locallyOfFiniteType)
    (hj : j < T.boundary.length) (hcs : (coSupport T.ideal T.mult).Nonempty) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h]
    [AlgebraicGeometry.Surjective h] (hq : h ≫ T.structMap = q) (E' : List Y.IdealSheafData)
    (hBE : MarkedTriple.BoundaryEquiv (T.pullbackAlong Y q h).boundary E')
    (htake : List.take (j + 1) E' = List.take (j + 1) (T.pullbackAlong Y q h).boundary)
    (hV' : ((T.pullbackAlong Y q h).withBoundary E').Valid)
    (hdim' : ((T.pullbackAlong Y q h).withBoundary E').dim ≤ n)
    (hO' : ((T.pullbackAlong Y q h).withBoundary E').OrderBounded)
    (hDB' : ((T.pullbackAlong Y q h).withBoundary E').DBalanced hV'.locallyOfFiniteType)
    (hjE : j < E'.length)
    (hcs' : (coSupport ((T.pullbackAlong Y q h).withBoundary E').ideal T.mult).Nonempty)
    (hZ : preIdeal T j hj ≠ ⊤)
    (hZ' : preIdeal ((T.pullbackAlong Y q h).withBoundary E') j hjE =
      (preIdeal T j hj).comap h) :
    IsStrictPullbackSeq
      (lowerBaseChange T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) Y h (E'.get ⟨j, hjE⟩)
        (get_eq_comap T j hj Y q h E' hjE htake))
      (L (lowerPre ((T.pullbackAlong Y q h).withBoundary E') j hjE)).toBlowupSeq
      (L (lowerPre T j hj)).toBlowupSeq := by
  have hD : E'.get ⟨j, hjE⟩ = (T.boundary.get ⟨j, hj⟩).comap h :=
    get_eq_comap T j hj Y q h E' hjE htake
  have hZ'ne : preIdeal ((T.pullbackAlong Y q h).withBoundary E') j hjE ≠ ⊤ := by
    rw [hZ']
    exact comap_ne_top_of_surjective hbc h (preIdeal T j hj) hZ
  have hpb : IsPullback
      (lowerBaseChange T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) Y h
        (E'.get ⟨j, hjE⟩) hD)
      (E'.get ⟨j, hjE⟩).subschemeι (T.boundary.get ⟨j, hj⟩).subschemeι h :=
    isPullback_lowerBaseChange hbc T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) Y h
      (E'.get ⟨j, hjE⟩) hD
  have hsm : AlgebraicGeometry.Smooth
      (lowerBaseChange T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) Y h
        (E'.get ⟨j, hjE⟩) hD) :=
    hbc.smooth_of_isPullback T.scheme Y (T.boundary.get ⟨j, hj⟩).subscheme
      (E'.get ⟨j, hjE⟩).subscheme (T.boundary.get ⟨j, hj⟩).subschemeι
      (E'.get ⟨j, hjE⟩).subschemeι h
      (lowerBaseChange T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) Y h
        (E'.get ⟨j, hjE⟩) hD)
      hpb.flip inferInstance
  have hsj : AlgebraicGeometry.Surjective
      (lowerBaseChange T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) Y h
        (E'.get ⟨j, hjE⟩) hD) :=
    surjective_of_isPullback (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, hjE⟩).subschemeι h
      (lowerBaseChange T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) Y h
        (E'.get ⟨j, hjE⟩) hD)
      hpb.flip
  have hq₀ : (lowerBaseChange T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) Y h
        (E'.get ⟨j, hjE⟩) hD) ≫ (lowerPre T j hj).structMap
      = (E'.get ⟨j, hjE⟩).subschemeι ≫ q := by
    have key : inducedHom h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, hjE⟩) hD ≫
        ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structMap)
          = (E'.get ⟨j, hjE⟩).subschemeι ≫ q := by
      rw [← Category.assoc, inducedHom_comp, Category.assoc, hq]
    exact key
  have hideal : ((lowerPre T j hj).ideal).comap
        (lowerBaseChange T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) Y h
          (E'.get ⟨j, hjE⟩) hD)
      = (lowerIdealPre ((T.pullbackAlong Y q h).withBoundary E') j hjE).comap
          (E'.get ⟨j, hjE⟩).subschemeι := by
    rw [hbc.lowerIdealPre_comap T hV Y q h hq E' hBE j hj hjE htake hV' hO hZ']
    exact comap_inducedHom h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, hjE⟩) hD (lowerIdealPre T j hj)
  have hTriple : ((lowerPre T j hj).pullbackAlong (E'.get ⟨j, hjE⟩).subscheme
        ((E'.get ⟨j, hjE⟩).subschemeι ≫ q)
        (lowerBaseChange T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) Y h
          (E'.get ⟨j, hjE⟩) hD)).withBoundary
        ((lowerPre ((T.pullbackAlong Y q h).withBoundary E') j hjE).boundary)
      = lowerPre ((T.pullbackAlong Y q h).withBoundary E') j hjE :=
    congrArg
      (fun J => T.subst (E'.get ⟨j, hjE⟩).subscheme ((E'.get ⟨j, hjE⟩).subschemeι ≫ q) J
        ((lowerPre ((T.pullbackAlong Y q h).withBoundary E') j hjE).boundary)) hideal
  have hBE₀ : MarkedTriple.BoundaryEquiv
      (((lowerPre T j hj).pullbackAlong (E'.get ⟨j, hjE⟩).subscheme
          ((E'.get ⟨j, hjE⟩).subschemeι ≫ q)
          (lowerBaseChange T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) Y h
            (E'.get ⟨j, hjE⟩) hD)).boundary)
      ((lowerPre ((T.pullbackAlong Y q h).withBoundary E') j hjE).boundary) := by
    rw [MarkedTriple.pullbackAlong_boundary]
    exact (boundaryEquiv_comap_subschemeι h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, hjE⟩) hD
      (List.take (T.boundary.length - 1) ((lowerBdryPre T j hj).eraseIdx j))
      (List.take (E'.length - 1)
        ((lowerBdryPre ((T.pullbackAlong Y q h).withBoundary E') j hjE).eraseIdx j))
      (hbc.lowerBdryPre_boundaryEquiv T hV Y q h hq E' hBE j hj hjE htake hV' hO hZ')).symm
  have hValid₀ : (((lowerPre T j hj).pullbackAlong (E'.get ⟨j, hjE⟩).subscheme
        ((E'.get ⟨j, hjE⟩).subschemeι ≫ q)
        (lowerBaseChange T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) Y h
          (E'.get ⟨j, hjE⟩) hD)).withBoundary
        ((lowerPre ((T.pullbackAlong Y q h).withBoundary E') j hjE).boundary)).Valid := by
    rw [hTriple]
    exact hfacts.valid_lowerPre ((T.pullbackAlong Y q h).withBoundary E') hV' hO' hDB' j hjE hZ'ne
  have hdim₀ : (((lowerPre T j hj).pullbackAlong (E'.get ⟨j, hjE⟩).subscheme
        ((E'.get ⟨j, hjE⟩).subschemeι ≫ q)
        (lowerBaseChange T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) Y h
          (E'.get ⟨j, hjE⟩) hD)).withBoundary
        ((lowerPre ((T.pullbackAlong Y q h).withBoundary E') j hjE).boundary)).dim < n := by
    rw [hTriple]
    exact lt_of_lt_of_le
      (hfacts.lowerTriple_dim_lt ((T.pullbackAlong Y q h).withBoundary E') hV' hcs' j hjE
        (lowerIdealPre ((T.pullbackAlong Y q h).withBoundary E') j hjE)
        (lowerBdryPre ((T.pullbackAlong Y q h).withBoundary E') j hjE)) hdim'
  have hmain := hL.smooth_pullback_strict (lowerPre T j hj)
    (hfacts.valid_lowerPre T hV hO hDB j hj hZ)
    (lt_of_lt_of_le
      (hfacts.lowerTriple_dim_lt T hV hcs j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj))
      hdim)
    (E'.get ⟨j, hjE⟩).subscheme ((E'.get ⟨j, hjE⟩).subschemeι ≫ q)
    (lowerBaseChange T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) Y h (E'.get ⟨j, hjE⟩) hD)
    hq₀ ((lowerPre ((T.pullbackAlong Y q h).withBoundary E') j hjE).boundary) hBE₀ hValid₀ hdim₀
  exact isStrictPullbackSeq_of_heq _ _ (heq_toBlowupSeq_of_eq L hTriple) hmain

end DivisorRedStep

end Hironaka

end
