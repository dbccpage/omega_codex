import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Position
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Pole.Rows
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Pole.Edge
open scoped Matrix
noncomputable section
namespace ArtinAllFields.EF.MC
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk ArtinSoluble.CA IsLocalRing
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K]
  {ι σ Λ G : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [CommRing Λ] [IsCNL Λ] [PComplete p Λ]
  [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (t : Bool) (j : Unr p →+* Λ) (E : Edge p G) (π : K.fixingSubgroup →ₜ* G)
  (V : MatRep K.fixingSubgroup ι Λ)

def locTw : MatRep K.fixingSubgroup ι (Iwasawa Λ G) := (V.base _).twist ((Iwasawa.univChar Λ G).comp π.toMonoidHom)

structure IsFarPos (c : σ → Form K.fixingSubgroup ι (E.𝔸 Λ)) : Prop where
  edge : AtEdge (algebraMap _ (E.𝔸 Λ)) (locTw π V)
  isPos : IsPos t ((algebraMap Λ _).comp j) (algebraMap _ (E.𝔸 Λ)) (locTw π V) c
  isOver : ∀ i a, (c i a).IsOver
  far : ∀ (C R : Type) [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] [NormedCommRing R]
    [Algebra (Unr p) R] [Coef p R] [NormedAlgebra C R] [NormOneClass R] (ζ : Roots p C) (e : Λ →+* R), IsPoint e →
    e.comp j = algebraMap _ _ → E.Far fun n (δ : Chars G C) =>
      let r g := ((E.θ ζ n * δ) (π g) : C) • (V g).map e
      let v (z : K.fixingSubgroup → ι → R) (i : σ) : R := (c i).sum fun a x => E.val e x (E.θ ζ n * δ) * z a.1 a.2
      Set.SurjOn v (Blk.cocycles r) .univ ∧ ∀ ρ : ContinuousWeilRep K R ι, (∀ w, r (weilToGalois w) = ρ w) →
        Cut ρ 0 ∧ ∀ z ∈ Blk.cocycles r, ofGal ρ z ∈ pos ρ 0 t ↔ v z = 0

open scoped CohomologyPosition.EdgeBoundaryRing
open CohomologyPosition.GeneratorProjection (cm tab) in
variable (σ) in
theorem exists_farPos (hp : p ≠ 2) (hD : E.D = ⊤) (l : IsLocal E (onUnits π)) (hV : V.Cont Λ)
    (one : ∀ g i k, (V g - 1) i k ∈ maximalIdeal Λ) (e : 2 * Fintype.card σ = Module.finrank ℚ_[p] K * Fintype.card ι) :
    ∃ c : σ → _, IsFarPos t j E π V c := by
  have := CohomologyPosition.EdgeBoundaryRing.isCompleteNoetherianLocal_boundaryRing Λ hD
  obtain ⟨P, h⟩ := CohomologyPosition.EdgeBoundaryRing.atEdge (r := locTw π V) hD hp l hV one fun _ _ _ => rfl
  obtain ⟨γ, u⟩ := CohomologyPosition.exists_det h
  have D : CohomologyPosition.GeneratorProjection.Data _ _ _ := ⟨(CohomologyPosition.nonempty_gens hp h).some, hp, h.cont, h.char, P.unit hp h, P, γ, u⟩
  obtain ⟨k, g⟩ := (D.good ((algebraMap Λ _).comp j) h).exists
  obtain ⟨x, o, B, cl⟩ := CohomologyPosition.EdgeBoundaryRing.exists_banachPoint_isOverconvergentSubring hD ((algebraMap Λ (Iwasawa Λ G)).comp j) (l.gen_ne) k
  replace g := g x cl
  choose q d using fun l => g.exists_dec t (z := D.Y x.e l) (CohomologyPosition.GeneratorProjection.Data.cm_mem _ _)
  have s : D.Sol t ((algebraMap Λ _).comp j) fun l => cm o (q l) := ⟨h, fun n X => by
    obtain ⟨φ, c, e, k⟩ := X.into ((CohomologyPosition.GeneratorProjection.red n).comp o) (fun a => congrArg (CohomologyPosition.GeneratorProjection.red n) (B.eq a)) (by rw [← RingHom.comap_ker, Ideal.mk_ker, CohomologyPosition.EdgeBoundaryRing.max_eq Λ hD]; exact B.rat n)
    exact ⟨_, fun l => (d l).map c e, fun _ _ _ => k _⟩⟩
  obtain ⟨n, hn, ex⟩ := s.exists_isPivotMinor
  obtain ⟨a, m, pv⟩ := ex σ (by omega)
  have ps := s.isPos pv
  replace pv : CohomologyPosition.IsPivotMinor ((tab q).map o) a m := pv
  refine ⟨fun i => (D.form x.e (tab q (a i))).map o, h, by simp only [D.map_form, show o.comp x.e = _ from RingHom.ext B.eq]; exact ps, fun _ _ => B.isOver _, ?_⟩
  intro C R _ _ _ _ _ _ _ _ _ ζ e pt hj
  refine ((B.far hp l ζ pt hj (b := ((tab q).submatrix a m).det) (by rw [o.map_det]; exact pv.unit)).and
    (l.cut hp ζ (.comp ⟨V.map e, continuous_matrix fun i k => CohomologyPosition.GeneratorProjection.cont pt (hV i k) .id⟩ weilToGalois))).mono ?_
  rintro n δ ev ⟨⟨φ, c, pt, unr, sc, un, ctr, val, eq⟩, cut⟩
  let _ := NormOneClass.nontrivial (G := R)
  obtain ⟨onto, ker⟩ := CohomologyPosition.GeneratorProjection.far (y := ⟨R, φ.comp x.e, pt, unr, sc⟩) g d φ c (fun _ => rfl) (pv.transfer B.inj φ un) ev ctr
    (s := fun g => ((E.θ ζ n * δ) (π g) : C) • (V g).map e) (funext fun g => Matrix.ext fun i k => eq (π g) (V g i k))
    fun ρ h => cut ρ fun w => by rw [Blk.onUnits_recip]; exact (h w).symm
  have (c : Form K.fixingSubgroup ι x.R) (z : K.fixingSubgroup → ι → R) :
      ((c.map o).sum fun a x => E.val e x (E.θ ζ n * δ) * z a.1 a.2) = (c.map φ).val z := by
    rw [Form.val, Form.map, Form.map, Finsupp.sum_mapRange_index fun _ => by rw [← map_zero o, val, map_zero, zero_mul], Finsupp.sum_mapRange_index (by simp)]
    simp only [val]
  simp only [this]; exact ⟨onto, ker⟩

end ArtinAllFields.EF.MC
