import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.HalvesDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.RankOneLaplace
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂ ArtinAllFields.EF.MC ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open ArtinAllFields.EF.An (HolOn IsPt)
open ArtinAllFields.EF.LocalAtP (OfType IsOrd V2)
open scoped ArtinAllFields.EF.An
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {R : Type} [CommRing R] [IsCNL R] [PComplete p R] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}
variable [Algebra (Z2 p) R] {M : Loc.Model 𝔈 u.K}

theorem form_on_map {G ι Λ A A' : Type} [CommRing Λ] [CommRing A] [CommRing A'] [Fintype ι] [DecidableEq ι] [Group G]
    [TopologicalSpace G] (φ : A →+* A') (f : Λ →+* A) (r : MatRep G ι Λ) (c : Form G ι A) (y : contCocycles Λ r.lin ∅) :
    (c.map φ).on (φ.comp f) r y = φ (c.on f r y) := by
  simp only [Form.on, Form.val, Form.map]
  rw [Finsupp.sum_mapRange_index (by intro a; simp), map_finsuppSum]
  simp [map_mul]

section
variable {G Λ Cc A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ]
  [PComplete p Λ] [NormedField Cc] [NormedAlgebra ℚ_[p] Cc] [IsUltrametricDist Cc] [NormedCommRing A] [NormedAlgebra Cc A]
  [CompleteSpace A] [IsUltrametricDist A]

omit [Fact (7 ≤ p)] [IsFiniteZpModule p G] [IsNoetherianRing Λ] [PComplete p Λ] in
theorem isOver_prod' {Eg : Edge p G} {α : Type} (s : Finset α) {x : α → Edge.𝔸 Λ Eg} (h : ∀ i ∈ s, (x i).IsOver) :
    (∏ i ∈ s, x i).IsOver := by
  refine Finset.prod_induction x (fun y => Bdry.IsOver y) (fun a b ha hb => ha.mul hb) ?_ h
  simpa using Bdry.isOver_algebraMap (I := Edge.I Λ Eg) (T := Edge.T Λ Eg) (1 : Iwasawa Λ G)

omit [Fact (7 ≤ p)] [IsFiniteZpModule p G] [IsNoetherianRing Λ] [PComplete p Λ] in
theorem isOver_sum' {Eg : Edge p G} {α : Type} (s : Finset α) {x : α → Edge.𝔸 Λ Eg} (h : ∀ i ∈ s, (x i).IsOver) :
    (∑ i ∈ s, x i).IsOver := by
  refine Finset.sum_induction x (fun y => Bdry.IsOver y) (fun a b ha hb => ha.add hb) ?_ h
  simpa using Bdry.isOver_algebraMap (I := Edge.I Λ Eg) (T := Edge.T Λ Eg) (0 : Iwasawa Λ G)

omit [Fact (7 ≤ p)] [IsFiniteZpModule p G] [IsNoetherianRing Λ] [PComplete p Λ] in
theorem isOver_intCast' {Eg : Edge p G} (n : ℤ) : ((n : Edge.𝔸 Λ Eg)).IsOver := by
  simpa using Bdry.isOver_algebraMap (I := Edge.I Λ Eg) (T := Edge.T Λ Eg) (n : Iwasawa Λ G)

omit [Fact (7 ≤ p)] in
theorem edge_val_det {Eg : Edge p G} {ι : Λ →+* A} (hι : IsPoint ι) {n : ℕ} (P : Matrix (Fin n) (Fin n) (Edge.𝔸 Λ Eg))
    (hP : ∀ i k, (P i k).IsOver) :
    ∀ᶠ χ in Edge.near Cc Eg, Eg.val ι P.det χ = (Matrix.of fun i k => Eg.val ι (P i k) χ).det := by
  have hpr : ∀ σ : Equiv.Perm (Fin n), (∏ i, P (σ i) i).IsOver := fun σ => isOver_prod' _ fun i _ => hP _ _
  have h1 := Eg.val_sum (C := Cc) hι Finset.univ (x := fun σ : Equiv.Perm (Fin n) => ((Equiv.Perm.sign σ : ℤ) : Edge.𝔸 Λ Eg) * ∏ i, P (σ i) i)
    (fun σ _ => (isOver_intCast' _).mul (hpr σ))
  have h2 : ∀ᶠ χ in Edge.near Cc Eg, ∀ σ : Equiv.Perm (Fin n), Eg.val ι (((Equiv.Perm.sign σ : ℤ) : Edge.𝔸 Λ Eg) * ∏ i, P (σ i) i) χ =
      Eg.val ι ((Equiv.Perm.sign σ : ℤ) : Edge.𝔸 Λ Eg) χ * Eg.val ι (∏ i, P (σ i) i) χ :=
    eventually_all.2 fun σ => Eg.val_mul hι (isOver_intCast' _) (hpr σ)
  have h3 : ∀ᶠ χ in Edge.near Cc Eg, ∀ σ : Equiv.Perm (Fin n), Eg.val ι (∏ i, P (σ i) i) χ = ∏ i, Eg.val ι (P (σ i) i) χ :=
    eventually_all.2 fun σ => Eg.val_prod hι Finset.univ fun i _ => hP _ _
  filter_upwards [h1, h2, h3, Eg.val_algebraMap (C := Cc) hι] with χ e1 e2 e3 e4
  rw [Matrix.det_apply', Matrix.det_apply', e1]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [e2, e3]
  congr 1
  have : ((Equiv.Perm.sign σ : ℤ) : Edge.𝔸 Λ Eg) = algebraMap (Iwasawa Λ G) (Edge.𝔸 Λ Eg) ((Equiv.Perm.sign σ : ℤ) : Iwasawa Λ G) := by simp
  rw [this, e4]
  exact map_intCast (hι.evHom χ) _
end

end ArtinAllFieldsProofs.RankOneLaplace
