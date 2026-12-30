import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.RetractionZeroLocus
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂ ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing ArtinAllFields.EF.MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open ArtinAllFields.EF.An (HolOn IsPt)
open ArtinAllFields.EF.LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {m : Emb p u.K → ℤ} {R ν : Type} [CommRing R] [IsCNL R] [PComplete p R] [Fintype ν] [DecidableEq ν] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}
open scoped ArtinAllFields.EF.An
variable {x : MatRep F.G ν R} {A : Type} [CommRing A] {f : Iwasawa (𝕆 R) 𝒯.G →+* A} {c : Half u × ν → Form u.K.fixingSubgroup ν A}

theorem span_map {A k : Type} [CommRing A] [Field k] {g : R →+* A} {y : A}
    (irr : ∀ a, y • a ∈ Submodule.span A (Set.range (x.map g))) (a : A →+* k) (hy : a y ≠ 0) :
    Submodule.span k (Set.range (x.map (a.comp g))) = ⊤ := by
  rw [eq_top_iff]
  intro M _
  rw [Matrix.matrix_eq_sum_single M]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  have key : ∀ N ∈ Submodule.span A (Set.range (x.map g)),
      a.mapMatrix N ∈ Submodule.span k (Set.range (x.map (a.comp g))) := by
    intro N hN
    induction hN using Submodule.span_induction with
    | mem N hN =>
      obtain ⟨σ, rfl⟩ := hN
      exact Submodule.subset_span ⟨σ, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add N N' _ _ h h' => rw [map_add]; exact Submodule.add_mem _ h h'
    | smul r N _ h =>
      have e : a.mapMatrix (r • N) = a r • a.mapMatrix N := by ext i j; simp
      rw [e]; exact Submodule.smul_mem _ _ h
  have h := Submodule.smul_mem _ (M i j * (a y)⁻¹) (key _ (irr (Matrix.single i j 1)))
  have e : (M i j * (a y)⁻¹) • a.mapMatrix (y • Matrix.single i j (1 : A))
      = Matrix.single i j (M i j) := by
    ext i' j'
    by_cases hij : i = i' ∧ j = j' <;> simp [hij, hy]
  rwa [e] at h
end ArtinAllFieldsProofs.RetractionZeroLocus
