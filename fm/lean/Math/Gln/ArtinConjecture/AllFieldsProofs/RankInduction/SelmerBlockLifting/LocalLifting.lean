import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.SelmerBlockLifting.EquivariantSection
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.SelmerBlockLifting.TamePrime
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.BlockJoinCoordinates
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det ArtinSoluble ArtinSoluble.CA ArtinAllFieldsProofs.TwoBlockLinking
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ}
  {𝔶 : Ideal (𝒰 O D.K n)}

theorem loc_lift_sect {K : Subgroup (𝔾 p)} {A₀ k : Type} [CommRing A₀] [Field k] [Algebra A₀ k] (C : Cut n)
    (X : K →* MatrixVectorAlgebra n k) (w : Place p) (j : (MatrixVectorAlgebra n k)ˣ)
    (hj : ∀ g : ArtinSoluble.Tate.Loc K w, ∀ i l, i ≠ l → ((↑j⁻¹ : MatrixVectorAlgebra n k) * X (ArtinSoluble.Tate.toK g) * ↑j).y i l = 0)
    (y : (adjointBlockRep C X).localOneCocycles A₀ w) :
    ∃ x : (adjointTwistRep X).localOneCocycles A₀ w, (∀ g, x.1 g (.inr (.inr ())) = 0) ∧
      (∀ g, y.1 g = 0 → x.1 g = 0) ∧ y.1 = fun g => twoBlockCoordMap C (x.1 g) := by
  obtain ⟨s, hs, h0, he⟩ := exists_sect C (X.comp ArtinSoluble.Tate.toK) j hj
  refine ⟨⟨fun g => s (y.1 g), y.2.map (s.restrictScalars A₀) fun g x => he g x⟩, fun g => h0 _, fun g e => ?_, ?_⟩
  · show s (y.1 g) = 0
    rw [e, map_zero]
  · funext g
    exact (hs _).symm

theorem loc_lift_cob {K : Subgroup (𝔾 p)} {k : Type} [Field k] (C : Cut n)
    (X : K →* MatrixVectorAlgebra n k) (w : Place p) {y : ArtinSoluble.Tate.Loc K w → IxB C → k} (hy : y ∈ (adjointBlockRep C X).localOneCoboundaries w) :
    ∃ x ∈ (adjointTwistRep X).localOneCoboundaries w, y = fun g => twoBlockCoordMap C (x g) := by
  obtain ⟨m, rfl⟩ := hy
  obtain ⟨hj, hq, -, -, hqe, -⟩ := seq_exact (k := k) C X
  obtain ⟨m', rfl⟩ := hq m
  refine ⟨_, ⟨m', rfl⟩, funext fun g => ?_⟩
  simp only [ArtinSoluble.cobd_apply, map_sub]
  exact congrArg (· - _) (hqe _ m').symm

theorem exists_tame_conj_place [𝔶.IsPrime] (h : IsBase A 𝔶) {S : D.K.Lev} (hs : sols O n S ≤ 𝔶) (hS : D.IsLevel A.set S)
    {w : Place p} (hw : w ∈ S) (hp : w ∉ pPlaces p) :
    ∃ j : (MatrixVectorAlgebra n (Kap 𝔶))ˣ, ∀ g : ArtinSoluble.Tate.Loc D.K.G w, ∀ i l, i ≠ l →
      ((↑j⁻¹ : MatrixVectorAlgebra n (Kap 𝔶)) * xRep h hs (ArtinSoluble.Tate.toK g) * ↑j).y i l = 0 := by
  let m : D.K.G := ⟨D.K.mover w, D.K.mover_mem w⟩
  have em : (m : 𝔾 p) • w = (D.K.prime w).place := D.K.mover_smul w
  have hv : (D.K.prime w).place ∈ A.set := by
    rw [← em]
    refine (hS.mem _ (S.isLevel.stable _ m.2 _ hw)).resolve_left ?_
    simpa [Place.smul_mem_pPlaces] using hp
  obtain ⟨j, hj⟩ := exists_tame_conj h hs hv
  let u : (MatrixVectorAlgebra n (Kap 𝔶))ˣ := ⟨xRep h hs m, xRep h hs m⁻¹, by rw [← map_mul, mul_inv_cancel, map_one],
    by rw [← map_mul, inv_mul_cancel, map_one]⟩
  refine ⟨u⁻¹ * j, fun g i l il => ?_⟩
  have hmem : m * ArtinSoluble.Tate.toK g * m⁻¹ ∈ Dec (D.K.prime w) := by
    show (m : 𝔾 p) * (g : 𝔾 p) * (m : 𝔾 p)⁻¹ ∈ (D.K.prime w).place.D
    rw [← em, Place.conj_mem_D_smul]
    exact g.2.1
  have := hj _ hmem i l il
  simpa [u, mul_assoc, map_mul] using this

end ArtinAllFieldsProofs.BlockJoinCoordinates
