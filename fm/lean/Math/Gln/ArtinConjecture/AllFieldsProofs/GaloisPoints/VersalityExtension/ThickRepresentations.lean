import Gln.ArtinConjecture.AllFields.GaloisPoints.TripleProductDefs
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Models
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Basic
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.ZpModules

noncomputable section
namespace ArtinAllFieldsProofs.YVersal2
open ArtinSoluble ArtinSoluble.CA ArtinAllFields ArtinAllFields.Gal IsLocalRing Module Matrix

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {A k ι : Type} [CommRing A] [Field k] [CharP k p] [Algebra A k]
  [Fintype ι] [DecidableEq ι] {S : F.Lev} {ρ : MatRep F.G ι k} {ξ : F.G → k}

theorem sigma_mem : sigma F k ∈ S.homs k := by
  have h := S.σ_mem
  have e : ∀ g, sigma F k g = ZMod.castHom dvd_rfl k (F.σ g) := fun g => by
    simp [sigma, ZMod.natCast_val, ZMod.castHom_apply]
  exact ⟨fun g g' => by simp only [e, h.1, map_add], fun g hg => by rw [e, h.2 g hg, map_zero]⟩

theorem isLocallyConstant_of_mem (h : ξ ∈ S.homs k) : IsLocallyConstant ξ := by
  have h1 : ξ 1 = 0 := by simpa using h.1 1 1
  let f : F.G →* Multiplicative k := .mk' (fun g => .ofAdd (ξ g)) h.1
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  have op : IsOpen {y : F.G | S.toCl (x⁻¹ * y) ∈ (powMonoidHom (p ^ 1) : S.LevelClassGroup →* S.LevelClassGroup).range} :=
    (IsFiniteZpModule.isOpen_range_pow (p := p) S.LevelClassGroup 1).preimage ((map_continuous S.toCl).comp (continuous_const_mul x⁻¹))
  refine Filter.mem_of_superset (op.mem_nhds ⟨1, by simp⟩) fun y hy => ?_
  obtain ⟨a, ha⟩ := hy
  obtain ⟨a, rfl⟩ := toCl_surjective _ _ a
  rw [powMonoidHom_apply, pow_one, ← map_pow] at ha
  have := h.2 _ (QuotientGroup.eq.1 ha)
  change ξ y = ξ x
  have e : ∀ g, f g = .ofAdd (ξ g) := fun _ => rfl
  have e' : f ((a ^ p)⁻¹ * (x⁻¹ * y)) = 1 := by rw [e, this]; rfl
  rw [map_mul, map_mul, map_inv, map_inv, map_pow, e, e, e] at e'
  have e'' := congrArg Multiplicative.toAdd e'
  simp only [toAdd_mul, toAdd_inv, toAdd_pow, toAdd_ofAdd, toAdd_one] at e''
  rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, neg_zero, zero_add, neg_add_eq_zero] at e''
  exact e''.symm

omit [CharP k p] in
theorem thick_apply (h : ξ ∈ S.homs k) (g : F.G) : thick ρ ξ g = fromBlocks (ρ g) (ξ g • ρ g) 0 (ρ g) := by
  rw [thick, dif_pos h.1]
  rfl

theorem isRep_thick (hρ : ρ.IsRep A S.set) (h : ξ ∈ S.homs k) : (thick ρ ξ).IsRep A S.set := by
  refine ⟨hρ.p_mem, ?_, ?_⟩
  · have c : IsCont A ξ := .of_isLocallyConstant (isLocallyConstant_of_mem h)
    have z : IsCont A fun _ : F.G => (0 : k) := .of_isLocallyConstant (.const _)
    rintro (i | i) (j | j)
    · exact (hρ.cont i j).congr fun g => by simp [thick_apply h]
    · exact (c.mul (hρ.cont i j)).congr fun g => by simp [thick_apply h]
    · exact z.congr fun g => by simp [thick_apply h]
    · exact (hρ.cont i j).congr fun g => by simp [thick_apply h]
  · intro g hg
    obtain ⟨w, hw, hgw⟩ := hg
    have e : ξ g = 0 := h.2 g (Subgroup.mem_sInf.2 fun U hU => hU.2.2.2 w hw hgw)
    rw [thick_apply h, hρ.unr g ⟨w, hw, hgw⟩, e, zero_smul, fromBlocks_one]

omit [CharP k p] in
theorem selmerCorank_extend [IsCNL A] (hρ : ρ.IsRep A S.set) (B : Type) [CommRing B] [IsCNL B] [Algebra A B]
    [IsLocalHom (algebraMap A B)] [Algebra B k] [IsScalarTower A B k] : selmerCorank B S ρ = selmerCorank A S ρ := by
  have e : ρ.H1 B S.set (S.set \ E.P) k = ρ.H1 A S.set (S.set \ E.P) k :=
    SetLike.ext fun b => hρ.isSymbol_extend B S.isLevel.1 (IsBalanced.xi F.le S.isLevel).stable
  rw [selmerCorank, selmerCorank, e]

end ArtinAllFieldsProofs.YVersal2
