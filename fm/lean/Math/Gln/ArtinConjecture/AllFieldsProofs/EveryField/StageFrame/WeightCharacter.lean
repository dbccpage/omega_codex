import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageFrame.FrobeniusReciprocity
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.Deformation.FineGroup
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ParabolicInduction.CompactSection
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StepFrameModP
open ArtinAllFields ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ ArtinAllFieldsProofs.FineGroupModule ArtinAllFields.EF.Sh.Par

variable {p n M : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R]

theorem nu_eq_finprod (X : Side p K) (B : Blk n M K) (fin : B.V.Finite) (g : GA K M) :
    ∏ᶠ (v : Pl K) (_ : v ∈ B.V), eps p {v} R (X.cls g) ^ (if v ∈ X.P then B.o v else n - M - B.o v) = nu R X B g := by
  simp only [nu]
  rw [finprod_mem_eq_finite_toFinset_prod _ fin, finprod_mem_eq_finite_toFinset_prod _ fin, MonoidHom.finsetProd_apply]
  refine Finset.prod_congr rfl fun v _ => ?_
  split_ifs <;> rfl

variable (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) {S : Set (Pl K)} (δ : Fin n → (Af K)ˣ →* Rˣ)

theorem weight_eq_of_triangular_decomposition (fin : B.V.Finite) {x : GA K n} {a : GroupTimesTorus n M K} (ha : a ∈ 𝔫.set S) (t : B.IsTri X (part S x) a.1 a.2) :
    blockDiagonalScalar X 𝔫 S δ x = (X.wt S δ a.2)⁻¹ * nu R X B a.1 := by
  have h : ∃ a ∈ 𝔫.set S, B.IsTri X (part S x) a.1 a.2 := ⟨a, ha, t⟩
  obtain ⟨e1, e2⟩ := Par.tri_unique h.choose_spec.2 t
  rw [blockDiagonalScalar, dif_pos h, e1, e2, nu_eq_finprod X B fin]

theorem weight_mul_on_fine (lS : IsLev p S) :
    ∀ a ∈ 𝔫.fine X S, ∀ b ∈ 𝔫.fine X S, blockDiagonalScalar X 𝔫 S δ (a * b) = blockDiagonalScalar X 𝔫 S δ a * blockDiagonalScalar X 𝔫 S δ b := by
  have fin : B.V.Finite := lS.finite.subset (𝔫.wild.trans lS.wild)
  rintro a ⟨g, hg, t⟩ b ⟨g', hg', t'⟩
  have t'' : B.IsTri X (part S (a * b)) (g * g').1 (g * g').2 := by rw [map_mul]; exact Par.tri_mul t t'
  rw [weight_eq_of_triangular_decomposition X 𝔫 δ fin hg t, weight_eq_of_triangular_decomposition X 𝔫 δ fin hg' t', weight_eq_of_triangular_decomposition X 𝔫 δ fin (set_mul 𝔫 hg hg') t'']
  simp only [Prod.fst_mul, Prod.snd_mul, map_mul, mul_inv]
  ac_rfl

theorem exists_nhds_weight_eq_one_of_isChar (hδ : IsChar p S δ) :
    ∃ U ∈ nhds (1 : GA K n), ∀ a ∈ 𝔫.fine X S, part S a ∈ U → blockDiagonalScalar X 𝔫 S δ a = 1 := by
  have fin : B.V.Finite := hδ.lev.finite.subset (𝔫.wild.trans hδ.lev.wild)
  obtain ⟨π, τ, cπ, cτ, k⟩ := Par.exists_proj X fin
  have lc : IsLocallyConstant (fun b : Par.blockParabolicSubgroup₃ B => (X.wt S δ (τ b))⁻¹ * nu R X B (π b)) :=
    ((wt_smooth X hδ.nil hδ.smooth).comp_continuous cτ).inv.mul ((nu_smooth X fin hδ.nil).comp_continuous cπ)
  have o : {b : Par.blockParabolicSubgroup₃ B | (X.wt S δ (τ b))⁻¹ * nu R X B (π b) = 1} ∈ nhds (1 : Par.blockParabolicSubgroup₃ B) := by
    have := lc.eventually_eq (1 : Par.blockParabolicSubgroup₃ B)
    simp only [map_one, inv_one, mul_one] at this
    exact this
  obtain ⟨U, hU, sub⟩ := (mem_nhds_subtype _ _ _).1 o
  refine ⟨U, hU, fun a ⟨g, hg, t⟩ m => ?_⟩
  have mb := Par.tri_mem t
  obtain ⟨e1, e2⟩ := Par.tri_unique t (k ⟨_, mb⟩)
  rw [weight_eq_of_triangular_decomposition X 𝔫 δ fin hg t, e1, e2]
  exact sub (show (⟨part S a, mb⟩ : Par.blockParabolicSubgroup₃ B).1 ∈ U from m)

end ArtinAllFieldsProofs.StepFrameModP
