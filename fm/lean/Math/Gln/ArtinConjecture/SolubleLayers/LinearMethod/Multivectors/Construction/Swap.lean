import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.ArtinFormalism.Main
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Construction.SwapHolomorphicPositions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Construction.ResidualNonvanishing
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.TowerLaws.KidaCongruence
namespace ArtinSoluble.L.Multivectors.Multivector
open Filter Topology
open Fam hiding Generic decompositionEmbedding₂ twist
open Blk (H twist Off Conj ofChar Weil gal weil recip)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {W : Basic} {L L₁ : LimitField p} [B.Over L.toSubgroup] [B.Over L₁.toSubgroup] {V : Values B W}
  {S S₁ T T₁ : Set (Place p)} [Fact (IsLevel L.toSubgroup S)] [Fact (IsLevel L₁.toSubgroup S₁)] {Λ Λ₁ C A I : Type} [Fintype I] {a : 𝔾 p}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ]
  [CommRing Λ₁] [IsLocalRing Λ₁] [IsNoetherianRing Λ₁] [PComplete p Λ₁] [IsAdicComplete (IsLocalRing.maximalIdeal Λ₁) Λ₁]
  [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra C A]
  [IsAlgClosed C] [FiniteDimensional C A] [IsLocalRing A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsScalarTower (PadicAlgCl p) C A]
  {X : Forms B W L Λ} {X₁ : Forms B W L₁ Λ₁} {𝔏 𝔏₁ : Locals p} {ι : Λ →+* A} {ι₁ : Λ₁ →+* A} {ν₁ : Ch L₁}
  {η : Blocks W.N A fun v : B.PrimesAboveP L => v.K} {η₁ : Blocks W.N A fun w : B.PrimesAboveP L₁ => w.K}

theorem Swap.primitive : ∃ h : (edge B L S).IsHom (B.edge (toTorus L.toSubgroup S)) (Torus.ofCl _ _),
    (∀ g, (B.edge (toTorus L.toSubgroup S)).ℓ (Torus.ofCl _ _ g) = (edge B L S).ℓ g) ∧ ∀ x, x.Primitive → (Edge.map h (.id Λ) x).Primitive := by
  have : CA.IsCNL Λ := {}
  have l (g) : (B.edge (toTorus L.toSubgroup S)).ℓ (Torus.ofCl _ _ g) = (edge B L S).ℓ g := by
    obtain ⟨g, rfl⟩ := toCl_surjective _ _ g
    rw [Torus.ofCl_toCl, Base.edge_ℓ, Base.edge_ℓ, Base.HasEll.ellOn_apply, Base.HasEll.ellOn_apply]
  have d : (B.edge (toTorus L.toSubgroup S)).D = (edge B L S).D.map (Torus.ofCl _ _).toMonoidHom := by
    simp only [Base.edge_D, unitsIn, Subgroup.map_iSup, Subgroup.map_map]; rfl
  refine ⟨⟨fun g m => d.ge ⟨g, m, rfl⟩, fun g _ => by rw [l]⟩, l, fun x n => SliceTheory.Inst.primitive_map Ideal.le_radical n _ Torus.ofCl_surjective d.le
    (X := CommGroup.torsion (Cl L.toSubgroup S)) (by rw [Subgroup.closure_eq]; exact QuotientGroup.ker_mk' _) fun g m => ?_⟩
  obtain ⟨n, e⟩ := IsFiniteZpModule.exists_pow_eq_one (p := p) m
  refine Iwasawa.sub_one_mem_radical_of_pow (p := p) (n := n) Fact.out ?_ (by simp only [← Units.val_pow_eq_pow_val, ← map_pow, e, map_one, Units.val_one, sub_self, zero_mem])
  rw [← map_natCast (algebraMap (Iwasawa Λ (Cl L.toSubgroup S)) _)]
  exact Ideal.mem_map_of_mem _ ((edge B L S).natCast_mem_I Λ)

theorem swap [Fact (IsLevel L₁.toSubgroup S)] {ν : Ch L} (Z : Multivector C V 𝔏 X ν ι η) (Z₁ : Multivector C V 𝔏₁ X₁ ν₁ ι₁ η₁)
    {ξ : I → Chars (Cl L.toSubgroup S) C} (le : L₁ ≤ L) (m : Matches 1 (fun _ : I => Z) Z₁ (Cl.map le (subset_refl S)) ξ)
    (wide : Wide B X.S₀ ν S) (wide₁ : Wide B X₁.S₀ ν₁ S) (prim : ∀ t, (V.Θ X ν S t).Primitive) (χ : Chars (Cl L.toSubgroup S) C)
    (δ : I → _) (hδ : ∀ k, δ k = blk (base W ν η) (localToClassGroup B L S) (χ * ξ k)) (off : ∀ k v i, Off (δ k v i))
    (δ₁) (hδ₁ : δ₁ = blk (base W ν₁ η₁) (localToClassGroup B L₁ S) (χ.comp (Cl.map le (subset_refl S)))) (off₁ : ∀ w i, Off (δ₁ w i))
    (f : _ → Position δ₁) (hf : IsSum 1 δ f) (x y : AllPos A fun v : B.PrimesAboveP L => v.K) (k₀ : I) (same : ∀ k ≠ k₀, x.at (δ k) = y.at (δ k)) :
    Z₁.z S (χ.comp (Cl.map le (subset_refl S))) δ₁ (f x) * Z.z S (χ * ξ k₀) (δ k₀) (y.at _) =
      Z₁.z S (χ.comp (Cl.map le (subset_refl S))) δ₁ (f y) * Z.z S (χ * ξ k₀) (δ k₀) (x.at _) := by
  have odd : p ≠ 2 := by have := B.seven_le; omega
  have : IsIso B := ⟨fun z => (Set.ext_iff.1 B.range_ι z).trans (exists_congr fun _ => eq_comm)⟩
  obtain ⟨hom, ell, pr⟩ := Swap.primitive (B := B) (L := L) (S := S) (Λ := Λ)
  let π := Torus.ofCl L.toSubgroup S
  let n : Cl L₁.toSubgroup S →ₜ* Cl L.toSubgroup S := Cl.map le (subset_refl S)
  have e (k) := HolomorphicPositionSwap.blk_blk (base W ν η) (localToClassGroup B L S) (χ * ξ k) π
  have e₁ := HolomorphicPositionSwap.blk_blk (base W ν₁ η₁) (localToClassGroup B L₁ S) (χ.comp n) (π.comp n)
  have one {G : Type} [CommGroup G] [TopologicalSpace G] (χ : Chars G C) (π : G →ₜ* Torus L.toSubgroup S) : χ * ContinuousMonoidHom.comp 1 π = χ := mul_one χ
  have hL (g) (h : g ∈ L₁.toSubgroup) : 1 * g * 1⁻¹ ∈ L.toSubgroup := by simpa using le h
  have := HolomorphicPositionSwap.swap (z := fun k ψ => Z.z S (χ * ξ k * ψ.comp π)) (z₁ := fun ψ => Z₁.z S (χ.comp n * ψ.comp (π.comp n))) (a := 1)
    (fun k _ hU _ => (Z.analytic S wide).coset odd _ _ (e k) hU) (fun _ hU _ => (Z₁.analytic S wide₁).coset odd _ _ e₁ hU)
    (fun v w s h => (PlacesOfLimitFields.exists_emb hL h).imp fun j hj => ⟨hj, fun u => congrArg π (PlacesOfLimitFields.comp_eq hL h hj (toCl _ S) (n.comp (toCl _ S)) (fun _ => rfl) u)⟩)
    (fun v d j => (𝔏.Bd v.K).h d (enum _ true j)) (fun k => ?_) (fun ψ o o₁ f hf x y => ?_) 1 (δ := δ) (funext fun k => by rw [e, one, hδ]) (by rw [e₁, one, hδ₁]) off off₁ hf same
  · simpa only [one] using this
  · let _ := NormedAlgebra.restrictScalars ℚ_[p] ℂ_[p] C
    obtain ⟨ψ, u, g⟩ := ((Z.frequently_unit wide hom ell (fun t => pr _ (prim t)) (χ * ξ k)).and_eventually
      ((hom.tendsto_affine (χ * ξ k)).eventually (eventually_all.2 fun v => eventually_good C (base W ν η) (loc := localToClassGroup B L S) (isLocal_edge_locs v)))).exists
    exact ⟨ψ, by rw [e]; exact ⟨fun v => (g v).1, u true⟩⟩
  · simp only [mul_right_comm χ (ξ _)]
    exact m (χ * ψ.comp π) _ (fun _ _ => rfl) _ (fun k => (e k ψ).trans (congrArg _ (mul_right_comm χ _ _))) o _ (e₁ ψ) o₁ f hf x y

end ArtinSoluble.L.Multivectors.Multivector
