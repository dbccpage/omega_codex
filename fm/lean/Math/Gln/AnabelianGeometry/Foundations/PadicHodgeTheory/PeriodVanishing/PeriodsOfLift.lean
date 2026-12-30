import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.LatticeTransfer.LiftExistence
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.LatticeTransfer.PullbackInSpan
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodVanishing.Eigenvector
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem transferLiftPeriodsVanish_holds (hCT : DimensionCount₃) (hDa : EquivariantMapCountData) (hFu : SizeBounds₂) (hC3 : C3) (hBd : Bd) (hG4 : G4) (hU4 : U4) (hK1 : K1) : TransferLiftPeriodsVanish := by
  have key : ∀ (l f : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R : Type) [NormedCommRing R] (P : HeightTwoPeriodRing k ρ f R) (V V' Z Z' : Type)
      [AddCommGroup V] [Module ℚ_[l] V] [FiniteDimensional ℚ_[l] V] [AddCommGroup V'] [Module ℚ_[l] V']
      [AddCommGroup Z] [Module ℚ_[l] Z] [AddCommGroup Z'] [Module ℚ_[l] Z'] (n d : ℕ) (c : ℤ)
      (g : Au l → V →ₗ[ℚ_[l]] V) (g' : Au l → V' →ₗ[ℚ_[l]] V') (e : Au l → Z →ₗ[ℚ_[l]] Z) (e' : Au l → Z' →ₗ[ℚ_[l]] Z')
      (ψ : Fin n → V →ₗ[ℚ_[l]] V') (ι' : V' →ₗ[ℚ_[l]] Z') (t : Z' ≃ₗ[ℚ_[l]] Z') (w : Z' →+ R)
      (L : AddSubgroup (V →ₗ[ℚ_[l]] Z)) (A : Set (V →ₗ[ℚ_[l]] Z)), L = AddSubgroup.closure A →
      (∀ x ∈ A, ∀ σ, IsIsometryFixingField k σ → x ∘ₗ g σ = e σ ∘ₗ x) → (∀ σ, IsIsometryFixingField k σ → ∀ v, g σ v = 0 → v = 0) →
      Module.finrank ℚ_[l] V = 2 * d → Module.finrank ℚ_[l] (Submodule.span ℚ_[l] (L : Set (V →ₗ[ℚ_[l]] Z))) = 4 * d →
      (∀ q σ, IsIsometryFixingField k σ → ψ q ∘ₗ g σ = g' σ ∘ₗ ψ q) → (∀ σ, IsIsometryFixingField k σ → ∀ y, ι' (g' σ y) = e' σ (ι' y)) →
      P.IsPeriod₂ e' w → (∀ x, w (t x) = P.Φ (w x)) → ⨆ i, LinearMap.range (ψ i) = ⊤ →
      (∀ (m : ℕ) (j : Fin m → V →ₗ[ℚ_[l]] Z), (∀ σ, IsIsometryFixingField k σ → Function.Bijective (g σ)) → (∀ i σ, IsIsometryFixingField k σ → j i ∘ₗ g σ = e σ ∘ₗ j i) →
        LinearIndependent ℚ_[l] j → 2 * Module.finrank ℚ_[l] V ≤ Fintype.card (Fin m) → ∀ w' : V →+ R, P.IsPeriod₂ g w' →
        ∀ x, P.Φ (w' x) = c • w' x) →
      ∀ v, w (t (ι' v) - c • ι' v) = 0 := by
    intro l f _ k ρ R _ P V V' Z Z' _ _ _ _ _ _ _ _ _ n d c g g' e e' ψ ι' t w L A hL hA hker hdimV hdimL hψ hι' hw ht hsup hPhi v
    have heqL : ∀ y ∈ Submodule.span ℚ_[l] (L : Set (V →ₗ[ℚ_[l]] Z)), ∀ σ, IsIsometryFixingField k σ → y ∘ₗ g σ = e σ ∘ₗ y := by
      intro y hy σ hσ
      induction hy using Submodule.span_induction with
      | mem x hx0 =>
        have hx1 : x ∈ AddSubgroup.closure A := by rw [← hL]; exact hx0
        clear hx0
        induction hx1 using AddSubgroup.closure_induction with
        | mem x h => exact hA x h σ hσ
        | zero => simp
        | add x y _ _ h1 h2 => rw [LinearMap.add_comp, h1, h2, LinearMap.comp_add]
        | neg x _ h1 => rw [LinearMap.neg_comp, h1, LinearMap.comp_neg]
      | zero => simp
      | add x y _ _ h1 h2 => rw [LinearMap.add_comp, h1, h2, LinearMap.comp_add]
      | smul c x _ h1 => rw [LinearMap.smul_comp, h1, LinearMap.comp_smul]
    have hbij : ∀ σ, IsIsometryFixingField k σ → Function.Bijective (g σ) := by
      intro σ hσ
      have hinj : Function.Injective (g σ) := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        exact hker σ hσ
      exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
    have key1 : ∀ q u, w (t (ι' (ψ q u)) - c • ι' (ψ q u)) = 0 := by
      intro q u
      by_cases hd : d = 0
      · have h0 : Module.finrank ℚ_[l] V = 0 := by rw [hdimV, hd]
        have hs : Subsingleton V := Module.finrank_zero_iff.1 h0
        rw [Subsingleton.elim u 0]; simp
      have heqp : ∀ σ, IsIsometryFixingField k σ → ∀ x, ι' (ψ q (g σ x)) = e' σ (ι' (ψ q x)) := by
        intro σ hσ x
        have e1 := LinearMap.congr_fun (hψ q σ hσ) x
        simp only [LinearMap.comp_apply] at e1
        rw [e1]
        exact hι' σ hσ _
      have hpos : 0 < Module.finrank ℚ_[l] (Submodule.span ℚ_[l] (L : Set (V →ₗ[ℚ_[l]] Z))) := by
        rw [hdimL]; omega
      have : FiniteDimensional ℚ_[l] (Submodule.span ℚ_[l] (L : Set (V →ₗ[ℚ_[l]] Z))) := Module.finite_of_finrank_pos hpos
      let bs := Module.finBasis ℚ_[l] (Submodule.span ℚ_[l] (L : Set (V →ₗ[ℚ_[l]] Z)))
      let v0 : Fin (Module.finrank ℚ_[l] (Submodule.span ℚ_[l] (L : Set (V →ₗ[ℚ_[l]] Z)))) → (V →ₗ[ℚ_[l]] Z) :=
        ⇑(Submodule.subtype _) ∘ ⇑bs
      have hv0 : LinearIndependent ℚ_[l] v0 := bs.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
      have hPes : P.IsPeriod₂ g (w.comp ((ι'.toAddMonoidHom).comp (ψ q).toAddMonoidHom)) := by
        intro x
        obtain ⟨h1, h2, h3⟩ := hw (ι' (ψ q x))
        refine ⟨h1, fun c => ?_, fun σ hσ => ?_⟩
        · simp only [AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe, map_smul]
          exact h2 c
        · simp only [AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe]
          rw [heqp σ hσ x]
          exact h3 σ hσ
      have hI : 2 * Module.finrank ℚ_[l] V ≤ Fintype.card (Fin (Module.finrank ℚ_[l] (Submodule.span ℚ_[l] (L : Set (V →ₗ[ℚ_[l]] Z))))) := by
        rw [Fintype.card_fin, hdimL, hdimV]; omega
      have key2 := hPhi _ v0 hbij (fun i σ hσ => heqL _ (bs i).2 σ hσ) hv0 hI _ hPes u
      rw [map_sub, map_zsmul, ht]
      exact sub_eq_zero.2 key2
    have hv : v ∈ ⨆ i, LinearMap.range (ψ i) := by rw [hsup]; exact Submodule.mem_top
    refine Submodule.iSup_induction (fun i => LinearMap.range (ψ i))
      (motive := fun u => w (t (ι' u) - c • ι' u) = 0) hv ?_ ?_ ?_
    · rintro i _ ⟨u, rfl⟩
      exact key1 i u
    · simp
    · intro x y hx hy
      have e0 : t (ι' (x + y)) - c • ι' (x + y) = (t (ι' x) - c • ι' x) + (t (ι' y) - c • ι' y) := by
        rw [map_add, map_add, smul_add]; abel
      rw [e0, map_add, hx, hy, add_zero]
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hG hS hR ι hι F' _ _ M' τ' r' S' X' T' φ' N n g' ψ hG' hN hR' hne hdis hcomm hsup hψ hLa ι' hι' v p
  have hle : k₀.1 ≤ k.1 := hG.2.1.1
  have hGk : ∀ σ, IsIsometryFixingField k σ → IsIsometryFixingField k₀ σ := fun σ h => ⟨h.1, fun c hc => h.2 c (hle hc)⟩
  refine Exists.elim hG.2.2.2.2 fun n1 hn1 => Exists.elim hn1 fun u1 hu1 => Exists.elim hu1 fun u1' hu1' => Exists.elim hu1' fun N1 hBl => ?_
  refine Exists.elim (hU4 l f r k ρ R Ω κ F B P b a ε E Y M τ S X n1 u1 u1' N1 hBl) fun x1 hx1 => Exists.elim hx1 fun y1 hy1 =>
    Exists.elim hy1 fun e1 he1 => Exists.elim he1 fun J1 hJ1 => Exists.elim hJ1 fun J1' hJ1' => ?_
  have hU := hJ1'.2.2.2
  have hKa := (hK1 l f r k ρ R Ω κ F B P b a ε E Y M τ S X hG.2.2.2.1).1
  have hKa' := (hK1 l f r' k ρ R Ω κ F' B P b a ε E Y M' τ' S' X' hG'.2.2.2.1).1
  have hCt := mapCount_of_mapCountData hCT hDa hFu l f r k ρ R Ω κ F B P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hG hS hR ι hι
  refine @key l f _ k ρ R _ P (Vp T φ θ) (Vp T' φ' (N * θ)) E.toSv.Z S'.Z _ _ _ _ _ _ E.toSv.md _ S'.md n _ (((ε : ℤ) * l) ^ f)
    (fun σ => g (some σ)) (fun σ => g' (some σ)) E.V.g S'.V.g ψ ι' S'.V.π (S'.V.lg p) (MapSubgroupAlongEmbedding X E ι) _ rfl ?_ ?_ hCt.1.1 hCt.2
    (fun q σ hσ => (hψ q).2 σ (hGk σ hσ)) ?_ (S'.V.pe p).1 (fun x => ((S'.V.pe p).2 x).1) hsup
    (fun m j => period_frobenius_eigenvector hC3 hBd hG4 E Y (fun σ => g (some σ)) j) v
  · intro x h σ hσ
    refine Exists.elim h fun j0 h0 => ?_
    have hj0 := h0.1
    have h2 := h0.2
    clear h0 h
    subst h2
    exact comp_lift_equivariant torsionBasisMatrixStatement_holds X E T ι hι _ σ (fun v => (hR v).2 σ (hGk σ hσ)) (fun y z h => hKa σ y z hσ h) j0 ((hU j0 hj0).2.2.1 σ hσ)
  · intro σ hσ v hv
    have h1 : mq T (Pic.push (τ σ)) v.1 = 0 := ((hR v).2 σ (hGk σ hσ)).symm.trans (congrArg Subtype.val hv)
    exact Subtype.ext (eq_zero_of_matrix_push_eq_zero T (τ σ) v.1 h1)
  · intro σ hσ y
    exact lift_map_eq_of_sequence_lift torsionBasisMatrixStatement_holds X' T' ι' hι' _ (g' (some σ)) (fun w => (hR' w).2 σ (hGk σ hσ)) y _
      (hKa' σ _ _ hσ (hι' y))

end PadicSections.G.LocalCurveModels
