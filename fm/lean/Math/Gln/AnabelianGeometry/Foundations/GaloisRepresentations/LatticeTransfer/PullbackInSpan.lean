import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.LatticeTransfer.MatrixMap
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantMapCount.RankBound
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTorsion.Coordinates
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)
theorem pic_push_injective {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (s : ConstantPreservingAut₃ Ω F) : Function.Injective (Pic.push s) := by
  intro x y h
  have hx := PicZeroTorsionCoordinates.pic_push_inv s.inv x
  have hy := PicZeroTorsionCoordinates.pic_push_inv s.inv y
  have e : s.inv.inv = s := by cases s; rfl
  rw [e] at hx hy
  rw [← hx, ← hy, h]
theorem eq_zero_of_matrix_push_eq_zero {l : ℕ} [Fact l.Prime] {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (T : PicardTorsionBasis l Ω F) (s : ConstantPreservingAut₃ Ω F)
    (v : Fin T.w → ℚ_[l]) (h : mq T (Pic.push s) v = 0) : v = 0 := by
  funext i
  have hb : ∀ n : ℕ, T.b (((l : ℚ_[l]) ^ n)⁻¹ • v) = 0 := by
    intro n
    apply pic_push_injective s
    rw [torsionBasisMatrixStatement_holds l Ω F T (Pic.push s), LinearMap.map_smul, h, smul_zero, map_zero, map_zero]
  by_contra hne
  have hpos : 0 < ‖v i‖ := norm_pos_iff.2 hne
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (‖v i‖)⁻¹ (ArtinSchreierPicard.one_lt_prime_real₂ (l := l))
  have h1 := (T.ker _).1 (hb r) i
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, ArtinSchreierPicard.padic_norm_prime_pow₂, inv_inv] at h1
  have h2 := mul_lt_mul_of_pos_right hr hpos
  rw [inv_mul_cancel₀ hpos.ne'] at h2
  linarith
theorem comp_lift_equivariant (hMq : TorsionBasisMatrixStatement) {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R Ω κ F : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F]
    {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} (X : ModelInDiscsAtInfinity M τ S.C) {a : κ} {ε : ℤˣ} (E : El P b a ε) (T : PicardTorsionBasis l Ω F)
    {V : Submodule ℚ_[l] (Fin T.w → ℚ_[l])} (ι : V →ₗ[ℚ_[l]] S.Z) (h : CoverInclusionCondition X T ι) (u : Module.End ℚ_[l] V) (σ : Au l)
    (hu : ∀ v, (u v).1 = mq T (Pic.push (τ σ)) v) (hK : ∀ y z, X.PicardSequenceMapsTo y z → X.PicardSequenceMapsTo (Pic.push (τ σ) ∘ y) (S.V.g σ z))
    (j : CoverHom E S) (hj : j ∘ₗ S.V.g σ = E.V.g σ ∘ₗ j) : (j ∘ₗ ι) ∘ₗ u = E.V.g σ ∘ₗ (j ∘ₗ ι) := by
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply]
  rw [lift_map_eq_of_sequence_lift hMq X T ι h _ u hu v _ (hK _ _ (h v))]
  exact LinearMap.congr_fun hj (ι v)

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem pullbackMemLatticeSpan_holds (hCT : DimensionCount₃) (hDa : EquivariantMapCountData) (hFu : SizeBounds₂) (hC3 : C3) (hBd : Bd) (hG4 : G4) (hU4 : U4) (hK1 : K1) : PullbackMemLatticeSpan := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hG hS hR ι hι F' _ _ M' τ' r' S' X' T' φ' N n g' ψ hG' hN hR' hne hdis hcomm hsup hψ hLa ι' hι' q j hj
  have key : ∀ (V W : Type) [AddCommGroup V] [Module ℚ_[l] V] [FiniteDimensional ℚ_[l] V] [AddCommGroup W] [Module ℚ_[l] W]
      (c : Au l → V →ₗ[ℚ_[l]] V) (e : Au l → W →ₗ[ℚ_[l]] W) (A : Set (V →ₗ[ℚ_[l]] W)) (z : V →ₗ[ℚ_[l]] W) (d : ℕ),
      (∀ y ∈ A, ∀ σ, IsIsometryFixingField k σ → y ∘ₗ c σ = e σ ∘ₗ y) → (∀ σ, IsIsometryFixingField k σ → z ∘ₗ c σ = e σ ∘ₗ z) → Module.finrank ℚ_[l] V = 2 * d →
      Module.finrank ℚ_[l] (Submodule.span ℚ_[l] (AddSubgroup.closure A : Set (V →ₗ[ℚ_[l]] W))) = 4 * d →
      (∀ (m : ℕ) (w : Option (Fin m) → V →ₗ[ℚ_[l]] W), (∀ i σ, IsIsometryFixingField k σ → w i ∘ₗ c σ = e σ ∘ₗ w i) → LinearIndependent ℚ_[l] w →
        Fintype.card (Option (Fin m)) ≤ 2 * Module.finrank ℚ_[l] V) →
      z ∈ Submodule.span ℚ_[l] (AddSubgroup.closure A : Set (V →ₗ[ℚ_[l]] W)) := by
    intro V W _ _ _ _ _ c e A z d hA heqx hdimV hdimL hB
    by_contra hx
    have heqL : ∀ y ∈ Submodule.span ℚ_[l] (AddSubgroup.closure A : Set (V →ₗ[ℚ_[l]] W)), ∀ σ, IsIsometryFixingField k σ → y ∘ₗ c σ = e σ ∘ₗ y := by
      intro y hy σ hσ
      induction hy using Submodule.span_induction with
      | mem x hx0 =>
        have hx1 : x ∈ AddSubgroup.closure A := hx0
        clear hx0
        induction hx1 using AddSubgroup.closure_induction with
        | mem x h => exact hA x h σ hσ
        | zero => rw [LinearMap.zero_comp, LinearMap.comp_zero]
        | add x y _ _ h1 h2 => rw [LinearMap.add_comp, h1, h2, LinearMap.comp_add]
        | neg x _ h1 => rw [LinearMap.neg_comp, h1, LinearMap.comp_neg]
      | zero => rw [LinearMap.zero_comp, LinearMap.comp_zero]
      | add x y _ _ h1 h2 => rw [LinearMap.add_comp, h1, h2, LinearMap.comp_add]
      | smul t x _ h1 => rw [LinearMap.smul_comp, h1, LinearMap.comp_smul]
    generalize Submodule.span ℚ_[l] (AddSubgroup.closure A : Set (V →ₗ[ℚ_[l]] W)) = L at hdimL hx heqL
    by_cases hd : d = 0
    · apply hx
      have h0 : Module.finrank ℚ_[l] V = 0 := by rw [hdimV, hd]
      have hs : Subsingleton V := Module.finrank_zero_iff.1 h0
      have h1 : z = 0 := by
        refine LinearMap.ext fun v => ?_
        rw [Subsingleton.elim v 0]; simp
      rw [h1]; exact Submodule.zero_mem _
    · obtain ⟨bs, hbs⟩ := exists_linearIndependent_of_le_finrank (R := ℚ_[l]) (M := L) le_rfl
      have hv0 : LinearIndependent ℚ_[l] (⇑L.subtype ∘ bs) := hbs.map' L.subtype (Submodule.ker_subtype _)
      have hxs : z ∉ Submodule.span ℚ_[l] (Set.range (⇑L.subtype ∘ bs)) := by
        intro h
        apply hx
        refine Submodule.span_le.2 ?_ h
        rintro _ ⟨i, rfl⟩
        exact (bs i).2
      have hli := hv0.option hxs
      have hRB := hB _ (fun o => Option.casesOn' o z (⇑L.subtype ∘ bs))
        (fun o σ hσ => by
          cases o with
          | none => exact heqx σ hσ
          | some i => exact heqL _ (bs i).2 σ hσ) hli
      simp only [Fintype.card_option, Fintype.card_fin] at hRB
      omega
  have key2 : ∀ {V V' Z W : Type} [AddCommMonoid V] [Module ℚ_[l] V] [AddCommMonoid V'] [Module ℚ_[l] V'] [AddCommMonoid Z] [Module ℚ_[l] Z]
      [AddCommMonoid W] [Module ℚ_[l] W] (x : Z →ₗ[ℚ_[l]] W) (y : V' →ₗ[ℚ_[l]] Z) (p : V →ₗ[ℚ_[l]] V') (c : V →ₗ[ℚ_[l]] V) (c' : V' →ₗ[ℚ_[l]] V')
      (e : W →ₗ[ℚ_[l]] W), p ∘ₗ c = c' ∘ₗ p → (x ∘ₗ y) ∘ₗ c' = e ∘ₗ (x ∘ₗ y) → (x ∘ₗ y ∘ₗ p) ∘ₗ c = e ∘ₗ (x ∘ₗ y ∘ₗ p) := by
    intro V V' Z W _ _ _ _ _ _ _ _ x y p c c' e h0 h1
    refine LinearMap.ext fun v => ?_
    have e1 := LinearMap.congr_fun h0 v
    have e2 := LinearMap.congr_fun h1 (p v)
    simp only [LinearMap.comp_apply] at e1 e2 ⊢
    rw [e1, e2]
  have hle : k₀.1 ≤ k.1 := hG.2.1.1
  have hGk : ∀ σ, IsIsometryFixingField k σ → IsIsometryFixingField k₀ σ := fun σ h => ⟨h.1, fun c hc => h.2 c (hle hc)⟩
  obtain ⟨n1, u1, u1', N1, hBl⟩ := hG.2.2.2.2
  obtain ⟨x1, y1, e1, J1, J1', -, -, -, hU⟩ := hU4 l f r k ρ R Ω κ F B P b a ε E Y M τ S X n1 u1 u1' N1 hBl
  obtain ⟨n2, u2, u2', N2, hBl'⟩ := hG'.2.2.2.2
  obtain ⟨x2, y2, e2, J2, J2', -, -, -, hU'⟩ := hU4 l f r' k ρ R Ω κ F' B P b a ε E Y M' τ' S' X' n2 u2 u2' N2 hBl'
  have hKa := (hK1 l f r k ρ R Ω κ F B P b a ε E Y M τ S X hG.2.2.2.1).1
  have hKa' := (hK1 l f r' k ρ R Ω κ F' B P b a ε E Y M' τ' S' X' hG'.2.2.2.1).1
  have heqx : ∀ σ, IsIsometryFixingField k σ → (j ∘ₗ ι' ∘ₗ ψ q) ∘ₗ g (some σ) = E.V.g σ ∘ₗ (j ∘ₗ ι' ∘ₗ ψ q) := by
    intro σ hσ
    have h1 := comp_lift_equivariant torsionBasisMatrixStatement_holds X' E T' ι' hι' (g' (some σ)) σ (fun v => (hR' v).2 σ (hGk σ hσ)) (fun y z h => hKa' σ y z hσ h) j ((hU' j hj).2.2.1 σ hσ)
    exact key2 j ι' (ψ q) (g (some σ)) (g' (some σ)) (E.V.g σ) ((hψ q).2 σ (hGk σ hσ)) h1
  have hbij : ∀ σ, IsIsometryFixingField k σ → Function.Bijective (g (some σ)) := by
    intro σ hσ
    have hinj : Function.Injective (g (some σ)) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      have h1 : mq T (Pic.push (τ σ)) v.1 = 0 := by rw [← (hR v).2 σ (hGk σ hσ), hv]; rfl
      exact Subtype.ext (eq_zero_of_matrix_push_eq_zero T (τ σ) v.1 h1)
    exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  have hCt := mapCount_of_mapCountData hCT hDa hFu l f r k ρ R Ω κ F B P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hG hS hR ι hι
  refine @key (Vp T φ θ) E.toSv.Z _ _ _ _ E.toSv.md (fun σ => g (some σ)) (fun σ => E.V.g σ) _ _ _ ?_ heqx hCt.1.1 hCt.2
    (fun m w h1 h2 => card_le_two_mul_finrank_of_equivariant hC3 hBd hG4 E Y (fun σ => g (some σ)) w hbij h1 h2)
  intro x h σ hσ
  obtain ⟨j0, hj0, rfl⟩ := h
  exact comp_lift_equivariant torsionBasisMatrixStatement_holds X E T ι hι _ σ (fun v => (hR v).2 σ (hGk σ hσ)) (fun y z h => hKa σ y z hσ h) j0 ((hU j0 hj0).2.2.1 σ hσ)
end PadicSections.G.LocalCurveModels
