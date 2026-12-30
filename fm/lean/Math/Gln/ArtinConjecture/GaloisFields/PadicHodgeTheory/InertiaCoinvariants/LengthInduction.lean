import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.InertiaCoinvariants.BlockDecomposition
set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data Matrix Module IsLocalRing

noncomputable section
namespace ArtinGaloisProofs.ArtinianInertiaCoinvariants
variable {p : ℕ} [Fact p.Prime]

def fibreRepresentation (F : LocalLiftingRing.Cf p) {A : Type} [CommRing A] [Algebra F A] (ψ : A →ₐ[F] F) {m : ℕ} (W : Γ p → GL (Fin m) A) :
    LocalGaloisMatrixFunction p m :=
  fun g => Matrix.GeneralLinearGroup.map ((algebraMap F (PadicAlgClosure p)).comp ψ.toRingHom) (W g)

theorem zero_dim' (hWD : ArtinGalois.AutomorphyLiftingGlobalData.PotCrystallineHasWeilDeligne) (H : Subgroup (Γ p)) {n : ℕ} (hn : n = 0) (U : LocalGaloisMatrixFunction p n) (hc : IsCrystallineRep H U) :
    Slopes H U 0 ∧ ∀ γ, HasHodgeTateWeightMultiset H U γ 0 := by
  subst hn
  exact zero_dim hWD H U hc

theorem crystalline_slopes_weights_of_length (hSU : ArtinGalois.AutomorphyLiftingGlobalData.SlopesUniq) (hWD : ArtinGalois.AutomorphyLiftingGlobalData.PotCrystallineHasWeilDeligne) (hSE : ArtinGalois.AutomorphyLiftingGlobalData.SlopesExt) (H : Subgroup (Γ p))
    (F : LocalLiftingRing.Cf p) {m : ℕ} (ℓ : ℕ) : ∀ (A : Type) [CommRing A] [IsLocalRing A] [Algebra F A] (ψ : A →ₐ[F] F)
    (b : Basis (Fin ℓ) F A) (W : Γ p → GL (Fin m) A) (σ : LocalGaloisMatrixFunction p (m * ℓ)), (∀ g ∈ H, (σ g).val = rl F b (W g).val) →
    IsCrystallineRep H σ → IsCrystallineRep H (fibreRepresentation F ψ W) ∧ (∀ s, Slopes H (fibreRepresentation F ψ W) s → Slopes H σ (ℓ • s)) ∧
      (∀ γ M, HasHodgeTateWeightMultiset H (fibreRepresentation F ψ W) γ M → HasHodgeTateWeightMultiset H σ γ (ℓ • M)) := by
  induction ℓ with
  | zero =>
    intro A _ _ _ ψ b
    obtain ⟨i⟩ := b.index_nonempty
    exact i.elim0
  | succ ℓ' ih =>
    intro A _ _ _ ψ b W σ hσ hc
    have : FiniteDimensional F A := Module.Finite.of_basis b
    obtain ⟨ε, hε0, hε⟩ : ∃ ε : A, ε ≠ 0 ∧ ∀ x ∈ maximalIdeal A, x * ε = 0 := by
      by_cases h𝔪 : maximalIdeal A = ⊥
      · exact ⟨1, one_ne_zero, fun x hx => by rw [h𝔪, Ideal.mem_bot] at hx; rw [hx, zero_mul]⟩
      · obtain ⟨ε, h1, -, h3⟩ := socle (F := F) h𝔪
        exact ⟨ε, h1, h3⟩
    have hfr : finrank F (A ⧸ Ideal.span {ε}) = ℓ' := by
      have := finrank_quot ψ hε0 hε
      rw [finrank_eq_card_basis b, Fintype.card_fin] at this
      omega
    let b' : Basis (Fin ℓ') F (A ⧸ Ideal.span {ε}) := Module.finBasisOfFinrankEq F _ hfr
    obtain ⟨B, hB⟩ := adapted ψ hε0 hε b'
    obtain ⟨Y, hY⟩ := exists_rl_eq_conj_of_basis_change F b B (m := m)
    let W' : Γ p → GL (Fin m) (A ⧸ Ideal.span {ε}) := fun g =>
      Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk _) (W g)
    let σ' : LocalGaloisMatrixFunction p (m * ℓ') := fun g => Units.map (rl F b').toMonoidHom (W' g)
    let rX := (reindexAlgEquiv (PadicAlgClosure p) (PadicAlgClosure p) (eB m ℓ')).toMulEquiv.toMonoidHom
    let U : LocalGaloisMatrixFunction p (m + m * ℓ') := fun g => Units.map rX (σ g)
    let X : GL (Fin (m + m * ℓ')) (PadicAlgClosure p) := Units.map rX Y
    have hcU : IsCrystallineRep H U := (transfer hSU H (eB m ℓ') σ U (fun g _ => rfl) hc).1
    have hform : ∀ g ∈ H, ∃ C, (X * U g * X⁻¹).val =
        reindex finSumFinEquiv finSumFinEquiv (fromBlocks (fibreRepresentation F ψ W g).val C 0 (σ' g).val) := by
      intro g hg
      obtain ⟨h1, h2, h3⟩ := hB (W g).val
      obtain ⟨C, hC⟩ := blocks ψ b' B (W g).val h1 h2 h3
      refine ⟨C, ?_⟩
      have e1 : X * U g * X⁻¹ = Units.map rX (Y * σ g * Y⁻¹) := by simp [X, U, map_mul, map_inv]
      rw [e1]
      change reindex (eB m ℓ') (eB m ℓ') (Y.val * (σ g).val * Y⁻¹.val) = _
      rw [hσ g hg, ← hY, hC]
      rfl
    obtain ⟨hc1, hc2, hsl, hht⟩ := hSE p m (m * ℓ') H U (fibreRepresentation F ψ W) σ' X hcU hform
    have hq : (∀ s, Slopes H (fibreRepresentation F ψ W) s → Slopes H σ' (ℓ' • s)) ∧
        (∀ γ M, HasHodgeTateWeightMultiset H (fibreRepresentation F ψ W) γ M → HasHodgeTateWeightMultiset H σ' γ (ℓ' • M)) := by
      rcases Nat.eq_zero_or_pos ℓ' with h0 | hpos
      · have := zero_dim' hWD H (by rw [h0, mul_zero]) σ' hc2
        refine ⟨fun s _ => ?_, fun γ M _ => ?_⟩
        · rw [show ℓ' • s = 0 by rw [h0, zero_nsmul]]; exact this.1
        · rw [show ℓ' • M = 0 by rw [h0, zero_nsmul]]; exact this.2 γ
      · have hnt : Nontrivial (A ⧸ Ideal.span {ε}) :=
          nontrivial_of_ne (b' ⟨0, hpos⟩) 0 (b'.ne_zero _)
        have hloc : IsLocalRing (A ⧸ Ideal.span {ε}) :=
          IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
        have hεm : ψ ε = 0 := by
          rw [← mem_max_iff ψ, mem_maximalIdeal, mem_nonunits_iff]
          intro hu
          exact not_subsingleton _ (Ideal.Quotient.subsingleton_iff.2 (Ideal.span_singleton_eq_top.2 hu))
        let ψ' : (A ⧸ Ideal.span {ε}) →ₐ[F] F := Ideal.Quotient.liftₐ _ ψ (fun a ha => by
          obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton'.1 ha
          rw [map_mul, hεm, mul_zero])
        have exists_place_above₆ : fibreRepresentation F ψ' W' = fibreRepresentation F ψ W := by
          funext g
          ext i j
          simp [fibreRepresentation, W', ψ']
          rfl
        obtain ⟨-, h1, h2⟩ := ih (A ⧸ Ideal.span {ε}) ψ' b' W' σ' (fun g _ => rfl) hc2
        rw [exists_place_above₆] at h1 h2
        exact ⟨h1, h2⟩
    have hback := transfer hSU H (eB m ℓ').symm U σ (fun g _ => by
      ext x y
      simp [U, rX, reindex_apply]) hcU
    refine ⟨hc1, fun s hs => ?_, fun γ M hM => ?_⟩
    · have := hsl s (ℓ' • s) hs (hq.1 s hs)
      rw [succ_nsmul']
      exact hback.2.1 _ this
    · have := hht γ M (ℓ' • M) hM (hq.2 γ M hM)
      rw [succ_nsmul']
      exact hback.2.2 γ _ this

end ArtinGaloisProofs.ArtinianInertiaCoinvariants
