import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.BocksteinCap.Bockstein
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneChains.Coordinates
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
namespace MetaplecticCaps
open Ch _root_.ArtinAllFields.Cx ArtinAllFields.Zeta RankOneChains
variable {p q k : ℕ} [Fact p.Prime] [NeZero q] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] (X : Side p K) {S : Set (Pl K)} {τ : Chr q K}

theorem bockstein_cap_rank_one (ok : Ok p S (1 : (Af K)ˣ →* Rˣ)) (cy : IsCyc R q) (sm : IsLocallyConstant (τ ∘ part S)) (le : k ≤ 2) {κ} (b : IsCap (R := R) X S 1 τ k κ) :
    Htpy R (-k) κ (BocksteinCap.cp (X.one S (1 : (Af K)ˣ →* Rˣ)) k fun s => (BocksteinCap.letter (s.map fun v => τ (part S (princ v.g.det))) : R)) := by
  obtain ⟨χ, e, b⟩ := b
  have ok' := ArtinAllFields.Zeta.RankOneChains.RankOneCoordinates.ok_of_eq_single_of_isLocallyConstant ok sm e
  have au (x) : Cyc.aug R q (χ x) = 1 := by simp [e, Cyc.aug]
  let θ : GeneralLinearOver K 1 →* _ := τ.comp ((part S).comp (princ.comp Matrix.GeneralLinearGroup.det))
  obtain ⟨up, u⟩ : ∃ up : (GA K 1 → R) →ₛₗ[algebraMap R (Cyc R q)] GA K 1 → Cyc R q, ∀ f a, up f a = algebraMap R _ (f a) * (RankOneChains.LatticeCoefficients.w X S χ a)⁻¹.1 :=
    ⟨⟨⟨fun f a => algebraMap R _ (f a) * (RankOneChains.LatticeCoefficients.w X S χ a)⁻¹.1, fun _ _ => funext fun _ => by simp only [Pi.add_apply, map_add, add_mul]⟩,
      fun _ _ => funext fun _ => by simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]⟩, fun _ _ => rfl⟩
  have sub : ∀ f, f ∈ X.ps R S (fun _ => (1 : (Af K)ˣ →* Rˣ)) → up f ∈ X.ps (Cyc R q) S fun _ => χ := by
    refine RankOneChains.LatticeCoefficients.ps_ind X ok (P := fun f => up f ∈ X.ps (Cyc R q) S fun _ => χ) (fun r ℓ => ?_) fun _ _ _ _ a b => by rw [map_add]; exact add_mem a b
    rw [up.map_smulₛₗ, show up (RankOneChains.delta X S 1 ℓ) = RankOneChains.delta X S χ ℓ from funext fun a => by
      rw [u, RankOneChains.LatticeCoefficients.delta_eq, RankOneChains.LatticeCoefficients.delta_eq]; split_ifs <;> simp [RankOneChains.LatticeCoefficients.w, -MonoidAlgebra.coe_algebraMap]]
    exact Submodule.smul_mem _ _ (RankOneChains.LatticeCoefficients.delta_mem X ok' ℓ)
  refine BocksteinCap.bockstein_comp_htpy_cap_product (Φ := X.one S 1) (Φ' := X.one S χ) (F := .id) (f := .id) (w := fun s => (BocksteinCap.letter (s.map fun v => θ v.g) : R)) (isRed X ok' fun _ => au _) cy b le ⟨X.valid_sys, fun γ s => ?_⟩ X.valid_sys up θ (θ ·.g) rfl
    (fun γ v => θ.map_mul γ v.g) (fun γ f => funext fun a => ?_) (fun _ => sub) (fun s f m => by rw [(RankOneChains.LatticeCoefficients.mem_null X).1 m, map_zero]; exact zero_mem _) (fun _ _ => rfl) .id .id
    fun s f m => ((RankOneChains.LatticeCoefficients.isChange X ok' (χ' := 1) (φ := (Cyc.aug R q).toRingHom) fun _ => au _).of (sub f m)).trans (congrArg _ (funext fun a => ?_))
  · rw [show (s.map ((X.one S (1 : (Af K)ˣ →* Rˣ)).act γ)).map (θ ·.g) = (s.map (θ ·.g)).map (θ γ * ·) by
      simp only [List.map_map]; exact List.map_congr_left fun v _ => θ.map_mul γ v.g, ← BocksteinCap.aug_bc_eq_letter, BocksteinCap.mul_compatibility, map_mul, BocksteinCap.aug_bc_eq_letter]
    simp [Cyc.aug]
  · show MonoidAlgebra.of R _ (θ γ) * up (fun a => f ((X.emb γ)⁻¹ * a)) a = up f ((X.emb γ)⁻¹ * a)
    rw [u, u, map_mul, map_inv, mul_inv, inv_inv, RankOneChains.LatticeCoefficients.w_emb, Units.val_mul, e, mul_left_comm]; rfl
  show Cyc.aug R q (up f a) = _
  rw [u, map_mul, ← map_inv, RankOneChains.LatticeCoefficients.w, MonoidHom.comp_apply, au, mul_one, AlgHom.commutes]; rfl

end MetaplecticCaps

end ArtinAllFields.EF.BlockStep₂
