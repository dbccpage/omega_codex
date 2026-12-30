import Gln.ArtinConjecture.GaloisFields.PadicGroups.InducingDimension.HalfLevelCharacter
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InducingDimensionUpperBound
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.a5_e1a
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem exp_id (c n : ℕ) (hc : 1 ≤ c) (hn : 1 ≤ n) : (c - 1) * n + (n + c * (n * (n - 1))) = c * (n * n) := by
  obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

theorem main_bound (L : Lam x n) (hn : 1 ≤ n) {e : ℕ} (he : 2 ≤ e) (ϖ : x.Kˣ) (hϖ : RamanujanSelberg.Unif x.v ϖ)
    (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ) (hψ : ψ₀ ≠ 1) (β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x))
    (hβ : Irreducible β.charpoly) (hL : L.Has e ϖ ψ₀ β) :
    Module.finrank ℂ L.V ≤ x.q ^ (n + (e - e / 2) * (n * (n - 1))) := by
  set p := pO ϖ hϖ
  have hp : Valued.v (p : x.K) = WithZero.exp (-1) := valuation_pO_eq_exp_neg_one ϖ hϖ
  set c := e - e / 2 with hcdef
  have hc : 1 ≤ c := by omega
  have hm : 1 ≤ e / 2 := by omega
  have hcm : c + e / 2 = e := by omega
  have he2 : 2 * c ≥ e := by omega
  have htriv := triv_e L he ϖ hϖ ψ₀ β hL
  obtain ⟨a, ha0, ha⟩ := hL
  have ha' : ∀ X, rr L (u1 hp (p ^ (e - 2) • X)) a = ψ₀ (trace (β * X.map (IsLocalRing.residue (O x)))) • a := by
    intro X
    refine ha X _ ((levelCongruence_inclusion_iff ϖ hϖ _ X _).2 ?_)
    have hv := u_val hp (j := e - 1) (by omega) X
    rwa [show e - 1 - 1 = e - 2 by omega] at hv
  obtain ⟨a1, ha1, hθ1, hμ, hl⟩ := stage1 L hp htriv c hc (by omega) he2 _ a ha0 ha' (by omega)
  choose Λf hΛ using hl
  choose μf hμf using hμ
  obtain ⟨Ψ, B, hBΛ, hind⟩ := dualB L hp htriv hn c (e / 2) hc hm hcm he2 ψ₀ hψ β hβ a1 ha1 hθ1 Λf hΛ
  let uc := fun X : Matrix (Fin n) (Fin n) (O x) => u1 hp (p ^ (c - 1) • X)
  have hC : ∀ X, (uc X).val = 1 + p ^ c • X := fun X => u_val hp hc X
  let W2 := commonEigenspace (fun X => rr L (uc X)) Λf ⊓ commonEigenspace (fun z : x.Kˣ => L.ρ (RamanujanSelberg.blockScalarDiagonal n z)) μf
  have memW2 : ∀ w, w ∈ W2 ↔ (∀ X, rr L (uc X) w = Λf X • w) ∧ ∀ z, L.ρ (RamanujanSelberg.blockScalarDiagonal n z) w = μf z • w := fun w => by
    rw [Submodule.mem_inf, mem_commonEigenspace, mem_commonEigenspace]
  have ha1W : a1 ∈ W2 := (memW2 a1).2 ⟨hΛ, hμf⟩
  have hW2 : W2 ≠ ⊥ := fun h0 => ha1 ((Submodule.mem_bot ℂ).1 (h0 ▸ ha1W))
  let F : Set (L.V →ₗ[ℂ] L.V) := {f | ∃ P, f = rr L (tP hp B P)}
  have hconj : ∀ (P : (O x)[X]) X, Λf ((tP hp B P)⁻¹.val * X * (tP hp B P).val) = Λf X := by
    intro P X
    set t := tP hp B P
    have htB : t.val * B = B * t.val := tP_val_commute_matrix hp B P
    have hBt : B * t⁻¹.val = t⁻¹.val * B := by
      calc B * t⁻¹.val = t⁻¹.val * (t.val * B) * t⁻¹.val := by rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = t⁻¹.val * B := by rw [htB, mul_assoc, mul_assoc, Units.mul_inv, mul_one]
    rw [hBΛ, hBΛ]
    congr 1
    rw [← mul_assoc, ← mul_assoc, hBt, Matrix.trace_mul_comm, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
  have hst : ∀ f ∈ F, ∀ w ∈ W2, f w ∈ W2 := by
    rintro _ ⟨P, rfl⟩ w hw
    obtain ⟨hw1, hw2⟩ := (memW2 w).1 hw
    set t := tP hp B P
    refine (memW2 _).2 ⟨fun X => ?_, fun z => ?_⟩
    · have heq : uc X * t = t * uc (t⁻¹.val * X * t.val) := Units.ext (by
        rw [Units.val_mul, Units.val_mul, hC, hC, add_mul, mul_add, one_mul, mul_one, mul_smul_comm, smul_mul_assoc,
          ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul])
      rw [← rr_mul_apply_eq_comp, heq, rr_mul_apply_eq_comp, hw1, map_smul, hconj]
    · show L.ρ (RamanujanSelberg.blockScalarDiagonal n z) (L.ρ (ι x n t) w) = _
      rw [rho_dia_commute_of_mem_ZK L z (inclusion_mem_centreCompact t), hw2, map_smul]; rfl
  have hcomm : ∀ f ∈ F, ∀ g ∈ F, ∀ w ∈ W2, f (g w) = g (f w) := by
    rintro _ ⟨P, rfl⟩ _ ⟨Q, rfl⟩ w _
    rw [← rr_mul_apply_eq_comp, ← rr_mul_apply_eq_comp, tP_mul_comm]
  obtain ⟨a2, ha2W, ha2, hT⟩ := common_eig' F W2 hW2 hst hcomm
  obtain ⟨ha2c, ha2z⟩ := (memW2 a2).1 ha2W
  have hspan : Submodule.span ℂ (Set.range fun g => rr L g a2) = ⊤ := by
    set U := Submodule.span ℂ (Set.range fun g => rr L g a2)
    have hUst : ∀ g ∈ CenterMulIntegralPoints x n, ∀ u ∈ U, L.ρ g u ∈ U := by
      intro g hg u hu
      obtain ⟨z, h, rfl⟩ := exists_eq_dia_mul_of_mem_ZK hg
      induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨k, rfl⟩ := hu
        have e1 : RamanujanSelberg.blockScalarDiagonal n z * ι x n h * ι x n k = ι x n (h * k) * RamanujanSelberg.blockScalarDiagonal n z := by
          rw [map_mul, mul_assoc, scalarMatrix_mul_comm_local]
        show L.ρ _ (L.ρ (ι x n k) a2) ∈ U
        rw [← LinearMap.comp_apply, ← L.mul _ hg _ (inclusion_mem_centreCompact k), e1, L.mul _ (inclusion_mem_centreCompact _) _ (scalar_dia_mem_ZK z),
          LinearMap.comp_apply, ha2z, map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨h * k, rfl⟩)
      | zero => rw [map_zero]; exact U.zero_mem
      | add u v _ _ hu hv => rw [map_add]; exact U.add_mem hu hv
      | smul s u _ hu => rw [map_smul]; exact U.smul_mem s hu
    have haU : a2 ∈ U := by
      have : rr L 1 a2 = a2 := by rw [integralRestriction_one]; rfl
      exact this ▸ Submodule.subset_span ⟨1, rfl⟩
    exact (L.irr U hUst).resolve_left fun h0 => ha2 ((Submodule.mem_bot ℂ).1 (h0 ▸ haU))
  have hN : ∀ g ∈ ReductionPreimageSubgroup hp B c, ∃ s : ℂ, rr L g a2 = s • a2 := by
    intro g hg
    obtain ⟨P, k, ⟨Y, hY⟩, rfl⟩ := exists_eq_mul_of_mem_reductionPreimageSubgroup hp B hg
    obtain ⟨s, hs⟩ := hT _ ⟨P, rfl⟩
    have hk : k = uc Y := eq_u hp hc hY
    refine ⟨Λf Y * s, ?_⟩
    rw [rr_mul_apply_eq_comp, hk, ha2c, map_smul, hs, smul_smul]
  have : (ReductionPreimageSubgroup hp B c).FiniteIndex := ⟨Nc_index_ne_zero hp B c⟩
  have hdim := dim_le_index (rr L) (integralRestriction_mul L) (ReductionPreimageSubgroup hp B c) a2 hN hspan
  have hcnt := index_reductionPreimageSubgroup_mul_card_le hp B c
  have hTb := pow_le_card_reducedPolynomialUnits hp B hind c hc
  have h1 : (ReductionPreimageSubgroup hp B c).index * x.q ^ ((c - 1) * n) ≤ x.q ^ (n + c * (n * (n - 1))) * x.q ^ ((c - 1) * n) := by
    calc (ReductionPreimageSubgroup hp B c).index * x.q ^ ((c - 1) * n) ≤ (ReductionPreimageSubgroup hp B c).index * Nat.card (PolynomialUnitsImage hp B c) :=
          Nat.mul_le_mul_left _ hTb
      _ ≤ x.q ^ (c * (n * n)) := hcnt
      _ = _ := by rw [← pow_add, add_comm, exp_id c n hc hn]
  exact hdim.trans (Nat.le_of_mul_le_mul_right h1 (pow_pos (Nat.pos_of_ne_zero q_ne) _))

end ArtinGaloisProofs.InducingDimensionUpperBound
