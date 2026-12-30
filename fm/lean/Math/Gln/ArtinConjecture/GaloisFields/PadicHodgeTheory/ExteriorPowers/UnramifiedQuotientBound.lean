import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.ExteriorPowers.Weights
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.Spanning
set_option autoImplicit false
open Matrix PadicHodge PadicHodge.G PadicHodge.W Finset

noncomputable section
namespace ArtinGaloisProofs.ExteriorTwistWeilDeligneProof
variable {p : ℕ} [Fact p.Prime]

theorem ex_quot {m : ℕ} (V : Submodule (Qp p) (Fin m → Qp p)) {e : ℕ}
    (he : Module.finrank (Qp p) ((Fin m → Qp p) ⧸ V) = e) :
    ∃ (q : Matrix (Fin e) (Fin m) (Qp p)) (s : Matrix (Fin m) (Fin e) (Qp p)), q * s = 1 ∧
      ∀ x, q *ᵥ x = 0 ↔ x ∈ V := by
  let bQ := Module.finBasisOfFinrankEq (Qp p) _ he
  let L : (Fin m → Qp p) →ₗ[Qp p] (Fin e → Qp p) := bQ.equivFun.toLinearMap ∘ₗ V.mkQ
  have hs : Function.Surjective L := bQ.equivFun.surjective.comp V.mkQ_surjective
  obtain ⟨s', hs'⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hs)
  refine ⟨LinearMap.toMatrix' L, LinearMap.toMatrix' s', ?_, fun x => ?_⟩
  · rw [← LinearMap.toMatrix'_comp, hs', LinearMap.toMatrix'_id]
  · rw [LinearMap.toMatrix'_mulVec]
    simp [L, Submodule.Quotient.mk_eq_zero]

theorem unr_le {m : ℕ} {H : Subgroup (Γ p)} (ρ : LRep p m) (hρ : IsRepL H ρ) (δ : Γ p) (w : Fin m → ℤ)
    (hb : HasWeightEigenbasis₂ ρ δ w) (hw : (univ.filter fun k => w k = 0).card ≤ 1) : ArtinGalois.Data.UnrQuot H ρ ≤ 1 := by
  classical
  refine csSup_le' ?_
  rintro e ⟨V, hV, hI, he⟩
  obtain ⟨q, s, qs, hq⟩ := ex_quot V he
  have key : ∀ g ∈ H, q * (ρ g).val * s * q = q * (ρ g).val := fun g hg => by
    refine Matrix.toLin'.injective (LinearMap.ext fun x => ?_)
    simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
    have h1 : x - s *ᵥ (q *ᵥ x) ∈ V := (hq _).1 (by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, qs, Matrix.one_mulVec, sub_self])
    have h2 := (hq _).2 (hV g hg _ h1)
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, sub_eq_zero] at h2
    exact h2.symm
  obtain ⟨τ, hτ, tτ⟩ := PerfectRingCohomology.PhiModuleAlgebra.ex_rep hρ q s qs fun a ha b _ => by
    rw [show q * (ρ a).val * s * (q * (ρ b).val * s) = q * (ρ a).val * s * q * (ρ b).val * s by
      simp only [Matrix.mul_assoc], key a ha]
    simp only [Matrix.mul_assoc]
  have rel : ∀ g ∈ H, (τ g).val * q = q * (ρ g).val := fun g hg => by rw [tτ g hg, key g hg]
  have hunr : ∀ g ∈ H, Deg g 0 0 → τ g = 1 := fun g hg hd => Units.ext (by
    have h3 : q * (ρ g).val = q := Matrix.toLin'.injective (LinearMap.ext fun x => by
      simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
      have := (hq _).2 (hI g hg hd x)
      rwa [Matrix.mulVec_sub, sub_eq_zero] at this)
    rw [tτ g hg, h3, qs, Units.val_one])
  obtain ⟨-, hτht⟩ := (local_admissibility_laws p).unr e H τ hτ hunr
  obtain ⟨a', ha', hb'⟩ := exists_hodgeTateBasis_of_card_eq hρ.1 (hτht δ) (by simp)
  have a0 : ∀ k, a' k = 0 := fun k =>
    Multiset.eq_of_mem_replicate (ha' ▸ Multiset.mem_map_of_mem a' (Finset.mem_univ_val k))
  obtain ⟨U1, A, hU1, hA⟩ := hb
  obtain ⟨U2, B, hU2, hB⟩ := hb'
  obtain ⟨U3, hU3, v⟩ := open_fin (ι := Fin e × Fin m)
    (P := fun z (g : Γ p) => g (δ⁻¹ (q z.1 z.2)) = δ⁻¹ (q z.1 z.2)) fun _ => open_stab _
  let Q := q.map (cI δ)
  have hQ : ∀ g ∈ U3, Q.map (σC g) = Q := fun g hg => by
    ext x y; exact (σC_coe g _).trans (congrArg _ (v g hg (x, y)))
  let Y := B⁻¹.val * Q * A.val
  have hY : ∀ g ∈ H ⊓ U1 ⊓ U2 ⊓ U3, Y.map (σC g) * diagonal (fun l => eC g ^ w l) = Y := fun g hg => by
    have g1 := hA g hg.1.1.2
    have g2 := hB g hg.1.2
    simp only [a0, zpow_zero, Matrix.diagonal_one, Matrix.mul_one] at g2
    have g3 : (τ g).val.map (cI δ) * Q = Q * (ρ g).val.map (cI δ) := by
      simp only [Q, ← Matrix.map_mul, rel g hg.1.1.1]
    have e1 : B.val * Y = Q * A.val := by simp only [Y, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
    have hc : B.val * (Y.map (σC g) * diagonal (fun l => eC g ^ w l)) = B.val * Y := by
      calc B.val * (Y.map (σC g) * diagonal (fun l => eC g ^ w l))
          = (τ g).val.map (cI δ) * (B.val * Y).map (σC g) * diagonal (fun l => eC g ^ w l) := by
            rw [show (B.val * Y).map (σC g) = B.val.map (σC g) * Y.map (σC g) from Matrix.map_mul]
            conv_lhs => rw [← g2]
            simp only [Matrix.mul_assoc]
        _ = Q * ((ρ g).val.map (cI δ) * A.val.map (σC g) * diagonal (fun l => eC g ^ w l)) := by
            rw [e1, Matrix.map_mul, hQ g hg.2, ← Matrix.mul_assoc, g3]
            simp only [Matrix.mul_assoc]
        _ = B.val * Y := by rw [g1, e1]
    have := congrArg (B⁻¹.val * ·) hc
    simpa only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] using this
  have H0o : IsOpen ((H ⊓ U1 ⊓ U2 ⊓ U3 : Subgroup (Γ p)) : Set (Γ p)) :=
    ((hρ.1.inter hU1).inter hU2).inter hU3
  have hz : ∀ j k, w k ≠ 0 → Y j k = 0 := fun j k hk => by
    refine (tate _ H0o (Y j k)).2 (-w k) (neg_ne_zero.2 hk) fun g hg => ?_
    have := congrFun (congrFun (hY g hg) j) k
    rw [Matrix.mul_diagonal, Matrix.map_apply] at this
    have hx := zpow_ne_zero (w k) (cyclotomicCharacter_padicComplex_ne_zero g)
    rw [coe_epsL_zpow_eq_eC_zpow, _root_.zpow_neg, eq_inv_mul_iff_mul_eq₀ hx, mul_comm]
    exact this
  let S := s.map (cI δ)
  have QS : Q * S = 1 := by
    simp only [Q, S, ← Matrix.map_mul, qs, Matrix.map_one _ (map_zero _) (map_one _)]
  have YZ : Y * (A⁻¹.val * S * B.val) = 1 := by
    simp only [Y, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc A.val, Units.mul_inv, Matrix.one_mul, ← Matrix.mul_assoc Q, QS, Matrix.one_mul,
      Units.inv_mul]
  let P : Matrix (Fin m) (Fin m) ℂ_[p] := diagonal fun k => if w k = 0 then 1 else 0
  have YP : Y * P = Y := by
    ext j k
    rw [Matrix.mul_diagonal]
    by_cases hk : w k = 0
    · simp [hk]
    · simp [hk, hz j k hk]
  have r1 : (1 : Matrix (Fin e) (Fin e) ℂ_[p]).rank ≤ P.rank := by
    rw [← YZ, ← YP]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  rw [Matrix.rank_one, Fintype.card_fin, Matrix.rank_diagonal, Fintype.card_subtype] at r1
  refine r1.trans (le_of_eq_of_le ?_ hw)
  congr 1
  ext k
  simp

end ArtinGaloisProofs.ExteriorTwistWeilDeligneProof
