import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.DeRhamCoefficients
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Statements

open Matrix
open scoped TensorProduct Classical
namespace PadicHodge.G
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem isRepL_of {E : PadicCoeffField p} {H : Subgroup (Γ p)} {ρ : Γ p → GL (Fin n) (OE E)} (op : IsOpen (H : Set (Γ p)))
    (hom : ∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * ρ b)
    (cont : ∀ k : ℕ, ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧
      ∀ g ∈ U, g ∈ H → ∀ i j, (p : OE E) ^ k ∣ ((ρ g).val - 1) i j) : IsRepL H (toL ρ) := by
  refine ⟨op, fun a ha b hb => by simp only [toL, hom a ha b hb, map_mul], fun g hg => ?_⟩
  refine continuousWithinAt_pi.2 fun i => continuousWithinAt_pi.2 fun j => ?_
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (norm_p_lt (p := p))
  obtain ⟨U, hU, h⟩ := cont k
  have h1 : (fun x => g⁻¹ * x) ⁻¹' U ∈ nhds g :=
    (hU.preimage (continuous_const.mul continuous_id)).mem_nhds (by simp [U.one_mem])
  filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with x hx hxH
  have h2 : g⁻¹ * x ∈ H := mul_mem (inv_mem hg) hxH
  have e : (ρ x).val - (ρ g).val = (ρ g).val * ((ρ (g⁻¹ * x)).val - 1) := by
    rw [Matrix.mul_sub, ← Units.val_mul, ← hom _ hg _ h2, mul_inv_cancel_left, Matrix.mul_one]
  have h3 : (p : OE E) ^ k ∣ ((ρ x).val - (ρ g).val) i j := by
    rw [e, Matrix.mul_apply]
    exact Finset.dvd_sum fun l _ => (h _ hx h2 l j).mul_left _
  rw [dist_eq_norm]
  exact ((p_pow_dvd_integers_iff_norm_le E k _).1 h3).trans_lt hk

theorem real_HT (hB : T.BdRPlusProperties p) (E E' : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (h : E ≤ E')
    (lam : Sg E → Fin n → ℕ) (δ : Dat lam (inc h)) (H ρ) [FiniteDimensional ℚ_[p] E'] (hg : GalOn δ H ρ)
    (γ : Γ p) (σ : Sg E) (hσ : ∀ a : E, γ (σ a) = a) :
    HasHT H (toL ρ) γ (Finset.univ.val.map fun l => (lam σ l : ℤ)) := by
  obtain ⟨t, ht, htσ, -⟩ := hB.t
  rw [← coe_algClosureToBdRPlus] at htσ
  have t0 : t ≠ 0 := ht.ne_zero_iff.2 xB_ne_zero
  obtain ⟨u, hu⟩ := ht
  have hA := integers_isCoefficientRing E'
  obtain ⟨U, hU, hUf⟩ := open_fix E'
  let τ : Sg E' := ((γ⁻¹ : Γ p) : Qp p →ₐ[ℚ_[p]] Qp p).comp E'.val
  have hτ : τ.comp (IntermediateField.inclusion h) = σ := AlgHom.ext fun a => γ.symm_apply_eq.2 (hσ a).symm
  have hD : (Del lam (inc h)).map (piD τ) = diagonal fun l => xiBdRPlus p ^ lam σ l := by
    rw [Del, diagonal_map (map_zero _)]
    congr 1; ext l
    simp [deRhamProj_coeffInclusion, hτ, deRhamProj_embeddingIdempotent, deRhamProj_xi]
  let N := δ.M.val.map (piD τ) * diagonal fun l => u.val ^ lam σ l
  have hN : (δ.M.val * Del lam (inc h)).map (piD τ) = N * diagonal fun l => t ^ lam σ l := by
    rw [Matrix.map_mul, hD, Matrix.mul_assoc, diagonal_mul_diagonal]
    simp only [← mul_pow, mul_comm u.val, hu]
  have hcont : Continuous (MulAut.conj γ).toMonoidHom :=
    (continuous_const.mul continuous_id).mul continuous_const
  refine hasHT_of_invariant_columns γ hg.op (isRepL_of hg.op hg.hom hg.cont).2.1 hU
    (fun v hv g _ => Matrix.ext fun i j => hUf v hv _ ((ρ g).val i j).2.1)
    (H' := H ⊓ U.comap (MulAut.conj γ).toMonoidHom) (hg.op.inter (hU.preimage hcont)) inf_le_left
    (N.map (thD p)) (IsUnit.map (thD p).mapMatrix ((δ.M.isUnit.map (piD τ).mapMatrix).mul ?_)) _ fun g hgH l => ?_
  · rw [isUnit_iff_isUnit_det, det_diagonal]
    exact IsUnit.prod_iff.2 fun l _ => u.isUnit.pow _
  have e1 : (g : Qp p →ₐ[ℚ_[p]] Qp p).comp τ = τ := AlgHom.ext fun a => by
    have := hUf _ (show γ * g * γ⁻¹ ∈ U from hgH.2) a a.2
    exact γ.eq_symm_apply.2 this
  have e2 : ∀ y, piD τ (gD _ g y) = σDp g (piD τ y) := fun y => by
    conv_lhs => rw [← e1, deRhamProj_galois]
  have e3 : (ρ g).val.map ((coeffAinfToBdRPlus p _).comp (aR p _)) * (δ.M.val * Del lam (inc h)).map (gD _ g) =
      δ.M.val * Del lam (inc h) := by
    rw [← δ.lat, Matrix.map_mul, hg.fixγ g hgH.1, ← Matrix.mul_assoc, ← coe_bmaxToDeRham_eq_iota hA]
    have a1 : ∀ y, io hA ((mσ _ g).B y) = gD _ g (io hA y) := fun y => io_naturality hA hA _ _ y
    refine congrArg (· * δ.γ.val) ?_
    conv_rhs => rw [← hg.inv g hgH.1, Matrix.map_mul]
    exact congrArg₂ (· * ·) (Matrix.ext fun i j => (io_rB_eq_rD hA _).symm) (Matrix.ext fun i j => (a1 _).symm)
  have e4 := congrArg (·.map (piD τ)) e3
  simp only [hN] at e4
  have e7 : ∀ X : Matrix (Fin n) (Fin n) _, (X.map (gD _ g)).map (piD τ) = (X.map (piD τ)).map (σDp g) :=
    fun X => Matrix.ext fun i j => e2 _
  rw [Matrix.map_mul, e7, hN, Matrix.map_mul, ← Matrix.mul_assoc, diagonal_map (map_zero _)] at e4
  ext i
  have e5 := congrFun (congrFun e4 i) l
  rw [mul_diagonal, mul_diagonal, map_pow, htσ, mul_pow, ← mul_assoc] at e5
  have e6 := congrArg (thD p) (mul_right_cancel₀ (pow_ne_zero _ t0) e5)
  simp only [map_mul, map_pow, thetaBdR_algClosureToBdRPlus, Matrix.mul_apply, map_sum, Matrix.map_apply, thetaBdR_galois, RingHom.comp_apply,
    deRhamProj_coeff] at e6
  rw [mul_comm] at e6
  simp only [twistedSemilinearAction, zpow_natCast, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
  exact e6

theorem _root_.PadicHodge.real (hB : T.BdRPlusProperties p) (hC : T.CrysMax p)
    (hL : ∀ n (H : Subgroup (Γ p)) (ρ : LRep p n), Crys H ρ → DeR H ρ) : T.Real p := by
  intro n E E' _ h lam δ H ρ hE hg
  have h1 : Crys H (toL ρ) := (hC n E' H ρ hE (isRepL_of hg.op hg.hom hg.cont)).2
    ⟨E', le_rfl, δ.P, δ.Q, δ.c, 0, hE, δ.PQ, fun g hh => by rw [pow_zero, one_smul]; exact hg.inv g hh⟩
  exact ⟨h1, hL _ _ _ h1, real_HT hB E E' h lam δ H ρ hg⟩
theorem _root_.PadicHodge.real' (hB : T.BdRPlusProperties p) (hC : T.CrysMax p) (hL : T.HodgeTateDeRhamProperties p) : T.Real p :=
  PadicHodge.real hB hC hL.cris_dR
end
end PadicHodge.G
