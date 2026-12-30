import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.FormTransportLemmas

namespace AbsoluteGrothendieck.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem logFormPullbackAt_semilinear_transport (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) {KK KK' Γ Γ' : Type} [Field KK] [Algebra (Qb p) KK]
    [Field KK'] [Algebra (Qb p) KK'] (σ : padicAbsGaloisGroup p) (φ : KK ≃+* KK')
    (hφ : ∀ s, φ (algebraMap (Qb p) KK s) = algebraMap (Qb p) KK' (σ s)) (x : KK)
    (act : Γ → KK → KK) (act' : Γ' → KK' → KK') (Q : Set Γ) (Q' : Set Γ') (t : Γ' → Γ)
    (hQ : ∀ d, d ∈ Q' → t d ∈ Q) (hact : ∀ d z, act' d (φ z) = φ (act (t d) z)) {h m : ℕ}
    (c : Fin h → ℂ_[p]) (P : Γ → Fin h → ℤ_[p]) (a : Fin m → ℂ_[p]) (g : Fin m → KK)
    (hD : LogFormPullbackAt p x act Q c P a g) :
    LogFormPullbackAt p (φ x) act' Q' (fun i => chi p σ * σ • c i) (fun d => P (t d)) (fun i => σ • a i)
      (fun i => φ (g i)) := by
  intro n G io' q' L x0 F hL D hs hx hxL hD' hEv
  obtain ⟨γ, hn, h2, h3⟩ := exists_isometric_semilinear_aut_fixing_theta hE G σ⁻¹
  have hγ : IsIsometricSemilinearAut G γ := ⟨σ⁻¹, hn, h2, h3⟩
  have h2' : ∀ b, γ.symm (G.io b) = G.io (σ • b) := fun b => by
    apply γ.injective
    rw [γ.apply_symm_apply, h2]
    congr 1
    exact (inv_smul_smul σ b).symm
  have h3' : ∀ k, γ.symm (G.θ k) = G.θ k := fun k => by
    apply γ.injective; rw [γ.apply_symm_apply, h3]
  have hn' : ∀ b, ‖γ.symm b‖ = ‖b‖ := fun b => by
    conv_rhs => rw [← γ.apply_symm_apply b]
    rw [hn]
  have hθ1 : ∀ k, γ.toRingHom (G.θ k) = ∑ l, G.θ l * G.io ((1 : Matrix (Fin n) (Fin n) ℂ_[p]) l k) :=
    fun k => by rw [sum_theta_mul_io_one_matrix]; exact h3 k
  have hθ2 : ∀ k, γ.symm.toRingHom (G.θ k) = ∑ l, G.θ l * G.io ((1 : Matrix (Fin n) (Fin n) ℂ_[p]) l k) :=
    fun k => by rw [sum_theta_mul_io_one_matrix]; exact h3' k
  have N1 := hN n n h G G σ⁻¹ 1 γ.toRingHom hn h2 hθ1
  have N2 := hN n n h G G σ 1 γ.symm.toRingHom hn' h2' hθ2
  obtain ⟨π, hπ⟩ := N1.1
  obtain ⟨π2, hπ2⟩ := N2.1
  have hππ : ∀ τ, π (π2 τ) = τ := fun τ => by
    apply Subtype.ext
    apply RingEquiv.ext
    intro b
    apply γ.injective
    have e1 := hπ (π2 τ) b
    have e2 := hπ2 τ (γ b)
    simp only [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply] at e1 e2
    rw [e1, ← e2, γ.apply_symm_apply]
  let io : KK →+* G.CC := γ.toRingHom.comp (io'.comp φ.toRingHom)
  have hio : ∀ z, io z = γ (io' (φ z)) := fun z => rfl
  let q : G.De → Γ := fun τ => t (q' (π τ))
  have hs1 : ∀ s : Qb p, io (algebraMap (Qb p) KK s) = G.io (algebraMap (Qb p) ℂ_[p] s) := fun s => by
    rw [hio, hφ, hs, algebraMap_galois_apply_eq_smul, h2]
    congr 1
    exact inv_smul_smul σ _
  have hx1 : io x ∉ G.C' := by rw [hio, isometricSemilinearAut_mem_constants_iff hγ]; exact hx
  have hxL1 : io x ∈ L.map γ.toRingHom := by rw [hio]; exact Subfield.mem_map.2 ⟨_, hxL, rfl⟩
  have hEv1 : G.HoldsOnOpenGaussSubgroup fun τ => q τ ∈ Q ∧ ∀ z, τ.1 (io z) = io (act (q τ) z) := by
    refine gaussField_ev_mono (gaussField_ev_comp_of_semilinearAut hγ π (fun τ b => hπ τ b) _ hEv) fun τ ⟨hq1, hq2⟩ => ⟨hQ _ hq1, fun z => ?_⟩
    rw [hio, hio, ← hact, ← hq2]
    exact (hπ τ _).symm
  obtain ⟨hG, hk⟩ := hD n G io q _ _ _ (genOver_map_semilinearAut hγ hL) _ hs1 hx1 hxL1 (isLogDerivations_conj_semilinearAut hγ hL hD') hEv1
  let P0 : G.De → Fin h → ℤ_[p] := fun τ => P (t (q' τ))
  have hG0 : G.IsContinuousHomOnOpenSubgroup P0 := by
    have := ((N2.2 π2 (fun τ b => hπ2 τ b)) _ hG).1
    convert this using 2 with τ
    simp only [q, P0, hππ]
  have hy1 : ∀ i k, G.hy (fun τ => P (q τ)) i k = G.io (chi p σ) * γ (G.hy P0 i k) := fun i k => by
    have e := ((N1.2 π (fun τ b => hπ τ b)) P0 hG0).2 i k
    rw [sum_mul_io_one_matrix] at e
    have e' : G.io (chi p σ) * (G.io (chi p σ⁻¹) * G.hy (fun τ => P0 (π τ)) i k) =
        G.io (chi p σ) * γ (G.hy P0 i k) := by rw [e]; rfl
    rw [← mul_assoc, ← map_mul, chi_mul_chi_inv, map_one, one_mul] at e'
    exact e'
  refine ⟨hG0, fun k => ?_⟩
  have e := congrArg γ.symm (hk k)
  simp only [GaussField₂.frm, map_mul, map_sum, hy1, hio, γ.symm_apply_apply, h2', absGalois_smul_chi, h3'] at e
  simp only [GaussField₂.frm, map_mul]
  rw [← e]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

end
end AbsoluteGrothendieck.CrossedProductTowers.OM
