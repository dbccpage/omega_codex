import Gln.ArtinConjecture.GaloisFields.LFunctions.PairSeries.FrobeniusRoots
import Gln.ArtinConjecture.GaloisFields.Families.LocalParameters.GammaFactors
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_l1d
open LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.SmallParameterLocalFactorBounds
variable {x : LocalCorrespondence.LF} {m n : ℕ}

theorem nrm_zero (s : ℂ) {w : x.W} (h : deg w = 0) : nrm s w = 1 := by simp [nrm, h]

theorem nrm_frob (s : ℂ) {Φ : x.W} (h : deg Φ = -1) : nrm s Φ = (x.q : ℂ) ^ (-s) := by simp [nrm, h]

theorem ess_cases {U : WD x n} (hU : U.IsEssentiallyDiscreteParameter 0) {Φ : x.W} (hΦ : deg Φ = -1) :
    (∀ a, (∀ w, deg w = 0 → U.ρ w *ᵥ a = a) → a = 0) ∨
    ∃ (k : ℕ) (c : ℂ) (b : Module.Basis (Fin (k + 1)) ℂ (Fin n → ℂ)), ‖c‖ = 1 ∧
      (∀ l : Fin (k + 1), U.ρ Φ *ᵥ b l = (coef x k l Φ * c) • b l ∧ ∀ w, deg w = 0 → U.ρ w *ᵥ b l = b l) ∧
      (∀ l : Fin k, U.N *ᵥ b l.castSucc = b l.succ) ∧ U.N *ᵥ b (Fin.last k) = 0 := by
  obtain ⟨⟨m, k, V, hV, hn, j, hsp, hρ⟩, hdet⟩ := hU
  have htop := monodromy_pow_mul_eq_zero hV hn hρ
  have hb := comb_bij hn hsp htop
  have hd : ‖(V.ρ Φ).det‖ = 1 := norm_det_base hV hn hb hρ Φ hΦ (by rw [hdet, norm_nrm]; simp)
  have hl : ∀ (l : ℕ) w a, U.ρ w *ᵥ ((U.N ^ l * j) *ᵥ a) = coef x k l w • ((U.N ^ l * j) *ᵥ (V.ρ w *ᵥ a)) := by
    intro l w
    induction l with
    | zero =>
      intro a
      rw [pow_zero, Matrix.one_mul, Matrix.mulVec_mulVec, hρ, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
      simp [coef]
    | succ l ih =>
      intro a
      rw [pow_succ', Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, U.rel, Matrix.smul_mulVec,
        ← Matrix.mulVec_mulVec, ih a, Matrix.mulVec_smul, smul_smul, ← Matrix.mulVec_mulVec _ U.N]
      congr 1
      simp [coef, pow_succ']
      ring
  have h0 : ∀ (l : ℕ) w, deg w = 0 → coef x k l w = 1 := fun l w hw => by simp [coef, nrm_zero _ hw]
  have hstab : ∀ w, ∀ a ∈ V.inv, V.ρ w *ᵥ a ∈ V.inv := fun w a ha => by
    simp only [WD.inv, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
      Matrix.one_mulVec, sub_eq_zero] at ha ⊢
    intro u hu
    have e : u * w = w * (w⁻¹ * u * w) := by group
    rw [Matrix.mulVec_mulVec, ← map_mul, e, map_mul, ← Matrix.mulVec_mulVec,
      ha _ (by simp only [ArtinGaloisProofs.SmallParameterLocalFactorBounds.deg_mul, deg_inv, hu]; ring)]
  rcases hV.2 V.inv hstab with hinv | hinv
  · left
    intro a ha
    obtain ⟨c, rfl⟩ := hb.2 a
    have : ∀ i, c i = 0 := fun i => by
      have : c i ∈ V.inv := by
        simp only [WD.inv, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
          Matrix.one_mulVec, sub_eq_zero]
        intro w hw
        refine congr_fun (hb.1 (a₁ := fun i => V.ρ w *ᵥ c i) (a₂ := c) ?_) i
        rw [← ha w hw, comb_apply, comb_apply, Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [hl, h0 _ w hw, one_smul]
      simpa [hinv] using this
    rw [funext this]
    exact map_zero _
  · right
    have hI : ∀ w, deg w = 0 → ∀ a, V.ρ w *ᵥ a = a := fun w hw a => by
      have : a ∈ V.inv := hinv ▸ Submodule.mem_top
      simp only [WD.inv, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
        Matrix.one_mulVec, sub_eq_zero] at this
      exact this w hw
    have : NeZero m := ⟨hV.1.ne'⟩
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (V.ρ Φ).mulVecLin
    obtain ⟨a, ha⟩ := hc.exists_hasEigenvector
    have hca : V.ρ Φ *ᵥ a = c • a := ha.apply_eq_smul
    have hc0 : c ≠ 0 := by
      rintro rfl
      refine ha.2 ?_
      have := congrArg (V.ρ Φ⁻¹ *ᵥ ·) hca
      simpa [Matrix.mulVec_mulVec, ← map_mul] using this
    have hz : ∀ z : ℤ, V.ρ (Φ ^ z) *ᵥ a = (c ^ z) • a := by
      intro z
      induction z using Int.induction_on with
      | zero => simp
      | succ z ih =>
        rw [_root_.zpow_add_one, map_mul, ← Matrix.mulVec_mulVec, hca, Matrix.mulVec_smul, ih, smul_smul, zpow_add_one₀ hc0]
        ring_nf
      | pred z ih =>
        have hi : V.ρ Φ⁻¹ *ᵥ a = c⁻¹ • a := by
          have := congrArg (fun v => c⁻¹ • (V.ρ Φ⁻¹ *ᵥ v)) hca
          simpa [Matrix.mulVec_mulVec, ← map_mul, Matrix.mulVec_smul, smul_smul, hc0] using this.symm
        rw [_root_.zpow_sub_one, map_mul, ← Matrix.mulVec_mulVec, hi, Matrix.mulVec_smul, ih, smul_smul, zpow_sub_one₀ hc0,
          mul_comm c⁻¹]
    have hst : ∀ w, ∀ v ∈ Submodule.span ℂ {a}, V.ρ w *ᵥ v ∈ Submodule.span ℂ {a} := fun w v hv => by
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hv
      have e : w = Φ ^ (-deg w) * (Φ ^ deg w * w) := by group
      rw [Matrix.mulVec_smul, e, map_mul, ← Matrix.mulVec_mulVec,
        hI (Φ ^ deg w * w) (by rw [ArtinGaloisProofs.SmallParameterLocalFactorBounds.deg_mul, deg_zpow, hΦ]; ring), hz]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a))
    have htp : Submodule.span ℂ {a} = ⊤ := (hV.2 _ hst).resolve_left fun h => ha.2 (by simpa using h)
    have hm : m = 1 := by
      have := finrank_span_singleton (K := ℂ) ha.2
      rw [htp, finrank_top, Module.finrank_fin_fun] at this
      exact this
    subst hm
    have hcn : ‖c‖ = 1 := norm_eig V hV Φ hΦ hd c a ha.2 (Or.inl hca)
    let v : Fin (k + 1) → Fin n → ℂ := fun l => (U.N ^ l.val * j) *ᵥ a
    have hli : LinearIndependent ℂ v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg l
      have e : comb U j k (fun l => g l • a) = comb U j k 0 := by
        rw [map_zero, comb_apply, ← hg]
        simp [v, Matrix.mulVec_smul]
      have := congr_fun (hb.1 e) l
      exact (smul_eq_zero.1 this).resolve_right ha.2
    let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hn])
    have hbv : ∀ l, b l = v l := fun l => by simp [b]
    refine ⟨k, c, b, hcn, fun l => ⟨?_, fun w hw => ?_⟩, fun l => ?_, ?_⟩
    · rw [hbv, hl, hca, Matrix.mulVec_smul, smul_smul]
    · rw [hbv, hl, hI w hw, h0 _ w hw, one_smul]
    · simp [hbv, v, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ']
    · simp [hbv, v, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ', htop]

theorem sum_tw {k : ℕ} {d : Fin k → ℕ} {V : ∀ i, WD x (d i)} {s : Fin k → ℂ} {U : WD x n} (h : WD.IsSum V s U) :
    ∃ ψ : (∀ i, Fin (d i) → ℂ) ≃ₗ[ℂ] (Fin n → ℂ),
      (∀ c, U.N *ᵥ ψ c = ψ fun i => (V i).N *ᵥ c i) ∧
      ∀ w c, U.ρ w *ᵥ ψ c = ψ fun i => nrm (s i) w • ((V i).ρ w *ᵥ c i) := by
  obtain ⟨hn, j, hsp, hj⟩ := h
  let f : (∀ i, Fin (d i) → ℂ) →ₗ[ℂ] (Fin n → ℂ) := ∑ i, (j i).mulVecLin ∘ₗ LinearMap.proj i
  have hf : ∀ c, f c = ∑ i, j i *ᵥ c i := fun c => by simp [f, LinearMap.sum_apply]
  have hs : Function.Surjective f := by
    refine LinearMap.range_eq_top.1 ?_
    rw [eq_top_iff, ← hsp]
    refine iSup_le fun i => ?_
    rintro _ ⟨b, rfl⟩
    refine ⟨Pi.single i b, ?_⟩
    rw [hf, Finset.sum_eq_single i (fun o _ ho => by simp [ho]) (by simp)]
    simp
  have hi : Function.Injective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [Module.finrank_pi_fintype, hn])).2 hs
  refine ⟨LinearEquiv.ofBijective f ⟨hi, hs⟩, fun c => ?_, fun w c => ?_⟩
  · show U.N *ᵥ f c = f _
    simp only [hf, Matrix.mulVec_sum, Matrix.mulVec_mulVec, (hj _).1]
  · show U.ρ w *ᵥ f c = f _
    simp only [hf, Matrix.mulVec_sum, Matrix.mulVec_mulVec, (hj _).2 w, Matrix.smul_mulVec, Matrix.mulVec_smul]

end ArtinGaloisProofs.a12_l1d
