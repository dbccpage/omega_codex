import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionDuality.EigensectionPairing

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Du
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W71.EigensectionDuality₂ PowerSeries Matrix
noncomputable section

section Ring
variable {S : Type} [CommRing S] {g n : ℕ}

def isCuspChain (k : ProPSurfaceGroupDuality.Gen g n → S) : Prop := (∀ i, k (ProPSurfaceGroupDuality.ga i) = 0) ∧ ∀ i, k (ProPSurfaceGroupDuality.gb i) = 0

theorem bf_eq_zero_of_cusp_chain_left (hC : ProPSurfaceGroupDuality.CompactSupportCohomologyCone) (u : ProPSurfaceGroupDuality.Gen g n → Sˣ) (hrel : ProPSurfaceGroupDuality.surfaceRelator₄ u = 1)
    (hc : ∀ c, u (ProPSurfaceGroupDuality.gx c) = 1) {k : ProPSurfaceGroupDuality.Gen g n → S} (hk : isCuspChain k) (h' : ProPSurfaceGroupDuality.Gen g n → S) :
    ProPSurfaceGroupDuality.bf u k h' = 0 := by
  have h1 := ((hC S g n u hrel).2.2.2.2.2.2 k 0).mpr (by
    rw [zero_smul, sub_zero]
    exact ⟨hk.1, hk.2, fun c => by rw [ProPSurfaceGroupDuality.bd, hc, Units.val_one, sub_self, zero_mul]⟩)
  rw [ProPSurfaceGroupDuality.bf, h1, zero_smul, dotProduct_zero]

theorem Bf_mulVec_cusp_eq_zero (u : ProPSurfaceGroupDuality.Gen g n → Sˣ) (hc : ∀ c, u (ProPSurfaceGroupDuality.gx c) = 1) (h : ProPSurfaceGroupDuality.Gen g n → S) (c : Fin n) :
    (ProPSurfaceGroupDuality.ChainToCochainMatrix u *ᵥ h) (ProPSurfaceGroupDuality.gx c) = 0 := by
  classical
  rw [ProPSurfaceGroupDuality.ChainToCochainMatrix, ← mulVec_mulVec, mulVec_diagonal]
  simp [ProPSurfaceGroupDuality.jd, hc]

theorem bf_eq_zero_of_cusp_chain_right (u : ProPSurfaceGroupDuality.Gen g n → Sˣ) (hc : ∀ c, u (ProPSurfaceGroupDuality.gx c) = 1) (h : ProPSurfaceGroupDuality.Gen g n → S)
    {k : ProPSurfaceGroupDuality.Gen g n → S} (hk : isCuspChain k) : ProPSurfaceGroupDuality.bf u h k = 0 := by
  unfold ProPSurfaceGroupDuality.bf dotProduct
  refine Finset.sum_eq_zero fun t _ => ?_
  rcases t with i | i | c
  · rw [hk.1 i, zero_mul]
  · rw [hk.2 i, zero_mul]
  · rw [Bf_mulVec_cusp_eq_zero u hc h c, mul_zero]

theorem cusp_chain_comp_ringHom {S' : Type} [CommRing S'] (θ : S →+* S') {k : ProPSurfaceGroupDuality.Gen g n → S} (hk : isCuspChain k) :
    isCuspChain (θ ∘ k) :=
  ⟨fun i => by rw [Function.comp_apply, hk.1 i, map_zero], fun i => by rw [Function.comp_apply, hk.2 i, map_zero]⟩

theorem smul_sub_smul_relator_isCuspChain (hC : ProPSurfaceGroupDuality.CompactSupportCohomologyCone) (ι : S →+* S)
    (u : ProPSurfaceGroupDuality.Gen g n → Sˣ) (hrel : ProPSurfaceGroupDuality.surfaceRelator₄ u = 1) (hι : ∀ t, ι (u t) = ((u t)⁻¹ : Sˣ))
    (t0 : ProPSurfaceGroupDuality.Gen g n) (h : ProPSurfaceGroupDuality.Gen g n → S)
    (hh : ∀ h', ProPSurfaceGroupDuality.bd u ⬝ᵥ h' = 0 → ProPSurfaceGroupDuality.bf u h (ι ∘ h') = 0) :
    ∃ lam : S, isCuspChain (ι (ProPSurfaceGroupDuality.bd u t0) • h - lam • ProPSurfaceGroupDuality.rho u) := by
  classical
  have hb : ∀ t, ι (ProPSurfaceGroupDuality.bd u t) = ProPSurfaceGroupDuality.bd u⁻¹ t := fun t => by
    simp only [ProPSurfaceGroupDuality.bd, map_sub, map_one, hι, Pi.inv_apply]
  have h1 : ProPSurfaceGroupDuality.ChainToCochainMatrix u *ᵥ (ι (ProPSurfaceGroupDuality.bd u t0) • h) = (ProPSurfaceGroupDuality.ChainToCochainMatrix u *ᵥ h) t0 • ProPSurfaceGroupDuality.bd u⁻¹ := by
    funext t
    have h2 := hh (ProPSurfaceGroupDuality.bd u t0 • Pi.single t 1 - ProPSurfaceGroupDuality.bd u t • Pi.single t0 1) (by
      rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_single, dotProduct_single]
      simp only [smul_eq_mul]
      ring)
    have h3 : ι ∘ (ProPSurfaceGroupDuality.bd u t0 • (Pi.single t 1 : ProPSurfaceGroupDuality.Gen g n → S) - ProPSurfaceGroupDuality.bd u t • Pi.single t0 1) =
        ι (ProPSurfaceGroupDuality.bd u t0) • (Pi.single t 1 : ProPSurfaceGroupDuality.Gen g n → S) - ι (ProPSurfaceGroupDuality.bd u t) • Pi.single t0 1 := by
      funext i
      simp only [Function.comp_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, map_sub ι,
        map_mul ι, apply_ite ι, map_one ι, map_zero ι]
    rw [h3, ProPSurfaceGroupDuality.bf, sub_dotProduct, smul_dotProduct, smul_dotProduct, single_dotProduct, single_dotProduct] at h2
    rw [mulVec_smul, Pi.smul_apply, Pi.smul_apply, ← hb t]
    simp only [smul_eq_mul] at h2 ⊢
    linear_combination h2
  obtain ⟨e1, e2, -⟩ := ((hC S g n u hrel).2.2.2.2.2.2 _ _).mp h1
  exact ⟨(ProPSurfaceGroupDuality.ChainToCochainMatrix u *ᵥ h) t0, e1, e2⟩

end Ring

variable {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {g n R : ℕ}
  {A : ProPSurfaceGroupDuality.Gen g n → Fin R → PowerSeries CC}

theorem mem_span_cusps_iff_exists_cuspChain (w : Fin R → PowerSeries CC) :
    w ∈ Submodule.span (PowerSeries CC) (Set.range fun c : Fin n => A (ProPSurfaceGroupDuality.gx c)) ↔
      ∃ k, isCuspChain k ∧ chainImage A k = w := by
  have e : ∀ k : ProPSurfaceGroupDuality.Gen g n → PowerSeries CC, isCuspChain k → chainImage A k = ∑ c, k (ProPSurfaceGroupDuality.gx c) • A (ProPSurfaceGroupDuality.gx c) :=
    fun k hk => by
      funext r
      simp only [chainImage, Fintype.sum_sum_type, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_zero fun i _ => by rw [show k (Sum.inl i) = 0 from hk.1 i, zero_mul],
        Finset.sum_eq_zero fun i _ => by rw [show k (Sum.inr (Sum.inl i)) = 0 from hk.2 i, zero_mul],
        zero_add, zero_add]
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun ⟨m, hm⟩ => ⟨Sum.elim 0 (Sum.elim 0 m), ⟨fun _ => rfl, fun _ => rfl⟩, ?_⟩,
    fun ⟨k, hk, q⟩ => ⟨fun c => k (ProPSurfaceGroupDuality.gx c), by rw [← q, e k hk]⟩⟩
  rw [e _ ⟨fun _ => rfl, fun _ => rfl⟩, ← hm]
  rfl

theorem chainImage_smul (a : PowerSeries CC) (k : ProPSurfaceGroupDuality.Gen g n → PowerSeries CC) : chainImage A (a • k) = a • chainImage A k := by
  funext r
  simp only [chainImage, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem chainImage_add (h h' : ProPSurfaceGroupDuality.Gen g n → PowerSeries CC) : chainImage A (h + h') = chainImage A h + chainImage A h' := by
  funext r
  simp [chainImage, add_mul, Finset.sum_add_distrib]

theorem coeff_one_bf_cusp_chains_eq_zero (hC : ProPSurfaceGroupDuality.CompactSupportCohomologyCone) (u : ProPSurfaceGroupDuality.Gen g n → (PowerSeries CC)ˣ) (hrel : ProPSurfaceGroupDuality.surfaceRelator₄ u = 1)
    (hc : ∀ c, u (ProPSurfaceGroupDuality.gx c) = 1) {k k' : ProPSurfaceGroupDuality.Gen g n → PowerSeries CC} (hk : isCuspChain k) (hk' : isCuspChain k')
    (v v' : ProPSurfaceGroupDuality.Gen g n → PowerSeries CC) :
    coeff 1 (ProPSurfaceGroupDuality.bf u (k + (X : PowerSeries CC) • v) ((rescale (-1 : CC)) ∘ (k' + (X : PowerSeries CC) • v'))) = 0 := by
  rw [chainForm_bf_add_left, bf_eq_zero_of_cusp_chain_left hC u hrel hc hk, zero_add, chainForm_bf_smul_left, rescale_neg_one_comp_add_smul, chainForm_bf_add_right,
    bf_eq_zero_of_cusp_chain_right u hc _ (cusp_chain_comp_ringHom _ hk'), zero_add, chainForm_bf_smul_right, coeff_succ_X_mul, rescale_X]
  simp

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Du
