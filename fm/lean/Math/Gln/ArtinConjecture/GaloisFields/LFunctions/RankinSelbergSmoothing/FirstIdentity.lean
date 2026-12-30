import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergSmoothing.UniformSupport
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.RowSmoothingIdentity
open LocalHarmonicAnalysis.MirabolicRankinSelberg SymplecticTransfer

theorem box_cpt {x : LocalCorrespondence.LF} {j m : ℕ} (l : Fin j → ℕ) :
    IsCompact {u : Fin j × Fin m → x.K | ∀ p, ‖u p‖ ≤ (x.q : ℝ) ^ l p.1} := by
  have : {u : Fin j × Fin m → x.K | ∀ p, ‖u p‖ ≤ (x.q : ℝ) ^ l p.1} =
      Set.univ.pi fun p => Metric.closedBall (0 : x.K) ((x.q : ℝ) ^ l p.1) := by
    ext u; simp [Set.mem_pi]
  rw [this]; exact isCompact_univ_pi fun p => isCompact_closedBall _ _

theorem curry_cont {x : LocalCorrespondence.LF} {j m : ℕ} :
    Continuous fun u : Fin j × Fin m → x.K => (fun i k => u (i, k) : Fin j → Fin m → x.K) :=
  continuous_pi fun _ => continuous_pi fun _ => continuous_apply _

theorem smooth_mem {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {n m : ℕ} (hm : m ≤ n) (σ : LocalCorrespondence.Irr x n) (Λ : σ.V →ₗ[ℂ] ℂ)
    (a : σ.V) (l : Fin (n - m - 1) → ℕ) :
    ∃ z : σ.V, ArtinGalois.EllipticWhittakerLocal.boxSmoothing D n m l (fun g => Λ (σ.π g a)) = fun g => Λ (σ.π g z) := by
  have := D.haar
  have lc : IsLocallyConstant fun u : Fin (n - m - 1) × Fin m → x.K =>
      σ.π (lw hm (of fun i k => u (i, k))) a :=
    (SymplecticTransfer.LB.orb_lc σ.smooth a).comp_continuous ((continuous_lowerUnipotent₃ hm).comp curry_cont)
  obtain ⟨z, hz⟩ := LocalHarmonicAnalysis.GelfandKazhdan.ex_int lc (Measure.pi fun _ => D.dx) (box_cpt (m := m) l)
  refine ⟨z, funext fun g => ?_⟩
  rw [show Λ (σ.π g z) = (Λ ∘ₗ σ.π g) z from rfl, hz (Λ ∘ₗ σ.π g)]
  unfold ArtinGalois.EllipticWhittakerLocal.boxSmoothing
  refine setIntegral_congr_fun (box_cpt l).measurableSet fun u _ => ?_
  simp only [LinearMap.comp_apply]
  rw [blk_one hm, ← Units.val_mul, ev_unit, map_mul, Module.End.mul_apply]

theorem main : ArtinGalois.EllipticWhittakerLocal.BoxSmoothingZetaIdentity := by
  intro x D n m σ τ _ hmn _ _ V hV W' _
  obtain ⟨Λ, a, hΛ, rfl⟩ := hV
  obtain ⟨R, hR⟩ := supp D hmn σ Λ hΛ a
  refine ⟨R, 0, fun l hl => ?_⟩
  obtain ⟨z, hz⟩ := smooth_mem D hmn.le σ Λ a l
  refine ⟨by rw [hz]; exact ⟨Λ, z, hΛ, rfl⟩, fun s _ => ?_⟩
  unfold LocalCorrespondence.RankinSelbergIntegralLowerRank
  congr 1
  funext h
  congr 2
  have c : ∀ u : Fin 0 × Fin m → x.K, LocalCorrespondence.ev (ArtinGalois.EllipticWhittakerLocal.boxSmoothing D n m l fun g => Λ (σ.π g a)) (LocalCorrespondence.blk n h u) =
      ∫ u, LocalCorrespondence.ev (fun g => Λ (σ.π g a)) (LocalCorrespondence.blk n h u) ∂Measure.pi fun _ => D.dx := fun u => by
    rw [blk_val hmn.le h u, show (of fun a b => u (a, b) : Matrix (Fin 0) (Fin m) x.K) = 0 from
      Subsingleton.elim _ _, lowerUnipotent_zero₃, mul_one, ev_unit]
    unfold ArtinGalois.EllipticWhittakerLocal.boxSmoothing
    have e : ∀ u' : Fin (n - m - 1) × Fin m → x.K,
        (emb hmn.le h).val * LocalCorrespondence.blk n 1 u' = LocalCorrespondence.blk n h u' := fun u' => by
      rw [blk_one hmn.le, blk_val hmn.le, Units.val_mul]
    simp_rw [e]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun u' hu' => by_contra fun c =>
      hu' fun p => (hR h u' c p).trans (pow_le_pow_right₀ (SymplecticTransfer.one_lt_residueCard₇ x.v).le (hl p.1))
  rw [integral_congr_ae (ae_of_all _ c), integral_const]
  simp [Measure.real]

end ArtinGaloisProofs.RowSmoothingIdentity

theorem ArtinGalois.EllipticWhittakerLocal.boxSmoothingZetaIdentityClaim_holds : ArtinGalois.EllipticWhittakerLocal.BoxSmoothingZetaIdentityClaim := by
  unfold ArtinGalois.EllipticWhittakerLocal.BoxSmoothingZetaIdentityClaim
  exact ArtinGaloisProofs.RowSmoothingIdentity.main
