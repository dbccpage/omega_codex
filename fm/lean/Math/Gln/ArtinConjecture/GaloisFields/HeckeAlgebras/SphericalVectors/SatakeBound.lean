import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.SatakeBound
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SphericalVectors.SatakeExistence
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SatakeParameterBound

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {w : RamanujanSelberg.Pl k}

theorem T_ker (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n) (T : σ.V →ₗ[ℂ] (RamanujanSelberg.G k n → ℂ)) (hT0 : T ≠ 0)
    (hT : ∀ g y z, T (σ.π g y) z = T y (z * RamanujanSelberg.finitePlaceEmbedding w g)) : ∀ y, T y = 0 → y = 0 := by
  intro y hy0
  let W : Subrepresentation σ.π := ⟨LinearMap.ker T, fun g y' hy' => by
    rw [LinearMap.mem_ker] at hy' ⊢
    funext z
    rw [hT, hy']
    rfl⟩
  have hyW : y ∈ W.toSubmodule := LinearMap.mem_ker.2 hy0
  have := σ.irr
  rcases IsSimpleOrder.eq_bot_or_eq_top W with h | h
  · rw [h] at hyW
    exact (Submodule.mem_bot ℂ).1 hyW
  · exfalso
    apply hT0
    ext z : 1
    have hz : z ∈ W.toSubmodule := by rw [h]; exact Submodule.mem_top
    simpa using LinearMap.mem_ker.1 hz

theorem T_inj (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n) (T : σ.V →ₗ[ℂ] (RamanujanSelberg.G k n → ℂ)) (hT0 : T ≠ 0)
    (hT : ∀ g y z, T (σ.π g y) z = T y (z * RamanujanSelberg.finitePlaceEmbedding w g)) : Function.Injective T := by
  intro a b hab
  exact sub_eq_zero.1 (T_ker σ T hT0 hT _ (by rw [map_sub, hab, sub_self]))

theorem hecke_T (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n) (T : σ.V →ₗ[ℂ] (RamanujanSelberg.G k n → ℂ))
    (hT : ∀ g y z, T (σ.π g y) z = T y (z * RamanujanSelberg.finitePlaceEmbedding w g)) (y : σ.V) (t : (LocalCorrespondence.lf w).G n) (g : RamanujanSelberg.G k n) :
    RamanujanSelberg.hecke w t (T y) g =
      T (∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO (LocalCorrespondence.lf w).v n) ((t : (LocalCorrespondence.lf w).G n) : (LocalCorrespondence.lf w).G n ⧸ RamanujanSelberg.KO (LocalCorrespondence.lf w).v n),
        σ.π h.out y) g := by
  have hO := orb_fin (x := LocalCorrespondence.lf w) (n := n) t
  let L : σ.V →ₗ[ℂ] ℂ := (LinearMap.proj g).comp T
  have e : L (∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO (LocalCorrespondence.lf w).v n) ((t : (LocalCorrespondence.lf w).G n) : (LocalCorrespondence.lf w).G n ⧸ RamanujanSelberg.KO (LocalCorrespondence.lf w).v n),
        σ.π h.out y) = ∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO (LocalCorrespondence.lf w).v n)
          ((t : (LocalCorrespondence.lf w).G n) : (LocalCorrespondence.lf w).G n ⧸ RamanujanSelberg.KO (LocalCorrespondence.lf w).v n), L (σ.π h.out y) :=
    L.toAddMonoidHom.map_finsum_mem _ hO
  change _ = L _
  rw [e]
  unfold RamanujanSelberg.hecke
  refine finsum_mem_congr rfl fun h _ => ?_
  show _ = T (σ.π h.out y) g
  rw [hT]

end ArtinGaloisProofs.SatakeParameterBound

theorem ArtinGalois.AutomorphicHeckeAnalysis.SatakeBoundLuoRudnickSarnak.satBd2_holds : ArtinGalois.AutomorphicHeckeAnalysis.SatakeBoundLuoRudnickSarnak.SatBd2 := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SatakeBoundLuoRudnickSarnak.SatBd2 ArtinGalois.AutomorphicHeckeAnalysis.SplitDistributionPieces.SatBd
  intro hL k _ _ n w φ σ v hv hK hLoc
  obtain ⟨hSph, T, hT0, hT, hcusp⟩ := hLoc
  have hinj := ArtinGaloisProofs.SatakeParameterBound.T_inj σ T hT0 hT
  have hTv : T v ≠ 0 := fun h => hv (ArtinGaloisProofs.SatakeParameterBound.T_ker σ T hT0 hT v h)
  obtain ⟨hcf, hev⟩ := hcusp v hTv
  obtain ⟨α0, hα0⟩ := ArtinGaloisProofs.SatakeParameterBound.exists_satakeParameter_of_spherical σ v hv hK
  have hSat : ∀ α, ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedSplitDistribution.HasLocalSatakeParameters σ v α → RamanujanSelberg.Sat w (T v) α := by
    intro α hl
    refine ⟨hl.1, fun κ hκ g => by rw [← hT, hl.2.1 κ hκ], fun ϖ hϖ i hi g => ?_⟩
    rw [ArtinGaloisProofs.SatakeParameterBound.hecke_T σ T hT, hl.2.2 ϖ hϖ i hi, map_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    rfl
  have hSat' : ∀ α, RamanujanSelberg.Sat w (T v) α → ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedSplitDistribution.HasLocalSatakeParameters σ v α := by
    intro α hs
    refine ⟨hs.1, hK, fun ϖ hϖ i hi => hinj ?_⟩
    funext g
    rw [← ArtinGaloisProofs.SatakeParameterBound.hecke_T σ T hT, hs.2.2 ϖ hϖ i hi, map_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    rfl
  have hex : ∃ a, RamanujanSelberg.Sat w (T v) a := ⟨α0, hSat α0 hα0⟩
  have hα : RamanujanSelberg.Sat w (T v) (ArtinGalois.Pair.sat (T v) w) := by
    unfold ArtinGalois.Pair.sat
    rw [dif_pos hex]
    exact hex.choose_spec
  refine ⟨ArtinGalois.Pair.sat (T v) w, hSat' _ hα, ?_⟩
  rcases Nat.eq_zero_or_pos n with hn | hn
  · intro a ha
    exfalso
    have hc := hα.1
    subst hn
    rw [Multiset.card_eq_zero] at hc
    rw [hc] at ha
    simp at ha
  · let f : RamanujanSelberg.Form k := ⟨n, hn, T v, hcf⟩
    have hSf : ArtinGalois.Aut.Sph f.φ := by
      show ArtinGalois.Aut.Sph (T v)
      unfold ArtinGalois.Aut.Sph
      filter_upwards [hSph, hev] with u hu hu'
      obtain ⟨a, ha⟩ := hu
      exact ⟨a, hu' a ha⟩
    obtain ⟨C, hC⟩ := hL k f hSf
    have hq := ArtinGaloisProofs.SatakeParameterBound.q_pos' (LocalCorrespondence.lf w)
    refine ArtinGaloisProofs.SatakeParameterBound.root_bd _ (C := C) (Real.rpow_pos_of_pos hq _) (fun m hm => ?_)
    have h1 := hC w m hm
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]
    exact h1
