import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.HeckeOperators
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.GlobalConverse
import Gln.ArtinConjecture.GaloisFields.Parts.Part01Key07
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeCommutativity

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

def rho (v : RamanujanSelberg.Pl k) : GL (Fin r) (v.adicCompletion k) →* Module.End ℂ (RamanujanSelberg.G k r → ℂ) :=
  (UnitarySimilitudeShimura.rt (RamanujanSelberg.G k r)).comp (RamanujanSelberg.finitePlaceEmbedding v)

theorem rho_apply (v : RamanujanSelberg.Pl k) (a : GL (Fin r) (v.adicCompletion k)) (u : RamanujanSelberg.G k r → ℂ) (g : RamanujanSelberg.G k r) :
    rho v a u g = u (g * RamanujanSelberg.finitePlaceEmbedding v a) := rfl

def ind (v : RamanujanSelberg.Pl k) (t x : GL (Fin r) (v.adicCompletion k)) : ℤ :=
  if (x : GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r) ∈
    MulAction.orbit (RamanujanSelberg.KO v r) (t : GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r) then 1 else 0

theorem ind_out (v : RamanujanSelberg.Pl k) (t : GL (Fin r) (v.adicCompletion k))
    (δ : GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r) :
    ind v t δ.out = if δ ∈ MulAction.orbit (RamanujanSelberg.KO v r) (t : GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r)
      then 1 else 0 := by
  simp only [ind, QuotientGroup.out_eq']

theorem isHeckeFunction_doubleCosetIndicator (v : RamanujanSelberg.Pl k) (t : GL (Fin r) (v.adicCompletion k)) : UnitarySimilitudeShimura.HFn (RamanujanSelberg.KO v r) (ind v t) := by
  refine ⟨fun a ha g => ⟨?_, ?_⟩, ?_⟩
  · have e : ((a * g : GL (Fin r) (v.adicCompletion k)) : GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r) =
        (⟨a, ha⟩ : RamanujanSelberg.KO v r) • (g : GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r) := rfl
    unfold ind
    rw [e, ← MulAction.orbit_eq_iff, MulAction.orbit_smul, MulAction.orbit_eq_iff]
  · have e : ((g * a : GL (Fin r) (v.adicCompletion k)) : GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r) =
        (g : GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r) := by
      rw [QuotientGroup.eq]; simpa using ha
    unfold ind
    rw [e]
  · refine (ArtinGaloisProofs.BoundedMeasurableKey.orbit_finite v t).subset fun δ hδ => ?_
    by_contra h
    exact hδ (by rw [ind_out, if_neg h])

theorem hecke_eq_convolution_doubleCosetIndicator (v : RamanujanSelberg.Pl k) (t : GL (Fin r) (v.adicCompletion k)) (u : RamanujanSelberg.G k r → ℂ) :
    RamanujanSelberg.hecke v t u = UnitarySimilitudeShimura.hk (RamanujanSelberg.KO v r) (rho v) (ind v t) u := by
  set S := (ArtinGaloisProofs.BoundedMeasurableKey.orbit_finite v t).toFinset
  have hS : ∀ δ ∉ S, ind v t δ.out = 0 := fun δ h => by
    rw [ind_out, if_neg (by simpa [S] using h)]
  rw [UnitarySimilitudeShimura.Hk.hk_eq_sum_of_support_subset _ S hS]
  funext g
  rw [LinearMap.sum_apply, Finset.sum_apply]
  unfold RamanujanSelberg.hecke
  rw [finsum_mem_eq_finite_toFinset_sum _ (ArtinGaloisProofs.BoundedMeasurableKey.orbit_finite v t)]
  refine Finset.sum_congr rfl fun δ hδ => ?_
  have hm : δ ∈ MulAction.orbit (RamanujanSelberg.KO v r) (t : GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r) := by
    simpa [S] using hδ
  rw [ind_out, if_pos hm, LinearMap.smul_apply, one_smul, rho_apply]

theorem conv_comm (v : RamanujanSelberg.Pl k) (t t' : GL (Fin r) (v.adicCompletion k)) :
    UnitarySimilitudeShimura.conv (RamanujanSelberg.KO v r) (ind v t) (ind v t') = UnitarySimilitudeShimura.conv (RamanujanSelberg.KO v r) (ind v t') (ind v t) := by
  have hK : UnitarySimilitudeShimura.KOs v r = RamanujanSelberg.KO v r := by rw [UnitarySimilitudeShimura.LocalHeckeLift.kos_eq, RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]
  have h1 : UnitarySimilitudeShimura.HFn (UnitarySimilitudeShimura.KOs v r) (ind v t) := hK ▸ isHeckeFunction_doubleCosetIndicator v t
  have h2 : UnitarySimilitudeShimura.HFn (UnitarySimilitudeShimura.KOs v r) (ind v t') := hK ▸ isHeckeFunction_doubleCosetIndicator v t'
  have := UnitarySimilitudeShimura.LocalHeckeLift.conv_comm h1 h2
  rwa [hK] at this

theorem comm_same (v : RamanujanSelberg.Pl k) (t t' : GL (Fin r) (v.adicCompletion k)) (u : RamanujanSelberg.G k r → ℂ)
    (hu : ∀ x ∈ RamanujanSelberg.KO v r, ∀ g, u (g * RamanujanSelberg.finitePlaceEmbedding v x) = u g) :
    RamanujanSelberg.hecke v t (RamanujanSelberg.hecke v t' u) = RamanujanSelberg.hecke v t' (RamanujanSelberg.hecke v t u) := by
  have hf : u ∈ UnitarySimilitudeShimura.subgroupFixedVectors (RamanujanSelberg.KO v r) (rho v) :=
    UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.2 fun a ha => funext fun g => hu a ha g
  rw [hecke_eq_convolution_doubleCosetIndicator v t', hecke_eq_convolution_doubleCosetIndicator v t (UnitarySimilitudeShimura.hk _ _ _ u), hecke_eq_convolution_doubleCosetIndicator v t, hecke_eq_convolution_doubleCosetIndicator v t' (UnitarySimilitudeShimura.hk _ _ _ u),
    ← UnitarySimilitudeShimura.Hk.heckeOperator_conv (isHeckeFunction_doubleCosetIndicator v t) (isHeckeFunction_doubleCosetIndicator v t') hf, ← UnitarySimilitudeShimura.Hk.heckeOperator_conv (isHeckeFunction_doubleCosetIndicator v t') (isHeckeFunction_doubleCosetIndicator v t) hf,
    conv_comm]

theorem comm_ne {v v' : RamanujanSelberg.Pl k} (h : v ≠ v') (t : GL (Fin r) (v.adicCompletion k))
    (t' : GL (Fin r) (v'.adicCompletion k)) (u : RamanujanSelberg.G k r → ℂ) :
    RamanujanSelberg.hecke v t (RamanujanSelberg.hecke v' t' u) = RamanujanSelberg.hecke v' t' (RamanujanSelberg.hecke v t u) := by
  funext g
  unfold RamanujanSelberg.hecke
  simp only [finsum_mem_eq_finite_toFinset_sum _ (ArtinGaloisProofs.BoundedMeasurableKey.orbit_finite v t),
    finsum_mem_eq_finite_toFinset_sum _ (ArtinGaloisProofs.BoundedMeasurableKey.orbit_finite v' t')]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_assoc, mul_assoc, RamanujanSelberg.GlobalConverseIntegrability.finiteInclusion_mul_comm h]

theorem comm (v v' : RamanujanSelberg.Pl k) (t : GL (Fin r) (v.adicCompletion k)) (t' : GL (Fin r) (v'.adicCompletion k))
    (u : RamanujanSelberg.G k r → ℂ) (hu : ∀ x ∈ RamanujanSelberg.KO v r, ∀ g, u (g * RamanujanSelberg.finitePlaceEmbedding v x) = u g) :
    RamanujanSelberg.hecke v t (RamanujanSelberg.hecke v' t' u) = RamanujanSelberg.hecke v' t' (RamanujanSelberg.hecke v t u) := by
  by_cases h : v = v'
  · subst h; exact comm_same v t t' u hu
  · exact comm_ne h t t' u

end ArtinGaloisProofs.HeckeCommutativity
