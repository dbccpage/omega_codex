import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralSupport.AdditivityAndCommutation
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.GlobalConverse
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.HeckeSums
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralSesquilinearForm
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicAnalyticInputs

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem localComponent_eq_projection (v : RamanujanSelberg.Pl k) (g : RamanujanSelberg.G k r) : cpt v g = RamanujanSelberg.HeckeSumCosetOrbit.AdelicComponentAt v r g := Units.ext (Matrix.ext fun _ _ => rfl)

theorem localComponent_finiteEmbedding_self (v : RamanujanSelberg.Pl k) (y : GL (Fin r) (v.adicCompletion k)) : cpt v (RamanujanSelberg.finitePlaceEmbedding v y : RamanujanSelberg.G k r) = y := by
  rw [localComponent_eq_projection]; exact RamanujanSelberg.HeckeSumCosetOrbit.P_j v y

theorem localComponent_finiteEmbedding_of_ne {v w : RamanujanSelberg.Pl k} (h : w ≠ v) (y : GL (Fin r) (v.adicCompletion k)) : cpt w (RamanujanSelberg.finitePlaceEmbedding v y : RamanujanSelberg.G k r) = 1 := by
  rw [localComponent_eq_projection]; exact Units.ext (Matrix.ext fun a b => RamanujanSelberg.HeckeSumCosetOrbit.adeleProjFinitePlace_finitePlaceEmbedding_eq_one v h y a b)

set_option backward.isDefEq.respectTransparency false in
theorem comm_j {v : RamanujanSelberg.Pl k} {g : RamanujanSelberg.G k r} (hv : cpt v g = 1) (x : GL (Fin r) (v.adicCompletion k)) :
    g * RamanujanSelberg.finitePlaceEmbedding v x = RamanujanSelberg.finitePlaceEmbedding v x * g := by
  rw [localComponent_eq_projection] at hv
  have eI : ∀ (u : InfinitePlace k), Matrix.GeneralLinearGroup.map (UnitaryCuspidalRepresentation.adeleProjInfinitePlace u) (RamanujanSelberg.finitePlaceEmbedding v x : RamanujanSelberg.G k r) = 1 := fun u =>
    Units.ext (Matrix.ext fun a b => RamanujanSelberg.HeckeSumCosetOrbit.adeleProjInfinitePlace_finitePlaceEmbedding v u x a b)
  have eF : ∀ u, u ≠ v → RamanujanSelberg.HeckeSumCosetOrbit.AdelicComponentAt u r (RamanujanSelberg.finitePlaceEmbedding v x : RamanujanSelberg.G k r) = 1 := fun u hu =>
    Units.ext (Matrix.ext fun a b => RamanujanSelberg.HeckeSumCosetOrbit.adeleProjFinitePlace_finitePlaceEmbedding_eq_one v hu x a b)
  have hI : ∀ u, Matrix.GeneralLinearGroup.map (UnitaryCuspidalRepresentation.adeleProjInfinitePlace u) (g * RamanujanSelberg.finitePlaceEmbedding v x) =
      Matrix.GeneralLinearGroup.map (UnitaryCuspidalRepresentation.adeleProjInfinitePlace u) (RamanujanSelberg.finitePlaceEmbedding v x * g) := fun u => by rw [map_mul, map_mul, eI, one_mul, mul_one]
  have hF : ∀ u, RamanujanSelberg.HeckeSumCosetOrbit.AdelicComponentAt u r (g * RamanujanSelberg.finitePlaceEmbedding v x) = RamanujanSelberg.HeckeSumCosetOrbit.AdelicComponentAt u r (RamanujanSelberg.finitePlaceEmbedding v x * g) := fun u => by
    by_cases e : u = v
    · subst e; rw [map_mul, map_mul, hv, one_mul, mul_one]
    · rw [map_mul, map_mul, eF u e, one_mul, mul_one]
  exact Units.ext (Matrix.ext fun a b => RamanujanSelberg.HeckeSumCosetOrbit.ad_ext'
    (fun u => congrArg (fun m : GL (Fin r) u.Completion => m.val a b) (hI u))
    (fun u => congrArg (fun m : GL (Fin r) (u.adicCompletion k) => m.val a b) (hF u)))

theorem cpt_cont (v : RamanujanSelberg.Pl k) : Continuous (cpt v : RamanujanSelberg.G k r → GL (Fin r) (v.adicCompletion k)) := by
  have hev : Continuous fun a : RamanujanSelberg.Ad k => a.2 v := (RestrictedProduct.continuous_eval v).comp continuous_snd
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact continuous_pi fun i => continuous_pi fun j =>
      (show Continuous fun g : RamanujanSelberg.G k r => (g.val i j).2 v from hev.comp (Units.continuous_val.matrix_elem i j))
  · have e : ∀ g : RamanujanSelberg.G k r, ((cpt v g)⁻¹).val = (cpt v g⁻¹).val := fun g => by rw [map_inv]
    simp only [e]
    exact continuous_pi fun i => continuous_pi fun j =>
      (show Continuous fun g : RamanujanSelberg.G k r => ((g⁻¹).val i j).2 v from
        hev.comp ((Units.continuous_val.comp continuous_inv).matrix_elem i j))

theorem isOpen_localIntegralGL (v : RamanujanSelberg.Pl k) : IsOpen (RamanujanSelberg.KO v r : Set (GL (Fin r) (v.adicCompletion k))) := by
  rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.integralGLSubgroup_open
theorem isCompact_localIntegralGL (v : RamanujanSelberg.Pl k) : IsCompact (RamanujanSelberg.KO v r : Set (GL (Fin r) (v.adicCompletion k))) := by
  rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.integralGLSubgroup_compact

def strip (v : RamanujanSelberg.Pl k) (g : RamanujanSelberg.G k r) : RamanujanSelberg.G k r := g * RamanujanSelberg.finitePlaceEmbedding v (cpt v g)⁻¹

theorem cpt_strip (v : RamanujanSelberg.Pl k) (g : RamanujanSelberg.G k r) : cpt v (strip v g) = 1 := by
  rw [strip, map_mul, localComponent_finiteEmbedding_self, mul_inv_cancel]

theorem strip_mul (v : RamanujanSelberg.Pl k) (g : RamanujanSelberg.G k r) : strip v g * RamanujanSelberg.finitePlaceEmbedding v (cpt v g) = g := by
  rw [strip, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]

theorem strip_mul_finiteEmbedding (v : RamanujanSelberg.Pl k) (g : RamanujanSelberg.G k r) (c : GL (Fin r) (v.adicCompletion k)) :
    strip v (g * RamanujanSelberg.finitePlaceEmbedding v c) = strip v g := by
  rw [strip, strip, map_mul, localComponent_finiteEmbedding_self, mul_inv_rev, map_mul, ← mul_assoc, mul_assoc g, ← map_mul, mul_inv_cancel, map_one, mul_one]

theorem strip_finiteEmbedding_mul (v : RamanujanSelberg.Pl k) (g : RamanujanSelberg.G k r) (c : GL (Fin r) (v.adicCompletion k)) :
    strip v (RamanujanSelberg.finitePlaceEmbedding v c * g) = strip v g := by
  have h1 : strip v (RamanujanSelberg.finitePlaceEmbedding v c * g) = RamanujanSelberg.finitePlaceEmbedding v c * strip v g * RamanujanSelberg.finitePlaceEmbedding v c⁻¹ := by
    rw [strip, strip, map_mul, localComponent_finiteEmbedding_self, mul_inv_rev, map_mul]; simp only [mul_assoc]
  rw [h1, ← comm_j (cpt_strip v g) c, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

theorem strip_rw {v w : RamanujanSelberg.Pl k} (h : w ≠ v) (g : RamanujanSelberg.G k r) (x : GL (Fin r) (w.adicCompletion k)) :
    strip v (g * RamanujanSelberg.finitePlaceEmbedding w x) = strip v g * RamanujanSelberg.finitePlaceEmbedding w x := by
  rw [strip, strip, map_mul, localComponent_finiteEmbedding_of_ne (Ne.symm h), mul_one, mul_assoc, mul_assoc, ArtinGaloisProofs.SpectralSesquilinearForm.jFin_comm h]

theorem strip_finiteEmbedding_mul_of_ne {v w : RamanujanSelberg.Pl k} (h : w ≠ v) (g : RamanujanSelberg.G k r) (x : GL (Fin r) (w.adicCompletion k)) :
    strip v (RamanujanSelberg.finitePlaceEmbedding w x * g) = RamanujanSelberg.finitePlaceEmbedding w x * strip v g := by
  rw [strip, strip, map_mul, localComponent_finiteEmbedding_of_ne (Ne.symm h), one_mul, mul_assoc]

def phi (v : RamanujanSelberg.Pl k) (h : RamanujanSelberg.G k r → ℂ) (y : GL (Fin r) (v.adicCompletion k)) (g : RamanujanSelberg.G k r) : ℂ :=
  if cpt v g ∈ RamanujanSelberg.KO v r then h (strip v g * RamanujanSelberg.finitePlaceEmbedding v y) else 0

def SameDoubleCoset (v : RamanujanSelberg.Pl k) (r : ℕ) (y z : GL (Fin r) (v.adicCompletion k)) : Prop :=
  ∃ a ∈ RamanujanSelberg.KO v r, ∃ b ∈ RamanujanSelberg.KO v r, z = a * y * b

theorem apply_eq_of_sameDoubleCoset {v : RamanujanSelberg.Pl k} {h : RamanujanSelberg.G k r → ℂ} (hR : ∀ x ∈ RamanujanSelberg.KO v r, ∀ g, h (g * RamanujanSelberg.finitePlaceEmbedding v x) = h g)
    (hL : ∀ x ∈ RamanujanSelberg.KO v r, ∀ g, h (RamanujanSelberg.finitePlaceEmbedding v x * g) = h g) {y : GL (Fin r) (v.adicCompletion k)} {g : RamanujanSelberg.G k r}
    (hd : SameDoubleCoset v r y (cpt v g)) : h g = h (strip v g * RamanujanSelberg.finitePlaceEmbedding v y) := by
  obtain ⟨a, ha, b, hb, e⟩ := hd
  calc h g = h (strip v g * RamanujanSelberg.finitePlaceEmbedding v (a * y * b)) := by rw [← e, strip_mul]
    _ = h (strip v g * RamanujanSelberg.finitePlaceEmbedding v a * RamanujanSelberg.finitePlaceEmbedding v y * RamanujanSelberg.finitePlaceEmbedding v b) := by rw [map_mul, map_mul]; simp only [mul_assoc]
    _ = h (strip v g * RamanujanSelberg.finitePlaceEmbedding v a * RamanujanSelberg.finitePlaceEmbedding v y) := hR b hb _
    _ = h (RamanujanSelberg.finitePlaceEmbedding v a * (strip v g * RamanujanSelberg.finitePlaceEmbedding v y)) := by rw [comm_j (cpt_strip v g) a, mul_assoc]
    _ = h (strip v g * RamanujanSelberg.finitePlaceEmbedding v y) := hL a ha _

theorem hecke_phi {v : RamanujanSelberg.Pl k} {h : RamanujanSelberg.G k r → ℂ} (hR : ∀ x ∈ RamanujanSelberg.KO v r, ∀ g, h (g * RamanujanSelberg.finitePlaceEmbedding v x) = h g)
    (hL : ∀ x ∈ RamanujanSelberg.KO v r, ∀ g, h (RamanujanSelberg.finitePlaceEmbedding v x * g) = h g) (y : GL (Fin r) (v.adicCompletion k)) (g : RamanujanSelberg.G k r) :
    RamanujanSelberg.hecke v y⁻¹ (phi v h y) g = if SameDoubleCoset v r y (cpt v g) then h g else 0 := by
  rw [hecke_sum]
  have e1 : ∀ c ∈ (orbit_fin v y⁻¹).toFinset, phi v h y (g * RamanujanSelberg.finitePlaceEmbedding v c.out) =
      if ((cpt v g)⁻¹ : GL (Fin r) (v.adicCompletion k)) = (c : GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r)
      then h (strip v g * RamanujanSelberg.finitePlaceEmbedding v y) else 0 := by
    intro c _
    unfold phi
    rw [strip_mul_finiteEmbedding, map_mul, localComponent_finiteEmbedding_self]
    congr 1
    apply propext
    conv_rhs => rw [← QuotientGroup.out_eq' c]
    rw [QuotientGroup.eq, inv_inv]
  rw [Finset.sum_congr rfl e1, Finset.sum_ite_eq]
  have e2 : (((cpt v g)⁻¹ : GL (Fin r) (v.adicCompletion k)) : GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r) ∈
      (orbit_fin v y⁻¹).toFinset ↔ SameDoubleCoset v r y (cpt v g) := by
    rw [Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨b, hb⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO v r) (a.1 * y⁻¹)
      have e3 : ((a.1 * y⁻¹ : GL (Fin r) (v.adicCompletion k)) : _ ⧸ RamanujanSelberg.KO v r) =
          (((cpt v g)⁻¹ : GL (Fin r) (v.adicCompletion k)) : _ ⧸ RamanujanSelberg.KO v r) := ha
      rw [QuotientGroup.eq] at e3
      refine ⟨((a.1 * y⁻¹)⁻¹ * (cpt v g)⁻¹)⁻¹, (RamanujanSelberg.KO v r).inv_mem e3, a.1⁻¹, (RamanujanSelberg.KO v r).inv_mem a.2, ?_⟩
      group
    · rintro ⟨a, ha, b, hb, e⟩
      refine ⟨⟨b⁻¹, (RamanujanSelberg.KO v r).inv_mem hb⟩, ?_⟩
      show ((b⁻¹ * y⁻¹ : GL (Fin r) (v.adicCompletion k)) : _ ⧸ RamanujanSelberg.KO v r) = _
      rw [QuotientGroup.eq, e]
      have : (b⁻¹ * y⁻¹)⁻¹ * (a * y * b)⁻¹ = a⁻¹ := by group
      rw [this]; exact (RamanujanSelberg.KO v r).inv_mem ha
  by_cases hd : SameDoubleCoset v r y (cpt v g)
  · rw [if_pos (e2.2 hd), if_pos hd, ← apply_eq_of_sameDoubleCoset hR hL hd]
  · rw [if_neg (fun h' => hd (e2.1 h')), if_neg hd]

end ArtinGaloisProofs.SpectralSesquilinearForm
