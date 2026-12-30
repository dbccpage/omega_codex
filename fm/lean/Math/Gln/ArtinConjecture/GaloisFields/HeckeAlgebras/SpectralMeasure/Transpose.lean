import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralMeasure.LocalCommutativity
set_option autoImplicit false
open NumberField Filter MeasureTheory Topology
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.HeckeSpectralMeasurePair
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis

section gcomm
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem hecke_comm_same (v : RamanujanSelberg.Pl k) (g g' : GL (Fin r) (v.adicCompletion k)) {f : RamanujanSelberg.G k r → ℂ}
    (hf : ∀ x ∈ RamanujanSelberg.KO v r, ∀ y, f (y * RamanujanSelberg.finitePlaceEmbedding v x) = f y) :
    RamanujanSelberg.hecke v g (RamanujanSelberg.hecke v g' f) = RamanujanSelberg.hecke v g' (RamanujanSelberg.hecke v g f) := by
  obtain ⟨Jg, hJg⟩ := ArtinGaloisProofs.a12_satake.ex_reps (F := k) (n := r) (v := v) g
  obtain ⟨Jh, hJh⟩ := ArtinGaloisProofs.a12_satake.ex_reps (F := k) (n := r) (v := v) g'
  rw [← RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL] at hJg hJh
  have e1 : ∀ (F : RamanujanSelberg.G k r → ℂ), (∀ x ∈ RamanujanSelberg.KO v r, ∀ y, F (y * RamanujanSelberg.finitePlaceEmbedding v x) = F y) →
      ∀ (g0 : GL (Fin r) (v.adicCompletion k)) (J : Finset _), DefiniteUnitaryGroup.IsReps (RamanujanSelberg.KO v r) g0 J →
      ∀ x, RamanujanSelberg.hecke v g0 F x = ∑ a ∈ J, F (x * RamanujanSelberg.finitePlaceEmbedding v a) := fun F hF g0 J hJ x =>
    ArtinGaloisProofs.a12_satake.hecke_J hF (one_mem _) (one_mem _) (show g0 = 1 * g0 * 1 by group) hJ x
  funext x
  rw [e1 _ (hecke_right_invariant v g' hf) g Jg hJg, e1 _ (hecke_right_invariant v g hf) g' Jh hJh]
  simp_rw [e1 _ hf g' Jh hJh, e1 _ hf g Jg hJg, mul_assoc, ← map_mul]
  exact loc_comm v g g' hJg hJh (ψ := fun y => f (x * RamanujanSelberg.finitePlaceEmbedding v y)) fun y kk hk => by
    rw [map_mul, ← mul_assoc, hf kk hk]

theorem hecke_comm_diff {v v' : RamanujanSelberg.Pl k} (hne : v ≠ v') (g : GL (Fin r) (v.adicCompletion k))
    (g' : GL (Fin r) (v'.adicCompletion k)) (f : RamanujanSelberg.G k r → ℂ) :
    RamanujanSelberg.hecke v g (RamanujanSelberg.hecke v' g' f) = RamanujanSelberg.hecke v' g' (RamanujanSelberg.hecke v g f) := by
  obtain ⟨S, -, hS⟩ := exists_finset_hecke_eq_sum v g
  obtain ⟨S', -, hS'⟩ := exists_finset_hecke_eq_sum v' g'
  funext x
  rw [hS, hS']
  simp_rw [hS, hS']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => ?_
  rw [mul_assoc, mul_assoc, jFin_comm hne]

end gcomm

section rtint
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : Fix k r)

theorem integral_fundamentalDomain_mul_right [Z.μ.IsMulRightInvariant] {F : RamanujanSelberg.G k r → ℂ} (hF : ∀ (a : RationalGeneralLinear k r) g, F (a.1 * g) = F g)
    (h : RamanujanSelberg.G k r) : ∫ y in Z.D, F (y * h) ∂Z.μ = ∫ y in Z.D, F y ∂Z.μ := by
  have := Z.h
  have : SMulInvariantMeasure (RationalGeneralLinear k r) (RamanujanSelberg.G k r) Z.μ := ⟨fun c s hs => measure_preimage_mul Z.μ (c : RamanujanSelberg.G k r) s⟩
  have e := (measurePreserving_mul_right Z.μ h).setIntegral_image_emb
    (MeasurableEquiv.mulRight h).measurableEmbedding F Z.D
  rw [← e]
  have fd : IsFundamentalDomain (RationalGeneralLinear k r) ((fun y => y * h) '' Z.D) Z.μ :=
    Z.fd.image_of_equiv (MeasurableEquiv.mulRight h).toEquiv
      (measurePreserving_mul_right Z.μ h⁻¹).quasiMeasurePreserving (Equiv.refl _)
      (fun g x => by simp [Subgroup.smul_def, mul_assoc])
  exact fd.setIntegral_eq Z.fd fun g x => hF g x

end rtint

section tr
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (v : RamanujanSelberg.Pl k)

theorem KOs_eq_KO : UnitarySimilitudeShimura.KOs v r = RamanujanSelberg.KO v r := UnitarySimilitudeShimura.LocalHeckeLift.kos_eq.trans RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL.symm

abbrev trG (g : GL (Fin r) (v.adicCompletion k)) : GL (Fin r) (v.adicCompletion k) := UnitarySimilitudeShimura.LocalHeckeLift.tr (w := v) (N := r) g

theorem localTranspose_mul (x y : GL (Fin r) (v.adicCompletion k)) : trG v (x * y) = trG v y * trG v x := UnitarySimilitudeShimura.LocalHeckeLift.tr_mul x y

theorem localTranspose_localTranspose (x : GL (Fin r) (v.adicCompletion k)) : trG v (trG v x) = x := UnitarySimilitudeShimura.LocalHeckeLift.tr_tr x

theorem trK {kk : GL (Fin r) (v.adicCompletion k)} (hk : kk ∈ RamanujanSelberg.KO v r) : trG v kk ∈ RamanujanSelberg.KO v r := by
  rw [← KOs_eq_KO v] at hk ⊢; exact UnitarySimilitudeShimura.LocalHeckeLift.tr_mem hk

theorem localTranspose_mem_integralGL_iff (x : GL (Fin r) (v.adicCompletion k)) : trG v x ∈ RamanujanSelberg.KO v r ↔ x ∈ RamanujanSelberg.KO v r :=
  ⟨fun h => by have := trK v h; rwa [localTranspose_localTranspose] at this, trK v⟩

theorem tr_one : trG v (1 : GL (Fin r) (v.adicCompletion k)) = 1 := Units.ext (by simp [UnitarySimilitudeShimura.LocalHeckeLift.tr_val])

theorem tr_inv' (g : GL (Fin r) (v.adicCompletion k)) : trG v g⁻¹ = (trG v g)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← localTranspose_mul, mul_inv_cancel, tr_one]

theorem reps_card_eq {g : GL (Fin r) (v.adicCompletion k)} {J J' : Finset (GL (Fin r) (v.adicCompletion k))}
    (hJ : DefiniteUnitaryGroup.IsReps (RamanujanSelberg.KO v r) g J) (hJ' : DefiniteUnitaryGroup.IsReps (RamanujanSelberg.KO v r) g J') : J.card = J'.card := by
  have e := RamanujanSelberg.HeckeCosetSatake.orbit_eq (one_mem _) (one_mem _) (show g = 1 * g * 1 by group) hJ
  have e' := RamanujanSelberg.HeckeCosetSatake.orbit_eq (one_mem _) (one_mem _) (show g = 1 * g * 1 by group) hJ'
  have : J.image (fun x : GL (Fin r) (v.adicCompletion k) => (QuotientGroup.mk x : _ ⧸ RamanujanSelberg.KO v r)) =
      J'.image (fun x : GL (Fin r) (v.adicCompletion k) => (QuotientGroup.mk x : _ ⧸ RamanujanSelberg.KO v r)) :=
    Finset.coe_injective (e.symm.trans e')
  rw [← Finset.card_image_of_injOn (RamanujanSelberg.HeckeCosetSatake.inj_on hJ), this, Finset.card_image_of_injOn (RamanujanSelberg.HeckeCosetSatake.inj_on hJ')]

theorem reps_tr {g : GL (Fin r) (v.adicCompletion k)} {J : Finset (GL (Fin r) (v.adicCompletion k))}
    (hJ : DefiniteUnitaryGroup.IsReps (RamanujanSelberg.KO v r) g J) :
    DefiniteUnitaryGroup.IsReps (RamanujanSelberg.KO v r) (trG v g)⁻¹ (J.image fun c => (trG v c)⁻¹) := by
  refine ⟨fun j hj => ?_, fun u hu w hw => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨a, ha, b, hb, rfl⟩ := hJ.1 c hc
    refine ⟨(trG v a)⁻¹, inv_mem (trK v ha), (trG v b)⁻¹, inv_mem (trK v hb), ?_⟩
    rw [localTranspose_mul, localTranspose_mul]; group
  · set u₁ := (trG v u)⁻¹
    set w₁ := (trG v w)⁻¹
    have hu₁ : u₁ ∈ RamanujanSelberg.KO v r := inv_mem (trK v hu)
    have hw₁ : w₁ ∈ RamanujanSelberg.KO v r := inv_mem (trK v hw)
    have key : ∀ c, (trG v c)⁻¹⁻¹ * (u * (trG v g)⁻¹ * w) ∈ RamanujanSelberg.KO v r ↔ c⁻¹ * (u₁ * g * w₁) ∈ RamanujanSelberg.KO v r := by
      intro c
      rw [← localTranspose_mem_integralGL_iff v, ← inv_mem_iff (x := c⁻¹ * (u₁ * g * w₁))]
      have : trG v ((trG v c)⁻¹⁻¹ * (u * (trG v g)⁻¹ * w)) = (c⁻¹ * (u₁ * g * w₁))⁻¹ := by
        simp only [inv_inv, localTranspose_mul, localTranspose_localTranspose, u₁, w₁, tr_inv']
        group
      rw [this]
    obtain ⟨c, ⟨hc, hk⟩, huniq⟩ := hJ.2 u₁ hu₁ w₁ hw₁
    refine ⟨(trG v c)⁻¹, ⟨Finset.mem_image_of_mem _ hc, (key c).2 hk⟩, fun j hj => ?_⟩
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hj.1
    rw [huniq c' ⟨hc', (key c').1 hj.2⟩]

theorem card_inv {g : GL (Fin r) (v.adicCompletion k)} {J J' : Finset (GL (Fin r) (v.adicCompletion k))}
    (hJ : DefiniteUnitaryGroup.IsReps (RamanujanSelberg.KO v r) g J) (hJ' : DefiniteUnitaryGroup.IsReps (RamanujanSelberg.KO v r) g⁻¹ J') : J.card = J'.card := by
  obtain ⟨k1, hk1, k2, hk2, e⟩ := UnitarySimilitudeShimura.LocalHeckeLift.transpose_mem_doubleCoset₂ (w := v) (N := r) g
  rw [KOs_eq_KO v] at hk1 hk2
  have h1 := reps_tr v hJ
  have h2 : DefiniteUnitaryGroup.IsReps (RamanujanSelberg.KO v r) g⁻¹ (J.image fun c => (trG v c)⁻¹) :=
    ArtinGaloisProofs.a12_satake.reps_congr hk2 hk1 (by rw [show trG v g = k1 * g * k2 from e]; group) h1
  rw [← reps_card_eq v h2 hJ', Finset.card_image_of_injective _ (fun a b h => by
    have := congrArg (fun x => trG v x⁻¹) h
    simpa [tr_inv', localTranspose_localTranspose] using this)]

end tr
end ArtinGaloisProofs.HeckeSpectralMeasurePair
