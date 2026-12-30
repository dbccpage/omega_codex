import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.LocalClassFieldTheory
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParametersAboveP.ExtensionComposition
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.DegreeOneExtensions
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
namespace ArtinGaloisProofs.depthResZ
variable {x y : LocalCorrespondence.LF}

def WeilConjugationTransport (jy : LocalCorrespondence.Ext x y) (w : x.W) : y.Kb ≃+* y.Kb :=
  (jy.b.symm.trans (w.1.1 : x.Kb ≃ₐ[x.K] x.Kb).toRingEquiv).trans jy.b

theorem Bw_algebraMap_eq_self (jy : LocalCorrespondence.Ext x y) (w : x.W) (a : x.K) :
    WeilConjugationTransport jy w (algebraMap y.K y.Kb (jy.f a)) = algebraMap y.K y.Kb (jy.f a) := by
  simp only [WeilConjugationTransport, RingEquiv.trans_apply]
  rw [← jy.comm a, RingEquiv.symm_apply_apply]
  show jy.b ((w.1.1 : x.Kb ≃ₐ[x.K] x.Kb) (algebraMap x.K x.Kb a)) = _
  rw [AlgEquiv.commutes]

theorem exists_aut (jy : LocalCorrespondence.Ext x y) (hnorm : letI := jy.f.toAlgebra; Normal x.K y.K) (hfd : jy.deg ≠ 0)
    (w : x.W) : ∃ t : y.K →+* y.K, Continuous t ∧ Function.Surjective t ∧ (∀ a, t (jy.f a) = jy.f a) ∧
      ∀ c, WeilConjugationTransport jy w (algebraMap y.K y.Kb c) = algebraMap y.K y.Kb (t c) := by
  letI : Algebra x.K y.K := jy.f.toAlgebra
  have hc : ∀ a : x.K, WeilConjugationTransport jy w (algebraMap x.K y.Kb a) = algebraMap x.K y.Kb a := fun a => by
    rw [IsScalarTower.algebraMap_apply x.K y.K y.Kb]; exact Bw_algebraMap_eq_self jy w a
  let φ : y.Kb →ₐ[x.K] y.Kb := { (WeilConjugationTransport jy w).toRingHom with commutes' := hc }
  let t := φ.restrictNormal y.K
  have hb : Function.Bijective t := AlgHom.normal_bijective x.K y.K y.K t
  haveI : FiniteDimensional x.K y.K := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hfd)
  letI : NontriviallyNormedField x.K := ArtinGaloisProofs.DescentAtP.nontriviallyNormedFieldStructure x.v
  have : ContinuousSMul x.K y.K := ⟨by
    show Continuous fun p : x.K × y.K => jy.f p.1 * p.2
    exact (jy.cont.comp continuous_fst).mul continuous_snd⟩
  refine ⟨t.toRingHom, ?_, hb.2, fun a => t.commutes a, fun c => (φ.restrictNormal_commutes y.K c).symm⟩
  exact t.toLinearMap.continuous_of_finiteDimensional

theorem conj_apply (w g : x.W) (z : x.Kb) :
    ((w * g * w⁻¹ : x.W).1.1 : x.Kb ≃ₐ[x.K] x.Kb) ((w.1.1 : x.Kb ≃ₐ[x.K] x.Kb) z) =
      (w.1.1 : x.Kb ≃ₐ[x.K] x.Kb) ((g.1.1 : x.Kb ≃ₐ[x.K] x.Kb) z) := by
  simp [AlgEquiv.mul_apply]

theorem Bw_apply_b (jy : LocalCorrespondence.Ext x y) (w : x.W) (z : x.Kb) :
    WeilConjugationTransport jy w (jy.b z) = jy.b ((w.1.1 : x.Kb ≃ₐ[x.K] x.Kb) z) := by
  simp only [WeilConjugationTransport, RingEquiv.trans_apply, RingEquiv.symm_apply_apply]; rfl

theorem reciprocity_conj_equivariant {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hAN : ArtinGalois.LocalClassFieldConductor.ArtinReciprocityCommutesWithNorm)
    (jy : LocalCorrespondence.Ext x y) (hnorm : letI := jy.f.toAlgebra; Normal x.K y.K) (hfd : jy.deg ≠ 0) (w g : x.W) (k k' : y.W)
    (hk : jy.Im k g) (hk' : jy.Im k' (w * g * w⁻¹)) :
    ∃ t : y.K →+* y.K, (∀ b, t (jy.f b) = jy.f b) ∧ ((a y k' : y.Kˣ) : y.K) = t ((a y k : y.Kˣ) : y.K) := by
  obtain ⟨t, ht, hs, hfix, hcomm⟩ := exists_aut jy hnorm hfd w
  let E : LocalCorrespondence.Ext y y := ⟨t, ht, WeilConjugationTransport jy w, hcomm⟩
  have hIm : E.Im k' k := by
    intro z
    show WeilConjugationTransport jy w (k.1.1 z) = k'.1.1 (WeilConjugationTransport jy w z)
    obtain ⟨z0, rfl⟩ := jy.b.surjective z
    rw [← hk z0, Bw_apply_b, Bw_apply_b, ← hk' ((w.1.1 : x.Kb ≃ₐ[x.K] x.Kb) z0), conj_apply]
  have hA := hAN a ε r hL y y E k' k hIm
  have hd : E.deg = 1 := ArtinGaloisProofs.DescentAtP.deg_of_surj E hs
  refine ⟨t, hfix, ?_⟩
  rw [hA]
  exact (ArtinGaloisProofs.F8f_blk.embedding_localNorm_of_deg_one E hd _).symm

theorem reciprocity_conj_equivariant_of_aut {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hAN : ArtinGalois.LocalClassFieldConductor.ArtinReciprocityCommutesWithNorm)
    (jy : LocalCorrespondence.Ext x y) (w : x.W) (t : y.K →+* y.K) (ht : Continuous t) (hs : Function.Surjective t)
    (hcomm : ∀ c, WeilConjugationTransport jy w (algebraMap y.K y.Kb c) = algebraMap y.K y.Kb (t c)) (g : x.W) (k k' : y.W)
    (hk : jy.Im k g) (hk' : jy.Im k' (w * g * w⁻¹)) :
    ((a y k' : y.Kˣ) : y.K) = t ((a y k : y.Kˣ) : y.K) := by
  let E : LocalCorrespondence.Ext y y := ⟨t, ht, WeilConjugationTransport jy w, hcomm⟩
  have hIm : E.Im k' k := by
    intro z
    show WeilConjugationTransport jy w (k.1.1 z) = k'.1.1 (WeilConjugationTransport jy w z)
    obtain ⟨z0, rfl⟩ := jy.b.surjective z
    rw [← hk z0, Bw_apply_b, Bw_apply_b, ← hk' ((w.1.1 : x.Kb ≃ₐ[x.K] x.Kb) z0), conj_apply]
  rw [hAN a ε r hL y y E k' k hIm]
  exact (ArtinGaloisProofs.F8f_blk.embedding_localNorm_of_deg_one E (ArtinGaloisProofs.DescentAtP.deg_of_surj E hs) _).symm

theorem chi_factor {a : LocalCorrespondence.ArtinMapFamily} (ha : LocalCorrespondence.IsArt a) (χ : LocalCorrespondence.WD y 1) (ϖ' : y.Kˣ) (e : ℕ)
    (h1 : ∀ w : y.W, ArtinGalois.EllipticPrimeRank.Congr y ϖ' e (a y w : y.K) → LocalCorrespondence.LF.deg w = 0 → χ.ρ w = 1) (k k' : y.W)
    (hk : ((a y k : y.Kˣ) : y.K) = ((a y k' : y.Kˣ) : y.K)) : χ.ρ k = χ.ρ k' := by
  have hu : a y (k * k'⁻¹) = 1 := by rw [map_mul, map_inv, Units.ext hk, mul_inv_cancel]
  have hdeg : LocalCorrespondence.LF.deg (k * k'⁻¹) = 0 := by
    have h2 := (ha y).2.1 (k * k'⁻¹)
    rw [hu, Units.val_one, norm_one] at h2
    have hq : (1 : ℝ) < (y.q : ℝ) := SymplecticTransfer.one_lt_residueCard₇ y.v
    by_contra hne
    have := (zpow_right_injective₀ (zero_lt_one.trans hq) hq.ne') (h2.symm.trans (zpow_zero _).symm)
    exact hne this
  have hc : ArtinGalois.EllipticPrimeRank.Congr y ϖ' e (a y (k * k'⁻¹) : y.K) := by
    unfold ArtinGalois.EllipticPrimeRank.Congr; rw [hu, Units.val_one, sub_self, norm_zero]; exact norm_nonneg _
  have := h1 _ hc hdeg
  calc χ.ρ k = χ.ρ (k * k'⁻¹ * k') := by rw [inv_mul_cancel_right]
    _ = χ.ρ k' := by rw [map_mul, this, one_mul]

end ArtinGaloisProofs.depthResZ
