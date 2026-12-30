import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.GrunwaldWang.PowerResidue
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.ChevalleyCongruenceDensity
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.IdeleCharacterExtension
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain WithZero
open scoped Classical
namespace ArtinGaloisProofs.e_dens
variable {K : Type} [Field K] [NumberField K]

def pS (S : Finset (HeightOneSpectrum (𝓞 K))) : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ →* (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ := Units.map (ArtinGaloisProofs.GrunwaldWangTheorem.piS S)

theorem pS_cont (S : Finset (HeightOneSpectrum (𝓞 K))) : Continuous (pS S) :=
  Continuous.units_map _ (ArtinGaloisProofs.GrunwaldWangTheorem.continuous_truncateOutside S)

theorem pS_apply (S : Finset (HeightOneSpectrum (𝓞 K))) (a : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ) (v : HeightOneSpectrum (𝓞 K)) :
    (pS S a).val v = if v ∈ S then a.val v else 1 := ArtinGaloisProofs.GrunwaldWangTheorem.truncateOutside_apply S a.val v

theorem pS_fix (S : Finset (HeightOneSpectrum (𝓞 K))) (a : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ) (h : ∀ v ∉ S, a.val v = 1) : pS S a = a := by
  refine Units.ext (AutomorphicRepresentationsGL.ext_ev fun v => ?_)
  show (pS S a).val v = a.val v
  rw [pS_apply]
  split_ifs with hv
  · rfl
  · exact (h v hv).symm

theorem val_ne (a : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ) (v : HeightOneSpectrum (𝓞 K)) : Valued.v (a.val v) ≠ 0 := by
  rw [Ne, Valuation.zero_iff]
  exact (a.isUnit.map (AutomorphicRepresentationsGL.ev v)).ne_zero

def ord (v : HeightOneSpectrum (𝓞 K)) (a : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ) : ℤ := log (Valued.v (a.val v))

theorem ord_mul (v : HeightOneSpectrum (𝓞 K)) (a b : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ) : ord v (a * b) = ord v a + ord v b := by
  unfold ord
  rw [show (a * b).val v = a.val v * b.val v from rfl, map_mul, log_mul (val_ne a v) (val_ne b v)]

theorem val_ord (v : HeightOneSpectrum (𝓞 K)) (a : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ) : Valued.v (a.val v) = exp (ord v a) :=
  (exp_log (val_ne a v)).symm

def ordMonoidHom₃ (v : HeightOneSpectrum (𝓞 K)) : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ →* Multiplicative ℤ :=
  MonoidHom.mk' (fun a => Multiplicative.ofAdd (ord v a)) fun a b => by rw [ord_mul]; rfl

theorem ordMonoidHom_apply (v : HeightOneSpectrum (𝓞 K)) (a : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ) : Multiplicative.toAdd (ordMonoidHom₃ v a) = ord v a := rfl

def unif (v : HeightOneSpectrum (𝓞 K)) : (v.adicCompletion K)ˣ :=
  Units.mk0 (algebraMap K (v.adicCompletion K) (HeightOneSpectrum.valuation_exists_uniformizer K v).choose) (by
    intro h
    have e := ArtinGaloisProofs.GrunwaldWangTheorem.vc v (HeightOneSpectrum.valuation_exists_uniformizer K v).choose
    rw [h, map_zero, (HeightOneSpectrum.valuation_exists_uniformizer K v).choose_spec] at e
    exact exp_ne_zero e.symm)

theorem v_unif (v : HeightOneSpectrum (𝓞 K)) : Valued.v ((unif v : (v.adicCompletion K)ˣ) : v.adicCompletion K) = exp (-1) := by
  show Valued.v (algebraMap K (v.adicCompletion K) _) = _
  rw [ArtinGaloisProofs.GrunwaldWangTheorem.vc, (HeightOneSpectrum.valuation_exists_uniformizer K v).choose_spec]

def πI (v : HeightOneSpectrum (𝓞 K)) : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ := (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v (unif v)).2

theorem πI_self (v : HeightOneSpectrum (𝓞 K)) :
    (πI v).val v = ((unif v : (v.adicCompletion K)ˣ) : v.adicCompletion K) := AutomorphicRepresentationsGL.ev_update_self v 1 _

theorem πI_ne {v w : HeightOneSpectrum (𝓞 K)} (h : w ≠ v) : (πI v).val w = 1 :=
  (AutomorphicRepresentationsGL.ev_update_ne h 1 _).trans (map_one (AutomorphicRepresentationsGL.ev w))

theorem ord_πI (v w : HeightOneSpectrum (𝓞 K)) : ord w (πI v) = if w = v then -1 else 0 := by
  unfold ord
  by_cases h : w = v
  · subst h; rw [πI_self, if_pos rfl, v_unif, log_exp]
  · rw [πI_ne h, if_neg h, Valuation.map_one]; rfl

theorem ord_one_of (w : HeightOneSpectrum (𝓞 K)) (a : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ) (h : a.val w = 1) : ord w a = 0 := by
  unfold ord; rw [h, Valuation.map_one]; rfl

theorem ord_mul_prod_uniformizer_eq_zero (S : Finset (HeightOneSpectrum (𝓞 K))) (c : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ) (hc : ∀ v ∉ S, c.val v = 1) :
    ∀ w, ord w (c * ∏ v : S, πI v.1 ^ ord v.1 c) = 0 := fun w => by
  have h1 : ord w (c * ∏ v : S, πI v.1 ^ ord v.1 c) = ord w c + ∑ v : S, ord v.1 c * ord w (πI v.1) := by
    rw [← ordMonoidHom_apply, map_mul, map_prod, toAdd_mul, toAdd_prod, ordMonoidHom_apply]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_zpow, toAdd_zpow, ordMonoidHom_apply, smul_eq_mul]
  rw [h1]
  by_cases hw : w ∈ S
  · rw [Finset.sum_eq_single (⟨w, hw⟩ : S)]
    · rw [ord_πI, if_pos rfl]; ring
    · intro v _ hv
      rw [ord_πI, if_neg (fun e => hv (Subtype.ext e.symm)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ord_one_of w c (hc w hw), zero_add]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [ord_πI, if_neg (fun e : w = v.1 => hw (by rw [e]; exact v.2)), mul_zero]

theorem mem_UO_of_ord_eq_zero (b : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ) (h : ∀ w, ord w b = 0) : b ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeleUnits K := by
  refine AutomorphicRepresentationsGL.mem_integralFiniteAdeleUnits_iff.2 fun w => ?_
  have := SymplecticTransfer.norm_of_val w (x := AutomorphicRepresentationsGL.ev w b.val) (k := 0) (by
    show Valued.v (b.val w) = _
    rw [val_ord, h w])
  rw [this, zpow_zero]

end ArtinGaloisProofs.e_dens
