import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.HeckeCharacters.StrongMultiplicityOne
import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacterApproximation.Uniformizers
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicAvatar.FiniteIdeleCharacters
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
namespace ArtinGaloisProofs.HeckeCharacterAlgebraicity
open ArtinGalois.Fam.F8B_hk2 ArtinGalois.AutZ

variable {K : Type} [Field K] [NumberField K]

def cpt (w : InfinitePlace K) : (InfiniteAdeles₂ K)ˣ →* (w.Completion)ˣ :=
  Units.map (Pi.evalMonoidHom (fun v : InfinitePlace K => v.Completion) w)

omit [NumberField K] in
theorem cpt_val (w : InfinitePlace K) (u : (InfiniteAdeles₂ K)ˣ) : ((cpt w u : (w.Completion)ˣ) : w.Completion) = (u : InfiniteAdeles₂ K) w := rfl

def evH (w : InfinitePlace K) : (RamanujanSelberg.Ad K)ˣ →* w.Completion where
  toFun y := (y : RamanujanSelberg.Ad K).1 w
  map_one' := rfl
  map_mul' _ _ := rfl

def ideleFinitePartHom : (RamanujanSelberg.Ad K)ˣ →* FiniteAdeles₇ K where
  toFun y := (y : RamanujanSelberg.Ad K).2
  map_one' := rfl
  map_mul' _ _ := rfl

theorem ofInf_prod (hc : ∀ w : InfinitePlace K, w.IsComplex) (u : (InfiniteAdeles₂ K)ˣ) :
    ofInf u = ∏ w : InfinitePlace K, uC w (hc w)
      (Units.map (ArtinGaloisProofs.HeckeCharacterApproximation₂.eC (hc w)).toRingHom.toMonoidHom (cpt w u)) := by
  classical
  refine Units.ext (Prod.ext ?_ ?_)
  · funext w'
    change (u : InfiniteAdeles₂ K) w' = evH w' (∏ w : InfinitePlace K, uC w (hc w) _)
    rw [map_prod, Finset.prod_eq_single w']
    · change _ = ((ArtinGaloisProofs.HeckeCharacterApproximation₂.uI w' (ArtinGaloisProofs.HeckeCharacterApproximation₂.eC (hc w')) _ : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K).1 w'
      rw [ArtinGaloisProofs.HeckeCharacterApproximation₂.uI_infinite_component, Pi.single_eq_same, Units.coe_map]
      change _ = 1 + (ArtinGaloisProofs.HeckeCharacterApproximation₂.eC (hc w')).symm ((ArtinGaloisProofs.HeckeCharacterApproximation₂.eC (hc w')) ((u : InfiniteAdeles₂ K) w') - 1)
      rw [map_sub, RingEquiv.symm_apply_apply, map_one]; ring
    · intro w _ hw
      change ((ArtinGaloisProofs.HeckeCharacterApproximation₂.uI w (ArtinGaloisProofs.HeckeCharacterApproximation₂.eC (hc w)) _ : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K).1 w' = 1
      rw [ArtinGaloisProofs.HeckeCharacterApproximation₂.uI_infinite_component, Pi.single_eq_of_ne (Ne.symm hw), add_zero]
    · intro h; exact absurd (Finset.mem_univ w') h
  · change (1 : FiniteAdeles₇ K) = ideleFinitePartHom (∏ w : InfinitePlace K, uC w (hc w) _)
    rw [map_prod]
    refine (Finset.prod_eq_one fun w _ => ?_).symm
    apply Subtype.ext; funext v
    exact ArtinGaloisProofs.HeckeCharacterApproximation₂.infiniteLocalIdele_snd_apply w _ _ v

theorem c_ofInf (c : (RamanujanSelberg.Ad K)ˣ →* Circle) (hc : ∀ w : InfinitePlace K, w.IsComplex) (m : InfinitePlace K → ℤ)
    (hcC : ∀ w (hw : w.IsComplex) (z : ℂˣ), (c (uC w hw z) : ℂ) = AutomorphicRepresentationsGL.chC (2 * m w) 0 z) (x : Kˣ) :
    (c (ofInf (Units.map (algebraMap K (InfiniteAdeles₂ K)).toMonoidHom x)) : ℂ) =
      ∏ w : InfinitePlace K, AutomorphicRepresentationsGL.chC (2 * m w) 0 (w.embedding x) := by
  rw [ofInf_prod hc, map_prod]
  change Circle.coeHom (∏ w : InfinitePlace K, c _) = _
  rw [map_prod]
  refine Finset.prod_congr rfl fun w _ => ?_
  change (c (uC w (hc w) _) : ℂ) = _
  rw [hcC]
  congr 1
  change (ArtinGaloisProofs.HeckeCharacterApproximation₂.eC (hc w)) (algebraMap K w.Completion (x : K)) = _
  exact ArtinGaloisProofs.HeckeCharacterApproximation₂.complexCompletionEquiv_algebraMap₂ (hc w) _

def gc (K : Type) [Field K] [NumberField K] : IntermediateField ℚ ℂ :=
  ⨆ σ : K →+* ℂ, (σ.toRatAlgHom).fieldRange

instance gc_fd : FiniteDimensional ℚ (gc K) := by
  unfold gc
  have : ∀ σ : K →+* ℂ, FiniteDimensional ℚ (σ.toRatAlgHom).fieldRange := fun σ =>
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField σ.toRatAlgHom).toLinearEquiv
  exact IntermediateField.finiteDimensional_iSup_of_finite

theorem emb_mem (σ : K →+* ℂ) (x : K) : σ x ∈ gc K :=
  (le_iSup (fun σ : K →+* ℂ => (σ.toRatAlgHom).fieldRange) σ) ⟨x, rfl⟩

theorem chC_eq_div_conj_zpow (z : ℂ) (hz : z ≠ 0) (k : ℤ) : AutomorphicRepresentationsGL.chC (2 * k) 0 z = (z / (starRingEnd ℂ) z) ^ k := by
  unfold AutomorphicRepresentationsGL.chC
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz
  have hc : (starRingEnd ℂ) z ≠ 0 := by simpa using hz
  rw [mul_zero, Complex.cpow_zero, mul_one, zpow_mul]
  congr 1
  have e : ((‖z‖ : ℂ)) ^ 2 = z * (starRingEnd ℂ) z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  rw [zpow_two, div_mul_div_comm, ← pow_two (↑‖z‖ : ℂ), e, ← pow_two z]
  field_simp

theorem chC_embedding_mem (w : InfinitePlace K) (k : ℤ) (x : Kˣ) : AutomorphicRepresentationsGL.chC (2 * k) 0 (w.embedding x) ∈ gc K := by
  have hz : w.embedding (x : K) ≠ 0 := (map_ne_zero _).2 x.ne_zero
  rw [chC_eq_div_conj_zpow _ hz]
  refine zpow_mem (div_mem (emb_mem _ _) ?_) k
  exact emb_mem ((starRingEnd ℂ).comp w.embedding) (x : K)

theorem fin_rat_mem (c : (RamanujanSelberg.Ad K)ˣ →* Circle) (hk : IsUnitaryHeckeCharacter₆ c) (hc : ∀ w : InfinitePlace K, w.IsComplex)
    (m : InfinitePlace K → ℤ) (hcC : ∀ w (hw : w.IsComplex) (z : ℂˣ), (c (uC w hw z) : ℂ) = AutomorphicRepresentationsGL.chC (2 * m w) 0 z)
    (x : Kˣ) : (c (ofFin (ArtinGaloisProofs.LocalIdeleConjugation.prF x)) : ℂ) ∈ gc K := by
  have h1 := hk.2 x
  rw [ArtinGaloisProofs.LocalIdeleConjugation.rat_split, map_mul] at h1
  have h2 : c (ofFin (ArtinGaloisProofs.LocalIdeleConjugation.prF x)) = (c (ofInf (Units.map (algebraMap K (InfiniteAdeles₂ K)).toMonoidHom x)))⁻¹ :=
    eq_inv_of_mul_eq_one_right h1
  rw [h2, Circle.coe_inv, c_ofInf c hc m hcC]
  exact inv_mem (prod_mem fun w _ => chC_embedding_mem w (m w) x)

end ArtinGaloisProofs.HeckeCharacterAlgebraicity
