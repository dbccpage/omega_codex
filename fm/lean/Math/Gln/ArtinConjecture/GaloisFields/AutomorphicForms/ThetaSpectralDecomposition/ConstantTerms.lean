import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaSpectralDecomposition.Continuity
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaSpectralDecomposition.UnipotentAverageStatement
import Gln.ArtinConjecture.GaloisFields.Statements.ConditionalForms.Part03
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ThetaSpectralExpansion
open NumberField IsDedekindDomain DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.Sp

section ct
variable {k : Fld} [NumberField k] {N : ℕ}

theorem G_ext (u u' : RamanujanSelberg.G k N) (h1 : rho u = rho u') (h2 : ∀ v, cpt v u = cpt v u') : u = u' := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  refine Prod.ext ?_ ?_
  · exact congrArg (fun x : GL (Fin N) (InfiniteAdeleRing k) => x.val a b) h1
  · apply RestrictedProduct.ext
    intro v
    exact congrArg (fun x : GL (Fin N) (v.adicCompletion k) => x.val a b) (h2 v)

theorem rho_jFin (w : RamanujanSelberg.Pl k) (x : GL (Fin N) (w.adicCompletion k)) : rho (RamanujanSelberg.finitePlaceEmbedding w x) = 1 :=
  (fin1_iff _).1 (fin1_jFin w x)

theorem cpt_jFin' (w v : RamanujanSelberg.Pl k) (x : GL (Fin N) (w.adicCompletion k)) (hv : v ≠ w) : cpt v (RamanujanSelberg.finitePlaceEmbedding w x) = 1 :=
  Units.ext (by rw [cpt_jFin, dif_neg hv]; rfl)

theorem cpt_jFin_self (w : RamanujanSelberg.Pl k) (x : GL (Fin N) (w.adicCompletion k)) : cpt w (RamanujanSelberg.finitePlaceEmbedding w x) = x :=
  Units.ext (by rw [cpt_jFin, dif_pos rfl])

theorem conj_jFin (w : RamanujanSelberg.Pl k) (A : GL (Fin N) (w.adicCompletion k)) (y : RamanujanSelberg.G k N) :
    y⁻¹ * RamanujanSelberg.finitePlaceEmbedding w A * y = RamanujanSelberg.finitePlaceEmbedding w ((cpt w y)⁻¹ * A * cpt w y) := by
  refine G_ext _ _ ?_ fun v => ?_
  · rw [map_mul, map_mul, map_inv, rho_jFin, rho_jFin, mul_one, inv_mul_cancel]
  · by_cases hv : v = w
    · subst hv
      rw [map_mul, map_mul, map_inv, cpt_jFin_self, cpt_jFin_self]
    · rw [map_mul, map_mul, map_inv, cpt_jFin' w v _ hv, cpt_jFin' w v _ hv, mul_one, inv_mul_cancel]
end ct

section uni
variable {k : Fld} [NumberField k] {N r : ℕ}

theorem blk_add {A : Type} [CommRing A] (x y : RamanujanSelberg.Blk N r → A) : RamanujanSelberg.blk (x + y) = RamanujanSelberg.blk x + RamanujanSelberg.blk y := by
  refine Matrix.ext fun a b => ?_
  simp only [RamanujanSelberg.blk, Matrix.of_apply, Matrix.add_apply, Pi.add_apply]
  split_ifs <;> simp

theorem uni_add {A : Type} [CommRing A] (x y : RamanujanSelberg.Blk N r → A) : RamanujanSelberg.uni (x + y) = RamanujanSelberg.uni x * RamanujanSelberg.uni y := by
  refine Units.ext ?_
  show 1 + RamanujanSelberg.blk (x + y) = (1 + RamanujanSelberg.blk x) * (1 + RamanujanSelberg.blk y)
  rw [blk_add, add_mul, mul_add, mul_add, RamanujanSelberg.blk_mul, one_mul, mul_one, one_mul, add_zero]
  abel

theorem uni_alg (a : RamanujanSelberg.Blk N r → k) :
    RamanujanSelberg.uni (fun p => algebraMap k (RamanujanSelberg.Ad k) (a p)) =
      Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) (RamanujanSelberg.uni a) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  show (1 + RamanujanSelberg.blk (fun p => algebraMap k (RamanujanSelberg.Ad k) (a p))) i j = algebraMap k (RamanujanSelberg.Ad k) ((1 + RamanujanSelberg.blk a) i j)
  simp only [RamanujanSelberg.blk, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply, map_add]
  split_ifs <;> simp

def adeleSingleAtPlace (w : RamanujanSelberg.Pl k) (y : w.adicCompletion k) : RamanujanSelberg.Ad k :=
  ((0 : InfiniteAdeleRing k), RestrictedProduct.single (fun v : RamanujanSelberg.Pl k => v.adicCompletionIntegers k) w y)

theorem uni_w (w : RamanujanSelberg.Pl k) (z : RamanujanSelberg.Blk N r → w.adicCompletion k) :
    RamanujanSelberg.uni (fun p => adeleSingleAtPlace w (z p)) = RamanujanSelberg.finitePlaceEmbedding w (RamanujanSelberg.uni z) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  show (1 + RamanujanSelberg.blk (fun p => adeleSingleAtPlace w (z p))) i j = _
  simp only [RamanujanSelberg.finitePlaceEmbedding, RamanujanSelberg.emb, Units.coe_map, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.add_apply, Matrix.map_apply,
    Matrix.sub_apply]
  congr 1
  show RamanujanSelberg.blk (fun p => adeleSingleAtPlace w (z p)) i j = adeleSingleAtPlace w ((1 + RamanujanSelberg.blk z) i j - (1 : Matrix (Fin N) (Fin N) _) i j)
  rw [Matrix.add_apply, add_sub_cancel_left]
  simp only [RamanujanSelberg.blk, Matrix.of_apply]
  split_ifs
  · rfl
  · show (0 : RamanujanSelberg.Ad k) = ((0 : InfiniteAdeleRing k), RestrictedProduct.single _ w 0)
    rw [RestrictedProduct.single_zero]
    rfl
end uni

section ctz
open MeasureTheory
variable {k : Fld} [NumberField k] {N r : ℕ}

theorem constantTerm_eq_zero₂ (φ : RamanujanSelberg.G k N → ℂ)
    (hinv : ∀ (a : RamanujanSelberg.Blk N r → k) g, φ (RamanujanSelberg.uni (fun p => algebraMap k (RamanujanSelberg.Ad k) (a p)) * g) = φ g)
    (w : RamanujanSelberg.Pl k) (hsc : ∀ h : GL (Fin N) (w.adicCompletion k), ∃ s : Finset (RamanujanSelberg.Blk N r → w.adicCompletion k),
      s.Nonempty ∧ ∀ g, ∑ x ∈ s, φ (g * RamanujanSelberg.finitePlaceEmbedding w (RamanujanSelberg.uni x * h)) = 0)
    (μ : Measure (RamanujanSelberg.Blk N r → RamanujanSelberg.Ad k)) [μ.IsAddHaarMeasure] (D : Set (RamanujanSelberg.Blk N r → RamanujanSelberg.Ad k))
    (hD : IsAddFundamentalDomain
      (AddSubgroup.pi Set.univ fun _ : RamanujanSelberg.Blk N r => AdeleRing.principalSubgroup (𝓞 k) k) D μ)
    (y : RamanujanSelberg.G k N) : ∫ x in D, φ (RamanujanSelberg.uni x * y) ∂μ = 0 := by
  have : BorelSpace (RamanujanSelberg.Blk N r → RamanujanSelberg.Ad k) := ⟨rfl⟩
  have : Countable (AddSubgroup.pi Set.univ fun _ : RamanujanSelberg.Blk N r => AdeleRing.principalSubgroup (𝓞 k) k) := by
    have hγ : ∀ γ : AddSubgroup.pi Set.univ fun _ : RamanujanSelberg.Blk N r => AdeleRing.principalSubgroup (𝓞 k) k,
        ∀ p, ∃ a : k, algebraMap k (RamanujanSelberg.Ad k) a = γ.1 p := fun γ p => γ.2 p (Set.mem_univ p)
    refine Function.Injective.countable (f := fun γ => fun p => (hγ γ p).choose) ?_
    intro γ γ' h
    refine Subtype.ext (funext fun p => ?_)
    rw [← (hγ γ p).choose_spec, ← (hγ γ' p).choose_spec]
    exact congrArg _ (congrFun h p)
  set f : (RamanujanSelberg.Blk N r → RamanujanSelberg.Ad k) → ℂ := fun x => φ (RamanujanSelberg.uni x * y) with hf
  have hper : ∀ (γ : AddSubgroup.pi Set.univ fun _ : RamanujanSelberg.Blk N r => AdeleRing.principalSubgroup (𝓞 k) k) x,
      f (γ +ᵥ x) = f x := by
    intro γ x
    have hγ : ∀ p, ∃ a : k, algebraMap k (RamanujanSelberg.Ad k) a = γ.1 p := fun p => γ.2 p (Set.mem_univ p)
    choose a ha using hγ
    have e : γ.1 = fun p => algebraMap k (RamanujanSelberg.Ad k) (a p) := funext fun p => (ha p).symm
    show φ (RamanujanSelberg.uni (γ.1 + x) * y) = φ (RamanujanSelberg.uni x * y)
    rw [uni_add, e, mul_assoc, hinv]
  obtain ⟨s, hs, hsum⟩ := hsc (cpt w y)
  have hkey : ∀ x, ∑ z ∈ s, f (x + fun p => adeleSingleAtPlace w (z p)) = 0 := by
    intro x
    have e : ∀ z : RamanujanSelberg.Blk N r → w.adicCompletion k, f (x + fun p => adeleSingleAtPlace w (z p)) =
        φ ((RamanujanSelberg.uni x * y * RamanujanSelberg.finitePlaceEmbedding w (cpt w y)⁻¹) * RamanujanSelberg.finitePlaceEmbedding w (RamanujanSelberg.uni z * cpt w y)) := by
      intro z
      show φ (RamanujanSelberg.uni (x + fun p => adeleSingleAtPlace w (z p)) * y) = _
      rw [uni_add, uni_w, mul_assoc, show RamanujanSelberg.finitePlaceEmbedding w (RamanujanSelberg.uni z) * y = y * (y⁻¹ * RamanujanSelberg.finitePlaceEmbedding w (RamanujanSelberg.uni z) * y) by group,
        conj_jFin, mul_assoc (RamanujanSelberg.uni x * y), ← map_mul, ← mul_assoc, ← mul_assoc]
    simp only [e]
    exact hsum _
  have htr : ∀ b : RamanujanSelberg.Blk N r → RamanujanSelberg.Ad k, (∫ x in D, f (x + b) ∂μ) = ∫ x in D, f x ∂μ ∧
      (IntegrableOn (fun x => f (x + b)) D μ ↔ IntegrableOn f D μ) := by
    intro b
    let e : (RamanujanSelberg.Blk N r → RamanujanSelberg.Ad k) ≃ₜ (RamanujanSelberg.Blk N r → RamanujanSelberg.Ad k) := Homeomorph.addRight b
    have hmp : MeasurePreserving e μ μ := measurePreserving_add_right μ b
    have hme : MeasurableEmbedding e := e.measurableEmbedding
    have hD' : IsAddFundamentalDomain
        (AddSubgroup.pi Set.univ fun _ : RamanujanSelberg.Blk N r => AdeleRing.principalSubgroup (𝓞 k) k) (e '' D) μ :=
      hD.image_of_equiv e.toEquiv (measurePreserving_add_right μ (-b)).quasiMeasurePreserving (Equiv.refl _)
        fun γ x => by
          show (γ.1 + x) + b = γ.1 + (x + b)
          exact add_assoc _ _ _
    refine ⟨?_, ?_⟩
    · calc (∫ x in D, f (x + b) ∂μ) = ∫ x in D, f (e x) ∂μ := rfl
        _ = ∫ x in e '' D, f x ∂μ := (hmp.setIntegral_image_emb hme f D).symm
        _ = ∫ x in D, f x ∂μ := hD'.setIntegral_eq hD hper
    · have h1 := hmp.integrableOn_comp_preimage hme (f := f) (s := e '' D)
      rw [Set.preimage_image_eq D e.injective] at h1
      exact h1.trans (hD'.integrableOn_iff hD hper)
  by_cases hi : IntegrableOn f D μ
  · have hc : (s.card : ℂ) * ∫ x in D, f x ∂μ = 0 := by
      calc (s.card : ℂ) * ∫ x in D, f x ∂μ = ∑ z ∈ s, ∫ x in D, f (x + fun p => adeleSingleAtPlace w (z p)) ∂μ := by
            rw [Finset.sum_congr rfl fun z _ => (htr _).1, Finset.sum_const, nsmul_eq_mul]
        _ = ∫ x in D, ∑ z ∈ s, f (x + fun p => adeleSingleAtPlace w (z p)) ∂μ :=
            (integral_finsetSum s fun z _ => (htr _).2.2 hi).symm
        _ = 0 := by simp only [hkey, integral_zero]
    have hne : (s.card : ℂ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 hs).ne'
    exact (mul_eq_zero.1 hc).resolve_left hne
  · exact integral_undef hi
end ctz

theorem cc_of (hSC : ArtinGalois.SliceCentralCharacter.SysCen) (hT : ArtinGaloisProofs.ThetaSpectralExpansion.ThetaUnipotentAverageVanishing) : ArtinGalois.AutomorphicHeckeAnalysis.Sq.ThetaCuspidality := by
  intro hIn hSubgroupTreeOfCharts hSat hFC k _ _ k' L K _ _ hS T gc hB g n O hn
  obtain ⟨κ1, h1⟩ := hSC k k' L K hS T gc hB g n O hn
  obtain ⟨κ2, h2⟩ := hT hIn hSubgroupTreeOfCharts hSat hFC k k' L K hS T gc hB g n O hn
  refine ⟨max κ1 κ2, fun κ hκ Tw hN S t ht i r hr hr' μ _ D hD y => ?_⟩
  obtain ⟨-, hz⟩ := h1 κ (le_of_max_le_left hκ) Tw hN S i
  obtain ⟨w, hw, hsc⟩ := h2 κ (le_of_max_le_right hκ) Tw hN S i
  have hoff : IsSupportedOffS T Tw n gc 0 := fun p hp => absurd hp (Finset.notMem_empty p)
  show ∫ x in D, (fun z => g.θ (S.Φ i 0) (z * t⁻¹)) (RamanujanSelberg.uni x * y) ∂μ = 0
  refine constantTerm_eq_zero₂ (fun z => g.θ (S.Φ i 0) (z * t⁻¹)) (fun a z => ?_) w (fun h => ?_) μ D hD y
  · show g.θ (S.Φ i 0) (_ * z * t⁻¹) = g.θ (S.Φ i 0) (z * t⁻¹)
    rw [uni_alg, mul_assoc]
    exact theta_inv g (by omega) _ (fun s z hs hn1 => hz 0 s z hoff hs hn1) _ _
  · obtain ⟨s, hs, hsum⟩ := hsc r hr hr' h
    refine ⟨s, hs, fun z => ?_⟩
    have ht1 : cpt w t⁻¹ = 1 := by rw [map_inv, ht.1 w hw, inv_one]
    have e2 : ∀ x : RamanujanSelberg.Blk (2 * n + 1) r → w.adicCompletion k,
        z * RamanujanSelberg.finitePlaceEmbedding w (RamanujanSelberg.uni x * h) * t⁻¹ = z * t⁻¹ * RamanujanSelberg.finitePlaceEmbedding w (RamanujanSelberg.uni x * h) := by
      intro x
      have := conj_jFin w (RamanujanSelberg.uni x * h) t⁻¹
      rw [ht1, inv_one, one_mul, mul_one, inv_inv] at this
      calc z * RamanujanSelberg.finitePlaceEmbedding w (RamanujanSelberg.uni x * h) * t⁻¹ = z * (t⁻¹ * (t * RamanujanSelberg.finitePlaceEmbedding w (RamanujanSelberg.uni x * h) * t⁻¹)) := by group
        _ = z * t⁻¹ * RamanujanSelberg.finitePlaceEmbedding w (RamanujanSelberg.uni x * h) := by rw [this, mul_assoc]
    show ∑ x ∈ s, g.θ (S.Φ i 0) (z * RamanujanSelberg.finitePlaceEmbedding w (RamanujanSelberg.uni x * h) * t⁻¹) = 0
    simp only [e2]
    exact hsum _

theorem spectralAssembly_and_cuspidality_of_unipotentAverage (hT : ArtinGalois.EllipticWhittakerLocal.SupercuspidalWhittakerMirabolicSupport → ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces.SchurS → ArtinGalois.BaseChangeLemmaOfInputs.EllPar → ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate →
    ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ArtinGalois.AutomorphicHeckeAnalysis.Sq.ThU → ArtinGaloisProofs.ThetaSpectralExpansion.ThetaUnipotentAverageVanishing) :
    ArtinGalois.ConditionalImplications.SpectralAssemblyOfSupercuspSupport ∧ ArtinGalois.ConditionalImplications.CuspidalityOfSupercuspSupport := by
  refine ⟨fun h1 h2 h3 h4 h5 hCS hUn hU hB hI hFin hMem hC hSC hSp => ?_,
    fun h1 h2 h3 h4 h5 hCS hUn hSC hU hB hI => ?_⟩
  · exact reducedF hC (thetaTranslateCuspidal_of (thetaCuspidalityAnalytic_of hU hB (cc_of hSC (hT h1 h2 h3 h4 h5 hCS hU)) hI) hSC) (spectralFinitenessCM_of hFin) hMem hSC hSp
  · exact thetaTranslateAdmissible_of (thetaTranslateCuspidal_of (thetaCuspidalityAnalytic_of hU hB (cc_of hSC (hT h1 h2 h3 h4 h5 hCS hU)) hI) hSC)

end ArtinGaloisProofs.ThetaSpectralExpansion
