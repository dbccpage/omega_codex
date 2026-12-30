import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.EigenfunctionModule.DerivativeEigenfunction
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EigenfunctionModule₂
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem cpt_apply (w : RamanujanSelberg.Pl k) (g : RamanujanSelberg.G k r) (i j : Fin r) : (cpt w g).val i j = (g.val i j).2 w := rfl

theorem finiteAdele_add_apply (a b : IsDedekindDomain.FiniteAdeleRing (𝓞 k) k) (w : RamanujanSelberg.Pl k) : (a + b) w = a w + b w := rfl

theorem emb_cpt {A : Type} [CommRing A] (ι : A →ₙ+* RamanujanSelberg.Ad k) (w : RamanujanSelberg.Pl k) (f : A → w.adicCompletion k)
    (hf : ∀ a, (ι a).2 w = f a) (g : GL (Fin r) A) (i j : Fin r) :
    (cpt w (RamanujanSelberg.emb ι g : RamanujanSelberg.G k r)).val i j = (if i = j then 1 else 0) + f (g.val i j - (1 : Matrix (Fin r) (Fin r) A) i j) := by
  rw [cpt_apply]
  show (((1 : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) + (g.val - 1).map ι) i j).2 w = _
  rw [Matrix.add_apply, ad_snd_add, one_snd, Matrix.map_apply, finiteAdele_add_apply, hf, Matrix.sub_apply]
  split_ifs <;> rfl

theorem cpt_jFin_same (v : RamanujanSelberg.Pl k) (y : GL (Fin r) (v.adicCompletion k)) : cpt v (RamanujanSelberg.finitePlaceEmbedding v y : RamanujanSelberg.G k r) = y := by
  ext i j
  unfold RamanujanSelberg.finitePlaceEmbedding
  rw [emb_cpt _ v (fun a => RestrictedProduct.single (fun w : RamanujanSelberg.Pl k => w.adicCompletionIntegers k) v a v) ?_ y i j]
  · erw [RestrictedProduct.single_eq_same, Matrix.one_apply]
    split_ifs <;> simp
  · intro a; rfl

theorem cpt_jFin_ne (v w : RamanujanSelberg.Pl k) (h : w ≠ v) (y : GL (Fin r) (v.adicCompletion k)) :
    cpt w (RamanujanSelberg.finitePlaceEmbedding v y : RamanujanSelberg.G k r) = 1 := by
  ext i j
  unfold RamanujanSelberg.finitePlaceEmbedding
  rw [emb_cpt _ w (fun a => RestrictedProduct.single (fun w : RamanujanSelberg.Pl k => w.adicCompletionIntegers k) v a w) ?_ y i j]
  · erw [RestrictedProduct.single_eq_of_ne _ _ h]
    simp [Matrix.one_apply]
  · intro a; rfl

theorem comm_v (v : RamanujanSelberg.Pl k) (h : RamanujanSelberg.G k r) (hh : cpt v h = 1) (y : GL (Fin r) (v.adicCompletion k)) :
    h * RamanujanSelberg.finitePlaceEmbedding v y = RamanujanSelberg.finitePlaceEmbedding v y * h := by
  ext i j : 2
  simp only [Units.val_mul, Matrix.mul_apply]
  refine Prod.ext ?_ ?_
  · rw [ad_fst_sum, ad_fst_sum]
    simp only [ad_fst_mul, jFin_fst]
    simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
  · apply RestrictedProduct.ext
    intro w
    have e1 : ∀ g : RamanujanSelberg.G k r, (∑ l, g.val i l * (RamanujanSelberg.finitePlaceEmbedding v y : RamanujanSelberg.G k r).val l j) = (g * RamanujanSelberg.finitePlaceEmbedding v y).val i j := fun g => rfl
    have e2 : ∀ g : RamanujanSelberg.G k r, (∑ l, (RamanujanSelberg.finitePlaceEmbedding v y : RamanujanSelberg.G k r).val i l * g.val l j) = (RamanujanSelberg.finitePlaceEmbedding v y * g).val i j := fun g => rfl
    rw [e1, e2]
    show (cpt w (h * RamanujanSelberg.finitePlaceEmbedding v y)).val i j = (cpt w (RamanujanSelberg.finitePlaceEmbedding v y * h)).val i j
    rw [map_mul, map_mul]
    by_cases hw : w = v
    · subst hw; rw [cpt_jFin_same, hh, one_mul, mul_one]
    · rw [cpt_jFin_ne _ _ hw, one_mul, mul_one]

theorem split_v (v : RamanujanSelberg.Pl k) (x : RamanujanSelberg.G k r) :
    cpt v (x * (RamanujanSelberg.finitePlaceEmbedding v (cpt v x))⁻¹) = 1 ∧ x = x * (RamanujanSelberg.finitePlaceEmbedding v (cpt v x))⁻¹ * RamanujanSelberg.finitePlaceEmbedding v (cpt v x) := by
  refine ⟨?_, by group⟩
  rw [map_mul, map_inv, cpt_jFin_same, mul_inv_cancel]

theorem beta_left [IsTotallyComplex k] (Sg : Finset (RamanujanSelberg.Pl k)) (β : RamanujanSelberg.G k r → ℂ) (hT : IsAdelicTestFunction₂ Sg β) (v : RamanujanSelberg.Pl k)
    (hv : v ∉ Sg) (y : GL (Fin r) (v.adicCompletion k)) (hy : y ∈ RamanujanSelberg.KO v r) (h : RamanujanSelberg.G k r) :
    β (RamanujanSelberg.finitePlaceEmbedding v y * h) = β h := by
  obtain ⟨hs, hr⟩ := hT.2.2.2.2 v hv
  by_cases hb : cpt v h ∈ RamanujanSelberg.KO v r
  · obtain ⟨h1, h2⟩ := split_v v h
    set u := cpt v h
    set h' := h * (RamanujanSelberg.finitePlaceEmbedding v u)⁻¹
    rw [h2, ← mul_assoc, ← comm_v v h' h1 y, mul_assoc, ← map_mul, hr _ ((RamanujanSelberg.KO v r).mul_mem hy hb), hr _ hb]
  · have e1 : β h = 0 := by by_contra hne; exact hb (hs h hne)
    have e2 : β (RamanujanSelberg.finitePlaceEmbedding v y * h) = 0 := by
      by_contra hne
      have := hs _ hne
      rw [map_mul, cpt_jFin_same] at this
      exact hb ((Subgroup.mul_mem_cancel_left _ hy).1 this)
    rw [e1, e2]

theorem moEigR : ArtinGalois.AutomorphicHeckeAnalysis.Mo.EigenfunctionUnderConvolution := by
  intro k _ _ _ r Z hr Sg x φ β hφ hX hT
  have := Z.h
  have hφc : Continuous φ := (hφ.1 []).1
  have hβc : Continuous β := (hT.1 []).1
  have hint : ∀ c : RamanujanSelberg.G k r, Integrable (fun h => β h * φ (c * h)) Z.μ := fun c =>
    (hβc.mul (hφc.comp (continuous_const_mul c))).integrable_of_hasCompactSupport (hT.2.2.1.mul_right)
  refine ⟨hX.1, fun v hv => ⟨(hX.2 v hv).1, fun y hy g => ?_, fun y g => ?_⟩⟩
  · simp only [Fix.R]
    have e := integral_mul_left_eq_self (μ := Z.μ) (fun h => β h * φ (g * RamanujanSelberg.finitePlaceEmbedding v y * h)) (RamanujanSelberg.finitePlaceEmbedding v y)⁻¹
    rw [← e]
    refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
    show β ((RamanujanSelberg.finitePlaceEmbedding v y)⁻¹ * h) * φ (g * RamanujanSelberg.finitePlaceEmbedding v y * ((RamanujanSelberg.finitePlaceEmbedding v y)⁻¹ * h)) = β h * φ (g * h)
    rw [mul_assoc g, mul_inv_cancel_left, ← map_inv, beta_left Sg β hT v hv y⁻¹ ((RamanujanSelberg.KO v r).inv_mem hy) h]
  · rw [hecke_eq, Finset.sum_apply]
    simp only [Fix.R]
    rw [← integral_finsetSum _ (fun h _ => hint _)]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
    simp only []
    rw [← Finset.mul_sum]
    by_cases hb : β h = 0
    · simp [hb]
    have hu : cpt v h ∈ RamanujanSelberg.KO v r := (hT.2.2.2.2 v hv).1 h hb
    obtain ⟨h1, h2⟩ := split_v v h
    set u := cpt v h
    set h' := h * (RamanujanSelberg.finitePlaceEmbedding v u)⁻¹
    have key : ∀ q : GL (Fin r) (v.adicCompletion k), φ (g * RamanujanSelberg.finitePlaceEmbedding v q * h) = φ (g * h' * RamanujanSelberg.finitePlaceEmbedding v q) := by
      intro q
      rw [h2, ← mul_assoc, mul_assoc g, ← comm_v v h' h1 q, ← mul_assoc, (hX.2 v hv).2.1 u hu]
    simp only [key]
    have e3 := (hX.2 v hv).2.2 y (g * h')
    rw [hecke_eq, Finset.sum_apply] at e3
    rw [e3, ← (hX.2 v hv).2.1 u hu (g * h'), mul_assoc g h', ← h2]
    ring

end ArtinGaloisProofs.EigenfunctionModule₂
