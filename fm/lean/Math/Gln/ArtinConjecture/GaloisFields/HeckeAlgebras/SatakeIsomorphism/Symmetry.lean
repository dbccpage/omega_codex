import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeIsomorphism.IwasawaExponents
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Finset
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_satake
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.Sph Equiv
variable {k : Type} [Field k] [NumberField k] {n : ℕ} (w : RamanujanSelberg.Pl k)

theorem cc_perm (t : Fin n → ℂ) (σ : Perm (Fin n)) (r : ℕ) : cc w (t ∘ σ) r = cc w t r := by
  unfold cc; congr 1
  rw [← Finset.esymm_map_val, ← Finset.esymm_map_val, ← Multiset.map_map, Multiset.map_univ_val_equiv]

theorem lamG_comp_perm {t : Fin n → ℂ} (ht : NZt t) (σ : Perm (Fin n)) (g : GL (Fin n) (w.adicCompletion k)) :
    ArtinGalois.AutomorphicAnalyticInputs.sphericalHeckeEigenvalue₂ w (t ∘ σ) g = ArtinGalois.AutomorphicAnalyticInputs.sphericalHeckeEigenvalue₂ w t g := by
  obtain ⟨J, hJ⟩ := ex_reps (v := w) g
  rw [heckeEigenvalue_eq_sum_sphericalFunction w _ g hJ, heckeEigenvalue_eq_sum_sphericalFunction w _ g hJ]
  have s1 : ∀ y : Fin n → ℂ, iwasawaSphericalFunction (v := w) y 1 = 1 := fun y => iwasawaSphericalFunction_of_integral (one_mem _)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : t ∘ σ = t := funext fun i => i.elim0
    rw [this]
  · have : NeZero n := ⟨hn.ne'⟩
    have h1 := isHeckeEigenfunction_sphericalFunction (v := w) (t := t ∘ σ) (fun i => ht (σ i))
    rw [show cc w (t ∘ σ) = cc w t from funext (cc_perm w t σ)] at h1
    have h2 := isHeckeEigenfunction_sphericalFunction (v := w) ht
    have u := uniq (cc_ne ht) h1 h2 g
    rw [fib' h1.1 hJ, fib' h2.1 hJ]
    rw [s1, s1, one_mul, one_mul] at u
    rw [u]

theorem expand (l : Fin n → ℤ) {J : Finset (GL (Fin n) (w.adicCompletion k))}
    (hJ : DefiniteUnitaryGroup.IsReps (IntegralGLSubgroup w (Fin n)) (tμ n w l) J) (t : Fin n → ℂ) (ht : NZt t) :
    ArtinGalois.AutomorphicAnalyticInputs.sphericalHeckeEigenvalue₂ w t (tμ n w l) * ArtinGalois.AutomorphicAnalyticInputs.weylNumeratorGL 0 t =
      ∑ h ∈ J, (δnh w (iwasawaExponent₂ h) : ℂ) * ArtinGalois.AutomorphicAnalyticInputs.weylNumeratorGL (iwasawaExponent₂ h) t :=
  alt_sym J (fun h => (δnh w (iwasawaExponent₂ h) : ℂ)) (fun h => iwasawaExponent₂ h) (fun t => ArtinGalois.AutomorphicAnalyticInputs.sphericalHeckeEigenvalue₂ w t (tμ n w l))
    (fun t ht σ => lamG_comp_perm w ht σ _) (fun t _ => by rw [heckeEigenvalue_eq_sum_sphericalFunction w t _ hJ]; rfl) t ht

def HeckeEigenvalueCombination (d : (Fin n → ℤ) →₀ ℂ) (t : Fin n → ℂ) : ℂ := d.sum fun μ c => c * ArtinGalois.AutomorphicAnalyticInputs.sphericalHeckeEigenvalue₂ w t (tμ n w μ)

def Gd (l : Fin n → ℤ) (Fn : (Fin n → ℂ) → ℂ) : Prop := ∃ d : (Fin n → ℤ) →₀ ℂ,
  (∀ μ ∈ d.support, ArtinGalois.AutomorphicAnalyticInputs.DomLe μ l) ∧ ∀ t, NZt t → Fn t = HeckeEigenvalueCombination w d t * ArtinGalois.AutomorphicAnalyticInputs.weylNumeratorGL 0 t

variable {w}

theorem Gd_congr_of_eq_on_NZt {l : Fin n → ℤ} {F1 F2 : (Fin n → ℂ) → ℂ} (h : Gd w l F1) (e : ∀ t, NZt t → F2 t = F1 t) :
    Gd w l F2 := let ⟨d, hd, hF⟩ := h; ⟨d, hd, fun t ht => by rw [e t ht, hF t ht]⟩

theorem isHeckeAlternantCombination_add {l : Fin n → ℤ} {F1 F2 : (Fin n → ℂ) → ℂ} (h1 : Gd w l F1) (h2 : Gd w l F2) :
    Gd w l (fun t => F1 t + F2 t) := by
  obtain ⟨d1, hd1, e1⟩ := h1
  obtain ⟨d2, hd2, e2⟩ := h2
  refine ⟨d1 + d2, fun μ hμ => ?_, fun t ht => ?_⟩
  · rcases Finset.mem_union.1 (Finsupp.support_add hμ) with h | h
    exacts [hd1 μ h, hd2 μ h]
  · show F1 t + F2 t = _
    rw [e1 t ht, e2 t ht, HeckeEigenvalueCombination, HeckeEigenvalueCombination, HeckeEigenvalueCombination, Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
    ring

theorem isHeckeAlternantCombination_smul {l : Fin n → ℤ} {F1 : (Fin n → ℂ) → ℂ} (b : ℂ) (h1 : Gd w l F1) : Gd w l (fun t => b * F1 t) := by
  obtain ⟨d1, hd1, e1⟩ := h1
  refine ⟨b • d1, fun μ hμ => hd1 μ (Finsupp.support_smul hμ), fun t ht => ?_⟩
  show b * F1 t = _
  rw [e1 t ht, HeckeEigenvalueCombination, HeckeEigenvalueCombination, Finsupp.sum_smul_index' (fun _ => zero_mul _), ← mul_assoc, Finsupp.mul_sum]
  simp only [smul_eq_mul, mul_assoc]

theorem isHeckeAlternantCombination_zero (l : Fin n → ℤ) : Gd w l (fun _ => 0) := ⟨0, by simp, fun t _ => by simp [HeckeEigenvalueCombination]⟩

theorem isHeckeAlternantCombination_sum {l : Fin n → ℤ} {ι : Type} (s : Finset ι) (Fn : ι → (Fin n → ℂ) → ℂ) (h : ∀ i ∈ s, Gd w l (Fn i)) :
    Gd w l (fun t => ∑ i ∈ s, Fn i t) := by
  induction s using Finset.induction_on with
  | empty => simpa using isHeckeAlternantCombination_zero (w := w) l
  | insert a s ha ih =>
    have := isHeckeAlternantCombination_add (h a (mem_insert_self a s)) (ih fun i hi => h i (mem_insert_of_mem hi))
    refine Gd_congr_of_eq_on_NZt this fun t _ => ?_
    rw [sum_insert ha]

theorem isHeckeAlternantCombination_mono {κ l : Fin n → ℤ} {Fn : (Fin n → ℂ) → ℂ} (h : Gd w κ Fn) (hκ : ArtinGalois.AutomorphicAnalyticInputs.DomLe κ l) : Gd w l Fn :=
  let ⟨d, hd, hF⟩ := h; ⟨d, fun μ hμ => dominanceLe_trans (hd μ hμ) hκ, hF⟩

theorem Gd_lamG_mul_altA {l : Fin n → ℤ} (hl : Antitone l) :
    Gd w l (fun t => ArtinGalois.AutomorphicAnalyticInputs.sphericalHeckeEigenvalue₂ w t (tμ n w l) * ArtinGalois.AutomorphicAnalyticInputs.weylNumeratorGL 0 t) := by
  refine ⟨Finsupp.single l 1, fun μ hμ => ?_, fun t _ => ?_⟩
  · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hμ)]; exact dominanceLe_refl hl
  · rw [HeckeEigenvalueCombination, Finsupp.sum_single_index (zero_mul _), one_mul]

end ArtinGaloisProofs.a12_satake
