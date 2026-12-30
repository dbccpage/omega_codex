import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SystemCentralCharacter.IntegralComponents
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SystemCentralCharacter
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.Cen2

theorem exists_const_of_finprod_eq_one {V : Type} {G : V → Type} [∀ v, One (G v)] (fv : ∀ v, G v → ℂ)
    (h1 : ∀ x : (∀ v, G v), ∏ᶠ v, fv v (x v) = 1) (h2 : ∀ᶠ v in cofinite, fv v = 1) (v₀ : V) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ y, fv v₀ y = c := by
  have hfin : {v | ¬ fv v = 1}.Finite := h2
  set T : Finset V := insert v₀ hfin.toFinset
  set P : ℂ := ∏ v ∈ T.erase v₀, fv v 1
  have key : ∀ y, fv v₀ y * P = 1 := by
    intro y
    have h := h1 (Function.update (fun _ => 1) v₀ y)
    rw [finprod_eq_prod_of_mulSupport_subset (s := T)] at h
    · rw [← Finset.mul_prod_erase T _ (Finset.mem_insert_self v₀ _)] at h
      simp only [Function.update_self] at h
      rw [← h]
      congr 1
      refine Finset.prod_congr rfl fun v hv => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]
    · intro v hv
      by_contra hvT
      apply hv
      have hne : v ≠ v₀ := fun h => hvT (h ▸ Finset.mem_insert_self v₀ _)
      have hv1 : fv v = 1 := by
        by_contra h'
        exact hvT (Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr h'))
      simp [Function.update_of_ne hne, hv1]
  have hP : P ≠ 0 := fun h => by simpa [h] using key 1
  exact ⟨P⁻¹, inv_ne_zero hP, fun y => eq_inv_of_mul_eq_one_left (key y)⟩

variable {k : Fld} [NumberField k] [IsCMField k]

theorem exists_unif (w : RamanujanSelberg.Pl k) : ∃ ϖ : (w.adicCompletion k)ˣ, RamanujanSelberg.Unif w ϖ := by
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer k
  have hne : ((π : k) : w.adicCompletion k) ≠ 0 := by
    intro h
    have h2 := HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (K := k) (v := w) π
    rw [h, map_zero, hπ] at h2
    exact WithZero.coe_ne_zero h2.symm
  refine ⟨Units.mk0 _ hne, ?_⟩
  unfold RamanujanSelberg.Unif
  rw [Units.val_mk0, HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (K := k) (v := w) π, hπ]

theorem circle_root (N : ℕ) (hN : 0 < N) (a : ℂ) (ha : ‖a‖ = 1) : ∃ r : Circle, (r : ℂ) ^ N = a := by
  refine ⟨Circle.exp (a.arg / N), ?_⟩
  rw [Circle.coe_exp, ← Complex.exp_nat_mul]
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I a, ha]
  push_cast
  rw [one_mul]
  congr 1
  field_simp

theorem norm_prod_one (s : Multiset ℂ) (h : ∀ z ∈ s, ‖z‖ = 1) : ‖s.prod‖ = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul, h a (Multiset.mem_cons_self a s),
      ih fun z hz => h z (Multiset.mem_cons_of_mem hz), one_mul]

theorem zeta_spec (hSat : SatCen) (hM : ArtinGalois.PW.MemShape) (hB : BaseField k) (Tw : Tower2 k) (n : ℕ)
    (hTw : Tw.N = 2 * n + 1) (i : ArtinGalois.PW.Fam Tw) (v : (places k).V) (hv : v.1 ∉ Tw.S) (t : Tw.Dat)
    (ht : t ∈ i.2.1) : (t ⟨v.1, hv⟩).prod = (zeta Tw i v : ℂ) ^ Tw.N := by
  obtain ⟨e, F, t₀, ht₀, hF⟩ := i
  have key : ∀ t' ∈ F, (satAt Tw t' v.1).prod = (satAt Tw t₀ v.1).prod := by
    intro t' ht'
    rw [hF] at ht'
    obtain ⟨-, f₁, f₂, hn₁, hn₂, hm₁, hm₂, ⟨ω, hω₁, hω₂⟩, -⟩ := ht'
    obtain ⟨ϖ, hϖ⟩ := exists_unif v.1
    have e1 := (hSat k f₁.n f₁.φ ω v.1 (t₀ ⟨v.1, hv⟩) hω₁ f₁.cusp.ne (hm₁.2.2.1 ⟨v.1, hv⟩)).1 ϖ hϖ
    have e2 := (hSat k f₂.n f₂.φ ω v.1 (t' ⟨v.1, hv⟩) hω₂ f₂.cusp.ne (hm₂.2.2.1 ⟨v.1, hv⟩)).1 ϖ hϖ
    simp only [satAt, dif_pos hv]
    rw [← e1, ← e2]
  have hnorm : ‖(satAt Tw t₀ v.1).prod‖ = 1 :=
    norm_prod_one _ (hM k Tw n e hB hTw t₀ ht₀ v.1 hv).1
  have hN : 0 < Tw.N := by rw [hTw]; omega
  obtain ⟨r, hr⟩ := circle_root Tw.N hN _ hnorm
  have h : ∃ z : Circle, ∀ t ∈ (⟨e, F, t₀, ht₀, hF⟩ : ArtinGalois.PW.Fam Tw).2.1, (satAt Tw t v.1).prod = (z : ℂ) ^ Tw.N :=
    ⟨r, fun t' ht' => (key t' ht').trans hr.symm⟩
  unfold zeta
  rw [dif_pos h]
  have := h.choose_spec t ht
  simpa [satAt, hv] using this

end ArtinGaloisProofs.SystemCentralCharacter
