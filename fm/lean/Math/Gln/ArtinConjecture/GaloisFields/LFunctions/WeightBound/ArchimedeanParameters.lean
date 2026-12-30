import Gln.ArtinConjecture.GaloisFields.LFunctions.WeightBound.EmbeddingSums
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex Filter Topology Set
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_wt
open ArtinGalois.PW DworkFamily.St ArtinGalois.FieldTowers

section par
open scoped Classical
variable {k : Fld} [NumberField k] [IsCMField k]

def formArchimedeanParameters (f : RamanujanSelberg.Form k) : InfinitePlace k → Multiset (ℤ × ℂ) := fun w =>
  if h : ∃ P, ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ φ, ArtinGalois.Par.OfForm r f φ → φ.co w (IsTotallyComplex.isComplex w) = P
  then h.choose else 0

theorem exists_formArchimedeanParameters_eq (hL : LocalCorrespondence.LLC) (hComp : ArtinGalois.LocalGlobalCompatibilityInputs.Comp) (f : RamanujanSelberg.Form k) (hf : ArtinGalois.Aut.Sph f.φ) :
    ∃ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec) (θ₀ : ArtinGalois.Par.Fam k), LocalCorrespondence.IsLocalLanglandsData a ε r ∧ ArtinGalois.Par.OfForm r f θ₀ ∧
      ∀ w, formArchimedeanParameters f w = θ₀.co w (IsTotallyComplex.isComplex w) := by
  obtain ⟨a₀, ε₀, r₀, hIsL⟩ := hL.2.2.1
  have hc := hComp a₀ ε₀ r₀ hIsL k (ArtinGalois.Par.single f) (fun _ => hf)
  obtain ⟨φ₁, θ, hθ, -, -, -⟩ := hc.1
  let i0 : Fin (ArtinGalois.Par.single f).r := ⟨0, Nat.one_pos⟩
  refine ⟨a₀, ε₀, r₀, θ i0, hIsL, hθ i0, fun w => ?_⟩
  have key : ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ φ, ArtinGalois.Par.OfForm r f φ →
      φ.co w (IsTotallyComplex.isComplex w) = (θ i0).co w (IsTotallyComplex.isComplex w) := by
    intro a ε r h φ hφ
    have h1 : ArtinGalois.Par.OfSum r₀ (ArtinGalois.Par.single f) φ := ofSum_single (ofForm_transfer hL hIsL h hφ)
    have h2 : ArtinGalois.Par.OfSum r₀ (ArtinGalois.Par.single f) (θ i0) := ofSum_single (hθ i0)
    have := ((hc.2 φ h1).2.2.2 (θ i0) h2).1
    exact congrFun (congrFun this.2 w) _
  have hex : ∃ P, ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ φ, ArtinGalois.Par.OfForm r f φ →
      φ.co w (IsTotallyComplex.isComplex w) = P := ⟨_, key⟩
  unfold formArchimedeanParameters
  rw [dif_pos hex]
  exact (hex.choose_spec a₀ ε₀ r₀ hIsL (θ i0) (hθ i0)).symm

theorem par_facts (ht : ArtinGalois.AutomorphicAnalyticInputs.Tree) (f : RamanujanSelberg.Form k) (hN : ArtinGalois.AutomorphicAnalyticInputs.IsNormalizedForm f) (R : ℕ) (hR : f.n ≤ R) :
    (∀ w, ∀ c ∈ formArchimedeanParameters f w, |c.2.re| ≤ 1 / 2 - 1 / ((R : ℝ) ^ 2 + 1)) ∧
    (∀ w, (formArchimedeanParameters f w).map (fun c => (c.1, -star c.2)) = formArchimedeanParameters f w) ∧
    (∀ w, Multiset.card (formArchimedeanParameters f w) ≤ R) ∧
    ((Finset.univ.val.bind (formArchimedeanParameters f)).map Prod.snd).sum = 0 ∧
    Finset.univ.val.bind (formArchimedeanParameters f) ≠ 0 ∧
    (∏ τ, ((ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter f τ).map fun z => 1 + ‖z‖).prod) = ArchimedeanParameterProduct (formArchimedeanParameters f) := by
  obtain ⟨a, ε, r, θ₀, hIsL, hθ₀, hP⟩ := exists_formArchimedeanParameters_eq ht.llc ht.comp f hN.1
  have hn : f.n = θ₀.n := hθ₀.1
  have hcard : ∀ w, Multiset.card (formArchimedeanParameters f w) = f.n := fun w => by rw [hP, θ₀.dimC, hn]
  have hMS := ht.ms a ε r hIsL k f θ₀ hN.1 hθ₀
  have hSm := ht.small a ε r hIsL k (ArtinGalois.Par.single f) θ₀ ⟨fun _ => rfl, fun _ => hN.1⟩ (ofSum_single hθ₀)
  have hCD := (ht.conductorInfCharCompat₂ k f hN.1).2.2 a ε r hIsL θ₀ hθ₀
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w c hc
    rw [hP] at hc
    have h1 := hMS.2.2 w _ c hc
    have hfR : ((f.n : ℝ)) ^ 2 + 1 ≤ (R : ℝ) ^ 2 + 1 := by
      have : (f.n : ℝ) ≤ R := by exact_mod_cast hR
      nlinarith [(Nat.cast_nonneg f.n : (0 : ℝ) ≤ f.n)]
    have h2 : 1 / ((R : ℝ) ^ 2 + 1) ≤ 1 / ((f.n : ℝ) ^ 2 + 1) := one_div_le_one_div_of_le (by positivity) hfR
    linarith
  · intro w; rw [hP]; exact (hSm.2.2 w _).2
  · intro w; rw [hcard]; exact hR
  · rw [Multiset.map_bind, Multiset.sum_bind]
    have hsum := hN.2
    rw [sum_emb] at hsum
    have e : ∀ w : InfinitePlace k, (ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter f w.embedding).sum +
        (ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter f (ComplexEmbedding.conjugate w.embedding)).sum = 2 * ((formArchimedeanParameters f w).map Prod.snd).sum := by
      intro w
      rw [(hCD w (IsTotallyComplex.isComplex w)).1, (hCD w (IsTotallyComplex.isComplex w)).2, ← hP w, ← Multiset.sum_map_add, ← Multiset.sum_map_mul_left]
      congr 1; apply Multiset.map_congr rfl; intro c _; ring
    simp only [e] at hsum
    rw [← Finset.mul_sum] at hsum
    have : ∑ w : InfinitePlace k, ((formArchimedeanParameters f w).map Prod.snd).sum = 0 := by
      rcases mul_eq_zero.mp hsum with h | h
      · norm_num at h
      · exact h
    rw [← this, Finset.sum_eq_multiset_sum]
  · obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace k))
    have hne : formArchimedeanParameters f w ≠ 0 := by
      intro h0; have := hcard w; rw [h0, Multiset.card_zero] at this; exact f.pos.ne this
    obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hne
    exact Multiset.card_pos.mp (Multiset.card_pos_iff_exists_mem.mpr
      ⟨c, Multiset.mem_bind.mpr ⟨w, Finset.mem_univ _, hc⟩⟩)
  · rw [prod_emb]
    unfold ArchimedeanParameterProduct
    apply Finset.prod_congr rfl
    intro w _
    rw [(hCD w (IsTotallyComplex.isComplex w)).1, (hCD w (IsTotallyComplex.isComplex w)).2, ← hP w, Multiset.map_map, Multiset.map_map, ← Multiset.prod_map_mul]
    rfl
end par
end ArtinGaloisProofs.a12_wt
