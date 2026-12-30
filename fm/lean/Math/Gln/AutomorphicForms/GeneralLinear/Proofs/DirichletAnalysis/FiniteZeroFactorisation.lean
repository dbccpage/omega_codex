import Gln.AutomorphicForms.GeneralLinear.DirichletAnalysis.SeriesAndEntireFunctions

open Filter Complex Set Metric Topology
noncomputable section
namespace GeneralLinearForms.Proofs₂.HadamardFiniteZeroFactorisation

def ZeroProduct (A : ℂ → ℂ) (T : Finset ℂ) (w : ℂ) : ℂ := ∏ ρ ∈ T, (w - ρ) ^ analyticOrderNatAt A ρ

lemma ord_ne_top {A : ℂ → ℂ} {s : ℂ} (hA : Differentiable ℂ A) (hs : A s ≠ 0) (z : ℂ) :
    analyticOrderAt A z ≠ ⊤ := by
  have h0 : analyticOrderAt A s ≠ ⊤ := by
    rw [analyticOrderAt_eq_zero.mpr (Or.inr hs)]; exact ENat.zero_ne_top
  exact AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (fun z _ => hA.analyticAt z) isPreconnected_univ
    (mem_univ s) (mem_univ z) h0

lemma ord_pos {A : ℂ → ℂ} {s : ℂ} (hA : Differentiable ℂ A) (hs : A s ≠ 0) {z : ℂ} (hz : A z = 0) :
    analyticOrderNatAt A z ≠ 0 := by
  intro h
  have h1 : analyticOrderAt A z = 0 := by
    rw [← Nat.cast_analyticOrderNatAt (ord_ne_top hA hs z), h]; rfl
  rcases analyticOrderAt_eq_zero.mp h1 with h2 | h2
  · exact h2 (hA.analyticAt z)
  · exact h2 hz

lemma differentiable_zeroProduct (A : ℂ → ℂ) (T : Finset ℂ) : Differentiable ℂ (ZeroProduct A T) := by
  unfold ZeroProduct; fun_prop

lemma zeroProduct_ne_zero {A : ℂ → ℂ} {T : Finset ℂ} {w : ℂ} (hw : w ∉ T) : ZeroProduct A T w ≠ 0 := by
  unfold ZeroProduct
  rw [Finset.prod_ne_zero_iff]
  intro ρ hρ
  exact pow_ne_zero _ (sub_ne_zero.mpr (fun h => hw (h ▸ hρ)))

theorem factor {A : ℂ → ℂ} {s : ℂ} (T : Finset ℂ) (hA : Differentiable ℂ A) (hs : A s ≠ 0)
    (hT : ∀ ρ ∈ T, A ρ = 0) : ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ (∀ w, A w = ZeroProduct A T w * G w) ∧
      ∀ w, (w ∈ T ∨ A w ≠ 0) → G w ≠ 0 := by
  classical
  have ex : ∀ ρ : ℂ, ∃ g : ℂ → ℂ, AnalyticAt ℂ g ρ ∧ g ρ ≠ 0 ∧
      ∀ᶠ z in 𝓝 ρ, A z = (z - ρ) ^ analyticOrderNatAt A ρ • g z := fun ρ =>
    (hA.analyticAt ρ).analyticOrderAt_eq_natCast.mp (Nat.cast_analyticOrderNatAt (ord_ne_top hA hs ρ)).symm
  choose g hg hg0 hfg using ex
  let Q : ℂ → ℂ → ℂ := fun ρ w => ∏ σ ∈ T.erase ρ, (w - σ) ^ analyticOrderNatAt A σ
  have hQd : ∀ ρ, Differentiable ℂ (Q ρ) := fun ρ => by fun_prop
  have hQ0 : ∀ ρ, Q ρ ρ ≠ 0 := by
    intro ρ
    rw [Finset.prod_ne_zero_iff]
    intro σ hσ
    exact pow_ne_zero _ (sub_ne_zero.mpr (fun h => (Finset.ne_of_mem_erase hσ) h.symm))
  have hPQ : ∀ ρ ∈ T, ∀ w, ZeroProduct A T w = (w - ρ) ^ analyticOrderNatAt A ρ * Q ρ w := by
    intro ρ hρ w
    exact (Finset.mul_prod_erase T (fun σ => (w - σ) ^ analyticOrderNatAt A σ) hρ).symm
  let G : ℂ → ℂ := fun w => if w ∈ T then g w w / Q w w else A w / ZeroProduct A T w
  have hGan : ∀ w, AnalyticAt ℂ G w := by
    intro w
    by_cases hw : w ∈ T
    · have hev : G =ᶠ[𝓝 w] fun z => g w z / Q w z := by
        have hcl : (↑(T.erase w) : Set ℂ)ᶜ ∈ 𝓝 w :=
          (T.erase w).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
        filter_upwards [hfg w, hcl] with z hz hzT
        by_cases hzw : z = w
        · subst hzw; simp [G, hw]
        · have hzT' : z ∉ T := fun h => hzT (Finset.mem_erase.mpr ⟨hzw, h⟩)
          simp only [G, hzT', if_false]
          rw [hz, hPQ w hw z, smul_eq_mul]
          exact mul_div_mul_left _ _ (pow_ne_zero _ (sub_ne_zero.mpr hzw))
      exact ((hg w).div ((hQd w).analyticAt w) (hQ0 w)).congr hev.symm
    · have hev : G =ᶠ[𝓝 w] fun z => A z / ZeroProduct A T z := by
        have hcl : (↑T : Set ℂ)ᶜ ∈ 𝓝 w := T.finite_toSet.isClosed.isOpen_compl.mem_nhds (by simpa using hw)
        filter_upwards [hcl] with z hz
        have hz' : z ∉ T := by simpa using hz
        simp [G, hz']
      exact ((hA.analyticAt w).div ((differentiable_zeroProduct A T).analyticAt w) (zeroProduct_ne_zero hw)).congr hev.symm
  refine ⟨G, fun w => (hGan w).differentiableAt, ?_, ?_⟩
  · intro w
    by_cases hw : w ∈ T
    · have hP : ZeroProduct A T w = 0 := by
        unfold ZeroProduct
        exact Finset.prod_eq_zero hw (by rw [sub_self]; exact zero_pow (ord_pos hA hs (hT w hw)))
      rw [hP, zero_mul, hT w hw]
    · simp only [G, hw, if_false]
      rw [mul_div_cancel₀ _ (zeroProduct_ne_zero hw)]
  · intro w hw
    by_cases hwT : w ∈ T
    · simp only [G, hwT, if_true]; exact div_ne_zero (hg0 w) (hQ0 w)
    · simp only [G, hwT, if_false]
      exact div_ne_zero (hw.resolve_left hwT) (zeroProduct_ne_zero hwT)

end GeneralLinearForms.Proofs₂.HadamardFiniteZeroFactorisation
