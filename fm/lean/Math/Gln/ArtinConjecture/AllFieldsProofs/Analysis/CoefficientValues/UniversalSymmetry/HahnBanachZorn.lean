import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UniversalSymmetry.IngletonNestedBalls
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology

variable {p : ℕ} [Fact p.Prime]

theorem subfield_smul_eq_mul (K : PField p) [FiniteDimensional ℚ_[p] K] (a : CritCl.NormalClosureCoefficientField K) (x : ℂ_[p]) :
    a • x = (a : ℂ_[p]) * x := rfl

def isNormBoundedPartialForm (K : PField p) [FiniteDimensional ℚ_[p] K] {r : ℕ} (e β : Fin r → ℂ_[p])
    (g : ℂ_[p] →ₗ.[CritCl.NormalClosureCoefficientField K] CritCl.NormalClosureCoefficientField K) : Prop :=
  ∀ (x : g.domain) (d : Fin r → CritCl.NormalClosureCoefficientField K),
    ‖((g x : CritCl.NormalClosureCoefficientField K) : ℂ_[p]) + ∑ j, (d j : ℂ_[p]) * β j‖ ≤ ‖(x : ℂ_[p]) + ∑ j, (d j : ℂ_[p]) * e j‖

theorem hahnBanach_extend_singleton (K : PField p) [FiniteDimensional ℚ_[p] K] {r : ℕ} (e β : Fin r → ℂ_[p])
    (hβ : ∀ j, β j ∈ CritCl.NormalClosureCoefficientField K) (g : ℂ_[p] →ₗ.[CritCl.NormalClosureCoefficientField K] CritCl.NormalClosureCoefficientField K) (hg : isNormBoundedPartialForm K e β g)
    (z : ℂ_[p]) (hz : z ∉ g.domain) :
    ∃ c : CritCl.NormalClosureCoefficientField K, isNormBoundedPartialForm K e β (g.supSpanSingleton z c hz) := by
  have hd : ∀ i i' : g.domain × (Fin r → CritCl.NormalClosureCoefficientField K),
      ‖-(((g i.1 : CritCl.NormalClosureCoefficientField K) : ℂ_[p]) + ∑ j, (i.2 j : ℂ_[p]) * β j) - -(((g i'.1 : CritCl.NormalClosureCoefficientField K) : ℂ_[p]) + ∑ j, (i'.2 j : ℂ_[p]) * β j)‖
        ≤ max ‖z + ((i.1 : ℂ_[p]) + ∑ j, (i.2 j : ℂ_[p]) * e j)‖ ‖z + ((i'.1 : ℂ_[p]) + ∑ j, (i'.2 j : ℂ_[p]) * e j)‖ := by
    intro i i'
    have key := hg (i'.1 - i.1) (i'.2 - i.2)
    calc _ = ‖((g (i'.1 - i.1) : CritCl.NormalClosureCoefficientField K) : ℂ_[p]) + ∑ j, (((i'.2 - i.2) j : CritCl.NormalClosureCoefficientField K) : ℂ_[p]) * β j‖ := by
          congr 1; simp only [LinearPMap.map_sub, Pi.sub_apply, Subfield.coe_sub, sub_mul, Finset.sum_sub_distrib]; ring
      _ ≤ _ := key
      _ = ‖(z + ((i'.1 : ℂ_[p]) + ∑ j, (i'.2 j : ℂ_[p]) * e j)) - (z + ((i.1 : ℂ_[p]) + ∑ j, (i.2 j : ℂ_[p]) * e j))‖ := by
          congr 1; simp only [Submodule.coe_sub, Pi.sub_apply, Subfield.coe_sub, sub_mul, Finset.sum_sub_distrib]; ring
      _ ≤ _ := by
            have h1 : ∀ u v : ℂ_[p], ‖u - v‖ ≤ max ‖u‖ ‖v‖ := fun u v => by
              rw [sub_eq_add_neg, ← norm_neg v]; exact IsUltrametricDist.norm_add_le_max _ _
            exact (h1 _ _).trans (max_comm _ _).le
  obtain ⟨c, hcL, hc⟩ := exists_mem_nested_closedBalls K (I := g.domain × (Fin r → CritCl.NormalClosureCoefficientField K))
    (fun i => -(((g i.1 : CritCl.NormalClosureCoefficientField K) : ℂ_[p]) + ∑ j, (i.2 j : ℂ_[p]) * β j))
    (fun i => ‖z + ((i.1 : ℂ_[p]) + ∑ j, (i.2 j : ℂ_[p]) * e j)‖)
    (fun i => neg_mem (add_mem (g i.1).2 (sum_mem fun j _ => mul_mem (i.2 j).2 (hβ j))))
    (fun i => norm_nonneg _) hd
  refine ⟨⟨c, hcL⟩, ?_⟩
  rintro ⟨w, hw⟩ d
  rcases Submodule.mem_sup.1 hw with ⟨x, hx, y', hy', rfl⟩
  rcases Submodule.mem_span_singleton.1 hy' with ⟨a, rfl⟩
  rw [LinearPMap.supSpanSingleton_apply_mk _ _ _ _ _ hx]
  simp only [RingHom.id_apply]
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using hg ⟨x, hx⟩ d
  have H := hc (⟨a⁻¹ • x, g.domain.smul_mem _ hx⟩, fun j => a⁻¹ * d j)
  have hgs : ((g ⟨a⁻¹ • x, g.domain.smul_mem _ hx⟩ : CritCl.NormalClosureCoefficientField K) : ℂ_[p]) =
      ((a : ℂ_[p]))⁻¹ * ((g ⟨x, hx⟩ : CritCl.NormalClosureCoefficientField K) : ℂ_[p]) := by
    have := g.map_smul a⁻¹ ⟨x, hx⟩
    rw [show (⟨a⁻¹ • x, g.domain.smul_mem _ hx⟩ : g.domain) = a⁻¹ • ⟨x, hx⟩ from rfl, this]
    simp [Subfield.coe_inv]
  have hsβ : ∑ j, (((a⁻¹ * d j : CritCl.NormalClosureCoefficientField K)) : ℂ_[p]) * β j = ((a : ℂ_[p]))⁻¹ * ∑ j, (d j : ℂ_[p]) * β j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; simp [Subfield.coe_inv]; ring
  have hse : ∑ j, (((a⁻¹ * d j : CritCl.NormalClosureCoefficientField K)) : ℂ_[p]) * e j = ((a : ℂ_[p]))⁻¹ * ∑ j, (d j : ℂ_[p]) * e j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; simp [Subfield.coe_inv]; ring
  dsimp only at H
  rw [hgs, hsβ, hse, subfield_smul_eq_mul, Subfield.coe_inv] at H
  rw [Subfield.coe_add, smul_eq_mul, Subfield.coe_mul, subfield_smul_eq_mul]
  have ha' : (a : ℂ_[p]) ≠ 0 := by exact_mod_cast ha
  generalize ((g ⟨x, hx⟩ : CritCl.NormalClosureCoefficientField K) : ℂ_[p]) = G at H ⊢
  generalize ∑ j, (d j : ℂ_[p]) * β j = Sb at H ⊢
  generalize ∑ j, (d j : ℂ_[p]) * e j = Se at H ⊢
  have e1 : G + (a : ℂ_[p]) * c + Sb = (a : ℂ_[p]) * (c - -((a : ℂ_[p])⁻¹ * G + (a : ℂ_[p])⁻¹ * Sb)) := by
    rw [show (a : ℂ_[p]) * (c - -((a : ℂ_[p])⁻¹ * G + (a : ℂ_[p])⁻¹ * Sb)) =
        (a : ℂ_[p]) * c + (a : ℂ_[p]) * ((a : ℂ_[p])⁻¹ * G) + (a : ℂ_[p]) * ((a : ℂ_[p])⁻¹ * Sb) by ring,
      mul_inv_cancel_left₀ ha', mul_inv_cancel_left₀ ha']
    ring
  have e2 : x + (a : ℂ_[p]) * z + Se = (a : ℂ_[p]) * (z + ((a : ℂ_[p])⁻¹ * x + (a : ℂ_[p])⁻¹ * Se)) := by
    rw [show (a : ℂ_[p]) * (z + ((a : ℂ_[p])⁻¹ * x + (a : ℂ_[p])⁻¹ * Se)) =
        (a : ℂ_[p]) * z + (a : ℂ_[p]) * ((a : ℂ_[p])⁻¹ * x) + (a : ℂ_[p]) * ((a : ℂ_[p])⁻¹ * Se) by ring,
      mul_inv_cancel_left₀ ha', mul_inv_cancel_left₀ ha']
    ring
  rw [e1, e2, norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left H (norm_nonneg _)

theorem hahnBanach_ingleton (K : PField p) [FiniteDimensional ℚ_[p] K] {r : ℕ} (e β : Fin r → ℂ_[p])
    (hβ : ∀ j, β j ∈ CritCl.NormalClosureCoefficientField K)
    (le : ∀ d : Fin r → ℂ_[p], (∀ j, d j ∈ CritCl.NormalClosureCoefficientField K) → ‖∑ j, d j * β j‖ ≤ ‖∑ j, d j * e j‖) :
    ∃ b, IsForm K b ∧ ∀ j, b (e j) = β j := by
  let S : Set (ℂ_[p] →ₗ.[CritCl.NormalClosureCoefficientField K] CritCl.NormalClosureCoefficientField K) := {g | isNormBoundedPartialForm K e β g}
  have h0 : (⊥ : ℂ_[p] →ₗ.[CritCl.NormalClosureCoefficientField K] CritCl.NormalClosureCoefficientField K) ∈ S := by
    rintro ⟨x, hx⟩ d
    have hx0 : x = 0 := (Submodule.mem_bot _).1 hx
    subst hx0
    have : (⊥ : ℂ_[p] →ₗ.[CritCl.NormalClosureCoefficientField K] CritCl.NormalClosureCoefficientField K) ⟨0, hx⟩ = 0 := LinearPMap.map_zero _
    rw [this]
    simpa using le (fun j => (d j : ℂ_[p])) (fun j => (d j).2)
  have hSc : ∀ c, c ⊆ S → IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    intro c hcs c_chain y hy
    have cne : c.Nonempty := ⟨y, hy⟩
    have hcd : DirectedOn (· ≤ ·) c := c_chain.directedOn
    refine ⟨LinearPMap.sSup c hcd, ?_, fun _ ↦ LinearPMap.le_sSup hcd⟩
    rintro ⟨x, hx⟩ d
    have hdir : DirectedOn (· ≤ ·) (LinearPMap.domain '' c) :=
      directedOn_image.2 (hcd.mono LinearPMap.domain_mono.monotone)
    rcases (Submodule.mem_sSup_of_directed (cne.image _) hdir).1 hx with ⟨_, ⟨f, hfc, rfl⟩, hfx⟩
    have hle := hcs hfc ⟨x, hfx⟩ d
    rwa [LinearPMap.sSup_apply hcd hfc ⟨x, hfx⟩]
  obtain ⟨m, -, hmax⟩ := zorn_le_nonempty₀ S hSc ⊥ h0
  have htop : ∀ z, z ∈ m.domain := by
    by_contra hne
    push Not at hne
    obtain ⟨z, hz⟩ := hne
    obtain ⟨c, hc⟩ := hahnBanach_extend_singleton K e β hβ m hmax.1 z hz
    have hle := hmax.2 hc (m.left_le_sup _ _ : m ≤ m.supSpanSingleton z c hz)
    have hz' : z ∈ (m.supSpanSingleton z c hz).domain := by
      rw [LinearPMap.domain_supSpanSingleton]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self z)
    exact hz (LinearPMap.domain_mono.monotone hle hz')
  let b : ℂ_[p] → ℂ_[p] := fun z => ((m ⟨z, htop z⟩ : CritCl.NormalClosureCoefficientField K) : ℂ_[p])
  refine ⟨b, ⟨fun z => (m ⟨z, htop z⟩).2, fun z z' => ?_, fun a ha z => ?_, fun z => ?_⟩, fun j => ?_⟩
  · show ((m (⟨z, htop z⟩ + ⟨z', htop z'⟩) : CritCl.NormalClosureCoefficientField K) : ℂ_[p]) = _
    rw [m.map_add]
    rfl
  · show ((m ((⟨a, ha⟩ : CritCl.NormalClosureCoefficientField K) • ⟨z, htop z⟩) : CritCl.NormalClosureCoefficientField K) : ℂ_[p]) = _
    rw [m.map_smul]
    rfl
  · have := hmax.1 ⟨z, htop z⟩ 0
    simpa using this
  · have := hmax.1 ⟨e j, htop (e j)⟩ (fun k => if k = j then -1 else 0)
    have hs : ∀ v : Fin r → ℂ_[p],
        ∑ k, (((if k = j then -1 else 0 : CritCl.NormalClosureCoefficientField K)) : ℂ_[p]) * v k = -v j := by
      intro v
      rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (by simp)]
      simp
    rw [hs, hs, ← sub_eq_add_neg, ← sub_eq_add_neg, sub_self, norm_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

end ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core
