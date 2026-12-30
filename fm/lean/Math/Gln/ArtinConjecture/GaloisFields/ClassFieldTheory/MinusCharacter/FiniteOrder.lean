import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.MinusCharacter.RealSubfield
set_option autoImplicit false
open scoped NumberField Pointwise
noncomputable section
namespace ArtinGaloisProofs.GlobalMinusCharacter
open CharactersWithLocalConditions AutomorphyLiftingStatement

theorem fin_order (p : ℕ) [Fact p.Prime] (K : Fld) [NumberField K] [NumberField.IsCMField K]
    (θ : Gal K →* (Ql p)ˣ) (hθ : Continuous θ) (e : ℕ) (e0 : 0 < e)
    (hI : ∀ Q : Ideal Zb, Q.IsMaximal → ∀ g : Gal K, (g : G) ∈ Ine Q → θ g ^ e = 1) :
    ∃ n, 0 < n ∧ ∀ g, θ g ^ n = 1 := by
  let θ' : Gal K →* (Ql p)ˣ := θ ^ e
  have hθ' : Continuous θ' := hθ.pow e
  obtain ⟨h, h0, hgen⟩ := WeilDeligneTheory.R.exists_gen (k := K)
  let μ := WeilDeligneTheory.hecke K θ'
  obtain ⟨μc, μp, μs, -⟩ := (WeilDeligneTheory.hecke' ClassFieldsTheory.classFieldTheory_of_reciprocity WeilDeligneTheory.weil).spec K (Ql p)ˣ θ' hθ'
  have μinf : ∀ x, μ (x, 1) = 1 := fun x => by
    rw [μs (x, 1) 1 (by rw [WeilDeligneTheory.A.phi_inf ClassFieldsTheory.classFieldTheory_of_reciprocity]; rfl), map_one, inv_one]
  have μu : ∀ v, ∀ b ∈ WeilDeligneTheory.F.CompletionUnits v, μ (WeilDeligneTheory.R.atF v b) = 1 := fun v b hb => by
    obtain ⟨P, hP, ho⟩ := WeilDeligneTheory.exists_over K v
    obtain ⟨w, rfl⟩ := WeilDeligneTheory.F.rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity ⟨K, inferInstance, v, P, hP, ho⟩ b
    have hw : (w : G) ∈ WeilDeligneTheory.LocalInertiaGroup K P := (WeilDeligneTheory.deg_eq_zero w.2).1 (neg_eq_zero.1
      ((WeilDeligneTheory.F.ord_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity ⟨K, inferInstance, v, P, hP, ho⟩ w).symm.trans (WeilDeligneTheory.F.mem_completionUnits_iff_ord.1 hb)))
    rw [WeilDeligneTheory.R.loc_rec ClassFieldsTheory.classFieldTheory_of_reciprocity hθ', WeilDeligneTheory.R.ext1_mem _ hw.2]
    exact hI P hP ⟨w, hw.2⟩ hw.1
  have μpi : ∀ v b, μ (WeilDeligneTheory.R.atF v b) ^ h = 1 := fun v b => by
    obtain ⟨π, hπ1, hπ2, -⟩ := hgen v
    let πv := WeilDeligneTheory.evI v (WeilDeligneTheory.principalIdele₄ K π)
    have e1 : μ (WeilDeligneTheory.principalIdele₄ K π) = μ (WeilDeligneTheory.R.atF v πv) := by
      rw [WeilDeligneTheory.R.prod_formula μc {v} (μinf _) fun w hw => μu w _ (WeilDeligneTheory.F.mem_completionUnits_iff_valued.2 (hπ2 w (by simpa using hw))),
        Finset.prod_singleton]
    rw [μp] at e1
    have odπ : WeilDeligneTheory.F.od πv = h := by
      have := WeilDeligneTheory.F.completion_valued_eq_exp_neg_ord₂ πv
      rw [hπ1] at this
      have := WithZero.exp_injective this
      omega
    let c := b ^ (h : ℤ) * πv ^ (-(WeilDeligneTheory.F.od b))
    have hc : c ∈ WeilDeligneTheory.F.CompletionUnits v := by
      rw [WeilDeligneTheory.F.mem_completionUnits_iff_ord]
      simp only [c, WeilDeligneTheory.F.completion_ord_mul, WeilDeligneTheory.F.completion_ord_zpow, odπ]
      ring
    have := μu v c hc
    simp only [c, map_mul, map_zpow, ← e1, one_zpow, mul_one] at this
    rwa [zpow_natCast] at this
  have μh : ∀ a, μ a ^ h = 1 := fun a => by
    obtain ⟨S, hS⟩ := WeilDeligneTheory.R.exists_finset_ideleComponent_mem_units₂ a
    rw [WeilDeligneTheory.R.prod_formula μc S (μinf _) fun v hv => μu v _ (hS v hv), ← Finset.prod_pow]
    exact Finset.prod_eq_one fun v _ => μpi v _
  refine ⟨e * h, Nat.mul_pos e0 h0, fun g => ?_⟩
  obtain ⟨a, ha⟩ := WeilDeligneTheory.A.phi_surj ClassFieldsTheory.classFieldTheory_of_reciprocity g
  have := μs a g ha
  rw [pow_mul]
  show (θ' g) ^ h = 1
  have e2 : θ' g = (μ a)⁻¹ := by rw [this, inv_inv]
  rw [e2, inv_pow, μh, inv_one]
end ArtinGaloisProofs.GlobalMinusCharacter
