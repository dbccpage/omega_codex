import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalSphericalIntegrals.IwasawaLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalIwasawaDecomposition
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup GeneralLinearForms.LocalSphericalIntegrals

theorem main : NumberFieldPlaces.St_q1 → TwistsAndConjugates.UniformiserAndDetCompatibility → SpinorGroup.AllLeviEmbeddingProperties → SpinorGroup.AllWeylElementProperties → SpinorGroup.St_nn → SpinorGroup.AllParabolicSubgroupProperties → SpinorGroup.St_cell → LocalHaarMeasureProperties → LocalSphericalDataStatement → IwasawaDecompositionLocal := by
  intro hq hpl hmt hwi hnn hpp hcell hmuv hkv k _ _ v n d θ g hg
  have hM := hmt (kv v) n
  have hW := hwi (kv v) n
  have hN := hnn (kv v) n d
  have hP := hpp (kv v) n d
  have hK := hkv k v n d θ
  have hq2 := (hq k).1 v
  have hQ : 0 < q v := by linarith
  obtain ⟨_, _, _, hc, _⟩ := hmuv k v
  obtain ⟨ϖ, hϖ⟩ := (hpl k n v).1
  have h1 : od ϖ.val = 1 := (hc ϖ).2.2.2.1 hϖ
  have hnt : ∀ m : ℤ, ‖((ϖ ^ m : (kv v)ˣ)).val‖ = q v ^ (-m) := by
    intro m
    rw [Units.val_zpow_eq_zpow_val, norm_zpow, (hc ϖ).2.1, h1, ← _root_.zpow_mul]
    congr 1
    ring
  have hod : od (ϖ ^ θ : (kv v)ˣ).val = θ := by
    have h2 := (hc (ϖ ^ θ)).2.1
    rw [hnt] at h2
    have h3 := zpow_right_injective₀ hQ (by linarith : q v ≠ 1) h2
    linarith
  obtain ⟨I, -, hI⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset (Fin n)))
    (fun J => ‖g.val (oo n) (ix n J)‖ ^ 2 * q v ^ (-θ * (J.card : ℤ))) ⟨∅, Finset.mem_univ _⟩
  have hne : g.val (oo n) (ix n I) ≠ 0 := by
    intro h0
    have hz : ∀ B, g.val (oo n) B = 0 := by
      intro B
      by_contra hB
      have h2 := hI ((ix n).symm B) (Finset.mem_univ _)
      simp only [Equiv.apply_symm_apply, h0, norm_zero] at h2
      have h3 : 0 < ‖g.val (oo n) B‖ ^ 2 * q v ^ (-θ * (((ix n).symm B).card : ℤ)) :=
        mul_pos (pow_pos (norm_pos_iff.2 hB) 2) (zpow_pos hQ _)
      have h4 : (0 : ℝ) ^ 2 * q v ^ (-θ * (I.card : ℤ)) = 0 := by simp
      linarith
    have h5 : (g.val * (g⁻¹).val) (oo n) (oo n) = 1 := by rw [Units.mul_inv]; simp
    rw [Matrix.mul_apply] at h5
    simp [hz] at h5
  obtain ⟨s, hs⟩ : ∃ s : Fin n → (kv v)ˣ, s = fun i => if i ∈ I then ϖ ^ θ else 1 := ⟨_, rfl⟩
  have hw' := hK.w (ϖ ^ θ) I hod
  rw [← hs] at hw'
  obtain ⟨w', hwd⟩ : ∃ w', w' = SpinorDefinitions.lv (dg s) * wI (kv v) I := ⟨_, rfl⟩
  rw [← hwd] at hw'
  have hw'G : w' ∈ SpinorNormaliser (kv v) n d := by rw [hwd]; exact mul_mem (hM.mem d _ 1).1 (hW.mem d I)
  have hg' : g * w'⁻¹ ∈ SpinorNormaliser (kv v) n d := mul_mem hg (inv_mem hw'G)
  have hval : (g * w'⁻¹).val = g.val * (((wI (kv v) I)⁻¹).val * (lv (dg fun i => (s i)⁻¹)).val) := by
    rw [hwd, _root_.mul_inv_rev, inv_levi_diagonal hM]
    rfl
  have hrow : ∀ J, ‖(g * w'⁻¹).val (oo n) (ix n J)‖ = ‖g.val (oo n) (ix n (J ∆ I))‖ * q v ^ (θ * ((J ∩ I).card : ℤ)) := by
    intro J
    obtain ⟨e, he, h⟩ := row_mul_weyl_inv_mul_levi_apply hM hW g.val I J (fun i => (s i)⁻¹)
    have he1 : ‖e‖ = 1 := by rcases he with rfl | rfl <;> simp
    rw [hval, h, norm_mul, norm_mul, norm_prod, he1, mul_one]
    congr 1
    have h2 : ∀ i, ‖((s i)⁻¹).val‖ = if i ∈ I then q v ^ θ else 1 := by
      intro i
      rw [hs]
      by_cases hi : i ∈ I
      · simp only [if_pos hi]
        rw [← _root_.zpow_neg, hnt, neg_neg]
      · simp [if_neg hi]
    simp only [h2]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter, _root_.zpow_mul,
      zpow_natCast]
  have hemp : (∅ : Finset (Fin n)) ∆ I = I := by ext; simp [Finset.mem_symmDiff]
  have h00 : ‖(g * w'⁻¹).val (oo n) (oo n)‖ = ‖g.val (oo n) (ix n I)‖ := by
    have h2 := hrow ∅
    rw [hemp] at h2
    simpa using h2
  obtain ⟨a, x, hax⟩ := hcell (kv v) n d _ hg' (norm_ne_zero_iff.1 (by rw [h00]; exact norm_ne_zero_iff.2 hne))
  have hr := hP.row a (nb x).val
  have hx : ∀ α : RadicalRoot d n, ‖x α‖ ^ 2 ≤ q v ^ (θ * (({α.1.1, α.1.2} : Finset (Fin n)).card : ℤ)) := by
    intro α
    have e1 : (g * w'⁻¹).val (oo n) (ix n {α.1.1, α.1.2}) = a.2.1.val * x α := by
      rw [hax, Units.val_mul, hr, Pi.smul_apply, (hN.nb x).2.2 α, smul_eq_mul]
    have e0 : (g * w'⁻¹).val (oo n) (oo n) = a.2.1.val := by
      rw [hax, Units.val_mul, hr, Pi.smul_apply, (hN.nb x).2.1, smul_eq_mul, mul_one]
    have hz : ‖a.2.1.val‖ = ‖g.val (oo n) (ix n I)‖ := by rw [← e0, h00]
    have h2 := hrow {α.1.1, α.1.2}
    rw [e1, norm_mul, hz] at h2
    have hpos : 0 < ‖g.val (oo n) (ix n I)‖ := norm_pos_iff.2 hne
    have h3 : ‖x α‖ ^ 2 = ‖g.val (oo n) (ix n (({α.1.1, α.1.2} : Finset (Fin n)) ∆ I))‖ ^ 2 *
        (q v ^ (θ * (((({α.1.1, α.1.2} : Finset (Fin n)) ∩ I).card : ℤ)))) ^ 2 / ‖g.val (oo n) (ix n I)‖ ^ 2 := by
      rw [eq_div_iff (by positivity), ← mul_pow, ← mul_pow, mul_comm, h2]
    rw [h3]
    exact ineq (q v) _ _ hQ (by positivity) θ _ _ _ _ (card_sd I _) (hI _ (Finset.mem_univ _))
  refine ⟨a, nb x * w', 0 + θ * I.card, mul_mem (hN.mem x).2 hw'G, (hK.mul _ _ _ _ ((hK.nn x).2 hx)).1 hw', ?_⟩
  rw [← mul_assoc, ← hax, inv_mul_cancel_right]

end GeneralLinearForms.Proofs₂.SphericalIwasawaDecomposition
