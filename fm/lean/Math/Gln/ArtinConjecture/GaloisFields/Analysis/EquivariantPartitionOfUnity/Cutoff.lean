import Gln.ArtinConjecture.GaloisFields.Analysis.EquivariantPartitionOfUnity.LocallyFiniteCover
set_option autoImplicit false
open NumberField Matrix Topology Metric Function
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.EquivariantPartitionOfUnity
open ArtinGalois.Z
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem contDiffOn_finsum_cone {ι : Type} (F : ι → X.H → ℝ) (hF : ∀ i, ContDiffOn ℝ ∞ (F i) X.cone)
    (hloc : ∀ y ∈ X.cone, ∃ W ∈ 𝓝 y, {i | ∃ z ∈ W, F i z ≠ 0}.Finite) :
    ContDiffOn ℝ ∞ (fun z => ∑ᶠ i, F i z) X.cone := by
  intro y hy
  obtain ⟨W, hW, hfin⟩ := hloc y hy
  have e : ∀ z ∈ W, ∑ᶠ i, F i z = ∑ i ∈ hfin.toFinset, F i z := fun z hz =>
    finsum_eq_sum_of_support_subset _ fun i hi => by simpa using ⟨z, hz, hi⟩
  refine ((ContDiffOn.sum fun i _ => hF i) y hy).congr_of_eventuallyEq ?_ (e y (mem_of_mem_nhds hW))
  exact Filter.mem_of_superset (mem_nhdsWithin_of_mem_nhds hW) fun z hz => e z hz

theorem finsum_fin {ι : Type} (F : ι → X.H → ℝ) {W : Set X.H} (hfin : {i | ∃ z ∈ W, F i z ≠ 0}.Finite) {z : X.H}
    (hz : z ∈ W) : (support fun i => F i z).Finite :=
  hfin.subset fun _ hi => ⟨z, hz, hi⟩

section cut
variable (a : FiniteAdelicGeneralLinear₂ K N)

theorem cutoff : ∃ P : X.H → ℝ, ContDiffOn ℝ ∞ P X.cone ∧
    (∀ z ∈ X.cone, ∃ W ∈ 𝓝 z, {g | g ∈ Gam X a ∧ ∃ y ∈ W, P (X.act g⁻¹ y) ≠ 0}.Finite) ∧
    (∀ z ∈ X.cone, ∑ᶠ g, (if g ∈ Gam X a then P (X.act g⁻¹ z) else 0) = 1) := by
  obtain ⟨c, r, hr, hcl, hcov⟩ := cover X
  have hf : ∀ k, ∃ f : X.H → ℝ, support f = O X a c r k ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧
      Set.range f ⊆ Set.Icc 0 1 := fun k => (O_open X a hr hcl k).exists_contDiff_support_eq
  choose f hfs hfd hfr using hf
  have hf0 : ∀ k y, 0 ≤ f k y := fun k y => (hfr k ⟨y, rfl⟩).1
  let tm : GL (Fin N) K × ℕ → X.H → ℝ := fun p z => if p.1 ∈ Gam X a then f p.2 (X.act p.1⁻¹ z) else 0
  let Fs : X.H → ℝ := fun z => ∑ᶠ p, tm p z
  let base : X.H → ℝ := fun z => ∑ᶠ k, f k z
  have htm0 : ∀ p z, 0 ≤ tm p z := fun p z => by
    simp only [tm]; split_ifs
    · exact hf0 _ _
    · exact le_rfl
  have htmO : ∀ p z, tm p z ≠ 0 → p.1 ∈ Gam X a ∧ X.act p.1⁻¹ z ∈ O X a c r p.2 := fun p z h => by
    simp only [tm] at h
    split_ifs at h with h1
    · exact ⟨h1, by rw [← hfs]; exact h⟩
    · exact absurd rfl h
  have hlocT : ∀ y ∈ X.cone, ∃ W ∈ 𝓝 y, {p | ∃ z ∈ W, tm p z ≠ 0}.Finite := fun y hy => by
    obtain ⟨W, hW, hfin⟩ := O_locfin X a hr hcl hcov hy
    exact ⟨W, hW, hfin.subset fun p ⟨z, hz, hp⟩ => ⟨(htmO p z hp).1, z, hz, (htmO p z hp).2⟩⟩
  have hlocB : ∀ y ∈ X.cone, ∃ W ∈ 𝓝 y, {k | ∃ z ∈ W, f k z ≠ 0}.Finite := fun y hy => by
    obtain ⟨W, hW, hfin⟩ := O_locfin X a hr hcl hcov hy
    refine ⟨W, hW, (hfin.preimage (f := fun k => ((1 : GL (Fin N) K), k)) (fun i _ j _ h => by simpa using h)).subset ?_⟩
    rintro k ⟨z, hz, hk⟩
    refine ⟨one_mem X a, z, hz, ?_⟩
    rw [inv_one, ArtinGaloisProofs.StabilizerFiniteness.act_one, ← hfs]; exact hk
  have hFs : ContDiffOn ℝ ∞ Fs X.cone := contDiffOn_finsum_cone X tm (fun p => by
    simp only [tm]; split_ifs
    · exact ((hfd p.2).comp (act_contDiff X p.1⁻¹)).contDiffOn
    · exact contDiffOn_const) hlocT
  have hbase : ContDiffOn ℝ ∞ base X.cone := contDiffOn_finsum_cone X f (fun k => (hfd k).contDiffOn) hlocB
  have hpos : ∀ y ∈ X.cone, 0 < Fs y := fun y hy => by
    obtain ⟨W, hW, hfin⟩ := hlocT y hy
    have hs := finsum_fin X tm hfin (mem_of_mem_nhds hW)
    obtain ⟨k, g, hg, hk⟩ := O_covers X a hr hcl hcov hy
    show 0 < ∑ᶠ p, tm p y
    rw [finsum_eq_sum_of_support_subset _ (hs.coe_toFinset.symm ▸ subset_rfl : support (fun p => tm p y) ⊆ hs.toFinset)]
    have hp : 0 < tm (g, k) y := by
      have h1 : f k (X.act g⁻¹ y) ≠ 0 := by rw [← mem_support, hfs]; exact hk
      simp only [tm, if_pos hg]
      exact lt_of_le_of_ne (hf0 _ _) (Ne.symm h1)
    exact Finset.sum_pos' (fun p _ => htm0 p y) ⟨(g, k), by simpa using hp.ne', hp⟩
  have hinv : ∀ h ∈ Gam X a, ∀ z, Fs (X.act h z) = Fs z := fun h hh z => by
    let e : GL (Fin N) K × ℕ ≃ GL (Fin N) K × ℕ := (Equiv.mulLeft h⁻¹).prodCongr (Equiv.refl ℕ)
    have ht : ∀ p, tm p (X.act h z) = tm (e p) z := fun p => by
      simp only [tm, e, Equiv.prodCongr_apply, Prod.map, Equiv.coe_mulLeft, Equiv.refl_apply]
      rw [mul_mem_iff X (inv_mem X hh), ← ArtinGaloisProofs.StabilizerFiniteness.act_mul, _root_.mul_inv_rev, inv_inv]
    show ∑ᶠ p, tm p (X.act h z) = ∑ᶠ p, tm p z
    simp only [ht]
    exact finsum_comp_equiv e (f := fun p => tm p z)
  refine ⟨fun z => base z / Fs z, hbase.div hFs fun y hy => (hpos y hy).ne', fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨W, hW, hfin⟩ := O_locfin X a hr hcl hcov hz
    refine ⟨W, hW, (hfin.image Prod.fst).subset ?_⟩
    rintro g ⟨hg, y, hy, hP⟩
    have hb : base (X.act g⁻¹ y) ≠ 0 := fun h => hP (by simp [h])
    obtain ⟨k, hk⟩ : ∃ k, f k (X.act g⁻¹ y) ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hb (finsum_eq_zero_of_forall_eq_zero hc)
    exact ⟨(g, k), ⟨hg, y, hy, by rw [← hfs]; exact hk⟩, rfl⟩
  · obtain ⟨W, hW, hfin⟩ := hlocT z hz
    have hs := finsum_fin X tm hfin (mem_of_mem_nhds hW)
    have e1 : ∀ g, (if g ∈ Gam X a then base (X.act g⁻¹ z) / Fs (X.act g⁻¹ z) else 0) =
        (∑ᶠ k, tm (g, k) z) * (Fs z)⁻¹ := fun g => by
      by_cases hg : g ∈ Gam X a
      · rw [if_pos hg, hinv g⁻¹ (inv_mem X hg), div_eq_mul_inv]
        simp only [base, tm, if_pos hg]
      · rw [if_neg hg]
        simp [tm, hg]
    simp only [e1]
    rw [← finsum_mul, ← finsum_curry _ hs, mul_inv_cancel₀ (hpos z hz).ne']

end cut
end ArtinGaloisProofs.EquivariantPartitionOfUnity
