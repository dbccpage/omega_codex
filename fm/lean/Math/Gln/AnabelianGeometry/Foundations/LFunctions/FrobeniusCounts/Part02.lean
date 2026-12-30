import Gln.AnabelianGeometry.Foundations.LFunctions.FrobeniusCounts.FrobeniusClasses
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR CosetSums LocalFrobenius FrobeniusClasses₃
theorem frobeniusCount_two_of_fundamentalIdentity (h1 : E1) : C2 := by
  intro l p _ ka K _ _ _ hB H H' N y n hl h2 hn hy
  have ho : IsOpenGaloisSubgroup₂ N.toSubgroup := N.isOpen
  have hN : N.toSubgroup.Normal := inferInstance
  replace hy : ∀ g ∈ H', ∀ h ∈ H', y (h * g * h⁻¹) = y g ∧ (h ∈ N.toSubgroup → y (g * h) = y g) := hy
  generalize N.toSubgroup = N at *
  have := fi ho
  have := Subgroup.finiteIndex_of_le hl
  have y2 := fun g hg h hh => (hy g hg h hh).1
  have y1 : ∀ g, ∀ b ∈ N, zx H' y (g * b) = zx H' y g := fun g b hb => by
    by_cases hg : g ∈ H'
    · rw [zx_of_mem hg, zx_of_mem (H'.mul_mem hg (hl hb)), (hy g hg b (hl hb)).2 hb]
    · rw [zx_of_not_mem hg, zx_of_not_mem (mt (H'.mul_mem_cancel_right (hl hb)).1 hg)]
  have y3 : ∀ x g, ∀ b ∈ N, zx H' y (x⁻¹ * (g * b) * x) = zx H' y (x⁻¹ * g * x) := fun x g b hb => by
    rw [← y1 (x⁻¹ * g * x) _ (hN.conj_mem _ hb x⁻¹)]; congr 1; group
  have m1 := main h1 hB ho hl hn (fun g => zx_of_not_mem) y1 fun g a ha => zx_conj y2 g ha
  have m2 := main h1 hB ho (hl.trans h2) hn (z := iy H y H') (fun g => iy_eq_zero_of_not_mem h2) (fun g b hb => by simp only [iy_eq_cs_zx_conj, y3 _ _ _ hb]) fun g a ha => by
    rw [iy_eq_cs_zx_conj, iy_eq_cs_zx_conj, ← cs_sh (fun x _ b _ hb => zx_conj_mul_right y2 _ x hb) ha]
    exact cs_cg fun x _ => congrArg (zx H' y) (by group)
  have := Fintype.ofFinite (H ⧸ H'.subgroupOf H)
  have := Fintype.ofFinite (GK K ⧸ N)
  have e : ∀ s, wt p N n (iy H y H') s = ∑ c : H ⧸ H'.subgroupOf H, wt p N n (fun g => zx H' y (c.out.1⁻¹ * g * c.out.1)) s := fun s => by
    unfold wt; split_ifs
    · simp only [ss, iy_eq_cs_zx_conj, cs, finsum_eq_sum_of_fintype]
      rw [← Finset.mul_sum, Finset.sum_comm]
      exact congrArg _ (Finset.sum_congr rfl fun q _ => by split_ifs <;> simp)
    · simp
  have e2 : ∀ a : GK K, ∑ᶠ o : PlaceOrbitQuotient N, wt p N n (fun g => zx H' y (a⁻¹ * g * a)) o.out = ∑ᶠ o : PlaceOrbitQuotient N, wt p N n (zx H' y) o.out := fun a => by
    rw [← FrobeniusClasses₃.sh (wt p N n (zx H' y)) (fun g hg s => by simp only [wt_act y1, zx_conj y2 _ (hl hg)]) a⁻¹]
    simp only [wt_act y1, inv_inv]
  simp only [e] at m2
  rw [finsum_sum_comm _ _ fun c _ => (fn h1 hB ho (hl.trans h2) hn).subset (sup h1 hB ho (hl.trans h2) hn (fun g hg => zx_of_not_mem fun h =>
    hg ((conj_mem_iff_of_mem_subgroup (H.inv_mem c.out.2)).1 (by rw [inv_inv]; exact h2 h))) (y3 _))] at m2
  simp only [e2, m1, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul] at m2
  rw [sa_cg (fun s hs => ((h1 l p ka K hB H' (Subgroup.isOpen_mono hl ho)).2 s hs).1) fun x hx => zx_of_mem hx, ← mul_assoc, ← Nat.cast_mul, mul_comm _ (N.relIndex H'),
    show N.relIndex H' * Nat.card (H ⧸ H'.subgroupOf H) = _ from Subgroup.relIndex_mul_relIndex _ _ _ hl h2] at m2
  exact (mul_left_cancel₀ (Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero) m2).symm
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
