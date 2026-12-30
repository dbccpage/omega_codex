import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.TameRamificationKilling.Norm
noncomputable section
namespace ArtinAllFieldsProofs.TameRamificationKillingField
open Polynomial
open scoped IntermediateField

variable {p : ℕ} [hp : Fact p.Prime]


theorem zmod_root_pow {d M : ℕ} (hM : ∀ k, 1 ≤ k → k ≤ d → k ∣ M) (g : (ZMod p)[X]) (hg : g.Monic)
    (hd : g.natDegree ≤ d) (α : AlgebraicClosure (ZMod p)) (hα : aeval α g = 0) : α ^ p ^ M = α := by
  have hint : IsIntegral (ZMod p) α := ⟨g, hg, by rwa [← aeval_def]⟩
  have : FiniteDimensional (ZMod p) (ZMod p)⟮α⟯ := IntermediateField.adjoin.finiteDimensional hint
  have : Finite (ZMod p)⟮α⟯ := Module.finite_of_finite (ZMod p)
  let _ : Fintype (ZMod p)⟮α⟯ := Fintype.ofFinite _
  have hk : Module.finrank (ZMod p) (ZMod p)⟮α⟯ = (minpoly (ZMod p) α).natDegree :=
    IntermediateField.adjoin.finrank hint
  have hk1 : 1 ≤ (minpoly (ZMod p) α).natDegree := minpoly.natDegree_pos hint
  have hkd : (minpoly (ZMod p) α).natDegree ≤ d :=
    (natDegree_le_of_dvd (minpoly.dvd _ _ hα) hg.ne_zero).trans hd
  obtain ⟨j, hj⟩ := hM _ hk1 hkd
  have hc : Fintype.card (ZMod p)⟮α⟯ = p ^ (minpoly (ZMod p) α).natDegree := by
    rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card, hk]
  have h := FiniteField.pow_card_pow j (⟨α, IntermediateField.mem_adjoin_simple_self _ _⟩ : (ZMod p)⟮α⟯)
  rw [hc, ← pow_mul, ← hj] at h
  have h2 := congrArg Subtype.val h
  simpa using h2

theorem zmod_dvd {d M : ℕ} (hM : ∀ k, 1 ≤ k → k ≤ d → k ∣ M) (g : (ZMod p)[X]) (hg : g.Monic)
    (hd : g.natDegree = d) : g ∣ (X ^ p ^ M - X) ^ d := by
  set i := algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) with hi
  rw [← map_dvd_map i i.injective hg]
  set G := g.map i with hGdef
  have hGm : G.Monic := hg.map i
  have hs : G.Splits := IsAlgClosed.splits G
  have hG := Splits.eq_prod_roots_of_monic hs hGm
  have hcard : Multiset.card G.roots = d := by
    rw [← Splits.natDegree_eq_card_roots hs, hGdef, hg.natDegree_map, hd]
  have hmap : ((X ^ p ^ M - X) ^ d : (ZMod p)[X]).map i =
      (G.roots.map fun _ => (X ^ p ^ M - X : (AlgebraicClosure (ZMod p))[X])).prod := by
    rw [Multiset.map_const', Multiset.prod_replicate, hcard]
    simp
  rw [hmap]
  conv_lhs => rw [hG]
  apply Multiset.prod_dvd_prod_of_dvd
  intro a ha
  rw [dvd_iff_isRoot]
  have hα : aeval a g = 0 := by
    have := (mem_roots hGm.ne_zero).1 ha
    rwa [IsRoot, hGdef, eval_map_algebraMap] at this
  simp [IsRoot, zmod_root_pow hM g hg hd.le a hα]

theorem toZMod_surj : Function.Surjective (PadicInt.toZMod (p := p)) := fun a =>
  ⟨(a.val : ℤ_[p]), by simp⟩

theorem res_pow {u : (PadicAlgCl p)} (hu : ‖u‖ ≤ 1) {M : ℕ}
    (hM : ∀ k, 1 ≤ k → k ≤ (minpoly ℚ_[p] u).natDegree → k ∣ M) : ‖u ^ p ^ M - u‖ < 1 := by
  set g := minpoly ℚ_[p] u with hgdef
  set d := g.natDegree with hddef
  have hgm : g.Monic := minpoly.monic (isIntegral u)
  have hd : 0 < d := minpoly.natDegree_pos (isIntegral u)
  have hl : g ∈ lifts (PadicInt.Coe.ringHom (p := p)) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨g.coeff n, minpoly_coeff_norm_le_one hu n⟩, rfl⟩
  obtain ⟨G, hG, hGd, hGm⟩ := lifts_and_natDegree_eq_and_monic hl hgm
  set gb := G.map (PadicInt.toZMod (p := p)) with hgbdef
  have hgbm : gb.Monic := hGm.map _
  have hgbd : gb.natDegree = d := by rw [hgbdef, hGm.natDegree_map, hGd]
  obtain ⟨hb, hhb⟩ := zmod_dvd hM gb hgbm hgbd
  obtain ⟨H, hH⟩ := Polynomial.map_surjective _ toZMod_surj hb
  set R : ℤ_[p][X] := (X ^ p ^ M - X) ^ d - G * H with hRdef
  have hR : R.map (PadicInt.toZMod (p := p)) = 0 := by
    rw [hRdef, Polynomial.map_sub, Polynomial.map_mul, hH, ← hgbdef]
    simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X]
    rw [hhb, sub_self]
  have hRc : ∀ n, ‖R.coeff n‖ < 1 := fun n => by
    have h1 : PadicInt.toZMod (R.coeff n) = 0 := by rw [← coeff_map, hR, coeff_zero]
    have hm : R.coeff n ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      rw [← PadicInt.ker_toZMod]; exact h1
    exact PadicInt.mem_nonunits.1 hm
  set Rq := R.map (PadicInt.Coe.ringHom (p := p)) with hRq
  have hev : aeval u Rq = (u ^ p ^ M - u) ^ d := by
    rw [hRq, hRdef, Polynomial.map_sub, Polynomial.map_mul, hG]
    simp [hgdef, minpoly.aeval]
  have hsum : ‖aeval u Rq‖ < 1 := by
    rw [aeval_eq_sum_range]
    apply norm_sum_lt _ _ one_pos
    intro n _
    rw [norm_smul, norm_pow]
    have hc : ‖Rq.coeff n‖ < 1 := by
      rw [hRq, coeff_map]
      exact hRc n
    calc ‖Rq.coeff n‖ * ‖u‖ ^ n ≤ ‖Rq.coeff n‖ * 1 := by
          gcongr; exact pow_le_one₀ (norm_nonneg _) hu
      _ < 1 := by rw [mul_one]; exact hc
  rw [hev, norm_pow] at hsum
  exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) hd.ne').1 hsum

end ArtinAllFieldsProofs.TameRamificationKillingField
