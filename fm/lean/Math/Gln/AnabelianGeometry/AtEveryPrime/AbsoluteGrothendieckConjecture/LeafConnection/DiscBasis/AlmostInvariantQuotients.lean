import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.DiscBasis.AlmostInvariantQuotients
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.LeafConnection.DirectImage.ClassSeparation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.LeafConnection.AlmostInvariantStatements

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.DiscBasis
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule AbsoluteGrothendieck.LeafAlmostInvariantDescent.M1

noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ} (Z : LeafData₂AtEveryPrime p m)

theorem lev_lin_atEveryPrime : Lin Z.G.io (lev Z.j Z.β) := by
  refine ⟨Z.tan.1, fun i => Fin.cases ⟨fun h0 => Z.r0_ne ?_, fun a => ?_⟩
    (fun i => ⟨(Z.tan.2.2 i.succ).1, (Z.tan.2.2 i.succ).2.1⟩) i⟩
  · have h1 : (p : Z.G.CC) ^ Z.j * Z.β 0 (Z.M.δ Z.r0) = 0 := congrFun h0 _
    exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
  · show (p : Z.G.CC) ^ Z.j * Z.β 0 a = ∑ l, _ * ((p : Z.G.CC) ^ Z.j * Z.β 0 (Pi.single l 1))
    rw [show Z.β 0 a = _ from (Z.tan.2.2 0).2.1 a, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring

theorem discBasis_B_lin_atEveryPrime (i : Fin (m + 1)) (x : Fin Z.B.h → ℤ_[p]) :
    Z.B.β i x = ∑ l, Z.G.io (GaussFieldAbelConverse.zc p (x l)) * Z.B.β i (Pi.single l 1) := by
  refine Fin.cases ?_ (fun i => ?_) i
  · show ∑ k, Z.G.θ k * Z.G.io (form (Z.B.c k) x) =
      ∑ l, _ * ∑ k, Z.G.θ k * Z.G.io (form (Z.B.c k) (Pi.single l 1))
    simp_rw [form_pi_single_one₂, form, map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
  · show Z.G.io (form (Z.B.b i) x) = ∑ l, _ * Z.G.io (form (Z.B.b i) (Pi.single l 1))
    simp_rw [form_pi_single_one₂, form, map_sum, map_mul]

theorem B_lev_atEveryPrime (i : Fin (m + 1)) (x : Fin Z.B.h → ℤ_[p]) : ∃ a, Z.B.β i x = lev Z.j Z.β i a := by
  obtain ⟨a, ⟨a', ha⟩, h⟩ := Z.to_A x
  exact Fin.cases ⟨a', (h 0).trans ha⟩ (fun i => ⟨a, h i.succ⟩) i

theorem mem_HD_univ_of_mem_HD_Aj_atEveryPrime {r : Fin (m + 1) → ℝ} (hr : ∀ i, 0 ≤ r i) {f : PS m Z.G.CC} (hf : f ∈ CharacterSumFunctions Z.β (PowerDivisibleExponents Z.j Z.β) r) :
    f ∈ CharacterSumFunctions Z.B.β Set.univ r := by
  obtain ⟨K, T, g, hT, rfl, hg⟩ := hf
  refine (characterSumSubring (β := Z.B.β) (A' := Set.univ) r hr (beta_add_of_lin _ (discBasis_B_lin_atEveryPrime Z)) trivial
    fun _ _ _ _ => trivial).sum_mem fun a ha => ?_
  obtain ⟨x, hx⟩ := Z.of_A a (hT a ha)
  rw [show br Z.β a = br Z.B.β x from congrArg ex (funext fun i => (hx i).symm)]
  exact character_mul_mem_characterSumFunctions (Set.mem_univ x) (hg a ha)

theorem mem_DD_of_mem_Gp_atEveryPrime {f : PS m Z.G.CC} (hf : f ∈ GroupRingImage₂ Z.B.β Set.univ Set.univ) : f ∈ DD Z.β (PowerDivisibleExponents Z.j Z.β) := by
  refine (Subring.closure_le (t := genericCharacterSumSubring Z.β (PowerDivisibleExponents Z.j Z.β) (m1_add_atEveryPrime Z) (zero_mem_powerDivisibleExponents (m1_add_atEveryPrime Z) _)
    (add_mem_powerDivisibleExponents (m1_add_atEveryPrime Z) _))).2 ?_ hf
  rintro _ (⟨c, -, rfl⟩ | ⟨x, -, rfl⟩)
  · exact C_mem_genericCharacterSums (m1_add_atEveryPrime Z) (zero_mem_powerDivisibleExponents (m1_add_atEveryPrime Z) _) c
  · obtain ⟨a, ha, h⟩ := Z.to_A x
    rw [show br Z.B.β x = br Z.β a from congrArg ex (funext h)]
    exact character_mem_genericCharacterSums ha

theorem leafAlmostInvariantFromLowLevel_holds_atEveryPrime (p : ℕ) [Fact p.Prime] (hI : AlmostInvariantFromLowLevelAtEveryPrime p) (hN : CoordinateNormProperties p) (_ : IsNormProperties p) (_ : IndependenceStatement p) :
    LeafAlmostInvariantFromLowLevelAtEveryPrime p := by
  intro m Z H hH ε h0 h1
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨e, he⟩ := hI Z.M.p3 Z.g m Z.G Z.B Z.Y H hH ε h0 h1
  refine ⟨e, fun a => ?_⟩
  set r : Fin (m + 1) → ℝ := Fin.cons Z.R fun i => Z.δ i * ((p : ℝ) ^ (-(a i : ℤ)) * Z.R) with hr
  have hG : GenericAtAllScales Z.B.β r := by
    intro t i
    have h2 : ∃ t' : ℤ, pr p t r i = pr p t' (rd p Z.R Z.δ 0 0) i := by
      refine Fin.cases ⟨t, ?_⟩ (fun i => ⟨t + -(a i : ℤ), ?_⟩) i
      · simp [rd, pr, hr]
      · simp only [rd, pr, hr, Fin.cons_succ, zpow_add₀ hp, Nat.zero_sub, pow_zero]
        ring
    obtain ⟨t', h2⟩ := h2
    rw [h2]
    refine ⟨(Z.gen t' i).1, (Z.gen t' i).2.1, fun x => ?_⟩
    obtain ⟨y, -, hy⟩ := Z.to_A x
    rw [hy]
    exact (Z.gen t' i).2.2 y
  obtain ⟨n1, hn⟩ := he r hG
  set N := Finset.univ.sup a with hN'
  have haN : ∀ i, a i ≤ N := fun i => Finset.le_sup (Finset.mem_univ i)
  refine ⟨n1 + N, fun i => (haN i).trans (Nat.le_add_left _ _), fun t κ x y ν hν hκ hx hy hy0 h2 h3 => ?_⟩
  have e1 : pr p (n1 + (N + t) : ℕ) r = rd p Z.R Z.δ (n1 + N + t) (fin a) := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [rd, pr, hr, Fin.cons_zero, zpow_natCast, add_assoc]
    · obtain ⟨k, hk⟩ : ∃ k, n1 + N + t = a i + k := Nat.exists_eq_add_of_le (by have := haN i; omega)
      simp only [rd, pr, hr, fin, Fin.cons_succ, ← add_assoc, hk, ENat.toNat_natCast, Nat.add_sub_cancel_left,
        zpow_natCast, zpow_neg, pow_add]
      field_simp
  have hg := m1_gen_atEveryPrime Z (n1 + N + t) (fin a)
  obtain ⟨x0, hx0, y0, hy0', h4, h5⟩ := hn t (N + t) ν κ (Nat.le_add_left _ _) (by
      rw [e1, hν]
      exact (hN Z.G.CC Z.G.io m Z.M.h _ Z.Q1 _ (lev_lin_atEveryPrime Z) (m1_gen_lev_atEveryPrime Z _ _)).2.2.2.2 _ Z.B.β
        (B_lev_atEveryPrime Z) (discBasis_B_lin_atEveryPrime Z)) hκ x (by rw [e1]; exact mem_HD_univ_of_mem_HD_Aj_atEveryPrime Z (m0_Gen_nn hg) (hx _ hg))
    y (by rw [e1]; exact mem_HD_univ_of_mem_HD_Aj_atEveryPrime Z (m0_Gen_nn hg) (hy _ hg)) hy0 h2 h3
  exact ⟨x0, mem_DD_of_mem_Gp_atEveryPrime Z hx0, y0, mem_DD_of_mem_Gp_atEveryPrime Z hy0', h4, h5⟩

end

end AbsoluteGrothendieck.LeafAlmostInvariantDescent.DiscBasis
