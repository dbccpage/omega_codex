import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.SimpleAffineRoots
import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.IwahoriFactorisation
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Elimination
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryCasselmanShalika₂
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.CasselmanShalikaSymplectic WhittakerFunctionals SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 LocalHarmonicAnalysis.GelfandKazhdan
variable {n : ℕ} {F : Type} [Field F] [NumberField F] {v : Pl F} [StarRing (Fv F v)] [NormedStarGroup (Fv F v)]
theorem position_lt_iff_indexEquiv_lt {i j : OddUnitaryIndex n} : pp i < pp j ↔ ixE n j < ixE n i := by
  rw [Pg.pp_eq_sub_ixE, Pg.pp_eq_sub_ixE, Fin.lt_def]; omega
theorem indexEquiv_swap (i : OddUnitaryIndex n) : ixE n (sw i) = (ixE n i).rev := by
  have a := pp_sw i; rw [Pg.pp_eq_sub_ixE, Pg.pp_eq_sub_ixE] at a
  have := (ixE n (sw i)).2; have := (ixE n i).2
  ext; rw [Fin.val_rev]; omega
theorem pp_ixE_symm (x : Fin (2 * n + 1)) : pp ((ixE n).symm x) = n - (x : ℕ) := by rw [Pg.pp_eq_sub_ixE]; simp
theorem mem_unitaryIwahori_iff_norm_entries {k : OddUnitaryAtPlace n v} : k ∈ UnitaryIwahori n v ↔ (∀ a b, ‖Wh.M k a b‖ ≤ 1) ∧ ∀ a b, b < a → ‖Wh.M k a b‖ ≤ (qv v)⁻¹ := by
  rw [mem_I]
  refine ⟨fun h => ⟨fun a b => ?_, fun a b l => ?_⟩, fun h => ⟨fun i j => ?_, fun i j l => ?_⟩⟩
  · obtain ⟨a, rfl⟩ := (ixE n).surjective a
    obtain ⟨b, rfl⟩ := (ixE n).surjective b
    rw [Wh.flagMatrix_apply_index]; exact h.1 _ _
  · obtain ⟨a, rfl⟩ := (ixE n).surjective a
    obtain ⟨b, rfl⟩ := (ixE n).surjective b
    rw [Wh.flagMatrix_apply_index]; exact h.2 _ _ (position_lt_iff_indexEquiv_lt.2 l)
  · rw [← Wh.flagMatrix_apply_index]; exact h.1 _ _
  · rw [← Wh.flagMatrix_apply_index]; exact h.2 _ _ (position_lt_iff_indexEquiv_lt.1 l)
theorem lt_q {x : Fv F v} (h : ‖x‖ < 1) : ‖x‖ ≤ (qv v)⁻¹ := by
  simpa using (norm_lt_zpow_iff x (-1)).1 (by simpa using h)
def gd (x : Wh.FlagIndex n → Fv F v) (b0 : Wh.FlagIndex n) : Prop := (∀ b, ‖x b‖ ≤ ‖x b0‖) ∧ ∀ b < b0, ‖x b‖ < ‖x b0‖
theorem cl_I (x : Wh.FlagIndex n → Fv F v) (b0) (a : Wh.Iso x) (b : b0 ≠ Wh.mid n) (c : x b0 ≠ 0) (d : gd x b0) :
    ∃ T ∈ UnitaryIwahori n v, Wh.Cl x b0 T := by
  obtain ⟨T, t⟩ := Wh.clear x a b0 b (x b0)⁻¹ (mul_inv_cancel₀ c)
  have p : 0 < ‖x b0‖ := norm_pos_iff.2 c
  have k : ∀ b, ‖(x b0)⁻¹ * x b‖ ≤ 1 := fun b => by
    rw [norm_mul, _root_.norm_inv, inv_mul_le_iff₀ p, mul_one]; exact d.1 b
  have k' : ∀ b < b0, ‖(x b0)⁻¹ * x b‖ ≤ (qv v)⁻¹ := fun b l => lt_q (by
    rw [norm_mul, _root_.norm_inv, inv_mul_lt_iff₀ p, mul_one]; exact d.2 b l)
  refine ⟨T, mem_unitaryIwahori_iff_norm_entries.2 ⟨fun i j => ?_, fun i j l => ?_⟩, Wh.cl_of t⟩
  · rcases t.2 i j with e | ⟨-, -, e | e⟩ | ⟨-, -, e⟩
    · rw [e, one_apply]; split_ifs <;> simp
    all_goals simp only [e, norm_neg, norm_star, k]
  · rcases t.2 i j with e | ⟨rfl, -, e | e⟩ | ⟨rfl, -, e⟩
    · rw [e, one_apply_ne l.ne', norm_zero]; exact (inv_pos.2 (residueCard_pos₃ v)).le
    · rw [e, norm_neg]; exact k' _ l
    · rw [e, norm_star]; exact k' _ l
    · rw [e, norm_star]; exact k' _ (Fin.rev_lt_iff.2 l)
theorem iso_sq {x : Wh.FlagIndex n → Fv F v} (hx : Wh.Iso x) : ‖x (Wh.mid n)‖ ^ 2 =
    ‖∑ b ∈ Finset.univ.erase (Wh.mid n), x b * star (x b.rev)‖ := by
  rw [Wh.Iso, ← Finset.add_sum_erase _ _ (Finset.mem_univ (Wh.mid n)), Wh.rev_mid, add_eq_zero_iff_eq_neg] at hx
  have := congrArg norm hx
  rwa [norm_neg, norm_mul, norm_star, ← sq] at this
theorem iso_le' {x : Wh.FlagIndex n → Fv F v} (hx : Wh.Iso x) {B : ℝ} (h0 : 0 ≤ B) (hB : ∀ b ≠ Wh.mid n, ‖x b‖ ≤ B) (b) :
    ‖x b‖ ≤ B := by
  by_cases e : b = Wh.mid n
  swap; exact hB b e
  refine e ▸ (abs_le_of_sq_le_sq' (a := ‖x (Wh.mid n)‖) ?_ h0).2
  rw [sq B, iso_sq hx]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun c hc => ?_
  have k := (Finset.mem_erase.1 hc).1
  rw [norm_mul, norm_star]
  exact mul_le_mul (hB c k) (hB _ fun z => k (by rw [← Wh.rev_mid, ← z, Fin.rev_rev])) (norm_nonneg _) h0
theorem iso_lt {x : Wh.FlagIndex n → Fv F v} (hx : Wh.Iso x) {B : ℝ} (h0 : 0 < B) (hB : ∀ b ≠ Wh.mid n, ‖x b‖ ≤ B)
    (hl : ∀ b ≠ Wh.mid n, ‖x b‖ < B ∨ ‖x b.rev‖ < B) : ‖x (Wh.mid n)‖ < B := by
  refine (abs_lt_of_sq_lt_sq' (a := ‖x (Wh.mid n)‖) ?_ h0.le).2
  rw [iso_sq hx]
  have nm : ∀ c ≠ Wh.mid n, c.rev ≠ Wh.mid n := fun c k z => k (by rw [← Wh.rev_mid, ← z, Fin.rev_rev])
  by_cases E : (Finset.univ.erase (Wh.mid n)).Nonempty
  · obtain ⟨c, hc, hm⟩ := (Finset.univ.erase (Wh.mid n)).exists_max_image (fun b => ‖x b * star (x b.rev)‖) E
    have k := (Finset.mem_erase.1 hc).1
    have e : ‖x c * star (x c.rev)‖ < B ^ 2 := by
      rw [norm_mul, norm_star, sq]
      rcases hl c k with l | l
      · exact (mul_le_mul_of_nonneg_left (hB _ (nm c k)) (norm_nonneg _)).trans_lt (mul_lt_mul_of_pos_right l h0)
      · exact (mul_le_mul_of_nonneg_right (hB c k) (norm_nonneg _)).trans_lt (mul_lt_mul_of_pos_left l h0)
    exact (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) hm).trans_lt e
  · rw [Finset.not_nonempty_iff_eq_empty.1 E]; simpa using pow_pos h0 2
theorem isPivot_of_norm_le {x : Wh.FlagIndex n → Fv F v} (hx : Wh.Iso x) {b0 : Wh.FlagIndex n} {B : ℝ} (h0 : 0 < B) (hb : ‖x b0‖ = B) (hm : b0 ≠ Wh.mid n)
    (h1 : ∀ b ≠ Wh.mid n, ‖x b‖ ≤ B) (h2 : ∀ b ≠ Wh.mid n, b < b0 → ‖x b‖ < B) : gd x b0 := by
  subst hb
  refine ⟨iso_le' hx h0.le h1, fun b l => ?_⟩
  by_cases e : b = Wh.mid n
  swap; exact h2 b e l
  subst e
  refine iso_lt hx h0 h1 fun c k => ?_
  have : c < Wh.mid n ∨ c.rev < Wh.mid n := by
    have := c.2; have : (c : ℕ) ≠ n := fun z => k (Fin.ext z)
    simp only [Fin.lt_def, Fin.val_rev, Wh.mid]; omega
  rcases this with y | y
  · exact .inl (h2 c k (y.trans l))
  · exact .inr (h2 _ (fun z => k (by rw [← Wh.rev_mid, ← z, Fin.rev_rev])) (y.trans l))
theorem exists_pivot_row_and_inverse_row (g : OddUnitaryAtPlace n v) (R : Finset (Wh.FlagIndex n)) (hs : ∀ a ∈ R, a.rev ∈ R) (ex : ∃ a ∉ R, a ≠ Wh.mid n)
    (H : ∀ a ∉ R, ∀ b, Wh.M g a b ≠ 0 → ∀ c ∈ R, Wh.M g c b = 0) :
    ∃ a0 ∉ R, a0 ≠ Wh.mid n ∧ ∃ b0 ≠ Wh.mid n, Wh.M g a0 b0 ≠ 0 ∧ gd (Wh.M g a0) b0 ∧ gd (Wh.M g⁻¹ b0.rev) a0.rev := by
  classical
  obtain ⟨a1, m1, n1⟩ := ex
  have nm : ∀ {a : Wh.FlagIndex n}, a ≠ Wh.mid n → a.rev ≠ Wh.mid n := fun h e => h (by rw [← Wh.rev_mid, ← e, Fin.rev_rev])
  let S := (Rᶜ.erase (Wh.mid n)) ×ˢ (Finset.univ.erase (Wh.mid n))
  obtain ⟨⟨a2, b2⟩, s2, mx⟩ := S.exists_max_image (fun p : Wh.FlagIndex n × Wh.FlagIndex n => ‖Wh.M g p.1 p.2‖) ⟨(a1, a1), by simp [S, m1, n1]⟩
  generalize hB : ‖Wh.M g a2 b2‖ = B at mx
  have mx' : ∀ a ∉ R, a ≠ Wh.mid n → ∀ b ≠ Wh.mid n, ‖Wh.M g a b‖ ≤ B := fun a x y b z =>
    mx (a, b) (by simp [S, x, y, z])
  obtain ⟨⟨a0, b3⟩, s0, ma⟩ := (S.filter fun p => ‖Wh.M g p.1 p.2‖ = B).exists_max_image Prod.fst ⟨(a2, b2), by simp [s2, hB]⟩
  simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_erase, Finset.mem_compl, Finset.mem_univ, and_true,
    Prod.forall] at s0 ma s2
  obtain ⟨⟨⟨n0, m0⟩, n3⟩, e3⟩ := s0
  obtain ⟨b0, s1, mb⟩ := ((Finset.univ.erase (Wh.mid n)).filter fun b => ‖Wh.M g a0 b‖ = B).exists_min_image id
    ⟨b3, by simp [n3, e3]⟩
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, id] at s1 mb
  obtain ⟨n2, e0⟩ := s1
  have B0 : 0 < B := by
    obtain ⟨b, k⟩ := Wh.row_ne g a0
    exact (norm_pos_iff.2 k).trans_le (iso_le' (Wh.row_iso g n0) (e3 ▸ norm_nonneg _) (fun b z => mx' a0 m0 n0 b z) b)
  have h0 : Wh.M g a0 b0 ≠ 0 := norm_pos_iff.1 (e0 ▸ B0)
  have r1 : ∀ b ≠ Wh.mid n, b < b0 → ‖Wh.M g a0 b‖ < B := fun b z l =>
    (mx' a0 m0 n0 b z).lt_of_ne fun e => l.not_ge (mb b ⟨z, e⟩)
  have c1 : ∀ c ≠ Wh.mid n, ‖Wh.M g⁻¹ b0.rev c‖ ≤ B := fun c z => by
    rw [Wh.M_inv_apply, Fin.rev_rev, norm_star]
    by_cases k : c.rev ∈ R
    · rw [H a0 m0 b0 h0 _ k, norm_zero]; exact B0.le
    · exact mx' _ k (nm z) _ n2
  have c2 : ∀ c ≠ Wh.mid n, c < a0.rev → ‖Wh.M g⁻¹ b0.rev c‖ < B := fun c z l => by
    rw [Wh.M_inv_apply, Fin.rev_rev, norm_star]
    by_cases k : c.rev ∈ R
    · rw [H a0 m0 b0 h0 _ k, norm_zero]; exact B0
    · refine (mx' _ k (nm z) _ n2).lt_of_ne fun e => ?_
      exact (Fin.lt_rev_iff.1 l).not_ge (ma c.rev b0 ⟨⟨⟨nm z, k⟩, n2⟩, e⟩)
  exact ⟨a0, m0, n0, b0, n2, h0, isPivot_of_norm_le (Wh.row_iso g n0) B0 e0 n2 (fun b z => mx' a0 m0 n0 b z) r1,
    isPivot_of_norm_le (Wh.row_iso _ (nm n2)) B0 (by rw [Wh.M_inv_apply, Fin.rev_rev, Fin.rev_rev, norm_star, e0]) (nm n0) c1 c2⟩
theorem iwahori_bruhat_decomposition₂ (g : OddUnitaryAtPlace n v) : ∃ p ∈ UnitaryIwahori n v, ∃ q ∈ UnitaryIwahori n v, ∃ π : Equiv.Perm (Wh.FlagIndex n),
    (∀ a, π a.rev = (π a).rev) ∧ ∀ a, Wh.Sg (p * g * q) a (π a) :=
  Wh.elim' (good := gd) cl_I (fun g R hs ex H => exists_pivot_row_and_inverse_row g R hs ex H) g
end UnitaryLift.UnitaryCasselmanShalika₂
