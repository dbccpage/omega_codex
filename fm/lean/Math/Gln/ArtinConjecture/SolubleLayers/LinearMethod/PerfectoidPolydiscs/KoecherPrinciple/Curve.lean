import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.KoecherPrinciple.BerkovichSeminorm
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec
namespace KoecherPrinciple₂
open Loc
variable {p : ℕ} [hp : Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Model 𝔈 K} {Λ : Legs F}
  {J : Type} [Fintype J] {y : Pt p (Hol (LegDisc Λ J))}

def Sep (ε : ℝ) (s : (J → K) → ℝ) : Prop := ∀ i j, i ≠ j → ∀ u : K, ε * s (bs i) ≤ s (bs i - u • bs j)

theorem exp_sz {l} (h : y (xi Λ l) ≠ 0) : y (xi Λ l) = .exp (-(sz y l)⁻¹) := by rw [sz, sg, inv_inv, neg_neg, Real.exp_log ((y.nonneg _).lt_of_ne' h)]

theorem eqn_iff (h : y ∈ spec _) {ι : Type} (I : Finset ι) (g : ι → J → K) {l l' : J → K} (θ a w : ℝ) (ne : sz y l' ≠ 0) :
    (∏ i ∈ I, y (xi Λ (g i))) * y (xi Λ l) ^ θ = y (xi Λ l') ^ a * .exp w ↔
      ((∀ i ∈ I, sz y (g i) ≠ 0) ∧ (sz y l = 0 → θ = 0)) ∧ ∑ i ∈ I, (sz y (g i))⁻¹ + θ * (sz y l)⁻¹ = a * (sz y l')⁻¹ - w := by
  simp only [Ne, sz_eq_zero h] at ne ⊢
  rw [exp_sz ne, ← Real.exp_mul, ← Real.exp_add]
  refine (and_iff_right_of_imp fun e => ?_).symm.trans (and_congr_right fun n => ?_)
  · simpa [Finset.prod_eq_zero_iff, Real.rpow_eq_zero_iff_of_nonneg (y.nonneg _)] using e.trans_ne (Real.exp_ne_zero _)
  have : y (xi Λ l) ^ θ = .exp (-(sz y l)⁻¹ * θ) := by
    by_cases z : y (xi Λ l) = 0; exacts [by simp [n.2 z], by rw [exp_sz z, Real.exp_mul]]
  rw [this, Finset.prod_congr rfl fun i m => exp_sz (n.1 i m), ← Real.exp_sum, ← Real.exp_add, Real.exp_eq_exp, Finset.sum_neg_distrib]
  constructor <;> intro <;> linarith

variable [LinearOrder J] [OrderBot J] {T : Type} [Fintype T] (u : T → K) (σ : J → ℝ)

def idx (j : J) : Finset (J × T) := ({i | i < j ∧ σ i = σ j} : Finset J) ×ˢ .univ

theorem mem_idx {j} {i : J × T} : i ∈ idx σ j ↔ i.1 < j ∧ σ i.1 = σ j := by simp [idx]

def pot (s : (J → K) → ℝ) (m : ℝ) (j : J) : ℝ := ∑ i ∈ idx σ j, ((s (bs j - u i.2 • bs i.1))⁻¹ - (m * σ j)⁻¹)

structure IsOnKoecherCurve (w : J → ℝ) (x : Pt p (Hol (LegDisc Λ J))) (m : ℝ) : Prop where
  mem : x ∈ spec _
  size : ∀ j, sz x (bs j) = m * σ j
  ne : ∀ j, ∀ i ∈ idx σ j, sz x (bs j - u i.2 • bs i.1) ≠ 0
  eq : ∀ j, pot u σ (sz x) m j = w j * (2 / m - 1)

variable {u σ} {w : J → ℝ} (hu : ∀ t, ab p (u t) = 1)

include hu in
theorem IsOnKoecherCurve.nonneg {m} (h : IsOnKoecherCurve u σ w y m) (j) (i : J × T) (hi : i ∈ idx σ j) : 0 ≤ (sz y (bs j - u i.2 • bs i.1))⁻¹ - (m * σ j)⁻¹ :=
  have n := isN h.mem
  sub_nonneg.2 (inv_anti₀ ((n.nonneg _).lt_of_ne' (h.ne j i hi)) ((n.sub _ _).trans (by simp [n.smul, hu, h.size, ((mem_idx σ).1 hi).2])))

include hu in
theorem deep_curve (σ0 : ∀ j, 0 < σ j) (σ1 : ∀ j, σ j ≤ 1) (w0 : ∀ j, 0 ≤ w j) (wb : w ⊥ = 0) {a : ℝ} (a0 : 0 < a) :
    IsCompact {x | ∃ m ∈ Set.Icc a 2, IsOnKoecherCurve (Λ := Λ) u σ w x m} ∧ IsDeepSpace {x | ∃ m ∈ Set.Ioo a 2, IsOnKoecherCurve (Λ := Λ) u σ w x m} 1 ∧
      OpenIn {x | ∃ m ∈ Set.Ioo a 2, IsOnKoecherCurve (Λ := Λ) u σ w x m} {x | ∃ m ∈ Set.Icc a 2, IsOnKoecherCurve u σ w x m} := by
  let θ (j) : ℝ := if w j = 0 then 1 else 0
  have θ0 (j) : 0 ≤ θ j := by positivity
  let c (j) := (((idx (T := T) σ j).card + θ j) / σ j + 2 * w j) * σ ⊥
  have s0 := σ0 ⊥
  have c0 (j) : 0 ≤ c j := by have := σ0 j; have := w0 j; positivity
  let E (j) (x : Pt p (Hol (LegDisc Λ J))) := (∏ i ∈ idx σ j, x (xi Λ (bs j - u i.2 • bs i.1))) * x (xi Λ (bs j)) ^ θ j = x (xi Λ (bs ⊥)) ^ c j * .exp (w j)
  have hE {x m} (h : x ∈ spec _) (m0 : 0 < m) (e : sz x (bs ⊥) = m * σ ⊥) (j) : E j x ↔
      ((∀ i ∈ idx σ j, sz x (bs j - u i.2 • bs i.1) ≠ 0) ∧ (sz x (bs j) = 0 → θ j = 0)) ∧
        pot u σ (sz x) m j + θ j * ((sz x (bs j))⁻¹ - (m * σ j)⁻¹) = w j * (2 / m - 1) := by
    refine (eqn_iff h _ _ _ _ _ (by rw [e]; positivity)).trans (and_congr_right' (eq_iff_eq_of_sub_eq_sub ?_))
    rw [pot, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, e, ← div_eq_mul_inv (c j), mul_div_mul_right _ _ s0.ne']; ring
  have on {x m} (m0 : 0 < m) : IsOnKoecherCurve u σ w x m ↔ x ∈ spec _ ∧ (∀ j, sz x (bs j) = m * σ j) ∧ ∀ j ∈ Finset.univ.erase ⊥, E j x := by
    refine ⟨fun h => ⟨h.mem, h.size, fun j _ => (hE h.mem m0 (h.size _) j).2 ⟨⟨h.ne j, by simp [h.size, m0.ne', (σ0 j).ne']⟩, by simp [h.size, h.eq]⟩⟩,
      fun ⟨h, e, k⟩ => ?_⟩
    replace k (j) (ne : j ≠ ⊥) := (hE h m0 (e _) j).1 (k j (by simpa))
    refine ⟨h, e, fun j i m => (k j ((mem_idx σ).1 m).1.ne_bot).1.1 i m, fun j => ?_⟩
    obtain rfl | ne := eq_or_ne j ⊥; exacts [by simp [pot, idx, wb], by simpa [e] using (k j ne).2]
  have ex (I : Set ℝ) (x) : (∃ m ∈ I, IsOnKoecherCurve (Λ := Λ) u σ w x m) ↔ sz x (bs ⊥) / σ ⊥ ∈ I ∧ IsOnKoecherCurve u σ w x (sz x (bs ⊥) / σ ⊥) :=
    ⟨fun ⟨m, h⟩ => by rwa [h.2.size, mul_div_cancel_right₀ _ s0.ne'], fun h => ⟨_, h⟩⟩
  obtain ⟨r₁, h₁, e₁⟩ := exists_invValuation_eq (mul_pos a0 s0); obtain ⟨r₂, h₂, e₂⟩ := exists_invValuation_eq (mul_pos two_pos s0); obtain ⟨ρ, hρ, e₃⟩ := exists_invValuation_eq three_pos
  have io {x} (h : x ∈ spec (LegDisc Λ J)) : sz x (bs ⊥) / σ ⊥ ∈ Set.Ioo a 2 ↔ r₁ < x (xi Λ (bs ⊥)) ∧ x (xi Λ (bs ⊥)) < r₂ := by
    rw [Set.mem_Ioo, lt_div_iff₀ s0, div_lt_iff₀ s0, ← e₁, ← e₂, lt_sz h h₁, sz_lt h h₂]
  simp only [ex]
  have cv (l : J → K) := Pt.continuous_val (p := p) (xi Λ l)
  refine ⟨?_, ?_, _, (isOpen_Ioo (a := r₁) (b := r₂)).preimage (cv (bs ⊥)), Set.ext fun x =>
    ⟨fun h => ⟨⟨Set.mem_Icc_of_Ioo h.1, h.2⟩, (io h.2.mem).1 h.1⟩, fun h => ⟨(io h.1.2.mem).2 h.2, h.1.2⟩⟩⟩
  · have k1 := isCompact_sz (Λ := Λ) 2 (A := {s | s (bs ⊥) / σ ⊥ ∈ Set.Icc a 2 ∧ ∀ j, s (bs j) = s (bs ⊥) / σ ⊥ * σ j})
      (.and (isClosed_Icc.preimage ((continuous_apply _).div_const _)) (by
        rw [Set.setOf_forall]; exact isClosed_iInter fun j => isClosed_eq (by fun_prop) (by fun_prop)))
      fun s h j => (h.2 j).trans_le ((mul_le_of_le_one_right (a0.le.trans h.1.1) (σ1 j)).trans h.1.2)
    have k2 : IsClosed {x | ∀ j ∈ Finset.univ.erase ⊥, E j x} := by
      simp only [Set.setOf_forall]
      exact isClosed_biInter fun j _ => isClosed_eq ((continuous_finset_prod _ fun _ _ => cv _).mul ((cv _).rpow_const fun _ => .inr (θ0 j)))
        (((cv _).rpow_const fun _ => .inr (c0 j)).mul_const _)
    convert k1.inter_right k2 using 1
    exact Set.ext fun x => ⟨fun h => have k := (on (a0.trans_le h.1.1)).1 h.2; ⟨⟨k.1, h.1, k.2.1⟩, k.2.2⟩,
      fun ⟨⟨h, m, e⟩, k⟩ => ⟨m, (on (a0.trans_le m.1)).2 ⟨h, e, k⟩⟩⟩
  have hC := isCompact_ball (LegDisc Λ J) hρ.2; have sub := DepthOfSections.box_subset (D := LegDisc Λ J) subset_rfl hρ
  have := (((DepthOfSections.depth_box (DepthOfSections.depth_spec₂ _) subset_rfl hρ).lt hC sub (.const hC h₁.1.le) (root_xi hC (bs ⊥))).lt hC (fun _ m => sub m.1)
    (root_xi hC (bs ⊥)) (.const hC h₂.1.le)).eqs hC (fun _ m => sub m.1.1) (Finset.univ.erase ⊥)
    (fun j => (Root.prod hC (idx σ j) fun i => root_xi hC (bs j - u i.2 • bs i.1)).mul hC ((root_xi hC (bs j)).rpow (θ0 j)))
    fun j => ((root_xi hC (bs ⊥)).rpow (c0 j)).mul hC (.const hC (Real.exp_nonneg (w j)))
  rw [Finset.cast_card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, sub_sub_cancel] at this
  refine this.congr fun x => ⟨fun ⟨⟨⟨⟨h, _⟩, l₁⟩, l₂⟩, k⟩ => ?_, fun ⟨m, h⟩ => ?_⟩
  · have m := (io h).2 ⟨l₁, l₂⟩; have m0 := a0.trans m.1
    have e := (div_mul_cancel₀ (sz x (bs ⊥)) s0.ne').symm
    refine ⟨m, (on m0).2 ⟨h, fun j => ?_, k⟩⟩
    induction j using WellFoundedLT.induction with | _ j ih
    obtain rfl | ne := eq_or_ne j ⊥; · exact e
    exact (isN h).size_eq (I := idx σ j) (y := fun i => u i.2 • bs i.1) (fun i m => by rw [mem_idx] at m; rw [(isN h).smul, hu, one_mul, ih _ m.1, m.2])
      (mul_pos m0 (σ0 j)) (w0 j) (sub_pos.2 ((one_lt_div m0).2 m.2)) ((hE h m0 e j).1 (k j (by simpa))).2
  · have l := (io h.mem).1 m
    refine ⟨⟨⟨⟨h.mem, fun j => ?_⟩, l.1⟩, l.2⟩, ((on (a0.trans m.1)).1 h).2.2⟩
    rw [← xi_basisVector, ← sz_lt h.mem hρ, e₃, h.size j]
    exact (mul_le_of_le_one_right (a0.trans m.1).le (σ1 j)).trans_lt (m.2.trans (by norm_num))

include hu in
theorem IsOnKoecherCurve.sum_inv_max_sub_card_le {m ε : ℝ} (h : IsOnKoecherCurve u σ w y m) (m0 : 0 < m) {i j} (s0 : 0 < σ j) (l : i < j) (e : σ i = σ j) {v : K} (le : sz y (bs j - v • bs i) ≤ ε * sz y (bs i)) :
    ∑ t, (max ε (ab p (v - u t)))⁻¹ - Fintype.card T ≤ w j * (2 - m) * σ j := by
  have mem (t : T) : (i, t) ∈ idx σ j := (mem_idx σ).2 ⟨l, e⟩
  have a := (Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.univ.map (.sectR i T)) (fun _ => by simp; rintro t rfl; exact mem t)
    fun i m _ => h.nonneg hu j i m).trans_eq (h.eq j)
  have b := Finset.univ.sum_le_sum fun t _ => (isN h.mem).potential (u := u) (x := bs j) (y := bs i) (fun t => h.ne j (i, t) (mem t)) le t
  rw [← Finset.sum_mul, h.size, e] at b
  rw [Finset.sum_map, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at a
  have c := (sub_le_sub_right b _).trans a
  rw [← sub_mul, mul_inv_le_iff₀ (by positivity)] at c
  exact c.trans_eq (by field_simp)

theorem exists_curve (hy : y ∈ Apart Λ J) (hσ : ∀ j, sz y (bs j) ∈ Set.Ioc (ab p Λ.U.π) 1) : ∃ ε > 0, ∀ a ∈ Set.Ioc (0 : ℝ) 1,
    ∃ V C, (IsCompact C ∧ IsDeepSpace V 1 ∧ OpenIn V C) ∧ y ∈ C ∧ ∀ x ∈ C, x ∈ spec _ ∧ Sep ε (sz x) ∧ ∃ m > 0,
      (∀ j, sz x (bs j) = m * sz y (bs j)) ∧ (x ∉ V → m = a ∨ m = 2 ∧ Sep 2⁻¹ (sz x)) := by
  obtain ⟨h, σ0, pos⟩ := mem_apart.1 hy
  obtain ⟨δ, δ0, gap⟩ := exists_gap isCompact_singleton (Set.singleton_subset_iff.2 hy)
  obtain ⟨B, hB⟩ := exists_nat_gt (Fintype.card J * δ⁻¹ * 2 + 1)
  obtain ⟨T, _, _, u, ε, ε0, ε1, hu, big⟩ := exists_potential Λ.U B
  have T0 : (0 : ℝ) < Fintype.card T := by positivity
  let σ (j) := sz y (bs j); let w := pot u σ (sz y) 1
  have on : IsOnKoecherCurve u σ w y 1 := ⟨h, fun _ => (one_mul _).symm, fun j i m => (pos _ _ ((mem_idx σ).1 m).1.ne' _).ne', fun j => by norm_num [w]⟩
  have w0 (j) : 0 ≤ w j := Finset.sum_nonneg (on.nonneg hu j)
  have w1 (j) : w j ≤ Fintype.card J * Fintype.card T * δ⁻¹ := by
    refine (Finset.sum_le_card_nsmul _ _ δ⁻¹ fun i m => ?_).trans ?_
    · exact (sub_le_self _ (by have := σ0 j; positivity)).trans (inv_anti₀ δ0 (gap y rfl _ _ ((mem_idx σ).1 m).1.ne' _ (ab_eq_one.1 (hu _)).le).le)
    · grw [nsmul_eq_mul, Finset.card_le_univ]; simp
  refine ⟨ε, ε0, fun a ha => ⟨_, _, deep_curve hu σ0 (fun j => (hσ j).2) w0 (by simp [w, pot, idx]) ha.1, ⟨1, ⟨ha.2, one_le_two⟩, on⟩, ?_⟩⟩
  rintro x ⟨m, hm, o⟩
  have m0 := ha.1.trans_le hm.1
  refine ⟨o.mem, fun _ _ => (isN o.mem).sep Λ.U m0 hσ ε1 o.size fun j i l e v hv => le_of_not_ge fun le => ?_, m, m0, o.size, fun n => ?_⟩
  · have a := o.sum_inv_max_sub_card_le hu m0 (σ0 j) l e le
    have b : w j * (2 - m) * sz y (bs j) ≤ w j * 2 * 1 := by have := w0 j; have := σ0 j; gcongr; exacts [by linarith, (hσ j).2]
    linarith [big v hv, w1 j, mul_lt_mul_of_pos_right hB T0]
  refine hm.1.eq_or_lt'.imp_right fun l => ?_
  obtain rfl := hm.2.eq_of_not_lt fun k => n ⟨m, ⟨l, k⟩, o⟩
  refine ⟨rfl, fun _ _ => (isN o.mem).sep Λ.U m0 hσ (by norm_num) o.size fun j i l e v hv => le_of_not_ge fun le => (o.sum_inv_max_sub_card_le hu m0 (σ0 j) l e le).not_gt ?_⟩
  have b := (lt_mul_of_one_lt_left T0 ((le_add_of_nonneg_left (by positivity)).trans_lt hB)).trans_le (big v hv)
  rw [sub_self, mul_zero, zero_mul, sub_pos]
  rw [show (Fintype.card T : ℝ) = ∑ _ : T, 1 by simp] at b ⊢
  exact Finset.sum_lt_sum (fun t _ => (one_le_inv₀ (by positivity)).2 (max_le (by norm_num) (ab_sub (ab_eq_one.1 hv).le (ab_eq_one.1 (hu t)).le)))
    ((Finset.exists_lt_of_sum_lt b).imp fun t => .imp_right fun h => (one_lt_inv₀ (by positivity)).2 (max_lt (by norm_num) (max_lt_iff.1 (one_lt_inv_iff₀.1 h).2).2))

end KoecherPrinciple₂
end ArtinSoluble.L.BerkovichSpaces
