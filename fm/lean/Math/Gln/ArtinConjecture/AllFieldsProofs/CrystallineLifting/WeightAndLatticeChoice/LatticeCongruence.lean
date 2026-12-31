import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.WeightAndLatticeChoice.FrobeniusRoots

noncomputable section
namespace ArtinAllFieldsProofs.WeightLatticeChoice
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFieldsProofs.CrystallinePath Filter Polynomial
open scoped Matrix
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

structure Good (h : Fin (n + 1) → ℤ) (χ : PadicHodge.Γ p → (PadicHodge.Qp p)ˣ) (u : Fin (n + 1) → PadicHodge.Γ p → (PadicHodge.Qp p)ˣ) (w : ℕ)
    (V : PadicHodge.LRep p (n + 1)) : Prop where
  crys : PadicHodge.Crys (H0 p) V
  ht : ∀ γ, PadicHodge.HasHT (H0 p) V γ (Finset.univ.val.map (htn h w γ))
  coef : ∀ g ∈ H0 p, ∀ i j, (V g).val i j ∈ K0 p
  roots : ∃ A, EichlerShimuraIwahori.HasFrobeniusMatrix (H0 p) V 2 A ∧ A.charpoly = ∏ j, (X - C (rt h w j))
  sum : ∀ g ∈ H0 p, ∀ i j : Fin (n + 1), ((0 < i.val ∧ i.val < n) ∨ (0 < j.val ∧ j.val < n)) →
    (V g).val i j = if i = j then (ps h χ u w i g : PadicHodge.Qp p) else 0
  pole : ∃ x : Fin (n + 1) → ArtinSoluble.P.BdRScalarExtension p, (∀ i, x i ∈ ArtinSoluble.P.DeRhamPeriods₂.ee p) ∧
    (∀ g ∈ H0 p, (((ps h χ u w (Fin.last n) g)⁻¹ : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p) •
      ((V g).val.map (algebraMap (PadicHodge.Qp p) (ArtinSoluble.P.BdRScalarExtension p)) *ᵥ fun i => ArtinSoluble.P.DeRhamPeriods₂.ga g (x i)) = x) ∧
    (∀ i, ArtinSoluble.P.DeRhamPeriods₂.cp 1 (x i) ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p (-(h 0 - h (Fin.last n)))) ∧
    ∃ i, ArtinSoluble.P.DeRhamPeriods₂.cp 1 (x i) ∉ ArtinSoluble.P.DeRhamPeriods₂.Fil p (-(h 0 - h (Fin.last n)) + 1)

theorem norm_eps (g : PadicHodge.Γ p) : ‖(PadicHodge.epsL g : PadicHodge.Qp p)‖ = 1 := by
  show ‖algebraMap ℚ_[p] (PadicAlgCl p) ((epsL g : ℤ_[p]) : ℚ_[p])‖ = 1
  rw [norm_algebraMap', PadicInt.padic_norm_e_of_padicInt]
  exact PadicInt.isUnit_iff.1 (Units.isUnit _)

theorem eps_small {g : PadicHodge.Γ p} (h : (p : ℤ_[p]) ∣ (epsL g : ℤ_[p]) - 1) (a : ℤ) :
    ‖((PadicHodge.epsL g ^ a : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p) - 1‖ ≤ ‖(p : PadicHodge.Qp p)‖ := by
  obtain ⟨c, hc⟩ := h
  have b : ‖(PadicHodge.epsL g : PadicHodge.Qp p) - 1‖ ≤ ‖(p : PadicHodge.Qp p)‖ := by
    show ‖algebraMap ℚ_[p] (PadicAlgCl p) ((epsL g : ℤ_[p]) : ℚ_[p]) - 1‖ ≤ _
    rw [← map_one (algebraMap ℚ_[p] (PadicAlgCl p)), ← map_sub, ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)),
      norm_algebraMap', norm_algebraMap', ← PadicInt.coe_one, ← PadicInt.coe_sub, hc, PadicInt.coe_mul, norm_mul,
      PadicInt.coe_natCast]
    exact mul_le_of_le_one_right (norm_nonneg _) c.2
  obtain ⟨k, rfl | rfl⟩ := a.eq_nat_or_neg
  · rw [zpow_natCast, Units.val_pow_eq_pow_val]; exact norm_pow_sub_one norm_p_lt.1 (norm_nonneg _) b k
  · rw [zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
    exact norm_inv_sub_one norm_p_lt.1 (norm_pow_sub_one norm_p_lt.1 (norm_nonneg _) b k)

theorem norm_le_one_of_small {a : PadicHodge.Qp p} (h : ‖a - 1‖ ≤ ‖(p : PadicHodge.Qp p)‖) : ‖a‖ ≤ 1 := by
  have := IsUltrametricDist.norm_add_le_max (a - 1) 1
  simp only [sub_add_cancel, norm_one] at this
  exact this.trans (max_le (h.trans norm_p_lt.1.le) le_rfl)

theorem bounded {V : PadicHodge.LRep p (n + 1)} (h : PadicHodge.IsRepL (H0 p) V) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ g ∈ H0 p, ∀ i j, ‖(V g).val i j‖ ≤ B := by
  have hc : IsCompact (H0 p : Set (PadicHodge.Γ p)) := ((H0 p).isClosed_of_isOpen isOpen_H0).isCompact
  have c : ∀ i j, ∃ B, ∀ g ∈ (H0 p : Set (PadicHodge.Γ p)), ‖(V g).val i j‖ ≤ B := fun i j =>
    hc.exists_bound_of_continuousOn ((continuous_apply_apply i j).comp_continuousOn h.2.2)
  choose B hB using c
  refine ⟨∑ i, ∑ j, max (B i j) 0, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => le_max_right _ _,
    fun g hg i j => ?_⟩
  refine (hB i j g hg).trans ((le_max_left _ 0).trans ?_)
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j, max (B i j) 0)
    (fun i _ => Finset.sum_nonneg fun j _ => le_max_right _ _) (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun j => max (B i j) 0) (fun j _ => le_max_right _ _) (Finset.mem_univ j)

theorem htRes {H H' : Subgroup (PadicHodge.Γ p)} (le : H' ≤ H) (hH' : IsOpen (H' : Set (PadicHodge.Γ p))) {m : ℕ}
    (β : GL (Fin m) (PadicHodge.Qp p)) {V V' : PadicHodge.LRep p m} (e : ∀ g ∈ H', V' g = β * V g * β⁻¹) (hV : PadicHodge.Crys H V)
    (M : PadicHodge.Γ p → Multiset ℤ) (hM : ∀ γ, PadicHodge.HasHT H V γ (M γ)) :
    PadicHodge.Crys H' V' ∧ ∀ γ, PadicHodge.HasHT H' V' γ (M γ) := by
  have r := (PadicHodge.local_admissibility_laws p).res m H H' V V' β 1 hH' (fun g hg => by simpa using le hg) (fun g hg => by simpa using e g hg)
  refine ⟨r.1 hV, fun γ => ?_⟩
  have := ((r.2.2.2.1 ((PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham _ _ _ ((PadicHodge.local_admissibility_laws p).cris_dR _ _ _ hV))).2 γ (M γ)).1 (by simpa using hM γ)
  exact this

section conj
variable (a : Fin (n + 1) → (PadicHodge.Qp p)ˣ)

def constantDiagonalElement : GL (Fin (n + 1)) (PadicHodge.Qp p) :=
  PadicHodge.dgL (fun l _ => a l) 1

theorem constantDiagonalElement_val : (constantDiagonalElement a).val = Matrix.diagonal fun l => (a l : PadicHodge.Qp p) := rfl
theorem constantDiagonalElement_inv_val : ((constantDiagonalElement a)⁻¹ : GL (Fin (n + 1)) (PadicHodge.Qp p)).val = Matrix.diagonal fun l => ((a l)⁻¹ : PadicHodge.Qp p) := by
  show Matrix.diagonal (fun l => (((a l)⁻¹ : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p)) = _
  simp

theorem constantDiagonalElement_conj_apply (x : GL (Fin (n + 1)) (PadicHodge.Qp p)) (i j : Fin (n + 1)) :
    (constantDiagonalElement a * x * (constantDiagonalElement a)⁻¹).val i j = (a i : PadicHodge.Qp p) * x.val i j * (a j : PadicHodge.Qp p)⁻¹ := by
  rw [Units.val_mul, Units.val_mul, constantDiagonalElement_val, constantDiagonalElement_inv_val, Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem Good.conj {h : Fin (n + 1) → ℤ} {χ : PadicHodge.Γ p → (PadicHodge.Qp p)ˣ} {u : Fin (n + 1) → PadicHodge.Γ p → (PadicHodge.Qp p)ˣ} {w : ℕ}
    {V : PadicHodge.LRep p (n + 1)} (G : Good h χ u w V) (ha : ∀ i, (a i : PadicHodge.Qp p) ∈ K0 p) :
    Good h χ u w fun g => constantDiagonalElement a * V g * (constantDiagonalElement a)⁻¹ := by
  obtain ⟨hcr, hht⟩ := htRes le_rfl isOpen_H0 (constantDiagonalElement a) (V := V) (V' := fun g => constantDiagonalElement a * V g * (constantDiagonalElement a)⁻¹)
    (fun g _ => rfl) G.crys _ G.ht
  refine ⟨hcr, hht, fun g hg i j => ?_, ?_, fun g hg i j hij => ?_, ?_⟩
  · rw [constantDiagonalElement_conj_apply]; exact mul_mem (mul_mem (ha i) (G.coef g hg i j)) (inv_mem (ha j))
  · obtain ⟨A, hA, hc⟩ := G.roots
    refine ⟨A, ?_, hc⟩
    exact PeriodModule.RefinedPointConjugation₂.frobeniusMatrix_of_conj (β := constantDiagonalElement a) (r := V) (fun g _ => by
      rw [← Units.val_mul, ← Units.val_mul, inv_mul_cancel_right]) 2 A hA
  · rw [constantDiagonalElement_conj_apply, G.sum g hg i j hij]
    by_cases e : i = j
    · subst e; rw [if_pos rfl, mul_comm (a i : PadicHodge.Qp p), mul_inv_cancel_right₀ (a i).ne_zero]
    · simp [e]
  · obtain ⟨x, hx, hf, hF, i₀, hi₀⟩ := G.pole
    refine ⟨fun i => (a i : PadicHodge.Qp p) • x i, fun i => Subalgebra.smul_mem _ (hx i) _, fun g hg => ?_, fun i => ?_,
      i₀, fun c => hi₀ ?_⟩
    · funext i
      have e := congrFun (hf g hg) i
      simp only [Pi.smul_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, constantDiagonalElement_conj_apply] at e ⊢
      conv_rhs => rw [← e, smul_comm, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul]
      simp only [← Algebra.smul_def, smul_smul]
      congr 1
      rw [mul_assoc, inv_mul_cancel₀ (a j).ne_zero, mul_one]
    · rw [ArtinSoluble.P.DeRhamPeriods₂.component_smul]; exact ArtinSoluble.P.DeRhamPeriods₂.fil_smul _ (hF i)
    · have := ArtinSoluble.P.DeRhamPeriods₂.fil_smul ((a i₀ : PadicHodge.Qp p)⁻¹) c
      rwa [ArtinSoluble.P.DeRhamPeriods₂.component_smul, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (a i₀).ne_zero, map_one, one_mul] at this

end conj

theorem family (hn : 1 ≤ n) (h : Fin (n + 1) → ℤ) (gap : ∀ i j : Fin (n + 1), i < j → h j + 2 ≤ h i) (odd : p ≠ 2)
    {χ : PadicHodge.Γ p → (PadicHodge.Qp p)ˣ} (hχ : IsChi χ) {u : Fin (n + 1) → PadicHodge.Γ p → (PadicHodge.Qp p)ˣ}
    (hu : ∀ j, IsUnr (u j) ((1 + (p : PadicHodge.Qp p)) ^ 2 ^ (j.val + 1))) (w : ℕ → ℕ) (int : ∀ k, (p ^ 2 - 1) ∣ w k)
    (big : ∀ k, 2 * (h 0 - h (Fin.last n)) < w k) (lim : ∀ m : ℕ, ∀ᶠ k in atTop, p ^ m ∣ w k) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Vs : ℕ → PadicHodge.LRep p (n + 1)) (Vinf : PadicHodge.LRep p (n + 1)),
      Good h χ u 0 Vinf ∧ (∀ k, Good h χ u (w (φ k)) (Vs k)) ∧
      (∀ g ∈ H0 p, ∀ i j : Fin (n + 1), (j < i → (Vinf g).val i j = 0) ∧
        (Vinf g).val i i = (ps h χ u 0 i g : PadicHodge.Qp p)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ g ∈ H0 p, ∀ i j, ‖(Vs k g).val i j - (Vinf g).val i j‖ < ε) ∧
      (∀ k, ∀ g ∈ H0 p, ∀ i j, ‖(Vs k g).val i j‖ ≤ 1 ∧ ‖(Vinf g).val i j‖ ≤ 1) ∧
      ∀ k, ∀ g ∈ H0 p, (p : ℤ_[p]) ∣ (epsL g : ℤ_[p]) - 1 → ∀ i j,
        ‖((Vs k g).val - 1) i j‖ ≤ ‖(p : PadicHodge.Qp p)‖ ∧ ‖((Vinf g).val - 1) i j‖ ≤ ‖(p : PadicHodge.Qp p)‖ := by
  obtain ⟨M, rfl⟩ : ∃ M, n = M + 1 := ⟨n - 1, by omega⟩
  obtain ⟨φ, hφ, V, hV⟩ := lemma2 (M := M) (h := h) (χ := χ) (u := u) (w := w)
    ⟨odd, gap, hχ, hu, int, fun k => big k, lim⟩
  have good : ∀ o, Good h χ u (wAt w φ o) (V o) := fun o =>
    ⟨hV.crys o, hV.ht o, hV.coef o, by
      obtain ⟨r, A, hr, hA, hc⟩ := hV.roots o
      exact ⟨A, hA, hc.trans (Finset.prod_congr rfl fun j _ => by rw [frobeniusRoot_unique h hχ j (hu j) (hr j)])⟩,
    hV.sum o, hV.pole o⟩
  obtain ⟨B, B0, hB⟩ := bounded (hV.crys none).1
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ‖(p : PadicHodge.Qp p)‖ ^ m * B ≤ ‖(p : PadicHodge.Qp p)‖ := by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (x := ‖(p : PadicHodge.Qp p)‖ / (B + 1))
      (div_pos (norm_p_lt (p := p)).2 (by linarith)) (norm_p_lt (p := p)).1
    refine ⟨m, ?_⟩
    have := (lt_div_iff₀ (by linarith : (0 : ℝ) < B + 1)).1 hm
    nlinarith [pow_nonneg (norm_nonneg (p : PadicHodge.Qp p)) m]
  have p0 : (p : PadicHodge.Qp p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  let c : ℝ := ‖(p : PadicHodge.Qp p)‖ ^ m
  have c0 : 0 < c := pow_pos norm_p_lt.2 m
  have c1 : c ≤ 1 := pow_le_one₀ norm_p_lt.2.le norm_p_lt.1.le
  let a : Fin (M + 1 + 1) → (PadicHodge.Qp p)ˣ := fun i => (Units.mk0 _ p0 ^ m) ^ (M + 1 - i.val)
  have ha : ∀ i, (a i : PadicHodge.Qp p) ∈ K0 p := fun i => by
    simp only [a, Units.val_pow_eq_pow_val, Units.val_mk0]
    exact pow_mem (pow_mem (natCast_mem (K0 p) p) _) _
  have na : ∀ i, ‖(a i : PadicHodge.Qp p)‖ = c ^ (M + 1 - i.val) := fun i => by simp [a, c, norm_pow]
  let U : Option ℕ → PadicHodge.LRep p (M + 1 + 1) := fun o g => constantDiagonalElement a * V o g * (constantDiagonalElement a)⁻¹
  have hU : ∀ o, Good h χ u (wAt w φ o) (U o) := fun o => (good o).conj a ha
  have tri : ∀ g ∈ H0 p, ∀ i j : Fin (M + 1 + 1), (j < i → (U none g).val i j = 0) ∧
      (U none g).val i i = (ps h χ u 0 i g : PadicHodge.Qp p) := fun g hg i j => by
    refine ⟨fun hji => by simp [U, constantDiagonalElement_conj_apply, (hV.tri g hg i j).1 hji], ?_⟩
    simp only [U, constantDiagonalElement_conj_apply]
    rw [(hV.tri g hg i i).2, mul_comm (a i : PadicHodge.Qp p), mul_inv_cancel_right₀ (a i).ne_zero]
    rfl
  have upper : ∀ g ∈ H0 p, ∀ i j, i ≠ j → ‖(U none g).val i j‖ ≤ ‖(p : PadicHodge.Qp p)‖ := fun g hg i j ne => by
    rcases lt_or_gt_of_ne ne with lt | gt
    · simp only [U, constantDiagonalElement_conj_apply, norm_mul, norm_inv, na]
      have : M + 1 - i.val = (M + 1 - j.val) + (j.val - i.val) := by omega
      rw [this, pow_add, mul_comm (c ^ _) (c ^ _), mul_right_comm, mul_inv_cancel_right₀ (pow_pos c0 _).ne']
      refine le_trans (mul_le_mul ?_ (hB g hg i j) (norm_nonneg _) c0.le) hm
      calc c ^ (j.val - i.val) ≤ c ^ 1 := pow_le_pow_of_le_one c0.le c1 (by omega)
        _ = c := pow_one c
    · rw [(tri g hg i j).1 gt, norm_zero]; exact norm_nonneg _
  have diag : ∀ g ∈ H0 p, ∀ i, ‖(U none g).val i i‖ = 1 ∧ ((p : ℤ_[p]) ∣ (epsL g : ℤ_[p]) - 1 →
      ‖(U none g).val i i - 1‖ ≤ ‖(p : PadicHodge.Qp p)‖) := fun g hg i => by
    have hz : ‖(1 + (p : PadicHodge.Qp p)) ^ 2 ^ (i.val + 1) - 1‖ ≤ ‖(p : PadicHodge.Qp p)‖ :=
      norm_pow_sub_one norm_p_lt.1 (norm_nonneg _) (by simp) _
    have hs := unr_small (hu i) hz hg
    have e : (U none g).val i i = ((PadicHodge.epsL g ^ h i : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p) * (u i g : PadicHodge.Qp p) := by
      rw [(tri g hg i i).2]; simp [ps]
    refine ⟨?_, fun he => e ▸ norm_mul_sub_one norm_p_lt.1 (eps_small he _) hs⟩
    rw [e, norm_mul, Units.val_zpow_eq_zpow_val, norm_zpow, norm_eps, one_zpow, one_mul]
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := (u i g : PadicHodge.Qp p) - 1) (y := 1)
      (by rw [norm_one]; exact (hs.trans_lt norm_p_lt.1).ne)
    rw [sub_add_cancel, norm_one] at this
    rw [this, max_eq_right (hs.trans norm_p_lt.1.le)]
  have limU : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ g ∈ H0 p, ∀ i j,
      ‖(U (some k) g).val i j - (U none g).val i j‖ < ε := fun ε hε => by
    refine (hV.lim (ε * c ^ (M + 1)) (mul_pos hε (pow_pos c0 _))).mono fun k hk g hg i j => ?_
    simp only [U, constantDiagonalElement_conj_apply]
    rw [← sub_mul, ← mul_sub, norm_mul, norm_mul, norm_inv, na, na, ← div_eq_mul_inv, div_lt_iff₀ (pow_pos c0 _)]
    calc c ^ (M + 1 - i.val) * ‖(V (some k) g).val i j - (V none g).val i j‖
        ≤ 1 * ‖(V (some k) g).val i j - (V none g).val i j‖ :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ c0.le c1) (norm_nonneg _)
      _ < ε * c ^ (M + 1) := by rw [one_mul]; exact hk g hg i j
      _ ≤ ε * c ^ (M + 1 - j.val) := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one c0.le c1 (by omega)) hε.le
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (limU _ (norm_p_lt (p := p)).2)
  have inf1 : ∀ g ∈ H0 p, ∀ i j, ‖(U none g).val i j‖ ≤ 1 := fun g hg i j => by
    by_cases e : i = j
    · subst e; exact (diag g hg i).1.le
    · exact (upper g hg i j e).trans norm_p_lt.1.le
  have infs : ∀ g ∈ H0 p, (p : ℤ_[p]) ∣ (epsL g : ℤ_[p]) - 1 → ∀ i j,
      ‖((U none g).val - 1) i j‖ ≤ ‖(p : PadicHodge.Qp p)‖ := fun g hg he i j => by
    by_cases e : i = j
    · subst e; simpa using (diag g hg i).2 he
    · simpa [e] using upper g hg i j e
  refine ⟨fun k => φ (k + N₁), hφ.comp (strictMono_id.add_const N₁), fun k => U (some (k + N₁)), U none, hU none,
    fun k => hU (some (k + N₁)), tri, fun ε hε => (tendsto_add_atTop_nat N₁).eventually (limU ε hε),
    fun k g hg i j => ⟨?_, inf1 g hg i j⟩, fun k g hg he i j => ⟨?_, infs g hg he i j⟩⟩
  · rw [← sub_add_cancel ((U (some (k + N₁)) g).val i j) ((U none g).val i j)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ((hN₁ _ (by omega) g hg i j).le.trans norm_p_lt.1.le) (inf1 g hg i j))
  · rw [← sub_add_sub_cancel (U (some (k + N₁)) g).val (U none g).val 1, Matrix.add_apply, Matrix.sub_apply]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hN₁ _ (by omega) g hg i j).le (infs g hg he i j))

end ArtinAllFieldsProofs.WeightLatticeChoice
