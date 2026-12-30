import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.WhittakerSums.MirabolicTerm

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MirabolicCongruenceInvariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation

open GeneralLinearForms.Proofs₂.MirabolicTowerConvergence

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem term (hb : St_base) {T : Finset (Pl k)} {c : k} {a : G k m → ℂ} (ha : IsWhittakerTypeWeight T c a) {Ma M : (Ad k)ˣ} {C : Set (G k m)} {Bd : ℝ}
    (hMa : Lev (↑T) Ma a) (hC : ∀ g, a g ≠ 0 → ∃ y, ∃ x ∈ C, Uni y ∧ ∀ v ∈ T, gv v g = gv v (y * x)) (hBd0 : 0 < Bd)
    (hBd : ∀ x ∈ C, ∀ v ∈ T, ∀ i, ‖pv v (algebraMap k (Ad k) c)‖ * ‖lastRow₄ (gv v x) i‖ ≤ Bd)
    (hM1 : ∀ v ∈ T, ‖pv v M.val‖ ≤ ‖pv v Ma.val‖) (hM2 : ∀ v ∈ T, ‖pv v M.val‖ ≤ Bd⁻¹)
    {W : G k (m + 1) → ℂ} (hW : Fam T c W) (p : GL (Fin (m + 1)) k) (h0 : GL (Fin m) k) (x : Fin m → k)
    (hp : p = col m x * up m.le_succ h0)
    (e1 : ∀ i j : Fin m, h0.val i j = p.val i.castSucc j.castSucc) (e2 : ∀ i j : Fin m, h0.inv i j = p.inv i.castSucc j.castSucc)
    (e3 : ∀ i : Fin m, x i = p.val i.castSucc (Fin.last m)) (hc : Cong T M (rat p)) (γ : GL (Fin m) k) :
    W (up m.le_succ (rat γ) * rat p) * a (rat γ) = W (up m.le_succ (rat (γ * h0))) * a (rat (γ * h0)) := by
  rw [apart (hb.cmp k m) (hb.cmp k (m + 1)) ha hMa hM1 p h0 e1 e2 hc γ]
  by_cases h : a (rat γ) = 0
  · rw [h, mul_zero, mul_zero]
  congr 1
  have hA := hb.mat (Ad k) (m + 1)
  have hAm := hb.mat (Ad k) m
  have B := hb.bas k
  obtain ⟨y, x0, hx0, hy, hyx⟩ := hC _ h
  set X : Fin m → Ad k := (rat γ).val *ᵥ ra x with hX
  have hl : lastEntry X = algebraMap k (Ad k) (lastRow₄ γ ⬝ᵥ x) := by
    rw [hX, (hA.cj m m.le_succ (rat γ) (ra x)).2, lastRow_rational_eq (hb.mat k m), rational_dotProduct_eq_algebraMap]
  choose Z hZ1 hZ2 using fun i => exists_adele_truncation B T (X i)
  have hpz : ∀ v, pv v (lastEntry Z) = if v ∈ T then pv v (lastEntry X) else 0 := by
    intro v
    have q1 : pv v (lastEntry Z) = lastEntry ((pv v) ∘ Z) := map_lastEntry (pv v).toAddMonoidHom Z
    have q2 : pv v (lastEntry X) = lastEntry ((pv v) ∘ X) := map_lastEntry (pv v).toAddMonoidHom X
    rw [q1, q2]
    by_cases hv : v ∈ T
    · rw [if_pos hv]; congr 1; funext i; simp [hZ2, hv]
    · rw [if_neg hv]
      have : (pv v) ∘ Z = fun _ => 0 := by funext i; simp [hZ2, hv]
      rw [this]; simp [lastEntry]
  have hpi : pinf (lastEntry Z) = 0 := by
    have q1 : pinf (lastEntry Z) = lastEntry (pinf ∘ Z) := map_lastEntry (pinf (k := k)).toAddMonoidHom Z
    have : pinf ∘ Z = fun _ => (0 : EE k) := by funext i; simp [hZ1]
    rw [q1, this]; simp [lastEntry]
  have hI : IsIntegralAdele₂ (algebraMap k (Ad k) c * lastEntry Z) := by
    intro v
    rw [map_mul, hpz]
    by_cases hv : v ∈ T
    · rw [if_pos hv, hX, (hA.cj m m.le_succ (rat γ) (ra x)).2, dotProduct, map_sum, Finset.mul_sum]
      refine GeneralLinearForms.Proofs₂.NeighbourhoodVolumeLowerBound.sum_le B v _ _ zero_le_one fun i _ => ?_
      have l1 : pv v (lastRow₄ (rat γ) i) = lastRow₄ (gv v x0) i := by
        have := ((hAm.map _ (pv v)).2.2.2 (rat γ)).1
        have t : lastRow₄ (gv v (rat γ)) = lastRow₄ (gv v x0) := by
          rw [hyx v hv, map_mul, lastRow_unipotent_mul₇ (hb.mat _ m) _ _ (unipotent_localComponent₂ v y hy)]
        rw [← t]; exact (congrFun this i).symm
      have l2 : ‖pv v (ra x i)‖ ≤ Bd⁻¹ := by
        refine le_trans ?_ (hM2 v hv)
        have := (hc v hv).2 i.castSucc (Fin.last m)
        rw [Matrix.sub_apply, localComponent_rat_val, ← e3, one_apply_ne (ne_of_lt (Fin.castSucc_lt_last i)), sub_zero] at this
        exact this
      rw [map_mul, l1, ← mul_assoc, norm_mul, norm_mul]
      calc _ ≤ Bd * Bd⁻¹ := mul_le_mul (hBd x0 hx0 v hv i) l2 (norm_nonneg _) hBd0.le
        _ = 1 := mul_inv_cancel₀ hBd0.ne'
    · rw [if_neg hv, mul_zero, norm_zero]; exact zero_le_one
  rw [hp, map_mul, rat_col (hb.mat k (m + 1)), rat_up (hb.mat k (m + 1)), ← mul_assoc, (hA.cj m m.le_succ (rat γ) (ra x)).1,
    mul_assoc, ← map_mul, ← map_mul, W_col hA hW X Z hZ1 hZ2, lst_map_sub, mul_sub, hl, ← map_mul,
    psi_one hb.psi _ _ hI (by rw [map_mul, hpi, mul_zero]), one_mul]

theorem shift {H : Type} [Group H] (N : Subgroup H) (F : H → ℂ) (hF : ∀ y ∈ N, ∀ g, F (y * g) = F g) (h0 : H) :
    ∑' γ : Quotient (QuotientGroup.rightRel N), F (γ.out * h0) = ∑' γ : Quotient (QuotientGroup.rightRel N), F γ.out := by
  have hr : ∀ a b : H, (QuotientGroup.rightRel N) a b → F a = F b := by
    intro a b hab
    rw [QuotientGroup.rightRel_apply] at hab
    have := hF _ hab a
    rw [inv_mul_cancel_right] at this
    exact this.symm
  have hs : ∀ h : H, ∀ a b : H, (QuotientGroup.rightRel N) a b → (QuotientGroup.rightRel N) (a * h) (b * h) := by
    intro h a b hab
    rw [QuotientGroup.rightRel_apply] at hab ⊢
    simpa [_root_.mul_inv_rev, mul_assoc] using hab
  let F' : Quotient (QuotientGroup.rightRel N) → ℂ := Quotient.lift F hr
  let e : Quotient (QuotientGroup.rightRel N) ≃ Quotient (QuotientGroup.rightRel N) :=
    { toFun := Quotient.map (· * h0) (hs h0)
      invFun := Quotient.map (· * h0⁻¹) (hs h0⁻¹)
      left_inv := fun γ => by induction γ using Quotient.inductionOn with | _ g => simp [Quotient.map_mk]
      right_inv := fun γ => by induction γ using Quotient.inductionOn with | _ g => simp [Quotient.map_mk] }
  have h1 : ∀ γ, F γ.out = F' γ := fun γ => by
    conv_rhs => rw [← Quotient.out_eq γ]
    rfl
  have h2 : ∀ γ : Quotient (QuotientGroup.rightRel N), F (γ.out * h0) = F' (e γ) := fun γ => by
    conv_rhs => rw [← Quotient.out_eq γ]
    rfl
  simp_rw [h1, h2]
  exact e.tsum_eq F'

theorem main : St_base → St_fam → RankinSelbergSumInvariance := by
  intro hb hf k _ _ m T c a ha
  obtain ⟨Ma, hMa0, hMa⟩ := ha.lev
  obtain ⟨C, hC0, hC⟩ := ha.cpt
  obtain ⟨Bd, hBd0, hBd⟩ := bdd (hb.cmp k m) T c C hC0
  obtain ⟨M1, hM10, hM1⟩ := exists_modulus_norm_le (hb.bas k) T Bd⁻¹ (inv_pos.2 hBd0)
  refine ⟨Ma * M1, GeneralLinearForms.Proofs₂.L_c69.isModulus_mul hMa0 hM10, fun W p hW hp hc => ?_⟩
  obtain ⟨h0, x, hpx, e1, e2, e3⟩ := dec (hb.mat k (m + 1)) p hp
  have hA1 : ∀ v ∈ T, ‖pv v (Ma * M1).val‖ ≤ ‖pv v Ma.val‖ := fun v _ => by
    rw [Units.val_mul, map_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hM10.2.1 v)
  have hA2 : ∀ v ∈ T, ‖pv v (Ma * M1).val‖ ≤ Bd⁻¹ := fun v hv => by
    rw [Units.val_mul, map_mul, norm_mul]
    exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (hMa0.2.1 v)) (hM1 v hv)
  have hne := (hf k T c).2 m W a hW ha
  let F : GL (Fin m) k → ℂ := fun γ => rs W a (rat γ)
  have hF : ∀ y ∈ Subgroup.closure {y : GL (Fin m) k | Uni y}, ∀ g, F (y * g) = F g := by
    intro y hy
    induction hy using Subgroup.closure_induction with
    | mem y hy =>
      intro g
      show rs W a (rat (y * g)) = rs W a (rat g)
      have hu : Uni (rat y : G k m) := by
        intro i j hij
        show algebraMap k (Ad k) (y.val i j) = _
        rw [hy i j hij]; split_ifs <;> simp
      rw [map_mul, hne _ _ hu]
      have : sup 0 (rat y : G k m) = algebraMap k (Ad k) (sup 0 y) := (((hb.mat k m).map _ (algebraMap k (Ad k))).2.2.2 y).2.1 0
      rw [this, ← map_mul, (hb.psi k).2.2.2.1, one_mul]
    | one => intro g; rw [one_mul]
    | mul y z _ _ hy hz => intro g; rw [mul_assoc, hy, hz]
    | inv y _ hy => intro g; rw [← hy (y⁻¹ * g), mul_inv_cancel_left]
  have key := shift _ F hF h0
  unfold sumOverUnipotentCosets
  simp_rw [mul_one]
  refine Eq.trans (tsum_congr fun γ => ?_) key
  exact term hb ha hMa hC hBd0 hBd hA1 hA2 hW p h0 x hpx e1 e2 e3 hc γ.out

end GeneralLinearForms.Proofs₂.MirabolicCongruenceInvariance
