import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.LocalisedRelation.OrderFiltration

namespace AbsoluteGrothendieck.WeightTowerSplitting.R1
open MvPowerSeries

variable {K : Type*} [Field K] [CharZero K] {n R : ℕ}

def weightJetSpan (Θ : (Fin R → MvPowerSeries (Fin n) K) →ₗ[K] (Fin R → MvPowerSeries (Fin n) K)) (j : ℕ) :
    Submodule K (Fin R → MvPowerSeries (Fin n) K) :=
  Submodule.span K {v | v ∈ orderFiltration K n R j ∧ ∃ w : ℤ, (j : ℤ) ≤ w ∧ Θ v - (w : K) • v ∈ orderFiltration K n R (j + 1)}

variable {Θ : (Fin R → MvPowerSeries (Fin n) K) →ₗ[K] (Fin R → MvPowerSeries (Fin n) K)}
  {D : MvPowerSeries (Fin n) K → MvPowerSeries (Fin n) K} {S M : Submodule K (Fin R → MvPowerSeries (Fin n) K)}

omit [CharZero K] in
theorem X_smul_mem_weightJetSpan_succ (hD : ∀ f v, Θ (f • v) = D f • v + f • Θ v)
    (hX : ∀ l, (X l : MvPowerSeries (Fin n) K) ∈
      Submodule.span K {f | OrderAtLeast₂ 1 f ∧ ∃ w : ℤ, 1 ≤ w ∧ OrderAtLeast₂ 2 (D f - (w : K) • f)})
    (j : ℕ) (l : Fin n) {v : Fin R → MvPowerSeries (Fin n) K} (hv : v ∈ weightJetSpan Θ j) :
    (X l : MvPowerSeries (Fin n) K) • v ∈ weightJetSpan Θ (j + 1) := by
  have h := hX l
  generalize (X l : MvPowerSeries (Fin n) K) = f at h
  induction h using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [add_smul]; exact add_mem ha hb
  | smul c a _ ha => rw [smul_assoc]; exact Submodule.smul_mem _ _ ha
  | mem f hf =>
    obtain ⟨hf1, w, hw, hf2⟩ := hf
    induction hv using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb
    | smul c a _ ha => rw [smul_comm]; exact Submodule.smul_mem _ _ ha
    | mem v hv =>
      obtain ⟨hv1, w', hw', hv2⟩ := hv
      refine Submodule.subset_span ⟨smul_mem_orderFiltration_add hf1 hv1, w + w', by push_cast; omega, ?_⟩
      have : Θ (f • v) - ((w + w' : ℤ) : K) • f • v = (D f - (w : K) • f) • v + f • (Θ v - (w' : K) • v) := by
        rw [hD, sub_smul, smul_sub, smul_assoc, smul_comm f (w' : K) v, Int.cast_add, add_smul]
        abel
      rw [this]
      exact add_mem (smul_mem_orderFiltration_add (a := 2) (b := j) hf2 hv1) (smul_mem_orderFiltration_add hf1 hv2)

omit [CharZero K] in
theorem orderFiltration_le_weightJetSpan_sup (hD : ∀ f v, Θ (f • v) = D f • v + f • Θ v)
    (hX : ∀ l, (X l : MvPowerSeries (Fin n) K) ∈
      Submodule.span K {f | OrderAtLeast₂ 1 f ∧ ∃ w : ℤ, 1 ≤ w ∧ OrderAtLeast₂ 2 (D f - (w : K) • f)})
    (h0 : ∀ v, v ∈ weightJetSpan Θ 0 ⊔ S ⊔ orderFiltration K n R 1) (hSM : ∀ l, ∀ v ∈ S, (X l : MvPowerSeries (Fin n) K) • v ∈ M)
    (hMS : M ≤ S) (j : ℕ) : orderFiltration K n R (j + 1) ≤ weightJetSpan Θ (j + 1) ⊔ M ⊔ orderFiltration K n R (j + 2) := by
  have step : ∀ j, orderFiltration K n R j ≤ weightJetSpan Θ j ⊔ S ⊔ orderFiltration K n R (j + 1) →
      orderFiltration K n R (j + 1) ≤ weightJetSpan Θ (j + 1) ⊔ M ⊔ orderFiltration K n R (j + 2) := by
    intro j hj v hv
    obtain ⟨u, hu, rfl⟩ := exists_eq_sum_X_smul_of_mem_orderFiltration_succ hv
    refine Submodule.sum_mem _ fun l _ => ?_
    obtain ⟨a, ha, c, hc, e⟩ := Submodule.mem_sup.mp (hj (hu l))
    obtain ⟨a1, ha1, b, hb, rfl⟩ := Submodule.mem_sup.mp ha
    rw [← e, smul_add, smul_add]
    exact Submodule.add_mem_sup (Submodule.add_mem_sup (X_smul_mem_weightJetSpan_succ hD hX j l ha1) (hSM l b hb))
      (smul_mem_orderFiltration_add (a := 1) (b := j + 1) (orderAtLeast_one_iff.mpr (by simp)) hc)
  induction j with
  | zero => exact step 0 fun v _ => h0 v
  | succ j ih => exact step _ (ih.trans (sup_le_sup_right (sup_le_sup_left hMS _) _))

theorem mem_of_fixed_of_mem_weightJetSpan_sup {Q : Submodule K (Fin R → MvPowerSeries (Fin n) K)} (hQ : Q ≤ Q.comap Θ) {j : ℕ} (hj : 2 ≤ j)
    (hF : orderFiltration K n R (j + 1) ≤ Q) {ρ : Fin R → MvPowerSeries (Fin n) K} (hρ : Θ ρ = ρ)
    (h : ρ ∈ weightJetSpan Θ j ⊔ Q) : ρ ∈ Q := by
  let Θ' : Module.End K _ := Q.mapQ Q Θ hQ
  have h1 : Q.mkQ ρ ∈ Θ'.eigenspace 1 := by
    rw [Module.End.mem_eigenspace_iff, one_smul]
    show Q.mkQ (Θ ρ) = _
    rw [hρ]
  have h2 : weightJetSpan Θ j ⊔ Q ≤ (⨆ (μ : K) (_ : μ ≠ 1), Θ'.eigenspace μ).comap Q.mkQ := by
    refine sup_le (Submodule.span_le.mpr ?_) fun v hv => ?_
    · rintro v ⟨-, w, hw, hv⟩
      have hw1 : (w : K) ≠ 1 := by exact_mod_cast (show w ≠ 1 by omega)
      refine Submodule.mem_iSup_of_mem (w : K) (Submodule.mem_iSup_of_mem hw1 ?_)
      rw [Module.End.mem_eigenspace_iff, ← sub_eq_zero, ← map_smul]
      exact (Submodule.Quotient.mk_eq_zero Q).mpr (hF hv)
    · rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero Q).mpr hv]
      exact zero_mem _
  exact (Submodule.Quotient.mk_eq_zero Q).mp
    (Submodule.disjoint_def.mp (Module.End.eigenspaces_iSupIndep Θ' 1) _ h1 (h2 h))

theorem fixed_mem_sup_orderFiltration_all (hE : ∀ j, orderFiltration K n R (j + 1) ≤ weightJetSpan Θ (j + 1) ⊔ M ⊔ orderFiltration K n R (j + 2))
    (hΘ : ∀ j, M ⊔ orderFiltration K n R (j + 1) ≤ (M ⊔ orderFiltration K n R (j + 1)).comap Θ)
    {ρ : Fin R → MvPowerSeries (Fin n) K} (hρ : Θ ρ = ρ) (h2 : ρ ∈ M ⊔ orderFiltration K n R 2) (j : ℕ) :
    ρ ∈ M ⊔ orderFiltration K n R (j + 2) := by
  induction j with
  | zero => exact h2
  | succ j ih =>
    refine mem_of_fixed_of_mem_weightJetSpan_sup (hΘ (j + 2)) (j := j + 2) (by omega) le_sup_right hρ ?_
    refine (sup_le (le_sup_of_le_right le_sup_left) ((hE (j + 1)).trans (le_of_eq (sup_assoc _ _ _)))) ih

end AbsoluteGrothendieck.WeightTowerSplitting.R1
