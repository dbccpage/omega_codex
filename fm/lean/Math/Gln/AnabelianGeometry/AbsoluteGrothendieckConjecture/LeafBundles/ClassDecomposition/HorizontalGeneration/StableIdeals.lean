import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.HorizontalGeneration.AnnihilatorLemma

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Split AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants MvPowerSeries Filter

noncomputable section

theorem sum_smul_sum_smul_eq_sum_sum_mul_smul {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V] {m k : ℕ}
    (a : Fin m → R) (F : Fin m → Fin k → R) (h : Fin k → V) :
    ∑ i, a i • ∑ j, F i j • h j = ∑ j, (∑ i, a i * F i j) • h j := by
  simp_rw [Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

def stableIdealExtendsToUnit (Y : leafFunctionData S L) : Prop :=
  ∀ n, L.n0 ≤ n → ∀ J : Set (MvPowerSeries (Fin S.g) Cp), J ⊆ tateAlgebraEqualRadius Cp S.g (Y.rho n) →
    (∀ a ∈ J, ∀ b ∈ J, a + b ∈ J) → (∀ f ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n), ∀ b ∈ J, f * b ∈ J) →
    (∀ b ∈ J, Y.ds b ∈ J) → (∃ g ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n), 1 + Y.sF * g ∈ J) →
    ∃ (K : ℕ) (c : Fin K → MvPowerSeries (Fin S.g) Cp) (x : Fin K → S.Ainf),
      (∀ l, c l ∈ J) ∧ (∀ l, x l ∈ S.A n ⊤) ∧ ∑ l, x l * Y.jt n (c l) = 1

theorem tate_restr {r r' : ℝ} (hr' : 0 < r') (hle : r' ≤ r) {f : MvPowerSeries (Fin S.g) Cp}
    (hf : f ∈ tateAlgebraEqualRadius Cp S.g r) : f ∈ tateAlgebraEqualRadius Cp S.g r' :=
  (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.tateRestrictionBound_thm (C' := Cp) (g := S.g) (fun _ => r) (fun _ => r') (fun _ => hr')
    (fun _ => hle)).1 hf

theorem leafFunctionData_rk_le_rho (n : ℕ) (hn : L.n0 ≤ n) : Y.rk n ≤ Y.rho n := by
  have hp := (Fact.out : p.Prime).pos
  have hX : (MvPowerSeries.X 0 : MvPowerSeries (Fin S.g) Cp) ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) := by
    show MvPowerSeries.IsRestricted _ _
    rw [MvPowerSeries.X_def]
    exact MvPowerSeries.isRestricted_monomial _ _ _
  have h1 := Y.k_norm n hn _ (Y.levelRestriction_mem₂ n hn _ hX)
  rw [Y.k_levelRestriction n hn _ hX] at h1
  have h2 := Y.levelRestriction_norm n hn _ hX
  rw [AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_X (fun _ => pos_of_mem_admissibleNormRadii hp (Y.rk_mem n)) 0] at h1
  rw [AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_X (fun _ => pos_of_mem_admissibleNormRadii hp (Y.rho_mem n)) 0] at h2
  linarith

theorem leafFunctionData_k_zero (n : ℕ) (hn : L.n0 ≤ n) : Y.k n 0 = 0 := by
  have h := Y.k_add n hn 0 (S.A n ⊤).zero_mem 0 (S.A n ⊤).zero_mem
  rw [add_zero] at h
  linear_combination -h

theorem leafFunctionData_k_sum (n : ℕ) (hn : L.n0 ≤ n) {ι : Type*} (s : Finset ι) (x : ι → S.Ainf)
    (hx : ∀ i ∈ s, x i ∈ S.A n ⊤) : Y.k n (∑ i ∈ s, x i) = ∑ i ∈ s, Y.k n (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [leafFunctionData_k_zero n hn]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      Y.k_add n hn _ (hx j (Finset.mem_insert_self _ _)) _
        (Subring.sum_mem _ fun i hi => hx i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hx i (Finset.mem_insert_of_mem hi)]

theorem levelMap_one (n : ℕ) (hn : L.n0 ≤ n) : Y.k n 1 = 1 := by
  have h1 : (1 : MvPowerSeries (Fin S.g) Cp) ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) :=
    (tateAlgebraEqualRadius Cp S.g (Y.rho n)).one_mem
  have hj : Y.jt n 1 = 1 := by
    have h := Y.jt_C n hn 1
    rw [map_one, mono_zero_one_eq_one] at h
    exact h
  have h := Y.k_levelRestriction n hn 1 h1
  rw [hj] at h
  exact h

theorem annihilatorLemma_of_stableIdealExtendsToUnit (N : leafBundle S L Y) (hA : stableIdealExtendsToUnit Y) : annihilatorLemma N := by
  classical
  intro Ex y h1 h2 _ h4 r hrad
  have hp := (Fact.out : p.Prime).pos
  have hr0 : 0 < r := pos_of_mem_admissibleNormRadii hp hrad
  have hev : ∀ᶠ n in atTop, r < Y.rk n := Y.rk_tend.eventually (lt_mem_nhds hrad.2.1)
  obtain ⟨n, hrn, hn⟩ := (hev.and (eventually_ge_atTop L.n0)).exists
  have hρ := Y.rho_mem n
  have hrρ : r ≤ Y.rho n := hrn.le.trans (leafFunctionData_rk_le_rho n hn)
  obtain ⟨hE, hEE, heE, _, hst⟩ := h1 (Y.rho n) hρ
  obtain ⟨k', hs, hhs, hmod⟩ := h4 (Y.rho n) hρ
  obtain ⟨J, hJR, hJadd, hJmul, hJds, hJg, hJ⟩ :=
    ideal_exists N hρ (Ex (Y.rho n)) hE hEE heE hst y k' hs hhs hmod
  obtain ⟨K, c, x, hc, hx, hsum⟩ := hA n hn J hJR hJadd hJmul hJds hJg
  have hjt : ∀ l, Y.jt n (c l) ∈ S.A n ⊤ := fun l => Y.levelRestriction_mem₂ n hn _ (hJR (hc l))
  have hone : ∑ l, Y.k n (x l) * c l = 1 := by
    have h := congrArg (Y.k n) hsum
    rw [leafFunctionData_k_sum n hn _ _ (fun l _ => Subring.mul_mem _ (hx l) (hjt l)), levelMap_one n hn] at h
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Y.k_mul n hn _ (hx l) _ (hjt l), Y.k_levelRestriction n hn _ (hJR (hc l))]
  have hkx : ∀ l, Y.k n (x l) ∈ tateAlgebraEqualRadius Cp S.g r := fun l =>
    tate_restr hr0 hrn.le (Y.k_mem n hn _ (hx l))
  have hMρ : ∀ v ∈ subbundleSections N (Ex (Y.rho n)) (Y.rho n), ∃ f : Fin k' → MvPowerSeries (Fin S.g) Cp,
      (∀ j, f j ∈ tateAlgebraEqualRadius Cp S.g r) ∧ v = ∑ j, f j • hs j := by
    intro v hv
    choose F hF hFv using fun l => hJ (c l) (hc l) v hv
    refine ⟨fun j => ∑ l, Y.k n (x l) * F l j, fun j => Subring.sum_mem _ fun l _ =>
      Subring.mul_mem _ (hkx l) (tate_restr hr0 hrρ (hF l j)), ?_⟩
    calc v = (1 : MvPowerSeries (Fin S.g) Cp) • v := (one_smul _ _).symm
      _ = ∑ l, Y.k n (x l) • (c l • v) := by rw [← hone, Finset.sum_smul]; simp_rw [mul_smul]
      _ = ∑ l, Y.k n (x l) • ∑ j, F l j • hs j := by simp_rw [hFv]
      _ = _ := sum_smul_sum_smul_eq_sum_sum_mul_smul _ _ _
  obtain ⟨hc1, hc2⟩ := h2 (Y.rho n) hρ r hrad hrρ
  obtain ⟨he1, he2⟩ := N.B.idempotent_compat (Y.rho n) hρ r hrad hrρ
  refine ⟨k', hs, fun j => ⟨⟨⟨fun i => tate_restr hr0 hrρ ((hhs j).1.1.1 i), ?_⟩, ?_⟩,
    (hhs j).2⟩, fun w hw => ?_⟩
  · conv_lhs => rw [← (hhs j).1.1.2]
    rw [Matrix.mulVec_mulVec, he2, (hhs j).1.1.2]
  · conv_lhs => rw [← (hhs j).1.2]
    rw [Matrix.mulVec_mulVec, hc2, (hhs j).1.2]
  have hwρ : (Ex (Y.rho n)).mulVec w = w := by
    conv_lhs => rw [← hw.2]
    rw [Matrix.mulVec_mulVec, hc1, hw.2]
  have hcol : ∀ i, (fun l => Ex (Y.rho n) l i) ∈ subbundleSections N (Ex (Y.rho n)) (Y.rho n) := by
    intro i
    refine ⟨⟨fun l => hE l i, ?_⟩, ?_⟩
    · funext l
      have h := congrFun (congrFun heE l) i
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
    · funext l
      have h := congrFun (congrFun hEE l) i
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
  choose F hF hFv using fun i => hMρ _ (hcol i)
  refine ⟨fun j => ∑ i, w i * F i j, fun j => Subring.sum_mem _ fun i _ =>
    Subring.mul_mem _ (hw.1.1 i) (hF i j), ?_⟩
  calc w = ∑ i, w i • (fun l => Ex (Y.rho n) l i) := (sum_smul_column_eq_of_mulVec_eq_self N hwρ).symm
    _ = ∑ i, w i • ∑ j, F i j • hs j := by simp_rw [← hFv]
    _ = _ := sum_smul_sum_smul_eq_sum_sum_mul_smul _ _ _

theorem horizontalGeneration_of_stableIdealExtendsToUnit (N : leafBundle S L Y) (hA : stableIdealExtendsToUnit Y) : horizontalGeneration N :=
  horizontalGeneration_of_annihilatorLemma N (annihilatorLemma_of_stableIdealExtendsToUnit N hA)

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
