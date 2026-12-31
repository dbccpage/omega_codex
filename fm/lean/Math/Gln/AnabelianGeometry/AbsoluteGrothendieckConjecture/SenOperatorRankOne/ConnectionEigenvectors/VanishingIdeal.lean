import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.ConnectionEigenvectors.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.Connection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.IsogenyComponents

namespace AbsoluteGrothendieck.SenOperatorRankOne.ConnectionEigenvectors

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable {S : W4Base p Cp G}

theorem transverseVariableIdeal_zero_mem (n : ℕ) : (0 : S.Ainf) ∈ transverseVariableIdeal S n :=
  ⟨fun _ => 0, fun _ => zero_mem _, by simp⟩

theorem transverseVariableIdeal_add_mem {n : ℕ} {x y : S.Ainf} (hx : x ∈ transverseVariableIdeal S n) (hy : y ∈ transverseVariableIdeal S n) :
    x + y ∈ transverseVariableIdeal S n := by
  obtain ⟨m, hm, rfl⟩ := hx
  obtain ⟨m', hm', rfl⟩ := hy
  exact ⟨fun l => m l + m' l, fun l => add_mem (hm l) (hm' l), by
    simp only [mul_add, Finset.sum_add_distrib]⟩

theorem transverseVariableIdeal_mul_mem_left {n : ℕ} {c x : S.Ainf} (hc : c ∈ S.A n ⊤) (hx : x ∈ transverseVariableIdeal S n) :
    c * x ∈ transverseVariableIdeal S n := by
  obtain ⟨m, hm, rfl⟩ := hx
  refine ⟨fun l => c * m l, fun l => mul_mem hc (hm l), ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem transverseVariableIdeal_neg_mem {n : ℕ} {x : S.Ainf} (hx : x ∈ transverseVariableIdeal S n) : -x ∈ transverseVariableIdeal S n := by
  obtain ⟨m, hm, rfl⟩ := hx
  refine ⟨fun l => -m l, fun l => neg_mem (hm l), ?_⟩
  simp [Finset.sum_neg_distrib, mul_neg]

theorem transverseVariableIdeal_sub_mem {n : ℕ} {x y : S.Ainf} (hx : x ∈ transverseVariableIdeal S n) (hy : y ∈ transverseVariableIdeal S n) :
    x - y ∈ transverseVariableIdeal S n := by
  rw [sub_eq_add_neg]; exact transverseVariableIdeal_add_mem hx (transverseVariableIdeal_neg_mem hy)

theorem transverseVariableIdeal_sum_mem {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → S.Ainf)
    (hf : ∀ i ∈ s, f i ∈ transverseVariableIdeal S n) : ∑ i ∈ s, f i ∈ transverseVariableIdeal S n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using transverseVariableIdeal_zero_mem (S := S) n
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact transverseVariableIdeal_add_mem (hf j (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem radii_pos {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p) : 0 < r :=
  lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _) hr.1

theorem C_mem_tateAlgebraEqualRadius₃ (r : ℝ) (c : Cp) : (MvPowerSeries.C c : MvPowerSeries (Fin S.g) Cp) ∈ tateAlgebraEqualRadius Cp S.g r :=
  MvPowerSeries.isRestricted_C _ _

variable {L : LeafData S}

theorem levelMap_C_mul_transverseVariable (Y : leafFunctionData S L) {n : ℕ} (hn : L.n0 ≤ n) (c : Cp) (l : Fin S.e) :
    Y.jt n (MvPowerSeries.C c * Y.uF l) =
      S.mono 0 (MvPowerSeries.C (c * ((p : Cp) ^ n)⁻¹)) * S.mono 0 (MvPowerSeries.X l.succ) := by
  rw [Y.jt_mul n hn _ (C_mem_tateAlgebraEqualRadius₃ _ c) _ (Y.leafFunctionMem _ (Y.rho_mem n) l), Y.jt_C n hn,
    Y.levelRestriction_transverseCoord n hn l, mono_mul_mono_eq_mono_add_mul, mono_mul_mono_eq_mono_add_mul, map_mul, mul_assoc]

theorem u_eq' (Y : leafFunctionData S L) {n : ℕ} (hn : L.n0 ≤ n) (l : Fin S.e) :
    S.mono 0 (MvPowerSeries.X l.succ) = Y.jt n (MvPowerSeries.C ((p : Cp) ^ n) * Y.uF l) := by
  have hp : ((p : Cp) ^ n) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  rw [levelMap_C_mul_transverseVariable Y hn, mul_inv_cancel₀ hp, map_one, mono_zero_one_eq_one, one_mul]

theorem transverseVariable_mem_levelAlgebra (Y : leafFunctionData S L) {n : ℕ} (hn : L.n0 ≤ n) (l : Fin S.e) :
    S.mono 0 (MvPowerSeries.X l.succ) ∈ S.A n ⊤ := by
  rw [u_eq' Y hn l]
  exact Y.levelRestriction_mem₂ n hn _ (Subring.mul_mem _ (C_mem_tateAlgebraEqualRadius₃ _ _) (Y.leafFunctionMem _ (Y.rho_mem n) l))

theorem mem_A_of_mem_transverseVariableIdeal (Y : leafFunctionData S L) {n : ℕ} (hn : L.n0 ≤ n) {x : S.Ainf}
    (hx : x ∈ transverseVariableIdeal S n) : x ∈ S.A n ⊤ := by
  obtain ⟨m, hm, rfl⟩ := hx
  exact Subring.sum_mem _ fun l _ => Subring.mul_mem _ (transverseVariable_mem_levelAlgebra Y hn l) (hm l)

theorem leafFunction_levelMap_finset_sum (Y : leafFunctionData S L) {n : ℕ} (hn : L.n0 ≤ n) {ι : Type*} (s : Finset ι)
    (f : ι → S.Ainf) (hf : ∀ i ∈ s, f i ∈ S.A n ⊤) : Y.k n (∑ i ∈ s, f i) = ∑ i ∈ s, Y.k n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    have h := Y.k_add n hn 0 (zero_mem _) 0 (zero_mem _)
    rw [add_zero] at h
    linear_combination -h
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      Y.k_add n hn _ (hf j (Finset.mem_insert_self _ _)) _
        (Subring.sum_mem _ fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem mem_level_ideal_of_mem_higher_level (Y : leafFunctionData S L) {n n' : ℕ} (hn : L.n0 ≤ n) (hn' : L.n0 ≤ n')
    (hr : Y.rho n ≤ Y.rk n') {g : MvPowerSeries (Fin S.g) Cp} (hg : g ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n'))
    (h : Y.jt n' g ∈ transverseVariableIdeal S n') : Y.jt n g ∈ transverseVariableIdeal S n := by
  obtain ⟨m, hm, hgm⟩ := h
  have hρ0 : 0 < Y.rho n := radii_pos (Y.rho_mem n)
  have hkm : ∀ l, Y.k n' (m l) ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) := fun l =>
    mem_tateAlgebraEqualRadius_of_radius_le hρ0 hr (Y.k_mem n' hn' _ (hm l))
  have hkg : g = ∑ l, MvPowerSeries.C ((p : Cp) ^ n') * Y.uF l * Y.k n' (m l) := by
    rw [← Y.k_levelRestriction n' hn' g hg, hgm, leafFunction_levelMap_finset_sum Y hn' _ _
      (fun l _ => Subring.mul_mem _ (transverseVariable_mem_levelAlgebra Y hn' l) (hm l))]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Y.k_mul n' hn' _ (transverseVariable_mem_levelAlgebra Y hn' l) _ (hm l), u_eq' Y hn' l,
      Y.k_levelRestriction n' hn' _ (Subring.mul_mem _ (C_mem_tateAlgebraEqualRadius₃ _ _) (Y.leafFunctionMem _ (Y.rho_mem n') l))]
  have hmem : ∀ l, MvPowerSeries.C ((p : Cp) ^ n') * Y.uF l ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) := fun l =>
    Subring.mul_mem _ (C_mem_tateAlgebraEqualRadius₃ _ _) (Y.leafFunctionMem _ (Y.rho_mem n) l)
  rw [hkg, jt_map_sum n hn _ _ fun l _ => Subring.mul_mem _ (hmem l) (hkm l)]
  refine transverseVariableIdeal_sum_mem _ _ fun l _ => ?_
  rw [Y.jt_mul n hn _ (hmem l) _ (hkm l), levelMap_C_mul_transverseVariable Y hn]
  refine ⟨fun l' => if l' = l then S.mono 0 (MvPowerSeries.C ((p : Cp) ^ n' * ((p : Cp) ^ n)⁻¹)) *
    Y.jt n (Y.k n' (m l)) else 0, fun l' => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact Subring.mul_mem _ (Y.levelRestriction_mem₂ n hn _ (C_mem_tateAlgebraEqualRadius₃ _ _) |> fun h => by
        rwa [Y.jt_C n hn] at h) (Y.levelRestriction_mem₂ n hn _ (hkm l))
    · exact zero_mem _
  · rw [Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ l) h)]
    simp only [if_true]
    ring

end

end AbsoluteGrothendieck.SenOperatorRankOne.ConnectionEigenvectors
