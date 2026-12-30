import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli
open Set Filter Topology
open Module (finrank)

namespace ThetaZerosPointSums
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {Λ : AddSubgroup W} {c : Curve Λ}

private lemma sum_cl (T : Multiset c.C) : (T.map c.cl).sum = ((c.sum T : W) : W ⧸ Λ) := by
  have e : c.cl = fun P => ((c.x P : W) : W ⧸ Λ) := rfl
  have := map_multiset_sum (QuotientAddGroup.mk' Λ) (T.map c.x)
  rw [e]
  simpa [Curve.sum, Multiset.map_map, Function.comp_def] using this.symm

private lemma sum_add (T T' : Multiset c.C) : c.sum (T + T') = c.sum T + c.sum T' := by
  simp [Curve.sum]

private lemma sum_map_univ {n : ℕ} (Q : Fin n → c.C) :
    c.sum (Finset.univ.val.map Q) = ∑ i, c.x (Q i) := by
  simp [Curve.sum, Finset.sum_eq_multiset_sum, Function.comp_def]

private lemma not_countable_univ (c : Curve Λ) : ¬ (univ : Set c.C).Countable := by
  intro hc
  obtain ⟨P₀⟩ : Nonempty c.C := inferInstance
  have h1 : ((chartAt ℂ P₀).target).Countable := by
    rw [← (chartAt ℂ P₀).image_source_eq_target]
    exact (hc.mono (subset_univ _)).image _
  have h2 := (chartAt ℂ P₀).open_target.measure_pos MeasureTheory.volume
    ⟨_, mem_chart_target ℂ P₀⟩
  exact h2.ne' (h1.measure_zero _)

variable [FiniteDimensional ℂ W] {s : W → ℂ}

private lemma exists_const [UptoVanish] [DiscreteTopology Λ] (h : Level Λ 1 s) (hm : c.Minimal) :
    ∃ κ, ∀ e Z, c.Zeros 1 s e Z → c.sum Z + κ - e ∈ Λ := by
  obtain ⟨κ, hκ⟩ := Curve.zeroSum W Λ W Λ c c.toMap 1 s (ContinuousLinearMap.id ℂ W) h
    (fun v w => (hm w v).symm)
  exact ⟨κ, fun e Z hZ => by simpa using hκ e Z hZ⟩

private lemma eq_zero_add_iff [UptoVanish] (h : Level Λ 1 s) {l : W} (hl : l ∈ Λ) (z : W) :
    s (z + l) = 0 ↔ s z = 0 := by
  rw [← norm_eq_zero, h.norm_add hl z, norm_eq_zero]

private lemma sums_eq_univ [UptoVanish] [DiscreteTopology Λ] (h : Level Λ 1 s) (hm : c.Minimal) {κ : W}
    (hκ : ∀ e Z, c.Zeros 1 s e Z → c.sum Z + κ - e ∈ Λ) :
    sums c.cl (finrank ℂ W) = univ := by
  have hmin : c.MinimalIn ⊤ := (Curve.minimal_iff c).1 hm
  obtain ⟨P₀⟩ : Nonempty c.C := inferInstance
  have : IsClosed (Λ : Set W) := AddSubgroup.isClosed_of_discreteTopology
  have hcl : IsClosed (sums c.cl (finrank ℂ W)) := by
    have e : sums c.cl (finrank ℂ W) = range fun P : Fin (finrank ℂ W) → c.C => ∑ j, c.cl (P j) := by
      ext a
      rw [mem_sums, mem_range]
    rw [e]
    exact (isCompact_range (continuous_finsetSum _ fun j _ =>
      (Curve.continuous_mk c).comp (continuous_apply j))).isClosed
  have hsub : (fun e : W => ((e - κ : W) : W ⧸ Λ)) '' {e | s (c.x P₀ - e) ≠ 0} ⊆
      sums c.cl (finrank ℂ W) := by
    rintro _ ⟨e, he, rfl⟩
    obtain ⟨Z, hZ⟩ := (Curve.exists_zeros c h e).2 ⟨P₀, he⟩
    have hcard := (hZ.eq_of_subset h hmin (T := 0) Multiset.nodup_zero (by simp)).1
    refine ⟨Z, by rw [hcard, finrank_top], ?_⟩
    rw [sum_cl, QuotientAddGroup.eq]
    have := Λ.neg_mem (hκ e Z hZ)
    convert this using 1
    abel
  have hd : Dense {e | s (c.x P₀ - e) ≠ 0} :=
    h.dense.preimage (Homeomorph.subLeft (c.x P₀)).isOpenMap
  have hdense : Dense ((fun e : W => ((e - κ : W) : W ⧸ Λ)) '' {e | s (c.x P₀ - e) ≠ 0}) := by
    refine DenseRange.dense_image ?_ ?_ hd
    · refine Function.Surjective.denseRange fun q => ?_
      obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective q
      exact ⟨w + κ, by simp⟩
    · exact (QuotientAddGroup.continuous_mk).comp (continuous_sub_right κ)
  exact eq_univ_of_forall fun q => hcl.closure_subset_iff.2 hsub (hdense q)

omit [FiniteDimensional ℂ W] in
private lemma jacobi_top (hon : sums c.cl (finrank ℂ W) = univ) : c.Jacobi ⊤ := by
  intro y _ Q
  have hy : ((y + finrank ℂ W • c.x Q : W) : W ⧸ Λ) ∈ sums c.cl (finrank ℂ W) := hon ▸ mem_univ _
  obtain ⟨T, hT, hs⟩ := hy
  refine ⟨T, by rw [hT, finrank_top], ?_⟩
  rw [sum_cl, QuotientAddGroup.eq] at hs
  rw [finrank_top]
  have := Λ.neg_mem hs
  convert this using 1
  abel

private lemma theta_mpr [UptoVanish] [DiscreteTopology Λ] (h : Level Λ 1 s) (hm : c.Minimal) {κ : W}
    (hκ : ∀ e Z, c.Zeros 1 s e Z → c.sum Z + κ - e ∈ Λ) {y : W}
    (hy : ∃ T : Multiset c.C, T.card + 1 = finrank ℂ W ∧ y + c.sum T + κ ∈ Λ) : s y = 0 := by
  obtain ⟨T, hT, hl⟩ := hy
  have h0 := Curve.vanish h hm hκ hT
  have : y = -(c.sum T + κ) + (y + c.sum T + κ) := by abel
  rw [this, eq_zero_add_iff h hl]
  exact h0

private lemma theta_mp [UptoVanish] [DiscreteTopology Λ] (h : Level Λ 1 s) (hm : c.Minimal) {κ : W}
    (hκ : ∀ e Z, c.Zeros 1 s e Z → c.sum Z + κ - e ∈ Λ) (hon : sums c.cl (finrank ℂ W) = univ)
    {y : W} (hy : s y = 0) :
    ∃ T : Multiset c.C, T.card + 1 = finrank ℂ W ∧ y + c.sum T + κ ∈ Λ := by
  classical
  have hmin : c.MinimalIn ⊤ := (Curve.minimal_iff c).1 hm
  obtain ⟨P₀⟩ : Nonempty c.C := inferInstance
  let good : ℕ → Prop := fun j =>
    ∃ P Q : Fin j → c.C, s (y + ∑ i, c.x (P i) - ∑ i, c.x (Q i)) ≠ 0
  have hg : good (finrank ℂ W) := by
    obtain ⟨z, hz⟩ : ∃ z, s z ≠ 0 := by
      by_contra! hh
      exact h.2.2 (funext hh)
    have hmem : ((z - y + finrank ℂ W • c.x P₀ : W) : W ⧸ Λ) ∈ sums c.cl (finrank ℂ W) :=
      hon ▸ mem_univ _
    obtain ⟨P, hP⟩ := (mem_sums _ _ _).1 hmem
    refine ⟨P, fun _ => P₀, ?_⟩
    have hl : ∑ i, c.x (P i) - (z - y + finrank ℂ W • c.x P₀) ∈ Λ := by
      rw [← QuotientAddGroup.eq_iff_sub_mem, ← hP]
      simp [Curve.cl]
    have e : y + ∑ i, c.x (P i) - ∑ _i : Fin (finrank ℂ W), c.x P₀ =
        z + (∑ i, c.x (P i) - (z - y + finrank ℂ W • c.x P₀)) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      abel
    rw [e, ne_eq, eq_zero_add_iff h hl]
    exact hz
  have hex : ∃ j, good j := ⟨_, hg⟩
  have hj : good (Nat.find hex) := Nat.find_spec hex
  have hjg : Nat.find hex ≤ finrank ℂ W := Nat.find_min' hex hg
  have hj0 : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0] at hj
    obtain ⟨P, Q, hPQ⟩ := hj
    simp [hy] at hPQ
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  have hnot : ¬ good k := Nat.find_min hex (by omega)
  rw [hk] at hj hjg
  obtain ⟨P, Q₀, hPQ⟩ := hj
  obtain ⟨Q, hQi, -, hQ⟩ := avoid (ι := Unit) (fun Q => -c.x Q) {z | s z = 0}
    (fun a => by simpa only [mem_ofPred_eq, ← sub_eq_add_neg] using (Curve.finite_or_all h a).2)
    (k + 1) (fun _ => univ) (fun _ => not_countable_univ c) (fun _ => y + ∑ i, c.x (P i))
    (fun _ => ⟨∑ i, -c.x (Q₀ i), (mem_sums _ _ _).2 ⟨Q₀, rfl⟩, by
      simpa only [mem_ofPred_eq, Finset.sum_neg_distrib, ← sub_eq_add_neg] using hPQ⟩)
  have hQ' : s (y + ∑ i, c.x (P i) - ∑ i, c.x (Q i)) ≠ 0 := by
    simpa only [mem_ofPred_eq, Finset.sum_neg_distrib, ← sub_eq_add_neg] using hQ ()
  set e := ∑ i, c.x (Q i) - ∑ i : Fin k, c.x (P i.succ) - y with he
  have hP0 : s (c.x (P 0) - e) ≠ 0 := by
    convert hQ' using 2
    have hs := Fin.sum_univ_succ (fun i => c.x (P i))
    rw [he, hs]
    abel
  obtain ⟨Z, hZ⟩ := (Curve.exists_zeros c h e).2 ⟨P 0, hP0⟩
  have hzero : ∀ i, s (c.x (Q i) - e) = 0 := by
    intro i
    simp only [good, not_exists, not_not] at hnot
    convert hnot (fun i' => P i'.succ) (fun i' => Q (i.succAbove i')) using 2
    rw [he, Fin.sum_univ_succAbove _ i]
    abel
  have hT : (Finset.univ.val.map Q).Nodup := Finset.univ.nodup.map hQi
  obtain ⟨hcard, hle, -⟩ := hZ.eq_of_subset h hmin hT (fun R hR => by
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hR
    exact hzero i)
  obtain ⟨T', rfl⟩ := Multiset.le_iff_exists_add.1 hle
  refine ⟨Finset.univ.val.map (fun i : Fin k => P i.succ) + T', ?_, ?_⟩
  · rw [finrank_top, Multiset.card_add] at hcard
    simp only [Multiset.card_add, Multiset.card_map, Finset.card_val, Finset.card_univ,
      Fintype.card_fin] at hcard ⊢
    omega
  · have := hκ e _ hZ
    rw [sum_add, sum_map_univ] at this
    rw [sum_add, sum_map_univ]
    convert this using 1
    rw [he]
    abel

end ThetaZerosPointSums

open ThetaZerosPointSums in
theorem riemannConstantLemmas_holds : RiemannConstantLemmasOf := by
  intro _
  exact
  { Curve_onto := fun h hm => by
      obtain ⟨κ, hκ⟩ := exists_const h hm
      have hon := sums_eq_univ h hm hκ
      exact ⟨hon, jacobi_top hon⟩
    Curve_exists_riemannConstant := fun h hm => by
      obtain ⟨κ, hκ⟩ := exists_const h hm
      exact ⟨κ, hκ, fun y => ⟨theta_mp h hm hκ (sums_eq_univ h hm hκ), theta_mpr h hm hκ⟩⟩ }

end AbcNumberFields.Torelli
