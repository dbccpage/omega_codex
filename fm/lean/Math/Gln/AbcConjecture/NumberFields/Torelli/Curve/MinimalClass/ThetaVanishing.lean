import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli
open Complex Set Filter Metric
open scoped InnerProductSpace Topology
open Module (finrank)

namespace ThetaVanishingOnSums

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {Λ : AddSubgroup W}

omit [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] in
private lemma exists_norm_lt [DiscreteTopology Λ] : ∃ δ > 0, ∀ l ∈ Λ, ‖l‖ < δ → l = 0 := by
  have h0 : IsOpen ({0} : Set Λ) := isOpen_discrete _
  obtain ⟨t, ht, hpre⟩ := isOpen_induced_iff.1 h0
  have h0t : (0 : W) ∈ t := by
    have : (0 : Λ) ∈ Subtype.val ⁻¹' t := by rw [hpre]; rfl
    simpa using this
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 ht 0 h0t
  refine ⟨δ, hδ, fun l hl hlt => ?_⟩
  have hmem : (⟨l, hl⟩ : Λ) ∈ Subtype.val ⁻¹' t := hball (by simpa using hlt)
  rw [hpre] at hmem
  simpa using congrArg Subtype.val (Set.mem_singleton_iff.1 hmem)

private lemma Level.zero_add_iff [UptoSimple] {n : ℕ} {s : W → ℂ} (h : Level Λ n s) {l : W} (hl : l ∈ Λ)
    (z : W) : s (z + l) = 0 ↔ s z = 0 := by
  rw [← norm_eq_zero, Level.norm_add h hl, norm_eq_zero]

private lemma not_countable_loc_image (S : Surf) (P : S.C) {B : Set ℂ} (hB : IsOpen B) (hP : S.pt P ∈ B)
    (ht : B ⊆ (chartAt ℂ P).target) : ¬(S.loc P '' B).Countable := by
  intro hc
  have hBc : B.Countable :=
    (Set.mapsTo_image (S.loc P) B).countable_of_injOn ((chartAt ℂ P).symm.injOn.mono ht) hc
  have hpos := hB.measure_pos MeasureTheory.volume ⟨_, hP⟩
  rw [hBc.measure_zero] at hpos
  exact lt_irrefl _ hpos

omit [FiniteDimensional ℂ W] in
private lemma sum_finsetSum {ι : Type} (c : Curve Λ) (u : Finset ι) (f : ι → Multiset c.C) :
    c.sum (∑ i ∈ u, f i) = ∑ i ∈ u, c.sum (f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [Curve.sum]
  | insert a u ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; simp [Curve.sum]

private lemma local_vanish [UptoSimple] [DiscreteTopology Λ] {c : Curve Λ} {s : W → ℂ} {κ : W}
    (h : Level Λ 1 s) (hκ : ∀ e Z, c.Zeros 1 s e Z → c.sum Z + κ - e ∈ Λ) {F : Finset c.C} {e : W}
    (hZ : c.Zeros 1 s e F.val) (hF : LinearIndepOn ℂ c.vel (F : Set c.C)) (hcard : F.card = finrank ℂ W) :
    ∃ B : c.C → Set ℂ, (∀ P, IsOpen (B P) ∧ c.pt P ∈ B P ∧ B P ⊆ (chartAt ℂ P).target ∧
        ∀ z ∈ B P, c.lf P z - c.x (c.loc P z) ∈ Λ) ∧
      ∀ z : F → ℂ, (∀ i : F, z i ∈ B i) → ∀ i : F, s (c.lf i (z i) - (∑ j : F, c.lf j (z j) + κ)) = 0 := by
  classical
  set Φ : (F → ℂ) → W := fun z => ∑ j : F, c.lf j (z j) with hΦdef
  set p0 : F → ℂ := fun i => c.pt i with hp0
  set D : (F → ℂ) →L[ℂ] W :=
    ∑ i : F, (fderiv ℂ (c.lf i) (c.pt i)).comp (ContinuousLinearMap.proj i) with hDdef
  have hD : HasStrictFDerivAt Φ D p0 := by
    have := HasStrictFDerivAt.sum (u := Finset.univ) (A := fun (i : F) (z : F → ℂ) => c.lf i (z i))
      (x := p0) fun i _ => ((c.an i).hasStrictFDerivAt).comp p0 (hasStrictFDerivAt_apply i p0)
    convert this using 1
    ext z
    simp [hΦdef, Finset.sum_apply]
  have hfd : ∀ (i : F) (t : ℂ), fderiv ℂ (c.lf i) (c.pt i) t = t • c.vel i := fun i t => by
    rw [fderiv_eq_smul_deriv]
    rfl
  have hDapp : ∀ v, D v = ∑ i : F, v i • c.vel i := fun v => by
    simp [hDdef, hfd]
  have hli : LinearIndependent ℂ (fun i : F => c.vel i) := hF
  have hinj : Function.Injective D := by
    refine (injective_iff_map_eq_zero D).2 fun v hv => funext fun i => ?_
    rw [hDapp] at hv
    exact Fintype.linearIndependent_iff.1 hli v hv i
  have hfr : finrank ℂ (F → ℂ) = finrank ℂ W := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hcard]
  have hsurj : Function.Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (D : (F → ℂ) →ₗ[ℂ] W)) hfr).1 hinj
  set De : (F → ℂ) ≃L[ℂ] W :=
    (LinearEquiv.ofBijective (D : (F → ℂ) →ₗ[ℂ] W) ⟨hinj, hsurj⟩).toContinuousLinearEquiv with hDe
  have hDeD : (De : (F → ℂ) →L[ℂ] W) = D := by
    ext v
    rfl
  have hΦ : HasStrictFDerivAt Φ (De : (F → ℂ) →L[ℂ] W) p0 := hDeD ▸ hD
  set inv := HasStrictFDerivAt.localInverse Φ De p0 hΦ
  obtain ⟨δ, hδ, hΛδ⟩ := exists_norm_lt (Λ := Λ)
  have hG1 : {z | inv (Φ z) = z ∧ dist (Φ z) (Φ p0) < δ / 2} ∈ 𝓝 p0 :=
    hΦ.eventually_left_inverse.and (hD.continuousAt.eventually (ball_mem_nhds _ (half_pos hδ)))
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.mem_nhds_iff.1 hG1
  set N : c.C → Set ℂ := fun P => {z | c.lf P z - c.x (c.loc P z) ∈ Λ} ∩ (chartAt ℂ P).target with hN
  have hNn : ∀ P, N P ∈ 𝓝 (c.pt P) := fun P =>
    inter_mem ((Curve.curve_localLift_near c P).mono fun z hz => hz.1)
      ((chartAt ℂ P).open_target.mem_nhds (mem_chart_target ℂ P))
  set O : c.C → Set ℂ := fun P => ball (c.pt P) ε₁ ∩ N P with hO
  have hOn : ∀ P, O P ∈ 𝓝 (c.pt P) := fun P => inter_mem (ball_mem_nhds _ hε₁) (hNn P)
  have hZ1 : c.Zeros 1 s (c.sum F.val + κ) F.val := by
    have := Curve.Zeros.add h hZ (hκ e _ hZ)
    rwa [add_sub_cancel] at this
  obtain ⟨A, hA1, hA2, -⟩ := Curve.Zeros.track h hZ1 (T := F) (fun P => Iff.rfl) O hOn
  have hone : ∀ P ∈ F, (A P (c.sum F.val + κ)).card = 1 := by
    have heq := Curve.Zeros.unique hZ1 hA2.self_of_nhds.1
    have hsum : ∑ P ∈ F, (A P (c.sum F.val + κ)).card = F.card := by
      have := congrArg Multiset.card heq
      rw [Multiset.card_sum] at this
      simpa using this.symm
    have hpos : ∀ P ∈ F, 1 ≤ (A P (c.sum F.val + κ)).card := fun P hP =>
      Multiset.card_pos.2 (hA1 P hP).2
    by_contra hc
    push Not at hc
    obtain ⟨P, hP, hne⟩ := hc
    have hlt : ∑ P ∈ F, 1 < ∑ P ∈ F, (A P (c.sum F.val + κ)).card :=
      Finset.sum_lt_sum hpos ⟨P, hP, lt_of_le_of_ne (hpos P hP) (Ne.symm hne)⟩
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hlt
    omega
  have hΦp0 : Φ p0 + κ = c.sum F.val + κ := by
    congr 1
    simp only [hΦdef, hp0, Curve.sum]
    rw [← Finset.sum_eq_multiset_sum]
    exact Finset.sum_coe_sort F c.x
  have hcont : ContinuousAt (fun z => Φ z + κ) p0 := hD.continuousAt.add continuousAt_const
  have hA2' := hA2
  rw [← hΦp0] at hA2'
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.mem_nhds_iff.1 (hcont.eventually hA2')
  have hr : ∀ P, ∃ r > 0, ball (c.pt P) r ⊆ O P ∩ ball (c.pt P) ε₂ := fun P =>
    Metric.mem_nhds_iff.1 (inter_mem (hOn P) (ball_mem_nhds _ hε₂))
  choose r hr0 hrsub using hr
  refine ⟨fun P => ball (c.pt P) (r P), fun P => ⟨isOpen_ball, mem_ball_self (hr0 P),
    fun z hz => (hrsub P hz).1.2.2, fun z hz => (hrsub P hz).1.2.1⟩, ?_⟩
  intro z hz i
  have hz1 : z ∈ ball p0 ε₁ := by
    rw [ball_pi _ hε₁]
    exact fun j _ => (hrsub j (hz j)).1.1
  have hz2 : z ∈ ball p0 ε₂ := by
    rw [ball_pi _ hε₂]
    exact fun j _ => (hrsub j (hz j)).2
  obtain ⟨hZy, hAy⟩ := hball₂ hz2
  have hw : ∀ j : F, ∃ w, A j (Φ z + κ) = {w} := fun j =>
    Multiset.card_eq_one.1 (by rw [(hAy j j.2).1, hΦp0, hone j j.2])
  choose w hw using hw
  have hwO : ∀ j : F, w j ∈ O j := fun j =>
    (hAy j j.2).2 _ (by rw [hw j]; exact Multiset.mem_singleton_self _)
  have hw1 : w ∈ ball p0 ε₁ := by
    rw [ball_pi _ hε₁]
    exact fun j _ => (hwO j).1
  have hZy' : (∑ P ∈ F, (A P (Φ z + κ)).map (c.loc P)) = ∑ j : F, {c.loc j (w j)} := by
    rw [← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun j _ => by rw [hw j, Multiset.map_singleton]
  have hκy := hκ _ _ hZy
  rw [hZy', sum_finsetSum] at hκy
  have hlat : ∑ j : F, (c.lf j (w j) - c.x (c.loc j (w j))) ∈ Λ :=
    AddSubgroup.sum_mem _ fun j _ => (hwO j).2.1
  have hdiff : Φ w - Φ z ∈ Λ := by
    have := Λ.add_mem hκy hlat
    convert this using 1
    simp only [hΦdef, Curve.sum, Multiset.map_singleton, Multiset.sum_singleton, Finset.sum_sub_distrib]
    abel
  have hdist : ‖Φ w - Φ z‖ < δ := by
    have h1 := (hball₁ hw1).2
    have h2 := (hball₁ hz1).2
    calc ‖Φ w - Φ z‖ = dist (Φ w) (Φ z) := (dist_eq_norm _ _).symm
      _ ≤ dist (Φ w) (Φ p0) + dist (Φ z) (Φ p0) := dist_triangle_right _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add h1 h2
      _ = δ := add_halves δ
  have hΦeq : Φ w = Φ z := sub_eq_zero.1 (hΛδ _ hdiff hdist)
  have hwz : w = z :=
    calc w = inv (Φ w) := (hball₁ hw1).1.symm
      _ = inv (Φ z) := by rw [hΦeq]
      _ = z := (hball₁ hz1).1
  have hmem : c.loc i (z i) ∈ ∑ P ∈ F, (A P (Φ z + κ)).map (c.loc P) := by
    rw [hZy', ← hwz]
    exact Multiset.mem_sum.2 ⟨i, Finset.mem_univ _, Multiset.mem_singleton_self _⟩
  have hs := (Curve.Zeros.mem_iff h hZy _).1 hmem
  have hl : c.lf i (z i) - c.x (c.loc i (z i)) ∈ Λ := (hrsub i (hz i)).1.2.1
  rw [← Level.zero_add_iff h hl] at hs
  convert hs using 2
  abel

end ThetaVanishingOnSums

open ThetaVanishingOnSums in
theorem riemannVanishingLemmas_holds : RiemannVanishingLemmasOf := by
  intro _
  refine ⟨?_⟩
  intro W _ _ _ Λ _ c s κ h hm hκ T hT
  classical
  by_contra hne
  have hmin : c.MinimalIn ⊤ := (Curve.minimal_iff c).1 hm
  obtain ⟨-, hdense, hind⟩ := Curve.simple W Λ c ⊤ s ∅ h hmin
  obtain ⟨e, Z, hZ, hnd, -⟩ := hdense.nonempty
  set F : Finset c.C := ⟨Z, hnd⟩
  have hZF : c.Zeros 1 s e F.val := hZ
  have hcard : F.card = finrank ℂ W := by
    have h1 := Curve.Zeros.card h hZF
    rw [Curve.MinimalIn.deg hmin, finrank_top] at h1
    exact_mod_cast (by simpa using h1 : (F.card : ℂ) = finrank ℂ W)
  obtain ⟨B, hB, hvan⟩ := local_vanish h hκ hZF (hind e F hZF) hcard
  have hne0 : F.Nonempty := by
    rw [← Finset.card_pos, hcard, ← hT]
    exact Nat.succ_pos _
  obtain ⟨P₀, hP₀⟩ := hne0
  set i₀ : F := ⟨P₀, hP₀⟩
  have hcardι : Fintype.card {i : F // i ≠ i₀} = T.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_coe, hcard, ← hT]
    rfl
  set eqv := Fintype.equivFinOfCardEq hcardι
  set q : Fin T.card → c.C := fun j => ((eqv.symm j : F) : c.C)
  have hfin : ∀ a : W, {P | a + -c.x P ∈ {w : W | s w = 0}}.Finite ∨
      ∀ P, a + -c.x P ∈ {w : W | s w = 0} := by
    intro a
    simpa [← sub_eq_add_neg] using (Curve.finite_or_all h a).2
  have hO : ∀ j, ¬(c.loc (q j) '' B (q j)).Countable := fun j =>
    not_countable_loc_image c.toSurf (q j) (hB _).1 (hB _).2.1 (hB _).2.2.1
  have ha : ∀ _ : Unit, ∃ y ∈ sums (fun P => -c.x P) T.card, -κ + y ∉ {w : W | s w = 0} := by
    intro _
    refine ⟨-c.sum T, ⟨T, rfl, Multiset.sum_map_neg⟩, ?_⟩
    intro hy
    apply hne
    have : -(c.sum T + κ) = -κ + -c.sum T := by abel
    rw [this]
    exact hy
  obtain ⟨Pt, -, hPtO, hPt⟩ := avoid (ι := Unit) (fun P => -c.x P) {w : W | s w = 0} hfin T.card
    (fun j => c.loc (q j) '' B (q j)) hO (fun _ => -κ) ha
  choose zz hzzB hzz using hPtO
  let z : F → ℂ := fun i => if hi : i = i₀ then c.pt (i : c.C) else zz (eqv ⟨i, hi⟩)
  have hzq : ∀ j, z (eqv.symm j) = zz j := by
    intro j
    have hj : (eqv.symm j : F) ≠ i₀ := (eqv.symm j).2
    simp only [z, hj, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
  have hz : ∀ i : F, z i ∈ B i := by
    intro i
    by_cases hi : i = i₀
    · simp only [z, hi, ↓reduceDIte]
      exact (hB _).2.1
    · have := hzzB (eqv ⟨i, hi⟩)
      simp only [q, Equiv.symm_apply_apply] at this
      simpa only [z, hi, ↓reduceDIte] using this
  have hv := hvan z hz i₀
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i₀, ← eqv.symm.sum_comp] at hv
  simp only [hzq] at hv
  have hlat : ∀ j, c.lf (q j) (zz j) - c.x (Pt j) ∈ Λ := by
    intro j
    rw [← hzz j]
    exact (hB _).2.2.2 _ (hzzB j)
  have hL : ∑ j, (c.lf (q j) (zz j) - c.x (Pt j)) ∈ Λ := Λ.sum_mem fun j _ => hlat j
  have hkey : c.lf (↑i₀) (z i₀) - (c.lf (↑i₀) (z i₀) + ∑ j, c.lf (q j) (zz j) + κ) =
      (-κ + ∑ j, -c.x (Pt j)) + -∑ j, (c.lf (q j) (zz j) - c.x (Pt j)) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    abel
  rw [hkey, Level.zero_add_iff h (Λ.neg_mem hL)] at hv
  exact hPt () hv

end AbcNumberFields.Torelli
