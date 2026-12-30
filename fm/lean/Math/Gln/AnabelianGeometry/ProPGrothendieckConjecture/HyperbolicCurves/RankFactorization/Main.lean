import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.UnramifiedMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.AffineCocycle

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.J
open scoped Pointwise Matrix
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {A A' : Subgroup Q} {l m : Q → ℂ_[p]}
theorem trivial_cocycle_mono (h : A' ≤ A) (z : NodalCurveWithGroup.IsCharacterCocyclePair A 1 l) : NodalCurveWithGroup.IsCharacterCocyclePair A' 1 l :=
  ⟨z.1.mono h, z.2.1.mono h, z.2.2.1, fun a ha b hb => z.2.2.2 a (h ha) b (h hb)⟩
theorem trivial_cocycle_map_mul (z : NodalCurveWithGroup.IsCharacterCocyclePair A 1 l) {a b : Q} (ha : a ∈ A) (hb : b ∈ A) : l (a * b) = l a + l b := by
  simpa using (z.2.2.2 a ha b hb).2
theorem trivial_cocycle_map_one (z : NodalCurveWithGroup.IsCharacterCocyclePair A 1 l) : l 1 = 0 := by
  simpa using trivial_cocycle_map_mul z A.one_mem A.one_mem
theorem trivial_cocycle_map_pow (z : NodalCurveWithGroup.IsCharacterCocyclePair A 1 l) {a : Q} (ha : a ∈ A) (k : ℕ) : l (a ^ k) = k * l a := by
  induction k with
  | zero => simp [trivial_cocycle_map_one z]
  | succ k ih => rw [pow_succ, trivial_cocycle_map_mul z (A.pow_mem ha k) ha, ih]; push_cast; ring
theorem trivial_cocycle_smul_add_smul (z : NodalCurveWithGroup.IsCharacterCocyclePair A 1 l) (z' : NodalCurveWithGroup.IsCharacterCocyclePair A 1 m) (r s : ℂ_[p]) : NodalCurveWithGroup.IsCharacterCocyclePair A 1 (r • l + s • m) :=
  ⟨z.1, (z.2.1.const_smul r).add (z'.2.1.const_smul s), rfl, fun a ha b hb => ⟨by simp, by
    simp only [Pi.add_apply, Pi.smul_apply, trivial_cocycle_map_mul z ha hb, trivial_cocycle_map_mul z' ha hb, Pi.one_apply, smul_eq_mul]; ring⟩⟩
theorem trivial_cocycle_comp_conj [IsTopologicalGroup Q] [n : A.Normal] (z : NodalCurveWithGroup.IsCharacterCocyclePair A 1 l) (u : Q) : NodalCurveWithGroup.IsCharacterCocyclePair A 1 fun x => l (u⁻¹ * x * u) :=
  ⟨z.1, z.2.1.comp (by fun_prop) fun x hx => n.conj_mem' x hx u, rfl, fun a ha b hb => ⟨by simp, by
    rw [Pi.one_apply, one_mul, ← trivial_cocycle_map_mul z (n.conj_mem' a ha u) (n.conj_mem' b hb u)]; congr 1; group⟩⟩
theorem character_conj_eq₂ {ψ c : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair A ψ c) {o w : Q} (ho : o ∈ A) (hw : w ∈ A) : ψ (o * w * o⁻¹) = ψ w := by
  have h := (z.2.2.2 o ho o⁻¹ (A.inv_mem ho)).1
  rw [mul_inv_cancel, z.2.2.1] at h
  rw [(z.2.2.2 _ (A.mul_mem ho hw) _ (A.inv_mem ho)).1, (z.2.2.2 _ ho _ hw).1, mul_right_comm, ← h, one_mul]
end
theorem isUnramifiedContinuousMap_map_pow {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t B J} {Q : Type} [Group Q] [TopologicalSpace Q] {π : X.Au → Q} (mp : IsUnramifiedContinuousMap X t B J π)
    {s} (hs : s ∈ J) (k : ℕ) : π (s ^ k) = π s ^ k := by
  induction k with
  | zero => simpa using mp.mul 1 J.one_mem 1 J.one_mem
  | succ k ih => rw [pow_succ, mp.mul _ (J.pow_mem hs k) _ hs, ih, pow_succ]
theorem rankFactor_key (co : RestrictionCompositionFormRules) (zz : InfiniteZerosVanishing) (vg : LayerElementsStatement) (gr : ElementsSeenByOpenHoms) (d1 : D1) {p : ℕ} [Fact p.Prime] [Algebra SeriesGrowthTranscendence.Ab ℂ_[p]] {X : ClosedCurveField p} {t B J} {Y : ClosedProPSurfaceGroup p}
    (S : NodalCurveWithGroup p Y.Q Y.g) {π : X.Au → Y.Q} (mp : IsUnramifiedContinuousMap X t B J π) {n} (y : Fin n → Y.Q) (hy : ∀ i, y i ≠ 1)
    (na : ∃ s ∈ J, ∃ s' ∈ J, π s * π s' ≠ π s' * π s) (nr : ¬ R3 X t B π y) (N₀ : OpenSubgroup Y.Q) :
    ∃ (O : OpenSubgroup Y.Q) (c : Y.Q), O ≤ N₀ ∧ (c = 1 ∨ 0 < n) ∧ ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l → l c = 0 → CocycleForm X t B π 1 l = 0 := by
  classical
  obtain ⟨s, hs, s', hs', ne⟩ := na
  obtain ⟨O₁, l₁, m₁, ha, hb, zl, zm, dt⟩ := (gr p Y _ _).2 ne
  choose U L yU zL Ly using fun i => (gr p Y (y i) 1).1 (hy i)
  obtain ⟨N, hN⟩ := d1 p X Y.odd t B J Y.Q π mp n y nr
  obtain ⟨O, hO⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (U := ((N₀ ⊓ N ⊓ O₁ ⊓ Finset.univ.inf U : OpenSubgroup Y.Q) : Set Y.Q)) (OpenSubgroup.isOpen _) (one_mem _)
  have le : O.toOpenSubgroup ≤ N₀ ⊓ N ⊓ O₁ ⊓ Finset.univ.inf U := hO
  simp only [le_inf_iff, Finset.le_inf_iff] at le
  obtain ⟨⟨⟨l0, lN⟩, l1⟩, lU⟩ := le
  haveI nO : O.toSubgroup.Normal := O.isNormal'
  haveI : Finite (Y.Q ⧸ O.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ O.isOpen'
  set K := O.toSubgroup.index
  have K0 : (K : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 Subgroup.index_ne_zero_of_finite
  have pw : ∀ x, x ^ K ∈ O.toSubgroup := fun x => Subgroup.pow_index_mem _ x
  let w : Option (Fin n × (Y.Q ⧸ O.toSubgroup)) → Y.Q := fun j => j.elim 1 fun j => j.2.out * y j.1 ^ K * j.2.out⁻¹
  obtain ⟨⟨J', hJ', -, mq⟩, C⟩ := co p X Y.odd t B J Y.Q π mp O.toOpenSubgroup
  have mp' : IsUnramifiedContinuousMap X t B J' π := mq Y.Q id continuousOn_id fun _ _ _ _ => rfl
  obtain ⟨h, x, hx⟩ := (systemsCocyclesSecondHomology_holds p Y O.toSubgroup).1 O.isOpen'
  have st : ∀ r ∈ J, (∃ l, NodalCurveWithGroup.IsCharacterCocyclePair (p := p) O.toSubgroup 1 l ∧ l (π r ^ K) ≠ 0) → ∀ V,
      (∃ j, ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l → l (w j) = 0 → CocycleForm X t B π 1 l V = 0) ∨
      ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l → (CocycleForm X t B π 1 l V = 0 ↔ l (π r ^ K) = 0) := fun r hr hl V => by
    let q : Option (Fin n × (Y.Q ⧸ O.toSubgroup)) → Y.Q := fun j => j.elim (π r ^ K) fun j => w j
    obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin (Option (Fin n × (Y.Q ⧸ O.toSubgroup)))
    have := vg p X t B J' Y S π mp' O h x hx (fun u hu => ((hJ' u).1 hu).2) k (q ∘ e.symm) (fun j => ?_) (fun ψ c m z hm hq => ?_) V
    · rcases this with h0 | ⟨j, hj⟩
      · exact .inl ⟨none, fun l z _ => h0 l z⟩
      · rw [Function.comp] at hj
        generalize e.symm j = i at hj
        rcases i with _ | i
        · exact .inr hj
        · exact .inl ⟨i, fun l z => (hj l z).2⟩
    · rw [Function.comp]
      generalize e.symm j = i
      rcases i with _ | ⟨i, u⟩
      · exact ⟨pw _, hl⟩
      · refine ⟨nO.conj_mem _ (pw _) _, _, trivial_cocycle_comp_conj (trivial_cocycle_mono (lU i (Finset.mem_univ i)) (zL i)) u.out, ?_⟩
        have : u.out⁻¹ * (u.out * y i ^ K * u.out⁻¹) * u.out = y i ^ K := by group
        show L i (u.out⁻¹ * (u.out * y i ^ K * u.out⁻¹) * u.out) ≠ 0
        rw [this, trivial_cocycle_map_pow (zL i) (yU i)]
        exact mul_ne_zero K0 (Ly i)
    · have hq' : ∀ j, ψ (q j) ≠ 1 := fun j => by simpa using hq (e j)
      refine hN O lN ψ c m z hm ⟨r ^ K, J.pow_mem hr K, ?_⟩ fun i u => ⟨K, nO.conj_mem _ (pw _) _, ?_⟩
      · rw [isUnramifiedContinuousMap_map_pow mp hr]; exact ⟨pw _, hq' none⟩
      · obtain ⟨o, ho⟩ := QuotientGroup.mk_out_eq_mul O.toSubgroup u
        have h1 := hq' (some (i, (u : Y.Q ⧸ O.toSubgroup)))
        have h2 : q (some (i, (u : Y.Q ⧸ O.toSubgroup))) = (u * o * u⁻¹) * (u * y i ^ K * u⁻¹) * (u * o * u⁻¹)⁻¹ := by
          show _ * y i ^ K * _ = _
          rw [ho]; group
        rwa [h2, character_conj_eq₂ z (nO.conj_mem _ o.2 _) (nO.conj_mem _ (pw _) _)] at h1
  have z1 := trivial_cocycle_smul_add_smul zl zm (m₁ (π s)) (-l₁ (π s))
  have z2 := trivial_cocycle_smul_add_smul zl zm (m₁ (π s')) (-l₁ (π s'))
  have e1 : (m₁ (π s) • l₁ + -l₁ (π s) • m₁) (π s' ^ K) ≠ 0 := by
    rw [trivial_cocycle_map_pow z1 hb]
    refine mul_ne_zero K0 fun h => dt ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    linear_combination -h
  have e2 : (m₁ (π s') • l₁ + -l₁ (π s') • m₁) (π s ^ K) ≠ 0 := by
    rw [trivial_cocycle_map_pow z2 ha]
    refine mul_ne_zero K0 fun h => dt ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    linear_combination h
  have al : ∀ V, ∃ j, ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l → l (w j) = 0 → CocycleForm X t B π 1 l V = 0 := fun V => by
    rcases st s hs ⟨_, trivial_cocycle_mono l1 z2, e2⟩ V with h1 | h1
    · exact h1
    rcases st s' hs' ⟨_, trivial_cocycle_mono l1 z1, e1⟩ V with h2 | h2
    · exact h2
    refine (e1 ((h2 _ (trivial_cocycle_mono l1 z1)).1 ((h1 _ (trivial_cocycle_mono l1 z1)).2 ?_))).elim
    rw [trivial_cocycle_map_pow z1 ha]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨zr, iz, -⟩ := zz p X Y.odd t B mp.rc.1 mp.rc.2.1
  obtain ⟨j, hj⟩ : ∃ j, InfinitelyManyParameterValues X t B fun V => ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l → l (w j) = 0 → CocycleForm X t B π 1 l V = 0 := by
    by_contra hc
    simp only [not_exists, InfinitelyManyParameterValues, Set.not_infinite] at hc
    refine iz ((Set.finite_iUnion hc).subset ?_)
    rintro z ⟨V, -, hV⟩
    obtain ⟨j, hj⟩ := al V
    exact Set.mem_iUnion.2 ⟨j, V, hj, hV⟩
  refine ⟨O.toOpenSubgroup, w j, l0, ?_, fun l z hl => zr _ ((C 1 l z).2.2.1 rfl) (Set.Infinite.mono ?_ hj)⟩
  · rcases j with _ | j
    · exact .inl rfl
    · exact .inr j.1.pos
  · rintro _ ⟨V, hV, e⟩
    exact ⟨V, hV l z hl, e⟩
theorem aux_statement_of_hypotheses (co : ProPGrothendieck.HyperbolicCurves.RestrictionCompositionFormRules) (zz : ProPGrothendieck.HyperbolicCurves.InfiniteZerosVanishing) (vg : ProPGrothendieck.HyperbolicCurves.LayerElementsStatement) (gr : ProPGrothendieck.HyperbolicCurves.ElementsSeenByOpenHoms) (d1 : ProPGrothendieck.HyperbolicCurves.D1) : ProPGrothendieck.HyperbolicCurves.DD := by
  intro p _ _ X t B J Y S π mp n y hy na ⟨O₀, l₀, z₀, h₀⟩
  by_contra nr
  have n0 : ¬ R3 X t B π (Fin.elim0 : Fin 0 → Y.Q) := by
    rintro ⟨O', l, ul, li⟩
    obtain ⟨O, c, le, -, hc⟩ := rankFactor_key co zz vg gr d1 S mp y hy na nr O'.toOpenSubgroup
    have z := fun i => trivial_cocycle_mono (A' := O.toSubgroup) le (ul i).1
    have c0 : l 0 c ≠ 0 := fun h => li.ne_zero 0 (hc _ (z 0) h)
    have h1 := hc _ (trivial_cocycle_smul_add_smul (z 0) (z 1) (-(l 1 c / l 0 c)) 1) (by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp; ring)
    rw [one_smul, ((co p X Y.odd t B J Y.Q π mp O).2 1 _ (z 0)).2.1 _ _ (z 1)] at h1
    have := Fintype.linearIndependent_iff.1 li ![-(l 1 c / l 0 c), 1, 0] (by simpa [Fin.sum_univ_three] using h1) 1
    simp at this
  obtain ⟨O, c, le, rfl | h, hc⟩ := rankFactor_key co zz vg gr d1 S mp Fin.elim0 (fun i => i.elim0) na n0 O₀
  · exact h₀ (hc _ (trivial_cocycle_mono le z₀) (trivial_cocycle_map_one z₀))
  · exact h.false
end ProPGrothendieck.HyperbolicCurves
