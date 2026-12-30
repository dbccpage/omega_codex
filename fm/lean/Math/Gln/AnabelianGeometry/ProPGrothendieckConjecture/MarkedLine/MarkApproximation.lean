import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.LengthFiltration

noncomputable section
namespace ProPGrothendieck.MarkedLine
open NoncommPowerSeries
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] {n : ℕ} (μ : Q →* NoncommPowerSeries p n) (x : Fin n → Q) (o : Fin n)
def movesMarksAgreeingBelow (j : ℕ) (c : Q → Q) (v : Fin n → Q) : Prop := (∀ i, c (x i) = v i * x i * (v i)⁻¹) ∧ ∀ i, (v o)⁻¹ * v i ∈ lengthFiltration₂ μ (j + 2)
variable {x o} [TopologicalSpace Q] [IsTopologicalGroup Q] {μ : Fin n → Q →* NoncommPowerSeries p n} (h : IsMagnusEmbeddingFamily p x μ)
include h
omit [IsTopologicalGroup Q] in
theorem mem_lengthFiltration_two_iff_lf (g : ∀ j k, ∃! l, IsMarkDifferenceCharacter p x j k l) {a : Q} : a ∈ lengthFiltration₂ (μ o) 2 ↔ ∀ j k l, IsMarkDifferenceCharacter p x j k l → l a = 1 := by
  choose L hL e using (h o).2.2.2.2.2.1
  rw [mem_lengthFiltration_two_iff (h o).2.2.1]
  refine ⟨fun t j k l hl => ?_, fun t i => by rw [e, t _ _ _ (hL i)]; rfl⟩
  have : IsMarkDifferenceCharacter p x j k (L j / L k) := ⟨(hL j).1.div' (hL k).1, fun m => by simp [(hL j).2, (hL k).2]⟩
  rw [(g j k).unique hl this]
  exact Multiplicative.toAdd.injective (by simp [← e, t])
omit [IsTopologicalGroup Q] in
theorem movesMarksAgreeingBelow_unique (h3 : 3 ≤ n) (g : ∀ j k, ∃! l, IsMarkDifferenceCharacter p x j k l) (cz : ∀ i z, z * x i = x i * z → ∃ t, IsPadicPower₅ p (x i) t z)
    {c v w} (a : movesMarksAgreeingBelow (μ o) x o 0 c v) (b : movesMarksAgreeingBelow (μ o) x o 0 c w) : v = w := by
  choose t ht using fun i => cz i ((w i)⁻¹ * v i) (by
    have := (a.1 i).symm.trans (b.1 i)
    calc _ = (w i)⁻¹ * (v i * x i * (v i)⁻¹) * v i := by group
      _ = _ := by rw [this]; group)
  funext i
  obtain ⟨k, m, ki, mi, km⟩ : ∃ k m, k ≠ i ∧ i ≠ m ∧ k ≠ m := by
    obtain ⟨k, hk, m, hm, e⟩ := Finset.one_lt_card.1 (show 1 < (Finset.univ.erase i).card by simp; omega)
    exact ⟨k, m, Finset.ne_of_mem_erase hk, (Finset.ne_of_mem_erase hm).symm, e⟩
  obtain ⟨l, hl⟩ := (g i m).exists
  have e : ∀ j, t j * (l (x j)).toAdd = (l (v o)).toAdd - (l (w o)).toAdd := fun j => by
    have e1 := congrArg Multiplicative.toAdd ((mem_lengthFiltration_two_iff_lf h g).1 (a.2 j) _ _ l hl)
    have e2 := congrArg Multiplicative.toAdd ((mem_lengthFiltration_two_iff_lf h g).1 (b.2 j) _ _ l hl)
    have := toAdd_eq_mul_of_pz (pz_map_continuous l hl.1 (ht j))
    simp only [map_mul, map_inv, toAdd_mul, toAdd_inv, toAdd_one] at e1 e2 this
    linear_combination e1 - e2 - this
  have t0 : t i = 0 := by simpa [hl.2, ki, mi, km] using (e i).trans (e k).symm
  obtain ⟨f, -, -, f0⟩ := ht i
  rw [t0, ofAdd_zero, map_one, eq_comm, inv_mul_eq_one] at f0
  exact f0.symm
theorem map_eq_conj_mod_lengthFiltration (gn : (Subgroup.closure (Set.range x)).topologicalClosure = ⊤) {j} {c : MulAut Q} (hc : Continuous c) {v} (a : movesMarksAgreeingBelow (μ o) x o j c v) (y : Q) :
    (c y : Q ⧸ lengthFiltration₂ (μ o) (j + 3)) = v o * y * (v o : Q ⧸ lengthFiltration₂ (μ o) (j + 3))⁻¹ := by
  have := isClosed_lengthFiltration (j := j + 3) (h o).1
  let π := QuotientGroup.mk' (lengthFiltration₂ (μ o) (j + 3))
  have : ⊤ ≤ (π.comp c.toMonoidHom).eqLocus (π.comp (MulAut.conj (v o)).toMonoidHom) := by
    rw [← gn]
    refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_) (isClosed_eq (QuotientGroup.continuous_mk.comp hc)
      (QuotientGroup.continuous_mk.comp ((continuous_const.mul continuous_id).mul continuous_const)))
    rintro _ ⟨i, rfl⟩
    have := lengthFiltration_central_in_quotient (h o).2.2.1 (a.2 i) (x i)
    change π (c (x i)) = π (v o * x i * (v o)⁻¹)
    change π _ * π _ * (π _)⁻¹ = π _ at this
    simp only [a.1, map_mul, map_inv] at this ⊢
    calc _ = π (v o) * ((π (v o))⁻¹ * π (v i)) * π (x i) * (π (v i))⁻¹ := by group
      _ = _ := by rw [← this]; group
  exact this (Subgroup.mem_top y)
theorem coeff_mark_difference_eq_pow_mul (gn : (Subgroup.closure (Set.range x)).topologicalClosure = ⊤) (gp : ∀ (y : Q) u, ∃! w, IsPadicPower₅ p y u w) {j} {c d : MulAut Q} (hc : Continuous c) {v a b}
    (r : movesMarksAgreeingBelow (μ o) x o j c v) (s : PreservesMarks p x d a) (s' : PreservesMarks p x d⁻¹ b) : ∃ v', movesMarksAgreeingBelow (μ o) x o j (d * c * d⁻¹ :) v' ∧ ∀ i, ∀ w : List (Fin n), w.length = j + 2 →
      (μ o ((v' o)⁻¹ * v' i) - 1 : NoncommPowerSeries p n) w = a ^ (j + 2) * (μ o ((v o)⁻¹ * v i) - 1 : NoncommPowerSeries p n) w := by
  obtain ⟨-, u, hu⟩ := s'
  let z := fun i => c (u i) * v i * (u i)⁻¹
  have e : ∀ i, (z i : Q ⧸ lengthFiltration₂ (μ o) (j + 3)) = v i := fun i => by
    have := lengthFiltration_central_in_quotient (h o).2.2.1 (r.2 i) (u i)
    simp only [z, QuotientGroup.mk_mul, QuotientGroup.mk_inv, map_eq_conj_mod_lengthFiltration h gn hc r] at this ⊢
    conv_rhs => rw [← mul_inv_cancel_left (v o : Q ⧸ lengthFiltration₂ (μ o) (j + 3)) (v i), ← this]
    group
  have e' : ∀ i, (((z o)⁻¹ * z i :) : Q ⧸ lengthFiltration₂ (μ o) (j + 3)) = ((v o)⁻¹ * v i :) := fun i => by simp [e]
  have m : ∀ i, (z o)⁻¹ * z i ∈ lengthFiltration₂ (μ o) (j + 2) := fun i => by
    simpa [mul_assoc] using mul_mem (r.2 i) (lengthFiltration_antitone₂ (Nat.le_succ _) (QuotientGroup.eq.1 (e' i).symm))
  refine ⟨fun i => d (z i), ⟨fun i => ?_, fun i => ?_⟩, fun i w hw => ?_⟩
  · have p1 := pz_map_continuous c.toMonoidHom hc (hu i)
    have p2 := pz_map_continuous (MulAut.conj (v i)).toMonoidHom ((continuous_const.mul continuous_id).mul continuous_const) (hu i)
    have := (gp _ _).unique p1 (by simpa [r.1] using p2)
    apply d.symm.injective
    simp only [z, map_mul, map_inv, MulEquiv.coe_toMonoidHom, MulAut.mul_apply, MulEquiv.symm_apply_apply, MulAut.inv_def] at this ⊢
    calc _ = c (u i) * ((c (u i))⁻¹ * c (d.symm (x i)) * c (u i)) * (c (u i))⁻¹ := by group
      _ = _ := by rw [this]; group
  · simpa using (mem_lengthFiltration_and_coeff_eq_pow_mul h o s (m i)).1
  · rw [← map_inv, ← map_mul, (mem_lengthFiltration_and_coeff_eq_pow_mul h o s (m i)).2 w hw, coeff_sub_one_eq_of_mk_lengthFiltration_eq (e' i) hw]
end
theorem automorphismWeightFiltration_of_magnusEmbeddingsExist : PW → MarksGenerate → NoncommPowerSeriesSubstitution → MagnusEmbeddingsExist → MarkCentralizersAndCentre → M1 → G1 → AutomorphismWeightFiltration := by
  intro _ gn _ ma cz m1 g1 p _ Q _ _ _ _ _ _ n x mk hP
  obtain ⟨μ, h⟩ := ma p Q n x mk hP
  obtain ⟨gp, gl, -, gm, -, gk⟩ := g1 p Q n x mk hP
  have gn := (gn p Q n x mk hP).1
  let o : Fin n := ⟨0, by have := mk.1; omega⟩
  let R := movesMarksAgreeingBelow (μ o) x o
  have h1 := (h o).2.2.1
  have st : ∀ {j} {c : MulAut Q} {v}, R j c v → ConjugatesMarksToPowers p x c 1 v := fun r i => (pz_one_iff_eq gp).2 (by rw [r.1]; group)
  have dn : ∀ {j c v}, R j c v → R 0 c v := fun r => ⟨r.1, fun i => lengthFiltration_antitone₂ (by omega) (r.2 i)⟩
  let V := fun c : Q → Q => Classical.epsilon (R 0 c)
  have eV : ∀ {j c v}, R j c v → V c = v := fun r => movesMarksAgreeingBelow_unique h mk.1 gl (fun i z => (cz p Q n x mk hP).1 i 1 _ z one_ne_zero ((pz_one_iff_eq gp).2 rfl))
    (Classical.epsilon_spec ⟨_, dn r⟩) (dn r)
  have mul : ∀ {j} {c d : MulAut Q} {v w}, Continuous c → R j c v → R j d w → R j (c * d :) (fun i => c (w i) * v i) ∧ ∀ i, ∀ u : List (Fin n), u.length = j + 2 →
      (μ o ((c (w o) * v o)⁻¹ * (c (w i) * v i)) - 1 : NoncommPowerSeries p n) u = (μ o ((v o)⁻¹ * v i) - 1 : NoncommPowerSeries p n) u + (μ o ((w o)⁻¹ * w i) - 1 : NoncommPowerSeries p n) u := by
    intro j c d v w hc a b
    have e : ∀ i, (c (w o) * v o)⁻¹ * (c (w i) * v i) = (v o)⁻¹ * c ((w o)⁻¹ * w i) * (v o)⁻¹⁻¹ * ((v o)⁻¹ * v i) := fun i => by simp [mul_assoc]
    have s := fun i => mem_lengthFiltration_and_coeff_eq_pow_mul h o ⟨hc, _, st a⟩ (b.2 i)
    have m := fun i => lengthFiltration_normal.conj_mem _ (s i).1 (v o)⁻¹
    refine ⟨⟨fun i => by simp [a.1, b.1, mul_assoc], fun i => by rw [e]; exact mul_mem (m i) (a.2 i)⟩, fun i u hu => ?_⟩
    rw [e, coeff_mul_sub_one_eq_add_of_length (m i) (a.2 i) hu, coeff_sub_one_eq_of_mk_lengthFiltration_eq (lengthFiltration_central_in_quotient h1 (s i).1 ((v o)⁻¹ :)) hu, (s i).2 u hu, one_pow, one_mul, add_comm]
  let O : ℕ → Subgroup (MulAut Q) := fun j =>
    { carrier := {c | Continuous c ∧ ∃ v, R j c v}
      one_mem' := ⟨continuous_id, 1, fun i => by simp, fun i => by simp⟩
      mul_mem' := fun ⟨hc, _, a⟩ ⟨hd, _, b⟩ => ⟨hc.comp hd, _, (mul hc a b).1⟩
      inv_mem' := fun {c} ⟨hc, v, a⟩ => by
        obtain ⟨-, b, -, s⟩ := gm c c 1 1 ⟨hc, _, st a⟩ ⟨hc, _, st a⟩
        refine ⟨s.1, fun i => c⁻¹ (v i)⁻¹, fun i => c.injective (by simp [a.1, mul_assoc]), fun i => ?_⟩
        simpa [mul_assoc] using (mem_lengthFiltration_and_coeff_eq_pow_mul h o s (lengthFiltration_normal.conj_mem _ (inv_mem (a.2 i)) (v i))).1 }
  refine ⟨O, Fin n × List (Fin n), fun j w c => if w.2.length = j + 2 then (μ o ((V c o)⁻¹ * V c w.1) - 1 : NoncommPowerSeries p n) w.2 else 0, fun c => ⟨?_, ?_⟩, fun c => ⟨fun t => ?_, ?_⟩,
    fun j => ⟨fun c => ⟨?_, ?_⟩, ?_, fun w => ⟨?_, fun T _ c hc ct => ?_⟩⟩⟩
  · rintro ⟨hc, v, a⟩
    refine ⟨⟨hc, _, st a⟩, fun i i' j k f => ?_⟩
    obtain ⟨l, hl⟩ := (gl j k).exists
    have e := fun i => (mem_lengthFiltration_two_iff_lf h gl).1 (a.2 i) _ _ l hl
    simp only [map_mul, map_inv, inv_mul_eq_one] at e
    rw [(gk _ _ _ _ f).1 c 1 v l (st a) hl, ← e i, ← e i', sub_self]
  · rintro ⟨s, f⟩
    obtain ⟨q, u, a, b⟩ := m1 p Q n x mk hP c s f
    refine ⟨s.1, fun i => q⁻¹ * u i, fun i => ?_, fun i => ?_⟩
    · conv_rhs => rw [← (pz_one_iff_eq gp).1 (a i)]
      simp [mul_assoc]
    · simpa [mul_assoc] using mul_mem (inv_mem ((mem_lengthFiltration_two_iff_lf h gl).2 (b o))) ((mem_lengthFiltration_two_iff_lf (o := o) h gl).2 (b i))
  · refine ⟨V c o, fun y => (h o).2.1 (sub_eq_zero.1 (J_inf fun j => ?_))⟩
    obtain ⟨hc, v, a⟩ := t j
    rw [eV a]
    exact J_mono (by omega) (sub_mem_lengthIdeal_of_mk_eq (map_eq_conj_mod_lengthFiltration h gn hc a y).symm)
  · rintro ⟨q, e⟩ j
    exact ⟨by rw [funext e]; fun_prop, fun _ => q, fun i => e _, fun i => by simp⟩
  · rintro ⟨hc, v, a⟩
    refine ⟨⟨hc, v, a.1, fun i => (mem_lengthFiltration_succ_iff.1 (a.2 i)).1⟩, fun w => ite_eq_right_iff.2 fun e => ?_⟩
    rw [eV a]; exact (mem_lengthFiltration_succ_iff.1 (a.2 _)).2 _ e
  · rintro ⟨⟨hc, v, a⟩, f⟩
    exact ⟨hc, v, a.1, fun i => mem_lengthFiltration_succ_iff.2 ⟨a.2 i, fun w e => eV a ▸ ite_eq_right_iff.1 (f (i, w)) e⟩⟩
  · rintro c ⟨hc, v, r⟩ d a s
    obtain ⟨-, b, -, s'⟩ := gm d d a a s s
    obtain ⟨v', r', e⟩ := coeff_mark_difference_eq_pow_mul h gn gp hc r s s'
    refine ⟨⟨(s.1.comp hc).comp s'.1, v', r'⟩, fun w => ?_⟩
    simp only [eV r, eV r']
    split_ifs with t
    exacts [e _ _ t, (mul_zero _).symm]
  · rintro c ⟨hc, v, a⟩ d ⟨-, v', b⟩
    simp only [eV a, eV b, eV (mul hc a b).1]
    split_ifs with t
    exacts [(mul hc a b).2 _ _ t, (add_zero _).symm]
  · have cv : Continuous fun t => V (c t) := continuous_iff_isClosed.2 fun C hC => by
      have cl : IsClosed {z : T × (Fin n → Q) | z.2 ∈ C ∧ R 0 (c z.1) z.2} := by
        simp only [R, movesMarksAgreeingBelow, Set.ofPred_and, Set.ofPred_forall]
        exact (hC.preimage continuous_snd).inter ((isClosed_iInter fun i => isClosed_eq ((ct _).comp continuous_fst) (by fun_prop)).inter
          (isClosed_iInter fun i => (isClosed_lengthFiltration (h o).1).preimage (f := fun z : T × (Fin n → Q) => (z.2 o)⁻¹ * z.2 i) (by fun_prop)))
      convert isClosedMap_fst_of_compactSpace _ cl using 1
      ext t
      obtain ⟨-, v, a⟩ := hc t
      exact ⟨fun m => ⟨(t, v), ⟨eV a ▸ m, dn a⟩, rfl⟩, by rintro ⟨z, ⟨m, r⟩, rfl⟩; rwa [Set.mem_preimage, eV r]⟩
    beta_reduce
    split_ifs
    exacts [(continuous_noncommSeries_apply _).comp (((h o).1.comp (((continuous_apply o).comp cv).inv.mul ((continuous_apply w.1).comp cv))).sub continuous_const), continuous_const]
end ProPGrothendieck.MarkedLine
