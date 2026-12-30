import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Symbols.ModuleStructure
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Symbols.WiebeDescent
noncomputable section
open Filter Topology
open scoped Matrix
namespace ArtinSoluble.C.Rec.Symb
open Disc
variable {p : ℕ} [hp : Fact p.Prime] {ι κ X Y : Type} {R : Subring ℂ_[p]} [Fintype ι] [Fintype κ]
  {D : Disc p ι X} {f g : X → ℂ_[p]} {ε δ : ℝ} {P Q : ι → X → ℂ_[p]} {A B : Matrix ι ι (X → ℂ_[p])} {a b : Pole p ι}

section
variable {S : Type} [CommRing S] {T : Subring S} {A B : Matrix ι ι S} (hA : ∀ i j, A i j ∈ T)
def liftM : Matrix ι ι T := .of fun i j => ⟨A i j, hA i j⟩
theorem liftM_det [DecidableEq ι] : (liftM hA).det.1 = A.det := T.subtype.map_det _
theorem liftM_mulVec (P : ι → T) (i) : ((liftM hA *ᵥ P) i).1 = (A *ᵥ fun i => (P i).1) i := T.subtype.map_mulVec _ _ _
theorem diag_mem [DecidableEq ι] {P : ι → S} (h : ∀ i, P i ∈ T) (i j) : Matrix.diagonal P i j ∈ T := by
  rw [Matrix.diagonal_apply]; split_ifs <;> simp [h]
include hA
theorem det_mem [DecidableEq ι] : A.det ∈ T := liftM_det hA ▸ Subtype.prop _
theorem mulVec_mem {P : ι → S} (h : ∀ i, P i ∈ T) (i) : (A *ᵥ P) i ∈ T := T.sum_mem fun j _ => mul_mem (hA i j) (h j)
theorem matMul_mem (hB : ∀ i j, B i j ∈ T) (i j) : (A * B) i j ∈ T := mulVec_mem hA (hB · j) i
end

theorem near_mono (h : D.Near P ε a A) (k : ε ≤ δ) : D.Near P δ a A :=
  ⟨h.1.trans k, h.2.1, fun i x => (h.2.2 i x).trans k⟩

theorem near_trans (h : D.Near Q ε b B) (hA : ∀ i j, A i j ∈ D.int) (k : ∀ i x, ‖Q i x - (A *ᵥ P) i x‖ ≤ ε) :
    D.Near P ε b (B * A) := by
  refine ⟨h.1, matMul_mem h.2.1 hA, fun i x => ?_⟩
  have : ‖(B *ᵥ (Q - A *ᵥ P)) i x‖ ≤ ε := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_apply]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h.1 fun j _ => mul_le (le_one (h.2.1 i j) x) (k j x)
  simpa [Matrix.mulVec_sub] using ultra (h.2.2 i x) this

theorem isSys_of_mulVec (hP : ∀ i, P i ∈ D.int) (hA : ∀ i j, A i j ∈ D.int) (h : D.IsSys (A *ᵥ P)) : D.IsSys P := by
  obtain ⟨-, ε, hε, b, B, h⟩ := h
  exact ⟨hP, ε, hε, b, _, near_trans h hA (by simp [h.1])⟩

theorem near_add [DecidableEq ι] (h : D.Near P ε a A) (b) : D.Near P ε (a.add b) (.diagonal (D.pows b) * A) :=
  near_trans ⟨h.1, diag_mem (pows_mem b), fun i x => by
    simp [Matrix.mulVec_diagonal, pows, AddChar.map_add_eq_mul, mul_comm, h.1]⟩ h.2.1 h.2.2

theorem near_pows [DecidableEq ι] (a : Pole p ι) : D.Near (D.pows a.e) 0 a 1 :=
  ⟨le_rfl, diag_mem fun _ => one_mem _, by simp⟩

theorem isSys_pows (a : Pole p ι) : D.IsSys (D.pows a.e) := by
  classical exact ⟨pows_mem _, 0, one_pos, a, 1, near_pows a⟩

abbrev sysIdeal (P : ι → D.holIn R) : Ideal (D.holIn R) := .span (insert (p : D.holIn R) (Set.range P))
theorem p_mem (P : ι → D.holIn R) : (p : D.holIn R) ∈ sysIdeal P := Ideal.subset_span (.inl rfl)
theorem self_mem (P : ι → D.holIn R) (i) : P i ∈ sysIdeal P := Ideal.subset_span (.inr ⟨i, rfl⟩)
theorem sysIdeal_le {P : ι → D.holIn R} {I : Ideal (D.holIn R)} (h : (p : D.holIn R) ∈ I) (k : ∀ i, P i ∈ I) :
    sysIdeal P ≤ I := Ideal.span_le.2 (Set.insert_subset h (Set.range_subset_iff.2 k))

theorem near_of_radical [hR : IsRingOfIntegersOfClosed R] {P : ι → D.holIn R} (h : D.defIdeal R ≤ (sysIdeal P).radical) (hε : 0 < ε) :
    ∃ a A, D.Near (fun i => P i) ε a A ∧ ∀ i j, A i j ∈ D.holIn R := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (norm_p (p := p))
  have h1 : (sysIdeal P).radical ≤ (Ideal.span (insert ((p : D.holIn R) ^ k) (Set.range P))).radical :=
    Ideal.radical_le_radical_iff.2 (sysIdeal_le ⟨k, Ideal.subset_span (.inl rfl)⟩
      fun i => Ideal.le_radical (Ideal.subset_span (.inr ⟨i, rfl⟩)))
  have h2 i : ∃ (e : PInvertedNaturals p) (r : D.holIn R) (c : ι → D.holIn R), D.var R i (1 + e) = r * p ^ k + ∑ j, c j * P j := by
    obtain ⟨n, hn⟩ := h1 (h (self_mem (D.var R · 1) i))
    obtain ⟨r, z, hz, e⟩ := Ideal.mem_span_insert.1 (Ideal.mul_mem_left _ (D.var R i 1) hn)
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hz
    exact ⟨n • 1, r, c, by rwa [var_add, var_nsmul]⟩
  choose e r c H using h2
  refine ⟨onePole.add e, .of fun i j => c i j, ⟨hε.le, fun i j => holIn_mono hR.le (c i j).2, fun i x => ?_⟩,
    fun i j => (c i j).2⟩
  rw [show D.pows (onePole.add e).e i = (D.var R i (1 + e i)).1 from rfl, H]
  simpa [Matrix.mulVec, dotProduct] using mul_le (le_one (holIn_mono hR.le (r i).2) x) ((norm_pow _ k).trans_le hk.le)

theorem isSys_of_radical [hR : IsRingOfIntegersOfClosed R] (P : ι → D.holIn R) (h : D.defIdeal R ≤ (sysIdeal P).radical) :
    D.IsSys fun i => P i := by
  obtain ⟨a, A, h, -⟩ := near_of_radical h one_half_pos
  exact ⟨fun i => holIn_mono hR.le (P i).2, _, one_half_lt_one, a, A, h⟩

theorem p_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero

theorem near_lift {P : ι → D.int} (h : D.Near (fun i => P i) ε a A) (i x) :
    ‖(D.var _ i (a.e i) - (liftM h.2.1 *ᵥ P) i).1 x‖ ≤ ε := by
  have := h.2.2 i x
  rwa [← liftM_mulVec h.2.1] at this

theorem radical_int (P : ι → D.int) (h : D.IsSys fun i => P i) : D.defIdeal _ ≤ (sysIdeal P).radical := by
  obtain ⟨-, ε, hε, a, A, h⟩ := h
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 (p_ne (p := p))) hε
  have key (r : D.int) (hr : ∀ x, ‖r.1 x‖ ≤ ε) : r ∈ (sysIdeal P).radical := by
    have : (fun x => r.1 x ^ k * (p : ℂ_[p])⁻¹) ∈ D.int := mem_int.2
      ⟨mul_mem (mem_hol (r ^ k).2) (const_mem (R := ⊤) trivial), fun x => by
        rw [norm_mul, norm_pow, norm_inv]
        exact mul_inv_le_one_of_le₀ ((pow_le_pow_left₀ (norm_nonneg _) (hr x) k).trans hk.le) (norm_nonneg _)⟩
    refine ⟨k, ?_⟩
    rw [show r ^ k = ⟨_, this⟩ * p from Subtype.ext (funext fun x => (inv_mul_cancel_right₀ p_ne _).symm)]
    exact Ideal.mul_mem_left _ _ (p_mem P)
  refine defIdeal_le (a := a.e) (Ideal.le_radical (p_mem P)) fun i => ?_
  rw [← sub_add_cancel (D.var _ i _) ((liftM h.2.1 *ᵥ P) i)]
  exact add_mem (key _ (near_lift h i)) (Ideal.le_radical (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (self_mem P j)))

theorem exists_near (h : D.IsSys P) (hε : 0 < ε) : ∃ a A, D.Near P ε a A := by
  obtain ⟨a, A, h, -⟩ := near_of_radical (radical_int (fun i => ⟨P i, h.1 i⟩) h) hε
  exact ⟨a, A, h⟩

theorem descend_M [hR : IsRingOfIntegersOfClosed R] {K : Type} [Fintype K] (v : K → M p ι) (α : M p ι) (hv : ∀ k a, v k a ∈ R)
    (hα : ∀ a, α a ∈ R) (c : K → ℂ_[p]) (hc : ∀ k, ‖c k‖ ≤ 1) (h : ‖α - ∑ k, c k • v k‖ ≤ ‖(p : ℂ_[p])‖) :
    ∃ c' : K → R, ‖α - ∑ k, (c' k).1 • v k‖ ≤ ‖(p : ℂ_[p])‖ := by
  have ev (α : M p ι) : ∀ᶠ a in cofinite, ‖α a‖ ≤ ‖(p : ℂ_[p])‖ :=
    (null α).norm.eventually (ge_mem_nhds (by simp [hp.out.ne_zero]))
  let B := {a | ¬ (‖α a‖ ≤ ‖(p : ℂ_[p])‖ ∧ ∀ k, ‖v k a‖ ≤ ‖(p : ℂ_[p])‖)}
  have : Finite B := (eventually_cofinite.1 ((ev α).and (eventually_all.2 fun k => ev (v k)))).to_subtype
  obtain ⟨c', H⟩ := descend R (B := B) (fun k b => ⟨_, hv k b⟩) (fun b => ⟨_, hα b⟩) p p_ne c hc fun b => by
    simpa [sum_apply] using norm_le.1 h b
  refine ⟨c', norm_le.2 fun a => ?_⟩
  rw [ZeroAtInftyContinuousMap.sub_apply, sum_apply]
  by_cases k : a ∈ B
  · exact H ⟨a, k⟩
  · have k := not_not.1 k
    exact ultra_sub k.1 (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun j _ =>
      mul_le (hR.le (c' j).2) (k.2 j))

theorem sum_mul' {K : Type} [Fintype K] (g : K → X → ℂ_[p]) (hg : ∀ k, g k ∈ D.int) (α : M p ι) :
    D.mul (∑ k, g k) α = ∑ k, D.mul (g k) α := by
  have := map_sum (AddMonoidHom.mk' (fun g : D.int => D.mul g.1 α) fun f g => add_mul' f.2 g.2 α)
    (fun k => ⟨g k, hg k⟩) .univ
  simpa only [AddMonoidHom.mk'_apply, AddSubmonoidClass.coe_finset_sum] using this

theorem mul_single_apply (hg : g ∈ D.int) (a : Pole p ι) (b) : D.mul g (.single (a.add b)) a = D.coeff g b := by
  rw [← (hasSum_mul hg _ a).tsum_eq]
  simp [single_apply, Pole.ext_iff]

theorem mem_of_norm_le [hR : IsRingOfIntegersOfClosed R] {g : D.holIn R} (h : ‖D.mul g.1 (.single a)‖ ≤ ‖(p : ℂ_[p])‖) :
    g ∈ sysIdeal fun i => D.var R i (a.e i) := by
  have := (mem_span_iff (natCast_mem R p) .univ a.e g).2 fun b hb => by
    obtain ⟨c, rfl⟩ := pole_sub fun i => hb i trivial
    rw [← mul_single_apply (holIn_mono hR.le g.2) c]; exact norm_le.1 h c
  rwa [Set.image_univ] at this

theorem descend_ideal [hR : IsRingOfIntegersOfClosed R] (P : ι → D.holIn R) (f : D.holIn R) (A : ι → X → ℂ_[p]) (hA : ∀ j, A j ∈ D.int)
    (h : ∀ x, ‖(f.1 - ∑ j, A j * (P j).1) x‖ ≤ ‖(p : ℂ_[p])‖) (a : Pole p ι) :
    f ∈ sysIdeal P ⊔ sysIdeal fun i => D.var R i (a.e i) := by
  have I (g : D.holIn R) : g.1 ∈ D.int := holIn_mono hR.le g.2
  have h0 j := mul_mem (hA j) (I (P j))
  have h1 : ∑ j, A j * (P j).1 ∈ D.int := sum_mem fun j _ => h0 j
  have h2 : ‖D.mul (f.1 - ∑ j, A j * (P j).1) (.single a)‖ ≤ _ :=
    small_mem_ann a (norm_nonneg _) (g := ⟨_, sub_mem (I f) h1⟩) h
  rw [sub_mul' (I f) h1, sum_mul' _ h0] at h2
  simp only [mul_mul (hA _) (I _)] at h2
  obtain ⟨s, hs⟩ := (Metric.tendsto_nhds.1 (hasSum_sum (s := .univ) fun j _ => hasSum_shift (hA j)
    (D.mul (P j).1 (.single a))) _ (norm_pos_iff.2 (p_ne (p := p)))).exists
  rw [dist_eq_norm'] at hs
  have h3 := ultra h2 hs.le
  rw [sub_add_sub_cancel, ← Finset.sum_coe_sort, ← Fintype.sum_prod_type'] at h3
  obtain ⟨c, hc⟩ := descend_M (R := R) _ _ (fun k b => by rw [shift_apply]; exact mul_mem' (P _).2 (single_mem R a) _)
    (mul_mem' f.2 (single_mem R a)) _ (fun k => coeff_le (hA _) _) h3
  let u (k : s × ι) : D.holIn R := ⟨_, const_mem (c k).2⟩ * (⟨_, mon_mem k.1.1⟩ * P k.2)
  refine Submodule.mem_sup.2 ⟨∑ k, u k, sum_mem fun k _ => Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (self_mem P _)),
    f - ∑ k, u k, mem_of_norm_le ?_, add_sub_cancel _ _⟩
  rw [AddSubgroupClass.coe_sub, sub_mul' (I _) (I _), AddSubmonoidClass.coe_finset_sum, sum_mul' _ fun _ => I _]
  convert hc using 4 with k
  refine (mul_mul (I _) (I _) _).trans ((mul_const _ _).trans (congrArg _ ?_))
  exact (mul_mul (mon_mem _) (I _) _).trans (mul_mon _ _)

theorem radical_of_isSys [IsRingOfIntegersOfClosed R] (P : ι → D.holIn R) (h : D.IsSys fun i => P i) :
    D.defIdeal R ≤ (sysIdeal P).radical := by
  obtain ⟨a, A, h⟩ := exists_near h (norm_pos_iff.2 (p_ne (p := p)))
  suffices Ideal.span (Set.range fun i => D.var R i (a.e i)) ≤ sysIdeal P from
    defIdeal_le (a := a.e) (Ideal.le_radical (p_mem P)) fun i => Ideal.le_radical (this (Ideal.subset_span ⟨i, rfl⟩))
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (Submodule.fg_span (Set.toFinite _))
    (IsAdicComplete.le_jacobson_bot (D.defIdeal R)) ?_
  refine le_trans (Ideal.span_le.2 (Set.range_subset_iff.2 fun i =>
    descend_ideal P _ (A i) (h.2.1 i) (h.2.2 i) (onePole.add a.e))) (sup_le le_sup_left ?_)
  refine sysIdeal_le (Ideal.mem_sup_left (p_mem P)) fun i => Ideal.mem_sup_right ?_
  rw [add_e, Pi.add_apply, var_add]
  exact Ideal.mul_mem_mul (self_mem (D.var R · 1) i) (Ideal.subset_span ⟨i, rfl⟩)

theorem isSys_pow (h : D.IsSys P) (n : ι → ℕ) : D.IsSys fun i => P i ^ n i :=
  let Q i : D.int := ⟨P i, h.1 i⟩
  isSys_of_radical (fun i => Q i ^ n i) ((radical_int Q h).trans (Ideal.radical_le_radical_iff.2
    (sysIdeal_le (Ideal.le_radical (p_mem _)) fun i => ⟨n i, self_mem (fun i => Q i ^ n i) i⟩)))

theorem exists_le (h : D.IsSys P) (h' : D.IsSys Q) : ∃ A B : Matrix ι ι (X → ℂ_[p]),
    (∀ i j, A i j ∈ D.int) ∧ (∀ i j, B i j ∈ D.int) ∧ A.mulVec P = B.mulVec Q ∧ D.IsSys (A.mulVec P) := by
  classical
  obtain ⟨a, A, h0, hA, e⟩ := exists_near h one_half_pos
  obtain ⟨b, B, -, hB, e'⟩ := exists_near h' one_half_pos
  have m := matMul_mem (diag_mem (mulVec_mem hB h'.1)) hA
  refine ⟨_, _, m, matMul_mem (diag_mem (mulVec_mem hA h.1)) hB, funext fun i => ?_, mulVec_mem m h.1, _,
    one_half_lt_one, a.add b.e, 1, h0, diag_mem fun _ => one_mem _, fun i x => ?_⟩
  · simp only [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, mul_comm]
  · refine le_of_eq_of_le (congrArg norm ?_) <| ultra (mul_le (le_one (mulVec_mem hB h'.1 i) x) (e i x)) (mul_le (le_one (pows_mem (D := D) a.e i) x) (e' i x))
    simp only [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Matrix.one_mulVec, pows, add_e, Pi.add_apply,
      AddChar.map_add_eq_mul, Pi.mul_apply]
    ring

theorem near_prod {E : Disc p κ Y} {Q : κ → Y → ℂ_[p]} {b B} (h : D.Near P ε a A) (h' : E.Near Q ε b B) :
    (D.prod E).Near (Sum.elim (P · ∘ Prod.fst) (Q · ∘ Prod.snd)) ε (poleEquiv.symm (a, b))
      (.fromBlocks (A.map (· ∘ Prod.fst)) 0 0 (B.map (· ∘ Prod.snd))) := by
  have e : (poleEquiv.symm (a, b)).e = Sum.elim a.e b.e := rfl
  refine ⟨h.1, ?_, ?_⟩
  · rintro (i | i) (j | j)
    exacts [isMor_fst.comp_mem (h.2.1 i j), zero_mem _, zero_mem _, isMor_snd.comp_mem (h'.2.1 i j)]
  · rintro (i | i) x
    · simpa [Matrix.mulVec, dotProduct, pows, Disc.prod, e] using h.2.2 i x.1
    · simpa [Matrix.mulVec, dotProduct, pows, Disc.prod, e] using h'.2.2 i x.2

theorem isSys_prod {E : Disc p κ Y} {Q : κ → Y → ℂ_[p]} (h : D.IsSys P) (h' : E.IsSys Q) :
    (D.prod E).IsSys (Sum.elim (P · ∘ Prod.fst) (Q · ∘ Prod.snd)) := by
  obtain ⟨a, A, e⟩ := exists_near h one_half_pos
  obtain ⟨b, B, e'⟩ := exists_near h' one_half_pos
  exact ⟨Sum.rec (fun i => isMor_fst.comp_mem (h.1 i)) fun i => isMor_snd.comp_mem (h'.1 i), _, one_half_lt_one, _, _,
    near_prod e e'⟩

end ArtinSoluble.C.Rec.Symb
