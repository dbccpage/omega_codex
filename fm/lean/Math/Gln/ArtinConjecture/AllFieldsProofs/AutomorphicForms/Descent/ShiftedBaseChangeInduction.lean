import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.Descent.ShiftedStrongMultiplicityOne
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ThetaMeasures.Desc.Desc26G
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
open ArtinGalois.Aut ArtinGalois.Data CharactersWithLocalConditions AutomorphyLiftingStatement ArtinGaloisProofs.b1_b91

variable {p n : ℕ} [Fact p.Prime] {ι : DworkFamily.St.Ql p ≃+* ℂ} {r : DworkFamily.St.Rep p n}
variable {F E : Fld} [NumberField F] [NumberField E] {e : ℕ}

theorem shiftedRoots_over_cyclicExtension (he : e.Prime) (hc : CycExt e F E) (hr : DworkFamily.St.IsRep F r) (x : ℝ) {P : Ideal Zb}
    (hP : P.IsMaximal) (u : IsUnramifiedExtensionAt F E P) {g : G} (hg : IsFrob F P g) (w : RamanujanSelberg.Pl E) :
    letI := ArtinGalois.alg hc.1; w.under (𝓞 F) = pl F P hP →
      ∃ h' ∈ Gal F, ∃ hQ : (h' • P).IsMaximal, w = pl E (h' • P) hQ ∧
        IsFrob E (h' • P) ((h' * g * h'⁻¹) ^ dg E e g) ∧
        RtS ι r x E (h' • P) ((h' * g * h'⁻¹) ^ dg E e g) = (RtS ι r x F P g).map (· ^ dg E e g) := by
  letI := ArtinGalois.alg hc.1
  intro hw
  obtain ⟨-, -, h', hh, hQ, rfl, hE, hF⟩ := places_over_place he hc (pow_gal he hc) hP u hg w hw
  have epl : pl F (h' • P) hQ = pl F P hP := (under_place₂ hc.1 hQ).symm.trans hw
  obtain ⟨hq, -⟩ := frob_up he hc (pow_gal he hc) hQ (isUnramifiedExtensionAt_smul hc hh u) hF
  have hd : dg E e (h' * g * h'⁻¹) = dg E e g := if_congr (pow_mem_iff hc hh) rfl rfl
  rw [hd] at hq
  refine ⟨h', hh, hQ, rfl, hE, ?_⟩
  rw [shiftedRoots_pow hr ((Gal F).mul_mem ((Gal F).mul_mem hh hg.1) ((Gal F).inv_mem hh)) x _ hq,
    shiftedRoots_conj hr hg.1 hh x (residueCard_eq_of_place_eq hP hQ epl)]

theorem baseChange_mtS (hbc : ArtinGalois.BEnd.InCycBC) (hF : IsTotallyComplexField F) (he : e.Prime) (hc : CycExt e F E) (hr : DworkFamily.St.IsRep F r)
    {x : ℝ} {M : Multiset (Cl F)} {Q : Ideal Zb} (hQ : Q.IsMaximal) (u : IsUnramifiedExtensionAt F E Q) (h : MtS ι r x F M Q) :
    MtS ι r x E (bc hbc hF he hc M) Q := by
  letI := ArtinGalois.alg hc.1
  haveI := hQ
  obtain ⟨g, hg⟩ := WeilDeligneTheory.ex_frob F Q
  obtain ⟨hgd, hP⟩ := baseChange_param hbc hF he hc M (pl E Q hQ) (by rw [under_place₂ hc.1 hQ]; exact (h.2 hQ).1)
  obtain ⟨hq, hE⟩ := frob_up he hc (pow_gal he hc) hQ u hg
  refine shiftedMatch_of_frobenius (rep_mono hc.1 hr) hQ (fun y hy => h.1 y ⟨hy.1, Gal_anti hc.1 hy.2⟩) hgd hE (hP.trans ?_)
  rw [under_place₂ hc.1 hQ, (places_over_place he hc (pow_gal he hc) hQ u hg _ (under_place₂ hc.1 hQ)).2.1, (h.2 hQ).2 g hg,
    shiftedRoots_pow hr hg.1 x _ hq]

def ShiftedSumMatches (ι : DworkFamily.St.Ql p ≃+* ℂ) (r : DworkFamily.St.Rep p n) (K : Fld) (T : Finset ℕ) : Prop :=
  ∃ _ : NumberField K, ∃ (x : ℝ) (M : Multiset (Cl K)) (B : Finset ℕ),
    (∀ Q : Ideal Zb, Q.IsMaximal → (∃ l ∈ T, (l : Zb) ∈ Q) → MtS ι r x K M Q) ∧
    ∀ Q : Ideal Zb, Q.IsMaximal → Off B Q → MtS ι r x K M Q

theorem shiftedSumMatches_baseChange {F : Fld} (hbc : ArtinGalois.BEnd.InCycBC) (hF : IsTotallyComplexField F) (he : e.Prime) (hc : CycExt e F E)
    (hr : DworkFamily.St.IsRep F r) {T : Finset ℕ} (hT : ∀ Q : Ideal Zb, Q.IsMaximal → (∃ l ∈ T, (l : Zb) ∈ Q) → IsUnramifiedExtensionAt F E Q)
    (h : ShiftedSumMatches ι r F T) : ShiftedSumMatches ι r E T := by
  obtain ⟨hNF, x, M, B, h1, h2⟩ := h
  obtain ⟨B', hB'⟩ := exists_finset_unramified_off F E
  exact ⟨inferInstance, x, bc hbc hF he hc M, B ∪ B',
    fun Q hQ hl => baseChange_mtS hbc hF he hc hr hQ (hT Q hQ hl) (h1 Q hQ hl),
    fun Q hQ o => baseChange_mtS hbc hF he hc hr hQ (hB' Q hQ (off_r o)) (h2 Q hQ (off_l o))⟩

def HasShiftedInducedParameters (ι : DworkFamily.St.Ql p ≃+* ℂ) (r : DworkFamily.St.Rep p n) (x : ℝ) (L1 : Fld) (e1 : ℕ) (F : Fld) [NumberField F]
    (M : Multiset (Cl F)) : Prop :=
  ∃ B : Finset ℕ, ∀ Q (hQ : Q.IsMaximal), Off B Q → GoodM M (pl F Q hQ) ∧
    ∀ g, IsFrob F Q g → P M (pl F Q hQ) = multisetPairwiseMul (RtS ι r x F Q g) (CyclicCharacterFrobeniusParams L1 e1 g)

theorem parameters_mem_shiftedRoots_of_induced {x : ℝ} {L1 : Fld} {e1 : ℕ} {M : Multiset (Cl F)} (h : HasShiftedInducedParameters ι r x L1 e1 F M) :
    ∃ B : Finset ℕ, ∀ Q (hQ : Q.IsMaximal), Off B Q → GoodM M (pl F Q hQ) ∧
      ∀ g, IsFrob F Q g → g ∈ Gal L1 → ∀ y ∈ P M (pl F Q hQ), y ∈ RtS ι r x F Q g := by
  obtain ⟨B, hB⟩ := h
  refine ⟨B, fun Q hQ o => ⟨(hB Q hQ o).1, fun g hg hgL y hy => ?_⟩⟩
  rw [(hB Q hQ o).2 g hg, CyclicCharacterFrobeniusParams, if_pos hgL, multisetPairwiseMul_replicate_one] at hy
  exact Multiset.mem_of_mem_nsmul hy

theorem hasShiftedInducedParameters_baseChange {L0 L1 : Fld} [NumberField L0] [NumberField L1] {e1 : ℕ} {x : ℝ}
    (he1 : e1.Prime) (hc1 : CycExt e1 L0 L1) (h0 : L0 ≤ F) (hbc : ArtinGalois.BEnd.InCycBC) (hF : IsTotallyComplexField F) (he : e.Prime)
    (hc : CycExt e F E) (hr : DworkFamily.St.IsRep F r) {S0 : Finset ℕ}
    (hu : ∀ Q : Ideal Zb, Q.IsMaximal → Off S0 Q → RegularReciprocity.St.UnrAt F Q r)
    {M : Multiset (Cl F)} (h : HasShiftedInducedParameters ι r x L1 e1 F M) : HasShiftedInducedParameters ι r x L1 e1 E (bc hbc hF he hc M) := by
  letI := ArtinGalois.alg hc.1
  obtain ⟨B, hB⟩ := h
  obtain ⟨B', hB'⟩ := exists_finset_unramified_off F E
  obtain ⟨B'', hB''⟩ := exists_finset_unramified_off F L1
  refine ⟨B ∪ (B' ∪ (B'' ∪ S0)), fun Q hQ o => ?_⟩
  haveI := hQ
  have u := hB' Q hQ (off_l (off_r o))
  obtain ⟨g, hg⟩ := WeilDeligneTheory.ex_frob F Q
  obtain ⟨hgd, hP⟩ := baseChange_param hbc hF he hc M (pl E Q hQ) (by rw [under_place₂ hc.1 hQ]; exact (hB Q hQ (off_l o)).1)
  refine ⟨hgd, fun g' hg' => hP.trans ?_⟩
  obtain ⟨hq, hE⟩ := frob_up he hc (pow_gal he hc) hQ u hg
  rw [under_place₂ hc.1 hQ, (places_over_place he hc (pow_gal he hc) hQ u hg _ (under_place₂ hc.1 hQ)).2.1,
    (hB Q hQ (off_l o)).2 g hg, multisetPairwiseMul_map_pow, ← shiftedRoots_pow hr hg.1 x _ hq, wt_pow he1 hc1 (Gal_anti h0 hg.1)]
  have huE : RegularReciprocity.St.UnrAt E Q r := fun y hy => hu Q hQ (off_r (off_r (off_r o))) y ⟨hy.1, Gal_anti hc.1 hy.2⟩
  rw [shiftedRoots_frobenius_eq (rep_mono hc.1 hr) huE hE hg' x]
  congr 1
  have hi : (g ^ dg E e g)⁻¹ * g' ∈ Gal L1 := hB'' Q hQ (off_l (off_r (off_r o)))
    ⟨ClassFieldsTheory.A.frob_eq hE hg', Gal_anti hc.1 ((Gal E).mul_mem ((Gal E).inv_mem hE.1) hg'.1)⟩
  refine if_congr ⟨fun y => ?_, fun y => ?_⟩ rfl rfl
  · simpa using (Gal L1).mul_mem y hi
  · simpa using (Gal L1).mul_mem y ((Gal L1).inv_mem hi)

theorem twist_eq_zero_of_mem_shifted_sum (he : e.Prime) (hc : CycExt e F E) {L1 : Fld} [NumberField L1] (hr : DworkFamily.St.IsRep F r) (x : ℝ)
    {τ : G} (hτ : τ ∈ Gal F) (hτE : τ ∉ Gal E) (hτL : τ ∈ Gal L1) (hrτ : r τ = 1) {M : Multiset (Cl F)}
    {B : Finset ℕ} (hM : ∀ Q (hQ : Q.IsMaximal), Off B Q → GoodM M (pl F Q hQ) ∧
      ∀ g, IsFrob F Q g → g ∈ Gal L1 → ∀ y ∈ P M (pl F Q hQ), y ∈ RtS ι r x F Q g)
    {k : ℕ} (hk : k < e) {c : Cl F} (hcM : c ∈ M) (hk' : tw he hc k c ∈ M) : k = 0 := by
  by_contra k0
  let R : Finset ℂ := (Polynomial.nthRoots e (1 : ℂ)).toFinset.filter (· ≠ 1)
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ R, δ ≤ ‖ι.symm z - 1‖ := by
    rcases R.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨z0, hz0, hle⟩ := R.exists_min_image (fun z => ‖ι.symm z - 1‖) h
      refine ⟨_, norm_pos_iff.2 (sub_ne_zero.2 fun x => (Finset.mem_filter.1 hz0).2 ?_), hle⟩
      rw [← ι.apply_symm_apply z0, x, map_one]
  obtain ⟨B', hB'⟩ := exists_finset_unramified_off F E
  let E₁ : Fld := E ⊔ L1
  haveI : NumberField E₁ := { to_finiteDimensional := IntermediateField.finiteDimensional_sup E L1 }
  have hε : (0 : ℝ) < δ / (δ + 4) := by positivity
  obtain ⟨Q, φ, hQ, o, hφ, hd, hroot⟩ :=
    frob_near (hc.1.trans (le_sup_left : E ≤ E₁)) hr hτ hrτ (B ∪ B') hε
  obtain ⟨z, hz, h1, h⟩ := tw_at he hc hQ (hB' Q hQ (off_r o)) hφ
  have hφE : φ ∉ Gal E := fun x => hτE (by
    simpa using (Gal E).mul_mem x (Gal_anti (le_sup_left : E ≤ E₁) hd))
  have hφL : φ ∈ Gal L1 := by
    simpa using (Gal L1).mul_mem hτL ((Gal L1).inv_mem (Gal_anti (le_sup_right : L1 ≤ E₁) hd))
  obtain ⟨hg, hx⟩ := hM Q hQ (off_l o)
  obtain ⟨y, hy⟩ : ∃ y, y ∈ par c (pl F Q hQ) := Multiset.card_pos_iff_exists_mem.1
    (by rw [par_card (hg c hcM)]; exact cl_n_pos c)
  haveI := hQ
  have hs0 : sc F Q x ≠ 0 := by
    have := Real.rpow_pos_of_pos (Nat.cast_pos.2 (lt_trans zero_lt_one (WeilDeligneTheory.one_lt_residueCard₁₃ F Q))) x
    unfold sc
    exact_mod_cast this.ne'
  have near : ∀ w ∈ P M (pl F Q hQ), ‖ι.symm (w * (sc F Q x)⁻¹) - 1‖ ≤ δ / (δ + 4) := fun w hwM => by
    obtain ⟨w', hw', rfl⟩ := Multiset.mem_map.1 (hx φ hφ hφL w hwM)
    obtain ⟨x', hx', rfl⟩ := Multiset.mem_map.1 hw'
    rw [mul_inv_cancel_right₀ hs0]
    simpa using hroot x' hx'
  have m1 : y ∈ P M (pl F Q hQ) := by rw [P_eq_bind]; exact Multiset.mem_bind.2 ⟨c, hcM, hy⟩
  have m2 : z ^ k * y ∈ P M (pl F Q hQ) := by
    rw [P_eq_bind]
    exact Multiset.mem_bind.2 ⟨_, hk', by rw [(h c (hg c hcM) k).2]; exact Multiset.mem_map_of_mem _ hy⟩
  have hzk : z ^ k ∈ R := by
    refine Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 ((Polynomial.mem_nthRoots he.pos).2 (by
      rw [← pow_mul, mul_comm, pow_mul, hz, one_pow])), fun x => ?_⟩
    have : orderOf z = e := by
      haveI := Fact.mk he
      exact orderOf_eq_prime hz (mt h1.1 hφE)
    exact k0 (Nat.eq_zero_of_dvd_of_lt (this ▸ orderOf_dvd_of_pow_eq_one x) hk)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = y * (sc F Q x)⁻¹ := ⟨_, rfl⟩
  have a := near _ m1
  rw [← hY] at a
  have b := near _ m2
  rw [show z ^ k * y * (sc F Q x)⁻¹ = z ^ k * Y by rw [hY]; ring, map_mul] at b
  have t1 : ‖ι.symm (z ^ k) - 1‖ * ‖ι.symm Y‖ ≤ δ / (δ + 4) + δ / (δ + 4) := by
    rw [← norm_mul, show (ι.symm (z ^ k) - 1) * ι.symm Y =
      (ι.symm (z ^ k) * ι.symm Y - 1) - (ι.symm Y - 1) by ring]
    exact (norm_sub_le _ _).trans (add_le_add b a)
  have t2 : 1 - δ / (δ + 4) ≤ ‖ι.symm Y‖ := by
    have := norm_sub_le (ι.symm Y) (ι.symm Y - 1)
    rw [sub_sub_cancel, norm_one] at this
    linarith
  have t3 : δ * (1 - δ / (δ + 4)) ≤ δ / (δ + 4) + δ / (δ + 4) :=
    le_trans (mul_le_mul (hδ' _ hzk) t2 (by rw [sub_nonneg, div_le_one (by positivity)]; linarith)
      (norm_nonneg _)) t1
  field_simp at t3
  nlinarith

theorem shiftedMatch_descent_split (hbc : ArtinGalois.BEnd.InCycBC) (hai : ArtinGalois.BEnd.CyclicWeakAutomorphicInduction) (hs : ArtinGalois.BEnd.StrongMultiplicityOneUnitarySums₂) (hF : IsTotallyComplexField F) (he : e.Prime)
    (hc : CycExt e F E) {L1 : Fld} [NumberField L1] (hr : DworkFamily.St.IsRep F r) (x : ℝ)
    {τ : G} (hτ : τ ∈ Gal F) (hτE : τ ∉ Gal E) (hτL : τ ∈ Gal L1) (hrτ : r τ = 1) {M : Multiset (Cl F)}
    {B : Finset ℕ} (hM : ∀ Q (hQ : Q.IsMaximal), Off B Q → GoodM M (pl F Q hQ) ∧
      ∀ g, IsFrob F Q g → g ∈ Gal L1 → ∀ y ∈ P M (pl F Q hQ), y ∈ RtS ι r x F Q g)
    {X : Multiset (Cl E)} (hX : X ≤ bc hbc hF he hc M) :
    ∃ J ≤ M, ∀ Q (hQ : Q.IsMaximal), RegularReciprocity.St.UnrAt F Q r → Dec Q ⊓ Gal F ≤ Gal E → Ine Q ⊓ Gal F ≤ Gal E →
      (∀ h ∈ Gal F, MtS ι r x E X (h • Q)) → MtS ι r x F J Q := by
  let S := ai hai hF he hc X
  have hS : S ≤ tws he hc M := by
    rw [← automorphicInduction_baseChange hbc hai hs hF he hc M]
    obtain ⟨Y, e'⟩ := Multiset.le_iff_exists_add.1 hX
    show ai hai hF he hc X ≤ ai hai hF he hc (bc hbc hF he hc M)
    rw [e', ai, ai, Multiset.add_bind]
    exact Multiset.le_add_right _ _
  have hfix : ∀ k, S.map (tw he hc k) = S := fun k => by
    induction k with
    | zero => rw [show tw he hc 0 = id from funext (tw_per he hc (dvd_zero e)), Multiset.map_id]
    | succ k ih =>
      rw [show tw he hc (k + 1) = tw he hc 1 ∘ tw he hc k from
        funext fun c => by rw [Function.comp_apply, tw_add, add_comm], ← Multiset.map_map, ih]
      exact automorphicInduction_map_twist hai hs hF he hc X
  let J := S.filter (· ∈ M)
  have d0 : ∀ {k}, k < e → ∀ {c}, c ∈ M → tw he hc k c ∈ M → k = 0 :=
    fun hk _ a b => twist_eq_zero_of_mem_shifted_sum he hc hr x hτ hτE hτL hrτ hM hk a b
  have uniq : ∀ {a b}, a < e → b < e → ∀ {c c'}, c ∈ M → c' ∈ M → tw he hc a c = tw he hc b c' → a = b := by
    intro a b ha hb c c' m m' h
    rcases le_total a b with l | l
    · have : tw he hc (b - a) c' = c := tw_inj he hc a (by rw [tw_add, Nat.add_sub_cancel' l]; exact h.symm)
      have := d0 (k := b - a) (by omega) m' (this ▸ m)
      omega
    · have : tw he hc (a - b) c = c' := tw_inj he hc b (by rw [tw_add, Nat.add_sub_cancel' l]; exact h)
      have := d0 (k := a - b) (by omega) m (this ▸ m')
      omega
  have hJ : J ≤ M := by
    refine (Multiset.filter_le_filter _ hS).trans (le_of_eq ?_)
    rw [tws, Multiset.filter_bind]
    rw [← Multiset.cons_erase (Multiset.mem_range.2 he.pos), Multiset.cons_bind,
      show tw he hc 0 = id from funext (tw_per he hc (dvd_zero e)), Multiset.map_id,
      Multiset.filter_eq_self.2 fun c m => m,
      show (((Multiset.range e).erase 0).bind fun k => (M.map (tw he hc k)).filter (· ∈ M)) = 0 from
        Multiset.eq_zero_of_forall_notMem fun d hd => by
          obtain ⟨k, hk, hd⟩ := Multiset.mem_bind.1 hd
          obtain ⟨hd, hdM⟩ := Multiset.mem_filter.1 hd
          obtain ⟨c, m, rfl⟩ := Multiset.mem_map.1 hd
          obtain ⟨k1, k2⟩ := ((Multiset.nodup_range e).mem_erase_iff).1 hk
          exact k1 (d0 (Multiset.mem_range.1 k2) m hdM), add_zero]
  have hdec : S = tws he hc J := by
    refine Multiset.ext.2 fun d => ?_
    rw [tws, Multiset.count_bind]
    by_cases hd : d ∈ S
    · obtain ⟨k, hk, hd'⟩ := Multiset.mem_bind.1 (Multiset.mem_of_le hS hd)
      obtain ⟨c, m, rfl⟩ := Multiset.mem_map.1 hd'
      have hk' := Multiset.mem_range.1 hk
      rw [← Multiset.cons_erase hk, Multiset.map_cons, Multiset.sum_cons]
      rw [Multiset.count_map_eq_count' _ _ (tw_inj he hc k), Multiset.count_filter_of_pos m,
        show (((Multiset.range e).erase k).map fun b => (J.map (tw he hc b)).count (tw he hc k c)).sum = 0 from
          Multiset.sum_eq_zero fun x hx => by
            obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hx
            obtain ⟨b1, b2⟩ := ((Multiset.nodup_range e).mem_erase_iff).1 hb
            refine Multiset.count_eq_zero.2 fun hm => b1 ?_
            obtain ⟨c', hc', e'⟩ := Multiset.mem_map.1 hm
            exact uniq (Multiset.mem_range.1 b2) hk' (Multiset.mem_filter.1 hc').2 m e', add_zero]
      conv_lhs => rw [← hfix k, Multiset.count_map_eq_count' _ _ (tw_inj he hc k)]
    · rw [Multiset.count_eq_zero.2 hd]
      refine (Multiset.sum_eq_zero fun x hx => ?_).symm
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hx
      refine Multiset.count_eq_zero.2 fun hm => hd ?_
      obtain ⟨c', hc', rfl⟩ := Multiset.mem_map.1 hm
      rw [← hfix b]
      exact Multiset.mem_map_of_mem _ (Multiset.mem_filter.1 hc').1
  refine ⟨J, hJ, fun Q hQ hu hD hI hm => ?_⟩
  obtain ⟨g, hg⟩ := WeilDeligneTheory.ex_frob F Q
  have hgE : g ∈ Gal E := hD ⟨(WeilDeligneTheory.frob_loc hg).1, hg.1⟩
  letI := ArtinGalois.alg hc.1
  obtain ⟨hgS, hPS⟩ := induction_parameters_of_powers hai hF he hc X hQ hI hg (RtS ι r x F Q g) fun w hw => by
    obtain ⟨h', hh', hQ', rfl, hfr, hR⟩ := shiftedRoots_over_cyclicExtension he hc hr x hQ hI hg w hw
    exact ⟨((hm h' hh').2 hQ').1, (((hm h' hh').2 hQ').2 _ hfr).trans hR⟩
  have hgJ : GoodM J (pl F Q hQ) := fun c h => hgS c (Multiset.mem_filter.1 h).1
  have h2 := P_tws_eq_mulW he hc J hQ hI hg hgJ
  rw [← hdec, hPS, CyclicCharacterFrobeniusParams, if_pos hgE, multisetPairwiseMul_replicate_one, multisetPairwiseMul_replicate_one] at h2
  refine shiftedMatch_of_frobenius hr hQ hu hgJ hg (Multiset.ext.2 fun y => ?_)
  have := congrArg (Multiset.count y) h2
  rw [Multiset.count_nsmul, Multiset.count_nsmul] at this
  exact (Nat.eq_of_mul_eq_mul_left he.pos this).symm

end ThetaMeasures.Desc.Desc26G
