import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.Matching
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.b1_b91
open ArtinGalois.Aut ArtinGalois.Data CharactersWithLocalConditions AutomorphyLiftingStatement

variable {p n : ℕ} [Fact p.Prime] {ι : DworkFamily.St.Ql p ≃+* ℂ} {r : DworkFamily.St.Rep p n}
variable {F E : Fld} [NumberField F] [NumberField E] {e : ℕ}

theorem off_l {A B : Finset ℕ} {Q : Ideal Zb} (h : Off (A ∪ B) Q) : Off A Q := fun l hl => h l (Finset.mem_union_left _ hl)
theorem off_r {A B : Finset ℕ} {Q : Ideal Zb} (h : Off (A ∪ B) Q) : Off B Q := fun l hl => h l (Finset.mem_union_right _ hl)

theorem nat_conj {Q : Ideal Zb} {h : G} {l : ℕ} (x : (l : Zb) ∈ h • Q) : (l : Zb) ∈ Q := by
  have := Ideal.smul_mem_pointwise_smul h⁻¹ _ _ x
  rw [inv_smul_smul, show h⁻¹ • (l : Zb) = l from map_natCast (MulSemiringAction.toRingHom G Zb h⁻¹) l] at this
  exact this

theorem off_conj {B : Finset ℕ} {Q : Ideal Zb} {h : G} (o : Off B Q) : Off B (h • Q) :=
  fun l hl hlp hm => o l hl hlp (nat_conj hm)

theorem cl_off {c d : Cl F} (B : Finset ℕ)
    (h : ∀ Q (hQ : Q.IsMaximal), Off B Q → par c (pl F Q hQ) = par d (pl F Q hQ)) : c = d := cl_ext (off_ev B h)

theorem eq_of_P_eq_off_finite_set (hs : ArtinGalois.BEnd.StrongMultiplicityOneUnitarySums₂) {M M' : Multiset (Cl F)} (B : Finset ℕ)
    (h : ∀ Q (hQ : Q.IsMaximal), Off B Q → P M (pl F Q hQ) = P M' (pl F Q hQ)) : M = M' := strong_multiplicity_one_multiset hs M M' (off_ev B h)

def tw (he : e.Prime) (hc : CycExt e F E) : ℕ → Cl F → Cl F := (tw_ex he hc).choose

theorem tw_at (he : e.Prime) (hc : CycExt e F E) {Q : Ideal Zb} (hQ : Q.IsMaximal) (u : IsUnramifiedExtensionAt F E Q) {g : G}
    (hg : IsFrob F Q g) : ∃ z : ℂ, z ^ e = 1 ∧ (z = 1 ↔ g ∈ Gal E) ∧ ∀ c, Good c (pl F Q hQ) → ∀ k,
      Good (tw he hc k c) (pl F Q hQ) ∧ par (tw he hc k c) (pl F Q hQ) = (par c (pl F Q hQ)).map (z ^ k * ·) :=
  (tw_ex he hc).choose_spec Q hQ u g hg

theorem tw_rule (he : e.Prime) (hc : CycExt e F E) (c : Cl F) : ∃ B : Finset ℕ, ∀ Q (hQ : Q.IsMaximal), Off B Q →
    ∃ z : ℂ, z ^ e = 1 ∧ ∀ k, Good (tw he hc k c) (pl F Q hQ) ∧
      par (tw he hc k c) (pl F Q hQ) = (par c (pl F Q hQ)).map (z ^ k * ·) ∧
      ∀ a, par (tw he hc a (tw he hc k c)) (pl F Q hQ) = (par c (pl F Q hQ)).map (z ^ (a + k) * ·) := by
  obtain ⟨B, hB⟩ := ev_off (good_ae c)
  obtain ⟨B', hB'⟩ := exists_finset_unramified_off F E
  refine ⟨B ∪ B', fun Q hQ o => ?_⟩
  obtain ⟨g, hg⟩ := WeilDeligneTheory.ex_frob F Q
  obtain ⟨z, hz, -, h⟩ := tw_at he hc hQ (hB' Q hQ (off_r o)) hg
  have hc' := h c (hB Q hQ (off_l o))
  refine ⟨z, hz, fun k => ⟨(hc' k).1, (hc' k).2, fun a => ?_⟩⟩
  rw [(h _ (hc' k).1 a).2, (hc' k).2, Multiset.map_map]
  exact Multiset.map_congr rfl fun x _ => by simp [pow_add, mul_assoc]

theorem tw_add (he : e.Prime) (hc : CycExt e F E) (a b : ℕ) (c : Cl F) :
    tw he hc a (tw he hc b c) = tw he hc (a + b) c := by
  obtain ⟨B, hB⟩ := tw_rule he hc c
  refine cl_off B fun Q hQ o => ?_
  obtain ⟨z, -, h⟩ := hB Q hQ o
  rw [(h b).2.2 a, (h (a + b)).2.1]

theorem tw_per (he : e.Prime) (hc : CycExt e F E) {a : ℕ} (ha : e ∣ a) (c : Cl F) : tw he hc a c = c := by
  obtain ⟨B, hB⟩ := tw_rule he hc c
  refine cl_off B fun Q hQ o => ?_
  obtain ⟨z, hz, h⟩ := hB Q hQ o
  obtain ⟨b, rfl⟩ := ha
  rw [(h _).2.1, pow_mul, hz, one_pow]
  simp

theorem tw_inj (he : e.Prime) (hc : CycExt e F E) (k : ℕ) : Function.Injective (tw he hc k) := fun c d h => by
  have := congrArg (tw he hc (k * (e - 1))) h
  rw [tw_add, tw_add, tw_per, tw_per] at this
  · exact this
  all_goals
    obtain ⟨e', rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne_zero
    exact ⟨k, by simp; ring⟩

theorem tw_P (he : e.Prime) (hc : CycExt e F E) (M : Multiset (Cl F)) {v : RamanujanSelberg.Pl F} {z : ℂ}
    (h : ∀ c, Good c v → ∀ k, Good (tw he hc k c) v ∧ par (tw he hc k c) v = (par c v).map (z ^ k * ·))
    (hM : GoodM M v) (k : ℕ) :
    GoodM (M.map (tw he hc k)) v ∧ P (M.map (tw he hc k)) v = (P M v).map (z ^ k * ·) := by
  refine ⟨fun d hd => ?_, ?_⟩
  · obtain ⟨c, hc', rfl⟩ := Multiset.mem_map.1 hd
    exact (h c (hM c hc') k).1
  · rw [P_eq_bind, P_eq_bind, Multiset.map_bind, Multiset.bind_map]
    exact Multiset.bind_congr fun c hc' => (h c (hM c hc') k).2

def tws (he : e.Prime) (hc : CycExt e F E) (M : Multiset (Cl F)) : Multiset (Cl F) :=
  (Multiset.range e).bind fun k => M.map (tw he hc k)

theorem P_tws_eq_mulW (he : e.Prime) (hc : CycExt e F E) (M : Multiset (Cl F)) {Q : Ideal Zb} (hQ : Q.IsMaximal)
    (u : IsUnramifiedExtensionAt F E Q) {g : G} (hg : IsFrob F Q g) (hM : GoodM M (pl F Q hQ)) :
    P (tws he hc M) (pl F Q hQ) = multisetPairwiseMul (P M (pl F Q hQ)) (CyclicCharacterFrobeniusParams E e g) := by
  obtain ⟨z, hz, h1, h⟩ := tw_at he hc hQ u hg
  rw [tws, P_bind, Multiset.bind_congr fun k _ => (tw_P he hc M h hM k).2, ← wt_range he hz h1, multisetPairwiseMul,
    Multiset.bind_map_comm]
  exact Multiset.bind_congr fun x _ => by simp [Multiset.map_map, mul_comm]

theorem automorphicInduction_baseChange (hbc : ArtinGalois.BEnd.InCycBC) (hai : ArtinGalois.BEnd.CyclicWeakAutomorphicInduction) (hs : ArtinGalois.BEnd.StrongMultiplicityOneUnitarySums₂) (hF : IsTotallyComplexField F) (he : e.Prime)
    (hc : CycExt e F E) (M : Multiset (Cl F)) :
    ai hai hF he hc (bc hbc hF he hc M) = tws he hc M := by
  obtain ⟨B, hB⟩ := ev_off (eventually_good_multiset M)
  obtain ⟨B', hB'⟩ := exists_finset_unramified_off F E
  refine eq_of_P_eq_off_finite_set hs (B ∪ B') fun Q hQ o => ?_
  obtain ⟨g, hg⟩ := WeilDeligneTheory.ex_frob F Q
  have u := hB' Q hQ (off_r o)
  rw [P_tws_eq_mulW he hc M hQ u hg (hB Q hQ (off_l o))]
  refine (induction_parameters_of_powers hai hF he hc _ hQ u hg (P M (pl F Q hQ)) fun w hw => ?_).2
  letI := ArtinGalois.alg hc.1
  have := baseChange_param hbc hF he hc M w (by rw [hw]; exact hB Q hQ (off_l o))
  rwa [hw, (places_over_place he hc (pow_gal he hc) hQ u hg w hw).2.1] at this

theorem automorphicInduction_map_twist (hai : ArtinGalois.BEnd.CyclicWeakAutomorphicInduction) (hs : ArtinGalois.BEnd.StrongMultiplicityOneUnitarySums₂) (hF : IsTotallyComplexField F) (he : e.Prime) (hc : CycExt e F E)
    (M : Multiset (Cl E)) : (ai hai hF he hc M).map (tw he hc 1) = ai hai hF he hc M := by
  rw [ai, Multiset.map_bind]
  refine Multiset.bind_congr fun c _ => ?_
  obtain ⟨B, hB⟩ := ev_off (good_ae c)
  obtain ⟨B', hB'⟩ := exists_finset_unramified_off F E
  refine eq_of_P_eq_off_finite_set hs (B ∪ B') fun Q hQ o => ?_
  obtain ⟨g, hg⟩ := WeilDeligneTheory.ex_frob F Q
  have u := hB' Q hQ (off_r o)
  obtain ⟨z, hz, h1, h⟩ := tw_at he hc hQ u hg
  letI := ArtinGalois.alg hc.1
  have hov := places_over_place he hc (pow_gal he hc) hQ u hg
  obtain ⟨hgd, hP, -⟩ := (exists_automorphicInduction_class hai hF he hc c).choose_spec (pl F Q hQ) fun w hw => ⟨(hov w hw).1, by
    obtain ⟨h', -, hQ', rfl, -, -⟩ := (hov w hw).2.2
    exact hB _ hQ' (off_conj (off_l o))⟩
  rw [(tw_P he hc _ h hgd 1).2, hP, finsum_mem_eq_finite_toFinset_sum _ (fin_over hc.1 _), pow_one,
    ← Multiset.coe_mapAddMonoidHom, map_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [Multiset.coe_mapAddMonoidHom, Multiset.map_bind, (hov w ((fin_over hc.1 _).mem_toFinset.1 hw)).2.1]
  refine Multiset.bind_congr fun x _ => ?_
  unfold dg
  split_ifs with m
  · rw [h1.2 m]; simp
  · obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq x he.pos
    have hp := Complex.isPrimitiveRoot_exp e he.ne_zero
    rw [hp.nthRoots_eq hα, Multiset.map_map]
    conv_rhs => rw [← hp.nthRoots_eq hα, hp.nthRoots_eq (α := z * α) (by rw [mul_pow, hz, one_mul, hα])]
    exact Multiset.map_congr rfl fun i _ => by simp; ring

theorem disj (he : e.Prime) (hc : CycExt e F E) {L1 : Fld} [NumberField L1] (hr : DworkFamily.St.IsRep F r)
    {τ : G} (hτ : τ ∈ Gal F) (hτE : τ ∉ Gal E) (hτL : τ ∈ Gal L1) (hrτ : r τ = 1) {M : Multiset (Cl F)}
    {B : Finset ℕ} (hM : ∀ Q (hQ : Q.IsMaximal), Off B Q → GoodM M (pl F Q hQ) ∧
      ∀ g, IsFrob F Q g → g ∈ Gal L1 → ∀ x ∈ P M (pl F Q hQ), x ∈ FrobeniusParameters ι r g)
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
  have near : ∀ x ∈ P M (pl F Q hQ), ‖ι.symm x - 1‖ ≤ δ / (δ + 4) := fun x hxM => by
    obtain ⟨x', hx', rfl⟩ := Multiset.mem_map.1 (hx φ hφ hφL x hxM)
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
  have a := near _ m1
  have b := near _ m2
  rw [map_mul] at b
  have t1 : ‖ι.symm (z ^ k) - 1‖ * ‖ι.symm y‖ ≤ δ / (δ + 4) + δ / (δ + 4) := by
    rw [← norm_mul, show (ι.symm (z ^ k) - 1) * ι.symm y =
      (ι.symm (z ^ k) * ι.symm y - 1) - (ι.symm y - 1) by ring]
    exact (norm_sub_le _ _).trans (add_le_add b a)
  have t2 : 1 - δ / (δ + 4) ≤ ‖ι.symm y‖ := by
    have := norm_sub_le (ι.symm y) (ι.symm y - 1)
    rw [sub_sub_cancel, norm_one] at this
    linarith
  have t3 : δ * (1 - δ / (δ + 4)) ≤ δ / (δ + 4) + δ / (δ + 4) :=
    le_trans (mul_le_mul (hδ' _ hzk) t2 (by rw [sub_nonneg, div_le_one (by positivity)]; linarith)
      (norm_nonneg _)) t1
  field_simp at t3
  nlinarith

theorem desc (hbc : ArtinGalois.BEnd.InCycBC) (hai : ArtinGalois.BEnd.CyclicWeakAutomorphicInduction) (hs : ArtinGalois.BEnd.StrongMultiplicityOneUnitarySums₂) (hF : IsTotallyComplexField F) (he : e.Prime)
    (hc : CycExt e F E) {L1 : Fld} [NumberField L1] (hr : DworkFamily.St.IsRep F r)
    {τ : G} (hτ : τ ∈ Gal F) (hτE : τ ∉ Gal E) (hτL : τ ∈ Gal L1) (hrτ : r τ = 1) {M : Multiset (Cl F)}
    {B : Finset ℕ} (hM : ∀ Q (hQ : Q.IsMaximal), Off B Q → GoodM M (pl F Q hQ) ∧
      ∀ g, IsFrob F Q g → g ∈ Gal L1 → ∀ x ∈ P M (pl F Q hQ), x ∈ FrobeniusParameters ι r g)
    {X : Multiset (Cl E)} (hX : X ≤ bc hbc hF he hc M) :
    ∃ J ≤ M, ∀ Q (hQ : Q.IsMaximal), RegularReciprocity.St.UnrAt F Q r → Dec Q ⊓ Gal F ≤ Gal E → Ine Q ⊓ Gal F ≤ Gal E →
      (∀ h ∈ Gal F, FormalSumMatchesAt ι r E X (h • Q)) → FormalSumMatchesAt ι r F J Q := by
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
    fun hk _ a b => disj he hc hr hτ hτE hτL hrτ hM hk a b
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
  obtain ⟨hgS, hPS⟩ := induction_parameters_of_powers hai hF he hc X hQ hI hg (FrobeniusParameters ι r g) fun w hw => by
    obtain ⟨h', hh', hQ', rfl, hfr, -⟩ := (places_over_place he hc (pow_gal he hc) hQ hI hg w hw).2.2
    refine ⟨((hm h' hh').2 hQ').1, ?_⟩
    rw [((hm h' hh').2 hQ').2 _ hfr, frobeniusParameters_pow hr ((Gal F).mul_mem ((Gal F).mul_mem hh' hg.1) ((Gal F).inv_mem hh')),
      frobeniusParameters_conj hr hg.1 hh']
  have hgJ : GoodM J (pl F Q hQ) := fun c h => hgS c (Multiset.mem_filter.1 h).1
  have h2 := P_tws_eq_mulW he hc J hQ hI hg hgJ
  rw [← hdec, hPS, CyclicCharacterFrobeniusParams, if_pos hgE, multisetPairwiseMul_replicate_one, multisetPairwiseMul_replicate_one] at h2
  refine formalSumMatchesAt_of_param_eq hr hQ hu hgJ hg (Multiset.ext.2 fun x => ?_)
  have := congrArg (Multiset.count x) h2
  rw [Multiset.count_nsmul, Multiset.count_nsmul] at this
  exact (Nat.eq_of_mul_eq_mul_left he.pos this).symm

end ArtinGaloisProofs.b1_b91
