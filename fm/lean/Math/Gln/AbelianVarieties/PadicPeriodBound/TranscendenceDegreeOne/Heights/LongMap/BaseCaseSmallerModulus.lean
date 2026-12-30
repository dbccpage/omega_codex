import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.LongMap.BaseCaseCarriers
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.Main
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.LongMap.FixedOrthogonalSums

open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Ca
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems HadamardCones
open JetModuleSystems MumfordTateTateForms.LG Classical Cx Function
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type}
  [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
variable {v : Win c.F} {N N' M M' R R' s s' μ μ' : ℕ → ℕ} {i a i' a' x x' : ℕ} {e e' : BoxSides c.b c.V} {h h' : c.IntegralMapPair}
theorem arrow_smaller_modulus (z : CarrierHypotheses v) {S S'} {F F' : _ → CarrierSpace v e} (r : Rl S F s M) (r' : Rl S' F' s' M') (d : IsPowerInCellRange (c := c) N) (d' : ∀ᶠ j in c.UU, N' j ∣ N j ∧ μ j ∣ N' j ∧ μ' j ∣ N' j) (n : x ≠ x')
    (m₄ : k1 v N μ i a x True ∈ S) (m₂ : k1 v N μ' i a x' True ∈ S') (A : Arr (Tm v e (sg c x x')) (F (k1 v N μ i a x True)) (F' (k1 v N μ' i a x' True))) :
    Arr (Tm v e (sg c x x')) (F (k1 v N' μ i a x True)) (F' (k1 v N' μ' i a x' True)) := by
  rcases c.b.U.em fun j => N' j = N j with q | q
  · rwa [k1, k1, k1_ev z p1_inj q, k1_ev z p1_inj q]
  obtain ⟨b, l₁, l₂⟩ : ∃ b, x < b ∧ x' < b := ⟨x + x' + 1, by omega, by omega⟩
  have d₁ : IsPowerInCellRange (c := c) N' := (d'.and d).mono fun _ a => a.1.1.trans a.2
  have uN' : IsBoundedMultiplier₂ c (uN N') := upperBound_of_modulus_lt_pow (by
    filter_upwards [q, d, d', pos_N d] with j q d d' p
    exact ((Nat.le_of_dvd p d'.1).lt_of_ne q).trans_le (Nat.le_of_dvd (NeZero.pos _) d))
  have ce := sh_cen (boundedMultiplier_one (c := c)) (const_notMem_singleton_of_ne n)
  have fr := r'.free z p1_inj m₂ d (one_lt' l₂) fun _ => rfl
  obtain ⟨m₅, g₂⟩ := r.ch z p1_inj m₄ uN' (one_lt' l₁) (modn z.H z.I d (d'.mono fun _ a => ⟨a.1, fun _ => a.2.1⟩) p1_inj fun _ => ⟨l₁, rfl⟩)
  have A := arrow_left_of_chain_shears A n l₁ l₂ uN' (one_lt' l₁) n.symm fr (fun _ => r.off z p1_inj m₄ boundedMultiplier_one (spareCopy_notMem (one_lt' l₂)) fun _ => n)
    (fun _ => r'.off z p1_inj m₂ uN' (spareCopy_notMem (one_lt' l₁)) fun _ => n.symm) g₂
  have e₁ := fun y => r.off z p1_inj m₅ uN' (spareCopy_notMem (a := y) (one_lt' l₂)) fun _ => n
  refine (r'.ch z p1_inj m₂ uN' (one_lt' l₂) (modn z.H z.I d (d'.mono fun _ a => ⟨a.1, fun _ => a.2.2⟩) p1_inj fun _ => ⟨l₂, rfl⟩)).2.right (fun y => ?_)
    (perp_orb uN' (one_lt' l₁) (one_lt' l₂) (r.free z p1_inj m₅ d₁ (one_lt' l₁) fun _ => rfl) (fun _ => r'.off z p1_inj m₂ boundedMultiplier_one (spareCopy_notMem (one_lt' l₁)) fun _ => n.symm) e₁ A.perp)
  have gg := le_spareCopy (b := b) (a := y) (x := x')
  have o₂ : ∀ w ∈ ({x, x'} : Set ℕ), (fun _ => sp b y x') w ∉ ({x, x'} : Set ℕ) := fun _ _ => by rintro (e | e) <;> simp only [Set.mem_singleton_iff] at e <;> omega
  have s₁ := sh_sl uN' (spareCopy_notMem (a := y) (one_lt' l₂))
  have s₂ := sh_sl uN' o₂
  have e₂ := ((r.km z p1_inj m₅ (sh_cen uN' o₂) s₂).2.symm.trans (congrArg F (carrier_of_smaller_modulus z.H z.I s₂ d₁ p1_inj)))
  have e₃ := (r'.km z p1_inj m₂ (sh_cen uN' o₂) s₂).2.symm.trans ((congrArg F' (carrier_congr_of_rows_eq z.H z.I s₂ s₁ (inj p1_inj) ((c.J_top.eventually_gt_atTop (sp b y x')).mono fun j l t α => by
    rw [sh_row (by omega : x' < _) l, sh_row (by omega : x' < _) l]; simp))).trans (r'.km z p1_inj m₂ (sh_cen uN' (spareCopy_notMem (one_lt' l₂))) s₁).2)
  have e₄ := move_comp_eq_of_mul_eq (v := v) (e := e) ce.1 s₁.1 s₂.1 ce.1 ((c.J_top.eventually_gt_atTop x').mono fun j l t => by
    have : (sf {x'} (sp b y) : RowCopyMatrix g δ (c.J j)) = sf {x'} fun _ => sp b y x' := by ext r r'; by_cases e : (r.2 : ℕ) = x' <;> simp [sf, e]
    simp only [sh, this, Pi.one_apply, one_smul, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]
    rw [shift_mul_shift_eq_zero (X := {x, x'}) (X' := {x}) (f := fun _ => sp b y x') fun _ _ => (by omega : sp b y x' ≠ x), shiftMatrix_pair n l, smul_add, _root_.smul_zero]; abel)
  have i₁ := transport_isometry (v := v) (e := e) s₁.1
  refine ⟨A.iso, by rw [← A.perp, ← i₁.cone_inner_map_map _ (F' _), e₁], by rw [← e₃, ← e₄, A.fix, e₃], ?_⟩
  have := e₄ (F (k1 v N' μ i a x True) ⊞₂ F' (k1 v N μ' i a x' True))
  rw [A.sum, i₁.box, (transport_isometry s₂.1).box, e₁, e₂, e₃] at this
  exact this.symm
variable [Fact l.Prime] {H : TwoLevelData v} {t : LetterRow g δ → LetterRow g δ → ℤ} (j : H.IsPatternTable t) (S : Sds (c := c) v)
include j S
theorem TwoLevelData.IsPatternTable.bas (z : CarrierHypotheses v) (pk : LongMapSecondCondition v) (zc : HasTwistPowerCarriers v) (sj : H.IsJetSystem) (sv : H.LongMapFirstCondition) : H.Bas := fun x x' n => by
  obtain ⟨y, b, n₁, n₂, l₁, l₂, l₃⟩ : ∃ y b, x ≠ y ∧ x' ≠ y ∧ x < b ∧ x' < b ∧ y < b := ⟨x + x' + 1, x + x' + 2, by omega⟩
  have L := H.L.mono (i' := 2 * δ) (by omega)
  have L' := H.L'.mono (i' := 2 * δ) (by omega)
  have D := (L.nn z.I le_rfl).1
  have dv := H.dvd.mono fun _ a => a.1
  have d : IsPowerInCellRange (c := c) H.N := (dv.and D).mono fun _ a => a.1.trans a.2
  have q : ∀ R : ℕ → ℕ, (∀ᶠ j in c.UU, R j ∣ H.R' j) → Cell (c := c) H.R' H.N (H.N / R ^ (2 * δ)) ∧ ∀ᶠ j in c.UU, (H.N / R ^ (2 * δ)) j * R j ^ (2 * δ) = H.N j := fun R o => by
    refine eventually_and.1 ?_
    filter_upwards [o, H.dvd, pos_N d] with j o a p
    have u : R j ^ (2 * δ) * H.R' j ∣ H.N j := (mul_dvd_mul_right (pow_dvd_pow_of_dvd o _) _).trans a.2.1
    have u' := dvd_of_mul_right_dvd u
    exact ⟨⟨Nat.div_dvd_of_dvd u', Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd p u') (Nat.pos_of_dvd_of_pos u' p)) ((Nat.dvd_div_iff_mul_dvd u').2 u)⟩, Nat.div_mul_cancel u'⟩
  obtain ⟨k, e⟩ := q _ ((L.num z.I).1.mono fun _ a => a.1)
  obtain ⟨k', e'⟩ := q _ (.of_forall fun _ => dvd_rfl)
  generalize H.N / H.R ^ (2 * δ) = μ at *
  generalize H.N / H.R' ^ (2 * δ) = μ' at *
  have up : ∀ {μ}, Cell (c := c) H.R' H.N μ → Cell (c := c) H.R' (NN c H.R' (2 * δ)) μ := fun k => (k.and dv).mono fun _ a => ⟨a.1.1.trans a.2, a.1.2⟩
  have r := rl1 z L.l0 L'.1 H.le.1
  have r' := rl0 z L'.l0
  have A := arrow_smaller_modulus z r r' D (((dv.and k).and k').mono fun _ a => ⟨a.1.1, a.1.2.1, a.2.1⟩) n₂ (dw z _ le_rfl _ _ _ _ L x' _ _ (up k)) (dw z _ le_rfl _ _ _ _ L' y _ _ (up k'))
    (ns z L' _ le_rfl _ _ _ _ L H.le.1 μ μ' x' y True (up k) (up k') ((e.and e').mono fun _ a => (a.2.trans a.1.symm).le) n₂)
  have ma := (zc _ _ _ _ _ _ _ x' L dv k).2
  have mh := (zc _ _ _ _ _ _ _ y L' dv k').2
  have mt := (zc _ _ _ _ _ _ _ x L' dv k').1
  have fa := r.fam _ ma
  have fh := r'.fam _ mh
  have ft := r'.fam _ mt
  have s := sj.see
  have c₁ := k.mono fun _ a (_ : ShapedRows g δ (2 * δ) (2 * δ)) => a.1
  have g₁ := sv true 0 (by omega) δ le_rfl x y _ n₁ fa fun h u p => by
    obtain ⟨U, -, a, b⟩ := z.Mo.lift _ _ _ _ L.1 L'.1 H.le.1
    have f := (isCarrier_carrier ma).1.1
    rw [((a _ f).2 _).1 ((up_iff_eq_lift z L.1 L'.1 H.le.1 f _).2 rfl), ← b h _ u, (pk _ _ _ _ _ _ _ _ 0 δ x y L.l0 d p1_inj c₁ ma).1 (fun _ => n₂) h u p]
  have g₂ := sv true 0 (by omega) δ le_rfl x x' _ n fh ((pk _ _ _ _ _ _ _ _ 0 δ x x' L'.l0 d p1_inj (k'.mono fun _ a _ => a.1) mh).1 fun _ => n₂.symm)
  have g₃ := sv true 0 (by omega) δ le_rfl x x' _ n ft ((pk _ _ _ _ _ _ _ _ 0 δ x x' L'.l0 d p1_inj (k'.mono fun _ a _ => a.1) mt).1 fun _ => n)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ r r', |t r r'| ≤ (m + 1 : ℕ) := ⟨∑ p : _ × _, (t p.1 p.2).natAbs, fun r r' => by
    have := Finset.single_le_sum (f := fun p : _ × _ => (t p.1 p.2).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (r, r'))
    rw [Int.abs_eq_natAbs]; exact_mod_cast this.trans (Nat.le_succ _)⟩
  have g₄ := j.car S n₁ (r'.see.cn.box mh mt) (arrangement_fixed z d (k'.mono fun _ a => a.1) n₁ m t hm)
  rw [TwoLevelData.hi, r'.box mh mt] at g₄
  have iat := inner_lift_carrier_eq_zero z L.l0 L'.l0 H.le.1 p1_inj p1_inj ma mt fun _ _ => n.symm
  have iht := (r'.see.ip mh mt).trans (rowCarrier_sum_elim_and_inner_eq_zero z.H z.I (sum_elim_injective_of_ne p1_inj p1_inj fun _ _ => n₁.symm)).2
  have p₁ := InClosedConvexHull.perp (A := {_, _}) (fun n => transport_isometry (unit_family_shift_spareCopy boundedMultiplier_one (one_lt' l₂) n)) (r.free z p1_inj ma d (one_lt' l₂) fun _ => rfl) (Set.forall_mem_insert.2
    ⟨⟨fun _ => r'.off z p1_inj mh boundedMultiplier_one (spareCopy_notMem (one_lt' l₂)) fun _ => n₂.symm, A.perp.ge⟩, Set.forall_mem_singleton.2
      ⟨fun _ => r'.off z p1_inj mt boundedMultiplier_one (spareCopy_notMem (one_lt' l₂)) fun _ => n, iat.ge⟩⟩)
  have p₂ := (Set.pair_comm _ _ ▸ p₁).assoc
  have ce := sh_cen (boundedMultiplier_one (c := c)) (const_notMem_singleton_of_ne n₂)
  have iT : Iso (H.TransformOnJets (sg c x' y)) := c.K.S.op_iso _ (quasiInvertible_of_isUnit ((S.cen _ H.s.mem H.o _ ce).mono fun _ a => a.1))
  have iG := (sj.iso true 0 (by omega) δ le_rfl x x' n).1
  have iG' := (sj.iso true 0 (by omega) δ le_rfl x y n₁).1
  have fΩ := s.cn.box fa (s.cn.box fh ft)
  have t₁ := j.tm _ _ ce fΩ
  rw [p₁.assoc.1, A.iso.box, A.sum, r'.off z p1_inj mt boundedMultiplier_one (const_notMem_singleton_of_ne n₂) fun _ => n, ← p₁.assoc.1] at t₁
  have t₂ := (congrArg _ (map_box_of_mem₂ s fa (s.cn.box fh ft))).trans ((iG'.box _ _).trans ((congrArg₂ _ g₁ g₄).trans (map_box_of_mem₂ s fa (s.cn.box fh ft)).symm))
  have t₃ := iG'.1.injective (iT.1.injective ((j.shear_commutation_relation S n n₁ n₂ _).symm.trans ((congrArg _ t₁.symm).trans (t₂.trans (t₁.trans (congrArg _ t₂.symm))))))
  rw [box_comm (cr _ _ _ (k1 _ _ _ _ _ y _)), p₂.1, box_comm] at t₃
  refine ⟨iG, (s.ip fa ft).trans iat, g₃, ?_⟩
  rw [← map_box_of_mem₂ s fa ft]
  refine last_abs s iG fh (s.cn.box fa ft) ((coneInner_comm _ _).trans (p₂.2.2.1.trans ((coneInner_comm _ _).trans iht))) g₂ t₃ (fun a => ?_) (r'.free z p1_inj mh d (one_lt' l₃) fun _ => rfl)
  obtain ⟨T, o, u⟩ := sj.tm {y} (sp b a) (spareCopy_notMem (one_lt' l₃))
  refine ⟨((tl z L'.l0).cen _ (sh_cen boundedMultiplier_one (spareCopy_notMem (one_lt' l₃)))).2.1.1 fh, ?_, T, o, u true 0 (by omega) δ le_rfl x n₁ x' n fun _ _ => (l₂.trans_le le_spareCopy).ne'⟩
  rw [(transport_isometry (unit_family_shift_spareCopy boundedMultiplier_one (one_lt' l₃) a)).box, r.off z p1_inj ma boundedMultiplier_one (spareCopy_notMem (one_lt' l₃)) fun _ => n₂, r'.off z p1_inj mt boundedMultiplier_one (spareCopy_notMem (one_lt' l₃)) fun _ => n₁]

end TranscendenceDegreeOne.E.Ca
