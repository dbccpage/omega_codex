import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.UniformisersDigits
namespace ArtinSoluble.C.Zeta.TateFactorsClassNumber.Lat
open Rec Rec.LF Function Module IsLocalRing
variable {p : ℕ} [hp : Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem surjective_of_isometry {X : Type} [MetricSpace X] [CompactSpace X] {f : X → X} (h : Isometry f) : Surjective f := fun a => by
  refine (isCompact_range h.continuous).isClosed.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨_, φ, mono, t⟩ := CompactSpace.tendsto_subseq fun n => f^[n] a
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 t.cauchySeq ε hε
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (mono N.lt_add_one)
  have it : ∀ n x y, dist (f^[n] x) (f^[n] y) = dist x y := fun n => by induction n <;> simp [*, h.dist_eq]
  have := hN N le_rfl (N + 1) N.le_succ
  rw [comp_apply, comp_apply, hk, add_assoc, iterate_add_apply, it, iterate_succ_apply'] at this
  exact ⟨_, ⟨_, rfl⟩, this⟩

theorem norm_card {a : ℤ_[p]} (h : a ≠ 0) : ‖(Nat.card (ℤ_[p] ⧸ Ideal.span {a}) : ℤ_[p])‖ = ‖a‖ := by
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h PadicInt.irreducible_p
  rw [Ideal.span_singleton_mul_left_unit u.isUnit, ← PadicInt.ker_toZModPow,
    Nat.card_congr (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective _)).toEquiv]
  simp

theorem norm_det {M : Type} [AddCommGroup M] [Module ℤ_[p] M] (e : Basis ι ℤ_[p] M) {x : ι → M} (h : LinearIndependent ℤ_[p] x) :
    ‖e.det x‖ = ‖(Nat.card (M ⧸ Submodule.span ℤ_[p] (.range x)) : ℤ_[p])‖ := by
  obtain ⟨b, hb⟩ : ∃ b : Basis ι ℤ_[p] (Submodule.span ℤ_[p] (.range x)), x = fun i => (b i).1 := ⟨.span h, by simp⟩
  generalize Submodule.span ℤ_[p] (.range x) = N at b hb
  subst hb
  have r : finrank ℤ_[p] N = finrank ℤ_[p] M := by rw [finrank_eq_card_basis b, finrank_eq_card_basis e]
  have := congr($((e.det.compLinearMap N.subtype).eq_smul_basis_det (N.smithNormalFormBotBasis e r)) b)
  simp only [AlternatingMap.compLinearMap_apply, AlternatingMap.smul_apply, Submodule.subtype_apply,
    Submodule.smithNormalFormBotBasis_def, AlternatingMap.map_smul_univ, smul_eq_mul] at this
  rw [this, Nat.card_congr (N.quotientEquivPiSpan e r).toEquiv, Nat.card_pi, norm_mul, norm_mul,
    PadicInt.isUnit_iff.1 (Basis.isUnit_det _ _), PadicInt.isUnit_iff.1 (Basis.isUnit_det _ _)]
  simp [norm_card (Submodule.smithNormalFormCoeffs_ne_zero e r _)]

variable {K A : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] [AddCommGroup A]

theorem exists_basis (b : Basis ι ℚ_[p] K) (hb : ∀ a, ‖a‖ ≤ 1 ↔ ∀ i, ‖b.repr a i‖ ≤ 1) (Λ : AddSubgroup K) {n : ℕ} (hn : n ≠ 0)
    (le : B (n : K) ≤ Λ) (fin : (B (n : K)).relIndex Λ ≠ 0) : ∃ e : Basis ι ℚ_[p] K,
      (∀ a, a ∈ Λ ↔ ∃ z : ι → ℤ_[p], ∑ i, (z i : ℚ_[p]) • e i = a) ∧
      ‖b.det e‖ * ‖((B (n : K)).relIndex Λ : ℚ_[p])‖ = ‖(n : ℚ_[p])‖ ^ Fintype.card ι := by
  obtain ⟨_, sm⟩ : ∃ _ : Module ℤ_[p] K, ∀ (z : ℤ_[p]) (a : K), z • a = (z : ℚ_[p]) • a :=
    ⟨.compHom K (algebraMap ℤ_[p] ℚ_[p]), fun _ _ => rfl⟩
  have : IsScalarTower ℤ_[p] ℚ_[p] K := .of_algebraMap_smul fun z a => (sm z a).symm
  have nn : ∀ m : ℕ, ‖(m : K)‖ = ‖(m : ℚ_[p])‖ := fun m => by rw [← norm_algebraMap' K (m : ℚ_[p]), map_natCast]
  have n0 : (n : ℚ_[p]) ≠ 0 := mod_cast hn
  have ball : ∀ {c : ℚ_[p]}, c ≠ 0 → ∀ a, a ∈ Submodule.span ℤ_[p] (.range fun i => c • b i) ↔ ‖a‖ ≤ ‖c‖ := fun {c} hc a => by
    obtain ⟨a, rfl⟩ : ∃ x, c • x = a := ⟨_, smul_inv_smul₀ hc a⟩
    rw [norm_smul, mul_le_iff_le_one_right (norm_pos_iff.2 hc), hb, Submodule.mem_span_range_iff_exists_fun]
    simp only [sm, smul_comm _ c, ← Finset.smul_sum, smul_right_inj hc]
    exact ⟨fun ⟨z, e⟩ i => by rw [← e, b.repr_sum_self]; exact (z i).2, fun h => ⟨fun i => ⟨_, h i⟩, b.sum_repr a⟩⟩
  obtain ⟨L, rfl⟩ : ∃ L : Submodule ℤ_[p] K, L.toAddSubgroup = Λ := by
    have cl := Λ.isClosed_of_isOpen (Λ.isOpen_of_mem_nhds (Filter.mem_of_superset
      (Metric.closedBall_mem_nhds 0 (norm_pos_iff.2 n0)) fun x h => le (by simpa [nn] using h)))
    refine ⟨⟨Λ.toAddSubmonoid, fun z a h => ?_⟩, rfl⟩
    rw [sm]
    exact PadicInt.denseRange_natCast.induction_on (p := fun z : ℤ_[p] => (z : ℚ_[p]) • a ∈ Λ) z
      (cl.preimage (continuous_subtype_val.smul continuous_const)) fun m => by
        rw [PadicInt.coe_natCast, Nat.cast_smul_eq_nsmul]; exact Λ.nsmul_mem h m
  obtain ⟨x, hx⟩ : ∃ x : ι → L, ∀ i, x i = (n : ℚ_[p]) • b i :=
    ⟨fun i => ⟨_, le (((ball n0 _).1 (Submodule.subset_span ⟨i, rfl⟩)).trans (nn n).ge)⟩, fun _ => rfl⟩
  have ex : L.subtype ∘ x = b.isUnitSMul fun _ => n0.isUnit := funext fun i => by simp [hx, Basis.isUnitSMul_apply]
  have f0 := Nat.cast_ne_zero (R := ℚ_[p]).2 fin
  have : L.IsLattice ℚ_[p] := ⟨(Submodule.fg_span (Set.finite_range _)).of_le fun a h => (ball (div_ne_zero n0 f0) a).2 (by
      rw [norm_div, le_div_iff₀' (norm_pos_iff.2 f0)]
      simpa [nn] using (B (n : K)).nsmul_relIndex_mem (K := L.toAddSubgroup) h),
    top_unique ((b.isUnitSMul fun _ => n0.isUnit).span_eq.ge.trans (Submodule.span_mono (by
      rw [← ex]; exact Set.range_subset_iff.2 fun i => (x i).2)))⟩
  have : Free ℤ_[p] L := Submodule.IsLattice.free ℚ_[p] L
  have e := (Free.chooseBasis ℤ_[p] L).reindex (((Free.chooseBasis ℤ_[p] L).extendOfIsLattice ℚ_[p]).indexEquiv b)
  obtain ⟨E, hE⟩ : ∃ E : Basis ι ℚ_[p] K, ∀ i, E i = e i := ⟨e.extendOfIsLattice ℚ_[p], by simp⟩
  refine ⟨E, fun a => e.mem_submodule_iff'.trans (by simp only [hE, sm, eq_comm]), ?_⟩
  have d := norm_det e (x := x) (.of_comp L.subtype (by rw [ex]; exact (Basis.linearIndependent _).restrict_scalars' ℤ_[p]))
  have idx : Nat.card (L ⧸ Submodule.span ℤ_[p] (.range x)) = (B (n : K)).relIndex L.toAddSubgroup := by
    refine congrArg AddSubgroup.index (a₁ := (Submodule.span ℤ_[p] (.range x)).toAddSubgroup) (AddSubgroup.ext fun a => ?_)
    change a ∈ Submodule.span _ _ ↔ ‖a.1‖ ≤ ‖(n : K)‖
    rw [nn, ← ball n0]
    simp [Submodule.mem_span_range_iff_exists_fun, Subtype.ext_iff, hx]
  have rep : ∀ (a : L) i, E.repr a i = e.repr a i := fun a i => by
    conv_lhs => rw [← e.sum_repr a]
    simp only [Submodule.coe_sum, Submodule.coe_smul, sm, ← hE, E.repr_sum_self]
  have dd : E.det (fun i => x i) = e.det x := by
    rw [Basis.det_apply, Basis.det_apply]
    exact (congrArg Matrix.det (Matrix.ext fun i j => rep _ _)).trans (PadicInt.Coe.ringHom.map_det (e.toMatrix x)).symm
  have := congr(‖$(b.det.eq_smul_basis_det E) fun i => x i‖)
  rw [AlternatingMap.smul_apply, dd, norm_smul, ← PadicInt.norm_def, d, idx, PadicInt.norm_def, PadicInt.coe_natCast] at this
  simp [← this, hx, AlternatingMap.map_smul_univ, Basis.det_self]

theorem norm_pred {f : ℕ} (h : 0 < f) {d : ℕ} (hd : d ∣ p ^ f - 1) : ‖(d : ℚ_[p])‖ = 1 :=
  Padic.norm_natCast_eq_one_iff.2 ((((Nat.coprime_self_sub_right (Nat.one_le_pow _ _ hp.out.pos)).2
    (Nat.coprime_one_right _)).coprime_dvd_left (dvd_pow_self p h.ne')).coprime_dvd_right hd)

theorem exists_units [FiniteDimensional ℚ_[p] K] (U : Unif p K) (b : Basis ι ℚ_[p] K) (hb : ∀ a, ‖a‖ ≤ 1 ↔ ∀ i, ‖b.repr a i‖ ≤ 1)
    (val : AddChar A K) (inj : Injective val) (one : ∀ u, ‖val u‖ = 1) (surj : ∀ a, ‖a‖ = 1 → ∃ u, val u = a) (lg : A →+ K)
    (iso : ∀ u, ‖val u - 1‖ < ‖(p : K)‖ → ‖lg u‖ = ‖val u - 1‖) : ∃ e : Basis ι ℚ_[p] K, (∀ i, ∃ u, ‖val u - 1‖ < 1 ∧ lg u = e i) ∧
      (∀ u, ∃ z : ι → ℤ_[p], ∑ i, (z i : ℚ_[p]) • e i = lg u) ∧
      ‖b.det e‖ = ‖(Nat.card lg.ker : ℚ_[p])‖ * ‖(Nat.card (ResidueField (O K)) : ℚ_[p])‖ := by
  have := proper p K
  have sub : ∀ u v, ‖val (u - v) - 1‖ = ‖(val u - 1) - (val v - 1)‖ := fun u v => by
    rw [← mul_one ‖val _ - 1‖, ← one v, ← norm_mul, sub_mul, ← val.map_add_eq_mul]; simp
  obtain ⟨V, hV⟩ : ∃ V : K → AddSubgroup A, ∀ {c u}, u ∈ V c ↔ ‖val u - 1‖ ≤ ‖c‖ :=
    ⟨fun c => .ofSub {u | ‖val u - 1‖ ≤ ‖c‖} ⟨0, by simp⟩ fun u hu v hv => by
      rw [← sub_eq_add_neg]; exact (sub u v).trans_le ((B c).sub_mem hu hv), .rfl⟩
  have eqv : ∀ {c : K}, ‖c‖ < 1 → ∃ E : V c ≃ B c, ∀ u, E u = val u - 1 := fun {c} h =>
    ⟨.ofBijective (fun u => ⟨val u - 1, hV.1 u.2⟩) ⟨fun u v e => Subtype.ext (inj (sub_left_inj.1 congr($e.1))), fun a => by
      have lt : ‖a.1‖ < ‖(1 : K)‖ := by simpa using (mem_B.1 a.2).trans_lt h
      obtain ⟨u, e⟩ := surj (a + 1) (by rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm lt.ne, max_eq_right lt.le, norm_one])
      exact ⟨⟨u, hV.2 (by simpa [e] using mem_B.1 a.2)⟩, by simp [e]⟩⟩, fun _ => rfl⟩
  obtain ⟨n, hn, lt, card⟩ : ∃ n : ℕ, n ≠ 0 ∧ ‖(n : K)‖ < ‖(p : K)‖ ∧ (B (n : K)).relIndex (B 1) = n ^ Fintype.card ι :=
    ⟨p ^ 2, NeZero.ne _, by simpa using pow_lt_self_of_lt_one₀ (norm_pos_iff.2 (p_ne p K)) (norm_p_lt p K) one_lt_two, by
      rw [Nat.cast_pow, relIndex_pow (p_ne p K) (norm_p_lt p K).le, relIndex_p, finrank_eq_card_basis b, pow_right_comm]⟩
  replace iso : ∀ u ∈ V n, ‖lg u‖ = ‖val u - 1‖ := fun u h => iso u ((hV.1 h).trans_lt lt)
  replace lt := lt.trans (norm_p_lt p K)
  have map : (V n).map lg = B (n : K) := by
    have mem : ∀ u ∈ V n, lg u ∈ B (n : K) := fun u h => (iso u h).trans_le (hV.1 h)
    refine (AddSubgroup.map_le_iff_le_comap.2 mem).antisymm fun a ha => ?_
    obtain ⟨E, hE⟩ := eqv lt
    have : CompactSpace (B (n : K)) := (isCompact_iff_compactSpace (s := (B (n : K) : Set K))).1 (by
      convert isCompact_closedBall (0 : K) ‖(n : K)‖; ext; simp)
    obtain ⟨x, e⟩ := surjective_of_isometry (f := fun x => ⟨_, mem _ (E.symm x).2⟩) (.of_dist_eq (E.surjective.forall₂.2 fun u v => by
      rw [Subtype.dist_eq, Subtype.dist_eq]
      simp only [dist_eq_norm, E.symm_apply_apply, hE, ← sub, ← iso _ (sub_mem u.2 v.2), map_sub])) ⟨a, ha⟩
    exact ⟨_, (E.symm x).2, congr($e.1)⟩
  have i₁ : (V n).relIndex (V U.π) * Nat.card (ResidueField (O K)) = n ^ Fintype.card ι := by
    obtain ⟨E, hE⟩ := eqv U.lt
    rw [← card, ← relIndex_unif U.lt U.max, ← AddSubgroup.relIndex_mul_relIndex (B (n : K)) (B U.π) (B 1)
      (fun a h => (mem_B.1 h).trans (U.max _ lt)) fun a h => (mem_B.1 h).trans (by simpa using U.lt.le)]
    refine congrArg (· * _) (Nat.card_congr (Quotient.congr E fun u v => ?_))
    simp only [QuotientAddGroup.leftRel_apply, neg_add_eq_sub, AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_sub, hV, mem_B, hE, sub]
  have i₂ : ‖((V U.π).index : ℚ_[p])‖ = 1 := by
    let o : Multiplicative A →* O K := val.toMonoidHom.codRestrict (O K) fun u => mem_O.2 (one _).le
    have : (V U.π).toSubgroup = ((residue (O K)).toMonoidHom.comp o).toHomUnits.ker := Subgroup.ext fun u => by
      rw [MonoidHom.ker_toHomUnits]
      exact (hV.trans ⟨(·.trans_lt U.lt), U.max _⟩).trans (residue_eq (o u) 1).symm
    refine norm_pred (f_pos U) ?_
    rw [← card_residue U, ← Nat.card_units, ← AddSubgroup.index_toSubgroup, this, Subgroup.index_ker]
    exact Subgroup.card_subgroup_dvd_card _
  have i₃ : Nat.card lg.ker * (B (n : K)).relIndex lg.range = (V n).relIndex (V U.π) * (V U.π).index := by
    have bot : V n ⊓ lg.ker = ⊥ := (AddSubgroup.eq_bot_iff_forall _).2 fun u h => inj (by
      simpa [show lg u = 0 from h.2, sub_eq_zero] using (iso u h.1).symm)
    rw [AddSubgroup.relIndex_mul_index fun u h => hV.2 ((hV.1 h).trans (U.max _ lt)), ← AddSubgroup.index_comap, ← map,
      AddSubgroup.comap_map_eq, ← AddSubgroup.relIndex_mul_index (le_sup_left (a := V n) (b := lg.ker)),
      AddSubgroup.relIndex_sup_left, ← AddSubgroup.inf_relIndex_right, bot, AddSubgroup.relIndex_bot_left]
  replace i₁ := congrArg (fun m : ℕ => ‖(m : ℚ_[p])‖) i₁
  replace i₃ := congrArg (fun m : ℕ => ‖(m : ℚ_[p])‖) i₃
  simp only [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, i₂, mul_one] at i₁ i₃
  rw [← i₃, mul_right_comm] at i₁
  have fin := right_ne_zero_of_mul (i₁.trans_ne (by simp [hn]))
  obtain ⟨e, mem, det⟩ := exists_basis b hb lg.range hn (map.ge.trans (AddSubgroup.map_le_range _ _)) (by simpa using fin)
  refine ⟨e, fun i => ?_, fun u => (mem _).1 ⟨u, rfl⟩, mul_right_cancel₀ fin (det.trans i₁.symm)⟩
  obtain ⟨z, hz⟩ : ∃ z : ℤ_[p], z = ((V U.π).index : ℚ_[p])⁻¹ := ⟨⟨((V U.π).index : ℚ_[p])⁻¹, by simp [i₂]⟩, rfl⟩
  obtain ⟨u, hu⟩ := (mem ((z : ℚ_[p]) • e i)).2 ⟨Pi.single i z, by rw [Fintype.sum_eq_single i] <;> simp +contextual⟩
  exact ⟨_, (hV.1 ((V U.π).nsmul_index_mem u)).trans_lt U.lt, by
    rw [map_nsmul, hu, hz, ← Nat.cast_smul_eq_nsmul ℚ_[p], smul_inv_smul₀ (norm_ne_zero_iff.1 (ne_zero_of_eq_one i₂))]⟩

end ArtinSoluble.C.Zeta.TateFactorsClassNumber.Lat
