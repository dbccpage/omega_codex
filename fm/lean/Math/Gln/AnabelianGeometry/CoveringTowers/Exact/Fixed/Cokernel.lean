import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Matlis
import Gln.AnabelianGeometry.CoveringTowers.Exact.Fixed.Density

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Fixed

open Characters Topology Tower.Profinite

theorem exists_primitive_relation {R V ι : Type*} [CommRing R] [IsDomain R] [WfDvdMonoid R] [AddCommGroup V]
    [Module R V] [Module.IsTorsionFree R V] [Fintype ι] {v : ι → V} (hv : ¬LinearIndependent R v) {c : R}
    (hc : ¬IsUnit c) : ∃ a : ι → R, ∑ i, a i • v i = 0 ∧ ∃ i, ¬c ∣ a i := by
  obtain ⟨a, ha, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hv
  induction a using (InvImage.wf (fun a : ι → R => a i) wellFounded_dvdNotUnit).induction with | _ a ih
  by_cases h : ∀ i, c ∣ a i
  · choose b hb using h
    simp only [hb, mul_smul, ← Finset.smul_sum, smul_eq_zero, mul_ne_zero_iff] at ha hi
    exact ih b ⟨hi.2, c, hc, (hb i).trans (mul_comm _ _)⟩ (ha.resolve_left hi.1) hi.2
  · exact ⟨a, ha, not_forall.1 h⟩

variable {p g : ℕ} [Fact p.Prime]

theorem exists_constant_relation {T : Type} [CommGroup T] [TopologicalSpace T] [IsProP p T] (K : Crowell p T)
    (v : Fin K.rank → K.module) (h : HoldsNearIdentity fun φ : T →ₜ* T => ∃ f : K.module → K.module,
      Crowell.IsSemilinear φ f ∧ ∀ i, ∃ w : K.module, f (v i) - v i = p • w) :
    ∃ c : Fin K.rank → ℤ_[p], (∃ i, ¬(p : ℤ_[p]) ∣ c i) ∧ ∃ w : K.module, ∑ i, c i • v i = p • w := by
  have := K.isFree
  obtain ⟨_, _, _⟩ := IsFree.profinite p T
  obtain ⟨a, ha, i, hi⟩ := exists_primitive_relation (v := v) (fun hv => by
    have := hv.fintype_card_le_finrank
    rw [K.finrank_module, Fintype.card_fin] at this
    have := K.rank_pos
    omega) (Iwasawa.prime_p p T).not_isUnit
  obtain ⟨N, t, ht⟩ : ∃ N t, ¬(p : ℤ_[p]) ∣ (Iwasawa.proj p N (a i)).coeff t := by
    simpa only [not_forall] using mt p_dvd_of_forall_coeff hi
  refine ⟨fun i => (Iwasawa.proj p N (a i)).coeff t, ⟨i, ht⟩, ?_⟩
  simp only [← Nat.cast_smul_eq_nsmul (Iwasawa p T)]
  refine K.exists_eq_smul_of_dvd fun l => ?_
  simp only [map_sum, l.map_smul_of_tower]
  refine p_dvd_sum_coeff_smul (h.mono fun φ ⟨f, hf, hfix⟩ => ?_) N t
  have h₀ := congrArg (fun v => l (hf.toLinearMap v)) ha
  simp only [map_sum, map_zero] at h₀
  rw [← dvd_sub_right (h₀ ▸ dvd_zero _ : (p : Iwasawa p T) ∣ ∑ i, l (hf.toLinearMap (a i • v i))),
    ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ => ?_
  obtain ⟨w, hw⟩ := hfix i
  rw [hf.coe_toLinearMap, hf.map_smul, map_smul, smul_eq_mul, mul_comm, ← sub_mul, ← map_sub, hw, map_nsmul,
    nsmul_eq_mul, mul_assoc]
  exact dvd_mul_right _ _

theorem map_smul_eq_toZMod_mul {V : Type*} [AddCommGroup V] [Module ℤ_[p] V] (f : V →+ ZMod p) (c : ℤ_[p])
    (v : V) : f (c • v) = c.toZMod * f v := by
  obtain ⟨d, hd⟩ := (toZMod_eq_zero_iff (c := c - (c.toZMod.val : ℤ_[p]))).1
    (by rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self])
  conv_lhs => rw [eq_add_of_sub_eq hd, add_smul, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  simp only [map_add, map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val]

variable {G : ProfiniteGrp.{0}} {Φ : Extension (SurfaceGroup p g) G} {e : Φ.group}

omit [Fact p.Prime] in
theorem holdsNearIdentity_pow (he : ∀ j ≠ 0, ∀ x, layerAction Φ (e ^ j) x = x → x = 1) :
    HoldsNearIdentity fun φ => ∃ j : ℕ, layerAction Φ (e ^ j) = φ := fun N => by
  have : ∀ᶠ c in 𝓝 (1 : Φ.group), ∀ y ∈ Set.univ, layerAction Φ c y / y ∈ N :=
    isCompact_univ.eventually_forall_of_forall_eventually fun y _ =>
      (N.isOpen.preimage ((continuous_layerAction Φ).div' continuous_snd)).mem_nhds (by simp [layerAction_one])
  obtain ⟨O, hO⟩ := exists_openNormal_subset this
  exact ⟨_, ⟨_, rfl⟩, he _ (finiteIndex_of_isOpen O.isOpen).index_ne_zero,
    fun y => hO (O.toSubgroup.pow_index_mem e) y trivial⟩

theorem hasFiniteCoinvariants_act (M : Model Φ) (he : ∀ j ≠ 0, ∀ x, layerAction Φ (e ^ j) x = x → x = 1) :
    HasFiniteCoinvariants (act e : Module.End (ZMod p) (DualModule Φ)) := by
  let R : Submodule (ZMod p) (DualModule Φ) := LinearMap.range (act e - 1)
  have hR (j : ℕ) (s : DualModule Φ) : R.mkQ (act (e ^ j) s) = R.mkQ s := by
    induction j with
    | zero => rw [pow_zero, map_one, Module.End.one_apply]
    | succ j ih =>
      rw [← ih, pow_succ', map_mul]
      exact (Submodule.Quotient.eq R).2 ⟨act (e ^ j) s, rfl⟩
  suffices Module.Finite (ZMod p) (DualModule Φ ⧸ R) by
    have := Module.finite_of_finite (ZMod p) (M := DualModule Φ ⧸ R)
    refine ⟨_, Set.finite_range (Quotient.out : DualModule Φ ⧸ R → _), fun s => ?_⟩
    obtain ⟨t, ht⟩ := (Submodule.Quotient.eq R).1 (Submodule.Quotient.mk_out (R.mkQ s)).symm
    exact ⟨t, R.mkQ s, (sub_sub_cancel s _).symm.trans (congrArg _ ht.symm)⟩
  rw [← Module.finite_dual_iff, ← Module.rank_lt_aleph0_iff, ← not_le]
  intro hrank
  obtain ⟨l, hl⟩ := exists_linearIndependent_of_le_rank (n := M.complex.rank)
    (Cardinal.natCast_le_aleph0.trans hrank)
  choose v hv using fun i => M.exists_duality_apply_eq (l i ∘ₗ R.mkQ)
  obtain ⟨c, ⟨i, hi⟩, hc⟩ := exists_constant_relation M.complex v <| (holdsNearIdentity_pow he).mono <| by
    rintro _ ⟨j, rfl⟩
    refine ⟨_, M.action.isSemilinear _, fun i => M.forall_duality_eq_zero_iff.1 fun s => ?_⟩
    rw [map_sub, M.duality_rep, hv, hv, LinearMap.comp_apply, ← hR j, Representation.self_inv_apply]
    exact sub_self _
  refine hi (toZMod_eq_zero_iff.1 (Fintype.linearIndependent_iff.1 hl (fun i => (c i).toZMod)
    (R.linearMap_qext (LinearMap.ext fun s => ?_)) i))
  simpa only [map_sum, map_smul_eq_toZMod_mul, hv, LinearMap.comp_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] using M.forall_duality_eq_zero_iff.2 hc s

end MainClauses.AnabelianReciprocity.Tower.Exact.Fixed
