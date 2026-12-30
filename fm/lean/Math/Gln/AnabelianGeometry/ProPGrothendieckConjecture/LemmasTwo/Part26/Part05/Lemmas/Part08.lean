import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part05

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1
open ProPGrothendieck.IR (ContinuousTwistedCocycles)
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
def pcS (p : ℕ) (V : Type) [Group V] [TopologicalSpace V] : Set (Subgroup V) := {U | U.Normal ∧ IsOpen (U : Set V) ∧ ∃ e, U.index = p ^ e}
section
variable {p : ℕ} {V : Type} [Group V] [TopologicalSpace V]
theorem exists_pow_prime_pow_mem_of_pPower_index {U : Subgroup V} (h : U ∈ pcS p V) (x : V) : ∃ k, x ^ p ^ k ∈ U := by
  obtain ⟨n, _, e, he⟩ := h
  exact ⟨e, he ▸ Subgroup.pow_index_mem U x⟩
theorem top_mem_pcS : (⊤ : Subgroup V) ∈ pcS p V := ⟨inferInstance, isOpen_univ, 0, by simp⟩
theorem normal_sInf_pcS : (sInf (pcS p V)).Normal := ⟨fun x hx g => Subgroup.mem_sInf.2 fun U hU => hU.1.conj_mem x (Subgroup.mem_sInf.1 hx U hU) g⟩
theorem isClosed_sInf_pcS [IsTopologicalGroup V] : IsClosed ((sInf (pcS p V) : Subgroup V) : Set V) := by
  rw [Subgroup.coe_sInf]
  exact isClosed_biInter fun U hU => Subgroup.isClosed_of_isOpen U hU.2.1
variable [Fact p.Prime] [IsTopologicalGroup V] [CompactSpace V]
theorem pPower_index_of_forall_pow_prime_pow_mem {U : Subgroup V} (n : U.Normal) (o : IsOpen (U : Set V)) (h : ∀ x, ∃ k, x ^ p ^ k ∈ U) : U ∈ pcS p V := by
  refine ⟨n, o, ?_⟩
  have : Finite (V ⧸ U) := Subgroup.quotient_finite_of_isOpen U o
  have q : IsPGroup p (V ⧸ U) := fun x => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨k, hk⟩ := h x
    exact ⟨k, by rw [← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).2 hk⟩
  obtain ⟨e, he⟩ := IsPGroup.iff_card.1 q
  exact ⟨e, he⟩
theorem inf_mem_pcS {U W : Subgroup V} (hU : U ∈ pcS p V) (hW : W ∈ pcS p V) : U ⊓ W ∈ pcS p V := by
  have := hU.1
  have := hW.1
  refine pPower_index_of_forall_pow_prime_pow_mem inferInstance (hU.2.1.inter hW.2.1) fun x => ?_
  obtain ⟨a, ha⟩ := exists_pow_prime_pow_mem_of_pPower_index hU x
  obtain ⟨b, hb⟩ := exists_pow_prime_pow_mem_of_pPower_index hW x
  refine ⟨a + b, ?_, ?_⟩
  · rw [pow_add, pow_mul]; exact U.pow_mem ha _
  · rw [pow_add, mul_comm, pow_mul]; exact W.pow_mem hb _
theorem exists_pPower_index_subgroup_subset_of_isOpen {W : Set V} (o : IsOpen W) (h : ((sInf (pcS p V) : Subgroup V) : Set V) ⊆ W) : ∃ U ∈ pcS p V, (U : Set V) ⊆ W := by
  obtain ⟨u, hu⟩ := CompatibilityTheory.IsCompact.elim_finite_subfamily_closed (o.isClosed_compl.isCompact) (fun i : pcS p V => ((i.1 : Subgroup V) : Set V))
    (fun i => Subgroup.isClosed_of_isOpen _ i.2.2.1) (by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro x ⟨a, b⟩
      exact a (h (Subgroup.mem_sInf.2 fun U hU => Set.mem_iInter.1 b ⟨U, hU⟩)))
  refine ⟨u.inf Subtype.val, Finset.inf_induction top_mem_pcS (fun _ a _ b => inf_mem_pcS a b) fun i _ => i.2, fun x hx => ?_⟩
  by_contra c
  exact (Set.eq_empty_iff_forall_notMem.1 hu x) ⟨c, Set.mem_iInter₂.2 fun i hi => (Finset.inf_le hi : u.inf Subtype.val ≤ i.1) hx⟩
attribute [local instance] normal_sInf_pcS
omit [Fact p.Prime] [CompactSpace V] in
theorem totallyDisconnected_quotient_sInf_pcS : TotallyDisconnectedSpace (V ⧸ sInf (pcS p V)) := by
  suffices TotallySeparatedSpace (V ⧸ sInf (pcS p V)) from inferInstance
  refine totallySeparatedSpace_iff_exists_isClopen.2 fun x y ne => ?_
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective y
  have n : u⁻¹ * v ∉ sInf (pcS p V) := fun h => ne (QuotientGroup.eq.2 h)
  rw [Subgroup.mem_sInf] at n
  push Not at n
  obtain ⟨U, hU, n⟩ := n
  have := hU.1
  have : DiscreteTopology (V ⧸ U) := QuotientGroup.discreteTopology hU.2.1
  let φ : V ⧸ sInf (pcS p V) →* V ⧸ U := QuotientGroup.lift _ (QuotientGroup.mk' U) fun z hz => (QuotientGroup.eq_one_iff z).2 (Subgroup.mem_sInf.1 hz U hU)
  have cφ : Continuous φ := (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 (continuous_quot_mk : Continuous (QuotientGroup.mk : V → V ⧸ U))
  exact ⟨φ ⁻¹' {φ u}, (isClopen_discrete _).preimage cφ, rfl, fun h => n (QuotientGroup.eq.1 (Eq.symm h))⟩
theorem index_eq_prime_pow_quotient_sInf_pcS (O : OpenSubgroup (V ⧸ sInf (pcS p V))) : ∃ e, O.toSubgroup.index = p ^ e := by
  obtain ⟨U, hU, le⟩ := exists_pPower_index_subgroup_subset_of_isOpen (p := p) (W := (QuotientGroup.mk : V → V ⧸ sInf (pcS p V)) ⁻¹' O) (O.isOpen.preimage continuous_quot_mk) (fun x hx => by
    show (x : V ⧸ sInf (pcS p V)) ∈ O
    rw [(QuotientGroup.eq_one_iff x).2 hx]
    exact O.one_mem)
  obtain ⟨e, he⟩ := hU.2.2
  have d : (O.toSubgroup.comap (QuotientGroup.mk' _)).index ∣ U.index := Subgroup.index_dvd_of_le le
  rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _), he] at d
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Fact.out).1 d
  exact ⟨k, hk⟩
theorem rel_comp_monoidHom {G H : Type} [Group G] [Group H] (f : G →* H) {g : ℕ} (a b : Fin g → G) : rel (f ∘ a) (f ∘ b) = f (rel a b) := by
  simp [rel, map_list_prod, List.map_ofFn, Function.comp_def]
theorem sf_quotient_sInf_pcS {g : ℕ} {a b : Fin g → V} (h : IsProPSurfaceGroup p a b) : IsProPSurfaceGroup p (QuotientGroup.mk' (sInf (pcS p V)) ∘ a) (QuotientGroup.mk' (sInf (pcS p V)) ∘ b) := by
  refine ⟨h.1, by rw [rel_comp_monoidHom, h.2.1, map_one], fun P _ _ hP α β e => ?_⟩
  obtain ⟨t, ⟨lc, ta, tb⟩, un⟩ := h.2.2 P hP α β e
  have km : t.ker ∈ pcS p V := pPower_index_of_forall_pow_prime_pow_mem inferInstance (lc.isOpen_fiber 1) fun x => by
    obtain ⟨k, hk⟩ := hP (t x)
    exact ⟨k, by rw [MonoidHom.mem_ker, map_pow, hk]⟩
  refine ⟨QuotientGroup.lift _ t fun x hx => Subgroup.mem_sInf.1 hx _ km, ⟨fun s => ?_, ta, tb⟩, fun T hT => ?_⟩
  · rw [← (QuotientGroup.isQuotientMap_mk _).isOpen_preimage]
    exact lc s
  · have := un (T.comp (QuotientGroup.mk' _)) ⟨fun s => (hT.1 s).preimage continuous_quot_mk, hT.2.1, hT.2.2⟩
    refine MonoidHom.ext fun q => ?_
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    exact DFunLike.congr_fun this x
theorem mem_zc_iff_continuous_cocycle {W : Type} [Group W] [TopologicalSpace W] {ψ : W →* ℂ_[p]} {c : W → ℂ_[p]} : c ∈ ContinuousTwistedCocycles ψ ↔ Continuous c ∧ ∀ u v, c (u * v) = c u + ψ u * c v :=
  ⟨fun m => Submodule.span_induction (fun _ => id) ⟨continuous_const, by simp⟩ (fun a b _ _ u v => ⟨u.1.add v.1, fun y z => by simp [u.2, v.2]; ring⟩)
    (fun r a _ u => ⟨continuous_const.mul u.1, fun y z => by simp [u.2]; ring⟩) m, fun h => Submodule.subset_span h⟩
theorem cocycle_eq_zero_on_sInf_pcS {θ : V →* ℂ_[p]} (lc : IsLocallyConstant θ) (hN : ∀ x ∈ sInf (pcS p V), θ x = 1) {c : V → ℂ_[p]} (cc : Continuous c)
    (co : ∀ u v, c (u * v) = c u + θ u * c v) : ∀ x ∈ sInf (pcS p V), c x = 0 := by
  obtain ⟨U, hU, le⟩ := exists_pPower_index_subgroup_subset_of_isOpen (p := p) (W := θ ⁻¹' {1}) (lc.isOpen_fiber 1) hN
  have hp : ∀ x, ∃ k, θ x ^ p ^ k = 1 := fun x => by
    obtain ⟨k, hk⟩ := exists_pow_prime_pow_mem_of_pPower_index hU x
    exact ⟨k, by rw [← map_pow]; exact le hk⟩
  have nθ : ∀ x, ‖θ x‖ = 1 := fun x => by
    obtain ⟨k, hk⟩ := hp x
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero k (Fact.out : p.Prime).ne_zero)).1 (by rw [← norm_pow, hk, norm_one])
  have c1 : c 1 = 0 := by simpa using co 1 1
  have ci : ∀ g, c g + θ g * c g⁻¹ = 0 := fun g => by rw [← co, mul_inv_cancel, c1]
  have cj : ∀ g x, θ x = 1 → c (g * x * g⁻¹) = θ g * c x := fun g x h => by
    rw [co, co, map_mul, h]
    linear_combination ci g
  have cn : ∀ y, θ y = 1 → ∀ n : ℕ, c (y ^ n) = n * c y := fun y h n => by
    induction n with
    | zero => simp [c1]
    | succ n ih => rw [pow_succ, co, ih, map_pow, h]; push_cast; ring
  have np : ‖(p : ℂ_[p])‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  intro x hx
  by_contra ne
  have ε0 : 0 < ‖c x‖ := norm_pos_iff.2 ne
  let K : Subgroup V :=
    { carrier := {y | θ y = 1 ∧ ‖c y‖ < ‖c x‖}
      one_mem' := ⟨map_one θ, by rw [c1, norm_zero]; exact ε0⟩
      mul_mem' := fun {y z} hy hz => ⟨by rw [map_mul, hy.1, hz.1, one_mul], by
        rw [co, hy.1, one_mul]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hy.2 hz.2)⟩
      inv_mem' := fun {y} hy => ⟨by rw [map_inv, hy.1, inv_one], by
        have := ci y
        rw [hy.1, one_mul] at this
        rw [eq_neg_of_add_eq_zero_right this, norm_neg]
        exact hy.2⟩ }
  have kn : K.Normal := ⟨fun y hy g => ⟨by rw [map_mul, map_mul, hy.1, mul_one, ← map_mul, mul_inv_cancel, map_one], by
    rw [cj g y hy.1, norm_mul, nθ, one_mul]
    exact hy.2⟩⟩
  have ko : IsOpen (K : Set V) := (lc.isOpen_fiber 1).inter (isOpen_lt cc.norm continuous_const)
  have km : K ∈ pcS p V := pPower_index_of_forall_pow_prime_pow_mem kn ko fun y => by
    obtain ⟨k, hk⟩ := hp y
    rw [← map_pow] at hk
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos ε0 (add_pos_of_nonneg_of_pos (norm_nonneg (c (y ^ p ^ k))) one_pos)) np
    refine ⟨k + m, ?_, ?_⟩
    · rw [pow_add, pow_mul, map_pow, hk, one_pow]
    · rw [pow_add, pow_mul, cn _ hk, norm_mul, Nat.cast_pow, norm_pow]
      rw [lt_div_iff₀ (add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos)] at hm
      nlinarith [pow_nonneg (norm_nonneg (p : ℂ_[p])) m]
  exact lt_irrefl _ (Subgroup.mem_sInf.1 hx K km).2
theorem exists_cocycle_factor_quotient_sInf_pcS {ψ : V ⧸ sInf (pcS p V) →* ℂ_[p]} (lc : IsLocallyConstant ψ) {c : V → ℂ_[p]} (m : c ∈ ContinuousTwistedCocycles (ψ.comp (QuotientGroup.mk' _))) :
    ∃ c' ∈ ContinuousTwistedCocycles ψ, c = c' ∘ QuotientGroup.mk' (sInf (pcS p V)) := by
  obtain ⟨cc, co⟩ := mem_zc_iff_continuous_cocycle.1 m
  have v := cocycle_eq_zero_on_sInf_pcS (p := p) (θ := ψ.comp (QuotientGroup.mk' _)) (fun s => (lc s).preimage continuous_quot_mk)
    (fun x hx => by rw [MonoidHom.comp_apply, (QuotientGroup.eq_one_iff x).2 hx |> fun h => (h : QuotientGroup.mk' _ x = 1), map_one]) cc co
  have e : c = (fun q : V ⧸ sInf (pcS p V) => c q.out) ∘ QuotientGroup.mk' (sInf (pcS p V)) := funext fun x => by
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (sInf (pcS p V)) x
    show c x = c (x : V ⧸ sInf (pcS p V)).out
    rw [hh, co, v _ h.2, mul_zero, add_zero]
  have ce : Continuous ((fun q : V ⧸ sInf (pcS p V) => c q.out) ∘ QuotientGroup.mk' (sInf (pcS p V))) := by
    rw [← e]
    exact cc
  refine ⟨_, mem_zc_iff_continuous_cocycle.2 ⟨(QuotientGroup.isQuotientMap_mk _).continuous_iff.2 ce, fun u w => ?_⟩, e⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective u
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective w
  have e' := fun z => congrFun e z
  simp only [Function.comp_apply, QuotientGroup.mk'_apply] at e'
  rw [← QuotientGroup.mk_mul, ← e', ← e', ← e']
  exact co x y
theorem exists_continuous_action_proP_quotient {A : Type} [Group A] [TopologicalSpace A] (σ : A →* MulAut V) (cs : Continuous fun z : A × V => σ z.1 z.2) :
    ∃ ρ : A →* MulAut (V ⧸ sInf (pcS p V)), (Continuous fun z : A × (V ⧸ sInf (pcS p V)) => ρ z.1 z.2) ∧ ∀ a y, QuotientGroup.mk' (sInf (pcS p V)) (σ a y) = ρ a (QuotientGroup.mk' _ y) := by
  have st : ∀ a, ∀ x ∈ sInf (pcS p V), σ a x ∈ sInf (pcS p V) := fun a x hx => Subgroup.mem_sInf.2 fun U hU => by
    have := hU.1
    have : U.comap (σ a).toMonoidHom ∈ pcS p V := pPower_index_of_forall_pow_prime_pow_mem inferInstance (hU.2.1.preimage (cs.comp (continuous_const.prodMk continuous_id) : Continuous fun y => σ a y)) fun y => by
      obtain ⟨k, hk⟩ := exists_pow_prime_pow_mem_of_pPower_index hU (σ a y)
      exact ⟨k, by rw [Subgroup.mem_comap, map_pow]; exact hk⟩
    exact Subgroup.mem_sInf.1 hx _ this
  have he : ∀ a, (sInf (pcS p V)).map (σ a : V →* V) = sInf (pcS p V) := fun a => le_antisymm (Subgroup.map_le_iff_le_comap.2 fun x hx => st a x hx)
    fun x hx => Subgroup.mem_map.2 ⟨σ a⁻¹ x, st _ x hx, by
      show σ a (σ a⁻¹ x) = x
      rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]⟩
  refine ⟨MonoidHom.mk' (fun a => QuotientGroup.congr _ _ (σ a) (he a)) fun a b => MulEquiv.ext fun q => ?_, ?_, fun a y => rfl⟩
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    show ((σ (a * b) x : V) : V ⧸ sInf (pcS p V)) = ((σ a (σ b x) : V) : V ⧸ sInf (pcS p V))
    rw [map_mul, MulAut.mul_apply]
  · exact (IsOpenQuotientMap.id.prodMap QuotientGroup.isOpenQuotientMap_mk).isQuotientMap.continuous_iff.2 (continuous_quot_mk.comp cs)
end
theorem proPQuotientCocyclesPass_holds : ProPQuotientCocyclesPass := by
  intro p _ V _ _ _ _ _ g a b odd sf
  have := normal_sInf_pcS (p := p) (V := V)
  have := isClosed_sInf_pcS (p := p) (V := V)
  have := totallyDisconnected_quotient_sInf_pcS (p := p) (V := V)
  exact ⟨{ Q := V ⧸ sInf (pcS p V), g := g, a := QuotientGroup.mk' _ ∘ a, b := QuotientGroup.mk' _ ∘ b, odd := odd, pro := index_eq_prime_pow_quotient_sInf_pcS, sf := sf_quotient_sInf_pcS sf },
    QuotientGroup.mk' _, rfl, continuous_quot_mk, QuotientGroup.mk'_surjective _, QuotientGroup.ker_mk' _, fun ψ lc c m => exists_cocycle_factor_quotient_sInf_pcS lc m, fun A _ _ σ cs => exists_continuous_action_proP_quotient σ cs⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1
