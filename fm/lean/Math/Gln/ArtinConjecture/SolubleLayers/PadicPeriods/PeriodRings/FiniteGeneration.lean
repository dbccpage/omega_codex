import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.LocalInvariant
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.Basic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalClassFieldTheory
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.PrincipalUnitsGenerators

noncomputable section
namespace ArtinSoluble.P.TatePairingIwasawaCycle
open Filter Topology DeRhamPeriods₂
open PadicHodge (Qp Γ epsL)
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {H : Subgroup (Γ p)}

theorem exists_abGens (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K] : ∃ S : Set K.fixingSubgroup, S.Finite ∧
    ∀ {G : Type} [CommGroup G] [TopologicalSpace G] [T2Space G] (φ : K.fixingSubgroup →ₜ* G), (∀ s ∈ S, φ s = 1) → ∀ g, φ g = 1 := by
  have := FiniteDimensional.proper ℚ_[p] K
  have r0 : 0 < ‖(p : K)‖ := Log.norm_p_pos; have r1 : ‖(p : K)‖ < 1 := Log.norm_p_lt
  obtain ⟨T, fT, -, gen⟩ := L.Loc.LocalModelProperties.exists_gens (K := K) rfl r0 r1
  obtain ⟨F, hF⟩ := ((isCompact_closedBall (0 : K) ‖(p : K)‖⁻¹).inter_right (isClosed_le (continuous_const (y := 1)) continuous_norm)).elim_finite_subcover
    (fun u : Kˣ => {x | ‖x / u - 1‖ < ‖(p : K)‖ ^ 2}) (fun _ => isOpen_lt (by fun_prop) continuous_const) fun x h =>
    have x0 : x ≠ 0 := norm_pos_iff.1 (one_pos.trans_le h.2)
    Set.mem_iUnion.2 ⟨.mk0 x x0, show ‖x / x - 1‖ < _ by rw [div_self x0, sub_self, norm_zero]; positivity⟩
  obtain ⟨q, hq⟩ := (norm_pos_iff.1 r0).isUnit
  refine ⟨L.art K '' insert q (T ∪ F), ((fT.union F.finite_toSet).insert q).image _, fun φ h g => ?_⟩
  have := PadicPeriodWeights.compactSpace K.fixingSubgroup_isOpen
  suffices ∀ u, φ (L.art K u) = 1 from DFunLike.congr_fun (L.onUnits_injective (a₂ := 1) (ContinuousMonoidHom.ext this)) g
  refine fun u => (ProfiniteGrp.closedSubgroup_eq_sInf_open ⟨φ.toMonoidHom.ker, isClosed_eq φ.continuous continuous_const⟩).ge
    (Subgroup.mem_sInf.2 fun W ⟨o, le⟩ => (Subgroup.comap_map_eq_self le).le ?_)
  let V := (W.map φ.toMonoidHom).comap (L.onUnits φ).toMonoidHom
  have sub : ∀ u ∈ insert q (T ∪ F), u ∈ V := fun u m => ⟨L.art K u, le (h _ ⟨u, m, rfl⟩), rfl⟩
  have nb : (V : Set Kˣ) ∈ 𝓝 1 := mem_of_superset
    (((o.isClosed_compl.isCompact.image φ.continuous).isClosed.preimage (L.onUnits φ).continuous).compl_mem_nhds
      fun ⟨g, n, e⟩ => n (le (e.trans (map_one (L.onUnits φ))))) fun u n => ⟨L.art K u, by_contra fun h => n ⟨_, h, rfl⟩, rfl⟩
  obtain ⟨n, l1, l2⟩ := exists_mem_Ico_zpow (norm_pos_iff.2 u.ne_zero) ((one_lt_inv₀ r0).2 r1)
  have e : ‖(u / q⁻¹ ^ n : Kˣ).1‖ = ‖u.1‖ / ‖(p : K)‖⁻¹ ^ n := by
    rw [Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, hq, norm_div, norm_zpow, norm_inv]
  obtain ⟨f, m, l⟩ := Set.mem_iUnion₂.1 (@hF (u / q⁻¹ ^ n : Kˣ) ⟨by
    rw [mem_closedBall_zero_iff, e, div_le_iff₀' (by positivity), ← zpow_add_one₀ (by positivity)]; exact l2.le,
    ((one_le_div (by positivity)).2 l1).trans e.ge⟩)
  have := V.mul_mem (V.mul_mem (gen V nb (fun t h => sub t (.inr (.inl h))) (u / q⁻¹ ^ n / f) (by
    rw [Units.val_div_eq_div_val]; exact le_of_lt l)) (sub f (.inr (.inr m)))) (V.zpow_mem (V.inv_mem (sub q (.inl rfl))) n)
  rwa [div_mul_cancel, div_mul_cancel] at this

variable {T A : Type} [CommRing A] [TopologicalSpace A] [CompactSpace A] [Algebra A (T → Qp p)] [ContinuousSMul A (T → Qp p)]

theorem fg_span (o : IsOpen (H : Set (Γ p))) {μ : T → Γ p → (Qp p)ˣ} {c : Γ p → T → Qp p} (ch : ∀ t, IsChar H (μ t))
    (mem : ∀ g ∈ H, ∃ a : A, ∀ t, algebraMap A (T → Qp p) a t = μ t g) (nr : ∀ᶠ g in 𝓝 1, ∀ t, ‖(μ t g : Qp p) - 1‖ < 1)
    (z : ∀ t, (c · t) ∈ Z1 H (ofChar (μ t))) : (Submodule.span A (c '' H)).FG := by
  choose! a ha using mem
  have mul : ∀ g ∈ H, ∀ k ∈ H, c (g * k) = c g + a g • c k := fun g hg k hk => by
    rw [Algebra.smul_def]; ext t; simpa [ha g hg] using (mem_cocycles_ofChar_iff.1 (z t)).1 g hg k hk
  obtain ⟨K, _, hK⟩ := (krullTopology_mem_nhds_one_iff ℚ_[p] (Qp p) _).1 (nr.and (o.mem_nhds H.one_mem))
  obtain ⟨S, fS, gen⟩ := exists_abGens K
  have oU := K.fixingSubgroup_isOpen
  generalize K.fixingSubgroup = U at *
  have le : ∀ g : U, g.1 ∈ H := fun g => (hK g.2).2
  have := PadicPeriodWeights.compactSpace o; have := PadicPeriodWeights.compactSpace oU
  have := (U.subgroupOf H).quotient_finite_of_isOpen (oU.preimage continuous_subtype_val)
  obtain ⟨N, fg, sub, hS, hQ⟩ : ∃ N : Submodule A (T → Qp p), N.FG ∧ N ≤ .span A (c '' H) ∧ (∀ s ∈ S, c s ∈ N) ∧ ∀ q : H ⧸ U.subgroupOf H, c q.out ∈ N :=
    ⟨_, Submodule.fg_span ((fS.image fun s => c s.1).union (Set.finite_range fun q : H ⧸ U.subgroupOf H => c q.out)),
      Submodule.span_mono (by rintro _ (⟨s, -, rfl⟩ | ⟨q, rfl⟩); exacts [⟨_, le s, rfl⟩, ⟨_, q.out.2, rfl⟩]),
      fun s h => Submodule.subset_span (.inl ⟨s, h, rfl⟩), fun q => Submodule.subset_span (.inr ⟨q, rfl⟩)⟩
  suffices h : ∀ g : U, c g ∈ N by
    refine sub.antisymm (Submodule.span_le.2 ?_) ▸ fg
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul (U.subgroupOf H) ⟨g, hg⟩
    have := hQ (⟨g, hg⟩ : H)
    rw [e, Subgroup.coe_mul, mul g hg _ u.1.2] at this
    exact (N.add_mem_iff_left (N.smul_mem _ (h ⟨_, u.2⟩))).1 this
  have cN := N.isCompact_of_fg fg
  have cc : ∀ t, Continuous fun g : U => c g t := fun t => (mem_cocycles_ofChar_iff.1 (z t)).2.comp_continuous continuous_subtype_val le
  have max : ∀ f : U → Qp p, Continuous f → ∃ m, ∀ g, ‖f g‖ ≤ ‖f m‖ := fun f c =>
    (isCompact_univ.exists_isMaxOn Set.univ_nonempty c.norm.continuousOn).imp fun _ h _ => h.2 trivial
  choose b hb using fun t => max _ (cc t)
  choose q hq using fun t => max (fun g => μ t g - 1) (((ch t).2.comp_continuous continuous_subtype_val le).sub continuous_const)
  let B (k : ℕ) : AddSubgroup (T → Qp p) := ⟨⟨⟨{x | ∀ t, ‖x t‖ ≤ ‖(μ t (q t) : Qp p) - 1‖ ^ k * ‖c (b t) t‖}, fun x y t => Phase.norm_add_le_of_le_ultrametric₄ (x t) (y t)⟩,
    fun t => norm_zero.trans_le (by positivity)⟩, fun x t => (norm_neg _).trans_le (x t)⟩
  have step : ∀ k, ∀ g : U, c g ∈ N.toAddSubgroup ⊔ B k := fun k => by
    induction k with
    | zero => exact fun g => AddSubgroup.mem_sup_right fun t => by simpa using hb t g
    | succ k ih =>
      have : IsClosed ((N.toAddSubgroup ⊔ B (k + 1) : AddSubgroup _) : Set (T → Qp p)) := by
        rw [AddSubgroup.add_normal]
        refine IsClosed.add_left_of_isCompact (t := {x : T → Qp p | ∀ t, ‖x t‖ ≤ _}) ?_ cN
        rw [Set.setOf_forall]; exact isClosed_iInter fun t => isClosed_le (by fun_prop) continuous_const
      have t2 : T2Space (Multiplicative (_ ⧸ N.toAddSubgroup ⊔ B (k + 1))) := inferInstanceAs (T2Space (_ ⧸ N.toAddSubgroup ⊔ B (k + 1)))
      refine fun g => (QuotientAddGroup.eq_zero_iff _).1 (@gen (Multiplicative ((T → Qp p) ⧸ N.toAddSubgroup ⊔ B (k + 1))) _ _ t2
        ⟨.mk' (fun g => .ofAdd (QuotientAddGroup.mk (c g))) fun g h => ?_, continuous_quot_mk.comp (continuous_pi cc)⟩
        (fun s h => (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_sup_left (hS s h))) g)
      obtain ⟨n, hn, x, hx, e⟩ := AddSubgroup.mem_sup.1 (ih h)
      refine (QuotientAddGroup.eq_iff_sub_mem (y := c g + c h)).2 (AddSubgroup.mem_sup.2 ⟨_, N.smul_mem (a g - 1) hn, (a g - 1) • x, fun t => ?_, ?_⟩)
      · rw [Algebra.smul_def, pow_succ', mul_assoc]
        exact norm_mul_le_of_le (by simpa [ha g (le g)] using hq t g) (hx t)
      · rw [← smul_add, e, Subgroup.coe_mul, mul _ (le g) _ (le h), sub_smul, one_smul]; abel
  intro g
  choose n hn x hx e using fun k => AddSubgroup.mem_sup.1 (step k g)
  have : Tendsto x atTop (𝓝 0) := tendsto_pi_nhds.2 fun t => squeeze_zero_norm (hx · t) <| by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ((hK (q t).2).1 t)).mul_const ‖c (b t) t‖
  simpa using cN.isClosed.mem_of_tendsto (this.const_sub (c g)) (.of_forall fun k => eq_sub_of_add_eq (e k) ▸ hn k)

end ArtinSoluble.P.TatePairingIwasawaCycle
