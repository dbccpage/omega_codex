import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.WeightDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.FreeProPEvaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceGroups.ReductionContinuity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.Generation

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter
theorem exists_isFreeProPOn_sum (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) : ∃ (V : Type) (_ : Group V) (_ : TopologicalSpace V) (_ : IsTopologicalGroup V) (_ : CompactSpace V) (_ : T2Space V)
    (_ : TotallyDisconnectedSpace V) (z : Fin n ⊕ Fin n → V), ProP p V ∧ IsFreeProPOn₄ p z := by
  obtain ⟨K, Ω, Q, _, _, _, _, _, L, -, C, -, _, _, _, _, a, h, -, -, cv, fe, h1, h2, h3, -⟩ := ProSigmaFreeGroups.freeQuotientExamplesNumberField_holds {p} (n + n) (by omega)
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  obtain ⟨⟨_, _, pr⟩, -⟩ := ProSigmaSurfaceGroups.res_main K Ω L C cv {p} Q h h1 h2 h3
  refine ⟨Q, _, _, ‹_›, ‹_›, ‹_›, ‹_›, a ∘ finSumFinEquiv, fun N a b => ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (have := N.quotient_finite_of_isOpen a; Subgroup.index_ne_zero_of_finite) (pr ⟨⟨N, a⟩, b⟩ _)⟩,
    fun G _ _ g α => (existsUnique_congr fun t => and_congr_right' ?_).1 (fe.2 G (fun q u v => let ⟨_, e⟩ := g.exists_card_eq; (Nat.prime_dvd_prime_iff_eq u Fact.out).1 (u.dvd_of_dvd_pow (e ▸ v))) (α ∘ finSumFinEquiv.symm))⟩
  exact Equiv.eq_comp_symm _ _ _
variable {p : ℕ} [Fact p.Prime] {V G I : Type} [Group V] [TopologicalSpace V] [Group G] [TopologicalSpace G]
omit [Fact p.Prime] in
theorem isFreeProPOn_succ_of_onePunctureFrame {n : ℕ} {x : Fin (n + 1) → V} (h : ProPGrothendieck.IsProPPuncturedSphereGroup p x) : IsFreeProPOn₄ p (x ∘ Fin.succ) := fun P _ _ o ξ => by
  refine (existsUnique_congr fun t => and_congr_right' ⟨fun u => funext fun i => congrFun u i.succ, fun u => funext (Fin.cases ?_ (congrFun u))⟩).1 (h.2.2 P o (Fin.cons (List.ofFn ξ).prod⁻¹ ξ) (by simp))
  have r := h.2.1
  rw [List.ofFn_succ, List.prod_cons, mul_eq_one_iff_eq_inv] at r
  simp [r, map_list_prod, List.map_ofFn, ← u, Function.comp_def]
theorem padicInt_hom_eq_of_eq_at_one [T2Space G] {a b : Multiplicative ℤ_[p] →* G} (ca : Continuous a) (cb : Continuous b) (h : a (.ofAdd 1) = b (.ofAdd 1)) (s : ℤ_[p]) : a (.ofAdd s) = b (.ofAdd s) :=
  PadicInt.denseRange_intCast.induction_on s (isClosed_eq (ca.comp continuous_ofAdd) (cb.comp continuous_ofAdd)) fun m => by
    rw [← zsmul_one, ofAdd_zsmul, map_zpow, map_zpow, h]
variable {z : I → V} [Finite I]
theorem exists_continuous_family_lift_of_isFreeProPOn [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] (h : IsFreeProPOn₄ p z) (hG : ProP p G) :
    ∃ F : (I → G) → V →* G, (Continuous fun x : (I → G) × V => F x.1 x.2) ∧ ∀ ξ i, F ξ (z i) = ξ i := by
  have k (N : OpenNormalSubgroup G) := have := (MarkedLine.finite_and_isPGroup_quotient_openNormal (A.index_eq_prime_pow_of_proP hG) N).1; h _ (MarkedLine.finite_and_isPGroup_quotient_openNormal (A.index_eq_prime_pow_of_proP hG) N).2
  choose t ht hu using k
  obtain ⟨F, hF, hFt⟩ := MarkedLine.exists_continuous_lift_of_compatible_quotients (T := (I → G) × V) (fun N x => t N (QuotientGroup.mk ∘ x.1) x.2) (fun N => by
    have : DiscreteTopology (G ⧸ N.toSubgroup) := QuotientGroup.discreteTopology N.isOpen
    have c : Continuous fun x : (I → G ⧸ N.toSubgroup) × V => t N x.1 x.2 := continuous_prod_of_discrete_left.2 fun a => (ht N a).1.continuous
    exact (IsLocallyConstant.iff_continuous _).2 (c.comp ((continuous_pi fun i => QuotientGroup.continuous_mk.comp (continuous_apply i)).prodMap continuous_id))) fun N N' hle q g hg => by
    let ψ : G ⧸ N.toSubgroup →* G ⧸ N'.toSubgroup := QuotientGroup.map _ _ (.id G) hle
    rw [← hu N' (QuotientGroup.mk ∘ q.1) (ψ.comp (t N _)) ⟨(ht N _).1.comp ψ, funext fun i => congrArg ψ (congrFun (ht N (QuotientGroup.mk ∘ q.1)).2 i)⟩]
    exact congrArg ψ hg
  exact ⟨fun ξ => .mk' (fun q => F (ξ, q)) fun a b => MarkedLine.eq_of_forall_openNormalSubgroup_mk_eq fun N => by rw [QuotientGroup.mk_mul, hFt, hFt, hFt, map_mul], hF,
    fun ξ i => MarkedLine.eq_of_forall_openNormalSubgroup_mk_eq fun N => (hFt N _).trans (congrFun (ht N _).2 i)⟩
variable [IsTopologicalGroup V] [CompactSpace V] [TotallyDisconnectedSpace V] (hP : ProP p V) (h : IsFreeProPOn₄ p z)
include hP h
omit [Finite I] in
theorem continuous_hom_ext_free_generators₂ [T2Space G] {a b : V →* G} (ca : Continuous a) (cb : Continuous b) (e : ∀ i, a (z i) = b (z i)) (y) : a y = b y :=
  mem_closed_subgroup_of_generators hP h (a.eqLocus b) (isClosed_eq ca cb) e y
omit [Finite I] in
theorem prime_dvd_character_of_generators {l : V →* Multiplicative ℤ_[p]} (cl : Continuous l) (e : ∀ i, (p : ℤ_[p]) ∣ (l (z i)).toAdd) (q : V) : (p : ℤ_[p]) ∣ (l q).toAdd := by
  refine mem_closed_submonoid_of_generators₂ hP h ⟨⟨{q | (p : ℤ_[p]) ∣ (l q).toAdd}, fun u v => by simpa using dvd_add u v⟩, by simp⟩ ?_ e q
  convert (IsUltrametricDist.isClosed_ball (0 : ℤ_[p]) 1).preimage (continuous_toAdd.comp cl) using 1
  exact Set.ext fun q => (mem_ball_zero_iff.trans (PadicInt.norm_lt_one_iff_dvd _)).symm
theorem eventually_prime_dvd_character : ∀ᶠ q in nhds (1 : V), ∀ l : V →* Multiplicative ℤ_[p], Continuous l → (p : ℤ_[p]) ∣ (l q).toAdd := by
  have : ∀ᶠ q in nhds (1 : V), ∀ c : I → ZMod p, ∀ l : V →* Multiplicative ℤ_[p], Continuous l → (fun i => PadicInt.toZMod (l (z i)).toAdd) = c → (p : ℤ_[p]) ∣ (l q).toAdd :=
    eventually_all.2 fun c => by
      by_cases e : ∃ m : V →* Multiplicative ℤ_[p], Continuous m ∧ (fun i => PadicInt.toZMod (m (z i)).toAdd) = c
      · obtain ⟨m, cm, rfl⟩ := e
        filter_upwards [(continuous_toAdd.comp cm).tendsto' 1 0 (by simp) (Metric.ball_mem_nhds 0 one_pos)] with q k l cl e
        have := prime_dvd_character_of_generators hP h (l := l / m) (cl.div' cm) (fun i => by
          rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, MonoidHom.div_apply, toAdd_div, map_sub, congrFun e i, sub_self]) q
        simpa using dvd_add this ((PadicInt.norm_lt_one_iff_dvd (m q).toAdd).1 (mem_ball_zero_iff.1 k))
      · exact .of_forall fun q l cl k => (e ⟨l, cl, k⟩).elim
  exact this.mono fun q k l cl => k _ l cl rfl
variable {κ : G →* MulAut V} (ck : Continuous fun x : G × V => κ x.1 x.2)
include ck
omit [Finite I] in
theorem mem_trivialModPSubgroup_of_prime_dvd {e : G} (k : ∀ l : V →* Multiplicative ℤ_[p], Continuous l → ∀ i, (p : ℤ_[p]) ∣ (l (κ e (z i) / z i)).toAdd) : e ∈ C.trivialModPSubgroup p κ := fun l c q => by
  simpa using prime_dvd_character_of_generators hP h (l := l.comp (κ e).toMonoidHom / l) ((c.comp (ck.comp (Continuous.prodMk_right e))).div' c) (by simpa using k l c) q
theorem isOpen_trivialModPSubgroup₂ [IsTopologicalGroup G] : IsOpen (C.trivialModPSubgroup p κ : Set G) := Subgroup.isOpen_of_mem_nhds (g := 1) _ (by
  filter_upwards [eventually_all.2 fun i => Continuous.tendsto' (f := fun e => κ e (z i) / z i) ((ck.comp (Continuous.prodMk_left _)).div' continuous_const) 1 1 (by simp) (eventually_prime_dvd_character hP h)] with e k
  exact mem_trivialModPSubgroup_of_prime_dvd hP h ck fun l c i => k i l c)
end ProPGrothendieck.SurfaceGroupOuterActions.K
