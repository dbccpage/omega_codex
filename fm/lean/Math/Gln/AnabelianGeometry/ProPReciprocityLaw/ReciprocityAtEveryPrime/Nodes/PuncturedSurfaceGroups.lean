import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Wreath
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.FreeProPGroups

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes
open Filter Topology Function
open Subgroup (zpowers)
open AnabelianReciprocityLaw (surfaceWord)
open Forms.Rigidity (eq_of_eqOn_generators isLocallyConstant_mk)

variable {p g n : ℕ} [Fact p.Prime] {D I J : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] {z : J → D}

section
variable {x y : D}

theorem isClosed_procyclicSubgroup (x : D) : IsClosed (procyclicSubgroup x : Set D) := isClosed_closure

theorem self_mem_procyclicSubgroup (x : D) : x ∈ procyclicSubgroup x := AnabelianReciprocityLaw.Layers.Cusps.mem_closure_zpowers x

theorem procyclicSubgroup_le {H : Subgroup D} (hH : IsClosed (H : Set D)) (hx : x ∈ H) : procyclicSubgroup x ≤ H :=
  AnabelianReciprocityLaw.Layers.Cusps.closure_zpowers_le hH hx

theorem map_mem_procyclicSubgroup {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] (f : D →* Q)
    (hf : Continuous f) (h : y ∈ procyclicSubgroup x) : f y ∈ procyclicSubgroup (f x) :=
  procyclicSubgroup_le (H := (procyclicSubgroup (f x)).comap f) ((isClosed_procyclicSubgroup _).preimage hf) (self_mem_procyclicSubgroup (f x)) h

theorem conj_mem_procyclicSubgroup (γ : D) (h : y ∈ procyclicSubgroup x) : γ * y * γ⁻¹ ∈ procyclicSubgroup (γ * x * γ⁻¹) :=
  map_mem_procyclicSubgroup (MulAut.conj γ).toMonoidHom (IsTopologicalGroup.continuous_conj γ) h

theorem coe_mem_procyclicSubgroup {H : Subgroup D} {x y : H} : y.1 ∈ procyclicSubgroup x.1 ↔ y ∈ procyclicSubgroup x := by
  rw [procyclicSubgroup, show zpowers x.1 = _ from (H.subtype.map_zpowers x).symm]
  exact closure_subtype.symm

theorem mem_procyclicSubgroup_pow (U : OpenNormalSubgroup D) (h : y ∈ procyclicSubgroup x) (hU : y ∈ U.toSubgroup) :
    y ∈ procyclicSubgroup (x ^ orderOf (x : D ⧸ U.toSubgroup)) := by
  refine closure_mono ?_ (U.isOpen.closure_inter ⟨h, hU⟩)
  rintro _ ⟨⟨k, rfl⟩, hk⟩
  obtain ⟨l, rfl⟩ : (orderOf (x : D ⧸ U.toSubgroup) : ℤ) ∣ k :=
    orderOf_dvd_iff_zpow_eq_one.2 ((QuotientGroup.eq_one_iff (x ^ k)).2 hk)
  exact ⟨l, by simp [zpow_mul]⟩

theorem power_mem_procyclicSubgroup {power : Multiplicative ℤ_[p] →* D} (h : Continuous power) {u v : ℤ_[p]} (dvd : u ∣ v) :
    power (.ofAdd v) ∈ procyclicSubgroup (power (.ofAdd u)) := by
  obtain ⟨s, rfl⟩ := dvd
  refine PadicInt.denseRange_natCast.induction_on s
    ((isClosed_procyclicSubgroup _).preimage (h.comp (continuous_ofAdd.comp (continuous_const.mul continuous_id)))) fun k => ?_
  rw [mul_comm, ← nsmul_eq_mul, ofAdd_nsmul, map_pow]
  exact pow_mem (self_mem_procyclicSubgroup _) k

theorem mem_cuspidal_of_mem {j : J} (h : x ∈ procyclicSubgroup (z j)) : x ∈ cuspidal z := ⟨j, 1, by simpa⟩

theorem conj_mem_cuspidal (γ : D) (h : x ∈ cuspidal z) : γ * x * γ⁻¹ ∈ cuspidal z :=
  let ⟨j, δ, h⟩ := h; ⟨j, γ * δ, by simpa [mul_assoc] using h⟩

theorem procyclicSubgroup_subset_cuspidal (h : x ∈ cuspidal z) : (procyclicSubgroup x : Set D) ⊆ cuspidal z := fun y hy =>
  let ⟨j, γ, h⟩ := h; ⟨j, γ, procyclicSubgroup_le (isClosed_procyclicSubgroup _) h (by simpa using conj_mem_procyclicSubgroup γ⁻¹ hy)⟩

theorem cuspidal_subset {c : I → D} (h : ∀ i, c i ∈ cuspidal z) : cuspidal c ⊆ cuspidal z := fun x ⟨i, γ, hx⟩ => by
  simpa [mul_assoc] using conj_mem_cuspidal γ (procyclicSubgroup_subset_cuspidal (h i) hx)

end

namespace Punctured

theorem exists_cusps (U : OpenNormalSubgroup D) (z : J → D) (j : J) :
    ∃ s : (D ⧸ U.toSubgroup) ⧸ zpowers (z j : D ⧸ U.toSubgroup) → U.toSubgroup, (∀ i, (s i).1 ∈ cuspidal z) ∧
      ∀ (γ : D) (x : U.toSubgroup), γ⁻¹ * x * γ ∈ procyclicSubgroup (z j) → ∃ i u, u⁻¹ * x * u ∈ procyclicSubgroup (s i) := by
  choose r hr using (QuotientGroup.mk_surjective (s := zpowers (z j : D ⧸ U.toSubgroup))).comp QuotientGroup.mk_surjective
  refine ⟨fun i => ⟨r i * z j ^ orderOf (z j : D ⧸ U.toSubgroup) * (r i)⁻¹,
      U.isNormal'.conj_mem _ ((QuotientGroup.eq_one_iff _).1 (pow_orderOf_eq_one (z j : D ⧸ U.toSubgroup))) _⟩,
    fun i => conj_mem_cuspidal _ (mem_cuspidal_of_mem (pow_mem (self_mem_procyclicSubgroup _) _)), fun γ x h => ?_⟩
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (QuotientGroup.eq.1 (hr (γ : D ⧸ U.toSubgroup)).symm)
  refine ⟨(γ : D ⧸ U.toSubgroup), ⟨γ * z j ^ m * (r (γ : D ⧸ U.toSubgroup))⁻¹,
    (QuotientGroup.eq_one_iff _).1 (by simp [hm])⟩, coe_mem_procyclicSubgroup.1 ?_⟩
  have := conj_mem_procyclicSubgroup (r (γ : D ⧸ U.toSubgroup) * z j ^ (-m)) (mem_procyclicSubgroup_pow U h (U.isNormal'.conj_mem' _ x.2 γ))
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  convert this using 1 <;> group

theorem surfaceWord_succ {G : Type} [Group G] (a b : Fin g → G) (c : Fin (n + 1) → G) :
    surfaceWord a b c = surfaceWord a b (Fin.init c) * c (.last n) := by
  rw [surfaceWord, List.ofFn_succ', List.prod_concat, ← mul_assoc]
  rfl

omit [Fact p.Prime] [IsTopologicalGroup D] in
theorem isFreeBasis {a b : Fin g → D} {c : Fin (n + 1) → D} (h : IsProSurfacePresentation p a b c) :
    IsFreeBasis p (Sum.elim a (Sum.elim b (Fin.init c))) := by
  refine ⟨h.1, fun Q _ _ x hQ => ?_⟩
  obtain ⟨f, ⟨hf, ha, hb, hc⟩, unique⟩ := h.2.2 Q (x ∘ .inl) (x ∘ .inr ∘ .inl)
    (Fin.snoc (x ∘ .inr ∘ .inr) (surfaceWord (x ∘ .inl) (x ∘ .inr ∘ .inl) (x ∘ .inr ∘ .inr))⁻¹) hQ
    (by simp [surfaceWord_succ])
  refine ⟨f, ⟨hf, ?_⟩, ?_⟩
  · ext (i | i | i)
    exacts [congrFun ha i, congrFun hb i, (congrFun hc i.castSucc).trans (Fin.snoc_castSucc ..)]
  rintro φ ⟨hφ, rfl⟩
  exact unique φ ⟨hφ, rfl, rfl, (Fin.snoc_init_self (φ ∘ c)).symm.trans <| congrArg _ <|
    eq_inv_of_mul_eq_one_right ((surfaceWord_succ ..).symm.trans (h.surfaceWord_comp φ))⟩

variable [CompactSpace D] [TotallyDisconnectedSpace D]

theorem exists_central (hD : Forms.Rigidity.IsProPGroup p D) {x : D} (hx : 1 ≠ x) :
    ∃ N : OpenNormalSubgroup D, (x : D ⧸ N.toSubgroup) ≠ 1 ∧ ∀ γ, Commute (x : D ⧸ N.toSubgroup) γ := by
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_ne hx
  let Z := Subgroup.upperCentralSeries (D ⧸ N.toSubgroup)
  obtain ⟨k, out, mem⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := (↑x ∈ Z ·))
    (fun e => hN ((QuotientGroup.eq_one_iff (N := N.toSubgroup) x).1 e) rfl)
    ((hD N).isNilpotent.nilpotent.imp fun _ e => e.ge trivial)
  refine ⟨⟨⟨(Z k).comap (QuotientGroup.mk' _), isLocallyConstant_mk N (Z k).carrier⟩, inferInstance⟩,
    mt (QuotientGroup.eq_one_iff x).1 out, QuotientGroup.forall_mk.2 fun γ => commutatorElement_eq_one_iff_commute.1 ?_⟩
  exact (QuotientGroup.eq_one_iff (x * γ * x⁻¹ * γ⁻¹)).2 (Subgroup.mem_upperCentralSeries_succ_iff.1 mem γ)

theorem eventually_le_orderOf {x : D} (hx : ¬ IsOfFinOrder x) (m : ℕ) :
    ∀ᶠ U : OpenNormalSubgroup D in atBot, m ≤ orderOf (x : D ⧸ U.toSubgroup) := by
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_ne (x := x ^ m.factorial))
    fun e => hx (isOfFinOrder_iff_pow_eq_one.2 ⟨_, m.factorial_pos, e.symm⟩)
  filter_upwards [eventually_le_atBot N] with U hU
  refine le_of_not_ge fun le => hN (hU ?_) rfl
  exact (QuotientGroup.eq_one_iff (N := U.toSubgroup) (x ^ m.factorial)).1
    (orderOf_dvd_iff_pow_eq_one.1 (Nat.dvd_factorial (orderOf_pos _) le))

theorem eventually_sum_le [Fintype J] (h : ∀ j, ¬ IsOfFinOrder (z j)) (c : ℕ) : ∀ᶠ U : OpenNormalSubgroup D in atBot,
    c * ∑ j, (zpowers (z j : D ⧸ U.toSubgroup)).index ≤ U.toSubgroup.index := by
  filter_upwards [eventually_all.2 fun j => eventually_le_orderOf (h j) (c * (Fintype.card J + 1))] with U order
  have (j : J) : c * (Fintype.card J + 1) * (zpowers (z j : D ⧸ U.toSubgroup)).index ≤ U.toSubgroup.index := by
    grw [order j, ← Nat.card_zpowers]
    exact (Subgroup.card_mul_index _).le
  have := Finset.univ.sum_le_card_nsmul _ _ fun j _ => this j
  rw [← Finset.mul_sum, Finset.card_univ, smul_eq_mul] at this
  exact Nat.le_of_mul_le_mul_left (c := Fintype.card J + 1) (by linarith [U.toSubgroup.index.zero_le]) (Nat.succ_pos _)

end Punctured

namespace IsPuncturedGroup
variable (h : IsPuncturedGroup p z)
include h

omit [IsTopologicalGroup D] in
theorem finite : Finite J := let ⟨_, _, _, _, _, _, e, _⟩ := h; .of_equiv _ e

omit [IsTopologicalGroup D] in
theorem nonempty : Nonempty J := let ⟨_, _, _, _, _, _, e, pos, _⟩ := h; ⟨e ⟨0, pos⟩⟩

theorem exists_presentation : ∃ (g n : ℕ) (a b : Fin g → D) (c : Fin (n + 1) → D), 2 < 2 * g + (n + 1) ∧
    IsProSurfacePresentation p a b c ∧ cuspidal z = cuspidal c := by
  obtain ⟨hD, g, _ | n, a, b, c, e, pos, hgn, word, ⟨u, hu⟩, lift⟩ := h
  · omega
  simp only [isConj_iff] at hu
  choose power cont one γ hγ using hu
  refine ⟨g, n, a, b, c, hgn, ⟨hD, word, lift⟩,
    (cuspidal_subset (e.surjective.forall.2 fun i => ⟨i, (γ i)⁻¹, ?_⟩)).antisymm (cuspidal_subset fun i => ?_)⟩
  · rw [← one, ← hγ, inv_inv]
    exact conj_mem_procyclicSubgroup _ (power_mem_procyclicSubgroup (cont i) u.isUnit.dvd)
  · exact hγ i ▸ conj_mem_cuspidal _ (mem_cuspidal_of_mem (j := e i) (one i ▸ power_mem_procyclicSubgroup (cont i) (one_dvd _)))

theorem exists_isFreeBasis : ∃ (k : ℕ) (x : Fin (k + 1) → D), 1 ≤ k ∧ IsFreeBasis p x := by
  obtain ⟨g, n, a, b, c, hgn, h, -⟩ := h.exists_presentation
  have e : Fin (2 * g + n - 1 + 1) ≃ Fin g ⊕ Fin g ⊕ Fin n := Fintype.equivOfCardEq (by simp; omega)
  exact ⟨_, _, by omega, (Punctured.isFreeBasis h).comp_equiv e⟩

variable [TotallyDisconnectedSpace D]

theorem not_isOfFinOrder (j : J) : ¬ IsOfFinOrder (z j) := fun fin => by
  obtain ⟨hD, g, n, a, b, c, e, -, hgn, word, ⟨u, hu⟩, lift⟩ := h
  obtain ⟨i, rfl⟩ := e.surjective j
  obtain ⟨power, cont, one, conj⟩ := hu i
  rw [← one] at fin
  exact IsProSurfacePresentation.not_isOfFinOrder ⟨hD, word, lift⟩ hgn i <| conj.isOfFinOrder <| fin.of_mem_zpowers <|
    procyclicSubgroup_le (Set.Finite.isClosed fin.finite_zpowers) (Subgroup.mem_zpowers _) (power_mem_procyclicSubgroup cont (one_dvd _))

variable [CompactSpace D]

theorem eventually_exists_padicCharacter (j : J) : ∀ᶠ U : OpenNormalSubgroup D in atBot,
    ∃ (x : U.toSubgroup) (n : ℕ) (ε : U.toSubgroup →ₜ* Multiplicative ℤ_[p]), x.1 = z j ^ n ∧ ε x ≠ 1 := by
  obtain ⟨N, hN, central⟩ := Punctured.exists_central h.1 (x := z j) fun e => h.not_isOfFinOrder j (e ▸ .one)
  let π := QuotientGroup.mk' N.toSubgroup
  have : (zpowers (π (z j))).Normal := ⟨by
    rintro _ ⟨k, rfl⟩ γ
    exact ⟨k, ((central γ).zpow_left k).symm.mul_inv_cancel.symm⟩⟩
  let H := (zpowers (π (z j))).comap π
  have hH : IsOpen (H : Set D) := isLocallyConstant_mk N (zpowers (π (z j))).carrier
  have := compactSpace_of_isOpen hH
  obtain ⟨_, _, -, free⟩ := h.exists_isFreeBasis
  obtain ⟨y, free⟩ := free.nielsen_schreier_index_formula hH
  obtain ⟨φ, hφ, one, -⟩ := ProP.Generic.exists_padicPow (h.1 N (π (z j))).choose_spec
  choose k hk using fun i => Subgroup.mem_zpowers_iff.1 (y i).2
  obtain ⟨ε, hε⟩ := free.exists_padicCharacter (.ofAdd 1 ^ k ·)
  have eq : φ.comp ε.toMonoidHom = π.comp H.subtype := eq_of_eqOn_generators free.dense (hφ.comp_continuous ε.continuous)
    ((isLocallyConstant_mk N).comp_continuous continuous_subtype_val) <| Set.forall_mem_range.2 fun i =>
      (congrArg φ (congrFun hε i)).trans (by rw [map_zpow, one, hk]; rfl)
  let x : H := ⟨z j, Subgroup.mem_zpowers _⟩
  have ne : ε x ≠ 1 := fun e => hN ((DFunLike.congr_fun eq x).symm.trans ((congrArg φ e).trans φ.map_one))
  filter_upwards [eventually_le_atBot N] with U le
  have le : U.toSubgroup ≤ H := le_trans le (QuotientGroup.le_comap_mk' _ _)
  exact ⟨⟨_, U.toSubgroup.pow_index_mem (z j)⟩, _, ε.comp ⟨Subgroup.inclusion le, continuous_inclusion le⟩, rfl,
    fun e => ne ((pow_eq_one_iff_left U.toSubgroup.index_ne_zero_of_finite).1 ((map_pow ε x _).symm.trans e))⟩

theorem eventually_mul_card_cusps_le_index (c : ℕ) : ∀ᶠ U : OpenNormalSubgroup D in atBot, ∃ T : Finset U.toSubgroup, T.Nonempty ∧
    c * T.card ≤ U.toSubgroup.index ∧ (∀ y ∈ T, y.1 ∈ cuspidal z) ∧
      ∀ x : U.toSubgroup, x.1 ∈ cuspidal z → ∃ y ∈ T, ∃ u, u⁻¹ * x * u ∈ procyclicSubgroup y := by
  have := h.finite
  have := Fintype.ofFinite J
  filter_upwards [Punctured.eventually_sum_le h.not_isOfFinOrder c] with U few
  choose s mem all using Punctured.exists_cusps U z
  have fin := Set.finite_range (Sigma.uncurry s)
  have hs (j i) : s j i ∈ fin.toFinset := fin.mem_toFinset.2 ⟨⟨j, i⟩, rfl⟩
  refine ⟨fin.toFinset, ⟨_, hs h.nonempty.some default⟩, (Nat.mul_le_mul_left c ?_).trans few, fun y hy => ?_,
    fun x ⟨j, γ, hx⟩ => (all j γ x hx).elim fun i hi => ⟨_, hs j i, hi⟩⟩
  · rw [← Nat.card_eq_card_finite_toFinset]
    exact (Finite.card_range_le _).trans_eq Nat.card_sigma
  · obtain ⟨⟨j, i⟩, rfl⟩ := fin.mem_toFinset.1 hy
    exact mem j i

theorem eventually_two_le : ∀ᶠ U : OpenNormalSubgroup D in atBot, ∀ (g : ℕ) (Q : Type) [Group Q] [TopologicalSpace Q]
    [T2Space Q] (q : U.toSubgroup →* Q), Continuous q → Surjective q →
      q.ker ≤ (Subgroup.closure {x : U.toSubgroup | x.1 ∈ cuspidal z}).topologicalClosure →
      IsProSurfaceGroup p g Q → 2 ≤ g := by
  obtain ⟨g, n, a, b, c, hgn, h, hc⟩ := h.exists_presentation
  filter_upwards [Punctured.eventually_le_orderOf (h.not_isOfFinOrder hgn 0) 5,
    Punctured.eventually_sum_le (h.not_isOfFinOrder hgn) 2] with U large few g' Q _ _ _ q cont surj ker hQ
  have large : 5 ≤ U.toSubgroup.index := large.trans orderOf_le_card
  have := Nat.mul_le_mul_left U.toSubgroup.index (show 3 ≤ 2 * g + (n + 1) from hgn)
  suffices U.index * (2 * g + (n + 1)) ≤ 2 * U.index + ∑ i, (zpowers (c i : D ⧸ U.toSubgroup)).index + 2 * g' by omega
  refine Cusps.Wreath.riemannHurwitz_le h U hQ (q := ⟨q, cont⟩) surj fun χ hχ x hx => ?_
  have closed : IsClosed (χ.ker : Set U.toSubgroup) := hχ.1.isClosed_fiber 1
  refine Subgroup.topologicalClosure_minimal _ (χ.ker.closure_le.2 fun y hy => ?_) closed (ker hx)
  obtain ⟨i, γ, hy⟩ := hc.subset hy
  let s : U.toSubgroup := ⟨(γ * c i * γ⁻¹) ^ orderOf (↑(γ * c i * γ⁻¹) : D ⧸ U.toSubgroup), by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, pow_orderOf_eq_one]⟩
  exact procyclicSubgroup_le closed (hχ.2 i γ s (Subgroup.npow_mem_zpowers _ _)) <| coe_mem_procyclicSubgroup.1 <|
    mem_procyclicSubgroup_pow U (by simpa [mul_assoc] using conj_mem_procyclicSubgroup γ hy) y.2

end IsPuncturedGroup
end MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes
