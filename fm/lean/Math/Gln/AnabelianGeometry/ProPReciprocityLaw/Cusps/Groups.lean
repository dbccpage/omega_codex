import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Levels
import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Wreath

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP
open Filter Topology Forms.Rigidity Cusps
open AnabelianReciprocityLaw (Extension)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Extension K}

theorem Cusps.eventually_le_orderOf {x : X.Δ} (hx : ¬ IsOfFinOrder x) (m : ℕ) :
    ∀ᶠ N : OpenNormalSubgroup X.E in atBot, m ≤ orderOf (x : X.Δ ⧸ (geometricPart N).toSubgroup) := by
  have ne : 1 ≠ x ^ m.factorial := fun e => hx (isOfFinOrder_iff_pow_eq_one.2 ⟨_, m.factorial_pos, e.symm⟩)
  filter_upwards [eventually_geometricPart_subset (isOpen_ne.mem_nhds ne)] with N hN
  refine le_of_not_ge fun le => hN _ ?_ rfl
  exact (QuotientGroup.eq_one_iff (N := (geometricPart N).toSubgroup) (x ^ m.factorial)).1
    (orderOf_dvd_iff_pow_eq_one.1 (Nat.dvd_factorial (orderOf_pos _) le))

namespace IsProHyperbolic
variable (hX : IsProHyperbolic p X)
include hX

omit [Fact p.Prime] in
theorem isProPGroup : IsProPGroup p X.Δ := let ⟨_, _, _, _, _, _, h, _⟩ := hX.type; h.1

omit [Fact p.Prime] in
theorem cuspidal_subset : X.cuspidal ⊆ X.Δ := by
  rintro x ⟨I, hI, hx⟩
  obtain ⟨g, n, -, a, b, c, -, hc⟩ := hX.type
  obtain ⟨i, d, rfl⟩ := hc.subset hI
  exact AnabelianReciprocityLaw.Layers.Cusps.closure_zpowers_le X.isClosed_Δ (Subtype.prop _) hx

omit [Fact p.Prime] in
theorem finite_hom (Q : Type) [Group Q] [Finite Q] : {χ : X.Δ →* Q | IsLocallyConstant χ}.Finite :=
  let ⟨_, _, _, _, _, _, h, _⟩ := hX.type; h.finite_hom Q

theorem eventually_not_le : ∀ᶠ N : OpenNormalSubgroup X.E in atBot, ∀ I ∈ X.cuspGroups, ¬ I ≤ N.toSubgroup := by
  obtain ⟨g, n, hgn, a, b, c, h, hc⟩ := hX.type
  have ne (i : Fin n) : 1 ≠ c i := fun e => h.not_isOfFinOrder hgn i (e ▸ .one)
  filter_upwards [eventually_all.2 fun i => eventually_geometricPart_subset (isOpen_ne.mem_nhds (ne i))] with N hN I hI le
  obtain ⟨i, d, rfl⟩ := hc.subset hI
  have : (c i).1 ∈ N.toSubgroup := by
    simpa [mul_assoc] using N.isNormal'.conj_mem' _ (le (AnabelianReciprocityLaw.Layers.Cusps.mem_closure_zpowers _)) d
  exact hN i _ this rfl

theorem bot_notMem : ⊥ ∉ X.cuspGroups := fun h => hX.eventually_not_le.exists.elim fun _ hN => hN _ h bot_le

omit [Fact p.Prime] in
theorem isCountablyGenerated_nhds [NumberField K] : (𝓝 (1 : X.E)).IsCountablyGenerated := by
  have : Countable (OpenNormalSubgroup X.Δ) := let ⟨_, _, _, _, _, _, h, _⟩ := hX.type; h.countable_openNormalSubgroup
  have : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have : Countable (AlgebraicClosure K) := Set.countable_univ_iff.1 <|
    (Algebraic.countable K _).mono fun x _ => Algebra.IsAlgebraic.isAlgebraic x
  choose M hM using fun N : OpenNormalSubgroup X.Δ => (Marking.id X).exists_openNormalSubgroup N.mem_nhds_one
  let U : OpenNormalSubgroup X.Δ ⊕ AlgebraicClosure K → OpenSubgroup X.E :=
    Sum.elim (M · |>.toOpenSubgroup) fun y => .comap X.proj X.continuous ⟨_, stabilizer_isOpen_of_isIntegral y⟩
  suffices 𝓝 (1 : X.E) = ⨅ i, 𝓟 (U i : Set X.E) from this ▸ inferInstance
  refine le_antisymm (le_iInf fun i => le_principal_iff.2 (U i).mem_nhds_one)
    (le_nhds_of_unique_clusterPt fun e he => ?_)
  have mem (i) : e ∈ U i := isClosed_iff_clusterPt.1 (U i).isClosed e (he.mono (iInf_le _ i))
  let δ : X.Δ := ⟨e, AlgEquiv.ext fun y => mem (.inr y)⟩
  refine congrArg Subtype.val (Forms.Rigidity.eq_of_forall_mk_eq (x := δ) (y := 1) fun N => ?_)
  exact (QuotientGroup.eq_one_iff δ).2 ((Set.image_id _).le (hM N δ (mem (.inl N))))

omit [Fact p.Prime] in
theorem exists_tendsto_lift [NumberField K] {k : Type} [Field k] (ι : AlgebraicClosure K →+* k) :
    ∃ s : (k ≃+* k) → X.E, Tendsto s (globalGalois k) (𝓝 1) ∧
      ∀ᶠ σ in globalGalois k, ∀ y, ι (X.proj (s σ) y) = σ (ι y) := by
  have := hX.isCountablyGenerated_nhds
  obtain ⟨U, hU, basis⟩ := (closed_nhds_basis (1 : X.E)).exists_antitone_subbasis
  let F (σ : k ≃+* k) : Set X.E := {e | ∀ y, ι (X.proj e y) = σ (ι y)}
  have closed (σ : k ≃+* k) (n : ℕ) : IsClosed (U n ∩ F σ) := (hU n).2.inter <| .preimage X.continuous <|
    Set.Subsingleton.isClosed (s := {τ : AnabelianReciprocityLaw.GaloisGroup K | ∀ y, ι (τ y) = σ (ι y)})
      fun _ h _ h' => AlgEquiv.ext fun y => ι.injective ((h y).trans (h' y).symm)
  have (σ : k ≃+* k) : ∃ e, ∀ n : {n // (U n ∩ F σ).Nonempty}, e ∈ U n ∩ F σ := by
    cases isEmpty_or_nonempty {n // (U n ∩ F σ).Nonempty}
    · exact ⟨1, isEmptyElim⟩
    exact Set.nonempty_iInter.1 <| IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _
      (Antitone.directed_ge fun _ _ h => Set.inter_subset_inter_left _ (basis.antitone h)) (·.2)
      (fun n => (closed σ n).isCompact) fun n => closed σ n
  choose s hs using this
  have (n : ℕ) : ∀ᶠ σ in globalGalois k, s σ ∈ U n ∩ F σ :=
    (eventually_exists_lift X ι (hU n).1).mono fun σ h => hs σ ⟨n, h⟩
  exact ⟨s, basis.1.tendsto_right_iff.2 fun n _ => (this n).mono fun _ h => h.1, (this 0).mono fun _ h => h.2⟩

theorem eventually_two_le : ∀ᶠ N : OpenNormalSubgroup X.E in atBot, ∀ (g : ℕ) (P : ProfiniteGrp.{0})
    (q : (geometricPart N).toSubgroup →* P), Continuous q → Function.Surjective q →
      (∀ x, q x = 1 → x.1.1 ∈ cuspidalPart N) → IsProSurfaceGroup p g P → 2 ≤ g := by
  obtain ⟨g, n, hgn, a, b, c, h, hc⟩ := hX.type
  obtain ⟨z, hz⟩ := h.exists_not_isOfFinOrder hgn
  filter_upwards [eventually_le_orderOf hz 5, eventually_all.2 fun i =>
    eventually_le_orderOf (h.not_isOfFinOrder hgn i) (2 * (n + 1))] with N large order γ P q cont surj ker hP
  let U := (geometricPart N).toSubgroup
  have large : 5 ≤ U.index := large.trans orderOf_le_card
  have few : 2 * ∑ i, (Subgroup.zpowers (c i : X.Δ ⧸ U)).index ≤ U.index := by
    have (i : Fin n) : 2 * (n + 1) * (Subgroup.zpowers (c i : X.Δ ⧸ U)).index ≤ U.index := by
      grw [order i, ← Nat.card_zpowers]
      exact (Subgroup.card_mul_index _).le
    have := Finset.univ.sum_le_card_nsmul _ _ fun i _ => this i
    rw [← Finset.mul_sum, Finset.card_fin, smul_eq_mul] at this
    exact Nat.le_of_mul_le_mul_left (c := n + 1) (by linarith) n.succ_pos
  suffices U.index * (2 * g + n) ≤ 2 * U.index + ∑ i, (Subgroup.zpowers (c i : X.Δ ⧸ U)).index + 2 * γ by
    have := Nat.mul_le_mul_left U.index (show 3 ≤ 2 * g + n from hgn)
    omega
  refine Wreath.riemannHurwitz_le h (geometricPart N) hP (q := ⟨q, cont⟩) surj fun χ hχ x hx => ?_
  let H := χ.ker.map (X.Δ.subtype.comp U.subtype)
  have closed : IsClosed (H : Set X.E) := (X.isClosed_Δ.isClosedMap_subtype_val.comp
    (geometricPart N).isClosed.isClosedMap_subtype_val) _ (hχ.1.isClosed_fiber 1)
  suffices cuspidalPart N ≤ H from
    (Subgroup.mem_map_iff_mem (f := X.Δ.subtype.comp U.subtype) (K := χ.ker)
      (X.Δ.subtype_injective.comp U.subtype_injective)).1 (this (ker x hx))
  refine Subgroup.topologicalClosure_minimal _ (H.closure_le.2 fun y ⟨⟨I, hI, hy⟩, hN⟩ => ?_) closed
  obtain ⟨i, d, rfl⟩ := hc.subset hI
  refine closure_minimal ?_ closed (N.isOpen.closure_inter ⟨hy, hN⟩)
  rintro _ ⟨⟨k, rfl⟩, hk⟩
  exact ⟨⟨(d * c i * d⁻¹) ^ k, hk⟩, hχ.2 i d _ ⟨k, rfl⟩, rfl⟩

end IsProHyperbolic
end MainClauses.AnabelianReciprocity.ProP
