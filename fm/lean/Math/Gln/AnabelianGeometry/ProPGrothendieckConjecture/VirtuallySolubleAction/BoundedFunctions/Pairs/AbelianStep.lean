import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Pairs.MatrixForm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.DeckGroupFaithful
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.HomologyLemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.InversePoint

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] {O U : Subgroup Q} {d d' r r' : ℕ} (L : layerDualityProperties p U d)
include L
omit [IsTopologicalGroup Q] [CompactSpace Q] in
theorem generic_rank_unique {M : Fa p U} (t : HoldsOffThinSet fun ψ => finrank ℂ_[p] (M ψ) = r + 1) (t' : HoldsOffThinSet fun ψ => finrank ℂ_[p] (M ψ) = r' + 1) : r = r' := by
  have := L.dom
  obtain ⟨_, -, -, a, b⟩ := exists_point_of_holdsOffThinSubset (Th_and_of_isDomain t t')
  omega
variable (h : IsOpenAbelianQuotient O U)
theorem th_twist_restrict_ne_one {R : Pt p U → Prop} (t : HoldsOffThinSet R) : HoldsOffThinSet fun ψ => ψ.comp (Subgroup.inclusion h.2.1) ≠ 1 ∧ ∀ ζ : charactersTrivialOnSubgroup p h.2.1, R (ψ * ζ.1) := by
  have := L.dom
  have := finite_characters_trivial_on_subgroup (p := p) h
  have := Subgroup.Normal.of_commutator_le _ (commutator_le_of_isOpenAbelianQuotient h)
  obtain ⟨y, k⟩ := L.nt _ (relIndex_ne_zero_of_isOpen₃ (U := U) h.1)
  exact Th_and_of_isDomain (holdsOffThinSubset_mono k fun ψ _ _ n z => n (DFunLike.congr_fun z ⟨_, (O.subgroupOf U).pow_index_mem y⟩)) (holdsOffThinSubset_mono (holdsOffThinSet_forall_finite Set.finite_univ fun (ζ : charactersTrivialOnSubgroup p h.2.1) _ => th_mul_of_mem_ch L.bf (trivialOn_mem_finiteOrderCharacters h ζ) t) fun _ _ _ a ζ => a ζ trivial)
variable (L' : layerDualityProperties p O d')
include L' h
theorem eq_mul_relIndex : d' = d * O.relIndex U := by
  obtain ⟨ψ, -, c, n, -⟩ := exists_point_of_holdsOffThinSubset (th_twist_restrict_ne_one L h (Th_of_forall_continuous fun _ _ => trivial))
  have := finrank_sup_up_eq_mul_relIndex_add_one h (M := ContinuousTwistedCocycles) n fun ζ => have c := c.mul (trivialOn_mem_finiteOrderCharacters h ζ).continuous
    ⟨bc_le_zc c, le_rfl, L.dz _ c fun z => n (by rw [← mul_trivialOn_comp_inclusion h ψ ζ, z]; rfl)⟩
  rw [coboundaries_sup_up_cocycles_eq h c, L'.dz _ (c.comp (continuous_inclusion h.2.1)) n] at this
  omega
theorem family_restrict_abelian_step {M : Fa p U} {M' : Fa p O} (s : sat M = M) (s' : sat M' = M') (t : HoldsOffThinSet fun ψ => finrank ℂ_[p] (M ψ) = r + 1) (t' : HoldsOffThinSet fun ψ => finrank ℂ_[p] (M' ψ) = r' + 1)
    (u : HoldsOffThinSet fun ψ => up h.2.1 M ψ ≤ M' (ψ.comp (Subgroup.inclusion h.2.1))) : r * O.relIndex U ≤ r' ∧ (r * O.relIndex U = r' →
      HoldsOffThinSet (fun ψ => TwistedCoboundaries (ψ.comp (Subgroup.inclusion h.2.1)) ⊔ up h.2.1 M ψ = M' (ψ.comp (Subgroup.inclusion h.2.1))) ∧ HoldsOffThinSet fun ψ => up h.2.1 (pp M) ψ ≤ pp M' (ψ.comp (Subgroup.inclusion h.2.1))) := by
  have := L.dom
  have o : Continuous (Subgroup.inclusion h.2.1) := continuous_inclusion h.2.1
  obtain ⟨-, -, -, _, -, a, -, k⟩ := L'.st M' s'
  obtain rfl := generic_rank_unique L' t' a
  set ι := Subgroup.inclusion h.2.1
  have w : HoldsOffThinSet fun ψ => r * O.relIndex U ≤ r' ∧ (r * O.relIndex U = r' → TwistedCoboundaries (ψ.comp ι) ⊔ up h.2.1 M ψ = M' (ψ.comp ι) ∧ pq (inverseCharacterHom (ψ.comp ι)) (M' (ψ.comp ι)) ≤ pp M' (inverseCharacterHom (ψ.comp ι))) :=
    holdsOffThinSubset_mono (Th_and_of_isDomain u (th_twist_restrict_ne_one L h t)) fun ψ _ c a => by
      have e : finrank ℂ_[p] ↥(TwistedCoboundaries (ψ.comp ι) ⊔ up h.2.1 M ψ) = _ := finrank_sup_up_eq_mul_relIndex_add_one h a.2.1 fun ζ => have c := coboundaries_le_and_le_cocycles_of_sat_eq s (c.mul (trivialOn_mem_finiteOrderCharacters h ζ).continuous : Continuous (ψ * ζ.1)); ⟨c.1, c.2, a.2.2 ζ⟩
      have c : Continuous (ψ.comp ι) := c.comp o
      have l := sup_le (coboundaries_le_and_le_cocycles_of_sat_eq s' c).1 a.1
      have := finite_of_finrank_eq_succ (L'.dz _ c a.2.1)
      have : Module.Finite ℂ_[p] (M' (ψ.comp ι)) := .of_injective _ (inclusion_injective (coboundaries_le_and_le_cocycles_of_sat_eq s' c).2)
      have := finrank_mono l
      have k := k _ c a.2.1
      exact ⟨by omega, fun _ => ⟨eq_of_le_of_finrank_le l (by omega), k.2 (by omega)⟩⟩
  refine ⟨(exists_point_of_holdsOffThinSubset w).elim fun _ a => a.2.2.1, fun e => ⟨holdsOffThinSubset_mono w fun _ _ _ a => (a.2 e).1, holdsOffThinSubset_mono (Th_and_of_isDomain (th_inverseChar L.bf w) (th_twist_restrict_ne_one L h (L.st M s).2.2.1)) fun ψ _ c a => ?_⟩⟩
  obtain ⟨⟨-, a⟩, -, b⟩ := a
  obtain ⟨a, a'⟩ := a e
  have i : ψ.comp ι * (inverseCharacterHom ψ).comp ι = 1 := by rw [← MonoidHom.mul_comp, mul_comm, inverseChar_mul_self]; rfl
  have c' := continuous_of_mul_eq_one (inverseChar_mul_self ψ) c
  rw [← eq_inverseChar_of_mul_eq_one i, ← a] at a'
  refine le_trans (iSup₂_le fun ζ z => ?_) a'
  have cz : Continuous (ψ * ζ) := c.mul (trivialOn_mem_finiteOrderCharacters h ⟨ζ, z⟩).continuous
  have l : ∀ v ∈ pp M (ψ * ζ), v ∘ ι ∈ ContinuousTwistedCocycles (ψ.comp ι) := fun v m => mul_trivialOn_comp_inclusion h ψ ⟨ζ, z⟩ ▸ comp_mem_zc_comp o ((coboundaries_le_and_le_cocycles_of_sat_eq (L.st M s).2.1 cz).2 m)
  have l' := map_le_iff_le_comap.2 (show pp M (ψ * ζ) ≤ (ContinuousTwistedCocycles (ψ.comp ι)).comap (LinearMap.funLeft _ _ ι) from l)
  refine le_orthogonal_symm i l' (sup_le (bc_le_pq i (c'.comp o) l') (iSup₂_le fun ξ x => ?_))
  rintro _ ⟨v, m, rfl⟩
  have cx : Continuous (inverseCharacterHom ψ * ξ) := c'.mul (trivialOn_mem_finiteOrderCharacters h ⟨ξ, x⟩).continuous
  have m' := (coboundaries_le_and_le_cocycles_of_sat_eq s cx).2 m
  refine (mem_pq_iff i).2 ⟨mul_trivialOn_comp_inclusion h _ ⟨ξ, x⟩ ▸ comp_mem_zc_comp o m', ?_⟩
  rintro _ ⟨w, n, rfl⟩
  have n' := (coboundaries_le_and_le_cocycles_of_sat_eq (L.st M s).2.1 cz).2 n
  obtain ⟨f, q⟩ : ∃ f, IsCupProductPrimitive₂ (inverseCharacterHom ψ * ξ) (ψ * ζ) v w f := (em _).elim (fun e => ((mem_pq_iff e).1 (b ⟨ζ, z⟩ _ e ▸ n)).2 v m) fun e => L.h2 _ _ cx cz e v m' w n'
  have q := pr_comp₂ o (pr_swap₂ m' n' q)
  rw [mul_trivialOn_comp_inclusion h ψ ⟨ζ, z⟩, mul_trivialOn_comp_inclusion h _ ⟨ξ, x⟩] at q
  exact ⟨_, q⟩
omit L L' h
theorem inv_conj_mem_of_conj_mem_open (o : IsOpen (U : Set Q)) {q : Q} (k : ∀ y ∈ U, q * y * q⁻¹ ∈ U) : ∀ y ∈ U, q⁻¹ * y * q ∈ U := fun y m => by
  have := U.quotient_finite_of_isOpen o
  have := Subgroup.finiteIndex_of_finite_quotient (H := U)
  have e : ∀ n : ℕ, ∀ y ∈ U, q ^ n * y * (q ^ n)⁻¹ ∈ U := fun n y m => by
    induction n with
    | zero => simpa
    | succ n i => convert k _ i using 1; rw [pow_succ']; group
  obtain ⟨n, a⟩ := Nat.exists_eq_succ_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := U.normalCore))
  have b := U.normalCore_le (U.normalCore.pow_index_mem q)
  rw [a] at b
  convert e n _ (mul_mem (mul_mem (inv_mem b) m) b) using 1
  rw [Nat.succ_eq_add_one]; group
end
theorem risingFamiliesPersist_of_ranks : BoundedFunctionRingProperties → RanksWithAlgebraicConstants → RisingFamiliesPersist := by
  intro _ ie p _ Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ hc hs U₀ hi c₀ M
  choose! d L using exists_layerProperties_of_isOpen primitivesFromValuesAndPairing_holds (saturatedFamilies_of_boundedRingNoetherianFactorial boundedRingNoetherianFactorial_holds primitivesFromValuesAndPairing_holds) p Q g a b G₀ h1 h2 h3 h4 h5
  replace ie := ie p Q g a b G₀ h1 h2 h3 h4 h5 E κ hc hs U₀ hi c₀
  have ke := deepGroupProperties_holds p Q g a b G₀ h1 h2 h3 h4 h5 E κ hc hs U₀ hi c₀
  have rh : ∀ U ≤ U₀, IsOpen (U : Set Q) → d U = d U₀ * U.relIndex U₀ := fun U l o => open_subgroup_induction_abelian_steps h2 o l (fun U => d U = d U₀ * U.relIndex U₀) (by simp) fun V l O h i => by
    rw [eq_mul_relIndex (L V (Subgroup.isOpen_mono h.2.1 h.1)) h (L O h.1), i, ← Subgroup.relIndex_mul_relIndex O V U₀ h.2.1 l]; ring
  refine ⟨fun R => ?_, fun m P => ?_⟩
  · choose! r rd rt using fun U (l : U ≤ U₀) o => ((L U o).st _ (R.2 U l o).1.1).2.2.2.imp fun _ a => And.intro a.1 a.2.1
    have mo : ∀ U ≤ U₀, ∀ U' ≤ U, IsOpen (U' : Set Q) → r U * U'.relIndex U ≤ r U' := fun U l U' l' o => open_subgroup_induction_abelian_steps h2 o l' (fun V => r U * V.relIndex U ≤ r V) (by simp) fun V k O h i => by
      have o := Subgroup.isOpen_mono h.2.1 h.1
      have k' := h.2.1.trans (k.trans l)
      rw [← Subgroup.relIndex_mul_relIndex O V U h.2.1 k, mul_left_comm, mul_comm]
      exact (Nat.mul_le_mul_right _ i).trans (family_restrict_abelian_step (L V o) h (L O h.1) (R.2 V (k.trans l) o).1.1 (R.2 O k' h.1).1.1 (rt V (k.trans l) o) (rt O k' h.1) ((R.2 V (k.trans l) o).2 O h)).1
    let S := {n | ∃ O ≤ U₀, IsOpenCharacteristicSubgroup O ∧ r O = O.relIndex U₀ * n}
    have bd : BddAbove S := ⟨d U₀, fun n ⟨O, l, c, e⟩ => Nat.le_of_mul_le_mul_left (by rw [← e, mul_comm, ← rh O l c.1]; exact rd O l c.1) (Nat.pos_of_ne_zero (relIndex_ne_zero_of_isOpen₃ c.1))⟩
    obtain ⟨U₁, l₁, c₁, e₁⟩ := Nat.sSup_mem (s := S) ⟨_, U₀, le_rfl, c₀, by simp; rfl⟩ bd
    refine ⟨U₁, l₁, c₁, r U₁, ⟨fun U l o k ⟨q, m, e⟩ => R.1 U (l.trans l₁) o k ⟨q, Subgroup.map_mono l₁ m, e⟩, fun U l => R.2 U (l.trans l₁)⟩, fun U l o => ?_⟩
    obtain ⟨O, k, c⟩ := exists_cr_le_of_sf h2 h3 o
    have k' := k.trans (l.trans l₁)
    obtain ⟨n, e⟩ := ie O k' c.1 (M O) _ c (R.2 O k' c.1).1.1 (R.1 O k' c.1) (rt O k' c.1)
    rw [(mo U₁ l₁ U l o).antisymm (Nat.le_of_mul_le_mul_right ((mo U (l.trans l₁) O k c.1).trans ?_) (Nat.pos_of_ne_zero (relIndex_ne_zero_of_isOpen₃ c.1)))]
    · exact rt U (l.trans l₁) o
    rw [e, e₁, ← Subgroup.relIndex_mul_relIndex O U U₀ k (l.trans l₁), ← Subgroup.relIndex_mul_relIndex U U₁ U₀ l l₁]
    exact (Nat.mul_le_mul_left _ (le_csSup bd ⟨O, k', c, e⟩)).trans_eq (by ring)
  have st := fun U (l : U ≤ U₀) O (h : IsOpenAbelianQuotient O U) => have o := Subgroup.isOpen_mono h.2.1 h.1
    (family_restrict_abelian_step (L U o) h (L O h.1) (P.1.2 U l o).1.1 (P.1.2 O (h.2.1.trans l) h.1).1.1 (P.2 U l o) (P.2 O (h.2.1.trans l) h.1) ((P.1.2 U l o).2 O h)).2 (by rw [← Subgroup.relIndex_mul_relIndex O U U₀ h.2.1 l]; ring)
  refine ⟨⟨d U₀ - m, ⟨fun U l o k ⟨_, ⟨q, n, rfl⟩, e⟩ ψ _ c => ?_, fun U l o => ⟨⟨((L U o).st _ (P.1.2 U l o).1.1).2.1, ?_⟩, fun O h => (st U l O h).2⟩⟩, fun U l o => ?_⟩,
    fun U l O h => ⟨((L O h.1).st _ (P.1.2 O (h.2.1.trans l) h.1).1.1).1, (st U l O h).1⟩⟩
  · let k' : U →* U := ((MulAut.conj q⁻¹).toMonoidHom.comp U.subtype).codRestrict U fun y => by simpa using inv_conj_mem_of_conj_mem_open o (fun y m => (show (k ⟨y, m⟩ : Q) = q * y * q⁻¹ from e ⟨y, m⟩) ▸ (k ⟨y, m⟩).2) y y.2
    have e' : ∀ y, (k' y : Q) = q⁻¹ * y * q⁻¹⁻¹ := fun _ => rfl
    replace e : ∀ y, (k y : Q) = q * y * q⁻¹ := e
    exact comp_mem_orthogonalFamily (L U o).bf (k' := k') (continuous_induced_rng.2 (Continuous.congr (by fun_prop) fun y => (e y).symm)) (continuous_induced_rng.2 (Continuous.congr (by fun_prop) fun y => (e' y).symm))
      (fun y => Subtype.ext (by rw [e, e']; group)) (fun y => Subtype.ext (by rw [e', e]; group)) (P.1.1 U l o k' ⟨_, ⟨q⁻¹, inv_mem n, rfl⟩, e'⟩)
  · obtain ⟨s, O, n, c, t⟩ := (P.1.2 U l o).1
    obtain ⟨O', k, c'⟩ := exists_cr_le_of_sf h2 h3 (O := O ⊓ U) (c.1.inter o)
    refine ⟨O', n, c', fun O₁ k₁ n₁ i c₁ ψ cψ => ?_⟩
    obtain ⟨j, -, v⟩ := (ke U l o).2 O₁ (k₁.trans (k.trans inf_le_right)) c₁
    obtain ⟨ρ, e, v⟩ := v (dr (HomologyTrivialStabilizer p κ.range O₁) n₁) ((Subgroup.map_subtype_le _).trans j)
    replace t := t O₁ (k₁.trans (k.trans inf_le_left)) n₁ i c₁
    have f : ∀ k (ψ : Pt p U), Continuous ψ → ψ.comp (ρ k).toMonoidHom = ψ := fun k ψ c => MonoidHom.ext ((v k).2.2 ψ c)
    rw [e] at t ⊢
    refine ⟨le_sup_left, (coboundaries_le_and_le_cocycles_of_sat_eq ((L U o).st _ s).2.1 cψ).2, ?_⟩
    rintro _ ⟨k, rfl⟩ w m
    exact f k ψ cψ ▸ comp_mem_orthogonalFamily (L U o).bf (k := (ρ k).toMonoidHom) (k' := (ρ k⁻¹).toMonoidHom) (v k).1 (v k⁻¹).1 (by simp) (by simp) (fun ψ c w m => (f k⁻¹ ψ c).symm ▸ (t ψ c).2.2 _ ⟨_, rfl⟩ w m) m
  · obtain ⟨-, -, -, r, -, a, t, -⟩ := (L U o).st _ (P.1.2 U l o).1.1
    rwa [generic_rank_unique (L U o) a (P.2 U l o), rh U l o, ← Nat.sub_mul] at t
end ProPGrothendieck.VirtuallySolubleAction
