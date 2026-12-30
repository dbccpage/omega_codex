import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.DerivationExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.FixedField
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.ConstantsTransport

noncomputable section
namespace ProPGrothendieck.CurveTowers.A
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch IntermediateField ProPGrothendieck.SurfaceActionLimitTower.C
theorem exists_action_restrict_intermediateField {k F G : Type} [Field k] [Field F] [Algebra k F] [Group G] (af : G →* RingAut F) (E : IntermediateField k F) (h : ∀ d, ∀ z ∈ E, af d z ∈ E) :
    ∃ af' : G →* RingAut E, ∀ d z, (af' d z).1 = af d z :=
  ⟨.mk' (fun d => ⟨⟨fun z => ⟨af d z, h d z z.2⟩, fun z => ⟨af d⁻¹ z, h _ z z.2⟩, fun z => Subtype.ext (by simp), fun z => Subtype.ext (by simp)⟩,
    fun y z => Subtype.ext (map_mul (af d) y.1 z.1), fun y z => Subtype.ext (map_add (af d) y.1 z.1)⟩) fun d e => RingEquiv.ext fun z => Subtype.ext (DFunLike.congr_fun (map_mul af d e) z.1), fun _ _ => rfl⟩
variable {k F G : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F] [Group G] [Finite G] (af : G →* RingAut F) (hi : Function.Injective af) (hc : ∀ d c, af d (algebraMap k F c) = algebraMap k F c)
omit [CharZero k] [IsAlgClosed k] [Finite G] in
include hc in
theorem mem_fixedField_top_iff_forall (z : F) : z ∈ fx k af ⊤ ↔ ∀ d, af d z = z := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  simpa using mem_fixedField_iff_of_linear_action k G F af ⟨hc, fun _ => isOpen_discrete _⟩ ⊤ z
include hi hc
theorem exists_genus_fx_top {n : ℕ} (h : IsFunctionFieldOfGenus k F n) : ∃ g, IsFunctionFieldOfGenus k (fx k af ⊤) g := by
  have mem := mem_fixedField_top_iff_forall af hc
  let : MulSemiringAction G F := MulSemiringAction.compHom F af
  have : IsGaloisGroup G (fx k af ⊤) F :=
    { faithful := ⟨fun e => hi (RingEquiv.ext e)⟩
      commutes := ⟨fun d a z => show af d (a.1 * z) = a.1 * af d z by rw [map_mul, (mem _).1 a.2 d]⟩
      isInvariant := ⟨fun z hz => ⟨⟨z, (mem z).2 hz⟩, rfl⟩⟩ }
  have := IsGaloisGroup.finiteDimensional G (fx k af ⊤) F
  by_contra o
  have : Algebra.IsAlgebraic k (fx k af ⊤) := ⟨fun x => by
    obtain ⟨c, e⟩ := mem_bot.1 (by_contra fun m => o (finiteDimensional_and_genus_of_subfield_ne_bot h x m).2 : algebraMap _ F x ∈ (⊥ : IntermediateField k F))
    exact (show algebraMap k _ c = x from Subtype.ext e) ▸ isAlgebraic_algebraMap c⟩
  have := Algebra.IsAlgebraic.trans k (fx k af ⊤) F
  obtain ⟨_, _, _, -⟩ := h
  exact RatFunc.transcendental_X (K := k) ((isAlgebraic_algebraMap_iff (algebraMap (RatFunc k) F).injective).1 (Algebra.IsAlgebraic.isAlgebraic _))
variable {p : ℕ} [hp : Fact p.Prime] (p2 : p ≠ 2) (hP : IsPGroup p G)
include p2 hP
omit hi hc in
theorem exists_pow_odd_eq_one : ∃ m, ∀ d : G, d ^ (2 * m + 1) = 1 := by
  obtain ⟨e, he⟩ := IsPGroup.iff_card.1 hP
  obtain ⟨m, hm⟩ := (hp.out.odd_of_ne_two p2).pow (n := e)
  exact ⟨m, fun d => by rw [← hm, ← he, pow_card_eq_one']⟩
theorem isCyclic_of_genus_zero (h : IsFunctionFieldOfGenus k F 0) : IsCyclic G := by
  classical
  obtain _ | _ := subsingleton_or_nontrivial G
  · infer_instance
  have := hP.center_nontrivial
  obtain ⟨n, n0, hn⟩ := (hP.to_subgroup (Subgroup.center G)).nontrivial_iff_card.1 this
  obtain ⟨⟨z, zc⟩, hz⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center G) p (hn ▸ dvd_pow_self p n0.ne')
  rw [← Subgroup.orderOf_coe] at hz
  have cZ : Nat.card (Subgroup.zpowers z) = p := (Nat.card_zpowers z).trans hz
  have i' : Function.Injective (af.comp (Subgroup.zpowers z).subtype) := hi.comp Subtype.val_injective
  obtain ⟨g, hg⟩ := exists_genus_fx_top _ i' (fun d => hc d.1) h
  obtain ⟨f1, -, f3⟩ := TowerLevels₃.fx_holds₂ k F _ _ 0 g i' (fun d => hc d.1) h hg
  have : Fact (Nat.card (Subgroup.zpowers z)).Prime := ⟨cZ.symm ▸ hp.out⟩
  have z1 : (⟨z, Subgroup.mem_zpowers z⟩ : Subgroup.zpowers z) ≠ 1 := fun o => hp.out.ne_one (hz.symm.trans (orderOf_eq_one_iff.2 (congrArg Subtype.val o)))
  have := Fintype.ofFinite (Subgroup.zpowers z)
  rw [finsum_cond_eq_sum_of_cond_iff (t := Finset.univ.erase 1) _ fun _ => by simp, Finset.sum_congr rfl (g := fun _ => {O : Place k F | ProfiniteSurfaceGroupLocal.MapsPlaceTo af z O O}.ncard) fun d m => congrArg _ (Set.ext fun O => by
    obtain ⟨u, hu⟩ := f1 O
    refine (hu d).trans (.trans ?_ (hu ⟨z, Subgroup.mem_zpowers z⟩).symm)
    obtain o | o := (Subgroup.zpowers u).eq_bot_or_eq_top_of_prime_card <;> rw [o]
    · exact iff_of_false (Finset.mem_erase.1 m).1 z1
    · rfl), Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ← Nat.card_eq_fintype_card, cZ, smul_eq_mul] at f3
  obtain ⟨O₁, O₂, ne, hX⟩ : ∃ a b, a ≠ b ∧ {O : Place k F | ProfiniteSurfaceGroupLocal.MapsPlaceTo af z O O} = {a, b} := Set.ncard_eq_two.1 (by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp.out.two_le
    obtain rfl : g = 0 := by_contra fun o => by
      have := Nat.mul_le_mul_left (q + 2) (show 2 ≤ 2 * g by omega)
      omega
    exact Nat.eq_of_mul_eq_mul_left (show 0 < q + 2 - 1 by omega) (by omega))
  obtain ⟨g', hg'⟩ := exists_genus_fx_top af hi hc h
  obtain ⟨u, hu⟩ := (TowerLevels₃.fx_holds₂ k F _ af 0 g' hi hc h hg').1 O₁
  obtain ⟨m, hm⟩ := exists_pow_odd_eq_one p2 hP
  refine ⟨u, fun d => (hu d).1 ?_⟩
  obtain ⟨e, rfl⟩ : ∃ e, d = e * e := ⟨d ^ (m + 1), by rw [← pow_add, show m + 1 + (m + 1) = 2 * m + 1 + 1 by omega, pow_succ, hm, one_mul]⟩
  obtain ⟨f, hf⟩ := TowerLevels₃.exists_place_equiv (.refl k) (af e) (hc e)
  have st : ∀ O ∈ ({O₁, O₂} : Set _), f O ∈ ({O₁, O₂} : Set _) := hX ▸ fun O m => (af e).surjective.forall.2 fun w => by
    rw [← RingAut.mul_apply, ← map_mul, ← Subgroup.mem_center_iff.1 zc, map_mul, RingAut.mul_apply, hf, hf]
    exact m w
  have : f (f O₁) = O₁ := by
    obtain a | a := st O₁ (.inl rfl)
    · rw [a, a]
    obtain b | b := st O₂ (.inr rfl)
    · rw [a, b]
    · exact absurd (f.injective (a.trans b.symm)) ne
  intro w
  rw [map_mul, RingAut.mul_apply, ← hf, ← hf, this]
theorem isCyclic_of_double_cover {n : ℕ} (h : IsFunctionFieldOfGenus k F n) (n2 : 2 ≤ n) (t : F) (ht : Module.finrank k⟮t⟯ F = 2) : IsCyclic G := by
  obtain ⟨_, _, _, rfl⟩ := h
  obtain ⟨hd, u, hu⟩ := (canonical_map_birational_or_hyperelliptic n2).1.resolve_left fun o => (canonical_map_birational_or_hyperelliptic n2).2.1 o ⟨t, ht⟩
  have st := fun d => algEquiv_apply_mem_can (k := k) (AlgEquiv.ofRingEquiv (f := af d) (hc d))
  rw [hu] at hd st
  obtain ⟨af', ha⟩ := exists_action_restrict_intermediateField af k⟮u⟯ st
  have tr : Transcendental k u := fun a => by
    rw [(finrank_adjoin_eq_zero_iff u).2 (minpoly.mem_range_of_degree_eq_one k _ (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible a.isIntegral)))] at hd
    omega
  refine isCyclic_of_genus_zero af' ((injective_iff_map_eq_one _).2 fun d o => ?_) (fun d c => Subtype.ext ((ha d _).trans (hc d c))) p2 hP
    (TowerLevels₃.genus_transport_constants (.refl k) (RatFunc.algEquivOfTranscendental u tr).toRingEquiv (AlgEquiv.commutes _) ⟨_, inferInstance, inferInstance, genus_ratFunc_eq_zero⟩)
  have : FiniteDimensional k⟮u⟯ F := Module.finite_of_finrank_pos (by omega)
  let τ : F ≃ₐ[k⟮u⟯] F := AlgEquiv.ofRingEquiv (f := af d) fun z => (ha d z).symm.trans (by rw [o]; rfl)
  have a : orderOf τ ≤ 2 := orderOf_le_card_univ.trans (AlgEquiv.card_le.trans hd.le)
  have b := orderOf_pos τ
  have c : τ ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.1 (by interval_cases orderOf τ <;> simp)
  have e : d ^ 2 = 1 := hi (by
    rw [map_pow, map_one, sq]
    rw [sq] at c
    exact RingEquiv.ext fun x => AlgEquiv.congr_fun c x)
  obtain ⟨m, hm⟩ := exists_pow_odd_eq_one p2 hP
  have := hm d
  rwa [pow_succ, pow_mul, e, one_pow, one_mul] at this
end ProPGrothendieck.CurveTowers.A
