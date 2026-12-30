import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeQuotientExamples.PuncturedLine
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.TowerInAlgebraicClosure

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.CurveSurfaceGroup AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ}
abbrev locallyConstantMonoidHom (E P : Type) [Group E] [TopologicalSpace E] [Group P] : Type := {t : E →* P // IsLocallyConstant t}
section
variable {E P : Type} [Group E] [TopologicalSpace E]
theorem bijective_locallyConstantMonoidHom_of_freeSys {r : ℕ} {e} (h : FreeSys p (⊤ : Subgroup E) r e) [Group P] [Finite P] (hP : IsPGroup p P) :
    Function.Bijective fun (t : locallyConstantMonoidHom E P) (i : Fin r) => t.1 (e i) := by
  refine (Function.bijective_iff_existsUnique _).2 fun a => ?_
  obtain ⟨t, ⟨h1, h2⟩, hu⟩ := h P hP a
  have hc : Continuous (Subgroup.topEquiv (G := E)).symm := continuous_id.subtype_mk _
  refine ⟨⟨t.comp (Subgroup.topEquiv (G := E)).symm.toMonoidHom, h1.comp_continuous hc⟩, funext h2, fun s hs => Subtype.ext ?_⟩
  obtain rfl := hu (s.1.comp (⊤ : Subgroup E).subtype) ⟨s.2.comp_continuous continuous_subtype_val, congrFun hs⟩
  rfl
variable {g d : ℕ} {α β : Fin g → E} {x : Fin d → E}
def generatorValues₂ (α β : Fin g → E) (x : Fin d → E) [Group P] (t : locallyConstantMonoidHom E P) : (Fin g → P) × (Fin g → P) × (Fin (d - 1) → P) :=
  (fun i => t.1 (α i), fun i => t.1 (β i), fun c => t.1 (x ⟨c + 1, by omega⟩))
theorem generatorValues_injective₂ (h : Pre p α β x) [Group P] [Finite P] (hP : IsPGroup p P) : Function.Injective (generatorValues₂ (P := P) α β x) := by
  intro t s e
  have r : ∀ t : E →* P, CuspedSurfaceGroupWeights.rel (fun i => t (α i)) (fun i => t (β i)) (fun c => t (x c)) = 1 := fun t => by rw [← as_rel_map, h.1, map_one]
  obtain ⟨a, b, c⟩ : _ ∧ _ ∧ _ := by simpa only [generatorValues₂, Prod.mk.injEq] using e
  refine Subtype.ext ((h.2 P hP _ _ _ (r s.1)).unique ⟨t.2, congrFun a, congrFun b, ?_⟩ ⟨s.2, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩)
  cases d with
  | zero => exact nofun
  | succ d =>
    have c' : (fun i : Fin d => t.1 (x i.succ)) = fun i => s.1 (x i.succ) := c
    refine Fin.cases ?_ (congrFun c')
    have := (r t.1).trans (r s.1).symm
    rw [a, b] at this
    simpa [CuspedSurfaceGroupWeights.rel, List.ofFn_succ, c'] using this
theorem generatorValues_surjective (h : Pre p α β x) [CommGroup P] [Finite P] (hP : IsPGroup p P) : Function.Surjective (generatorValues₂ (P := P) α β x) := by
  rintro ⟨a, b, c⟩
  cases d with
  | zero =>
    obtain ⟨t, ⟨h0, h1, h2, -⟩, -⟩ := h.2 P hP a b c (by simp [CuspedSurfaceGroupWeights.rel])
    exact ⟨⟨t, h0⟩, Prod.ext (funext h1) (Prod.ext (funext h2) (funext nofun))⟩
  | succ d =>
    obtain ⟨t, ⟨h0, h1, h2, h3⟩, -⟩ := h.2 P hP a b (Fin.cons (List.ofFn (n := d) c).prod⁻¹ c) (by simp [CuspedSurfaceGroupWeights.rel, List.ofFn_succ])
    exact ⟨⟨t, h0⟩, Prod.ext (funext h1) (Prod.ext (funext h2) (funext fun i => h3 (Fin.succ i)))⟩
theorem natCard_pi_prod_pi_prod_pi (g d : ℕ) [Finite P] : Nat.card ((Fin g → P) × (Fin g → P) × (Fin (d - 1) → P)) = Nat.card P ^ (2 * g + (d - 1)) := by
  simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin]
  ring
theorem freeProP_exists_not_commute [Fact p.Prime] {r : ℕ} (h : Fr p E r) : ∃ x y : E, x * y ≠ y * x := by
  obtain ⟨-, -, hr, e, he⟩ := h
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have := grp_heis_finite p
  let u : grp_Heis p := ⟨1, 0, 0⟩
  let v : grp_Heis p := ⟨0, 1, 0⟩
  obtain ⟨t, ht⟩ := (bijective_locallyConstantMonoidHom_of_freeSys he (grp_heis_pgroup p)).2 (Fin.cons u fun _ => v)
  refine ⟨e 0, e 1, fun o => ?_⟩
  have e1 := congrArg t.1 o
  rw [map_mul, map_mul, show t.1 (e 0) = u from congrFun ht 0, show t.1 (e 1) = v from congrFun ht 1] at e1
  have e3 := congrArg grp_Heis.c e1
  simp [u, v, grp_heis_mul] at e3
end
variable [Fact p.Prime]
theorem two_mul_genus_add_le_rank_iff_ker_le {k M Ω F : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field M] [Algebra k M] [Field Ω] [Algebra M Ω]
    [IsAlgClosed Ω] (hA : Algebra.IsAlgebraic M Ω) [Group F] [TopologicalSpace F] [T2Space F]
    (hι : Nonempty (k →+* Qb p)) {n r : ℕ} (hn : IsFunctionFieldOfGenus k M n) {e} (hF : FreeSys p (⊤ : Subgroup F) r e) (S : Finset (Place k M))
    (π : (Ω ≃ₐ[M] Ω) →* F) (hc : Continuous π) (hs : Function.Surjective π) (hin : ∀ γ, FixesMaxProPUnramifiedExtension p S γ → π γ = 1) :
    2 * n + (S.card - 1) ≤ r ↔ ∀ γ, π γ = 1 → FixesMaxProPUnramifiedExtension p S γ := by
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have : IsAlgClosure M Ω := ⟨inferInstance, hA⟩
  obtain ⟨E, _, _, _, _, π0, α, β, x, hπ, h'⟩ := exists_grp_and_pre p hA hι hn S
  have pull : ∀ {A B : Type} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B] (P : Type) [Group P] (a : (Ω ≃ₐ[M] Ω) →* A)
      (b : (Ω ≃ₐ[M] Ω) →* B) (q : A →* B), Continuous q → Function.Surjective b → (∀ γ, q (a γ) = b γ) →
      ∃ u : locallyConstantMonoidHom B P → locallyConstantMonoidHom A P, Function.Injective u ∧ ∀ t γ, (u t).1 (a γ) = t.1 (b γ) := fun P _ a b q c s o =>
    ⟨fun t => ⟨t.1.comp q, t.2.comp_continuous c⟩, fun t t' w => Subtype.ext (MonoidHom.ext (s.forall.2 fun γ =>
      o γ ▸ DFunLike.congr_fun (congrArg Subtype.val w) (a γ))), fun t γ => congrArg t.1 (o γ)⟩
  refine ⟨fun hg γ hγ N hN hO he hI => ?_, fun hk => ?_⟩
  · obtain ⟨q, hq, hqπ⟩ := as_lift π0 π hπ.1 hπ.2.1 hc fun γ h => hin γ ((hπ.2.2 γ).1 h)
    have : Finite ((Ω ≃ₐ[M] Ω) ⧸ N) := N.quotient_finite_of_isOpen hO
    have : DiscreteTopology ((Ω ≃ₐ[M] Ω) ⧸ N) := QuotientGroup.discreteTopology hO
    have hP : IsPGroup p ((Ω ≃ₐ[M] Ω) ⧸ N) := by
      obtain ⟨e, he⟩ := he
      exact IsPGroup.of_card (n := e) he
    obtain ⟨t0, ht0, ht0π⟩ := as_lift π0 (QuotientGroup.mk' N) hπ.1 hπ.2.1 QuotientGroup.continuous_mk fun δ h =>
      (QuotientGroup.eq_one_iff δ).2 ((hπ.2.2 δ).1 h N hN hO he hI)
    obtain ⟨u, hu, hut⟩ := pull ((Ω ≃ₐ[M] Ω) ⧸ N) π0 π q hq hs hqπ
    have i := generatorValues_injective₂ h' hP
    have := Finite.of_injective _ i
    obtain ⟨t, ht⟩ := (hu.bijective_of_nat_card_le (by
      rw [Nat.card_eq_of_bijective _ (bijective_locallyConstantMonoidHom_of_freeSys hF hP), Nat.card_fun, Nat.card_fin]
      exact ((Nat.card_le_card_of_injective _ i).trans_eq (natCard_pi_prod_pi_prod_pi ..)).trans (Nat.pow_le_pow_right Nat.card_pos hg))).2
      ⟨t0, (IsLocallyConstant.iff_continuous _).2 ht0⟩
    have h1 := hut t γ
    rw [ht, hγ, map_one] at h1
    exact (QuotientGroup.eq_one_iff γ).1 ((ht0π γ).symm.trans h1)
  · obtain ⟨q, hq, hqπ⟩ := as_lift π π0 hc hs hπ.1 fun γ h => (hπ.2.2 γ).2 (hk γ h)
    obtain ⟨u, hu, -⟩ := pull (Multiplicative (ZMod p)) π π0 q hq hπ.2.1 hqπ
    have b := bijective_locallyConstantMonoidHom_of_freeSys hF as_zmodp
    have := Finite.of_injective _ b.1
    have h1 := Nat.card_le_card_of_injective u hu
    rwa [Nat.card_eq_of_bijective _ b, Nat.card_eq_of_bijective _ ⟨generatorValues_injective₂ h' as_zmodp, generatorValues_surjective h' as_zmodp⟩, natCard_pi_prod_pi_prod_pi, Nat.card_fun,
      Nat.card_fin, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt] at h1
omit [Fact p.Prime] in
theorem fixesMaxProPUnramifiedOutside_iff₃ {k M : Type} [Field k] [Field M] [Algebra k M] (S : Finset (Place k M)) (γ : GaM M) : FixesMaxProPUnramifiedOutside p S γ ↔ FixesMaxProPUnramifiedExtension p S γ :=
  forall₄_congr fun _ _ _ _ => imp_congr_left ⟨fun h V O δ a b => h V O a b.1 δ b.2, fun h V O a b δ c => h V O δ a ⟨b, c⟩⟩
section
variable {k G : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
omit [Fact p.Prime] in
theorem genus_le_of_level_le (T : BranchedGaloisCover k G) {V V0 : Subgroup G} (h : V ≤ V0) {m m' : ℕ} (g0 : IsFunctionFieldOfGenus k (fx k T.af V0) m) (g1 : IsFunctionFieldOfGenus k (fx k T.af V) m') : m ≤ m' := by
  obtain ⟨A1, -⟩ := ga_holds₂ k G T
  have hle : fx k T.af V0 ≤ fx k T.af V := fun z hz => (A1 _ z).2 fun d hd => (A1 _ z).1 hz d (h hd)
  have hne : (inclusion hle).fieldRange ≠ ⊥ := by
    intro hb
    obtain ⟨_, _, _, -⟩ := g0
    have hx : inclusion hle (algebraMap (RatFunc k) _ RatFunc.X) ∈ (⊥ : IntermediateField k _) := by
      rw [← hb]; exact ⟨_, rfl⟩
    obtain ⟨c, hc⟩ := mem_bot.1 hx
    rw [← (inclusion hle).commutes, IsScalarTower.algebraMap_apply _ (RatFunc k)] at hc
    exact RatFunc.transcendental_X (K := k) (RingHom.injective _ (inclusion_injective hle hc) ▸ isAlgebraic_algebraMap c)
  obtain ⟨m2, l2, g2, -⟩ := (gn_holds₂ _ _ _ m' g1).2 (inclusion hle) hne
  exact ((gn_holds₂ _ _ _ m g0).1 (RingEquiv.refl _) (RingEquiv.refl _) (fun _ => rfl) m2).1 g2 ▸ l2
theorem exists_places_genus_bound_of_largestTower {r : ℕ} (hF : Fr p G r) (hι : Nonempty (k →+* Qb p)) {T : BranchedGaloisCover k G} (hT : Max T r) (R : TowerInAlgebraicClosure₂ T) :
    ∃ S : Finset (Place k R.M), 2 * FunctionFieldAdelesRiemannRoch.gen k R.M + (S.card - 1) ≤ r ∧ Grp p S R.π := by
  obtain ⟨n, S, hn, h0, h1, hS⟩ := hT
  obtain ⟨-, hP, -, e, he⟩ := hF
  obtain ⟨S', c, h⟩ := rep_unr p R hP S hS
  have := h0.card_pos
  have l : 2 * FunctionFieldAdelesRiemannRoch.gen k R.M + (S'.card - 1) ≤ r := by rw [rep_gen R hn]; omega
  simp only [fixesMaxProPUnramifiedOutside_iff₃] at h
  exact ⟨S', l, R.cont, R.surj, fun γ => ⟨(two_mul_genus_add_le_rank_iff_ker_le inferInstance hι ⟨_, R.iD, R.iS, rfl⟩ he S' R.π R.cont R.surj h).1 l γ, h γ⟩⟩
end

theorem allFreeTowerIsLargest_holds : allFreeTowerIsLargest := by
  intro p _ k _ _ _ G _ _ _ _ _ _ r hF hι T hT
  refine ⟨fun N hN => ?_, fun R => let ⟨S, _, h⟩ := exists_places_genus_bound_of_largestTower hF hι hT R; ⟨S, fun γ => (h.2.2 γ).trans (fixesMaxProPUnramifiedOutside_iff₃ S γ).symm⟩⟩
  obtain ⟨R⟩ := rep_ex T
  obtain ⟨S, -, hG⟩ := exists_places_genus_bound_of_largestTower hF hι hT R
  let e : T.KK →ₐ[k] AlgebraicClosure R.M := ⟨R.ι, fun c => by
    change R.ι _ = _
    rw [← R.j.commutes, R.ovr, ← IsScalarTower.algebraMap_apply]⟩
  have hR : isFieldOfKernel R.π T e := ⟨R.img, R.eqv⟩
  have hn : IsFunctionFieldOfGenus k R.M _ := ⟨_, R.iD, R.iS, rfl⟩
  obtain ⟨V0, m, o0, hm, g0⟩ := nonabelianTowerGenusGrowth_of inF pk p k R.M _ G S _ _ hn hF.1 hι hG (freeProP_exists_not_commute hF) T e hR
  obtain ⟨V, hV⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one (G := G) (W := (N ⊓ V0 : Subgroup G))
    ⟨Subgroup.isClosed_of_isOpen _ (hN.inter o0), hN.inter o0⟩ (N ⊓ V0).one_mem
  obtain ⟨⟨m', g1⟩, -⟩ := (ga_holds₂ k G T).2.1 V.toSubgroup V.isOpen
  exact ⟨V.toSubgroup, fun d hd => (hV hd).1, V.isOpen, V.isNormal', levelCompletedGroup_of inF pk allQuotientTowerExists_holds p k R.M _ G S _ _ hn hF.1 hι hG T e _ m' hR V.isOpen
    V.isNormal' (hm.trans (genus_le_of_level_le T (fun d hd => (hV hd).2) g0 g1)) g1⟩

example (p : ℕ) [Fact p.Prime] (k G : Type) [Field k] [CharZero k] [IsAlgClosed k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (r : ℕ) :
    (∀ (_ : k →+* Qb p) (e : Fin r → (⊤ : Subgroup G)) (T : BranchedGaloisCover k G) (n d : ℕ) (S : Finset (Place k T.KK)), FreeSys p ⊤ r e → ProP p G → 1 < r → p ≠ 2 →
      S.card = d + 1 → 2 * n + d ≤ r → IsFunctionFieldOfGenus k (fx k T.af ⊤) n → (∀ g O, ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af g O O → g = 1 ∨ ∃ f, ∃ O0 ∈ S, ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af f O0 O) →
      (∀ R : TowerInAlgebraicClosure₂ T, ∃ B : Finset (Place k R.M), Grp p B R.π) ∧ HoldsForCofinalOpenNormal (Lev p T)) ↔ FreeTowerIsLargest p k G r := by
  refine ⟨fun H ⟨a, b, c, e, f⟩ ⟨ι⟩ T ⟨n, S, g, h, i, j⟩ => ?_, fun H ι e T n d S a b c f g h i j => ?_⟩
  · have := h.card_pos
    obtain ⟨u, v⟩ := H ι e T n (S.card - 1) S f b c a (by omega) (by omega) g fun g O m =>
      or_iff_not_imp_left.2 fun o => let ⟨x, y, z, w⟩ := j O g o m; ⟨z, x, y, w⟩
    exact ⟨v, fun R => let ⟨B, h⟩ := u R; ⟨B, fun γ => (h.2.2 γ).trans (fixesMaxProPUnramifiedOutside_iff₃ B γ).symm⟩⟩
  · obtain ⟨u, v⟩ := H ⟨f, b, c, e, a⟩ ⟨ι⟩ T ⟨n, S, i, Finset.card_pos.1 (by omega), by omega, fun O g o m =>
      let ⟨x, y, z, w⟩ := (j g O m).resolve_left o; ⟨y, z, x, w⟩⟩
    exact ⟨fun R => let ⟨B, h⟩ := v R; ⟨B, R.cont, R.surj, fun γ => (h γ).trans (fixesMaxProPUnramifiedOutside_iff₃ B γ)⟩, u⟩
end ProPGrothendieck.FreeGroupTowers
