import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.ProPGenerators

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights

@[ext] structure elH (R M : Type) where
  a : R
  b : M
  c : M

section
variable {R M M' : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
instance tripleGroupMul : Mul (elH R M) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a • y.b⟩⟩
instance tripleGroupOne : One (elH R M) := ⟨⟨0, 0, 0⟩⟩
instance tripleGroupInv : Inv (elH R M) := ⟨fun x => ⟨-x.a, -x.b, -x.c + x.a • x.b⟩⟩
theorem heisenberg_mul_def₂ (x y : elH R M) : x * y = ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a • y.b⟩ := rfl
theorem heisenberg_one_def : (1 : elH R M) = ⟨0, 0, 0⟩ := rfl
theorem heisenberg_inv_def₂ (x : elH R M) : x⁻¹ = ⟨-x.a, -x.b, -x.c + x.a • x.b⟩ := rfl
instance tripleGroupGroup : Group (elH R M) := Group.ofLeftAxioms
  (fun x y z => by ext <;> simp only [heisenberg_mul_def₂] <;> first | ring1 | module)
  (fun x => by ext <;> simp [heisenberg_mul_def₂, heisenberg_one_def])
  (fun x => by ext <;> simp [heisenberg_mul_def₂, heisenberg_one_def, heisenberg_inv_def₂])
def elementaryQuotientMap (f : M →ₗ[R] M') : elH R M →* elH R M' :=
  MonoidHom.mk' (fun x => ⟨x.a, f x.b, f x.c⟩) fun x y => by ext <;> simp [heisenberg_mul_def₂]
def elA : elH R M →* Multiplicative R := MonoidHom.mk' (fun x => .ofAdd x.a) fun _ _ => rfl
def tripleGroupEquiv : elH R M ≃ R × M × M := ⟨fun x => (x.a, x.b, x.c), fun y => ⟨y.1, y.2.1, y.2.2⟩, fun _ => rfl, fun _ => rfl⟩
end

theorem map_cuspedSurfaceRel {G H : Type} [Group G] [Group H] (t : G →* H) {g n : ℕ} (α β : Fin g → G) (x : Fin n → G) :
    t (CuspedSurfaceGroupWeights.rel α β x) = CuspedSurfaceGroupWeights.rel (fun i => t (α i)) (fun i => t (β i)) fun c => t (x c) := by
  simp [CuspedSurfaceGroupWeights.rel, map_list_prod, List.map_ofFn, Function.comp_def]

variable {p : ℕ} [Fact p.Prime]

theorem isPGroup_elH (M : Type) [AddCommGroup M] [Module (ZMod p) M] [Finite M] : IsPGroup p (elH (ZMod p) M) :=
  IsPGroup.of_card (n := 1 + (Module.finrank (ZMod p) M + Module.finrank (ZMod p) M)) (by
    rw [Nat.card_congr tripleGroupEquiv, Nat.card_prod, Nat.card_prod, Module.natCard_eq_pow_finrank (K := ZMod p) (V := M), Nat.card_zmod]
    ring)

theorem exists_locallyConstant_heisenberg_hom {U : Type} [Group U] [TopologicalSpace U] {g n : ℕ} {α β : Fin g → U} {x : Fin n → U}
    (h : CurveSurfaceGroup.Pre p α β x) (κ : U →* Multiplicative (ZMod p)) (hκ : IsLocallyConstant κ) (s : Finset U)
    (hs : s.card + 2 < 2 * g + n) : ∃ t : U →* elH (ZMod p) (ZMod p), IsLocallyConstant t ∧
      (∀ u, (t u).a = (κ u).toAdd) ∧ (∀ u ∈ s, (t u).b = 0) ∧ ∃ u, (t u).b ≠ 0 := by
  classical
  let I := Fin g ⊕ Fin g ⊕ Fin n
  let γ : I → U := Sum.elim α (Sum.elim β x)
  let e : I → elH (ZMod p) (I → ZMod p) := fun i => ⟨(κ (γ i)).toAdd, Pi.single i 1, 0⟩
  let r := CuspedSurfaceGroupWeights.rel (fun i => e (.inl i)) (fun i => e (.inr (.inl i))) fun c => e (.inr (.inr c))
  have hk : CuspedSurfaceGroupWeights.rel (fun i => κ (α i)) (fun i => κ (β i)) (fun c => κ (x c)) = 1 := by rw [← map_cuspedSurfaceRel, h.1, map_one]
  have ra0 : elA r = 1 := by
    rw [map_cuspedSurfaceRel]
    exact hk
  have ra : r.a = 0 := by
    clear_value r
    exact ra0
  let S : Submodule (ZMod p) (I → ZMod p) := .span _ ({r.b, r.c} : Finset (I → ZMod p))
  have : Finite ((I → ZMod p) ⧸ S) := Finite.of_surjective _ S.mkQ_surjective
  have : Finite (elH (ZMod p) ((I → ZMod p) ⧸ S)) := Finite.of_equiv _ tripleGroupEquiv.symm
  have hr : elementaryQuotientMap S.mkQ r = 1 := by
    refine elH.ext ra ?_ ?_ <;> exact (Submodule.Quotient.mk_eq_zero S).2 (Submodule.subset_span (by simp))
  obtain ⟨t, t1, t2, t3, t4⟩ := (h.2 _ (isPGroup_elH _) _ _ _ ((map_cuspedSurfaceRel (elementaryQuotientMap S.mkQ) _ _ _).symm.trans hr)).exists
  have ht : ∀ i, t (γ i) = elementaryQuotientMap S.mkQ (e i) := by
    rintro (i | i | i)
    exacts [t2 i, t3 i, t4 i]
  have hz : IsPGroup p (Multiplicative (ZMod p)) := IsPGroup.of_card (n := 1) (by simp)
  have ha : elA.comp t = κ := (h.2 _ hz _ _ _ hk).unique
    ⟨t1.comp elA, fun i => congrArg elA (ht (.inl i)), fun i => congrArg elA (ht (.inr (.inl i))),
      fun i => congrArg elA (ht (.inr (.inr i)))⟩ ⟨hκ, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  let Z : Submodule (ZMod p) ((I → ZMod p) ⧸ S) := .span _ (s.image fun u => (t u).b : Finset _)
  have hZ : Z < ⊤ := by
    refine lt_top_iff_ne_top.2 fun e0 => ?_
    have a1 : Module.finrank (ZMod p) Z ≤ s.card := (finrank_span_finset_le_card _).trans Finset.card_image_le
    have a2 : Module.finrank (ZMod p) S ≤ 2 := (finrank_span_finset_le_card _).trans Finset.card_le_two
    have a3 := S.finrank_quotient_add_finrank
    rw [e0, finrank_top] at a1
    have a4 : Module.finrank (ZMod p) (I → ZMod p) = g + (g + n) := by simp [I]
    omega
  obtain ⟨f, f0, f1⟩ := Z.exists_le_ker_of_lt_top hZ
  refine ⟨(elementaryQuotientMap f).comp t, t1.comp (elementaryQuotientMap f), fun u => congrArg Multiplicative.toAdd (DFunLike.congr_fun ha u),
    fun u hu => f1 (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hu))), ?_⟩
  by_contra hc
  push Not at hc
  refine f0 (S.linearMap_qext ((Pi.basisFun (ZMod p) I).ext fun i => ?_))
  have := hc (γ i)
  rw [MonoidHom.comp_apply, ht] at this
  rw [Pi.basisFun_apply]
  exact this


section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

theorem mem_sup_openNormalSubgroup_iff {N : Subgroup G} (W : OpenNormalSubgroup G) (u : G) : u ∈ N ⊔ W.toSubgroup ↔ ∃ n ∈ N, n⁻¹ * u ∈ W := by
  rw [← SetLike.mem_coe, Subgroup.mul_normal]
  constructor
  · rintro ⟨n, hn, w, hw, rfl⟩
    exact ⟨n, hn, by show n⁻¹ * (n * w) ∈ W; rw [inv_mul_cancel_left]; exact hw⟩
  · rintro ⟨n, hn, hw⟩
    exact ⟨n, hn, _, hw, by simp⟩

theorem exists_open_extension_of_locallyConstant_hom₂ {A : Type} [CommGroup A] (N : Subgroup G) (χ : N →* A) (hχ : IsLocallyConstant χ) :
    ∃ (U : Subgroup G) (κ : U →* A), IsOpen (U : Set G) ∧ N ≤ U ∧ IsLocallyConstant κ ∧ ∀ (y : N) h, κ ⟨y, h⟩ = χ y := by
  obtain ⟨O, hO, e⟩ := isOpen_induced_iff.1 (hχ.isOpen_fiber 1)
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO
    (show (1 : N) ∈ Subtype.val ⁻¹' O by rw [e]; exact map_one χ)
  have hWn : W.toSubgroup.Normal := W.isNormal'
  choose c c1 c2 using fun u : ↥(N ⊔ W.toSubgroup) => (mem_sup_openNormalSubgroup_iff W u).1 u.2
  have key : ∀ (u : ↥(N ⊔ W.toSubgroup)) (y : N), (y : G)⁻¹ * u ∈ W → χ ⟨c u, c1 u⟩ = χ y := fun u y hy => by
    have h1 : (y : G)⁻¹ * c u ∈ W := by simpa [mul_assoc] using mul_mem hy (inv_mem (c2 u))
    have h2 : y⁻¹ * ⟨c u, c1 u⟩ ∈ Subtype.val ⁻¹' O := hW h1
    rw [e, Set.mem_ofPred_eq, map_mul, map_inv, inv_mul_eq_one] at h2
    exact h2.symm
  refine ⟨_, MonoidHom.mk' (fun u => χ ⟨c u, c1 u⟩) fun u v => ?_, Subgroup.isOpen_mono le_sup_right W.isOpen,
    le_sup_left, (IsLocallyConstant.iff_exists_open _).2 fun u => ⟨{v | (c u)⁻¹ * v ∈ W},
      W.isOpen.preimage (by fun_prop), c2 u, fun v hv => key v _ hv⟩, fun y h => key _ y (by simp)⟩
  rw [← map_mul]
  refine key _ _ ?_
  have := mul_mem (hWn.conj_mem _ (c2 u) (c v)⁻¹) (c2 v)
  show _ ∈ W.toOpenSubgroup
  simpa [mul_assoc] using this

theorem exists_openNormalSubgroup_not_mem_sup {N : Subgroup G} (hN : IsClosed (N : Set G)) {x : G} (hx : x ∉ N) :
    ∃ W : OpenNormalSubgroup G, x ∉ N ⊔ W.toSubgroup := by
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := {w | x * w⁻¹ ∉ N})
    (hN.isOpen_compl.preimage (by fun_prop)) (by simpa using hx)
  refine ⟨W, fun h => ?_⟩
  obtain ⟨n, hn, h⟩ := (mem_sup_openNormalSubgroup_iff W x).1 h
  exact hW h (by simpa using hn)

theorem exists_open_subgroup_le_index {N : Subgroup G} (hN : IsClosed (N : Set G)) (ho : ¬ IsOpen (N : Set G)) (U0 : Subgroup G)
    (h0 : IsOpen (U0 : Set G)) (hle : N ≤ U0) (m : ℕ) : ∃ U ≤ U0, IsOpen (U : Set G) ∧ N ≤ U ∧ m ≤ U.index := by
  induction m with
  | zero => exact ⟨U0, le_rfl, h0, hle, Nat.zero_le _⟩
  | succ m ih =>
    obtain ⟨U, a1, a2, a3, a4⟩ := ih
    obtain ⟨x, x1, x2⟩ := SetLike.exists_of_lt (lt_of_le_of_ne a3 fun e => ho (e ▸ a2))
    obtain ⟨W, hW⟩ := exists_openNormalSubgroup_not_mem_sup hN x2
    have b : IsOpen ((U ⊓ (N ⊔ W.toSubgroup) : Subgroup G) : Set G) := a2.inter (Subgroup.isOpen_mono le_sup_right W.isOpen)
    have := Subgroup.quotient_finite_of_isOpen _ b
    have : (U ⊓ (N ⊔ W.toSubgroup)).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    exact ⟨_, inf_le_left.trans a1, b, le_inf a3 le_sup_left, a4.trans_lt
      (Subgroup.index_strictAnti (lt_of_le_of_ne inf_le_left fun e => hW (e.ge x1).2))⟩

theorem mem_of_mem_topologicalClosure_of_isClosed {U : Subgroup G} (hU : IsClosed (U : Set G)) (s : Set G) (hs : s ⊆ U) (Z : Subgroup U) (hZ : IsClosed (Z : Set U))
    (h : ∀ u : U, (u : G) ∈ s → u ∈ Z) (u : U) (hu : (u : G) ∈ (Subgroup.closure s).topologicalClosure) : u ∈ Z := by
  have h1 : (Subgroup.closure s).topologicalClosure ≤ Z.map U.subtype := Subgroup.topologicalClosure_minimal _
    ((Subgroup.closure_le _).2 fun x hx => ⟨⟨x, hs hx⟩, h _ hx, rfl⟩) (hU.isClosedEmbedding_subtypeVal.isClosedMap _ hZ)
  obtain ⟨v, hv, e⟩ := h1 hu
  exact (Subtype.ext e : v = u) ▸ hv

theorem exists_locallyConstant_zmod_character_ne_one (hP : ProP p G) {N : Subgroup G} (hN : N ≠ ⊥) :
    ∃ χ : N →* Multiplicative (ZMod p), IsLocallyConstant χ ∧ ∃ y, χ y ≠ 1 := by
  obtain ⟨x, x1, x2⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.2 hN)
  obtain ⟨W, hW⟩ := exists_openNormalSubgroup_not_mem_sup (N := ⊥) isClosed_singleton x2
  rw [bot_sup_eq] at hW
  have hWn : W.toSubgroup.Normal := W.isNormal'
  obtain ⟨k, hk⟩ := hP W.toSubgroup W.isOpen hWn
  have := Subgroup.quotient_finite_of_isOpen _ (show IsOpen (W.toSubgroup : Set G) from W.isOpen)
  have hQ : IsPGroup p (G ⧸ W.toSubgroup) := IsPGroup.of_card (n := k) hk
  let q := (QuotientGroup.mk' W.toSubgroup).comp N.subtype
  obtain ⟨χ, c1, -⟩ := FunctionFieldAdelesRiemannRoch.ge_char p q.range (hQ.to_subgroup _) ⊥ fun e => hW (by
    have h1 : q.rangeRestrict ⟨x, x1⟩ ∈ (⊥ : Subgroup q.range) := e ▸ Subgroup.mem_top _
    exact (QuotientGroup.eq_one_iff x).1 (congrArg Subtype.val (Subgroup.mem_bot.1 h1)))
  refine ⟨χ.comp q.rangeRestrict, (IsLocallyConstant.iff_exists_open _).2 fun u => ⟨{v | (v : G)⁻¹ * u ∈ W},
    W.isOpen.preimage (by fun_prop), by simp,
    fun v hv => congrArg χ (Subtype.ext (QuotientGroup.eq.2 hv))⟩, ?_⟩
  by_contra hc
  push Not at hc
  refine c1 (MonoidHom.ext fun z => ?_)
  obtain ⟨y, rfl⟩ := q.rangeRestrict_surjective z
  exact hc y

theorem elementaryQuotient_main : ProPNormalSubgroupProperty p G := by
  classical
  intro _ hP hB D N s hD hND hn hs
  by_contra hc
  push Not at hc
  have hNc : IsClosed (N : Set G) := hs ▸ Subgroup.isClosed_topologicalClosure _
  have hsN : (s : Set G) ⊆ N := fun x hx => hs ▸ Subgroup.le_topologicalClosure _ (Subgroup.subset_closure hx)
  let X := {χ : N →* Multiplicative (ZMod p) // IsLocallyConstant χ}
  have : Finite X := Finite.of_injective (fun (χ : X) (x : s) => χ.1 ⟨x, hsN x.2⟩) fun χ χ' e =>
    Subtype.ext (MonoidHom.ext fun y => mem_of_mem_topologicalClosure_of_isClosed hNc s hsN (χ.1.eqLocus χ'.1)
      (show IsClosed {x | χ.1 x = χ'.1 x} by simpa [div_eq_one] using (χ.2.div χ'.2).isClosed_fiber 1) (fun u hu => congrFun e ⟨u, hu⟩) y (hs ▸ y.2))
  choose V κ v1 v2 v3 v4 using fun χ : X => exists_open_extension_of_locallyConstant_hom₂ N χ.1 χ.2
  obtain ⟨U, u1, u2, u3, u4⟩ := exists_open_subgroup_le_index hNc hc.2 (D ⊓ ⨅ χ, V χ)
    (hD.inter (show IsOpen ((⨅ χ, V χ : Subgroup G) : Set G) by rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite v1)) (le_inf hND (le_iInf v2)) (s.card + 1)
  have hV : ∀ χ, U ≤ V χ := fun χ => u1.trans (inf_le_right.trans (iInf_le _ χ))
  obtain ⟨g, n, α, β, x, h1, h2⟩ := hB U u2
  obtain ⟨χ0, c1, y, c2⟩ := exists_locallyConstant_zmod_character_ne_one hP hc.1
  obtain ⟨t, t1, t2, t3, u, t4⟩ := exists_locallyConstant_heisenberg_hom h1 ((κ ⟨χ0, c1⟩).comp (Subgroup.inclusion (hV _)))
    ((v3 _).comp_continuous (continuous_inclusion (hV _))) (s.subtype (· ∈ U))
    (by have := Finset.card_filter_le s (· ∈ U); rw [Finset.card_subtype]; omega)
  let B : U →* Multiplicative (ZMod p) := MonoidHom.mk' (fun v => .ofAdd (t v).b) fun v w => by rw [map_mul]; rfl
  have hb : ∀ z : N, (t (Subgroup.inclusion u3 z)).b = 0 := fun z =>
    mem_of_mem_topologicalClosure_of_isClosed (U.isClosed_of_isOpen u2) s (hsN.trans u3) B.ker ((t1.comp elH.b).isClosed_fiber 0)
      (fun v hv => t3 v (Finset.mem_subtype.2 hv)) _ (hs ▸ z.2)
  let f : X := ⟨MonoidHom.mk' (fun z => .ofAdd (t (Subgroup.inclusion u3 z)).c) fun z w => by
      rw [map_mul, map_mul, heisenberg_mul_def₂, hb w, smul_zero, add_zero, add_zero]; rfl,
    (t1.comp fun z => Multiplicative.ofAdd z.c).comp_continuous (continuous_inclusion u3)⟩
  let y' : N := ⟨u * y * (u : G)⁻¹, hn u (u1 u.2).1 y y.2⟩
  have e1 : f.1 y' = f.1 y := by
    rw [← v4 f y' (v2 f y'.2), ← v4 f y (v2 f y.2)]
    have : (⟨y', v2 f y'.2⟩ : V f) = ⟨u, hV f u.2⟩ * ⟨y, v2 f y.2⟩ * (⟨u, hV f u.2⟩ : V f)⁻¹ := rfl
    rw [this, map_mul, map_mul, map_inv, mul_inv_cancel_comm]
  have e2 : (t (u * Subgroup.inclusion u3 y * u⁻¹)).c = (t (Subgroup.inclusion u3 y)).c := e1
  have e3 : (t (Subgroup.inclusion u3 y)).a = (χ0 y).toAdd := (t2 _).trans (congrArg _ (v4 ⟨χ0, c1⟩ y _))
  rw [map_mul, map_mul, map_inv] at e2
  simp only [heisenberg_mul_def₂, heisenberg_inv_def₂, hb y, e3, smul_eq_mul] at e2
  exact mul_ne_zero (show (χ0 y).toAdd ≠ 0 from c2) t4 (by linear_combination -e2)
end

end ProPGrothendieck
