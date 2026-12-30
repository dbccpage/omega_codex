import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProPGroupsOfCurves
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.SurfaceOpenSubgroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.SchreierFormula
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.ElementaryQuotients

noncomputable section
namespace ProPGrothendieck.ProPGroupsOfCurves
open AbsoluteGrothendieck Subgroup ProPGrothendieck.OpenImageReduction
section
variable {R G : Type} [CommRing R] [Group G] (ζ : Multiplicative R →* center G)
def centralElement (u : R) : G := ζ (.ofAdd u)
theorem centralElement_zero : centralElement ζ 0 = 1 := by simp [centralElement]
theorem mul_centralElement_mul_comm (u : R) (g h : G) : g * (centralElement ζ u * h) = centralElement ζ u * (g * h) := by
  rw [← mul_assoc, ← mul_assoc, centralElement, mem_center_iff.1 (ζ _).2]
theorem centralElement_mul_centralElement_mul (u v : R) (g : G) : centralElement ζ u * (centralElement ζ v * g) = centralElement ζ (u + v) * g := by simp [centralElement, mul_assoc]
@[ext] structure centralCocycleTwist (ζ : Multiplicative R →* center G) where
  g : G
  a : R
  b : R
instance centralCocycleTwist_mul : Mul (centralCocycleTwist ζ) := ⟨fun x y => ⟨centralElement ζ (x.a * y.b) * (x.g * y.g), x.a + y.a, x.b + y.b⟩⟩
instance centralTwist_instOne : One (centralCocycleTwist ζ) := ⟨⟨1, 0, 0⟩⟩
instance centralCocycleTwist_inv : Inv (centralCocycleTwist ζ) := ⟨fun x => ⟨centralElement ζ (x.a * x.b) * x.g⁻¹, -x.a, -x.b⟩⟩
theorem centralTwist_mul_def (x y : centralCocycleTwist ζ) : x * y = ⟨centralElement ζ (x.a * y.b) * (x.g * y.g), x.a + y.a, x.b + y.b⟩ := rfl
theorem centralTwist_one_def : (1 : centralCocycleTwist ζ) = ⟨1, 0, 0⟩ := rfl
instance centralCocycleTwist_group : Group (centralCocycleTwist ζ) := Group.ofLeftAxioms
  (fun x y z => centralCocycleTwist.ext (by
    simp only [centralTwist_mul_def]
    rw [mul_centralElement_mul_comm ζ _ x.g, mul_assoc, mul_assoc, centralElement_mul_centralElement_mul, centralElement_mul_centralElement_mul]
    congr 2
    ring) (add_assoc ..) (add_assoc ..))
  (fun x => by ext <;> simp [centralTwist_mul_def, centralTwist_one_def, centralElement_zero])
  (fun x => centralCocycleTwist.ext (show centralElement ζ (-x.a * x.b) * (centralElement ζ (x.a * x.b) * x.g⁻¹ * x.g) = 1 by
    rw [mul_assoc, centralElement_mul_centralElement_mul]; simp [centralElement_zero]) (neg_add_cancel _) (neg_add_cancel _))
theorem centralCocycleTwist_surface_relation {n : ℕ} (x y : Fin n → centralCocycleTwist ζ) : rel x y = ⟨centralElement ζ (∑ i, ((x i).a * (y i).b - (y i).a * (x i).b)) *
    rel (fun i => (x i).g) fun i => (y i).g, 0, 0⟩ := by
  have c : ∀ x y : centralCocycleTwist ζ, x * y * x⁻¹ * y⁻¹ = ⟨centralElement ζ (x.a * y.b - y.a * x.b) * (x.g * y.g * x.g⁻¹ * y.g⁻¹), 0, 0⟩ := fun x y => by
    rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
    ext <;> simp [centralTwist_mul_def, centralElement_zero, mul_assoc, centralElement_mul_centralElement_mul, add_comm]
  simp only [rel, c]
  induction n with
  | zero => simp [centralTwist_one_def, centralElement_zero]
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
    rw [ih (fun i => x i.succ) fun i => y i.succ, centralTwist_mul_def]
    simp only [zero_mul, centralElement_zero, one_mul, add_zero]
    rw [mul_assoc, mul_centralElement_mul_comm ζ _ (_ * _⁻¹), centralElement_mul_centralElement_mul]
end
variable {p : ℕ} [Fact p.Prime]
theorem prime_dvd_card_mem_singleton_iff_isPGroup {G : Type} [Group G] [Finite G] : (∀ q, q.Prime → q ∣ Nat.card G → q ∈ ({p} : Set ℕ)) ↔ IsPGroup p G :=
  ⟨fun h => .of_card (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun hq hd => h _ hq hd), fun h q hq hd => by
    obtain ⟨n, e⟩ := IsPGroup.iff_card.1 h
    exact (Nat.prime_dvd_prime_iff_eq hq Fact.out).1 (hq.dvd_of_dvd_pow (e ▸ hd))⟩
theorem exists_central_lift_on_ker_character {U G H : Type} [Group U] [TopologicalSpace U] [Group G] [Finite G] [Group H] [Finite H] (h : IsSurfaceOrFreeProSigma {p} U) (hG : IsPGroup p G)
    (ζ : Multiplicative (ZMod p) →* center G) (q : G →* H) (qs : Function.Surjective q) (qk : ∀ g, q g = 1 ↔ ∃ u, centralElement ζ u = g)
    (χ : U →* Multiplicative (ZMod p)) (cχ : IsLocallyConstant χ) (nχ : χ ≠ 1) (m : U →* H) (c : IsLocallyConstant m) :
    ∃ t : U → G, IsLocallyConstant t ∧ (∀ y, q (t y) = m y) ∧ ∀ x y, χ x = 1 → t (x * y) = t x * t y := by
  classical
  have hH := prime_dvd_card_mem_singleton_iff_isPGroup.2 (hG.of_surjective q qs)
  choose s k using fun y => qs (m y)
  obtain ⟨g, a, b, -, r, h⟩ | ⟨r, a, -, h⟩ := h
  swap
  · obtain ⟨t, ⟨t1, t2⟩, -⟩ := h G (prime_dvd_card_mem_singleton_iff_isPGroup.2 hG) (s ∘ a)
    exact ⟨t, t1, DFunLike.congr_fun ((h H hH (m ∘ a)).unique (y₁ := q.comp t) ⟨t1.comp q, funext fun i => (congrArg q (congrFun t2 i)).trans (k _)⟩ ⟨c, rfl⟩),
      fun x y _ => map_mul t x y⟩
  have un : ∀ (H : Type) [Group H] [Finite H], IsPGroup p H → ∀ f m : U →* H, IsLocallyConstant f → IsLocallyConstant m → f ∘ a = m ∘ a → f ∘ b = m ∘ b → f = m :=
    fun H _ _ hH f m f1 m1 ea eb => (h H (prime_dvd_card_mem_singleton_iff_isPGroup.2 hH) (m ∘ a) (m ∘ b) (by rw [← ProSigmaSurfaceGroups.map_surfaceRel, r, map_one])).unique ⟨f1, ea, eb⟩ ⟨m1, rfl, rfl⟩
  have hz : IsPGroup p (Multiplicative (ZMod p)) := .of_card (n := 1) (by simp)
  obtain ⟨u, hu⟩ := (qk (rel (s ∘ a) (s ∘ b))).1 (by
    rw [ProSigmaSurfaceGroups.map_surfaceRel, show q ∘ s ∘ a = m ∘ a from funext fun _ => k _, show q ∘ s ∘ b = m ∘ b from funext fun _ => k _, ← ProSigmaSurfaceGroups.map_surfaceRel, r, map_one])
  obtain ⟨x, y, e⟩ : ∃ x y : Fin g → ZMod p, ∑ i, ((χ (a i)).toAdd * y i - (χ (b i)).toAdd * x i) = -u := by
    by_cases ea : ∃ i, (χ (a i)).toAdd ≠ 0
    · obtain ⟨i, n⟩ := ea
      exact ⟨0, Pi.single i (-u / (χ (a i)).toAdd), by simp [Pi.single_apply, mul_div_cancel₀ _ n]⟩
    by_cases eb : ∃ i, (χ (b i)).toAdd ≠ 0
    · obtain ⟨i, n⟩ := eb
      exact ⟨Pi.single i (u / (χ (b i)).toAdd), 0, by simp [Pi.single_apply, mul_div_cancel₀ _ n]⟩
    push Not at ea eb
    exact (nχ (un _ hz _ _ cχ (.const 1) (funext ea) (funext eb))).elim
  let E : centralCocycleTwist ζ ≃ G × ZMod p × ZMod p := ⟨fun x => (x.g, x.a, x.b), fun y => ⟨y.1, y.2.1, y.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  have := Finite.of_equiv _ E.symm
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hG
  obtain ⟨t, ⟨t1, t2, t3⟩, -⟩ := h (centralCocycleTwist ζ) (prime_dvd_card_mem_singleton_iff_isPGroup.2 (.of_card (n := n + 2) (by simp [Nat.card_congr E, hn, pow_succ, mul_assoc])))
    (fun i => ⟨s (a i), (χ (a i)).toAdd, x i⟩) (fun i => ⟨s (b i), (χ (b i)).toAdd, y i⟩) (by
      rw [centralCocycleTwist_surface_relation, e]
      exact centralCocycleTwist.ext (show _ * rel (s ∘ a) (s ∘ b) = 1 by rw [← hu, ← mul_one (centralElement ζ u), centralElement_mul_centralElement_mul]; simp [centralElement_zero]) rfl rfl)
  let A : centralCocycleTwist ζ →* Multiplicative (ZMod p) := .mk' (fun x => .ofAdd x.a) fun _ _ => rfl
  let B : centralCocycleTwist ζ →* H := .mk' (fun x => q x.g) fun _ _ => by simp [centralTwist_mul_def, (qk _).2 ⟨_, rfl⟩]
  refine ⟨fun y => (t y).g, t1.comp centralCocycleTwist.g, DFunLike.congr_fun (un H (prime_dvd_card_mem_singleton_iff_isPGroup.1 hH) (B.comp t) m (t1.comp B) c
    (funext fun i => (congrArg B (congrFun t2 i)).trans (k _)) (funext fun i => (congrArg B (congrFun t3 i)).trans (k _))), fun x y e => ?_⟩
  have : (t x).a = 0 := (DFunLike.congr_fun (un _ hz (A.comp t) χ (t1.comp A) cχ (funext fun i => congrArg A (congrFun t2 i))
    (funext fun i => congrArg A (congrFun t3 i))) x).trans e
  simp [centralTwist_mul_def, this, centralElement_zero]
section
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
theorem exists_character_trivial_on_closed_subgroup (hQ : IsProSigmaWithOddPrime p {p} Q) {A U : Subgroup Q} (hA : IsClosed (A : Set Q)) (n : ¬ U ≤ A) :
    ∃ χ : U →* Multiplicative (ZMod p), IsLocallyConstant χ ∧ χ ≠ 1 ∧ ∀ y : U, y.1 ∈ A → χ y = 1 := by
  obtain ⟨x, x1, x2⟩ := SetLike.not_le_iff_exists.1 n
  obtain ⟨W, hW⟩ := exists_openNormalSubgroup_not_mem_sup hA x2
  have := quotient_finite_of_isOpen _ W.isOpen
  let q := (QuotientGroup.mk' W.toSubgroup).comp U.subtype
  obtain ⟨χ, c1, c2⟩ := FunctionFieldAdelesRiemannRoch.ge_char p q.range ((prime_dvd_card_mem_singleton_iff_isPGroup.1 (hQ.2.2 W)).to_subgroup _) ((A.subgroupOf U).map q.rangeRestrict) fun e => hW (by
    obtain ⟨y, y1, y2⟩ : q.rangeRestrict ⟨x, x1⟩ ∈ (A.subgroupOf U).map q.rangeRestrict := e ▸ mem_top _
    exact (mem_sup_openNormalSubgroup_iff W x).2 ⟨y, y1, QuotientGroup.eq.1 (congrArg Subtype.val y2)⟩)
  exact ⟨χ.comp q.rangeRestrict, (IsLocallyConstant.iff_exists_open _).2 fun u => ⟨{v | (v : Q)⁻¹ * u ∈ W}, W.isOpen.preimage (by fun_prop), by simp,
    fun v hv => congrArg χ (Subtype.ext (QuotientGroup.eq.2 hv))⟩, fun e => c1 ((MonoidHom.cancel_right q.rangeRestrict_surjective).1 e),
    fun y hy => c2 _ ⟨y, hy, rfl⟩⟩
theorem exists_open_extension_locallyConstant_hom {A : Type} [Group A] (N : Subgroup Q) (χ : N →* A) (hχ : IsLocallyConstant χ) :
    ∃ (U : Subgroup Q) (κ : U →* A), IsOpen (U : Set Q) ∧ N ≤ U ∧ IsLocallyConstant κ ∧ ∀ (y : N) h, κ ⟨y, h⟩ = χ y := by
  obtain ⟨O, hO, e⟩ := isOpen_induced_iff.1 (hχ.isOpen_fiber 1)
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO
    (show (1 : N) ∈ Subtype.val ⁻¹' O by rw [e]; exact map_one χ)
  choose c c1 c2 using fun u : ↥(N ⊔ W.toSubgroup) => (mem_sup_openNormalSubgroup_iff W u).1 u.2
  have key : ∀ (u : ↥(N ⊔ W.toSubgroup)) (y : N), (y : Q)⁻¹ * u ∈ W → χ ⟨c u, c1 u⟩ = χ y := fun u y hy => by
    have h1 : (y : Q)⁻¹ * c u ∈ W := by simpa [mul_assoc] using mul_mem hy (inv_mem (c2 u))
    have h2 : y⁻¹ * ⟨c u, c1 u⟩ ∈ Subtype.val ⁻¹' O := hW h1
    rw [e, Set.mem_ofPred_eq, map_mul, map_inv, inv_mul_eq_one] at h2
    exact h2.symm
  refine ⟨_, .mk' (fun u => χ ⟨c u, c1 u⟩) fun u v => (key _ (⟨c u, c1 u⟩ * ⟨c v, c1 v⟩) ?_).trans (map_mul ..), isOpen_mono le_sup_right W.isOpen,
    le_sup_left, (IsLocallyConstant.iff_exists_open _).2 fun u => ⟨{v | (c u)⁻¹ * v ∈ W},
      W.isOpen.preimage (by fun_prop), c2 u, fun v hv => key v _ hv⟩, fun y h => key _ y (by simp)⟩
  show _ ∈ W.toOpenSubgroup
  simpa [mul_assoc] using mul_mem (W.isNormal'.conj_mem _ (c2 u) (c v)⁻¹) (c2 v)
end
theorem df : InfiniteIndexSubgroupsFree := by
  classical
  rintro p _ _ Q _ _ _ _ _ _ hQ rfl h N ⟨s, hs⟩ no
  have hN : IsClosed (N : Set Q) := hs ▸ isClosed_topologicalClosure _
  have ex : ∃ r, ∃ a : Fin r → N, N ≤ (Subgroup.closure (Set.range fun i => (a i : Q))).topologicalClosure :=
    ⟨_, fun i => ⟨s.equivFin.symm i, hs.ge (le_topologicalClosure _ (subset_closure (s.equivFin.symm i).2))⟩,
      hs.le.trans (topologicalClosure_mono (Subgroup.closure_mono fun x hx => ⟨s.equivFin ⟨x, hx⟩, by simp⟩))⟩
  obtain ⟨a, ha⟩ := Nat.find_spec ex
  have mn := fun m => Nat.find_min ex (m := m)
  generalize Nat.find ex = r at a ha mn
  have un : ∀ (G : Type) [Group G] (f m : N →* G), IsLocallyConstant f → IsLocallyConstant m → f ∘ a = m ∘ a → f = m := fun G _ f m f1 m1 e =>
    MonoidHom.ext fun y => mem_of_mem_topologicalClosure_of_isClosed hN (Set.range fun i => (a i : Q)) (by rintro _ ⟨i, rfl⟩; exact (a i).2) (f.eqLocus m)
      (show IsClosed {x | f x = m x} by simpa [div_eq_one] using (f1.div m1).isClosed_fiber 1)
      (fun u ⟨i, k⟩ => (Subtype.ext k : a i = u) ▸ congrFun e i) y (ha y.2)
  have du : ∀ i (u : ZMod p), ∃ ψ : N →* Multiplicative (ZMod p), IsLocallyConstant ψ ∧ ψ ∘ a = Pi.mulSingle i (.ofAdd u) := fun i u => by
    obtain ⟨r, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by have := i.pos; omega⟩
    obtain ⟨χ, c1, c2, c3⟩ := exists_character_trivial_on_closed_subgroup hQ (isClosed_topologicalClosure _) fun k => mn r r.lt_succ_self ⟨a ∘ i.succAbove, k⟩
    have c4 : ∀ j, j ≠ i → χ (a j) = 1 := fun j n => by
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq n
      exact c3 _ (le_topologicalClosure _ (subset_closure ⟨j, rfl⟩))
    have c5 : (χ (a i)).toAdd ≠ 0 := fun e => c2 (un _ _ _ c1 (.const 1) (funext fun j => if n : j = i then n ▸ e else c4 j n))
    refine ⟨χ ^ (u / (χ (a i)).toAdd).val, c1.comp (· ^ (u / (χ (a i)).toAdd).val), funext fun j => ?_⟩
    obtain rfl | n := eq_or_ne j i
    · exact Multiplicative.toAdd.injective (by simp [c5])
    · simp [n, c4 j n]
  refine ⟨r, a, fun G _ _ hG α => existsUnique_of_exists_of_unique ?_ fun f m k l => un G f m k.1 l.1 (k.2.trans l.2.symm)⟩
  replace hG := prime_dvd_card_mem_singleton_iff_isPGroup.1 hG
  induction e : Nat.card G using Nat.strong_induction_on generalizing G with | _ n ih => ?_
  obtain _ | _ := subsingleton_or_nontrivial G
  · exact ⟨1, .const 1, Subsingleton.elim ..⟩
  have := hG.center_nontrivial
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := center G) p (((hG.to_subgroup _).card_eq_or_dvd).resolve_left Finite.one_lt_card.ne')
  let ζ : Multiplicative (ZMod p) →* center G := .mk' (fun u => x ^ u.toAdd.val) fun u v => by
    rw [toAdd_mul, ZMod.val_add, ← pow_add, ← pow_eq_pow_mod _ (hx ▸ pow_orderOf_eq_one x)]
  let Z := ((center G).subtype.comp ζ).range
  have : Z.Normal := ⟨fun _ ⟨u, k⟩ g => ⟨u, k ▸ eq_mul_inv_of_mul_eq (mem_center_iff.1 (ζ u).2 g).symm⟩⟩
  have z1 : 1 < Nat.card Z := Z.one_lt_card_iff_ne_bot.2 fun k => (Fact.out : p.Prime).ne_one (by
    rw [← hx, orderOf_eq_one_iff]
    exact Subtype.ext (k.le ⟨.ofAdd 1, by simp [ζ, ZMod.val_one]⟩))
  let q := QuotientGroup.mk' Z
  have qk : ∀ g, q g = 1 ↔ ∃ u, centralElement ζ u = g := fun g => QuotientGroup.eq_one_iff g
  obtain ⟨m, m1, m2⟩ := ih _ (by rw [← e, card_eq_card_quotient_mul_card_subgroup Z]; exact lt_mul_of_one_lt_right Nat.card_pos z1)
    (G ⧸ Z) _ inferInstance (q ∘ α) (hG.to_quotient Z) rfl
  obtain ⟨U, κ, o, l, k1, k2⟩ := exists_open_extension_locallyConstant_hom N m m1
  have c : IsSurfaceOrFreeProSigma {p} U := h.imp (fun ⟨g, a, b, h⟩ => (sc p _ ℚ ℚ Q Q (.id Q) 1 ⟨hQ, continuous_id, fun _ _ => id, by ext; simp⟩ g a b U h o).imp
    fun _ => Exists.imp fun _ => Exists.imp fun _ => And.left) fun ⟨r, a, h⟩ => ⟨_, (sf p _ Q hQ U o).2 r a h⟩
  obtain ⟨χ, c1, c2, c3⟩ := exists_character_trivial_on_closed_subgroup hQ hN fun k : U ≤ N => no (isOpen_mono k o)
  obtain ⟨t, t1, t2, t3⟩ := exists_central_lift_on_ker_character c hG ζ q (QuotientGroup.mk'_surjective Z) qk χ c1 c2 κ k1
  choose u hu using fun i => (qk (α i * (t (inclusion l (a i)))⁻¹)).1 (by
    rw [map_mul, map_inv, t2, mul_inv_eq_one]; exact ((k2 _ _).trans (congrFun m2 i)).symm)
  choose ψ p1 p2 using fun i => du i (u i)
  have p3 : IsLocallyConstant (∏ i, ψ i :) := Finset.prod_induction ψ (fun f => IsLocallyConstant f) (fun _ _ k l => k.mul l) (.const 1) fun i _ => p1 i
  refine ⟨.mk' (fun y => centralElement ζ ((∏ i, ψ i) y).toAdd * t (inclusion l y)) fun y z => ?_,
    (p3.comp fun v => centralElement ζ v.toAdd).mul (t1.comp_continuous (continuous_inclusion l)), funext fun i => ?_⟩
  · rw [map_mul, map_mul (inclusion l), t3 _ _ (c3 (inclusion l y) y.2), mul_assoc, mul_centralElement_mul_comm ζ _ (t _), centralElement_mul_centralElement_mul, toAdd_mul]
  · have : (∏ i, ψ i) (a i) = .ofAdd (u i) := by
      rw [MonoidHom.finsetProd_apply, Finset.prod_eq_single (s := .univ) (f := fun j => ψ j (a i)) i (fun j _ n => (congrFun (p2 j) i).trans (Pi.mulSingle_eq_of_ne' n _)) (by simp)]
      exact (congrFun (p2 i) i).trans (Pi.mulSingle_eq_same ..)
    exact (congrArg (fun v : Multiplicative _ => centralElement ζ v.toAdd * _) this).trans (eq_mul_inv_iff_mul_eq.1 (hu i))
end ProPGrothendieck.ProPGroupsOfCurves
