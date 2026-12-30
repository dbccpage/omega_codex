import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.Steps.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CocyclePaths.Steps.InverseCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.InversePoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LeafAction.Cocycles

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SO.C Multiplicative MulAction
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open MulAut (conj)
open scoped Classical
variable {p : ℕ} [Fact p.Prime]
theorem v3_rel {V R : Type} [Group V] [CommRing R] {v c B : V → R} (hv : ∀ x y, v (x * y) = v x + v y) (hc : ∀ x y, c (x * y) = c x + c y) (h : ∀ x y, B (x * y) = B x + B y + v x * c y) {g} {a b : Fin g → V} (r : rel a b = 1) :
    ∑ i, (v (a i) * c (b i) - v (b i) * c (a i)) = 0 := by
  let ψ : V →* DualNumber R := ⟨⟨fun x => 1 + .inr (v x), by simp [show v 1 = 0 by simpa using hv 1 1]⟩, fun x y => TrivSqZeroExt.ext (by simp) (by simp [hv, add_comm])⟩
  let C (x : V) : DualNumber R := .inl (c x) + .inr (B x)
  have k x y : C (x * y) = C x + ψ x * C y := TrivSqZeroExt.ext (by simp [ψ, C, hc]) (by simp [ψ, C, h, add_assoc, mul_comm])
  have := congrArg (TrivSqZeroExt.sndHom R R) ((twistedCocycle_one k).symm.trans (r ▸ twistedCocycle_rel k a b))
  rw [map_sum, map_zero] at this
  exact .trans (Finset.sum_congr rfl fun i _ => by simp [ψ, C]) this.symm
variable {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {G : Subgroup (MulAut Y.Q)} {F F' U O : Subgroup Y.Q} {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]}
theorem eq_one_of_commute_of_not_commute {z u v : Y.Q} (a : Commute u z) (b : Commute v z) (n : ¬ Commute u v) : z = 1 := by_contra fun o => by
  obtain ⟨m1, m2, m3, -⟩ := AbsoluteGrothendieck.NodalSurfaceGroup.malnormal_main p Y.Q Y.g _ _ (proP_surfaceGroup Y) (isProPSurfaceGroup_surfaceSystem_top Y.sf)
  obtain ⟨d, d1, d2⟩ := m1 z o
  obtain ⟨e, -, -, r, -⟩ := m3 d
  obtain ⟨s, rfl⟩ := r.ge (m2 d u z d1 o d2 (by rwa [a.mul_inv_cancel]))
  obtain ⟨t, rfl⟩ := r.ge (m2 d v z d1 o d2 (by rwa [b.mul_inv_cancel]))
  exact n ((Commute.all s t).map e)
theorem normalizer_eq_of_isVertexSubgroup (v : IsVertexSubgroup G F) : Subgroup.normalizer (F : Set Y.Q) = F := le_antisymm (fun q m => by
  obtain ⟨S, -, -, f, a, u, b, w, c⟩ := v
  refine (f q).2 ((((((f a).1 u).prod ((f b).1 w)).prod (((f _).1 ((m a).1 u)).prod ((f _).1 ((m b).1 w)))).biUnion (t := fun x => {z | ¬ Commute x.1.1 x.1.2 ∧ z * x.1.1 * z⁻¹ = x.2.1 ∧ z * x.1.2 * z⁻¹ = x.2.2})
    fun x _ => Set.Subsingleton.finite fun y s z t => ?_).subset ?_)
  · have k {r : Y.Q} (e : y * r * y⁻¹ = z * r * z⁻¹) : Commute r (z⁻¹ * y) := show r * (z⁻¹ * y) = z⁻¹ * y * r by
      rw [mul_assoc, eq_inv_mul_iff_mul_eq, ← mul_assoc, ← mul_assoc, ← e, inv_mul_cancel_right]
    exact (inv_mul_eq_one.1 (eq_one_of_commute_of_not_commute (k (s.2.1.trans t.2.1.symm)) (k (s.2.2.trans t.2.2.symm)) s.1)).symm
  · rintro _ ⟨s, rfl⟩
    exact Set.mem_biUnion (x := ((s.1 a, s.1 b), s.1 (q * a * q⁻¹), s.1 (q * b * q⁻¹))) ⟨⟨⟨s, rfl⟩, s, rfl⟩, ⟨s, rfl⟩, s, rfl⟩
      ⟨fun z => c (z.of_map s.1.injective), by simp [Subgroup.smul_def], by simp [Subgroup.smul_def]⟩) F.le_normalizer
theorem node_of_mem_vertexSubgroup (g : IsCompactOverInner G) (v : IsVertexSubgroup G F) {a} (m : a ∈ F) (a1 : a ≠ 1) : HoldsForPowersOnAllLayers p G a := ⟨a1, fun O n cr t => by
  obtain ⟨S, le, i, f, -⟩ := v
  have ct k (m : k ∈ G) : Continuous k := let ⟨_, _, _, _, _, _, _, c, e⟩ := g; (e.le m).elim fun j o => o ▸ c.comp (.prodMk_right j)
  have ho {l : Y.Q → ℤ_[p]} (o : IsZeroExtendedHom O l) k m := isForm_comp_of_isOpenInvariant o (ct k m) (Ke_of_Cr cr (ct k m))
  let P : Subgroup (MulAut Y.Q) := ⟨⟨⟨{k | k ∈ G ∧ ∀ l : Y.Q → ℤ_[p], IsZeroExtendedHom O l → l (k (a ^ n)) = l (a ^ n)}, fun {k _} x y => ⟨mul_mem x.1 y.1, fun l o => (y.2 _ (ho o k x.1)).trans (x.2 l o)⟩⟩, one_mem _, fun _ _ => rfl⟩,
    fun {k} x => ⟨inv_mem x.1, fun l o => (x.2 _ (ho o _ (inv_mem x.1))).symm.trans (by simp)⟩⟩
  refine ⟨P, fun _ => And.left, ?_, fun k x => ⟨(Ke_of_Cr cr (ct k x.1)).2, fun l l' o o' => by rw [x.2 l o, x.2 l' o']⟩⟩
  have : ((S ⊔ In Y).subgroupOf G).FiniteIndex := ⟨i⟩
  have := O.quotient_finite_of_isOpen cr.1
  have := ((f a).1 m).to_subtype
  choose σ hσ using fun y : orbit S a => y.2
  have : Finite (G ⧸ P.subgroupOf G) := .of_surjective (fun x : (G ⧸ (S ⊔ In Y).subgroupOf G) × (Y.Q ⧸ O) × orbit S a => ↑(x.1.out * ⟨_, g.1 ⟨x.2.1.out, rfl⟩⟩ * ⟨_, le (σ x.2.2).2⟩)) fun k => by
    obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective k
    have : (In Y).Normal := ⟨by rintro _ ⟨q, rfl⟩ k; exact ⟨k q, MulEquiv.ext fun y => by simp⟩⟩
    obtain ⟨_, ⟨q, rfl⟩, s, x, e⟩ := (Subgroup.normal_mul (In Y) S).le ((sup_comm S _).le (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' (k : G ⧸ (S ⊔ In Y).subgroupOf G)))))
    obtain ⟨y, r⟩ : ∃ y, (σ y).1 a = s a := ⟨⟨_, ⟨s, x⟩, rfl⟩, hσ _⟩
    refine ⟨(k, q, y), QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ⟨Subtype.property _, fun l o => ?_⟩)⟩
    have := congrFun (form_comp_conj (ho o _ (inv_mem (le (σ y).2))) (QuotientGroup.eq.1 (QuotientGroup.out_eq' (q : Y.Q ⧸ O)))) (s (a ^ n))
    simp only [mul_inv_rev, mul_assoc, Subgroup.coe_mul, Subgroup.coe_inv] at e ⊢
    rw [← e]
    refine Eq.trans (by simp [mul_assoc]) (this.trans ?_)
    rw [map_pow, ← r, ← map_pow]; simp
  exact Subgroup.index_ne_zero_of_finite⟩
theorem v3_kf {ψ : Pt p U} {c} (m : c ∈ ContinuousTwistedCocycles ψ) (h : ∀ a b : U, a.1 ∈ F → b.1 ∈ F → (ψ a - 1) * c b = (ψ b - 1) * c a) (k : (∀ a : U, a.1 ∈ F → ψ a = 1) → ∀ a : U, a.1 ∈ F → c a = 0) : c ∈ Kf F U ψ := by
  by_cases o : ∀ a : U, a.1 ∈ F → ψ a = 1
  · exact Submodule.subset_span ⟨m, 0, fun y w => by rw [k o y w, zero_mul]⟩
  · push Not at o
    obtain ⟨a, u, n⟩ := o
    exact Submodule.subset_span ⟨m, c a / (ψ a - 1), fun y w => by field_simp [sub_ne_zero.2 n]; linear_combination h a y u w⟩
theorem v3_id {ψ : Pt p U} {c} (m : c ∈ ContinuousTwistedCocycles ψ) (h : ∀ y : U, y.1 ∈ F → ψ y = 1 → c y = 0) (a b : U) (u : a.1 ∈ F) (w : b.1 ∈ F) : (ψ a - 1) * c b = (ψ b - 1) * c a := by
  have e : ψ (a * b * (b * a)⁻¹) = 1 := by rw [map_mul, map_mul, mul_comm (ψ a), ← map_mul, ← map_mul, mul_inv_cancel, map_one]
  have := (continuous_and_cocycle_of_mem_Zc₂ m).2 (a * b * (b * a)⁻¹) (b * a)
  rw [inv_mul_cancel_right, e, h _ (mul_mem (mul_mem u w) (inv_mem (mul_mem w u))) e, (continuous_and_cocycle_of_mem_Zc₂ m).2, (continuous_and_cocycle_of_mem_Zc₂ m).2] at this
  linear_combination this
variable (h : IsIntersectionPairingFamily I)
include h
theorem mul_sum_pairing_generators_eq_neg (o : IsOpen (O : Set Y.Q)) : ∃ (g : ℕ) (a b : Fin g → O) (e : ℂ_[p]), rel a b = 1 ∧ ∀ c : Y.Q → ℂ_[p], IsZeroExtendedHom O c → ∀ y ∈ O, e * ∑ i, (zC p (I O y (a i)) * c (b i) - zC p (I O y (b i)) * c (a i)) = -c y := by
  obtain ⟨g, x, l, s, b⟩ := exists_surface_generators_dual_basis Y o
  obtain ⟨e, he⟩ := (h O o).2.2.2.2 _ _ _ s
  choose z _ hz using fun j => ((h O o).1 _).1 (b.1 j).1
  refine ⟨g, _, _, zC p e, s.2.1, fun c k y m => ?_⟩
  have t j : zC p (l j y) = -(zC p e * ∑ i, (zC p (I O y (x (.inl i))) * zC p (l j (x (.inr i))) - zC p (I O y (x (.inr i))) * zC p (l j (x (.inl i))))) := by
    rw [← hz, (h O o).2.1, he, map_neg]; simp
  have u i : c (x i) = ∑ j, zC p (l j (x i)) * c (x j) := b.2 c k _
  rw [b.2 c k y]
  simp only [t, neg_mul, Finset.sum_neg_distrib, neg_neg, mul_assoc, ← Finset.mul_sum, Finset.sum_mul, sub_mul, Function.comp]
  rw [Finset.sum_comm]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← u]
theorem v3_tor (o : IsOpen (U : Set Y.Q)) {ψ : Pt p U} (z : ψ ∈ FiniteOrderCharacters₂ p U) {b : U} (b1 : ψ b = 1) (k : ∀ g a : U, a.1 ∈ F → ψ a = 1 → I (ψ.ker.map U.subtype) (g⁻¹ * b * g) a = 0) {c} (m : c ∈ pq ψ (Kf F U (invCharacter ψ))) : c b = 0 := by
  obtain ⟨m, pr⟩ := mem_pq_iff₂.1 m
  have ⟨c1, c2⟩ := continuous_and_cocycle_of_mem_Zc₂ m
  have oN : IsOpen (ψ.ker : Set U) := z {1}
  have oO : IsOpen (ψ.ker.map U.subtype : Set Y.Q) := o.isOpenMap_subtype_val _ oN
  have mO (y : U) : y.1 ∈ ψ.ker.map U.subtype ↔ ψ y = 1 := Subgroup.mem_map_iff_mem U.subtype_injective
  have le := Subgroup.map_subtype_le ψ.ker
  have ke (g : U) : IsOpenInvariant (conj g.1) (ψ.ker.map U.subtype) := ⟨oO, fun y => (Subgroup.le_normalizer_map U.subtype (ψ.ker.normalizer_eq_top.ge trivial |> (⟨g, ·, rfl⟩)) y).symm⟩
  generalize ψ.ker.map U.subtype = O at *
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen o).isCompact
  have := ψ.ker.quotient_finite_of_isOpen oN
  have := Fintype.ofFinite (U ⧸ ψ.ker)
  have := QuotientGroup.discreteTopology oN
  have l := isForm_padicComplex_comp (u_ho h oO ((mO b).2 b1))
  have iv x : ψ x⁻¹ * ψ x = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have q {x y : U} : (x : U ⧸ ψ.ker) = y ↔ ψ (x * y⁻¹) = 1 := QuotientGroup.eq_iff_div_mem.trans (by rw [div_eq_mul_inv]; rfl)
  let M (y : U) := zC p (I O b ↑(y * (y : U ⧸ ψ.ker).out⁻¹))
  have M1 x y (e : ψ x = 1) : M (x * y) = zC p (I O b x) + M y := by
    simp only [M, show ((x * y : U) : U ⧸ ψ.ker) = y from q.2 (by simpa), mul_assoc]
    exact l.2.2 _ ((mO x).2 e) _ ((mO _).2 (q.1 (QuotientGroup.out_eq' _).symm))
  let A (g x : U) := ψ g * (M (g * x) - M g)
  have A1 (g x : U) : A (g : U ⧸ ψ.ker).out x = A g x := by
    have e := q.1 (QuotientGroup.out_eq' (g : U ⧸ ψ.ker))
    rw [← inv_mul_cancel_right (g : U ⧸ ψ.ker).out g]
    simp only [A, map_mul ψ _ g, e, mul_assoc _ g x, M1 _ _ e]; ring
  let v x := ∑ γ : U ⧸ ψ.ker, A γ.out x
  have v1 : v ∈ ContinuousTwistedCocycles (invCharacter ψ) := Submodule.subset_span ⟨continuous_finsetSum _ fun γ _ => continuous_const.mul (Continuous.sub (Continuous.comp (g := M) (l.1.comp (continuous_subtype_val.comp (continuous_id.mul
    ((continuous_of_discreteTopology (f := fun q : U ⧸ ψ.ker => q.out)).comp QuotientGroup.continuous_mk).inv))) (continuous_const.mul continuous_id)) continuous_const), fun x y => by
    simp only [v]
    rw [← Equiv.sum_comp (Equiv.mulRight (x : U ⧸ ψ.ker)) (fun γ => A γ.out y), Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [show Equiv.mulRight (x : U ⧸ ψ.ker) γ = ↑(γ.out * x) by simp, A1]
    simp only [A, invCharacter_apply, map_mul, mul_assoc]
    linear_combination -(ψ γ.out * (M (γ.out * (x * y)) - M (γ.out * x))) * iv x⟩
  have v2 x (e : ψ x = 1) : v x = ∑ γ : U ⧸ ψ.ker, ψ γ.out * zC p (I O (γ.out⁻¹ * b * γ.out) x) := Finset.sum_congr rfl fun γ _ => by
    have := (h O oO).2.2.1 _ _ (hasMultiplier_conj_one γ.out.1) (ke _) (γ.out⁻¹ * b * γ.out) x
    simp only [A]
    rw [show γ.out * x = γ.out * x * γ.out⁻¹ * γ.out by simp, M1 _ _ (by rw [map_mul, map_mul, e, mul_one, mul_comm, iv]), add_sub_cancel_right]
    exact congrArg (_ * zC p ·) (by simpa [mul_assoc] using this)
  have kv x : invCharacter ψ x = 1 → ψ x = 1 := fun e => (one_mul _).symm.trans ((congrArg (· * _) e.symm).trans (iv x))
  have v3 (y : U) (a : y.1 ∈ F) (e : invCharacter ψ y = 1) : v y = 0 := by simp only [v2 y (kv y e), k _ y a (kv y e), map_zero, mul_zero, Finset.sum_const_zero]
  obtain ⟨B, -, B1⟩ := pr v (v3_kf v1 (v3_id v1 v3) fun e y a => v3 y a (e y a)) _ (invCharacter_mul_self ψ)
  obtain ⟨g, x, y, e, r, w⟩ := mul_sum_pairing_generators_eq_neg h oO
  let j := Subgroup.inclusion le
  have j1 (t : O) : ψ (j t) = 1 := (mO _).1 t.2
  have j2 (t : O) : invCharacter ψ (j t) = 1 := by rw [invCharacter_apply, ← map_inv, j1]
  have s := v3_rel (v := v ∘ j) (c := c ∘ j) (B := B ∘ j) (fun s t => by simp [(continuous_and_cocycle_of_mem_Zc₂ v1).2, j2]) (fun s t => by simp [c2, j1]) (fun s t => by simp [B1, j1, j2]) r
  replace w := w (lex (c ∘ j)) ⟨continuous_extension_by_zero oO (c1.comp (continuous_subtype_val.subtype_mk _)), fun _ => lex_out _, fun s a t d => by
    rw [show s * t = ↑((⟨s, a⟩ : O) * ⟨t, d⟩) from rfl, lex_in, lex_in _ ⟨s, a⟩, lex_in _ ⟨t, d⟩]; simp only [Function.comp, map_mul, c2, j1, one_mul]⟩
  have w1 (g : U) : ψ (g⁻¹ * b * g) = 1 := by rw [map_mul, map_mul, b1, mul_one, iv]
  have w2 (g : U) := (w _ ((mO _).2 (w1 g))).trans (congrArg Neg.neg (lex_in (c ∘ j) ⟨_, (mO _).2 (w1 g)⟩))
  have : ∑ γ : U ⧸ ψ.ker, -c b = e * 0 := by
    rw [← s]
    simp only [Function.comp, v2 _ (j1 _), Finset.sum_mul, ← Finset.sum_sub_distrib, lex_in] at w2 ⊢
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    have := w2 γ.out
    rw [show j ⟨_, (mO _).2 (w1 γ.out)⟩ = γ.out⁻¹ * b * γ.out from rfl, c2, c2, map_mul, b1, twistedCocycle_inv c2] at this
    simp only [mul_assoc (ψ γ.out), ← mul_sub, ← Finset.mul_sum]
    exact .symm ((mul_left_comm ..).trans ((congrArg (ψ γ.out * ·) this).trans (by linear_combination -c b * iv γ.out)))
  simpa using this
omit h
theorem v3_of (pa : C.IntersectionNumbers) (H : VirtuallySolubleAction.SectionsFoxVectorsFibres ∧ VirtuallySolubleAction.PrimitivesFromValuesAndPairing ∧ VirtuallySolubleAction.SaturatedFamilies₂ ∧ VirtuallySolubleAction.BoundedFunctionRingProperties ∧ VirtuallySolubleAction.RisingFamiliesPersist ∧ DualsAreNorms) (k0 : K0) (v1 : V1) (v2 : V2) : V3 := by
  intro p _ Y G cG inf fo nr F F' U v v' o
  obtain ⟨I, h⟩ := exists_isIntersectionPairingFamily pa Y
  have cj {F} (v : IsVertexSubgroup G F) q := vertex_map_mulAut (G.le_normalizer (cG.1 ⟨q, rfl⟩)) v
  have mm (F : Subgroup Y.Q) x y : (F.map (conj x).toMonoidHom).map (conj y).toMonoidHom = F.map (conj (y * x)).toMonoidHom := by rw [Subgroup.map_map, map_mul]; rfl
  have m1 (F : Subgroup Y.Q) : F.map (conj (1 : Y.Q)).toMonoidHom = F := by rw [map_one]; exact F.map_id
  have pz {F'} (v' : IsVertexSubgroup G F') {U : Subgroup Y.Q} (o : IsOpen (U : Set Y.Q)) (n : ∀ q ∈ U, F' ≠ F.map (conj q).toMonoidHom) : ∀ a ∈ F, ∀ b ∈ F', PairingVanishesOn U a b := fun a s b t => by_contra fun z => by
    have a1 : a ≠ 1 := fun e => z ((pairing_zero_iff h o).2 (u_cm h o (e ▸ .one_left _)))
    have b1 : b ≠ 1 := fun e => z ((pairing_zero_iff h o).2 (u_cm h o (e ▸ .one_right _)))
    obtain ⟨g, m, E, w, x, y, -⟩ := v1 p Y G cG inf fo U a b o (node_of_mem_vertexSubgroup cG v s a1) (node_of_mem_vertexSubgroup cG v' t b1) z
    have e1 := v2 p Y G cG inf fo nr F E v w fun e => a1 (e.le ⟨s, x⟩)
    have e2 := v2 p Y G cG inf fo nr _ E (cj v' g) w fun e => b1 (by simpa using e.le ⟨⟨b, t, rfl⟩, y⟩)
    exact n _ (inv_mem m) (by rw [e1, ← e2, mm, inv_mul_cancel, m1])
  refine ⟨normalizer_eq_of_isVertexSubgroup v, fun n => ⟨pz v' o n, ?_⟩⟩
  have fv : HasFreeFiniteRankHomology p U := (u_as' kf_holds Y U U o o).1
  have := isDomain_boundedFunctionRing fv
  have := fv.1
  refine sat_le_sat_of_sc_le fun s m => mem_sc_iff.2 ⟨(mem_sc_iff.1 m).1, ?_⟩
  have zs := mem_zs_uc_iff.1 (mem_sc_iff.1 m).1
  have t : HoldsOffThinSet fun ψ => sat (Kf F U) (invCharacter ψ) = Kf F U (invCharacter ψ) := let ⟨φ, a, ⟨χ, _, c, d⟩, b⟩ := (k0 p Y F U o).1
    ⟨φ ∘ invCharacter, (boundedRingNoetherianFactorial_holds p U fv).2.2.2.2.2 U (·⁻¹) invCharacter 1 (IsLocallyConstant.const 1) continuous_inv (fun _ _ => (mul_one _).symm) φ a, ⟨invCharacter χ, trivial, continuous_invCharacter c, by rwa [Function.comp, invCharacter_invCharacter]⟩, fun ψ _ c d => b _ trivial (continuous_invCharacter c) d⟩
  have van (f : Br p U) (k : ∀ Ψ : ContinuousCharacterPoint p U, (∀ y : U, y.1 ∈ F' → Ψ.1 y = 1 → vl Ψ (s y) = 0) → vl Ψ f = 0) : f = 0 := by_contra fun f0 => by
    obtain ⟨ψ, c, ⟨a, b⟩, d⟩ := exists_finiteOrderCharacter_and₂ (condition_of_holdsOffThinSet fv H.2.2.2.1 (Th_and_of_isDomain (mem_sc_iff.1 m).2 t)) (condition_of_holdsOffThinSet fv H.2.2.2.1 (th_vl_ne_zero f0))
    have cψ := IsLocallyConstant.continuous c
    refine d cψ (k _ fun y y1 y2 => v3_tor h o c y2 (F := F) (c := vl ⟨ψ, cψ⟩ ∘ s) (fun g x x1 x2 => ?_) (by have := a cψ; rwa [iInf_mul_eq_one_eq_invCharacter fun χ => pq ψ (sat (Kf F U) χ), b] at this))
    have oO : IsOpen (ψ.ker.map U.subtype : Set Y.Q) := o.isOpenMap_subtype_val _ (c {1})
    rw [(h _ oO).2.1, (pairing_zero_iff h oO).1 (pz (cj v' g⁻¹) oO (fun q r e => n _ (mul_mem g.2 (Subgroup.map_subtype_le _ r)) (by rw [← mm, ← e, mm, mul_inv_cancel, m1])) _ x1 _ ⟨y, y1, by simp⟩), neg_zero]
  have id (Ψ : ContinuousCharacterPoint p U) (a b : U) (x : a.1 ∈ F') (y : b.1 ∈ F') : (Ψ.1 a - 1) * vl Ψ (s b) = (Ψ.1 b - 1) * vl Ψ (s a) := by
    simpa [sub_eq_zero, vl_uc_apply] using congrArg (vl Ψ) (van ((uc p U a - 1) * s b - (uc p U b - 1) * s a) fun Ψ k => by simpa [sub_eq_zero, vl_uc_apply] using v3_id (zs Ψ) k a b x y)
  by_cases e : ∀ a : U, a.1 ∈ F' → uc p U a = 1
  · exact Th_of_forall_continuous fun ψ _ c => v3_kf (zs ⟨ψ, c⟩) (id ⟨ψ, c⟩) fun _ a x => by simp [van (s a) fun Ψ k => k a x ((vl_uc_apply Ψ a).symm.trans (by rw [e a x, map_one]))]
  · push Not at e
    obtain ⟨a, x, e⟩ := e
    exact holdsOffThinSubset_mono (th_vl_ne_zero (sub_ne_zero.2 e)) fun ψ _ _ w c => v3_kf (zs ⟨ψ, c⟩) (id ⟨ψ, c⟩) fun k => (w c (by rw [map_sub, vl_uc_apply, map_one, k a x, sub_self])).elim
end ProPGrothendieck.SO.U
