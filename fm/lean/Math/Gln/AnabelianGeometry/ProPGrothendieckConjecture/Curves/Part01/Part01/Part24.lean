import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part22
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part19
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Part24
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Part29
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Part27

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise
section
variable {K E : Type} [Field K] [Field E] {v : AbsoluteValue K ℝ}
theorem valuation_eq_one_iff_mem_inv_mem₃ (W : ValuationSubring K) (u : K) : W.valuation u = 1 ↔ u ≠ 0 ∧ u ∈ W ∧ u⁻¹ ∈ W := by
  rw [le_antisymm_iff, W.valuation_le_one_iff, ← not_lt, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, not_or, not_not]
  tauto
theorem valuation_comap_eq_one_iff₅ (φ : K →+* E) (W : ValuationSubring E) (u : K) : (W.comap φ).valuation u = 1 ↔ W.valuation (φ u) = 1 := by
  rw [valuation_eq_one_iff_mem_inv_mem₃, valuation_eq_one_iff_mem_inv_mem₃, ValuationSubring.mem_comap, ValuationSubring.mem_comap, map_inv₀, map_ne_zero]
section
variable {G : Subring (K × E)} {a b : K} {y z : E}
theorem mul_mem_graph (h : (a, y) ∈ G) (k : (b, z) ∈ G) : (a * b, y * z) ∈ G := mul_mem h k
theorem add_mem_graph (h : (a, y) ∈ G) (k : (b, z) ∈ G) : (a + b, y + z) ∈ G := add_mem h k
theorem pair_sub_mem (h : (a, y) ∈ G) (k : (b, z) ∈ G) : (a - b, y - z) ∈ G := sub_mem h k
theorem pair_pow_mem₂ (h : (a, y) ∈ G) (n : ℕ) : (a ^ n, y ^ n) ∈ G := pow_mem h n
theorem pair_natCast_mem (n : ℕ) : ((n : K), (n : E)) ∈ G := natCast_mem G n
end
variable (na : IsNonarchimedean v)
include na
theorem valuation_div_pow_sub_div_pow_lt_one {u a b : K} (h : v u = 1) (k : v b ≤ 1) (l : v (a - b) < 1) (n : ℕ) : v ((a / u) ^ n - (b / u) ^ n) < 1 :=
  abv_pow_sub_pow_lt_one na (by rw [map_div₀, h, div_one]; exact et_int na (v.map_sub a b ▸ l) k) (by rwa [map_div₀, h, div_one]) (by rwa [← sub_div, map_div₀, h, div_one]) n
theorem exists_graph_of_residue_map (A : Subring K) (f : A →+* E) (h1 : ∀ a : A, v a ≤ 1) (h0 : ∀ a, f a = 0 ↔ v a < 1) (hi : ∀ a ∈ A, v a = 1 → a⁻¹ ∈ A) : ∃ G : Subring (K × E),
    (∀ b y, (b, y) ∈ G ↔ ∃ a : A, f a = y ∧ v (b - a) < 1) ∧ ∀ b y, (b, y) ∈ G → v b ≤ 1 ∧ (y ≠ 0 → v b = 1 ∧ (b⁻¹, y⁻¹) ∈ G) ∧ ∀ b', (b', y) ∈ G ↔ v (b' - b) < 1 := by
  have le : ∀ {b} {a : A}, v (b - a) < 1 → v b ≤ 1 := fun {b a} l => et_int na (v.map_sub b a ▸ l) (h1 a)
  let G : Subring (K × E) :=
    { carrier := {u | ∃ a : A, f a = u.2 ∧ v (u.1 - a) < 1}
      mul_mem' := fun {u w} ⟨a, a1, a2⟩ ⟨b, b1, b2⟩ => ⟨a * b, by rw [map_mul, a1, b1]; rfl, by
        convert g2_ad na (abv_mul_lt_one_of_le_one_of_lt_one (le a2) b2) (abv_mul_lt_one_of_le_one_of_lt_one (h1 b) a2) using 2
        simp only [Prod.fst_mul, Subring.coe_mul]; ring⟩
      one_mem' := ⟨1, map_one f, by simp⟩
      add_mem' := fun {u w} ⟨a, a1, a2⟩ ⟨b, b1, b2⟩ => ⟨a + b, by rw [map_add, a1, b1]; rfl, by
        convert g2_ad na a2 b2 using 2
        simp only [Prod.fst_add, Subring.coe_add]; ring⟩
      zero_mem' := ⟨0, map_zero f, by simp⟩
      neg_mem' := fun {u} ⟨a, a1, a2⟩ => ⟨-a, by rw [map_neg, a1]; rfl, by
        rw [← v.map_neg] at a2
        convert a2 using 2
        simp only [Prod.fst_neg, Subring.coe_neg]; ring⟩ }
  refine ⟨G, fun _ _ => Iff.rfl, ?_⟩
  rintro b _ ⟨a, rfl, l⟩
  refine ⟨le l, fun n => ?_, fun b' => ⟨fun ⟨a', e, k⟩ => ?_, fun k => ⟨a, rfl, by simpa using g2_ad na k l⟩⟩⟩
  · have a1 : v a = 1 := le_antisymm (h1 a) (not_lt.1 (mt (h0 a).2 n))
    have b1 := g2_one na l a1
    have a0 : a.1 ≠ 0 := fun o => by simp [o] at a1
    have b0 : b ≠ 0 := fun o => by simp [o] at b1
    refine ⟨b1, ⟨_, hi _ a.2 a1⟩, eq_inv_of_mul_eq_one_left (by rw [← map_mul, ← map_one f]; exact congrArg f (Subtype.ext (inv_mul_cancel₀ a0))), ?_⟩
    show v (b⁻¹ - a.1⁻¹) < 1
    rwa [inv_sub_inv b0 a0, map_div₀, map_mul, a1, b1, mul_one, div_one, v.map_sub]
  · have := (h0 (a' - a)).1 (by rw [map_sub, sub_eq_zero]; exact e)
    convert abv_sub_lt_one_of_lt_one na (g2_ad na k this) l using 2
    simp
theorem exists_addSubgroup_prime_pow_graph {p : ℕ} [hp : Fact p.Prime] (o : p ≠ 2) (vp : v p < 1) (G : Subring (K × E)) (h : ∀ b y, (b, y) ∈ G → v b ≤ 1 ∧ ∀ b', v (b' - b) < 1 → (b', y) ∈ G) (n : ℕ) (m : K) :
    ∃ Φ : AddSubgroup (K × E), ∀ b y, (b, y) ∈ Φ ↔ ((b / m) ^ p ^ n, y) ∈ G := by
  have n0 := pow_ne_zero n hp.out.ne_zero
  have le : ∀ {b y}, (b ^ p ^ n, y) ∈ G → v b ≤ 1 := fun {b y} k => (pow_le_one_iff_of_nonneg (v.nonneg b) n0).1 ((map_pow v _ _).symm.trans_le (h _ _ k).1)
  refine ⟨⟨⟨⟨{u | ((u.1 / m) ^ p ^ n, u.2) ∈ G}, fun {u w} a b => (h _ _ (add_mem a b)).2 _ ?_⟩, ?_⟩, fun {u} a => ?_⟩, fun _ _ => Iff.rfl⟩
  · rw [Prod.fst_add, add_div]
    exact et_frob na vp n (le a) (le b)
  · show ((0 / m) ^ _, 0) ∈ G
    rw [zero_div, zero_pow n0]
    exact zero_mem G
  · show ((-u.1 / m) ^ _, -u.2) ∈ G
    rw [neg_div, (hp.out.odd_of_ne_two o).pow.neg_pow]
    exact G.neg_mem a
end
section
variable {G H : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [Group H] [TopologicalSpace H] [T2Space H] {π : G →* H} (c : Continuous π) (s : Function.Surjective π)
include c s
theorem isOpen_map_of_ker_le (O : OpenSubgroup G) (k : π.ker ≤ O) : IsOpen (O.toSubgroup.map π : Set H) := (c.isClosedMap.isQuotientMap c s).isOpen_preimage.1 (by
  change IsOpen (((O.toSubgroup.map π).comap π : Subgroup G) : Set G)
  rw [Subgroup.comap_map_eq_self k]
  exact O.isOpen)
theorem exists_continuous_hom_descend {M : Type} [Group M] [TopologicalSpace M] {O : Subgroup G} {O' : Subgroup H} (o : IsClosed (O : Set G)) (h : ∀ d, d ∈ O ↔ π d ∈ O') (e : O →* M) (ce : Continuous e)
    (k : ∀ d : O, π d = 1 → e d = 1) : ∃ e' : O' →* M, Continuous e' ∧ ∀ (d : O) (d' : O'), d'.1 = π d → e' d' = e d := by
  have : CompactSpace O := isCompact_iff_compactSpace.1 o.isCompact
  obtain ⟨e', c', he⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift ((π.comp O.subtype).codRestrict O' fun d => (h d).1 d.2) e ((c.comp continuous_subtype_val).subtype_mk _)
    (fun ⟨d, m⟩ => by
      obtain ⟨d, rfl⟩ := s d
      exact ⟨⟨d, (h d).2 m⟩, rfl⟩) ce fun d o => k d (congrArg Subtype.val o)
  exact ⟨e', c', fun d d' o => (congrArg e' (Subtype.ext o)).trans (he d)⟩
theorem Rt_comp_of_Rt {t : G →* G} {g} (r : IsRetractionOfRank g t) {j : H →* G} (cj : Continuous j) (h : ∀ d, j (π d) = t d) : IsRetractionOfRank g (π.comp j) := by
  obtain ⟨-, i, z, e⟩ := r
  refine ⟨c.comp cj, s.forall.2 fun d => by simp only [MonoidHom.comp_apply, h, i], π ∘ z, ?_⟩
  rw [Set.range_comp, ← MonoidHom.map_closure, Subgroup.coe_map, c.isClosedMap.closure_image_eq_of_continuous c, ← e]
  exact Set.ext fun d => ⟨fun ⟨a, o⟩ => (s a).elim fun b k => ⟨_, ⟨b, rfl⟩, by rw [← o, ← k, ← h]; rfl⟩, by
    rintro ⟨_, ⟨b, rfl⟩, rfl⟩
    exact ⟨π b, congrArg π (h b)⟩⟩
end
theorem Bl_mono₂ {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] {A B : (V →* ℂ_[p]) → Prop} (h : ∀ ψ, A ψ → B ψ) (a : ContainsCharacterBall p A) : ContainsCharacterBall p B :=
  a.imp fun _ a => a.imp fun _ a => ⟨a.1, fun l c k => (a.2 l c k).mono fun _ a => a.imp fun _ a => a.imp fun ψ a => ⟨a.1, a.2.1, h ψ a.2.2⟩⟩
variable {p : ℕ} [hp : Fact p.Prime] {Y Y' : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x : T.KK} {r : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Y.Q} {ζ : ℕ → Qb p}
theorem Ta_anti {N N' : Subfield T.KK} (h : N ≤ N') {O ψ} (a : CoverCharacterCondition T N' O ψ) : CoverCharacterCondition T N O ψ := by
  obtain ⟨d, m, a1, a2, r, r1, w, w1, U, b1, b2, b3, b4, b5, b6, γ, b7⟩ := a
  exact ⟨d, m, a1, a2, r, r1, w, w1, U, b1, b2, b3, b4, b5, b6, fun i => ⟨γ i, fun a m => (γ i).2.1 a (h m), (γ i).2.2⟩,
    fun i k n => (b7 i k n).imp fun σ o => ⟨⟨fun a m => o.1.1 a (h m), o.1.2⟩, o.2⟩⟩
theorem Kn_anti {a b : ℕ} (h : b ≤ a) : MarkPowerSubgroup S a ≤ MarkPowerSubgroup S b := Subgroup.topologicalClosure_mono (Subgroup.normalClosure_le_normal (by
  rintro _ ⟨i, rfl⟩
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  show _ ^ _ ∈ _
  rw [pow_add, pow_mul]
  exact pow_mem (Subgroup.subset_normalClosure (Set.mem_range_self i)) _))
theorem markPowerSubgroup_zero_le_of_isClosed {H : Subgroup Y.Q} (c : IsClosed (H : Set Y.Q)) (h : ∀ i ≠ 0, ∀ q, cu S i q ∈ H) : MarkPowerSubgroup S 0 ≤ H := Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun d m => by
  obtain ⟨_, ⟨i, rfl⟩, m⟩ := Group.mem_conjugatesOfSet_iff.1 m
  obtain ⟨q, rfl⟩ := isConj_iff.1 m
  simpa [cu] using h _ i.succ_ne_zero q) c
theorem exists_logDeriv_eq_of_Lu (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) (cI : ∀ i q, cu S i q ∈ DistinguishedElements T v) {U m R} (l : IsLogFormClassOfLayer T v D S ζ U m R) (h : ∀ i q, R i q → i = 0) :
    ∃ y, y ∈ fx (Qb p) T.af (MarkPowerSubgroup S 0) ∧ y ^ p ∈ fx (Qb p) T.af U ∧ m = p * D y / y := by
  obtain ⟨u, l, ⟨y, k, e⟩, -, o⟩ := l
  refine ⟨y, (tower_mem_fixedField_iff T _ _).2 (markPowerSubgroup_zero_le_of_isClosed (H := (MulAction.stabilizer _ y).comap T.af) (Subgroup.isClosed_of_isOpen _ (T.lin.2 y)) fun i n q => ?_),
    (tower_mem_fixedField_iff T _ _).2 fun d m => (g2_kf z (isKummerRoot_pow z k p) ⟨d, m⟩).2 (by simp), e⟩
  exact (g2_kf z k ⟨_, u (cI i q)⟩).2 (by rw [(o i q _ rfl).2 (mt (h i q) n)]; simp)
theorem prime_mul_logDeriv_mem_of_pow_mem {L s y} (h : CurveTowers.F.IsSmoothWithCoordinate v D L s) (k : y ^ p ∈ L) : p * D y / y ∈ L := by
  by_cases o : y = 0
  · rw [o, div_zero]
    exact zero_mem _
  rw [mul_div_assoc, ← g2_dp D o]
  exact div_mem (h.2.2.2.2 _ k).1 k
theorem isOpen_Ok (τ : Y.Q →* Multiplicative ℤ_[p]) (c : Continuous τ) (k) : IsOpen (OrdinaryCyclicTowerLevel τ k : Set Y.Q) := by
  obtain ⟨U, o, h⟩ := g2_op c k
  convert o
  exact Subgroup.ext fun d => Ideal.mem_span_singleton.trans (h d).symm
variable {π : Y.Q →* Y'.Q} {T' : BranchedGaloisCover (Qb p) Y'.Q} {ι : T'.KK →ₐ[Qb p] T.KK} {v' : AbsoluteValue T'.KK ℝ} {D' : Derivation (Qb p) T'.KK T'.KK} (sb : IsKernelFixedSubtower T π T' ι)
include sb
theorem exists_eq_of_mem_fixedField_of_ker_le {K : Subgroup Y.Q} (h : π.ker ≤ K) {a} (m : a ∈ fx (Qb p) T.af K) : ∃ b, ι b = a :=
  sb.2.2.1.ge ((tower_mem_fixedField_iff T _ _).2 fun d o => (tower_mem_fixedField_iff T _ _).1 m d (h o))
theorem mem_fx_of_map_mem_fx {O : Subgroup Y.Q} {O' : Subgroup Y'.Q} (h : ∀ d, π d ∈ O' → d ∈ O) {a} (m : ι a ∈ fx (Qb p) T.af O) : a ∈ fx (Qb p) T'.af O' :=
  (tower_mem_fixedField_iff T' _ _).2 (sb.2.1.forall.2 fun d o => ι.injective ((sb.2.2.2 d a).trans ((tower_mem_fixedField_iff T _ _).1 m d (h d o))))
variable (hv : ∀ a, v' a = v (ι a) ∧ ι (D' a) = D (ι a))
include hv
theorem Ld_of_Ld_map {O : Subgroup Y.Q} {O' : Subgroup Y'.Q} (h : ∀ d ∈ O, π d ∈ O') {e : O →* Multiplicative ℤ_[p]} {e' : O' →* Multiplicative ℤ_[p]} (c : Continuous e')
    (k : ∀ (d : O) (d' : O'), d'.1 = π d → e' d' = e d) {ξ} (l : IsLeadApproximation T v D ζ e (ι ξ) 1) : IsLeadApproximation T' v' D' ζ e' ξ 1 := ⟨c, l.2.mono fun m a y o => by
  have := a (ι y) ⟨(map_ne_zero _).2 o.1, fun d => by rw [← sb.2.2.2, o.2 ⟨_, h d d.2⟩, map_smul, k d _ rfl]⟩
  rwa [(hv _).1, map_sub, map_div₀, map_mul, map_pow, map_natCast, (hv _).2]⟩
theorem cyclic_tower_classes_descend {τ : Y.Q →* Multiplicative ℤ_[p]} {τ' : Y'.Q →* Multiplicative ℤ_[p]} (c : Continuous τ) (hτ : ∀ d, τ' (π d) = τ d) {U : OpenSubgroup Y.Q} {U' : OpenSubgroup Y'.Q} (hU : ∀ d, d ∈ U ↔ π d ∈ U')
    (hI : DistinguishedElements T' v' = π '' DistinguishedElements T v) {K : Subgroup Y.Q} (hK : π.ker ≤ K) {T₀ y e} (hy : ι y ^ p ∈ fx (Qb p) T.af U) (n : IsNormCompatibleOverLayer T v D ζ τ T₀ U (ι (p * D' y / y)) e) (k : ∀ b, KillsSubgroup K (e b) ∧
    ∀ a, b ≠ 0 → ∃ w, IsPowerDifferenceModP τ T₀ a (e b) w ∧ KillsSubgroup K w) : ∃ e', IsNormCompatibleOverLayer T' v' D' ζ τ' (π T₀) U' (p * D' y / y) e' ∧ ∀ a, ∀ b ≠ 0, ∃ w, IsPowerDifferenceModP τ' (π T₀) a (e' b) w := by
  obtain ⟨n1, n2, -, n3, n4⟩ := n
  have o1 : ∀ b d, d ∈ OrdinaryCyclicTowerLevel τ b ↔ π d ∈ OrdinaryCyclicTowerLevel τ' b := fun b d => by rw [OrdinaryCyclicTowerLevel, OrdinaryCyclicTowerLevel, Subgroup.mem_comap, Subgroup.mem_comap, hτ]
  have o2 : ∀ b d, d ∈ OrdinaryCyclicTowerLevel τ b ⊓ U.toSubgroup ↔ π d ∈ OrdinaryCyclicTowerLevel τ' b ⊓ U'.toSubgroup := fun b d => and_congr (o1 b d) (hU d)
  have o3 := fun b => Subgroup.isClosed_of_isOpen _ (isOpen_Ok τ c b)
  choose e' c' he using fun b => exists_continuous_hom_descend sb.1 sb.2.1 ((o3 b).inter U.isClosed) (o2 b) (e b) (n4 b).1 fun d o => (k b).1.2 d (hK o)
  refine ⟨e', ⟨hI ▸ Set.image_subset_iff.2 fun d m => (hU d).1 (n1 m), (hv _).1.trans n2, ⟨y, mem_fx_of_map_mem_fx sb (fun d => (hU d).2) (by rwa [map_pow]), rfl⟩, Ld_of_Ld_map sb hv (fun d => (o2 0 d).1) (c' 0) (he 0) n3,
    fun b => ⟨c' b, fun ⟨d, m⟩ d' h => ?_⟩⟩, fun a b b0 => ?_⟩
  · obtain ⟨d, rfl⟩ := sb.2.1 d
    have q : ∀ i, (d' i).1 = π ((T₀ ^ (i * p ^ b))⁻¹ * d * T₀ ^ (i * p ^ b)) := fun i => by rw [h, map_mul, map_mul, map_inv, map_pow]
    rw [he b ⟨d, (o2 b d).2 m⟩ _ rfl, (n4 b).2 _ (fun i => ⟨_, (o2 _ _).2 (q i ▸ (d' i).2)⟩) fun _ => rfl]
    exact Finset.prod_congr rfl fun i _ => (he _ _ _ (q i)).symm
  · obtain ⟨w, ⟨w1, w2⟩, w3⟩ := (k b).2 a b0
    obtain ⟨w', c', hw⟩ := exists_continuous_hom_descend sb.1 sb.2.1 (o3 b) (o1 b) w w1 fun d o => w3.2 d (hK o)
    refine ⟨w', c', fun ⟨d, m⟩ d₁ d₂ h1 h2 => ?_⟩
    obtain ⟨d, rfl⟩ := sb.2.1 d
    rw [← map_pow, ← map_inv, ← map_mul, ← map_mul] at h2
    rw [hw ⟨d, (o1 b d).2 m⟩ _ rfl, he b ⟨d, (o2 b d).2 (h1 ▸ d₁.2 :)⟩ _ h1, he b ⟨_, (o2 b _).2 (h2 ▸ d₂.2)⟩ _ h2]
    exact w2 _ _ _ rfl rfl
end ProPGrothendieck.CurveTowers.A.P
