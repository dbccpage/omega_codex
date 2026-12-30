import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.MixedLevelCochains.Congruences
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.HeckeSeries.Euler

noncomputable section
namespace ArtinSoluble.C.Zeta.MixedLevelCochains
open NumberField NumberField.Units Function
variable {K : Type} [Field K] [NumberField K] {r : ℕ}

variable (K) in
abbrev GlobalUnits : Subgroup Kˣ := UnitsAt (Set.univ : Set (Pl K))

def toU : (𝓞 K)ˣ →* Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom

theorem mem_units_iff_exists {x : Kˣ} : x ∈ GlobalUnits K ↔ ∃ u, toU u = x := by
  refine ⟨fun h => ⟨.mkOfMulEqOne ⟨x, (DividesAt.unit ⟨x, h⟩).isInt (by simp [DividesAt])⟩ ⟨_, (DividesAt.inv ⟨x, h⟩).isInt (by simp [DividesAt])⟩
    (RingOfIntegers.ext (mul_inv_cancel₀ x.ne_zero)), Units.ext rfl⟩, ?_⟩
  rintro ⟨u, rfl⟩ v -
  exact (HeckeSeries₂.val_int v u).eq_of_not_lt fun l => v.asIdeal.notMem_of_isUnit u.isUnit ((v.valuation_lt_one_iff_mem (K := K) u.1).1 l)

structure IsFund (u : Fin r → Kˣ) : Prop extends IsUnitBasis ∅ u where
  index : ∀ m : ℕ, (Subgroup.closure (Set.range fun i => u i ^ m)).relIndex (GlobalUnits K) = torsionOrder K * m ^ r
  indep : ∀ c : Fin r → ℝ, (∀ τ : K →+* ℂ, ∑ i, c i * Real.log ‖τ (u i)‖ = 0) → ∀ i, c i = 0

theorem IsFund.un {u : Fin r → Kˣ} (h : IsFund u) (i) : u i ∈ GlobalUnits K := fun v _ => h.mem i v id

theorem exists_fund (V : Set (Pl K)) (h : rank K = r) : ∃ u : Fin r → UnitsAt V, IsFund fun i => (u i).1 := by
  subst h
  let u (i) := toU (fundSystem K i)
  have mem (i) (W : Set (Pl K)) : u i ∈ UnitsAt W := fun v _ => mem_units_iff_exists.2 ⟨_, rfl⟩ v trivial
  have inj : Injective (toU (K := K)) := Units.map_injective RingOfIntegers.coe_injective
  refine ⟨fun i => ⟨u i, mem i V⟩, ⟨fun i => mem i _, fun y hy => ?_⟩, fun m => ?_, fun c hc => ?_⟩
  · obtain ⟨y, rfl⟩ := mem_units_iff_exists.1 fun v _ => hy v id
    obtain ⟨z, e, uq⟩ := exist_unique_eq_mul_prod K y
    simp only [u, ← map_zpow, ← map_prod, ← map_div, inj.isOfFinOrder_iff]
    exact ⟨z.2, by rw [e]; simp only [mul_div_cancel_right]; exact z.1.2,
      fun n hn => congrArg Prod.snd (uq (⟨_, hn⟩, n) (div_mul_cancel _ _).symm)⟩
  · let e : torsion K × (Fin (rank K) → Multiplicative ℤ) →* (𝓞 K)ˣ :=
      (torsion K).subtype.coprod (.mk' (fun n => ∏ i, fundSystem K i ^ (n i).toAdd) (by simp [zpow_add, Finset.prod_mul_distrib]))
    have bij : Bijective e := (bijective_iff_existsUnique _).2 fun y =>
      (existsUnique_congr fun _ => eq_comm).1 (exist_unique_eq_mul_prod K y)
    convert Subgroup.relIndex_map_map_of_injective (f := toU.comp e)
      (.prod ⊥ (.pi .univ fun _ => (AddSubgroup.zmultiples (m : ℤ)).toSubgroup)) ⊤ (inj.comp bij.1) using 1
    · congr 1 <;> ext x
      · have (n : Fin (rank K) → ℤ) : toU.comp e (1, fun i => .ofAdd (n i * m)) = ∏ i, (u i ^ m) ^ n i := by
          change toU (1 * ∏ i, fundSystem K i ^ (n i * m)) = _
          simp [u, zpow_mul']
        rw [Subgroup.mem_closure_range_iff_of_fintype]
        refine ⟨fun ⟨n, h⟩ => ⟨(1, fun i => .ofAdd (n i * m)), ⟨rfl, fun i _ => ⟨n i, rfl⟩⟩, (this n).trans h.symm⟩, ?_⟩
        rintro ⟨z, ⟨h1, h2⟩, rfl⟩
        choose n hn using fun i => h2 i trivial
        exact ⟨n, .trans (congrArg (toU.comp e) (a₁ := z) (a₂ := (1, fun i => .ofAdd (n i * m))) (Prod.ext h1 (funext hn).symm)) (this n)⟩
      · rw [mem_units_iff_exists, bij.2.exists]; exact exists_congr fun _ => by simp
    · simp [Subgroup.index_prod, Subgroup.index_pi, torsionOrder]
  · refine Fintype.linearIndependent_iff.1 (isMaxRank_fundSystem K) c (funext fun w => ?_)
    simp only [Finset.sum_apply, Pi.smul_apply, dirichletUnitTheorem.logEmbedding_component, smul_eq_mul, mul_left_comm (c _),
      ← Finset.mul_sum, ← InfinitePlace.norm_embedding_eq]
    exact mul_eq_zero_of_right _ (hc _)

theorem apply_out {G Y : Type} [CommGroup G] {H : Subgroup G} {f : G → Y} (h : H ≤ periods f) (g : G) : f (g : G ⧸ H).out = f g := by
  obtain ⟨a, e⟩ := QuotientGroup.mk_out_eq_mul H g
  rw [e, h a.2]

theorem hasSum_sub {G 𝕜 : Type} [CommGroup G] [RCLike 𝕜] {H U : Subgroup G} (le : H ≤ U) (fin : H.relIndex U ≠ 0) {f : G → 𝕜}
    (h : U ≤ periods f) (s : Summable fun x : G ⧸ U => f x.out) :
    HasSum (fun x : G ⧸ H => f x.out) ((∑' x : G ⧸ U, f x.out) * H.relIndex U) := by
  have := Subgroup.fintypeOfIndexNeZero fin
  have t := hasSum_fintype fun _ : U ⧸ H.subgroupOf U => (1 : 𝕜)
  have := summable_mul_of_summable_norm (f := fun x : G ⧸ U => f x.out) s.norm t.summable.norm
  have := s.hasSum.mul t this
  have := (Subgroup.quotientEquivProdOfLE le).hasSum_iff.2 this
  rw [Finset.sum_const, nsmul_one, Finset.card_univ, ← Nat.card_eq_fintype_card] at this
  exact this.congr_fun (QuotientGroup.forall_mk.2 fun x => (apply_out (le.trans h) x).trans ((mul_one _).trans (apply_out h x)).symm)

theorem abs_norm_unit_eq_one {x : Kˣ} (h : x ∈ GlobalUnits K) : |(Algebra.norm ℚ x.1 : ℝ)| = 1 := by
  obtain ⟨u, rfl⟩ := mem_units_iff_exists.1 h
  exact_mod_cast NumberField.Units.norm K u

theorem summable {H : Subgroup Kˣ} (le : H ≤ GlobalUnits K) (fin : H.relIndex (GlobalUnits K) ≠ 0) {f : K → ℂ} {c : K} {B s : ℝ} (hc : c ≠ 0) (hs : 1 < s)
    (supp : ∀ x, f x ≠ 0 → IsIntegral ℤ (c * x)) (b : ∀ x, ‖f x‖ ≤ B / |(Algebra.norm ℚ x : ℝ)| ^ s) :
    Summable fun x : Kˣ ⧸ H => f x.out := by
  classical
  let g (x : Kˣ) : ℝ := if DividesAt .univ 1 (c * x) then B / |(Algebra.norm ℚ x.1 : ℝ)| ^ s else 0
  refine (hasSum_sub le fin (f := g) (fun u hu x => if_congr (forall₂_congr fun v m => by simp [hu v m])
    (by simp [abs_norm_unit_eq_one hu]) rfl) ?_).summable.of_norm_bounded fun x => ?_
  swap
  · dsimp only [g]; split_ifs with h
    exacts [b _, norm_le_zero_iff.2 (by_contra fun k => h (.int (supp _ k)))]
  let S := {x : Kˣ ⧸ GlobalUnits K // DividesAt .univ 1 (c * x.out)}
  obtain ⟨t, ht⟩ : ∃ t : S → 𝓞 K, ∀ x, (t x : K) = c * x.1.out := ⟨fun x => ⟨_, x.2.isInt (by simp [DividesAt])⟩, fun _ => rfl⟩
  have inj : Injective fun x => Ideal.span {t x} := fun x y e => by
    obtain ⟨u, e⟩ := Ideal.span_singleton_eq_span_singleton.1 e
    have : x.1.out * toU u = y.1.out := Units.ext (mul_left_cancel₀ hc (by rw [← ht, ← e, Units.val_mul, ← mul_assoc, ← ht]; rfl))
    exact Subtype.ext (by rw [← y.1.out_eq', ← this]; exact ((QuotientGroup.mk_mul_of_mem _ (mem_units_iff_exists.2 ⟨u, rfl⟩)).trans x.1.out_eq').symm)
  refine (Injective.summable_iff (g := fun x : S => x.1) Subtype.val_injective fun x h => if_neg fun k => h ⟨⟨x, k⟩, rfl⟩).1
    ((((HeckeSeries₂.summable_ideal K hs).comp_injective inj).mul_left (B * |(Algebra.norm ℚ c : ℝ)| ^ s)).congr fun x => .trans ?_ (if_pos x.2).symm)
  have e : ((Ideal.span {t x}).absNorm : ℝ) = |(Algebra.norm ℚ (t x : K) : ℝ)| := by simp [← Algebra.coe_norm_int]
  have : 0 < |(Algebra.norm ℚ c : ℝ)| ^ s := Real.rpow_pos_of_pos (by simpa) _
  rw [comp_apply, e, ht, map_mul, Rat.cast_mul, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  field_simp

theorem tsum_quot {X : Type} (e : K ≃ X) {H : Subgroup Kˣ} {R : X → X → Prop} (hR : ∀ x y, R (e x) (e y) ↔ ∃ g ∈ H, x * g = y)
    {f : X → ℂ} (h0 : f (e 0) = 0) (h : H ≤ periods fun x : Kˣ => f (e x)) :
    ∑' x : Quot R, f x.out = ∑' x : Kˣ ⧸ H, f (e x.out) := by
  have eqv : Equivalence R := by
    constructor <;> simp only [e.surjective.forall, hR]
    · exact fun x => ⟨1, by simp⟩
    · rintro x _ ⟨g, h, rfl⟩; exact ⟨g⁻¹, by simpa⟩
    · rintro x _ _ ⟨g, h, rfl⟩ ⟨g', h', rfl⟩; exact ⟨_, mul_mem h h', (mul_assoc _ _ _).symm⟩
  have out (x : K) : f (Quot.mk R (e x)).out = f (e x) := by
    obtain ⟨y, hy⟩ := e.surjective (Quot.mk R (e x)).out
    obtain ⟨g, hg, rfl⟩ := (hR x y).1 ((eqv.quot_mk_eq_iff _ _).1 (by simp [hy]))
    rw [← hy]
    obtain rfl | ⟨x, rfl⟩ := GroupWithZero.eq_zero_or_unit x
    exacts [by simp, h hg x]
  refine (Injective.tsum_eq (g := fun x : Kˣ ⧸ H => Quot.mk R (e x.out)) (fun x y k => ?_) ?_).symm.trans (tsum_congr fun _ => out _)
  · obtain ⟨g, hg, k⟩ := (hR _ _).1 ((eqv.quot_mk_eq_iff _ _).1 k)
    simpa only [Units.ext (u := x.out * g) k, QuotientGroup.out_eq'] using (QuotientGroup.mk_mul_of_mem x.out hg).symm
  · intro x hx
    obtain ⟨x, rfl⟩ := Quot.mk_surjective.comp e.surjective x
    obtain rfl | ⟨x, rfl⟩ := GroupWithZero.eq_zero_or_unit x
    · exact absurd ((out 0).trans h0) hx
    obtain ⟨g, k⟩ := QuotientGroup.mk_out_eq_mul H x
    exact ⟨x, (Quot.sound ((hR _ _).2 ⟨g, g.2, congrArg Units.val k.symm⟩)).symm⟩

end ArtinSoluble.C.Zeta.MixedLevelCochains
