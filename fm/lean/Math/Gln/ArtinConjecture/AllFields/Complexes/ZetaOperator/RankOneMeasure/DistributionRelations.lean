import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneMeasure.Defs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Components
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Basic.Distributions
noncomputable section
open scoped Classical Pointwise
open NumberField Filter Topology WithZero
namespace ArtinAllFields.Zeta.RankOneMeasure
open ArtinAllFields.Cx Lc
open Kron (IsTest IsDist)
open ArtinSoluble.Z.K.Ad (val val_eq integralFiniteAdeles₈ ev_idem)
variable {K M : Type} [Field K] [NumberField K] [AddCommGroup M] {n m : ℕ} {v q : Pl K} {S A Q : Set (Pl K)} {x u : (Af K)ˣ} {y : Af K}

theorem lt_one_iff {a : ℤᵐ⁰} : a < 1 ↔ a ≤ exp (-1) := by
  by_cases h : a = 0
  · simp [h]
  · rw [← exp_log h, ← exp_zero, exp_lt_exp, exp_le_exp]; omega

variable (n) in
def Near (z : v.adicCompletion K) : Prop := Valued.v (z - 1) ≤ exp (-n - 1 : ℤ)

section
variable {a b : v.adicCompletion K}
@[simp] theorem Near.one : Near n (1 : v.adicCompletion K) := by simp [Near]
theorem Near.mono (h : Near n a) (l : m ≤ n) : Near m a := le_trans h (exp_le_exp.2 (by omega))
theorem Near.lt (h : Near n a) : Valued.v (a - 1) < 1 := lt_one_iff.2 (le_trans h (exp_le_exp.2 (by omega)))
theorem Near.val (h : Near n a) : Valued.v a = 1 := by simpa using Valued.v.map_one_add_of_lt h.lt
theorem Near.ne (h : Near n a) : a ≠ 0 := by rintro rfl; simpa using h.val
theorem le_congr {r} (h : Valued.v (a - b) ≤ r) : Valued.v a ≤ r ↔ Valued.v b ≤ r :=
  ⟨fun k => by simpa using Valued.v.map_sub_le k h, fun k => by simpa using Valued.v.map_add_le h k⟩
theorem Near.mul (h : Near n a) : Near n (a * b) ↔ Near n b := by
  rw [Near, le_congr (b := a * (b - 1)) (by rwa [show a * b - 1 - a * (b - 1) = a - 1 by ring]), map_mul, h.val, one_mul, Near]
theorem Near.inv (h : Near n a) : Near n a⁻¹ := h.mul.1 (by simp [h.ne])
end

@[simp] theorem ev_ne (x : (Af K)ˣ) : ev v x.val ≠ 0 := (x.isUnit.map _).ne_zero
@[simp] theorem val_ne (x : (Af K)ˣ) : val v x.val ≠ 0 := (x.isUnit.map _).ne_zero
theorem finite_val (x : (Af K)ˣ) : {v | val v x.val ≠ 1}.Finite := (IsDedekindDomain.FiniteAdeleRing.isUnit_iff.1 x.isUnit).2

theorem isUnit_of_val (x : (Af K)ˣ) (h : ∀ v, val v y = val v x.val) : IsUnit y :=
  IsDedekindDomain.FiniteAdeleRing.isUnit_iff.2 ⟨fun v (e : ev v y = 0) => val_ne (v := v) x (by rw [← h, val_eq, e, map_zero]),
    (finite_val x).subset fun v a b => a ((h v).trans b)⟩

variable (n A) in
def lvl : Subgroup (Af K)ˣ where
  carrier := {x | ∀ v, val v x.val = 1 ∧ (v ∈ A → Near n (ev v x.val))}
  one_mem' := by simp
  mul_mem' a b v := ⟨by simp [(a v).1, (b v).1], fun h => by simpa [((a v).2 h).mul] using (b v).2 h⟩
  inv_mem' a v := ⟨by simp [(a v).1], fun h => by simpa using ((a v).2 h).inv⟩

theorem mem_lvl : x ∈ lvl n A ↔ ∀ v, val v x.val = 1 ∧ (v ∈ A → Near n (ev v x.val)) := .rfl
theorem lvl_anti (l : m ≤ n) (s : A ⊆ S) : lvl n S ≤ lvl m A := fun _ h v => ⟨(h v).1, fun a => ((h v).2 (s a)).mono l⟩
theorem lvl_le : lvl n S ≤ lvl 0 ∅ := lvl_anti n.zero_le (Set.empty_subset _)
theorem part_mem (h : x ∈ lvl n S) (T : Set (Pl K)) : part T x ∈ lvl n S := fun v => by
  rw [valuation_part, ev_part]; split_ifs; exacts [h v, by simp]
theorem cl_apply (P : Set (Pl K)) (x) : cl P x = mix P (x, x⁻¹) := rfl
theorem cl_mem (h : x ∈ lvl n S) (P) : cl P x ∈ lvl n S := by rw [cl_apply, mix_eq]; exact mul_mem (part_mem h _) (part_mem (inv_mem h) _)
@[simp] theorem evU_cl (P : Set (Pl K)) : evU v (cl P x) = if v ∈ P then evU v x else (evU v x)⁻¹ := by simp [cl_apply]
@[simp] theorem cl_cl (P : Set (Pl K)) : cl P (cl P x) = x := idele_ext fun v => by by_cases v ∈ P <;> simp [*]

variable (n A Q) in
def ball : Set (Af K) := {y | ∀ v, val v y ≤ 1 ∧ (v ∈ A → Near n (ev v y)) ∧ (v ∈ Q → val v y = 1)}

theorem isClopen_le (v : Pl K) (k : ℤ) : IsClopen {y : Af K | val v y ≤ exp k} := by
  obtain ⟨a, e⟩ := v.valuation_surjective K (exp k)
  rw [← e]
  exact (ArtinSoluble.Z.K.Ad.isClopen_v v (by rintro rfl; exact exp_ne_zero (e.symm.trans (map_zero _)))).preimage (ArtinSoluble.Z.K.Ad.continuous_ev v)

theorem test_ball (a : A.Finite) (b : Q.Finite) : IsTest .univ (ball n A Q) := by
  convert ((IsTest.mk (ArtinSoluble.Z.K.Ad.isCompact_integral_finiteAdeles (k := K)) ArtinSoluble.Z.K.Ad.isOpen_integral_finiteAdeles₂ (Set.subset_univ _)).inter
    (a.isClopen_biInter fun v _ => (isClopen_le v (-n - 1)).preimage (continuous_sub_right 1))).inter
    (b.isClopen_biInter fun v _ => (isClopen_le v 0).diff (isClopen_le v (-1)))
  ext y
  simp only [ball, Set.mem_setOf, forall_and, Set.mem_inter_iff, Set.mem_iInter, and_assoc, Set.mem_diff, ← lt_one_iff, exp_zero, not_lt,
    ← le_antisymm_iff]
  rfl

theorem test_mul {U : Set (Af K)} (h : IsTest .univ U) (x : (Af K)ˣ) : IsTest .univ (x • U) := ⟨h.compact.smul x, h.isOpen.smul x, Set.subset_univ _⟩

theorem mem_mul_ball : y ∈ x • ball n A Q ↔
    ∀ v, val v y ≤ val v x.val ∧ (v ∈ A → Near n ((ev v x.val)⁻¹ * ev v y)) ∧ (v ∈ Q → val v y = val v x.val) := by
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  simp only [ball, Set.mem_setOf, Units.smul_def, smul_eq_mul, map_mul, map_units_inv,
    inv_mul_le_one₀ (zero_lt_iff.2 (val_ne x)), inv_mul_eq_iff_eq_mul₀ (val_ne x), mul_one]

theorem Near.val_eq (h : Near n ((ev v x.val)⁻¹ * ev v y)) : ArtinSoluble.Z.K.Ad.val v y = ArtinSoluble.Z.K.Ad.val v x.val := by
  have := h.val
  rw [map_mul, map_inv₀] at this
  exact ((inv_mul_eq_one₀ (val_ne x)).1 this).symm

theorem mul_ball (h : u ∈ lvl n A) : u • ball n A Q = ball n A Q := Set.ext fun y => mem_mul_ball.trans <| forall_congr' fun v => by
  rw [(h v).1, forall_congr' fun m => ((h v).2 m).inv.mul]

theorem coe_lvl : (lvl n A : Set (Af K)ˣ) = {x | x.val ∈ ball n A ∅ ∧ x⁻¹.val ∈ ball n A ∅} := by
  have k {x} (h : x ∈ lvl n A) : x.val ∈ ball n A ∅ := fun v => ⟨(h v).1.le, (h v).2, by simp⟩
  exact Set.ext fun x => ⟨fun h => ⟨k h, k (inv_mem h)⟩, fun h v =>
    ⟨isSUnit_of_mem ∅ (fun v => (h.1 v).1) (fun v => (h.2 v).1) v (by simp), (h.1 v).2.1⟩⟩

theorem isOpen_lvl (a : A.Finite) : IsOpen (lvl n A : Set (Af K)ˣ) := by
  have := (test_ball (n := n) a Set.finite_empty).isOpen
  rw [coe_lvl]; exact (this.preimage Units.continuous_val).inter (this.preimage Units.continuous_coe_inv)

theorem isCompact_lvl (a : A.Finite) : IsCompact (lvl n A : Set (Af K)ˣ) := by
  rw [coe_lvl]; exact isCompact_units (test_ball a Set.finite_empty).compact

theorem eventually_lvl (a : A.Finite) {H : Set (Af K)ˣ} (o : IsOpen H) (h : ∀ x ∈ lvl 0 ∅, (∀ v ∈ A, evU v x = 1) → x ∈ H) :
    ∀ᶠ n in atTop, ∀ x ∈ lvl n A, x ∈ H := by
  obtain ⟨n, hn⟩ := exists_subset_nhds_of_isCompact (V := fun n => (lvl n A : Set (Af K)ˣ)) (U := H)
    (Antitone.directed_ge fun _ _ l => lvl_anti l subset_rfl) (fun _ => isCompact_lvl a) <| mem_nhdsSet_iff_forall.2 fun x hx => o.mem_nhds <| by
      rw [Set.mem_iInter] at hx
      refine h x (lvl_le (hx 0)) fun v m => Units.ext (sub_eq_zero.1 (Valued.v.zero_iff.1 (by_contra fun z => ?_)))
      have (n : ℕ) := exp_le_exp.1 ((exp_log z).trans_le ((hx n v).2 m))
      generalize log (M := ℤ) _ = k at this
      have := this k.natAbs
      omega
  exact eventually_atTop.2 ⟨n, fun m l x hx => hn (lvl_anti l subset_rfl hx)⟩

variable (n S) in
abbrev Ray : Type := (Af K)ˣ ⧸ lvl n S

theorem out_mk {Y : Sort*} {U : Subgroup (Af K)ˣ} (F : (Af K)ˣ → Y) (h : ∀ x, ∀ u ∈ U, F (x * u) = F x) (x : (Af K)ˣ) :
    F (x : _ ⧸ U).out = F x := by
  obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul U x
  rw [e, h x u u.2]

theorem out_ball (s : A ⊆ S) (x : (Af K)ˣ) : (x : Ray n S).out • ball n A Q = x • ball n A Q :=
  out_mk (· • ball n A Q) (fun x u h => by simp only [mul_smul, mul_ball (lvl_anti le_rfl s h)]) x

theorem finite_ray (a : S.Finite) {C : Set (Af K)ˣ} (c : IsCompact C) : (QuotientGroup.mk '' C : Set (Ray n S)).Finite :=
  have := QuotientGroup.discreteTopology (isOpen_lvl (n := n) a)
  (c.image QuotientGroup.continuous_mk).finite_of_discrete

variable (n S v) in
def inertia : Subgroup (Ray n S) := (lvl 0 ∅).map ((QuotientGroup.mk' _).comp (part {v}))

theorem mem_inertia {g : Ray n S} : g ∈ inertia n v S ↔ ∃ u ∈ lvl (K := K) 0 ∅, (part {v} u : Ray n S) = g := .rfl

instance [Finite S] : Fintype (inertia n v S) := Set.Finite.fintype <|
  (finite_ray S.toFinite (isCompact_lvl (n := 0) Set.finite_empty)).subset fun _ ⟨_, a, b⟩ => ⟨_, part_mem a _, b⟩

variable {μ : Set (Af K) → M}

theorem dist_mul (h : IsDist .univ μ) (x : (Af K)ˣ) : IsDist .univ fun U => μ (x • U) := h.image (Homeomorph.smul x) (Set.mapsTo_univ _ _)

theorem ball_insert (h : IsDist .univ μ) (a : A.Finite) (b : Q.Finite) (na : v ∉ A) (nq : v ∉ Q) :
    μ (ball n A (insert v Q)) = μ (ball n A Q) - μ (unif v • ball n A Q) := by
  rw [← h.inter_add_diff (test_ball a b) (isClopen_le v (-1)), eq_sub_iff_add_eq']
  congr 2 <;> ext y
  · simp only [mem_mul_ball, valuation_unif]
    simp only [ball, Set.mem_inter_iff, Set.mem_setOf]
    have : val v y ≤ exp (-1) → val v y ≤ 1 := fun h => (lt_one_iff.2 h).le
    refine ⟨fun h => ⟨fun w => ?_, by simpa using (h v).1⟩, fun ⟨h, k⟩ w => ?_⟩ <;> specialize h w <;> by_cases e : w = v <;> simp_all [unif, ev_part]
  · simp only [ball, Set.mem_diff, Set.mem_setOf, ← lt_one_iff, not_lt]
    exact ⟨fun h => ⟨fun w => ⟨(h w).1, (h w).2.1, fun m => (h w).2.2 (.inr m)⟩, ((h v).2.2 (.inl rfl)).ge⟩,
      fun ⟨h, k⟩ w => ⟨(h w).1, (h w).2.1, fun m => m.elim (fun e => (h w).1.antisymm (e ▸ k)) (h w).2.2⟩⟩

theorem sum_inertia [Finite S] (h : IsDist .univ μ) (a : insert v A ⊆ S) (b : Q.Finite) (na : v ∉ A) (x : (Af K)ˣ) :
    ∑ u : inertia n v S, μ ((u.1 * x).out • ball n (insert v A) Q) = μ (x • ball n A (insert v Q)) := by
  choose r r1 r2 using fun u : inertia n v S => mem_inertia.1 u.2
  have mem (u y) : y ∈ part {v} (r u) • ball n (insert v A) Q ↔ y ∈ ball n A (insert v Q) ∧ Near n ((ev v (r u).val)⁻¹ * ev v y) := by
    simp only [mem_mul_ball, fun w => (part_mem (r1 u) {v} w).1, ev_part]
    have (h : Near n ((ev v (r u).val)⁻¹ * ev v y)) : val v y = 1 := h.val_eq.trans (r1 u v).1
    clear r1 r2
    refine ⟨fun h => ⟨fun w => ?_, by simpa using (h v).2.1⟩, fun ⟨h, k⟩ w => ?_⟩ <;> specialize h w <;> obtain rfl | e := eq_or_ne w v <;> simp_all
  have eq {z z' : (Af K)ˣ} (h : z ∈ lvl 0 ∅) (h' : z' ∈ lvl 0 ∅) :
      (part {v} z : Ray n S) = part {v} z' ↔ Near n ((ev v z.val)⁻¹ * ev v z'.val) := by
    rw [QuotientGroup.eq, ← map_inv, ← map_mul]
    refine ⟨fun h => by simpa [ev_part] using (h v).2 (a (.inl rfl)), fun k w => ⟨(part_mem (mul_mem (inv_mem h) h') _ w).1, fun _ => ?_⟩⟩
    obtain rfl | e := eq_or_ne w v <;> simp [ev_part, *]
  have : ball n A (insert v Q) = ⋃ u ∈ Finset.univ, part {v} (r u) • ball n (insert v A) Q := Set.ext fun y => by
    simp only [Set.mem_iUnion, mem, Finset.mem_univ, exists_const, exists_and_left, iff_self_and]
    intro hy
    have e (w) : val w (idem {v} * y + idem {v}ᶜ) = 1 := by
      obtain rfl | e := eq_or_ne w v
      · simpa [val_eq, ev_idem] using (hy w).2.2 (.inl rfl)
      · simp [val_eq, ev_idem, e]
    obtain ⟨z, hz⟩ := isUnit_of_val 1 fun w => (e w).trans (by simp)
    have m : z ∈ lvl 0 ∅ := fun w => by simp [hz, e]
    exact ⟨⟨_, mem_inertia.2 ⟨z, m, rfl⟩⟩, by simpa [hz, ev_idem] using (eq (r1 _) m).1 (r2 ⟨_, mem_inertia.2 ⟨z, m, rfl⟩⟩)⟩
  rw [this, (dist_mul h x).biUnion fun u _ => test_mul (test_ball (S.toFinite.subset a) b) _]
  · exact Finset.sum_congr rfl fun u _ => by rw [← r2 u, ← QuotientGroup.mk_mul, out_ball a, mul_comm, mul_smul]
  · refine fun u _ u' _ ne => Set.disjoint_left.2 fun y h h' => ne (Subtype.ext ?_)
    rw [← r2, ← r2, eq (r1 _) (r1 _), ← ((mem _ _).1 h').2.mul]
    convert ((mem _ _).1 h).2 using 1
    rw [mul_comm, mul_assoc, mul_inv_cancel_left₀ (ev_ne _)]

theorem one_mem_ball : 1 ∈ ball n A Q := by simp [ball]

theorem mem_of_unif (a : S.Finite) (ne : S.Nonempty) (H : Subgroup (Af K)ˣ) (h1 : ∀ γ, princ γ ∈ H) (h2 : lvl n S ≤ H) (h3 : ∀ v ∉ S, unif v ∈ H)
    (x : (Af K)ˣ) : x ∈ H := by
  obtain ⟨γ, m⟩ := ArtinSoluble.Z.K.Ad.denseRange_algebraMap.exists_mem_open (test_mul (test_ball (n := n) a Set.finite_empty) x⁻¹).isOpen
    ⟨_, Set.smul_mem_smul_set one_mem_ball⟩
  obtain ⟨v, hv⟩ := ne
  lift γ to Kˣ using Ne.isUnit (by rintro rfl; simpa using ((mem_mul_ball.1 m v).2.1 hv).ne)
  replace m : (x * princ γ).val ∈ ball n S ∅ := Set.mem_inv_smul_set_iff.1 m
  rw [← mul_mem_cancel_right (h1 γ)]
  generalize x * princ γ = z at m
  have off (w) (h : w ∈ (finite_val z).toFinset) : w ∉ S := fun k => (finite_val z).mem_toFinset.1 h ((m w).2.1 k).val
  refine (mul_mem_cancel_right (prod_mem fun w h => zpow_mem (h3 w (off w h)) (log (val w z.val)))).1 (h2 fun v => ⟨?_, fun k => ?_⟩)
  · let F := (val v).toMonoidWithZeroHom.toMonoidHom.comp (Units.coeHom (Af K))
    have e (x) : F x = val v x.val := rfl
    rw [← e, map_mul, map_prod, Finset.prod_eq_single v]
    · rw [map_zpow, e, e, valuation_unif, if_pos rfl, ← exp_zsmul]; simp [WithZero.exp_neg, -WithZero.inv_exp]
    · intro w _ ne; rw [map_zpow, e, valuation_unif, if_neg ne.symm, one_zpow]
    · simp +contextual
  · rw [← val_evalUnits, map_mul, map_prod, Finset.prod_eq_one fun w h => by simp [unif, ne_of_mem_of_not_mem k (off w h)], mul_one]
    exact (m v).2.1 k

theorem exists_residues {P : Set (Pl K)} (a : A.Finite) (na : q ∉ A) (np : q ∉ P) (x : (Af K)ˣ) : ∃ t : 𝓞 K ⧸ q.asIdeal → K, t.Injective ∧
    ∀ y, ∃ j, ∀ i, y - idem Pᶜ * algebraMap K _ (t i) ∈ x • ball n A {q} ↔ y ∈ x • ball n A ∅ ∧ i ≠ j := by
  have res (b c : 𝓞 K) : val q (algebraMap K _ b - algebraMap K _ c) ≤ exp (-1) ↔ Ideal.Quotient.mk q.asIdeal b = Ideal.Quotient.mk _ c := by
    rw [← lt_one_iff, Ideal.Quotient.eq, ← q.valuation_lt_one_iff_mem (K := K), ← map_sub, ArtinSoluble.Z.K.Ad.val_alg]; rfl
  choose r hr using Ideal.Quotient.mk_surjective (I := q.asIdeal)
  choose t ht using fun i => ArtinSoluble.Z.K.Ad.denseRange_algebraMap.exists_mem_open ((test_ball (n := n) (a.insert q) Set.finite_empty).isOpen.preimage
    (f := fun z => x⁻¹ • (idem Pᶜ * z) - idem {q} * algebraMap K _ (r i) + 1) (by fun_prop)) ⟨x • (idem {q} * algebraMap K _ (r i)), by
      simp [mul_smul_comm, ← mul_assoc, idem_mul, np, one_mem_ball]⟩
  obtain ⟨z, hz⟩ : ∃ z : _ → Af K, ∀ i, x⁻¹ • (idem Pᶜ * algebraMap K _ (t i)) = z i := ⟨_, fun _ => rfl⟩
  simp only [Set.mem_preimage, hz] at ht
  have z1 (i) : z i ∈ integralFiniteAdeles₈ K := by
    have : idem {q} ∈ integralFiniteAdeles₈ K := fun w => by rw [val_eq, ev_idem]; split_ifs <;> simp
    simpa using add_mem ((integralFiniteAdeles₈ K).sub_mem (fun v => (ht i v).1) (one_mem _)) (mul_mem this (ArtinSoluble.Z.K.Ad.alg_mem (r i)))
  have z2 (i y) : val q (y - z i) ≤ exp (-1) ↔ val q (y - algebraMap K _ (r i)) ≤ exp (-1) :=
    .symm <| le_congr (by simpa [ev_idem] using lt_one_iff.1 ((ht i q).2.1 (.inl rfl)).lt)
  have z3 (i y) : y - z i ∈ ball n A ∅ ↔ y ∈ ball n A ∅ := .symm <| forall_congr' fun v =>
    and_congr (le_congr (by simpa [val_eq] using z1 i v)) (and_congr (forall_congr' fun m => le_congr (by
      simpa [Near, ev_idem, ne_of_mem_of_not_mem m na] using (ht i v).2.1 (.inr m))) (by simp))
  have b (y) : y ∈ ball n A {q} ↔ y ∈ ball n A ∅ ∧ ¬ val q y ≤ exp (-1) := by
    rw [← lt_one_iff, not_lt]
    exact ⟨fun h => ⟨fun w => ⟨(h w).1, (h w).2.1, by simp⟩, ((h q).2.2 rfl).ge⟩,
      fun ⟨h, k⟩ w => ⟨(h w).1, (h w).2.1, fun (e : w = q) => (h w).1.antisymm (e ▸ k)⟩⟩
  refine ⟨t, fun i j e => ?_, fun y => ?_⟩
  · rw [← hr i, ← hr j, ← res, ← z2, ← hz, ← e, hz, z2, res]
  simp only [Set.mem_smul_set_iff_inv_smul_mem, smul_sub, hz, b, z2, z3]
  generalize x⁻¹ • y = y
  by_cases m : y ∈ ball n A ∅
  · obtain ⟨c, h1, h2⟩ := ArtinSoluble.Z.K.Ad.denseRange_algebraMap.exists_mem_open
      (ArtinSoluble.Z.K.Ad.isOpen_integral_finiteAdeles₂.inter ((isClopen_le q (-1)).2.preimage (continuous_sub_left y))) ⟨y, fun v => (m v).1, by simp⟩
    obtain ⟨c, rfl⟩ := ArtinSoluble.Z.K.Ad.of_alg_mem h1
    refine ⟨Ideal.Quotient.mk _ c, fun i => and_congr .rfl (not_congr (Iff.trans ?_ ((res c (r i)).trans (by rw [hr, eq_comm]))))⟩
    exact le_congr (by simpa [val_eq] using h2)
  · simp [m]

end ArtinAllFields.Zeta.RankOneMeasure
