import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.Main
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Logarithm
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.Basic

noncomputable section
open PadicHodge Filter Topology
namespace ArtinSoluble.C.Rec.Kummer
open P PadicInt
variable {p : ℕ} [hp : Fact p.Prime] {ι G : Type} [Fintype ι] [DecidableEq ι]

theorem exists_minor (F : G → ι → ℤ_[p]) (B : ℝ)
    (h : ∀ (m : ℕ) (S : Type) (a : S → ι → ZMod (p ^ m)), a.Injective → (∀ s g, ∑ i, a s i * toZModPow m (F g i) = 0) → Nat.card S ≤ B) :
    ∃ g : ι → G, 1 ≤ B * ‖(Matrix.of fun j => F (g j)).det‖ := by
  classical
  let L := Submodule.span ℤ_[p] (Set.range F)
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis ι ℤ_[p] (ι → ℤ_[p]), ∀ i, ∃ d : ℤ_[p], d • b i ∈ L ∧ ∀ g, d ∣ b.repr (F g) i := by
    obtain ⟨n, s⟩ := L.smithNormalForm (Pi.basisFun _ ι)
    refine ⟨s.bM, fun i => ?_⟩
    by_cases m : i ∈ Set.range s.f
    · obtain ⟨j, rfl⟩ := m
      refine ⟨s.a j, s.snf j ▸ (s.bN j).2, fun g => ?_⟩
      rw [s.repr_apply_embedding_eq_repr_smul ⟨F g, Submodule.subset_span ⟨g, rfl⟩⟩, map_smul]; exact dvd_mul_right _ _
    · exact ⟨0, by simp, fun g => by rw [s.repr_eq_zero_of_notMem_range ⟨F g, Submodule.subset_span ⟨g, rfl⟩⟩ m]⟩
  choose d mem dv using hb
  have key : ∀ e : ι → ℕ, (∀ i, (p : ℤ_[p]) ^ e i ∣ d i) → (p : ℝ) ^ ∑ i, e i ≤ B := fun e he => by
    obtain ⟨m, hm⟩ := Finite.exists_le e
    choose k hk using fun i => Nat.exists_eq_add_of_le (hm i)
    have : ∀ c : ∀ i, Fin (p ^ e i), ∃ a : ι → ZMod (p ^ m), ∀ x : ι → ℤ_[p],
        ∑ i, a i * toZModPow m (x i) = ∑ j, toZModPow m (((c j * p ^ k j : ℕ) : ℤ_[p]) * b.repr x j) := fun c => by
      obtain ⟨l, hl⟩ : ∃ l : (ι → ℤ_[p]) →ₗ[ℤ_[p]] ℤ_[p], ∀ x, l x = ∑ j, ((c j * p ^ k j : ℕ) : ℤ_[p]) * b.repr x j :=
        ⟨∑ j, ((c j * p ^ k j : ℕ) : ℤ_[p]) • b.coord j, by simp⟩
      refine ⟨fun i => toZModPow m (l fun j => if i = j then 1 else 0), fun x => ?_⟩
      rw [← map_sum, ← hl, l.pi_apply_eq_sum_univ x]; simp only [map_sum, smul_eq_mul, map_mul, mul_comm]
    choose a ha using this
    simpa [Finset.prod_pow_eq_pow_sum] using h m _ a (fun c c' E => funext fun j => by
      have := (ha c (b j)).symm.trans (E ▸ ha c' (b j))
      simp only [b.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero, apply_ite (toZModPow m), map_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, map_natCast, ZMod.natCast_eq_natCast_iff] at this
      rw [hk j, pow_add] at this
      exact Fin.ext ((this.mul_right_cancel' (NeZero.ne _)).eq_of_lt_of_lt (c j).2 (c' j).2)) fun c g =>
      (ha c _).trans <| Finset.sum_eq_zero fun j _ => by
        obtain ⟨x, hx⟩ := (he j).trans (dv j g)
        rw [← RingHom.mem_ker, ker_toZModPow, Ideal.mem_span_singleton, hx, hk j]
        exact ⟨(c j : ℕ) * x, by push_cast; ring⟩
  have p1 : (1 : ℝ) < p := mod_cast hp.1.one_lt
  have d0 : ∀ i, d i ≠ 0 := fun i z => (pow_unbounded_of_one_lt B p1).elim fun n l => l.not_ge <| by
    simpa using key (Pi.single i n) fun j => by by_cases e : j = i <;> simp [e, z]
  have le := key (fun i => (d i).valuation) fun i => Dvd.intro_left _ (unitCoeff_spec (d0 i)).symm
  have B0 : 0 < B := lt_of_lt_of_le (by positivity) le
  have : 1 ≤ B * ‖(Pi.basisFun ℤ_[p] ι).det fun i => d i • b i‖ := by
    rw [AlternatingMap.map_smul_univ, smul_eq_mul, norm_mul, isUnit_iff.1 ((Pi.basisFun _ ι).isUnit_det b), mul_one, norm_prod]
    simp only [fun i => norm_eq_zpow_neg_valuation (d0 i), zpow_neg, zpow_natCast, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
    exact (one_le_div (by positivity)).2 le
  choose c hc using fun i => Finsupp.mem_span_range_iff_exists_finsupp.1 (mem i)
  contrapose! this
  simp only [← lt_div_iff₀' B0, ← hc, Finsupp.sum] at this ⊢
  rw [Pi.basisFun_det, ← AlternatingMap.coe_multilinearMap, MultilinearMap.map_sum_finset]
  refine Finset.sum_induction _ (fun x : ℤ_[p] => ‖x‖ < 1 / B) (fun a b x y => (nonarchimedean a b).trans_lt (max_lt x y))
    (by simpa using B0) fun g _ => ?_
  rw [MultilinearMap.map_smul_univ]
  exact (Phase.nmul (PadicInt.norm_le_one _) le_rfl).trans_lt (this g)

variable (z : Roots p) {H : Subgroup (Γ p)} {n : ℕ} {a b : ℤ_[p]} {x y : Qp p}

def E (n : ℕ) : AddChar ℤ_[p] (Qp p) where
  toFun a := z.e (.ofAdd ((a : ℚ_[p]) / p ^ n))
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by simp [add_div]

theorem E_nat (k : ℕ) : E z n k = z.ζ n ^ k := by rw [← nsmul_one, AddChar.map_nsmul_eq_pow]; rfl

theorem E_eq_one : E z n a = 1 ↔ toZModPow n a = 0 := by
  rw [← RingHom.mem_ker, ker_toZModPow, ← norm_le_pow_iff_mem_span_pow]
  refine Units.val_eq_one.trans ((z.ker _).trans ?_)
  rw [norm_div, div_le_one (norm_pos_iff.2 (pow_ne_zero _ (NeZero.ne _))), Padic.norm_p_pow]; rfl

theorem E_eq : E z n a = z.ζ n ^ (toZModPow n a).val := by
  rw [← E_nat]; exact eq_of_div_eq_one (by rw [← AddChar.map_sub_eq_div, E_eq_one, map_sub, map_natCast]; simp)

theorem E_succ : E z (n + 1) a ^ p = E z n a := by
  have : (p : ℚ_[p]) ≠ 0 := NeZero.ne _
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
  exact congrArg (fun x : ℚ_[p] => (z.e (.ofAdd x) : Qp p)) (by push_cast; field_simp; ring)

theorem prim (n : ℕ) : IsPrimitiveRoot (z.ζ n) (p ^ n) := by
  constructor <;> simp only [← E_nat, E_eq_one, map_natCast, ZMod.natCast_eq_zero_iff, dvd_refl, imp_self, implies_true]

theorem ζ_zero : z.ζ 0 = 1 := by simpa using prim z 0

def cyc (g : Γ p) : ℤ_[p] := cyclotomicCharacter (Qp p) p g.toRingEquiv

theorem gal_E (g : Γ p) : g (E z n a) = E z n (cyc g * a) := by
  rw [E_eq, map_pow, show g (z.ζ n) = _ from cyclotomicCharacter.spec p g.toRingEquiv _ (prim z n).1, ← pow_mul, ← E_nat, E_eq, E_eq,
    map_natCast]
  simp [cyc]

structure IsKummerCocycle₂ (H : Subgroup (Γ p)) (r : ℕ → Qp p) (κ : Γ p → ℤ_[p]) : Prop where
  root : ∀ n, r (n + 1) ^ p = r n
  near : ‖r 0 - 1‖ < ‖(p : Qp p)‖
  gal : ∀ g ∈ H, ∀ n, g (r n) = E z n (κ g) * r n

theorem isKummerCocycle_rootOfUnity : IsKummerCocycle₂ z H z.ζ (cyc · - 1) := ⟨fun _ => E_succ (a := 1) z, by simpa [ζ_zero] using hp.1.ne_zero, fun g _ n =>
  (gal_E (a := 1) z g).trans (Eq.trans (by simp) ((E z n).map_add_eq_mul _ 1))⟩

theorem root_pow {r : ℕ → Qp p} (h : ∀ n, r (n + 1) ^ p = r n) (n : ℕ) : r n ^ p ^ n = r 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_mul, h, ih]

theorem norm_padicLog_sub (hy : ‖y‖ = 1) (h : ‖x - y‖ < ‖(p : Qp p)‖) : ‖padicLogarithm x - padicLogarithm y‖ = ‖x - y‖ := by
  have e : ‖x / y - 1‖ = ‖x - y‖ := by rw [div_sub_one (norm_pos_iff.1 (hy ▸ one_pos)), norm_div, hy, div_one]
  rw [← padicLogarithm_div ((Phase.neq (hy ▸ h.trans Log.norm_p_lt)).trans hy) hy, norm_padicLogarithm (e ▸ h), e]

theorem eventually_exists_isKummerCocycle {l : Qp p} (hl : ∀ g ∈ H, g l = l) : ∀ᶠ N : ℕ in atTop, ∃ r κ, IsKummerCocycle₂ z H r κ ∧ padicLogarithm (r 0) = p ^ N * l := by
  obtain ⟨x, hx, rfl⟩ := exists_padicLogarithm_eq₂ l
  have x1 := Log.norm_eq_one hx
  have q1 := max_lt hx (Log.norm_p_lt (p := p))
  have : ∀ N, ‖x ^ p ^ N - 1‖ ≤ max ‖x - 1‖ ‖(p : Qp p)‖ ^ N := fun N => by
    induction N with
    | zero => simpa using hx.le
    | succ N ih =>
      have l : ‖x ^ p ^ N - 1‖ ≤ ‖x - 1‖ := by simpa using Phase.norm_pow_sub_pow_le₂ x1.le norm_one.le (p ^ N)
      have := Phase.norm_pow_p_sub hp.1 (Phase.npow x1.le (p ^ N)) norm_one.le le_sup_right
        (le_sup_of_le_left ((pow_le_of_le_one (norm_nonneg _) (l.trans hx.le) (Nat.sub_ne_zero_of_lt hp.1.one_lt)).trans l))
      rw [one_pow, ← pow_mul] at this
      exact this.trans (by rw [pow_succ']; gcongr)
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) q1).eventually_lt_const (Log.norm_p_pos (p := p))] with N h
  have near := (this N).trans_lt h
  have lg : padicLogarithm (x ^ p ^ N) = p ^ N * padicLogarithm x := by simp [plog_pow x1]
  choose f hf using fun y : Qp p => IsAlgClosed.exists_pow_nat_eq y hp.1.pos
  obtain ⟨r, e, hr⟩ : ∃ r : ℕ → Qp p, r 0 = x ^ p ^ N ∧ ∀ n, r (n + 1) ^ p = r n :=
    ⟨fun n => f^[n] (x ^ p ^ N), rfl, fun n => by simp only [Function.iterate_succ_apply', hf]⟩
  rw [← e] at near lg
  have v1 := Log.norm_eq_one (near.trans Log.norm_p_lt)
  have r0 : ∀ n, r n ≠ 0 := fun n h => by rw [← root_pow hr n, h, zero_pow (NeZero.ne _)] at v1; simp at v1
  have : ∀ g ∈ H, ∃ a, ∀ n, g (r n) = E z n a * r n := fun g hg => by
    have n' : ‖g (r 0) - 1‖ = ‖r 0 - 1‖ := by rw [← map_one g, ← map_sub, map_one]; exact (spectralNorm_eq_of_equiv g _).symm
    have fix := norm_padicLog_sub v1 ((Phase.norm_sub_le_trans_ultrametric₂ n'.le (norm_sub_rev _ _).le).trans_lt near)
    rw [padicLogarithm_galois v1, lg, map_mul, hl g hg, map_pow, map_natCast, sub_self, norm_zero, eq_comm, norm_sub_eq_zero_iff] at fix
    refine Set.nonempty_iInter.1 (IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => {a | g (r n) = E z n a * r n}) (fun n a (h : _ = _) => ?_) (fun n => ?_) (IsClosed.isCompact ?_) fun n => ?_)
    · show _ = _
      rw [← hr, map_pow, h, mul_pow, E_succ]
    · obtain ⟨k, -, h⟩ := (prim z n).eq_pow_of_pow_eq_one (ξ := g (r n) / r n) (by rw [div_pow, ← map_pow, root_pow hr, fix, div_self (r0 0)])
      exact ⟨k, show _ = _ by rw [E_nat, h, div_mul_cancel₀ _ (r0 n)]⟩
    all_goals exact isClosed_eq continuous_const (.mul (Units.continuous_val.comp (z.e.continuous.comp
      (continuous_ofAdd.comp (continuous_subtype_val.div_const _)))) continuous_const)
  choose! κ hκ using this
  exact ⟨r, κ, ⟨hr, near, hκ⟩, lg⟩

variable {z} in
theorem IsKummerCocycle₂.prod {r : ι → ℕ → Qp p} {κ : ι → Γ p → ℤ_[p]} (h : ∀ i, IsKummerCocycle₂ z H (r i) (κ i)) (m : ℕ) (a : ι → ℕ) (s : Finset ι) :
    ‖∏ i ∈ s, r i m ^ a i - 1‖ < 1 ∧ p ^ m * padicLogarithm (∏ i ∈ s, r i m ^ a i) = ∑ i ∈ s, a i * padicLogarithm (r i 0) ∧
      ∀ g ∈ H, g (∏ i ∈ s, r i m ^ a i) = E z m (∑ i ∈ s, a i * κ i g) * ∏ i ∈ s, r i m ^ a i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s n ih =>
    have l : ‖r i m - 1‖ < 1 := Log.near_of_pow (k := m) (by rw [root_pow (h i).root]; exact (h i).near.trans Log.norm_p_lt)
    have u := Log.norm_eq_one l
    simp only [Finset.prod_insert n, Finset.sum_insert n]
    refine ⟨?_, ?_, fun g hg => ?_⟩
    · simpa using (Phase.norm_mul_sub_mul_le (Phase.npow u.le (a i)) norm_one.le
        (le_sup_of_le_left (Phase.norm_pow_sub_pow_le₂ u.le norm_one.le (a i))) le_sup_right).trans_lt (max_lt l ih.1)
    · rw [padicLogarithm_mul₂ (by simp [u]) (Log.norm_eq_one ih.1), ← ih.2.1, ← root_pow (h i).root m, plog_pow u, plog_pow u]; push_cast; ring
    · rw [map_mul, ih.2.2 g hg, map_pow, (h i).gal g hg, AddChar.map_add_eq_mul, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]; ring

variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]

theorem exists_det (U : Unif p K) (b : Module.Basis (Fin n) ℚ_[p] K) (hb : ∀ a : K, ‖a‖ ≤ 1 ↔ ∀ i, ‖b.repr a i‖ ≤ 1) {N : ℕ} (hN : 1 < N)
    {r : Fin n → ℕ → Qp p} {κ : Fin n → Γ p → ℤ_[p]} (h : ∀ i, IsKummerCocycle₂ z K.fixingSubgroup (r i) (κ i)) (lg : ∀ i, padicLogarithm (r i 0) = p ^ N * b i) :
    ∃ g : Fin (n + 1) → K.fixingSubgroup,
      1 ≤ ((p : ℝ) ^ N) ^ n / p ^ U.f * ‖(Matrix.of fun j => Matrix.vecCons (cyc (g j).1 - 1) (κ · (g j))).det‖ := by
  refine exists_minor (fun g : K.fixingSubgroup => Matrix.vecCons (cyc g.1 - 1) (κ · g)) _ fun m S a inj perp => ?_
  have P := fun s => IsKummerCocycle₂.prod (r := Matrix.vecCons z.ζ r) (κ := fun i g => Matrix.vecCons (cyc g - 1) (κ · g) i)
    (Fin.cases (isKummerCocycle_rootOfUnity z) h) m (fun i => (a s i).val) .univ
  have : ∀ s, ∃ x : K, (x : Qp p) = ∏ i, Matrix.vecCons z.ζ r i m ^ (a s i).val := fun s =>
    ⟨⟨_, (InfiniteGalois.fixedField_fixingSubgroup K).le fun g => ((P s).2.2 g g.2).trans (by
      rw [(E_eq_one z).2, one_mul]; simpa only [map_sum, map_mul, map_natCast, ZMod.natCast_zmod_val] using perp s g)⟩, rfl⟩
  choose x hx using this
  simp only [← hx] at P
  let co := fun c : Fin n → ℤ_[p] => ∑ i, (c i : ℚ_[p]) • b i
  have p0 : (p : ℚ_[p]) ≠ 0 := NeZero.ne _
  have cg : ∀ k c c', ‖co c - co c'‖ ≤ ‖(p : Qp p)‖ ^ k ↔ ∀ i, toZModPow k (c i) = toZModPow k (c' i) := fun k c c' => by
    have := hb (((p : ℚ_[p]) ^ k)⁻¹ • (co c - co c'))
    simp only [map_smul, Finsupp.smul_apply, norm_smul, norm_inv, inv_mul_le_one₀ (norm_pos_iff.2 (pow_ne_zero k p0)), map_sub,
      Finsupp.sub_apply, co, b.repr_sum_self] at this
    rw [← map_natCast (algebraMap ℚ_[p] (Qp p)), norm_algebraMap', ← norm_pow]
    refine this.trans (forall_congr' fun i => ?_)
    rw [← RingHom.sub_mem_ker_iff, ker_toZModPow, ← norm_le_pow_iff_mem_span_pow, Padic.norm_p_pow]; rfl
  have t1 : ∀ t : {t : K // t ^ p ^ U.f = t}, ‖t.1‖ ≤ 1 := fun t => not_lt.1 fun l =>
    (lt_self_pow₀ l (Nat.one_lt_pow U.f_pos.ne' hp.1.one_lt)).ne (by rw [← norm_pow, t.2])
  have : ∀ w : S × {t : K // t ^ p ^ U.f = t}, ∃ c, co c = x w.1 + w.2.1 := fun w =>
    ⟨fun i => ⟨_, (hb (x w.1 + w.2.1)).1 (Phase.norm_add_le_of_le_ultrametric₄ (V := Qp p) (Log.norm_eq_one (P _).1).le (t1 _)) i⟩, b.sum_repr _⟩
  choose c hc using this
  have lt : ‖(p : Qp p)‖ ^ N < ‖(p : Qp p)‖ := pow_lt_self_of_lt_one₀ Log.norm_p_pos Log.norm_p_lt hN
  suffices Function.Injective fun w i => toZModPow N (c w i) by
    have := Nat.card_le_card_of_injective _ this
    rw [Nat.card_prod, U.card_digits, Nat.card_fun, Nat.card_zmod, Nat.card_fin] at this
    rw [le_div_iff₀ (pow_pos Phase.pR0 _)]; exact_mod_cast this
  rintro ⟨s, t⟩ ⟨s', t'⟩ e
  have l := (cg N _ _).2 (congrFun e)
  rw [hc, hc] at l
  change ‖(x s + t.1 - (x s' + t'.1) : Qp p)‖ ≤ _ at l
  obtain rfl : t = t' := Subtype.ext <| (U.existsUnique_digit (t1 t)).unique ⟨t.2, by simp⟩ ⟨t'.2, by
    have sb : ∀ {x y : Qp p}, ‖x‖ < 1 → ‖y‖ < 1 → ‖x - y‖ < 1 := fun a b => (Phase.norm_sub_le_of_le_ultrametric₂ le_sup_left le_sup_right).trans_lt (max_lt a b)
    show ‖(t.1 - t'.1 : Qp p)‖ < 1
    convert sb (l.trans_lt (lt.trans Log.norm_p_lt)) (sb (P s).1 (P s').1) using 2; ring⟩
  rw [add_sub_add_right_eq_sub] at l
  have iso := norm_padicLog_sub (Log.norm_eq_one (P s').1) (l.trans_lt lt)
  have L : ∀ s, p ^ m * padicLogarithm (x s : Qp p) = p ^ N * (co fun i => (a s i.succ).val : Qp p) := fun s => by
    rw [(P s).2.1, Fin.sum_univ_succ]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, ζ_zero, padicLogarithm_one₂, mul_zero, zero_add, lg, co, coe_natCast,
      Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
    push_cast
    simp only [Finset.mul_sum, mul_left_comm]
  have eq : ∀ i : Fin n, a s i.succ = a s' i.succ := by
    simpa only [map_natCast, ZMod.natCast_zmod_val] using (cg m (fun i => (a s i.succ).val) fun i => (a s' i.succ).val).1 <| by
      have := congrArg norm (congrArg₂ (· - ·) (L s) (L s'))
      simp only [← mul_sub, norm_mul, norm_pow, iso] at this
      exact le_of_mul_le_mul_left (this.ge.trans (by rw [mul_comm]; gcongr)) (pow_pos Log.norm_p_pos N)
  rw [mul_left_cancel₀ (pow_ne_zero m (NeZero.ne (p : Qp p))) ((L s).trans (Eq.trans (by simp only [eq]) (L s').symm)),
    sub_self, norm_zero, eq_comm, norm_sub_eq_zero_iff] at iso
  have ne : (x s : Qp p) ≠ 0 := norm_pos_iff.1 (Log.norm_eq_one (P s).1 ▸ one_pos)
  simp only [hx, Fin.prod_univ_succ, eq] at iso ne
  rw [inj (a₁ := s) (a₂ := s') (funext (Fin.cases (ZMod.val_injective _
    ((prim z m).pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (mul_right_cancel₀ (right_ne_zero_of_mul ne) iso))) eq))]

end ArtinSoluble.C.Rec.Kummer
