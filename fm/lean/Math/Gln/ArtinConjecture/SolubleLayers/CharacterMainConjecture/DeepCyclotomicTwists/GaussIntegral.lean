import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.DeepCyclotomicTwists.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.DeepCyclotomicTwists.StationaryPhase
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Galois.LocalClassFieldTheory
namespace ArtinSoluble.C.Deep
open PadicHodge Rec Filter
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]
  {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢] (A : Ab K 𝒢) (z : P.Roots p) (U : Unif p K)

namespace GaussIntegralPhase₂
open IsUltrametricDist

theorem norm_prod_sub {F ι : Type} [NormedField F] [IsUltrametricDist F] (s : Finset ι) {x : ι → F} {r : ℝ} (r1 : r ≤ 1) (h : ∀ i, ‖x i‖ ≤ r) :
    ‖∏ i ∈ s, (1 + x i) - 1 - ∑ i ∈ s, x i‖ ≤ r * r := by
  induction s using Finset.cons_induction with
  | empty => simp [mul_self_nonneg]
  | cons i s _ ih =>
    have a := (norm_mul_le_of_le ((h i).trans r1) ih).trans_eq (one_mul _)
    have b := norm_mul_le_of_le (h i) (norm_sum_le_of_forall_le_of_nonneg (s := s) ((norm_nonneg _).trans (h i)) fun j _ => h j)
    refine le_of_eq_of_le (congrArg _ ?_) ((norm_add_le_max _ _).trans (max_le ih ((norm_add_le_max _ _).trans (max_le a b))))
    rw [Finset.prod_cons, Finset.sum_cons]; ring

theorem dvd_iff (n : ℕ) (x : ℤ_[p]) : (p : ℤ_[p]) ^ n ∣ x ↔ ‖(x : ℚ_[p])‖ ≤ ((p : ℝ) ^ n)⁻¹ := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow]; simp

theorem exists_phase {m s : ℕ} (s0 : 0 < s) (le : s ≤ m) {c} (h : HasCond (p := p) (m + s) c) : ∃ κ : ℚ_[p], ‖κ‖ = p ^ (m + s) ∧
    ∀ (u : ℤ_[p]ˣ) (t : ℤ_[p]), (p : ℤ_[p]) ^ m ∣ t → (p : ℤ_[p]) ^ (m + s) ∣ u - 1 - t → c u = z.e (.ofAdd (κ * t)) := by
  have p0 : (p : ℚ_[p]) ≠ 0 := NeZero.ne _
  have pm : (p : ℤ_[p]) ∣ p ^ m := dvd_pow_self _ (by omega)
  have pn : (p : ℤ_[p]) ∣ p ^ (m + s) := dvd_pow_self _ (by omega)
  obtain ⟨g, hg⟩ := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ (not_isUnit_of_not_isUnit_dvd PadicInt.p_nonunit pm.neg_right)
  have pow (j : ℕ) : (p : ℤ_[p]) ^ (m + s) ∣ (g ^ j).1 - 1 - p ^ m * j := (pow_dvd_pow _ (show _ ≤ m * 2 by omega)).trans (by
    simpa [hg, pow_mul, sub_right_comm] using sq_dvd_add_pow_sub_sub ((p : ℤ_[p]) ^ m) 1 j)
  have prim {ζ : (Qp p)ˣ} (h : ∀ j : ℕ, ζ ^ j = 1 ↔ (p : ℤ_[p]) ^ s ∣ j) : IsPrimitiveRoot ζ.1 (p ^ s) := IsPrimitiveRoot.coe_units_iff.2
    ⟨by simp [h], fun j e => by exact_mod_cast (PadicInt.pow_p_dvd_int_iff (p := p) s j).1 (by simpa [h] using e)⟩
  have a := prim (ζ := c g) fun j => by
    rw [← map_pow, h _ ((dvd_iff_dvd_of_dvd_sub (pn.trans (pow j))).2 (pm.mul_right _)), dvd_iff_dvd_of_dvd_sub (pow j), pow_add,
      mul_dvd_mul_iff_left (NeZero.ne _)]
  have b := prim (ζ := z.e (.ofAdd ((p : ℚ_[p]) ^ s)⁻¹)) fun j => by
    rw [← map_pow, ← ofAdd_nsmul, z.ker, dvd_iff, nsmul_eq_mul, ← div_eq_mul_inv, norm_div, div_le_one (norm_pos_iff.2 (NeZero.ne _))]; simp
  obtain ⟨i, -, cop, e⟩ := b.isPrimitiveRoot_iff.1 a
  refine ⟨i / p ^ (m + s), by simp [Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_pow_right_iff s0 _ _).1 cop).symm, -Padic.norm_p_pow], ?_⟩
  rintro u _ ⟨t, rfl⟩ ⟨w, q⟩
  obtain ⟨j, x, d⟩ : ∃ j : ℕ, (p : ℤ_[p]) ^ s ∣ t - j := ⟨_, Ideal.mem_span_singleton.1 (t.appr_spec s)⟩
  obtain rfl := eq_add_of_sub_eq d
  obtain ⟨y, q'⟩ := pow j
  have : (p : ℤ_[p]) ^ (m + s) ∣ (u * (g ^ j)⁻¹).1 - 1 := (Units.dvd_mul_right (u := g ^ j)).1 ⟨w - y + x, by
    rw [sub_one_mul, Units.val_mul, Units.inv_mul_cancel_right]; linear_combination q - q'⟩
  rw [← h _ (pn.trans this), map_mul_inv, mul_inv_eq_one] at this
  rw [← Units.val_pow_eq_pow_val, Units.val_inj] at e
  rw [this, map_pow, ← e, ← pow_mul, ← map_pow, ← ofAdd_nsmul, eq_comm, ← div_eq_one, ← map_div, ← ofAdd_sub, z.ker]
  refine le_of_eq_of_le (congrArg _ (?_ : _ = ((i * x : ℤ_[p]) : ℚ_[p]))) (i * x).2
  rw [nsmul_eq_mul, pow_add]; push_cast; field_simp; ring

theorem cyc_phase {m s : ℕ} (s0 : 0 < s) (le : s ≤ m) {θ : Rec.Char p 𝒢} {μ} (h : IsCyc K.fixingSubgroup (m + s) μ)
    (e : ∀ g : K.fixingSubgroup, μ g = θ (A.gal g)) :
    ∃ κ : K, ‖κ‖ = p ^ (m + s) ∧ ∀ x : K, ‖x‖ ≤ ((p : ℝ) ^ m)⁻¹ → θ.on A.art (1 + x) = psi z (κ * x) := by
  obtain ⟨c, cond, hc⟩ := h.cyc
  obtain ⟨κ, n, H⟩ := exists_phase z s0 le cond
  refine ⟨algebraMap _ _ κ, (norm_algebraMap' _ _).trans n, fun x l => ?_⟩
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Nat.Prime.one_lt Fact.out)
  have lt := inv_lt_one_of_one_lt₀ (one_lt_pow₀ p1 (s0.trans_le le).ne')
  have n1 : ‖1 + x‖ = 1 := by rw [norm_add_eq_max_of_norm_ne_norm (norm_one.trans_ne (l.trans_lt lt).ne'), norm_one, max_eq_left (l.trans lt.le)]
  obtain ⟨a, ha⟩ := (norm_ne_zero_iff.1 (n1.trans_ne one_ne_zero)).isUnit
  rw [← ha] at n1 ⊢
  have X : Model K := Classical.ofNonempty
  obtain ⟨g, r⟩ : ∃ g, (g, a) ∈ X.R := X.surj a
  have N := A.epsArtin Classical.ofNonempty a 0 (n1.trans (zpow_zero _).symm)
  rw [ClassFieldTheory₂.on_unit, A.art_eq_gal_of_mem_R X r] at N ⊢
  rw [A.eps_gal] at N
  replace N : algebraMap ℚ_[p] ℂ_[p] (cyclotomicCharacter (Qp p) p g.1.toRingEquiv).1 = ∏ τ : Emb p K, (1 + τ x) :=
    N.trans (by simp [algChar, ha])
  have T := trace_eq_sum_embeddings ℂ_[p] (K := ℚ_[p]) (x := x)
  have tr : ‖Algebra.trace ℚ_[p] K x‖ ≤ ((p : ℝ) ^ m)⁻¹ := by
    rw [← norm_algebraMap' ℂ_[p], T]; exact norm_sum_le_of_forall_le_of_nonneg (by positivity) fun τ _ => (Rec.norm_emb τ x).trans_le l
  rw [← e, hc g g.2 (X.deg_iff.2 ⟨a, n1, r⟩), H _ ⟨_, tr.trans lt.le⟩ ((dvd_iff _ _).2 tr), psi, ← Algebra.smul_def, map_smul]
  · rfl
  refine (dvd_iff _ _).2 (?_ : ‖((cyclotomicCharacter (Qp p) p g.1.toRingEquiv).1 : ℚ_[p]) - 1 - Algebra.trace ℚ_[p] K x‖ ≤ _)
  rw [← norm_algebraMap' ℂ_[p], map_sub, map_sub, N, T, map_one]
  refine (norm_prod_sub _ lt.le fun τ => (Rec.norm_emb τ x).trans_le l).trans ?_
  rw [← mul_inv, ← pow_add]; gcongr; exact p1.le

end GaussIntegralPhase₂

theorem norm_invGamma {δ : Rec.Char p 𝒢} {k : Emb p K → ℤ} (hk : HasIntegerWeights (δ.on A.art) k) :
    ∀ᶠ n in atTop, ∀ (θ : Rec.Char p 𝒢) μ, IsCyc K.fixingSubgroup n μ → (∀ g : K.fixingSubgroup, μ g = θ (A.gal g)) →
      ‖invGamma z U (smooth (Rec.Char.on (δ * θ) A.art) k)‖ = rootDisc p K * ∏ τ, size p n (k τ) := by
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Nat.Prime.one_lt Fact.out)
  let d : K →*₀ ℂ_[p] := ⟨⟨smooth (δ.on A.art) k, by simp [smooth]⟩, by simp [smooth, algChar], fun a b => by
    simp [smooth, algChar, mul_zpow, Finset.prod_mul_distrib, div_mul_div_comm]⟩
  obtain ⟨ε, ε0, ε1, one⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ u : K, ‖u - 1‖ < ε → d u = 1 := by
    obtain ⟨ε, pos, h⟩ := Metric.eventually_nhds_iff.1 (hk.and (eventually_ne_nhds one_ne_zero))
    refine ⟨min ε 1, by positivity, min_le_right _ _, fun u l => ?_⟩
    obtain ⟨e, ne⟩ := h ((dist_eq_norm _ _).trans_lt (lt_min_iff.1 l).1)
    exact (congrArg (_ / ·) e.symm).trans (div_self ((map_ne_zero _).2 ne))
  obtain ⟨x₀, hx⟩ : ∃ x : K, psi z x ≠ 1 := (Algebra.trace_surjective ℚ_[p] K (p : ℚ_[p])⁻¹).imp fun x e h => by
    simpa [e, p1.not_ge, -Nat.cast_le_one] using (z.ker _).1 (Units.ext (UniformSpace.Completion.coe_injective _ h))
  have top := tendsto_pow_atTop_atTop_of_one_lt p1
  obtain ⟨s, s0, big⟩ := ((eventually_gt_atTop 0).and ((top.const_mul_atTop ε0).eventually_ge_atTop ‖x₀‖)).exists
  rw [← map_add_atTop_eq_nat s, eventually_map]
  filter_upwards [eventually_ge_atTop s, top.inv_tendsto_atTop.eventually_lt_const ε0] with m le lt θ μ h e
  obtain ⟨κ, n, ph⟩ := GaussIntegralPhase₂.cyc_phase A z s0 le h e
  have k1 : 1 < ‖κ‖ := n ▸ one_lt_pow₀ p1 (by omega)
  have k0 := norm_pos_iff.1 (one_pos.trans k1)
  have a : GaussIntegralPhase₂.Has z ((p : ℝ) ^ m)⁻¹ ε κ (θ.on A.art) := ⟨by positivity, lt.trans_le ε1, ε1, fun w l => ⟨x₀ / w, by
    rw [norm_div]; refine (div_le_div₀ (by positivity) big (by positivity) l).trans_eq ?_; rw [n, pow_add]; field_simp,
    by rwa [mul_div_cancel₀ _ (norm_pos_iff.1 (lt_of_lt_of_le (by positivity) l))]⟩, ph⟩
  have b : GaussIntegralPhase₂.Has z ((p : ℝ) ^ m)⁻¹ ε κ (d * θ.on A.art) := ⟨a.1, a.2, a.3, a.4, fun x l =>
    (congrArg₂ (· * ·) (one _ (by rw [add_sub_cancel_left]; exact l.trans_lt lt)) (ph x l)).trans (one_mul _)⟩
  obtain ⟨t, fin⟩ := h.finite
  have G := a.norm k0 (n := t + (m + s)) (fun x ne => by
    obtain ⟨x, rfl⟩ := ne.isUnit
    obtain ⟨g, q⟩ := A.gal_surj (A.art x)
    rw [ClassFieldTheory₂.on_unit, ← q, ← e, ← map_pow, ← Units.val_pow_eq_pow_val, pow_add, pow_mul, fin g g.2, one_pow, Units.val_one, map_one]) (by
    rw [norm_mul, norm_pow, n, ← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap', Padic.norm_p, inv_pow]
    exact inv_mul_le_one_of_le₀ (pow_le_pow_right₀ p1.le (by omega)) (by positivity))
  have : smooth (Rec.Char.on (δ * θ) A.art) k = ⇑(d * θ.on A.art) := funext fun x => by
    show _ / _ = δ.on A.art x / _ * θ.on A.art x
    obtain rfl | ⟨x, rfl⟩ := GroupWithZero.eq_zero_or_unit x
    · simp
    · simp only [ClassFieldTheory₂.on_unit, div_mul_eq_mul_div, ← map_mul]; rfl
  have u (χ : Rec.Char p 𝒢) : ‖χ.on A.art κ‖ = 1 :=
    (congrArg norm (ClassFieldTheory₂.on_unit χ A.art (.mk0 κ k0))).trans ((P.norm_toCp_eq _).trans (P.Log.norm_char χ _))
  rw [this, b.invGamma k1, b.congr a fun u l => (congrArg (· * _) (one u l)).trans (one_mul _), norm_mul]
  rw [← Real.sq_sqrt p.cast_nonneg, pow_right_comm] at n
  have r0 := rootDisc_pos (p := p) (K := K)
  rw [n, pow_right_comm, ← mul_pow, sq_eq_sq₀ (norm_nonneg _) (by positivity), ← card_emb, ← Finset.card_univ, ← Finset.prod_const] at G
  rw [G, show (d * θ.on A.art) κ = δ.on A.art κ / algChar k κ * θ.on A.art κ from rfl, norm_mul, norm_div, u, u, mul_one, one_div, algChar,
    norm_prod, ← mul_assoc, mul_comm, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine congrArg _ (Finset.prod_congr rfl fun τ _ => ?_)
  rw [norm_zpow, Rec.norm_emb, n, size]
  simp only [← zpow_natCast, ← zpow_mul, ← zpow_neg]
  rw [← zpow_add₀ (by positivity)]; congr 1; ring

end ArtinSoluble.C.Deep
