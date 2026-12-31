import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SenTheory.Lemmas.Part18
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Statements.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Charts.Derivation

noncomputable section
namespace ProPGrothendieck.SO.G
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles Filter Topology Polynomial
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂ PlaceLiesInLocalDisc)
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t : X.Ω} {B : Set (Qb p)} {c : AnnulusChart X}
section
variable (hp : p ≠ 2) (ht : Transcendental (Qb p) t) {J : Subgroup X.Au} (le : J ≤ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) (M : CompletedChartRing c) {z r : Qb p} (e : t = X.c z + X.c r * c.τ 0) (ϖ0 : c.ϖ = 0) (yP : c.Y ⊆ X.PP t Bᶜ) {S : Set X.ValuationRings} (SP : S ⊆ X.PP t Bᶜ)
  {K : Subgroup X.Au} (g : AutomorphismCondition X (· ∈ K)) (un : ∀ V ∈ X.PP t Bᶜ, ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • V = V → s ∈ K)
  (an : ∀ a, (∀ g ∈ K, g a = a) → (∀ U ∈ X.PP t Bᶜ, a ∈ U) → ∃ A, ∀ (Z : c.Y), ∀ g ∈ J, ∀ U ∈ S, Z.1 = g • U → M.e Z A = X.ev U a)
include hp ht le e ϖ0 yP SP g un an
theorem u1_f1 (KJ : K ≤ J) {γ} (j : γ ∈ J) (n : γ ∉ K) : ∃ φ, ∀ (Z : c.Y), ∀ k ∈ K, ∀ U ∈ S, (Z.1 = k • U → M.e Z φ = 1) ∧ (Z.1 = (γ * k) • U → M.e Z φ = 0) := by
  let R : Subring X.Ω := ⨅ V ∈ X.PP t Bᶜ, V.toSubring ⊓ ⨅ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), ⨅ _ : s • V = V, (s : X.Ω →+* X.Ω).eqLocus (.id _)
  have mR : ∀ f, f ∈ R ↔ ∀ V ∈ X.PP t Bᶜ, f ∈ V ∧ ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • V = V → s f = f := fun f => by simp only [R, Subring.mem_iInf, Subring.mem_inf]; rfl
  clear_value R
  have rb : ∀ f : R, f.1 ∈ c.Rb := fun f => ⟨fun Z u s a i => ((mR f).1 f.2 Z (yP (Y0_subset_Y u))).2 s (fixer_insert_eq_of_affine_parameter (scale_ne_zero_of_transcendental ht e) e ▸ a) i, rankOnePlace_bd chart_maximumPrinciple_holds hp ϖ0 (fun Z u => ((mR f).1 f.2 Z (yP u)).1) ev_holds₂⟩
  let I : Ideal R :=
    { carrier := {y | ∃ φ, ∀ (Z : c.Y), ∀ k ∈ K, ∀ U ∈ S, (Z.1 = k • U → M.e Z φ = M.e Z (M.j y)) ∧ (Z.1 = (γ * k) • U → M.e Z φ = 0)}
      zero_mem' := ⟨0, by simp [boundedUnramifiedMap_zero]⟩
      add_mem' := fun {a b} ⟨x, h⟩ ⟨y, h'⟩ => ⟨x + y, fun Z k m U u => ⟨fun o => by rw [map_add, (h Z k m U u).1 o, (h' Z k m U u).1 o, Subring.coe_add, boundedUnramifiedMap_add M (rb a) (rb b), map_add],
        fun o => by rw [map_add, (h Z k m U u).2 o, (h' Z k m U u).2 o, add_zero]⟩⟩
      smul_mem' := fun a b ⟨x, h⟩ => ⟨M.j a * x, fun Z k m U u => ⟨fun o => by rw [map_mul, (h Z k m U u).1 o, smul_eq_mul, Subring.coe_mul, boundedUnramifiedMap_mul M (rb a) (rb b), map_mul],
        fun o => by rw [map_mul, (h Z k m U u).2 o, mul_zero]⟩⟩ }
  have gen : ∀ V ∈ X.PP t Bᶜ, ∃ y ∈ I, X.ev V y ≠ 0 := fun V v => by
    obtain ⟨b, b1, b0, b2, b3⟩ := u1_sep hp ht (KJ.trans le) g v.1 v.2.1 (un V v)
    have m : ∀ σ ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), σ b ∈ R := fun σ a => (mR _).2 fun U u => ⟨b0 U u.1 u.2.1 σ a, fun s o i => by
      have := b1 _ (un _ (smul_mem_PP_of_mem_Fx_insert_Cs (inv_mem a) u) _ (mul_mem (mul_mem (inv_mem a) o) a) (by rw [mul_smul, mul_smul, smul_inv_smul, i]))
      exact σ.symm_apply_eq.1 this⟩
    have m1 : ∀ U ∈ X.PP t Bᶜ, b ∈ U := fun U u => b0 U u.1 u.2.1 1 (one_mem _)
    obtain ⟨A, hA⟩ := an b b1 m1
    refine ⟨⟨γ b, m γ (le j)⟩ - ⟨b, m 1 (one_mem _)⟩, ⟨M.j (γ b) - A, fun Z k o U u => ⟨fun i => ?_, fun i => ?_⟩⟩, ?_⟩
    · rw [AddSubgroupClass.coe_sub, boundedUnramifiedMap_sub M (rb _) (rb _), map_sub, map_sub, hA Z k (KJ o) U u i, M.ej b (rb ⟨b, m 1 (one_mem _)⟩), i, ← ev_smul_apply_of_fixes_c (SP u).1 (mem_Fx_insert_Cs_iff.1 (le (KJ o))).2 (m1 U (SP u)), b1 k o]
    · rw [map_sub, hA Z _ (mul_mem j (KJ o)) U u i, M.ej _ (rb ⟨_, m γ (le j)⟩), i, ← ev_smul_apply_of_fixes_c (SP u).1 (mem_Fx_insert_Cs_iff.1 (le (mul_mem j (KJ o)))).2 (m1 U (SP u)), AlgEquiv.mul_apply, b1 k o, sub_self]
    · rw [AddSubgroupClass.coe_sub, place_ev_sub v.1 (b0 V v.1 v.2.1 γ (le j)) (m1 V v), b2, b3 γ (le j) n]; simp
  have top : I = ⊤ := by
    by_contra N
    obtain ⟨V, a, b⟩ := I.image_subset_nonunits_valuationSubring N
    replace b : ∀ y ∈ I, V.valuation y < 1 := fun y m => V.mem_nonunits_iff.1 (b ⟨y, m, rfl⟩)
    have rt : ∀ f ∈ IntermediateField.adjoin (Qb p) {t}, (∀ U ∈ X.PP t Bᶜ, f ∈ U) → f ∈ V := fun f m h => a ((mR f).2 fun U u => ⟨h U u, fun s o _ => apply_eq_self_of_mem_adjoin o m⟩)
    have v : IsPlaceTrivialOnConstants ℚ_[p] V := Pl_iff_ne_top_and_c_mem.2 ⟨fun o => by
      obtain ⟨Z⟩ := nonempty_Y M
      obtain ⟨y, m, k⟩ := gen Z (yP Z.2)
      exact (Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem.1 (b y m)).elim (fun q => k (by rw [q, place_ev_zero Z.2.1])) fun q => q (o ▸ trivial), fun x => rt _ (IntermediateField.algebraMap_mem _ x) fun U u => c_mem_valuationSubring u.1 x⟩
    have tV := rt t (IntermediateField.mem_adjoin_simple_self _ t) fun U u => u.2.1
    obtain ⟨y, m, k⟩ := gen V ⟨v, tV, fun o => (Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem.1 (valuation_sub_placeValue_lt_one v tV)).elim (fun q => ht (isAlgebraic_Qb_iff_mem_Cs.2 ⟨_, (sub_eq_zero.1 q).symm⟩)) fun q => q (rt _
      (inv_mem (sub_mem (IntermediateField.mem_adjoin_simple_self _ t) (IntermediateField.algebraMap_mem _ _))) fun U u => (inv_mem_and_ev_inv u.1 (sub_mem u.2.1 (c_mem_valuationSubring u.1 _)) (by
        rw [place_ev_sub u.1 u.2.1 (c_mem_valuationSubring u.1 _), placeValue_const u.1, sub_ne_zero]; exact fun i => u.2.2 (i ▸ o))).1)⟩
    exact k ((ev_eq_zero_iff_valuation_lt_one v (a y.2)).2 (b y m))
  obtain ⟨φ, h⟩ : (1 : R) ∈ I := top ▸ trivial
  exact ⟨φ, by simpa [boundedUnramifiedMap_one] using h⟩
theorem u1_fn {H : Type} [Monoid H] [Finite H] (π : J →* H) (hK : K = π.ker.map J.subtype) {ε : M.A} (hε : ∀ Z : c.Y, ((∃ g ∈ J, ∃ U ∈ S, Z.1 = g • U) → M.e Z ε = 1) ∧ ((¬ ∃ g ∈ J, ∃ U ∈ S, Z.1 = g • U) → M.e Z ε = 0))
    (f : H → ℂ_[p]) : ∃ a, ∀ Z : c.Y, (∀ g : J, ∀ U ∈ S, Z.1 = g.1 • U → M.e Z a = f (π g)) ∧ ((¬ ∃ g ∈ J, ∃ U ∈ S, Z.1 = g • U) → M.e Z a = 0) := by
  have mK : ∀ a b : J, (a⁻¹ * b).1 ∈ K ↔ π a = π b := fun a b => by
    rw [hK, show (a⁻¹ * b).1 = J.subtype (a⁻¹ * b) from rfl, Subgroup.mem_map_iff_mem J.subtype_injective, MonoidHom.mem_ker]
    exact ⟨fun h => by rw [← mul_inv_cancel_left a b, map_mul, h, mul_one], fun h => by rw [map_mul, ← h, ← map_mul, inv_mul_cancel, map_one]⟩
  obtain ⟨R, R0, R1⟩ : ∃ R : c.Y → Option H → Prop, (∀ Z, R Z none ↔ ¬ ∃ g ∈ J, ∃ U ∈ S, Z.1 = g • U) ∧ ∀ Z h, R Z (some h) ↔ ∃ g : J, ∃ U ∈ S, Z.1 = g.1 • U ∧ π g = h :=
    ⟨fun Z i => i.elim _ fun h => ∃ g : J, ∃ U ∈ S, Z.1 = g.1 • U ∧ π g = h, fun _ => .rfl, fun _ _ => .rfl⟩
  have KJ : K ≤ J := hK.trans_le (Subgroup.map_subtype_le _)
  clear hK
  obtain ⟨a, h⟩ := u1_cl M R (by
    rintro (_ | i) (_ | j) n <;> simp only [R0, R1]
    · exact (n rfl).elim
    · exact ⟨1 - ε, fun Z => ⟨fun o => by rw [map_sub, (hε Z).2 o, map_one, sub_zero], fun ⟨g, U, u, o, _⟩ => by rw [map_sub, (hε Z).1 ⟨g, g.2, U, u, o⟩, map_one, sub_self]⟩⟩
    · exact ⟨ε, fun Z => ⟨fun ⟨g, U, u, o, _⟩ => (hε Z).1 ⟨g, g.2, U, u, o⟩, (hε Z).2⟩⟩
    by_cases h1 : ∃ a, π a = i
    swap
    · exact ⟨0, fun Z => ⟨fun ⟨g, _, _, _, o⟩ => (h1 ⟨g, o⟩).elim, fun _ => map_zero _⟩⟩
    by_cases h2 : ∃ a, π a = j
    swap
    · exact ⟨1, fun Z => ⟨fun _ => map_one _, fun ⟨g, _, _, _, o⟩ => (h2 ⟨g, o⟩).elim⟩⟩
    obtain ⟨a, rfl⟩ := h1
    obtain ⟨b, rfl⟩ := h2
    obtain ⟨φ, h⟩ := u1_f1 hp ht le M e ϖ0 yP SP g un an KJ (a⁻¹ * b).2 fun o => n (congrArg _ ((mK a b).1 o))
    have k := le a.2
    rw [fixer_insert_eq_of_affine_parameter (scale_ne_zero_of_transcendental ht e) e, mem_fx_insert_tau_iff] at k
    refine ⟨(⟨a, k.1⟩ : c.G) • φ, fun Z => ?_⟩
    let Z' : c.Y := ⟨a.1⁻¹ • Z.1, smul_mem_Y_of_mem_G (inv_mem k.1) Z.2⟩
    rw [e_smul_eq_of_mem_fx_Cs M (s := ⟨a, k.1⟩) k.2 Z' Z (smul_inv_smul _ _).symm]
    refine ⟨fun ⟨g, U, u, o, q⟩ => (h Z' _ ((mK a g).2 q.symm) U u).1 ?_, fun ⟨g, U, u, o, q⟩ => (h Z' _ ((mK b g).2 q.symm) U u).2 ?_⟩
    · exact (congrArg (a.1⁻¹ • ·) o).trans (mul_smul _ _ _).symm
    · rw [← Subgroup.coe_mul, mul_assoc, mul_inv_cancel_left]
      exact (congrArg (a.1⁻¹ • ·) o).trans (mul_smul _ _ _).symm) fun i => i.elim 0 f
  exact ⟨a, fun Z => ⟨fun g U u o => h Z _ ((R1 _ _).2 ⟨g, U, u, o, rfl⟩), fun o => h Z _ ((R0 _).2 o)⟩⟩
end
theorem toZModPow_eq_iff_norm_sub_le {m : ℕ} {x y : ℤ_[p]} : PadicInt.toZModPow m x = PadicInt.toZModPow m y ↔ ‖x - y‖ ≤ (p : ℝ) ^ (-m : ℤ) := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.sub_mem_ker_iff]
theorem exists_one_add_smul_pow_prime_pow_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ_[p]} (m : ℕ) : ∃ A', (1 + (p : ℤ_[p]) • A) ^ p ^ m = 1 + (p : ℤ_[p]) ^ (m + 1) • A' := by
  induction m with
  | zero => exact ⟨A, by simp⟩
  | succ m ih =>
    obtain ⟨A', h⟩ := ih
    obtain ⟨r, k⟩ := (Commute.one_left ((p : ℤ_[p]) ^ (m + 1) • A')).exists_add_pow_prime_eq (Fact.out : p.Prime)
    obtain ⟨j, q⟩ := Nat.exists_eq_add_of_le (show m + 1 + 1 ≤ (m + 1) * p by nlinarith [(Fact.out : p.Prime).two_le])
    refine ⟨(p : ℤ_[p]) ^ j • A' ^ p + A' * r, ?_⟩
    rw [pow_succ p, pow_mul, h, k, one_pow, _root_.smul_pow, ← pow_mul, q, mul_one, mul_assoc, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℤ_[p], smul_mul_assoc]
    module
theorem exists_rim_absoluteValue_of_chart_end (ht : Transcendental (Qb p) t) {a b : Qb p} (e : t = X.c a + X.c b * c.τ 0 ∨ t = X.c a + X.c b / c.τ 0) {v : Valuation X.Ω NNReal} (h : c.LiesOverEnd v) : ∃ w : AbsoluteValue X.Ω ℝ, LiesOverDiscRim X t w ∧ ∀ x, w x = v x := by
  have na : ∀ x y, (v (x + y) : ℝ) ≤ max (v x : ℝ) (v y) := fun x y => by exact_mod_cast v.map_add x y
  let w : AbsoluteValue X.Ω ℝ := ⟨⟨fun x => v x, fun x y => by simp⟩, fun x => (v x).2, fun x => by simp, fun x y => (na x y).trans (max_le_add_of_nonneg (v x).2 (v y).2)⟩
  have vc : ∀ a, w (X.c a) = ‖a‖ := fun a => congrArg NNReal.toReal (h.1 a)
  obtain ⟨-, β, β0, -, h⟩ := h
  replace h : ∀ a, w (c.τ 0 - X.c a) = max ‖β‖ ‖a‖ := fun a => (congrArg NNReal.toReal (h a)).trans (by simp)
  refine ⟨w, ⟨na, vc, a, ?_⟩, fun _ => rfl⟩
  have b0 : b ≠ 0 := by rintro rfl; exact ht (isAlgebraic_Qb_iff_mem_Cs.2 ⟨a, by simpa [eq_comm] using e⟩)
  have b1 := (_root_.map_ne_zero X.c).2 b0
  have := tower_tau_ne_zero c 0
  obtain e | e := e
  · refine ⟨b * β, mul_ne_zero b0 β0, fun x => ?_⟩
    rw [show t - X.c x = X.c b * (c.τ 0 - X.c ((x - a) / b)) by rw [e, map_div₀, map_sub]; field_simp; ring, map_mul, vc, h, mul_max_of_nonneg _ _ (norm_nonneg b), ← norm_mul, ← norm_mul, mul_div_cancel₀ _ b0]
  refine ⟨b / β, div_ne_zero b0 β0, fun x => ?_⟩
  have h0 : w (c.τ 0) = ‖β‖ := by simpa using h 0
  by_cases o : x - a = 0
  · rw [o, sub_eq_zero.1 o, e, add_sub_cancel_left, map_div₀, vc, h0]; simp; positivity
  have o1 := (_root_.map_ne_zero X.c).2 o
  rw [show t - X.c x = -(X.c (x - a) * (c.τ 0 - X.c (b / (x - a))) / c.τ 0) by rw [e, map_div₀]; field_simp; rw [map_sub]; ring, w.map_neg, map_div₀, map_mul, vc, h, h0, mul_max_of_nonneg _ _ (norm_nonneg _),
    ← max_div_div_right (norm_nonneg β), mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 β0), ← norm_mul, mul_div_cancel₀ _ o, ← norm_div, max_comm]
variable {S : Set X.Ω} {n : ℕ} {ρ : X.Au → Matrix (Fin n) (Fin n) ℤ_[p]}
theorem eventually_cofinite_stabilizer_fixes (hp : p ≠ 2) (ht : Transcendental (Qb p) t) {T : Set X.Ω} (fT : T.Finite) (st : ∀ s ∈ X.PointwiseFixingSubgroup {t}, ∀ x ∈ T, s x ∈ T) :
    ∀ᶠ z in cofinite, ∀ V ∈ X.PP t {z}, ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • V = V → s ∈ X.PointwiseFixingSubgroup T := by
  have k : ∀ f : X.Ω, ∀ᶠ z in cofinite, f ≠ 0 → ∀ V ∈ X.PP t {z}, V.valuation f = 1 := fun f => eventually_imp_distrib_left.2 (((ev_holds₂ p X hp).2 t ht).2.2 f)
  filter_upwards [(fT.eventually_all).2 fun x _ => (k x).and ((fT.eventually_all).2 fun y _ => k (y - x))] with z h V v s m e
  refine mem_Fx_iff_forall_apply_eq.2 fun x o => by_contra fun N => ?_
  have q : ∀ x ∈ T, x ∈ V := fun x o => (em (x = 0)).elim (· ▸ zero_mem V) fun a => (V.valuation_le_one_iff x).1 ((h x o).1 a V v).le
  have y := st s (mem_Fx_singleton_iff.2 (mem_Fx_insert_Cs_iff.1 m).1) x o
  refine ((valuation_eq_one_iff_mem_and_ev_ne_zero v.1).1 ((h x o).2 _ y (sub_ne_zero.2 N) V v)).2 ?_
  rw [place_ev_sub v.1 (q _ y) (q x o), ← ev_smul_apply_of_fixes_c v.1 (mem_Fx_insert_Cs_iff.1 m).2 (q x o), e, sub_self]
theorem u1_z (d0 : D0) (dd : DD) (hp : p ≠ 2) (ht : Transcendental (Qb p) t) (fB : B.Finite) (tS : t ∈ S) (rp : X.IsFixingGroupRep S ρ) (ur : X.IsUnramifiedAtPlaces S ρ t (X.PP t Bᶜ)) {w} (rm : LiesOverDiscRim X t w) (fi : (ρ '' (AbsoluteValueInertiaSet X w ∩ X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃))).Finite)
    {F : Set X.Ω} (fF : F.Finite) : ∃ V ∈ X.PP t Bᶜ, th X t (cx X ρ) V = 0 ∧ ∀ f ∈ F, f ∈ V ∧ ‖X.ev V f‖ = w f := by
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have lim : Tendsto (fun m : ℕ => (p : ℝ) ^ (-m : ℤ)) atTop (𝓝 0) := by simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ p1)
  have sm : ∀ A : Matrix (Fin n) (Fin n) ℤ_[p], ∀ᶠ m : ℕ in atTop, (∀ i j, ‖(A - 1) i j‖ ≤ (p : ℝ) ^ (-m : ℤ)) → A = 1 := fun A => by
    by_cases o : A = 1
    · exact .of_forall fun _ _ => o
    obtain ⟨i, j, k⟩ : ∃ i j, (A - 1) i j ≠ 0 := by by_contra! k; exact o (sub_eq_zero.1 (Matrix.ext k))
    exact (lim.eventually_lt_const (norm_pos_iff.2 k)).mono fun m l h => (l.not_ge (h i j)).elim
  choose R R1 R2 using fun m : ℕ => rp.2.2.2 ((p : ℝ) ^ (-m : ℤ)) (by positivity)
  obtain ⟨m₀, h₀⟩ := (fi.eventually_all.2 fun A _ => sm A).exists
  obtain ⟨T, sT, fT, st, -⟩ := exists_finite_superset_stable_Fx_singleton ev_holds₂ hp ht ((rp.1.union fF).union ((R1 m₀).union (R1 1)))
  simp only [Set.union_subset_iff, ge_iff_le] at sT
  have br := eventually_cofinite_stabilizer_fixes hp ht fT st
  have fB' := fB.union br
  obtain ⟨B', hB⟩ : ∃ B', B' = B ∪ {z | ∀ V ∈ X.PP t {z}, ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • V = V → s ∈ X.PointwiseFixingSubgroup T}ᶜ := ⟨_, rfl⟩
  rw [← hB] at fB'
  have PB : X.PP t B'ᶜ ⊆ X.PP t Bᶜ := PP_mono (Set.compl_subset_compl.2 (hB ▸ Set.subset_union_left))
  obtain ⟨J, hJ⟩ : ∃ J, J = X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) := ⟨_, rfl⟩
  have j1 : J ≤ X.PointwiseFixingSubgroup T := hJ ▸ Fx_le_Fx_of_subset Set.subset_union_left
  have j2 : J ≤ X.PointwiseFixingSubgroup S := j1.trans (Fx_le_Fx_of_subset sT.1.1)
  have le : J ≤ X.PointwiseFixingSubgroup (insert t X.ConstantField₃) := hJ ▸ Fx_le_Fx_of_subset (Set.insert_subset (.inl (sT.1.1 tS)) Set.subset_union_right)
  have un : ∀ V ∈ X.PP t B'ᶜ, ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • V = V → s ∈ J ∧ ρ s = 1 := fun V v s m e => ⟨by
    rw [hJ, Fx_union_eq_inf]
    exact ⟨not_not.1 (fun o => v.2.2 (hB ▸ .inr o)) V ⟨v.1, v.2.1, rfl⟩ s m e, Fx_le_Fx_of_subset (Set.subset_insert _ _) m⟩, (ur V (PB v) s m e).2⟩
  let r : J →* Matrix (Fin n) (Fin n) ℤ_[p] := ⟨⟨fun s => ρ s, rp.2.1⟩, fun a b => rp.2.2.1 _ (j2 a.2) _ (j2 b.2)⟩
  let π := fun m => (PadicInt.toZModPow (p := p) m).mapMatrix.toMonoidHom.comp r
  have mk : ∀ {H : Type} [Monoid H] (f : J →* H) s, s ∈ f.ker.map J.subtype ↔ ∃ h : s ∈ J, f ⟨s, h⟩ = 1 := fun f s => ⟨fun ⟨a, b, e⟩ => e ▸ ⟨a.2, b⟩, fun ⟨a, b⟩ => ⟨⟨s, a⟩, b, rfl⟩⟩
  have mN : ∀ s, s ∈ r.ker.map J.subtype ↔ s ∈ J ∧ ρ s = 1 := fun s => (mk r s).trans ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩
  have mK : ∀ m s, s ∈ (π m).ker.map J.subtype ↔ s ∈ J ∧ ∀ i j, ‖(ρ s - 1) i j‖ ≤ (p : ℝ) ^ (-m : ℤ) := fun m s => (mk _ s).trans (exists_prop.symm.trans (exists_congr fun h => by
    simp only [Matrix.sub_apply, ← toZModPow_eq_iff_norm_sub_le]
    rw [← map_one (PadicInt.toZModPow (p := p) m).mapMatrix]
    exact Matrix.ext_iff)).symm
  have gK : ∀ m, AutomorphismCondition X (· ∈ (π m).ker.map J.subtype) := fun m => ⟨T ∪ R m, fT.union (R1 m), fun s h => (mK m s).2 ⟨hJ ▸ Fx_le_Fx_of_subset (Set.union_subset_union_left _ Set.subset_union_left) h,
    R2 m s (Fx_le_Fx_of_subset (Set.subset_union_right.trans Set.subset_union_left) h)⟩⟩
  have NK : ∀ m, r.ker.map J.subtype ≤ (π m).ker.map J.subtype := fun m s h => (mK m s).2 ⟨((mN s).1 h).1, fun i j => by rw [((mN s).1 h).2, sub_self, Matrix.zero_apply, norm_zero]; positivity⟩
  obtain ⟨D, s, W₀, sm₀, d₀, hF⟩ := d0 p X hp t w T (F ∪ insert t ((t - X.c ·) '' B')) _ rm fT (sT.1.1 tS) rfl (fF.union ((fB'.image _).insert t)) (by
    have k := IntermediateField.subset_adjoin (Qb p) T
    rintro _ (h | rfl | ⟨b, -, rfl⟩)
    exacts [k (sT.1.2 h), k (sT.1.1 tS), sub_mem (k (sT.1.1 tS)) (IntermediateField.algebraMap_mem _ b)]) fun g m => st g (mem_Fx_singleton_iff.2 (mem_Fx_insert_Cs_iff.1 m).1)
  have sP₀ : ∀ U, PlaceLiesInLocalDisc p W₀ U → U ∈ X.PP t B'ᶜ := fun U u => by
    have v := Pl_Qb_iff_Pl_padic.1 u.1
    have m := (hF t (.inr (.inl rfl)) U u).1
    refine ⟨v, m, fun o => ?_⟩
    have := (hF _ (.inr (.inr ⟨_, o, rfl⟩)) U u).2
    rw [place_ev_sub v m (c_mem_valuationSubring v _), placeValue_const v, sub_self, norm_zero, eq_comm, map_eq_zero, sub_eq_zero] at this
    exact ht (isAlgebraic_Qb_iff_mem_Cs.2 ⟨_, this.symm⟩)
  let L := (IntermediateField.fixedField (r.ker.map J.subtype)).toSubfield.toIntermediateField (K := Qb p) fun a => (IntermediateField.mem_fixedField_iff _ _).2 fun g m => (mem_Fx_insert_Cs_iff.1 (le ((mN g).1 m).1)).2 a
  have mL : ∀ a, a ∈ L ↔ ∀ g ∈ r.ker.map J.subtype, g a = a := fun a => IntermediateField.mem_fixedField_iff _ _
  obtain ⟨W, dk, WW, -⟩ := dd p X hp t B' w T (r.ker.map J.subtype) fB' rm fT (sT.1.1 tS) (hJ ▸ Subgroup.map_subtype_le _) (fun g m s o => by
      obtain ⟨o, k⟩ := (mN s).1 o
      have g1 := Fx_le_Fx_of_subset sT.1.1 m
      refine (mN _).2 ⟨?_, by rw [rp.2.2.1 _ (mul_mem g1 (j2 o)) _ (inv_mem g1), rp.2.2.1 _ g1 _ (j2 o), k, mul_one, ← rp.2.2.1 _ g1 _ (inv_mem g1), mul_inv_cancel, rp.2.1]⟩
      rw [hJ, Fx_union_eq_inf] at o ⊢
      exact Subgroup.mem_inf.2 ⟨(X.PointwiseFixingSubgroup T).mul_mem ((X.PointwiseFixingSubgroup T).mul_mem m o.1) ((X.PointwiseFixingSubgroup T).inv_mem m), Fx_Cs_normal.conj_mem _ o.2 g⟩) (fun s m o => by
      obtain ⟨k, l⟩ := (sm (ρ s)).exists
      refine ⟨_, NK k, fun i => o ((mN s).2 ⟨hJ ▸ m, l ((mK k s).1 i).2⟩), gK k, k, fun g m => ?_⟩
      rw [← hJ] at m
      choose A hA using fun i j => (PadicInt.norm_lt_one_iff_dvd _).1 ((R2 1 g (Fx_le_Fx_of_subset sT.2.2 (j1 m)) i j).trans_lt (zpow_lt_one_of_neg₀ p1 (by simp)))
      obtain ⟨A', q⟩ := exists_one_add_smul_pow_prime_pow_eq (A := .of A) k
      rw [show 1 + (p : ℤ_[p]) • Matrix.of A = r ⟨g, m⟩ from (sub_eq_iff_eq_add'.1 (Matrix.ext hA)).symm, ← map_pow] at q
      refine (mK k _).2 ⟨pow_mem m _, fun i j => ?_⟩
      rw [show ρ (g ^ p ^ k) = _ from q, add_sub_cancel_left, PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
      exact (pow_dvd_pow _ k.le_succ).mul_right _) (fun V v s m e => (mN s).2 (un V v s m e))
    (fun s m => (mN s).2 ⟨hJ ▸ m.2, h₀ _ ⟨s, ⟨m.1, Fx_le_Fx_of_subset (Set.union_subset_union_left _ sT.1.1) m.2⟩, rfl⟩ (R2 m₀ s (Fx_le_Fx_of_subset (sT.2.1.trans Set.subset_union_left) m.2))⟩) D s W₀ L sm₀ d₀ sP₀ mL
  have d := sm₀.2.2.2.1
  have dn := fun U u => u1_dn (U := U) rm.2.1 dk u d d₀ WW
  obtain ⟨c, M, ε, Y, V, z, b, e, ϖ0, v0, vY, yP, YS, hε, an⟩ := u1_sh hp ht le ⟨T, fT, fun _ h => hJ ▸ h⟩ (fun V v s m e => (un V v s m e).1) rm dk (fun a h => (mL a).2 fun g m => h g ((mN g).1 m).1)
    (fun U u => sP₀ U (dn U u)) fB' d fun g m => mem_Fx_iff_forall_apply_eq.1 (Fx_adjoin_Qb_eq_Fx_union_Cs T ▸ hJ ▸ m :) s sm₀.1.1
  refine ⟨V, PB (yP V.2), ?_, fun f m => hF f (.inl m) V (dn _ (YS _ vY))⟩
  have : ∀ i j, ∃ a, ∀ (Z : c.Y) y, (∃ g ∈ J, ∃ U ∈ Y, Z.1 = g • U ∧ y = zC p (ρ g i j)) ∨ (¬ ∃ g ∈ J, ∃ U ∈ Y, Z.1 = g • U) ∧ y = 0 → M.e Z a = y := fun i j => u1_lim M _ (fun Z => by
    by_cases o : ∃ g ∈ J, ∃ U ∈ Y, Z.1 = g • U
    · obtain ⟨g, a, U, u, k⟩ := o
      exact ⟨_, .inl ⟨g, a, U, u, k, rfl⟩⟩
    · exact ⟨0, .inr ⟨o, rfl⟩⟩) fun η h => by
    obtain ⟨m, l⟩ := (lim.eventually_lt_const h).exists
    obtain ⟨a, k⟩ := u1_fn hp ht le M e ϖ0 yP (fun U u => sP₀ U (dn U (YS U u))) (gK m) (fun V v s o e => NK m ((mN s).2 (un V v s o e)))
      (fun a h o => an a ((mL a).2 fun g q => h g (NK m q)) fun U u => o U (sP₀ U (dn U u))) (π m) rfl hε fun A => zC p (A i j).val
    refine ⟨a, ?_⟩
    rintro Z _ (⟨g, o, U, u, q, rfl⟩ | ⟨q, rfl⟩)
    · rw [(k Z).1 ⟨g, o⟩ U u q, ← map_sub, norm_zC₂]
      exact (toZModPow_eq_iff_norm_sub_le.1 (by rw [map_natCast, ZMod.natCast_zmod_val]; rfl)).trans l.le
    · simp [(k Z).2 q, h.le]
  choose a ha using this
  obtain ⟨θ, h0, uq⟩ := hu_holds p X hp t B _ n _ (g_rc ht fB rp ur) V (PB (yP V.2))
  obtain ⟨E, hE⟩ := exists_derivation_parameter_eq_one ev_holds₂ hp ht
  have a1 : (Matrix.of a).map (M.e V) = 1 := Matrix.ext fun i j => (ha i j V _ (.inl ⟨1, one_mem _, V, vY, (one_smul _ _).symm, rfl⟩)).trans (by rw [rp.2.1]; simp [Matrix.one_apply])
  refine (uq _ (Classical.epsilon_spec ⟨_, h0⟩)).trans (uq _ ⟨c, M, V, T, .of a, 0, E, rfl, v0, fT, hE, ⟨z, b, .inl e⟩, by simp [a1], by simp, fun s o => ⟨by ext; simp, by simp, ?_⟩⟩).symm
  rw [← hJ] at o
  rw [smul_zero, NormedSpace.exp_zero, mul_one]
  refine Matrix.ext fun i j => M.inj fun Z => ?_
  let Z' : c.Y := ⟨s.1⁻¹ • Z.1, smul_mem_Y_of_mem_G (inv_mem s.2) Z.2⟩
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul, M.ek, e_smul_eq_of_mem_fx_Cs M (Fx_le_Fx_of_subset (Set.subset_insert _ _) (le o)) Z' Z (smul_inv_smul _ _).symm]
  by_cases q : ∃ g ∈ J, ∃ U ∈ Y, Z'.1 = g • U
  · obtain ⟨g, k, U, u, q⟩ := q
    rw [ha i j Z _ (.inl ⟨_, mul_mem o k, U, u, by rw [mul_smul, ← q, smul_inv_smul], rfl⟩), rp.2.2.1 _ (j2 o) _ (j2 k), Matrix.mul_apply, map_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [ha x j Z' _ (.inl ⟨g, k, U, u, q, rfl⟩), map_mul]
  · rw [ha i j Z _ (.inr ⟨fun ⟨g, k, U, u, l⟩ => q ⟨_, mul_mem (inv_mem o) k, U, u, by rw [mul_smul, ← l]⟩, rfl⟩)]
    exact Finset.sum_eq_zero fun x _ => by rw [ha x j Z' _ (.inr ⟨q, rfl⟩), mul_zero]
theorem u1_of (d0 : D0) (dd : DD) : U1 := by
  intro p _ X hp t B S n ρ ht fB tS rp ur fi V hV
  classical
  obtain ⟨m, c, co⟩ := cv_holds₂ p X hp t B ht fB
  obtain ⟨i, k⟩ := Set.mem_iUnion.1 (co.2.2.2.1 ▸ hV)
  obtain ⟨a, b, e⟩ := co.2.1 i
  obtain ⟨Θ, θ, ap, h⟩ := exists_sen_operators_on_chart hp ht fB rp ur (c i) (co.2.2.2.1 ▸ Set.subset_iUnion (fun i => (c i).Y0) i) e
  generalize c i = c at *
  obtain ⟨-, -, γ, -, q⟩ := h V k
  suffices θ V = 0 by rw [q, this, smul_zero]
  refine Matrix.ext fun x y => norm_le_zero_iff.1 (le_of_forall_pos_le_add fun η o => ?_)
  obtain ⟨f, ⟨M, f1⟩, f2⟩ := (ap x y η o).2
  lift η to NNReal using o.le
  have := ((chart_maximumPrinciple_holds p X hp c).1 f η).1.2 ⟨fun V m => (f1 V m).1, fun v en => by
    obtain ⟨w, rm, hw⟩ := exists_rim_absoluteValue_of_chart_end ht e en
    obtain ⟨-, β, β0, β1, en⟩ := en
    obtain ⟨U, u, z, l⟩ := u1_z d0 dd hp ht fB tS rp ur rm (fi w rm) (((insert 0 (c.g.map (algebraMap ℤ (Qb p))).roots.toFinset).finite_toSet.image (c.τ 0 - X.c ·)).insert f)
    have m : c.τ 0 ∈ U := by simpa using (l _ (.inr ⟨0, by simp, rfl⟩)).1
    have s : ∀ a ∈ insert 0 (c.g.map (algebraMap ℤ (Qb p))).roots.toFinset, ‖X.ev U (c.τ 0) - a‖ = max ‖β‖ ‖a‖ := fun a j => by
      have := (l _ (.inr ⟨a, j, rfl⟩)).2
      rw [place_ev_sub u.1 m (c_mem_valuationSubring u.1 _), placeValue_const u.1, hw, en] at this
      simpa using this
    have s0 : ‖X.ev U (c.τ 0)‖ = ‖β‖ := by simpa using s 0 (by simp)
    have y0 : U ∈ c.Y0 := ⟨u.1, m, generic_end_point_mem_chart c ⟨β0, β1⟩ s0 fun a j => by rw [s0, s a (by simp [j])]; exact le_sup_left, fun j => β0 (norm_eq_zero.1 (s0 ▸ norm_eq_zero.2 j))⟩
    obtain ⟨-, -, γ, γ0, q⟩ := h U y0
    have := f2 U y0
    beta_reduce at this
    rw [(smul_eq_zero_iff_right γ0).1 (q.symm.trans z), Matrix.zero_apply, zero_sub, norm_neg, norm_coe_padicComplex_eq, (l f (.inl rfl)).2, hw] at this
    exact_mod_cast this⟩
  rw [zero_add, ← sub_add_cancel (θ V x y) (X.ev V f)]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (f2 V k) ((norm_coe_padicComplex_eq _).trans_le (this V (Y0_subset_Y k)).2))
end ProPGrothendieck.SO.G
