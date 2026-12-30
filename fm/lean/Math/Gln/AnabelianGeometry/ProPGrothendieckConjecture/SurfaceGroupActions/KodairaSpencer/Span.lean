import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.KodairaSpencer.Injectivity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Sheets.RankOnePlaces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Charts.Derivation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.FixedRing.BoundedUnramified

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime]
theorem padicComplex_norm_add_le₃ {a b : ℂ_[p]} {r : ℝ} (u : ‖a‖ ≤ r) (v : ‖b‖ ≤ r) : ‖a + b‖ ≤ r := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le u v)
theorem padicComplex_norm_pow_sub_pow_le₂ {x y : ℂ_[p]} (a : ‖x‖ = 1) (b : ‖y‖ = 1) (m : ℕ) : ‖x ^ m - y ^ m‖ ≤ ‖x - y‖ := by
  induction m with
  | zero => simp
  | succ m i =>
    rw [show x ^ (m + 1) - y ^ (m + 1) = x * (x ^ m - y ^ m) + y ^ m * (x - y) by ring]
    exact padicComplex_norm_add_le₃ (by rwa [norm_mul, a, one_mul]) (by rw [norm_mul, norm_pow, b, one_pow, one_mul])
theorem eq_one_of_pow_prime_pow_eq_one_of_norm_sub_lt (N : ℕ) {x : ℂ_[p]} (a : ‖x‖ = 1) (h : x ^ p ^ N = 1) (k : ‖x - 1‖ < (p : ℝ)⁻¹) : x = 1 := by
  induction N generalizing x with
  | zero => simpa using h
  | succ N i =>
    have q : ∀ m, ‖x ^ m - 1‖ ≤ ‖x - 1‖ := fun m => by simpa using padicComplex_norm_pow_sub_pow_le₂ a norm_one m
    have e : x ^ p = 1 := i (by rw [norm_pow, a, one_pow]) (by rwa [← pow_mul, ← pow_succ']) ((q p).trans_lt k)
    by_contra n
    have g := mul_geom_sum x p
    rw [e, sub_self, mul_eq_zero_iff_left (sub_ne_zero.2 n)] at g
    have s : ∑ j ∈ Finset.range p, (x ^ j - 1) = -(p : ℂ_[p]) := by simp [Finset.sum_sub_distrib, g]
    have := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (s := Finset.range p) (norm_nonneg _) fun j _ => q j
    rw [s, norm_neg, padicComplex_norm_prime₄] at this
    exact absurd k this.not_gt
theorem norm_pow_sub_one_le_of_close_ratios (σ : ℂ_[p] →+* ℂ_[p]) (is : ∀ x, ‖σ x‖ = ‖x‖) {x y u η A B : ℂ_[p]} {m : ℕ} {δ : ℝ} (nx : ‖x‖ = 1) (ny : ‖y‖ = 1) (nu : ‖u‖ = 1) (ne : ‖η‖ = 1)
    (eu : σ u = u ^ m) (eA : A * (η * x) ^ m = σ x) (eB : B * y ^ m = σ y) (d : ‖A - B‖ ≤ δ) (d' : ‖x - u * y‖ ≤ δ) : ‖η ^ m - 1‖ ≤ δ := by
  have nA : ‖A‖ = 1 := by simpa [is, nx, ne] using congrArg norm eA
  have nB : ‖B‖ = 1 := by simpa [is, ny] using congrArg norm eB
  have : A * x ^ m * (η ^ m - 1) = σ (x - u * y) + (-B * (x ^ m - (u * y) ^ m) + -x ^ m * (A - B)) := by
    rw [map_sub, map_mul, eu, ← eA, ← eB]; ring
  have k := congrArg norm this
  rw [norm_mul, norm_mul, norm_pow, nA, nx, one_pow, one_mul, one_mul] at k
  rw [k]
  refine padicComplex_norm_add_le₃ (by rwa [is]) (padicComplex_norm_add_le₃ ?_ (by simpa [nx] using d))
  rw [norm_mul, norm_neg, nB, one_mul]
  exact (padicComplex_norm_pow_sub_pow_le₂ nx (by simp [nu, ny]) m).trans d'
variable {X : ClosedCurveField p} {S : Set X.Ω} {l : X.Au → ℤ_[p]}
theorem mem_fixing_union_iff {s : X.Au} : s ∈ X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃) ↔ s ∈ X.PointwiseFixingSubgroup S ∧ s ∈ X.PointwiseFixingSubgroup X.ConstantField₃ := by simp only [mem_Fx_iff_forall_apply_eq, Set.mem_union, or_imp, forall_and]
theorem isContinuousCharacterFixing_conj (h : IsContinuousCharacterFixing X S l) {s g : X.Au} (a : s ∈ X.PointwiseFixingSubgroup S) (b : g ∈ X.PointwiseFixingSubgroup S) : l (s⁻¹ * g * s) = l g := by
  have := h.2.1 s a _ (mul_mem (mul_mem (inv_mem a) b) a)
  rw [show s * (s⁻¹ * g * s) = g * s by group, h.2.1 g b s a, add_comm] at this
  exact (add_left_cancel this).symm
theorem smul_mem_of_fixes_parameters {t b : X.Ω} {B J V W ρ} (h : IsSheetOverDisc X t B J V ρ b) {s : X.Au} (ht : s t = t) (hb : s b = b) (hv : s (X.c (X.ev V t)) = X.c (X.ev V t)) (m : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b) :
    s • W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b := by
  have mb := ((h.2.2.2.1 _ m.1.2.2).2.2 W ⟨m.1.1, m.1.2.1, rfl⟩).1
  have e1 := ev_smul_apply_eq_res_ev m.1.1 s m.1.2.1
  have e2 := ev_smul_apply_eq_res_ev m.1.1 s mb
  have e3 := (apply_mem_smul_valuationSubring_iff (s := s)).2 m.1.2.1
  rw [← c_res_eq_apply_c, X.c.injective.eq_iff] at hv
  rw [ht] at e1 e3
  rw [hb] at e2
  refine ⟨⟨Pl_smul_valuationSubring m.1.1 s, e3, ?_⟩, ?_⟩
  · rw [e1, ← hv, mem_closedBall_iff_norm, ← map_sub, norm_padicAbsGaloisGroup_apply]; exact mem_closedBall_iff_norm.1 m.1.2.2
  · rw [e2, ← map_one (X.res s), ← map_sub, norm_padicAbsGaloisGroup_apply]; exact m.2
theorem rootOfUnityPadicPow_eq_one_of_norm_sub_le (hp : p ≠ 2) (sg : LevelZeroOnSheet) (fx : FX) (ch : IsContinuousCharacterFixing X S l) {c : AnnulusChart X} {M : CompletedChartRing c} {t b : X.Ω} {B V₀ ρ ε} (g : c.g = Polynomial.X) (ci : ChartRingElementCondition t B (X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃)) c M V₀ ρ b ε)
    {N : ℕ} {e : M.Aˣ} (n1 : ∀ W, ‖M.e W e‖ = 1) (he : ∀ s : c.G, s.1 ∈ X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃) → ε * (M.k (rootOfUnityPadicPow X N (l s)) * s • e.1) = ε * e) (s γ : c.G) (hs : s.1 ∈ X.PointwiseFixingSubgroup S)
    (hu : ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V₀ ρ b, s.1⁻¹ • W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V₀ ρ b) (hγ : γ.1 ∈ X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃)) (V W : c.Y) (mV : V.1 ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V₀ ρ b) (mW : W.1 ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V₀ ρ b)
    (eW : s.1 • W.1 = W.1) (eV : γ.1 • V.1 = s.1 • V.1) {δ : ℝ} (d0 : δ < (p : ℝ)⁻¹) (d1 : ‖X.ev V (c.τ 0) - X.ev W (c.τ 0)‖ ≤ δ) {n : ℕ} (d2 : ‖M.e V e - (X.ζ N ^ n : Qb p) * M.e W e‖ ≤ δ) :
    rootOfUnityPadicPow X N (l γ) = 1 := by
  have nc : ∀ a : Qb p, ‖(a : ℂ_[p])‖ = ‖a‖ := fun a => PadicComplex.norm_extends p a
  let σ : ℂ_[p] →+* ℂ_[p] := MulSemiringAction.toRingHom (padicAbsGaloisGroup p) _ (X.res s)
  have is : ∀ x, ‖σ x‖ = ‖x‖ := norm_padicAbsGalois_smul _
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ i : ℕ, σ (X.ζ N ^ i : Qb p) = ((X.ζ N ^ i : Qb p) : ℂ_[p]) ^ m := ⟨_, fun i => by
    refine (padicAbsGalois_smul_coe _ _).trans ?_
    rw [padicCyclotomicChar_bar N _ (show (X.ζ N ^ i) ^ p ^ N = 1 by rw [← pow_mul, mul_comm, pow_mul, (X.ep N).1.pow_eq_one, one_pow])]
    exact map_pow (algebraMap (Qb p) ℂ_[p]) _ _⟩
  have ne : ∀ a, ‖(rootOfUnityPadicPow X N a : ℂ_[p])‖ = 1 := fun a => by rw [nc, k1_e_norm]
  have tr : ∀ r : c.G, r.1 ∈ X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃) → ∀ A A' : c.Y, A'.1 ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V₀ ρ b → A'.1 = r.1 • A.1 → M.e A' e = rootOfUnityPadicPow X N (l r) * M.e A e := fun r hr A A' k q => by
    have := congrArg (M.e A') (he r hr)
    rw [map_mul, map_mul, map_mul, (ci.2 A').1 k, one_mul, one_mul, M.ek, e_smul_eq_of_mem_fx_Cs M (mem_fixing_union_iff.1 hr).2 A A' q] at this
    exact this.symm
  let w : M.A := s • e.1 * e⁻¹.1 ^ m
  have hw : ∀ A A' : c.Y, A'.1 = s.1 • A.1 → M.e A' w * M.e A' e ^ m = σ (M.e A e) := fun A A' q => by
    rw [← map_pow, ← map_mul, mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]
    exact M.eq s A A' _ q
  have pre : ∀ (r : c.G) (A' : c.Y), ∃ A : c.Y, A.1 = r.1⁻¹ • A'.1 := fun r A' => ⟨⟨_, smul_mem_Y_of_mem_G (inv_mem r.2) A'.2⟩, rfl⟩
  have nw : ‖w‖ ≤ 1 := (M.nm _ _).2 fun A' => by
    obtain ⟨A, q⟩ := pre s A'
    have := congrArg norm (hw A A' (by simp [q]))
    rw [norm_mul, norm_pow, is, n1, n1, one_pow, mul_one] at this
    exact this.le
  obtain ⟨a, ga, ea, na⟩ := ((sg p X hp c M t B _ V₀ ρ b).2 ε ci).1 w fun r hr => M.inj fun A' => by
    by_cases k : A'.1 ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V₀ ρ b
    swap
    · rw [map_mul, map_mul, (ci.2 A').2 k, zero_mul, zero_mul]
    obtain ⟨A, q⟩ := pre r A'
    obtain ⟨C, u⟩ := pre s A
    obtain ⟨C', u'⟩ := pre s A'
    have q' : A'.1 = r.1 • A.1 := by simp [q]
    have e1 := hw C' A' (by simp [u'])
    have e2 := tr (s⁻¹ * r * s) (mem_fixing_union_iff.2 ⟨mul_mem (mul_mem (inv_mem hs) (mem_fixing_union_iff.1 hr).1) hs, by simpa using Fx_Cs_normal.conj_mem _ (mem_fixing_union_iff.1 hr).2 s.1⁻¹⟩) C C'
      (u' ▸ hu _ k) (by simp [u, u', q, mul_smul])
    rw [show l (s⁻¹ * r * s : c.G) = l r from isContinuousCharacterFixing_conj ch hs (mem_fixing_union_iff.1 hr).1] at e2
    rw [e2, map_mul σ, ← hw C A (by simp [u]), tr r hr A A' k q', show σ (rootOfUnityPadicPow X N (l r)) = _ from hm _] at e1
    rw [map_mul, map_mul (M.e A') ε, e_smul_eq_of_mem_fx_Cs M (mem_fixing_union_iff.1 hr).2 A A' q']
    congr 1
    refine mul_right_cancel₀ (pow_ne_zero m (norm_ne_zero_iff.1 (by rw [norm_mul, ne, n1]; simp))) (e1.trans ?_).symm
    rw [mul_pow, rootOfUnityPadicPow]; ring
  have z1 : ‖X.ev W (c.τ 0)‖ = 1 := by have := W.2.2.2; rwa [chart_domain_eq_unit_circle c g] at this
  obtain ⟨z, a', -, na', ez⟩ := ((fx p X hp c M).2 g a ga).1 (X.ev W (c.τ 0)) (by rw [nc, z1])
  have va : ∀ A : c.Y, A.1 ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V₀ ρ b → M.e A w = z + ((X.ev A (c.τ 0) - X.ev W (c.τ 0) : Qb p) : ℂ_[p]) * M.e A a' := fun A k => by
    have := congrArg (M.e A) ea
    rw [map_mul, map_mul (M.e A) ε, (ci.2 A).1 k, one_mul, one_mul] at this
    rw [← this, ez, map_add, map_mul, map_sub, M.ek, M.ek, M.ej _ tau_zero_mem_Rb, coe_Qb_sub]
  let V' : c.Y := ⟨γ.1 • V.1, smul_mem_Y_of_mem_G γ.2 V.2⟩
  have mV' : V'.1 ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V₀ ρ b := smul_mem_sheet_of_mem_sheetGroup ci.1 hγ mV
  have ev' : X.ev V' (c.τ 0) = X.ev V (c.τ 0) := by
    have := ev_smul_apply_of_fixes_c V.2.1 (fun a => mem_Fx_iff_forall_apply_eq.1 hγ _ (.inr ⟨a, rfl⟩)) V.2.2.1
    rwa [mem_chartGroup_iff_fixes_coord.1 γ.2] at this
  have e1 := hw V V' eV
  rw [tr γ hγ V V' mV' rfl] at e1
  have k := norm_pow_sub_one_le_of_close_ratios σ is (n1 V) (n1 W) (by rw [nc, norm_pow, bas_norm_ζ, one_pow]) (ne _) (hm n) e1 (hw W W eW.symm) (by
    rw [va V' mV', va W mW, sub_self, ev', coe_Qb_eq_algebraMap 0, map_zero, zero_mul, add_zero, add_sub_cancel_left, norm_mul, nc]
    exact (mul_le_of_le_one_right (norm_nonneg _) ((norm_e_le_norm M _ _).trans (na'.trans (na.trans ((norm_mul_le _ _).trans (mul_le_one₀ (norm_le_one_of_chartRingElementCondition ci) (norm_nonneg _) nw)))))).trans d1) d2
  rw [show (rootOfUnityPadicPow X N (l γ) : ℂ_[p]) ^ m = σ _ from (hm _).symm, ← map_one σ, ← map_sub, is] at k
  refine (algebraMap (Qb p) ℂ_[p]).injective ((eq_one_of_pow_prime_pow_eq_one_of_norm_sub_lt N (ne _) ?_ (k.trans_lt d0)).trans (map_one _).symm)
  rw [coe_Qb_eq_algebraMap, ← map_pow, k1_e_pow, map_one]
end
theorem sp_of_w0_sg_fx_z0_ks : W0 → LevelZeroOnSheet → FX → Z0 → LevelsSplitOnDisc → GermConstantOnDisc := by
  intro w sg fx z0 ks p _ X hp S l t B V ρ b ch tS rc sh W mW d
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have r0 : 0 < ‖ρ‖ := norm_pos_iff.2 sh.1
  have p8 : (1 : ℝ) < p ^ 8 := one_lt_pow₀ p1 (by norm_num)
  obtain ⟨c, ec, -, g⟩ := rankOnePlace_chart rc.1 (X.ev V t - ρ) sh.1 Polynomial.X rankOnePlace_unX
  obtain ⟨M⟩ := w.mo p X hp c
  have cj : PadicSimpsonCocycles.IsChartInSheetDisc t B (X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃)) c V ρ b := ⟨sh, Fx_le_Fx_of_subset (by simp [tS]), ⟨rc.1, rc.2.1, rc.2.2.1, rfl, fun _ _ _ _ => Subsingleton.elim _ _,
    fun e h => (rc.2.2.2.2.2.1 e h).imp fun _ a => ⟨a.1, fun s m => ⟨(a.2 s m).1, fun i => i.elim0⟩⟩, fun U u s m q => ⟨(rc.2.2.2.2.2.2 U u s m q).1, rfl⟩⟩, _, _, by simp, le_rfl, ec⟩
  obtain ⟨ε, ci⟩ := (sg p X hp c M t B _ V ρ b).1 cj
  have c0 : X.c ρ ≠ 0 := (_root_.map_ne_zero _).2 sh.1
  have ev : ∀ U, IsPlaceTrivialOnConstants ℚ_[p] U → t ∈ U → c.τ 0 ∈ U ∧ X.ev U (c.τ 0) = 1 + (X.ev U t - X.ev V t) / ρ := fun U u m => by
    have k : c.τ 0 ∈ U := by
      have := mul_mem (c_mem_valuationSubring u ρ⁻¹) (sub_mem m (c_mem_valuationSubring u (X.ev V t - ρ)))
      rwa [sub_eq_of_eq_add' ec, map_inv₀, inv_mul_cancel_left₀ c0] at this
    refine ⟨k, ?_⟩
    have := sh.1
    rw [(mem_and_eval_affine_parameter ec u k).2]; field_simp; ring
  have d' : ‖(X.ev W t - X.ev V t) / ρ‖ * p ^ 8 ≤ 1 := by rwa [norm_div, div_mul_eq_mul_div, div_le_one r0]
  have mV := sh.2.1
  obtain ⟨v1, v2⟩ := ev V mV.1.1 mV.1.2.1
  obtain ⟨w1, w2⟩ := ev W mW.1.1 mW.1.2.1
  have yV : V ∈ c.Y := ⟨mV.1.1, v1, by simp [chart_domain_eq_unit_circle c g, v2]⟩
  have yW : W ∈ c.Y := ⟨mW.1.1, w1, by
    have lt : ‖(X.ev W t - X.ev V t) / ρ‖ < ‖(1 : Qb p)‖ := by rw [norm_one]; nlinarith [norm_nonneg ((X.ev W t - X.ev V t) / ρ)]
    rw [chart_domain_eq_unit_circle c g, w2, Set.mem_ofPred_eq, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm lt.ne', max_eq_left lt.le, norm_one]⟩
  have d1 : ‖X.ev V (c.τ 0) - X.ev W (c.τ 0)‖ * p ^ 8 ≤ 1 := by rw [norm_sub_rev, v2, w2]; simpa using d'
  refine ⟨S ∪ {b, c.τ 0, X.c (X.ev V t)}, ch.1.union (Set.toFinite _), fun r hr s hs eV eW q => ?_⟩
  have fs : X.PointwiseFixingSubgroup (S ∪ {b, c.τ 0, X.c (X.ev V t)}) ≤ X.PointwiseFixingSubgroup S := Fx_le_Fx_of_subset Set.subset_union_left
  have fg : X.PointwiseFixingSubgroup (S ∪ {b, c.τ 0, X.c (X.ev V t)}) ≤ c.G := Fx_le_Fx_of_subset (by simp)
  have m := mul_mem hs (inv_mem hr)
  have z : l (s * r⁻¹) = 0 := rootOfUnityPadicPow_inj (X := X) fun N => by
    obtain ⟨e, n1, he, k⟩ := ks p X hp c M t B _ V ρ b ε l g ci rc (z0 p X hp S l t B _ ch rc) N
    obtain ⟨n, d2⟩ := k ⟨V, yV⟩ ⟨W, yW⟩ mV mW d1
    have i := mem_Fx_iff_forall_apply_eq.1 (inv_mem hs)
    have q2 : (0 : ℝ) < p ^ 2 := by positivity
    rw [rootOfUnityPadicPow_zero]
    refine rootOfUnityPadicPow_eq_one_of_norm_sub_le hp sg fx ch g ci n1 he ⟨s, fg hs⟩ ⟨_, fg m⟩ (fs hs) (fun U u => smul_mem_of_fixes_parameters sh (i _ (.inl tS)) (i _ (by simp)) (i _ (by simp)) u)
      (mem_fixing_union_iff.2 ⟨fs m, res_eq_one_iff_fixes_Cs.1 (by simp [q])⟩) ⟨V, yV⟩ ⟨W, yW⟩ mV mW eW ?_ (δ := 1 / p ^ 2) ?_ ?_ ((le_div_iff₀ q2).2 d2)
    · exact (mul_smul s r⁻¹ V).trans (congrArg (s • ·) (inv_smul_eq_iff.2 eV.symm))
    · rw [one_div]; exact inv_strictAnti₀ (by positivity) (by nlinarith)
    · exact (le_div_iff₀ q2).2 ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p1.le (by norm_num)) (norm_nonneg _)).trans d1)
  have := ch.2.1 _ (fs m) r (fs hr)
  rw [z, zero_add, inv_mul_cancel_right] at this
  exact this.symm
end ProPGrothendieck.SurfaceActionWeightCriterion
