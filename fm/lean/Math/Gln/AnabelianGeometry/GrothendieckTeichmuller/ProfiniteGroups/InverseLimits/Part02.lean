import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.InverseLimits.Basic
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GrothendieckTeichmuller.Properties
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GrothendieckTeichmuller.Lemmas
noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem pathClass_eq_curveClass {x y : X} (p : Path x y) (γ : C(unitInterval, X)) (h : ∀ s, p s = γ s) :
    cls p = curveClass₂ γ := cls_congr _ _ h

theorem curveClass_mul_profinitePathMap_of_homotopy (F : C(unitInterval × Y, X)) (f0 f1 : C(Y, X)) (h0 : ∀ y, F (0, y) = f0 y)
    (h1 : ∀ y, F (1, y) = f1 y) {y y' : Y} (γ γ' : C(unitInterval, X))
    (e : ∀ s, F (s, y) = γ s) (e' : ∀ s, F (s, y') = γ' s) {p : G Y} (hp : p ∈ P y y') :
    curveClass₂ γ' * profinitePathMap f0 p = profinitePathMap f1 p * curveClass₂ γ := by
  let H : f0.Homotopy f1 := ⟨F, h0, h1⟩
  refine P.eqOn (f := fun p => curveClass₂ γ' * profinitePathMap f0 p) (g := fun p => profinitePathMap f1 p * curveClass₂ γ)
    (continuous_const.mul (profinitePathMap f0).continuous) ((profinitePathMap f1).continuous.mul continuous_const)
    (fun q => ?_) hp
  have := cls_hom (Path.Homotopic.map_trans_evalAt H q)
  rw [cls_trans, cls_trans, pathClass_eq_curveClass (H.evalAt y') γ' e', pathClass_eq_curveClass (H.evalAt y) γ e] at this
  simp only [gmap_cls_eq_cls_map]
  exact this

theorem gmap_curveClass (f : C(X, Y)) (γ : C(unitInterval, X)) : profinitePathMap f (curveClass₂ γ) = curveClass₂ (f.comp γ) := by
  rw [curveClass₂, gmap_cls_eq_cls_map]; rfl

theorem curveClass_mem_paths (γ : C(unitInterval, X)) {x y : X} (hx : γ 0 = x) (hy : γ 1 = y) :
    curveClass₂ γ ∈ P x y := by
  subst hx hy; exact cls_mem _

theorem curveClass_eq_pow_of_periodic (l : C(ℝ, X)) (hl : ∀ (n : ℕ) (s : ℝ), l (n + s) = l s) (γ : C(unitInterval, X))
    (hγ : ∀ s, γ s = l s) (k : ℕ) : ∀ γ' : C(unitInterval, X), (∀ s, γ' s = l (k * s)) →
    curveClass₂ γ' = curveClass₂ γ ^ k := by
  have key : profinitePathMap l (cls (Path.segment (0 : ℝ) k)) = curveClass₂ γ ^ k := by
    induction k with
    | zero =>
      rw [cls_congr _ (Path.refl (0 : ℝ)) (fun s => by simp), cls_refl, map_one, pow_zero]
    | succ k ih =>
      rw [cls_hom (SimplyConnectedSpace.paths_homotopic _
        ((Path.segment (0 : ℝ) k).trans (Path.segment (k : ℝ) ((k + 1 : ℕ) : ℝ)))), cls_trans,
        map_mul, ih, pow_succ', gmap_cls_eq_cls_map, pathClass_eq_curveClass _ γ]
      intro s
      rw [hγ, ← hl k s]
      simp [AffineMap.lineMap_apply, add_comm]
  intro γ' h
  rw [← key, gmap_cls_eq_cls_map, pathClass_eq_curveClass _ γ']
  intro s
  rw [h]
  simp [AffineMap.lineMap_apply, mul_comm]

def ModuliMapOfInjective {J : Type} (F : Y → J → ℂ) (hc : Continuous F) (hi : ∀ y, Function.Injective (F y)) :
    C(Y, M J) := mk.comp ⟨fun y => ⟨F y, hi y⟩, hc.subtype_mk _⟩

theorem moduliMapOfInjective_eq {J : Type} (F : Y → J → ℂ) (hc hi) (y : Y) (a : PlaneConfiguration J) (h : F y = a.1) :
    ModuliMapOfInjective F hc hi y = mk a := congrArg mk (Subtype.ext h)
end

section
variable {I J : Type}

theorem mk_eq_of_rep {h : ℝ → J → ℂ} {γ : C(unitInterval, M J)} (H : Rep γ (fun s => h s))
    (s : unitInterval) (a : PlaneConfiguration J) (ha : a.1 = h s) : mk a = γ s := by
  obtain ⟨b, hb, e⟩ := H s
  rw [e]; exact congrArg mk (Subtype.ext (ha.trans hb.symm))

theorem curve_class_unique {h h' : ℝ → J → ℂ} {g g' : G (M J)} (H : Cv h g) (H' : Cv h' g')
    (e : ∀ s : unitInterval, h s = h' s) : g = g' := by
  obtain ⟨γ, H, rfl⟩ := H
  obtain ⟨γ', H', rfl⟩ := H'
  congr 1
  ext s
  obtain ⟨a, ha, e'⟩ := H s
  rw [e']
  exact mk_eq_of_rep H' s a (ha.trans (e s))

theorem exists_curve_class (h : ℝ → J → ℂ) (hc : Continuous fun s : unitInterval => h s)
    (hi : ∀ s : unitInterval, Function.Injective (h s)) : ∃ g, Cv h g :=
  ⟨_, ModuliMapOfInjective _ hc hi, fun s => ⟨⟨h s, hi s⟩, rfl, rfl⟩, rfl⟩

theorem curve_class_mem_paths {h : ℝ → J → ℂ} {g : G (M J)} (H : Cv h g) (a b : PlaneConfiguration J) (ha : a.1 = h 0)
    (hb : b.1 = h 1) : g ∈ P (mk a) (mk b) := by
  obtain ⟨γ, H, rfl⟩ := H
  exact curveClass_mem_paths γ (mk_eq_of_rep H 0 a ha).symm (mk_eq_of_rep H 1 b hb).symm

theorem curve_class_forget (j : I ↪ J) {h : ℝ → J → ℂ} {g : G (M J)} (H : Cv h g) :
    Cv (fun s i => h s (j i)) (profinitePathMap (fg j) g) := by
  obtain ⟨γ, H, rfl⟩ := H
  refine ⟨(fg j).comp γ, fun s => ?_, gmap_curveClass _ _⟩
  obtain ⟨a, ha, e⟩ := H s
  refine ⟨forgetConfiguration j a, ?_, by rw [ContinuousMap.comp_apply, e]; rfl⟩
  funext i
  exact congrFun ha (j i)

theorem curve_class_eq_one_of_const {h : ℝ → J → ℂ} {g : G (M J)} (H : Cv h g) (a : PlaneConfiguration J)
    (ha : ∀ s : unitInterval, a.1 = h s) : g = 1 := by
  obtain ⟨γ, H, rfl⟩ := H
  rw [← pathClass_eq_curveClass (Path.refl (mk a)) γ fun s => mk_eq_of_rep H s a (ha s), cls_refl]

theorem curve_class_square_comm (F : ℝ → ℝ → J → ℂ)
    (hc : Continuous fun x : unitInterval × unitInterval => F x.1 x.2)
    (hi : ∀ r s : unitInterval, Function.Injective (F r s)) {h0 h1 v0 v1 : ℝ → J → ℂ}
    {g0 g1 w0 w1 : G (M J)} (H0 : Cv h0 g0) (H1 : Cv h1 g1) (V0 : Cv v0 w0) (V1 : Cv v1 w1)
    (e0 : ∀ s : unitInterval, F 0 s = h0 s) (e1 : ∀ s : unitInterval, F 1 s = h1 s)
    (d0 : ∀ s : unitInterval, F s 0 = v0 s) (d1 : ∀ s : unitInterval, F s 1 = v1 s) :
    w1 * g0 = g1 * w0 := by
  obtain ⟨a0, H0, rfl⟩ := H0
  obtain ⟨a1, H1, rfl⟩ := H1
  obtain ⟨b0, V0, rfl⟩ := V0
  obtain ⟨b1, V1, rfl⟩ := V1
  have := curveClass_mul_profinitePathMap_of_homotopy (ModuliMapOfInjective _ hc fun x => hi x.1 x.2) a0 a1
    (fun s => mk_eq_of_rep H0 s _ (e0 s)) (fun s => mk_eq_of_rep H1 s _ (e1 s)) b0 b1
    (fun s => mk_eq_of_rep V0 s _ (d0 s)) (fun s => mk_eq_of_rep V1 s _ (d1 s))
    (curveClass_mem_paths (ContinuousMap.id _) rfl rfl)
  rwa [gmap_curveClass, gmap_curveClass] at this

def DoubledPoint (u : I) (b : I → ℂ) (y : ℂ) : Option I → ℂ := fun o => o.elim (b u + y) b

theorem doubledPoint_cont {Y : Type} [TopologicalSpace Y] (u : I) {b : Y → I → ℂ} {y : Y → ℂ}
    (hb : Continuous b) (hy : Continuous y) : Continuous fun x => DoubledPoint u (b x) (y x) := by
  refine continuous_pi fun o => ?_
  cases o with
  | none => exact ((continuous_apply u).comp hb).add hy
  | some i => exact (continuous_apply i).comp hb

theorem continuous_doubledPoint_comp {Y : Type} [TopologicalSpace Y] (u : I) (j : J → Option I)
    {b : Y → I → ℂ} {y : Y → ℂ} (hb : Continuous b) (hy : Continuous y) :
    Continuous fun x i => DoubledPoint u (b x) (y x) (j i) :=
  continuous_pi fun i => (continuous_apply (j i)).comp (doubledPoint_cont u hb hy)

theorem add_ne_of_norm_lt_norm_sub {u i : I} {b : I → ℂ} {y : ℂ} (h : ‖y‖ < ‖b i - b u‖) : b u + y ≠ b i := by
  intro e
  rw [← e, add_sub_cancel_left] at h
  exact lt_irrefl _ h

theorem doubledPoint_injective {u : I} {b : I → ℂ} {y : ℂ} (hb : Function.Injective b) (hy : y ≠ 0)
    (h : ∀ i ≠ u, b u + y ≠ b i) : Function.Injective (DoubledPoint u b y) := by
  have : ∀ i, b u + y ≠ b i := fun i => by
    by_cases e : i = u
    · subst e; simpa using hy
    · exact h i e
  rintro (_ | i) (_ | k) e
  · rfl
  · exact (this k e).elim
  · exact (this i e.symm).elim
  · exact congrArg some (hb e)

theorem doubledPoint_comp_injective {u : I} {j : I ↪ Option I} (hj : j u = none) (hj' : ∀ i ≠ u, j i = some i)
    {b : I → ℂ} {y : ℂ} (hb : Function.Injective b)
    (h : ∀ i ≠ u, b u + y ≠ b i) : Function.Injective fun i => DoubledPoint u b y (j i) := by
  intro i k e
  by_cases hi : i = u <;> by_cases hk : k = u
  · rw [hi, hk]
  · subst hi; simp only [hj, hj' k hk] at e; exact (h k hk e).elim
  · subst hk; simp only [hj, hj' i hi] at e; exact (h i hi e.symm).elim
  · simp only [hj' i hi, hj' k hk] at e; exact hb e

theorem doubledPoint_zero_eq {u : I} {j : I ↪ Option I} (hj : j u = none) (hj' : ∀ i ≠ u, j i = some i)
    (b : I → ℂ) : (fun i => DoubledPoint u b 0 (j i)) = b := by
  funext i
  by_cases hi : i = u
  · subst hi; simp [hj, DoubledPoint]
  · simp [hj' i hi, DoubledPoint]

theorem norm_unitCirclePoint (s : ℝ) : ‖unitCirclePoint₂ s‖ = 1 := by
  have : unitCirclePoint₂ s = Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I) := by
    rw [unitCirclePoint₂]; congr 1; push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem continuous_unitCirclePoint : Continuous unitCirclePoint₂ := by unfold unitCirclePoint₂; fun_prop

theorem unitCirclePoint_nat_add (n : ℕ) (s : ℝ) : unitCirclePoint₂ (n + s) = unitCirclePoint₂ s := by
  have := Complex.exp_nat_mul_two_pi_mul_I n
  rw [unitCirclePoint₂, unitCirclePoint₂, ← one_mul (Complex.exp (_ * (s : ℂ))), ← this, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem circle_param_zero : unitCirclePoint₂ 0 = 1 := by simp [unitCirclePoint₂]
theorem circle_param_one : unitCirclePoint₂ 1 = 1 := by simp [unitCirclePoint₂]
theorem unitCirclePoint_nat_mul (n : ℕ) (s : ℝ) : unitCirclePoint₂ (n * s) = unitCirclePoint₂ s ^ n := by
  rw [unitCirclePoint₂, unitCirclePoint₂, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
end

section
variable {H H' : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  [TotallyDisconnectedSpace H] [T2Space H] [Group H'] [TopologicalSpace H'] [T2Space H']

omit [T2Space H] in
theorem map_zp_eq_one_of_map_eq_one (f : H →ₜ* H') {t : H} (ht : f t = 1) (m : ProfiniteInt₃) : f (zp t m) = 1 :=
  congrFun (Hat.ext (f := fun m => f (zp t m)) (g := fun _ => 1)
    (f.continuous.comp (Hat.lift _).continuous) continuous_const
    (fun n => by simp only [zp, Hat.lift_of, zpowersHom_apply, map_zpow, ht, one_zpow])) m

theorem commute_zp_right {g t : H} (h : Commute g t) (m : ProfiniteInt₃) : Commute g (zp t m) :=
  congrFun (Hat.ext (f := fun m => g * zp t m) (g := fun m => zp t m * g)
    (continuous_const.mul (Hat.lift _).continuous) ((Hat.lift _).continuous.mul continuous_const)
    (fun n => by simp only [zp, Hat.lift_of, zpowersHom_apply]; exact h.zpow_right _)) m
end

theorem exists_profinitePathMap_mk_eq (hB : Base) {I : Type} [Finite I] [Nontrivial I] (b : PlaneConfiguration I) {h : G (M I)}
    (hh : h ∈ P (mk b) (mk b)) : ∃ p ∈ P b b, profinitePathMap mk p = h := by
  obtain ⟨i, k, hik⟩ := exists_pair_ne I
  obtain ⟨ν, hν⟩ := hB.nf I i k hik
  have := (hB.cn I).1
  let q := PathConnectedSpace.somePath (ν (mk b)) b
  have hq : profinitePathMap mk (cls q) ∈ P (mk b) (mk b) := by
    have := P.map mk (cls_mem q)
    rwa [(hν _).1] at this
  refine ⟨cls q * profinitePathMap ν ((profinitePathMap mk (cls q))⁻¹ * h * profinitePathMap mk (cls q)) * (cls q)⁻¹,
    P.mul (P.mul (cls_mem q) (P.map ν (P.mul (P.mul (P.inv hq) hh) hq))) (P.inv (cls_mem q)), ?_⟩
  have e : (mk : C(PlaneConfiguration I, M I)).comp ν = ContinuousMap.id _ := by ext a; exact (hν a).1
  rw [map_mul, map_mul, map_inv, ← profinitePathMap_comp, e, gmap_id_apply]
  group

theorem exists_continuous_scale_lt_norm_sub {I : Type} [Finite I] (u : I) (b0 : PlaneConfiguration I) (y : ℂ)
    (hy : ∀ i ≠ u, ‖y‖ < ‖b0.1 i - b0.1 u‖) : ∃ φ : PlaneConfiguration I → ℝ, Continuous φ ∧ φ b0 = 1 ∧
    ∀ b, 0 < φ b ∧ ∀ i ≠ u, φ b * ‖y‖ < ‖b.1 i - b.1 u‖ := by
  classical
  have := Fintype.ofFinite I
  have pos : ∀ (b : PlaneConfiguration I), ∀ i ≠ u, 0 < ‖b.1 i - b.1 u‖ := fun b i hi =>
    norm_pos_iff.2 (sub_ne_zero.2 fun e => hi (b.2 e))
  refine ⟨fun b => ∏ i ∈ Finset.univ.erase u, min 1 (‖b.1 i - b.1 u‖ / ‖b0.1 i - b0.1 u‖),
    continuous_finsetProd _ fun i _ => continuous_const.min (Continuous.div_const
      (((continuous_apply i).comp continuous_subtype_val).sub
        ((continuous_apply u).comp continuous_subtype_val)).norm _),
    Finset.prod_eq_one fun i hi => ?_, fun b => ?_⟩
  · rw [div_self (pos b0 i (Finset.ne_of_mem_erase hi)).ne', min_self]
  · have p : ∀ i ∈ Finset.univ.erase u, 0 < min 1 (‖b.1 i - b.1 u‖ / ‖b0.1 i - b0.1 u‖) :=
      fun i hi => lt_min one_pos (div_pos (pos b i (Finset.ne_of_mem_erase hi))
        (pos b0 i (Finset.ne_of_mem_erase hi)))
    refine ⟨Finset.prod_pos p, fun i hi => ?_⟩
    have hm : i ∈ Finset.univ.erase u := Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩
    have h1 : ∏ i ∈ Finset.univ.erase u, min 1 (‖b.1 i - b.1 u‖ / ‖b0.1 i - b0.1 u‖) ≤
        ‖b.1 i - b.1 u‖ / ‖b0.1 i - b0.1 u‖ := by
      rw [← Finset.mul_prod_erase _ _ hm]
      refine (mul_le_of_le_one_right (p i hm).le (Finset.prod_le_one₀
        (fun k hk => (p k (Finset.mem_of_mem_erase hk)).le) fun k _ => min_le_left _ _)).trans
        (min_le_right _ _)
    calc _ ≤ ‖b.1 i - b.1 u‖ / ‖b0.1 i - b0.1 u‖ * ‖y‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ < ‖b.1 i - b.1 u‖ / ‖b0.1 i - b0.1 u‖ * ‖b0.1 i - b0.1 u‖ :=
          mul_lt_mul_of_pos_left (hy i hi) (div_pos (pos b i hi) (pos b0 i hi))
      _ = _ := div_mul_cancel₀ _ (pos b0 i hi).ne'

theorem isClusterTwist_doubledPoint (hB : Base) {I : Type} [Finite I] (u : I) (b0 : PlaneConfiguration I) (y : ℂ) (hy0 : y ≠ 0)
    (hy : ∀ i ≠ u, ‖y‖ < ‖b0.1 i - b0.1 u‖) (x : PlaneConfiguration (Option I)) (hx : x.1 = DoubledPoint u b0.1 y)
    {τ : G (M (Option I))} (hτ : Cv (fun s => DoubledPoint u b0.1 (unitCirclePoint₂ s * y)) τ) :
    IsClusterTwist {none, some u} (mk x) τ := by
  have hn : ∀ s : ℝ, b0.1 u + unitCirclePoint₂ s * y ∉ Set.range b0.1 := by
    rintro s ⟨i, e⟩
    have := doubledPoint_injective (u := u) (y := unitCirclePoint₂ s * y) b0.2
      (by rw [← norm_ne_zero_iff, norm_mul, norm_unitCirclePoint, one_mul]; simpa using hy0)
      (fun i hi => add_ne_of_norm_lt_norm_sub (by rw [norm_mul, norm_unitCirclePoint, one_mul]; exact hy i hi))
    exact absurd (@this (some i) none e) (by simp)
  let z : PuncturedLine b0 := ⟨b0.1 u + unitCirclePoint₂ 0 * y, hn 0⟩
  let γ : Path z z := ⟨⟨fun s => ⟨b0.1 u + unitCirclePoint₂ s * y, hn s⟩, (continuous_const.add
    ((continuous_unitCirclePoint.comp continuous_subtype_val).mul continuous_const)).subtype_mk _⟩, rfl,
    Subtype.ext (by simp [z, circle_param_zero, circle_param_one])⟩
  have hC : IsCuspLoop b0 u z (cls γ) := ⟨z, γ, fun k hk => by simpa [z, circle_param_zero] using hy k hk,
    fun s => by
      change b0.1 u + unitCirclePoint₂ s * y = b0.1 u + unitCirclePoint₂ s * (b0.1 u + unitCirclePoint₂ 0 * y - b0.1 u)
      rw [circle_param_zero]; ring, 1, P.one _, by simp⟩
  have := ((hB.on I).2 b0 z).2.2.1 u _ hC
  have e1 : inc b0 z = mk x := congrArg mk (Subtype.ext (by
    rw [hx]; funext o; cases o <;> simp [lineToConf, z, circle_param_zero, DoubledPoint]))
  obtain ⟨δ, H, rfl⟩ := hτ
  rwa [e1, gmap_cls_eq_cls_map, pathClass_eq_curveClass _ δ fun s => mk_eq_of_rep (h := fun s => DoubledPoint u b0.1 (unitCirclePoint₂ s * y)) H s
    (lineToConf b0 (γ s)) rfl] at this

theorem norm_mul_lt_of_norm_le_one {q : ℂ} {y : ℂ} {r : ℝ} (hq : ‖q‖ ≤ 1) (h : ‖y‖ < r) : ‖q * y‖ < r := by
  rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hq).trans_lt h

theorem norm_unitInterval_le_one (s : unitInterval) : ‖((s : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg s.2.1]; exact s.2.2

theorem unitCirclePoint_ne_zero (s : ℝ) : unitCirclePoint₂ s ≠ 0 := Complex.exp_ne_zero _

theorem exists_commute_gmap_fg_some_eq (hB : Base) {I : Type} [Finite I] [Nontrivial I] (u : I) {j : I ↪ Option I}
    (hj : j u = none) (hj' : ∀ i ≠ u, j i = some i) (b0 : PlaneConfiguration I) (y : ℂ) (hy0 : y ≠ 0)
    (hy : ∀ i ≠ u, ‖y‖ < ‖b0.1 i - b0.1 u‖) (x : PlaneConfiguration (Option I)) (hx : x.1 = DoubledPoint u b0.1 y)
    {k : ℕ} (hk : 0 < k) {w : G (M (Option I))} {σ : G (M I)}
    (hw : Cv (fun s => DoubledPoint u b0.1 (unitCirclePoint₂ (k * s) * y)) w)
    (hσ : Cv (fun q i => DoubledPoint u b0.1 (q * y) (j i)) σ) :
    (∀ g ∈ P (mk x) (mk x), Commute g w → σ * profinitePathMap (fg .some) g = profinitePathMap (fg j) g * σ) ∧
    ∀ h ∈ P (mk b0) (mk b0), ∃ g ∈ P (mk x) (mk x), Commute g w ∧ profinitePathMap (fg .some) g = h := by
  obtain ⟨φ, hφ, φ0, φ1⟩ := exists_continuous_scale_lt_norm_sub u b0 y hy
  have n1 : ∀ b : PlaneConfiguration I, (φ b : ℂ) * y ≠ 0 := fun b =>
    mul_ne_zero (Complex.ofReal_ne_zero.2 (φ1 b).1.ne') hy0
  have n2 : ∀ b : PlaneConfiguration I, ∀ i ≠ u, ‖(φ b : ℂ) * y‖ < ‖b.1 i - b.1 u‖ := fun b i hi => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (φ1 b).1]; exact (φ1 b).2 i hi
  have c1 : Continuous fun b : PlaneConfiguration I => (φ b : ℂ) * y :=
    (Complex.continuous_ofReal.comp hφ).mul continuous_const
  let l : C(ℝ, M (Option I)) := ModuliMapOfInjective (fun s => DoubledPoint u b0.1 (unitCirclePoint₂ s * y))
    (doubledPoint_cont u continuous_const (continuous_unitCirclePoint.mul continuous_const))
    (fun s => doubledPoint_injective b0.2 (mul_ne_zero (unitCirclePoint_ne_zero s) hy0) fun i hi =>
      add_ne_of_norm_lt_norm_sub (norm_mul_lt_of_norm_le_one (norm_unitCirclePoint s).le (hy i hi)))
  let γ : C(unitInterval, M (Option I)) := l.comp ⟨Subtype.val, continuous_subtype_val⟩
  have hτ : Cv (fun s => DoubledPoint u b0.1 (unitCirclePoint₂ s * y)) (curveClass₂ γ) :=
    ⟨γ, fun s => ⟨_, rfl, rfl⟩, rfl⟩
  have hwτ : w = curveClass₂ γ ^ k := by
    obtain ⟨δ, H, rfl⟩ := hw
    refine curveClass_eq_pow_of_periodic l (fun n s => moduliMapOfInjective_eq _ _ _ _ _ ?_) γ (fun _ => rfl) k δ fun s =>
      (mk_eq_of_rep (h := fun s => DoubledPoint u b0.1 (unitCirclePoint₂ (k * s) * y)) H s _ rfl).symm
    simp only [unitCirclePoint_nat_add]; rfl
  obtain ⟨x1, x2, x3⟩ := hB.cx I u (mk x) _ (isClusterTwist_doubledPoint hB u b0 y hy0 hy x hx hτ)
  have eb : fg .some (mk x) = mk b0 := congrArg mk (Subtype.ext (by
    funext i; exact congrFun hx (some i)))
  refine ⟨fun g hg hc => ?_, fun h hh => ?_⟩
  swap
  · obtain ⟨c, hc, e, e'⟩ := x3 h (by rw [eb]; exact mem_Pi.2 hh)
    exact ⟨c, mem_Pi.1 hc, hwτ ▸ Commute.pow_right e k, e'⟩
  have hgτ : Commute g (curveClass₂ γ) := x1 k hk g (mem_Pi.2 hg) (hwτ ▸ hc)
  obtain ⟨p, hp, ep⟩ := exists_profinitePathMap_mk_eq hB b0 (h := profinitePathMap (fg .some) g) (eb ▸ P.map _ hg)
  let κ : C(PlaneConfiguration I, M (Option I)) := ModuliMapOfInjective (fun b => DoubledPoint u b.1 (φ b * y))
    (doubledPoint_cont u continuous_subtype_val c1)
    (fun b => doubledPoint_injective b.2 (n1 b) fun i hi => add_ne_of_norm_lt_norm_sub (n2 b i hi))
  have κ0 : κ b0 = mk x := moduliMapOfInjective_eq _ _ _ _ _ (by simp [φ0, hx])
  have κ1 : profinitePathMap (fg .some) (profinitePathMap κ p) = profinitePathMap (fg .some) g := by
    rw [← profinitePathMap_comp, ← ep]; rfl
  have κ2 : curveClass₂ γ * profinitePathMap κ p = profinitePathMap κ p * curveClass₂ γ :=
    curveClass_mul_profinitePathMap_of_homotopy (ModuliMapOfInjective (fun x : unitInterval × PlaneConfiguration I => DoubledPoint u x.2.1 (unitCirclePoint₂ x.1 * (φ x.2 * y)))
      (doubledPoint_cont u (continuous_subtype_val.comp continuous_snd)
        ((continuous_unitCirclePoint.comp (continuous_subtype_val.comp continuous_fst)).mul (c1.comp continuous_snd)))
      (fun x => doubledPoint_injective x.2.2 (mul_ne_zero (unitCirclePoint_ne_zero _) (n1 _)) fun i hi =>
        add_ne_of_norm_lt_norm_sub (norm_mul_lt_of_norm_le_one (norm_unitCirclePoint _).le (n2 _ i hi)))) κ κ
      (fun b => moduliMapOfInjective_eq _ _ _ _ _ (by simp [circle_param_zero]))
      (fun b => moduliMapOfInjective_eq _ _ _ _ _ (by simp [circle_param_one])) γ γ
      (fun b => moduliMapOfInjective_eq _ _ _ _ _ (by simp [φ0]))
      (fun b => moduliMapOfInjective_eq _ _ _ _ _ (by simp [φ0])) hp
  have cq : Continuous fun s : unitInterval => ((s : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp continuous_subtype_val
  have τ1 : profinitePathMap (fg j) (curveClass₂ γ) = 1 := by
    obtain ⟨o, ho⟩ := exists_curve_class (fun _ => b0.1) continuous_const fun _ => b0.2
    have := curve_class_square_comm (fun q s i => DoubledPoint u b0.1 (q * (unitCirclePoint₂ s * y)) (j i))
      (continuous_doubledPoint_comp u j continuous_const ((cq.comp continuous_fst).mul
        ((continuous_unitCirclePoint.comp (continuous_subtype_val.comp continuous_snd)).mul continuous_const)))
      (fun q s => doubledPoint_comp_injective hj hj' b0.2 fun i hi => add_ne_of_norm_lt_norm_sub (norm_mul_lt_of_norm_le_one (norm_unitInterval_le_one q)
        (norm_mul_lt_of_norm_le_one (norm_unitCirclePoint _).le (hy i hi)))) ho (curve_class_forget j hτ) hσ hσ
      (fun s => by simp [doubledPoint_zero_eq hj hj']) (fun s => by simp)
      (fun s => by simp [circle_param_zero]) (fun s => by simp [circle_param_one])
    rw [curve_class_eq_one_of_const ho b0 fun _ => rfl, mul_one] at this
    exact (mul_eq_right.1 this.symm)
  have κ3 : σ * profinitePathMap mk p = profinitePathMap (fg j) (profinitePathMap κ p) * σ := by
    obtain ⟨δ, H, rfl⟩ := hσ
    have H' := mk_eq_of_rep (h := fun q i => DoubledPoint u b0.1 (q * y) (j i)) H
    rw [← profinitePathMap_comp]
    exact curveClass_mul_profinitePathMap_of_homotopy (ModuliMapOfInjective
      (fun (x : unitInterval × PlaneConfiguration I) i => DoubledPoint u x.2.1 ((x.1 : ℝ) * (φ x.2 * y)) (j i))
      (continuous_doubledPoint_comp u j (continuous_subtype_val.comp continuous_snd)
        ((cq.comp continuous_fst).mul (c1.comp continuous_snd)))
      (fun x => doubledPoint_comp_injective hj hj' x.2.2 fun i hi =>
        add_ne_of_norm_lt_norm_sub (norm_mul_lt_of_norm_le_one (norm_unitInterval_le_one _) (n2 _ i hi)))) mk ((fg j).comp κ)
      (fun b => moduliMapOfInjective_eq _ _ _ _ _ (by simp [doubledPoint_zero_eq hj hj']))
      (fun b => moduliMapOfInjective_eq _ _ _ _ _ (by simp [forgetConfiguration])) δ δ
      (fun b => H' _ _ (by simp [φ0])) (fun b => H' _ _ (by simp [φ0])) hp
  have hκ : profinitePathMap κ p ∈ P (mk x) (mk x) := κ0 ▸ P.map κ hp
  obtain ⟨m, hm⟩ := x2 (g * (profinitePathMap κ p)⁻¹) (mem_Pi.2 (P.mul hg (P.inv hκ)))
    (hgτ.mul_left (Commute.inv_left κ2.symm)) (by rw [map_mul, map_inv, κ1, mul_inv_cancel])
  have := map_zp_eq_one_of_map_eq_one (profinitePathMap (fg j)) τ1 m
  rw [← hm, map_mul, map_inv, mul_inv_eq_one] at this
  rw [this, ← ep, κ3]

theorem exists_uniform_scale_lt_norm_sub {I : Type} [Finite I] {u : I} {b : ℂ → I → ℂ} {v : ℂ → ℂ} {S : Set ℂ}
    (hS : IsCompact S) (hb : ContinuousOn b S) (hv : ContinuousOn v S)
    (hi : ∀ z ∈ S, Function.Injective (b z)) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ i ≠ u, ∀ z ∈ S, η * ‖v z‖ < ‖b z i - b z u‖ := by
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hv
  have h1 : ∀ᶠ η : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ i ≠ u, ∀ z ∈ S, η * ‖v z‖ < ‖b z i - b z u‖ := by
    refine Filter.eventually_all.2 fun i => ?_
    by_cases h : i = u
    · exact Filter.Eventually.of_forall fun _ h' => (h' h).elim
    obtain ⟨m, hm, hm'⟩ := hS.exists_forall_le' (f := fun z => ‖b z i - b z u‖) (a := 0)
      ((continuousOn_pi.1 hb i).sub (continuousOn_pi.1 hb u)).norm
      fun z hz => norm_pos_iff.2 (sub_ne_zero.2 fun e => h (hi z hz e))
    have t : Filter.Tendsto (fun η : ℝ => η * C) (nhds 0) (nhds 0) :=
      (continuous_id.mul continuous_const).tendsto' _ _ (by simp)
    filter_upwards [nhdsWithin_le_nhds (t.eventually (gt_mem_nhds hm)), self_mem_nhdsWithin]
      with η h1 h2 _ z hz
    exact ((mul_le_mul_of_nonneg_left (hC z hz) (le_of_lt h2)).trans_lt h1).trans_le (hm' z hz)
  obtain ⟨η, h, h'⟩ := (h1.and (Ioc_mem_nhdsGT (zero_lt_one' ℝ))).exists
  exact ⟨η, h'.1, h'.2, h⟩

theorem arc_loop_conj_pow_small_twist (hB : Base) {I : Type} [Finite I] [Nontrivial I] {u : I} {k : ℕ}
    {f : ℂ → Option I → ℂ} {j : I ↪ Option I} {a : PlaneConfiguration (Option I)} {z : G (M (Option I))}
    {r1 r2 : G (M I)} (hk : 0 < k) (hf : Arc f u k) (hj : j u = none)
    (hj' : ∀ i ≠ u, j i = some i) (ha : a.1 = f 1) (hz : Cv (fun s => f (unitCirclePoint₂ s)) z)
    (h1 : Cv (fun s i => f (1 - s) (some i)) r1) (h2 : Cv (fun s i => f (1 - s) (j i)) r2) :
    ∃ b : M I, r1 ∈ P (fg .some (mk a)) b ∧ r2 ∈ P (fg j (mk a)) b ∧ z ∈ P (mk a) (mk a) ∧
      (∀ g ∈ P (mk a) (mk a), Commute g z →
        r1 * profinitePathMap (fg .some) g * r1⁻¹ = r2 * profinitePathMap (fg j) g * r2⁻¹) ∧
      ∀ h ∈ P b b, ∃ g ∈ P (mk a) (mk a), Commute g z ∧ r1 * profinitePathMap (fg .some) g * r1⁻¹ = h := by
  obtain ⟨v, vc, v0, hv⟩ := hf.ord
  have bi : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, Function.Injective fun i => f z (some i) := by
    intro z hz
    by_cases e : z = 0
    · subst e; exact hf.inj0
    · exact (hf.inj z hz e).comp (Option.some_injective I)
  have bc : ContinuousOn (fun z i => f z (some i)) (Metric.closedBall (0 : ℂ) 1) :=
    continuousOn_pi.2 fun i => continuousOn_pi.1 hf.cont (some i)
  have vn : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, v z ≠ 0 := by
    intro z hz e
    by_cases e' : z = 0
    · exact v0 (e' ▸ e)
    · have := hv z hz
      rw [e, mul_zero, sub_eq_zero] at this
      exact absurd (hf.inj z hz e' this) (by simp)
  have fe : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      DoubledPoint u (fun i => f z (some i)) (z ^ k * v z) = f z := by
    intro z hz
    funext o
    cases o with
    | none => simp [DoubledPoint, ← hv z hz]
    | some i => rfl
  obtain ⟨η, η0, η1, hη⟩ := exists_uniform_scale_lt_norm_sub (u := u) (isCompact_closedBall (0 : ℂ) 1) bc vc bi
  have zm : ∀ (r : unitInterval) (s : ℝ),
      (1 - ((r : ℝ) : ℂ)) * unitCirclePoint₂ s ∈ Metric.closedBall (0 : ℂ) 1 := by
    intro r s
    have := norm_unitInterval_le_one (unitInterval.symm r)
    rw [mem_closedBall_zero_iff, norm_mul, norm_unitCirclePoint, mul_one]
    simpa using this
  let Y : ℝ → ℝ → ℝ → ℂ := fun r s q =>
    ((max ((1 - r) ^ k) (q * η) : ℝ) : ℂ) * unitCirclePoint₂ (k * s) * v ((1 - r) * unitCirclePoint₂ s)
  let Φ : ℝ → ℝ → ℝ → Option I → ℂ := fun r s q =>
    DoubledPoint u (fun i => f ((1 - r) * unitCirclePoint₂ s) (some i)) (Y r s q)
  have Φc : Continuous fun x : unitInterval × ℝ × ℝ => Φ x.1 x.2.1 x.2.2 := by
    have cc := continuous_unitCirclePoint
    have zc : Continuous fun x : unitInterval × ℝ × ℝ => (1 - ((x.1 : ℝ) : ℂ)) * unitCirclePoint₂ x.2.1 := by
      fun_prop
    refine doubledPoint_cont u (bc.comp_continuous zc fun x => zm _ _)
      (Continuous.mul ?_ (vc.comp_continuous zc fun x => zm _ _))
    fun_prop
  have Yb : ∀ (r s q : ℝ), q * η ≤ (1 - r) ^ k →
      Y r s q = ((1 - r) * unitCirclePoint₂ s) ^ k * v ((1 - r) * unitCirclePoint₂ s) := by
    intro r s q h
    simp only [Y, max_eq_left h, unitCirclePoint_nat_mul, mul_pow]
    push_cast; ring
  have Φb : ∀ (r : unitInterval) (s q : ℝ), q * η ≤ (1 - r) ^ k →
      Φ r s q = f ((1 - ((r : ℝ) : ℂ)) * unitCirclePoint₂ s) := fun r s q h => by
    simp only [Φ, Yb r s q h]; exact fe _ (zm r s)
  have Yg : ∀ (r : unitInterval) (s : ℝ) (q : unitInterval), ∀ i ≠ u,
      f ((1 - ((r : ℝ) : ℂ)) * unitCirclePoint₂ s) (some u) + Y r s q ≠ f ((1 - ((r : ℝ) : ℂ)) * unitCirclePoint₂ s) (some i) := by
    intro r s q i hi
    have q0 : 0 ≤ q * η := mul_nonneg q.2.1 η0.le
    rcases lt_or_ge (q * η) ((1 - r) ^ k) with h | h
    · intro e
      have e1 := congrFun (Φb r s q h.le) none
      have n : (1 - ((r : ℝ) : ℂ)) * unitCirclePoint₂ s ≠ 0 := by
        refine mul_ne_zero (fun e => ?_) (unitCirclePoint_ne_zero s)
        have : (1 - r : ℝ) = 0 := by exact_mod_cast e
        rw [this, zero_pow hk.ne'] at h
        exact absurd h q0.not_gt
      exact absurd (hf.inj _ (zm r s) n (e1.symm.trans e)) (by simp)
    · refine add_ne_of_norm_lt_norm_sub (b := fun i => f ((1 - ((r : ℝ) : ℂ)) * unitCirclePoint₂ s) (some i))
        (lt_of_le_of_lt ?_ (hη i hi _ (zm r s)))
      simp only [Y, max_eq_right h, norm_mul, norm_unitCirclePoint, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg q.2.1, abs_of_pos η0]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left η0.le q.2.2) (norm_nonneg _)
  have Φi : ∀ (r : unitInterval) (s : ℝ), Function.Injective (Φ r s 1) := fun r s =>
    doubledPoint_injective (bi _ (zm r s)) (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2
      (lt_max_of_lt_right (by simpa using η0)).ne') (unitCirclePoint_ne_zero _)) (vn _ (zm r s))) (Yg r s 1)
  have Φj : ∀ r q : unitInterval, Function.Injective fun i => Φ r 0 q (j i) := fun r q =>
    doubledPoint_comp_injective hj hj' (bi _ (zm r 0)) (Yg r 0 q)
  let b0 : PlaneConfiguration I := ⟨_, hf.inj0⟩
  have Φ1 : ∀ s q : ℝ, 0 ≤ q → Φ 1 s q = DoubledPoint u b0.1 (q * (unitCirclePoint₂ (k * s) * (η * v 0))) := by
    intro s q hq
    simp only [Φ, Y, b0, Complex.ofReal_one, sub_self, zero_mul, zero_pow hk.ne',
      max_eq_right (mul_nonneg hq η0.le)]
    congr 1; push_cast; ring
  have Φ0 : ∀ s q : ℝ, q ≤ 1 → Φ 0 s q = f (unitCirclePoint₂ s) := by
    intro s q hq
    have := Φb 0 s q (by simpa using (mul_le_of_le_one_left η0.le hq).trans η1)
    simpa using this
  let x : PlaneConfiguration (Option I) := ⟨Φ 1 0 1, Φi 1 0⟩
  obtain ⟨ρ, hρ⟩ := exists_curve_class (fun r => Φ r 0 1)
    (Φc.comp (f := fun r => (r, 0, 1)) (by fun_prop)) fun r => Φi r 0
  obtain ⟨w, hw⟩ := exists_curve_class (fun s => Φ 1 s 1)
    (Φc.comp (f := fun s : unitInterval => (1, (s : ℝ), 1)) (by fun_prop)) fun s => Φi 1 s
  obtain ⟨σ, hσ⟩ := exists_curve_class (fun q i => Φ 1 0 q (j i)) (continuous_pi fun i =>
    (continuous_apply (j i)).comp (Φc.comp (f := fun q : unitInterval => (1, 0, (q : ℝ))) (by fun_prop)))
    fun q => Φj 1 q
  obtain ⟨o, ho⟩ := exists_curve_class (fun _ => (forgetConfiguration j a).1) continuous_const fun _ => (forgetConfiguration j a).2
  have s1 : ρ * z = w * ρ := curve_class_square_comm (fun r s => Φ r s 1)
    (Φc.comp (f := fun x : unitInterval × unitInterval => (x.1, (x.2 : ℝ), 1)) (by fun_prop))
    (fun r s => Φi r s) hz hw hρ hρ (fun s => Φ0 s 1 le_rfl) (fun s => rfl) (fun s => rfl)
    (fun s => by simp only [Φ, Y, unitCirclePoint_nat_mul, circle_param_zero, circle_param_one])
  have s2 : σ * r2 = profinitePathMap (fg j) ρ * o := curve_class_square_comm (fun q r i => Φ r 0 q (j i))
    (continuous_pi fun i => (continuous_apply (j i)).comp
      (Φc.comp (f := fun x : unitInterval × unitInterval => (x.2, 0, (x.1 : ℝ))) (by fun_prop)))
    (fun q r => Φj r q) h2 (curve_class_forget j hρ) ho hσ
    (fun r => by
      simp only [Φb r 0 0 (by simpa using pow_nonneg (sub_nonneg.2 r.2.2) k), circle_param_zero, mul_one])
    (fun r => rfl) (fun q => by simp only [Φ0 0 q q.2.2, circle_param_zero, ← ha]; rfl) (fun q => rfl)
  rw [curve_class_eq_one_of_const ho (forgetConfiguration j a) fun _ => rfl, mul_one] at s2
  have s3 : profinitePathMap (fg .some) ρ = r1 := curve_class_unique (curve_class_forget _ hρ) h1 fun r => by
    simp only [Φ, circle_param_zero, mul_one]; rfl
  have mρ : ρ ∈ P (mk a) (mk x) :=
    curve_class_mem_paths hρ a x (by simp only [Φ0 0 1 le_rfl, circle_param_zero, ha]) rfl
  obtain ⟨d1, d2⟩ := exists_commute_gmap_fg_some_eq hB u hj hj' b0 (η * v 0)
    (mul_ne_zero (Complex.ofReal_ne_zero.2 η0.ne') v0)
    (fun i hi => by simpa [abs_of_pos η0] using hη i hi 0 (by simp)) x
    (by simp [x, Φ1 0 1 zero_le_one, circle_param_zero]) hk (w := w) (σ := σ)
    (by simpa only [Φ1 _ 1 zero_le_one, Complex.ofReal_one, one_mul] using hw)
    (by
      obtain ⟨γ, H, e⟩ := hσ
      refine ⟨γ, fun q => ?_, e⟩
      simpa only [Φ1 0 q q.2.1, mul_zero, circle_param_zero, one_mul] using H q)
  have ew : w = ρ * z * ρ⁻¹ := by rw [s1]; group
  refine ⟨mk b0, curve_class_mem_paths h1 (forgetConfiguration .some a) b0 (by simp [forgetConfiguration, ha]) (by simp [b0]),
    curve_class_mem_paths h2 (forgetConfiguration j a) b0 (by simp [forgetConfiguration, ha]) ?_,
    curve_class_mem_paths hz a a (by simp [ha, circle_param_zero]) (by simp [ha, circle_param_one]),
    fun g hg hc => ?_, fun h hh => ?_⟩
  · have := fe 0 (by simp)
    rw [zero_pow hk.ne', zero_mul] at this
    simp only [Complex.ofReal_one, sub_self]
    rw [← this]
    exact (doubledPoint_zero_eq hj hj' _).symm
  · have := d1 (ρ * g * ρ⁻¹) (P.mul (P.mul mρ hg) (P.inv mρ)) (ew ▸ hc.conj ρ)
    simp only [map_mul, map_inv, s3, ← s2] at this
    rw [← mul_right_inj σ, this]; group
  · obtain ⟨g, hg, hc, e⟩ := d2 h hh
    refine ⟨ρ⁻¹ * g * ρ, P.mul (P.mul (P.inv mρ) hg) mρ, ?_, ?_⟩
    · have := hc.conj ρ⁻¹
      rw [ew] at this
      simpa [mul_assoc] using this
    · simp only [map_mul, map_inv, s3, e]; group

theorem gauge_limit_of_base (hB : Base) : GaugeAtArcLimit := by
  intro m B hs I _ u k f f' j a a' c z z' c1 c2 r1 r2 r1' r2' hk hf hf' hj hj' ha ha' hc hz hz' he
    hc1 o1 hc2 o2 h1 h1' h2 h2'
  rcases subsingleton_or_nontrivial I with hI | hI
  · have one : ∀ p : G (M I), p = 1 := fun p => by
      rw [← gmap_id_apply p]
      refine gmap_eq_one_of_const _ (mk (forgetConfiguration .some a)) ?_ p
      rintro ⟨b⟩
      exact Quotient.sound ⟨1, a.1 (some u) - b.1 u, one_ne_zero, fun i => by
        rw [Subsingleton.elim i u]; simp [forgetConfiguration]⟩
    rw [one (mv B c1 r1 r1'), one (mv B c2 r2 r2')]
  obtain ⟨b, m1, m2, mz, t, -⟩ := arc_loop_conj_pow_small_twist hB hk hf hj hj' ha hz h1 h2
  obtain ⟨b', m1', m2', -, t', s'⟩ := arc_loop_conj_pow_small_twist hB hk hf' hj hj' ha' hz' h1' h2'
  have d1 : mv B c1 r1 r1' ∈ P b b' :=
    P.mul (P.mul m1' hc1) (P.inv ((hs.bij I _ _).mapsTo m1))
  have d2 : mv B c2 r2 r2' ∈ P b b' :=
    P.mul (P.mul m2' hc2) (P.inv ((hs.bij I _ _).mapsTo m2))
  rw [← mul_inv_eq_one]
  refine hB.ce I b' _ (mem_Pi.2 (P.mul d1 (P.inv d2))) fun h hh => ?_
  obtain ⟨g', hg', cg', e'⟩ := s' h (mem_Pi.1 hh)
  obtain ⟨g, hg, eg⟩ := (hs.bij _ (mk a) (mk a)).surjOn (P.mul (P.mul (P.inv hc) hg') hc)
  have tg : tr B c c g = g' := by rw [tr, eg]; group
  have cl : Commute g' (tr B c c z) := by
    rw [he]
    exact ((commute_zp_right cg' m).mul_right (commute_zp_right cg' m)).mul_right cg'
  have cg : Commute g z := by
    refine (hs.bij _ (mk a) (mk a)).injOn (P.mul hg mz) (P.mul mz hg) ?_
    have := (cl.conj c⁻¹).eq
    rw [← tg] at this
    simpa [tr, mul_assoc] using this
  have e1 := o1 g (mem_Pi.2 hg)
  have e2 := o2 g (mem_Pi.2 hg)
  rw [tg, tr] at e1 e2
  have e3 := congrArg (B I) (t g hg cg)
  simp only [map_mul, map_inv] at e3
  have e4 := t' g' hg' cg'
  have f1 : h = mv B c1 r1 r1' * (B I r1 * B I (profinitePathMap (fg .some) g) * (B I r1)⁻¹) *
      (mv B c1 r1 r1')⁻¹ := by rw [← e', e1, mv]; group
  have f2 : h = mv B c2 r2 r2' * (B I r1 * B I (profinitePathMap (fg .some) g) * (B I r1)⁻¹) *
      (mv B c2 r2 r2')⁻¹ := by rw [← e', e4, e2, e3, mv]; group
  conv_lhs => rw [f2]
  conv_rhs => rw [f1]
  group


end PadicSections.GrothendieckTeichmullerTheory
