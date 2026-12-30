import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Lemmas.Part11

noncomputable section
namespace ProPGrothendieck.IR.J2
open Multiplicative Filter Topology
open AbsoluteGrothendieck.SecondMomentDistributions (IsHom)
variable {p : ℕ} [hp : Fact p.Prime]
theorem continuous_padicInt_hom_eq_mul (h : Multiplicative ℤ_[p] →* Multiplicative ℤ_[p]) (c : Continuous h) (s : ℤ_[p]) : (h (ofAdd s)).toAdd = s * (h (ofAdd 1)).toAdd :=
  congrFun (PadicInt.denseRange_natCast.equalizer (g := fun s => (h (ofAdd s)).toAdd) (h := fun s => s * (h (ofAdd 1)).toAdd) (continuous_toAdd.comp (c.comp continuous_ofAdd)) (by fun_prop)
    (funext fun n => by simp only [Function.comp]; rw [← nsmul_one, ofAdd_nsmul, map_pow, toAdd_pow, smul_one_mul])) s
theorem padicInt_character_mul_eq_one {ψ : Multiplicative ℤ_[p] →* ℂ_[p]} (c : Continuous ψ) {s : ℤ_[p]} (h : ψ (ofAdd s) = 1) (t : ℤ_[p]) : ψ (ofAdd (t * s)) = 1 :=
  congrFun (PadicInt.denseRange_natCast.equalizer (g := fun t => ψ (ofAdd (t * s))) (h := fun _ => 1) (c.comp (continuous_ofAdd.comp (by fun_prop))) continuous_const
    (funext fun n => by simp only [Function.comp]; rw [← nsmul_eq_mul, ofAdd_nsmul, map_pow, h, one_pow])) t
theorem exists_period_of_isLocallyConstant_character {ψ : Multiplicative ℤ_[p] →* ℂ_[p]} (c : IsLocallyConstant ψ) (u : ℤ_[p]ˣ) : ∃ n ≠ 0, ∀ s, ψ (ofAdd ((u ^ n : ℤ_[p]ˣ) * s)) = ψ (ofAdd s) := by
  obtain ⟨m, n, l, e⟩ := c.range_finite.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => ψ (ofAdd (u ^ n : ℤ_[p]ˣ).1)) fun n => Set.mem_range_self _
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt l
  have : ψ (ofAdd ((u ^ (m + k + 1) : ℤ_[p]ˣ).1 + -(u ^ m : ℤ_[p]ˣ).1)) = 1 := by rw [ofAdd_add, map_mul, ← e, ← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, map_one]
  refine ⟨k + 1, k.succ_ne_zero, fun s => ?_⟩
  rw [← mul_one (ψ (ofAdd s)), ← padicInt_character_mul_eq_one c.continuous this (s * (u ^ m)⁻¹.1), ← map_mul, ← ofAdd_add, add_assoc, pow_add u m, Units.val_mul]
  congr 2
  linear_combination (s - s * (u ^ (k + 1) : ℤ_[p]ˣ).1) * (u ^ m).inv_mul
variable (Y : InertiaTripod p)
theorem continuous_tripod_action (e : Y.H) : Continuous (Y.τ e) := Y.ct.1.comp (Continuous.prodMk_right e)
theorem character_cusp_eq_mul_generator (l : Y.T →* Multiplicative ℤ_[p]) (c : Continuous l) (i s) : (l (Y.S.c i (ofAdd s))).toAdd = s * (l (Y.x i)).toAdd :=
  continuous_padicInt_hom_eq_mul (l.comp (Y.S.c i).toMonoidHom) (c.comp (Y.S.c i).continuous) s
theorem character_action_eq_mul (l : Y.T →* Multiplicative ℤ_[p]) (c : Continuous l) (e y) : (l (Y.τ e y)).toAdd = Y.η e * (l y).toAdd :=
  tr_eq Y (F := fun y => (l (Y.τ e y)).toAdd) (G := fun y => Y.η e * (l y).toAdd) (f := fun i _ => Y.η e * (l (Y.x i.castSucc)).toAdd)
    (isClosed_eq (continuous_toAdd.comp (c.comp (continuous_tripod_action Y e))) (continuous_const.mul (continuous_toAdd.comp c))) (by simp)
    (fun i y => by rw [map_mul, map_mul, toAdd_mul, ← isConj_iff_eq.1 (l.map_isConj (Y.ex e i.castSucc)), character_cusp_eq_mul_generator Y l c]) (fun i y => by rw [map_mul, toAdd_mul, mul_add]) y
theorem exists_padic_character_with_generator_values (a : Fin 2 → ℤ_[p]) : ∃ l : Y.T →* Multiplicative ℤ_[p], Continuous l ∧ ∀ i : Fin 2, (l (Y.x i.castSucc)).toAdd = a i := by
  obtain ⟨F, c, o, h⟩ := tr_int Y ⟨⊤, Subgroup.normal_top⟩ fun i _ => a i
  exact ⟨⟨⟨fun y => ofAdd (F y), o⟩, fun u => tr_eq Y (F := fun y => F (u * y)) (G := fun y => F u + F y) (f := fun i _ => a i) (isClosed_eq (by fun_prop) (by fun_prop)) (by simp [o])
    (fun i y => by rw [← mul_assoc, h]) fun i y => by rw [h, add_assoc]⟩, continuous_ofAdd.comp c, fun i => show F _ = _ by simpa [o] using h i 1⟩
theorem exists_openNormalSubgroup_invariant {R : Type} {f : Y.T → R} (c : IsLocallyConstant f) : ∃ N : OpenNormalSubgroup Y.T, ∀ n ∈ N, ∀ y, f (n * y) = f y := by
  have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : Y.T)) (P := fun n y => f (n * y) = f y) fun y _ =>
    (((c.comp_continuous continuous_mul).prodMk (c.comp_continuous continuous_snd)) {z | z.1 = z.2}).mem_nhds (congrArg f (one_mul y))
  obtain ⟨U, a, b, o⟩ := mem_nhds_iff.1 this
  obtain ⟨N, h⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one b o
  exact ⟨N, fun n m y => a (h m) y trivial⟩
def ZlD (D : Module.End ℂ_[p] (Y.T → ℂ_[p])) : Prop := ∀ (N : OpenNormalSubgroup Y.T) f, (∀ n ∈ N, ∀ y, f (n * y) = f y) → Zn N (D f) ∧ (∀ (i : Fin 2) y, D f (y * Y.x i.castSucc) = D f y + ![f, 0] i y) ∧
  ∀ A : AddSubgroup ℂ_[p], IsClosed (A : Set ℂ_[p]) → (∀ y, f y ∈ A) → ∀ y, D f y ∈ A
theorem homLinearity_D (tr : ProPGrothendieck.IR.J2.TripodTreeStatement) : ∃ D, ZlD Y D := by
  let W : Submodule ℂ_[p] (Y.T → ℂ_[p]) := ⟨⟨⟨{F | Continuous F ∧ F 1 = 0 ∧ ∀ y, F (y * Y.x 1) = F y}, fun a b => ⟨a.1.add b.1, by simp [a.2.1, b.2.1], fun y => by simp [a.2.2, b.2.2]⟩⟩,
    continuous_const, rfl, fun _ => rfl⟩, fun c _ a => ⟨a.1.const_smul c, by simp [a.2.1], fun y => by simp [a.2.2]⟩⟩
  obtain ⟨g, hg⟩ := ((LinearMap.funLeft ℂ_[p] ℂ_[p] (· * Y.x 0) - .id) ∘ₗ W.subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun F h => Subtype.ext (funext
    (tr_eq Y (G := 0) (f := 0) (isClosed_eq F.2.1 continuous_const) F.2.2.1 (Fin.forall_fin_two.2 ⟨fun y => (sub_eq_zero.1 (congrFun h y)).trans (add_zero _).symm, fun y => (F.2.2.2 y).trans (add_zero _).symm⟩) (by simp))))
  refine ⟨W.subtype ∘ₗ g, fun N f h => ?_⟩
  obtain ⟨⟨F, ⟨a, b⟩, -⟩, c⟩ := tr p Y N ![f, 0] (Fin.forall_fin_two.2 ⟨h, fun _ _ _ => rfl⟩)
  have e : (W.subtype ∘ₗ g) f = F := (congrArg (W.subtype ∘ₗ g) (funext fun y => eq_sub_of_add_eq' (b 0 y).symm)).trans
    (congrArg Subtype.val (LinearMap.congr_fun hg ⟨F, a.1, a.2.1, fun y => (b 1 y).trans (add_zero _)⟩))
  rw [e]
  exact ⟨a, b, fun A o m => c F a b A o (Fin.forall_fin_two.2 ⟨m, fun _ => A.zero_mem⟩)⟩
variable {Y} {D : Module.End ℂ_[p] (Y.T → ℂ_[p])} (hD : ZlD Y D)
include hD
theorem derivative_eq_mul_of_forall_hom {N : OpenNormalSubgroup Y.T} {f : Y.T → ℂ_[p]} (h : ∀ n ∈ N, ∀ y, f (n * y) = f y) (fi : (Set.range f).Finite) {d d' : Y.T} {u : ℤ_[p]} (e : ∀ lam, IsHom p N.toSubgroup lam → lam d' = u * lam d) :
    D f d' = algebraMap ℚ_[p] _ u * D f d := by
  classical
  let ι : ℤ_[p] →+* ℂ_[p] := (algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom
  have is : Isometry ι := AddMonoidHomClass.isometry_of_norm ι fun x => norm_algebraMap' ℂ_[p] (x : ℚ_[p])
  rw [show f = ∑ c ∈ fi.toFinset, c • fun y => if f y = c then 1 else 0 from funext fun y => by simp [Finset.sum_apply], map_sum, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  obtain ⟨a, -, b⟩ := hD N (fun y => if f y = c then 1 else 0) fun n m y => by rw [h n m]
  choose lam hl using b ι.range.toAddSubgroup (isCompact_range is.continuous).isClosed fun y => by
    split_ifs
    exacts [ι.range.one_mem, ι.range.zero_mem]
  rw [map_smul, Pi.smul_apply, Pi.smul_apply, ← hl, ← hl, e lam ⟨(is.isEmbedding.continuous_iff.2 (by convert a.1 using 1; exact funext hl)).continuousOn,
    fun x m y _ => is.injective (by rw [map_add, hl, hl, hl, a.2.2 x m])⟩, map_mul, mul_smul_comm]
  rfl
theorem spansTwistedCohomology_and_eigen_mod_coboundaries_key (du : TripodCohomologyDuality) {ψ ψ' : Y.T →* ℂ_[p]} (c : IsLocallyConstant ψ) (m : ψ * ψ' = 1) (x : ψ (Y.x 1) ≠ 1) {N : OpenNormalSubgroup Y.T} (k : ∀ n ∈ N, ψ n = 1) {e d} (dN : d ∈ N) (s : ∀ y, ψ (Y.τ e y) = ψ y)
    (ev : ∀ lam, IsHom p N.toSubgroup lam → lam (Y.τ e d) = Y.η e * lam d) (n : D ψ d ≠ 0) : SpansTwistedCohomology ψ (D ψ) ∧ D ψ ∘ Y.τ e - Y.e e • D ψ ∈ TwistedCoboundaries ψ := by
  have h : ∀ n ∈ N, ∀ y, ψ (n * y) = ψ y := fun n o y => by rw [map_mul, k n o, one_mul]
  obtain ⟨a, b, -⟩ := hD N ψ h
  have a1 := a.1
  have cy : ∀ u v, D ψ (u * v) = D ψ u + ψ u * D ψ v := fun u => tr_eq Y (F := fun y => D ψ (u * y)) (G := fun y => D ψ u + ψ u * D ψ y) (f := fun i y => ![⇑ψ, 0] i (u * y))
    (isClosed_eq (by fun_prop) (by fun_prop)) (by simp [a.2.1]) (fun i y => by rw [← mul_assoc, b]) fun i y => by
      rw [b, mul_add, add_assoc]
      fin_cases i <;> simp
  have z : ∀ F ∈ TwistedCoboundaries ψ, F d = 0 := fun F o => by
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 o
    simp [k d dN]
  have l : SpansTwistedCohomology ψ (D ψ) := ⟨c, fun o => x (by rw [o]; rfl), Submodule.subset_span ⟨a1, cy⟩, fun o => n (z _ o)⟩
  obtain ⟨t, o, -⟩ := ((du p Y ψ ψ' c l.2.1 m).2 _ l).1 (D ψ ∘ Y.τ e) (Submodule.subset_span ⟨a1.comp (continuous_tripod_action Y e), fun u v => by simp only [Function.comp, map_mul, cy, s]⟩)
  obtain rfl : Y.e e = t := mul_right_cancel₀ n ((derivative_eq_mul_of_forall_hom hD h c.range_finite ev).symm.trans (sub_eq_zero.1 (z _ o)))
  exact ⟨l, o⟩
omit hD
theorem stableLinesOverCusps_of (mz : NoInvariantMeasure) (tr : ProPGrothendieck.IR.J2.TripodTreeStatement) (du : TripodCohomologyDuality) : StableLinesOverCusps := by
  intro p hp Y e inf d zz
  obtain ⟨A, a1, a2⟩ := exists_padic_character_with_generator_values Y ![1, 0]
  obtain ⟨B, b1, b2⟩ := exists_padic_character_with_generator_values Y ![0, 1]
  have dc : ∀ l : Y.T →* Multiplicative ℤ_[p], Continuous l → (l d).toAdd = (A d).toAdd * (l (Y.x 0)).toAdd + (B d).toAdd * (l (Y.x 1)).toAdd := fun l c =>
    tr_eq Y (F := fun y => (l y).toAdd) (G := fun y => (A y).toAdd * (l (Y.x 0)).toAdd + (B y).toAdd * (l (Y.x 1)).toAdd) (f := fun i _ => (l (Y.x i.castSucc)).toAdd)
      (isClosed_eq (continuous_toAdd.comp c) (((continuous_toAdd.comp a1).mul continuous_const).add ((continuous_toAdd.comp b1).mul continuous_const))) (by simp)
      (fun i y => by rw [map_mul, toAdd_mul]) (fun i y => by
        rw [map_mul A, map_mul B, toAdd_mul, toAdd_mul, a2, b2]
        fin_cases i <;> simp <;> ring) d
  have x2 : ∀ l : Y.T →* Multiplicative ℤ_[p], (l (Y.x 0)).toAdd + (l (Y.x 1)).toAdd + (l (Y.x 2)).toAdd = 0 := fun l => by
    rw [← toAdd_mul, ← toAdd_mul, ← map_mul, ← map_mul, show Y.x 0 * Y.x 1 * Y.x 2 = 1 by simpa [CuspidalExtension.rel, mul_assoc] using Y.S.one, map_one, toAdd_one]
  by_cases h0 : (B d).toAdd = 0
  · exact ⟨0, A d, fun l c => toAdd.injective ((dc l c).trans (by rw [h0, zero_mul, add_zero]; exact (character_cusp_eq_mul_generator Y l c 0 _).symm))⟩
  by_cases h2 : (A d).toAdd - (B d).toAdd = 0
  · exact ⟨2, ofAdd (-(A d).toAdd), fun l c => toAdd.injective ((dc l c).trans (by rw [character_cusp_eq_mul_generator Y l c 2]; linear_combination (A d).toAdd * x2 l - (l (Y.x 1)).toAdd * h2))⟩
  refine ⟨1, B d, fun l c => toAdd.injective ((dc l c).trans ?_)⟩
  rw [show (A d).toAdd = 0 from by_contra fun h1 => ?_, zero_mul, zero_add]
  · exact (character_cusp_eq_mul_generator Y l c 1 _).symm
  clear c l
  obtain ⟨l, c, hl⟩ := exists_padic_character_with_generator_values Y ![(B d).toAdd, -(A d).toAdd]
  have l0 : (l (Y.x 0)).toAdd = (B d).toAdd := hl 0
  have l1 : (l (Y.x 1)).toAdd = -(A d).toAdd := hl 1
  have ld : l d = 1 := toAdd.injective ((dc l c).trans (by rw [l0, l1, toAdd_one]; ring))
  obtain ⟨k, w, hw⟩ := IsDiscreteValuationRing.associated_pow_irreducible (x := ∏ i, (l (Y.x i)).toAdd) (by
    rw [Fin.prod_univ_three, show (l (Y.x 2)).toAdd = (A d).toAdd - (B d).toAdd by linear_combination x2 l - l0 - l1, l0, l1]
    exact mul_ne_zero (mul_ne_zero h0 (neg_ne_zero.2 h1)) h2) PadicInt.irreducible_p
  obtain ⟨D, hD⟩ := homLinearity_D Y tr
  let μ := LinearMap.proj (R := ℂ_[p]) (φ := fun _ => ℂ_[p]) d ∘ₗ D
  obtain ⟨R, hR⟩ : ∃ R : (Multiplicative ℤ_[p] → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], ∀ g, R g = D (fun y => D (fun z => g (l (y * z⁻¹))) d) d :=
    ⟨μ ∘ₗ LinearMap.pi fun y => μ ∘ₗ LinearMap.funLeft _ _ fun z => l (y * z⁻¹), fun _ => rfl⟩
  have rm : ∀ ψ : Multiplicative ℤ_[p] →* ℂ_[p], R ψ = D (ψ.comp l⁻¹) d * D (ψ.comp l) d := fun ψ => by
    rw [hR, ← smul_eq_mul, ← Pi.smul_apply, ← map_smul]
    refine congrArg (D · d) (funext fun y => ?_)
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, ← smul_eq_mul, ← Pi.smul_apply, ← map_smul]
    exact congrArg (D · d) (funext fun z => by simp)
  have bd : ∀ (N : OpenNormalSubgroup Y.T) f, (∀ n ∈ N, ∀ y, f (n * y) = f y) → (∀ y, ‖f y‖ ≤ 1) → ‖D f d‖ ≤ 1 := fun N f h o => mem_closedBall_zero_iff.1
    ((hD N f h).2.2 (IsUltrametricDist.closedBall_openAddSubgroup ℂ_[p] one_pos).toAddSubgroup Metric.isClosed_closedBall (fun y => mem_closedBall_zero_iff.2 (o y)) d)
  have : MeasureValuedCocycles.Pf (Multiplicative ℤ_[p]) := {}
  have r1 := mz p _ (ofAdd 1) (.id _) k 1 R continuous_id rfl (fun g lc o => by
    obtain ⟨N, h⟩ := exists_openNormalSubgroup_invariant Y (lc.comp_continuous c)
    rw [hR]
    refine bd N _ (fun n m y => congrArg (D · d) (funext fun z => by rw [mul_assoc]; exact h n m _)) fun y => ?_
    obtain ⟨N', h'⟩ := exists_openNormalSubgroup_invariant Y (f := fun z => g (l (y * z⁻¹))) (lc.comp_continuous (c.comp (by fun_prop)))
    exact bd N' _ h' fun _ => o _) (fun ψ lc o => by_contra fun n => ?_) 1 (.const 1)
  · obtain ⟨a, b, -⟩ := hD ⟨⊤, Subgroup.normal_top⟩ (fun _ => 1) fun _ _ _ => rfl
    have := tr_eq Y (G := fun y => algebraMap ℚ_[p] ℂ_[p] (A y).toAdd) (isClosed_eq a.1 ((continuous_algebraMap _ _).comp (continuous_subtype_val.comp (continuous_toAdd.comp a1)))) (by simp [a.2.1]) b
      (fun i y => by rw [map_mul, toAdd_mul, a2]; fin_cases i <;> simp) d
    rw [rm] at r1
    exact h1 (PadicInt.coe_eq_zero.1 ((map_eq_zero _).1 (this.symm.trans (mul_self_eq_zero.1 r1))))
  rw [rm, mul_eq_zero, not_or] at n
  have m : ψ.comp l * ψ.comp l⁻¹ = 1 := MonoidHom.ext fun y => by simp [← map_mul, -map_inv]
  have m' : ∀ y, ψ.comp l y * ψ.comp l⁻¹ y = 1 := DFunLike.congr_fun m
  have xi : ∀ i, ψ.comp l (Y.x i) ≠ 1 := fun i q => o (by
    obtain ⟨t, ht⟩ := (Finset.dvd_prod_of_mem (fun i => (l (Y.x i)).toAdd) (Finset.mem_univ i)).mul_right w
    rw [← map_pow, ← ofAdd_nsmul, nsmul_one, Nat.cast_pow, ← hw, ht, mul_comm]
    exact padicInt_character_mul_eq_one lc.continuous q t)
  have c1 : IsLocallyConstant (ψ.comp l) := lc.comp_continuous c
  have c2 : IsLocallyConstant (ψ.comp l⁻¹) := lc.comp_continuous c.inv
  let N : OpenNormalSubgroup Y.T := ⟨⟨(ψ.comp l).ker, c1.isOpen_fiber 1⟩, MonoidHom.normal_ker _⟩
  have dN : d ∈ N := show ψ (l d) = 1 by rw [ld, map_one]
  obtain ⟨j, u, kp, ev⟩ := zz N.toSubgroup N.isOpen dN
  rw [← map_pow] at kp ev
  replace inf : ¬ IsOfFinOrder (Y.η (e ^ p ^ j)) := fun q => inf (IsOfFinOrder.of_pow (map_pow Y.η e _ ▸ q) (pow_ne_zero j hp.1.ne_zero))
  generalize e ^ p ^ j = e at kp ev inf
  obtain rfl : (Y.η e : ℤ_[p]) = u := mul_right_cancel₀ h1 ((character_action_eq_mul Y A a1 e d).symm.trans (ev (fun y => (A y).toAdd) ⟨(continuous_toAdd.comp a1).continuousOn, fun x _ y _ => congrArg toAdd (map_mul A x y)⟩))
  have it : ∀ (n : ℕ) lam, IsHom p N.toSubgroup lam → lam (Y.τ (e ^ n) d) = Y.η (e ^ n) * lam d := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      intro lam h
      rw [pow_succ', map_mul, map_mul, Units.val_mul, mul_comm (Y.η e).1, mul_assoc, ← ev lam h]
      exact ih (lam ∘ Y.τ e) ⟨h.1.comp (continuous_tripod_action Y e).continuousOn fun x => (kp x).2, fun x a y b => (congrArg lam (map_mul _ x y)).trans (h.2 _ ((kp x).2 a) _ ((kp y).2 b))⟩
  obtain ⟨n', n0, pe⟩ := exists_period_of_isLocallyConstant_character lc (Y.η e)
  have s : ∀ (l : Y.T →* Multiplicative ℤ_[p]), Continuous l → ∀ y, ψ.comp l (Y.τ (e ^ n') y) = ψ.comp l y := fun l c y =>
    (congrArg (ψ ∘ ofAdd) ((character_action_eq_mul Y l c _ y).trans (by rw [map_pow]))).trans (pe (l y).toAdd)
  obtain ⟨f1, g1⟩ := spansTwistedCohomology_and_eigen_mod_coboundaries_key hD du c1 m (xi 1) (fun _ => id) dN (s l c) (it n') n.2
  obtain ⟨f2, g2⟩ := spansTwistedCohomology_and_eigen_mod_coboundaries_key hD du c2 ((mul_comm _ _).trans m) (fun q => xi 1 (by rw [← m', q, mul_one])) (fun y q => by rw [← m' y, show ψ.comp l y = 1 from q, one_mul]) dN (s _ c.inv) (it n') n.1
  have := (((du p Y _ _ c1 f1.2.1 m).2 _ f1).2.2 _ _ (s l c) g1).2 _ _ xi f2 g2
  rw [← map_mul, (algebraMap ℚ_[p] ℂ_[p]).injective.eq_iff, ← PadicInt.coe_mul] at this
  replace this := mul_eq_left.1 (Units.ext (u := _ * _) (PadicInt.ext this))
  rw [map_pow] at this
  exact inf (isOfFinOrder_iff_pow_eq_one.2 ⟨n', Nat.pos_of_ne_zero n0, this⟩)
end ProPGrothendieck.IR.J2
