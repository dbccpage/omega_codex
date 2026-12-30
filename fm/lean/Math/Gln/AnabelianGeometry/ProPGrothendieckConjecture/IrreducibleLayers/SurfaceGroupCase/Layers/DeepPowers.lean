import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Layers.GoodLayers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.Unipotence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.OpenSubgroupsSurfaceGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.HomomorphismExtensionTrace
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Eigenfunctions.ExtensionByZero
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.ChartConditions

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck.SecondMomentDistributions Filter Topology IsUltrametricDist ProPGrothendieck.SurfaceGroupOuterActions ProPGrothendieck.SurfaceGroupOuterActions.C
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
variable {p : ℕ} [Fact p.Prime] {X : Fr p}
theorem dp_r : 0 < ‖(p : ℂ_[p])‖ ∧ ‖(p : ℂ_[p])‖ < 1 := ⟨norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero), by
  rw [← map_natCast (zC p), SenTheoryCharts.norm_zC₂]; exact (PadicInt.norm_lt_one_iff_dvd _).2 dvd_rfl⟩
theorem dp_log (o : p ≠ 2) {M : Type} [AddCommGroup M] (D : Module.End ℤ M) (w : M →+ ℂ_[p]) (b : ∀ m, ‖w m‖ ≤ 1)
    (t : ∀ m, Tendsto (fun k : ℕ => ((p : ℂ_[p]) ^ k)⁻¹ * (w (((1 + p * D) ^ p ^ k) m) - w m)) atTop (𝓝 0)) (m) : w (D m) = 0 := by
  have hp : p.Prime := Fact.out
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have s : ∀ j m, ‖w (D m)‖ ≤ ‖(p : ℂ_[p])‖ ^ j := fun j => by
    induction j with
    | zero => simpa using fun m => b _
    | succ j i =>
      intro m
      have := (((t m).const_mul (p : ℂ_[p])⁻¹).const_sub (w (D m))).norm
      rw [mul_zero, sub_zero] at this
      refine le_of_tendsto' this fun k => ?_
      obtain ⟨c, e⟩ := Nat.exists_eq_add_of_le (hp.two_le.lt_of_ne o.symm)
      obtain ⟨y, h⟩ := ZMod.exists_one_add_mul_pow_prime_pow_eq (R := Polynomial ℤ) (u := p * .X) (v := p) hp (dvd_mul_right _ _)
        ⟨(p * .X) ^ c * .X ^ 2, by generalize (p : Polynomial ℤ) = P; rw [e]; ring⟩ 1 k
      have h := congrArg (fun P => w (Polynomial.aeval D P m)) h
      simp only [mul_one, map_pow, map_add, map_one, map_mul, map_natCast, Polynomial.aeval_X] at h
      rw [h, ← Nat.cast_pow (α := Module.End ℤ M)]
      simp only [LinearMap.add_apply, Module.End.mul_apply, Module.End.natCast_apply, Module.End.one_apply, map_add, map_nsmul]
      simp only [nsmul_eq_mul, Nat.cast_pow]
      rw [show w (D m) - _ = -(p * w (D (Polynomial.aeval D y m))) by field_simp; ring, norm_neg, norm_mul, pow_succ']
      gcongr
      exact i _
  exact norm_le_zero_iff.1 (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one dp_r.1.le dp_r.2) fun j => s j m)
theorem dp_fix (e : X.E) {L k : ℕ} (l : L ≤ p ^ k) {h : X.Q → ZMod p} (c : IsLocallyConstant h) (z : ∀ u : List X.Q, u.length = L → IteratedDifference₂ u h = 0) (q) : h (X.κ (e ^ p ^ k) q) = h q := by
  let A : Module.End (ZMod p) (X.Q → ZMod p) := LinearMap.funLeft _ _ (X.κ e)
  have a : ∀ n h, (A ^ n) h = h ∘ X.κ (e ^ n) := fun n => by
    induction n with
    | zero => intro h; rw [pow_zero, pow_zero, map_one]; rfl
    | succ n i => intro h; rw [pow_succ, Module.End.mul_apply, i, pow_succ', map_mul]; rfl
  have b : ∀ L (h : X.Q → ZMod p), IsLocallyConstant h → (∀ u : List X.Q, u.length = L → IteratedDifference₂ u h = 0) → ((A - 1) ^ L) h = 0 := fun L => by
    induction L with
    | zero => exact fun h _ z => z [] rfl
    | succ L i => exact fun h c z => by rw [pow_succ]; exact i _ ((c.comp_continuous (continuous_action_map e)).sub c) (iteratedDifference_comp_action_sub_eq_zero e L h c z)
  have : CharP (Module.End (ZMod p) (X.Q → ZMod p)) p := charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
  have d := Module.End.pow_map_zero_of_le l (b L h c z)
  rw [sub_pow_char_pow_of_commute _ _ (Commute.one_right A), one_pow, LinearMap.sub_apply, a, sub_eq_zero] at d
  exact congrFun d q
theorem dp_near {V : Subgroup X.Q} (o : IsOpen (V : Set X.Q)) {g : X.F} (c : Continuous g) {ε B : ℝ} (a : ∀ u ∈ V, ∀ v ∈ V, ‖g (u * v) - g u - g v‖ ≤ ε) (b : ∀ q, ‖g q‖ ≤ B)
    {u} (m : u ∈ V) (d : ℤ_[p]) (h : ∀ l : X.Q → ℤ_[p], IsZeroExtendedHom V l → d ∣ l u) : ‖g u‖ ≤ max ε (B * ‖d‖) := by
  classical
  obtain ⟨P, n, x, y, s⟩ := M.isProPSurfaceGroup_of_isOpen_subgroup X V o
  have := OpenImageReduction.compactSpace_open_subgroup o
  obtain ⟨l, l1, -⟩ := A.padicCharacterCoordinates_holds p V n x y P s
  have zc : Continuous (zC p) := (AddMonoidHomClass.isometry_of_norm _ SenTheoryCharts.norm_zC₂).continuous
  let f : V → ℂ_[p] := fun v => ∑ i, g (Sum.elim x y i : V) * zC p (l i v).toAdd
  have e0 : 0 ≤ ε := (norm_nonneg _).trans (a 1 V.one_mem 1 V.one_mem)
  have k : ‖g u - f ⟨u, m⟩‖ ≤ ε := M.mk_ind P s ⟨⟨{v | ‖g v - f v‖ ≤ ε}, fun {v w} i j => ?_⟩, ?_⟩
    (isClosed_le ((c.comp continuous_subtype_val).sub (continuous_finsetSum _ fun i _ => (zc.comp (l1 i).1).const_mul _)).norm continuous_const) (fun j => ?_) ⟨u, m⟩
  · rw [← sub_add_cancel (g u) (f ⟨u, m⟩)]
    refine (norm_add_le_max _ _).trans (max_le_max k (norm_sum_le_of_forall_le_of_nonneg (mul_nonneg ((norm_nonneg _).trans (b 1)) (norm_nonneg _)) fun i _ => ?_))
    obtain ⟨t, ht⟩ := h _ (isZeroExtendedHom_dite o (h := fun v => (l i v).toAdd) (l1 i).1 fun v w => by rw [map_mul, toAdd_mul])
    rw [dif_pos m] at ht
    rw [norm_mul, SenTheoryCharts.norm_zC₂, ht, norm_mul]
    exact mul_le_mul (b _) (mul_le_of_le_one_right (norm_nonneg _) t.norm_le_one) (by positivity) ((norm_nonneg _).trans (b 1))
  · show ‖_‖ ≤ ε
    rw [show g (v * w : V) - f (v * w) = g (v * w) - g v - g w + (g v - f v + (g w - f w)) by
      simp only [f, map_mul, toAdd_mul, map_add, mul_add, Finset.sum_add_distrib, Subgroup.coe_mul]; ring]
    exact (norm_add_le_max _ _).trans (max_le (a _ v.2 _ w.2) ((norm_add_le_max _ _).trans (max_le i j)))
  · simpa [f] using a 1 V.one_mem 1 V.one_mem
  · show ‖_‖ ≤ ε
    simpa [f, (l1 _).2, apply_ite (zC p), -Fintype.sum_sum_type] using e0
theorem dp_keep (e : X.E) {N U : Subgroup X.Q} (o : IsOpen (U : Set X.Q)) (l : N ≤ U) {L k : ℕ} (y : IsDifferenceNilpotentLayer N L) (b : L + L ≤ p ^ k) :
    (∀ q, X.κ (e ^ p ^ k) q ∈ U ↔ q ∈ U) ∧ ∀ φ : X.Q → ZMod p, IsZeroExtendedHom U φ → ∀ q, φ (X.κ (e ^ p ^ k) q) = φ q := by
  classical
  refine ⟨fun q => ?_, fun φ h => dp_fix e b ((IsLocallyConstant.iff_continuous _).2 h.1) fun u n => ?_⟩
  · have := dp_fix e (le_self_add.trans b) (h := Set.indicator U 1) ((IsLocallyConstant.iff_continuous _).2 (IsClopen.continuous_indicator ⟨U.isClosed_of_isOpen o, o⟩ continuous_one)) (y _ fun x q m => by
      simp [Set.indicator, U.mul_mem_cancel_right (l m)]) q
    exact (Set.indicator_eq_one_iff_mem (ZMod p)).symm.trans (this ▸ Set.indicator_eq_one_iff_mem (ZMod p))
  · rw [← List.take_append_drop L u, B.dl_append]
    refine y _ (fun x q m => ?_) _ (by simp [n])
    have := y ((fun v => φ (v * q)) - φ) (fun v r s => ?_) (u.drop L) (by simp [n])
    · rw [B.iteratedDifference_sub₅, B.iteratedDifference_mul_right₃] at this
      exact sub_eq_zero.1 (congrFun this x)
    simp only [Pi.sub_apply]
    by_cases t : v ∈ U
    · rw [h.2.2 _ (mul_mem t (l s)) _ (l m), h.2.2 _ t _ (l m)]; ring
    · have w : ∀ x ∉ U, ∀ z ∈ N, x * z ∉ U := fun x i z j => mt (U.mul_mem_cancel_right (l j)).1 i
      rw [h.2.1 _ (w _ (w v t r s) q m), h.2.1 _ (w v t r s), h.2.1 _ (w v t q m), h.2.1 _ t]
theorem dp_div {A : Type} [AddCommGroup A] [TopologicalSpace A] {U : Subgroup X.Q} {h : X.Q → A} (a : IsZeroExtendedHom U h) {u v} (i : u ∈ U) (j : v ∈ U) : h (u * v⁻¹) = h u - h v := by
  rw [eq_sub_iff_add_eq, ← a.2.2 _ (mul_mem i (inv_mem j)) _ j, inv_mul_cancel_right]
theorem dp_cmp {A B : Type} [Ring A] [TopologicalSpace A] [Ring B] [TopologicalSpace B] {U : Subgroup X.Q} {h : X.Q → A} (a : IsZeroExtendedHom U h) (φ : A →+* B) (c : Continuous φ) : IsZeroExtendedHom U (φ ∘ h) :=
  ⟨c.comp a.1, fun x n => by simp [a.2.1 x n], fun x i y j => by simp [a.2.2 x i y j]⟩
theorem dp_hom (e : X.E) {U : Subgroup X.Q} (o : IsOpen (U : Set X.Q)) (k : ∀ q, X.κ e q ∈ U ↔ q ∈ U) (s : ∀ φ : X.Q → ZMod p, IsZeroExtendedHom U φ → ∀ q, φ (X.κ e q) = φ q) {y}
    (t : ∀ h : X.F, IsZeroExtendedHom U h → Tendsto (fun k : ℕ => ((p : ℂ_[p]) ^ k)⁻¹ * (h (X.κ (e ^ p ^ k) y) - h y)) atTop (𝓝 0)) {l : X.Q → ℤ_[p]} (m : IsZeroExtendedHom U l) : l (X.κ e y) = l y := by
  have p0 : (p : ℂ_[p]) ≠ 0 := norm_pos_iff.1 dp_r.1
  let Λ : AddSubgroup X.F := ⟨⟨⟨{h | IsZeroExtendedHom U h ∧ ∀ q, ‖h q‖ ≤ 1}, fun {a b} i j => ⟨⟨i.1.1.add j.1.1, fun x n => by simp [i.1.2.1 x n, j.1.2.1 x n], fun x u z v => by
      simp only [Pi.add_apply, i.1.2.2 x u z v, j.1.2.2 x u z v]; ring⟩, fun q => (norm_add_le_max _ _).trans (max_le (i.2 q) (j.2 q))⟩⟩, ⟨continuous_const, by simp, by simp⟩, by simp⟩,
    fun {a} i => ⟨⟨i.1.1.neg, fun x n => by simp [i.1.2.1 x n], fun x u z v => by simp only [Pi.neg_apply, i.1.2.2 x u z v]; ring⟩, by simpa using i.2⟩⟩
  let D : Module.End ℤ Λ := (AddMonoidHom.mk' (fun h : Λ => (⟨fun q => (p : ℂ_[p])⁻¹ * (h.1 (X.κ e q) - h.1 q), ⟨((h.2.1.1.comp (continuous_action_map e)).sub h.2.1.1).const_mul _,
    fun x n => by simp [h.2.1.2.1 x n, h.2.1.2.1 _ (mt (k x).1 n)], fun x u z v => by
      simp only [map_mul, h.2.1.2.2 x u z v, h.2.1.2.2 _ ((k x).2 u) _ ((k z).2 v)]; ring⟩, fun q => by
      by_cases u : q ∈ U
      · rw [norm_mul, norm_inv, inv_mul_le_one₀ dp_r.1, ← dp_div h.2.1 ((k q).2 u) u]
        refine (dp_near (ε := 0) o h.2.1.1 (fun a i b j => by simp [h.2.1.2.2 a i b j]) h.2.2 (mul_mem ((k q).2 u) (inv_mem u)) p fun l m => ?_).trans_eq ?_
        · have c := dp_cmp m PadicInt.toZMod isLocallyConstant_toZMod₃.continuous
          exact (PadicInt.norm_lt_one_iff_dvd _).1 (toZMod_eq_zero_iff_norm_lt_one.1 ((dp_div c ((k q).2 u) u).trans (sub_eq_zero.2 (s _ c q))))
        · rw [one_mul, max_eq_right (norm_nonneg _), ← SenTheoryCharts.norm_zC₂, map_natCast]
      · simp [h.2.1.2.1 q u, h.2.1.2.1 _ (mt (k q).1 u)]⟩ : Λ)) fun a b => Subtype.ext (funext fun q => by
      simp only [AddSubgroup.coe_add, Pi.add_apply]; ring)).toIntLinearMap
  have a : ∀ (n : ℕ) (h : Λ) q, (((1 + p * D) ^ n) h).1 q = h.1 (X.κ (e ^ n) q) := fun n => by
    induction n with
    | zero => intro h q; rw [pow_zero, pow_zero, map_one]; rfl
    | succ n i =>
      intro h q
      rw [pow_succ, Module.End.mul_apply, i, pow_succ', map_mul, LinearMap.add_apply, Module.End.mul_apply, Module.End.natCast_apply]
      show h.1 _ + p • ((p : ℂ_[p])⁻¹ * (h.1 (X.κ e _) - h.1 _)) = h.1 (X.κ e _)
      rw [nsmul_eq_mul, mul_inv_cancel_left₀ p0, add_sub_cancel]
      rfl
  have := dp_log X.odd D ((Pi.evalAddMonoidHom _ y).comp Λ.subtype) (fun h => h.2.2 y) (fun h => (t _ h.2.1).congr fun k => by rw [← a]; rfl)
    ⟨zC p ∘ l, dp_cmp m _ (AddMonoidHomClass.isometry_of_norm _ SenTheoryCharts.norm_zC₂).continuous, fun q => (SenTheoryCharts.norm_zC₂ _).trans_le (PadicInt.norm_le_one _)⟩
  exact (AddMonoidHomClass.isometry_of_norm _ SenTheoryCharts.norm_zC₂).injective (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (inv_ne_zero p0)))
theorem dp_of (ly : AbelianTowerOverLayer) : DepthOfPowerClasses := by
  classical
  intro p _ X O y e f n c c' cr yO fz pl hc law
  have p0 : (p : ℂ_[p]) ≠ 0 := norm_pos_iff.1 dp_r.1
  obtain ⟨c0, ly⟩ := ly p X O cr
  obtain ⟨B, B0, hB⟩ := (isCompact_range ((continuous_pi fun i => (hc i).1.1.prodMk (hc i).2.1.1).prodMk pl.1)).isBounded.exists_pos_norm_le
  have hB := fun q => hB _ ⟨q, rfl⟩
  simp only [norm_prod_le_iff, pi_norm_le_iff_of_nonneg B0.le] at hB
  refine Tendsto.limUnder_eq ((tendsto_add_atTop_iff_nat (c0 + c0)).1 (squeeze_zero_norm (fun m => ?_)
    (mul_zero (B ^ 2 / ‖(p : ℂ_[p])‖ ^ (c0 + c0)) ▸ (tendsto_pow_atTop_nhds_zero_of_lt_one (dp_r (p := p)).1.le dp_r.2).const_mul _)))
  obtain ⟨N, hN, cN, lN, -⟩ := ly m
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = B * ‖(p : ℂ_[p])‖ ^ m := ⟨_, rfl⟩
  have d0 : 0 ≤ δ := by rw [hδ]; positivity
  have sm : ∀ g : X.F, IsZeroExtendedHom O g → (∀ q, ‖g q‖ ≤ B) → ∀ u ∈ N, ‖g u‖ ≤ δ := fun g h b u i =>
    (dp_near (ε := 0) cr.1 h.1 (fun a i b j => by simp [h.2.2 a i b j]) b ((hN u).1 i).1 (p ^ m) fun l s => by
      rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow]
      exact ((hN u).1 i).2 _ (dp_cmp s _ (A.continuous_toZModPow_reduction m))).trans_eq (by rw [← SenTheoryCharts.norm_zC₂, map_pow, map_natCast, norm_pow, ← hδ, max_eq_right d0])
  let U : Subgroup X.Q := .ofDiv {u | u ∈ O ∧ ∀ i, ‖c i u‖ ≤ δ ∧ ‖c' i u‖ ≤ δ} ⟨y, yO, fun i => by simp [hc i, d0]⟩ fun u a v b => ⟨mul_mem a.1 (inv_mem b.1), fun i => by
    rw [dp_div (hc i).1 a.1 b.1, dp_div (hc i).2.1 a.1 b.1, sub_eq_add_neg, sub_eq_add_neg]
    exact ⟨(norm_add_le_max _ _).trans (max_le (a.2 i).1 ((norm_neg _).trans_le (b.2 i).1)), (norm_add_le_max _ _).trans (max_le (a.2 i).2 ((norm_neg _).trans_le (b.2 i).2))⟩⟩
  have yU : y ∈ U := ⟨yO, fun i => by simp [hc i, d0]⟩
  have NU : N ≤ U := fun u a => ⟨((hN u).1 a).1, fun i => ⟨sm _ (hc i).1 (fun q => ((hB q).1 i).1) u a, sm _ (hc i).2.1 (fun q => ((hB q).1 i).2) u a⟩⟩
  have oU := Subgroup.isOpen_mono NU cN.1
  have kp := fun j => dp_keep e oU NU lN (k := j + (m + (c0 + c0))) (by
    rw [← add_mul, pow_add, pow_add, mul_comm (p ^ m)]
    exact (Nat.mul_le_mul_right _ (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le).trans (Nat.le_mul_of_pos_left _ (pow_pos (Fact.out : p.Prime).pos _)))
  have k0 := kp 0
  rw [zero_add] at k0
  have pw : ∀ u ∈ U, u ^ p ^ m ∈ N := fun u a => (hN _).2 ⟨pow_mem a.1 _, fun g h => by rw [isZeroExtendedHom_pow h a.1, nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩
  have z := mul_mem ((k0.1 y).2 yU) (inv_mem yU)
  have := dp_near oU pl.1 (ε := δ * δ) (fun u a v b => by
    rw [law u a.1 v b.1, add_assoc, add_sub_cancel_left, add_sub_cancel_left]
    exact norm_sum_le_of_forall_le_of_nonneg (mul_self_nonneg _) fun i _ => (norm_mul_le _ _).trans (mul_le_mul (a.2 i).2 (b.2 i).1 (norm_nonneg _) d0)) (fun q => (hB q).2) z 0 fun l s => by
      rw [dp_div s ((k0.1 y).2 yU) yU, dp_hom _ oU k0.1 k0.2 (fun h w => ?_) s, sub_self]
      have w' := isZeroExtendedHom_dite cN.1 (h := fun u : N => h u) (w.1.comp continuous_subtype_val) fun u v => w.2.2 _ (NU u.2) _ (NU v.2)
      obtain ⟨M, δ, d, a⟩ := ((an_holds₂ p X).2 N 2 cN.1).1 _ (polynomial_two_of_isZeroExtendedHom _ _ w')
      obtain ⟨_, -, _, t⟩ := (an_holds₂ p X).1 δ d
      have t := ((tendsto_add_atTop_iff_nat (m + (c0 + c0))).2 ((t e M _ a).2.tendsto_at (y ^ p ^ m))).const_mul ((p : ℂ_[p]) ^ (c0 + c0))
      rw [fz N m _ (St_of_Cr cN) w', mul_zero] at t
      refine t.congr fun j => ?_
      have v := ((kp j).1 y).2 yU
      simp only [map_pow (X.κ _) y, dif_pos (pw _ v), dif_pos (pw _ yU), isZeroExtendedHom_pow w v, isZeroExtendedHom_pow w yU, nsmul_eq_mul, Nat.cast_pow]
      rw [← pow_mul, ← pow_add, add_comm _ j, pow_add (p : ℂ_[p]) j, pow_add (p : ℂ_[p]) m]
      field_simp
  have w := law _ z.1 y yO
  simp only [inv_mul_cancel_right, (hc _).2.2.1, mul_zero, Finset.sum_const_zero, add_zero] at w
  rw [norm_zero, mul_zero, max_eq_left (mul_self_nonneg _)] at this
  rw [w, add_sub_cancel_right, norm_mul, norm_inv, norm_pow]
  refine (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq ?_
  have := (dp_r (p := p)).1.ne'
  rw [hδ, pow_add]
  field_simp
end ProPGrothendieck.IR
