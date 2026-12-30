import Gln.GaussianModel.AllRanks.Theta.JetHeights
import Gln.GaussianModel.AllRanks.Theta.TaylorSeries
import Gln.GaussianModel.AllRanks.Heights.FarHeight.Scalar
import Gln.GaussianModel.AllRanks.Heights.FarHeight.BoundedModel
namespace Grand.FarHeight
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms.Planes Filter Topology 𝔸 Far Scalar NumberField Real Polynomial Theta Weil
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {n N M : ℕ} [HasField n] {c R κ v δ : ℝ} (H : FarHeight W n) (w : Pos) (ψ : ContinuousProfile n) (k : ℕ)

noncomputable def equation : τ → Qbar[X] := ((levels W).width (w * density (H.pt k).g)).equation (vectors (H.pt k).g ψ)
  (fun t => H.e k ((H.dir k).site t)) fun t => ψ (address (H.pt k).g t) / (w * density (H.pt k).g)

noncomputable def mulTerm : L.Map Unit Unit :=
  (H.change w k)⁻¹.1 * mulMap (H.frame w k) (H.equation w ψ k) (H.change w k) (Far.degree (H.pt k).g ψ / w)

theorem _root_.Grand.Theta.sum_orders (g : GL (Fin n) 𝔸) : ∑ t ∈ vectors g ψ, max (ψ (address g t) / (w * density g)) 0 = Far.degree g ψ / w := by
  simp only [Far.degree, div_div, Finset.sum_div, mul_comm _ w.1, ← max_div_div_right (mul_pos w.2 (density_pos g)).le, zero_div]

theorem isMonic_equation : IsMonic Adm ((levels W).width (w * density (H.pt k).g)) (H.equation w ψ k) (Far.degree (H.pt k).g ψ / w) :=
  sum_orders w ψ _ ▸ .model (by simp) _

theorem image_change (v) : (H.change w k).1.image ((H.frame w k).polys Unit v) = (H.frame w k).polys Unit v := by
  rw [show (H.frame w k).polys Unit v = (H.frame w k).polys Unit (max v 0) by simp [Acts.polys, Acts.jet]]
  exact eq_of_le_of_rk_le (Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2
    ((H.frame w k).oper_mem_of_le (H.isOper_basis k) (by simp [degree_basis]) (le_max_right ..) m)) (Lin.Map.rk_image_eq _ _ (Auto.bijective _).1).ge

theorem tendsto_mass : Tendsto (fun k => Far.degree (H.pt k).g ψ) H.𝒰 (𝓝 (∫ u, max (ψ u) 0)) :=
  (tendsto_degree ψ).comp ((tendsto_lattice W).comp H.tendsto)

theorem eventually_window (R : ℝ) (z : N ≠ 0) : ∀ᶠ k in H.𝒰, ∀ t, addr (H.side k) t ∈ Scalar.box n R N → t ∈ H.window k := by
  filter_upwards [H.le_atTop (eventually_ge_atTop N), H.tendsto_side.eventually_ge_atTop R] with k l r t m
  have p := H.side_pos k
  have near : ‖t‖ ≤ H.side k ^ 2 := by rw [sq, ← div_le_iff₀ p]; exact (Height.norm_le_real_addr p t).trans (m.1.trans r)
  obtain ⟨a, d⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero z) l
  obtain ⟨u, e⟩ := Height.exists_int_of_mem (t := t) z m.2
  replace e i : k.factorial * t i = (a * u i : ℤ) := by rw [Int.cast_mul, ← congrFun e i, d]; simp; ring
  refine Finset.mem_image.2 ⟨fun i => a * u i, Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 ((Int.cast_le (R := ℝ)).1 ?_)),
    funext fun i => by rw [← e]; field⟩
  grw [← Int.le_ceil, ← near, ← norm_le_pi_norm t i, Int.cast_abs, ← Rat.cast_intCast, ← e]
  simp [← Rat.norm_cast_real]

theorem _root_.Grand.Theta.sub_mem_box {x y : Fin n → 𝔸} (a : x ∈ Scalar.box n R N) (b : y ∈ Scalar.box n R N) : x - y ∈ Scalar.box n (2 * R) N :=
  ⟨by grw [map_sub, norm_sub_le, a.1, b.1, two_mul], by rw [map_sub]; exact sub_mem a.2 b.2⟩

theorem len_le {x : ℝ} (p : 0 < κ) (l : x ≤ κ) : ∀ᶠ i in τ.𝒰,
    ((levels W).width (w * density (H.pt k).g)).len (x / (w * density (H.pt k).g)) i ≤ 2 * κ * τ.N i := by
  have q := mul_pos w.2 (density_pos (H.pt k).g)
  exact Height.eventually_len_le (by rw [(levels W).scale_width q, max_mul_of_nonneg _ _ q.le, div_mul_cancel₀ _ q.ne']; grind)

variable {H ψ k} {b : ∀ k, H.K k} {ψ' β : ContinuousProfile n} {σ φ : Test (Fin n) ℝ}

theorem _root_.Grand.Theta.site_bounds {K : Type} [Field K] [NumberField K] {T Y : ℝ} (S : SmallDir n T Y K) {b : K} {t} (c0 : 0 ≤ c) (r : 1 ≤ R) (z : N ≠ 0)
    (m : b ∈ S.members) (h : house b ≤ exp (c * T)) (box : addr Y t ∈ Scalar.box n R N) :
    N * (b + S.site t) ∈ S.members ∧ house (b + S.site t) ≤ exp ((c + 2 + log R) * T) := by
  obtain ⟨u, e⟩ := Height.exists_int_of_mem (t := t) z box.2
  refine ⟨by simpa [mul_add, ← e, Rat.smul_def] using add_mem (nsmul_mem m N) (S.site_mem u), ?_⟩
  have T1 := S.one_le_const
  have R0 := log_nonneg r
  grw [house_add_le, h, S.house_le, Height.norm_le_real_addr (one_pos.trans_le S.one_le), box.1]
  calc _ = exp (c * T) + exp (T + log R) := by rw [exp_add, exp_log (by linarith)]
    _ ≤ exp ((c + 1 + log R) * T) * (1 + 1) := by rw [mul_add, mul_one]; gcongr exp ?_ + exp ?_ <;> nlinarith
    _ ≤ _ := by grw [add_one_le_exp 1, ← exp_add]; gcongr 1; linarith

theorem _root_.Grand.Theta.logs_le {T : ℝ} (c0 : 0 ≤ c) (r : 1 ≤ R) (z : N ≠ 0) (T1 : 1 ≤ T) :
    T + log⁺ (exp ((c + 2 + log R) * T)) + log N ≤ 3 * (1 + c) * (R * N) * T := by
  have R0 := log_nonneg r
  have N1 : (1 : ℝ) ≤ N := mod_cast Nat.pos_of_ne_zero z
  have : c + 3 + log R + log N ≤ 3 * (1 + c) * (R * N) := by
    have := log_le_sub_one_of_pos (x := R * N) (by positivity)
    rw [log_mul (by positivity) (by positivity)] at this
    nlinarith [one_le_mul_of_one_le_of_one_le r N1]
  grw [posLog_apply, log_exp, max_eq_right (by positivity), ← this]; nlinarith [log_natCast_nonneg N]

theorem IsOffset.exists_mor (o : H.IsOffset b c) (r : 1 ≤ R) (z : N ≠ 0) (p : 0 < κ) (q : 0 < v) : ∀ᶠ k in H.𝒰, ∃ D ≥ 0,
    ddeg D ≤ 6 * basisConst n * (1 + c) * (R * N) * (v + κ) * H.unit k ∧ ∀ t, addr (H.side k) t ∈ Scalar.box n R N → ∀ x ≤ κ,
      ((H.frame w k).jet Unit (H.e k (b k + (H.dir k).site t)) (x / (w * density (H.pt k).g)) * (H.change w k).1 * (H.frame w k).cut Unit (v / w)).Mor
        0 fun _ => D := by
  filter_upwards [o.out] with k ⟨m, h⟩
  have d0 := density_pos (H.pt k).g
  obtain ⟨D, pos, deg, jets⟩ := H.basis_jets k (exp ((c + 2 + log R) * H.excess k)) z (2 * (v * density (H.pt k).g)) (by positivity) (2 * κ) (by positivity)
  refine ⟨D, pos, deg.trans ?_, fun t box x l => ?_⟩
  · have := basisConst_pos n; have := H.side_pos k
    grw [logs_le o.1 r z (H.one_le_excess k), unit, ← density_eq]; exact le_of_eq (by ring)
  have j := IsOper.jet (Powers.adm (H.e k (b k + (H.dir k).site t))) (((levels W).width (w * density (H.pt k).g)).len (x / (w * density (H.pt k).g)))
  refine ((H.frame w k).mor_oper (v := v / w) (j.comp (H.isOper_basis k)) fun i li u => ?_).congr fun x => ?_
  swap
  · rw [Lin.Map.mul_apply, Lin.Map.mul_apply, show (H.change w k).1 = _ from Auto.val_ofMap .., Lin.Map.comp_apply]
    exact ((H.frame w k).oper_oper j (H.isOper_basis k) (by simp [degree_basis]) _).symm
  simp only [coeff_modByMonic_X_pow]
  have ⟨h₁, h₂⟩ := site_bounds (H.dir k) o.1 r z m h box
  refine SumClosed.ite (fun lu => jets _ h₁ h₂ i u ?_ ?_) fun _ => SumClosed.zero
  · filter_upwards [li, H.len_le w k (mul_pos q d0) le_rfl] with i a b
    rw [mul_div_mul_right _ _ d0.ne'] at b; exact (Nat.cast_le.2 a).trans b
  · filter_upwards [lu, H.len_le w k p l] with i a b using (Nat.cast_le.2 a.le).trans b

theorem poles_equation {D : Weil.Divisor (H.K k)} {t₀} {j : τ → ℕ} (D0 : 0 ≤ D) (l : Far.degree (H.pt k).g ψ * exp (-density (H.pt k).g) ≤ κ)
    (h : ∀ t ∈ vectors (H.pt k).g ψ, t - t₀ ∈ H.window k ∧ |logs (-b k + (H.dir k).site (t - t₀))| ≤ D) (le : ∀ᶠ i in τ.𝒰, j i ≤ 2 * κ * τ.N i) :
    Poles (H.e k) ((H.dir k).scalar (-b k) (H.window k) (fun u => max (ψ (u + addr (H.side k) t₀)) 0) +
      ((2 * κ) • D + (3 * κ * density (H.pt k).g) • Weil.infty _)) fun i => (taylor (H.e k (b k + (H.dir k).site t₀)) (H.equation w ψ k i)).coeff (j i) := by
  have d0 := density_pos (H.pt k).g
  have q := mul_pos w.2 d0
  have e (t) : logs (b k + (H.dir k).site t₀ - (H.dir k).site t) = logs (-b k + (H.dir k).site (t - t₀)) := by rw [← logs_neg, map_sub]; ring_nf
  have r (x : ℝ) : (Width.N τ).Ratio (((levels W).width (w * density (H.pt k).g)).len (x / (w * density (H.pt k).g))) (max x 0) := by
    simpa only [Width.Ratio, Width.len_max, (levels W).scale_width q, max_mul_of_nonneg _ _ q.le, div_mul_cancel₀ _ q.ne', zero_mul] using
      Width.ratio_N _ (((levels W).width (w * density (H.pt k).g)).ratio_len (le_max_right (x / (w * density (H.pt k).g)) 0))
  refine SumClosed.congr ((poles_coeff (e := H.e k) (fun t _ => r (ψ (address (H.pt k).g t))) D0 (fun t m => e t ▸ (h t m).2) d0.le le
    (c := fun t => b k + (H.dir k).site t₀ - (H.dir k).site t)).mono (add_le_add (le_of_eq ?_) (add_le_add le_rfl ?_))) (.of_forall fun i => ?_)
  · refine Finset.sum_of_injOn (· - t₀) sub_left_injective.injOn (fun t m => (h t m).1) (fun t _ m => ?_) fun t _ => by rw [e]; simp [address_eq]
    have : t + t₀ ∉ vectors (H.pt k).g ψ := fun i => m ⟨_, i, by simp⟩
    rw [mem_vectors, not_not, address_eq, map_add] at this; simp [this]
  · refine smul_le_smul_of_nonneg_right ?_ Weil.infty_nonneg
    rw [Far.degree, div_mul_eq_mul_div, div_le_iff₀ d0] at l; linarith
  · simp [equation, Width.equation, Width.root, taylor_apply, Polynomial.prod_comp, add_sub_assoc]

variable (n) in
noncomputable def ratioConst : ℝ := 6 * basisConst n + 2 * 2 ^ (n + 1) * (SmallDir.exists_inverses n).choose + 3

theorem ratioConst_pos (n) : 0 < ratioConst n := by
  have := basisConst_pos n; have := (SmallDir.exists_inverses n).choose_spec.1; unfold ratioConst; positivity

theorem hasSize_site {D : Weil.Divisor (H.K k)} {V : L.Div} {t₀} {x : ℝ} (D0 : 0 ≤ D) (V0 : 0 ≤ V) (p : 0 < κ) (le : x ≤ κ)
    (e : ∀ x, σ x = max (ψ x) 0 - max (ψ' x) 0)
    (h : ∀ χ ∈ ({ψ, ψ'} : Set _), Far.degree (H.pt k).g χ ≤ w ∧ Far.degree (H.pt k).g χ * exp (-density (H.pt k).g) ≤ κ ∧
      ∀ t ∈ vectors (H.pt k).g χ, t - t₀ ∈ H.window k ∧ |logs (-b k + (H.dir k).site (t - t₀))| ≤ D)
    (mor : ((H.frame w k).jet Unit (H.e k (b k + (H.dir k).site t₀)) (x / (w * density (H.pt k).g)) * (H.change w k).1 *
      (H.frame w k).cut Unit (v / w)).Mor 0 fun _ => V) :
    HasSize (ratioRel ((H.frame w k).jet Unit (H.e k (b k + (H.dir k).site t₀)) (x / (w * density (H.pt k).g))).ker ((H.frame w k).polys Unit (v / w))
      (mulMap (H.frame w k) (H.equation w ψ k) (H.change w k) (Far.degree (H.pt k).g ψ / w))
      (mulMap (H.frame w k) (H.equation w ψ' k) (H.change w k) (Far.degree (H.pt k).g ψ' / w) * Grand.number W (H.scalarTerm (-b) φ k)))
      ((Weil.deg (|(H.dir k).scalar (-b k) (H.window k) ⇑(Test.translate (-addr (H.side k) t₀) σ - φ)| +
        ((2 * κ) • D + (3 * κ * density (H.pt k).g) • Weil.infty _)) + ddeg V) * max (x / (w * density (H.pt k).g)) 0) 0 := by
  have d0 := density_pos (H.pt k).g
  obtain ⟨fit, l, a⟩ := h ψ (.inl rfl)
  obtain ⟨fit', l', a'⟩ := h ψ' (.inr rfl)
  obtain ⟨y, logs⟩ : ∃ y : τ → Qbar, HasLogs (H.e k) ((H.dir k).scalar (-b k) (H.window k) fun u => max (ψ (u + addr (H.side k) t₀)) 0) y :=
    ⟨_, hasLogs_powers ..⟩
  have logs' : HasLogs (H.e k) ((H.dir k).scalar (-b k) (H.window k) φ) (H.scalarTerm (-b) φ k) := hasLogs_powers ..
  refine hasSize_ratioRel_jet _ (H.isMonic_equation w ψ k) (H.isMonic_equation w ψ' k) ((div_le_one w.2).2 fit) ((div_le_one w.2).2 fit')
    (H.image_change w k) mor V0 (add_nonneg (abs_nonneg _) (add_nonneg (smul_nonneg (by positivity) D0) (smul_nonneg (by positivity) Weil.infty_nonneg)))
    logs.inv logs' fun j lj => ?_
  replace lj : ∀ᶠ i in τ.𝒰, j i ≤ 2 * κ * τ.N i := by filter_upwards [lj, H.len_le w k p le] with i a b using (Nat.cast_le.2 a.le).trans b
  refine ⟨(logs.zeros.mul (poles_equation w D0 l a lj)).mono ?_, (logs.zeros.mul (logs'.poles.mul (poles_equation w D0 l' a' lj))).mono ?_⟩
  · rw [neg_add_cancel_left]; exact le_add_of_nonneg_left (abs_nonneg _)
  refine le_of_eq_of_le ?_ (add_le_add (neg_le_abs _) le_rfl)
  simp only [SmallDir.scalar, Test.sub_apply, Test.translate_apply, e, sub_neg_eq_add, sub_smul, Finset.sum_sub_distrib]; abel

theorem hasSize_sites {f g : L.Map Unit Unit} {s : ℝ} (inj : Set.InjOn (H.pt k).site (address (H.pt k).g ⁻¹' tsupport β))
    (h : ∀ t ∈ vectors (H.pt k).g β, HasSize (ratioRel ((H.frame w k).jet Unit (H.e k (b k + (H.dir k).site t))
      (β (address (H.pt k).g t) / (w * density (H.pt k).g))).ker ((H.frame w k).polys Unit v) f g)
      (s * max (β (address (H.pt k).g t) / (w * density (H.pt k).g)) 0) 0) :
    HasSize (ratioRel (H.term w b (β, w) k) ((H.frame w k).polys Unit v) ((H.change w k)⁻¹.1 * f) ((H.change w k)⁻¹.1 * g))
      (s * (Far.degree (H.pt k).g β / w)) 0 := by
  have neutral := (H.frame w k).neutral_polys (κ := Unit) (v := v)
  have size := (HasSize.finsetInf h).inf_neutral (Neutral.prod neutral neutral)
  rw [← Finset.mul_sum, sum_orders, Finset.sum_const_zero] at size
  refine (congrArg (HasSize · _ 0) (Lin.Sub.rel_ext fun x y => ?_)).mpr size
  have (S : Finset (Fin n → ℚ)) (X : _ → L.Sub (Unit ⊕ Unit)) : (S.inf X).Rel x y ↔ ∀ a ∈ S, (X a).Rel x y := Lin.Sub.mem_finsetInf
  have c (a : Auto L) (x) : a.1 (a⁻¹.1 x) = x := congr($(a.mul_inv) x)
  rw [rel_ratioRel, term, Lin.Map.mem_preimage, monomial, Acts.mem_model_iff _ (by simp) fun t a u a' ne => distinct_adm.2 fun e =>
    ne (inj (subset_tsupport _ (mem_vectors.1 a)) (subset_tsupport _ (mem_vectors.1 a')) (by simpa [site_eq] using e)),
    (H.frame w k).polys_eq_top (v := w / w) (by simp [w.2.ne'])]
  simp only [Lin.Sub.rel_inf, this, rel_ratioRel, Lin.Sub.rel_prod, Lin.Map.mul_apply, map_sub (H.change w k).1, c, Lin.Map.mem_preimage,
    Lin.Sub.mem_bot, Lin.Sub.mem_top, true_and]
  exact ⟨fun h => ⟨fun t m => ⟨h.1, h.2 t m⟩, h.1⟩, fun h => ⟨h.2, fun t m => (h.1 t m).2⟩⟩

theorem _root_.Grand.Theta.sum_le_ratioConst {r T Z x y z : ℝ} (c0 : 0 ≤ c) (p : 0 < κ) (q : 0 < v) (r0 : 0 < r) (T1 : 1 ≤ T) (Z1 : 1 ≤ Z)
    (hy : y ≤ (SmallDir.exists_inverses n).choose * (T + c * T) * (2 * Z) ^ (n + 1) * r) (hz : z ≤ 6 * basisConst n * (1 + c) * Z * (v + κ) * (r * T))
    (hx : x / r ≤ chebConst n * (T + c * T) * M ^ (n + 1) * δ) :
    x + (2 * κ * y + 3 * κ * r * 1) + z ≤ (1 + c) * (ratioConst n * Z ^ (n + 1) * (v + κ) + chebConst n * M ^ (n + 1) * δ) * (r * T) := by
  have := basisConst_pos n
  have A0 := (SmallDir.exists_inverses n).choose_spec.1
  unfold ratioConst
  generalize (SmallDir.exists_inverses n).choose = A at *
  have h₁ : κ ≤ v + κ := by linarith
  have h₂ : 1 ≤ (1 + c) * Z ^ (n + 1) * T := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ Z1)) T1
  grw [le_self_pow₀ Z1 (Nat.add_one_ne_zero n)] at hz
  grw [(div_le_iff₀ r0).1 hx, hy, hz]
  calc _ ≤ _ + (2 * (v + κ) * (A * (T + c * T) * (2 * Z) ^ (n + 1) * r) + 3 * (v + κ) * r * ((1 + c) * Z ^ (n + 1) * T)) + _ :=
        add_le_add (add_le_add le_rfl (by gcongr)) le_rfl
    _ = _ := by ring

theorem IsOffset.hasSize_ratio_term [NeZero n] (o : H.IsOffset b c) (e : ∀ x, σ x = max (ψ x) 0 - max (ψ' x) 0) (lt : ∫ x, max (ψ x) 0 < w)
    (lt' : ∫ x, max (ψ' x) 0 < w) (r : 1 ≤ R) (z : N ≠ 0) (s : Function.support ψ ⊆ Scalar.box n R N) (s' : Function.support ψ' ⊆ Scalar.box n R N)
    (sβ : Function.support β ⊆ Scalar.box n R N) (p : 0 < κ) (le : ∀ x, β x ≤ κ) (q : 0 < v) (z' : M ≠ 0)
    (near : ∀ x, β x ≠ 0 → (Test.translate (-x) σ - φ).level ∣ M ∧ Test.cheb (Test.translate (-x) σ - φ) ≤ δ) :
    ∀ᶠ k in H.𝒰, HasSize (ratioRel (H.term w b (β, w) k) ((H.frame w k).polys Unit (v / w)) (H.mulTerm w ψ k)
      (H.mulTerm w ψ' k * Grand.number W (H.scalarTerm (-b) φ k)))
      ((1 + c) * (ratioConst n * (R * N) ^ (n + 1) * (v + κ) + chebConst n * M ^ (n + 1) * δ) * (Far.degree (H.pt k).g β / w) * H.unit k) 0 := by
  have small (ψ : ContinuousProfile n) := ((H.tendsto_mass ψ).mul (tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_density.comp ((tendsto_lattice W).comp H.tendsto)))).eventually_le_const (u := κ) (by simpa)
  filter_upwards [o.exists_mor w r z p q, o.neg.posLog_le, H.eventually_window (2 * R) z, H.eventually_covers φ, small ψ, small ψ',
    (H.tendsto_mass ψ).eventually_le_const lt, (H.tendsto_mass ψ').eventually_le_const lt', H.tendsto.eventually (eventually_injOn W β.hasCompactSupport)]
    with k ⟨V, V0, degV, mor⟩ ⟨mem, house⟩ win cov l l' fit fit' inj
  rw [Pi.neg_apply] at mem house
  obtain ⟨A0, h⟩ := (SmallDir.exists_inverses n).choose_spec
  obtain ⟨D, D0, degD, inv⟩ := h (H.dir k) _ mem (2 * R) (by linarith) N z
  have side := H.side_pos k
  grw [house, mul_assoc 2] at degD
  rw [mulTerm, mulTerm, mul_assoc (H.change w k)⁻¹.1, mul_right_comm _ _ (H.unit k)]
  refine hasSize_sites w inj fun t₀ m => ?_
  rw [mem_vectors, address_eq] at m
  have diff {ψ : ContinuousProfile n} (s : Function.support ψ ⊆ Scalar.box n R N) t (i : t ∈ vectors (H.pt k).g ψ) :
      t - t₀ ∈ H.window k ∧ |logs (-b k + (H.dir k).site (t - t₀))| ≤ D := by
    rw [mem_vectors, address_eq] at i
    have := sub_mem_box (s i) (sβ m)
    rw [← map_sub] at this; exact ⟨win _ this, inv _ this⟩
  refine (hasSize_site w D0 V0 p (le _) e (by rintro _ (rfl | rfl); exacts [⟨fit, l, diff s⟩, ⟨fit', l', diff s'⟩]) (mor t₀ (sβ m) _ (le _))).mono
    (mul_le_mul_of_nonneg_right ?_ (le_max_right ..)) le_rfl
  rw [map_add, map_add, map_smul, map_smul, deg_infty, density_eq]
  refine sum_le_ratioConst o.1 p q (pow_pos side n) (H.one_le_excess k) (one_le_mul_of_one_le_of_one_le r (Nat.one_le_cast_iff_ne_zero.2 z)) degD degV <|
    ((SmallDir.height_le n).choose_spec.2 (H.dir k) _ mem (H.window k) M z' _ (near _ m).1 fun t a i => ?_).trans ?_
  · by_cases zero : φ (addr (H.side k) t) = 0
    swap; exact cov t a zero
    refine win t (add_sub_cancel_right (addr _ t) (addr (H.side k) t₀) ▸ sub_mem_box (by_contra fun n => i ?_) (sβ m))
    simp [e, zero, Function.support_subset_iff'.1 s _ n, Function.support_subset_iff'.1 s' _ n]
  have := H.excess_pos k; have := o.1; have := (SmallDir.height_le n).choose_spec.1; have := (apply_nonneg _ _).trans (near _ m).2
  grw [house, (near _ m).2, show (SmallDir.height_le n).choose ≤ chebConst n from le_max_right ..]

end Grand.FarHeight
