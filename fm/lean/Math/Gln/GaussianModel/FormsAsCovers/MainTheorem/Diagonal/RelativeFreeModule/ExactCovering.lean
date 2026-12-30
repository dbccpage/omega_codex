import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.RuzsaThickPoint

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Fibration.Seed

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Seeds Model Square
open Pairing (gen_mono gen_le_all lat_subset)
open MulOpposite (op)
open GaussianFoundations.TestsBoundedBy (even odd)
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal

variable {P K : Type} [Divisors P] {d : ℕ} {X : Model P d} {B : Fibration X} (Z : B.Seed) (S : B.Square) {D E R : P → ℝ} {θ ρ ε t : ℝ} {A : Finset X.F} {V : Set X.F}

local notation "𝔽" => X.self.Fn
local notation "Φ" => UltraPower X.F tripleUltrafilter
local notation "𝔼" => UltraPower S.G tripleUltrafilter

theorem _root_.FormsAsCovers.Summit.Diagonal.Pairing.IsFree.exists_gap {S : Pairing X} (free : S.IsFree) (c : IsConvex D) (cR : IsConvex R) (z : 0 ≤ R) (p : 0 < ε) :
    ∃ ν > (0 : ℝ), ∃ E, IsConvex E ∧ D ≤ E ∧ Rk (S.gen (ν • R + E)) (S.gen E) ≤ .ofReal ε := by
  let f (u : Ioi (0 : ℝ)) := Rk (S.gen (u.1 • R + D)) ⊥
  have convex (u : Ioi (0 : ℝ)) := Divisors.add_mem (Divisors.smul_mem u.2.le cR) c
  obtain ⟨⟨u, pos : 0 < u⟩, l⟩ := iInf_lt_iff.1 (ENNReal.lt_add_right (ne_top_of_le_ne_top (free.finite (convex ⟨1, by simp⟩)) (iInf_le f _)) (ENNReal.ofReal_pos.2 p).ne')
  refine ⟨_, half_pos pos, _, convex ⟨_, half_pos pos⟩, le_add_of_nonneg_left (smul_nonneg (half_pos pos).le z),
    ENNReal.le_of_add_le_add_left (free.finite (convex ⟨_, half_pos pos⟩)) (le_trans ?_ (l.le.trans (add_le_add (iInf_le f _) le_rfl)))⟩
  rw [add_comm, Rk.add_of_le (gen_mono (le_add_of_nonneg_left (smul_nonneg (half_pos pos).le z))) bot_le, ← add_assoc, ← add_smul, add_halves]

theorem exists_replace (c : IsConvex D) (p : 0 < ρ) : ∃ θ > 0, ∀ ⦃A J E u v Y T⦄ ⦃z : B.Mix A⦄ ⦃σ w y : 𝔼⦄, E ≤ D → ‖w‖ ≤ θ → 2 * ‖y‖ ≤ θ → IsUnit σ →
    (∀ b, Commute σ (emb Φ 𝔼 (placed J (z.c b)))) → (∀ a ∈ A, y ∣ σ * u a - v a ∧ ((Z.pairing S).gen E).map (Z.inner S (v a)) ≤ (Z.pairing S).gen D) → IsConvex E →
    Y ≤ (Z.pairing S).gen E → T ≤ (Z.pairing S).gen E → IsUnit (z.of S J u) → Rk (Submodule.map (Z.inner S (z.of S J u)) Y) (Z.spread S z J u T ⊔ w • ⊤) = 0 →
    Rk (Y.map (Z.inner S (z.of S J v))) (Z.spread S z J v T) ≤ .ofReal ρ ∧
      Rk ((Z.pairing S).gen E) (((Z.pairing S).gen E).map (Z.inner S (z.of S J v))) ≤ Rk ((Z.pairing S).gen D) ((Z.pairing S).gen E) + .ofReal ρ := by
  obtain ⟨⟨θ, θ0, stable⟩, δ, δ0, small⟩ := And.intro (Z.exists_stable S c p) (Z.exists_modulus S c p)
  refine ⟨_, lt_min θ0 δ0, fun A J E u v Y T z σ w y le nw ny unit comm h cE lY lT inv null => ?_⟩
  rw [le_min_iff] at nw ny
  obtain ⟨x, dvd, n⟩ := exists_dvd_all .univ fun b => emb Φ 𝔼 (placed J (z.c b)) * y
  replace n : ‖x‖ ≤ 2 * ‖y‖ := n.trans (by simpa using Finset.sum_le_sum (s := .univ) fun b _ => rank_mul_le_right (emb Φ 𝔼 (placed J (z.c b))) y)
  have term (b) {a} (m : a ∈ A) : x ∣ σ * (emb Φ 𝔼 (placed J (z.c b)) * u a) - emb Φ 𝔼 (placed J (z.c b)) * v a := by
    rw [(comm b).left_comm, ← mul_sub]; exact (dvd b (Finset.mem_univ b)).trans (mul_dvd_mul_left _ (h a m).1)
  have all : x ∣ σ * z.of S J u - z.of S J v := by
    simp only [Mix.of, Finset.mul_sum, ← Finset.sum_sub_distrib, ← mul_assoc σ (_ * _), ← sub_mul]
    exact Finset.dvd_sum fun b _ => Finset.dvd_sum fun _ m => (term b m).mul_right _
  have comp (f g Y) : Submodule.map (Z.inner S (f * g)) Y = ev (ev f) • Submodule.map (Z.inner S g) Y := by rw [map_mul]; exact Submodule.map_comp ..
  have near {f g} (d : x ∣ f - g) (Y) : Submodule.map (Z.inner S f) Y ≤ Y.map (Z.inner S g) ⊔ ev (ev x) • ⊤ :=
    Z.smul_le_of_dvd S (f := ev (ev f)) (g := ev (ev g)) (by simpa only [map_sub] using map_dvd ev (map_dvd ev d)) Y
  have inside (b) {a ξ} (m : a ∈ A) (i : ξ ∈ (Z.pairing S).gen E) : Z.inner S (emb Φ 𝔼 (placed J (z.c b)) * v a) ξ ∈ (Z.pairing S).gen D := by
    rw [map_mul]; exact Z.inner_y S c _ ((h a m).2 ⟨ξ, i, rfl⟩)
  have into : ((Z.pairing S).gen E).map (Z.inner S (z.of S J v)) ≤ (Z.pairing S).gen D := Submodule.map_le_iff_le_comap.2 fun ξ i => by
    simp only [Submodule.mem_comap, Mix.of, map_sum, LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun b _ => Submodule.sum_mem _ fun a m => by rw [map_mul]; exact inside b m (Z.inner_y S cE _ i)
  constructor
  · rw [← zero_add (ENNReal.ofReal ρ), ← null]
    refine stable (ev (ev σ)) (ev (ev x)) w (by rw [norm_hom, norm_hom]; linarith) nw.1 ((Submodule.map_mono lY).trans into)
      (iSup_le fun b => iSup₂_le fun a m => Submodule.map_le_iff_le_comap.2 fun _ i => inside b m (lT i)) (by rw [← comp]; exact near (dvd_sub_comm.1 all) Y) ?_
    simp only [spread, Submodule.smul_iSup', ← comp]
    refine iSup_le fun b => iSup₂_le fun a m => (near (term b m) T).trans (sup_le_sup_right ?_ _)
    exact le_iSup_of_le b (le_iSup₂_of_le a m le_rfl)
  refine (Rk.mono_left (gen_mono le)).trans (ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top (Z.finite_gen S c) (Rk.mono_left into)) ?_)
  obtain ⟨⟨l, e⟩, k, o⟩ := And.intro (unit.mul inv).exists_left_inv all
  rw [Rk.add_of_le into bot_le, ← Rk.add_of_le (gen_mono (S := Z.pairing S) le) bot_le, ← Rk.map_add_ker (Z.inner S (z.of S J v)) ((Z.pairing S).gen E), add_right_comm, ← add_assoc]
  refine add_le_add le_rfl ((small (ev (ev (l * x))) (by grw [norm_hom, norm_hom, rank_mul_le_right, n, ny.2])).trans'
    (Rk.mono_left (inf_le_inf (gen_mono le) fun ξ (m : Z.inner S _ ξ = 0) => ⟨Z.inner S k ξ, trivial, ?_⟩)))
  change (Z.inner S (l * x) * Z.inner S k) ξ = ξ
  rw [← map_mul, mul_assoc, ← o, mul_sub, e]; simp [m]

variable {Z S} {C : S.Slight} {H : C.Action} {W : Submodule (UltraPower X.F tripleUltrafilter)ᵐᵒᵖ (Z.AmbientModule₂ S)} {π : Z.AmbientModule₂ S →ₗ[(UltraPower X.F tripleUltrafilter)ᵐᵒᵖ] H.M} [OpField K] [Consts K S.G]
  {j : K →ₒ X.F} {F₀ : Set X.F} (core : S.IsCore j F₀)
include core

theorem Shows.exists_exact (sh : Z.Shows H W π) {J σ} {α : X.F → 𝔽} (c : IsConvex D) (cE : IsConvex E) (deg : ∀ v ∈ V, α v ∈ secs X D) {f} (m : f ∈ span Kᵐᵒᵖ (S.x '' V)) :
    ∃ p ∈ S.polys, Z.Lifts π (raise p) (H.val p) ∧ (∀ u ∈ (Z.pairing S).gen E, Z.inner S (raise p) u ∈ (Z.pairing S).gen (D + E)) ∧
      twice S.x σ * S.embed (moveHom J f) - p ∈ span 𝔽ᵐᵒᵖ (twice S.x '' ((fun v => σ * X.self.embed (move J v) - α v) '' V)) := by
  refine Submodule.span_induction (forall_mem_image.2 fun v m => ?_) ⟨0, zero_mem _, by simp [Lifts.zero], by simp, by simp only [map_zero, mul_zero, sub_zero, zero_mem]⟩
    (fun _ _ _ _ ⟨p, a, b, c, d⟩ ⟨q, a', b', c', d'⟩ => ⟨_, add_mem a a', by rw [map_add, H.val_add a a']; exact b.add b',
      fun u m => by simpa using add_mem (c u m) (c' u m), by simpa only [map_add, mul_add, add_sub_add_comm] using add_mem d d'⟩) (fun t f _ ⟨p, a, b, c, d⟩ => ?_) m
  · have i : α v ∈ allDegreeSections X := ⟨D, c, deg v m⟩
    refine ⟨_, x_mem (.of_mem i), H.val_x (.of_mem i) ▸ sh.x i, fun u k => ?_, subset_span ⟨_, ⟨v, m, rfl⟩, by rw [map_sub, map_mul, ← S.embed_x, hom_move]; rfl⟩⟩
    rw [inner_raise, ← map_ev]; exact Pairing.map_gen (S := Z.pairing S) (move_mem_sections even (deg v m)) E ⟨u, k, rfl⟩
  · obtain ⟨i, e⟩ := H.val_mul_y (core.move ⟨t.unop, rfl⟩ J) a
    refine ⟨_, i, by rw [e, map_mul, S.raise_y]; exact b.mul (sh.y _), fun u m => by rw [map_mul, map_mul, S.raise_y]; exact c _ (Z.inner_y S cE _ m), ?_⟩
    rw [show S.embed (moveHom J _) = _ from Slight.Action.embed_smul core t f, ← mul_assoc, ← sub_mul]; exact Submodule.smul_mem _ (op _) d

omit core in
theorem _root_.FormsAsCovers.Summit.Diagonal.Seeds.covers_of_near {k M ι : Type} [OpField k] [AddCommGroup M] [Module kᵐᵒᵖ M] {A : Finset ι} {σ : Module.End kᵐᵒᵖ M}
    {c : Bool → _} (ω : Bool → ι → _) {u v : ι → Module.End kᵐᵒᵖ M} {r} (unit : IsUnit σ) (comm : ∀ b, Commute σ (c b)) (h : Rk (⨆ a ∈ A, (σ * u a - v a).range) ⊥ ≤ r)
    (Y : Submodule kᵐᵒᵖ M) : letI z (u : ι → _) := LinearMap.range (∑ b, ∑ a ∈ A, c b * u a * ω b a); letI T (u : ι → Module.End kᵐᵒᵖ M) := ⨆ b, ⨆ a ∈ A, Y.map (c b * u a)
    Rk ⊤ (z u) ≤ Rk ⊤ (z v) + 2 * r ∧ Rk (z u) (T u) ≤ Rk (z v) (T v) + 2 * r := by
  let R := ⨆ b, (⨆ a ∈ A, (σ * u a - v a).range).map (c b)
  have small : Rk R ⊥ ≤ 2 * r := (Rk.iSup_le_sum ..).trans ((Finset.sum_le_card_nsmul _ _ r fun b _ => (gauge_smul_le Rk (c b) _).trans h).trans (by simp))
  have term (b) {a} (m : a ∈ A) (ξ) : (σ * (c b * u a) - c b * v a) ξ ∈ R := by
    rw [(comm b).left_comm, ← mul_sub]; exact Submodule.mem_iSup_of_mem b ⟨_, Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem m ⟨ξ, rfl⟩), rfl⟩
  have same {f g : Module.End kᵐᵒᵖ M} (h : ∀ ξ, (σ * f - g) ξ ∈ R) (Y : Submodule kᵐᵒᵖ M) : ((Y.map f).map σ).map R.mkQ = (Y.map g).map R.mkQ := by
    simp only [← Submodule.map_comp]; exact congrArg Y.map (LinearMap.ext fun ξ => (Submodule.Quotient.eq R).2 (h ξ))
  have all := same (f := ∑ b, ∑ a ∈ A, c b * u a * ω b a) (g := ∑ b, ∑ a ∈ A, c b * v a * ω b a) (fun ξ => by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, LinearMap.sum_apply]
    exact R.sum_mem fun b _ => R.sum_mem fun a m => term b m (ω b a ξ)) ⊤
  obtain ⟨inj, onto⟩ := (Module.End.isUnit_iff σ).1 unit
  have le {U V U' V' : Submodule kᵐᵒᵖ M} (a : (U.map σ).map R.mkQ = U'.map R.mkQ) (b : (V.map σ).map R.mkQ = V'.map R.mkQ) : Rk U V ≤ Rk U' V' + 2 * r := by
    grw [← Rk.map_eq inj U, Rk.triangle _ (V.map σ ⊔ R.mkQ.ker), ← Rk.map_map, a, b, Rk.map_le, Rk.self_sup, R.ker_mkQ, Rk.anti_right (X := R) bot_le, small]
  simp only [Submodule.map_top] at all
  exact ⟨le (by rw [Submodule.map_top σ, LinearMap.range_eq_top.2 onto]) all,
    le all (by simp only [Submodule.map_iSup]; exact iSup_congr fun b => biSup_congr fun _ m => same (term b m) Y)⟩

theorem exists_covers (Z : B.Seed) (z : 0 ≤ t) (cR : IsConvex R) (R0 : 0 ≤ R) (p : 0 < ε) : ∃ ν > (0 : ℝ), ∃ L, ∀ ⦃H : C.Action⦄ ⦃W π⦄, Z.Shows H W π →
    Rk (Z.pairing S).all ((Z.pairing S).gen (t • X.first) ⊔ W) = 0 → H.Covers K (range j) (ν • R) L ε := by
  obtain ⟨ν, ν0, E, cE, le, gap⟩ := (Z.isFree S).exists_gap (convex_first X z) (Divisors.add_mem cR X.isConvex_first) (add_nonneg R0 X.first_nonneg) (half_pos p)
  rw [smul_add] at gap
  have big := X.isBig_first.smul ν0
  obtain ⟨s, few⟩ := Z.exists_eventually_few_tensor (Divisors.add_mem (Divisors.smul_mem ν0.le cR) cE)
  refine ⟨ν, ν0, 4 * s + 1, fun H W π sh spans η η0 => ?_⟩
  have dense : Rk ⊤ (((Z.pairing S).gen E).map π) = 0 := Rk.zero_trans sh.dense (le_zero_iff.1 (by grw [sh.Rk_le, ← gen_mono le, spans]))
  obtain ⟨ρ, ρ0, tiny⟩ := exists_pos_mul_lt (lt_min η0 (half_pos p)) 4
  have cD := Divisors.add_mem (Divisors.smul_mem ν0.le cR) big.1
  obtain ⟨⟨ζ, ζ0, replace⟩, δ, δ0, small⟩ := And.intro (Z.exists_replace S (Divisors.add_mem cD cE) ρ0) (H.modulus ρ0)
  obtain ⟨θ, θ0, less⟩ := exists_pos_mul_lt (lt_min ζ0 (lt_min δ0 ν0)) 4
  simp only [lt_min_iff] at tiny less
  obtain ⟨U, lim, fU, inside, near⟩ := Z.exists_aside S cE ρ0
  filter_upwards [eventually_isSystem _ θ0, ((systems_tens tendsto_fst (lim.comp tendsto_snd)).eventually (few θ θ0)).curry] with V sys few sub A above coef κ κ0 rich J
  obtain ⟨z, T, w, nw, part, size, unit, null⟩ := Z.exists_mix S (W := Z.times U) (r := s) (s := (4 * s + 1) / κ) (fun _ => finite_tens (fU _) (Z.finite _))
    (eventually_outer.2 (few.mono fun _ h => h.mono fun _ h => h.of (((Under.of_span above).tens_right _).left (.assoc ..)))) κ0 rich (by simp [κ0.ne']) θ0 J
  obtain ⟨T₀, count, lies⟩ := exists_lies (placed J <| z.c ·)
  obtain ⟨σ, mσ, off, y, ny, clear⟩ := ((sys.move J).2.weaken le_rfl (first_mono X (t' := ν) (by linarith)) (add_le_add le_rfl (first_mono X (t' := ν) (by linarith)))).exists_unit
    big.1 big.2 cD ((sys.1.image _).image _).countable count
  choose! α deg dvd using fun v m => clear _ ⟨_, ⟨v, m, rfl⟩, rfl⟩
  choose! f poly lift maps error using fun a (m : a ∈ A) => sh.exists_exact core (J := J) (σ := σ) cD cE deg (coef ⟨a, m, rfl⟩)
  obtain ⟨first, second⟩ := replace (v := (raise <| f ·)) (y := raise (twice S.x y)) (le_add_of_nonneg_left (add_nonneg (smul_nonneg ν0.le R0) big.2)) (nw.trans (by linarith))
    (by rw [OpHom.rank_map, OpHom.rank_map]; linarith) ((σ.isUnit.map (twice S.x)).map raise)
    (fun b => (commute_of_lies ((emb Φ 𝔼).lies_iff.2 (lies.apply b)) (raise.lies_iff.2 ((twice S.x).lies_iff.2 off))).symm)
    (fun a m => ⟨(map_dvd raise (span_le (p := ideal 𝔽 (twice S.x y)).2 (image_subset_iff.2 (image_subset_iff.2 fun v i => map_dvd _ (dvd v i))) (error a m))).trans
      (Eq.dvd (by rw [map_sub, map_mul, hom_move S.x]; exact congrArg (_ * · - _) (raise_mk fun _ => _))), Submodule.map_le_iff_le_comap.2 (maps a m)⟩)
    cE inside (part.trans inside) unit null
  have all := inside.trans (gen_le_all cE)
  have tight : IsTight σ.1 := .of_mem ⟨_, big.1, mσ⟩
  have value {a} (m : a ∈ A) : twice S.x σ * S.embed (move J (S.x a)) - f a ∈ S.polys ∧
      H.val (twice S.x σ * S.embed (move J (S.x a)) - f a) = H.x σ * H.at' J (S.x a) - H.val (f a) := by
    have := H.val_both tight (.of_mem (one_mem _)) (H.fixed_mem core (Submodule.span_mono (image_mono sub) (coef ⟨a, m, rfl⟩)) J)
    simp only [map_one, mul_one] at this
    exact (H.val_sub this.1 (poly a m)).imp_right (·.trans (congrArg (· - _) this.2))
  have := small (image_subset_iff.2 fun _ m => (value m).1) (((Slight.Exact.left C (sys.1.image _) (forall_mem_image.2 dvd)).of_span (A.finite_toSet.image _)
    (image_subset_iff.2 error)).mono (by linarith))
  simp +contextual only [iSup_image, Finset.mem_coe, value] at this
  obtain ⟨a, b⟩ := covers_of_near (fun b a => H.y (placed J (z.ω b a))) (H.acts.unit ⟨_, big.1, mσ⟩) (fun b => H.acts.comm tight (.symm ⟨T₀, lies.apply b, off⟩)) this
    ((Z.aside S T).map π)
  have total := Lifts.sum (s := .univ) fun b _ => .sum fun a m => ((sh.y (placed J (z.c b))).mul (lift a m)).mul (sh.y (placed J (z.ω b a)))
  refine ⟨z, Rk.closure ((Z.aside S T).map π), Saturated.fg (Rk.closed_closure _), fun φ => Submodule.map_le_iff_le_comap.2 fun _ m => Global.Charts.map_mem_cl m _ fun v m =>
    Rk.le_closure _ (Submodule.map_mono (Z.aside_keep S T φ) (((sh.y φ).map (part.trans all)).ge ⟨v, m, rfl⟩)),
    by grw [Rk.closure_left, Rk.map_bot, Rk.anti_right bot_le, size], a.trans ((add_le_add ?_ le_rfl).trans (b := .ofReal (ε / 2) + .ofReal ρ + _) ?_),
    (Rk.anti_right ?_).trans (b.trans ((add_le_add ?_ le_rfl).trans (b := .ofReal ρ + .ofReal ρ + _) ?_))⟩
  · exact (Rk.triangle ..).trans (add_le_of_nonpos_of_le dense.le ((Rk.anti_right ((total.map (gen_le_all cE)).trans_le LinearMap.map_le_range)).trans
      ((Rk.map_le ..).trans (second.trans (add_le_add gap le_rfl)))))
  · rw [two_mul, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ENNReal.ofReal_le_ofReal_iff] <;> linarith
  · exact iSup_mono fun b => iSup₂_le fun a m => (Submodule.map_comp ..).trans_le (Submodule.map_mono (le_iSup₂_of_le _ ⟨a, m, rfl⟩ (Submodule.map_mono (Rk.le_closure _))))
  · refine (Rk.triangle ..).trans (add_le_add (le_trans (Rk.mono (Submodule.map_top _).ge (total.map all).ge) ((Rk.map_le ..).trans
      ((Rk.triangle ..).trans (add_le_of_nonpos_of_le dense.le ((Rk.map_le ..).trans near))))) (le_trans (Rk.anti_right ?_) ((Rk.map_le π ..).trans first)))
    simp only [spread, Submodule.map_iSup]
    exact iSup_mono fun b => iSup₂_mono fun a m => (((sh.y _).mul (lift a m)).map (part.trans all)).le
  · rw [two_mul, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ENNReal.ofReal_le_ofReal_iff] <;> linarith

end FormsAsCovers.Summit.Diagonal.Fibration.Seed
