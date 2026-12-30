import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.PointsToComplexes
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Walls.WeightTransfer

namespace FormsAsCovers.Infinity.True.Wall

open Tests Space Sheaves Filter Topology Finset Near.Arch
open FormsAsCovers.Infinity.Norm (Setup)
open Near (NormOn)
open MvPolynomial (X)

variable {P : Type} {Y : Space P} {m q : ℕ} {E G V : P → ℝ} {θ : ℝ}

theorem layer_mono {T : Sheaves P} {K z z' G G' v B m c d d'} (h : Layer T K z G v B m c d) (a : ∀ M, T.LiesOn z M → T.LiesOn z' M)
    (b : ∀ M, T.LiesOn G M → T.LiesOn G' M) (le : d ≤ d') : Layer T K z' G' v B m c d' :=
  ⟨fun p l d => (h.piece p l d).imp_left (b _), fun p q e x y f => (h.split p q e x y ⟨f.1, f.2, fun i => f.3 (b _ i), fun i j => f.4 (b _ i) (a _ j)⟩).trans (by have := f.2.2; gcongr),
    fun p q e x y f => (h.swap p q e x y ⟨f.1, f.2, fun i => f.3 (i.imp_left (b _)), fun i j => f.4 (i.imp_left (b _)) (a _ j)⟩).trans (by have := f.2.2; gcongr)⟩

structure IsFlat (Y : Space P) (z E G : P → ℝ) : Prop where
  concave : -G ∈ Y.Convex
  le : G ≤ E
  flat : Y.FlatOn {p | 0 < G p + z p} (E ⊔ 0)

structure DominatesDeepParts (F : Setup Y) (W E : P → ℝ) : Prop where
  concave : -E ∈ Y.Convex
  le : E ≤ W
  dom : ∃ q : ℕ, ∀ l : ℕ, F.Dom ((l + 2) ^ q) ((E - (l : ℝ) • F.z) ⊔ 0)

set_option maxHeartbeats 400000 in
theorem Data.exists_layer (S : Data Y) (k : DominatesDeepParts S.F S.W E) (eD : S.D = E ⊔ 0) (cG : -G ∈ Y.Convex) (le : G ≤ E) (one : 1 ≤ S.L) (pθ : 0 < θ) (lθ : θ ≤ 1) :
    ∃ q : ℕ, ∀ᶠ x in S.late, ∀ n M, x.s ≤ (S.C n)⁻¹ → x.T.LiesOn G M →
      letI c := x.T.mass M / (n + 1) + S.C n * x.T.mass (x.T.cone (θ • S.D) M)
      ∃ B, Layer x.T S.L S.F.z (G ⊓ S.deep x.l) (θ • S.D) B (S.L * x.T.mass M) c ((x.l + 2) ^ q * (S.L * x.T.mass M)) ∧
        ∀ φ b a, 0 < b → HasNormsOnClassAndDivisor x.T S.F.z (x.T.LiesOn G) b a φ → |φ M - φ (B (θ • S.D))| ≤ S.L * a * x.T.mass M + b * c := by
  obtain ⟨q, dom⟩ := k.dom
  obtain ⟨r, r₀, r₁, r₂⟩ := ((Polar.convex_divisor_aux_of_bounded fun _ => 2).and ((Polar.convex_divisor_aux_of_bounded (·)).and (Polar.convex_divisor_aux_of_bounded fun R => (4 * R) ^ q * S.F.R))).exists
  have concavity (l j : ℕ) : -(θ • E - (j : ℝ) • (θ * l) • S.F.z) ∈ Y.Convex := by
    convert add_mem (Y.Convex.smul_mem pθ.le k.concave) (Y.Convex.smul_mem (by positivity : 0 ≤ j * (θ * l)) S.band.convex) using 1; module
  have nef {u} (c : -u ∈ Y.Convex) := (eventually_nef c).and (eventually_nef (Y.sup_mem c (zero_mem _)))
  refine ⟨r * ⌈S.L⌉₊, ?_⟩
  filter_upwards [S.rich (eventually_nef S.band.convex), S.isLong, S.layered, S.depth (Q := fun l _ => 0 < l) ((eventually_gt_atTop 0).mono fun _ h => .of_forall fun _ => h),
    S.theories (eventually_countable_forall.2 fun l => Near.Arch.eventually_dom (dom l) (by positivity)),
    S.rich (eventually_countable_forall.2 fun l => eventually_countable_forall.2 fun j => (nef (concavity l j)).and
      (nef (neg_inf (θ • G) _ ▸ Y.sup_mem (smul_neg θ G ▸ Y.Convex.smul_mem pθ.le cG) (concavity l j))))] with ⟨T, s, l⟩ cz long layers pl dom nef n M small on
  dsimp only at *
  have two : (2 : ℝ) ≤ l + 2 := by simp
  have pos (u : P → ℝ) : θ • u ⊔ 0 = θ • (u ⊔ 0) := by ext; simp [mul_max_of_nonneg _ _ pθ.le]
  have shrink {R u} (d : T.Dom R u) : T.Dom R (θ • u) := by simpa using d.smul ((abs_of_pos pθ).trans_le lθ)
  have := S.F.one_le; have := T.mass_nonneg M
  obtain ⟨B, layer, whole⟩ := layers.flat (z := (θ * l) • S.F.z) (A := θ • E) (G := θ • G) (M := M) (R := (l + 2) ^ r) n
    (T.Nef.smul_mem (by positivity) cz) (smul_nonneg (by positivity) S.F.nonneg) (smul_le_smul_of_nonneg_left le pθ.le) (r₀ _ two)
    (fun j => by rintro _ (rfl | rfl); exacts [(nef l j).1, (nef l j).2]) (by rw [pos, ← eD]; exact shrink (long.point.mono small))
    (mul_smul θ (l : ℝ) S.F.z ▸ shrink (((long.fibre.mono long.le_one).smul le_rfl).mono ((r₁ _ two).trans' (by simp))))
    (fun j le => by
      rw [show θ • E - (j : ℝ) • (θ * l) • S.F.z = θ • (E - ((j * l : ℕ) : ℝ) • S.F.z) by push_cast; module, pos]
      exact shrink ((dom _).mono ((r₂ _ two).trans' (by gcongr; grw [le]; push_cast; linarith))))
    (on.of_le θ⁻¹ fun _ _ => (inv_mul_cancel_left₀ pθ.ne' _).ge)
  rw [pos, ← eD] at layer whole
  refine ⟨B, layer_mono layer (fun _ h => h.of_smul) (fun _ h => h.of_le θ fun p _ => ?_) (by rw [pow_mul]; gcongr _ * ?_; exact le_mul_of_one_le_left ‹_› one), fun φ b a pb f => ?_⟩
  · dsimp [Data.deep]; rw [mul_min_of_nonneg _ _ pθ.le]; exact min_le_min_left _ (by linarith [mul_le_mul_of_nonneg_left (k.le p) pθ.le])
  have scale {x y : ℝ} : |b⁻¹ * x| ≤ y ↔ |x| ≤ b * y := by rw [abs_mul, abs_inv, abs_of_pos pb, inv_mul_le_iff₀ pb]
  have := whole (b⁻¹ • φ) (a / b) ⟨f.1.smul _, ⟨zero_le_one, div_nonneg f.2.2 pb.le⟩, fun i => scale.2 (by simpa using f.3 i.of_smul),
    fun i z => scale.2 ((f.4 i.of_smul z.of_smul).trans_eq (by field_simp))⟩
  exact (scale.1 ((congrArg _ (mul_sub ..)).trans_le this)).trans_eq (by field_simp)

section

variable {F : Setup Y} {Z : Y.Convex} {τ W : P → ℝ} {π : Patches P} {K : ℝ} {Φ : Ultrafilter P → ℝ → List (Norm.Term F (m + 1)) → Prop} {ζ : ℕ → Tests.Poly P}
  (s : Sound q F Z τ V W (E ⊔ 0) π K) (pt : Pointwise m F Z τ V W π Φ) (h : IsFlat Y F.z E G)
include s h

theorem cls_flat {U : Ultrafilter P} (on : ∀ᶠ p in U, 0 < G p) : F.cls (F.near F.z U) (X (E ⊔ 0)) = 0 := by
  have near := near_of (F := F) (add_mem (neg_mem_iff.1 (Space.mem_div h.concave)) s.band.dz) (on.mono fun _ p => le_add_of_nonneg_left p.le)
  have semi {u} : Y.ConvexOn {p | 0 < G p + F.z p} u → F.Semi (F.near F.z U) u := fun ⟨_, c, e⟩ => (semi_of_convex c).congr (near.mono e)
  exact Setup.Flat.cls (h.flat.imp semi semi) s.tame

include pt

theorem cycle_decay (i r : ℕ) : ∀ᶠ l in atTop, ∀ U, Level F W l U → (∀ᶠ p in U, 0 < G p) → ‖F.cls (F.near F.z U) (π.cycle (E ⊔ 0) i)‖ ≤ 1 / (l + 2) ^ r :=
  (s.based_decay pt i r).mono fun _ k U level on => by simpa [cls_flat s h on] using (k U level).choose_spec.2

theorem exists_decay (steps : Steps F Z W (E ⊔ 0) π ζ) {ε} (pε : 0 < ε) : ∃ l₀ : ℕ, ∀ N : ℕ, ∀ᶠ j in atTop, ∀ U, ∀ k ≥ l₀, Level F W k U → (∀ᶠ p in U, 0 < G p) →
    ‖(long N F Z).cls (F.near F.z U) (ζ j)‖ ≤ ε / (N + 1) := by
  obtain ⟨B, pB, steps⟩ := steps
  obtain ⟨l₀, first⟩ := (eventually_inv (show 0 < ε / (2 * B) by positivity)).exists
  refine ⟨l₀, fun N => ?_⟩
  obtain ⟨δ, pδ, eδ⟩ : ∃ δ > 0, ε / (N + 1) = δ + (δ + δ) := ⟨ε / (N + 1) / 3, by positivity, by ring⟩
  obtain ⟨I, tail⟩ := (s.tidy.summable.mul_right (F.R * fee F)).vanishing (Iic_mem_nhds pδ)
  obtain ⟨S, pS, total⟩ := s.exists_sum 0
  filter_upwards [eventually_ge_atTop N, eventually_inv (div_pos pδ pB),
    eventually_forall_ge_atTop.2 ((eventually_inv (show 0 < δ / (S + 1) by positivity)).and (I.eventually_all.2 fun i _ => cycle_decay s pt h i 1))]
    with j big small cycles U k le level on
  obtain ⟨l, late, ξ, mem, e, -, step⟩ := steps j
  have upto : π.upto (E ⊔ 0) (2 * l + 5) ∈ F.polys := sum_mem fun i _ => F.polys.smul_mem (s.tidy.bounded_cycle i).mem _
  rw [pow_one] at first small; rw [e]
  obtain top | deep := le_or_gt k l
  · obtain ⟨Q, -, -, rest⟩ := step.rest N U top level
    rw [map_sub, map_mul, cls_long (Setup.X_mem s.tame) (zero_mem _) ((cls_flat s h on).trans (map_zero _).symm), map_zero, zero_mul, sub_zero] at rest
    grw [rest, div_eq_mul_one_div B, ← show l₀ ≤ k from le, first, show (1 / (l + 2) : ℝ) ≤ 1 / (N + 1) by gcongr; exacts [big.trans late, one_le_two]]
    exact le_of_eq (by field_simp; ring)
  obtain ⟨inv, cycles⟩ := cycles k (by omega)
  rw [map_add, eδ]
  refine norm_add_le_of_le ((step.far N U (level.mono fun p h => h.1.trans_le' (by have : 0 ≤ F.z p := F.nonneg p; gcongr))).trans
    (by grw [div_eq_mul_one_div B, ← show j ≤ l from late, small, mul_div_cancel₀ _ pB.ne'])) ((norm_long upto).trans ?_)
  simp only [Patches.upto, map_sum, map_smul]
  rw [← sum_inter_add_sum_sdiff _ I]
  refine norm_add_le_of_le ((norm_sum_le_of_le (n := fun i => |π.c i| * (i + 2) ^ 0 * (δ / (S + 1))) _ fun i m => ?_).trans ?_)
    ((norm_sum_le_of_le _ fun i _ => ?_).trans (tail _ sdiff_disjoint))
  · grw [norm_smul, cycles i (mem_inter.1 m).2 U level on, inv]; simp
  · grw [← sum_mul, (total _).trans (lt_add_one S).le, mul_div_cancel₀ _ (by positivity)]
  · grw [norm_smul, (s.tidy.bounded_cycle i).cls, Real.norm_eq_abs]; apply le_of_eq; ring

end

variable {F : Setup Y} {Z : Y.Convex} {τ W D : P → ℝ} {π : Patches P} {K L B c : ℝ} {C : ℕ → ℝ} {ζ : ℕ → Tests.Poly P}

theorem theories_wider : F.theories ≤ (wider F).theories := le_inf inf_le_left <| le_principal_iff.2 <| F.fits.mono fun T f =>
  ⟨f.dim, by convert add_mem f.nef T.nef using 1; dsimp; module, f.thick⟩

theorem of_long {Q : ℕ → Sheaves P → Prop} (h : ∀ N, ∀ᶠ T in (long N (wider F) Z).theories, Q N T) :
    ∀ᶠ T in F.theories, ∀ s > 0, s ≤ c → T.Dom s (c • Z.1) → ∃ N : ℕ, c / (2 * s) ≤ N + 1 ∧ Q N T := by
  filter_upwards [F.rich (eventually_countable_forall.2 fun N => eventually_inf_principal.1 (h N)), F.fits, F.rich (eventually_nef Z.2)] with T all fits nef s ps le dom
  obtain ⟨N, e⟩ := Nat.exists_eq_add_one.2 (Nat.floor_pos.2 ((one_le_div ps).2 le))
  obtain ⟨up, low⟩ := (Nat.floor_eq_iff' N.succ_ne_zero).1 e
  push_cast at up low
  refine ⟨N, by rw [mul_comm, ← div_div]; linarith [N.cast_nonneg (α := ℝ)], all N ⟨fits.dim, ?_, fits.thick⟩⟩
  convert add_mem (add_mem fits.nef (T.Nef.smul_mem (inv_pos.2 ps).le dom.2)) (T.Nef.smul_mem (sub_nonneg.2 up) nef) using 1
  ext; simp; field_simp; ring

variable (F τ W D K L C ζ) in
def IsWall (u G : P → ℝ) : Prop := ∀ ε > 0, ∃ l : ℕ, ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ A : ℝ in atTop, ∀ᶠ T in F.theories, ∀ s ≤ A⁻¹, IsLong F τ W D (fun _ : Unit => u) K T s →
  Layered T L C → ∀ᶠ j in atTop, ∀ χ, T.IsTest (fun _ => True) 1 χ → ∀ M, T.LiesOn (G ⊓ (W - (l : ℝ) • F.z)) M →
    |T.op (ζ j) χ M| ≤ s * (ε * T.mass M + A * T.mass (T.cone (θ • D) M))

variable (C) in
abbrev data {F : Setup Y} (s : Sound q F Z τ V W D π K) (pK : 0 < K) (one : 1 ≤ L) : Data Y := ⟨F, τ, W, D, K, L, C, s.band, s.div.1, pK, one_pos.trans_le one⟩

set_option maxHeartbeats 1000000 in
theorem isWall {Φ} (s : Sound q (wider F) Z τ V W (E ⊔ 0) π K) (pt : Pointwise m (wider F) Z τ V W π Φ) (steps : Steps (wider F) Z W (E ⊔ 0) π ζ)
    (near : IsNear F τ W (E ⊔ 0) (fun _ : Unit => c • Z.1) π K B ζ) (pc : 0 < c) (pK : 0 < K) (one : 1 ≤ L) (pC : ∀ n, 0 < C n) (kinks : DominatesDeepParts (wider F) W E)
    (h : IsFlat Y F.z E G) (zero : ∀ i, (data C s pK one).ev G (E ⊔ 0) (π.cycle (E ⊔ 0) i) = 0) : IsWall F τ W (E ⊔ 0) K L C ζ (c • Z.1) G := fun ε₀ p₀ => by
  obtain ⟨ε, pε, rfl⟩ : ∃ ε > 0, ε₀ = (3 * L + 1) * ε := ⟨ε₀ / (3 * L + 1), by positivity, by field_simp⟩
  set S := data C s pK one
  obtain ⟨l₀, decay⟩ := exists_decay s pt h steps (ε := ε * c / (4 * K)) (by positivity)
  obtain ⟨I, tail⟩ := ((s.summable (q + q)).mul_right (|K| * (2 * fee (wider F) + 2))).vanishing (Iic_mem_nhds pε)
  have main : S.ev G (E ⊔ 0) (∑ i ∈ I, π.c i • π.cycle (E ⊔ 0) i) = 0 := by simp [zero]
  have concavity := S.concave h.concave l₀
  refine ⟨l₀, ?_⟩
  filter_upwards [(Submodule.Quotient.mk_eq_zero _).1 main ε pε, Ioc_mem_nhdsGT one_pos] with θ ⟨κ, pκ, main⟩ ⟨pθ, lθ⟩
  obtain ⟨n, error⟩ := exists_nat_one_div_lt (show 0 < ε / (|B| + 1 + κ) by positivity)
  obtain ⟨r, layer⟩ := S.exists_layer kinks rfl concavity (inf_le_left.trans h.le) one pθ lθ
  have top (N) := eventually_countable_forall.2 fun j => eventually_imp_distrib_left.2 <| normOn_of_based (F := long N (wider F) Z) (K := K) (u := Empty.elim)
    (b := ε * c / (4 * K) / (N + 1)) (polys_long (near.mem j)) nofun concavity (neg_mem_iff.1 (Space.mem_div concavity)) s.div.1 le_rfl (by positivity)
  choose N many l null using near.near
  filter_upwards [eventually_ge_atTop (C n), eventually_ge_atTop L, eventually_ge_atTop c⁻¹, eventually_ge_atTop ((|B| + 1 + κ) * C n)] with A a₁ a₂ a₃ a₄
  filter_upwards [theories_wider (layer.and (main r)), theories_wider (eventually_countable_forall.2 (s.deepNorm pt)), of_long (c := c) top, near.isTest,
    F.rich (eventually_countable_forall.2 fun j => eventually_null (Ideal.mem_iInf.1 (null j) ⟨W - l j • F.z, fun _ q _ => (sub_pos.1 q).le⟩) (s.band.deep _))]
    with T layer deep top test null t small long layers
  have long' : IsLong (wider F) τ W (E ⊔ 0) Empty.elim K T t := ⟨long.1, long.2, long.3, long.4, long.5, long.6, long.7, nofun⟩
  have pt := long.pos; have := pC n
  obtain ⟨k, scale, top⟩ := top t pt (small.trans (inv_le_of_inv_le₀ pc a₃)) (long.base ())
  filter_upwards [decay k, test t long, (tendsto_finset_range.comp (tendsto_atTop_mono many tendsto_id)).eventually_ge_atTop I] with j decay test sub χ hχ M on
  obtain ⟨d, ⟨layer, main⟩, deep, far⟩ := (Eventually.and (layer t long' layers) (((range (N j)).eventually_all.2 fun i _ => deep i t long').and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (l j)))).exists
  obtain ⟨R, layer, whole⟩ := layer n M (small.trans (inv_anti₀ (pC n) a₁)) on
  have := T.mass_nonneg M; have := T.mass_nonneg (T.cone (θ • (E ⊔ 0)) M)
  dsimp only [S] at layer whole main
  replace whole := whole (T.op (ζ j) χ) ((|B| + 1) * t) (ε * t) (by positivity) ⟨(test χ hχ).1, ⟨by positivity, by positivity⟩,
    fun _ => ((test χ hχ).of_le (by gcongr; linarith [le_abs_self B])).le trivial, fun {Q} on z => by
      simpa using (top j fun U fin on => let ⟨k, le, level⟩ := S.level_of s.depth.2 fin (on.mono fun _ q => (lt_min_iff.1 q).2)
        based_of_norm le_rfl (decay U k le level (on.mono fun _ q => (lt_min_iff.1 q).1))) long.shallow t pt nofun |>.mono (b := ε * t)
          (by grw [← scale]; apply le_of_eq; simp; field_simp; ring) hχ ⟨z, on, fun _ _ => id⟩⟩
  replace main := main χ hχ R _ (by positivity) _ (by positivity)
    (layer_mono layer (fun _ => id) (fun _ h => h.mono fun _ _ => min_le_min_right _ (min_le_left ..)) le_rfl)
  obtain ⟨lies, -, mass⟩ := layer.piece (smul_nonneg pθ.le le_sup_right) le_rfl
    ((long.point.smul ((abs_of_pos pθ).trans_le lθ)).mono (by grw [one_mul, small, a₂]))
  replace lies : T.LiesOn (W - (d : ℝ) • F.z) _ := lies.mono fun _ _ => min_le_right ..
  change |T.op (∑ i ∈ I, π.c i • π.cycle (E ⊔ 0) i) χ (R (θ • (E ⊔ 0)))| ≤ _ at main
  generalize R (θ • (E ⊔ 0)) = Q at *
  have := T.mass_nonneg Q
  have rest : |T.op (∑ i ∈ range (N j) \ I, π.c i • π.cycle (E ⊔ 0) i) χ Q| ≤ ε * (t * (L * T.mass M)) := by
    grw [← mass, ← Set.mem_Iic.1 (tail (range (N j) \ I) sdiff_disjoint)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul]
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i m => by
      grw [abs_mul, deep i (mem_sdiff.1 m).1 hχ ⟨lies.mono fun p _ => sub_le_self _ (mul_nonneg d.cast_nonneg (F.nonneg p)), lies⟩]; apply le_of_eq; ring)
  replace null := null j (hχ.mono (by simp)) (lies.mono fun p _ => sub_le_sub_left (mul_le_mul_of_nonneg_right far (F.nonneg p)) _)
  simp only [Patches.upto, ← sum_sdiff (s₂ := range (N j)) sub, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, Pi.sub_apply, Pi.add_apply, sub_eq_zero] at null
  have total := norm_add_le_of_le (E := ℝ) whole (norm_add_le_of_le (E := ℝ) rest main)
  rw [← null, sub_add_cancel, div_eq_mul_one_div (T.mass M)] at total
  grw [← Real.norm_eq_abs, total, error, ← a₄]; apply le_of_eq; field_simp; ring

end FormsAsCovers.Infinity.True.Wall
