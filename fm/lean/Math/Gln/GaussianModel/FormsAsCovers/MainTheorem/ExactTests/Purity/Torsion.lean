import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GroupContinuity.LongComplexes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Purity.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Purity.HessianBound

noncomputable section
namespace FormsAsCovers.Summit.Exact

section
open Filter Topology Finset FormsAsCovers.Near FormsAsCovers.Near.Arch FormsAsCovers.Tests FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves
open FormsAsCovers.Infinity.Norm (Setup)
open FormsAsCovers.Near.Copy (whole)
open Grand.Limit (Divisors IsConvex)
open MvPolynomial (X rename)

variable {P Y : Type} [Divisors P] [Divisors Y] {κ : TheoryConstantsCost} {z τ C : Y → ℝ}

theorem Theta.eventually_shallow {Φ : Sheaves Y → (Y → ℝ) → Prop} (dτ : τ ∈ (whole Y).Div) (concavity : IsConvex (-C)) (sub : ∀ y, 0 < C y → C y ≤ z y)
    (h : ∀ (U : Ultrafilter Y) (l : ℕ), (∀ᶠ y in U, 0 < C y ∧ τ y < l * z y) → ∃ E ∈ (whole Y).Div, z ≤ᶠ[U] E ∧ ∀ᶠ T in (whole Y).rich, Φ T E) :
    ∀ᶠ T in (whole Y).rich, Fit κ T → ∀ {χ c a M}, T.IsTest (fun _ => True) c χ → 0 ≤ a → (∀ E, Φ T E → ∀ M, T.LiesOn C M → T.LiesOn E M → |χ M| ≤ a * T.mass M) →
      T.LiesOn C M → |χ M| ≤ κ.K * a * T.mass M := by
  have pos {y} := sub y
  let ι := {E // E ∈ (whole Y).Div ∧ ∀ᶠ T in (whole Y).rich, Φ T E}
  have cover (l : ℕ) : ∃ t : Finset ι, ∀ y, 0 < C y ∧ τ y < (l + 1 : ℕ) * z y → ∃ E ∈ t, z y ≤ E.1 y := by
    by_contra! no
    choose y on far using no
    let U := Ultrafilter.of (atTop.map y)
    have all : ∀ᶠ y in U, 0 < C y ∧ τ y < (l + 1 : ℕ) * z y := Ultrafilter.of_le _ (Eventually.of_forall (f := atTop) on)
    obtain ⟨E, d, le, good⟩ := h U _ all
    obtain ⟨_, le, lt⟩ := (Eventually.and le (Ultrafilter.of_le (atTop.map y) (eventually_map (P := fun y => E y < z y).2
      ((eventually_ge_atTop {⟨E, d, good⟩}).mono fun t m => far t _ (singleton_subset_iff.1 m))))).exists
    exact le.not_gt lt
  choose t cover using cover
  have dC := div_of_concave concavity
  have parts (l : ℕ) := exists_parts (Y := whole Y) (D := (C - (l + 1 : ℝ)⁻¹ • (τ ⊔ 0)) ⊔ 0) (F := fun E : t l => E.1.1 ⊔ 0) univ
    (fun E => sup_div E.1.2.1 (zero_mem _)) (fun _ => le_sup_right) (by divisor) le_sup_right fun y => by
      have sum : 0 ≤ ∑ E : t l, max (E.1.1 y) 0 := by positivity
      have p : 0 ≤ (l + 1 : ℝ)⁻¹ * max (τ y) 0 := by positivity
      rw [Finset.sum_apply]
      refine max_le ((le_or_gt _ 0).elim (·.trans sum) fun (q : 0 < C y - (l + 1 : ℝ)⁻¹ * max (τ y) 0) => ?_) sum
      have le := pos (y := y) (by linarith)
      obtain ⟨E, m, k⟩ := cover l y ⟨by linarith, (le_max_left _ 0).trans_lt (by rw [Nat.cast_succ, ← inv_mul_lt_iff₀ (by positivity)]; linarith)⟩
      exact (sub_le_self _ p).trans (le.trans ((le_max_of_le_left k).trans (single_le_sum (f := fun E : t l => max (E.1.1 y) 0) (by simp) (mem_univ ⟨E, m⟩))))
  choose B hB sum using parts
  filter_upwards [eventually_countable_forall.2 fun l => eventually_all.2 fun E : t l => E.1.2.2, eventually_nef (Y := whole Y) concavity, eventually_nef ((whole Y).sup_mem concavity (zero_mem _)),
    eventually_eff dτ, eventually_countable_forall.2 fun l => eventually_all.2 fun i => eventually_div (hB l i).1] with T all n₁ n₂ eff div fit χ c a M test pa good lies
  have shallow := (fit.thick eff).2
  refine shallow n₁ n₂ lies test pa fun l => ⟨_, inferInstance, B l, fun i => ⟨div l i, (hB l i).2.1⟩, ?_, fun y => ?_, fun i L e _ => ?_⟩
  · rw [sum]; exact sup_le_sup_right (sub_le_self _ (smul_nonneg (by positivity) le_sup_right)) _
  · have : 0 ≤ (l + 1 : ℝ)⁻¹ * max (τ y) 0 := by positivity
    rw [sum]
    calc _ ≤ l * ((l + 1 : ℝ)⁻¹ * max (τ y) 0) := mul_le_mul_of_nonneg_left (by dsimp; generalize _ * max (τ _) 0 = y at this; clear * - this; grind) l.cast_nonneg
      _ ≤ max (τ y) 0 := by rw [← mul_assoc]; exact mul_le_of_le_one_left (by simp) (mul_inv_le_one_of_le₀ (by simp) (by positivity))
  exact good _ (all l i) L (e.mono fun y q => ((le_max_iff.1 (le_min_iff.1 ((hB l i).2.2 y)).1).resolve_right q.not_ge).trans (sub_le_self (C y) (by dsimp; positivity)))
    (e.mono fun y q => (le_max_iff.1 (le_min_iff.1 ((hB l i).2.2 y)).2).resolve_right q.not_ge)

theorem Pulls.of_norm {σ : Y → P} (s : Pulls σ) {F : Setup (whole (Inert P))} {θ d a} {U : Ultrafilter Y} (dim : F.C = κ.C) (mem : θ ∈ F.polys) (deg : θ.IsHomogeneous d) (concavity : IsConvex (-C))
    (lt : ‖F.cls (F.near F.z (U.map (Inert.of ∘ σ))) θ‖ < a) : ∃ E ∈ (whole Y).Div, F.z ∘ Inert.of ∘ σ ≤ᶠ[U] E ∧ ∀ᶠ T in (whole Y).rich, Fit κ T → ∀ R ≥ (1 : ℝ),
      R • T.H - (F.H ∘ Inert.of) ∘ σ ∈ T.Nef → ∀ {c c' χ}, T.IsTest (fun _ => True) c' χ → T.IsTest (T.LiesOn C) c χ →
        T.IsTest (fun M => T.LiesOn C M ∧ T.LiesOn E M) (R ^ d * (a * c)) (T.op (rename (· ∘ σ) (rename (· ∘ Inert.of) θ)) χ) := by
  obtain ⟨S, ⟨E, dE, le, sub⟩, pa, bound⟩ := Setup.exists_of_norm mem lt
  replace dE := inf_div F.dom.div dE
  refine ⟨_, (Pulls.of.comp s).div dE, (eventually_map.1 le).mono fun _ => le_min le_rfl, ?_⟩
  filter_upwards [s.fits F dim .zero (F.fits.and (F.rich (eventually_rich_subtheory (eventually_inf_principal.1 (bound _ dE fun p q => ⟨min_le_left .., sub p (lt_min_iff.1 q).1 (lt_min_iff.1 q).1 (lt_min_iff.1 q).2⟩))))),
    eventually_sub (κ := κ) concavity, s.op_eq deg fun u i => Setup.tame_div (MvPolynomial.mem_supported.1 mem i)] with T all sub eq fit R one nef c c' χ test near
  obtain ⟨⟨fits, all⟩, -⟩ := all fit R one nef 1 le_rfl (by convert T.nef; ext; simp)
  have := near.nonneg; have pR := inv_pos.2 (one_pos.trans_le one); have q := (Push.inert T σ pR).subtheory (sub fit)
  refine ⟨(thick_top.additive_op test.1 _).mono (by simp), by positivity, fun {M} on => ?_⟩
  have : _ ≤ _ * T.mass M := (all q ⟨fits.dim, fits.nef, fun M => fits.thick M.1⟩ c (χ ·.1) ⟨fun A B C e _ _ _ => near.1 e A.2 B.2 C.2, near.2, fun {M} _ => near.le M.2⟩).le (M := ⟨M, on.1⟩)
    (show (Push.inert T σ pR).sheaves.LiesOn _ M by rw [Push.liesOn_comp, ← inert_div dE]; exact on.2)
  replace := (congrArg abs ((q.op θ χ ⟨M, on.1⟩).trans (congrFun (eq pR test) M))).ge.trans this
  rwa [Pi.smul_apply, smul_eq_mul, abs_mul, inv_pow, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity), ← mul_assoc] at this

end

open Finset Filter Topology FormsAsCovers.Infinity FormsAsCovers.Infinity.Norm.Setup FormsAsCovers.Near.Arch
open FormsAsCovers.Infinity.Norm (Setup Same Size Jet jet poly poly_mem)
open FormsAsCovers.Infinity.True hiding Fit Pulls HasNormsOnClassAndDivisor
open FormsAsCovers.Infinity.True.Single
open Polar (move)
open Grand.Limit (Divisors)
open FormsAsCovers.Near.Copy (whole)
open MvPolynomial (X)
open Real (exp exp_pos)
open Grand.Limit (IsConvex)

open MvPolynomial (rename)
variable {P : Type} [Divisors P] {m q N : ℕ}

theorem Theta.norm_more {F : Setup (whole P)} {Z Z' : (whole P).Convex} {θ l} (h : θ ∈ F.polys) (c : IsConvex (Z'.1 - (N + 1 : ℝ) • Z.1)) :
    ‖(long 0 F Z').cls l θ‖ ≤ ‖(long N F Z).cls l θ‖ := le_of_forall_gt_imp_ge_of_dense fun _ lt =>
  have le : (long 0 F Z').theories ≤ (long N F Z).theories := le_inf inf_le_left <| le_principal_iff.2 <| by
    filter_upwards [(long 0 F Z').fits, (long 0 F Z').rich (Tests.Space.eventually_nef c)] with T f nef
    exact ⟨f.dim, by convert add_mem f.nef nef using 1; dsimp; module, f.thick⟩
  let ⟨_, m, b⟩ := exists_of_norm (polys_long h) lt; norm_cls_le (polys_long h) m ⟨b.1, fun D d k => le (b.2 D d k)⟩

theorem Leaf.eventually_plain {F : Setup (whole P)} {Z Z₀ : (whole P).Convex} {τ V W D K π ζ r Det full} {Good : Norm.Term F (m + 1) → Prop} (leaf : Leaf F Z τ V W π N m r Det full)
    (narrow : ∀ c, IsNarrow (leaf.A c) Z₀.1) (retract : Retracts F r) (eW : ∀ p, W (r p) = W p) (sound : Sound q F Z τ V W D π K) (built : True.IsBuilt Good Z W D π ζ)
    (computes : Computes m leaf.A τ V W D leaf.ω ζ) (polys : ∀ j, ζ j ∈ F.polys) :
    ∃ B > 0, ∀ n : ℕ, ∀ ε > 0, ∀ᶠ j in atTop, ∀ {l U} {d : F.coords}, IsFinite F τ U → Level F W l U → (∀ᶠ p in U, F.z p < V p ∧ F.z (r p) < V (r p)) → OnBase Z₀ d ((l + 2) ^ 4) →
      F.z * d.1 =ᶠ[F.near F.z U] D → ∃ Q ∈ F.polys, Q.IsHomogeneous (m + 1) ∧ rename (· ∘ r) Q = Q ∧ ‖F.cls (F.near F.z (U.map r)) Q‖ < B ∧
        ‖(long 0 F (Z + (n + 1) • Z₀)).cls (F.near F.z U) (ζ j - X D * Q)‖ ≤ B * exp (-l / 4) / (n + 1) + 5 * ε := by
  let := leaf.finite; have := rate_pos (F := F)
  obtain ⟨⟨B, pB, rest⟩, ⟨C, pC, greens⟩, A, norm⟩ := And.intro (exists_frozen (Z := Z₀) { leaf.charted with narrow } leaf.shape 4)
    (And.intro (leaf.greens _ (retract.enough <| leaf.same ·) 0) (bounded_of_mem (X_mem sound.tame)))
  refine ⟨B + C, by positivity, fun n ε pε => ?_⟩
  obtain ⟨⟨I, L, tail⟩, pA⟩ := And.intro (hasDecayingNorms_tail sound built pε).exists norm.nonneg
  let a (l : ℕ) := ε / (B * (l + 2) ^ 4 + 2 * A * rate F ^ (m + 1))
  have pa l : 0 < a l := by positivity
  filter_upwards [tail.le 0 ε pε, computes L _ (pa L)] with j deep shallow l U d fin level on base here
  obtain ⟨i, near, value⟩ : ∃ i, ‖(long 0 F Z).cls (F.near F.z U) (ζ j - ζ i)‖ ≤ 4 * ε ∧ ((∀ k, (leaf.A k).Escapes F.z U) → F.cls (F.near F.z U) (ζ i) = 0) ∧
      ∀ k, ∀ x ∈ (leaf.A k).Ω, (leaf.A k).Converges U x → ∃ (G : List (Norm.Term F (m + 1))) (w : _), (leaf.A k).Presents x G w ∧ (leaf.A k).JetLE x (m + 1) (leaf.ω k x - jet w x) (a l) ∧
        ∀ d : F.coords, F.z * d.1 =ᶠ[F.near F.z U] D → F.cls (F.near F.z U) (ζ i) = F.cls (F.near F.z U) (poly d G) := by
    replace on {L : ℕ} (lt : l < L) : ∀ᶠ p in U, F.z p ≤ V p ∧ W p ≤ L * F.z p :=
      (on.and level).mono fun p h => ⟨h.1.1.le, h.2.2.trans (mul_le_mul_of_nonneg_right (mod_cast lt) (F.nonneg p))⟩
    obtain lt | le := lt_or_ge l L
    · exact ⟨j, Steady.Twin.norm_self.trans (by positivity), (shallow U fin (on lt)).imp_right fun h k x i c =>
        (h k x i c).imp fun _ => .imp fun _ => .imp_right (.imp_left (·.congr rfl (by dsimp only [a]; gcongr)))⟩
    obtain ⟨i, far, value⟩ := ((tail.le 0 ε pε).and (computes (l + 1) _ (pa l))).exists
    have below : ∀ᶠ p in U, L * F.z p < W p := level.mono fun p h => h.1.trans_le' (mul_le_mul_of_nonneg_right (mod_cast le) (F.nonneg p))
    refine ⟨i, ?_, value U fin (on l.lt_succ_self)⟩
    grw [← sub_sub_sub_cancel_right _ _ (π.upto D I), map_sub, norm_sub_le, deep U l fin level below, far U l fin level below, zero_div]; linarith
  replace near := (Theta.norm_more (Z' := Z + (n + 1) • Z₀) (sub_mem (polys j) (polys i)) (by simpa using! ((n + 1) • Z₀).2)).trans near
  by_cases! e : ∃ k, ∃ x ∈ (leaf.A k).Ω, (leaf.A k).Converges U x
  swap
  · refine ⟨0, zero_mem _, MvPolynomial.isHomogeneous_zero .., map_zero _, by rw [map_zero, norm_zero]; positivity, le_add_of_nonneg_of_le (by positivity) ?_⟩
    grw [mul_zero, sub_zero, ← sub_add_cancel (ζ j) (ζ i), map_add, norm_add_le, near, norm_long (polys i), value.1 (⟨level.pos, e ·⟩), norm_zero]; linarith
  obtain ⟨k, x, mem, conv⟩ := e
  obtain ⟨⟨y, same, rest⟩, G, plain, green⟩ := And.intro (rest conv mem level (on.mono fun p h => (F.nonneg p).trans_lt h.1)) (greens (l + 1) _ (pa l))
  replace conv := converges_same conv same; replace mem := mem_same (leaf.charted.fit k) mem same
  have twice {p} (h : F.z p < V p) : F.z p ≤ 2 * V p := by linarith [show 0 ≤ F.z p from F.nonneg p]
  obtain ⟨⟨E, w, presents, close, eq⟩, v, form, size⟩ := And.intro (value.2 k y mem conv) ((green l l.lt_succ_self U level (on.mono fun _ h => twice h.1)).2.2.2 k y mem conv)
  have level' : Level F W l (U.map r) := eventually_map.2 (by simpa only [retract.z, eW] using! level)
  refine ⟨frozen U G, frozen_mem, ?_, ?_, lt_add_of_pos_of_le pB ?_, ?_⟩
  · exact list_sum_mem (S := MvPolynomial.homogeneousSubmodule _ ℝ _) (List.forall_mem_map.2 fun a _ => Submodule.smul_mem _ _
      (by simpa using MvPolynomial.IsHomogeneous.prod univ _ _ fun i _ => MvPolynomial.isHomogeneous_X ℝ (a.u i).1))
  · rw [frozen, map_list_sum, List.map_map]; exact congrArg _ (List.map_congr_left fun a i => by simp [(plain a i).2])
  · convert (green l l.lt_succ_self _ level' (on.mono fun _ h => twice h.2)).1.bound using 3
    exact congrArg _ (List.map_congr_left fun a i => congrArg (· • _) (tendsto_nhds_unique ((tendsto_value U a.f).mono_left (le_near level.pos))
      ((((tendsto_value (U.map r) a.f).mono_left (le_near level'.pos)).comp tendsto_map).congr (congrFun (plain a i).1))))
  have part := sub_mem (poly_mem d E) (mul_mem (X_mem d.2.one) (frozen_mem (U := U) (G := E)))
  have middle : ‖F.cls (F.near F.z U) (ζ i - X D * frozen U G - (poly d E - X (F.z * d.1) * frozen U E))‖ ≤ A * ((a l + a l) * rate F ^ (m + 1)) := le_of_eq_of_le
    (congrArg _ (by simp only [map_sub, map_mul (F.cls _), eq d here, Near.Arch.cls_congr here d.2.one sound.tame]; ring)) <| norm_mul_le_of_le (norm.cls (F.near F.z U)) <|
      (hasForm_sub (hasForm_frozen conv mem fin.1 presents) form).norm_le conv mem fin.1 (sub_sub_sub_cancel_left v (w y) _ ▸ size.sub close.1)
  refine le_of_eq_of_le (congrArg _ (by rw [← map_add, ← map_add]; congr 1; ring)) ((norm_add_le_of_le near (norm_add_le_of_le
    ((norm_long (sub_mem (sub_mem (polys i) (mul_mem (X_mem sound.tame) frozen_mem)) part)).trans middle)
    ((Theta.norm_more part (IsConvex.congr Z.2 (by simp))).trans (rest (g := d) (R := 1) (by rwa [one_mul]) presents close (.inl rfl) n)))).trans ?_)
  grw [← show 0 ≤ C from pC.le, add_zero]; apply le_of_eq; generalize exp _ = e; dsimp only [a]; field_simp; ring

variable {κ : TheoryConstantsCost} {z V W : P → ℝ} {ζ : Class P} {t : ℕ → Term P} {l : ℕ → ℕ} {F : Setup (whole (Up P))} {Z Z₀ : (whole (Up P)).Convex} {τ Z' V' : Up P → ℝ} {π : Patches (Up P)}

open Tests Tests.Sheaves in
set_option maxHeartbeats 800000 in
theorem Stock.isPureLow {Det full} (h : Stock κ m q z V W ζ t l F Z τ Z' V' π) (leaf : Leaf (wider F) Z τ V' (W ∘ down) π N m (origin ∘ down) Det full) (narrow : ∀ c, IsNarrow (leaf.A c) Z₀.1)
    (bowl : Theta.IsCurvedDivisor F.z coord Z₀.1) (above : IsConvex (F.H - Z₀.1)) (retract : Retracts (wider F) (origin ∘ down)) (wide : (2 : ℝ) • V ∘ down + F.z ≤ V')
    (computes : Computes m leaf.A τ V' (W ∘ down) (point (V ∘ down) coord) leaf.ω ((ζ.pull down).poly (point (V ∘ down) coord))) :
    ζ.IsPureLow z V (F.H ∘ Inert.of) (Z' ∘ Inert.of) (Z₀.1 ∘ Inert.of) κ (m + 1) := by
  obtain ⟨B, pB, plain⟩ := leaf.eventually_plain narrow retract (fun _ => rfl) h.sound h.built.choose_spec computes h.mem
  have := κ.one_le; have := local_to_sheaf_const_pos F
  obtain ⟨u, up, dn, eu⟩ := F.unit
  refine ⟨κ.K * B * (fee F + 2), by positivity, fun L Y _ σ s C concavity on => ?_⟩
  have pulls := Exact.Pulls.of.comp s; have dC := div_of_concave concavity; have ez x : F.z x = z (down x) := congrFun h.frames.fibre x
  have main (n e : ℕ) := (plain n _ (Nat.one_div_pos_of_nat (n := e))).mono fun j plain => Theta.eventually_shallow (κ := κ) (C := C ⊓ u ∘ Inert.of ∘ σ) (z := F.z ∘ Inert.of ∘ σ)
    (Φ := fun T E => Exact.Fit κ T → ∀ R ≥ (1 : ℝ), R • T.H - ((long 0 (wider F) (Z + (n + 1) • Z₀)).H ∘ Inert.of) ∘ σ ∈ T.Nef → ∀ R₀ ≥ (1 : ℝ),
      R₀ • T.H - (fun y => F.H (.of ((σ y).1, 0))) ∈ T.Nef → ∀ t > 0, T.Dom t (Near.Line.pt ∘ σ) → ∀ {c c' χ M}, T.IsTest (fun _ => True) c' χ → T.IsTest (T.LiesOn C) c χ →
        T.LiesOn C M → T.LiesOn E M → |T.op (rename (· ∘ σ) (ζ.line V j)) χ M| ≤
          (R ^ (m + 1 + 1) * (B * exp (-L / 4) / (n + 1) + 6 * (1 / (e + 1))) + t * fee F * R₀ ^ (m + 1) * B) * c * T.mass M)
    (pulls.div h.frames.div) (neg_inf C _ ▸ (whole Y).sup_mem concavity (pulls dn)) (fun y _ => eu ▸ (min_le_right ..).trans (le_max_left ..)) fun U k all => by
    replace all := all.mono fun y p => And.intro (on y (lt_min_iff.1 p.1).1) p.2
    obtain ⟨i, Li, -, level⟩ := exists_level (F := wider F) (W := W ∘ down) (U := U.map (Inert.of ∘ σ)) (l := L) (L := k) (all.mono fun y p => ⟨h.frames.deep p.1.2, (h.frames.top _).trans p.2.le⟩)
    obtain ⟨d, ed, base⟩ := Theta.IsCurvedDivisor.exists_coord (F := wider F) bowl above i
    have below (x : Up P) (p : L * z (down x) < V (down x)) := (lt_add_of_pos_left _ (mul_pos two_pos ((mul_nonneg L.cast_nonneg (h.frames.nonneg _)).trans_lt p))).trans_le (wide x)
    obtain ⟨Q, mem, deg, free, small, rest⟩ := plain ⟨level.pos, k, all.mono fun _ => And.right⟩ level (all.mono fun y p => ⟨below (.of (σ y)) p.1.2, below (origin (σ y).1) p.1.2⟩) base <|
      ((near_of (F := F) (neg_mem (h.sound.band.deep (i + 2))) (level.mono fun x p => by dsimp at p ⊢; linarith)).and (near_of (F := F) (U := U.map (Inert.of ∘ σ))
        (sub_mem (pulls_down.div (div_of_concave h.frames.concave)) (Space.mem_div (IsConvex.of_unit unit_coord))) (all.mono fun y p => (ez _).trans_le (le_sub_iff_add_le'.2 p.1.1.le)))).mono
        fun x ⟨(p : 0 < -(W (down x) - (i + 2) * F.z x)), (q : 0 < V (down x) - coord x)⟩ => by
        have le := h.frames.le (down x); have : 0 ≤ (i + 2) * F.z x := mul_nonneg (by positivity) (F.nonneg x)
        refine (congrArg (F.z x * · x) ed).trans ((Theta.mul_dial F.nonneg i x).trans (show _ = max (min (coord x) (V (down x))) 0 from ?_))
        generalize (i + 2) * F.z x = a at p this; clear * - p q le this; grind only [= min_def, = max_def]
    obtain ⟨E, dE, x, first⟩ := s.of_norm (κ := κ) (F := long 0 (wider F) (Z + (n + 1) • Z₀)) (a := B * exp (-L / 4) / (n + 1) + 6 * (1 / (e + 1))) (d := m + 1 + 1) h.frames.dim
      (polys_long (F := wider F) (sub_mem (h.mem j) (mul_mem (X_mem h.sound.tame) mem)))
      (((h.valid.pull pulls_down).homogeneous _ j).sub (add_comm 1 _ ▸ (MvPolynomial.isHomogeneous_X ℝ _).mul deg)) concavity (rest.trans_lt (add_lt_add_of_le_of_lt (by gcongr) (by gcongr; norm_num)))
    obtain ⟨G, dG, y, second⟩ := ((Exact.Pulls.fst.comp s).line (zero_mem _)).of_norm (κ := κ) (F := wider F) (U := U) h.frames.dim mem deg concavity small
    refine ⟨E ⊓ G, Space.inf_div dE dG, (Eventually.and x y).mono fun _ p => le_min p.1 (by simpa only [Function.comp, ez] using! p.2), ?_⟩
    filter_upwards [first, second, (Times.of (Θ := rename (· ∘ σ) (rename (· ∘ Inert.of) Q)) (pulls.div (tame_div h.sound.tame))).op_eq
      (.of (s.div (u := Near.Line.pt) (Space.mem_div ((IsConvex.of_unit unit_snd).max .zero)))) dC fun y p =>
        congrArg (max · 0) (min_eq_left (show (σ y).2 ≤ V (σ y).1 by linarith [(on y p).1, h.frames.nonneg (σ y).1]))] with T first second eq fit R one a R₀ two b t pt dom c c' χ M test near lies here
    replace second := Near.isTest_of_dom ((thick_liesOn C).and (thick_liesOn G)) (second fit R₀ two b test near) pt dom
    rw [show T.price 1 = fee F from (Near.exists_bound _).choose_spec.2 T (fit.rules.const.trans h.frames.dim.symm)] at second
    refine le_of_eq_of_le (congrArg _ ?_) ((norm_add_le_of_le (E := ℝ) ((first fit R one a test near).le ⟨lies, here.mono fun _ _ => min_le_left ..⟩)
      (second.le ⟨lies, here.mono fun _ _ => min_le_right ..⟩)).trans_eq (by ring))
    simp only [map_sub, map_mul (rename (R := ℝ) fun u : P × ℝ → ℝ => u ∘ σ), map_mul (rename (R := ℝ) fun u : Up P → ℝ => u ∘ Inert.of), MvPolynomial.rename_X, Class.line, ← Class.pull_poly, Class.pull_pull]
    refine (sub_add_cancel _ _).symm.trans (congrArg₂ (· + ·) rfl ((eq test lies).trans ?_))
    conv_lhs => rw [← free, map_mul]
    simp only [MvPolynomial.rename_rename]; rfl
  filter_upwards [eventually_countable_forall.2 fun n => eventually_countable_forall.2 fun e => Near.eventually_rich_atTop_swap (main n e), Space.eventually_inf dC (pulls.div (Space.mem_div up)),
    Space.eventually_nef (Y := whole Y) (pulls Z₀.2), Space.eventually_nef (Y := whole Y) (pulls (h.frames.dom _ (.inl rfl)).2)] with T main inf n₁ n₂ fit R one n big a R₀ two b t pt dom ε pε
  obtain ⟨⟨k, lo, hi⟩, e, small⟩ := And.intro (exists_scale big) (exists_nat_one_div_lt (show 0 < ε / (κ.K * R ^ (m + 1 + 1) * 6) by positivity))
  refine (main k e).mono fun j main c c' χ M test near x y => ?_
  have := near.nonneg; have := T.mass_nonneg M
  refine (main fit (thick_top.exists_op test _).choose_spec (by positivity) (fun E k M on => k fit R one
    (by convert add_mem (add_mem a n₂) (T.Nef.smul_mem (sub_nonneg.2 lo) n₁) using 1; ext; simp; ring) R₀ two b t pt dom test near (on.mono fun _ _ => min_le_left ..))
    (inf M x (by rw [show (fun y => z (σ y).1) = F.z ∘ Inert.of ∘ σ from funext fun y => (ez (.of (σ y))).symm, ← eu] at y; exact liesOn_sup_zero ▸ y))).trans ?_
  grw [← hi, small.le, ← sub_nonneg]; generalize e : exp _ = x; have := e ▸ exp_pos _; field_simp; ring_nf; positivity

theorem Class.IsPureLow.mono {H H' Z Z' Z₀} (x : IsConvex (H' - H)) (y : IsConvex (Z' - Z)) (h : ζ.IsPureLow z V H Z Z₀ κ m) : ζ.IsPureLow z V H' Z' Z₀ κ m :=
  h.imp fun _ => .imp_right fun h l Y _ σ s C concavity on => by
    filter_upwards [h l Y σ s C concavity on, Tests.Space.eventually_nef (Y := whole Y) (s (x.add y)), Tests.Space.eventually_nef (Y := whole Y) ((Exact.Pulls.fst.comp s).line (zero_mem _) x)]
      with T h u v fit R one n big a R₀ two b
    exact h fit R one n big (by convert add_mem a u using 1; ext; dsimp; ring) R₀ two
      (by convert add_mem b v using 1; ext; dsimp; ring)

end FormsAsCovers.Summit.Exact
