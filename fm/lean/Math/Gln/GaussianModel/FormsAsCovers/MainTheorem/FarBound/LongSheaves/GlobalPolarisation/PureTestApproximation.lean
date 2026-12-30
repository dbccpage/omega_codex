import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.GlobalPolarisation.FrobeniusStableRings
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.GlobalPolarisation.GreenPolynomial
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.LongLineRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.DirectImage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Frobenius.Main

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Global
open RamanujanBound Filter Transport Scales
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Tests (Cox)
open FormsAsCovers.Tests.Space (eventually_nef)
open FormsAsCovers.Near (ThickOn)
open FormsAsCovers.Near.Copy (whole)
open Fibres (polars)

variable {P₀ P ι J : Type} [Divisors P₀] [Divisors P] [Nonempty P₀] [Fintype ι] [DecidableEq ι] {d₀ d w : ℕ} [NeZero d] {X₀ : Summit.Model P₀ d₀} {X : Summit.Model P d}
  {f : Line.Product ι X₀ X} {b : Band P} {H h : (convex P).Convex} {U U' : P → ℝ} {s : Set (P → ℝ)} {θ ξ : ℕ → Tests.Poly P} {a c R : ℝ}

theorem broad_smul (k : Broad d U s θ a) (p : 0 ≤ c) (more : IsConvex (U' - U)) : Broad d U' s (c • θ) (c * a) := by
  filter_upwards [k, eventually_nef (Y := whole P) more] with T k x fit u
  refine (k fit (by simpa using add_mem u x)).mono fun j k _ _ t M on => ?_
  grw [Pi.smul_apply, map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg p, k t on]; linarith

theorem broad_sub (k : Broad d U s θ a) (l : Broad d U s ξ c) : Broad d U s (θ - ξ) (a + c) := by
  filter_upwards [k, l] with T k l fit u
  filter_upwards [k fit u, l fit u] with j k l _ _ t M on
  grw [Pi.sub_apply, map_sub, LinearMap.sub_apply, Pi.sub_apply, abs_sub, k t on, l t on]; linarith

theorem broad_add_smul (x : LinePolynomialData d b) (one : 1 ≤ c) : Broad d (b.U + c • b.Z) ∅ x.θ (b.B / c + 0 + 1 / c) := by
  filter_upwards [x.exact, eventually_nef (Y := whole P) b.convex.1, eventually_nef (Y := whole P) b.convex.2] with T k x y fit u
  exact (k fit (by convert add_mem u (T.Nef.smul_mem (zero_le_one.trans one) y) using 1; module) c one (by convert add_mem u x using 1; module) (1 / c) (by positivity)).mono
    fun j k _ _ t M on => (k t (t.mono fun _ _ => trivial)).le on

theorem product_smul (k : List J) (θ : J → ℕ → Tests.Poly P) (χ) : product d H k (a • θ ·) χ = a ^ k.length * product d H k θ χ := by
  have (θ : ℕ → Tests.Poly P) : Layers.limit H (Cox.const d 0) (a • θ) = a • Layers.limit H (Cox.const d 0) θ := by
    refine LinearMap.ext fun f => funext fun g => .trans (congrArg Fibres.exists_linearLimit.choose (funext fun j => ?_)) (Fibres.exists_linearLimit.choose.map_smul a _)
    simp
  simp only [product, this, prod_smul]; rfl

theorem product_pull {σ : P → P} (π : Deg H →ₗ[ℝ] Deg h) (eq : ∀ g, (π g).1 = g.1 ∘ σ) {k : List J} {θ : J → ℕ → Tests.Poly P} (vars : ∀ i ∈ k, ∀ j, ∀ u ∈ (θ i j).vars, u ∈ Deg H) (χ) :
    product d H k θ (χ ∘ π) = product d h k (fun i j => (θ i j).rename (· ∘ σ)) χ := by
  suffices (k.map (Layers.limit H (Cox.const d 0) <| θ ·)).prod (χ ∘ π) = (k.map fun i => Layers.limit h (Cox.const d 0) fun j => (θ i j).rename (· ∘ σ)).prod χ ∘ π from
    (congrFun this 0).trans (congrArg _ (map_zero π))
  induction k with
  | nil => rfl
  | cons i k ih =>
  obtain ⟨vars, rest⟩ := List.forall_mem_cons.1 vars
  simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, ih rest]
  generalize (List.prod _ : Layers.DegreeFunctionEnd h) χ = F
  refine funext fun g => congrArg Fibres.exists_linearLimit.choose (funext fun j => ?_)
  simpa [Function.comp_def, LinearMap.funLeft] using congrFun (Fibres.derive_pull π eq (Cox.const d 0) (vars j) fun a => F (a + π g)) 0

theorem thick_on_majorant_direct {S : Type} [Ring S] [Algebra ℚ S] [BigLength S] {r} {F : f.Frobenius r} {dom : H.1 ∘ f.stretch r ∈ Deg h} {E : (X.self.all.axes h).Mod S} {Q p}
    (k : F.self.IsDirect dom E Q) (am : IsAmple (X.self.all.rich h) p) (pos : 0 ≤ p.1) (large : ∀ D : Deg h, ∃ c : ℝ, D.1 ≤ c • p.1) (thick : ThickOn (X.self.all.cox h) p E) : IsThickOnMajorant Q := by
  have up : 0 ≤ (F.hom.isPull.deg dom (Exact.direction H)).1 := fun x => Exact.direction_nonneg (L := H) (f.stretch r x)
  refine (Line.thickOn_iff Exact.direction_nonneg).2 ((Line.tendsto_thin_equations (h' := F.hom.isPull.deg dom ((convex P).polar H)) am pos up (large _)
    ((Line.thickOn_iff_loss am pos).1.1 thick)).congr' (eventually_mem_nhdsWithin.mono fun θ (z : 0 < θ) => ?_))
  have low : 0 ≤ (θ • Exact.direction H).1 := smul_nonneg z.le Exact.direction_nonneg
  refine (Line.thin_equations (g := θ • _) (smul_nonneg z.le up)).trans ((Line.thin_equations low).trans ((k.loss_of _ (X.self.all.one low)).trans ?_)).symm
  rw [map_one]; rfl

namespace Walls
variable {k : List (LinePolynomialData d b)} (W : Walls f k)

theorem exists_close (R0 : 0 < R) : ∃ A > 0, ∀ᶠ H in polars P, ∀ ⦃h⦄, H.1 ∈ Deg h → ∀ (w K r : ℕ+) (π : Deg H →ₗ[ℝ] Deg h), (∀ g, (π g).1 = g.1 ∘ f.stretch (w : ℕ)) →
    Always d h 0 ∅ fun q χ m => IsConvex (R • q - (b.U + W.S + (K * w : ℝ) • (b.Z + (r : ℝ) • b.z))) → letI v := (K : ℝ) ^ Fintype.card ι * W.test w H (χ ∘ π)
      |v - (K * w : ℝ) ^ Fintype.card ι * global k h χ| ≤ A / r * m ∧ |v| ≤ A * m := by
  obtain ⟨A, A0, near⟩ := ((eventually_ge_atTop 0).and (k.finite_toSet.eventually_all.2 fun x m => (W.each x m).near.elim fun a l => (eventually_ge_atTop a).mono
    fun A le (w : ℕ+) r (pos : (0 : ℝ) < r) => (l.2 w.pos r pos).mono (mul_le_mul_of_nonneg_right le pos.le))).exists
  have B1 := b.one_le; have := cost_twist_constant_pos d R
  have nef (w K r : ℕ+) := (b.convex.1.add W.nef.1).add ((b.convex.2.add (b.convex_z.const_mul (c := r) (by simp))).const_mul (c := K * w) (by positivity))
  have each (w K r : ℕ+) := Long.always_change (d := d) (k := k) (F := b.U + W.S + (K * w : ℝ) • (b.Z + (r : ℝ) • b.z)) (A := b.B + 1 + A) (a := A / r) (f := fun x => (K * w : ℝ) • x.θ)
    (g := fun x => (K : ℝ) • fun j => (W.θ x w j).rename (· ∘ f.stretch (w : ℕ))) (nef w K r) (by linarith) fun x m => by
      have one := (broad_smul (c := K * w) (U' := b.U + W.S + (K * w : ℝ) • (b.Z + (r : ℝ) • b.z)) (broad_add_smul (c := K * w) x (mod_cast (K * w).pos)) (by positivity)
        ((W.nef.1.add (b.convex_z.const_mul (c := K * w * r) (by positivity))).congr fun _ => by dsimp; ring)).mono (c := b.B + 1) (le_of_eq (by field_simp; ring))
      have two := (broad_smul (c := K * w) (U' := b.U + W.S + (K * w : ℝ) • (b.Z + (r : ℝ) • b.z)) (near x m w (K * w * r)⁻¹ (by positivity)) (by positivity)
        ((b.convex.1.add (b.convex.2.const_mul (c := K * w) (by positivity))).congr fun _ => by rw [inv_inv]; dsimp; ring)).mono (c := A / r) (le_of_eq (by field_simp))
      rw [smul_sub, show (K * w : ℝ) • (fun j => (w : ℝ)⁻¹ • (W.θ x w j).rename (· ∘ f.stretch (w : ℕ))) = (K : ℝ) • fun j => (W.θ x w j).rename (· ∘ f.stretch (w : ℕ)) from
        funext fun _ => by simp [smul_smul]] at two
      exact ⟨one.mono (by linarith), by simpa only [sub_sub_cancel] using (broad_sub one two).mono (add_le_add le_rfl (div_le_self A0 (mod_cast r.pos))), two⟩
  obtain ⟨G, cG, late⟩ := Fibres.exists_polar <| (eventually_norm (d := d) (k := k) (θ := (·.θ)) b.convex.1 (zero_le_one.trans B1) fun x _ => ⟨b.convex.2, x.exact⟩).and <|
    eventually_countable_forall.2 fun w => eventually_countable_forall.2 fun K => eventually_countable_forall.2 (each w K)
  refine ⟨((b.B + 1 + A) ^ k.length * k.length * A + b.B ^ k.length) * cost d R, by positivity, ?_⟩
  filter_upwards [Fibres.polars_mem (Tests.Space.mem_div (Y := convex P) cG), eventually_countable_forall.2 fun w : ℕ => k.finite_toSet.eventually_all.2 fun x m =>
    eventually_countable_forall.2 fun j => Fibres.polars_vars ((W.each x m).valid w j)] with H mem vars h le w K r π eq _ _ F S _ _ _ q E am u thick on big
  obtain ⟨norm, each⟩ := late h (Fibres.deg_le le mem)
  have one := always_scale (each w K r) (by positivity) R0 am u thick on big
  have two := always_scale (d := d) (H := h) (s := ∅) (u := b.U + W.S + (K * w : ℝ) • (b.Z + (r : ℝ) • b.z)) (t := fun χ => (K * w : ℝ) ^ k.length * |global k h χ|) (a := b.B ^ k.length)
    (fun _ _ _ _ _ _ _ q E am u thick on => have more := (u.add W.nef.1).add (b.convex_z.const_mul (c := K * w * r) (by positivity))
      norm am ((more.add (b.convex.2.const_mul (c := K * w) (by positivity))).congr fun _ => by dsimp; ring) thick on _ (mod_cast (K * w).pos)
        fun _ _ => (more.add b.convex.1).congr fun _ => by dsimp; ring) (by positivity) R0 am u thick on big
  have := size_nonneg q E
  rw [product_smul, product_smul, ← product_pull π eq (vars w), abs_sub_comm] at one
  rw [← W.card]
  refine ⟨one.trans (by rw [← sub_nonneg]; field_simp; ring_nf; positivity), (sub_le_iff_le_add.1 ((abs_sub_abs_le_abs_sub ..).trans one)).trans ?_⟩
  grw [abs_mul, abs_of_pos (by positivity), two, div_le_self A0 (mod_cast r.pos)]; exact le_of_eq (by ring)

set_option maxHeartbeats 800000 in
theorem eventually_broad [f.IsPerfect] (R0 : 0 < R) : ∀ᶠ B in atTop, ∀ᶠ H in polars P, ∀ (s : IsStable f H) (m n : ℕ) ⦃p : Deg H⦄, IsAmple (X.self.all.rich H) p → 0 ≤ p.1 →
    (∀ D : Deg H, ∃ c : ℝ, D.1 ≤ c • p.1) → IsConvex (R • (s.deg m p).1 - (b.U + W.S + (4 ^ n * 2 ^ m : ℝ) • (b.Z + b.z))) →
      ∀ ⦃S : Type⦄ [Ring S] [Algebra ℚ S] [BigLength S] ⦃E : (X.self.all.axes H).Mod S⦄, ThickOn (X.self.all.cox H) p E → |W.test (2 ^ m) H E.obj.chi| ≤ B / (4 ^ n) ^ Fintype.card ι * size p E := by
  obtain ⟨A, -, close⟩ := W.exists_close R0
  refine (eventually_ge_atTop A).mono fun B le => close.mono fun H close s m n p am pos large big S _ _ _ E thick => ?_
  obtain ⟨Q, k⟩ := (f.frobenius (r := 2 ^ (-m : ℤ)) (by positivity)).self.exists_isDirect (s.stretch (-m)) E
  obtain ⟨⟨w, ew⟩, K, eK⟩ : (∃ w : ℕ+, (w : ℕ) = 2 ^ m) ∧ ∃ K : ℕ+, (K : ℕ) = 4 ^ n := ⟨⟨2 ^ m, by simp⟩, 4 ^ n, by simp⟩
  have chi : Q.obj.chi ∘ s.deg m = E.obj.chi := by rw [k.chi_eq]; exact funext fun a => congrArg E.obj.chi (s.deg_deg (m := -m) (l := m) (add_neg_cancel _) a)
  have mass : size (s.deg m p) Q = size p E := by rw [k.size_eq]; exact congrArg (size · E) (s.deg_deg (m := -m) (l := m) (add_neg_cancel _) p)
  have nef : IsConvex (s.deg m p).1 := convex_stretch f am.nef m
  specialize close ((convex P).polar H).2 w K 1 (s.deg m) fun g => by rw [show ((w : ℕ) : ℚ) = 2 ^ (m : ℤ) by simp [ew]]; rfl
  have := (close (F := X.self.all) (E := Q) (s.ample am m) (by rwa [sub_zero]) (thick_on_majorant_direct k am pos large thick) (fun _ => False.elim)
    (by simpa only [ew, eK, Nat.cast_pow, Nat.cast_ofNat, PNat.one_coe, Nat.cast_one, one_smul] using big)).2
  rw [chi, mass, ew, eK, Nat.cast_pow, Nat.cast_ofNat, abs_mul, abs_of_pos (by positivity)] at this
  rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity)]; exact this.trans (mul_le_mul_of_nonneg_right le (size_nonneg p E))

theorem eventually_finite (plain : ∀ x ∈ k, x.IsFat 1 x.θ) (low : IsConvex (b.U - b.z)) (pos : 0 < w) : ∀ᶠ H in polars P,
    ∀ ⦃A : Type⦄ [Ring A] ⦃F : Tests.Filtration (convex P) d A⦄ ⦃S : Type⦄ [Ring S] [Algebra ℚ S] [BigLength S] ⦃t : (F.axes H).Mod S → ℝ⦄,
    IsGlued k b.z b.V (strict k 1) (global k H) t → ∀ E, Sits b.z (strict k w) E → t E = W.test w H E.obj.chi := by
  choose! g fat off same using fun x m => (W.each x m).finite pos
  obtain ⟨B, -, broad⟩ := exists_broad fat
  filter_upwards [eventually_finite_test_eq_product plain low fat (Nat.cast_pos.2 pos) off, eventually_stage (d := d) (k.finite_toSet.eventually_all.2 fun x m =>
    ((W.each x m).pure pos).global.and (Eventually.and (broad x m) (same x m (strict k w)))), Fibres.polars_mem (Tests.Space.mem_div (Y := convex P) b.convex.1)]
    with H eq all mem _ _ F R _ _ _ t glued E sits
  obtain ⟨h, am, above⟩ := Scales.exists_above F b.convex.1 mem
  obtain ⟨S, all⟩ := all R am
  obtain ⟨M, e, -, chi⟩ := S.exists_out sits.1
  have mild {θ : ℕ → _} {a} (l : ∀ᶠ j in atTop, FormsAsCovers.Near.NormOn S.T (fun M => ∀ C ∈ (∅ : Set _), S.T.LiesOn C M) (θ j) a) :
      ∀ᶠ A in atTop, Layers.Mild S.T (Layers.limit H (Cox.const d 0) θ) A := ((eventually_ge_atTop a).and (eventually_gt_atTop 0)).mono fun A le =>
    S.broad (l.mono fun _ l _ _ t M on => by have := t.2; have := S.T.mass_nonneg M; grw [l t on, le.1]) le.2
  obtain ⟨A, A1, mild⟩ := ((eventually_ge_atTop 1).and (k.finite_toSet.eventually_all.2 fun x m => ((all x m).1 S.fit).elim fun a l =>
    (mild ((all x m).2.1 S.fit (S.above b.convex.1 above))).and (mild (θ := W.θ x w) (a := a) (l.2.mono fun _ l _ _ t _ _ => l t trivial)))).exists
  have near (x) (m : x ∈ k) : Layers.Within (Layers.limit H (Cox.const d 0) (g x) - Layers.limit H (Cox.const d 0) (W.θ x w)) M 0 := by
    rw [← limit_sub, ← S.const]
    exact within_limit S.div (((all x m).2.2 S.fit (S.above b.convex.1 above)).mono fun j h c χ t => (h t ⟨S.lies.2 (e ▸ sits.3), S.off.2 (e ▸ (sits.iso (Cox.outIso E).symm).2)⟩).trans_eq (by ring))
  have := Layers.Mild.change (f := fun x => Layers.limit H (Cox.const d 0) (g x)) (g := fun x => Layers.limit H (Cox.const d 0) (W.θ x w)) S.div A1 (mild · · |>.1) (mild · · |>.2) near
    one_pos (S.test fun _ => True)
  rw [S.chi, chi] at this
  exact (eq glued E sits).trans (sub_eq_zero.1 (abs_nonpos_iff.1 (this.trans_eq (by simp))))

end FormsAsCovers.Summit.Far.Global.Walls
