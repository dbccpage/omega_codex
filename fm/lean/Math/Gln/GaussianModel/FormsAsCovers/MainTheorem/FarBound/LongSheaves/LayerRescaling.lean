import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.ScaleFiltration
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.LineFrobenius
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.Defs

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open Filter Topology Set Transport Layers Layers.Family
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Summit.Boundary (Scale)
open Fibres (polars)

variable {P : Type} [Divisors P] {d k m : ℕ} [NeZero d] {X : Summit.Model P d} {L z b V W : P → ℝ} {B R a q e : ℝ} (Λ : Lined X k L) {l : List (P → ℝ)}

abbrev everyLevel (S : Scale X) : Scale X := { S with I := Ioi (0 : ℝ), l := .comap (↑) (atTop : Filter ℝ), N := (↑), pos := (·.2), lim := tendsto_comap }

set_option maxHeartbeats 1600000 in
theorem eventually_onThin (f : List (Factor d m z V B)) (tests : ∀ δ ∈ Ioc 0 1, ∀ᶠ G in polars P, ∀ ⦃F : Family X⦄, F.Has G → F.IsExact f l R δ) (R0 : 0 ≤ R) (a0 : 0 ≤ a)
    (e0 : 0 < e) (top : (1 + cost d 1) ^ 2 * (d + 1) * cost d (d + 1) * q ≤ e)
    (cb : IsConvex b) (ob : Λ.IsLineInvariant b) (cz : IsConvex z) (z0 : 0 ≤ z) (concavity : IsConvex (-V)) (old : Λ.IsLineInvariant z ∧ Λ.IsLineInvariant V) (each : ∀ x ∈ f, x.ζ.IsValid m ∧ ∀ r, x.ζ.pull (Λ.σ r) = x.ζ)
    (new : ∀ υ ∈ lines f l, υ ∈ Grand.Limit.units P ∧ Λ.New υ) (inside : ∀ x ∈ f, W ≤ V - x.υ⁺)
    (same : ∀ x ∈ f, ∀ r : ℕ, ∀ G ∈ [x.H, x.Z], (G ∘ x.map 1) ∘ Λ.σ r = G ∘ x.map ((r + 1 : ℕ) : ℝ)⁻¹) : ∀ᶠ H' in polars P, ∀ᶠ H in polars P, ∀ S S' : Scale X, S.H = H → S'.H = H' → b ∈ Deg S.B →
      (∀ T ∈ [S, S'], (∀ x ∈ f, IsConvex (R • T.U.1 - x.H ∘ x.map 1) ∧ IsConvex (T.B.1 - x.Z ∘ x.map 1)) ∧ ∀ υ ∈ lines f l, IsConvex (T.B.1 - υ⁺)) →
      OnLong (everyLevel S').fits.family ((everyLevel S').fits.family.exact f l 1) W z b L e a → OnThin Λ S (S.fits.family.exact f l 1) S'.U S'.B W⁺ z q e (a * cost d 1 + 3 * 1) := by
  have inv (r : ℕ) : ((r + 1 : ℕ) : ℝ)⁻¹ ∈ Ioc 0 1 := ⟨by positivity, Nat.cast_inv_le_one _⟩
  have line {x} (m : x ∈ f) := (new x.υ (List.mem_append_left _ (List.mem_map_of_mem m))).2
  filter_upwards [Fibres.polars_mem (Tests.Space.mem_div (Y := convex P) cz), Fibres.polars_mem (Tests.Space.mem_div (Y := convex P) cb),
    eventually_countable_forall.2 fun r : ℕ => eventually_stretch (σ := Λ.σ r) (m := m)
    (k := f.map fun x => (x.ζ, x.υ)) (l := l) X (r + 1).cast_nonneg (Exact.div_of_concave concavity) (funext (old.2 r)) (List.forall_mem_map.2 fun x i => ⟨(each x i).1, (each x i).2 r, x.unit⟩)
    fun υ i => (new υ (List.mem_append_right _ i)).imp_right (funext <| · r)] with H' mz mb natural
  filter_upwards [eventually_countable_forall.2 natural, eventually_countable_forall.2 fun r => tests _ (inv r),
    eventually_countable_forall.2 fun r => Fibres.polars_mem (Tests.Space.mem_div (Y := convex P) ((Λ.hom r).isPull.convex H'.2))] with H natural tests dom
  rintro S S' rfl rfl base heavy long
  obtain ⟨first, second⟩ := And.intro (heavy S (by simp)) (heavy S' (by simp))
  filter_upwards [long, Ioc_mem_nhdsGT (inv_pos.2 e0), exists_multiple base] with x long ⟨x0, x1⟩ half h v Z D C all eZ room C1 rough below
  choose am under small dead eq using all
  have pull {u} r (c : IsConvex u) : IsConvex (u ∘ Λ.σ r) := (Λ.hom r).isPull.convex c
  have n0 r i := mul_pos (inv r).1 (S.pos i)
  have cA i : IsConvex (S.U.1 + S.N i • S.B.1) := IsConvex.add S.U.2 (IsConvex.const_mul S.B.2 (S.pos i).le)
  have cB r i := pull r (IsConvex.add S'.U.2 (IsConvex.const_mul S'.B.2 (n0 r i).le))
  let F (r : ℕ) : Family X := ⟨S.l, S.N, S.pos, fun _ => S.H, h r, fun _ => S.large, am r, ⊥, by simp +contextual, by
    rintro _ rfl; exact ⟨1, one_pos, fun i => by simpa [Tests.Space.Dominates] using! (am r i).nef⟩⟩
  refine IsEventuallyBounded.of_near (t' := fun r => (F r).exact f l ((r + 1 : ℕ) : ℝ)⁻¹) (fun ω lim => ?_) (sturdy_of_deep am one_pos under rough fun r => ?_)
  · obtain ⟨T, η, η0, long⟩ := long ((1 + cost d 2) * coarse d C ω ·) (by simpa using (tendsto_coarse lim (by positivity)).const_mul _)
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (e * (T + 2))).eventually_le_const ((mul_zero _).trans_lt η0), eventually_ge_atTop T] with r large late
    filter_upwards [below r, ((tendsto_comap_iff (f := fun i => (⟨_, n0 r i⟩ : Ioi (0 : ℝ))) (g := Subtype.val)).2 (S.lim.const_mul_atTop (inv r).1)).eventually long] with i below long Y E m fine firm even
    have part {u v : ℝ} (p : 0 ≤ u) (k : 0 ≤ v) : IsConvex (S.N i • (u • z + v • L)) ∧ 0 ≤ S.N i • (u • z + v • L) :=
      ⟨((cz.const_mul p).add (Λ.isConvex.const_mul k)).const_mul (S.pos i).le, smul_nonneg (S.pos i).le (add_nonneg (smul_nonneg p z0) (smul_nonneg k Λ.nonneg))⟩
    have κ0 := (inv_pos.2 e0).le
    have ratio : (T + 1 : ℕ) * ((r + 1 : ℕ) : ℝ)⁻¹ ∈ Ioc 0 1 := ⟨by positivity, mul_inv_le_one_of_le₀ (by simpa) (by positivity)⟩
    have all : (S.N i • Z).1 = S.N i • (e⁻¹ • z + e⁻¹ • L) := by rw [← smul_add, ← eZ]; rfl
    have cone {G θ u w} (mem : θ ∈ Ioc (0 : ℝ) 1) (first second same sum) : along (h r i) G E ≤ e * (θ + 1 / (r + 1)) * m := (along_part (θ := θ) (u := u) (w := w) (am r i) (G := S.N i • Z)
      (.of_nef ((part κ0 κ0).1.congr (congrFun all.symm)) ((((cB r i).add S.U.2).add ((room.add (IsConvex.const_mul (c := 2⁻¹) S.B.2 (by norm_num))).const_mul (S.pos i).le)).congr fun _ => by simp [eZ, eq]; ring))
      ((part κ0 κ0).2.trans all.ge) even mem first second same sum).trans (by have := firm.pos; have := mem.1; grw [top])
    refine caps_of_direct (Λ.hom r) (dom r) (h' := (everyLevel S').fits.family.h ⟨_, n0 r i⟩) (Z := (T + 1) • (((r + 1 : ℕ) : ℝ)⁻¹ * S.N i) • x • ⟨z + b, add_mem mz mb⟩)
      (τ := (everyLevel S').fits.family.exact f l 1 ⟨_, n0 r i⟩) (am r i) (under r i) C1 ⟨cB r i, (cA i).congr fun p => (sub_eq_of_eq_add (congrFun (eq r i) p)).symm⟩
      (((IsConvex.add S.U.2 (((room.add half).add ((cb.const_mul x0.le).const_mul (sub_nonneg.2 ratio.2))).const_mul (S.pos i).le)).add
        (part (sub_nonneg.2 ((mul_le_of_le_one_left x0.le ratio.2).trans x1)) κ0).1).congr fun p => by
        change _ = (h r i).1 p - (S'.U.1 (Λ.σ r p) + _ * S.N i * S'.B.1 (Λ.σ r p) + (T + 1) • (_ * S.N i * (x * (z (Λ.σ r p) + b (Λ.σ r p)))))
        rw [eq, old.1, ob, nsmul_eq_mul]; at_place; ring) below (dead r i)
      (fun G y => G.1 = (T + 1) • (((r + 1 : ℕ) : ℝ)⁻¹ * S.N i) • x • z ∧ y = η ∨ ∃ θ ∈ Ioc (0 : ℝ) 1, G.1 = θ • (((r + 1 : ℕ) : ℝ)⁻¹ * S.N i) • e⁻¹ • L ∧ y = e * θ + η)
      (fun Y E thick => ?_) (fun Y Q m _ fine k cones => long (Z := (T + 1) • (((r + 1 : ℕ) : ℝ)⁻¹ * S.N i) • x • ⟨z, mz⟩) rfl rfl fine k.1 (fun θ l => (k.2 θ ⟨η0.trans l.1, l.2⟩).trans_eq (mul_comm ..))
        (cones _ _ (nsmul_nonneg (smul_nonneg (n0 r i).le (smul_nonneg x0.le z0)) (T + 1)) (.inl ⟨rfl, rfl⟩))
        fun θ l G eq => cones G _ ((smul_nonneg l.1.le (smul_nonneg (n0 r i).le (smul_nonneg κ0 Λ.nonneg))).trans eq.ge) (.inr ⟨θ, l, eq, rfl⟩)) fine firm ?_
    · have list : (f.map fun x => (x.ζ, x.υ)).map (fun x => (x.1, x.2 ∘ Λ.σ r)) = f.map fun x => (x.ζ, ((r + 1 : ℕ) : ℝ) • x.υ) := by
        rw [List.map_map]; exact List.map_congr_left fun x i => congrArg (x.ζ, ·) (funext (line i r))
      have := natural r ((Λ.hom r).isPull.deg (dom r)) (fun _ => rfl) thick
      rw [list, Prime.exact, Prime.exact] at this
      simp only [value, exact_eq, inv_one, inv_inv, one_smul, LinearMap.smul_apply, smul_eq_mul]
      refine Eq.trans ?_ (congrArg (_ * ·) this.symm)
      rw [← mul_assoc]; refine congrArg (· * _) ?_
      change S.N i ^ _ * (_ * S.N i) ^ _ = (_ * S.N i) ^ _ * (1 * (_ * S.N i)) ^ _ * _
      simp only [mul_pow, inv_pow, one_pow]; field_simp
    rintro G _ (⟨eq, rfl⟩ | ⟨θ, l, eq, rfl⟩)
    · refine (cone ratio (part (mul_nonneg ratio.1.le x0.le) le_rfl) (part (mul_nonneg ratio.1.le (sub_nonneg.2 x1)) (mul_nonneg ratio.1.le κ0)) (funext fun p => ?_) (by rw [all]; module)).trans
        (mul_le_mul_of_nonneg_right (le_of_eq_of_le (by push_cast; ring) large) firm.pos.le)
      change G.1 (Λ.σ r p) = _
      rw [eq, ← Nat.cast_smul_eq_nsmul ℝ]; at_place; rw [old.1]; ring
    refine (cone l (part le_rfl (mul_nonneg l.1.le κ0)) (part (mul_nonneg l.1.le κ0) le_rfl) (funext fun p => ?_) (by rw [all]; module)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [large, show 0 ≤ e * (T + 1) * (1 / (r + 1 : ℝ)) by positivity]) firm.pos.le)
    change G.1 (Λ.σ r p) = _
    rw [eq]; at_place; rw [Λ.new]; field_simp; ring
  have points (υ) (m : υ ∈ lines f l) : (F r).Dom 1⁻¹ υ⁺ := fun i => by
    rw [inv_one, one_smul]
    exact ⟨IsConvex.add (am r i).nef (((IsConvex.of_unit (new υ m).1).max .zero).const_mul (S.pos i).le),
      (((cB r i).add S.U.2).add ((first.2 υ m).const_mul (S.pos i).le)).congr fun _ => by simp [F, eq]; ring⟩
  have near := (tests r (F := F r) ⟨S.lim, fun _ => ((convex P).polar S.H).2⟩).thin (p := 1) ⟨⟨one_pos, le_rfl⟩, fun y m i =>
    ⟨((first.1 y m).1.add (((cB r i).add (IsConvex.const_mul S.B.2 (S.pos i).le)).const_mul R0)).congr fun _ => by simp [F, eq]; ring,
      (((cB r i).add S.U.2).add ((first.1 y m).2.const_mul (S.pos i).le)).congr fun _ => by simp [F, eq]; ring⟩, points⟩ ⟨⟨one_pos, le_rfl⟩, fun y m i => by
    rw [← same y m r _ (by simp), ← same y m r _ (by simp)]
    exact ⟨((pull r (second.1 y m).1).add (((cA i).add ((pull r S'.B.2).const_mul (n0 r i).le)).const_mul R0)).congr fun _ => by simp [F, eq]; ring,
      (((cA i).add (pull r S'.U.2)).add ((pull r (second.1 y m).2).const_mul (n0 r i).le)).congr fun _ => by simp [F, eq]; ring⟩, points⟩
  refine Family.mono (F := F r) (a := 0) (D := D r) (.of_linear fun ε ε0 => (near ε ε0).imp fun _ k θ mem => (k θ mem).mono fun i k Y E fine => k fine.thick ?_) zero_le_one fun _ => le_rfl
  rintro _ ⟨y, m, rfl⟩
  obtain ⟨pos, g, e, -⟩ := small r i _ (dead r i)
  obtain ⟨_, frame⟩ := (frames d).2 S.large (am r i) Y
  refine ⟨g, S.N i * x, pos.trans e.ge, e.trans_le fun p => ?_,
    (Frame.killedByEquation_iff (Z := g) (pos.trans e.ge)).2 (frame.kills (price_areSmall_inv_smul_of_areSmall (X := X) (am r i) (small r i)) fine (mem_of_eq_of_mem e (dead r i)))⟩
  change _ * S.N i * (x * max (W (Λ.σ r p)) 0) ≤ S.N i * x * max (_ * V p - max (y.υ p) 0) 0
  rw [mul_comm _ (S.N i), mul_mul_mul_comm, mul_max_of_nonneg _ _ (inv r).1.le, mul_zero]
  have := S.pos i
  gcongr
  grw [show W (Λ.σ r p) ≤ V (Λ.σ r p) - max (y.υ (Λ.σ r p)) 0 from inside y m _, old.2 r p, line m r p, mul_sub, mul_max_of_nonneg _ _ (inv r).1.le, mul_zero, inv_mul_cancel_left₀ (by positivity)]

end FormsAsCovers.Summit.Far.Long
