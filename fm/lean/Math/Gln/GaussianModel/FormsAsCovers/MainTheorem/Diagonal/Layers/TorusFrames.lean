import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Layers.ScalarFreeFrame
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Layers.Specialisation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.PolynomialValues
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.ApproximateInclusion
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.Embedding.Main
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Volume.Transfer

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Layers

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology Set FormsAsCovers.Blur.True
open Grand.Variety hiding Term
open QuaternionForms hiding red ulim
open FormsAsCovers.Blur.Dense (SquareField)
open FormsAsCovers.Summit.Diagonal.True (sqX Legs)
open Seeds (Under)
open Toric (points)
open Submodule (span subset_span)
open scoped Pointwise Grand.Volume FormsAsCovers.Summit.Diagonal.True FormsAsCovers.Blur.True

section

variable {K F F' : Type} [OpField K] [OpField F] [OpField F'] [Consts K F] [Consts K F'] {A B : Set F} {ε Λ : ℝ}

theorem excess_under (h : Under K ε A B) (p : 0 < Λ) : excess K Λ A ∅ - ε ≤ excess K Λ B ∅ := le_excess fun y r q l => by
  have := (Seeds.HasFewFunctions.under ⟨mul_nonneg p.le q, y, le_rfl, by simpa only [Submodule.span_empty, bot_sup_eq] using l⟩ h).excess_le p
  rw [mul_div_cancel_left₀ _ p.ne'] at this; linarith

theorem under_image (φ : F →ₒ F') (e : ∀ a, φ (emb K F a) = emb K F' a) : Under K ε A B → Under K ε (φ '' A) (φ '' B)
  | ⟨l, y, γ, n, h⟩ => ⟨φ l, φ y, γ, by simpa, forall_mem_image.2 fun a m => let ⟨_, k, d⟩ := h a m
    ⟨_, map_mem_span (.id K) φ.toRingHom.toAddMonoidHom (fun a c => (map_mul φ c _).trans (congrArg _ (e a))) k, by simpa using map_dvd φ d⟩⟩

theorem exists_numerators (f : A.Finite) : True.Under K ε A B → ∃ C : Set F, C.Finite ∧ C ⊆ span Kᵐᵒᵖ B ∧ Under K ε C A ∧ Under K ε A C
  | ⟨d, w, u, n, h⟩ => by
    choose! b m dvd using h
    obtain ⟨c, e⟩ := u.exists_left_inv
    exact ⟨b '' A, f.image _, image_subset_iff.2 m, ⟨d, w, 1, n, forall_mem_image.2 fun a k => ⟨a, subset_span k, by simpa using dvd_sub_comm.1 (dvd a k)⟩⟩,
      c, c * w, 1, (rank_mul_le_right ..).trans n, fun a k => ⟨_, subset_span ⟨a, k, rfl⟩, by simpa [mul_sub, ← mul_assoc, e] using mul_dvd_mul_left c (dvd a k)⟩⟩

end

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)}
  {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A₀ : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A₀} {Q : HodgeSquare M} {δ : ℝ}

local notation "𝔽" => Op (Sht (matrices L) n)
local notation "𝔼" => Op (SquareField L n)
local notation "𝓚" => Ground.fibre (ground 𝓖) 𝓖

variable (Q) in
structure Torus where
  ι : 𝔼 →ₒ Q.F
  left (a) : Q.y (emb 𝔽 _ a) = ι (sqX L n a)
  right (a) : Q.x (emb 𝔽 _ a) = ι (emb 𝔽 𝔼 a)
  powers (j : ℕ) : ∃ (φ : Q.F →ₒ Q.F) (ψ : M.X.F →ₒ M.X.F), (∀ a, φ (Q.y a) = Q.y (ψ a)) ∧ (∀ a, φ (Q.x a) = Q.x a) ∧ (∀ g ∈ range ι, φ g = g) ∧
    (∀ a, ψ (emb 𝔽 _ a) = emb 𝔽 _ a) ∧ ∀ k, ψ (M.x k) = M.x k ^ (j + 1)
  point : ∃ (j : Q.F →ₒ UltraPower 𝔼 late) (j₁ j₂ : M.X.F →ₒ UltraPower 𝔽 late), (∀ a, j (Q.y a) = .map late (sqX L n) (j₁ a)) ∧ (∀ a, j (Q.x a) = emb _ _ (j₂ a)) ∧
    (∀ g, j (ι g) = .diag late g) ∧ ∀ a, j₁ (emb 𝔽 _ a) = .diag late a

set_option maxHeartbeats 1600000

theorem nonempty_torus (gen : Q.IsGenerated) : Nonempty (Torus Q) := by
  obtain ⟨_, _, w, cone, hy, hx⟩ := gen
  refine ⟨emb 𝔼 Q.F, hy.1, hx.1, fun j => ?_, ?_⟩
  · have inj : Function.Injective (nsmulAddMonoidHom (α := V) (j + 1)) := fun a b e =>
      smul_right_injective V (Nat.cast_ne_zero (R := ℚ) |>.2 j.succ_ne_zero) (by simpa only [Nat.cast_smul_eq_nsmul] using! e)
    obtain ⟨ψ, a, b⟩ := M.cone.extend (.id _) (.id _) _ (fun _ => rfl) inj
    obtain ⟨φ, c, d⟩ := cone.extend (.id _) (.id _) ((nsmulAddMonoidHom (j + 1)).prodMap (.id V)) (fun _ => rfl) (inj.prodMap Function.injective_id)
    refine ⟨φ, ψ, DFunLike.congr_fun (M.cone.ext (φ := φ.comp Q.y) (ψ := Q.y.comp ψ) (fun _ => ?_) fun _ => ?_),
      DFunLike.congr_fun (M.cone.ext (φ := φ.comp (emb M.X.F Q.F)) (ψ := emb M.X.F Q.F) (fun _ => ?_) fun _ => ?_), forall_mem_range.2 c, a, fun k => (b k).trans (M.x.map_nsmul_eq_pow ..)⟩ <;>
      simp [a, b, c, d, hy.1, hy.2, hx.1, hx.2]
  let _ := algebraAlong ℚ (emb (Sht.Ground L n) 𝔽)
  let _ := algebraAlong ℚ (emb 𝔽 𝔼)
  have := M.countable
  obtain ⟨χ, h⟩ := exists_isGenericChar (V × V)
  obtain ⟨p, free, value⟩ := h.exists_free 𝔼
  obtain ⟨j, old, new⟩ := cone.exists_hom free
  have one {f : V →+ V × V} (inj : Function.Injective f) {y : M.X.F →ₒ Q.F} {x : 𝔽 →ₒ 𝔼} (e : (∀ a, y (emb 𝔽 _ a) = emb 𝔼 _ (x a)) ∧ ∀ v, y (M.x v) = w (f v)) :
      ∃ i : M.X.F →ₒ UltraPower 𝔽 late, (∀ a, j (y a) = .map late x (i a)) ∧ ∀ a, i (emb 𝔽 _ a) = .diag late a := by
    obtain ⟨q, free, val⟩ := (Blur.Thick.Embed.generic_comp h inj).exists_free 𝔽
    obtain ⟨i, a, b⟩ := M.cone.exists_hom free
    refine ⟨i, DFunLike.congr_fun (M.cone.ext (φ := j.comp y) (ψ := (UltraPower.map late x).comp i) (fun _ => by simp [e.1, old, a]) fun _ => ?_), a⟩
    simp only [OpHom.comp_apply, e.2, new, b, val, value, UltraPower.map_mk]
    exact congrArg _ (funext fun _ => (x.toRingHom.map_rat_algebraMap _).symm)
  obtain ⟨⟨j₁, a, b⟩, j₂, c, -⟩ := And.intro (one (f := .inl V V) (Prod.mk_left_injective 0) hy) (one (f := .inr V V) (Prod.mk_right_injective 0) hx)
  exact ⟨j, j₁, j₂, a, c, old, b⟩

variable (𝓖) in
theorem nonempty_algebra : Nonempty (Algebra ℚ (Legs 𝓖)) := by
  let _ := algebraAlong ℚ (emb (Sht.Ground L n) 𝔽)
  have := algebraRat.charZero 𝔽
  have := ((emb (Legs 𝓖) 𝔽).toRingHom.comp (algebraMap (Scalar (Legs 𝓖)) _)).charZero
  exact ⟨((algebraMap (Scalar (Legs 𝓖)) (Legs 𝓖)).comp (Rat.castHom _)).toAlgebra' fun q => Algebra.commutes (q : Scalar (Legs 𝓖))⟩

theorem op_eq (a : 𝔽) : (𝓚).op () a = a := Op.graph_inj.1 (by simp [Ground.fibre])

variable (𝓖) in
theorem exists_total (q : 0 < δ) : ∃ η > 0, ∀ B, (𝓚).smallness.TinySet η B → ∃ T : Set 𝔽, Cover.Tiny 𝓖.factor.H δ T ∧ True.Under (Legs 𝓖) δ B T := by
  refine (Powers.exists_frac (𝓕 := fun _ : Unit => 𝓖.factor) q).imp fun η => .imp_right fun h B t => ?_
  lift B to Finset 𝔽 using t.finite
  obtain ⟨N, small, frac⟩ := h (𝓚) B t
  obtain ⟨A, ⟨_, C, c, r⟩, o, _⟩ := Powers.Fraction.exists_row (small ()).1 ∅
  obtain ⟨C', A', k, r', o', e⟩ := (𝓚).row_op (j := ()) ⟨C, A, c, r, o, rfl⟩
  rw [← Fintype.prod_unique fun j => Count.sysMap ((𝓚).emb j) (N j), ← (𝓚).prod_apply] at r'
  exact ⟨A, ⟨_, _, ⟨C, A, c, r, o, rfl⟩, le_rfl, small ()⟩, e.trans (EqOn.image_eq_self fun a _ => op_eq a) ▸ True.under_of_frac (frac A' ⟨C', A', k, r', o', rfl⟩)⟩

theorem Torus.same (Q : HodgeSquare M) (a) : Q.y (emb (Legs 𝓖) M.X.F a) = emb M.X.F Q.F (emb (Legs 𝓖) M.X.F a) := (Q.isSquare.y_emb a).trans (Q.isSquare.x_emb a).symm

variable [NeZero (2 * frank n - 2)]

theorem Torus.exists_covered (𝕋 : Torus Q) : ∃ P, IsPolytope P ∧ ∀ ν > (0 : ℚ), ∃ W, 𝓖.factor.monos.Below W (points ((ν : ℝ) • P)) ∧ ∃ C > 0, ∃ (B : ℕ → Finset 𝔽) (κ : ℕ → ℝ),
    (∀ m, 0 < κ m) ∧ ∀ θ > (0 : ℚ), (∀ᶠ m in late, (𝓚).smallness.TinySet θ (B m) ∧ 1 - θ ≤ excess (Legs 𝓖) (κ m) (tens (W m : Set 𝔽) (B m)) ∅) ∧ ∀ t ≥ (2 : ℚ), ∀ᶠ i in late, ∀ᶠ m in late,
      ∃ l Z, FrameBoundedByCost Q.y (range 𝕋.ι) (C * κ m / M.X.tower.κ i) (M.X.tower.pad (fun _ => t) i ∪ (l * ·) '' M.X.tower.pad (fun _ => t) i) Z ∧
        Under (Legs 𝓖) θ (emb 𝔽 M.X.F '' tens (W m) (B m)) Z := by
  obtain ⟨_⟩ := nonempty_algebra 𝓖
  obtain ⟨R, 𝓢, e, f, j, H, eq, val, Θ, J, U, B, g, -, eqx, -, -, -, scalars, pad, narrow, -⟩ := M.made
  obtain ⟨_, _, _, _, _, _, toric⟩ := M.toric
  have adjoins := adjoins_comp M.adjoins fun a b e => Subtype.ext (Exponent.ext ((val a).symm.trans ((congrArg Subtype.val e).trans (val b))))
  obtain ⟨𝔏, lim, reads, τ, tiny⟩ := exists_covering (𝓚) 𝓢 e f (x := M.x.compAddMonoidHom j) (fun γ _ => (M.scalar _).fixed γ) adjoins (NeZero.pos _)
  let _ : Consts (covering (𝓚) 𝓢 e f (fun γ _ => (M.scalar _).fixed γ) adjoins 𝔏 lim reads).G Q.F := Q.consts'
  have one : Pos (1 : Unit → ℚ) := fun _ => one_pos
  obtain ⟨k, big⟩ := ((H.tendsto one).eventually_const_lt (mul_pos H.v_pos (one.monomial _))).exists
  have p := H.isPolytope one.le k
  refine ⟨_, p.comp (Submodule.subtype _).toAddMonoidHom, fun ν pν => ?_⟩
  have q := (p.comp (Submodule.subtype _).toAddMonoidHom).ratCast_smul pν.le
  obtain ⟨W, fill, -⟩ := (𝓚).exists_sets (j := ()) 𝓢 q
  have fibre := (𝓚).fills_sets (j := ()) 𝓢 q fill
  rw [show (𝓚).sets () W = W from funext fun _ => Finset.coe_injective (Finset.coe_image.trans (EqOn.image_eq_self fun a _ => op_eq a))] at fibre
  refine ⟨W, fill.1, tiny ▸ exists_frame τ (x := Q.y) (P := range 𝕋.ι) (Torus.same Q) (fun m => let ⟨φ, ψ, a, b, c, d, e⟩ := 𝕋.powers m; ⟨φ, ψ, a, b, c, d, fun _ => e _⟩) toric ?_ (fun δ pδ => ?_)
    (p.ratCast_smul pν.le) ((Powers.Vol.fills_comap (p.ratCast_smul pν.le)).2 (by subst eq; exact fibre)) (by rw [Powers.Vol.vol_smul _ p]; positivity)⟩
  · intro a u x v y
    obtain ⟨⟨φ, -, rfl⟩, ψ, -, rfl⟩ := And.intro (congr($scalars a).le x) (congr($scalars a).le y)
    exact ⟨ψ - φ, (mul_assoc ..).trans (congrArg _ (by rw [eqx]; exact (AddChar.map_add_eq_mul ..).symm.trans (congrArg _ (add_sub_cancel ..))))⟩
  obtain ⟨t, pt, η, pη, slim⟩ := Blur.Thick.Embed.exists_eventually_tinySet_mul H pδ
  obtain ⟨m, small⟩ := exists_nat_one_div_lt pη
  refine ⟨min t 1, ⟨by positivity, inf_le_right⟩, (narrow m).mono fun i ⟨r, T, fin, base, thin⟩ => ⟨_, _, ?_, ((pad ..).trans (ite_eq_left fun _ => by positivity)).le⟩⟩
  have all := (B.discrete (g i).2 (H.body (g i).1 fun _ => min t 1)).prod fin
  have : Fintype ({φ ∈ B.grid (g i).2 | φ ∈ points (H.body (g i).1 fun _ => min t 1)} ×ˢ T : Set _) := all.fintype
  obtain ⟨o, copy⟩ := exists_move_on TestsBoundedBy.odd (fin.image Prod.snd).countable
  refine ⟨r, (fun p => (p.1 + p.2.1, p.2.2)) '' _, all.image _, ?_, ?_⟩
  · rintro _ ⟨_, ⟨_, ⟨φ, k, rfl⟩, a, m, rfl⟩, rfl⟩
    obtain ⟨s, l, e⟩ := base ⟨a, m, rfl⟩
    exact ⟨_, ⟨(φ, s), ⟨k, l⟩, rfl⟩, ((congrArg (· * _) (AddChar.map_add_eq_mul ..)).trans (mul_assoc ..)).trans
      ((congrArg₂ _ ((B.fixed r φ).trans congr($eqx φ)).symm e).trans (smul_mul' ..).symm)⟩
  rw [tiny]
  refine (slim (g i).1 ({φ ∈ B.grid (g i).2 | φ ∈ points (H.body (g i).1 fun _ => min t 1)} ×ˢ T : Set _) (·.1.1) (·.1.2.1) (·.1.2.2) (fun s m => o⁻¹ • ev ((𝓚).units f (s.1.1 + s.1.2.1) m)) (fun s G => (s.2.1.2 G).trans ?_)
    (thin.mono fun _ k => (k.mono small.le).subset (range_subset_iff.2 fun s => by exact ⟨_, s.2.2, rfl⟩))
    (fun s => Volume.Monos.copy _ (mono_move ((𝓚).mono_units 𝓢 f _) _) fun _ => o⁻¹) fun s m => inv_smul_eq_iff.2 (copy _ ⟨_, s.2.2, rfl⟩) ▸ (evenEmbedding_apart_oddEmbedding ..).smul o⁻¹).mono
      fun _ k => (k.copy o).subset (image_subset_iff.2 (image_subset_iff.2 fun s m => by
        exact ⟨_, ⟨⟨s, m⟩, rfl⟩, (smul_mul' ..).trans (congrArg₂ _ (smul_inv_smul ..) (copy _ ⟨_, m.2, rfl⟩).symm)⟩))
  simpa only [Polar.body, Fintype.sum_unique] using! mul_le_mul_of_nonneg_right (Rat.cast_le.2 (min_le_left t 1)) (H.nonneg (g i).1 () G)

variable (𝓖) in
def Contains (W : Set 𝔽) (𝒯 : Set (Set 𝔽)) (δ κ : ℝ) (M : Set 𝔽) : Prop := M.Finite ∧ 0 < κ ∧
  ∃ A ⊆ M, 1 - δ ≤ excess (Legs 𝓖) κ A ∅ ∧ ∃ T ∈ 𝒯, Cover.Tiny 𝓖.factor.H δ T ∧ A ⊆ span (Legs 𝓖)ᵐᵒᵖ (tens W T)

theorem Contains.mono {W 𝒯 δ' κ Y} (l : δ ≤ δ') : Contains 𝓖 W 𝒯 δ κ Y → Contains 𝓖 W 𝒯 δ' κ Y
  | ⟨f, p, A, s, r, T, m, ⟨X, S, a, b, c, d⟩, h⟩ => ⟨f, p, A, s, by linarith, T, m, ⟨X, S, a, b, c, d.trans l⟩, h⟩

theorem Torus.exists_frames (𝕋 : Torus Q) : ∃ P, IsPolytope P ∧ ∀ ν > (0 : ℚ), ∃ W, 𝓖.factor.monos.Below W (points ((ν : ℝ) • P)) ∧ ∃ C > 0, ∃ 𝒯 : Set (Set 𝔽), 𝒯.Countable ∧
    ∀ t ≥ (2 : ℚ), ∀ δ₀ > 0, ∀ δ ≥ δ₀, ∀ᶠ i in late, ∀ᶠ m in late, ∃ (κ : ℝ) (Y : ℕ → Set 𝔽), (∀ ω, Contains 𝓖 (W m) 𝒯 δ₀ κ (Y ω)) ∧ ∀ ⦃N X Z r⦄, X.Finite →
      Spans Q.y (𝕋.ι '' N) (𝕋.ι '' X) (𝕋.ι '' Z) δ (M.X.tower.κ i * r) (M.X.tower.pad (fun _ => t) i) → ∀ᶠ ω in late, Spans (sqX L n) N X Z (6 * δ) (C * (r + δ) * κ) (Y ω) := by
  refine 𝕋.exists_covered.imp fun P => .imp_right fun h ν p => (h ν p).imp fun W => .imp_right fun ⟨C, pC, B, κ, pκ, h⟩ => ?_
  choose η pη total using fun k : ℕ => exists_total 𝓖 (Nat.one_div_pos_of_nat (n := k))
  choose! T tiny under using total
  refine ⟨2 * C, by positivity, range fun k : ℕ × ℕ => T k.1 (B k.2), countable_range _, fun t le δ₀ pos δ wide => ?_⟩
  have pδ := pos.trans_le wide
  obtain ⟨k, small⟩ := exists_nat_one_div_lt (div_pos pos four_pos)
  obtain ⟨θ, pθ, lt⟩ := exists_pos_rat_lt (lt_min (pη k) (div_pos pos four_pos))
  rw [lt_min_iff] at lt
  refine ((h θ pθ).2 t le).mono fun i frame => (frame.and (h θ pθ).1).mono fun m ⟨⟨l, Z, cost, sub⟩, thin, rich⟩ => ?_
  obtain ⟨A, fin, inside, up, down⟩ := exists_numerators (B m).finite_toSet (under k _ (thin.mono lt.1.le))
  replace fin := finite_tens (W m).finite_toSet fin
  obtain ⟨Z', cost', y, n, dvd⟩ := cost_exists_frame_change_approx_span (x := Q.y) (P := range 𝕋.ι) cost.1 ((under_image (emb 𝔽 M.X.F) M.adjoins.tower (up.tens_left (W m))).trans sub)
  obtain ⟨j, j₁, j₂, a, b, c, d⟩ := 𝕋.point
  obtain ⟨Y, f, special⟩ := exists_special a b c d M.adjoins.tower cost'.1
  have := pκ m; have := M.X.tower.κ_pos i
  refine ⟨κ m, (Y · ∪ tens (W m) A), fun ω => ⟨(f ω).union fin, pκ m, _, subset_union_right, by linarith [excess_under (down.tens_left (W m)) (pκ m)], _, ⟨(k, m), rfl⟩,
    (tiny k _ (thin.mono lt.1.le)).imp fun _ => .imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, by linarith [h.2.2.2]⟩, tens_subset_span subset_span inside⟩, fun N X Z r x h => ?_⟩
  filter_upwards [(special (min δ (2 * C * δ * κ m)) (by positivity)).1 x ((cost.trans cost').2 (by simp) (h.double (M.X.tower.finite ..) l)),
    (special _ (half_pos pδ)).2 fin (close_of_dvd dvd)] with ω h close
  refine Close.weaken (h.enlarge (Blur.Thick.Ladder.same_const SquareField.isSquare.same) fin pδ (close.weaken (by linarith) (by linarith))) (by grw [min_le_left]; linarith) ?_
  grw [min_le_right]; exact le_of_eq (by field_simp; ring)

end FormsAsCovers.Summit.Diagonal.Layers
