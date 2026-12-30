import Gln.GaussianModel.AllRanks.Variety.Shtukas

noncomputable section
namespace Grand.Variety
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology
open scoped Pointwise
variable {J K F F₀ E I : Type} [OpField K] [OpField F] [Consts K F] [OpField F₀] [Consts K F₀] [AddCommGroup E] {d : ℕ} {𝒰 : Ultrafilter I}

variable (K F₀) in
structure Adjoins [Consts F₀ F] (x : AddChar E F) : Prop where
  tower (a) : emb F₀ F (emb K F₀ a) = emb K F a
  free (S : Finset E) (a : E → F₀) (y : F) :
    .ofReal (∑ k ∈ S, ‖a k‖) ≤ Rk (Submodule.span F₀ᵐᵒᵖ ((fun k => x k * emb F₀ F (a k)) '' S)) (ideal F₀ y) + S.card * .ofReal ‖y‖

variable [Module ℚ E]

structure Pads.Covers (X : Pads K E) [Consts F₀ X.F] (𝒰 : Ultrafilter I) (u : E → I → F₀) : Prop where
  adjoins : Adjoins K F₀ X.x
  base : ∀ᶠ i in late, X.base i ⊆ range X.x * range (emb F₀ X.F)
  quot (φ) : Tendsto (fun i => {X.x (-φ) * emb F₀ X.F (u φ i)}) (𝒰 : Filter I) (X.sections 0)

variable [Countable I]

section
variable [Module.Finite ℚ E] [HasPoints K F] [Consts F₀ F]

theorem exists_covers_of_filter (ℱ : Filter J) [ℱ.NeBot] (Y : Numbers E d) {x : AddChar E F} (scalar : ∀ (g : 𝔖) φ, g • x φ = x φ) {H : Val E → ℝ}
    (poly : IsPolytope H) (absorbs : ∀ φ, ∃ c > 0, ∀ G : Val E, G φ ≤ c * H G) (big : 0 < Y.num (.of H ^ d)) {grid : J → AddSubgroup E}
    (mem : ∀ φ, ∀ᶠ j in ℱ, φ ∈ grid j) (discrete : ∀ j (D : Val E → ℝ), {φ ∈ grid j | ∀ G : Val E, G φ ≤ D G}.Finite) {base : J → Set F}
    (fin : ∀ j, (base j).Finite) {κ : J → ℕ} (pos : ∀ j, 0 < κ j) (top : Tendsto κ ℱ atTop)
    (upper : ∀ D, IsPolytope D → ∀ Λ > 0, ∀ w > Y.num (.of D ^ d) / d.factorial, ∀ᶠ j in ℱ, Λ * excess K (κ j * Λ) (padOf x (grid j) (base j) D) ∅ ≤ w)
    (lower : ∀ D, IsPolytope D → ∀ Λ > 0, Λ < Y.num (.of D ^ d) / d.factorial → ∀ c < 1, ∀ᶠ j in ℱ, c ≤ excess K (κ j * Λ) (padOf x (grid j) (base j) D) ∅)
    (Narrow : ℝ → Set F → Prop) (finite : ∀ s N, Narrow s N → N.Finite) (defect : ∀ t : ℚ, 0 < t → ∀ ε > 0, ∃ s > 0, ∀ N, Narrow s N →
      ∀ᶠ j in ℱ, excess K (κ j) (tens N (padOf x (grid j) (base j) ((t : ℝ) • H))) (od '' padOf x (grid j) (base j) (0 + (2 * t : ℝ) • H)) ≤ ε)
    (narrow : ∀ s > 0, ∀ᶠ j in ℱ, Narrow s (base j))
    (growth : ∀ s > 0, ∀ n : ℕ, ∀ δ > 0, ∃ e C, ∀ᶠ j in ℱ, ∃ μ ≥ 1, ∃ R : Ray K F e μ δ, Narrow s R.prod ∧
      excess K (C * μ) (tens (padOf x (grid j) (base j) ((n : ℝ) • H)) R.prod) ∅ ≤ δ) {u : E → I → F₀} (adjoins : Adjoins K F₀ x)
    (graded : ∀ N, Narrow 1 N → N ⊆ range x * range (emb F₀ F)) (quot : ∀ φ, ∀ s > 0, ∀ᶠ i in 𝒰, Narrow s {x (-φ) * emb F₀ F (u φ i)}) :
    ∃ X : Variety K E d, X.numbers = Y ∧ ∃ _ : Consts F₀ X.F, X.Covers 𝒰 u := by
  obtain ⟨𝒢, _, _, two⟩ := exists_sequences ℱ
  have one {R : J → Prop} (h : ∀ᶠ a in ℱ, R a) : ∀ᶠ f in 𝒢, ∀ᶠ m in late, R (f m) := by simpa using two (R := fun a _ => R a) (by simpa)
  have : Countable E := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have : Countable {D : Val E → ℝ // IsPolytope D} := by
    choose s a b using fun D : {D : Val E → ℝ // IsPolytope D} => isPolytope_iff.1 D.2
    have l D D' (e : s D = s D') : D.1 ≤ D'.1 := fun G => let ⟨φ, m, k⟩ := b D G; k ▸ a D' φ (e ▸ m) G
    exact Injective.countable (f := s) fun D D' e => Subtype.ext ((l _ _ e).antisymm (l _ _ e.symm))
  choose s z defect using fun t ε : {q : ℚ // 0 < q} => defect t t.2 ε (mod_cast ε.2)
  choose e C growth using fun t ε (δ : {q : ℚ // 0 < q}) n => growth _ (z t ε) n δ (mod_cast δ.2)
  choose N growth using fun t ε δ n => Eventually.choice (r := fun j N => Narrow (s t ε) N ∧ ∃ μ ≥ 1, ∃ R : Ray K F (e t ε δ n) μ δ.1, R.prod = N ∧
    excess K (C t ε δ n * μ) (tens (padOf x (grid j) (base j) ((n : ℝ) • H)) N) ∅ ≤ δ.1) ((growth t ε δ n).mono fun _ ⟨μ, l, R, a, b⟩ => ⟨_, a, μ, l, R, rfl, b⟩)
  have all {α : Type} [Countable α] {p : α → (ℕ → J) → Prop} (h : ∀ a, ∀ᶠ f in 𝒢, p a f) : ∀ᶠ f in 𝒢, ∀ a, p a f := eventually_countable_forall.2 h
  have imp {a : Prop} {p : (ℕ → J) → Prop} (h : a → ∀ᶠ f in 𝒢, p f) : ∀ᶠ f in 𝒢, a → p f := eventually_imp_distrib_left.2 h
  have quots : ∀ᶠ f in 𝒢, ∀ (t ε : {q : ℚ // 0 < q}) (φ : E) (i : I), Narrow (s t ε) {x (-φ) * emb F₀ F (u φ i)} → ∀ᶠ m in late,
      excess K (κ (f m)) (tens {x (-φ) * emb F₀ F (u φ i)} (padOf x (grid (f m)) (base (f m)) ((t.1 : ℝ) • H)))
        (od '' padOf x (grid (f m)) (base (f m)) (0 + (2 * t.1 : ℝ) • H)) ≤ ε.1 := by
    simp only [eventually_countable_forall, eventually_imp_distrib_left]
    intro t ε φ i h
    exact (one (defect t ε _ h) :)
  refine (eventually_const (f := 𝒢)).1 ?_
  filter_upwards [one (narrow 1 one_pos), quots, all fun φ => one (mem φ), all fun n => one (top.eventually_ge_atTop n),
    all fun D : {D // IsPolytope D} => all fun Λ : ℚ => all fun w : ℚ => imp fun p => imp fun l => one (upper D.1 D.2 Λ p w l),
    all fun D : {D // IsPolytope D} => all fun Λ : ℚ => all fun c : ℚ => imp fun p => imp fun l => imp fun k => one (lower D.1 D.2 Λ p l c k),
    all fun t : {q : ℚ // 0 < q} => all fun ε : {q : ℚ // 0 < q} => two ((narrow _ (z t ε)).mono fun _ => defect t ε _),
    all fun t => all fun ε => all fun δ => all fun n => (one (growth t ε δ n)).and (two ((growth t ε δ n).mono fun _ h => defect t ε _ h.1))]
    with f bases quots mem top upper lower narrow growth
  let X : Pads K E := ⟨F, inferInstance, x, scalar, H, poly, absorbs, grid ∘ f, mem, fun _ => discrete _, base ∘ f, fun _ => fin _, κ ∘ f, fun _ => pos _,
    tendsto_atTop.2 top⟩
  have stable {D} (p : IsPolytope D) : IsStable K late X.κ (X.pad D) _ := isStable_of_rat (upper ⟨D, p⟩) (lower ⟨D, p⟩)
  have basis {U} (u : U ∈ X.sections 0) : ∃ t ε : {q : ℚ // 0 < q}, ∀ N : Set F, N.Finite → (∀ᶠ i in late, X.defect 0 t.1 N i ≤ ε.1) → N ∈ U := by
    obtain ⟨n, z, ε, p, h⟩ := ((eventually_gt_atTop 0).and (tendsto_inv_nat.eventually (X.eventually_basis u))).exists
    obtain ⟨q, p, l⟩ := exists_pos_rat_lt p
    exact ⟨⟨(n : ℚ)⁻¹, by simpa⟩, ⟨q, p⟩, fun N f e => h N f (e.mono fun i e => by simpa using e.trans l.le)⟩
  let ext : Consts F₀ X.F := ‹Consts F₀ F›
  have covers : X.Covers 𝒰 u := by
    refine ⟨adjoins, bases.mono fun i h => graded (base (f i)) h, fun φ => tendsto_def.2 fun U m => ?_⟩
    obtain ⟨t, ε, h⟩ := basis m
    filter_upwards [quot φ _ (z t ε)] with i n
    exact h {x (-φ) * emb F₀ F (u φ i)} (finite_singleton _) (quots t ε φ i n)
  have ax : X.Axioms := by
    refine ⟨fun t p => ⟨_, ?_, stable (poly.ratCast_smul p.le)⟩, fun U u => ?_, fun u n δ p => ?_⟩
    · rw [Chow.of_ratCast_smul poly.toric, smul_pow, map_smul, smul_eq_mul]; positivity
    · obtain ⟨t, ε, h⟩ := basis u; exact (narrow t ε).mono fun m => h _ (fin _)
    obtain ⟨t, ε, h⟩ := basis u
    obtain ⟨q, p, l⟩ := exists_pos_rat_lt p
    refine ⟨e t ε ⟨q, p⟩ n, C t ε ⟨q, p⟩ n, (eventually_and.2 (growth t ε ⟨q, p⟩ n)).mono ?_⟩
    rintro m ⟨⟨a, μ, z, R, e, few⟩, b⟩
    rw [← e] at a b few
    exact ⟨μ, z, R.weaken l.le, h _ (finite _ _ a) b, few.trans l.le⟩
  refine ⟨⟨X, ax, Y, fun {D} p => ?_⟩, rfl, ext, covers⟩
  have c : Continuous fun t : ℝ => Y.num ((.of D + t • .of H) ^ d) / d.factorial := by
    simp only [add_pow, smul_pow, mul_smul_comm, smul_mul_assoc, map_sum, map_smul]; fun_prop
  refine tendsto_nhds_unique ((ax.tendsto_dim D).comp tendsto_inv_nat) (((c.tendsto' 0 _ (by simp)).comp tendsto_inv_atTop_nhds_zero_nat).congr fun n => ?_)
  have s := stable (p.add (X.isPolytope_narrow n))
  have z := (le_min_iff.1 (ge_of_tendsto' (s 1 one_pos) fun _ => excess_nonneg)).2
  rw [div_one] at z
  simp only [comp_apply, Pads.dim, Pads.Rk_space s, ENNReal.toReal_ofReal z]
  rw [Chow.of_add p.toric (X.isPolytope_narrow n).toric]; congr; simpa using (Chow.of_ratCast_smul poly.toric (n : ℚ)⁻¹).symm

end

namespace Cover
open Volume (Counter Monos single)
open Toric (lin)
open scoped Volume
variable {𝓒 : Counter K F 𝒰} {𝓜 : Monos E 𝓒} {Y : Numbers E d} {H : Val E → ℝ} {c : Cover 𝓜 Y} (σ : c.Sizes)
local notation "ι" => emb F c.G

set_option maxHeartbeats 400000 in
include σ in
theorem Sizes.exists_covers [Module.Finite ℚ E] (poly : IsPolytope H) (absorbs : ∀ φ, ∃ c > 0, ∀ G : Val E, G φ ≤ c * H G) (big : 0 < Volume.vol Y H)
    {u : E → I → F} (mono : ∀ φ, 𝓜.Mono φ (u φ)) : ∃ X : Variety K E d, X.numbers = Y ∧ ∃ _ : Consts F X.F, X.Covers 𝒰 u := by
  classical
  have graded (N) : σ.Narrow 1 N → N ⊆ range c.x * range ι := fun ⟨g, _, _, s, _⟩ y m => by
    obtain ⟨p, -, e⟩ := s ⟨y, m, rfl⟩
    refine ⟨_, ⟨p.1, rfl⟩, _, ⟨g⁻¹ • p.2, rfl⟩, MulAction.injective g (.trans ?_ e)⟩
    simp only [smul_mul', c.scalar, ← map_smul ι, smul_inv_smul]
  have quot (φ) (δ) (p : δ > 0) : ∀ᶠ i in 𝒰, σ.Narrow δ {c.x (-φ) * ι (u φ i)} :=
    (σ.cauchy (finite_singleton (-φ, u φ)) (by simpa using mono φ) p).mono fun i h => ⟨1, {(-φ, u φ i)}, finite_singleton _, by simp, by simpa using h⟩
  have pos : 0 ≤ H := fun G => let ⟨_, p, h⟩ := absorbs 0; nonneg_of_mul_nonneg_right (by simpa using h G) p
  obtain ⟨Z, fills, tiny⟩ := σ.narrow poly pos
  choose g mem using exists_grid (E := E)
  have thin (m : ℕ) : IsPolytope (((m : ℚ) + 1)⁻¹ • H) := poly.smul (by positivity)
  replace mem φ : ∀ᶠ s in atTop, φ ∈ (g s).group := (eventually_ge_atTop {φ}).mono fun s l => mem s φ (by simpa using l)
  have fine (m : ℕ) Q : ∀ᶠ s in atTop, ∀ ψ ∈ Toric.points Q, ∃ φ ∈ Toric.points Q, φ ∈ (g s).group ∧ ψ - φ ∈ Toric.points (((m : ℚ) + 1)⁻¹ • H) := by
    obtain ⟨t, sub, h⟩ := exists_cover_of absorbs Q (Nat.one_div_pos_of_nat (n := m))
    filter_upwards [t.eventually_all.2 fun φ _ => mem φ] with s i ψ j
    exact (h ψ j).imp fun φ h => ⟨sub φ h.1, i φ h.1, fun G => by simpa [Rat.smul_def] using h.2 G⟩
  obtain ⟨ℱ, iff⟩ : ∃ ℱ : Filter (ℕ × Finset E × ℕ × Term F I), ∀ p : _ → Prop,
      (∀ᶠ j in ℱ, p j) ↔ ∀ᶠ m in atTop, ∀ᶠ s in atTop, ∀ᶠ J in atTop, ∀ᶠ j in c.𝔏.toFilter, p (m, s, J, j) := ⟨atTop.curry (atTop.curry (atTop.curry c.𝔏)), fun _ => .rfl⟩
  have : ℱ.NeBot := ⟨fun e => by simpa only [eventually_const] using (iff fun _ => False).1 (by simp [e])⟩
  have z s J := (g s).card_pos J
  refine exists_covers_of_filter ℱ Y c.scalar poly absorbs ((div_pos_iff_of_pos_right (by positivity)).1 big) (grid := fun j => (g j.2.1).group)
    (fun φ => by simpa only [iff, eventually_const] using mem φ) (fun _ => Grid.finite _)
    (base := fun j => Variety.tens (c.std ((g j.2.1).box j.2.2.1) (Z j.1) j.2.2.2.n) (ι '' j.2.2.2.P))
    (fun _ => finite_tens ((c.graded_std _ (fills _).1).finite _) (toFinite _)) (κ := fun j => j.2.2.2.κ * ((g j.2.1).box j.2.2.1).card)
    (fun _ => mul_pos (Term.pos _) (mod_cast z ..)) (tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_right _ (mod_cast z ..))
      (by simpa only [tendsto_atTop, iff, eventually_const] using σ.top)) (fun D p Λ q w l => ?_) (fun D p Λ q l w k => ?_) σ.Narrow
    (fun _ _ ⟨g, _, f, s, _⟩ => ((f.image _).subset s).of_finite_image (MulAction.injective g).injOn) (fun t q ε p => ?_) (fun δ p => ?_) (fun s q n δ p => ?_)
    ⟨c.tower, c.free⟩ graded quot <;> simp only [iff, padOf_tens, Nat.cast_mul, mul_assoc]
  · filter_upwards [(tendsto_vol_add Y p poly).eventually_lt_const l] with m l
    refine .of_forall fun s => ?_
    obtain ⟨a, sub⟩ := (g s).exists_box D
    obtain ⟨W, f⟩ := c.fill (p.add (thin m))
    filter_upwards [(((g s).tendsto a 0).mul_const _).eventually_lt_const ((one_mul _).trans_lt l)] with J l
    have r := mul_pos (z s J) q
    refine (((c.tendsto_ex (((g s).box J).card * Λ) (c.pad (g s) J (Z m) D) ⊥).const_mul Λ).eventually_le_const (lt_of_le_of_lt ?_ l)).mono (by simp [pad])
    grw [zero_add, div_mul_eq_mul_div, le_div_iff₀' (z ..), ← c.ex_std_le (p.add (thin m)) f _ r, c.ex_triangle _ (c.std ((g s).box (a + J)) W),
      (graded_pad (thin m) p (fills m).1 sub J).ex_le (c.full_std _ (p.add (thin m)) f) r, zero_add, mul_assoc]
  · refine .of_forall fun m => (fine m D).mono fun s fine => ?_
    obtain ⟨a, sub⟩ := (g s).exists_box D
    obtain ⟨W, f⟩ := c.fill p
    refine eventually_of_add a (((((g s).tendsto a 0).mul_const _).eventually_lt_const ((one_mul _).trans_lt l)).mono fun J l => ?_)
    have r := mul_pos (z s (a + J)) q
    rw [zero_add, div_mul_eq_mul_div, div_lt_iff₀' (z ..)] at l
    refine ((c.tendsto_ex (((g s).box (a + J)).card * Λ) (c.pad (g s) (a + J) (Z m) D) ⊥).eventually_const_le (k.trans_le ?_)).mono (by simp [pad])
    grw [c.one_le_ex_std p f r l, c.ex_triangle _ (c.pad (g s) (a + J) (Z m) D), (c.graded_std _ f.1).ex_le (full_pad (thin m) p (fills m) sub fine J) r, zero_add]
  · have one := poly.ratCast_smul q.le
    have two : IsPolytope (0 + (2 * t : ℝ) • H) := by simpa [two_mul, add_smul] using one.add one
    obtain ⟨W, f⟩ := c.fill two
    refine (σ.exists_small two f (half_pos p)).imp fun δ h => ⟨h.1, fun N ⟨γ, T, fin, sub, tiny⟩ => ?_⟩
    replace tiny := h.2 (fun n => (fun p : E × F => ev (c.u p.1 n) * od p.2) '' T) (fun _ => fin.image _) tiny
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const (Rat.cast_pos.2 q)] with m le
    filter_upwards [fine m (0 + (2 * t : ℝ) • H), fin.eventually_all.2 fun p _ => mem p.1] with s fine mem
    obtain ⟨a, sa⟩ := (g s).exists_box ((t : ℝ) • H)
    obtain ⟨b, sb⟩ := (g s).exists_box (0 + (2 * t : ℝ) • H)
    obtain ⟨e, se⟩ := (fin.eventually_all.2 fun p i => (g s).mem (mem p i)).exists
    have lim := (g s).tendsto (e + (a + b)) b
    refine eventually_of_add b ((((lim.mul_const (ε / 2)).add ((lim.sub ((g s).tendsto 0 b)).mul_const (Volume.vol Y (0 + (2 * t : ℝ) • H)))).eventually_lt_const
      (u := ε) (by simpa)).mono fun J l => ?_)
    simp only [zero_add J, add_assoc] at l
    have x := c.ex_narrow (s := (g s).box (e + (a + (b + J)))) two f fin ((graded_pad (thin m) one (fills m).1 sa (b + J)).mono le_rfl
      (fun φ i G => (i G).trans (by simp [Rat.smul_def] at le ⊢; nlinarith [show 0 ≤ H G from pos G])) subset_rfl)
      (fun p i => (add_subset_add_right (by simpa using se p i)).trans ((g s).add_subset ..)) (Finset.card_pos.1 (Nat.cast_pos.1 (z s _))) tiny
    have inner : (g s).box J ⊆ (g s).box (e + (a + (b + J))) := (g s).mono (by omega)
    have ratio := (one_le_div (z s (b + J))).2 (Nat.cast_le.2 (Finset.card_le_card ((g s).mono (by omega : b + J ≤ e + (a + (b + J))))))
    generalize (g s).box (e + (a + (b + J))) = S at *
    refine ((c.tendsto_ex ((g s).box (b + J)).card (fun n => Variety.tens (od '' ((fun p => c.x p.1 * ι p.2) '' T)) (c.pad (g s) (b + J) (Z m) ((t : ℝ) • H) n))
      fun n => Variety.tens 1 (c.pad (g s) (b + J) (Z m) (0 + (2 * t : ℝ) • H) n)).eventually_le_const (lt_of_le_of_lt ?_ l)).mono fun j => le_trans ?_
    · refine (c.ex_triangle _ (fun n => Variety.tens 1 (c.std S W n)) _).trans (add_le_add ?_ ?_)
      · grw [c.ex_le_mul ratio, mul_div_cancel₀ _ (z ..).ne', x]
      rw [← sub_div, div_mul_eq_mul_div, le_div_iff₀' (z ..), ← Finset.cast_card_sdiff inner]
      exact c.ex_boundary two f (full_pad (thin m) two (fills m) sb fine J).one_tens (z ..)
    obtain ⟨γ', e⟩ := exists_move_on GaussianFoundations.TestsBoundedBy.odd (fin.image fun p => c.x p.1 * ι p.2).countable
    grw [← excess_tens_copy γ, sub, excess_assoc, one_tens, image_congr (f := od) e, excess_tens_copy]; rfl
  · obtain ⟨γ, e⟩ := exists_assoc
    refine (tiny (δ / 3 / 3) (by positivity)).mono fun m h => .of_forall fun s => .of_forall fun J =>
      σ.base (Φ := fun n P => σ.Narrow δ (Variety.tens (c.std ((g s).box J) (Z m) n) (ι '' P))) fun P _ k => ?_
    filter_upwards [h, k (δ / 3 / 3) (by positivity), σ.eventually_narrow (c.monomial_quots ((g s).box J)) p] with n h k l
    refine l _ (σ.tens h k) γ _ (subset_of_eq ?_)
    rw [image_tens ι]; simp only [std, tens_eq, image_image2]; exact image2_assoc (by simp [e, mul_assoc])
  have wide : IsPolytope ((n : ℝ) • H + H + H) := by fun_prop
  obtain ⟨W, f, e, C, C0, rays⟩ := σ.rays wide (by positivity) (div_pos p three_pos) (div_pos q three_pos)
  obtain ⟨V, v⟩ := c.fill poly
  refine ⟨2 * Module.finrank ℚ E + e, 2 * 8 ^ Module.finrank ℚ E * C, .of_forall fun m => .of_forall fun t => ?_⟩
  obtain ⟨a, sub⟩ := (g t).exists_box ((n : ℝ) • H)
  filter_upwards [eventually_ge_atTop a] with J le
  obtain ⟨R, mon⟩ := c.exists_ray (g t) J (div_pos p three_pos).le
  refine σ.base (Φ := fun i P => ∃ μ ≥ 1, ∃ R : Ray K c.G _ μ δ, σ.Narrow s R.prod ∧
    excess K (_ * μ) (Variety.tens (Variety.tens (c.pad (g t) J (Z m) ((n : ℝ) • H) i) (ι '' P)) R.prod) ∅ ≤ δ) fun P below _ =>
      (c.tendsto.frequently (Eventually.frequently ?_)).eventually
  have gr := (((graded_pad (thin m) (poly.natCast_smul n) (fills m).1 sub J).tens (c.graded_emb below)).tens mon.graded).mono (S' := (g t).box (4 * J)) le_rfl subset_rfl
    (by rw [add_zero]; exact ((g t).add_subset ..).trans ((g t).mono (by omega)))
  filter_upwards [rays, c.tendsto.eventually (σ.eventually_narrow mon q), c.eventually_excess_graded_le_standard wide f poly v big gr (by
    rw [add_zero, add_zero, ← Toric.points_add ((poly.natCast_smul n).add (thin m)) poly]
    exact fun _ i G => (i G).trans (by simpa [Rat.smul_def] using mul_le_of_le_one_left (pos G) (by simp [inv_le_one_iff₀]))) (half_pos p)]
    with j ⟨μ, l, R', tiny, few⟩ narrow le
  have same (A : Set c.G) : OpHom.id c.G '' A = A := image_id A
  obtain ⟨U, sub⟩ := (R j.n).exists_tens (K := K) R' (.id _) ι (by positivity) (by positivity) p fun a b u v i => by
    rw [same]; exact le_excess_tens c.tower a b u v i
  rw [same] at sub
  refine ⟨_, le_max_left .., U, narrow _ tiny 1 _ (by simpa), (excess_mono ?_ (tens_mono subset_rfl sub) subset_rfl).trans <|
    le_trans (by simpa only [empty_tens] using (excess_assoc (K := K) (F := c.G) _ _ _ ∅ ∅ ∅).ge) ((le (C * μ) R'.prod).trans (by linarith))⟩
  grw [← le_max_right, (g t).card, show 2 * (4 * J) + 1 ≤ 8 * (J + 1) by omega]; push_cast [mul_pow]; linarith

end Cover
end Grand.Variety

namespace Grand.Variety.Cover
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass _root_.Grand.Count Filter Topology
open QuaternionForms
open Volume (Exact IsUnits Sep counter ofMap)
open scoped Pointwise Volume
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {H : Count.Sizes k} {I E : Type} [Countable I] [AddCommGroup E] [Module ℚ E]
  {φ : Scaling k} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {u : E → I → InvertibleMatrixClass Ω} {d : ℕ} (U : IsUnits φ H 𝒰 u) (𝓢 : Stable φ H 𝒰 d)
  [HasPoints (Op k.lin) (Op Ω)] [Algebra ℚ (Op Ω)] (dim : 0 < d) (rays : H.HasRays)
  (cauchy : ∀ h ∈ H, ∀ ψ, h.matrixSizes.Agree (𝒰.toFilter ×ˢ 𝒰.toFilter) (u ψ ·.1) (u ψ ·.2))
local notation "K" => Op k.lin
include dim rays cauchy

theorem exists_covers {Q} (p : IsPolytope Q) (big : 0 < Volume.vol (U.numbers 𝓢) Q) (s : Finset E) :
    ∃ (E₀ : Type) (_ : AddCommGroup E₀) (_ : Module ℚ E₀) (f : E₀ →+ E) (X : Variety K E₀ d), ↑s ⊆ Set.range f ∧ X.numbers = (U.numbers 𝓢).comap f ∧
      ∃ _ : Consts (Op Ω) X.F, X.Covers 𝒰 fun ψ i => ofMap (u (f ψ) i).rep.1 := by
  classical
  obtain ⟨t, -, vertex⟩ := isPolytope_iff.1 p
  let f := Fintype.linearCombination ℚ (Subtype.val : ↥(s ∪ t) → E)
  have single i : f (Pi.single i 1) = i := by simp [f]
  have V : IsUnits φ H 𝒰 (u <| f ·) := ⟨fun m _ => U.bounded m _, fun m _ _ => by simpa only [map_add] using U.add m _ _,
    fun m _ t z => by simpa only [map_smul] using U.flow m _ t z⟩
  have vol {P} (p : IsPolytope P) : Volume.vol ((U.numbers 𝓢).comap f.toAddMonoidHom) P = Volume.vol (U.numbers 𝓢) fun G => P (G.comp f.toAddMonoidHom) := by
    simp [Volume.vol, Chow.map_of _ p.toric]
  obtain ⟨c, ⟨σ⟩⟩ := exists_sizes V 𝓢 dim rays (fun h m _ => cauchy h m _) (Y := (U.numbers 𝓢).comap f.toAddMonoidHom) fun {P W} p w => by
    obtain ⟨A, a, b⟩ := isPolytope_iff.1 p
    refine vol p ▸ U.hasMult 𝓢 (p.comp _) ?_
    rw [Toric.points_eq (s := A.image f) (Finset.forall_mem_image.2 fun ψ m G => a ψ m (G.comp f.toAddMonoidHom)) fun G => by simpa using b (G.comp f.toAddMonoidHom),
      Finset.coe_image, ← f.image_convexHull, ← Toric.points_eq a b]
    exact ⟨fun N M a h => w.1 N M a fun ψ m => h _ ⟨ψ, m, rfl⟩, Set.forall_mem_image.2 w.2⟩
  have poly : IsPolytope fun G : Val (↥(s ∪ t) → ℚ) => ∑ i, |G (Pi.single i 1)| := by fun_prop
  refine (σ.exists_covers poly (fun ψ => ⟨‖ψ‖ + 1, by positivity, fun G => ?_⟩) (vol poly ▸ big.trans_le (Volume.vol_mono _ p (poly.comp _) fun G => ?_))
    (u := fun ψ i => ofMap (u (f ψ) i).rep.1) fun ψ => ⟨_, V.agrees_rep ψ, rfl⟩).elim
    fun X e => ⟨_, _, _, f.toAddMonoidHom, X, fun ψ m => ⟨_, single ⟨ψ, Finset.mem_union_left _ m⟩⟩, e⟩
  · nth_rw 1 [← (Pi.basisFun ℚ _).sum_repr ψ, map_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    grw [Val.map_rat, le_abs_self (_ * G _), abs_mul, ← norm_le_pi_norm ψ i, ← Rat.norm_cast_real, Real.norm_eq_abs]; simp [add_mul]
  · obtain ⟨ψ, m, e⟩ := vertex G
    exact le_trans (by simp [← e, single, le_abs_self]) (Finset.single_le_sum (fun _ _ => abs_nonneg _) (Finset.mem_univ ⟨ψ, Finset.mem_union_right _ m⟩))

end Grand.Variety.Cover

namespace Grand
open GaussianFoundations GaussianFoundations.Galois Maass Filter Lower FarHeightComposite
open GaussianFoundations.Laurent (Op)
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n]

theorem Setting.exists_covers (𝓖 : Setting L n) (s : Finset (Exponent n)) : ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℚ E) (f : E →+ Exponent n)
    (X : Variety (Sht.Ground L n) E (2 * frank n)), ↑s ⊆ Set.range f ∧ X.numbers = 𝓖.numbers.comap f ∧
      ∃ _ : Variety.Consts (Op (Sht (matrices L) n)) X.F, X.Covers (hyperfilter ℕ) fun φ i => Volume.ofMap (𝓖.u (f φ) i).rep.1 :=
  let _ := Variety.algebraAlong ℚ (Variety.emb (Sht.Ground L n) (Op (Sht (matrices L) n)))
  Variety.Cover.exists_covers 𝓖.isUnits 𝓖.stable (by simp [NeZero.pos]) (𝓖.upLow_tame.hasRays (Volume.Exact.rich _) scales_heights fun _ h _ => h.grows)
    (forall_heights.2 fun s m ψ => s.agree_of_gap (ψ := fun _ => ψ) ((𝓖.agrees m ψ).comp (tendsto_fst.mono_right Nat.hyperfilter_le_atTop))
      ((𝓖.agrees m ψ).comp (tendsto_snd.mono_right Nat.hyperfilter_le_atTop))) (by unfold cube; fun_prop) (one_pos.trans_eq 𝓖.vol_cube.symm) s

end Grand
