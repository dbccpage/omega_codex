import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Lattice

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Boxes
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Diagonal.LatticeTranslates Submodule Topology
open Filter (atTop Tendsto)
open Bound.Flat (Values)
open Words (length Lat)

variable {K F P Q N J : Type} [OpField K] [OpField F] [Consts K F] {S : Surface K F P} [Divisors Q] {d : ℕ} {X : Model Q d} {V : Values} [AddCommGroup N] [Module V.R N]
  {D₀ : S.Offset} {f : P → ℝ} {T : Total N X V} {π : Link S X} {C : Cross S f} {a b κ A : Q → ℝ} {θ M : ℝ}

theorem Room.scale (h : Room b κ A) (cv : IsConvex a) {n : ℕ} (one : 1 ≤ n) : Room (a + n • b) (n • κ) A := by
  obtain ⟨⟨x, y⟩, apart, θ, θ0, first, last⟩ := h
  have n1 : (1 : ℝ) ≤ n := mod_cast one
  have rest := isConvex_add₂ (isConvex_add₂ (isConvex_smul cv _ (sub_nonneg.2 (min_le_right θ 1))) (isConvex_smul y (min θ 1 * (n - 1)) (mul_nonneg (by positivity) (sub_nonneg.2 n1))))
    (isConvex_nsmul (isConvex_smul (isConvex_add₂ x y) _ (sub_nonneg.2 (min_le_left θ 1))) n)
  refine ⟨⟨isConvex_add₂ cv (isConvex_nsmul x n), y⟩, funext fun p => ?_, min θ 1, by positivity, isConvex_congr (isConvex_add₂ rest (isConvex_nsmul first n)), isConvex_congr (isConvex_add₂ rest (isConvex_nsmul last n))⟩
  obtain ⟨e, l⟩ | ⟨e, l⟩ := min_eq_iff.1 (congrFun apart p)
  exacts [(min_eq_left (e.trans_le (nsmul_nonneg (e.ge.trans l) n))).trans e, by simpa [e] using l]

theorem Total.gap (first : IsConvex T.a ∧ 0 ≤ T.a) (cv : IsConvex a) (a0 : 0 ≤ a) (θ0 : 0 ≤ θ) (l : b ≤ θ • a) (size : T.ρ * X.vol (T.a + a) ≤ M) :
    length V (T.row (a + b)) (T.row a) ≤ .ofReal (((1 + θ) ^ d - 1) * M) := by
  have low := isConvex_add₂ first.1 cv; have top := isConvex_add₂ cv (isConvex_smul cv θ); have ρ0 := T.pos; have v0 := Free.vol_nonneg X low
  have one := sub_nonneg.2 (one_le_pow₀ (n := d) (le_add_of_nonneg_right θ0 : (1 : ℝ) ≤ _))
  refine ((length V).mono_left (spanned_mono (add_le_add le_rfl l))).trans (ENNReal.le_of_add_le_add_right ((T.size cv).trans_ne ENNReal.ofReal_ne_top) ?_)
  grw [(length V).add_of_le (spanned_mono (le_add_of_nonneg_right (smul_nonneg θ0 a0))) bot_le, T.size top, T.size cv, ← size, ← ENNReal.ofReal_add_le,
    Free.vol_mono X (isConvex_add₂ first.1 top) (isConvex_smul low (1 + θ)) ((le_add_of_nonneg_right (smul_nonneg θ0 first.2)).trans_eq (by module)), X.vol_smul low (by positivity)]
  exact le_of_eq (by congr 1; ring)

theorem exists_margin (d : ℕ) (M : ℝ) {ε : ℝ} (pos : 0 < ε) : ∃ θ > 0, ((1 + θ) ^ d - 1) * M ≤ ε := ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).and
  ((((by fun_prop : Continuous fun θ : ℝ => ((1 + θ) ^ d - 1) * M).tendsto' 0 0 (by simp)).eventually_le_const pos).filter_mono nhdsWithin_le_nhds)).exists

namespace BoxBlockData
variable (B : BoxBlockData J D₀ T π C)

def bot (j : J) : Submodule V.R N := T.row (B.a j - B.κ)
def top (j : J) : Submodule V.R N := T.span (B.Z j) (B.a j - B.b j) ⊔ B.bot j

theorem top_le (j) : B.top j ≤ T.row (B.a j) :=
  sup_le (T.span_le (B.sub j).1) (spanned_mono (sub_le_self _ ((B.room j).apart.ge.trans inf_le_right)))

variable (M) in
structure Bounded : Prop where
  first : IsConvex T.a ∧ 0 ≤ T.a
  le (j : J) : B.κ ≤ B.a j
  size (j : J) : T.ρ * X.vol (T.a + B.a j) ≤ M

variable {B}

theorem Bounded.gap (h : B.Bounded M) (θ0 : 0 ≤ θ) {j} (l : b ≤ θ • (B.a j - B.κ)) : length V (T.row (B.a j - B.κ + b)) (B.bot j) ≤ .ofReal (((1 + θ) ^ d - 1) * M) :=
  Total.gap h.first (B.room j).less (sub_nonneg.2 (h.le j)) θ0 l ((mul_le_mul_of_nonneg_left (Free.vol_mono X (isConvex_add₂ h.first.1 (B.room j).less) (isConvex_add₂ h.first.1 (B.room j).1.1)
    (add_le_add le_rfl (sub_le_self _ ((B.room j).apart.ge.trans inf_le_right)))) T.pos.le).trans (h.size j))

variable [Fintype J] [Nonempty J]

variable (B) in
theorem hi_lat : B.blocks.lat.hi = .pi .univ B.top ⊔ B.blocks.lat.lo := by
  rw [Blocks.hi_lat, Blocks.lo_lat, ← pi_sup]; exact congrArg _ (funext fun j => (B.hi_eq j).trans (by rw [top, sup_assoc _ (B.bot j), sup_of_le_right (a := B.bot j) (B.le_lo j)]))

theorem Bounded.kernel (h : B.Bounded M) (θ0 : 0 ≤ θ) {k : ℝ} (one : 1 ≤ k)
    (le : ∀ j p, 0 < B.κ p → B.g j p + π.pull B.G p ≤ B.a j p + k * (θ * (B.a j p - B.κ p)) ∧ k * B.κ p ≤ (B.m • π.pull (C.U ⊓ C.z)) p) :
    length V (.pi .univ B.top ⊓ B.blocks.lat.lo) (.pi .univ B.bot) ≤ Fintype.card J * .ofReal (((1 + θ) ^ d - 1) * M) := by
  have sub : .pi .univ B.top ⊓ B.blocks.lat.lo ≤ .pi .univ fun j => T.row (B.a j) ⊓ B.lo j := fun v m j i => ⟨B.top_le j (m.1 j i), m.2 j i⟩
  refine ((length V).mono_left sub).trans (((length V).pi ..).trans_le
    ((Finset.sum_le_card_nsmul _ _ _ fun j _ => ?_).trans_eq (nsmul_eq_mul ..)))
  have pos := smul_nonneg θ0 (sub_nonneg.2 (h.le j))
  grw [(length V).triangle _ (T.row (B.a j - B.κ + θ • (B.a j - B.κ))), h.gap θ0 le_rfl,
    B.kernel j (isConvex_smul (B.room j).less θ) pos (by rw [map_sub, map_nsmul, ← add_sub_assoc]; exact inf_le_narrow one pos (le j)), zero_add]

variable (B) in
theorem length_le (j) : length V (B.top j) (B.bot j) ≤ length V B.blocks.lat.hi B.blocks.lat.lo + length V (.pi .univ B.top ⊓ B.blocks.lat.lo) (.pi .univ B.bot) := by
  grw [hi_lat, Gauge.sup_self, ← Gauge.inf_right, ← (length V).anti_right (X := .pi .univ B.top) (inf_le_right (a := B.blocks.lat.lo)), Gauge.pi]
  exact Finset.single_le_sum_of_canonicallyOrdered (f := fun j => length V (B.top j) (B.bot j)) (Finset.mem_univ j)

end BoxBlockData

section
variable {I : Type*} {l : Filter I} {V : I → Values} {N : I → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module (V i).R (N i)] {T : ∀ i, Total (N i) X (V i)}

theorem BoxBlockData.tendsto_word {B : ∀ i, BoxBlockData J D₀ (T i) π C} (bounded : ∀ᶠ i in l, (B i).Bounded M) (j) (narrow : ∀ θ > (0 : ℝ), ∀ᶠ i in l, π.pull C.A ≤ θ • ((B i).a j - (B i).κ))
    {ψ : ∀ i, F →+* Module.End (V i).R (N i)} (moves : ∀ i c, ∀ x ∈ C.degrees.sec c, ∃ y ∈ C.degrees.sec c, ψ i x = (T i).w (π.j y)) {𝓐 : Subring F} (tame : C.degrees.IsTame 𝓐) :
    Tendsto (fun i => length _ (word (length _) (ψ i) 𝓐 ((B i).top j)) ((B i).top j)) l (𝓝 0) := ENNReal.tendsto_nhds_zero.2 fun ε pos => by
  obtain ⟨δ, -, δ0, less⟩ := ENNReal.lt_iff_exists_real_btwn.1 pos
  rw [ENNReal.ofReal_pos] at δ0
  obtain ⟨⟨η, η0, small⟩, θ, θ0, margin⟩ := And.intro (exists_pos_mul_lt (half_pos δ0) (|M| + δ / 2)) (exists_margin d M (half_pos δ0))
  obtain ⟨c, le⟩ := tame (1 + .ofReal η) (ENNReal.lt_add_right (by simp) (by simpa))
  filter_upwards [bounded, narrow (θ / (c + 1)) (by positivity)] with i h narrow
  have gap := (h.gap θ0.le (j := j) (b := c • π.pull C.A) ((nsmul_le_nsmul_left (((B i).room j).apart.ge.trans inf_le_left) c.le_succ).trans
    ((nsmul_le_nsmul_right narrow _).trans_eq (by match_scalars <;> field_simp)))).trans (ENNReal.ofReal_le_ofReal margin)
  have size : length _ ((B i).top j) ⊥ ≤ .ofReal |M| :=
    ((length _).mono_left ((B i).top_le j)).trans (((T i).size ((B i).room j).1.1).trans_le (ENNReal.ofReal_le_ofReal ((h.size j).trans (le_abs_self M))))
  have sub : times (ψ i) (C.degrees.sec c) ((B i).top j) ≤ (T i).row ((B i).a j - (B i).κ + c • π.pull C.A) ⊔ (B i).top j := iSup₂_le fun x m => by
    obtain ⟨y, m, e⟩ := moves i c x m
    replace m := map_nsmul π.pull c _ ▸ π.sec (nsmul_mem C.mem c) m
    rw [e, BoxBlockData.top, BoxBlockData.bot, Submodule.map_sup]
    exact sup_le (((T i).map_le m).trans (((T i).remove ((B i).sub j).2 c).trans (sup_le (le_sup_of_le_right le_sup_left) (le_sup_of_le_left ((T i).span_le ((B i).sub j).1)))))
      (le_sup_of_le_left ((T i).map_le m))
  have row := ((length _).triangle _ ((B i).top j) ⊥).trans (add_le_add (((length _).mono_left sub).trans ((Tiles.gauge_sup_le le_rfl).trans
    (((length _).anti_right le_sup_right).trans gap))) le_rfl)
  refine ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top ENNReal.ofReal_ne_top size) ?_
  rw [(length _).add_of_le le_word bot_le, word, Gauge.closure_left]
  refine (le (length _) (ψ i) _).trans ((mul_le_mul' le_rfl row).trans ?_)
  rw [one_add_mul, add_right_comm]
  refine add_le_add ?_ le_rfl
  grw [size, ← less, ← ENNReal.ofReal_add (by positivity) (abs_nonneg M), ← ENNReal.ofReal_mul η0.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end

variable (J D₀ π C) in
structure Design where
  (a g : J → Q → ℝ)
  (b β Λ κ : Q → ℝ)
  G : P → ℝ
  u : ℕ → J → ℝ
  c : ℝ
  first : IsConvex b ∧ 0 ≤ b
  rows (j : J) : IsConvex (a j) ∧ IsConvex (g j) ∧ 0 ≤ a j ∧ a j ≤ g j
  lines : IsConvex Λ
  fits {n : ℕ} : 1 ≤ n → ∀ j, D₀.Fits (fun D => X.vol (b + (g j + n • Λ) + π.pull D)) (u n j)
  flat : G ∈ C.flat
  room : Room β κ (π.pull C.A)
  poles : κ ≤ β ∧ ∃ t : ℕ, β ≤ Λ + π.pull G + t • π.pull C.A ∧ π.pull C.A ≤ t • (β - κ)
  tight (j : J) (p : Q) : 0 < κ p → g j p ≤ c * a j p ∧ Λ p + π.pull G p ≤ β p + c * (β p - κ p) ∧ κ p ≤ c * π.pull (C.U ⊓ C.z) p

namespace Design
variable (D : Design J D₀ π C)

abbrev plan (eq : T.a = D.b) {Z : J → _} {b : J → _} {n : ℕ} (sub : ∀ j, Z j ≤ T.row (b j) ∧ Room (D.a j + n • D.β - b j) (n • D.κ) (π.pull C.A)) (k : ℕ)
    (one : 1 ≤ n) : BoxBlockData J D₀ T π C :=
  ⟨(D.a · + n • D.β), (D.g · + n • D.Λ), b, Z, D.u n, n • D.κ, n • D.G, k * n, fun j => isConvex_add₂ (D.rows j).2.1 (isConvex_nsmul D.lines n), eq ▸ D.fits one, sub, nsmul_mem D.flat n,
    fun j => let ⟨t, l, _⟩ := D.poles.2; ⟨n * t, (add_le_add (D.rows j).2.2.2 (nsmul_le_nsmul_right l n)).trans_eq (by rw [map_nsmul]; module)⟩, fun j => D.room.scale (D.rows j).1 one⟩

theorem bounded {eq : T.a = D.b} {Z b n sub k one} (size : ∀ j, T.ρ * X.vol (T.a + (D.a j + n • D.β)) ≤ M) : (D.plan eq (Z := Z) (b := b) (n := n) sub k one).Bounded M :=
  ⟨eq ▸ D.first, fun j => le_add_of_nonneg_of_le (D.rows j).2.2.1 (nsmul_le_nsmul_right D.poles.1 n), size⟩

theorem eventually_narrow (j) (pos : 0 < θ) : ∀ᶠ n : ℕ in atTop, π.pull C.A ≤ θ • (D.a j + n • D.β - n • D.κ) := let ⟨t, _, l⟩ := D.poles.2
  (eventually_linear pos t).mono fun n big => l.trans fun p => by
    have := mul_le_mul_of_nonneg_right big (sub_nonneg.2 (D.poles.1 p)); have := mul_nonneg pos.le ((D.rows j).2.2.1 p)
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, nsmul_eq_mul _ (_ : ℝ), smul_eq_mul]; linarith

end Design

theorem Design.eventually_kernel (J : Type) [Fintype J] [Nonempty J] (c M : ℝ) {ε : ℝ} (pos : 0 < ε) : ∀ᶠ k : ℕ in atTop, ∀ ⦃f⦄ ⦃C : Cross S f⦄ (D : Design J D₀ π C), D.c = c →
    ∀ ⦃V : Values⦄ ⦃N : Type⦄ [AddCommGroup N] [Module V.R N] ⦃T : Total N X V⦄ ⦃eq Z b n sub one⦄, letI B := D.plan (T := T) eq (Z := Z) (b := b) (n := n) sub k one
      B.Bounded M → length V (.pi .univ B.top ⊓ B.blocks.lat.lo) (.pi .univ B.bot) ≤ .ofReal ε := by
  obtain ⟨θ, θ0, margin⟩ := exists_margin d M (ε := ε / Fintype.card J) (by positivity)
  obtain ⟨t, t1, big⟩ := ((Filter.eventually_ge_atTop 1).and (eventually_linear θ0 c)).exists
  filter_upwards [eventually_linear one_pos (t * c)] with k large f C D e V N _ _ T eq Z b n sub one h
  refine (h.kernel θ0.le (k := t) (mod_cast t1) fun j p on => ?_).trans (by
    grw [margin, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_div_cancel₀ _ (by positivity)])
  simp only [map_nsmul, Pi.smul_apply, Pi.add_apply, nsmul_eq_mul _ (_ : ℝ), Nat.cast_mul] at on ⊢
  obtain ⟨x, y, z⟩ := e ▸ D.tight j p (pos_of_mul_pos_right on (Nat.cast_nonneg n))
  have a0 : 0 ≤ D.a j p := (D.rows j).2.2.1 p; have b0 := sub_nonneg.2 (D.poles.1 p)
  have U0 : 0 ≤ π.pull (C.U ⊓ C.z) p := (map_zero π.pull).ge.trans (π.mono (le_inf C.U_nonneg C.z_nonneg)) p
  exact ⟨by linear_combination x + (n : ℝ) * y + a0 + (D.a j p + n * (D.β p - D.κ p) : ℝ) * big,
    by linear_combination (t * n : ℝ) * z + (n * π.pull (C.U ⊓ C.z) p : ℝ) * large⟩

end FormsAsCovers.Summit.Far.Boxes
