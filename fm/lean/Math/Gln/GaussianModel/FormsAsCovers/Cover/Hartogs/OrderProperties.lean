import Gln.GaussianModel.FormsAsCovers.Cover.Hartogs.SquareOfCover

noncomputable section

namespace FormsAsCovers.Cover.Hartogs
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Filter Topology MeasureTheory Grand Grand.Place FormsAsCovers.Powers FormsAsCovers.Powers.Bands

section
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : GaussianFoundations.Flow} {c : GaussianFoundations.Curve L Z} {f : Formula c (Unit ⊕ Unit)} {D : Triple L Z} {δ ε : ℝ}

theorem nearIso_relSymm {Ω : Lin} [Ranked Ω] {A : Ω.Sub (Unit ⊕ Unit)} (h : NearIso A ε) : NearIso A.relSymm ε := by
  have a := rk_map_fst_add (R := A.relSymm); have b := rk_map_snd_add (R := A)
  simp only [NearIso, ← relImage_bot, ← relPreimage_bot, ← relImage_top, ← relPreimage_top, relImage_relSymm, relPreimage_relSymm] at *
  exact ⟨by linarith [h.1], h.2.symm⟩

abbrev inverse (f : Formula c (Unit ⊕ Unit)) : Formula c (Unit ⊕ Unit) := f.comap (.pair .snd .fst)

theorem has_mono (h : f.Has D δ) (l : δ ≤ ε) : f.Has D ε := Eventually.mono h fun _ h => ⟨h.1.mono l, h.2.1.mono l, h.2.2.mono l⟩

theorem has_inverse (h : f.Has D ε) : (inverse f).Has (-D) ε := Eventually.mono h fun y h => by
  rw [show (-D).slice y = -D.slice y by ext; simp [Triple.slice, Curve.Point.graph, add_comm],
    show (-D).flip.slice y = -D.flip.slice y by ext; simp [Triple.slice, Triple.flip, Flow.adj, Curve.Point.graph, add_comm]]
  exact ⟨nearIso_relSymm h.1, h.2.1.relSymm, h.2.2.relSymm⟩

theorem slice_vertical (X Y : L.Place → ℝ) (y : c.Point) : Triple.slice (0, X, Y) y = X ∧ (Triple.flip (0, X, Y)).slice y = Y := by
  constructor <;> ext <;> simp [Triple.slice, Triple.flip, Flow.adj, Curve.Point.graph]

theorem hasDiv_neutral {A : L.Sub (Unit ⊕ Unit)} (n : Neutral A) (p : 0 ≤ ε) : HasDiv 0 A ε := ⟨n.1, integrable_zero .., 0, 0, .zero, .zero, rfl, by
  rw [twist_eq .zero .zero, sub_self]; exact (add_le_add le_rfl ((Theta.twistHt_zero (L := Wide L) A).trans n.2).le).trans (by simpa)⟩

theorem nearIso_second (f : Formula c (Unit ⊕ Unit)) : ∀ᶠ y in c.generic, NearIso (f.first y) ε ↔ NearIso (f.second y) ε := by
  filter_upwards [f.exists_rk.choose_spec, (f.comap .inl).exists_rk.choose_spec, (f.comap .inr).exists_rk.choose_spec] with y a b c
  exact congr(1 - ε ≤ $(a.1.trans a.2.symm) ∧ $(b.1.trans b.2.symm) ≤ ε ∧ $(c.1.trans c.2.symm) ≤ ε)

def Divides (n : ℕ) (δ ε : ℝ) (f e g g' : Formula c (Unit ⊕ Unit)) : Prop := ∃ D X Y, e.Has D ε ∧ g.Has (0, X, 0) ε ∧ g'.Has (0, 0, Y) ε ∧ (∫ v, |X v|) ≤ δ ∧
  (∫ v, |Y v|) ≤ δ ∧ ∀ᶠ y in c.generic, (1 - ε ≤ rk (f.first y) ∧ rk ((f.first y).comap .inr) ≤ ε) ∧
    Vanishes (D.slice y + n • (X ⊓ 0)) (f.first y) ε ∧ Vanishes (D.flip.slice y + n • (Y ⊓ 0)) (f.second y) ε

theorem eventually_fraction (X : L.Place → ℝ) (p : 0 < δ) : ∀ᶠ m : ℕ in atTop, (∫ v, |((m : ℚ)⁻¹ • X) v|) ≤ δ ∧ ∀ {α : Type} (Y : α → ℝ), m • ((m : ℚ)⁻¹ • Y ⊓ 0) = Y ⊓ 0 := by
  filter_upwards [eventually_ne_atTop 0, (tendsto_const_div_atTop_nhds_zero_nat (∫ v, |X v|)).eventually_le_const p] with m n l
  exact ⟨by simpa [Rat.smul_def, integral_const_mul, div_eq_inv_mul] using l, fun _ => by ext; simp [Rat.smul_def, mul_min_of_nonneg, n]⟩

end

variable {L L' : Lin} [World L] [Arith L] [World L'] [Sheaves L'] [Places L'] {Z : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z} {R : Realisation N L'}
  {δ ε η : ℝ} {f g : Formula R.curve (Unit ⊕ Unit)} {D : Triple L' Z}

local notation "𝔽" => CoverField.of N

theorem exists_auto (h : f.Has D ε) : ∀ᶠ p in R.ext.copies, ∃ a : Auto (𝔽).Sq, dist (f.copy p) a.1.graph ≤ 5 * ε ∧ dist (f.copy p).relSymm a⁻¹.1.graph ≤ 5 * ε := by
  filter_upwards [f.tied.choose_spec.1.nearIso (Eventually.mono h fun _ => And.left)] with p n
  obtain ⟨a, -, -, l⟩ := Twisted.exists_extends (R := f.copy p) (k := ⊤) (Volume.Exact.hasProducts (𝔽).sqConsts le_top).rich trivial Set.countable_empty (by simp)
  exact (Completes.near ⟨a, rfl, l⟩ n).imp fun a h => ⟨h.2, Auto.graph_inv a ▸ (dist_comap_le ..).trans h.2⟩

def Passes (S : SquarePlaces N) (η ε : ℝ) : Prop := 10 * η ≤ ε ∧
  ∀ A (a : Auto (𝔽).Sq), (∀ h ∈ (𝔽).sqSizes, HasSize (h.emb A) (21 * η) (21 * η)) → dist A a.1.graph ≤ 21 * η → Low S A 0 ε

theorem exists_passes (S : SquarePlaces N) (pos : 0 < ε) : ∃ η : ℚ, (0 : ℝ) < η ∧ (η : ℝ) ≤ 1 ∧ Passes S η ε := by
  obtain ⟨δ, p, h⟩ := exists_low_of_size S pos
  obtain ⟨η, q, l⟩ := exists_rat_btwn (show 0 < min 1 (min (ε / 10) (δ / 21)) by positivity)
  obtain ⟨a, b, c⟩ : _ ∧ _ ∧ _ := by simpa only [lt_min_iff] using l
  exact ⟨η, q, a.le, by linarith, fun A a s d => h A (Volume.ofMap a.1) (fun b => (s _ (listed_mem b)).mono (by linarith) (by linarith)) (by rw [Volume.graph_ofMap]; linarith)⟩

theorem low_of_div (h : g.Has D η) : ∀ᶠ p in R.ext.copies, ∀ (S : SquarePlaces N) {A d d' δ ε}, Low S (Lin.Sub.relComp A (g.copy p).relSymm) d δ → Low S (g.copy p) d' ε →
    Low S A (d + d') (10 * η + (δ + ε)) := by
  filter_upwards [exists_auto h] with p ⟨a, l, l'⟩ S A d d' δ ε u v
  have e : A.relComp (a⁻¹ * a).1.graph = A := rel_ext (by simp)
  refine (u.relComp v).move (add_le_add ((congrArg (dist · _) e).ge.trans ?_) le_rfl) (by simp)
  grw [dist_comm, relComp_assoc, Auto.graph_mul, dist_relComp, dist_relComp, dist_self, l, l']; linarith

variable (rich : (consts R.curve).Rich)
include rich

theorem low_of_has (q : 0 < η) (l : η ≤ 1) (a : f.Has D (η * η / 2)) (b : g.Has D (η * η / 2)) :
    ∀ᶠ p in R.ext.copies, ∀ (S : SquarePlaces N) {d ε}, Passes S η ε → Low S (g.copy p) d ε → Low S (f.copy p) d (3 * ε) := by
  obtain ⟨_, t, t'⟩ := (f.relComp (inverse g)).tied
  have small := mul_le_of_le_one_left q.le l
  have zero {X} {A B : L'.Sub (Unit ⊕ Unit)} (a : HasDiv X A (η * η / 2)) (b : HasDiv X B (η * η / 2)) : ht (A.relComp B.relSymm) ≤ η * η :=
    HasDiv.ht_le (by simpa using a.relComp b.relSymm)
  filter_upwards [exists_auto a, exists_auto b, low_of_div b, t.tilt rich q l ((a.and b).mono fun _ h => zero h.1.2.1 h.2.2.1),
    t'.tilt rich q l ((a.and b).mono fun _ h => zero h.1.2.2 h.2.2.2)] with p ⟨u, x, _⟩ ⟨v, _, y⟩ div s s' S d ε pass low
  refine (div S (pass.2 _ (u * v⁻¹) ((𝔽).forall_sqSizes.2 ⟨(hasSize_tiltHt one_pos s).mono (by linarith) (by linarith),
    (hasSize_tiltHt one_pos s').mono (by linarith) (by linarith)⟩) ?_) low).mono (by linarith [pass.1]) (by simp)
  rw [Auto.graph_mul]; exact (dist_relComp ..).trans ((add_le_add x y).trans (by linarith))

variable {𝒞 : Set (Formula R.curve (Unit ⊕ Unit))} (count : 𝒞.Countable)
include count

theorem low_of_divides : ∀ᶠ p in R.ext.copies, ∀ S : SquarePlaces N, ∀ σ > 0, ∃ δ : ℚ, (0 : ℝ) < δ ∧ ∀ n, ∃ ε : ℚ, (0 : ℝ) < ε ∧ ∀ f ∈ 𝒞, ∀ e ∈ 𝒞, ∀ g ∈ 𝒞, ∀ g' ∈ 𝒞,
    Divides n δ ε f e g g' → ∀ {d a b}, Low S (e.copy p) d ε → Low S (g.copy p) a ε → Low S (g'.copy p) b ε → Low S (f.copy p) (n • (a ⊓ 0 + b ⊓ 0) + d) σ := by
  have pos (i : ℕ) := Nat.one_div_pos_of_nat (n := i) (α := ℝ)
  choose ε main range using fun n i j => ((eventually_hartogs rich n (pos i) (div_le_one_of_le₀ (by simp) (by positivity)) (pos j)).and (Ioo_mem_nhdsGT (pos j))).exists
  have key (n i j) (η : ℚ) (f e g g' : Formula R.curve _) : ∀ᶠ p in R.ext.copies, (0 : ℝ) < η ∧ (η : ℝ) ≤ 1 ∧ 10 * η ≤ ε n i j / 3 ∧ Divides n (1 / (i + 1) / 2) (η * η / 2) f e g g' →
      ∀ (S : SquarePlaces N) {d a b}, Margin S (1 / (i + 1)) (1 / (j + 1)) → Passes S η (ε n i j / 3) → Low S (e.copy p) d (η * η / 2) → Low S (g.copy p) a (η * η / 2) →
        Low S (g'.copy p) b (η * η / 2) → Low S (f.copy p) (n • (a ⊓ 0 + b ⊓ 0) + d) (5 * (1 / (j + 1))) := by
    refine eventually_imp_distrib_left.2 fun ⟨q, l, le, D, X, Y, he, hg, hg', sX, sY, van⟩ => ?_
    have small := mul_le_of_le_one_left q.le l; have θ0 : (0 : ℝ) ≤ η * η / 2 := by positivity
    have θ : (η * η / 2 : ℝ) ≤ ε n i j := by linarith
    obtain ⟨y, ⟨u, x, -⟩, ⟨v, -, x'⟩, iff⟩ := (hg.and (hg'.and (nearIso_second (ε := η * η / 2) g'))).exists
    simp only [slice_vertical] at x x'
    obtain ⟨F, hF⟩ := f.exists_matrix rich (van.mono fun _ => And.left)
    obtain ⟨G, hG⟩ := (inverse e).exists_matrix rich (Eventually.mono (has_inverse he) fun _ h => ⟨h.1.1, h.1.2.2⟩)
    filter_upwards [low_of_div he, low_of_has rich (f := .left _ (g.mem y).1.1 x.1) q l (.of_forall fun z => by
        simp only [slice_vertical]; exact ⟨u, x, hasDiv_neutral (z.neutral _) θ0⟩) hg,
      low_of_has rich (f := .right _ (g'.mem y).2.1 x'.1) q l ((nearIso_second (ε := η * η / 2) (.right _ (g'.mem y).2.1 x'.1)).mono fun z e => by
        simp only [slice_vertical]; exact ⟨e.2 (iff.1 v), hasDiv_neutral (z.neutral _) θ0, x'⟩) hg',
      main n i j (f.relComp (inverse e)) ⟨(g.mem y).1.1, u.mono θ, x.mono θ, sX⟩ ⟨(g'.mem y).2.1, (iff.1 v).mono θ, x'.mono θ, sY⟩ (by
        filter_upwards [van, he, hF, hG] with y v h ⟨⟨m, _, a⟩, _⟩ ⟨⟨m', _, b⟩, _⟩
        refine ⟨?_, (v.2.1.relComp h.2.1.relSymm).mono (by simp; rfl) (by linarith), (v.2.2.relComp h.2.2.relSymm).mono (by simp; rfl) (by linarith)⟩
        have d : dist ((f.relComp (inverse e)).first y) _ ≤ _ := (dist_relComp ..).trans (add_le_add a b)
        obtain ⟨r, z⟩ := isMatrix_iff_rk.1 (m.relComp m')
        constructor <;> linarith [abs_le.1 ((abs_rk_sub_le ..).trans d), abs_le.1 ((abs_rk_sub_le ..).trans ((dist_comap_le .inr ..).trans d))])]
      with p div left right h S d a b margin pass ld la lb
    exact (div S (h S (a ⊓ 0) (b ⊓ 0) margin inf_le_right inf_le_right ((left S pass (la.mono (by linarith) fun _ => le_rfl)).mono (by linarith) (by simp))
      ((right S pass (lb.mono (by linarith) fun _ => le_rfl)).mono (by linarith) (by simp))) ld).mono (by linarith [(range n i j).2]) fun _ => le_rfl
  have := count.to_subtype
  filter_upwards [eventually_countable_forall.2 fun x : (ℕ × ℕ × ℕ × ℚ) × 𝒞 × 𝒞 × 𝒞 × 𝒞 => key x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2]
    with p h S σ σ0
  obtain ⟨j, l⟩ := exists_nat_one_div_lt (show 0 < σ / 5 by positivity)
  obtain ⟨i, margin⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (eventually_margin S (pos j))).exists
  refine ⟨1 / (i + 1) / 2, by positivity, fun n => ?_⟩
  obtain ⟨η, q, one, pass⟩ := exists_passes S (div_pos (range n i j).1 three_pos)
  refine ⟨η * η / 2, ?_⟩
  push_cast
  exact ⟨by positivity, fun f a e b g c g' d div _ _ _ x y z =>
    (h ((n, i, j, η), ⟨f, a⟩, ⟨e, b⟩, ⟨g, c⟩, ⟨g', d⟩) ⟨q, one, pass.1, div⟩ S margin pass x y z).mono (by linarith) fun _ => le_rfl⟩

theorem most_of_inverse : ∀ᶠ p in R.ext.copies, ∀ S : SquarePlaces N, ∀ σ > 0, ∃ δ : ℚ, (0 : ℝ) < δ ∧ ∀ f ∈ 𝒞, ∀ g ∈ 𝒞, (∃ D, f.Has D δ ∧ g.Has (-D) δ) →
    ∀ {A d d'}, Low S A d δ → Low S (g.copy p) d' δ → exc (f.copy p) A ≤ δ → Most S.μ σ fun x => d x + d' x ≤ σ := by
  have := count.to_subtype
  filter_upwards [eventually_countable_forall.2 fun x : ℚ × 𝒞 × 𝒞 => eventually_imp_distrib_left.2
    fun (⟨q, l, _, a, b⟩ : (0 : ℝ) < x.1 ∧ (x.1 : ℝ) ≤ 1 ∧ ∃ D, x.2.1.1.Has D (x.1 * x.1 / 2) ∧ x.2.2.1.Has (-D) (x.1 * x.1 / 2)) =>
      (exists_auto a).and (low_of_has rich q l (has_inverse a) b)] with p h S σ σ0
  obtain ⟨ε, ε0, small⟩ := exists_pos_mul_lt (lt_min σ0 one_half_pos) 10
  obtain ⟨η, q, l, pass⟩ := exists_passes S ε0
  refine ⟨η * η / 2, ?_⟩
  push_cast
  refine ⟨by positivity, fun f m g n has A d d' u v le => ?_⟩
  obtain ⟨⟨a, x, y⟩, low⟩ := h (η, ⟨f, m⟩, ⟨g, n⟩) ⟨q, l, has⟩
  have := mul_le_of_le_one_left q.le l; have := pass.1
  obtain ⟨s, s'⟩ := lt_min_iff.1 small
  obtain ⟨b, near, most⟩ := u
  have first : Low S a.1.graph d ε := ⟨b, by
    rw [dist_eq_two_mul_excess, Lin.Map.rk_graph, IsMatrix.rk_eq (Laurent.Op.exists_graph.1 ⟨b, rfl⟩)]
    linarith [excess_triangle₄ a.1.graph (f.copy p) b.graph, excess_triangle₄ (f.copy p) A b.graph, excess_le_dist₂ A b.graph, (excess_le_dist₂ ..).trans ((dist_comm ..).trans_le x)],
    most.mono (by linarith) (.of_forall fun _ r => (QuaternionForms.rks_mono _ (by linarith)).trans (r.trans (by linarith)))⟩
  exact (first.of_inverse ((low S pass (v.mono (by linarith) fun _ => le_rfl)).move (ε := 4 * ε) (d' := d')
    (by rw [dist_comm, ← Auto.graph_inv]; exact (add_le_add y le_rfl).trans (by linarith)) (by simp)) (by linarith)).mono (by linarith) (.of_forall fun _ _ => by linarith)

omit rich count in
variable (𝒞) in
def Knows (p : Copy L' L) (S : SquarePlaces N) (D : Triple L' Z) (d : S.Index → ℝ) : Prop :=
  ∀ t : ℚ, ∀ ε > 0, ∃ g ∈ 𝒞, g.Has (t • D) ε ∧ Low S (g.copy p) (t • d) ε

theorem ae_nonneg : ∀ᶠ p in R.ext.copies, ∀ (S : SquarePlaces N) {D X Y d a b}, Knows 𝒞 p S D d → Knows 𝒞 p S (0, X, 0) a → Knows 𝒞 p S (0, 0, Y) b → 0 ≤ D.1 →
    X ⊓ 0 ≤ᵐ[volume] D.2.1 → Y ⊓ 0 ≤ᵐ[volume] D.2.2 → ∀ᵐ x ∂S.μ, min (a x) 0 + min (b x) 0 ≤ d x := by
  filter_upwards [low_of_divides rich count, most_of_inverse rich count] with p low most S D X Y d a b kD kX kY pos lX lY
  suffices ∀ k : ℕ, ∀ᵐ x ∂S.μ, min (a x) 0 + min (b x) 0 - d x ≤ 1 / (k + 1) from
    (ae_all_iff.2 this).mono fun x l => sub_nonpos.1 (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat l)
  refine fun k => ae_of_most fun σ σ0 => ?_
  obtain ⟨τ, τ0, most⟩ := most S _ (lt_min σ0 (Nat.one_div_pos_of_nat (n := k)))
  obtain ⟨δ, δ0, low⟩ := low S _ τ0
  obtain ⟨m, ⟨sX, eq⟩, sY, -⟩ := ((eventually_fraction X δ0).and (eventually_fraction Y δ0)).exists
  obtain ⟨ε, ε0, low⟩ := low m
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt (lt_min ε0 τ0) 2
  obtain ⟨s, s'⟩ := lt_min_iff.1 small
  obtain ⟨⟨f, mf, hf, -⟩, ⟨e, me, he, le⟩, i, mi, hi, li⟩ := And.intro (kD 1 η η0) (And.intro (kD 0 ε ε0) (kD (-1) τ τ0))
  obtain ⟨⟨g, mg, hg, lg⟩, g', mg', hg', lg'⟩ := And.intro (kX (m : ℚ)⁻¹ ε ε0) (kY (m : ℚ)⁻¹ ε ε0)
  simp only [one_smul, zero_smul, neg_smul, Prod.smul_mk, smul_zero] at hf he hi hg hg'
  refine (most f mf i mi ⟨D, has_mono hf (by linarith), hi⟩ (low f mf e me g mg g' mg' ⟨(0, 0, 0), _, _, he, hg, hg', sX, sY, Eventually.mono hf fun y h => ?_⟩ le lg lg') li
    ((excess_eq_zero₂.2 le_rfl).trans_le τ0.le)).mono (by simp) (.of_forall fun x l => le_trans (le_of_eq ?_) (l.trans (min_le_right ..)))
  · simp only [slice_vertical, zero_add, eq]
    exact ⟨⟨by linarith [h.1.1], by linarith [h.1.2.2]⟩,
      (hasDiv_vanishes h.2.1).mono (lX.mono fun v => le_add_of_nonneg_of_le (mul_nonneg (y.unit_nonneg v) (pos _))) (by linarith),
      (hasDiv_vanishes h.2.2).mono (lY.mono fun v => le_add_of_nonneg_of_le (mul_nonneg (y.unit_nonneg v) (mul_nonneg (inv_nonneg.2 (Z.exp_pos _).le) (pos _)))) (by linarith)⟩
  rw [nsmul_add, eq, eq]; simp [sub_eq_add_neg]

theorem most_member : ∀ᶠ p in R.ext.copies, ∀ S : SquarePlaces N, ∀ σ > 0, ∃ δ > 0, ∀ {X D D₁ D₂ a b d d₁ d₂}, Knows 𝒞 p S (0, X, 0) a → Knows 𝒞 p S (0, 0, X) b →
    Knows 𝒞 p S D d → Knows 𝒞 p S D₁ d₁ → Knows 𝒞 p S D₂ d₂ → Member R.curve X D D₁ D₂ δ → Most S.μ σ fun x => 0 ≤ a x → 0 ≤ b x → min (d₁ x) (d₂ x) ≤ d x + σ := by
  have := count.to_subtype
  let W (k : (Fin 5 → 𝒞) × ℕ × (Fin 3 → ℚ)) (f : Fin 3 → Formula R.curve (Unit ⊕ Unit)) := let (g, n, r) := k
    (∃ D, (f 0).Has D (r 0) ∧ (g 0).1.Has (-D) (r 0)) ∧ Divides n (r 1) (r 2) (f 1) (g 1) (g 3) (g 4) ∧ Divides n (r 1) (r 2) (f 2) (g 2) (g 3) (g 4) ∧
      ∀ᶠ p in R.ext.copies, exc ((f 0).copy p) (relAdd ((f 1).copy p) ((f 2).copy p)) ≤ r 0
  choose f has div₁ div₂ sum using fun k : {k // ∃ f, W k f} => k.2
  have all := count.union (Set.countable_range f.uncurry)
  filter_upwards [low_of_divides rich all, most_of_inverse rich all, eventually_countable_forall.2 sum] with p low most sum S σ σ0
  obtain ⟨τ, τ0, most⟩ := most S σ σ0
  refine ⟨τ, τ0, fun {X D D₁ D₂ a b d d₁ d₂} kX kY kD k₁ k₂ ⟨n, mem⟩ => ?_⟩
  obtain ⟨δ, δ0, low⟩ := low S _ (half_pos τ0)
  obtain ⟨m, small, eq⟩ := (eventually_fraction X δ0).exists
  obtain ⟨ε, ε0, low⟩ := low (n * m)
  obtain ⟨⟨e₁, m₁, h₁, l₁⟩, ⟨e₂, m₂, h₂, l₂⟩, i, mi, hi, li⟩ := And.intro (k₁ 1 ε ε0) (And.intro (k₂ 1 ε ε0) (kD (-1) τ τ0))
  obtain ⟨⟨g, mg, hg, lg⟩, g', mg', hg', lg'⟩ := And.intro (kX (m : ℚ)⁻¹ ε ε0) (kY (m : ℚ)⁻¹ ε ε0)
  simp only [one_smul, neg_smul, Prod.smul_mk, smul_zero] at h₁ h₂ hi hg hg' l₁ l₂ li
  obtain ⟨u, u₁, u₂, hu, o₁, o₂, near⟩ := mem ε ε0
  have div {u e : Formula R.curve _} {D} (h : e.Has D ε) (o : u.Over (D + n • (0, X ⊓ 0, X ⊓ 0)) ε) : Divides (n * m) δ ε u e g g' :=
    ⟨D, _, _, h, hg, hg', small, small, Eventually.mono o fun y h => by
      rw [mul_nsmul', eq]; exact ⟨h.1, by simpa [Triple.slice, Triple.flip, add_assoc] using h.2.imp Above.vanishes Above.vanishes⟩⟩
  let k : {k // ∃ f, W k f} := ⟨(![⟨i, mi⟩, ⟨e₁, m₁⟩, ⟨e₂, m₂⟩, ⟨g, mg⟩, ⟨g', mg'⟩], n * m, ![τ, δ, ε]), ![u, u₁, u₂], ⟨D, hu, hi⟩, div h₁ o₁, div h₂ o₂, by
    obtain ⟨r, a, b⟩ := u.excess_copy₂ (((u₁.comap (.pull (Sum.map id .inl))).inf (u₂.comap (.pull (Sum.map id .inr)))).map
      (.pair .fst (.pull (.inr ∘ .inl) + .pull (.inr ∘ .inr)) : Mat (Unit ⊕ Unit ⊕ Unit) _))
    obtain ⟨y, a, l⟩ := (a.and near).exists
    exact b.mono fun _ e => (e.trans a.1.symm).trans_le l⟩
  have mem (j) : f k j ∈ 𝒞 ∪ Set.range f.uncurry := .inr ⟨(k, j), rfl⟩
  have both := (low _ (mem 1) e₁ (.inl m₁) g (.inl mg) g' (.inl mg') (div₁ k) l₁ lg lg').relAdd (low _ (mem 2) e₂ (.inl m₂) g (.inl mg) g' (.inl mg') (div₂ k) l₂ lg lg')
  rw [add_halves] at both
  refine (most _ (mem 0) i (.inl mi) (has k) both li (sum k)).mono le_rfl (.of_forall fun x l p q => ?_)
  have zero {a : S.Index → ℝ} (p : 0 ≤ a x) : ((m : ℚ)⁻¹ • a ⊓ 0) x = 0 := min_eq_right (smul_nonneg (a := (m : ℚ)⁻¹) (by positivity) p)
  rw [Pi.inf_apply] at l
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, zero p, zero q, zero_add, smul_zero] at l; linarith

end FormsAsCovers.Cover.Hartogs
