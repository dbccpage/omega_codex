import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Thickening.StableConstants
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Frame.KernelFormula
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.LongLineRows

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Subquotient₃
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Diagonal PartialClassEmbedding Pairing
open scoped ENNReal NNReal

variable {P P₀ I J ι K Ψ : Type} [Divisors P] [Divisors P₀] [Nonempty P₀] [Fintype ι] [DecidableEq ι] {d d₀ N o : ℕ} [NeZero d] {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀}
  {B : Diagonal.Base X} {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)} {β : Set (X.self.Fn →ₒ X.self.Fn)} {F₀ : Subring X.F} {κ : Diagonal.Kernel B wide β F₀} {H : P → ℝ} {l : Filter I}
  {t θ : ℝ} {𝓓 : Deep B H l} {H₀ : (convex P₀).Convex} [OpField K] [OpField Ψ] [Consts K Ψ] [Serves K Ψ] {Λ : Degrees K Ψ}
local notation "𝔤" => ParametrisedFamilies.gauge _

def Sheet.onCorner {A : Type} [AddCommGroup A] {𝒱 : FormsAsCovers.Bound.Flat.Values} [Module 𝒱.R A] {h} {π : Lined ι X₀ X} (M : Sheet A X h 𝒱) (k : π.lines.Fits H₀ h) (g a : Deg h) :
    Sheet A X₀ H₀ 𝒱 where
  u s := M.u (π.link.fn s)
  action := M.action.comp π.link.fn.toRingHom fun D => ⟨D ∘ π.fst, fun _ => π.link.mem⟩
  row b := M.row (k.up b + g + a)
  sends m := M.sends (by simpa only [Line.sectionsOfDegree, add_sub_add_right_eq_sub] using! π.toProduct.pull_mem k m g)

theorem x_poly {S : Pairing X} {D s} (m : s ∈ secs X D) : ∃ D, S.x s ∈ S.poly D D :=
  ⟨D ⊔ 0, AddSubmonoid.subset_closure ⟨s, sections_mono₂ le_sup_left m, 1, one_mem_secs_of_nonneg le_sup_right, by simp⟩⟩

variable (π : Lined ι X₀ X) {f : ScaledKernel κ t}

set_option maxHeartbeats 800000 in
theorem ContainsRowsAtPoints.exists_corner {p i Z M e} {x : J → Spot 𝓓 N o θ} (spots : ContainsRowsAtPoints f p x i Z M e) (on : p.RuleLiesOnSites (.range TestsBoundedBy.odd)) (δ : π.link.Lowering κ.S Λ)
    {μ : X₀.self.Fn →+* X₀.self.Fn} (flow : ∀ s, π.link.fn (μ s) = f.zone.hom (π.link.fn s)) {𝓐} (count : Set.Countable 𝓐) (poly : ∀ a ∈ 𝓐, ∃ D, a ∈ κ.S.poly D D)
    (sub : entries p ⊆ 𝓐) (k : π.lines.Fits H₀ (𝓓.h i)) (g c) : letI 𝓢 := f.scene (𝓓.A i)
    ∃ R : Sheet 𝓢.T.A X₀ H₀ (valuesOf 𝓢), (∀ a, kernel 𝓢 p ≤ (R.row a).hi) ∧ (∀ J, IsBlur π.link 𝓢 R μ J 𝓐) ∧ (∀ ⦃x y⦄ (a : x ⟶ y), R.rank a = (M.onCorner k g c).rank a) ∧
      ∀ j a, (k.up a + g + c).1 = (x j).s + (x j).c i → ∀ D' ∈ (x j).degrees t, ∀ D ≤ D', letI Y b := Z b ((o : ℝ) • (𝓓.E i).1 + (x j).c i)
        (closedRow 𝓢 D (Y true) ≤ (R.row a).hi ∧ kernel 𝓢 p ⊔ closedRow 𝓢 D (Y false) ≤ (R.row a).lo) ∧
          𝓢.G (R.row a).hi (closedRow 𝓢 D (Y true) ⊔ (R.row a).lo) ≤ e + 𝓢.G (𝓢.row D' (Y true)) (𝓢.row D (Y true)) ∧
          𝓢.G (R.row a).lo (kernel 𝓢 p ⊔ closedRow 𝓢 D (Y false)) ≤ e + 𝓢.G (𝓢.row D' (Y false)) (𝓢.row D (Y false)) := by
  let 𝓢 := f.scene (𝓓.A i); let W := 𝓢.T.whole p.ker
  have stable {U} (h : f.Holds (A := 𝓓.A i) (p := p) U) : IsStable π.link 𝓢 𝓐 (U.comap W.mkQ) := fun a comm _ m =>
    h _ (π.link.mem (emb_const_mem_secs a le_rfl)) (𝓢.T.whole_keeps fun u m => by
      rw [Submodule.mem_comap, Rule.mem_ker]
      change _ • cst κ.S π.link a • u ∈ _
      rw [smul_smul, ← (comm _ (sub (.inl rfl))).eq, mul_smul]
      exact map_ideal (x_ring convex_zero (π.link.mem (emb_const_mem_secs a le_rfl))) (fun b m => comm b (sub (.inr m))) ⟨_, Rule.mem_ker.1 m, rfl⟩) m
  obtain ⟨R, blur, ranks, rows⟩ := exists_isBlur (𝓢 := 𝓢) (μ := μ) δ (M.onCorner k g c) W.mkQ_surjective count poly
    (fun D s m => flow s ▸ ⟨x_poly (f.zone_mem (π.link.mem m)), (f.act_mk on (π.link.mem m) · |>.symm.trans congr($spots.act _ _).symm)⟩) fun a => by
      obtain ⟨_, L, O, F, rfl, last⟩ := spots.form
      have holds := ScaledKernel.holds_sub on (L := L) spots.act fun j => ⟨_, .iSup fun _ => ScaledKernel.holds_row _ _, last j⟩
      exact ⟨stable (holds _ _ _), stable (holds _ _ _)⟩
  refine ⟨R, fun a => by rw [(rows a).1]; exact (Gauge.closure_mono 𝓢.G (Submodule.le_comap_mkQ W ((M.onCorner k g c).row a).hi)).trans_eq (by simp only [Gauge.closure, length_eq]; rfl),
    blur, ranks, fun j a eq D' mem D le => ?_⟩
  have key {Y U} (h : f.row (𝓓.A i) p D' Y ≤ U ∧ 𝔤 U (f.row _ p D' Y) ≤ e) : letI V := (Words.length (valuesOf 𝓢)).closure (U.comap W.mkQ)
      kernel 𝓢 p ⊔ closedRow 𝓢 D Y ≤ V ∧ 𝓢.G V (kernel 𝓢 p ⊔ closedRow 𝓢 D Y) ≤ e + 𝓢.G (𝓢.row D' Y) (𝓢.row D Y) := by
    rw [show (Words.length (valuesOf 𝓢)).closure (U.comap W.mkQ) = 𝓢.G.closure _ by simp only [Gauge.closure, length_eq]; rfl]
    refine ⟨sup_le (Gauge.closure_mono _ (Submodule.le_comap_mkQ ..)) (Gauge.closure_mono _ (Submodule.map_le_iff_le_comap.1 ((f.row_mono le le_rfl).trans h.1))), ?_⟩
    rw [Gauge.closure_left]
    refine (Gauge.triangle ..).trans (add_le_add ((Gauge.comap_le ..).trans h.2) ?_)
    rw [ScaledKernel.row, Submodule.comap_map_mkQ]
    exact (Gauge.sup_sup ..).trans (by rw [Gauge.closure_right, Gauge.closure_right, Gauge.self, zero_add])
  have hi := key (spots.row true j _ eq D' mem); have lo := key (spots.row false j _ eq D' mem)
  rw [(rows a).1, (rows a).2]
  exact ⟨⟨le_sup_right.trans hi.1, lo.1⟩, (Gauge.anti_right _ (sup_le (le_sup_of_le_right (le_sup_left.trans lo.1)) le_sup_left)).trans hi.2, lo.2⟩

theorem tendsto_full {S : Pairing X} {c} {𝓢 : I → S.Scene (B := B) c} {Y A} (free : S.IsFree) (deep : Pairing.IsDeep (𝓢 := 𝓢) l Y) (cv : IsConvex (π.up A 1)) (full : π.IsFull S A) :
    Tendsto (fun i => (𝓢 i).G ((𝓢 i).row (π.up A 1) (Y i)) ((𝓢 i).row (A ∘ π.fst) (Y i))) l (𝓝 0) := ENNReal.tendsto_nhds_zero.2 fun ε pos => by
  filter_upwards [Below.iff.1 (deep.below free cv) ε pos, deep.finite free cv] with i upper fin
  have le : (𝓢 i).row (A ∘ π.fst) (Y i) ≤ (𝓢 i).row (π.up A 1) (Y i) := Product.prod_mono _ (lat_mono (le_add_of_nonneg_right fun _ => by dsimp; positivity)) le_rfl
  refine ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top fin (Gauge.mono_left _ le)) ?_
  grw [Gauge.add_of_le _ le bot_le, upper, full 1 zero_le_one, ← full 0 le_rfl, π.up_zero, Rk_gen, (𝓢 i).le_row _ (deep.full i), add_comm]

variable (B H) in
structure IsMiddle (A g : P₀ → ℝ) (c : ℕ) : Prop where
  large : IsLarge A
  convex : IsConvex A ∧ IsConvex g
  near : ∃ r ≥ (0 : ℝ), |H - A ∘ π.fst| ≤ π.up 0 r
  ends : π.up 0 1 ∈ B.cone
  le : A ∘ π.fst ≤ (c : ℝ) • H ∧ g ∘ π.fst ≤ (c : ℝ) • H ∧ IsConvex ((c : ℝ) • H - g ∘ π.fst)

theorem IsMiddle.exists_spot {A g c} (m : IsMiddle B H π A g c) (cv : IsConvex H) (large : IsLarge H) (small : θ ∈ Set.Ioc 0 1) {j b : ℕ} (one : 1 ≤ b)
    (far : c * (o + b + j) + b ≤ N) (F : I → P → ℝ) (base : ∀ i, F i ∈ B.cone ∧ (N : ℝ) • (𝓓.E i).1 - F i ∈ B.cone ∧ F i ≤ (N : ℝ) • (𝓓.E i).1) :
    ∃ x : Spot 𝓓 N o θ, x.s = (j : ℝ) • g ∘ π.fst + (b : ℝ) • H ∧ x.c = F ∧
      ∀ᶠ t : ℝ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) 1, π.up (t • ((o + b : ℝ) • A + (j : ℝ) • g) + s • majorant) 1 ∈ x.degrees t := by
  obtain ⟨r, r0, near⟩ := m.near
  obtain ⟨θ0, θ1⟩ := small
  have H0 := large.nonneg; have A0 := m.large.nonneg; rify at far one
  have j0 := j.cast_nonneg (α := ℝ); have o0 := o.cast_nonneg (α := ℝ); have c0 := c.cast_nonneg (α := ℝ); have ob : 0 ≤ (o + b : ℝ) := by positivity
  have rest : (0 : ℝ) ≤ N - b - c * j := by linarith [mul_nonneg c0 ob]
  have less : 0 ≤ o + b - θ := by linarith
  replace near p := abs_le.1 (near p)
  simp only [Lined.up, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, Function.comp_apply, smul_eq_mul, zero_add] at near
  refine ⟨⟨_, ((o + b - θ) • A + (j : ℝ) • g) ∘ π.fst, F, ⟨((π.link.convex m.convex.2).const_mul j0).add (cv.const_mul b.cast_nonneg),
    ((m.le.2.2.const_mul j0).add (cv.const_mul rest)).congr fun _ => by dsimp; ring⟩, base, π.link.convex ((m.convex.1.const_mul less).add (m.convex.2.const_mul j0)),
    ⟨_, B.cone.smul_mem (mul_nonneg ob r0) m.ends⟩, fun p => ?_, fun p => ?_, fun p => ?_⟩, rfl, rfl, ?_⟩
  · have : 0 ≤ θ * r * ∑ i, |π.υ i p| := by positivity
    dsimp [Lined.up]; linarith [mul_le_mul_of_nonneg_left (near p).2 less]
  · have u := mul_le_mul_of_nonneg_left (m.le.1 p) ob; have v := mul_le_mul_of_nonneg_left (m.le.2.1 p) j0
    dsimp at u v ⊢; linarith [mul_le_mul_of_nonneg_right far (H0 p), mul_nonneg θ0.le (A0 (π.fst p)), mul_nonneg (add_nonneg ob zero_le_one) (H0 p)]
  · have v := mul_le_mul_of_nonneg_left (m.le.2.1 p) j0
    dsimp at v ⊢; linarith [mul_nonneg rest (H0 p)]
  filter_upwards [eventually_ge_atTop 0, (tendsto_id.atTop_mul_const θ0).eventually ((m.large.eventually_le X₀.isConvex_first).and
    (large.eventually_le (D := majorant) (by simpa using convex_majorant (P := P) 1)))] with t t0 ⟨first, major⟩ s ⟨s0, s1⟩
  refine ⟨fun p => ?_, fun p => ?_⟩
  · have := first (π.fst p)
    dsimp [Lined.up] at this ⊢; linarith [π.first p, mul_nonneg s0 (majorant_pos (π.fst p)).le]
  have := major p
  dsimp [Lined.up] at this ⊢; linarith [π.major p, mul_le_mul_of_nonneg_right s1 (majorant_pos (π.fst p)).le, mul_le_mul_of_nonneg_left (near p).1 (mul_nonneg t0 ob)]

end FormsAsCovers.Summit.Far.Subquotient₃
