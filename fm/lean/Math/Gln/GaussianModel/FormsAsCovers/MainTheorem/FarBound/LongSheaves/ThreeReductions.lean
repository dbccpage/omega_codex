import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Rounding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.UniformLayerThickness

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Filter Topology Finset Transport Transport.Frame
open Grand.Limit (Divisors IsConvex)
open scoped Grand.GradedComplexes

open Real FormsAsCovers.Shear Descent in
theorem stray_le_of_sec {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r}
    {R : Type} [Ring R] [BigLength R] {A : Language.Rich 𝔸} {σ : Stability (𝔸.Mod R)} {a g h k : G} {C κ ε z x X} (f : IsSharp A h C z σ) (κ0 : 0 < κ) (l : C * κ ≤ 1 / 12)
    (d : Dom A (κ • h) g) (b : σ.Between (-(2 * π / 3)) (π / 6) X) (e : sec x g X = 0) (p : 0 < ε) (L : Lens A σ (-(π / 4)) ε k) (m : Dom A ((2 * κ) • h) a) :
    L.w * stray (offSupport g x.1) (L.rows.obj X) a ≤ C * (cost r (2 * κ) * (2 + cost r 1) + cost r (3 * κ)) * size h X * ε := by
  have := pi_gt_three; have := f.one_le; have := cost_twist_constant_pos r (2 * κ)
  obtain ⟨u, i⟩ := (tri_cone (sec x g X)).desc (𝟙 _) (by rw [e, zero_comp])
  have k := le_of_abs_le (L.abs_rank_le (g := g) (x := x) (((f.turns (by positivity) m).between b).mono (by linarith) (by linarith)))
  grw [f.mass_tw m, f.mass_tw m, f.mass_tw (K := 3 * κ) ((m.add d).congr (by module) rfl), ← σ.rk_iso (twAdd (add_comm g a) X), (isSize_size h).le₃ (ext_cone _),
    size_tw f.ample.nef (d.of_le (y := 1) f.ample.nef (by nlinarith))] at k
  linarith [rk_retract (σ := σ) (θ := -(π / 4)) ((tw 𝔸 R a).map (toCone (sec x g X))) ((tw 𝔸 R a).map u) (by rw [← Functor.map_comp, i, CategoryTheory.Functor.map_id])]

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {h v G Z : Deg H} {E A : Y.Cx H} {σ : Stability (Y.Cx H)}
  {D : Set (P → ℝ)} {t : Test H} {a c m x δ : ℝ} {ω : ℝ → ℝ}

structure RoundableStability (h : Deg H) (C c δ : ℝ) (σ : Stability (Y.Cx H)) : Prop extends IsFrame (Y.all.rich H) h c σ where
  sharp : ∃ z, IsSharp (Y.all.rich H) h C z σ
  dies : ∀ ⦃D Z⦄ ⦃N : Y.Cx H⦄, AreSmall Y D (δ • h) → IsFine D h N → Z.1 ∈ D → KilledByEquation Z N
  round : ∀ ⦃γ D D' N A⦄ (t : Test H) ⦃r⦄, AreSmall Y D' (δ • h) → D ⊆ D' → IsNearlyRegularComplex (Y.all.rich H) (translatedDefects Y H γ D) ((1 - δ) • h) 0 N → IsPart σ N A →
    (∀ Z : Deg H, Z.1 ∈ D' \ D → KilledByEquation Z A) → IsThick A → 0 ≤ r → (∀ F, IsFine D' h F → Traces h c F A → |value t F| ≤ r) → |value t A| ≤ c * r

theorem Traces.mono {F c'} (k : Traces h c F E) (l : c ≤ c') : Traces h c' F E :=
  have := size_nonneg h E
  ⟨by grw [k.1, l], fun _ _ _ g i a b c e => have := thin_nonneg (injective Y H) h g E; have := i.1; (k.2 i a b c e).trans (by gcongr),
    fun _ _ _ _ _ i a b e => have := (loss_nonneg ..).trans (e default); have := i.1; (k.3 i a b e).trans (by gcongr), k.4⟩

variable (d) in
structure StabilityConstantsPrice where
  (C c δ : ℝ)
  one_le : 1 ≤ c
  pos : 0 < δ
  le : δ ≤ (100 * c)⁻¹
  big : C ∈ Set.Icc 1 c ∧ 2 * sumCost d C + 2 * C ^ 2 ≤ c
  lab ⦃P : Type⦄ [Divisors P] ⦃X : Summit.Model P d⦄ ⦃H : (convex P).Convex⦄ ⦃h⦄ : X.IsBig H → IsAmple (X.self.all.rich H) h → ∀ Y : X.Over, ∃ σ : Stability (Y.Cx H), RoundableStability h C c δ σ

variable (d) in
theorem price_nonempty_reductionData [NeZero d] : Nonempty (StabilityConstantsPrice d) := by
  obtain ⟨C, z, one, sum, all⟩ := exists_sharp d
  obtain ⟨κ0, κ1, κ2⟩ := tiny_spec (d := d) one
  obtain ⟨c₀, I, _, u, traces⟩ := exists_traces d 1 one sum all
  obtain ⟨c, l⟩ := ({C, c₀, cutCostErrorConstant d C, ∑ i, |u i|, 2 * sumCost d C + 2 * C ^ 2} : Finset ℝ).exists_le
  have c1 := one.trans (l C (by simp))
  obtain ⟨δ, δ0, δ1, δ2⟩ : ∃ δ > 0, δ ≤ (100 * c)⁻¹ ∧ δ ≤ tiny d C := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  refine ⟨C, c, δ, c1, δ0, δ1, ⟨⟨one, l _ (by simp)⟩, l _ (by simp)⟩, fun P _ X H h big am Y => ?_⟩
  obtain ⟨σ, f⟩ : ∃ σ : Stability (Y.Cx H), IsSharp (Y.all.rich H) h C z σ := all ⟨Y.all.rich H, ⟨Y.Cᵐᵒᵖ⟩⟩ _ am
  have small {D} (s : AreSmall Y D (δ • h)) : AreSmall Y D (tiny d C • h) := s.more f.ample.nef (by simp) κ0.le δ2
  have nef := (f.ample.smul κ0).nef
  refine ⟨σ, f.isFrame (moves Y H) (l _ (by simp)), ⟨z, f⟩, fun D Z N s n m => (killedByEquation_iff (s _ m).1).2 (f.kills (small s) n m), fun γ D D' N A t r s sub neat part dead thick r0 bound => ?_⟩
  have defect := isDefect_turned (γ := γ) (D := D) (small fun _ m => s _ (sub m)) nef
  have seen := (Seen.seen_of_isNearlyRegularComplex (σ := σ) (v := (2 * tiny d C) • h) defect nef nef neat (by
    convert (Y.all.rich H).nef.smul_mem (r := 1 - δ - (4 * d + 7) * tiny d C) (by linarith) f.ample.nef using 1; module)).made f defect κ0.le κ1 part.1
  obtain ⟨F, fine, chi⟩ := traces (γ := γ) big f (small s) (seen.elim fun x p => ⟨max x (C * (cost d (2 * tiny d C) * (2 + cost d 1) + cost d (3 * tiny d C)) * size h A), fun ε pos L => by
    rintro _ (rfl | ⟨g, m, rfl⟩) a i
    · exact (p ε pos L _ (.inl rfl) a i).trans (by gcongr; simp)
    by_cases old : g.1 ∈ D
    · exact (p ε pos L _ (.inr ⟨g, old, rfl⟩) a i).trans (by gcongr; simp)
    exact (stray_le_of_sec f κ0 κ1 ((small s).dom m) part.2 ((killedByEquation_iff (s _ m).1).1 (dead g ⟨m, old⟩)) pos L i).trans (by gcongr; simp)⟩) part.2 thick
  rw [value, chi, map_sum]
  grw [abs_sum_le_sum_abs, ← l (∑ i, |u i|) (by simp), sum_mul]
  exact sum_le_sum fun i _ => by
    rw [map_smul, smul_eq_mul, abs_mul]; exact mul_le_mul_of_nonneg_left (bound _ (by simpa using (fine i).1) ((fine i).2.mono (l _ (by simp)))) (abs_nonneg _)

structure HasModulus₂ (h v : Deg H) (ω : ℝ → ℝ) (m : ℝ) (E : Y.Cx H) : Prop where
  pos : 0 < m
  small : size h E ≤ m
  thin : ∀ θ ∈ Set.Ioc (0 : ℝ) 1, thin (injective Y H) h (θ • v) E ≤ m * ω θ

variable (X) in
def Caps (t : Test H) (D : Set (P → ℝ)) (h v : Deg H) (ω : ℝ → ℝ) (a : ℝ) (Q : ∀ ⦃Y : X.Over⦄, Y.Cx H → ℝ → Prop := fun _ _ _ => True) : Prop :=
  ∀ ⦃Y : X.Over⦄ ⦃E : Y.Cx H⦄ ⦃m⦄, IsFine D h E → HasModulus₂ h v ω m E → Q E m → |value t E| ≤ a * m

def next (d : ℕ) (ω : ℝ → ℝ) (θ : ℝ) : ℝ := |ω (2 * θ)| + 4 * (1 + cost d 1) * θ

theorem tendsto_next (lim : Tendsto ω (𝓝[>] 0) (𝓝 0)) : Tendsto (next d ω) (𝓝[>] 0) (𝓝 0) := by
  simpa using! (tendsto_stretch lim 1 two_pos).abs.add ((tendsto_id'.2 nhdsWithin_le_nhds).const_mul (4 * (1 + cost d 1)))

variable (X h v) in
structure IsUnder : Prop where
  ample : IsAmple (X.self.all.rich H) v
  le : IsConvex (h - v).1

theorem IsUnder.dom (u : IsUnder X h v) (x0 : 0 ≤ x) : Dom (X.self.all.rich H) (x • h) (x • v) := (Dom.of_nef (A := X.self.all.rich H) u.1.nef u.2).smul x0

variable (am : IsAmple (X.self.all.rich H) h)
include am

theorem thin_le_size (u : IsUnder X h v) (i : x ∈ Set.Icc 0 1) : thin (injective Y H) h (x • v) E ≤ (1 + cost d 1) * size h E := by
  have := cost_twist_constant_pos d 1; have := size_nonneg h E
  exact thin_le_of (by positivity) fun _ _ _ => loss_le_size (A := Y.all.rich H) am.nef ((u.dom i.1).of_le am.nef i.2) ..

theorem isUnder_smul (i : x ∈ Set.Ioc 0 1) : IsUnder X h (x • h) := ⟨am.smul i.1, (IsConvex.const_mul am.nef (sub_nonneg.2 i.2)).congr fun _ => by simp; ring⟩

theorem isUnder_self : IsUnder X h h := by simpa using isUnder_smul am ⟨one_pos, le_rfl⟩

theorem thinAt_le_size (i : x ∈ Set.Icc 0 1) : thinAt h x E ≤ (1 + cost d 1) * size h E := thin_le_size am (isUnder_self am) i

theorem Traces.thin_le {F} (k : Traces h c F E) (u : IsUnder X h v) (i : x ∈ Set.Ioc 0 2⁻¹) :
    Transport.thin (injective Y.flat H) h (x • v) F ≤ c * (Transport.thin (injective Y H) h ((2 * x) • v) E + 2 * x * size h E) := by
  obtain ⟨δ, δ0, nef⟩ := u.1
  have := i.1
  refine k.thin ⟨by positivity, by linarith [i.2]⟩ (mul_pos i.1 δ0) (u.1.smul i.1).nef ?_ (u.dom (by positivity))
  rw [show (2 * x) • v - (x • v + (x * δ) • (convex P).polar H) = x • (v - δ • (convex P).polar H) by module]
  exact (Y.all.rich H).nef.smul_mem i.1.le nef

theorem HasModulus₂.traces {F b} (f : HasModulus₂ h v ω m E) (k : Traces h c F A) (i : IsUnder X h v) (c0 : 0 < c) (b0 : 0 < b) (small : size h A ≤ b * size h E)
    (le : ∀ θ ∈ Set.Ioc (0 : ℝ) 1, Transport.thin (injective Y H) h (θ • v) A + θ * size h A ≤ b * (Transport.thin (injective Y H) h (θ • v) E + θ * size h E)) :
    HasModulus₂ h v (next d ω) (c * b * m) F := by
  have := f.pos; have := cost_twist_constant_pos d 1
  have first : size h F ≤ c * b * m := by grw [k.small, small, f.small, mul_assoc]
  refine ⟨by positivity, first, fun θ ⟨p, q⟩ => ?_⟩
  obtain l | l := le_total (2 * θ) 1
  · grw [k.thin_le am i ⟨p, by linarith⟩, le _ ⟨by positivity, l⟩, f.thin _ ⟨by positivity, l⟩, f.small, le_abs_self (ω _), next, ← sub_nonneg]
    ring_nf; positivity
  grw [thin_le_size am i ⟨p.le, q⟩, first, next, ← abs_nonneg (ω _), mul_comm]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

variable [NeZero d] (p : StabilityConstantsPrice d)

def StabilityConstantsPrice.w : ℝ := p.c * (2 * (145 * p.c ^ 2))

omit am [NeZero d] in
theorem StabilityConstantsPrice.one_le_w : 1 ≤ p.w := by have := p.one_le; unfold w; nlinarith

omit am [NeZero d] in
theorem StabilityConstantsPrice.small : p.δ ≤ (20 * p.c)⁻¹ ∧ p.δ ≤ 1 := by have := p.one_le; exact ⟨p.le.trans (by gcongr; norm_num), p.le.trans (inv_le_one_of_one_le₀ (by linarith))⟩

omit am [NeZero d] in
theorem share_gauge (u : IsUnder X h v) (s : IsShare σ E A h c x (Y.all.rich H)) (x0 : 0 ≤ x) (θ) (i : θ ∈ Set.Ioc (0 : ℝ) 1) :
    thin (injective Y H) h (θ • v) A + θ * size h A ≤ 2 * x * (thin (injective Y H) h (θ • v) E + θ * size h E) := by
  have t0 := thin_nonneg (injective Y H) h (θ • v) E; have := i.1; have := size_nonneg h E
  have : thin (injective Y H) h (θ • v) A ≤ x * (thin (injective Y H) h (θ • v) E + θ * size h E) :=
    thin_le_of (by positivity) fun z m n => by grw [s.3 z i.1.le i.2 (u.dom i.1.le), loss_le_thin m n]
  grw [this, s.2]; linarith [mul_nonneg x0 t0]

variable {p} {D' : Set (P → ℝ)}

theorem RoundableStability.share {r} (L : RoundableStability h p.C p.c p.δ σ) (s : AreSmall X.self D' (p.δ • h)) (sub : D ⊆ D') (fine : IsFine D h E) (k : IsShare σ E A h p.c x (Y.all.rich H)) (x0 : 0 ≤ x)
    (dead : ∀ Z : Deg H, Z.1 ∈ D' \ D → KilledByEquation Z A) (r0 : 0 ≤ r) (bound : ∀ F, IsFine D' h F → Traces h p.c F A → |value t F| ≤ r) : |value t A| ≤ p.c * r :=
  L.round t s sub (neat_translatedDefects_one₂ (fine.isNearlyRegularComplex_of_isFine (v := p.δ • h) (fun _ m => s _ (sub m)) (Dom.refl (A := Y.all.rich H) (am.smul p.pos).nef).congr)) k.1 dead
    ((isThick_iff (Y := Y) am).2 <| squeeze_zero' (.of_forall fun _ => thin_nonneg ..) (Eventually.mono (Ioc_mem_nhdsGT one_pos) fun _ m =>
      (le_add_of_nonneg_right (mul_nonneg m.1.le (size_nonneg h A))).trans (share_gauge (isUnder_self am) k x0 _ m))
        (by simpa using! ((fine.thick.tendsto (h := h) am.nef).add ((tendsto_id'.2 nhdsWithin_le_nhds).mul_const (size h E))).const_mul (2 * x))) r0 bound

omit am [NeZero d] in
theorem annihilates_of_mem_insert_diff (k : KilledByEquation G A) (Z : Deg H) (m : Z.1 ∈ insert G.1 D \ D) : KilledByEquation Z A := Subtype.ext (m.1.resolve_right m.2) ▸ k

theorem RoundableStability.caps {Q} (L : RoundableStability h p.C p.c p.δ σ) (s : AreSmall X.self D' (p.δ • h)) (sub : D ⊆ D') (fine : IsFine D h E) (firm : HasModulus₂ h v ω m E) (i : IsUnder X h v) (a0 : 0 ≤ a)
    (k : IsShare σ E A h p.c (145 * p.c ^ 2) (Y.all.rich H)) (dead : ∀ Z : Deg H, Z.1 ∈ D' \ D → KilledByEquation Z A) (caps : Caps X t D' h v (next d ω) a Q)
    (more : ∀ F, Traces h p.c F A → Q F (p.w * m)) : |value t A| ≤ p.c * (a * (p.w * m)) :=
  have := p.one_le; have := p.one_le_w; have := firm.pos; have := size_nonneg h E
  L.share am s sub fine k (by positivity) dead (by positivity) fun F f l =>
    caps f (firm.traces am l i (by positivity) (by positivity) (k.2.trans (by nlinarith)) (share_gauge i k (by positivity))) (more F l)

variable (p) (big : X.IsBig H) (s : AreSmall X.self D (p.δ • h)) (i : IsUnder X h v) (a0 : 0 ≤ a)
include big s i a0

theorem Caps.union {V : Deg H} (mem : V.1 ∈ D) (small : AreSmall X.self {G.1, Z.1} (p.δ • h)) (le : V.1 ≤ G + Z) (left : Caps X t (insert G.1 D) h v (next d ω) a)
    (right : Caps X t (insert Z.1 D) h v (next d ω) a) : Caps X t D h v ω (2 * p.c * p.w * a) := fun Y E m fine firm _ => by
  obtain ⟨σ, L⟩ := p.lab big am Y
  have := p.one_le; have := Real.two_le_pi; have g0 := (small _ (.inl rfl)).1; have z0 := (small _ (.inr rfl)).1; have dg := small.dom (.inl rfl); have dz := small.dom (.inr rfl)
  have less {x g} (k : Dom (Y.all.rich H) (x • h) g) (l : x ≤ 2 * p.δ := by linarith [p.pos]) : IsSmall h p.c (Y.all.rich H) g :=
    k.of_le am.nef (by grw [l, p.le]; field_simp; norm_num)
  obtain ⟨I, Q, k⟩ := L.exists_images (y := fun j => (Y.all.cox H).form (match j with | 0 => G | 1 => Z | _ => 0)) (d := fun | 0 => 0 | 1 => G | _ => G + Z) (k := 2)
    (by rintro (_ | _ | _) <;> simp) (fun a b l top => by
      have zero := less (Dom.zero (A := Y.all.rich H) dg.nef); have g := less dg; have z := less dz; have both := less (x := 2 * p.δ) ((dg.add dz).congr (e' := rfl))
      interval_cases b <;> interval_cases a <;> simpa) (L.narrow fine.regular)
  obtain ⟨T, tri, above, dead⟩ := k.quot 1 one_le_two
  have last := k.last (by simpa [prod_range_succ, ← (Y.all.cox H).form_add g0 z0] using (L.dies s fine mem).mono (g := G + Z) (s _ mem).1 le)
  obtain ⟨⟨_, f, e⟩, next, -⟩ := k.step 1 one_lt_two
  have := e.isIso_right.2 last
  grw [additive_value t tri, abs_add_le,
    L.caps am (Layers.small_insert s z0 dz) (Set.subset_insert ..) fine firm i a0 (k.image L.1 one_le_two) (annihilates_of_mem_insert_diff (Tests.Mods.kills_iso ((isFin _).ι.mapIso (asIso f).symm) next)) right (by simp),
    L.caps am (Layers.small_insert s g0 dg) (Set.subset_insert ..) fine firm i a0 (L.pieces (L.narrow fine.regular).mono tri (k.narrow 1 one_le_two).below.mono above).2
      (annihilates_of_mem_insert_diff (by simpa using dead)) left (by simp)]
  linarith

def StabilityConstantsPrice.e : ℝ := 4 * cost d 1 * p.c ^ 3

set_option maxHeartbeats 600000 in
theorem Caps.even {K : ℕ} (K0 : 0 < K) (pos : 0 ≤ G.1) (dom : Dom (X.self.all.rich H) (p.δ • h) (K • G)) (outer : Caps X t (insert (K • G).1 D) h v (next d ω) a)
    (inner : Caps X t D h v (next d ω) a fun _ E m => K * along h G E ≤ p.e * m) : Caps X t D h v ω (2 * p.c * p.w * a) := fun Y E m fine firm _ => by
  obtain ⟨σ, L⟩ := p.lab big am Y
  have c1 := p.one_le; have k1 := cost_one_le_constant d 1; have s0 := p.pos; have := size_nonneg h E; have := Real.two_le_pi; have := firm.pos
  have root (n : ℕ) : Dom (Y.all.rich H) ((n / K * p.δ) • h) (n • G) := (dom.smul (x := n / K) (by positivity)).congr (e' := by match_scalars; field_simp)
  have less {n : ℕ} (l : n ≤ K) : n / K * p.δ ≤ p.δ := mul_le_of_le_one_left s0.le (div_le_one_of_le₀ (mod_cast l) K.cast_nonneg)
  obtain ⟨I, Q, k⟩ := L.exists_images (y := fun _ => (Y.all.cox H).form G) (d := (· • G)) (k := K) (by simp [add_smul]) (fun a c l top => by
    rw [sub_eq_add_neg, ← sub_nsmul _ l]; exact (root _).of_le am.nef ((less (by omega)).trans p.small.1)) (L.narrow fine.regular)
  obtain ⟨j, l, best⟩ := exists_le_of_sum_le (nonempty_range_iff.2 K0.ne') (f := fun j => size h (Q j)) (g := fun _ => 2 * p.c ^ 2 * size h E / K)
    ((k.sum_size L.1 le_rfl).trans_eq (by simp; field_simp))
  rw [mem_range] at l
  obtain ⟨T, tri, above, dead⟩ := k.quot j l.le
  rw [prod_const, card_range, form_pow pos] at dead
  have image := k.image L.1 l.le
  have one := root 1
  rw [one_smul] at one
  have loss := k.loss_le L.1 am.nef l ⟨by positivity, (less K0).trans p.small.1⟩ (by simpa using! one)
  rw [show ((Y.all.cox H).form G).x = Y.all.of G 1 from ite_eq_left pos, Tests.Cox.form_g] at loss
  grw [additive_value t tri, abs_add_le, L.caps am s subset_rfl fine firm i a0 image (by simp) inner, L.caps am (Layers.small_insert s (nsmul_nonneg pos K) dom) (Set.subset_insert ..)
    fine firm i a0 (L.pieces (L.narrow fine.regular).mono tri (k.narrow j l.le).below.mono above).2 (annihilates_of_mem_insert_diff (KilledByEquation.mono dead (nsmul_nonneg pos j) (nsmul_le_nsmul_left pos l.le))) outer (by simp)]
  · linarith
  intro F f
  grw [along, f.terms ⟨by positivity, (less K0).trans p.small.2⟩ one (.one pos) fun _ => loss, L.mass_le, L.mass_le, best, image.2, p.small.2, firm.small]
  calc _ = (14 * cost d 1 * p.c ^ 5 + 870 * cost d 1 * p.c ^ 6 + 145 * 1 * p.c ^ 3) * m := by push_cast; field_simp; ring
    _ ≤ (14 * cost d 1 * p.c ^ 6 + 870 * cost d 1 * p.c ^ 6 + 276 * cost d 1 * p.c ^ 6) * m := by gcongr <;> norm_num
    _ = _ := by unfold StabilityConstantsPrice.e StabilityConstantsPrice.w; ring

omit am big s i a0 in
set_option maxHeartbeats 800000 in
theorem StabilityConstantsPrice.layers (lim : Tendsto ω (𝓝[>] 0) (𝓝 0)) : ∃ ϖ, Tendsto ϖ (𝓝[>] 0) (𝓝 0) ∧ ∀ ⦃h G : Deg H⦄ ⦃t D a⦄ ⦃k : ℕ⦄, X.IsBig H → IsAmple (X.self.all.rich H) h →
    AreSmall X.self D (p.δ • h) → (k • G).1 ∈ D → 0 < k → 0 ≤ a → Caps X t (insert G.1 D) h ((k : ℝ)⁻¹ • h) ϖ a → Caps X t D h h ω (5 * p.c ^ 4 * a) := by
  have c1 := p.one_le; have c0 := cost_twist_constant_pos d 1; have δ0 := p.pos
  choose θ mem low using fun q : ℕ => (Eventually.and (Ioc_mem_nhdsGT δ0)
    ((lim.add (tendsto_id'.2 nhdsWithin_le_nhds)).eventually_le_const (u := 2⁻¹ ^ q * 2⁻¹ ^ q) (by simp))).exists
  have above {x : ℝ} (l : 0 < x) (q : ℕ) : 0 ≤ 2⁻¹ ^ q + x / θ q := by have := (mem q).1; positivity
  refine ⟨next d fun x => (1 + cost d 1) * ⨅ q : ℕ, 2⁻¹ ^ q + x / θ q, tendsto_next ?_, fun h G t D a k big am small dead k0 a0 caps Y E m fine firm _ => ?_⟩
  · refine (Tendsto.const_mul _ (tendsto_order.2 ⟨fun _ l => eventually_mem_nhdsWithin.mono fun _ x => l.trans_le (le_ciInf (above x)), fun ε l => ?_⟩)).trans_eq (by rw [mul_zero])
    obtain ⟨q, l⟩ := exists_pow_lt_of_lt_one l (two_inv_lt_one (α := ℝ))
    filter_upwards [self_mem_nhdsWithin, (((tendsto_id'.2 nhdsWithin_le_nhds).div_const (θ q)).const_add (2⁻¹ ^ q)).eventually_lt_const (u := ε) (by simpa using l)] with x pos l
    exact (ciInf_le ⟨0, Set.forall_mem_range.2 (above pos)⟩ q).trans_lt l
  obtain ⟨σ, L⟩ := p.lab big am Y
  obtain ⟨z, f⟩ := L.sharp
  have m0 := firm.pos
  have pos : 0 ≤ G.1 := fun x => (nsmul_nonneg_iff k0.ne').1 ((small _ dead).1 x)
  have root {n : ℕ} (l : n ≤ k) : Dom (Y.all.rich H) (p.δ • h) (n • G) := Dom.of_le (x := n / k * p.δ) am.nef
    (((small.dom dead).smul (x := n / k) (by positivity)).congr (e' := by match_scalars; field_simp)) (mul_le_of_le_one_left δ0.le (div_le_one_of_le₀ (mod_cast l) k.cast_nonneg))
  obtain ⟨I, Q, i⟩ := L.exists_images (y := fun _ => (Y.all.cox H).form G) (d := (· • G)) (k := k) (by simp [add_smul]) (fun x y l top => by
    rw [sub_eq_add_neg, ← sub_nsmul _ l]; exact (root (by omega)).of_le am.nef p.small.1) (L.narrow fine.regular)
  have last := i.last (by rw [prod_const, card_range, form_pow pos]; exact L.dies small fine dead)
  have total := i.sum (additive_value t) le_rfl
  rw [(additive_value t).zero last, sub_zero] at total
  let g j (q : ℕ) := gauge h (θ q / k) (Q j) / 2⁻¹ ^ q
  have g0 j q : 0 ≤ g j q := div_nonneg (gauge_nonneg (div_nonneg (mem q).1.le k.cast_nonneg)) (by positivity)
  have sum q : ∑ j ∈ range k, g j q ≤ p.c * m * 2⁻¹ ^ q := by
    have := (mem q).1; have : 0 ≤ gauge h (θ q) E := gauge_nonneg this.le
    have thin : thinAt h (θ q) E ≤ _ := firm.thin _ ⟨(mem q).1, (mem q).2.trans p.small.2⟩
    grw [← sum_div, div_le_iff₀ (by positivity), sum_gauge_le f i last k0 (mem q).1 (by grw [p.big.1.2, (mem q).2, p.le]; field_simp; norm_num), p.big.2, Transport.gauge, thin,
      firm.small, mul_assoc (p.c * m), ← low q, id]
    linarith
  have geo := hasSum_geometric_two.mul_left (p.c * m)
  rw [one_div] at geo
  have fin j (l : j ∈ range k) : Summable (g j) := geo.summable.of_nonneg_of_le (g0 j) fun q => (single_le_sum (fun j _ => g0 j q) l).trans (sum q)
  have inv : (k : ℝ)⁻¹ ∈ Set.Ioc 0 1 := ⟨by positivity, inv_le_one_of_one_le₀ (mod_cast k0)⟩
  have each j (l : j ∈ range k) : |value t (Q j)| ≤ p.c * (a * (p.c * 1 * (size h (Q j) + m / k + ∑' q, g j q))) := by
    have := size_nonneg h (Q j); have : 0 ≤ ∑' q, g j q := tsum_nonneg (g0 j); have lt := mem_range.1 l; have : 0 < m / k := by positivity
    refine L.share am (Layers.small_insert small pos (by simpa using! root k0)) (Set.subset_insert ..) fine (i.cokernel L.1 lt) (by positivity) (annihilates_of_mem_insert_diff (i.step j lt).2.1) (by positivity)
      fun F fine traces => caps fine (HasModulus₂.traces (E := Q j) am ⟨by positivity, by linarith, fun x ⟨x0, x1⟩ => ?_⟩ traces (isUnder_smul am inv) (by positivity) one_pos (by simp) (by simp)) trivial
    rw [smul_smul, mul_comm x, ← mul_assoc, Real.mul_iInf_of_nonneg (by positivity), mul_comm _ (1 + cost d 1)]
    refine le_ciInf fun q => ?_
    obtain ⟨θ0, θ1⟩ := mem q
    rw [mul_assoc]
    obtain le | le := le_total x (θ q)
    · refine (thinAt_mono (Y := Y) (θ' := θ q / k) am.nef (by grw [le, inv_mul_eq_div])
        (le_add_of_nonneg_of_le (by positivity) ((div_le_self θ0.le (mod_cast k0)).trans (θ1.trans p.small.2))) _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      refine (le_add_of_nonneg_right (by positivity)).trans (((div_le_iff₀ (by positivity)).1 ((fin j l).le_tsum q fun _ _ => g0 ..)).trans ?_)
      exact mul_le_mul (by linarith) (le_add_of_nonneg_right (by positivity)) (by positivity) (by positivity)
    refine (thinAt_le_size am ⟨by positivity, (mul_le_of_le_one_left x0.le inv.2).trans x1⟩).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact le_trans (by linarith) (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_of_le (by positivity) ((one_le_div θ0).2 le)))
  grw [← total, abs_sum_le_sum_abs, sum_le_sum each]
  simp only [← mul_sum, sum_add_distrib]
  grw [i.sum_size L.1 le_rfl, hasSum_le sum (hasSum_sum fun j l => (fin j l).hasSum) geo, firm.small, sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left (show 1 + 2 * p.c ≤ 3 * p.c ^ 2 by nlinarith) (by positivity : 0 ≤ p.c ^ 2 * a * m)]

end FormsAsCovers.Summit.Far.Long
