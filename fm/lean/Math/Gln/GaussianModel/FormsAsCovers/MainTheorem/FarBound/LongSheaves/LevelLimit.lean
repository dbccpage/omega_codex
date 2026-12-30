import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.ThreeReductions
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.GoodPrime.ModulusBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Walls.Defs

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open Filter Topology Set Transport
open Grand.Limit (Divisors IsConvex)

variable {P I : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {E : Y.Cx H} {l : Filter I} {ω : ℝ → ℝ} {a c m x ε R : ℝ}

section
variable {h v w : Deg H} {t : Test H} {D D' : Set (P → ℝ)}

def coarse (d : ℕ) (R : ℝ) (ω : ℝ → ℝ) (θ : ℝ) : ℝ := (1 + cost d 1) * (|ω (R * θ)| + R * θ)

theorem tendsto_coarse (lim : Tendsto ω (𝓝[>] 0) (𝓝 0)) (R0 : 0 < R) : Tendsto (coarse d R ω) (𝓝[>] 0) (𝓝 0) :=
  tendsto_stretch (ω := fun θ => |ω θ| + θ) (by simpa using lim.abs.add (tendsto_id'.2 nhdsWithin_le_nhds)) _ R0

theorem HasModulus₂.mono {ϖ} (f : HasModulus₂ h v ω m E) (le : ∀ θ ∈ Ioc 0 1, ω θ ≤ ϖ θ) : HasModulus₂ h v ϖ m E :=
  ⟨f.1, f.2, fun θ i => (f.3 θ i).trans (mul_le_mul_of_nonneg_left (le θ i) f.1.le)⟩

theorem HasModulus₂.hasModulus (f : HasModulus₂ h v ω m E) (am : IsAmple (X.self.all.rich H) h) (u : IsUnder X h v) (R0 : 0 < R) (big : IsConvex (R • v - h).1) :
    HasModulus h (coarse d R ω) m E := by
  have := f.pos; have := cost_twist_constant_pos d 1
  refine ⟨f.small, fun θ ⟨p, q⟩ => ?_⟩
  obtain l | l := le_total (R * θ) 1
  · have rest : IsConvex ((R * θ) • v - θ • h).1 := (big.const_mul p.le).congr fun _ => by simp; ring
    grw [thinAt, thin_le_thin (Y := Y) am.nef rest (((u.dom (by positivity)).of_le am.nef l).trans (.of_nef rest (by simpa using (am.smul p).nef))), f.thin _ ⟨by positivity, l⟩,
      coarse, ← le_abs_self, ← sub_nonneg]
    ring_nf; positivity
  grw [thinAt_le_size am ⟨p.le, q⟩, f.small, coarse, ← abs_nonneg, ← l]; linarith

theorem Caps.mono {Q} (k : Caps X t D h v ω a Q) (sub : D ⊆ D') (le : a ≤ c) : Caps X t D' h v ω c Q :=
  fun _ _ _ f m q => (k (f.fewer sub) m q).trans (mul_le_mul_of_nonneg_right le m.pos.le)

end

theorem caps_of_deep {t D} {h v : I → Deg H} (k : Deep X l (H := fun _ => H) t D h a) (a0 : 0 < a) (lim : Tendsto ω (𝓝[>] 0) (𝓝 0)) (R0 : 0 < R)
    (big : ∀ i, IsAmple (X.self.all.rich H) (h i) ∧ IsUnder X (h i) (v i) ∧ IsConvex (R • v i - h i).1) : ∀ᶠ i in l, Caps X (t i) (D i) (h i) (v i) ω (3 * a) := by
  obtain ⟨θ, θ0, le⟩ := (eventually_mem_nhdsWithin.and ((k (ω := fun θ => coarse d R ω θ + θ) (by simpa using (tendsto_coarse lim R0).add (tendsto_id'.2 nhdsWithin_le_nhds))
    (min a 1) (by positivity)).le (by positivity))).exists
  refine le.mono fun i le Y E m fine f _ => (le fine f.small fun y l => ?_).trans (mul_le_mul_of_nonneg_right (by grind) f.pos.le)
  have y0 := lt_of_lt_of_le θ0 l.1
  grw [Transport.gauge, (f.hasModulus (big i).1 (big i).2.1 R0 (big i).2.2).thin y ⟨y0, l.2.trans (min_le_right ..)⟩, f.small]; linarith

theorem deep_of_caps [l.IsCountablyGenerated] {t D} {h : I → Deg H} (nef : ∀ i, IsConvex (h i).1) (a0 : 0 < a)
    (k : ∀ ω, Tendsto ω (𝓝[>] 0) (𝓝 0) → ∀ᶠ i in l, Caps X (t i) (D i) (h i) (h i) ω a) : Deep X l (H := fun _ => H) t D h a :=
  Prime.deep_of_modulus (.of_forall nef) a0.le fun ω lim ε ε0 => (k (fun θ => a / ε * |ω θ|) (by simpa using lim.abs.const_mul (a / ε))).mono fun i caps Y E m fine thick => by
    refine le_of_forall_pos_le_add fun r r0 => ?_
    have s0 := size_nonneg (h i) E; have m0 := s0.trans thick.size
    refine (caps (m := size (h i) E + (ε * m + r) / a) fine ⟨by positivity, le_add_of_nonneg_right (by positivity), fun θ l => (thick.thin θ l).trans ?_⟩ trivial).trans_eq
      (by field_simp; ring)
    grw [← s0, ← r0]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) m0).trans_eq (by field_simp; ring)

variable {t : ℕ → I → Test H} {D D' : ℕ → I → Set (P → ℝ)} {h v h' v' G Z : ℕ → I → Deg H}

variable (X l t D h v) in
def IsEventuallyBounded (a : ℝ) (Q : ℕ → I → ∀ ⦃Y : X.Over⦄, Y.Cx H → ℝ → Prop := fun _ _ _ _ _ => True) : Prop :=
  ∀ ω, Tendsto ω (𝓝[>] 0) (𝓝 0) → ∀ᶠ r in atTop, ∀ᶠ i in l, Caps X (t r i) (D r i) (h r i) (v r i) ω a (Q r i)

theorem IsEventuallyBounded.mono {Q} (k : IsEventuallyBounded X l t D h v a Q) (sub : D ≤ D') (le : a ≤ c) : IsEventuallyBounded X l t D' h v c Q :=
  fun ω lim => (k ω lim).mono fun r k => k.mono fun i k => k.mono (sub r i) le

variable (X l t D h v h' v') in
def Improves (c ε : ℝ) : Prop := ∀ ω, Tendsto ω (𝓝[>] 0) (𝓝 0) → ∃ ω' : ℝ → ℝ, Tendsto ω' (𝓝[>] 0) (𝓝 0) ∧ ∀ᶠ r in atTop, ∀ η > 0, ∃ ϖ, Tendsto ϖ (𝓝[>] 0) (𝓝 0) ∧
  ∀ᶠ i in l, ∀ ⦃Y : X.Over⦄ ⦃E : Y.Cx H⦄ ⦃m b⦄, 0 ≤ b → IsFine (D r i) (h r i) E → HasModulus₂ (h r i) (v r i) ω m E →
    (∀ ⦃Y' : X.Over⦄ ⦃F : Y'.Cx H⦄, IsFine (D r i) (h' r i) F → HasModulus₂ (h' r i) (v' r i) (ω' · + η) (c * m) F → HasModulus₂ (h' r i) (v' r i) ϖ (c * m) F → |value (t r i) F| ≤ b) →
      |value (t r i) E| ≤ c * b + ε * m

theorem exists_uniform {ϖ : ℕ → ℝ → ℝ} (lim : ∀ r, Tendsto (ϖ r) (𝓝[>] 0) (𝓝 0)) : ∃ ω : ℝ → ℝ, Tendsto ω (𝓝[>] 0) (𝓝 0) ∧ ∀ (r : ℕ) θ, min (1 / (r + 1 : ℝ)) (ϖ r θ) ≤ ω θ := by
  have le (r : ℕ) θ : min (1 / (r + 1 : ℝ)) (ϖ r θ) ≤ ⨆ r : ℕ, min (1 / (r + 1 : ℝ)) (ϖ r θ) :=
    le_ciSup (f := fun r : ℕ => min (1 / (r + 1 : ℝ)) (ϖ r θ)) ⟨1, forall_mem_range.2 fun _ => min_le_of_left_le (div_le_self zero_le_one (by simp))⟩ r
  refine ⟨_, tendsto_order.2 ⟨fun a l => ((lim 0).eventually_const_lt l).mono fun θ k => (lt_min (l.trans (by positivity)) k).trans_le (le 0 θ), fun ε pos => ?_⟩, le⟩
  obtain ⟨n, small⟩ := exists_nat_one_div_lt (half_pos pos)
  filter_upwards [(finite_Iic n).eventually_all.2 fun r _ => (lim r).eventually_le_const (half_pos pos)] with θ all
  exact (ciSup_le fun r => (le_total r n).elim (min_le_of_right_le <| all r ·) fun l => min_le_of_left_le (by grw [← l, small])).trans_lt (half_lt_self pos)

theorem Improves.sturdy (step : Improves X l t D h v h' v' c ε) (a0 : 0 ≤ a) (c0 : 0 ≤ c) (k : IsEventuallyBounded X l t D h' v' a) : IsEventuallyBounded X l t D h v (c ^ 2 * a + ε) := fun ω lim => by
  obtain ⟨ω', lim, step⟩ := step ω lim
  obtain ⟨n, step⟩ := eventually_atTop.1 step
  choose ϖ each step using fun r : ℕ => step (n + r) (by simp) (1 / (r + 1)) (by positivity)
  obtain ⟨ω₁, one, le⟩ := exists_uniform each
  filter_upwards [k (fun θ => |ω' θ| + ω₁ θ) (by simpa using lim.abs.add one), eventually_ge_atTop n] with r caps late
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le late
  filter_upwards [caps, step r] with i caps step Y E m fine firm _
  have := firm.pos
  refine (step (b := a * (c * m)) (by positivity) fine firm fun _ F fine x y => caps fine ⟨x.1, x.2, fun θ mem => ?_⟩ trivial).trans_eq (by ring)
  obtain l | l := min_le_iff.1 (le r θ)
  exacts [(x.3 θ mem).trans (by gcongr; exact le_abs_self _), (y.3 θ mem).trans (by gcongr; exact le_add_of_nonneg_of_le (abs_nonneg _) l)]

variable [NeZero d] (p : StabilityConstantsPrice d) (big : X.IsBig H) (a0 : 0 ≤ a) (am : ∀ r i, IsAmple (X.self.all.rich H) (h r i)) (small : ∀ r i, AreSmall X.self (D r i) (p.δ • h r i))
include big a0 am small

theorem IsEventuallyBounded.layers {k : ℕ → ℕ} (k0 : ∀ r, 0 < k r) (dead : ∀ r i, (k r • G r i).1 ∈ D r i)
    (s : IsEventuallyBounded X l t (fun r i => insert (G r i).1 (D r i)) h (fun r i => (k r : ℝ)⁻¹ • h r i) a) : IsEventuallyBounded X l t D h h (5 * p.c ^ 4 * a) := fun _ lim =>
  let ⟨ϖ, lim, step⟩ := p.layers (X := X) (H := H) lim; (s ϖ lim).mono fun r s => s.mono fun i => step big (am r i) (small r i) (dead r i) (k0 r) a0

variable (under : ∀ r i, IsUnder X (h r i) (v r i)) (edge : IsEventuallyBounded X l t (fun r i => insert (G r i).1 (D r i)) h v a)
include under edge

theorem IsEventuallyBounded.union {V : ℕ → I → Deg H} (each : ∀ r i, (V r i).1 ∈ D r i ∧ AreSmall X.self {(G r i).1, (Z r i).1} (p.δ • h r i) ∧ (V r i).1 ≤ G r i + Z r i)
    (s : IsEventuallyBounded X l t (fun r i => insert (Z r i).1 (D r i)) h v a) : IsEventuallyBounded X l t D h v (2 * p.c * p.w * a) := fun _ lim =>
  ((edge _ (tendsto_next lim)).and (s _ (tendsto_next lim))).mono fun r k => (k.1.and k.2).mono fun i k =>
    k.1.union (am r i) p big (small r i) (under r i) a0 (each r i).1 (each r i).2.1 (each r i).2.2 k.2

theorem IsEventuallyBounded.even {k : ℕ → ℕ} (k0 : ∀ r, 0 < k r) (each : ∀ r i, 0 ≤ (G r i).1 ∧ Dom (X.self.all.rich H) (p.δ • h r i) (G r i))
    (s : IsEventuallyBounded X l t D h v a fun r i _ E m => k r * along (h r i) ((k r : ℝ)⁻¹ • G r i) E ≤ p.e * m) : IsEventuallyBounded X l t D h v (2 * p.c * p.w * a) := fun _ lim =>
  ((edge _ (tendsto_next lim)).and (s _ (tendsto_next lim))).mono fun r c => (c.1.and c.2).mono fun i c => by
    have e : k r • (k r : ℝ)⁻¹ • G r i = G r i := by have := k0 r; match_scalars; field_simp
    exact Caps.even (am r i) p big (small r i) (under r i) a0 (k0 r) (smul_nonneg (by positivity) (each r i).1) (e.symm ▸ (each r i).2) (e.symm ▸ c.1) c.2

end FormsAsCovers.Summit.Far.Long
