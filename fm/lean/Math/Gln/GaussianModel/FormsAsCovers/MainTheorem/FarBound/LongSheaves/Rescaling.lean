import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.LevelLimit
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.EnlargedPolarisation.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Frobenius.DirectImage

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open Filter Topology Set Transport
open Grand.Limit (Divisors IsConvex)

variable {P I : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H H' : (convex P).Convex} {E : Y.Cx H} {l : Filter I} {ω : ℝ → ℝ} {a c m ε B K η R : ℝ}

section
variable {h g v : Deg H} {t : Test H} {D : Set (P → ℝ)}

variable (X h g K η) in
def IsBelowDominatedDivisor : Prop := ∃ k : Deg H, IsConvex k.1 ∧ IsConvex (K • h - k).1 ∧ g.1 ≤ k ∧ X.Pseudo ↑(g - k + η • h)

theorem IsUnder.add (u : IsUnder X h v) (c : IsConvex g.1) : IsUnder X (h + g) v := ⟨u.1, (u.2.add c).congr fun _ => sub_add_eq_add_sub ..⟩

theorem HasModulus₂.of_le (f : HasModulus₂ h v ω m E) (am : IsAmple (X.self.all.rich H) h) (u : IsUnder X h v) (dom : Dom (X.self.all.rich H) h g) (R1 : 1 ≤ R) (le : g.1 ≤ R • v.1) :
    HasModulus₂ h g ((1 + cost d 2) * coarse d R ω ·) m E := by
  have := f.pos; have := cost_twist_constant_pos d 1; have two := cost_twist_constant_pos d 2
  refine ⟨f.1, f.2, fun θ ⟨p, q⟩ => ?_⟩
  replace dom := (dom.smul p.le).of_le am.nef q
  obtain l | l := le_total (R * θ) 1
  · have one : Y.all.of ((R * θ) • v - θ • g) 1 ∈ injective Y H :=
      ⟨_, _, Y.all.one (sub_nonneg.2 ((smul_le_smul_of_nonneg_left le p.le).trans_eq (show _ = (R * θ) • v.1 by module))), isUnit_one, rfl⟩
    grw [thin_mono (A := Y.all.rich H) (K := 2) (g := θ • g) am.nef (((u.dom (by positivity)).of_le am.nef l).sub dom).congr (Tests.Filtration.of_mem ..)
      (fun _ j => ⟨mul_mem_injective one j, mul_mem_injective j one⟩) (add_sub_cancel ..), f.thin _ ⟨by positivity, l⟩, coarse, le_abs_self (ω _), ← sub_nonneg]
    ring_nf; positivity
  grw [Transport.thin_le_size (A := Y.all.rich H) am.nef dom, f.small, coarse, ← abs_nonneg, ← l, ← two]; linarith

theorem caps_of_direct {pull} (F : X.Hom X pull) (dom : pull H'.1 ∈ Deg H) {h' Z : Deg H'} {τ : Test H'} {u} (am : IsAmple (X.self.all.rich H) h) (under : IsUnder X h v) (R1 : 1 ≤ R)
    (nef : IsConvex (pull h') ∧ IsConvex (h.1 - pull h')) (long : IsConvex (h.1 - pull ↑(h' + Z))) (le : pull h' ≤ R • v.1) (dead : pull u ∈ D) (Φ : Deg H' → ℝ → Prop)
    (test : ∀ ⦃Y : X.Over⦄ ⦃E : Y.Cx H⦄, IsThick E → value t E = τ (E.obj.chi ∘ F.isPull.deg dom))
    (final : ∀ ⦃Y : X.Over⦄ ⦃Q : Y.Cx H'⦄ ⦃m⦄, 0 < m → IsFine {u} (h' + Z) Q → HasModulus h' ((1 + cost d 2) * coarse d R ω ·) m Q →
      (∀ G η, 0 ≤ G.1 → Φ G η → along h' G Q ≤ η * m) → |value τ Q| ≤ a * m) :
    Caps X t D h v ω (a * cost d 1) fun _ E m => ∀ G η, Φ G η → along h (F.isPull.deg dom G) E ≤ η * m := fun Y E m fine firm even => by
  obtain ⟨Q, k⟩ := (F.same Y).exists_isDirect dom E
  have below : Dom (Y.all.rich H) h (F.isPull.deg dom h') := .of_nef nef.1 nef.2
  have one : Dom (Y.all.rich H) ((1 : ℝ) • h) (F.isPull.deg dom h') := below.congr
  have := cost_twist_constant_pos d 1; have := firm.pos
  rw [test fine.thick, ← k.chi_eq, mul_assoc]
  refine final (by positivity) (k.fine fine long (forall_mem_singleton.2 dead)) ⟨(k.size_eq _).trans_le ?_, fun θ i => (k.thinAt_le ..).trans ?_⟩ fun G η G0 mem => (k.along_eq _ G0).trans_le ?_
  · exact (size_le (A := Y.all.rich H) am.nef one E).trans (by grw [firm.small])
  · exact (thin_le (A := Y.all.rich H) am.nef one _ _ E).trans (by grw [(firm.of_le am under below R1 le).thin θ i, mul_assoc])
  exact (loss_le (A := Y.all.rich H) am.nef one _ _ E).trans ((mul_le_mul_of_nonneg_left (even G η mem) (by positivity)).trans_eq (by ring))

end

variable {t t' : ℕ → I → Test H} {D : ℕ → I → Set (P → ℝ)} {h g v : ℕ → I → Deg H} (am : ∀ r i, IsAmple (X.self.all.rich H) (h r i))
include am

theorem sturdy_of_deep (a0 : 0 < a) (under : ∀ r i, IsUnder X (h r i) (v r i)) (near : ∀ r, ∃ R > (0 : ℝ), ∀ i, IsConvex (R • v r i - h r i).1)
    (k : ∀ r, Deep X l (H := fun _ => H) (t r) (D r) (h r) a) : IsEventuallyBounded X l t D h v (3 * a) := fun _ lim =>
  .of_forall fun r => let ⟨_, R0, big⟩ := near r; caps_of_deep (k r) a0 lim R0 fun i => ⟨am r i, under r i, big i⟩

omit am in
theorem IsEventuallyBounded.of_near {Q} (s : IsEventuallyBounded X l t' D h v a Q) (k : IsEventuallyBounded X l (t - t') D h v c) : IsEventuallyBounded X l t D h v (a + c) Q := fun ω lim =>
  ((s ω lim).and (k ω lim)).mono fun r k => (k.1.and k.2).mono fun i k _ E _ fine firm q => by
    linarith [k.1 fine firm q, (abs_sub_abs_le_abs_sub (value (t r i) E) (value (t' r i) E)).trans (k.2 fine firm trivial)]

omit am in
theorem Widens.scaled (w : Widens d K c) (B0 : 0 < B) (lim : Tendsto ω (𝓝[>] 0) (𝓝 0)) (ε0 : 0 < ε) : ∃ ϖ, Tendsto ϖ (𝓝[>] 0) (𝓝 0) ∧ ∃ η > 0, ∀ ⦃h g : Deg H⦄ ⦃D : Set _⦄ ⦃t : Test H⦄,
    X.IsBig H → IsAmple (X.self.all.rich H) h → IsBelowDominatedDivisor X K η h g → IsConvex g.1 ∧ D.Finite ∧ AreSmall X.self D (c⁻¹ • h) →
    (∀ ⦃Y : X.Over⦄ ⦃E : Y.Cx H⦄, IsThick E → |value t E| ≤ B * size h E) → ∀ ⦃Y : X.Over⦄ ⦃E : Y.Cx H⦄ ⦃m r⦄, 0 < m → 0 ≤ r → IsFine D h E → HasModulus h ω m E →
      (∀ ⦃Y' : X.Over⦄ ⦃F : Y'.Cx H⦄, IsFine D (h + g) F → HasModulus (h + g) ϖ (c * m) F → IsWider h g c ε m F E → |value t F| ≤ r) → |value t E| ≤ c * r + B * ε * m := by
  obtain ⟨ϖ, lim, η, η0, main⟩ := w lim ε ε0
  refine ⟨ϖ, lim, η, η0, fun h g D t big am ⟨k, ck, dom, le, near⟩ ⟨cg, fin, small⟩ norm Y E m r m0 r0 fine thick each => ?_⟩
  have iff {Y : X.Over} {E : Y.Cx H} {x} : |value (B⁻¹ • t) E| ≤ x ↔ |value t E| ≤ B * x := by
    rw [show value (B⁻¹ • t) E = B⁻¹ * value t E from rfl, abs_mul, abs_of_pos (inv_pos.2 B0), inv_mul_le_iff₀ B0]
  exact (iff.1 (main (r := r / B) big am cg ck dom le near fin small (fun _ _ k => iff.2 (norm k)) m0 (by positivity) fine thick
    fun _ _ x y z => iff.2 ((each x y z).trans_eq (by field_simp)))).trans_eq (by field_simp)

variable (w : Widens d K c) (c1 : 1 ≤ c) (B0 : 0 < B) (ε0 : 0 < ε) (big : X.IsBig H) (each : ∀ r i, IsConvex (g r i).1 ∧ (D r i).Finite ∧ AreSmall X.self (D r i) (c⁻¹ • h r i))
  (norm : ∀ r, ∀ᶠ i in l, ∀ ⦃Y : X.Over⦄ ⦃E : Y.Cx H⦄, IsThick E → |value (t r i) E| ≤ B * size (h r i) E)
include w c1 B0 ε0 big each norm

theorem IsEventuallyBounded.widen (a0 : 0 ≤ a) (near : ∀ η > 0, ∀ᶠ r in atTop, ∀ i, IsBelowDominatedDivisor X K η (h r i) (g r i)) (s : IsEventuallyBounded X l t D (h + g) (h + g) a) :
    IsEventuallyBounded X l t D h h (c ^ 2 * a + ε) := fun ω lim => by
  obtain ⟨ϖ, lim, η, η0, main⟩ := w.scaled (X := X) (H := H) B0 lim (div_pos ε0 B0)
  filter_upwards [s ϖ lim, near η η0] with r s near
  filter_upwards [s, norm r] with i caps norm Y E m fine firm _
  have := firm.pos
  exact (main (r := a * (c * m)) big (am r i) (near i) (each r i) norm this (by positivity) fine ⟨firm.2, firm.3⟩
    fun _ _ fine k _ => caps fine ⟨by positivity, k.1, k.2⟩ trivial).trans_eq (by field_simp)

theorem Widens.improves (under : ∀ r i, IsUnder X (h r i) (v r i)) (rough : ∀ r, ∃ R > (0 : ℝ), ∀ i, IsConvex (R • v r i - h r i).1)
    (near : ∀ r, ∀ η > 0, ∀ᶠ i in l, IsBelowDominatedDivisor X K η (h r i) (g r i)) : Improves X l t D h v (h + g) v c ε := fun ω lim => by
  refine ⟨coarse d c ω, tendsto_coarse lim (by positivity), .of_forall fun r e e0 => ?_⟩
  obtain ⟨R, R0, rough⟩ := rough r
  obtain ⟨ϖ, lim, η, η0, main⟩ := w.scaled (X := X) (H := H) B0 (tendsto_coarse (d := d) lim R0) (lt_min e0 (div_pos ε0 B0))
  refine ⟨((1 + cost d 1) * ϖ ·), by simpa using lim.const_mul _, ?_⟩
  filter_upwards [near r η η0, norm r] with i near norm Y E m b b0 fine firm all
  have m0 := firm.pos; have k0 := cost_twist_constant_pos d 1; have u := (under r i).add (each r i).1
  have am' : IsAmple (X.self.all.rich H) (h r i + g r i) := (am r i).imp fun _ => .imp_right fun k => (IsConvex.add k (each r i).1).congr fun _ => sub_add_eq_add_sub ..
  refine (main big (am r i) near (each r i) norm m0 b0 fine (firm.hasModulus (am r i) (under r i) R0 (rough i)) fun Y' F fine k wide =>
    all fine ⟨by positivity, k.1, fun θ ⟨p, q⟩ => ?_⟩ ⟨by positivity, k.1, fun θ mem => ?_⟩).trans (by grw [min_le_right, mul_div_cancel₀ _ B0.ne'])
  · obtain l | l := le_total (c * θ) 1
    · have := wide.thin (θ := c * θ) ⟨by positivity, l⟩ (u.1.smul (by positivity : 0 < c * θ)) ((under r i).dom (by positivity))
      rw [smul_smul, inv_mul_cancel_left₀ (by positivity)] at this
      refine this.trans ?_
      grw [firm.thin _ ⟨by positivity, l⟩, le_abs_self (ω _), (min_le_left ..).trans (le_mul_of_one_le_left e0.le c1), coarse, ← sub_nonneg]; ring_nf; positivity
    refine (thin_le_size am' u ⟨p.le, q⟩).trans ?_
    grw [k.1, coarse, ← abs_nonneg, ← l, ← e0.le]; linarith
  have rest : IsConvex (θ • (h r i + g r i) - θ • v r i).1 := (u.2.const_mul mem.1.le).congr fun _ => mul_sub ..
  refine (thin_le_thin (Y := Y') am'.nef rest (.of_le am'.nef (.of_nef rest (by simpa using! (u.1.smul mem.1).nef)) mem.2)).trans ?_
  exact (mul_le_mul_of_nonneg_left (k.2 θ mem) (by positivity)).trans_eq (by ring)

end FormsAsCovers.Summit.Far.Long
