import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.RegularityAlongPolarisation.UniformDivisorTransfer
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.RegularityAlongPolarisation.LimitIdentities

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
namespace FormsAsCovers.Summit.Far.Slow
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Diagonal LatticeTranslates
open Subquotient₃ (ScaledKernel)
open Second (cover native)
open Wide (via via_sup via_inf via_le worse envelope)
open scoped ENNReal NNReal

section

variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M] {G : Gauge R} {e y : ℝ≥0} {U V U' V' W N : Submodule R M} {τ : Module.End R M}

theorem near_repeat (k : Wide.Near G e U V U' V') (sub : V ≤ U ⊓ V') (le : U ≤ W) (fix : ∀ v ∈ U, τ v = v) (into : W ≤ U'.comap τ) : Wide.Near G e U V W (W ⊓ V'.comap τ) := by
  refine ⟨worse (via_le le) zero_le, worse (via_le fun v m => Submodule.mem_inf.2 ⟨le (sub m).1, (congrArg (· ∈ V') (fix v (sub m).1)).mpr (sub m).2⟩) zero_le,
    worse (via (via_both (via_le le_rfl) ((G.mono_left into).trans ((G.comap_le τ ..).trans k.onto))) (via_le fun v m => ?_)),
    (G.mono_left fun v (m : v ∈ U ⊓ (W ⊓ V'.comap τ)) => Submodule.mem_inf.2 ⟨m.1, (congrArg (· ∈ V') (fix v m.1)).mp m.2.2⟩).trans k.inj⟩
  obtain ⟨u, a, z, b, eq⟩ := Submodule.mem_sup.1 m.2
  exact Submodule.mem_sup.2 ⟨u, a, v - u, ⟨sub_mem m.1 (le a), by simpa [← eq, fix u a]⟩, add_sub_cancel ..⟩

theorem repeat_le (onto : G U' (U ⊔ V') ≤ e) (inj : G (U ⊓ N) V' ≤ y) (le : V' ≤ N) (into : W ≤ U'.comap τ) : G (W ⊓ N.comap τ) (W ⊓ V'.comap τ) ≤ ↑(e + y) :=
  have k : G (U' ⊓ N) V' ≤ ↑(e + y) := worse (via (via (via_inf onto (via_le le_rfl)) (via_le ((inf_comm ..).trans_le ((inf_sup_assoc_of_le U le).ge.trans_eq (by rw [inf_comm])))))
    ((G.sup_self ..).trans_le inj))
  worse (via_both (via_le inf_le_left) ((G.mono_left (inf_le_inf_right _ into)).trans ((G.comap_le τ (U' ⊓ N) V').trans k)))

end

local notation "𝔤" => ParametrisedFamilies.gauge _
local notation "𝐩" => Tests.Space.polar

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H h : (convex P).Convex} {A : Native X} {B : Diagonal.Base X} {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)}
  {β : Set (X.self.Fn →ₒ X.self.Fn)} {F₀ : Subring X.F} {κ : Diagonal.Kernel B wide β F₀} {t : ℝ} {c : Numbers P} {f : ScaledKernel κ t} {L : A.Limit} {dom : H.1 ∈ Deg h} {p : κ.S.Rule}
  {e y ε : ℝ≥0} {Γ Z Γ' : Deg h → A.Sub} {U V U' N Δ : L.host.Sub} {n : ℕ} {D b : P → ℝ} {G a : Deg h} {x : X.self.Ring}

theorem near_of_lasts (top : A.Lattice Γ) (bot : A.Lattice Z) (up : 0 ≤ G.1) (k : Double.Lasts Γ Z G a e) : Wide.Near 𝔤 e (Γ a) (Z a) (Γ (a + G)) (Z (a + G)) :=
  ⟨worse (via_le (top.mono (le_add_of_nonneg_right up))) zero_le, worse (via_le (bot.mono (le_add_of_nonneg_right up))) zero_le, le_self_add.trans k, le_add_self.trans k⟩

variable (Γ Γ') in
def IsTwice : Prop := ∃ π σ : maps A, ∀ a, Γ' a = Γ a ⊔ (Γ a).map π.1 ∧ ∀ v ∈ Γ a, σ.1 v = 0 ∧ σ.1 (π.1 v) = v

theorem Numbers.Gauges.envelope (g : c.Gauges f L dom p y Δ) (low : n ≤ c.b) (mem : D ∈ Set.Icc ((t * (n + 2 * c.θ)) • H.1) ((t * (n + c.δ / 16)) • H.1)) [Boxes.Faithful L]
    (lifting : Lifting L) (first : c.Presents L dom y Δ Γ Z U V) (second : c.Stands L dom e Γ' U') (top : U' ≤ Δ) (twice : IsTwice Γ Γ') (up : 0 ≤ G.1) (scalar : x ∈ Wide.scalars X G)
    (lasts : ∀ n ≤ c.b + 3, ∀ δ ∈ [0, c.δ], Double.Lasts Γ Z G (lift dom ((n + 3 * d : ℝ) • 𝐩 H) + δ • 𝐩 h) e) (error : 3 * e + c.η ≤ y) (null : 𝔤 (L.hull (Γ a) b) U = 0)
    (sub : L.hull (Γ' a) b ≤ U') (long : 𝔤 N (L.lim (Z (lift dom ((3 * d : ℝ) • 𝐩 H) + (c.δ / 2) • 𝐩 h + G))) = 0)
    (lies : Wide.Over (f.scene L.host) (L.w (mk₃ fun _ => X.self.fn x)) (Wide.acting (native f L.host) x))
    (snug : Wide.IsNearlyExactOn D ε (f.scene L.host) (L.hull (Γ' a) b) ∧ Wide.IsNearlyExactOn D ε (f.scene L.host) N) :
    𝔤 (envelope (cover f L.host D (L.hull (Γ a) b)) (kernel (f.scene L.host) p) (cover f L.host D N) (Wide.acting _ x)) (blur f L.host p D V) ≤ ↑(2 * ε + c.loss y) := by
  obtain ⟨F, lifts, same⟩ := lifting; obtain ⟨π, σ, twice⟩ := twice
  have faithful ⦃Z⦄ (u : A.Full Z) (v : 𝔤 Z ⊥ ≠ ∞) : 𝔤 Z ⊥ ≤ 𝔤 (L.lim Z) ⊥ := (Boxes.Faithful.size le_rfl u v).ge
  let z : maps A := ⟨Wide.acting A x, by rintro _ ⟨s, rfl⟩; exact LinearMap.ext fun v => (Wide.acting_comm scalar.1 s v).symm⟩
  obtain ⟨τ, val⟩ : ∃ τ : maps A, ∀ v, τ.1 v = v + (z.1 (σ.1 v) - π.1 (σ.1 v)) := ⟨1 + (z - π) * σ, fun _ => rfl⟩
  have hi := first.hi.regular.1; have lo := first.lo.regular.1; have pδ : 0 < c.δ := g.small.trans_lt' (mul_pos (by positivity) g.pos); have h0 := g.large.nonneg.trans g.le
  have fix (a) (v) (m : v ∈ Γ a) : τ.1 v = v := by simp [val, ((twice a).2 v m).1]
  have copy (a) (v) (m : v ∈ Γ a) : τ.1 (π.1 v) = z.1 v := by rw [val, ((twice a).2 v m).2, add_sub_cancel]
  have into (a) : Γ' a ≤ (Γ (a + G)).comap τ.1 := (twice a).1.trans_le (sup_le (fun v m => (congrArg (· ∈ Γ (a + G)) (fix a v m)).mpr (hi.mono (le_add_of_nonneg_right up) m))
    (Submodule.map_le_iff_le_comap.2 fun v m => (congrArg (· ∈ Γ (a + G)) (copy a v m)).mpr (Wide.map_row hi scalar rfl ⟨v, m, rfl⟩)))
  have agree {u w : maps A} (k : ∀ v ∈ Γ a, u.1 v = w.1 v) (v) (m : v ∈ L.hull (Γ a) b) : F u v = F w v := by
    have zero : (L.hull (Γ a) b).map (F (u - w)) ≤ ⊥ := by
      rw [L.map_hull (lifts _).1 (lifts _).2, (LinearMap.le_ker_iff_map (f := (u - w).1)).1 fun v m => sub_eq_zero.2 (k v m), Native.Limit.hull, L.bot]; exact spanned_le (by simp)
    exact sub_eq_zero.1 ((LinearMap.congr_fun (F.map_sub u w) v).symm.trans (zero ⟨v, m, rfl⟩))
  have linear (u : maps A) := Wide.exists_over (f.scene L.host) (σ := F u) fun _ => LinearMap.congr_fun ((lifts u).1 _)
  have near := Wide.envelope_near (Γ := L.hull (Γ a) b) lies (linear π).choose_spec (linear τ).choose_spec
    (fun v m => ⟨L.hull_mono (le_sup_left.trans (twice a).1.ge) m, (agree (w := 1) (fix a) v m).trans (LinearMap.congr_fun F.map_one v)⟩)
    (fun v m => ⟨L.hull_mono (le_sup_right.trans (twice a).1.ge) ((L.map_hull (lifts π).1 (lifts π).2).le ⟨v, m, rfl⟩),
      ((LinearMap.congr_fun (F.map_mul τ π) v).symm.trans (agree (u := τ * π) (copy a) v m)).trans (LinearMap.congr_fun (same z _ rfl) v)⟩) snug.1 snug.2 p.ker
  have steady (n) (l : n ≤ c.b + 3) := near_of_lasts (a := lift dom ((n + 3 * d : ℝ) • 𝐩 H)) (e := e) hi lo up (by simpa only [zero_smul, add_zero] using lasts n l 0 (by simp))
  let W := (ParametrisedFamilies.gauge L.R).closure (L.lim (Z (lift dom ((3 * d : ℝ) • 𝐩 H) + (c.δ / 2) • 𝐩 h + G)))
  have below : c.Under L dom 0 (Z <| · + (c.δ • 𝐩 h + G)) W := fun n l => worse (via (e := 0) ((Gauge.le_closure_iff _).1 (spanned_le fun s m _ j =>
    closure_le_comap (Gauge.eq_zero _ (Submodule.map_le_iff_le_comap.2 fun _ k => mem_spanned m (le_spanned L le_rfl k))) j)).le
      (Numbers.under_hull (c := c) (dom := dom) (L := L) (b := 0) (a := lift dom ((3 * d : ℝ) • 𝐩 H) + (c.δ / 2) • 𝐩 h + G) (g := c.δ • 𝐩 h + G) lo (g.large.isBig h.2 g.le) pδ le_rfl
        ((le_add_of_nonneg_right (smul_nonneg (div_nonneg pδ.le zero_le_four) h0)).trans_eq
          (by change (3 * d : ℝ) • H.1 + (c.δ / 2) • h.1 + G.1 + 0 + _ + _ = _ + (c.δ • h.1 + G.1); module)) n l))
  have less : e ≤ y := (le_mul_of_one_le_left' (by simp)).trans (le_self_add.trans error)
  have under := second.under.comap faithful (Z := fun a => Γ' a ⊓ (Z (a + G)).comap τ.1) (z := e + (e + c.η)) second.regular.1 (lo.twist _)
    (fun a v => (LinearMap.congr_fun (τ.2 _ ⟨_, rfl⟩) v).symm) (lifts τ).1 (lifts τ).2 below fun n l => by
      have margin := first.lo.regular.margin (n + 3 * d) (Finset.mem_Icc.2 (by have := NeZero.pos d; have := g.far; omega)); push_cast at margin
      rw [← add_assoc _ _ G]
      exact repeat_le (steady n l).onto ((Gauge.mono _ (inf_le_inf_right _ (hi.mono (le_add_of_nonneg_right (smul_nonneg pδ.le h0)))) (lo.mono (le_add_of_nonneg_right up))).trans
        (via (near_of_lasts hi lo up (lasts n l c.δ (by simp))).inj margin)) (lo.mono (add_le_add (le_add_of_nonneg_right (smul_nonneg pδ.le h0)) le_rfl)) (into _)
  have blurs := g.near low mem first.hi first.lo (second.mono less) (V' := U' ⊓ W.comap (F τ))
    (fun a v m => ⟨second.full a m.1, (congrArg (· ∈ W) (LinearMap.congr_fun ((lifts τ).1 _) v)).mpr ((L.full (lo.full _)).closure a m.2)⟩)
    (worse (via_both ((Gauge.mono_left _ (L.mono inf_le_left)).trans second.large) (via_le (Submodule.map_le_iff_le_comap.1 (((lifts τ).2 _).trans_le
      ((L.mono ((Submodule.map_le_iff_le_comap.2 inf_le_right).trans (lo.mono (by
        rw [Nat.cast_zero, zero_add]; exact add_le_add (le_add_of_nonneg_right (smul_nonneg (half_pos pδ).le h0)) le_rfl)))).trans (Gauge.le_closure ..)))))) ((add_zero e).trans_le less))
    (under.le le_rfl (le_of_eq_of_le (by ring) error)) (sup_le first.top (sup_inf_self.trans_le top)) first.le (fun _ => inf_le_left) fun n l => by
      have k := near_repeat (steady n (le_add_right l)) (le_inf (first.le _) (lo.mono (le_add_of_nonneg_right up))) (le_sup_left.trans (twice _).1.ge) (fix _) (into _)
      exact (near_lim faithful (Z' := fun a => Γ' a ⊓ (Z (a + G)).comap τ.1) hi ⟨fun _ _ s m v j => ⟨second.regular.maps s m j.1,
        Set.mem_of_eq_of_mem (s := Z _) (LinearMap.congr_fun (τ.2 _ ⟨_, rfl⟩) v).symm ((lo.twist G).maps s m j.2)⟩,
        fun a => ne_top_of_le_ne_top (second.regular.finite a) (Gauge.mono_left _ inf_le_left)⟩ k).mono less
  refine worse (via (via_both (e := 0) (y := ε + ε) ((Gauge.mono _ inf_le_left le_sup_left).trans (Second.cover_null (f := f) (D := D) null).le)
    ((Gauge.closure_right ..).ge.trans ((Gauge.anti_right _ ?_).trans near))) blurs.inj)
  exact sup_le (Gauge.closure_mono _ le_sup_right) ((le_sup_of_le_left (Second.cover_mono f (A := L.host) le_rfl
    (inf_le_inf sub (Submodule.comap_mono ((Gauge.le_closure_iff _).2 long))))).trans (Gauge.le_closure ..))

end FormsAsCovers.Summit.Far.Slow
