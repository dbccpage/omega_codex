import Gln.GaussianModel.FiniteCovers.ApproximateModules.ExchangeableArrays.Defs
import Gln.GaussianModel.FiniteCovers.ApproximateModules.ExchangeableArrays.Frames
import Gln.GaussianModel.Foundations.Galois.Cocycle.Solution

noncomputable section
namespace FiniteCoverTheory.ApproximateModules
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Set Equiv Function MeasureTheory Arrays

variable {K : Lin} [Tensor K] {B : Spins} {U U' : Label K Arr} {f : ℕ → ℕ} {g : Perm Site} {T : Type} [MeasurableSpace T] {φ ψ : Arr → T}

namespace Arrays

@[fun_prop] theorem Sample.measurable_common (s : Sample) (i k) : Measurable (s.common · i k) := (s.continuous_common i k).measurable

theorem generate : (inferInstance : MeasurableSpace Arr) = .generateFrom {V | ∃ i k W, (fun ω : Arr => ω i k) ⁻¹' W = V} := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun _ ⟨i, k, W, e⟩ => e ▸ MeasurableSet.preimage trivial (by fun_prop))
  have key (m : MeasurableSpace Arr) (h : ∀ i k, Measurable[m] fun ω : Arr => ω i k) : @Measurable Arr Arr m .pi id :=
    measurable_pi_iff.2 fun i => measurable_pi_iff.2 (h i)
  refine fun _ v => key _ ?_ v
  exact fun i k W _ => MeasurableSpace.measurableSet_generateFrom ⟨i, k, W, rfl⟩

structure Lifts (B : Spins) (f : ℕ → ℕ) (g : Perm Site) : Prop where
  inj : Injective f
  eq (n q) : g (B.site (n, q)) = B.site (f n, q)

theorem exists_lifts (B : Spins) (i : Injective f) : ∃ g, Lifts B f g :=
  (Site.exists_perm (u := B.site) (v := fun p => B.site (f p.1, p.2)) (by simp [i.eq_iff])).imp fun _ h => ⟨i, fun _ _ => h _⟩

theorem lifts_move (B : Spins) (π : Perm ℕ) : Lifts B π (B.move π) := ⟨π.injective, by simp⟩

theorem Lifts.image (l : Lifts B f g) (A) : g '' B.sites A = B.sites (f '' A) := by
  ext; simp only [mem_image, B.mem_sites]; constructor
  · rintro ⟨_, ⟨n, h, q, rfl⟩, rfl⟩; exact ⟨_, ⟨n, h, rfl⟩, q, (l.eq ..).symm⟩
  · rintro ⟨_, ⟨n, h, rfl⟩, q, rfl⟩; exact ⟨_, ⟨n, h, q, rfl⟩, l.eq ..⟩

theorem isCocycle_of_one {G : Type} [MeasurableSpace G] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]
    [SecondCountableTopology G] {c : Label K G} {S : Set Site} {h k : Perm Site} (n : S.Countable) (d : Disjoint S (g '' S))
    (o : c.In (On (S ∪ g '' S))) (e : ∀ s ∈ S, h s = g s ∧ k s = s ∧ h (g s) = k (g s)) (m : c.IsMul (c.image (perm h)) (c.image (perm k))) :
    c.IsCocycle S g := by
  refine ⟨n, d, o, fun h' k' e' => ?_⟩
  have off (h k : Perm Site) (e : ∀ s ∈ S, h s = g s ∧ k s = s ∧ h (g s) = k (g s)) : Disjoint (S ∪ g '' S) (k '' (g '' S)) := by
    rw [disjoint_right]; rintro _ ⟨_, ⟨s, a, rfl⟩, rfl⟩ (b | ⟨t, b, x⟩)
    · exact d.ne_of_mem b ⟨s, a, rfl⟩ (k.injective (e _ b).2.1)
    · exact d.ne_of_mem b ⟨s, a, rfl⟩ (h.injective (by rw [(e t b).1, x, (e s a).2.2]))
  obtain ⟨τ, a, b⟩ := Site.exists_glue₂ (n.union (n.image g)) ((n.image g).image k) 1 (k' * k⁻¹) (off h k e) (by simpa [image_image] using off h' k' e')
  have x (s) (m : s ∈ S) : τ s = s ∧ τ (g s) = g s ∧ τ (k (g s)) = k' (g s) :=
    ⟨a s (.inl m), a _ (.inr ⟨s, m, rfl⟩), by simpa using b _ ⟨_, ⟨s, m, rfl⟩, rfl⟩⟩
  have := m.image (perm τ)
  rwa [o.fixed a, Label.perm_perm, Label.perm_perm, o.congr (g := τ * h) (h := h'), o.congr (g := τ * k) (h := k')] at this
  all_goals rintro s (m | ⟨s, m, rfl⟩) <;> simp [e s m, e' s m, x s m]

end Arrays

namespace IsArray
variable (u : IsArray B U)
include u

theorem image (l : Lifts B f g) : U.image (perm g) = U.map (res f) := by
  suffices ∀ i k W, U.image (perm g) ((· i k) ⁻¹' W) = U.map (res f) (measurable_res f) ((· i k) ⁻¹' W) from
    Label.ext_of_generators generate fun _ ⟨i, k, W, e⟩ => e ▸ ⟨this i k W, this i k Wᶜ⟩
  intro i k W
  obtain ⟨π, a, b⟩ : ∃ π : Perm ℕ, π i = f i ∧ π k = f k := ⟨Equiv.swap (Equiv.swap i (f i) k) (f k) * Equiv.swap i (f i), by
    have := @l.inj i k; simp; grind⟩
  have := u.move π i k
  rw [a, b, (u.lies i k).congr (h := g) fun s m => by obtain ⟨n, rfl | rfl, q, rfl⟩ := B.mem_sites.1 m <;> simp [l.eq, a, b]] at this
  rw [Label.map_apply _ (MeasurableSet.of_discrete.preimage (by fun_prop))]
  simpa [preimage, res] using congr($this W)

theorem image_map (l : Lifts B f g) (e : ∀ᵐ ω ∂U.law, φ (res f ω) = ψ ω) {m n} : (U.map φ m).image (perm g) = U.map ψ n := by
  rw [Label.image_map, u.image l, Label.map_map]; exact Label.map_congr_ae e

theorem on_res (f : ℕ → ℕ) : (U.map (res f)).In (On (B.sites (range f))) := by
  suffices ∀ i k W, On (B.sites (range f)) (U.map (res f) (measurable_res f) ((· i k) ⁻¹' W)) from
    Label.in_of_generators _ generate (On.closed _) fun _ ⟨i, k, W, e⟩ => e ▸ ⟨this i k W, this i k Wᶜ⟩
  intro i k W
  rw [Label.map_apply _ (MeasurableSet.of_discrete.preimage (by fun_prop))]
  simpa [preimage, res] using B.on_mono (B := range f) (u.lies (f i) (f k) W)

theorem on_map {A : Set ℕ} (e : ∀ᵐ ω ∂U.law, φ (res f ω) = ψ ω) (l : ∀ n, f n ∈ A) {n} (m : Measurable φ := by fun_prop) : (U.map ψ n).In (On (B.sites A)) := by
  have := ((u.on_res f).subset (B.sites_mono (range_subset_iff.2 l))).map (k := m)
  rwa [Label.map_map, Label.map_congr_ae (m' := n) e] at this

theorem exchangeable : Exchangeable U.law := fun f i => let ⟨_, l⟩ := exists_lifts B i; ⟨measurable_res f, congr($(u.image l).law).symm⟩

theorem zeroOne : ZeroOne U.law := fun V v h n => by
  have i (t) : Injective fun n : ℕ => 2 * n + t := fun _ _ => by simp
  have m (t) := measurable_res (T := Bool) (fun n : ℕ => 2 * n + t) v
  have e := (B.indep (u.on_res (2 * · + 0) V) (u.on_res (2 * · + 1) V) (by rintro _ ⟨_, rfl⟩ ⟨_, _⟩; grind)).rk_inf
  rw [U.map_apply v, U.map_apply v, ← U.inter (m 0) (m 1), U.rk_eq ((m 0).inter (m 1)), U.rk_eq (m 0), U.rk_eq (m 1)] at e
  simp only [(u.exchangeable (i _)).measureReal_preimage v.nullMeasurableSet] at e
  have l : U.law.real V ≤ U.law.real V * U.law.real V := e ▸ ENNReal.toReal_mono (by simp) (measure_mono_ae (by
    filter_upwards [h _ (i 0), h _ (i 1)] with _ a b c using ⟨a c, b c⟩))
  have p : 0 < U.law.real V := ENNReal.toReal_pos n (by simp)
  exact (mem_ae_iff_prob_eq_one v).2 ((ENNReal.toReal_eq_one_iff _).1 (measureReal_le_one.antisymm (by nlinarith)))

end IsArray
end FiniteCoverTheory.ApproximateModules
