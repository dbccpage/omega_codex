import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.Main
noncomputable section
open scoped Classical
open Filter Topology
namespace ArtinAllFields.EF.Op.EulerCycleRatio.KernelInterpolation
open ArtinSoluble.L ArtinSoluble.L.Bdry
variable {p : ℕ} [Fact p.Prime] {Ξ α β ι R R' : Type} [CommRing R] [CommRing R'] {I : Ideal R} {T : R} {I' : Ideal R'} {T' : R'} {𝓕 : Filter Ξ}
  {x x' : α → Bdry I T}

variable (p I T 𝓕) in
structure Pts where
  e : Ξ → R → ℂ_[p]
  t : Ξ → ℂ_[p]
  conv : ∀ c, ∀ᶠ ξ in 𝓕, Conv I T c (e ξ) (t ξ)

structure Pts.Has (P : Pts p I T 𝓕) (x : α → Bdry I T) (y : Ξ → α → ℂ_[p]) : Prop where
  bdd : ∃ c m, ∀ a, Over c m (x a)
  eq : ∀ᶠ ξ in 𝓕, ∀ a, val (P.e ξ) (P.t ξ) (x a) = y ξ a

def IsBoundedNullFamily (x : α → Bdry I T) : Prop := ∃ c, Bdry.Null c x

theorem IsBoundedNullFamily.smul (h : IsBoundedNullFamily x) (r : α → R) : IsBoundedNullFamily fun a => algebraMap R _ (r a) * x a := h.imp fun _ h => h.mul_left (m := 0) fun _ => over_algebraMap _

theorem IsBoundedNullFamily.prod [Fintype ι] {β : ι → Type} {x : ∀ v, β v → Bdry I T} (h : ∀ v, IsBoundedNullFamily (x v)) (f : α → ∀ v, β v) (inj : f.Injective) :
    IsBoundedNullFamily fun a => ∏ v, x v (f a v) := by
  obtain ⟨c, h⟩ : ∃ c, ∀ v, Bdry.Null c (x v) :=
    Eventually.exists (f := atTop) (eventually_all.2 fun v => (h v).elim fun c h => (eventually_ge_atTop c).mono fun _ => Vec.CoefficientExtension₂.null_mono h)
  have b (s : Finset ι) : ∃ m, ∀ a, Over c m (∏ v ∈ s, x v (f a v)) := by
    induction s using Finset.induction with
    | empty => exact ⟨0, fun _ => over_one⟩
    | insert v s n ih =>
      obtain ⟨⟨m, a⟩, m', b⟩ := And.intro (h v).1 ih
      exact ⟨m + m', fun i => by rw [Finset.prod_insert n]; exact (a _).mul (b i)⟩
  refine ⟨c, b _, fun j => ?_⟩
  choose m b using b
  refine eventually_cofinite.2 (((Set.Finite.pi fun v => eventually_cofinite.1 ((h v).2 (m {v}ᶜ + j))).preimage inj.injOn).subset fun a n v _ k => n ?_)
  have := k.mul (b {v}ᶜ a)
  rw [pow_add, mul_assoc, mul_assoc, add_comm, over_inv_pow_mul_iff] at this
  rwa [Fintype.prod_eq_mul_prod_compl v]

variable [IsNoetherianRing R] [Regular I T] [IsNoetherianRing R'] [Regular I' T'] {F : Bdry I T →+* Bdry I' T'} {f : R →+* R'}

theorem IsBoundedNullFamily.map (h : IsBoundedNullFamily x) (k : Extends F f) (hT : f T - T' ∈ I') : IsBoundedNullFamily fun a => F (x a) := by
  obtain ⟨c, ⟨m, b⟩, h⟩ := h
  obtain ⟨n, o⟩ := k.exists_over
  obtain ⟨c', e, s⟩ := k.small (Ideal.le_radical (Submodule.mem_sup.2 ⟨_, Ideal.mem_span_singleton_self _, _, hT, add_sub_cancel _ _⟩)) c
  exact ⟨n * (c + 1) ⊔ c', ⟨n * m, fun a => (o _ _ _ (b a)).mono le_sup_left le_rfl⟩, fun j => (h (e * j)).mono fun _ h => (s _ _ h).mono le_sup_right le_rfl⟩

namespace Pts.Has
variable {P : Pts p I T 𝓕} {y y' : Ξ → α → ℂ_[p]}

theorem congr (h : P.Has x y) (a : ∀ a, x a = x' a) (b : ∀ ξ a, y ξ a = y' ξ a) : P.Has x' y' := funext a ▸ funext₂ b ▸ h

theorem comp (h : P.Has x y) (f : β → α) : P.Has (fun b => x (f b)) fun ξ b => y ξ (f b) :=
  ⟨h.1.imp fun _ => .imp fun _ h _ => h _, h.2.mono fun _ h _ => h _⟩

theorem alg (P : Pts p I T 𝓕) (r : α → R) : P.Has (fun a => algebraMap R _ (r a)) fun ξ a => P.e ξ (r a) :=
  ⟨⟨0, 0, fun _ => over_algebraMap _⟩, (P.conv 0).mono fun _ h _ => h.val_algebraMap _⟩

theorem ev (h : P.Has x y) : ∀ᶠ c in atTop, ∀ a, Over c c (x a) := by
  obtain ⟨c, m, h⟩ := h.1
  filter_upwards [eventually_ge_atTop c, eventually_ge_atTop m] with _ i j a using (h a).mono i j

theorem add (h : P.Has x y) (k : P.Has x' y') : P.Has (fun a => x a + x' a) fun ξ a => y ξ a + y' ξ a := by
  obtain ⟨c, i, j⟩ := (h.ev.and k.ev).exists
  refine ⟨⟨c, c, fun a => (i a).add (j a)⟩, ?_⟩
  filter_upwards [P.conv c, h.2, k.2] with _ o h k a using by rw [o.val_add (i a) (j a), h, k]

theorem mul (h : P.Has x y) (k : P.Has x' y') : P.Has (fun a => x a * x' a) fun ξ a => y ξ a * y' ξ a := by
  obtain ⟨c, i, j⟩ := (h.ev.and k.ev).exists
  refine ⟨⟨c, c + c, fun a => (i a).mul (j a)⟩, ?_⟩
  filter_upwards [P.conv c, h.2, k.2] with _ o h k a using by rw [o.val_mul (i a) (j a), h, k]

theorem prod {x : ι → α → Bdry I T} {y : ι → Ξ → α → ℂ_[p]} (h : ∀ v, P.Has (x v) (y v)) (s : Finset ι) :
    P.Has (fun a => ∏ v ∈ s, x v a) fun ξ a => ∏ v ∈ s, y v ξ a := by
  induction s using Finset.induction with
  | empty => exact ⟨⟨0, 0, fun _ => over_one⟩, (P.conv 0).mono fun _ h _ => h.val_one⟩
  | insert v s n ih => simpa only [Finset.prod_insert n] using (h v).mul ih

theorem map (h : P.Has x y) (P' : Pts p I' T' 𝓕) (k : Extends F f) (e : ∀ ξ a, P'.e ξ (f a) = P.e ξ a) : P'.Has (fun a => F (x a)) y := by
  obtain ⟨c, m, b⟩ := h.1
  obtain ⟨n, o⟩ := k.exists_over
  refine ⟨⟨n * (c + 1), n * m, fun a => o _ _ _ (b a)⟩, ?_⟩
  filter_upwards [P.conv c, P'.conv (n * (c + 1)), h.2] with ξ i j h a using (i.val_map j k (e ξ) (o c m) (b a)).trans (h a)

theorem sums {x : β × α → Bdry I T} {y} (h : P.Has x y) {c} {z : β → Bdry I T} (k : ∀ b, Vec.Sums c (fun a => x (b, a)) (z b)) : P.Has z fun ξ b => ∑' a, y ξ (b, a) := by
  obtain ⟨d, o, le⟩ := (h.ev.and (eventually_ge_atTop c)).exists
  have t (b) : Tends d (fun s : Finset α => ∑ a ∈ s, x (b, a)) atTop (z b) := fun j => (k b j).mono fun s h => by
    rw [← neg_sub, mul_neg]; exact h.neg.mono le le_rfl
  have ov (b) : Over d d (z b) := (t b).over (.of_forall fun s => .sum s fun _ _ => o _)
  refine ⟨⟨d, d, ov⟩, ?_⟩
  filter_upwards [P.conv d, h.2] with ξ i h b
  refine (HasSum.tsum_eq ?_).symm
  exact (i.tendsto (ov b) (t b)).congr fun s => by rw [i.val_sum s fun _ _ => o _]; simp only [h]

end ArtinAllFields.EF.Op.EulerCycleRatio.KernelInterpolation.Pts.Has
