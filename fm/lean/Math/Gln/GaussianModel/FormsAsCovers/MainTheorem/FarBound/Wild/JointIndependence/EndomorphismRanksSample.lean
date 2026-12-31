import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.JointIndependence.RuleProjections
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.JointIndependence.QuotientContinuity

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Far.Lift.Worlds

open CategoryTheory Limits RamanujanBound FormsAsCovers.Language GenericFibreTheory.Rational Filter Topology
open FormsAsCovers.Bound.Flat (Values)
open Words (Onto Layout typeOf System keep Alike)
open scoped NNReal

variable {G B S K Λ α : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  [NeZero r] {𝔸 : Axes 𝒜 r} {A : Rich 𝔸} [Fintype K] (D : Support A) {μ : ℝ}

structure Sample : Type 1 where
  {V : Values}
  {Y Z Z' : Ops (Sym A) (Spaces V.R)}
  {F F' : 𝔸.Mod V.R}
  e : ℝ
  f : Y ⟶ Y
  n : D.Near Z.e F e
  n' : D.Near Z'.e F' e
  φ : Z ⟶ Y
  small : isoError φ ≤ e
  q : Z' ⟶ Y
  onto : Epi q

variable {D}

def Sample.type (s : Sample D) (i : α) := typeOf (X := s.Y.obj) (Option.elim' s.f.f fun a : α → Sym A => s.Y.e (a i))

def Sample.rank (s : Sample D) (μ : ℝ) : ℝ := D.length (μ * lean D.h ·) s.Y - D.length (μ * lean D.h ·) (cokernel s.f)

variable {J : Type} {D : J → Support A} {π : α → J}

theorem Sample.rank_mem {I : Type*} {π : I → J} {𝒲 : Submodule ℝ (I → ℝ)} {l : Filter I} {M : ℝ} (s : ∀ i, Sample (D (π i))) (types : ∀ p, (fun i => (s i).type (π i) p) ∈ 𝒲)
    (closed : ∀ ⦃x⦄, (∀ ε > 0, ∃ y ∈ 𝒲, ∀ᶠ i in l, |x i - y i| ≤ ε) → x ∈ 𝒲) (lim : Tendsto (s · |>.e) l (𝓝 0)) (bdd : ∀ i, len (s i).Y ≤ M) (tiny : |μ| ≤ 1 / 10 ^ 5)
    (test : ∀ i (V : Values), (D i).IsTest (R := V.R) (μ * lean (D i).h ·)) : (s · |>.rank μ) ∈ 𝒲 :=
  Standard.rank_mem (D := D) (π := π) (s · |>.f) types closed (s · |>.n) (s · |>.n') (s · |>.φ) (s · |>.small) (s · |>.q) (s · |>.onto) lim (.of_forall bdd) tiny fun _ => test _ _

theorem eventually_close {I : α → Type 1} {P : Type 1} (e ρ : ∀ i, I i → ℝ) (τ : ∀ i, I i → P → ℝ) {𝓕 : Filter α} {t t' : α → P → ℝ} {ε : ℝ} (h : ∀ p, Alike 𝓕 (t · p) (t' · p))
    (pos : 0 < ε) (main : ∀ (𝒲 : Submodule ℝ (Sigma I → ℝ)) l, (∀ p, (fun s => τ s.1 s.2 p) ∈ 𝒲) → (∀ ⦃x⦄, (∀ ε > 0, ∃ y ∈ 𝒲, ∀ᶠ i in l, |x i - y i| ≤ ε) → x ∈ 𝒲) →
      Tendsto (fun s => e s.1 s.2) l (𝓝 0) → (fun s => ρ s.1 s.2) ∈ 𝒲) : ∃ η > 0, ∀ᶠ i in 𝓕, ∀ s s', e i s = η ∧ τ i s = t i → e i s' = η ∧ τ i s' = t' i → |ρ i s - ρ i s'| < ε := by
  let k := comap (fun j : Σ i, {s : I i × I i // e i s.2 = e i s.1 ∧ τ i s.1 = t i ∧ τ i s.2 = t' i} => (e _ j.2.1.1, j.1)) (𝓝 0 ×ˢ 𝓕)
  have a : Tendsto (fun j => ⟨j.1, j.2.1.1⟩) k (comap (fun s : Sigma I => e _ s.2) (𝓝 0)) := tendsto_comap_iff.2 tendsto_comap.fst
  have b : Tendsto (fun j => ⟨j.1, j.2.1.2⟩) k (comap (fun s : Sigma I => e _ s.2) (𝓝 0)) := tendsto_comap_iff.2 ((tendsto_comap_iff.1 a).congr (·.2.2.1.symm))
  have key := main ⟨⟨⟨{x | Tendsto (fun j => x ⟨j.1, j.2.1.1⟩ - x ⟨j.1, j.2.1.2⟩) k (𝓝 0)},
    fun p q => by simpa [add_sub_add_comm] using Tendsto.add p q⟩, by simp [tendsto_const_nhds]⟩, fun c _ p => by simpa [mul_sub] using Tendsto.const_mul c p⟩ _
    (fun p => (Tendsto.comp (h p) (tendsto_comap (x := 𝓝 0 ×ˢ 𝓕)).snd).congr fun j => congr($(j.2.2.2.1) p - $(j.2.2.2.2) p).symm)
    (fun x h => Metric.tendsto_nhds.2 fun ε p => by
      obtain ⟨y, m, h⟩ := h (ε / 3) (by positivity)
      filter_upwards [a.eventually h, b.eventually h, Metric.tendsto_nhds.1 m (ε / 3) (by positivity)] with j
      simp only [Real.dist_eq]; grind) tendsto_comap
  obtain ⟨η, p, h⟩ := (eventually_comap.1 (Metric.tendsto_nhds.1 key ε pos)).curry.exists_gt
  exact ⟨η, p, h.mono fun i h s s' x y => by simpa using! h ⟨i, (s, s'), y.1.trans x.1.symm, x.2, y.2⟩ (Prod.ext x.1 rfl)⟩

theorem eventually_sample {𝓕 : Filter α} {t t' : α → System _ → ℝ} {M ε : ℝ} (h : ∀ p, Alike 𝓕 (t · p) (t' · p)) (tiny : |μ| ≤ 1 / 10 ^ 5) (pos : 0 < ε)
    (test : ∀ i (V : Values), (D i).IsTest (R := V.R) (μ * lean (D i).h ·)) :
    ∃ η > 0, ∀ᶠ i in 𝓕, ∀ s s' : Sample (D (π i)), s.e = η ∧ len s.Y ≤ M ∧ s.type (π i) = t i → s'.e = η ∧ len s'.Y ≤ M ∧ s'.type (π i) = t' i → |s.rank μ - s'.rank μ| < ε := by
  obtain ⟨η, p, h⟩ := eventually_close (I := fun i => {s : Sample (D (π i)) // len s.Y ≤ M}) (fun _ s => s.1.e) (fun _ s => s.1.rank μ) (fun i s => s.1.type (π i)) h pos
    fun 𝒲 l a b c => by
      have k := Sample.rank_mem (I := Σ i, {s : Sample (D (π i)) // len s.Y ≤ M}) (D := D) (π := fun s => π s.1) (𝒲 := 𝒲) (l := l) (M := M) (μ := μ) fun s => s.2.1
      exact k a b c (fun s => s.2.2) tiny test
  exact ⟨η, p, h.mono fun _ h s s' x y => h ⟨s, x.2.1⟩ ⟨s', y.2.1⟩ ⟨x.1, x.2.2⟩ ⟨y.1, y.2.2⟩⟩

variable {D : α → Support A}

variable (D) in
def AreGood {V : α → Values} (𝓕 : Filter α) (Z : ∀ i, Words.Ops (Sym A) (V i)) : Prop := ∀ η > 0, ∀ᶠ i in 𝓕, ∃ F, Nonempty ((D i).Near (Z i).spaces.e F η)

variable (D) in
def goodTypes (𝓕 : Filter α) : Set (α → System (Sym A) → ℝ) :=
  {t | ∃ (V : α → Values) (Z : ∀ i, Words.Ops _ (V i)) (ℓ : ℝ), (Z · |>.type) = t ∧ AreGood D 𝓕 Z ∧ Tendsto (Z · |>.space.len) 𝓕 (𝓝 ℓ)}

end FormsAsCovers.Summit.Far.Lift.Worlds
