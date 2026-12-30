import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakInduction.GeneratorLimits
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_core
open ArtinGalois.Pair ArtinGalois.BaseChangeIntermediate ArtinGalois.InducedConverseTheorem ArtinGaloisProofs.e_adj ArtinGaloisProofs.PointSequence ArtinGalois.Aut

section span
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]

def GoodT (p : ℂ × RamanujanSelberg.Form K × RamanujanSelberg.Form k) : Prop := ArtinGalois.InducedDatumApproximation.FinChar p.2.1 ∧ Sph p.2.2.φ

def generatorCombination₂ (l : List (ℂ × RamanujanSelberg.Form K × RamanujanSelberg.Form k)) : Dat K := (l.map fun p => p.1 • gen p.2.1 p.2.2).sum

variable (k K) in
def Span : Set (Dat K) := {x | ∃ l : List (ℂ × RamanujanSelberg.Form K × RamanujanSelberg.Form k), (∀ p ∈ l, GoodT p) ∧ x = generatorCombination₂ l}

theorem generatorCombination_smul (t : ℂ) (l : List (ℂ × RamanujanSelberg.Form K × RamanujanSelberg.Form k)) :
    generatorCombination₂ (l.map fun p => (t * p.1, p.2)) = t • generatorCombination₂ l := by
  induction l with
  | nil => simp [generatorCombination₂]
  | cons p l ih =>
    simp only [generatorCombination₂, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, smul_add, mul_smul]

theorem span_lin : Lin (Span k K) := by
  refine ⟨⟨[], fun p h => by simp at h, rfl⟩, ?_⟩
  rintro x ⟨l, hl, rfl⟩ y ⟨l', hl', rfl⟩ t
  refine ⟨l ++ l'.map fun p => (t * p.1, p.2), fun p hp => ?_, ?_⟩
  · rcases List.mem_append.1 hp with hp | hp
    · exact hl p hp
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp; exact hl' q hq
  · rw [← generatorCombination_smul]; simp [generatorCombination₂]

theorem span_fin (hO : Orth) (hIP : IsSemidefiniteInnerProduct) (hR1 : ArtinGalois.EL.R1) : ∀ x ∈ Span k K, HasFiniteNorm x := by
  rintro x ⟨l, hl, rfl⟩
  induction l with
  | nil => exact fin_zero
  | cons p l ih =>
    simp only [generatorCombination₂, List.map_cons, List.sum_cons]
    have hp := hl p (List.mem_cons_self ..)
    exact fin_add (fin_smul _ (gen_fin hO hIP hR1 hp.1 hp.2)) (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))

theorem bdP_of_mem_span (hL : LuoRudnickSarnakExponentBound) (hR1 : ArtinGalois.EL.R1) : ∀ x ∈ Span k K, HasExponentBound x := by
  rintro x ⟨l, hl, rfl⟩
  induction l with
  | nil => exact HasExponentBound.zero
  | cons p l ih =>
    simp only [generatorCombination₂, List.map_cons, List.sum_cons]
    have hp := hl p (List.mem_cons_self ..)
    exact ((bdP_gen hL hR1 hp.1 hp.2).smul _).add (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))

theorem gen_mem {χ : RamanujanSelberg.Form K} {π : RamanujanSelberg.Form k} (hχ : ArtinGalois.InducedDatumApproximation.FinChar χ) (hπ : Sph π.φ) : gen χ π ∈ Span k K :=
  ⟨[(1, χ, π)], fun p hp => by rw [List.mem_singleton.1 hp]; exact ⟨hχ, hπ⟩, by simp [generatorCombination₂]⟩

end span

section forms
variable {F G : Type} [Field F] [NumberField F] [Field G] [NumberField G]

theorem dataInner_zero_right {a : Dat F} (ha : HasFiniteNorm a) : ip a 0 = 0 := by
  rw [datumInner_conj_symm fin_zero ha, dataInner_zero_left ha, star_zero]

structure IsBoundedDataMap (T : Dat G → Dat F) (d : ℝ) : Prop where
  add : ∀ x y, T (x + y) = T x + T y
  smul : ∀ (c : ℂ) x, T (c • x) = c • T x
  fin : ∀ x, HasFiniteNorm x → HasFiniteNorm (T x)
  nq : ∀ x, HasFiniteNorm x → nq (T x) ≤ d * nq x

theorem IsBoundedDataMap.sub {T : Dat G → Dat F} {d : ℝ} (h : IsBoundedDataMap T d) (x y : Dat G) : T (x - y) = T x - T y := by
  rw [sub_eq_add_neg, h.add, ← neg_one_smul ℂ y, h.smul, neg_one_smul, ← sub_eq_add_neg]

theorem IsBoundedDataMap.zero {T : Dat G → Dat F} {d : ℝ} (h : IsBoundedDataMap T d) : T 0 = 0 := by
  have := h.smul 0 0; rwa [zero_smul, zero_smul] at this

def InnerTendsto (T : ℕ → Dat G → Dat F) (x y : Dat G) : Prop :=
  Tendsto (fun i => ip (T i x) (T i y)) atTop (𝓝 (ip x y))

theorem innerTendsto_add_smul_left {T : ℕ → Dat G → Dat F} {d : ℝ} (hT : ∀ i, IsBoundedDataMap (T i) d) {x₁ x₂ y : Dat G}
    (h1 : HasFiniteNorm x₁) (h2 : HasFiniteNorm x₂) (hy : HasFiniteNorm y) (c : ℂ) (q1 : InnerTendsto T x₁ y) (q2 : InnerTendsto T x₂ y) :
    InnerTendsto T (x₁ + c • x₂) y := by
  unfold InnerTendsto at *
  rw [datumInner_add_left h1 (fin_smul c h2) hy, datumInner_smul_left c h2 hy]
  refine (q1.add (q2.const_mul c)).congr fun i => ?_
  rw [(hT i).add, (hT i).smul, datumInner_add_left ((hT i).fin _ h1) (fin_smul c ((hT i).fin _ h2)) ((hT i).fin _ hy),
    datumInner_smul_left c ((hT i).fin _ h2) ((hT i).fin _ hy)]

theorem innerTendsto_add_smul_right {T : ℕ → Dat G → Dat F} {d : ℝ} (hT : ∀ i, IsBoundedDataMap (T i) d) {x y₁ y₂ : Dat G}
    (hx : HasFiniteNorm x) (h1 : HasFiniteNorm y₁) (h2 : HasFiniteNorm y₂) (c : ℂ) (q1 : InnerTendsto T x y₁) (q2 : InnerTendsto T x y₂) :
    InnerTendsto T x (y₁ + c • y₂) := by
  unfold InnerTendsto at *
  rw [dataInner_add_right hx h1 (fin_smul c h2), dataInner_smul_right c hx h2]
  refine (q1.add (q2.const_mul (star c))).congr fun i => ?_
  rw [(hT i).add, (hT i).smul, dataInner_add_right ((hT i).fin _ hx) ((hT i).fin _ h1) (fin_smul c ((hT i).fin _ h2)),
    dataInner_smul_right c ((hT i).fin _ hx) ((hT i).fin _ h2)]

theorem innerTendsto_zero_left {T : ℕ → Dat G → Dat F} {d : ℝ} (hT : ∀ i, IsBoundedDataMap (T i) d) {y : Dat G} (hy : HasFiniteNorm y) :
    InnerTendsto T 0 y := by
  unfold InnerTendsto; rw [dataInner_zero_left hy]
  exact tendsto_const_nhds.congr fun i => by rw [(hT i).zero, dataInner_zero_left ((hT i).fin _ hy)]

theorem innerTendsto_zero_right {T : ℕ → Dat G → Dat F} {d : ℝ} (hT : ∀ i, IsBoundedDataMap (T i) d) {x : Dat G} (hx : HasFiniteNorm x) :
    InnerTendsto T x 0 := by
  unfold InnerTendsto; rw [dataInner_zero_right hx]
  exact tendsto_const_nhds.congr fun i => by rw [(hT i).zero, dataInner_zero_right ((hT i).fin _ hx)]

end forms

section SpanLimit
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]

theorem innerTendsto_of_mem_span (hO : Orth) (hIP : IsSemidefiniteInnerProduct) (hR1 : ArtinGalois.EL.R1) {T : ℕ → Dat K → Dat k} {d : ℝ} (hT : ∀ i, IsBoundedDataMap (T i) d)
    (hgen : ∀ χ χ' : RamanujanSelberg.Form K, ∀ π π' : RamanujanSelberg.Form k, ArtinGalois.InducedDatumApproximation.FinChar χ → ArtinGalois.InducedDatumApproximation.FinChar χ' → Sph π.φ → Sph π'.φ →
      InnerTendsto T (gen χ π) (gen χ' π')) :
    ∀ x ∈ Span k K, ∀ y ∈ Span k K, InnerTendsto T x y := by
  have hSf := span_fin (k := k) (K := K) hO hIP hR1
  have hg : ∀ (χ : RamanujanSelberg.Form K) (π : RamanujanSelberg.Form k), ArtinGalois.InducedDatumApproximation.FinChar χ → Sph π.φ → ∀ y ∈ Span k K, InnerTendsto T (gen χ π) y := by
    intro χ π hχ hπ y ⟨l, hl, hy⟩
    subst hy
    induction l with
    | nil => exact innerTendsto_zero_right hT (gen_fin hO hIP hR1 hχ hπ)
    | cons p l ih =>
      have hp := hl p (List.mem_cons_self ..)
      have hl' : ∀ q ∈ l, GoodT q := fun q hq => hl q (List.mem_cons_of_mem _ hq)
      have e : generatorCombination₂ (p :: l) = generatorCombination₂ l + p.1 • gen p.2.1 p.2.2 := by simp [generatorCombination₂, add_comm]
      rw [e]
      exact innerTendsto_add_smul_right hT (gen_fin hO hIP hR1 hχ hπ) (hSf _ ⟨l, hl', rfl⟩) (gen_fin hO hIP hR1 hp.1 hp.2) _
        (ih hl') (hgen χ p.2.1 π p.2.2 hχ hp.1 hπ hp.2)
  intro x ⟨l, hl, hx⟩ y hy
  subst hx
  induction l with
  | nil => exact innerTendsto_zero_left hT (hSf y hy)
  | cons p l ih =>
    have hp := hl p (List.mem_cons_self ..)
    have hl' : ∀ q ∈ l, GoodT q := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    have e : generatorCombination₂ (p :: l) = generatorCombination₂ l + p.1 • gen p.2.1 p.2.2 := by simp [generatorCombination₂, add_comm]
    rw [e]
    exact innerTendsto_add_smul_left hT (hSf _ ⟨l, hl', rfl⟩) (gen_fin hO hIP hR1 hp.1 hp.2) (hSf y hy) _ (ih hl')
      (hg p.2.1 p.2.2 hp.1 hp.2 y hy)

end SpanLimit
end ArtinGaloisProofs.e_core
