import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative
section
variable {P : Type} [Group P] [TopologicalSpace P] {R R' : Type} [AddCommGroup R] [AddCommGroup R']

omit [TopologicalSpace P] in
theorem iteratedDifference_map₂ (θ : R →+ R') (l : List P) (Φ : P → R) (g : P) : IteratedDifference₃ l (fun a => θ (Φ a)) g = θ (IteratedDifference₃ l Φ g) := by
  induction l generalizing g with
  | nil => rfl
  | cons k l ih =>
    change IteratedDifference₃ l _ (g * k) - IteratedDifference₃ l _ g = θ (IteratedDifference₃ l Φ (g * k) - IteratedDifference₃ l Φ g)
    rw [ih, ih, map_sub]

omit [TopologicalSpace P] in
theorem iteratedDifference_add₅ (l : List P) (Φ Ψ : P → R) (g : P) : IteratedDifference₃ l (fun a => Φ a + Ψ a) g = IteratedDifference₃ l Φ g + IteratedDifference₃ l Ψ g := by
  induction l generalizing g with
  | nil => rfl
  | cons k l ih =>
    change IteratedDifference₃ l _ (g * k) - IteratedDifference₃ l _ g = (IteratedDifference₃ l Φ (g * k) - IteratedDifference₃ l Φ g) + (IteratedDifference₃ l Ψ (g * k) - IteratedDifference₃ l Ψ g)
    rw [ih, ih]; abel

omit [TopologicalSpace P] in
theorem iteratedDifference_sub₇ (l : List P) (Φ Ψ : P → R) (g : P) : IteratedDifference₃ l (fun a => Φ a - Ψ a) g = IteratedDifference₃ l Φ g - IteratedDifference₃ l Ψ g := by
  induction l generalizing g with
  | nil => rfl
  | cons k l ih =>
    change IteratedDifference₃ l _ (g * k) - IteratedDifference₃ l _ g = (IteratedDifference₃ l Φ (g * k) - IteratedDifference₃ l Φ g) - (IteratedDifference₃ l Ψ (g * k) - IteratedDifference₃ l Ψ g)
    rw [ih, ih]; abel

theorem Dg_map₂ {N : Subgroup P} {j : ℕ} (θ : R →+ R') {Φ : P → R} (h : IsDegreeBelow N j Φ) : IsDegreeBelow N j fun a => θ (Φ a) :=
  ⟨h.1.comp θ, fun l hl hN g hg => by rw [iteratedDifference_map₂, h.2 l hl hN g hg, map_zero]⟩

theorem Dg_add₃ {N : Subgroup P} {j : ℕ} {Φ Ψ : P → R} (h : IsDegreeBelow N j Φ) (h' : IsDegreeBelow N j Ψ) : IsDegreeBelow N j fun a => Φ a + Ψ a :=
  ⟨h.1.add h'.1, fun l hl hN g hg => by rw [iteratedDifference_add₅, h.2 l hl hN g hg, h'.2 l hl hN g hg, add_zero]⟩

theorem Dg_sub₂ {N : Subgroup P} {j : ℕ} {Φ Ψ : P → R} (h : IsDegreeBelow N j Φ) (h' : IsDegreeBelow N j Ψ) : IsDegreeBelow N j fun a => Φ a - Ψ a :=
  ⟨h.1.sub h'.1, fun l hl hN g hg => by rw [iteratedDifference_sub₇, h.2 l hl hN g hg, h'.2 l hl hN g hg, sub_zero]⟩
end

theorem free_pair_filtration_exists_of_lemmas : ProPGroupAuxiliaryProperty → FreePairDifferenceLemma → PS → TestFunctionRealization → FreePairDegreeLemma → DegreeFiltrationProperties → FreePairFiltrationExists := by
  intro hA hB hS hC hD hF p _ P _ _ _ A
  choose Φ hΦ hs using hC p P A
  choose H hH using fun j => (hF p P A.N j).2.1
  have mem : ∀ j f, f ∈ H j ↔ f ∈ DegreeFiltrationSet p A.N j := fun j f => by rw [← hH]; rfl
  have key : ∀ j k (φ : LC p j k) (Ψ : P → ZMod (p ^ k)), IsDegreeBelow A.N (j + 1) Ψ → (∀ t, A.sy j Ψ t = φ t) →
      ∀ f ∈ H j, Φ j k φ f - Φ j k φ 1 = Ψ f - Ψ 1 := by
    intro j k φ Ψ h1 h2 f hf
    have h3 := hB p P A _ j _ (Dg_sub₂ (hΦ j k φ) h1) (fun t => by
      have := iteratedDifference_sub₇ (List.ofFn fun i => A.Y (t i) 1) (Φ j k φ) Ψ 1
      have e1 := hs j k φ t
      have e2 := h2 t
      unfold FreePair₂.sy at *
      rw [this, e1, e2, sub_self])
    have h4 := ((mem j f).1 hf).2 k _ h3
    linear_combination h4
  have hNn : A.N.Normal := MonoidHom.normal_ker _
  refine ⟨{ F := H, pr := fun j f k φ => Φ j k φ f - Φ j k φ 1, one := ?_, zero := ?_, anti := ?_, cl := ?_, no := ?_
            comm := ?_, sep := ?_, lc := ?_, mul := ?_, ms := ?_, ker := ?_, en := ?_ }⟩
  · ext f
    rw [mem]
    refine ⟨fun h => h.1, fun h => ⟨h, fun k Ψ hΨ => ?_⟩⟩
    have := hΨ.2 [f] rfl (by simpa using h) 1 A.N.one_mem
    change Ψ (1 * f) - Ψ 1 = 0 at this
    rwa [one_mul, sub_eq_zero] at this
  · ext f
    rw [mem]
    refine ⟨fun h => h.1, fun h => ⟨h, fun k Ψ hΨ => ?_⟩⟩
    exact (hΨ.2 [] rfl (by simp) f h).trans (hΨ.2 [] rfl (by simp) 1 A.N.one_mem).symm
  · intro j f hf
    exact (mem j f).2 ((hF p P A.N j).2.2.1 ((mem _ f).1 hf))
  · intro j
    rw [hH]
    have : DegreeFiltrationSet p A.N j = (fun f => toAdd (A.ex f)) ⁻¹' {0} ∩ ⋂ k, ⋂ Ψ : P → ZMod (p ^ k), ⋂ _ : IsDegreeBelow A.N j Ψ, {f | Ψ f = Ψ 1} := by
      ext f
      simp only [DegreeFiltrationSet, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
      rfl
    rw [this]
    refine (isClosed_singleton.preimage (continuous_toAdd.comp A.ex.continuous_toFun)).inter ?_
    exact isClosed_iInter fun k => isClosed_iInter fun Ψ => isClosed_iInter fun h => h.1.isClosed_fiber _
  · intro j
    refine ⟨fun f hf g => (mem j _).2 ?_⟩
    refine (hF p P A.N j).2.2.2.2 (MulAut.conj g).toMonoidHom ?_ (fun f hf => hNn.conj_mem f hf g) f ((mem j f).1 hf)
    change Continuous fun f => g * f * g⁻¹
    fun_prop
  · intro j g hg f hf
    exact (mem _ _).2 ((hF p P A.N j).2.2.2.1 g hg f ((mem j f).1 hf))
  · intro f hf
    by_contra h
    obtain ⟨j, Ψ, h1, h2⟩ := hA p P A.free.1 f h
    exact h2 (((mem j f).1 (hf j)).2 1 Ψ ⟨h1.1, fun l hl _ g _ => h1.2 l hl (fun _ _ => trivial) g trivial⟩)
  · intro j k φ
    exact (hΦ j k φ).1.comp fun a => a - Φ j k φ 1
  · intro j k φ f hf g hg
    have := ((hF p P A.N j).1 g ((mem j g).1 hg) k _ (hΦ j k φ) f ((mem j f).1 hf).1).1
    linear_combination this
  · intro j f hf
    refine ⟨fun k φ ψ => ?_, fun k k' θ φ ψ h => ?_⟩
    · have := key j k (φ + ψ) _ (Dg_add₃ (hΦ j k φ) (hΦ j k ψ)) (fun t => by
        have e1 := hs j k φ t
        have e2 := hs j k ψ t
        unfold FreePair₂.sy at *
        rw [iteratedDifference_add₅, e1, e2]; rfl) f hf
      linear_combination this
    · have := key j k' ψ _ (Dg_map₂ θ (hΦ j k φ)) (fun t => by
        have e1 := hs j k φ t
        unfold FreePair₂.sy at *
        rw [iteratedDifference_map₂, e1, h]) f hf
      rw [map_sub]
      exact this
  · intro j f hf
    refine ⟨fun h k φ => sub_eq_zero.2 (((mem _ f).1 h).2 k _ (hΦ j k φ)), fun h => (mem _ f).2 ⟨((mem j f).1 hf).1, fun k Ψ hΨ => ?_⟩⟩
    have := key j k ⟨A.sy j Ψ, hS p P A _ j Ψ hΨ.1⟩ Ψ hΨ (fun _ => rfl) f hf
    exact sub_eq_zero.1 (this.symm.trans (h k _))
  · intro σ b τ h j f hf
    refine ⟨(mem j _).2 ((hF p P A.N j).2.2.2.2 σ h.1 h.2.1 f ((mem j f).1 hf)), fun k φ ψ hT => ?_⟩
    obtain ⟨h1, h2⟩ := hD p P A j k (Φ j k φ) σ b τ h (hΦ j k φ)
    have := key j k ψ _ h1 (fun t => by rw [h2, hs, hT]) f hf
    rw [this]
    simp
end ProPGrothendieck.MeasureValuedCocycles
