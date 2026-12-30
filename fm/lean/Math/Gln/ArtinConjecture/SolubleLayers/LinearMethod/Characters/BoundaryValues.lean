import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.WedgeDagger
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRingTheorems
noncomputable section
namespace ArtinSoluble.L.CharacterCase
open Filter
variable {p : ℕ} [Fact p.Prime] {G Λ F Γ α : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommRing Λ] [IsLocalRing Λ]
  [IsNoetherianRing Λ] [PComplete p Λ] [NormedField F] [NormedAlgebra ℂ_[p] F] [CompleteSpace F] [IsUltrametricDist F] {E : Edge p G} (ι : Λ →+* F)

def Has (x : E.𝔸 Λ) (f : Chars G ℂ_[p] → F) : Prop := x.IsOver ∧ ∀ᶠ χ in E.near ℂ_[p], E.val ι x χ = f χ

def HasBoundaryChainValues (c : Γ →₀ E.𝔸 Λ) (f : Chars G ℂ_[p] → Γ →₀ F) : Prop :=
  ∃ (α : Type) (s : Finset α) (g : α → Γ) (x : α → _) (y : α → _), (∀ a, Has ι (x a) (y a)) ∧ c = ∑ a ∈ s, .single (g a) (x a) ∧
    f = fun χ => ∑ a ∈ s, .single (g a) (y a χ)

def chainAt (c : Γ →₀ E.𝔸 Λ) (χ : Chars G ℂ_[p]) : Γ →₀ F := ∑ g ∈ c.support, .single g (E.val ι (c g) χ)

theorem val_sum_single {R : Type} [CommRing R] (s : Finset α) (g : α → Γ) (x : α → R) (h : Γ → R) :
    C.Gal.val (∑ a ∈ s, .single (g a) (x a)) h = ∑ a ∈ s, x a * h (g a) :=
  (map_sum (Finsupp.linearCombination R h) ..).trans (Finset.sum_congr rfl fun _ _ => WedgeDagger.val_single ..)

theorem hasC {c : Γ →₀ E.𝔸 Λ} (h : ∀ g, (c g).IsOver) : HasBoundaryChainValues ι c (chainAt ι c) :=
  ⟨Γ, c.support, id, c, fun g => E.val ι (c g), fun g => ⟨h g, .of_forall fun _ => rfl⟩, c.sum_single.symm, rfl⟩

theorem has_val {x : E.𝔸 Λ} (h : x.IsOver) : Has ι x (E.val ι x) := ⟨h, .of_forall fun _ => rfl⟩

variable {ι} {x y : E.𝔸 Λ} {f g : Chars G ℂ_[p] → F}

theorem Has.eq (h : Has ι x f) (k : Has ι y g) (e : x = y) : ∀ᶠ χ in E.near ℂ_[p], f χ = g χ := by
  filter_upwards [h.2, k.2] with χ a b using by rw [← a, e, b]

theorem HasBoundaryChainValues.mapDomain {c : Γ →₀ E.𝔸 Λ} {f} (h : HasBoundaryChainValues ι c f) (φ : Γ → α) : HasBoundaryChainValues ι (c.mapDomain φ) fun χ => (f χ).mapDomain φ := by
  obtain ⟨_, s, g, x, y, h, rfl, rfl⟩ := h
  exact ⟨_, s, φ ∘ g, x, y, h, by simp [Finsupp.mapDomain_finset_sum], by simp [Finsupp.mapDomain_finset_sum]⟩

variable (hι : IsPoint ι)
include hι

variable (E) in
theorem has_ev (a : Iwasawa Λ G) : Has ι (algebraMap _ (E.𝔸 Λ) a) fun χ => hι.evHom χ a :=
  ⟨Bdry.isOver_algebraMap a, (E.val_algebraMap hι).mono fun _ h => h a⟩

theorem has_one : Has ι (1 : E.𝔸 Λ) fun _ => 1 := by simpa only [map_one] using has_ev E hι 1

theorem Has.mul (h : Has ι x f) (k : Has ι y g) : Has ι (x * y) fun χ => f χ * g χ :=
  ⟨h.1.mul k.1, by filter_upwards [h.2, k.2, E.val_mul hι h.1 k.1] with χ a b c using by rw [c, a, b]⟩

theorem Has.sum {x : α → E.𝔸 Λ} {f : α → _} (s : Finset α) (h : ∀ a, Has ι (x a) (f a)) : Has ι (∑ a ∈ s, x a) fun χ => ∑ a ∈ s, f a χ :=
  ⟨(Bdry.dagger _ _).sum_mem fun a _ => (h a).1, by
    filter_upwards [s.eventually_all.2 fun a _ => (h a).2, E.val_sum hι s fun a _ => (h a).1] with χ a b using b.trans (s.sum_congr rfl a)⟩

theorem Has.prod {x : α → E.𝔸 Λ} {f : α → _} (s : Finset α) (h : ∀ a, Has ι (x a) (f a)) : Has ι (∏ a ∈ s, x a) fun χ => ∏ a ∈ s, f a χ :=
  ⟨(Bdry.dagger _ _).prod_mem fun a _ => (h a).1, by
    filter_upwards [s.eventually_all.2 fun a _ => (h a).2, E.val_prod hι s fun a _ => (h a).1] with χ a b using b.trans (s.prod_congr rfl a)⟩

theorem HasBoundaryChainValues.val {c : Γ →₀ E.𝔸 Λ} {f} (h : HasBoundaryChainValues ι c f) {z : Γ → E.𝔸 Λ} {z' : Γ → _} (k : ∀ g, Has ι (z g) (z' g)) :
    Has ι (C.Gal.val c z) fun χ => C.Gal.val (f χ) (z' · χ) := by
  obtain ⟨_, s, g, x, y, h, rfl, rfl⟩ := h
  simp only [val_sum_single]
  exact .sum hι _ fun a => (h a).mul hι (k _)

theorem HasBoundaryChainValues.app [Fintype α] [DecidableEq α] {c : α → Γ →₀ E.𝔸 Λ} {f : α → _} (h : ∀ i, HasBoundaryChainValues ι (c i) (f i)) {z : (α → Γ) → E.𝔸 Λ}
    {z' : (α → Γ) → _} (k : ∀ g, Has ι (z g) (z' g)) : Has ι (C.Gal.app z c) fun χ => C.Gal.app (z' · χ) (f · χ) := by
  choose β s g x y h a b using h
  have e {R : Type} [CommRing R] (z : (α → Γ) → R) (x : ∀ i, β i → R) : C.Gal.app z (fun i => ∑ a ∈ s i, .single (g i a) (x i a)) =
      ∑ a ∈ Fintype.piFinset s, (∏ i, x i (a i)) * z fun i => g i (a i) := by
    obtain ⟨f, e, k⟩ := C.Gal.exists_multilinear z
    rw [e, f.map_sum_finset]
    exact Finset.sum_congr rfl fun a _ => by rw [← k, ← smul_eq_mul, ← f.map_smul_univ]; simp
  simp only [funext a, b, e]
  exact .sum hι _ fun a => (Has.prod hι _ fun i => h i _).mul hι (k _)

theorem Has.map {G' Λ' : Type} [CommGroup G'] [TopologicalSpace G'] [IsFiniteZpModule p G'] [CommRing Λ'] [IsLocalRing Λ'] [IsNoetherianRing Λ']
    [PComplete p Λ'] {E' : Edge p G'} {φ} (k : E'.IsHom E φ) (j : Λ' →+* Λ) [IsLocalHom j] {x : E'.𝔸 Λ'} {f} (h : Has (ι.comp j) x f) :
    Has ι (Edge.map k j x) fun χ => f (χ.comp φ) :=
  ⟨Edge.isOver_map j k h.1, by filter_upwards [E'.val_map hι k j h.1, (k.tendsto (C := ℂ_[p])).eventually h.2] with χ a b using a.trans b⟩

end ArtinSoluble.L.CharacterCase
