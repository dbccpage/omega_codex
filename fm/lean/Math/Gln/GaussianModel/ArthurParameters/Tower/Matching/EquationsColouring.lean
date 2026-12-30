import Gln.GaussianModel.ArthurParameters.Tower.Matching.Sheets
import Gln.GaussianModel.Ramanujan.Sheaf.Elements

namespace ArthurParameters.Tower.Match

open RamanujanBound CategoryTheory Limits Average Link

attribute [local instance] Abelian.hasFiniteBiproducts

noncomputable section

variable {C : Type} [SmallCategory C] [Abelian C] {ι κ : Type}

abbrev ap {X Y : C} (f : X ⟶ Y) : (FreydMitchellEmbedding C).obj X →ₗ[FreydMitchellRing C] (FreydMitchellEmbedding C).obj Y := ((FreydMitchellEmbedding C).map f).hom

theorem ap_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (x) : ap (f ≫ g) x = ap g (ap f x) := by simp [ap]

theorem ap_sum {X Y : C} (s : Finset ι) (f : ι → (X ⟶ Y)) (x) : ap (∑ i ∈ s, f i) x = ∑ i ∈ s, ap (f i) x := by simp [ap]

theorem ap_zero {X Y : C} (x) : ap (0 : X ⟶ Y) x = 0 := by simp [ap]

theorem ap_sub {X Y : C} (f g : X ⟶ Y) (x) : ap (f - g) x = ap f x - ap g x := by simp [ap]

theorem ap_id {X : C} (x) : ap (𝟙 X) x = x := by simp [ap]

theorem ap_ext {X Y : C} {f g : X ⟶ Y} (h : ∀ x, ap f x = ap g x) : f = g := (FreydMitchellEmbedding C).map_injective (ModuleCat.hom_ext (LinearMap.ext h))

theorem pi_eq_zero [Finite ι] {X : ι → C} {u} : u = 0 ↔ ∀ i, ap (biproduct.π X i) u = 0 := by
  have := Fintype.ofFinite ι
  refine ⟨fun h _ => h ▸ map_zero _, fun h => ?_⟩
  rw [← ap_id u, ← biproduct.total, ap_sum]; simp only [ap_comp, h, map_zero, Finset.sum_const_zero]

theorem exists_pi [Fintype ι] {X : ι → C} (x : ∀ i, (FreydMitchellEmbedding C).obj (X i)) : ∃ u, ∀ i, ap (biproduct.π X i) u = x i :=
  ⟨∑ i, ap (biproduct.ι X i) (x i), fun i => by
    rw [map_sum, Fintype.sum_eq_single i fun j n => by rw [← ap_comp, biproduct.ι_π_ne _ n, ap_zero], ← ap_comp, biproduct.ι_π_self, ap_id]⟩

theorem lift_eq_zero [Finite ι] {T : C} {X : ι → C} (f : ∀ i, T ⟶ X i) (u) : ap (biproduct.lift f) u = 0 ↔ ∀ i, ap (f i) u = 0 := by
  rw [pi_eq_zero]; simp only [← ap_comp, biproduct.lift_π]

variable [SemiLength C] {Ω Γ : Type} [MeasurableSpace Ω] [Group Γ] [MulAction Γ Ω] {𝒞 : Colours Ω} [𝒞.Invariant Γ] {Δ Δ' : Finset Γ} {c c' : ℝ}

section

variable {U V : Coloured 𝒞 C}

theorem isLocal_of_isMap {γ : Γ} {f} (h : U.IsMap γ V f) (m : γ ∈ Δ) : IsLocal Δ U V f := by
  classical
  exact ⟨fun δ => if δ = γ then f else 0, fun δ => by by_cases e : δ = γ <;> simp [e, h, Coloured.IsMap.zero], by simp [m]⟩

theorem isLocal_sum {s : Finset ι} {f : ι → _} (h : ∀ i ∈ s, IsLocal Δ U V (f i)) : IsLocal Δ U V (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ ⟨g, a, e⟩ ⟨g', b, e'⟩ => ⟨g + g', fun γ => (a γ).add (b γ), by simp [e, e', Finset.sum_add_distrib]⟩)
    ⟨0, fun _ => .zero, by simp⟩ h

variable (Δ c U) in
def Cut (S : (FreydMitchellEmbedding C).obj U.obj → Prop) : Prop := ∃ (V : Coloured 𝒞 C) (d : _), V.density ≤ c ∧ IsLocal Δ U V d ∧ ∀ u, S u ↔ ap d u = 0

namespace Cut

theorem mono {S S'} (h : Cut Δ c U S) (l : Δ ⊆ Δ') (le : c ≤ c') (e : ∀ u, S' u ↔ S u) : Cut Δ' c' U S' := by
  obtain ⟨V, _, d, ⟨g, m, rfl⟩, h⟩ := h
  exact ⟨V, _, d.trans le, isLocal_sum fun γ i => isLocal_of_isMap (m γ) (l i), fun u => (e u).trans (h u)⟩

theorem ker (f : U ⟶ V) (m : 1 ∈ Δ) : Cut Δ V.density U (ap f.f · = 0) := ⟨V, _, le_rfl, isLocal_of_isMap f.isMap m, fun _ => .rfl⟩

theorem comap {S} (h : Cut Δ c V S) (f : U ⟶ V) : Cut Δ c U fun u => S (ap f.f u) := by
  obtain ⟨W, d, l, ⟨g, m, e⟩, h⟩ := h
  exact ⟨W, f.f ≫ d, l, ⟨(f.f ≫ g ·), fun γ => by simpa using f.isMap.comp (m γ), by rw [e, Preadditive.comp_sum]⟩, fun _ => by rw [ap_comp]; exact h _⟩

theorem all [Fintype ι] {c : ι → ℝ} {S : ι → _} (h : ∀ i, Cut Δ (c i) U (S i)) : Cut Δ (∑ i, c i) U fun u => ∀ i, S i u := by
  choose V d l loc h using h
  choose g m e using loc
  exact ⟨.pi V, biproduct.lift d, (Coloured.density_pi_le V).trans (Finset.sum_le_sum fun i _ => l i), ⟨fun γ => biproduct.lift (g · γ),
    fun γ B => biproduct.hom_ext _ _ fun i => by simp [m i γ B], biproduct.hom_ext _ _ fun i => by simp [e, Preadditive.sum_comp]⟩,
    fun u => (forall_congr' (h · u)).trans (lift_eq_zero d u).symm⟩

theorem and {S S'} (h : Cut Δ c U S) (h' : Cut Δ c' U S') : Cut Δ (c + c') U fun u => S u ∧ S' u :=
  (all (c := (cond · c c')) (S := (cond · S S')) (Bool.rec h' h)).mono le_rfl (by simp) (by simp [and_comm])

theorem defined [Finite ι] {S} (h : Cut Δ c U S) (l : U.density ≤ c) {M : C} {j : ι → (M ⟶ V.obj)} (r : ι → (U ⟶ V)) (one : 1 ∈ Δ)
    (inj : ∀ m, (∀ x, ap (j x) m = 0) → m = 0) (fwd : ∀ m, ∃ u, S u ∧ ∀ x, ap (j x) m = ap (r x).f u)
    (bwd : ∀ u, S u → ∃ m, ∀ x, ap (j x) m = ap (r x).f u) : Defined Δ c V j := by
  obtain ⟨W, d, l', loc, h⟩ := h
  have ext {m n} (e : ∀ x, ap (j x) m = ap (j x) n) : m = n := sub_eq_zero.1 (inj _ fun x => by rw [map_sub, e, sub_self])
  have ex (u) : S u ↔ ∃ k, ap (kernel.ι d) k = u := (h u).trans ((exact_iff_elements (FreydMitchellEmbedding C) _).1 (ShortComplex.exact_kernel d) u)
  choose f e using fun k => bwd _ ((ex _).2 ⟨k, rfl⟩)
  obtain ⟨q, eq⟩ := (FreydMitchellEmbedding C).map_surjective (X := kernel d) (Y := M)
    (ModuleCat.ofHom ⟨⟨f, fun _ _ => ext fun _ => by simp only [map_add, e]⟩, fun _ _ => ext fun _ => by simp only [map_smul, e, RingHom.id_apply]⟩)
  obtain rfl : ⇑(ap q) = f := congr(⇑$(eq).hom)
  refine ⟨U, W, d, q, l, l', loc, (FreydMitchellEmbedding C).epi_of_epi_map ((ModuleCat.epi_iff_surjective _).2 fun m => ?_),
    fun x => ⟨_, isLocal_of_isMap (r x).isMap one, ap_ext fun _ => by rw [ap_comp, ap_comp, e]⟩⟩
  obtain ⟨u, s, z⟩ := fwd m
  obtain ⟨k, rfl⟩ := (ex u).1 s
  exact ⟨k, ext fun x => (e k x).trans (z x).symm⟩

end Cut

end

namespace Net

variable {l : ℕ} (ν : Net l) {U : ν.G → Coloured 𝒞 C}

variable (U) in
abbrev sum : Coloured (ν.colours 𝒞) C where
  obj := ⨁ fun g => (U g).obj
  e S := biproduct.map fun g => (U g).e (ν.slices S g)
  rules := .biproduct (e := fun g S => (U g).e (ν.slices S g)) fun g => ⟨by simp [(U g).rules.top], by simp [(U g).rules.inf],
    fun d => by simpa using (U g).rules.sup (Pi.disjoint_iff.1 (d.map_orderIso ν.slices) g)⟩
  bounded := ⟨(∑ g, (U g).density) * Fintype.card ν.G, fun S => by
    rw [rank_biproduct_map, mass_eq, mul_assoc, mul_div_cancel₀ _ (by positivity), Finset.mul_sum]
    exact Finset.sum_le_sum fun g m => Coloured.density_le_iff.1 (Finset.single_le_sum (f := fun g => (U g).density) (by simp) m) _⟩

theorem density_sum (h : ∀ g, (U g).density ≤ c / Fintype.card ν.G) : (ν.sum U).density ≤ c := Coloured.density_le fun S => by
  refine (rank_biproduct_map fun g => (U g).e (ν.slices S g)).trans_le ?_
  rw [mass_eq, mul_div_left_comm, mul_comm, Finset.mul_sum]
  exact Finset.sum_le_sum fun g _ => Coloured.density_le_iff.1 (h g) _

variable (Δ c) in
def Gives {M : C} (J : ν.G → Coloured 𝒞 C) (j : ι → ∀ g, M ⟶ (J g).obj) : Prop :=
  ∃ (U V : ν.G → Coloured 𝒞 C) (S : ∀ g, _) (d : ∀ a g, U (ν.σ a g) ⟶ V g) (r : ι → ∀ g, U g ⟶ J g),
    (∀ g, (U g).density ≤ c ∧ (V g).density ≤ c ∧ Cut Δ c (U g) (S g)) ∧
    (∀ m, ∃ u : ∀ g, _, (∀ g, S g (u g) ∧ ∑ a, ap (d a g).f (u _) = 0) ∧ ∀ x g, ap (j x g) m = ap (r x g).f (u g)) ∧
    ∀ u : ∀ g, _, (∀ g, S g (u g) ∧ ∑ a, ap (d a g).f (u _) = 0) → ∃ m, ∀ x g, ap (j x g) m = ap (r x g).f (u g)

open Classical in
variable (Δ l) in
def moves : Finset (Γ × FreeGroup (Fin l)) := insert 1 (Δ.image (·, 1) ∪ .image (1, .of ·) .univ)

namespace Gives

variable {ν} {M : C} {J J' : ν.G → Coloured 𝒞 C} {j : ι → ∀ g, M ⟶ (J g).obj}

theorem mono (h : ν.Gives Δ c J j) (l : Δ ⊆ Δ') (le : c ≤ c') : ν.Gives Δ' c' J j :=
  let ⟨U, V, S, d, r, b, h⟩ := h
  ⟨U, V, S, d, r, fun g => ⟨(b g).1.trans le, (b g).2.1.trans le, (b g).2.2.mono l le fun _ => .rfl⟩, h⟩

theorem comp (h : ν.Gives Δ c J j) (t : κ → ι) (f : κ → ∀ g, J g ⟶ J' g) : ν.Gives Δ c J' fun x g => j (t x) g ≫ (f x g).f :=
  let ⟨U, V, S, d, r, b, fwd, bwd⟩ := h
  ⟨U, V, S, d, fun x g => r (t x) g ≫ f x g, b, fun m => (fwd m).imp fun _ e => ⟨e.1, fun _ _ => by rw [Coloured.comp_f, ap_comp, ap_comp, e.2]⟩,
    fun u s => (bwd u s).imp fun _ e _ _ => by rw [Coloured.comp_f, ap_comp, ap_comp, e]⟩

theorem defined [Finite ι] (h : ν.Gives Δ (c / Fintype.card ν.G) J j) (inj : ∀ m, (∀ x g, ap (j x g) m = 0) → m = 0) :
    Defined (moves Δ l) (c + c) (ν.sum J) fun x => biproduct.lift (j x) := by
  obtain ⟨U, V, S, d, r, b, fwd, bwd⟩ := h
  choose dU dV W f dW loc eq using b
  choose t map sum using loc
  have vertices : Cut (moves Δ l) c (ν.sum U) fun u => ∀ g, S g (ap (biproduct.π (fun g => (U g).obj) g) u) := by
    refine ⟨ν.sum W, ∑ γ ∈ Δ, biproduct.map (t · γ), ν.density_sum dW, isLocal_sum fun γ m => isLocal_of_isMap (γ := (γ, 1))
      (fun B => biproduct.hom_ext _ _ fun g => by simp [slices_smul, map g γ _]) (by simp [moves, m]), fun u => .trans (forall_congr' fun g => ?_) pi_eq_zero.symm⟩
    rw [eq, ← ap_comp, ← ap_comp]
    simp only [sum, Preadditive.sum_comp, Preadditive.comp_sum, biproduct.map_π]
  have edges : Cut (moves Δ l) c (ν.sum U) fun u => ∀ g, ∑ a, ap (d a g).f (ap (biproduct.π (fun g => (U g).obj) _) u) = 0 := by
    refine ⟨ν.sum V, ∑ a, biproduct.lift fun g => biproduct.π (fun g => (U g).obj) _ ≫ (d a g).f, ν.density_sum dV,
      isLocal_sum fun a _ => isLocal_of_isMap (γ := (1, .of a)) (fun B => biproduct.hom_ext _ _ fun g => by simp [slices_smul, perm, (d a g).comm])
        (by simp [moves]), fun u => .trans (forall_congr' fun g => ?_) pi_eq_zero.symm⟩
    rw [← ap_comp, Preadditive.sum_comp]; simp only [biproduct.lift_π]; simp only [ap_sum, ap_comp]
  have key {m u x} : ap (biproduct.lift (j x)) m = ap (biproduct.map fun g => (r x g).f) u ↔
      ∀ g, ap (j x g) m = ap (r x g).f (ap (biproduct.π (fun g => (U g).obj) g) u) := by
    rw [← sub_eq_zero, pi_eq_zero]; simp only [map_sub, ← ap_comp, biproduct.lift_π, biproduct.map_π, sub_eq_zero]
  refine (vertices.and edges).defined (by linarith [ν.density_sum dU, (ν.sum U).density_nonneg])
    (fun x => ⟨biproduct.map fun g => (r x g).f, fun B => biproduct.hom_ext _ _ fun g => by simp [(r x g).comm]⟩) (by simp [moves])
    (fun m z => inj m fun x => (lift_eq_zero ..).1 (z x)) (fun m => ?_) fun u s => (bwd _ fun g => ⟨s.1 g, s.2 g⟩).imp fun m e x => key.2 (e x)
  obtain ⟨u, s, e⟩ := fwd m
  obtain ⟨v, q⟩ := exists_pi u
  obtain rfl := funext q
  exact ⟨v, forall_and.1 s, fun x => key.2 (e x)⟩

end Gives

end Net

end

end ArthurParameters.Tower.Match
