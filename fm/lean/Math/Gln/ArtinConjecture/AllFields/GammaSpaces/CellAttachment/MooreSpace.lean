import Gln.ArtinConjecture.AllFields.GammaSpaces.CellAttachment.Retractions
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology HomologicalComplex
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Cell

open SimplexCategory (δ)
open scoped Classical

structure MooreSpaceData (G E : Type) [Group G] [MulAction G E] where
  o : E
  φ : E → E
  ψ : E → E
  smul_o (g : G) : g • o = o
  φ_smul (g : G) (e) : φ (g • e) = g • φ e
  ψ_smul (g : G) (e) : ψ (g • e) = g • ψ e

variable {Γ A R E M : Type} [Group Γ] [CommGroup A] [CommRing R] [MulAction (Γ × A) E] [AddCommGroup M] [Module R M]

lemma low_of_not_mono {X : SimplicialGSet (Γ × A)} {m : ℕ} {n} {θ : ⦋m + 1⦌ ⟶ n} (h : ¬ Mono θ) (x) : Low X m (X.face θ x) := by
  obtain ⟨i, η, rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective θ (mt SimplexCategory.mono_iff_injective.2 h)
  exact ⟨_, SimplexCategory.σ i, X.face η x, le_rfl, by simp⟩

lemma Low.exact {X : SimplicialGSet (Γ × A)} {m : ℕ} {n} {x : X.S n} : Low X m x → ∃ (θ : n ⟶ ⦋m⦌) (y : _), X.face θ y = x := by
  rintro ⟨k, θ, y, h, rfl⟩
  induction m, h using Nat.le_induction with
  | base => exact ⟨θ, y, rfl⟩
  | succ m _ ih =>
    obtain ⟨η, z, h⟩ := ih
    exact ⟨η ≫ δ (Fin.succ 0), X.face (SimplexCategory.σ 0) z, by rw [X.face_face, Category.assoc, SimplexCategory.δ_comp_σ_succ, Category.comp_id, h]⟩

namespace MooreSpaceData
variable (D : MooreSpaceData (Γ × A) E) (m : ℕ) (χ : A →* R)

def label (e : E) (θ : ⦋m + 1⦌ ⟶ ⦋m + 2⦌) : E :=
  if θ = δ (Fin.succ 0) then e else if θ = δ 0 then D.φ e else if θ = δ (Fin.succ 0).succ then D.ψ e else D.o

lemma label_smul (g : Γ × A) (e θ) : D.label m (g • e) θ = g • D.label m e θ := by
  unfold label; split_ifs <;> simp [D.φ_smul, D.ψ_smul, D.smul_o]

def V : SimplicialGSet (Γ × A) :=
  sub { S n := (⦋m + 1⦌ ⟶ n) → E, face η x θ := x (θ ≫ η) }
    (fun n => ⟨{x | ∃ (e : E) (η : n ⟶ _), ∀ θ, x θ = D.label m e (θ ≫ η)}, fun g _ ⟨e, η, h⟩ =>
      ⟨g • e, η, fun θ => by rw [label_smul, ← h]; rfl⟩⟩) fun _ _ ζ _ ⟨e, η, h⟩ => ⟨e, ζ ≫ η, fun θ => h (θ ≫ ζ)⟩

def rel (e : E) : (D.V m).S ⦋m + 2⦌ := ⟨D.label m e, e, 𝟙 _, by simp⟩
def cell (e : E) : (D.V m).S ⦋m + 1⦌ := (D.V m).face (δ (Fin.succ 0)) (D.rel m e)
def val (x : (D.V m).S ⦋m + 1⦌) : E := x.1 (𝟙 _)

lemma rel_smul (g : Γ × A) (e) : D.rel m (g • e) = g • D.rel m e := Subtype.ext (funext (D.label_smul m g e))
lemma cell_smul (g : Γ × A) (e) : D.cell m (g • e) = g • D.cell m e := by simp [cell, rel_smul]
lemma val_cell (e) : D.val m (D.cell m e) = e := if_pos (Category.id_comp _)

variable {D m}
lemma exists_rel {n} (x : (D.V m).S n) : ∃ e η, x = (D.V m).face η (D.rel m e) := let ⟨e, η, h⟩ := x.2; ⟨e, η, Subtype.ext (funext h)⟩

lemma ext {n} {x y : (D.V m).S n} (h : ∀ θ, Mono θ → x.1 θ = y.1 θ) : x = y := by
  refine Subtype.ext (funext fun θ => (_root_.em _).elim (h θ) fun hθ => ?_)
  have this (x : (D.V m).S n) : x.1 θ = D.o := by
    obtain ⟨e, η, h⟩ := x.2
    have this (i) : θ ≫ η ≠ δ i := fun h => hθ (mono_of_mono_fac h)
    simp [h, label, this]
  rw [this, this]

lemma low_eq {n} (h : n.len ≤ m) (x y : (D.V m).S n) : x = y :=
  ext fun θ _ => absurd ((SimplexCategory.len_le_of_mono θ).trans h) m.not_succ_le_self

lemma cell_val (x) : D.cell m (D.val m x) = x := ext fun θ _ => by rw [SimplexCategory.eq_id_of_mono θ]; exact D.val_cell m _

variable (D m)
lemma cell_surjective : Function.Surjective (D.cell m) := fun x => ⟨_, cell_val x⟩

lemma dim : Dim (D.V m) (m + 2) := fun _ x => let ⟨_, η, h⟩ := exists_rel x; ⟨_, η, _, le_rfl, h.symm⟩

def base : pt ⟶ D.V m where
  f _ := (D.V m).face (SimplexCategory.const _ _ 0) (D.rel m D.o)
  smul g _ := by rw [← SimplicialGSet.face_smul, ← rel_smul, D.smul_o]

lemma relFree (h : ∀ (g : Γ × A) (e : E), g.1 ≠ 1 → g • e = e → ∀ g' : Γ × A, g' • e = e) : RelFree (D.base m) :=
  ⟨fun _ _ _ _ => rfl, fun g y hg e => .inl fun _ => ext fun θ _ => h g (y.1 θ) hg (congrArg (·.1 θ) e) _⟩

lemma exists_map {U : SimplicialGSet (Γ × A)} (hU : Dim U (m + 1)) (c : U.S ⦋m + 1⦌ → E) (hc : ∀ (g : Γ × A) x, c (g • x) = g • c x)
    (h₀ : ∀ x, Low U m x → c x = D.o) : ∃ q : U ⟶ D.V m, ∀ x, q.f x = D.cell m (c x) := by
  refine ⟨⟨fun x => ⟨fun θ => c (U.face θ x), ?_⟩, fun η x => ext fun θ _ => congrArg c (U.face_face θ η x),
    fun g x => ext fun θ _ => (congrArg c (U.face_smul θ g x)).trans (hc g _)⟩,
    fun x => (cell_val _).symm.trans (congrArg (D.cell m ∘ c) (U.face_id _ x))⟩
  obtain ⟨η, y, rfl⟩ := (hU _ x).exact
  refine ⟨c y, η ≫ δ (Fin.succ 0), fun θ => ?_⟩
  simp only [SimplicialGSet.face_face, ← Category.assoc]
  generalize θ ≫ η = ζ
  by_cases h : Mono ζ
  · simp [SimplexCategory.eq_id_of_mono ζ, label]
  · have this (i j) : ζ ≫ δ i ≠ δ j := fun e => h (mono_of_mono_fac e)
    simp [label, this, h₀ _ (low_of_not_mono h y)]

def c (e : E) : ((C χ).obj (D.V m)).X (m + 1) := gen χ _ (D.cell m e)

lemma c_smul (a : A) (e : E) : D.c m χ (((1 : Γ), a) • e) = χ a • D.c m χ e := by rw [c, cell_smul, gen_smul, c]

lemma lift (f : E → M) (h : ∀ (a : A) e, f (((1 : Γ), a) • e) = χ a • f e) : ∃ g : _ →ₗ[R] M, ∀ e, g (D.c m χ e) = f e :=
  (exists_lift χ _ (f ∘ D.val m) fun a x => h a (D.val m x)).imp fun g h e => by simp [c, h, val_cell]

variable {D m χ} in
lemma c_eq (f g : ((C χ).obj (D.V m)).X (m + 1) →ₗ[R] M) (h : ∀ e, f (D.c m χ e) = g (D.c m χ e)) (z) : f z = g z :=
  lin_eq f g ((D.cell_surjective m).forall.2 h) z

variable [Nontriv χ]

lemma d_rel (e : E) : ((C χ).obj _).d (m + 2) (m + 1) (gen χ _ (D.rel m e)) = D.c m χ (D.φ e) + D.c m χ (D.ψ e) - D.c m χ e := by
  have h (θ) : gen χ _ ((D.V m).face θ (D.rel m e)) = D.c m χ (D.label m e θ) :=
    congrArg _ ((cell_val _).symm.trans (congrArg (D.cell m ∘ D.label m e) (Category.id_comp θ)))
  have h₀ : D.c m χ D.o = 0 := IsScalarFixedSimplex.gen χ fun a => by rw [← cell_smul, D.smul_o]
  simp only [d_gen, h, Fin.sum_univ_succ, label, SimplexCategory.δ_injective.eq_iff, Fin.ext_iff, Fin.val_succ, Fin.val_zero]
  simp [h₀]; abel

lemma exists_rels : ∃ r : _ →ₗ[R] ((C χ).obj (D.V m)).X (m + 2), (∀ e, r (D.c m χ e) = gen χ _ (D.rel m e)) ∧
    ∀ z, ∃ w, (P χ _).f _ (r w) = (P χ _).f _ z ∧ ((C χ).obj _).d _ (m + 1) (r w) = ((C χ).obj _).d _ _ z := by
  obtain ⟨r, hr⟩ := D.lift m χ (fun e => gen χ _ (D.rel m e)) (by simp [rel_smul, gen_smul])
  have h₁ : ∀ z, (P χ (D.V m)).f (m + 1) z = z := apply_P .id <| by
    rintro _ ⟨n, θ, y, h, rfl⟩; exact IsScalarFixedSimplex.gen χ fun a => by rw [← SimplicialGSet.face_smul, low_eq h (_ • y) y]
  refine ⟨r, hr, fun z => ?_⟩
  obtain ⟨w, hw⟩ := lin_mem ((P χ (D.V m)).f (m + 2)).hom (LinearMap.range (((P χ _).f _).hom ∘ₗ r)) (fun x => by
    obtain ⟨e, η, rfl⟩ := exists_rel x
    by_cases h : Mono η
    · exact ⟨D.c m χ e, by simp [SimplexCategory.eq_id_of_mono η, hr]⟩
    · exact ⟨0, (map_zero _).trans (P_low χ (low_of_not_mono h _)).symm⟩) z
  exact ⟨w, hw, by simpa [d_map, h₁] using congrArg (((C χ).obj _).d _ (m + 1)) hw⟩

lemma apply_d (f : _ →ₗ[R] M) (h : ∀ e, f (D.c m χ (D.φ e)) + f (D.c m χ (D.ψ e)) = f (D.c m χ e)) (z) :
    f (((C χ).obj (D.V m)).d (m + 2) (m + 1) z) = 0 := by
  obtain ⟨r, hr, H⟩ := D.exists_rels m χ
  obtain ⟨w, -, hw⟩ := H z
  rw [← hw]
  exact c_eq (f ∘ₗ (((C χ).obj (D.V m)).d (m + 2) (m + 1)).hom ∘ₗ r) 0 (by simp [hr, d_rel, h]) w

theorem isZero {O : Type} [LinearOrder O] (ρ : E → O) (hρ : ∀ (g : Γ × A) e, ρ (g • e) = ρ e) (hφ : ∀ e, ρ e < ρ (D.φ e))
    (hψ : ∀ e, ρ e < ρ (D.ψ e)) (i : ℕ) (hi : i ≠ m + 1) : IsZero (((C χ).obj (D.V m)).homology i) := by
  obtain h | h | rfl : i ≤ m ∨ m + 2 < i ∨ i = m + 2 := by omega
  · exact isZero_twisted_homology_of_forall_dead χ fun x _ => low_eq h _ _
  · exact (D.dim m).isZero χ h
  refine isZero_of_cls fun z _ hz => hz.P.zero ?_
  obtain ⟨r, hr, H⟩ := D.exists_rels m χ
  obtain ⟨w, h₁, h₂⟩ := H z
  suffices w = 0 by simp [← h₁, this]
  rw [hz.d] at h₂
  choose π hπ using fun s : Finset O => D.lift m χ (fun e => if ρ e ∈ s then D.c m χ e else 0) (by simp [hρ, c_smul])
  have : ∀ᶠ s in Filter.atTop, π s w = w := lin_mem .id
    { carrier := {w | ∀ᶠ s in Filter.atTop, π s w = w}
      zero_mem' := .of_forall fun _ => map_zero _
      add_mem' := fun h h' => (Filter.Eventually.and h h').mono fun s h => by rw [map_add, h.1, h.2]
      smul_mem' := fun c _ h => Filter.Eventually.mono h fun s h => by rw [map_smul, h] }
    ((D.cell_surjective m).forall.2 fun e => (Filter.eventually_ge_atTop {ρ e}).mono fun s h =>
      (hπ s e).trans (if_pos (Finset.singleton_subset_iff.1 h))) w
  obtain ⟨s, hs⟩ := this.exists
  induction s using Finset.induction_on_min with
  | empty => exact hs.symm.trans (c_eq (π ∅) 0 (by simp [hπ]) w)
  | insert a s ha ih =>
    let Φ := ((((C χ).obj (D.V m)).d (m + 2) (m + 1)).hom ∘ₗ r + .id) ∘ₗ π (insert a s)
    have := c_eq (π s ∘ₗ Φ) (π (insert a s) ∘ₗ Φ) (fun e => by
      by_cases h : ρ e = a ∨ ρ e ∈ s
      · have : a ≤ ρ e := h.elim Eq.ge fun h => (ha _ h).le
        have e' : Φ (D.c m χ e) = D.c m χ (D.φ e) + D.c m χ (D.ψ e) := by simp [Φ, hπ, h, hr, d_rel]
        simp [e', hπ, (this.trans_lt (hφ e)).ne', (this.trans_lt (hψ e)).ne']
      · simp [Φ, hπ, h]) w
    exact ih (by simpa [Φ, hs, h₂] using this)

end MooreSpaceData

end ArtinAllFields.GammaSpaceModel.Cell
