import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.TateDistributions
import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.SteenrodCube
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Basic.Action
noncomputable section
open scoped Classical
open Function Matrix
set_option linter.unusedSectionVars false
namespace ArtinAllFields.SphereSpectrum.BrauerQuotient.K
open Kron
open ArtinSoluble.Z.K (Af Pl idem cob prism)
variable {p : ℕ} [Fact p.Prime] {E J J₀ R : Type} [Field E] [NumberField E] [Fintype J] [DecidableEq J] [Fintype J₀] [DecidableEq J₀] [CommRing R]
  {Γ Γ' V V' X : Type} {P : Set (Pl E)} {χ : Eˣ →* R} {a : Γ → V → V} {ρ : Γ → GL J E} {F : V → Submodule E (J → E)} {U : Set (J → Af E)}
  {x : List V → Set (J → Af E) → R} {τ : GL J E}

variable (P) in
def mv (γ : GL J E) (U : Set (J → Af E)) : Set (J → Af E) := act P γ '' U

theorem mv_eq (γ : GL J E) : mv P γ U = act P γ⁻¹ ⁻¹' U := image_act ..
@[simp] theorem mv_one : mv P (1 : GL J E) = id := by ext1; simp [mv]
theorem mv_mv (γ δ : GL J E) : mv P γ (mv P δ U) = mv P (γ * δ) U := by simp only [mv, Set.image_image, act_mul]

theorem mv_iterate (γ : GL J E) (j : ℕ) : (mv P γ)^[j] = mv P (γ ^ j) := by
  induction j with
  | zero => simp
  | succ j ih => ext1; simp [ih, mv_mv, pow_succ]

@[simp] theorem test_mv {γ : GL J E} : IsTest (punct P) (mv P γ U) ↔ IsTest (punct P) U := by
  have (γ : GL J E) {U} (t : IsTest (punct P) U) : IsTest (punct P) (mv P γ U) := t.image (actHomeo P γ) fun y => (act_mem_punct P γ y).2
  exact ⟨fun t => by simpa [mv_mv] using this γ⁻¹ t, this γ⟩

theorem translate_mem_supportedDistributions {μ 𝓕} (γ : GL J E) (h : μ ∈ ds R (punct P) (stable P (List.map (Submodule.map γ.val.mulVecLin) 𝓕))) :
    (fun U => μ (mv P γ U)) ∈ ds R (punct P) (stable P 𝓕) :=
  ⟨h.1.image (actHomeo P γ) fun y => (act_mem_punct P γ y).2, fun U k => h.2 _ fun t => Set.disjoint_left.2 <| by
    rintro _ ⟨y, m, rfl⟩; rw [act_mem_stable]; exact Set.disjoint_left.1 (k (test_mv.1 t)) m⟩

variable (P χ a ρ F) in
def cochains : AddSubgroup (List V → Set (J → Af E) → R) where
  carrier := {x | x [] = 0 ∧ (∀ s : List V, x s ∈ ds R (punct P) (stable P (s.map F))) ∧
    ∀ γ (s : List V) U, χ (ρ γ).det * x (s.map (a γ)) (mv P (ρ γ) U) = x s U}
  zero_mem' := by simp
  add_mem' x y := ⟨by simp [x.1, y.1], fun s => add_mem (x.2.1 s) (y.2.1 s), by simp [mul_add, x.2.2, y.2.2]⟩
  neg_mem' x := ⟨by simp [x.1], fun s => neg_mem (x.2.1 s), by simp [x.2.2]⟩

theorem piece_mem (q : List V → X) (hq : ∀ γ s, q (List.map (a γ) s) = q s) (x : X → List V → Set (J → Af E) → R)
    (h : ∀ i, x i ∈ cochains P χ a ρ F) : (fun s => x (q s) s) ∈ cochains P χ a ρ F :=
  ⟨(h _).1, fun s => (h _).2.1 s, fun γ s U => by simp only [hq, (h _).2.2]⟩

theorem comap_mem {a' : Γ' → V' → V'} {ρ' F'} (h : x ∈ cochains P χ a ρ F) (u : V' → V) (q : Γ' → Γ) (hF : ∀ v, F (u v) = F' v)
    (ha : ∀ γ v, u (a' γ v) = a (q γ) (u v)) (hρ : ∀ γ, ρ (q γ) = ρ' γ) : (fun s => x (List.map u s)) ∈ cochains P χ a' ρ' F' :=
  ⟨h.1, fun s => by simpa [comp_def, hF] using h.2.1 (s.map u), fun γ s => by simpa [comp_def, ha, hρ] using h.2.2 (q γ) (s.map u)⟩

variable (P χ a ρ F) in
theorem isClass {f : V → V} (hf : f^[p] = id) (hτ : τ ^ p = 1) (φ : Γ → Γ) (hF : ∀ v, F (f v) = (F v).map τ.val.mulVecLin)
    (ha : ∀ γ v, f (a γ v) = a (φ γ) (f v)) (hρ : ∀ γ, ρ (φ γ) = τ * ρ γ * τ⁻¹) : IsClass (p := p) f (mv P τ) (cochains P χ a ρ F) where
  hf := hf
  hg := by simp [mv_iterate, hτ]
  cob x h := ⟨rfl, fun s => ArtinSoluble.Z.K.cob_mem fun t l _ => supportedDistributions_mono (stable_mono P (List.map_subset _ l)) (h.2.1 t), fun γ s U => by
    simp only [ArtinSoluble.Z.K.cob_apply, ArtinSoluble.Z.K.cob_map, ← ArtinSoluble.Z.K.cob_mul, h.2.2]⟩
  act x h := ⟨by ext; simp [h.1], fun s => translate_mem_supportedDistributions τ (by simpa [comp_def, hF] using h.2.1 (s.map f)), fun γ s U => by
    simpa [comp_def, ha, hρ, mv_mv] using h.2.2 (φ γ) (s.map f) (mv P τ U)⟩
  len := piece_mem _ (by simp)

theorem prism_mul (r : R) (u v : V' → V) (c : List V → R) (s) : r * prism u v c s = prism u v (fun t => r * c t) s :=
  ArtinSoluble.Z.K.map_prism (AddMonoidHom.mulLeft r) ..

theorem prism_ev (u v : V' → V) (c : List V → X → R) (s) : (fun U => prism u v (c · U) s) = prism u v c s :=
  funext fun U => (ArtinSoluble.Z.K.map_prism (Pi.evalAddMonoidHom (fun _ => R) U) ..).symm

theorem prism_semiconj {u v : V' → V} {f' f} (hu : Semiconj u f' f) (hv : Semiconj v f' f) (c : List V → R) (s) :
    prism u v c (List.map f' s) = prism u v (fun t => c (t.map f)) s := by rw [prism_pre, prism_post, hu.comp_eq, hv.comp_eq]

theorem prism_mem {r : V → V} (hF : ∀ v, F (r v) = F v) (ha : ∀ γ, Semiconj r (a γ) (a γ)) (h : x ∈ cochains P χ a ρ F) :
    (fun s U => prism id r (x · U) s) ∈ cochains P χ a ρ F := by
  refine ⟨rfl, fun s => ?_, fun γ s U => by simp only [prism_semiconj .id_left (ha γ), prism_mul, h.2.2]⟩
  beta_reduce; rw [prism_ev]
  refine ArtinSoluble.Z.K.prism_mem fun t l _ => supportedDistributions_mono (stable_mono P (List.forall_mem_map.2 fun v m => ?_)) (h.2.1 t)
  obtain ⟨w, k, rfl | rfl⟩ := l v m 
  exacts [List.mem_map_of_mem k, hF w ▸ List.mem_map_of_mem k]

section
variable [Group Γ] {ρ : Γ →* GL J E} (fr : V → Γ) (hr : ∀ γ v, fr (a γ v) = γ * fr v)
include hr

theorem exists_ext (mul : ∀ γ δ v, a γ (a δ v) = a (γ * δ) v) (one : ∀ v, a 1 v = v) (hF : ∀ γ v, F (a γ v) = (F v).map (ρ γ).val.mulVecLin)
    (h : ∀ s, x s ∈ ds R (punct P) (stable P (s.map F))) : ∃ y ∈ cochains P χ a ρ F, ∀ v s, fr v = 1 → y (v :: s) = x (v :: s) := by
  refine ⟨fun s => s.head?.elim 0 fun v U => χ (ρ (fr v)⁻¹).det * x (s.map (a (fr v)⁻¹)) (mv P (ρ (fr v)⁻¹) U), ⟨rfl, fun s => ?_, fun γ s U => ?_⟩,
    fun v s e => by simp [e, show a 1 = id from funext one]⟩
  · beta_reduce
    cases s.head? with
    | none => exact zero_mem _
    | some v => exact Submodule.smul_mem _ _ (translate_mem_supportedDistributions _ (by simpa only [List.map_map, comp_def, hF] using h (s.map (a (fr v)⁻¹))))
  · simp only [List.head?_map]
    cases s.head? with
    | none => simp
    | some v => simp [hr, mv_mv, comp_def, mul, ← mul_assoc, -map_mul, ← χ.map_mul, ρ.map_mul, GeneralLinearGroup.det.map_mul]

theorem zero_of_head (h : x ∈ cochains P χ a ρ F) {s : List V} (z : ∀ γ v t, fr v = 1 → (v :: t).length = s.length → x (v :: t) (mv P (ρ γ) U) = 0) :
    x s U = 0 := by
  cases s with
  | nil => simp [h.1]
  | cons v s => rw [← h.2.2 (fr v)⁻¹, List.map_cons, z _ _ _ (by simp [hr]) (by simp), mul_zero]

end

variable (E) in
def coord {n : ℕ} (o : Fin n ≃ J) (T : Finset (Fin n)) : Submodule E (J → E) := .span E ((fun i => Pi.single (o i) 1) '' T)

theorem mem_coord {n : ℕ} {o : Fin n ≃ J} {T v} : v ∈ coord E o T ↔ ∀ j, o.symm j ∉ T → v j = 0 := by
  have := (Pi.basisFun E J).mem_span_image (m := v) (s := o '' T)
  simp only [Set.image_image, Pi.basisFun_apply] at this
  rw [coord, this]; simp [Set.subset_def, not_imp_comm]

theorem face_disjoint {n : ℕ} (o : Fin n ≃ J) {s} (h : Face s) (ne : s ≠ []) {y : J → Af E} (m : ∀ j, y j ∈ punct P) :
    y ∉ stable P (s.map (coord E o)) := fun k => by
  obtain ⟨i, b, e⟩ := h.resolve_left ne
  by_cases c : b
  · refine (m (o i)).1 ?_
    simpa using k.1 (Pi.single (o i) 1) (List.forall_mem_map.2 fun T l => Submodule.subset_span ⟨i, (e T l).2 c, rfl⟩)
  · refine (m (o i)).2 ?_
    simpa using k.2 (Pi.single (o i) 1) (List.forall_mem_map.2 fun T l v m => by simpa using mem_coord.1 m (o i) (by simpa [e T l]))

end ArtinAllFields.SphereSpectrum.BrauerQuotient.K
