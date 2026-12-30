import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Slope.Koszul
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFields.EF.An.SmallSlope
open Function
variable {R A B W W' α : Type} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R W']
  {a b κ π l u : R} {f : A →ₗ[R] B} {T : Module.End R B} {n : ℕ}

def near (f : A →ₗ[R] B) (a : R) : Submodule R B := (f.coprod (a • .id)).range.copy {y | ∃ x z, y = f x + a • z} (by ext; simp [eq_comm])

theorem near_smul {y} (h : y ∈ near f a) (d : b ∣ κ * a) : κ • y ∈ near f b := by
  obtain ⟨⟨x, z, rfl⟩, c, e⟩ := And.intro h d
  exact ⟨κ • x, c • z, by simp [smul_smul, e]⟩

def Retr (κ : R) (f : A →ₗ[R] B) : Prop := ∃ ψ : B →ₗ[R] A, ∀ x, ψ (f x) = κ • x

theorem geom (st : ∀ x, ∃ x', f x' = T (f x)) {x y} (h : f x = T y - l • y) (n : ℕ) : ∃ x, f x = (T ^ n) y - l ^ n • y := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨z, e⟩ := ih
    obtain ⟨z', e'⟩ := st z
    exact ⟨z' + l ^ n • x, by simp only [map_add, map_smul, e', e, h, map_sub, pow_succ', Module.End.mul_apply]; module⟩

variable (T l n) in
theorem geom' (y) : ∃ x, T x - l • x = (T ^ n) y - l ^ n • y := geom (f := T - l • 1) (x := y) (fun x => ⟨T x, by simp⟩) rfl n

theorem bij_sub (nil : IsNilpotent π) (E : Module.End R B) : Bijective fun y => y - π • E y :=
  (Module.End.isUnit_iff (1 - π • E)).1 (IsNilpotent.isUnit_one_sub (nil.imp fun n h => by rw [smul_pow, h, zero_smul]))

theorem inv_of [Module.Free R B] (nil : IsNilpotent π) (r : Retr κ f) (st : ∀ x, ∃ x', f x' = T (f x)) (sl : ∀ y, κ • (T ^ n) y ∈ near f (π * κ ^ 2 * l ^ n))
    (d : κ ^ 3 * l ^ n ∣ u) : Inv u f fun y => T y - l • y := by
  obtain ⟨ψ, r⟩ := r
  obtain ⟨c, rfl⟩ := d
  obtain ⟨s, E, e⟩ : ∃ (s : B →ₗ[R] A) (E : B →ₗ[R] B), κ • T ^ n = f ∘ₗ s + (π * κ ^ 2 * l ^ n) • E := by
    have b := Module.Free.chooseBasis R B
    choose x z h using sl
    exact ⟨b.constr R (x ∘ b), b.constr R (z ∘ b), b.ext fun i => by simp [h]⟩
  replace e (y) : κ • (T ^ n) y = f (s y) + (π * κ ^ 2 * l ^ n) • E y := congr($e y)
  refine ⟨fun x h => ?_, fun y => ?_, fun x y h => ?_⟩
  · have := r x
    rw [h, map_zero] at this
    linear_combination (norm := module) -(κ ^ 2 * l ^ n * c) • this
  · obtain ⟨z, hz⟩ := (bij_sub nil (κ • E)).2 ((κ ^ 2 * c) • y)
    obtain ⟨w, hw⟩ := geom' l T n (-κ • z)
    refine ⟨s z, w, ?_⟩
    rw [hw, map_smul]
    simp only [LinearMap.smul_apply] at hz
    linear_combination (norm := module) e z - (κ * l ^ n) • hz
  · obtain ⟨P, hP⟩ : ∃ P : B →ₗ[R] B, ∀ y, P y = κ • y - f (ψ y) := ⟨κ • .id - f ∘ₗ ψ, fun _ => rfl⟩
    have z (x) : P (f x) = 0 := by rw [hP, r, map_smul, sub_self]
    obtain ⟨x', h'⟩ := st (ψ y)
    obtain ⟨w, hw⟩ := geom st (l := l) (x := κ • x - x' + l • ψ y) (y := P y) (by simp only [hP, map_add, map_sub, map_smul, h, h']; module) n
    have : (κ * l ^ n) • P (P y) = (π * κ ^ 2 * l ^ n) • P (E (P y)) := by
      have a := congrArg P hw
      have b := congrArg P (e (P y))
      simp only [map_add, map_sub, map_smul, z] at a b
      linear_combination (norm := module) κ • a + b
    have pp : P (P y) = κ • P y := (congrArg P (hP y)).trans (by simp [z])
    have : (κ ^ 2 * l ^ n) • P y = 0 := (bij_sub nil (P ∘ₗ E)).1 <| by
      simp only [LinearMap.comp_apply, map_smul, map_zero, pp] at this ⊢
      linear_combination (norm := module) this
    exact ⟨(κ ^ 2 * l ^ n * c) • ψ y, by rw [hP] at this; rw [map_smul]; linear_combination (norm := module) c • this⟩

theorem inv_unit (nil : IsNilpotent π) (h : IsUnit T) (d : π * a ^ n ∣ l ^ n) (y) : (a • T y - l • y = 0 → a ^ n • y = 0) ∧ ∃ x, a ^ n • y = a • T x - l • x := by
  obtain ⟨c, e⟩ := d
  obtain ⟨S, bij, hS⟩ : ∃ S : Module.End R B, Bijective S ∧ ∀ y, ((a • T) ^ n) y - l ^ n • y = a ^ n • S y :=
    ⟨_, (Module.End.isUnit_iff _).1 (((nil.smul (-c)).map (algebraMap R (Module.End R B))).isUnit_add_left_of_commute (h.pow n) (Algebra.commutes _ _)), fun y => by
      simp only [smul_pow, e, LinearMap.add_apply, LinearMap.smul_apply, Module.algebraMap_end_apply, smul_eq_mul]; module⟩
  refine ⟨fun z => ?_, ?_⟩
  · obtain ⟨_, k⟩ := geom (f := (0 : B →ₗ[R] B)) (T := a • T) (x := 0) (by simp) z.symm n
    exact bij.1 (by rw [map_smul, ← hS, ← k]; simp)
  · obtain ⟨y, rfl⟩ := bij.2 y
    exact (geom' l (a • T) n y).imp fun x k => (k.trans (hS y)).symm

theorem of_sum (E : A ≃ₗ[R] α →₀ W) (E' : B ≃ₗ[R] α →₀ W') {φ : W →ₗ[R] W'} (h : ∀ x c, E' (f x) c = φ (E x c)) (r : Retr κ φ) :
    Retr κ f ∧ ∀ a y, (∀ c, κ • E' y c ∈ near φ a) → κ • y ∈ near f a := by
  obtain ⟨ψ, r⟩ := r
  refine ⟨⟨E.symm.toLinearMap ∘ₗ Finsupp.mapRange.linearMap ψ ∘ₗ E'.toLinearMap, fun x => E.injective (by ext; simp [h, r])⟩, fun a y m => ?_⟩
  choose x z m using m
  refine ⟨E.symm (.indicator (E' y).support fun c _ => x c), E'.symm (.indicator (E' y).support fun c _ => z c), E'.injective (Finsupp.ext fun c => ?_)⟩
  by_cases k : E' y c = 0
  · simp [h, k]
  · simp [h, k, m]

variable [Fintype α] {M M' : α → Type} [∀ a, AddCommGroup (M a)] [∀ a, Module R (M a)] [∀ a, AddCommGroup (M' a)] [∀ a, Module R (M' a)]
  {φ : ∀ a, M a →ₗ[R] M' a} {i : α} (bij : ∀ v ≠ i, Bijective (φ v))
include bij

theorem retr_tensor (r : Retr κ (φ i)) : Retr κ (PiTensorProduct.map φ) := by
  have (v : _) : Retr (if v = i then κ else 1) (φ v) := by
    split_ifs with h
    exacts [h ▸ r, ⟨(LinearEquiv.ofBijective _ (bij v h)).symm, by simp⟩]
  choose ψ h using this
  have : PiTensorProduct.map ψ ∘ₗ PiTensorProduct.map φ = κ • .id := PiTensorProduct.ext <| MultilinearMap.ext fun m => by
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, PiTensorProduct.map_tprod, h, MultilinearMap.map_smul_univ]; simp
  exact ⟨PiTensorProduct.map ψ, LinearMap.congr_fun this⟩

omit [Fintype α] in
theorem near_tensor {k : ∀ v, M' v →ₗ[R] M' v} (h : ∀ y, κ • k i y ∈ near (φ i) a) (w) : κ • PiTensorProduct.map k w ∈ near (PiTensorProduct.map φ) a := by
  induction w using PiTensorProduct.induction_on with
  | add _ _ a b => rw [map_add, smul_add]; exact add_mem a b
  | smul_tprod r m =>
    rw [map_smul, smul_comm, PiTensorProduct.map_tprod]
    obtain ⟨x, z, e⟩ := h (m i)
    have (v : _) : ∃ y, φ v y = update (fun v => k v (m v)) i (φ i x) v := by
      obtain rfl | n := eq_or_ne v i
      exacts [⟨x, by simp⟩, (bij v n).2 _]
    choose y hy using this
    refine Submodule.smul_mem _ _ ⟨PiTensorProduct.tprod R y, PiTensorProduct.tprod R (update (fun v => k v (m v)) i z), ?_⟩
    rw [PiTensorProduct.map_tprod, funext hy, ← MultilinearMap.map_update_smul, ← MultilinearMap.map_update_add, ← e, MultilinearMap.map_update_smul, update_eq_self i fun v => k v (m v)]

end ArtinAllFields.EF.An.SmallSlope
