import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.InducedModule.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestOperator
import Gln.ArtinConjecture.AllFields.EveryField.Operators.ZetaDefs
noncomputable section
open scoped Classical Pointwise
open Matrix Module Topology Function
namespace ArtinAllFields.EF.Op.TestVectors₂
open Ch ArtinAllFields.Cx Lc
open scoped ArtinAllFields.Cx.Tr
open Tr (off mem_off)
variable {p N g : ℕ} [Fact p.Prime] {K R 𝒟 V W W' M M' : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup 𝒟] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] [AddCommGroup W'] [AddCommGroup M] [AddCommGroup M'] {X : Side p K} {S 𝔲 : Set (Pl K)} {U : Subgroup (GA K N)}
  {ρ : Representation ℤ (GeneralLinearOver K N × GeneralLinearOver K N) 𝒟} {𝒮₂ : Submodule R (GA K N → V)} {𝒮₁ : Submodule R (GA K N → W)} {A : Set (Pos K)} {c : Ker N N K 𝒟}
  {t : Test N K 𝒟 V W} {f : GA K N → V} {s : List (SubspaceFlagVertex K N)} {θ : (GA K N → V) → GA K N → W}

theorem isMap_pt (w : V →ₗ[R] W) (m : ∀ f ∈ 𝒮₂, w ∘ f ∈ 𝒮₁) : (X.sys 𝒮₂ A).IsMap (X.sys 𝒮₁ A) id id (w ∘ ·) :=
  ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => by ext; simp, fun _ _ _ => by ext; simp⟩, fun _ _ _ _ _ => rfl, fun _ _ => m,
    fun s _ f _ z => mem_vanish.2 fun a al => by rw [List.map_id] at al; simp [mem_vanish.1 z a al]⟩

theorem isMap_of (hA : A = ∅ ∨ A = .univ) (lin : LinOn 𝒮₂ θ) (eqv : ∀ g f a, θ (fun a => f (g * a)) a = θ f (g * a)) (m : ∀ f ∈ 𝒮₂, θ f ∈ 𝒮₁) :
    (X.sys 𝒮₂ A).IsMap (X.sys 𝒮₁ A) id id θ := by
  refine ⟨fun _ _ => rfl, fun _ _ => lin, fun _ _ _ f _ => funext (eqv _ f), fun _ _ => m, fun s _ f _ z => mem_vanish.2 fun a al => ?_⟩
  rw [List.map_id] at al
  have (x y : Pos K) (h : x ∈ A) : y ∈ A := by obtain rfl | rfl := hA <;> exact h
  obtain rfl : f = 0 := funext fun b => z b fun F sh => (al F sh).imp_right (.imp_right (this _ _))
  rw [lin.zero]; rfl

theorem map_of (h : (X.sys 𝒮₂ A).IsMap (X.sys 𝒮₁ A) id id θ) (m : f ∈ 𝒮₂) : (X.sys 𝒮₂ A).map (X.sys 𝒮₁ A) id θ (Sys.of _ s f) = Sys.of _ s (θ f) := by
  rw [h.map_of m, List.map_id]

theorem map_mem (h : (X.sys 𝒮₂ A).IsMap (X.sys 𝒮₁ A) id id θ) (m : f ∈ 𝒮₂) : θ f ∈ 𝒮₁ := h.sub [default] (by simp) f m

theorem map_square [Module R W'] [Module R M] {𝒮' : Submodule R (GA K N → W')} {𝒮 : Submodule R (GA K N → M)} {θ' φ φ'} (a : (X.sys 𝒮₂ A).IsMap (X.sys 𝒮₁ A) id id θ)
    (b : (X.sys 𝒮₁ A).IsMap (X.sys 𝒮 A) id id φ) (a' : (X.sys 𝒮₂ A).IsMap (X.sys 𝒮' A) id id θ') (b' : (X.sys 𝒮' A).IsMap (X.sys 𝒮 A) id id φ')
    (e : ∀ f ∈ 𝒮₂, φ (θ f) = φ' (θ' f)) (x : (X.sys 𝒮₂ A).Ch) :
    (X.sys 𝒮₁ A).map (X.sys 𝒮 A) id φ (Sys.map _ _ id θ x) = (X.sys 𝒮' A).map _ id φ' (Sys.map _ _ id θ' x) := by
  induction x using Sys.Ch.ind with
  | add x y hx hy => simp only [map_add, hx, hy]
  | of s f m => rw [map_of a m, map_of a' m, map_of b (map_mem a m), map_of b' (map_mem a' m), e f m]

theorem IsFn.sum_corr_mul_right_eq_corr_sum {F : (Af K)ˣ → GA K N → M} (h : IsFn p S 𝔲 F) [Module R M] {Q : Type} [Fintype Q] (w : Q → Module.End R M) {e : Q → GA K N}
    (he : ∀ i, part Sᶜ (e i) = 1) : (fun z : Pt N N K => ∑ i, w i (corr X S 𝔲 F (z.1 * e i, z.2))) = corr X S 𝔲 fun x a => ∑ i, w i (F x (a * e i)) := by
  obtain ⟨T, c⟩ := h.car
  have c (i) : IsCarriedByLattices T fun x a => F x (a * e i) := fun q n x b => by simp only [mix_right (he i), c q n]
  ext z
  rw [IsCarriedByLattices.corr (Q := T) X fun q n x b => Finset.sum_eq_zero fun i _ => (congrArg (w i) (c i q n x b)).trans (map_zero _),
    Finset.sum_congr rfl fun i _ => by rw [corr_mul_right X (he i), (c i).corr X]]
  split_ifs
  · simp only [term_eq, map_sum, map_zsmul, Finset.smul_sum]; exact Finset.sum_comm
  · simp

theorem isTest_coeffTest {A : Type} [CommRing A] (lev : IsLev p S) {χ : Kˣ →* A} {la} (h : IsTwFn S χ la) (ℓ : A →+ R) {π : Submodule R (GA K N → V)} (e : V →ₗ[R] W)
    (target : ∀ g, ∀ f ∈ 𝒮₁, (fun a => f (g * a)) ∈ 𝒮₁) (cut : ∀ b, ∀ f ∈ 𝒮₁, cutAt S (cong p K N) b f ∈ 𝒮₁) (m : ∀ f ∈ coef S (cong p K N) π, e ∘ f ∈ 𝒮₁) :
    IsTest X S ∅ (cong p K N) (coeffTest la ℓ e) (chi χ) (coef S (cong p K N) π) 𝒮₁ where
  toIsLvl := isLvl_cong X lev (by simp)
  source _ _ m := BorelIwasawa.coef_left m _
  target := target
  cut := by rwa [Set.diff_empty]
  lin _ := ⟨fun _ _ _ _ => by ext; simp, fun r _ _ => by ext; simp [smul_comm r]⟩
  maps f k x D b := by rw [Set.diff_empty]; exact cut b _ (𝒮₁.smul_mem (ℓ (la x * D)) (m f k))
  smooth := h.smooth.comp fun c => coeffTest (fun _ => c) ℓ e 1
  unram x u k := by ext; simp [h.unram x u k]
  left f m := m.2.2.1.mono fun g k _ _ => by ext; simp [k]
  right f m u k _ _ := by ext; simp [m.2.1 u k]
  supp f m := m.2.2.2.imp fun _ => .imp_right fun z _ a n => by ext; simp [z a n]
  eqv f _ γ x a D := by
    have e (a b : GA K N) : mix (∅ : Set (Pl K)) (a, b) = b := ga_ext (by simp)
    simp only [coeffTest_apply, e, inv_mul_cancel_left, Set.compl_empty, part_univ, h.princ, chi_apply]
    rw [mul_mul_mul_comm, ← map_mul]; simp

variable (X) in
theorem isTest_coeff {A : Type} [CommRing A] (lev : IsLev p S) {χ : Kˣ →* A} {la} (h : IsTwFn S χ la) (ℓ : A →+ R)
    (π : Submodule R (GA K N → W)) : IsTest X S ∅ (cong p K N) (coeffTest la ℓ .id) (chi χ) (coef S (cong p K N) π) (coef S (cong p K N) π) := by
  refine isTest_coeffTest lev h ℓ _ (fun g _ m => BorelIwasawa.coef_left m g) (fun b f m => ?_) fun _ m => m
  convert Tr.carry_mem (isLv_congruence_group (p := p)) m b b using 1
  refine funext fun a => if_ctx_congr .rfl (fun k => ?_) fun _ => rfl
  rw [← m.2.1 _ (mem_off.1 k) (b * _), part_part, Set.inter_self, mul_assoc, part_mul_compl, mul_inv_cancel_left]

theorem coeffTest_map {A : Type} [CommRing A] [Module R M] [Module R W'] (la : (Af K)ˣ → A) (ℓ : A →+ R) (e : V →ₗ[R] W) (e' : M →ₗ[R] W') (w : W →ₗ[R] W')
    (f : GA K N → V) (f' : GA K N → M) (h : ∀ a, w (e (f a)) = e' (f' a)) (x) : coeffTest la ℓ e' x f' = fun a => w.toAddMonoidHom.comp (coeffTest la ℓ e x f a) := by
  ext; simp [h]

theorem IsTest.map_op [NeZero N] [Module R W'] {𝒮 : Submodule R (GA K N → W')} {t'} (h : IsTest X S 𝔲 U t ρ 𝒮₂ 𝒮₁) (h' : IsTest X S 𝔲 U t' ρ 𝒮₂ 𝒮)
    (hA : A = ∅ ∨ A = .univ) (hc : IsKer S 𝔲 c ρ) (w : W →ₗ[R] W') (k : ∀ f ∈ 𝒮₁, w ∘ f ∈ 𝒮) (e : ∀ f ∈ 𝒮₂, ∀ x, t' x f = fun a => w.toAddMonoidHom.comp (t x f a))
    (x : (X.sys 𝒮₂ A).Ch) : (X.sys 𝒮₁ A).map (X.sys 𝒮 A) id (w ∘ ·) (op X S 𝔲 U c t _ _ x) = op X S 𝔲 U c t' _ _ x := by
  induction x using Sys.Ch.ind with
  | add x y hx hy => simp only [map_add, hx, hy]
  | of s f m =>
    rw [h.op_of hA hc m, h'.op_of hA hc m]
    simp only [e f m]
    exact h.natural hc m _ (Sys.map _ _ id (w ∘ ·)).toAddMonoidHom (by simp) fun _ _ => map_of (isMap_pt w k)

end ArtinAllFields.EF.Op.TestVectors₂
