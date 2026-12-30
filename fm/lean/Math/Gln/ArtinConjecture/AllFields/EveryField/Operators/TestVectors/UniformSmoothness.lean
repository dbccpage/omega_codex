import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.CoefficientMaps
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
  {t : Test N K 𝒟 V W} {f : GA K N → V} {s : List (SubspaceFlagVertex K N)} {S₀ : Set (Pl K)}

theorem isTest_coeffTest_le {A : Type} [CommRing A] (sub : S₀ ⊆ S) (lev : IsLev p S) {χ : Kˣ →* A} {la} (h : IsTwFn S χ la) (ℓ : A →+ R) {π : Submodule R (GA K N → V)}
    (e : V →ₗ[R] W) (target : ∀ g, ∀ f ∈ 𝒮₁, (fun a => f (g * a)) ∈ 𝒮₁) (cut : ∀ b, ∀ f ∈ 𝒮₁, cutAt S (cong p K N) b f ∈ 𝒮₁) :
    (∀ f ∈ coef S₀ (cong p K N) π, e ∘ f ∈ 𝒮₁) → IsTest X S ∅ (cong p K N) (coeffTest la ℓ e) (chi χ) (coef S₀ (cong p K N) π) 𝒮₁ := by
  rw [BorelIwasawa.coef_enlarge sub isLv_congruence_group]; exact isTest_coeffTest lev h ℓ e target cut

variable (X)

theorem isTest_coeff_le {A : Type} [CommRing A] (sub : S₀ ⊆ S) (lev : IsLev p S) {χ : Kˣ →* A} {la} (h : IsTwFn S χ la) (ℓ : A →+ R)
    (π : Submodule R (GA K N → W)) : IsTest X S ∅ (cong p K N) (coeffTest la ℓ .id) (chi χ) (coef S₀ (cong p K N) π) (coef S₀ (cong p K N) π) := by
  rw [BorelIwasawa.coef_enlarge sub isLv_congruence_group]; exact isTest_coeff X lev h ℓ _

include X in
theorem uniform {Y : Type} {la : (Af K)ˣ → Y} (h : IsClassFn S la) : IsLocallyConstant fun y x => la (x * y) := (IsLocallyConstant.iff_eventually_eq _).2 fun y => by
  obtain ⟨T, hT⟩ := X.finite_classes (isOpen_cong (p := p) (N := 1))
  have := ((T.finite_toSet.isCompact.mul (isCompact_cong (p := p))).image (continuous_cls X)).eventually_forall_of_forall_eventually
      (x₀ := y) (P := fun z x => la (x * z) = la (x * y)) fun x _ => by
    filter_upwards [(h.1.comp_continuous (continuous_snd.mul continuous_fst)).eventually_eq (y, x),
      (h.1.comp_continuous (continuous_snd.mul_const y)).eventually_eq (y, x)] with _ a b using a.trans b.symm
  refine this.mono fun z e => funext fun x => ?_
  obtain ⟨a, rfl⟩ : ∃ a : GA K 1, X.cls a = x := ⟨X.nat (GeneralLinearGroup.scalar _ x), by simp [Side.cls, X.nat_nat]⟩
  obtain ⟨γ, u, m, k⟩ := hT a
  simpa only [map_mul, X.cls_emb, mul_rotate (princ _), h.princ] using e _ ⟨_, ⟨_, k, _, inv_mem m, mul_inv_cancel_right _ _⟩, rfl⟩

end ArtinAllFields.EF.Op.TestVectors₂
