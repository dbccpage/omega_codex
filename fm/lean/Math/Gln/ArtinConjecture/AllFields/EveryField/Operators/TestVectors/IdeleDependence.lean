import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.InducedModule.LocalOperator
noncomputable section
open scoped Classical Pointwise
open Matrix Module Topology Function
namespace ArtinAllFields.EF.Op.TestVectors₂
open Ch ArtinAllFields.Cx Lc
open scoped ArtinAllFields.Cx.Tr
open Tr (off mem_off)
variable {p N : ℕ} [Fact p.Prime] {K R A₀ A B 𝒟 G M : Type} [Field K] [NumberField K] [CommRing R] [CommRing A₀] [CommRing A] [Algebra A₀ A] [Ring B] [Algebra R B]
  [AddCommGroup 𝒟] [Module A₀ 𝒟] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup M] [Module R M] {X : Side p K} {S 𝔲 : Set (Pl K)}
  {L : At N G 𝔲} {J : Subgroup G} {σ H : G → B} {r : Representation A₀ (G × G) 𝒟} {v v' : 𝒟 →+ B} {𝒟₀ : Type} [AddCommGroup 𝒟₀]
  (ι : (Af K)ˣ → 𝒟₀ →+ 𝒟) (ρ : Representation ℤ (GeneralLinearOver K N × GeneralLinearOver K N) 𝒟₀)

variable (X S L J) in
def At.Lvl (U : Subgroup (GA K N)) : Prop := IsLvl X S 𝔲 U ∧ ∀ a, a ∈ off (S \ 𝔲) U ↔ L.loc a ∈ J ∧ a ∈ off S (cong p K N)

variable (X S L r v) in
structure IsCl : Prop where
  smooth : IsLocallyConstant fun x g D => v (r g (ι x D))
  unram : ∀ x u, IsSUnit S u → ∀ g D, v (r g (ι (x * part Sᶜ u) D)) = v (r g (ι x D))
  eqv : ∀ (γ : GeneralLinearOver K N × GeneralLinearOver K N) x g D,
    v (r g (ι (x * part 𝔲ᶜ (princ (γ.1.det / γ.2.det))) (ρ γ D))) = v (r g (r (L.loc (X.emb γ.1), L.loc (X.emb γ.2)) (ι x D)))

variable (S L J σ r v) in
structure IsMu (c : Ker N N K 𝒟₀) (c₀ : Ker N N K A) (la : (Af K)ˣ → A) (ℓ : A →+ R) (m : Set G → 𝒟₀ →+ A) (m' : 𝒟 → Set G → R) : Prop where
  dist : ∀ D, Kron.IsDist .univ (m · D)
  box : ∀ s Y U, Kron.IsTest (invOn N S) Y → Kron.IsTest .univ U → c₀ s (L.box Y U) = m U (c s Y)
  int : IsInt J σ r v m'
  eq : ∀ x, part 𝔲 x = 1 → ∀ D U, Kron.IsTest .univ U → m' (ι x D) U = ℓ (integ (m · D) (U.indicator fun g => la (x / (L.inc g).det)))

variable {ι ρ}

theorem IsCl.comb (h : IsCl X S L r v ι ρ) (h' : IsCl X S L r v' ι ρ) (a : R) : IsCl X S L r (a • v + v') ι ρ :=
  ⟨h.1.comp₂ h'.1 (a • · + ·), fun x u k => by simp [h.2 x u k, h'.2 x u k], fun γ x g D => congrArg₂ (a • · + ·) (h.3 γ x g D) (h'.3 γ x g D)⟩

theorem IsCl.conv (h : IsCl X S L r v ι ρ) (e : ∀ D, v' D = ∑ᶠ q : G ⧸ J, H q.out⁻¹ * v (r (q.out⁻¹, 1) D)) : IsCl X S L r v' ι ρ := by
  have e (g D) : v' (r g D) = ∑ᶠ q : G ⧸ J, H q.out⁻¹ * v (r ((q.out⁻¹, 1) * g) D) := by simp [e]
  refine ⟨?_, fun x u k _ _ => by simp only [e, h.2 x u k], fun _ _ _ _ => by simp only [e, h.3]⟩
  simp only [e]
  exact h.1.comp fun F g D => ∑ᶠ q : G ⧸ J, H q.out⁻¹ * F ((q.out⁻¹, 1) * g) D

end ArtinAllFields.EF.Op.TestVectors₂
