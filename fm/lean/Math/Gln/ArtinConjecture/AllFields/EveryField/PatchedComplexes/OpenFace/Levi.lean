import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.Vertex
noncomputable section
open scoped Classical Pointwise TensorProduct
open Matrix Function Topology Filter
namespace ArtinAllFields.EF.Sh.Face
open Ch _root_.ArtinAllFields.Cx Lc
variable {p n n' : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W] {X : Side p K}
  {S : Set (Pl K)} {b : Bool} {E E' : Set Bool} {π : Submodule R (GA K (n + n') → W)} {σ : Submodule R (LeviGroup n n' (Af K) → W)}
variable {W₁ W₂ : Type} [AddCommGroup W₁] [Module R W₁] [AddCommGroup W₂] [Module R W₂] {μ : W₁ →ₗ[R] W₂ →ₗ[R] W}
  {π₁ : Submodule R (GA K n → W₁)} {π₂ : Submodule R (GA K n' → W₂)}
open Cx.End (alexanderWhitney_eq_sum₂)

theorem lcoef_left {f} (h : f ∈ lcoef p S σ) (x : LeviGroup n n' (Af K)) : (fun a => f (x * a)) ∈ lcoef p S σ := by
  obtain ⟨mem, inv, sm, C, c, z⟩ := h
  have t := (IsTopologicalGroup.continuous_conj x).tendsto' 1 1 (by simp)
  exact ⟨fun y => by simpa only [mul_assoc] using mem (x * y), fun u h a => by simpa only [mul_assoc] using inv u h (x * a),
    (t.eventually sm).mono fun _ h a => by simpa [mul_assoc] using h (x * a), _, c.image (continuous_const_mul (pm Sᶜ x)⁻¹),
    fun a h => z _ fun m => h ⟨_, m, by simp⟩⟩

theorem survivingSet_empty (s : List (SubspaceFlagVertex K n)) : X.alive ∅ s = {_a | Inner s} := by simp [Side.alive, Side.Allows, Inner]

theorem of_outer {r} (h : ¬ Inner₂ r) (f) : (leviSys X S σ).of r f = 0 := Sys.of_null fun _ k => (h k).elim

theorem valid_levi : (leviSys X S σ).Valid := by
  have v : (low X S (⊥ : Submodule R (GA K n → W))).Valid := X.valid_sys
  have w : (low X S (⊥ : Submodule R (GA K n' → W))).Valid := X.valid_sys
  have inn {N : ℕ} (γ : GeneralLinearOver K N) (s : List (SubspaceFlagVertex K N)) (h : Inner (s.map (γ • ·))) : Inner s :=
    (survivingSet_empty (X := X) s).le (BorelIwasawa.inv_mul_mem_support_of_smul X (a := 1) ((survivingSet_empty _).ge h))
  have lin (γ) : IsLinearMap R ((leviSys X S σ).ρ γ) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have anti ⦃t s⦄ (ne : t ≠ []) (le : t ⊆ s) : (leviSys X S σ).null s ≤ (leviSys X S σ).null t := fun h m a k => m a (Inner₂.subset k le)
  have act (γ s h) (m : h ∈ (leviSys X S σ).null s) : (leviSys X S σ).ρ γ h ∈ (leviSys X S σ).null (s.map ((leviSys X S σ).act γ)) :=
    fun a (ha : Inner₂ _) => by
    simp only [Inner₂, List.map_map] at ha
    exact m _ ⟨inn γ.1 _ (by rw [List.map_map]; exact ha.1), inn γ.2 _ (by rw [List.map_map]; exact ha.2)⟩
  refine ⟨fun i => Prod.ext (v.act_one _) (w.act_one _), fun _ _ _ => Prod.ext (v.act_mul ..) (w.act_mul ..),
    fun γ i e => Prod.ext (v.free _ _ (congrArg Prod.fst e)) (w.free _ _ (congrArg Prod.snd e)), lin,
    fun h => funext fun a => congrArg h (by simp), fun γ δ h => funext fun a => congrArg h (by simp [← mul_assoc]),
    fun t s ne le => sup_le_sup_left (anti ne le) _, anti, fun γ s => ?_, act⟩
  exact (sup_le (fun h m => Submodule.mem_sup_left (lcoef_left m _)) fun h m => Submodule.mem_sup_right (act γ s h m) :
    lcoef p S σ ⊔ _ ≤ ((leviSys X S σ).sub (s.map ((leviSys X S σ).act γ))).comap ((lin γ).mk' _))

theorem of_add {f g} (hf : f ∈ lcoef p S σ) (hg : g ∈ lcoef p S σ) (r) : (leviSys X S σ).of r (f + g) = Sys.of _ r f + Sys.of _ r g :=
  ((leviSys X S σ).isCo_of.lin r).add _ (Submodule.mem_sup_left hf) _ (Submodule.mem_sup_left hg)

theorem exists_stalk {A Z₁ : Submodule R W₁} {B Z₂ : Submodule R W₂} {C Z : Submodule R W} (D) (hD : C ⊔ Z = D) (e : A ⊗[R] B ≃ₗ[R] C)
    (he : ∀ f g, (e (f ⊗ₜ g)).1 = μ f.1 g.1) (h : Z = ⊥ ∧ Z₁ = ⊥ ∧ Z₂ = ⊥ ∨ Z = ⊤ ∧ (Z₁ = ⊤ ∨ Z₂ = ⊤)) :
    ∃ E : (A ⧸ Z₁.comap A.subtype) ⊗[R] (B ⧸ Z₂.comap B.subtype) ≃ₗ[R] D ⧸ Z.comap D.subtype,
      ∀ (f : A) (g : B), ∃ m : μ f g ∈ D, E (Submodule.Quotient.mk f ⊗ₜ Submodule.Quotient.mk g) = Submodule.Quotient.mk ⟨_, m⟩ := by
  obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, h⟩ := h
  · obtain rfl : C = D := by simpa using hD
    refine ⟨TensorProduct.congr (Submodule.quotEquivOfEqBot _ A.ker_subtype) (Submodule.quotEquivOfEqBot _ B.ker_subtype) ≪≫ₗ e ≪≫ₗ
      (Submodule.quotEquivOfEqBot _ C.ker_subtype).symm, fun f g => ?_⟩
    rw [← he]; exact ⟨(e _).2, rfl⟩
  · have i {M : Type} [AddCommGroup M] [Module R M] (A : Submodule R M) : Subsingleton (A ⧸ Submodule.comap A.subtype ⊤) := by simp
    obtain rfl | rfl := h <;> exact ⟨.ofSubsingleton _ _, fun f g => ⟨by simp [← hD], Subsingleton.elim _ _⟩⟩

namespace IsProd
variable (k : IsProd p S σ μ π₁ π₂)
include k

theorem mem {f g} (hf : f ∈ coef S (cong p K n) π₁) (hg : g ∈ coef S (cong p K n') π₂) : box μ f g ∈ lcoef p S σ := by
  obtain ⟨e, he⟩ := k
  exact Set.mem_of_eq_of_mem (he ⟨f, hf⟩ ⟨g, hg⟩).symm (e _).2

theorem induct {P : (LeviGroup n n' (Af K) → W) → Prop} (of : ∀ f ∈ coef S (cong p K n) π₁, ∀ g ∈ coef S (cong p K n') π₂, P (box μ f g))
    (add : ∀ f ∈ lcoef p S σ, ∀ g ∈ lcoef p S σ, P f → P g → P (f + g)) : ∀ h ∈ lcoef p S σ, P h := by
  obtain ⟨e, he⟩ := k
  suffices ∀ z, P (e z).1 from fun h m => by simpa using this (e.symm ⟨h, m⟩)
  refine fun z => z.inductionOn (fun f g => he f g ▸ of _ f.2 _ g.2) fun x y => ?_
  rw [map_add]; exact add _ (e x).2 _ (e y).2

variable (X) in
theorem kunneth : IsAlexanderWhitney X S σ μ π₁ π₂ (leviAlexanderWhitney X S σ μ π₁ π₂) ∧ Ch.IsEquiv R 0 (leviAlexanderWhitney X S σ μ π₁ π₂) := by
  have v : (low X S π₁).Valid := X.valid_sys
  have w : (low X S π₂).Valid := X.valid_sys
  have van (Y W : Type) [AddCommGroup W] [Module R W] (P : Prop) : vanish R W {_a : Y | P} = if P then ⊥ else ⊤ := by
    ext; by_cases h : P <;> simp [h, funext_iff]
  have u := KunnethModels.univ_diag (Θ := leviSys X S σ) v w valid_levi (box μ) (fun _ => rfl) (fun _ _ _ => rfl) fun r _ =>
    exists_stalk (Z₁ := vanish R W₁ (X.alive ∅ (r.map Prod.fst))) (Z₂ := vanish R W₂ (X.alive ∅ (r.map Prod.snd))) (Z := vanish R W {_a | Inner₂ r}) _ rfl
      k.choose k.choose_spec (by
      simp only [survivingSet_empty, van]
      by_cases a : Inner (r.map Prod.fst) <;> by_cases c : Inner (r.map Prod.snd) <;> simp [Inner₂, a, c])
  obtain ⟨F, e, hF⟩ := (KunnethModels.chain_alexanderWhitney _ _).isEquiv v w (KunnethModels.chain_eilenbergZilber _ _) u (KunnethModels.univ_pair v w)
  have aw : IsAlexanderWhitney X S σ μ π₁ π₂ F := by
    rintro (_ | ⟨x, r⟩) f hf g hg
    · simp
    refine (hF ⟨x, r⟩ f hf g hg).trans ?_
    rw [Shuffle.map_alexanderWhitney₂, alexanderWhitney_eq_sum₂]
    exact Finset.sum_congr rfl fun k _ => Models.ev_b₂ (fun s t => (low X S π₁).of s f ⊗ₜ[R] (low X S π₂).of t g) (by simp) (by simp) _ _
  have aw' : IsAlexanderWhitney X S σ μ π₁ π₂ (leviAlexanderWhitney X S σ μ π₁ π₂) := Classical.epsilon_spec ⟨F, aw⟩
  suffices k : leviAlexanderWhitney X S σ μ π₁ π₂ = F from ⟨aw', k ▸ e⟩
  refine Sys.hom_ext fun r _ a ha => ?_
  obtain ⟨a, m, z, hz, rfl⟩ := Submodule.mem_sup.1 ha
  have l := (leviSys X S σ).isCo_of.lin r
  rw [l.add _ (Submodule.mem_sup_left m) _ (Submodule.mem_sup_right hz), Sys.of_null (a := z) hz, add_zero]
  clear ha
  revert a
  exact k.induct (fun f hf g hg => by rw [aw r f hf g hg, aw' r f hf g hg]) fun f hf g hg e e' => by rw [of_add hf hg, map_add, map_add, e, e']

end ArtinAllFields.EF.Sh.Face.IsProd
