import Gln.AnabelianGeometry.ReciprocityLaw.LObjectEntireness.CupProduct
import Gln.AnabelianGeometry.ReciprocityLaw.LObject.ArtinIntegration
import Gln.AnabelianGeometry.ReciprocityLaw.LObject.SecondHomologyCharacter

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObjectEntireness
open LObject LObject.SecondHomology CompletedGroupRing
open Matrix hiding of
open LObject.FoxCocycles (generators)

variable {p : ℕ} [Fact p.Prime]

section groups
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {f f' : G → ℚ_[p]}

theorem IsClass.exists_derivation (hf : IsClass f) : ∃ δ : CompletedGroupRing p G →ₜ+ ℚ_[p],
    (∀ x, δ (of p x) = f x) ∧ δ 1 = 0 ∧
      ∀ u v, δ (u * v) = δ u * augmentation p G v + augmentation p G u * δ v := by
  have : ContinuousSMul ℤ_[p] ℚ_[p] := ⟨continuous_subtype_val.fst'.mul continuous_snd⟩
  obtain ⟨δ, hδ⟩ := Artin.exists_integral p hf.continuous
  have ha : Continuous fun u => (augmentation p G u : ℚ_[p]) := continuous_augmentation.subtype_val
  have hc := map_continuous δ
  have add (u v) : δ (u + v) = δ u + δ v := δ.map_add u v
  have add' (u v) : (augmentation p G (u + v) : ℚ_[p]) = augmentation p G u + augmentation p G v := by
    rw [_root_.map_add, PadicInt.coe_add]
  have group (y : G) : ∀ u, δ (u * of p y) = δ u + augmentation p G u * f y := by
    refine Artin.additive_ext ?_ ?_ (fun _ _ => ?_) (fun _ _ => ?_) fun x => ?_
    · exact hc.comp (continuous_mul_const _)
    · exact hc.add (ha.mul continuous_const)
    · rw [add_mul, add]
    · rw [add, add', add_mul, add_add_add_comm]
    · rw [← (CompletedGroupRing.of p).map_mul, hδ, hδ, hf.map_mul, augmentation_of, PadicInt.coe_one,
        one_mul]
  refine ⟨δ, hδ, by simpa [hf.map_one] using hδ 1,
    fun u => Artin.additive_ext ?_ ?_ (fun _ _ => ?_) (fun _ _ => ?_) fun y => ?_⟩
  · exact hc.comp (continuous_const_mul _)
  · exact (continuous_const.mul ha).add (continuous_const.mul hc)
  · rw [mul_add, add]
  · rw [add, add', mul_add, mul_add, add_add_add_comm]
  · rw [group, hδ, augmentation_of, PadicInt.coe_one, mul_one]

theorem cupProduct_eq_of_lifts {g n : ℕ} (hn : n = 0) {a b a' b' : Fin g → G} {c c' : Fin n → G} {t}
    (h : Lifts (fun i => of p (generators a b c i) - 1) (foxDerivative (of p) a b c)
      (fun i => of p (generators a' b' c' i) - 1) (foxDerivative (of p) a' b' c') 1 t)
    (hf : IsClass f) (hf' : IsClass f') :
    cupProduct a' b' f f' = augmentation p G t * cupProduct a b f f' := by
  subst hn
  obtain ⟨δ, δ_of, δ_one, δ_mul⟩ := hf.exists_derivation
  obtain ⟨d, d_of, d_one, d_mul⟩ := hf'.exists_derivation
  obtain ⟨U, h₁, h₂⟩ := h
  have magnus (a b : Fin g → G) (c : Fin 0 → G) :
      cupProduct a b f f' = f ∘ generators a b c ⬝ᵥ d ∘ foxDerivative (of p) a b c := by
    simp [cupProduct, dotProduct, foxDerivative, -map_mul, d_mul, d_of, d_one, hf'.map_inv,
      ← sub_eq_add_neg]
  have small (a b : Fin g → G) (c : Fin 0 → G) : ∀ i, augmentation p G (foxDerivative (of p) a b c i) = 0 := by
    simp [foxDerivative]
  let M := U.map fun u => (augmentation p G u : ℚ_[p])
  have row : f ∘ generators a b c ᵥ* M = f ∘ generators a' b' c' := funext fun j => by
    simpa [M, vecMul, dotProduct, δ_mul, δ_of, δ_one] using congrArg δ (congrFun h₁ j)
  have column : M *ᵥ d ∘ foxDerivative (of p) a' b' c' =
      (augmentation p G t : ℚ_[p]) • d ∘ foxDerivative (of p) a b c := funext fun i => by
    simpa [M, mulVec, dotProduct, d_mul, small, mul_comm] using congrArg d (congrFun h₂ i)
  rw [magnus a b c, magnus a' b' c', ← row, ← dotProduct_mulVec, column, dotProduct_smul, smul_eq_mul]

end groups

theorem isMultiplier_of_actsOnTop {K : Type} [Field K] [NumberField K] {X : Extension K}
    {P : Presentation X} (hP : P.n = 0) {ε : GaloisGroup K →ₜ* ℤ_[p]ˣ} (hε : P.ActsOnTop p ε) :
    IsMultiplier P ε := by
  intro e f f' hf hf'
  have inclusion : Continuous X.Δ.subtype := continuous_subtype_val
  let τ : X.Δ →* X.Δ := (MulAut.conjNormal e).toMonoidHom
  have hτ : Continuous τ := continuous_conjNormal _ e
  have conj (d) : (τ d).1 * e = e * d := by simp [τ]
  let j := CompletedGroupRing.map p X.Δ.subtype inclusion
  let T := CompletedGroupRing.map p τ hτ
  have hj : Continuous j := continuous_map _ _
  have commute : ∀ u, of p e * j u = j (T u) * of p e :=
    Artin.additive_ext (continuous_const.mul hj) ((hj.comp (continuous_map _ _)).mul continuous_const)
      (by simp [mul_add]) (by simp [add_mul]) fun d => by
        simpa [j, T] using congrArg (of p) (conj d).symm
  have h := LyndonResolution.isExact_augmentation (ℓ := p) P.isPresentation (by have := P.hyperbolic; omega)
  obtain ⟨t, ht⟩ := exists_lifts (x' := T ∘ _) h (fun i => (augmentation_map _ _ _).trans (map_row h i))
    ((T.map_dotProduct _ _).symm.trans ((congrArg T (row_column h)).trans T.map_zero)) 1
  have hx : j ∘ (fun i => of p (Sum.elim (Sum.elim P.a P.b) P.c i) - 1) = P.row p :=
    funext fun i => by simp [j, Presentation.row]
  have hD : j ∘ foxDerivative (of p) P.a P.b P.c = P.column p :=
    funext (map_foxDerivative j _ (map_of _ _) _ _ _)
  have lift := (ht.map j).mul (.of_commute (x' := j ∘ _) (D' := j ∘ _) (fun _ => commute _) fun _ => commute _)
  simp only [hx, hD, _root_.map_one, one_mul] at lift
  obtain ⟨U, h₁, h₂⟩ := lift
  have top : augmentation p X.Δ t = (ε (X.proj e)).val := by
    simpa [j] using congrArg (augmentation p _) (hε e ⟨U, _, h₁, h₂⟩)
  rw [← top]
  refine cupProduct_eq_of_lifts hP (a' := τ ∘ P.a) (b' := τ ∘ P.b) (c := P.c) (c' := τ ∘ P.c) ?_ hf hf'
  convert ht using 1 <;> funext i
  · obtain (i | i) | i := i <;> simp [T]
  · rw [← FoxCocycles.foxDerivative_comp]
    exact (map_foxDerivative T _ (map_of _ _) _ _ _ i).symm

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObjectEntireness
