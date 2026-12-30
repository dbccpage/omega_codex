import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.InductiveLift.LocalLifts
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.InductiveLift.EntrywiseMap
set_option autoImplicit false
open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.DeformationLinkStatements
noncomputable section
namespace ArtinGaloisProofs.LiftingIterationStep

section glue2
variable {n : ℕ} {A A' : Type} [CommRing A] [CommRing A']

theorem sec_push {F : Fld} {S : Ideal Zb → Prop} (f : A →+* A') (hf : Function.Surjective f)
    {σ : Rep n A} (h : Sec F S σ) : Sec F S (push f σ) := by
  refine ⟨by simp [push, h.1], fun j => ?_⟩
  have hle : Ring.jacobson A ^ j ≤ (Ring.jacobson A' ^ j).comap f := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]; exact Ideal.pow_right_mono (map_jac_le f hf) j
  let g := Ideal.quotientMap (Ring.jacobson A' ^ j) f hle
  have e : push (Ideal.Quotient.mk (Ring.jacobson A' ^ j)) (push f σ) =
      fun x => Matrix.GeneralLinearGroup.map g (push (Ideal.Quotient.mk (Ring.jacobson A ^ j)) σ x) := by
    funext x; ext a b; simp [push, generalLinearGroup_map_val, g]
  rw [e]
  exact unramifiedOutside_oneCochain_map _ (h.2 j)

theorem defect_push {δ : Qb} {F : Fld} (f : A →+* A') {J : Ideal A} {J' : Ideal A'} {σ : Rep n A}
    {c : G → G → Matrix (Fin n) (Fin n) J} (c' : G → G → Matrix (Fin n) (Fin n) J')
    (hc : ∀ g h i j, f (c g h i j) = c' g h i j) (h : Defect δ F J σ c) :
    Defect δ F J' (push f σ) c' := by
  intro g hg k hk
  have := congrArg (fun X => X.map f) (h g hg k hk)
  simp only [Matrix.map_mul] at this
  simp only [push, ← map_th, ← map_mul, generalLinearGroup_map_val]
  rw [this, op_map f J J' (c g k) (c' g k) (hc g k)]

end glue2

section cmp
variable {p : ℕ} [Fact p.Prime] (S : NewtonLiftingData p) (𝔟 : Ideal S.B.R)

theorem Ik_le_Kc_of_le {k : ℕ} (hk : S.m ≤ k) : FiltrationIdeal₂ S 𝔟 k ≤ AnnihilatingIdeal S 𝔟 := by
  exact sup_le_sup_left ((pa_antitone S.𝔞 hk).trans Ideal.mul_le_left) _

theorem r'_le : pa p (2 * S.ν + 1 + 2 * S.ν) S.𝔞 ≤ FiltrationIdeal₂ S 𝔟 S.m :=
  le_sup_of_le_right (pa_antitone S.𝔞 (by unfold NewtonLiftingData.m; omega))

theorem powMulIdeal_le_annihilatingIdeal : pa p (2 * S.ν + 1 + 2 * S.ν) S.𝔞 ≤ AnnihilatingIdeal S 𝔟 :=
  (r'_le S 𝔟).trans (Ik_le_Kc_of_le S 𝔟 le_rfl)

theorem push_eq_push_residual_of_agree {k : ℕ} (hk : S.m ≤ k) (ρ : Rep p (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 k))
    (hag : Agree (Gal S.F) (𝔟 ⊔ pa p k S.𝔞) _ (𝔟 ⊔ pa p S.m S.𝔞) ρ S.r') :
    ∀ g ∈ Gal S.F, push (Ideal.Quotient.factor (Ik_le_Kc_of_le S 𝔟 hk)) ρ g =
      push (Ideal.Quotient.factor (le0 S 𝔟)) S.rb g := by
  intro g hg
  have h1 := (agree_iff (filtrationIdeal_antitone S 𝔟 hk) (r'_le S 𝔟) ρ S.r').1 hag g hg
  have h2 := congrArg (Matrix.GeneralLinearGroup.map (Ideal.Quotient.factor (Ik_le_Kc_of_le S 𝔟 le_rfl))) h1
  have e1 := congrFun (push_factor (filtrationIdeal_antitone S 𝔟 hk) (Ik_le_Kc_of_le S 𝔟 le_rfl) ρ) g
  have e2 := congrFun (push_factor (r'_le S 𝔟) (Ik_le_Kc_of_le S 𝔟 le_rfl) S.r') g
  have e3 := congrFun (push_factor (pa_add_le_span_pow p (2 * S.ν + 1) (2 * S.ν) S.𝔞) (le0 S 𝔟) S.r') g
  simp only [push] at e1 e2 e3 h2
  simp only [push, NewtonLiftingData.rb]
  rw [e3, ← e2, ← h2, e1]

theorem cmp {k k' l : ℕ} (hk' : S.m ≤ k') (hkk : k' ≤ k) (hl : k' ≤ l) (ρ : Rep p (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 k))
    (hρ : ∀ g ∈ Gal S.F, push (Ideal.Quotient.factor (Ik_le_Kc_of_le S 𝔟 (hk'.trans hkk))) ρ g =
      push (Ideal.Quotient.factor (le0 S 𝔟)) S.rb g)
    (σ : Rep p (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 l))
    (hσ : ∀ g ∈ Gal S.F, push (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 hl)) σ g =
      push (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 hkk)) ρ g) :
    ∀ g ∈ Gal S.F, push (Ideal.Quotient.factor (Ik_le_Kc_of_le S 𝔟 (hk'.trans hl))) σ g =
      push (Ideal.Quotient.factor (le0 S 𝔟)) S.rb g := by
  intro g hg
  have e1 := congrFun (push_factor (filtrationIdeal_antitone S 𝔟 hl) (Ik_le_Kc_of_le S 𝔟 hk') σ) g
  have e2 := congrFun (push_factor (filtrationIdeal_antitone S 𝔟 hkk) (Ik_le_Kc_of_le S 𝔟 hk') ρ) g
  have h2 := congrArg (Matrix.GeneralLinearGroup.map (Ideal.Quotient.factor (Ik_le_Kc_of_le S 𝔟 hk'))) (hσ g hg)
  simp only [push] at e1 e2 h2 hρ ⊢
  rw [← e1, h2, e2, hρ g hg]

end cmp
end ArtinGaloisProofs.LiftingIterationStep
