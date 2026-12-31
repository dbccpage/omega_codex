import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRankOne.RamifiedPlaces
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsLemmas.KatzNormRamifiedPlaces
open ArtinSoluble ArtinSoluble.Z Polynomial Filter Pointwise

variable {p : ℕ} [Fact p.Prime] {B : Base p} {π π₀ : Form} {χ : GQ → ℂ_[p]} {S : Set QPlace}

theorem triv_H {ι : ℂ →+* ℂ_[p]} (h : ArtinAllFieldsProofs.Z.G.IsTriv π₀) (v : QPlace) : π₀.H ι v = 1 - X := by
  simp [Form.H, h.2 v]

def moved (B : Base p) (π₀ : Form) (χ : GQ → ℂ_[p]) (R : Set QPlace) : (GQ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] :=
  (B.katz false π₀ R).comp (LinearMap.mulLeft ℂ_[p] χ)

theorem moved_apply (R : Set QPlace) (f : GQ → ℂ_[p]) : moved B π₀ χ R f = B.katz false π₀ R (χ * f) := rfl

theorem moved_isKatz (Z : ArtinAllFieldsProofs.Z.G.KatzMeasureTheorem B) (le : π.G ≤ B.E) (h1 : π.N = 1) (a : π.IsPadicAvatar B.ι χ)
    (g0 : π₀.G = π.G) (triv : ArtinAllFieldsProofs.Z.G.IsTriv π₀) (m : B.IsModulus false π.G S (B.P false)) :
    B.IsKatz false π S (B.P false) (moved B π₀ χ (S ∪ Ram π.G χ)) := by
  have mR : B.IsModulus false π₀.G (S ∪ Ram π.G χ) (B.P false) := by
    rw [g0]; exact isModulus_union m (isFinPl_ram a)
  have K := Z.isKatz π₀ _ triv (g0.trans_le le) mR
  refine ⟨fun f hf r hr => ?_, fun ψ π' cψ t crit => ?_⟩
  · rw [moved_apply]
    refine K.bound _ (by rw [g0]; exact isFn_mul a.char hf) r fun g hg => ?_
    rw [g0] at hg
    rw [Pi.mul_apply, norm_mul, norm_char a.char hg, one_mul]
    exact hr g hg
  · have cψ' : IsChar π.G Set.univ ψ := PartialLFunctionIdentity.isChar t
    have cR : IsChar π.G (S ∪ Ram π.G χ) (χ * ψ) := by
      refine ⟨(PadicHeckeCharacter.char_mul a.char cψ').cont, (PadicHeckeCharacter.char_mul a.char cψ').one, (PadicHeckeCharacter.char_mul a.char cψ').mul,
        fun v hv i hi iv => ?_⟩
      have e : χ i = 1 := by_contra fun ne => hv (Or.inr ⟨i, hi, iv, ne⟩)
      rw [Pi.mul_apply, e, cψ.unr v (fun h => hv (Or.inl h)) i hi iv, one_mul]
    have fr : ∀ᶠ v in almostAll, ∀ φ, IsFrob π.G v φ → π'.H B.ι v = 1 - C ((χ * ψ) φ) * X := by
      filter_upwards [t.frob, a.frob] with v x y φ hφ
      rw [x φ hφ, y φ hφ]
      simp only [sub_comp, one_comp, mul_comp, C_comp, X_comp, Pi.mul_apply, C_mul, mul_assoc]
    have av : π'.IsPadicAvatar B.ι (χ * ψ) :=
      ⟨rank_twist h1 t, by rw [t.field]; exact PadicHeckeCharacter.char_mul a.char cψ', by rw [t.field]; exact fr⟩
    have t0 : π₀.IsTwist B.ι (χ * ψ) π' := by
      refine ⟨t.field.trans g0.symm, ⟨π', t.field.trans g0.symm, av⟩, ?_⟩
      rw [g0]
      filter_upwards [fr] with v x φ hφ
      rw [x φ hφ, triv_H triv]
      simp
    obtain ⟨hb, hv⟩ := K.val _ π' (by rw [g0]; exact cR) t0 crit
    have ev : ∀ v ∈ S ∪ Ram π.G χ, v ∉ S → π'.euler (π'.pl v) = 1 := by
      intro v hv hS
      obtain ⟨i, hi, iv, ne⟩ := hv.resolve_left hS
      refine (av.loc (char_ne_p m hS)).2.2 fun u => ne ?_
      have e := (av.loc (char_ne_p m hS)).1.1 u i (by rw [t.field]; exact hi) iv
      rwa [Pi.mul_apply, cψ.unr v hS i hi iv, mul_one] at e
    have eb : π'.IsBracket (S ∪ Ram π.G χ) (B.P false) = π'.IsBracket S (B.P false) :=
      funext fun F => propext (isBracket_iff Set.subset_union_left ev F)
    have eB : π'.bracket (S ∪ Ram π.G χ) (B.P false) = π'.bracket S (B.P false) :=
      congrArg Classical.epsilon eb
    rw [eb, eB] at hb
    refine ⟨hb, ?_⟩
    rw [moved_apply]
    refine hv.trans ?_
    simp only [Form.Val, eB]

end ArtinAllFieldsLemmas.KatzNormRamifiedPlaces
