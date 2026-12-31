import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Rank.Classes
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Rank.Coordinates

set_option autoImplicit false

open Submodule PadicInt

namespace MainClauses.AnabelianReciprocity.ProP.Bound.Rank

variable {l : ℕ} [Fact l.Prime] {R : Type} {n : ℕ}

noncomputable def reduce (n : ℕ) : (R → ℤ_[l]) →ₛₗ[toZModPow (p := l) n] R → ZMod (l ^ n) where
  toFun y x := toZModPow n (y x)
  map_add' _ _ := funext fun _ => map_add ..
  map_smul' _ _ := funext fun _ => map_mul ..

theorem reduce_surjective : Function.Surjective (reduce (l := l) (R := R) n) :=
  (ZMod.ringHom_surjective (toZModPow (p := l) n)).comp_left

theorem span_preimage_reduce {O : Set (R → ZMod (l ^ n))} (hO : O.Nonempty) :
    span ℤ_[l] (reduce n ⁻¹' O) = (span (ZMod (l ^ n)) O).comap (reduce n) :=
  have : RingHomSurjective (toZModPow (p := l) n) := ⟨ZMod.ringHom_surjective _⟩
  span_preimage_eq hO fun y _ => reduce_surjective y

theorem exists_movesAlong {G : Type} [Group G] {D : Subgroup G} {C ϱ a ν I : ℕ} {P : Classes D C}
    {ρ : G →* Module.End (ZMod (l ^ n)) (R → ZMod (l ^ n))} {e : R → ZMod (l ^ n)}
    (hP : ∀ γ ∈ D, ∀ σ, ∃ w ∈ span (ZMod (l ^ n)) ((ρ · e) '' (D : Set G)),
      ρ (P.point (γ * σ) * σ⁻¹) e = ρ γ e + l • w)
    (q : (R → ℤ_[l]) →ₗ[ℤ_[l]] Fin ϱ → ℤ_[l]) (u : ℕ) (hI : ν + a ≤ I)
    (h : ∀ v, (l : ℤ_[l]) ^ a • v ∈
      ((span (ZMod (l ^ n)) ((ρ · e) '' (D : Set G))).comap (reduce n)).map q) :
    ∃ (F : (R → ZMod (l ^ (u + I))) → Fin ϱ → ZMod (l ^ ν)) (γ : Fin ϱ → D), LiftsTranslations F ∧
      ∀ σ i, ∃ y, ρ (P.point (γ i * σ) * σ⁻¹) e = reduce n y ∧ MovesAlong F u y i := by
  have hS := span_preimage_reduce (O := (ρ · e) '' (D : Set G)) ⟨_, 1, D.one_mem, rfl⟩
  rw [← hS, map_span] at h
  obtain ⟨F, hF, hb⟩ := exists_coordinates q _ u hI h
  choose b hb hmove using hb
  choose γ hγ hγb using hb
  refine ⟨F, fun i => ⟨γ i, hγ i⟩, hF, fun σ i => ?_⟩
  obtain ⟨w, hw, hσ⟩ := hP _ (hγ i) σ
  obtain ⟨w, rfl⟩ := reduce_surjective w
  refine ⟨_, hσ.trans ?_, hmove i w (hS.ge hw)⟩
  rw [map_add, Nat.cast_smul_eq_nsmul, map_nsmul, ← hγb]

end MainClauses.AnabelianReciprocity.ProP.Bound.Rank
