import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.Parabolic.Defs
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.Parabolic.ColumnRetract
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits

namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.Ch

variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K)

theorem carry_fwd {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] (S : Set (Pl K))
    (π : Submodule R (GA K N → W)) (σ : Set (CoordSubspace K N)) (γ : flagStabilizer σ) (w : SubspaceFlagVertex K N) (hw : σ ⊆ w.fl) :
    σ ⊆ ((colSys X S π σ).act γ w).fl := by
  intro F hF
  exact ⟨F, hw hF, (mem_flagStabilizer.1 γ.2) F hF⟩

theorem subset_flag_act_iff {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] (S : Set (Pl K))
    (π : Submodule R (GA K N → W)) (σ : Set (CoordSubspace K N)) (γ : flagStabilizer σ) (w : SubspaceFlagVertex K N) :
    σ ⊆ ((colSys X S π σ).act γ w).fl ↔ σ ⊆ w.fl := by
  refine ⟨fun h => ?_, carry_fwd X S π σ γ w⟩
  have v := valid_col X S π σ
  have := carry_fwd X S π σ γ⁻¹ _ h
  rwa [← v.act_mul, inv_mul_cancel, v.act_one] at this

theorem finite_column_homology_of_groupHomology {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] (S : Set (Pl K))
    (π : Submodule R (GA K N → W)) {σ : Set (CoordSubspace K N)} (ch : IsChain (· ≤ ·) σ)
    (fin : ∀ n : ℕ, Module.Finite R (groupHomology (coefRep X S π (flagStabilizer σ)) n)) (i : ℤ) :
    Module.Finite R ((valid_col X S π σ).isDifferentialGraded₂.cx.homology i) := by
  set Φ := colSys X S π σ with hΦ
  have v : Φ.Valid := valid_col X S π σ
  obtain ⟨fr, hfr⟩ := v.exists_coord
  let Ψ : Sys R (flagStabilizer σ) (SubspaceFlagVertex K N) (GA K N → W) := ⟨Φ.act, Φ.ρ, fun _ => coef S (cong p K N) π, fun _ => ⊥⟩
  let i₀ : SubspaceFlagVertex K N := ⟨1, σ, ch⟩
  have hi₀ : σ ⊆ i₀.fl := subset_rfl
  have hc : Bar.IsConst Ψ (coefAct X S π (flagStabilizer σ)) (coef S (cong p K N) π).subtype fr :=
    ⟨v.act_one, v.act_mul, hfr, v.lin, v.ρ_one, v.ρ_mul, Subtype.val_injective,
      fun _ a => ⟨fun h => ⟨⟨a, h⟩, rfl⟩, by rintro ⟨b, rfl⟩; exact b.2⟩, fun _ a h => (Submodule.mem_bot R).1 h,
      fun _ _ => rfl⟩
  let πv : SubspaceFlagVertex K N → SubspaceFlagVertex K N := fun w => if σ ⊆ w.fl then w else Φ.act (fr w) i₀
  have πv_carry (w : SubspaceFlagVertex K N) : σ ⊆ (πv w).fl := by
    simp only [πv]; split_ifs with hw
    · exact hw
    · exact (subset_flag_act_iff X S π σ (fr w) i₀).2 hi₀
  have πv_act (γ : flagStabilizer σ) (w : SubspaceFlagVertex K N) : πv (Φ.act γ w) = Φ.act γ (πv w) := by
    by_cases hw : σ ⊆ w.fl
    · have h2 : σ ⊆ (Φ.act γ w).fl := (subset_flag_act_iff X S π σ γ w).2 hw
      simp only [πv, if_pos hw, if_pos h2]
    · have h2 : ¬ σ ⊆ (Φ.act γ w).fl := mt (subset_flag_act_iff X S π σ γ w).1 hw
      simp only [πv, if_neg hw, if_neg h2, hfr, v.act_mul]
  have subΦ (s : List (SubspaceFlagVertex K N)) : Φ.sub s = if ∀ w ∈ s, σ ⊆ w.fl then coef S (cong p K N) π else ⊥ := rfl
  have mapM : Ψ.IsMap Φ id πv id :=
    { act := fun γ w => πv_act γ w
      lin := fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
      eqv := fun _ _ _ _ _ => rfl
      sub := fun s _ a ha => by
        rw [subΦ, if_pos (by
          intro w hw
          obtain ⟨u, -, rfl⟩ := List.mem_map.1 hw
          exact πv_carry u)]
        exact ha
      null := fun s _ a _ ha => by rw [(Submodule.mem_bot R).1 ha]; exact zero_mem _ }
  have mapB : Φ.IsMap Ψ id id id :=
    { act := fun _ _ => rfl
      lin := fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
      eqv := fun _ _ _ _ _ => rfl
      sub := fun s _ a ha => by
        rw [subΦ] at ha
        show a ∈ coef S (cong p K N) π
        split_ifs at ha
        · exact ha
        · rw [(Submodule.mem_bot R).1 ha]; exact zero_mem _
      null := fun s _ a _ ha => by
        show a ∈ (⊥ : Submodule R (GA K N → W))
        rw [Submodule.mem_bot]
        funext x
        exact (Submodule.mem_bot R).1 (Submodule.mem_pi.1 ha x fun F _ => Or.inr (Or.inr (Set.mem_univ _))) }
  have hM := mapM.isHom hc.valid v
  have hB := mapB.isHom v hc.valid
  have hMB : ∀ x, Ψ.map Φ πv id (Φ.map Ψ id id x) = x := by
    have : Ψ.map Φ πv id ∘ₗ Φ.map Ψ id id = LinearMap.id := by
      refine Sys.hom_ext fun s _ a ha => ?_
      rw [LinearMap.comp_apply, mapB.map_of ha, List.map_id]
      have ha' : a ∈ Ψ.sub s := mapB.sub s ‹_› a ha
      rw [id, mapM.map_of ha', LinearMap.id_apply, id]
      by_cases hs : ∀ w ∈ s, σ ⊆ w.fl
      · congr 1
        exact (List.map_congr_left fun w hw => if_pos (hs w hw)).trans (List.map_id s)
      · rw [subΦ, if_neg hs] at ha
        rw [(Submodule.mem_bot R).1 ha, Sys.of_null (Φ := Φ) (zero_mem _), Sys.of_null (Φ := Φ) (zero_mem _)]
    exact fun x => LinearMap.congr_fun this x
  exact FiniteHomologyOfFactor.finite_homology v hc i₀ _ _ hM hB hMB fin i

end ArtinAllFieldsProofs.NeatLevelResolution
