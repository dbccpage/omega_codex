import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.UnipotentTwist.UnipotenceIdentity
noncomputable section
open Classical Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem unipotentTwistProperty_holds (hU5 : U5) (hD2 : D2) (hN1 : N1) : UnipotentTwistProperty := by
  have key : ∀ (l : ℕ) [Fact l.Prime] (U V W : Type) [AddCommGroup U] [Module ℚ_[l] U] [AddCommGroup V] [Module ℚ_[l] V]
      [AddCommGroup W] [Module ℚ_[l] W] (gE : (Module.End ℚ_[l] W)ˣ) (j : U →ₗ[ℚ_[l]] W) (io : V →ₗ[ℚ_[l]] U)
      (G : Module.End ℚ_[l] V) (a0 a1 a2 : U) (v0 v1 v2 : V), a0 = io v0 → a1 = io v1 → a2 = io v2 → G v0 = v1 → G v1 = v2 →
      (gE⁻¹).1 ∘ₗ ((gE⁻¹).1 ∘ₗ (j ∘ₗ io) ∘ₗ G) ∘ₗ G - 2 • ((gE⁻¹).1 ∘ₗ (j ∘ₗ io) ∘ₗ G) + (j ∘ₗ io) = 0 →
      j a2 - 2 • gE.1 (j a1) + gE.1 (gE.1 (j a0)) = 0 := by
    intro l _ U V W _ _ _ _ _ _ gE j io G a0 a1 a2 v0 v1 v2 h0 h1 h2 e1 e2 h
    subst e2 e1 h0 h1 h2
    exact unipotence_identity_apply gE (j ∘ₗ io) G v0 h
  have key2 : ∀ (l : ℕ) [Fact l.Prime] (n : ℕ) (A B : Module.End ℚ_[l] (Fin n → ℚ_[l])), B * A = A * B →
      ∀ t, A ((B - 1) t) = (B - 1) (A t) := fun l _ n A B h t => by
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, mul_sub, sub_mul, mul_one, one_mul, h]
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hGc hSc hRs V0 hV0 io0 g0 hIc hg0
    σ σ' hσ hσ' hIn hWm gE hLf hpr m hm
  have hγ : IsIsometryFixingField k₀ (σ * σ' * σ⁻¹ * σ'⁻¹) := hIn.1
  have hRa := thetaPart_eq_range_holds l f r k ρ R Ω κ F B P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hGc hSc hRs
  obtain ⟨_hLo, hζ, hζ'1, hζt, -, h0, -⟩ := hSc
  have hc := commute_action_commutator_automorphism b.j k₀ τ hGc.1 ζ h0 σ σ' hσ hσ'
  have hLf' : E.C.LiftsCoefficientMap E.C (fun c => (σ * σ' * σ⁻¹ * σ'⁻¹) c ^ l ^ 0) ρ gE.1.toAddMonoidHom := by
    have e : (fun c => (σ * σ' * σ⁻¹ * σ'⁻¹) c ^ l ^ 0) = ⇑(σ * σ' * σ⁻¹ * σ'⁻¹) :=
      funext fun c => by rw [pow_zero, pow_one]
    rw [e]; exact hLf
  refine (exists_weil_twist_saturation_La hU5 E Y M τ S X k₀ hGc _ 0 gE hγ hWm hLf').elim fun s hs => ?_
  have hsIn := hs.1
  refine (weil_twist_saturation_La hU5 E Y M τ S X ζ 1 1 0 1 hζ (fun c => rfl) (Wm_one_zero k) hζt (Lf_one₂ hN1 E)).elim fun z hz => ?_
  have hzIn := hz.1
  clear hs hz
  have hζ't : ζ'.σ M.t = M.t := by
    have h : ∀ n : ℕ, (ζ.σ ^ n) M.t = M.t := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ]; exact (congrArg (ζ.σ ^ n) hζt).trans ih
    rw [hm]; exact h _
  have hPf := semilinearAutPreservesPicSubgroup_holds l Ω κ F b M ζ' (fun c => ⟨c, by rw [hζ'1 c]; rfl, Iff.rfl⟩) hζ't
  have hcomm := matrix_push_mul_comm_of_comm T (τ (σ * σ' * σ⁻¹ * σ'⁻¹)) ζ' (by rw [hm]; exact ((hc.pow_right (l ^ m)).eq).symm)
  have hPA : ∀ t, mq T (Pic.push (τ (σ * σ' * σ⁻¹ * σ'⁻¹))) ((mq T (Pic.push ζ') - 1) t) =
      (mq T (Pic.push ζ') - 1) (mq T (Pic.push (τ (σ * σ' * σ⁻¹ * σ'⁻¹))) t) :=
    key2 l _ _ _ hcomm
  have hio : ∀ u x (h : X.PicardSequenceMapsTo (fun n => T.b (((l : ℚ_[l]) ^ n)⁻¹ • u)) x),
      Polynomial.aeval z ((Polynomial.X : Polynomial ℤ) ^ l ^ m - 1) x =
        io0 ⟨_, matrix_push_sub_one_apply_mem X T ζ' φ θ V0 hV0 hRa hPf u x h⟩ :=
    fun u x h => eq_of_sequence_lift X (sequence_lift_aeval_X_pow_sub_one X T ζ ζ' z hzIn (l ^ m) hm u x h) (hIc ⟨_, _⟩)
  refine ⟨s, z, fun y x h => ⟨hsIn y x h, hzIn y x h⟩, ?_⟩
  intro j hj x hx0 w hw'
  subst hw'
  refine (exists_torsionBasis_of_level_zero hD2 X T x hx0).elim fun u hu => ?_
  have hu1 := sequence_lift_matrix_push X T _ s hsIn u x hu
  have hu2 := sequence_lift_matrix_push X T _ s hsIn _ _ hu1
  have ev1 : g0 (some (σ * σ' * σ⁻¹ * σ'⁻¹)) ⟨_, matrix_push_sub_one_apply_mem X T ζ' φ θ V0 hV0 hRa hPf u x hu⟩ =
      ⟨_, matrix_push_sub_one_apply_mem X T ζ' φ θ V0 hV0 hRa hPf _ _ hu1⟩ :=
    Subtype.ext (((hg0 _).2 _ hγ).trans (hPA u))
  have ev2 : g0 (some (σ * σ' * σ⁻¹ * σ'⁻¹)) ⟨_, matrix_push_sub_one_apply_mem X T ζ' φ θ V0 hV0 hRa hPf _ _ hu1⟩ =
      ⟨_, matrix_push_sub_one_apply_mem X T ζ' φ θ V0 hV0 hRa hPf _ _ hu2⟩ :=
    Subtype.ext (((hg0 _).2 _ hγ).trans (hPA _))
  have hp := hpr (j ∘ₗ io0) (AddSubgroup.subset_closure ⟨j, hj, rfl⟩)
  exact @key l _ S.Z V0 E.toSv.Z _ S.md _ _ _ E.toSv.md gE j io0 (g0 (some (σ * σ' * σ⁻¹ * σ'⁻¹))) _ _ _ _ _ _
    (hio u x hu) (hio _ _ hu1) (hio _ _ hu2) ev1 ev2 hp

end PadicSections.G.LocalCurveModels
