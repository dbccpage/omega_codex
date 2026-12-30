import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CuspSections.SectionsAtPoint
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CuspSections.CuspCocycles
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CuspSections.CuspVectors
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.TwistsAndAdditivity

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 AbsoluteGrothendieck.W71 AbsoluteGrothendieck.W71.Ch

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M)

theorem point_beta_eq_sum_single_atEveryPrime (a : M.B) : z.β a = ∑ i, z.G.io (GaussFieldAbelConverse.zc p (a i)) * z.β (Pi.single i 1) := Up.W71.Ch.point_beta_eq_sum_single₂_atEveryPrime z a

theorem point_exponentialProperties_atEveryPrime : exponentialProperties z.β := by
  obtain ⟨hops, -, -, -, -, -, hL3, hm, -⟩ := discFunctionProperties_holds₃ p z.G.CC z.G.io M.h z.β z.G.io_norm (point_beta_eq_sum_single_atEveryPrime z)
  obtain ⟨l0, l1, l2, -⟩ := pointMap_padicInt_linear (point_beta_eq_sum_single_atEveryPrime z)
  exact ⟨⟨l0, l1, l2, fun r hr f g hf hg =>
    ⟨(hops r hr f g hf hg).1, (hops r hr f g hf hg).2.1, (hops r hr f g hf hg).2.2.1⟩⟩, hL3, hm⟩

theorem point_beta_eq_zero_imp_atEveryPrime (a : M.B) (ha : z.β a = 0) : a = 0 := by
  obtain ⟨c, c0, hc⟩ := (Up.markedGroups_classesOfPoint_atEveryPrime p X M z).2.1
  have h := hc a
  rw [ha, norm_zero] at h
  exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h c0)

theorem hol_onZ_atEveryPrime (g : padicIntMvPowerSeries p M.h) : Hol z.β (onZ z.G.io z.β g) :=
  Up.W72.Fox.holomorphic_restriction_iwasawa_atEveryPrime p (discFunctionProperties_holds₃ p) z (point_beta_eq_sum_single_atEveryPrime z) g

theorem onZ_groupLike_eq_es_atEveryPrime (a : M.B) : onZ z.G.io z.β (th p a) = es (z.β a) :=
  (discFunctionProperties_holds₃ p z.G.CC z.G.io M.h z.β z.G.io_norm (point_beta_eq_sum_single_atEveryPrime z)).2.2.2.2.2.2.2.2.1 a

theorem exists_ringHom_eq_onZ_atEveryPrime : ∃ j : padicIntMvPowerSeries p M.h →+* PowerSeries z.G.CC, ∀ f, j f = onZ z.G.io z.β f := by
  obtain ⟨-, act, c, up, U, -, -, -, hcz, -⟩ := (((Up.up_Ex_atEveryPrime p).2.2.2 X).2.2 M).2.2.2.2 z
  have eβ : beta p z.G.io z.G.θ c = z.β := funext fun a => by simp only [beta, PtAtEveryPrime.β, hcz]
  obtain ⟨⟨j, hj, -⟩, -⟩ := restrictionToSigmaRingHom_holds p M.d M.e c up z.G.CC z.G.io z.G.θ
  rw [eβ] at hj
  exact ⟨j.comp (MvPowerSeries.map (GaussFieldAbelConverse.zc p)), fun f => hj _⟩

theorem exists_ringHom_val_finite_order_point_atEveryPrime {ψ : AddChar M.B z.G.CC} (hψ : Tors z.β ψ) : ∃ j : holomorphicSubring (point_exponentialProperties_atEveryPrime z).cl →+* z.G.CC,
    (∀ f, j f = val z.β ψ f) ∧ (∀ c, val z.β ψ (PowerSeries.C c) = c) ∧ ∀ a, val z.β ψ (es (z.β a)) = ψ a := by
  obtain ⟨-, -, h1, h2, -, h3⟩ := (discFunctionProperties_holds₃ p z.G.CC z.G.io M.h z.β z.G.io_norm (point_beta_eq_sum_single_atEveryPrime z)).2.1 ψ hψ
  exact ⟨{ toFun := fun f => val z.β ψ f
           map_one' := by simpa using h2 1
           map_zero' := by simpa using h2 0
           map_mul' := fun f g => (h1 _ _ f.2 g.2).2
           map_add' := fun f g => (h1 _ _ f.2 g.2).1 }, fun _ => rfl, h2, h3⟩

theorem exists_ringHom_val_onZ_atEveryPrime {ψ : AddChar M.B z.G.CC} (hψ : Tors z.β ψ) :
    ∃ j : padicIntMvPowerSeries p M.h →+* z.G.CC, ∀ f, j f = val z.β ψ (onZ z.G.io z.β f) := by
  obtain ⟨j, hj⟩ := exists_ringHom_eq_onZ_atEveryPrime z
  obtain ⟨v, hv, -⟩ := exists_ringHom_val_finite_order_point_atEveryPrime z hψ
  exact ⟨v.comp (j.codRestrict _ fun f => (hj f).symm ▸ hol_onZ_atEveryPrime z f), fun f => (hv _).trans (congrArg _ (hj f))⟩

theorem eta_eq_zero_of_mem_FF_atEveryPrime {x : z.G.CC} (hx : x ∈ z.G.FF) : z.eta x = 0 := by
  have h0 : z.P x = 0 := funext fun σ => point_beta_eq_zero_imp_atEveryPrime z _ (by
    have h := beta_PP_eq_sub (β := z.β) (y := x) (σ := σ) (by rw [σ.2.2 x hx]; exact exponentEqv_refl (point_exponentialProperties_atEveryPrime z).cl x)
    rwa [σ.2.2 x hx, sub_self] at h)
  have h1 : z.G.IsEtaFormOf (0 : z.G.De → M.B) 0 := ⟨0, ∅, by simp [AbsoluteGrothendieck.GaussFields.HyodoTheorem.finsetAlgebraicOver], fun σ _ => by simp⟩
  rw [PtAtEveryPrime.eta, h0]
  exact (etaExistsUnique_holds₂ p _ M.h z.G).1 _ _ _ (Classical.epsilon_spec (p := z.G.IsEtaFormOf (0 : z.G.De → M.B)) ⟨0, h1⟩) h1
variable {g n : ℕ} {α β : Fin g → M.V} {y : Fin n → M.V}

theorem span_image_rad_eq_span_cusp_vectors_atEveryPrime (hC : CuspsOf X.x M.V y) {S : Type} [CommRing S] (θ : padicIntMvPowerSeries p M.h →+* S) :
    Submodule.span S ((fun (v : X.F) (r : Fin M.R) => θ (M.D v r)) '' (Rad X.x : Set X.F)) =
      Submodule.span S (Set.range fun f r => θ (M.D (y f) r)) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨c, hc⟩ := foxDerivative_rad_mem_span_cusps_atEveryPrime M hC hv
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun f => θ (c f), funext fun r => ?_⟩
    simp [← hc]
  · rintro _ ⟨f, rfl⟩
    exact ⟨y f, y_rad hC f, rfl⟩

theorem onZ_groupLike_single_ne_one_atEveryPrime : onZ z.G.io z.β (th p (Pi.single (Fin.castAdd _ 0) 1 : M.B)) ≠ 1 := by
  rw [onZ_groupLike_eq_es_atEveryPrime]
  intro h
  have h1 := congrArg (PowerSeries.coeff 1) h
  simp only [AbsoluteGrothendieck.L0.es, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_one] at h1
  have h2 := congrFun (point_beta_eq_zero_imp_atEveryPrime z (Pi.single (Fin.castAdd _ 0) 1) (by simpa using h1)) (Fin.castAdd _ 0)
  simp at h2

theorem exists_independentEigensectionFamily_cusps_atEveryPrime (hM : MarkSys p α β y) (hC : CuspsOf X.x M.V y) :
    ∃ (a : Fin n → Fin (M.d + 1) → ℂ_[p]) (t : Fin n → padicInertiaSubgroup p → X.F) (H : Subgroup (padicInertiaSubgroup p)),
      IsOpen (H : Set (padicInertiaSubgroup p)) ∧ (∀ f, ∀ σ : X.H0, (σ : padicInertiaSubgroup p) ∈ H → t f σ ∈ M.V ∧
        X.ρ σ (y f) ∈ Cyc (t f σ * y f * (t f σ)⁻¹) ∧
        M.D (X.ρ σ (y f)) = (MvPowerSeries.C (inertiaCyclotomicCharVal p σ) * th p (M.ab (t f σ))) • M.D (y f) ∧
        ∀ j, form (z.c j) (M.ab (t f σ)) =
          chi p ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • a f j - a f j) ∧
      independentEigensectionFamily z.β z.T (fun r => M.ab (M.b r)) (fun f => ∑ j, z.G.θ j * z.G.io (a f j))
        fun f r => onZ z.G.io z.β (M.D (y f) r) := by
  obtain ⟨-, act, c, up, U, hP, hX, hB, hcz, hG⟩ := (((Up.up_Ex_atEveryPrime p).2.2.2 X).2.2 M).2.2.2.2 z
  have eβ : beta p z.G.io z.G.θ c = z.β := funext fun a => by simp only [beta, PtAtEveryPrime.β, hcz]
  obtain ⟨a, t, H, hHo, hHU, hH⟩ := exists_cusp_cocycle_coboundary_atEveryPrime z hG hM hC
  obtain ⟨j, hj⟩ := exists_ringHom_eq_onZ_atEveryPrime z
  obtain ⟨ρ0, h0, Ψ, hΨ⟩ := cuspSection_key_atEveryPrime M hM (y_rad hC) j _ (by rw [hj]; exact onZ_groupLike_single_ne_one_atEveryPrime z)
  obtain ⟨h1, h2⟩ := cusp_vectors_linearIndependent j h0 hΨ
  simp only [hj] at h0 h1 h2
  refine ⟨a, t, H, hHo, hH, point_exponentialProperties_atEveryPrime z, fun f => ⟨fun r => hol_onZ_atEveryPrime z _, fun i => ?_⟩, fun f => ?_, h2,
    _, _, h0, hol_onZ_atEveryPrime z _, fun f r => hol_onZ_atEveryPrime z (Ψ f r), h1⟩
  · have h3 := thetaEigenvalueOnSigma_holds_atEveryPrime p (cuspSection_two_le_prime_atEveryPrime X) M.d M.e M.R act c up U M.T hB H (M.D (y f)) 1 (fun σ => M.ab (t f σ)) (a f) hHo
      (fun σ hσ => by
        rw [pow_one, ← (hH f ⟨σ, hP.1 (hHU hσ)⟩ hσ).2.2.1]
        exact (hX.2.2.2.2 ⟨σ, hP.1 (hHU hσ)⟩ (hHU hσ) _ (y f).2).symm)
      (fun σ hσ k => by rw [hcz]; exact (hH f ⟨σ, hP.1 (hHU hσ)⟩ hσ).2.2.2 k) z.G.CC z.G.io z.G.θ i
    rw [eβ, Nat.cast_one] at h3
    exact h3
  · rw [(Up.markedGroups_classesOfPoint_atEveryPrime p X M z).2.2.2.2.2.1 _ (y f).2, M.cap.2 _ (y_rad hC f), (point_exponentialProperties_atEveryPrime z).cl.zero, expSeries_zero₅, sub_self]

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections
