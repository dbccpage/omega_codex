import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.CuspClasses.CuspCocycles

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.CuspClasses₃
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.W71 AbsoluteGrothendieck.W71.Ch
open AbsoluteGrothendieck.L0 (GaussField₂ Hol Tors val es expSeries_add₅ expSeries_zero₅ Eqv onZ onS dd dZ chi form toV beta ThetaConnection IsEig Eig KK EigBasis eps)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections (exponentialProperties independentEigensectionFamily y_rad cusp_vectors_linearIndependent)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {M : Mod X} (z : Pt M)

theorem eucl_lin (a : M.B) : z.β a = ∑ i, z.G.io (GaussFieldAbelConverse.zc p (a i)) * z.β (Pi.single i 1) := by
  simp only [Pt.β, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [form_eq_sum_form_single, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul]; ring

theorem eucl_β_mem (a : M.B) : z.β a ∈ z.G.FF :=
  z.G.FF.sum_mem fun j _ => z.G.FF.mul_mem (theta_mem_baseField z.G j) (pointMap_io_mem_FF z.G _)

theorem eucl_exp : exponentialProperties z.β := by
  obtain ⟨hops, -, -, -, -, -, hL3, hm, -⟩ := discFunctionProperties_holds₃ p z.G.CC z.G.io M.h z.β z.G.io_norm (eucl_lin z)
  obtain ⟨l0, l1, l2, -⟩ := pointMap_padicInt_linear (eucl_lin z)
  exact ⟨⟨l0, l1, l2, fun r hr f g hf hg =>
    ⟨(hops r hr f g hf hg).1, (hops r hr f g hf hg).2.1, (hops r hr f g hf hg).2.2.1⟩⟩, hL3, hm⟩

theorem eucl_inj (hEx : MarkedGroupDataExist₂ p) (a : M.B) (ha : z.β a = 0) : a = 0 := by
  obtain ⟨-, act, c, up, U, -, -, hB, hcz, -⟩ := ((hEx.2.2.2 X).2.2 M).2.2.2.2 z
  have h1 : toV p a = 0 := hB.1.2.2.2.2.1 _ fun j => by
    have h2 := norm_le_norm_sum_gaussVariable_mul z.G (fun j => form (z.c j) a) j
    rw [show ∑ l, z.G.θ l * z.G.io (form (z.c l) a) = 0 from ha, norm_zero] at h2
    rw [hcz]
    exact norm_le_zero_iff.mp h2
  funext i
  exact Subtype.ext (congrFun h1 i)

theorem eucl_hol (g : padicIntMvPowerSeries p M.h) : Hol z.β (onZ z.G.io z.β g) := by
  refine ((discFunctionProperties_holds₃ p z.G.CC z.G.io M.h z.β z.G.io_norm (eucl_lin z)).2.2.2.2.2.2.2.2.2 _ fun r hr => ?_).1
  exact AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.u_int_tate g (le_trans (by positivity) hr.1) hr.2.1

theorem eucl_th (a : M.B) : onZ z.G.io z.β (th p a) = es (z.β a) :=
  (discFunctionProperties_holds₃ p z.G.CC z.G.io M.h z.β z.G.io_norm (eucl_lin z)).2.2.2.2.2.2.2.2.1 a

theorem exists_ringHom_iwasawa_to_line : ∃ j : padicIntMvPowerSeries p M.h →+* PowerSeries z.G.CC, ∀ f, j f = onZ z.G.io z.β f :=
  ⟨(Sn.restrictionToSigmaHom z.G.io z.β).comp (MvPowerSeries.map (GaussFieldAbelConverse.zc p)), fun _ => Sn.restrictionToSigmaHom_apply _ _ _⟩

theorem exists_ringHom_torsion_value {ψ : AddChar M.B z.G.CC} (hψ : Tors z.β ψ) : ∃ j : holomorphicSubring (eucl_exp z).cl →+* z.G.CC,
    (∀ f, j f = val z.β ψ f) ∧ (∀ c, val z.β ψ (PowerSeries.C c) = c) ∧ ∀ a, val z.β ψ (es (z.β a)) = ψ a := by
  obtain ⟨-, -, h1, h2, -, h3⟩ := (discFunctionProperties_holds₃ p z.G.CC z.G.io M.h z.β z.G.io_norm (eucl_lin z)).2.1 ψ hψ
  exact ⟨{ toFun := fun f => val z.β ψ f
           map_one' := by simpa using h2 1
           map_zero' := by simpa using h2 0
           map_mul' := fun f g => (h1 _ _ f.2 g.2).2
           map_add' := fun f g => (h1 _ _ f.2 g.2).1 }, fun _ => rfl, h2, h3⟩

theorem exists_ringHom_iwasawa_torsion_value {ψ : AddChar M.B z.G.CC} (hψ : Tors z.β ψ) :
    ∃ j : padicIntMvPowerSeries p M.h →+* z.G.CC, ∀ f, j f = val z.β ψ (onZ z.G.io z.β f) := by
  obtain ⟨j, hj⟩ := exists_ringHom_iwasawa_to_line z
  obtain ⟨v, hv, -⟩ := exists_ringHom_torsion_value z hψ
  exact ⟨v.comp (j.codRestrict _ fun f => (hj f).symm ▸ eucl_hol z f), fun f => (hv _).trans (congrArg _ (hj f))⟩

theorem eucl_eta (hEx : MarkedGroupDataExist₂ p) {x : z.G.CC} (hx : x ∈ z.G.FF) : z.eta x = 0 := by
  have h0 : z.P x = 0 := funext fun σ => eucl_inj z hEx _ (by
    have h := beta_PP_eq_sub (β := z.β) (y := x) (σ := σ) (by rw [σ.2.2 x hx]; exact exponentEqv_refl (eucl_exp z).cl x)
    rwa [σ.2.2 x hx, sub_self] at h)
  have h1 : z.G.IsEtaFormOf (0 : z.G.De → M.B) 0 := ⟨0, ∅, by simp [AbsoluteGrothendieck.GaussFields.HyodoTheorem.finsetAlgebraicOver], fun σ _ => by simp⟩
  rw [Pt.eta, h0]
  exact (etaExistsUnique_holds₂ p _ M.h z.G).1 _ _ _ (Classical.epsilon_spec (p := z.G.IsEtaFormOf (0 : z.G.De → M.B)) ⟨0, h1⟩) h1

variable {g n : ℕ} {α β : Fin g → M.V} {y : Fin n → M.V}

theorem eucl_map_span (hC : CuspsOf X.x M.V y) {S : Type} [CommRing S] (θ : padicIntMvPowerSeries p M.h →+* S) :
    Submodule.span S ((fun (v : X.F) (r : Fin M.R) => θ (M.D v r)) '' (Rad X.x : Set X.F)) =
      Submodule.span S (Set.range fun f r => θ (M.D (y f) r)) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨c, hc⟩ := eucl_span M hC hv
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun f => θ (c f), funext fun r => ?_⟩
    simp [← hc]
  · rintro _ ⟨f, rfl⟩
    exact ⟨y f, y_rad hC f, rfl⟩

theorem eucl_th_ne (hEx : MarkedGroupDataExist₂ p) : onZ z.G.io z.β (th p (Pi.single (Fin.castAdd _ 0) 1 : M.B)) ≠ 1 := by
  rw [eucl_th]
  intro h
  have h1 := congrArg (PowerSeries.coeff 1) h
  simp only [AbsoluteGrothendieck.L0.es, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_one] at h1
  have h2 := congrFun (eucl_inj z hEx (Pi.single (Fin.castAdd _ 0) 1) (by simpa using h1)) (Fin.castAdd _ 0)
  simp at h2

theorem boundary_foxDerivative_eq_exp_sub_one {v : X.F} (hv : v ∈ M.V) :
    dd z.β (fun r => M.ab (M.b r)) (fun r => onZ z.G.io z.β (M.D v r)) = es (z.β (M.ab v)) - 1 := by
  obtain ⟨j, hj⟩ := exists_ringHom_iwasawa_to_line z
  have h := congrArg j (eucl_fund M ⟨v, hv⟩)
  simp only [map_sum, map_mul, map_sub, map_one] at h
  simp only [hj, eucl_th] at h
  exact h

theorem eucl_β_act {U : Subgroup (padicInertiaSubgroup p)} (hU : z.Grp U) {σ : RingAut z.G.CC} (u : X.H0)
    (hu : (u : padicInertiaSubgroup p) ∈ U) (h : z.G.IsIsometricAutomorphismOver σ (u : padicInertiaSubgroup p)) {v : X.F} (hv : v ∈ M.V) :
    z.G.io (chi p (u : padicInertiaSubgroup p)) * σ (z.β (M.ab v)) = z.β (M.ab (X.ρ u v)) := by
  simp only [Pt.β, map_sum, map_mul, h.2.1, h.2.2, hU.2.2.2 u hu v hv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring


end
end AbsoluteGrothendieck.ClosedSurfaceClasses.CuspClasses₃
