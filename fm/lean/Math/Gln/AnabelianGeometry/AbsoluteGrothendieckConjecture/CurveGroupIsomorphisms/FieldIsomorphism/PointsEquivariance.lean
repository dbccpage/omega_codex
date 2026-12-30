import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.TowerIsomorphisms.UniquenessEquivariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Descent.AutomorphismLifting

namespace AbsoluteGrothendieck.CurveGroupIsomorphisms.FieldIsomorphism
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProPCurveIsomorphisms.Fn AbsoluteGrothendieck.ProPCurveIsomorphisms.ProPIsomorphismAssembly
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.MarkedGraphOfGroups (Cv)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F F' M M' : Type} [Group F] [Group F'] [Field M] [Algebra (Qb p) M] [Field M'] [Algebra (Qb p) M']
  {π : GaM M →* F} {π' : GaM M' →* F'} {σ : padicAbsGaloisGroup p} {φ : F ≃* F'} {ψ : M ≃+* M'}
  {Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M'} {S : Finset (Place (Qb p) M)} {S' : Finset (Place (Qb p) M')}

theorem gl_pts (hR : ∀ V ∈ S, ∀ O : ValuationSubring (AlgebraicClosure M),
      O.comap (algebraMap M (AlgebraicClosure M)) = V.1 → ∃ γ : GaM M, CurveSurfaceGroup.Ine V O γ ∧ π γ ≠ 1)
    (hπ : ∀ γ : GaM M', ProfiniteSurfaceGroupLocal.InAll S' γ → π' γ = 1) (hs : ProPCurveIsomorphisms.Semi p σ ψ) (hI : ProPCurveIsomorphisms.Ind π π' ψ Ψ φ) :
    ∀ V ∈ S, ∃ W ∈ S', ∀ z : M, z ∈ V.1 ↔ ψ z ∈ W.1 := fun V hV => by
  obtain ⟨W, hW⟩ := exists_place_mem_iff_of_semilinear hs V
  obtain ⟨O, hO⟩ := CurveFundamentalGroupGenerators.De.exists_valuationSubring_comap_eq₃ (Ω := AlgebraicClosure M) V.1
  obtain ⟨γ, h1, h3⟩ := hR V hV O hO
  obtain ⟨γ', h2⟩ := exists_galois_conj_closureEquiv ψ Ψ hI.1 γ
  refine ⟨W, by_contra fun hS => h3 ?_, hW⟩
  have h4 : π' γ' = 1 := hπ γ' fun N _ _ hN => hN W _ γ' hS ⟨comap_comap_symm_eq_place hI.1 hW hO, (stabilises_iff_stabilises_comap_symm O h2).1 h1.2⟩
  rwa [hI.2 γ γ' h2, map_eq_one_iff φ φ.injective] at h4

theorem gl_card (h : ∀ V ∈ S, ∃ W ∈ S', ∀ z : M, z ∈ V.1 ↔ ψ z ∈ W.1) : S.card ≤ S'.card := by
  choose f h1 h2 using h
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  refine Fintype.card_le_of_injective (fun V : S => (⟨f V.1 V.2, h1 V.1 V.2⟩ : S')) fun V V1 e => ?_
  have e' : f V.1 V.2 = f V1.1 V1.2 := congrArg Subtype.val e
  exact Subtype.ext (Subtype.ext (ValuationSubring.ext _ _ fun z => by rw [h2 V.1 V.2, h2 V1.1 V1.2, e']))
end

variable {F E J F' E' J' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group E]
  [TopologicalSpace E] [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [Group E'] [TopologicalSpace E']
  {C : Cv p F E J} {C' : Cv p F' E' J'} {ι : F →* E} {ι' : F' →* E'} {T : Fx C.π ≃+* Fx C'.π}
  {Θ : E ≃* E'} {φ : F ≃* F'} {pr : E →* padicAbsGaloisGroup p} {pr' : E' →* padicAbsGaloisGroup p} {g g' : ℕ} {σ : padicAbsGaloisGroup p}

theorem gl_acts (hC : Gal C ι pr g) : ProPCurveIsomorphisms.Acts C.π (C.Φ.comp ι) := hC.2.2.2.2.2.2.2.2.2.1

theorem gl_cs (hC : Gal C ι pr g) (e : E) (s : Qb p) : C.Φ e (C.cs s) = C.cs (pr e s) :=
  (hC.2.2.2.2.2.2.2.2.2.2 e _).trans (congrArg _ (hC.2.2.2.2.2.2.1 e s))

theorem gl_all (hC : Gal C ι pr g) (hC' : Gal C' ι' pr' g') (h2 : ∀ e : E, pr' (Θ e) = σ * pr e * σ⁻¹)
    (hs : C.SemiT C' σ T) (hc : ∀ d : F, C.ConjugatesAction C' T (ι d) (Θ (ι d)))
    (hu : ∀ T1 : Fx C.π ≃+* Fx C'.π, C.SemiT C' σ T1 → (∀ d : F, C.ConjugatesAction C' T1 (ι d) (Θ (ι d))) → T1 = T)
    (e : E) : C.ConjugatesAction C' T e (Θ e) := by
  obtain ⟨κ, hκ⟩ := MarkedGraphOfGroups.is_kap hC.2.2.2.2.1.2.1 hC.2.2.2.2.1.2.2.2.2 e
  have key := hu ((C.Φ e).trans (T.trans (C'.Φ (Θ e)⁻¹))) (fun s => by
    rw [RingEquiv.trans_apply, RingEquiv.trans_apply, gl_cs hC e s, hs (pr e s), gl_cs hC' (Θ e)⁻¹ _, map_inv pr',
      h2 e]
    exact congrArg C'.cs (by simp)) fun d z => by
    rw [RingEquiv.trans_apply, RingEquiv.trans_apply, RingEquiv.trans_apply, RingEquiv.trans_apply,
      MarkedGraphOfGroups.tower_action_comp_conj C hκ d z, hc (κ d) (C.Φ e z), ← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul, ← map_mul,
      hκ d, map_mul Θ, map_mul Θ, map_inv Θ, mul_assoc (Θ e), inv_mul_cancel_left]
  intro z
  have k2 : C'.Φ (Θ e)⁻¹ (T (C.Φ e z)) = T z := RingEquiv.congr_fun key z
  rw [← k2, ← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]
  rfl

theorem gl_eqv {ψ : C.M ≃+* C'.M} (hC : Gal C ι pr g) (hC' : Gal C' ι' pr' g')
    (h2 : ∀ e : E, pr' (Θ e) = σ * pr e * σ⁻¹) (ho : C.OverT C' ψ T) (hc : ∀ e : E, C.ConjugatesAction C' T e (Θ e))
    (e : E) (e' : E') (he : pr' e' = σ * pr e * σ⁻¹) (z : C.M) : ψ (C.a e z) = C'.a e' (ψ z) := by
  obtain ⟨u, hu⟩ : (Θ e)⁻¹ * e' ∈ ι'.range := by
    rw [hC'.2.2.2.2.1.2.2.2.2, MonoidHom.mem_ker, map_mul, map_inv, h2, he, inv_mul_cancel]
  obtain ⟨γ, rfl⟩ := hC'.2.2.2.2.2.1.2.1 u
  apply (algebraMap C'.M (Fx C'.π)).injective
  have h3 : C'.Φ (ι' (C'.π γ)) (algebraMap C'.M (Fx C'.π) (ψ z)) = algebraMap C'.M (Fx C'.π) (ψ z) :=
    Subtype.ext ((hC'.2.2.2.2.2.2.2.2.2.1 γ _).trans (γ.commutes (ψ z)))
  rw [← ho, ← hC.2.2.2.2.2.2.2.2.2.2, hc, ho, ← hC'.2.2.2.2.2.2.2.2.2.2, eq_inv_mul_iff_mul_eq.1 hu |>.symm,
    map_mul, RingAut.mul_apply, h3]

theorem gl_phi (hC : Gal C ι pr g) (hC' : Gal C' ι' pr' g') (h2 : ∀ e : E, pr' (Θ e) = σ * pr e * σ⁻¹) :
    ∃ φ : F ≃* F', ∀ d : F, Θ (ι d) = ι' (φ d) := by
  have h : ι.range.map (Θ : E →* E') = ι'.range := by
    rw [hC.2.2.2.2.1.2.2.2.2, hC'.2.2.2.2.1.2.2.2.2]
    ext e'
    obtain ⟨e, rfl⟩ := Θ.surjective e'
    refine (Subgroup.mem_map_iff_mem (f := (Θ : E →* E')) Θ.injective).trans ?_
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, h2, conj_eq_one_iff]
  refine ⟨(MonoidHom.ofInjective hC.2.2.2.2.1.2.1).trans ((Θ.subgroupMap ι.range).trans
    ((MulEquiv.subgroupCongr h).trans (MonoidHom.ofInjective hC'.2.2.2.2.1.2.1).symm)), fun d => ?_⟩
  rw [MulEquiv.trans_apply, MulEquiv.trans_apply, MulEquiv.trans_apply, MonoidHom.apply_ofInjective_symm]
  rfl

end
end AbsoluteGrothendieck.CurveGroupIsomorphisms.FieldIsomorphism
