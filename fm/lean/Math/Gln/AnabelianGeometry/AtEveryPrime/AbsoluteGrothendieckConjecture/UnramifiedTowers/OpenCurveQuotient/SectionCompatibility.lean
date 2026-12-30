import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.OpenCurveQuotient.SectionCompatibility
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.UnramifiedTowers.OpenCurveQuotient.GaloisRestriction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.UnramifiedTowers.Statement

namespace AbsoluteGrothendieck.UnramifiedTowerOpen.OpenCurveQuotient
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CurveHodgeTateWeights.R.TowerGaloisTheory
open AbsoluteGrothendieck.ClassGroupPTorsion (GaM)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CurveHodgeTateWeights.R.CtxAtEveryPrime p} {A : CurveHodgeTateWeights.R.ArithAtEveryPrime X} (T : CurveHodgeTateWeights.R.Pre0AtEveryPrime A)
  {F : Type} [Group F] [TopologicalSpace F] [T2Space F] {π : GaM (T.M ⊤) →* F}

theorem exists_galois_map_onto_tower_group_atEveryPrime (hU : UnrAtEveryPrime T) {S : Finset (Place (Qb p) (T.M ⊤))} (hπ : CurveSurfaceGroup.Grp p S π) :
    ∃ (ι : T.KK →+* AlgebraicClosure (T.M ⊤)) (f : F →* X.F),
      (∀ r : T.M ⊤, ι r = algebraMap (T.M ⊤) (AlgebraicClosure (T.M ⊤)) r) ∧ Continuous f ∧ f.range = T.D ∧
      (∀ (γ : GaM (T.M ⊤)) (z : T.KK), γ (ι z) = ι (T.a (f (π γ)) z)) ∧
      ∀ (V : Place (Qb p) (T.M ⊤)) (O : ValuationSubring (AlgebraicClosure (T.M ⊤))) (δ : GaM (T.M ⊤)),
        CurveSurfaceGroup.Ine V O δ → f (π δ) = 1 := by
  obtain ⟨ι, φ, h1, h2, h3, h4⟩ := exists_continuous_galois_restriction_atEveryPrime T
  have hI : ∀ (V : Place (Qb p) (T.M ⊤)) (O : ValuationSubring (AlgebraicClosure (T.M ⊤))) (δ : GaM (T.M ⊤)),
      CurveSurfaceGroup.Ine V O δ → φ δ = 1 := fun V O δ h => by
    have hm : ∀ r : T.M ⊤, (r : T.KK) ∈ O.comap ι ↔ r ∈ V.1 := fun r => by
      rw [← h.1, ValuationSubring.mem_comap, ValuationSubring.mem_comap, h1]
    refine hU ⟨O.comap ι, fun c => (hm (algebraMap (Qb p) (T.M ⊤) c)).2 (V.2.1 c), fun e => V.2.2
      (eq_top_iff.2 fun r _ => (hm r).1 (e ▸ ValuationSubring.mem_top _))⟩ _ ⟨h3 ▸ ⟨δ, rfl⟩, fun z => ?_⟩
    show ι z ∈ O ↔ ι _ ∈ O
    rw [← h4]
    exact h.2 _
  have : CharZero (T.M ⊤) := algebraRat.charZero _
  obtain ⟨f, hf, hq⟩ := CurveSurfaceGroup.as_lift π φ hπ.1 hπ.2.1 h2 fun γ hγ => CurveSurfaceGroup.as_eq_one _ fun N hN hNo => by
    refine (hπ.2.2 γ).1 hγ (N.comap φ) (hN.comap φ) (hNo.preimage h2) ?_ fun W O δ _ hδ => ?_
    · obtain ⟨e, he⟩ := X.proP N hNo hN
      have h5 : (N.comap φ).index ∣ p ^ e := by
        rw [Subgroup.index_comap, ← he]
        exact Subgroup.relIndex_dvd_index_of_normal _ _
      obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Fact.out).1 h5
      exact ⟨j, hj⟩
    · rw [Subgroup.mem_comap, hI W O δ hδ]
      exact N.one_mem
  refine ⟨ι, f, h1, hf, ?_, fun γ z => by rw [hq, h4], fun V O δ h => by rw [hq, hI V O δ h]⟩
  rw [← h3]
  ext d
  exact ⟨fun ⟨y, hy⟩ => by obtain ⟨γ, rfl⟩ := hπ.2.1 y; exact ⟨γ, (hq γ).symm.trans hy⟩,
    fun ⟨γ, hγ⟩ => ⟨π γ, (hq γ).trans hγ⟩⟩

theorem exists_map_compatible_with_sections_atEveryPrime {G : Subgroup (padicAbsGaloisGroup p)} {s : G →* RingAut (AlgebraicClosure (T.M ⊤))} {ρ : G →* MulAut F}
    (hsu : Function.Surjective π) (hs : CurveSurfaceGroup.Sec p (T.M ⊤) s) (hj : CurveSurfaceGroup.IsConjugationAction₂ p s π ρ)
    {ι : T.KK →+* AlgebraicClosure (T.M ⊤)} {f : F →* X.F}
    (h1 : ∀ r : T.M ⊤, ι r = algebraMap (T.M ⊤) (AlgebraicClosure (T.M ⊤)) r) (h3 : f.range = T.D)
    (h4 : ∀ (γ : GaM (T.M ⊤)) (z : T.KK), γ (ι z) = ι (T.a (f (π γ)) z)) (V : Subgroup X.F)
    (hV : IsOpen (V : Set X.F)) : ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
      ∀ σ : G, (σ : padicAbsGaloisGroup p) ∈ U → ∃ σ0 : A.G1, ∃ t ∈ V, (σ0 : padicAbsGaloisGroup p) = σ ∧
        ∀ y : F, f (ρ σ y) = t * A.ρ1 σ0 (f y) * t⁻¹ := by
  obtain ⟨y0, hy⟩ := exists_generator_agree_up_to_action_atEveryPrime T hV
  obtain ⟨U1, a1, a2⟩ := hs.2.2 (ι T.x)
  obtain ⟨U2, b1, b2⟩ := hs.2.2 (ι y0)
  obtain ⟨N3, U3, c1, c2, c3⟩ := T.cont T.x
  obtain ⟨N4, U4, d1, d2, d3⟩ := T.cont y0
  obtain ⟨U5, e1, e2⟩ := T.img (V ⊓ N3 ⊓ N4) ((hV.inter c1).inter d1)
  refine ⟨U1 ⊓ U2 ⊓ U3 ⊓ U4 ⊓ U5, (((a1.inter b1).inter c2).inter d2).inter e1, fun σ hσ => ?_⟩
  obtain ⟨e, he, hr⟩ := e2 σ hσ.2
  have hK : ∀ c : Qb p, ι (algebraMap (Qb p) T.KK c) =
      algebraMap (T.M ⊤) (AlgebraicClosure (T.M ⊤)) (algebraMap (Qb p) (T.M ⊤) c) :=
    fun c => h1 (algebraMap (Qb p) (T.M ⊤) c)
  have hsy : ∀ z : T.KK, T.act e z = z → (T.act e).symm z = z := fun z h => (RingEquiv.symm_apply_eq _).2 h.symm
  obtain ⟨d, hd, k⟩ := hy _ ι (((s σ).toRingHom.comp ι).comp (T.act e).symm.toRingHom) (fun c => by
      obtain ⟨c, rfl⟩ := (σ : padicAbsGaloisGroup p).surjective c
      show s σ (ι ((T.act e).symm _)) = _
      rw [hK, ← hs.1, ← hr, ← T.semi, RingEquiv.symm_apply_apply, hK])
    (by
      show s σ (ι ((T.act e).symm _)) = _
      rw [hsy _ (c3 e he.1.2 (hr ▸ hσ.1.1.2)), a2 σ hσ.1.1.1.1])
    (by
      show s σ (ι ((T.act e).symm _)) = _
      rw [hsy _ (d3 e he.2 (hr ▸ hσ.1.2)), b2 σ hσ.1.1.1.2])
  let e' : T.E := ⟨_, hd.1⟩ * e
  have k' : ∀ z : T.KK, s σ (ι z) = ι (T.act e' z) := fun z => by
    rw [map_mul, RingAut.mul_apply, ← galoisTowerAction_eq_act_of_inl_mem_atEveryPrime T hd.1, ← k]
    show _ = s σ (ι ((T.act e).symm _))
    rw [RingEquiv.symm_apply_apply]
  have hi : ∀ z : AlgebraicClosure (T.M ⊤), s σ (s σ⁻¹ z) = z := fun z => by
    rw [← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  refine ⟨(e : CurveHodgeTateWeights.R.ArithmeticSemidirectProductAtEveryPrime A).right, d * (e : CurveHodgeTateWeights.R.ArithmeticSemidirectProductAtEveryPrime A).left, V.mul_mem hd.2 he.1.1, hr, fun y => ?_⟩
  obtain ⟨γ, rfl⟩ := hsu y
  obtain ⟨γ', hγ⟩ := CurveSurfaceGroup.as_conj (M := T.M ⊤) (s σ) (fun z => by
    obtain ⟨z', hz'⟩ := hs.2.1 σ⁻¹ z
    exact ⟨z', by rw [← hz', hi]⟩) γ
  have m1 : f (π γ) ∈ T.D := h3 ▸ ⟨_, rfl⟩
  have m2 : f (π γ') ∈ T.D := h3 ▸ ⟨_, rfl⟩
  have q : (⟨_, m2⟩ : T.E) * e' = e' * ⟨_, m1⟩ := T.faith (RingEquiv.ext fun z => ι.injective (by
    rw [map_mul T.act _ e', map_mul T.act e', RingAut.mul_apply, RingAut.mul_apply, ← galoisTowerAction_eq_act_of_inl_mem_atEveryPrime T m1, ← galoisTowerAction_eq_act_of_inl_mem_atEveryPrime T m2, ← h4,
      ← k', ← k', hγ, h4]))
  have q' := congrArg (fun z : T.E => (z : CurveHodgeTateWeights.R.ArithmeticSemidirectProductAtEveryPrime A).left) q
  rw [← hj σ γ γ' hγ, eq_mul_inv_iff_mul_eq]
  simpa [e'] using q'

end

end AbsoluteGrothendieck.UnramifiedTowerOpen.OpenCurveQuotient
