import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SystemCentralCharacter.LocalConstants
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SystemCentralCharacter
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.Cen2

variable {k : Fld} [NumberField k] [IsCMField k]

theorem inertPlace_act_scalar {F' : Type} [Field F'] [NumberField F'] [Algebra F' k] {G : Glob F' k} (Q : QL G) {N : ℕ}
    (S : Matrix (Fin N) (Fin N) Q.x.K) (y : Q.x.Kˣ) :
    Q.act S ((y : Q.x.K) • 1) = ((y : Q.x.K)⁻¹ * Q.σ y) • S := by
  unfold QL.act QL.entrywiseConjugate
  have hinv : ((y : Q.x.K) • (1 : Matrix (Fin N) (Fin N) Q.x.K))⁻¹ = (y : Q.x.K)⁻¹ • 1 :=
    Matrix.inv_eq_left_inv (by rw [smul_mul_smul, inv_mul_cancel₀ y.ne_zero, one_smul, mul_one])
  have hmap : ((y : Q.x.K) • (1 : Matrix (Fin N) (Fin N) Q.x.K)).map Q.σ = Q.σ y • 1 := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [hinv, hmap, Matrix.smul_mul, one_mul, Matrix.mul_smul, mul_one, smul_smul, mul_comm]

theorem ideleComponent_mul₂ (w : RamanujanSelberg.Pl k) (a b : (RamanujanSelberg.Ad k)ˣ) : zc w (a * b) = zc w a * zc w b := by
  unfold zc; exact map_mul _ _ _

theorem ideleComponent_inv₂ (w : RamanujanSelberg.Pl k) (a : (RamanujanSelberg.Ad k)ˣ) : zc w a⁻¹ = (zc w a)⁻¹ := by
  unfold zc; exact map_inv _ _

theorem finsupp_F {V : Type} (F : V → ℂ) (hev : ∀ᶠ v in cofinite, F v = 1) : (Function.mulSupport F).Finite :=
  Filter.eventually_cofinite.mp hev

theorem finCen_of (hSat : SatCen) (hLS : SplitCentralLawOnS) (hLN : SplitCentralLawUnramified) (hLI : InertCentralLawUnramified) (hCI : InertConjugationIsLocal) (hGL : GlobLaw)
    (hGD : GrpDet) (hSm : SmoothS) : ArtinGalois.AutomorphicHeckeAnalysis.FinCen := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.FinCen ForallGlobalChoices ForallTwistData
  intro hT hN hM hSp k _ _ k' L K _ _ hS T gc hB g n O hn κ Tw hTw S i t ht f hf ω hω z s hs
  obtain ⟨fn, fpos, fφ, fcusp⟩ := f
  obtain rfl : fn = 2 * n + 1 := hf.1.1.trans hTw
  obtain ⟨fv, hfv1, hfv2, hP⟩ := S.pure i 0 (fun p hp => absurd hp (by simp))
  obtain ⟨Φs, Φi, hprod, hcof, hsplit, hinert⟩ := hP
  have hfv1' : ∀ x : (W0 T Tw n gc).K, ∏ᶠ v, fv v (x v) = 1 := fun x => by
    rw [hfv1 x]; exact Finsupp.prod_zero_index
  have hs' : g.InAdelicSymmetricSpace (g.act s (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z)) := mem_symmetricSpace_act₃ g hs _
  rw [act_scalarGL] at hs' ⊢
  have hF : ∀ x, g.InAdelicSymmetricSpace x → (Function.mulSupport fun v : (places k).V =>
      (if h : (places k).split v then Φs v h (cpt (g.Qs v h).w x).val else Φi v h (cpt (g.Qi v h).w x).val)).Finite := by
    intro x hx
    apply finsupp_F
    have hK : ∀ᶠ v : (places k).V in cofinite, cpt v.1 x ∈ RamanujanSelberg.KO v.1 (2 * n + 1) :=
      (Function.Injective.tendsto_cofinite (f := (Subtype.val : (places k).V → RamanujanSelberg.Pl k))
        Subtype.val_injective).eventually (eventually_component_mem_integralGL₂ x)
    exact (hcof.and hK).mono fun v hv => hv.1 x hx hv.2
  have hloc : ∀ v : (places k).V,
      (if h : (places k).split v then Φs v h (cpt (g.Qs v h).w (RamanujanSelberg.blockScalarDiagonal (2 * n + 1)
          (z⁻¹ * Units.map g.c.toRingHom.toMonoidHom z) * s)).val
        else Φi v h (cpt (g.Qi v h).w (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) (z⁻¹ * Units.map g.c.toRingHom.toMonoidHom z) * s)).val) =
      (if (places k).split v then (ω (finitePlaceIdele v.1 (zc v.1 (z⁻¹ * Units.map g.c.toRingHom.toMonoidHom z))))⁻¹ else 1) *
      (if h : (places k).split v then Φs v h (cpt (g.Qs v h).w s).val else Φi v h (cpt (g.Qi v h).w s).val) := by
    intro v
    by_cases h : (places k).split v
    · rw [dif_pos h, dif_pos h, if_pos h]
      obtain ⟨ωv, E, htest, hdual, hcase⟩ := hsplit v h
      have hw : (g.Qs v h).w = v.1 := (g.hs v h).1
      by_cases hΦ : ∃ M, Φs v h M ≠ 0
      · have hlaw : ∀ x, (ωv x : ℂ) * ω (finitePlaceIdele (g.Qs v h).w x) = 1 := by
          split_ifs at hcase with hvS
          · have hvS' : v.1 ∈ Tw.S := Finset.mem_subtype.mp hvS
            exact hLS hSp k g.G (g.Qs v h) (2 * n) ωv (Φs v h) E htest hdual (fun o => (hcase o).2.1) fφ ω fcusp hω
              (fun o => (hcase o).2.2 t ht fφ fcusp hf) (hSm k Tw i.1 t _ hf _ (by rw [hw]; exact hvS')) hΦ
          · obtain ⟨p, -, -, hp⟩ := hcase
            have hv1 : v.1 ∉ Tw.S := fun hmem => hvS (Finset.mem_subtype.mpr hmem)
            obtain ⟨c, hc0, hc⟩ := exists_const_of_finprod_eq_one fv hfv1' hfv2 v
            have hsat : RamanujanSelberg.Sat (g.Qs v h).w fφ (t ⟨v.1, hv1⟩) := by rw [hw]; exact hf.2.2.1 ⟨v.1, hv1⟩
            have hz := zeta_spec hSat hM hB Tw n hTw i v hv1 t ht
            rw [hTw] at hz
            exact hLN hT k g.G (g.Qs v h) (2 * n) ωv (Φs v h) E c _ (fun o => (p o).val.val) htest hc0
              (fun o => ((hp o).1).trans (hc _)) (fun o => hGD n _ (p o)) (fun o => (hp o).2) fφ ω _ hω fcusp.ne hsat hz
        rw [cpt_dia_mul_val_eq_smul, htest.2.2, eq_inv_of_mul_eq_one_left (hlaw _), apply_finiteIdele_component_congr ω _ hw]
      · push Not at hΦ
        rw [hΦ, hΦ, mul_zero]
    · rw [dif_neg h, dif_neg h, if_neg h, one_mul]
      obtain ⟨ωv, E, htest, p, -, -, hp⟩ := hinert v h
      have hw : (g.Qi v h).w = v.1 := (g.hi v h).1
      have hcj : ArtinGalois.PW.conjOf (g.Qi v h).w = (g.Qi v h).w := by
        rw [hw]; exact not_not.mp h
      obtain ⟨c, hc0, hc⟩ := exists_const_of_finprod_eq_one fv hfv1' hfv2 v
      have h1 := hLI hT k g.G (g.Qi v h) (2 * n) ωv (Φi v h) E c (fun o => (p o).val.val) htest hc0
        (fun o => ((hp o).1).trans (hc _)) (fun o => hGD n _ (p o)) (fun o => (hp o).2)
      have hzc : (zc (g.Qi v h).w (z⁻¹ * Units.map g.c.toRingHom.toMonoidHom z) : (g.Qi v h).x.K) =
          ((zc (g.Qi v h).w z : (g.Qi v h).x.K))⁻¹ * (g.Qi v h).σ (zc (g.Qi v h).w z) := by
        rw [ideleComponent_mul₂, Units.val_mul, ideleComponent_inv₂, Units.val_inv_eq_inv_val]
        congr 1
        exact hCI k g (g.Qi v h) hcj z.val
      rw [cpt_dia_mul_val_eq_smul, hzc, ← inertPlace_act_scalar, htest.2.2.2, h1, Units.val_one, one_mul]
  have hLam : (Function.mulSupport fun v : (places k).V =>
      (if (places k).split v then (ω (finitePlaceIdele v.1 (zc v.1 (z⁻¹ * Units.map g.c.toRingHom.toMonoidHom z))))⁻¹
        else 1)).Finite := by
    refine ((hF _ hs').union (hF _ hs)).subset fun v hv => ?_
    by_contra hc
    simp only [Set.mem_union, Function.mem_mulSupport, not_or, not_not] at hc
    apply hv
    have := hloc v
    rw [hc.1, hc.2, mul_one] at this
    exact this.symm
  refine (hprod _ hs').trans ((finprod_congr hloc).trans ((finprod_mul_distrib hLam (hF _ hs)).trans ?_))
  rw [← hprod _ hs, hGL hT hM k hB Tw n i.1 t _ hTw hf ω hω g z]
  rfl

end ArtinGaloisProofs.SystemCentralCharacter
