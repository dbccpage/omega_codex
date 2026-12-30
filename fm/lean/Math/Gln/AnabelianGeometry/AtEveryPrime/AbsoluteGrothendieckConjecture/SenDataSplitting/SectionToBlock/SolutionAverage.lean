import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SectionToBlock.SolutionAverage
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.SectionToBlock.ContinuousHomomorphism
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.SectionToBlock.SolutionOnSubgroup

namespace AbsoluteGrothendieck.W71.Pn
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenSplittingMarkedGroup

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem point_beta_add₆_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (a b : M.B) : z.β (a + b) = z.β a + z.β b := by
  unfold PtAtEveryPrime.β form
  simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, mul_add]

theorem point_FF_le_of_genOver_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} {L : Subfield z.G.CC} {x0 : z.G.CC}
    {F : Polynomial z.G.CC} (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) : z.G.FF ≤ L :=
  fun _ ha => hL.2.2.2.2 ▸ Subfield.subset_closure (Or.inl ha)

theorem exists_coboundary_eq_neg_beta_ab₂_atEveryPrime (hHy : EtaExistsUnique p) (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (L : Subfield z.G.CC) (x0 : z.G.CC)
    (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext hL))
    (res : isometricAutFixing A.H →* A.U) (cc : RingAut z.G.CC → X.F) (hres : GaussFieldAbelConverse.IsRes A res)
    (hV : ∀ σ : isometricAutFixing A.H, cc σ.1 ∈ M.V)
    (hcoc : ∀ (σ τ : isometricAutFixing A.H) (u : X.H0), (u : padicInertiaSubgroup p) = res σ → cc (σ * τ).1 = cc σ.1 * X.ρ u (cc τ.1))
    (hfac : ∀ W : Subgroup X.F, IsOpen (W : Set X.F) →
      factorsThroughFiniteQuotient A.H fun σ => (QuotientGroup.mk (cc σ.1) : X.F ⧸ W))
    (h0 : ∀ k, ∑ j, z.G.θ j * z.G.frm (z.c j) (fun i => z.G.hy (fun δ => M.ab (cc δ.1)) i k) = 0) :
    ∃ x2 : z.G.CC, ∀ σ : isometricAutFixing L, σ.1 x2 - x2 = - z.β (M.ab (cc σ.1)) := by
  classical
  have hG := gHom_ab_comp_of_factorsThroughFiniteQuotient₂_atEveryPrime GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂ X M z L x0 F hL A res cc hres hV hcoc hfac
  set κ : z.G.De → M.B := fun δ => M.ab (cc δ.1) with hκ
  obtain ⟨-, hH, -⟩ := hHy (M.d + 1) M.h z.G
  obtain ⟨⟨u, T0, hT0, hT0'⟩, -⟩ := hH κ hG
  obtain ⟨hVo, -, act, c, up, U, hP, -⟩ := M.ex
  have hadd : ∀ v ∈ M.V, ∀ w ∈ M.V, M.ab (v * w) = M.ab v + M.ab w :=
    fun v hv w hw => funext fun i => (hP.2.2.1 i).2 v hv w hw
  obtain ⟨-, -, -, -, hRr⟩ := GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂ p z.G.CC (z.G.ext hL) A
  have hone := (hRr res hres).2.1
  have hFL := point_FF_le_of_genOver_atEveryPrime hL
  let jL : isometricAutFixing L → z.G.De := fun σ => ⟨σ.1, σ.2.1, fun a ha => σ.2.2 a (hFL ha)⟩
  let jH : isometricAutFixing L → isometricAutFixing A.H := fun σ => ⟨σ.1, σ.2.1, fun a ha => σ.2.2 a (A.H_le ha)⟩
  have hres1 : ∀ σ : isometricAutFixing L, res (jH σ) = 1 := fun σ => (hone _).2 fun a ha => σ.2.2 a ha
  have hkadd : ∀ σ τ : isometricAutFixing L, M.ab (cc (σ * τ).1) = M.ab (cc σ.1) + M.ab (cc τ.1) := by
    intro σ τ
    have h := hcoc (jH σ) (jH τ) 1 (by rw [hres1 σ]; simp)
    have e : (σ * τ).1 = (jH σ * jH τ).1 := rfl
    rw [e, h, map_one, MulAut.one_apply]
    exact hadd _ (hV (jH σ)) _ (hV (jH τ))
  set y : z.G.CC := ∑ j, z.G.θ j * z.G.frm (z.c j) u with hy
  set φ : isometricAutFixing L → z.G.CC := fun σ => σ.1 (-y) - (-y) + z.β (M.ab (cc σ.1)) with hφ
  have hfixL : ∀ (σ : isometricAutFixing L) (a : M.B), σ.1 (z.β a) = z.β a := fun σ a => σ.2.2 _ (hFL (point_beta_mem_FF₃_atEveryPrime z a))
  have hcocφ : ∀ σ τ : isometricAutFixing L, φ (σ * τ) = φ σ + ((isometricAutFixing L).subtype σ) (φ τ) := by
    intro σ τ
    simp only [hφ, Subgroup.coe_subtype, map_add, map_sub, hfixL, hkadd, point_beta_add₆_atEveryPrime]
    change σ.1 (τ.1 (-y)) - -y + (z.β (M.ab (cc σ.1)) + z.β (M.ab (cc τ.1))) = _
    ring
  have hT0L : finsetAlgebraicOver L T0 := fun s hs => by
    obtain ⟨q, hq0, hq, hqs⟩ := hT0 s hs
    exact ⟨q, hq0, fun n => hFL (hq n), hqs⟩
  obtain ⟨N, hNn, hNf, hNfix⟩ := exists_normal_finite_index_fixing_finset L T0 hT0L
  have hvan : ∀ n ∈ N, φ n = 0 := by
    intro n hn
    obtain ⟨-, hE⟩ := hT0' (jL n) (hNfix n hn)
    have hb := beta_eq_coboundary_of_eta_annihilated_atEveryPrime z κ u (jL n) hE h0
    simp only [hφ]
    change n.1 (-y) - -y + z.β (κ (jL n)) = 0
    rw [hb, map_neg]
    ring
  obtain ⟨y2, hy2⟩ := coboundary_of_vanishes_on_finite_index_normal (isometricAutFixing L).subtype N φ hcocφ hvan
  refine ⟨-y - y2, fun σ => ?_⟩
  have := hy2 σ
  simp only [hφ, Subgroup.coe_subtype] at this
  rw [map_sub]
  linear_combination this

end

end AbsoluteGrothendieck.W71.Pn
