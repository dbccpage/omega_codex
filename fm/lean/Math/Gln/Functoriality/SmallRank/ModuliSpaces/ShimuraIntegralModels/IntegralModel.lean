import Gln.Functoriality.SmallRank.AbelianVarieties.PotentialGoodReduction.EtaleIsogeny
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ModelExistence
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
namespace Crystallinity.ShimuraVarietyDatum
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.PointsWithModels CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
def ModelExP : Prop := ∀ (c : UnitaryAlgebraSetting) (T : UnitarySimilitudeShimura.Tower c.C c.I) (_ : ShimuraTowerIdentification₂ c T) (w : Pl c.k) (l : Loc c.D w)
  (ψ : Spl c.B c.D.N w) (i : Lev c.D) (S : Sh i (sW w)), c.b.IsLoc l ψ → UnitarySimilitudeShimura.SplitE c.E₀ w → IsProj S.f →
  l.Good i → ∃ M : UnitarySimilitudeShimura.Model T c.E₀ (c.b.K i) ψ, OrdAff l S → M.Aff
set_option maxHeartbeats 1000000 in
theorem modelExP_of (H : PointsWithModels.Hy) (cx : ExistsLocalSetting) (ss : ShSmooth) (gp : GenPure) (gf : GenFib)
    (hm : HeckeMap) (gl : Glue) (bd : PELDatumDictionary) (ce : HeckeCorrespondenceExists₂) (lm : LieConditionConnectedLine) (ls : LieScalEx) (tp : TowerPointCalculus)
    (ui : UnIff) : ModelExP := by
  intro c T L w l ψ i S loc spl hpj hi
  have hp := proper_of hpj
  have X : ∀ v, Cx l v := fun v => (nonempty_of_existsLocalSetting hi S hp cx v).some
  obtain ⟨v₀⟩ := over_ex w
  obtain ⟨S', j, pb, hj⟩ := gen_ex hi S H.rd.sh
  obtain ⟨ε, hε⟩ := iso_ex L (toK_comp_eq_algebraMap w) S'
  have hsm : SmoothOfRelativeDimension (c.D.N - 1) S.f := by
    letI := localRingAlgebra₂ w
    haveI := localRing_frac w
    exact ss ((X v₀).ctx hi) ((X v₀).primeProjectiveModelSetting hi S hp) c.k _ S'.f j (auxiliary_finiteness w) pb (pure gp (toK_comp_eq_algebraMap w) S')
  have hsm' : Smooth S.f := SmoothOfRelativeDimension.smooth (c.D.N - 1) _
  obtain ⟨-, dN, hN, dF, -⟩ := (bd c.k c.E₀ c.B c.C c.I.φ c.D c.b c.base).2.2.2.2 w l ψ loc spl
  have cw := loc.1
  have dP : ∀ δ, l.InP δ ↔ UnitarySimilitudeShimura.InP ψ (c.b.eG δ) := fun δ => by rw [Loc.InP, cw]; rfl
  have dS : ∀ δ, l.Slope δ ↔ UnitarySimilitudeShimura.Slope ψ (c.b.eG δ) := fun δ => by rw [Loc.Slope, dP, cw]; rfl
  have gpr : ∀ (K : Type) [Field K] [Algebra (UnitarySimilitudeShimura.LocalizedIntegers w) K] [IsFractionRing (UnitarySimilitudeShimura.LocalizedIntegers w) K] (j : Lev c.D)
      (T : Sh j ((algebraMap (UnitarySimilitudeShimura.LocalizedIntegers w) K).comp (sW w))), IsProper T.f := fun K _ _ _ j T => by
    haveI := charZero_ow w
    have inj := IsFractionRing.injective (UnitarySimilitudeShimura.LocalizedIntegers w) K
    haveI : CharZero K := charZero_of_injective_ringHom inj
    exact proper_of (gf c K _ (inj.comp (toLocalRing_injective w)) j T)
  let F := fun v => Cx.fam (X v) hi S hp L H hN
  refine ⟨{
    X := S.X
    f := S.f
    sp := ⟨hsm, hpj⟩
    j := ε.hom ≫ j
    pb := ?_
    corr := corr hi S L (X v₀) hp hsm' H.rd.sh gf hm gl H.rd.ent ce S' j pb hj hε
    red := fun v => Cx.red (X v) hi S hp L H hN
    red_spec := fun v p x hx => Cx.red_spec (X v) hi S hp L H hN _ (fun p u h => ?_) p x hx
    red_surj := fun v => Cx.red_surj (X v) hi S hp L H hN
    W := fun v p => (F v).W p
    W_act := fun v p δ => ?_
    W_ne := fun v p => (F v).W_ne H p
    W_red := fun v p p' e => (F v).W_red H ((Cx.red_iff (X v) hi S hp L H hN p p').1 e)
    frob := fun v p δ c' a h1 h2 h3 h4 h5 => ?_
    Ig := fun v p p' => (F v).IsSameIgusaPointInFamily p p'
    igusa_standard_line := fun v p p' h => ⟨h.1, (show (F v).W p' = _ from h.2.1).trans (show (F v).W p = _ from h.1).symm⟩
    ig_N := fun v p δ h1 h2 => ?_
    ig_symm := fun v p p' => (F v).isSameIgusaPoint_symm
    ig_trans := fun v p p' p'' => (F v).isSameIgusaPoint_trans
    ig_act := fun v p p' δ h1 h2 => ?_
    ig_red := fun v p p' h1 h2 => ?_
    ig_free := fun v p a h1 h2 => ?_
    lift := fun v p δ h1 h2 => ?_
    lift_uniq := fun v p p' δ n n' h1 h2 h3 h4 h5 h6 => ?_
    lie := fun v p τ γ lam δ h1 h2 h3 => ?_ }, fun oa v => ?_⟩
  · have := (IsPullback.of_horiz_isIso (fst := ε.hom) (snd := T.f _) (f := S'.f) (g := 𝟙 _)
      ⟨by rw [hε.1, Category.comp_id]⟩).paste_horiz pb
    rwa [Category.id_comp] at this
  · have := hj Qb (algebraMap c.k Qb) u (_ ≫ ε.hom) ((Category.assoc _ _ _).trans (hε.2 p u h))
    rw [Category.assoc] at this ⊢
    exact this
  · obtain ⟨δ, rfl⟩ := c.b.eG.surjective δ
    rw [← cw]; exact (F v).W_act H p δ
  · obtain ⟨δ, rfl⟩ := c.b.eG.surjective δ
    obtain ⟨c', rfl⟩ := c.b.eG.surjective c'
    rw [← map_inv, ← cw] at h2
    rw [← cw] at h3 h4
    obtain ⟨e1, e2⟩ := dF δ c' a h1 h2 h4 h5
    rw [← map_mul]
    exact Cx.red_frob (X v) hi S hp L H hN e1 (by rw [e2]; exact h3)
  · obtain ⟨δ, rfl⟩ := c.b.eG.surjective δ
    exact (F v).isSameIgusaPoint_act_of_inN H h1 ((dN δ).2 h2)
  · obtain ⟨δ, rfl⟩ := c.b.eG.surjective δ
    exact (F v).isSameIgusaPoint_act H h1 ((dP δ).2 h2)
  · refine (Cx.red_iff (X v) hi S hp L H hN p p').trans (((F v).reduction_eq_iff_isSameIgusaPoint H h1.1 h2.1).trans ⟨?_, ?_⟩)
    · rintro ⟨a, a1, a2, a3⟩
      exact ⟨_, mem_K.2 a1, (dP a).1 a2, a3⟩
    · rintro ⟨a, a1, a2, a3⟩
      obtain ⟨a, rfl⟩ := c.b.eG.surjective a
      exact ⟨a, mem_K.1 a1, (dP a).2 a2, a3⟩
  · obtain ⟨a, rfl⟩ := c.b.eG.surjective a
    exact (dN a).1 ((F v).inN_of_isSameIgusaPoint_act H (mem_K.1 h1) h2)
  · obtain ⟨δ, rfl⟩ := c.b.eG.surjective δ
    obtain ⟨p', n, a1, a2, a3⟩ := (F v).lift H (auxiliary_finiteness w) hsm' gpr ((dP δ).2 h1.1) h2
    exact ⟨p', c.b.eG n, a1, (dN n).1 a2, by rw [← map_mul]; exact a3⟩
  · obtain ⟨δ, rfl⟩ := c.b.eG.surjective δ
    obtain ⟨n, rfl⟩ := c.b.eG.surjective n
    obtain ⟨n', rfl⟩ := c.b.eG.surjective n'
    rw [← map_mul] at h5 h6
    obtain ⟨m, a1, a2⟩ := (F v).uniq H (slope_r ((dS δ).2 h1) ((dN n).2 h3)) (slope_r ((dS δ).2 h1) ((dN n').2 h4))
      h5 h6 h2
    exact ⟨_, (dN m).1 a1, a2⟩
  · obtain ⟨δ, rfl⟩ := c.b.eG.surjective δ
    rw [← cw]
    exact Cx.lie (X v) hi S hp L H hN lm ls tp ui p τ γ lam δ h1 h2 ((dS δ).2 h3)
  · obtain ⟨U, h1, h2⟩ := oa v
    refine ⟨U, h1, fun p hU => (F v).aff H p (X v).ρ fun o ho => h2 _ o ?_ hU⟩
    exact ho.trans (congrArg (S.pt · o) (X v).ρ_r)

end Crystallinity.ShimuraVarietyDatum
