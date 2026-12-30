import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalUnramified.ThirdPlace
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalUnramified.Hypotheses
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.GluingTransport
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCM.FiniteLocalRingPoints
section

open CharactersWithLocalConditions LocalLiftingRing LocalLiftingRing.A IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false

noncomputable section
namespace LocalGlobalTorsion.T.UnramifiedGluing
open LocalGlobalTorsion.T.RepresentationGluing
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F] {D : PGL2HeckeData F E}

theorem exists_gluedFontaineLaffailleRep_unramified (hcw : FiniteLocalAlgebraPoints.CovWDescR) {ι : Ql l ≃+* ℂ} {ρb : Rep 2 (kl l)} {ab : Pl F → kl l} {w₀ : Pl F}
    {X : Finset (Pl F)} {I : Type} [Finite I] [Nonempty I] (c : I → Pc D E') (hP : ∀ i, UnramifiedPieceHypotheses ι ρb ab (c i) w₀ X)
    (ρ : ∀ i, Rep 2 (c i).T.R) (hT : ∀ i, PieceType₂ D ρb w₀ X (c i).T (c i).ev (ρ i))
    (hlg : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Large E F P) :
    ∃ (A : CompleteNoetherianLocalAlgebra E) (ev : D.T₀ →ₐ[OE E] A.R) (R : Rep 2 A.R), GluedFontaineLaffailleRep D ρb w₀ X A ev R ∧
      RingHom.ker ev = ⨅ i, RingHom.ker (c i).ev := by
  obtain ⟨A, ev, R, p, Y, h⟩ := run c hP ρ hT
  refine ⟨A, ev, R, ⟨h.fin, h.surj, h.typ, fun P hPm hl hw => ?_⟩, h.ker⟩
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have t : At l F P := ⟨inferInstance, hPm, hl⟩
  have fdE := (hP i₀).ok.fd
  have hLoc : IsLift E (loc F P) ρb (maximalIdeal A.R) R := lift_mono inf_le_right h.typ.lift
  have hcW : DerivedPatching.CoveredByFlatLiftAfterInjection (loc F P) ρb (TameTaylorWilesSystems.Box 2 1 F P) A R :=
    hcw l E E' A I (fun i => (c i).T) p (loc F P) 2 ρb (TameTaylorWilesSystems.Box 2 1 F P) R ρ Y (hP i₀).le fdE (hP i₀).fd h.fin
      (fun i => (hP i).pc.fin) h.inj h.max h.alg
      (fun s s' r r' ⟨Z, hZ⟩ hb => Crystallinity.InterpolationAveraging.box_of_generic_iso t r r' ⟨Z, hZ⟩ hb) hLoc (fun i g hg => h.cj i g hg.2)
      (fun i => cov_mono (fun s hs => hs.1) ((hT i).fl P hPm hl hw))
  exact DerivedPatching.B.covOfM l 2 1 E F P ρb A R t fdE (hlg P hPm hl) h.fin hLoc hcW

theorem glue_of (hcw : FiniteLocalAlgebraPoints.CovWDescR) : GluingUnramified := by
  refine ⟨60, ?_⟩
  intro l _ F _ _ ι E D ρb ab 𝔞 δ hL hlg hok hres habr hDS hpc
  obtain ⟨w₀, hw₀⟩ := exists_place_over_prime₃ F l
  obtain ⟨P₁, P₂, hm₁, hm₂, hl₁, hl₂, hns⟩ := hL.two
  obtain ⟨w₁, hw₁, hne0, hne1⟩ := third hres.bs.2.2 hm₁ hm₂ hl₁ hl₂ hns w₀
  set M : ℕ := 53 * ∏ w ∈ D.Y, (qw w - 1) with hMd
  have hM : 0 < M := Nat.mul_pos (by norm_num) (Finset.prod_pos fun w _ => by
    have := two_le_residueCard₆ w
    omega)
  obtain ⟨E₁, hE₁, fd₁, ζ, hζ⟩ := exists_finite_ext_isPrimitiveRoot E M hM hok.fd
  have pr : ∀ n, n ∣ M → ∀ E' : Cf l, E₁ ≤ E' → ∃ ζ' : OE E', IsPrimitiveRoot ζ' n := fun n hn E' hle => by
    obtain ⟨a, e⟩ := hn
    have hsub : OE E₁ ≤ OE E' := fun _ ho => ⟨hle ho.1, ho.2⟩
    have h1 : IsPrimitiveRoot (ζ ^ a) n := hζ.pow hM (by rw [e, mul_comm])
    exact ⟨Subring.inclusion hsub (ζ ^ a),
      h1.map_of_injective (f := Subring.inclusion hsub) (Subring.inclusion_injective hsub)⟩
  have mkH : ∀ (E' : Cf l) (_ : E₁ ≤ E') (_ : FiniteDimensional ℚ_[l] E') (c : Pc D E') (w : Pl F)
      (X : Finset (Pl F)), w ∈ UnitaryTraceFormula.ovP F l → (∀ w ∈ X, cP (E := F) w ∈ X) → c.IsUnramifiedTwistPiece ab w X →
      (∀ θ R, Adm c X θ R → IsLimitOfGL4CuspForms ι c w X θ R) → UnramifiedPieceHypotheses ι ρb ab c w X := fun E' hle fd' c w X hw hx hc hlf => by
    exact ⟨habr, hok, hw, hx, hres, hc, fd', hE₁.trans hle, pr 53 (Dvd.intro _ rfl) E' hle, hL.lt, hlf⟩
  have pcy : ∀ E' : Cf l, E₁ ≤ E' → PcY D E' := fun E' hle v hv n _ _ _ hq => by
    refine pr n ?_ E' hle
    have h2 := two_le_residueCard₆ v
    have h1 : n ∣ qw v - 1 := (Nat.modEq_iff_dvd' (by omega)).1 hq.symm
    exact dvd_mul_of_dvd_right (h1.trans (Finset.dvd_prod_of_mem (fun w => qw w - 1) hv)) 53
  obtain ⟨E', X₁, I₁, fI₁, c₁, hE', fd', hd₁, hx₁, hpw₁, hc₁⟩ := hDS w₀ hw₀ D.B E₁ hE₁ fd₁
  obtain ⟨E'', X₂, I₂, fI₂, c₂, hE'', fd'', hd₂, hx₂, hpw₂, hc₂⟩ := hDS w₁ hw₁ (D.B ∪ X₁) E₁ hE₁ fd₁
  have top_of : ∀ (J : Ideal D.T₀), J = ⊤ → J ^ δ ≤ 𝔞 → 𝔞 = ⊤ := fun J e h => by
    rw [e, Ideal.top_pow] at h
    exact top_le_iff.1 h
  rcases isEmpty_or_nonempty I₁ with e₁ | e₁
  · exact Or.inl (top_of _ (iInf_of_empty _) hpw₁)
  rcases isEmpty_or_nonempty I₂ with e₂ | e₂
  · exact Or.inl (top_of _ (iInf_of_empty _) hpw₂)
  have hP₁ : ∀ i, UnramifiedPieceHypotheses ι ρb ab (c₁ i) w₀ X₁ := fun i => mkH E' hE' fd' _ w₀ X₁ hw₀ hx₁ (hc₁ i).1 (hc₁ i).2
  have hP₂ : ∀ i, UnramifiedPieceHypotheses ι ρb ab (c₂ i) w₁ X₂ := fun i => mkH E'' hE'' fd'' _ w₁ X₂ hw₁ hx₂ (hc₂ i).1 (hc₂ i).2
  have hd₂' : Disjoint X₂ D.B := hd₂.mono_right Finset.subset_union_left
  have hX : Disjoint X₁ X₂ := (hd₂.mono_right Finset.subset_union_right).symm
  have r₁ := fun i => hpc E' (c₁ i) w₀ X₁ (hP₁ i) (pcy E' hE') hd₁
  have r₂ := fun i => hpc E'' (c₂ i) w₁ X₂ (hP₂ i) (pcy E'' hE'') hd₂'
  choose ρ₁ hT₁ using r₁
  choose ρ₂ hT₂ using r₂
  obtain ⟨A₁, ev₁, R₁, hF₁, hk₁⟩ := exists_gluedFontaineLaffailleRep_unramified hcw c₁ hP₁ ρ₁ hT₁ hlg
  obtain ⟨A₂, ev₂, R₂, hF₂, hk₂⟩ := exists_gluedFontaineLaffailleRep_unramified hcw c₂ hP₂ ρ₂ hT₂ hlg
  rw [← hk₁] at hpw₁
  rw [← hk₂] at hpw₂
  have hpow : (RingHom.ker ev₁ ⊔ RingHom.ker ev₂) ^ (2 * δ) ≤ 𝔞 := by
    rw [two_mul]
    exact Ideal.sup_pow_add_le_pow_sup_pow.trans (sup_le hpw₁ hpw₂)
  by_cases hne : RingHom.ker ev₁ ⊔ RingHom.ker ev₂ = ⊤
  · left
    rw [hne, Ideal.top_pow] at hpow
    exact top_le_iff.1 hpow
  · right
    obtain ⟨A, ev, ρ, f1, f2, f3, f4⟩ := glue2 hres ⟨hne0, hne1⟩ hX hF₁ hF₂ hne
    exact ⟨A, ev, ρ, f1, f2, f3, f4 ▸ hpow⟩
end LocalGlobalTorsion.T.UnramifiedGluing
end
end
section

namespace LocalGlobalTorsion.T
theorem gluingUnramified_of_cover_descent (hcw : RepresentationGluing.FiniteLocalAlgebraPoints.CovWDescR) : GluingUnramified := UnramifiedGluing.glue_of hcw
theorem glueU_holds : GluingUnramified := gluingUnramified_of_cover_descent RepresentationGluing.covWDescR_holds
end LocalGlobalTorsion.T
end
