import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Companions.PositionLimit
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Pole.RankLemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.CohomologyCoordinates
open ArtinAllFieldsProofs.RankOneLaplace
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂ ArtinAllFields.EF.MC ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open ArtinAllFields.EF.An (HolOn IsPt)
open ArtinAllFields.EF.LocalAtP (OfType IsOrd V2)
open scoped ArtinAllFields.EF.An
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {R : Type} [CommRing R] [IsCNL R] [PComplete p R] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}
variable [Algebra (Z2 p) R]

theorem p_mem' : ((p : ℕ) : Iwasawa R 𝒯.G) ∈ maximalIdeal (Iwasawa R 𝒯.G) := PComplete.mem_maximalIdeal p _

theorem cont_twist {χ : F.G →* Rˣ} (h : Good X S (.ofChar χ)) : (locTw 𝒯.π (cpt (.ofChar χ) u)).Cont (Iwasawa R 𝒯.G) := by
  have c : IsCont (Iwasawa R 𝒯.G) fun g => Iwasawa.of R (𝒯.π g) := by
    refine ((isCont_char_iff (χ := Iwasawa.univChar R 𝒯.G)).2 fun j => ?_).comp 𝒯.π.continuous
    obtain ⟨U, hU⟩ := Iwasawa.adicCont_univChar 𝒯.G _ (PComplete.mem_maximalIdeal p R) j
    rw [Iwasawa.maximalIdeal_eq]; exact eventually_of_mem U.mem_nhds_one hU
  have hV : (cpt (MatRep.ofChar χ) u).Cont R := fun i k => (h.isRep.cont i k).comp (B.loc F.K u.emb).continuous
  intro i k
  have := c.mul (hV.localHom (algebraMap R (Iwasawa R 𝒯.G)) i k)
  simpa [locTw] using this

theorem tay_zero {m : Emb p u.K → ℤ} (γ : Path 𝒯 t C m) {ι : 𝕆 R →+* C} (hι : IsPoint ι) (x : Iwasawa (𝕆 R) 𝒯.G) :
    PowerSeries.constantCoeff (γ.tay hι x) = ev hι γ.χ x := by
  letI := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  exact γ.jet_zero (Torus.holOn_ev hι x)

theorem entry {χ : F.G →* Rˣ} (g : u.K.fixingSubgroup) :
    locTw 𝒯.π ((cpt (.ofChar χ) u).map (algebraMap R (𝕆 R))) g () () =
      atU (RingHom.id _) ((locTw 𝒯.π (cpt (.ofChar χ) u)) g () ()) := by
  simp [locTw, atU, MatRep.twist, MatRep.ofChar, cpt, MatRep.pull, Iwasawa.univChar]

theorem isOrd {χ : F.G →* Rˣ} (h : Good X S (.ofChar χ)) {k : ℤ}
    (wt : ∀ s : Blk.weil u.K, Blk.deg s.1 = 0 → χ (B.loc F.K u.emb (weilToGalois s)) = padicIntHom p R ↑(fixingCyclotomicCharacter (weilToGalois s) ^ k))
    {ι : 𝕆 R →+* C} (pt : IsCoefficientCompatiblePoint (baseCoefficientHom j) ι) :
    IsOrd (((cpt (.ofChar χ) u).map (algebraMap R (𝕆 R))).map ι) (fun _ : Unit => k) := by
  have hV : (cpt (MatRep.ofChar χ) u).Cont R := fun i k => (h.isRep.cont i k).comp (B.loc F.K u.emb).continuous
  have hV' := hV.localHom (algebraMap R (𝕆 R))
  refine ⟨?_, fun i j hij => (hij (Subsingleton.elim i j)).elim, fun g i j hij => (lt_irrefl _ hij).elim, fun w d i => ?_⟩
  · exact continuous_pi fun i => continuous_pi fun j => CohomologyPosition.BoundarySplittingRank.continuous_of pt.point (hV' i j)
  · have z : padicIntHom p R = (algebraMap (Z2 p) R).comp Vec.toUnramifiedQuadraticIntegers := padicHom_unique (PComplete.mem_maximalIdeal p R) _ _
    have e1 : (((cpt (MatRep.ofChar χ) u).map (algebraMap R (𝕆 R))).map ι) (weilToGalois w) i i =
        ι (algebraMap R (𝕆 R) (χ (B.loc F.K u.emb (weilToGalois w)))) := by
      simp [cpt, MatRep.pull, MatRep.ofChar, MatRep.twist]
    have hm : Blk.mono 1 (recip w) = algebraMap ℚ_[p] (PadicAlgCl p) (((Blk.cyc w.1 : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) := by
      rw [Blk.mono]; simp only [Pi.one_apply, zpow_one]
      rw [← Algebra.norm_eq_prod_embeddings, Blk.algNorm_recip, d, zpow_zero, mul_one]
    have hz : (((Blk.cyc w.1 ^ k : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) = (((Blk.cyc w.1 : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) ^ k := by
      have := congrArg Units.val (map_zpow (Units.map (PadicInt.Coe.ringHom (p := p)).toMonoidHom) (Blk.cyc w.1) k)
      rw [Units.val_zpow_eq_zpow_val] at this; exact this
    rw [e1, wt w d, z, RingHom.comp_apply, show algebraMap R (𝕆 R) (algebraMap (Z2 p) R (Vec.toUnramifiedQuadraticIntegers ↑(fixingCyclotomicCharacter (weilToGalois w) ^ k))) =
      algebraMap (Z2 p) (𝕆 R) (Vec.toUnramifiedQuadraticIntegers ↑(fixingCyclotomicCharacter (weilToGalois w) ^ k)) from rfl, pt.z2]
    show algebraMap ℂ_[p] C (algebraMap (PadicAlgCl p) ℂ_[p] (algebraMap ℚ_[p] (PadicAlgCl p)
      (((Blk.cyc w.1 ^ k : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]))) = (algebraMap (PadicAlgCl p) C (Blk.mono 1 (recip w))) ^ k
    rw [← IsScalarTower.algebraMap_apply (PadicAlgCl p) ℂ_[p] C, hz, hm, map_zpow₀, map_zpow₀]

theorem ne_one {χ : F.G →* Rˣ} (h : Good X S (.ofChar χ)) {k : ℤ}
    (wt : ∀ s : Blk.weil u.K, Blk.deg s.1 = 0 → χ (B.loc F.K u.emb (weilToGalois s)) = padicIntHom p R ↑(fixingCyclotomicCharacter (weilToGalois s) ^ k))
    {ι : 𝕆 R →+* C} (pt : IsCoefficientCompatiblePoint (baseCoefficientHom j) ι) {m : Emb p u.K → ℤ} (hi : High t m ![k]) (γ : Path 𝒯 t C m) :
    ∃ g₀, ev pt.point γ.χ (atU (RingHom.id _) ((locTw 𝒯.π (cpt (.ofChar χ) u)) g₀ () ())) ≠ 1 := by
  have hi' : High t m (fun _ : Unit => k) := fun σ hσ _ => hi σ hσ 0
  have reg := γ.regular pt.point (isOrd h wt pt) hi'
  by_contra H
  push Not at H
  refine (reg.zero (fun _ => 1) (fun g i => ?_) ()) isUnit_one
  cases i
  refine mem_nonunits_iff.2 fun hu => ?_
  have hc := hu.map (PowerSeries.constantCoeff (R := C))
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fintype.univ_unit, Finset.sum_singleton, Matrix.map_apply, mul_one,
    map_sub, map_one, tay_zero, entry, H g, sub_self] at hc
  exact not_isUnit_zero hc

theorem det_ne_zero {χ : F.G →* Rˣ} (h : Good X S (.ofChar χ)) {k : ℤ}
    (wt : ∀ s : Blk.weil u.K, Blk.deg s.1 = 0 → χ (B.loc F.K u.emb (weilToGalois s)) = padicIntHom p R ↑(fixingCyclotomicCharacter (weilToGalois s) ^ k))
    {ι : 𝕆 R →+* C} (pt : IsCoefficientCompatiblePoint (baseCoefficientHom j) ι) {m : Emb p u.K → ℤ} (hi : High t m ![k]) (γ : Path 𝒯 t C m) :
    ∃ g₁, ev pt.point γ.χ (atU (RingHom.id _)
      ((locTw 𝒯.π (cpt (.ofChar χ) u)) g₁ - padicIntHom p (Iwasawa R 𝒯.G) ↑(fixingCyclotomicCharacter g₁) • 1).det) ≠ 0 := by
  have hi' : High t m (fun _ : Unit => k) := fun σ hσ _ => hi σ hσ 0
  have reg := γ.regular pt.point (isOrd h wt pt) hi'
  have zz : (atU (RingHom.id (Iwasawa (𝕆 R) 𝒯.G))).comp (padicIntHom p (Iwasawa R 𝒯.G)) = padicIntHom p (Iwasawa (𝕆 R) 𝒯.G) :=
    padicHom_unique (PComplete.mem_maximalIdeal p _) _ _
  by_contra H
  push Not at H
  refine (reg.two (fun _ => 1) (fun g i => ?_) ()) isUnit_one
  cases i
  refine mem_nonunits_iff.2 fun hu => ?_
  have hc := hu.map (PowerSeries.constantCoeff (R := C))
  have e := H g
  rw [Matrix.det_unique] at e
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, map_sub] at e
  rw [← RingHom.comp_apply (atU (RingHom.id _)) (padicIntHom p _), zz] at e
  simp only [Pi.sub_apply, Matrix.vecMul, dotProduct, Fintype.univ_unit, Finset.sum_singleton, Matrix.map_apply, one_mul,
    Pi.smul_apply, smul_eq_mul, mul_one, map_sub, tay_zero, entry, e] at hc
  exact not_isUnit_zero hc
end ArtinAllFieldsProofs.CohomologyCoordinates
