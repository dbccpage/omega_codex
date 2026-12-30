import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
import Gln.ArtinConjecture.AllFields.EveryField.Companions.ContinuationOrder
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RankAtPoints.Minors
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NormOneUnits.Units
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {m : Emb p u.K → ℤ} {R ν : Type} [CommRing R] [IsCNL R] [PComplete p R] [Fintype ν] [DecidableEq ν] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}
open scoped An
variable {x : MatRep F.G ν R}

theorem IsHalf.map {A k : Type} [CommRing A] [IsLocalRing A] [Field k] {f : Iwasawa (𝕆 R) 𝒯.G →+* A} {c} (h : IsHalf x f c) (a : A →+* k) :
    IsHalf x (a.comp f) fun i => (c i).map a :=
  ⟨ArtinAllFieldsProofs.HalfRankRegularityAtPoints.regular_map h.reg a, ArtinAllFieldsProofs.HalfRankRegularityAtPoints.isCond_map h.cond a,
    h.moves.imp fun γ e => ⟨e.1, fun n hn => by simpa using (e.2 n hn).map a⟩⟩

theorem cont_cpt (h : Small S x) (v : B.PrimesAboveP F.K) : (cpt x v).Cont R := h.isRep.cont.pull (B.loc F.K v.emb).continuous
theorem isPoint_restrictToBase₂ {ι : 𝕆 R →+* C} (pt : IsPoint ι) : IsPoint (restrictToBase ι) ∧ ∀ a ∈ maximalIdeal R, ‖restrictToBase ι a‖ < 1 := by
  have q : IsPoint (restrictToBase ι) := pt.comp _
  refine ⟨q, fun a ha => ?_⟩
  obtain ⟨M, ρ, h0, h1, h⟩ := q
  by_contra! n
  have le (k : ℕ) : 1 ≤ M * ρ ^ k := by
    refine le_trans ?_ (h k (a ^ k) (Ideal.pow_mem_pow ha k))
    rw [map_pow, norm_pow]; exact one_le_pow₀ n
  exact absurd (ge_of_tendsto (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul M) (.of_forall le)) (by norm_num)
theorem Path.atU_taylor (γ : Path 𝒯 t C m) {ι : 𝕆 R →+* C} (pt : IsPoint ι) (pt' : IsPoint (restrictToBase ι)) : atU (γ.tay pt) = γ.tay pt' :=
  letI := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  RingHom.ext fun y => congrArg γ.jet (funext fun χ => ev_mapCoeff (p := p) ι (algebraMap R (𝕆 R)) y χ)
theorem Path.moves (γ : Path 𝒯 t C m) {ι : R →+* C} (pt : IsPoint ι) (np : ∃ σ τ, m σ ≠ m τ) :
    ∃ g, 𝒯.d g = 1 ∧ ∀ n > 0, IsUnit (γ.tay pt (Iwasawa.of _ g) ^ n - 1) := by
  obtain ⟨z, hz, hn, hf⟩ := ArtinAllFieldsProofs.NormOneUnitCMType.exists_unit np
  have hd : fixingCyclotomicCharacter (art u.K z) = 1 := by
    refine Units.ext (Subtype.ext ?_)
    refine (cyclotomicCharacter_artinMap z).trans ?_
    rw [hn]; simp
  refine ⟨𝒯.π (art u.K z), by rw [𝒯.d_π, hd, map_one], fun n hn0 => ?_⟩
  have hχ : (γ.χ (𝒯.π (art u.K z)) : C) = algebraMap _ C (Blk.mono m z) := by
    rw [← onUnits_apply, ← 𝒯.π_eq]
    exact γ.centre z hz
  rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, map_sub, map_pow, map_one, sub_ne_zero]
  let : NormedAlgebra ℚ_[p] C := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  have hc : PowerSeries.constantCoeff (γ.tay pt (Iwasawa.of _ (𝒯.π (art u.K z)))) = γ.χ (𝒯.π (art u.K z)) := by
    refine (γ.jet_zero (Torus.holOn_ev pt _)).trans ?_
    rw [ev_of, Algebra.algebraMap_self, RingHom.id_apply]
  rw [hc, hχ, ← map_pow, ne_eq, map_eq_one_iff _ (RingHom.injective _)]
  exact fun e => hf (isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn0, e⟩)
theorem IsComp.exists_ne_of_isComp_of_high {w : Fin N → ℤ} {𝔰} (h : IsComp t m 𝔰 (w 0)) (hi : High t m w) : ∃ σ τ, m σ ≠ m τ := by
  obtain ⟨σ, hσ⟩ := ArtinAllFieldsProofs.NormOneUnitCMType.cmType_nonempty (K := u.K) t
  refine ⟨σ, 𝔰, fun e => ?_⟩
  have := hi σ hσ 0; have := h.one; omega
theorem Path.tay_const (γ : Path 𝒯 t C m) {ι : 𝕆 R →+* C} (pt : IsPoint ι) (a : R) : γ.tay pt (algebraMap R _ a) = .C (restrictToBase ι a) := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  rw [IsScalarTower.algebraMap_apply R (𝕆 R) (Iwasawa (𝕆 R) 𝒯.G)]
  exact (congrArg γ.jet (funext fun χ => ev_algebraMap (p := p) ι (algebraMap R (𝕆 R) a) χ)).trans (γ.jet_const _)

variable [Algebra (Z2 p) R] {M : Loc.Model 𝔈 u.K} {w : Fin N → ℤ} {ω d : R} {θ : 𝒯.E.𝔸 R} {ι : R →+* PowerSeries C} {f : ℕ → Chars 𝒯.G C → C}
  (h : ArcExt t m M w ω θ ι f)

theorem IsArc.centre (arc : IsArc j ι) : IsCoefficientCompatiblePoint j (ctr ι) := ⟨arc.toIsPt, fun a => by simp [arc.wi]⟩

include h
theorem ArcExt.centre : Ext (C := C) t m M w ω θ (ctr ι) 1 (f 0) := by
  have := h.2 ⟨C⟩ { PowerSeries.constantCoeff with commutes' := fun r => by simp }
  have e : (fun χ => PowerSeries.constantCoeff (PowerSeries.mk (f · χ))) = f 0 := by
    funext χ; simp
  rw [← e]
  exact this
theorem ArcExt.zero (arc : IsArc j ι) (ne : ι d ≠ 0) {χ} (mem : χ ∈ 𝒯.hyp t C m)
    (z : ∀ (A : FiniteBanachAlgebra C) (q : PowerSeries C →ₐ[C] A), ∃ g, Ext (C := C) t m M w ω (d • θ) (q.toRingHom.comp ι) 1 g ∧ g χ = 0) (k) : f k χ = 0 := by
  let : NormedAlgebra ℚ_[p] C := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  have nd : PowerSeries.mk (f · χ) = 0 := by
    refine (mul_eq_zero.1 (?_ : ι d * PowerSeries.mk (f · χ) = 0)).resolve_left ne
    ext i
    obtain ⟨A, q, -, hq⟩ := exists_trunc C i
    obtain ⟨g, hg, hg0⟩ := z A q
    have pt : IsPt p (q.toRingHom.comp ι) := (arc.isCoefficientCompatiblePoint_comp q).toIsPt
    have hs := (h.2 A q).smul pt (algebraMap R _ d)
    rw [← IsScalarTower.algebraMap_apply, ← Algebra.smul_def] at hs
    have e := hg.unique hs pt χ mem
    simp only [Pi.one_apply, one_smul, hg0] at e
    have e' : q (ι d * PowerSeries.mk (f · χ)) = 0 := by
      rw [map_mul]
      exact (congrArg (· * _) (ev_algebraMap (p := p) (q.toRingHom.comp ι) d χ)).symm.trans e.symm
    simpa using PowerSeries.X_pow_dvd_iff.1 ((hq _).1 e') i (Nat.lt_succ_self i)
  simpa using congrArg (PowerSeries.coeff k) nd

end ArtinAllFields.EF.Companions₂
