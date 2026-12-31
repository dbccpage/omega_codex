import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryEveryRank.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingTheorems.FrobeniusRatioPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.PowerSeriesQuotients
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.ConjugateComponents
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.SmoothPoints
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting.E
namespace LiftingCoefficientField
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open PolarisedDeformation.th2 AutomorphyLifting.AuxiliaryPlaceCoefficients
variable {l : ℕ} [Fact l.Prime] {a : ℕ}

theorem isAttachedHalfExponent_congr_iso {K : Fld} [NumberField K] {n : ℕ} {π : Cusp K (Fin n)} {ι : Ql l ≃+* ℂ} {e : ℤ}
    {R R₂ : Rep n (Ol l)} (h : IsAttachedHalfExponent π ι e R) (r : IsRep (Gal K) R₂)
    (i : AutomorphyLiftingStatement.Iso (Gal K) (gen R) (gen R₂)) : IsAttachedHalfExponent π ι e R₂ := by
  obtain ⟨-, B, hB⟩ := h
  refine ⟨r, B, fun P hP hO => ?_⟩
  obtain ⟨s, u, f⟩ := hB P hP hO
  obtain ⟨X, hX⟩ := i
  refine ⟨s, fun g hg => gen_inj ?_, fun φ hφ => ?_⟩
  · change gen R₂ g = gen (fun _ => 1) g
    rw [hX g hg.2, show gen R g = 1 by simp [gen, u g hg]]
    simp [gen]
  · rw [hX _ (inv_mem hφ.1), Units.val_mul, Units.val_mul, charpoly_conj]
    exact f φ hφ

theorem out_iso {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ} {π : Cusp K (Fin a)}
    {R R' : Rep a (Ol l)} {U : Set (Ideal Zb)} (h : Out ι π R U) (hR : IsRep (Gal K) R')
    (hi : AutomorphyLiftingStatement.Iso (Gal K) (gen R) (gen R')) : Out ι π R' U :=
  ⟨h.1, isAttachedHalfExponent_congr_iso h.2.1 hR hi, h.2.2⟩

theorem exists_coefficientField_res_adequate_large {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ} {π' : Cusp K (Fin a)} {R' : Rep a (Ol l)}
    (hk : Known K ι π' R') {T : Finset (Ideal Zb)}
    (hT : GreenbergWilesCohomology.Reps (kp K) T) (hO : ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out (kp K) T P → (l : Zb) ∉ P)
    (hsp : ∀ P ∈ T, Spl K P) (hne : T.Nonempty) (E₀ : Cf l)
    (h₀ : FiniteDimensional ℚ_[l] E₀) :
    ∃ E : Cf l, E₀ ≤ E ∧ FiniteDimensional ℚ_[l] E ∧ RankTwoModularityLifting.LI.Res (kp K) K T E (red R') ∧
      (Big K (red R') → IsAdequateWithEigenvalues K E (red R')) ∧ ∀ P ∈ T, (l : Zb) ∈ P → Large E K P := by
  have fdK : FiniteDimensional ℚ K := hk.bf.fd.1.fd
  have rep : IsRep (Gal K) R' := hk.att.1
  have hom := rep.1.red
  have sm := sm_red_of_isRep rep
  have img := fin_img fdK hom sm
  let s : Set (kl l) := ⋃ M ∈ red R' '' (Gal K : Set G),
    (Set.range (fun p : Fin a × Fin a => M.val p.1 p.2) ∪ {z | M.val.charpoly.IsRoot z})
  have hs : s.Finite := img.biUnion fun M _ => (Set.finite_range _).union
    (Polynomial.finite_setOfPred_isRoot (Matrix.charpoly_monic _).ne_zero)
  obtain ⟨E, le, fE, lar, sub⟩ := exE E₀ h₀ ((T.filter fun P => (l : Zb) ∈ P).image fun P => (K, P))
    (by intro p hp; obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 hp; exact fdK) s hs
  have mem : ∀ z ∈ s, z ∈ (rs E).range := fun z h => RingHom.mem_range.2 (sub h)
  have ent : ∀ g ∈ Gal K, ∀ i j, (red R' g).val i j ∈ (rs E).range := fun g hg i j =>
    mem _ (Set.mem_iUnion₂.2 ⟨red R' g, ⟨g, hg, rfl⟩, Or.inl ⟨(i, j), rfl⟩⟩)
  have eig : ∀ g ∈ Gal K, ∀ α, (red R' g).val.charpoly.IsRoot α → α ∈ (rs E).range :=
    fun g hg α hα => mem _ (Set.mem_iUnion₂.2 ⟨red R' g, ⟨g, hg, rfl⟩, Or.inr hα⟩)
  refine ⟨E, le, fE, ⟨hk.bf.fd.1, (by have := hk.one; omega), hk.two, fE, hT, hne, hO, hsp, ⟨hom, sm, ent⟩, pol_red E hk.pol,
    fun P hP hOut _ g hg => ?_, hk.irr⟩,
    fun hB => ⟨hB.2.1, eig, hB.2.2⟩, fun P hP hl => lar (K, P) (Finset.mem_image_of_mem _
      (Finset.mem_filter.2 ⟨hP, hl⟩))⟩
  have := hk.unr P hP (hO P hP hOut) g hg
  simp [red, this]

theorem noRatio (hE : BaseChangeAndInduction.LocalExponentBounds) {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ} {π : Cusp K (Fin a)}
    {R : Rep a (Ol l)} (ha : 0 < a) (u : π.Unitary) {P : Ideal Zb} (hP : P.IsMaximal) (hs : Sph π P)
    (f : UnramifiedWithFrobeniusCharpoly ι K P R (hp π (hf a) P hP)) {φ : G} (hφ : IsFrob K P φ) (α β : Ql l)
    (hα : (gen R φ⁻¹).val.charpoly.IsRoot α) (hβ : (gen R φ⁻¹).val.charpoly.IsRoot β) :
    α ≠ (TameTaylorWilesSystems.residueFieldCard₃ K P : Ql l) * β := by
  intro e
  obtain ⟨_, sp⟩ := hs
  obtain ⟨-, fr⟩ := f
  have c := fr φ hφ
  have r1 : ((gen R φ⁻¹).val.charpoly.map ι.toRingHom).IsRoot (ι α) := hα.map
  have r2 : ((gen R φ⁻¹).val.charpoly.map ι.toRingHom).IsRoot (ι β) := hβ.map
  rw [c] at r1 r2
  obtain ⟨x, hx, ex⟩ := root_mem r1
  obtain ⟨y, hy, ey⟩ := root_mem r2
  have bd := ((hE K a π (pt K P hP).v ha u).1 sp).1
  obtain ⟨x1, -⟩ := bd x hx
  obtain ⟨-, y2⟩ := bd y hy
  have hN : SymplecticTransfer.qv (pt K P hP).v = ((GaloisComparison.qq K P : ℕ) : ℝ) := by
    have hc := TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.residueCard_cast_eq_of_over (K := K) (TameTaylorWilesSystems.UnitaryFormTowers.liesOver_place₂ hP)
    exact_mod_cast hc.symm
  replace x1 : ‖x‖ ^ 2 < ((GaloisComparison.qq K P : ℕ) : ℝ) := lt_of_lt_of_eq x1 hN
  replace y2 : ‖y⁻¹‖ ^ 2 < ((GaloisComparison.qq K P : ℕ) : ℝ) := lt_of_lt_of_eq y2 hN
  have Npos : (0 : ℝ) < (GaloisComparison.qq K P : ℕ) := lt_of_le_of_lt (by positivity) x1
  have q0 : ((GaloisComparison.qq K P : ℕ) : ℂ) ≠ 0 := by
    have : GaloisComparison.qq K P ≠ 0 := by intro h; simp [h] at Npos
    exact_mod_cast this
  have hc : ((GaloisComparison.qq K P : ℕ) : ℂ) ^ (((hf a : ℤ) : ℂ) / 2) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; tauto
  have e2 : ι α = ((GaloisComparison.qq K P : ℕ) : ℂ) * ι β := by
    rw [e, map_mul, map_natCast]; rfl
  have hxy : x = ((GaloisComparison.qq K P : ℕ) : ℂ) * y := by
    apply mul_left_cancel₀ hc
    rw [← ex, e2, ey]; ring
  have hβ0 : β ≠ 0 := by
    rintro rfl
    exact (spectrum.zero_notMem_iff _).2 (Units.isUnit _) (Matrix.mem_spectrum_iff_isRoot_charpoly.2 hβ)
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hβ0 (by simpa using ey)
  have n1 : ‖x‖ * ‖y⁻¹‖ = ((GaloisComparison.qq K P : ℕ) : ℝ) := by
    rw [hxy, norm_mul, Complex.norm_natCast, norm_inv, mul_assoc,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 hy0), mul_one]
  have n2 : ‖x‖ ^ 2 * ‖y⁻¹‖ ^ 2 < ((GaloisComparison.qq K P : ℕ) : ℝ) * ((GaloisComparison.qq K P : ℕ) : ℝ) :=
    mul_lt_mul'' x1 y2 (by positivity) (by positivity)
  rw [← mul_pow, n1] at n2
  nlinarith

end LiftingCoefficientField
end AutomorphyLifting.E
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting.E
namespace LiftingCoefficientField
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open PolarisedDeformation.th2 AutomorphyLifting.AuxiliaryPlaceCoefficients
variable {l : ℕ} [Fact l.Prime] {a : ℕ}

theorem core0 (hPA : RankTwoModularityLifting.LI.GaloisPatchingTheorem₂) (hSY : SystemSmallAuxiliaryLevel) (hSV : AutomorphyLifting.T.SuppV) (hSm : AutomorphyLifting.T.SmoothUnramifiedPoint) (hBR : PerfectRingCohomology.T.BoxCrystallineQuotientExists)
    (hBE : PerfectRingCohomology.T.BoxEta) (hDL : PerfectRingCohomology.T.DimLe) (hE : BaseChangeAndInduction.LocalExponentBounds)
    {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ} {π' : Cusp K (Fin a)} {R' : Rep a (Ol l)}
    (hk : Known K ι π' R') (hB : Big K (red R')) {P₃ : Ideal Zb} (m3 : P₃.IsMaximal)
    (s3 : Spl K P₃) (n3 : (l : Zb) ∉ P₃) (f3 : UnramifiedWithFrobeniusCharpoly ι K P₃ R' (hp π' (hf a) P₃ m3))
    {T : Finset (Ideal Zb)} (hT : GreenbergWilesCohomology.Reps (kp K) T) (hC : Cov l K T {P | Same (kp K) P₃ P})
    (h3 : P₃ ∈ T) (hTm : ∀ P ∈ T, P.IsMaximal ∧ (P = P₃ ∨ (l : Zb) ∈ P)) (R₀ : Rep a (Ol l)) :
    (∀ P ∈ T, (l : Zb) ∈ P → PadicHodge.D.cris a l K P R' ∧ PadicHodge.D.dR a l K P R' (eta l a)) ∧
    (R₀ ∈ Lifts (Gal K) (red R') → Pol (kp K) K (eps l) (gen R₀) →
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → Unram K P R₀) →
      (∀ P ∈ T, (l : Zb) ∈ P → simB PadicHodge.D a l K P R₀ R') →
      ∃ π : Cusp K (Fin a), Out ι π R₀ {P | Same (kp K) P₃ P}) := by
  have fdK : FiniteDimensional ℚ K := hk.bf.fd.1.fd
  have ha : 0 < a := by have := hk.one; omega
  have hsp : ∀ P ∈ T, Spl K P := fun P hP => by
    rcases (hTm P hP).2 with rfl | h
    exacts [s3, (hk.bf.ell P (hTm P hP).1 h).1]
  have hO : ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out (kp K) T P → (l : Zb) ∉ P :=
    fun P hP h => ((hC P hP).1 h).2
  have unrR' : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → Unram K P R' :=
    fun P hP hl => hk.unr P hP hl
  have hnr : ∀ P ∈ T, (l : Zb) ∉ P → ∀ φ, IsFrob K P φ → ∀ α β, (gen R' φ⁻¹).val.charpoly.IsRoot α →
      (gen R' φ⁻¹).val.charpoly.IsRoot β → α ≠ (TameTaylorWilesSystems.residueFieldCard₃ K P : Ql l) * β := by
    intro P hP hl φ hφ α β h1 h2
    obtain rfl := (hTm P hP).2.resolve_right hl
    exact noRatio hE ha hk.w0.1.1 m3 (hk.sph P (by assumption)) f3 hφ α β h1 h2
  obtain ⟨E₀, f₀, hE₀⟩ := hSY l a K ι π' R' P₃ T hk m3 s3 n3 hC
  obtain ⟨E, le, fE, hres, hadq, lar⟩ := exists_coefficientField_res_adequate_large hk hT hO hsp ⟨P₃, h3⟩ E₀ f₀
  have hadq := hadq hB
  obtain ⟨d, M₀, hsys, ⟨x₀, iso₀⟩, hout⟩ := hE₀ E le hres
  have lc : ∀ P : T, ∃ (Rv : CompleteNoetherianLocalAlgebra E) (ρv : Rep a Rv.R) (J I : Ideal Rv.R) (e : ℕ),
      IsUniv E (loc K P.1) (red R') Rv ρv ∧
      Cuts (loc K P.1) (red R') Rv ρv (fun σ => (l : Zb) ∈ P.1 → TameTaylorWilesSystems.Box a (a - 1) K P.1 σ) J ∧
      quotientKrullDim Rv (I ⊔ lam Rv) ≤ e ∧
      e = a ^ 2 + (if (l : Zb) ∈ P.1 then PerfectRingCohomology.deg l K P.1 * (a * (a - 1) / 2) else 0) ∧
      ((l : Zb) ∈ P.1 → Box Rv J I e ∧ IsQuot (loc K P.1) Rv ρv (PadicHodge.D.S K K P.1 (eta l a)) I ∧
        ∀ y ∈ V Rv I, IsGeometricallyIrreducibleSet Rv (Comp Rv I y)) ∧
      ((l : Zb) ∉ P.1 → IsGeometricallyIrreducibleSet Rv (V Rv I) ∧
        ∀ (y : Pt Rv) (σ : Rep a (Ol l)), IsPt (loc K P.1) ρv (y : Rv.R →+* Ql l) σ → Unram K P.1 σ →
          y ∈ V Rv I ∧ ∀ φ, IsFrob K P.1 φ → (∀ α β, (gen σ φ⁻¹).val.charpoly.IsRoot α →
            (gen σ φ⁻¹).val.charpoly.IsRoot β → α ≠ (TameTaylorWilesSystems.residueFieldCard₃ K P.1 : Ql l) * β) →
            ∀ 𝔭 : Ideal Rv.R, 𝔭.IsPrime → y ∈ V Rv 𝔭 → I ≤ 𝔭) := by
    rintro ⟨P, hP⟩
    have ov := over_mono hres.ovr (loc_le (k := K) (P := P))
    by_cases hl : (l : Zb) ∈ P
    · obtain ⟨Rv, ρv, J, I, u, cu, bx, kd, q, gi⟩ :=
        localDeformation_at_ell hBR hBE hDL (fun _ _ _ _ _ s q => th2.compIrr s.at' s.fd s.univ q) fE fdK (hTm P hP).1 hl
          (lar P hP hl) ov
      exact ⟨Rv, ρv, J, I, _, u, cu, kd, by simp [hl], fun _ => ⟨bx, q, gi⟩, fun h => (h hl).elim⟩
    · have ur : Unram K P (red R') := fun g hg => by
        have := unrR' P (hTm P hP).1 hl g hg
        simp [red, this]
      obtain ⟨Rv, ρv, I, u, kd, gi, w⟩ := loc3 hSm fE fdK (hTm P hP).1 hl ov ur
      exact ⟨Rv, ρv, ⊥, I, a ^ 2, u, fun _ _ _ _ _ _ => Set.mem_ofPred.2 bot_le, kd,
        by simp [hl], fun h => (hl h).elim, fun _ => ⟨gi, w⟩⟩
  choose Rv ρv J I e hu hcu hkd he hLl hD using lc
  obtain ⟨g, h, R, f, x, φ, ψ, hcop, hh, hmod, -, hpts, -⟩ := hPA l a E (kp K) K T (red R') Unit
    (fun _ P σ => (l : Zb) ∈ P → TameTaylorWilesSystems.Box a (a - 1) K P σ) d M₀ Rv ρv (fun _ => J) hres hadq hsys hu
    (fun _ P => hcu P)
  have hsum : g + ∑ P, e P ≤ h := by
    have := sumBound fdK hT (fun P hP hl => hres.split P hP) e he
    omega
  have gR' : GPt (kp K) K T (red R') (Fin.elim0 : Fin 0 → Ideal Zb) R' :=
    ⟨⟨hk.att.1, fun _ _ => rfl⟩, hk.pol,
      fun P hP hO' _ g hg => hk.unr P hP ((hC P hP).1 hO').2 g hg⟩
  obtain ⟨y', py', ey'⟩ := hpts R' gR'
  have yV : y' ∈ V R (RingHom.ker (ψ ())) := (ey' ()).2 ⟨x₀, iso₀⟩
  have SL := hSV l E T Rv g R f x h d φ (ψ ()) J I e y' fE hcop (hmod ()).1 hsum (hmod ()).2 yV
    (fun v 𝔭 hp hJ hl hy => by
      by_cases h' : (l : Zb) ∈ v.1
      · exact (hLl v h').1 𝔭 hp hJ hl
      · have := (hTm _ v.2).1
        obtain ⟨φ', hφ'⟩ := exists_frob K v.1
        exact Or.inl (((hD v h').2 _ R' (py' v) (unrR' _ this h')).2 φ' hφ' (hnr _ v.2 h' φ' hφ') 𝔭 hp hy))
    hkd
  have c1 := SL.1
  have cl1 : ∀ P : T, (l : Zb) ∈ P.1 →
      PadicHodge.D.cris a l K P.1 R' ∧ PadicHodge.D.dR a l K P.1 R' (eta l a) := fun P hl =>
    let s := (((hLl P hl).2.1).pts (y'.comp (f P)) R' (py' P)).1 (c1 P); ⟨s.2, s.1⟩
  refine ⟨fun P hP hl => cl1 ⟨P, hP⟩ hl, fun hL polarization_condition hunr hsim => ?_⟩
  have gR : GPt (kp K) K T (red R') (Fin.elim0 : Fin 0 → Ideal Zb) R₀ :=
    ⟨hL, polarization_condition, fun P hP hO' _ g hg => hunr P hP ((hC P hP).1 hO').2 g hg⟩
  obtain ⟨y, py, ey⟩ := hpts R₀ gR
  have yV' : y ∈ V R (RingHom.ker (ψ ())) := SL.2 y fun P => by
    by_cases hl : (l : Zb) ∈ P.1
    · exact ⟨(hLl P hl).2.2 _ (c1 P), compL ⟨fdK, (hTm _ P.2).1, hl⟩ fE (hu P) (hLl P hl).2.1
        ⟨hL.1.mono loc_le, fun g hg => hL.2 g (loc_le hg)⟩
        ⟨hk.att.1.mono loc_le, fun _ _ => rfl⟩ (py P) (py' P) (cl1 P hl).1 (cl1 P hl).2
        (hsim P.1 P.2 hl)⟩
    · obtain ⟨gi, w⟩ := hD P hl
      have eq : Comp _ (I P) (y'.comp (f P)) = V _ (I P) := Set.Subset.antisymm
        (fun z ⟨Z, zI, _, _, hz⟩ => zI hz) (fun z hz => ⟨V _ (I P), subset_rfl, gi, c1 P, hz⟩)
      rw [eq]
      exact ⟨gi, (w _ R₀ (py P) (hunr _ (hTm _ P.2).1 hl)).1⟩
  obtain ⟨z, hz⟩ := (ey ()).1 yV'
  obtain ⟨π, o⟩ := hout z
  exact ⟨π, out_iso o hL.1 hz.symm⟩

end LiftingCoefficientField
end AutomorphyLifting.E
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing Polynomial
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace AutomorphyLifting.E
namespace LiftingCoefficientField
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open PolarisedDeformation.th2 AutomorphyLifting.AuxiliaryPlaceCoefficients
variable {l : ℕ} [Fact l.Prime] {a : ℕ}

theorem exists_cuspForm_for_target (hPA : RankTwoModularityLifting.LI.GaloisPatchingTheorem₂) (hSY : SystemSmallAuxiliaryLevel) (hSV : AutomorphyLifting.T.SuppV) (hSm : AutomorphyLifting.T.SmoothUnramifiedPoint) (hBR : PerfectRingCohomology.T.BoxCrystallineQuotientExists)
    (hBE : PerfectRingCohomology.T.BoxEta) (hDL : PerfectRingCohomology.T.DimLe) (hE : BaseChangeAndInduction.LocalExponentBounds)
    {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ} {π' : Cusp K (Fin a)} {R' : Rep a (Ol l)}
    (hk : Known K ι π' R') (hB : Big K (red R')) {P₃ : Ideal Zb} (m3 : P₃.IsMaximal)
    (s3 : Spl K P₃) (n3 : (l : Zb) ∉ P₃) (f3 : UnramifiedWithFrobeniusCharpoly ι K P₃ R' (hp π' (hf a) P₃ m3))
    {T : Finset (Ideal Zb)} (hT : GreenbergWilesCohomology.Reps (kp K) T) (hC : Cov l K T {P | Same (kp K) P₃ P})
    (h3 : P₃ ∈ T) (hTm : ∀ P ∈ T, P.IsMaximal ∧ (P = P₃ ∨ (l : Zb) ∈ P)) (R : Rep a (Ol l))
    (hR : Tgt K R R' ∅) (hsim : ∀ P ∈ T, (l : Zb) ∈ P → simB PadicHodge.D a l K P R R') :
    ∃ π : Cusp K (Fin a), Out ι π R {P | Same (kp K) P₃ P} := by
  have fdK : FiniteDimensional ℚ K := hk.bf.fd.1.fd
  obtain ⟨Xb, hXb⟩ := hR.iso
  obtain ⟨X, hX⟩ := gl_lift Xb
  have hL : cj X R ∈ Lifts (Gal K) (red R') := ⟨isRep_conjRep₂ hR.rep X, fun g hg => by
    rw [red_conjRep₂, hX, hXb g hg]; rfl⟩
  have polarization_condition : Pol (kp K) K (eps l) (gen (cj X R)) := fun s hs hsL g hg => by
    rw [trace_gen_conjRep, trace_gen_conjRep]; exact hR.pol s hs hsL g hg
  have hunr : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → Unram K P (cj X R) :=
    fun P hP hl g hg => by simp [cj, hR.unr P hP (by simp) hl g hg]
  have hsim' : ∀ P ∈ T, (l : Zb) ∈ P → simB PadicHodge.D a l K P (cj X R) R' := fun P hP hl =>
    BreuilKisin.deformationRing_hypotheses_holds.res fdK le_rfl ((iso_conjRep₂ X R).mono loc_le) (Iso.refl _ _) (hsim P hP hl)
  obtain ⟨π, o⟩ := (core0 hPA hSY hSV hSm hBR hBE hDL hE hk hB m3 s3 n3 f3 hT hC h3 hTm
    (cj X R)).2 hL polarization_condition hunr hsim'
  exact ⟨π, out_iso o hR.rep (iso_conjRep₂ X R).gen.symm⟩

end LiftingCoefficientField

open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open PolarisedDeformation.th2 AutomorphyLifting.AuxiliaryPlaceCoefficients LiftingCoefficientField in
theorem minimalLiftingEveryRank_of_attachedProperties (hPA : RankTwoModularityLifting.LI.GaloisPatchingTheorem₂) (hSY : AutomorphyLifting.E.SystemSmallAuxiliaryLevel) (hSV : AutomorphyLifting.T.SuppV) (hSm : AutomorphyLifting.T.SmoothUnramifiedPoint)
    (hBR : PerfectRingCohomology.T.BoxCrystallineQuotientExists) (hBE : PerfectRingCohomology.T.BoxEta) (hDL : PerfectRingCohomology.T.DimLe) (hAt : AutomorphyLifting.E.At) (hE : BaseChangeAndInduction.LocalExponentBounds) :
    AutomorphyLifting.E.MinimalLiftingEveryRank := by
  intro l a _ K _ ι π' R' T₁ hk hB hR1 hl1 hc1
  have ha : 0 < a := by have := hk.one; omega
  obtain ⟨-, B, hAtt⟩ := hk.att
  obtain ⟨P₃, m3, o3, n3, s3⟩ := ex_place (l := l) K B
  obtain ⟨p, pp, hp3⟩ := ex_prime m3
  obtain ⟨P₄, m4, o4, n4, s4⟩ := ex_place (l := l) K (insert p B)
  have f3 := (hAtt P₃ m3 o3).2
  have f4 := (hAtt P₄ m4 fun q hq => o4 q (Finset.mem_insert_of_mem hq)).2
  have far : ∀ P, Same (kp K) P₃ P → Same (kp K) P₄ P → False := fun P h h' =>
    o4 p (Finset.mem_insert_self _ _) pp (Same.nat (Same.symm h') (Same.nat h hp3))
  refine ⟨fun P hP hl => ?_, fun R hR hsim => ?_⟩
  · obtain ⟨T, hs, h3, hT, hC, hTm⟩ := exists_place_representatives hk.bf.fd m3 s3 n3 {P}
      (fun P' h => by rw [Finset.mem_singleton.1 h]; exact ⟨hP, hl⟩)
      (fun P₁ h₁ P₂ h₂ _ => by rw [Finset.mem_singleton.1 h₁, Finset.mem_singleton.1 h₂])
    exact (core0 hPA hSY hSV hSm hBR hBE hDL hE hk hB m3 s3 n3 f3 hT hC h3 hTm R').1 P
      (hs (Finset.mem_singleton_self P)) hl
  · have key : ∀ {Q : Ideal Zb} (mQ : Q.IsMaximal), Spl K Q → (l : Zb) ∉ Q →
        UnramifiedWithFrobeniusCharpoly ι K Q R' (hp π' (hf a) Q mQ) → ∃ π : Cusp K (Fin a), Out ι π R {P | Same (kp K) Q P} := by
      intro Q mQ sQ nQ fQ
      obtain ⟨T, hs, h3, hT, hC, hTm⟩ := exists_place_representatives hk.bf.fd mQ sQ nQ T₁
        (fun P hP => ⟨hR1.1 P hP, hl1 P hP⟩) hR1.2
      exact exists_cuspForm_for_target hPA hSY hSV hSm hBR hBE hDL hE hk hB mQ sQ nQ fQ hT hC h3 hTm R hR
        fun P hP hl => by
          obtain ⟨P', hP', s⟩ := hc1 P (hTm P hP).1 hl
          rw [← hT.2 P' (hs hP') P hP s]; exact hsim P' hP'
    obtain ⟨π₁, w₁, a₁, p₁⟩ := key m3 s3 n3 f3
    obtain ⟨π₂, w₂, a₂, p₂⟩ := key m4 s4 n4 f4
    have e : π₂ = π₁ := ((hAt l a K ι π₁ (hf a) R).2 ha w₁.1.1 a₁).2.2.2.2.2.1 π₂ w₂.1.1 a₂
    subst e
    refine ⟨π₂, w₁, a₁, fun P hP _ => ?_⟩
    by_cases h : Same (kp K) P₃ P
    · exact p₂ P hP fun h' => far P h h'
    · exact p₁ P hP h

open PolarisedDeformation.th3 LiftingCoefficientField in
theorem iharaAvoidanceParahoricEveryRank_of_tameGal (hPA : RankTwoModularityLifting.LI.GaloisPatchingTheorem₂) (hS2 : AutomorphyLifting.E.SystemLargePrime) (hCI : PolarisedDeformation.C.CopIrr) (hCF : PolarisedDeformation.C.CopFlat) (hRw : TameTaylorWilesSystems.T.InducedCharacterLiftingRing)
    (hFL : TameTaylorWilesSystems.T.FontaineLaffailleIrreducible) (hTD : TameTaylorWilesSystems.T.TameRingSpecialFibreDimension) (hChi : TameTaylorWilesSystems.T.Chi) (hIA : TameTaylorWilesSystems.T.ParahoricIharaAvoidance) (hTG : TameTaylorWilesSystems.T.TameGal)
    (hBR : PerfectRingCohomology.T.BoxCrystallineQuotientExists) (hDL : PerfectRingCohomology.T.DimLe) (hDE : PerfectRingCohomology.T.DimEq) : AutomorphyLifting.E.IharaAvoidanceParahoricEveryRank := by
  intro a
  obtain ⟨C₁, hC₁⟩ := hS2 a
  obtain ⟨C₂, hC₂⟩ := hFL a (a - 1)
  refine ⟨C₁ + C₂ + a, fun l _ K _ ι π' R' Y hk hLrg hY hB => ?_⟩
  have hl1 : C₁ < l := by have := hLrg.1; omega
  have hl2 : C₂ < l := by have := hLrg.1; omega
  have hla : a < l := by have := hLrg.1; omega
  have ha : 0 < a := by have := hk.one; omega
  have fK : FiniteDimensional ℚ K := hk.bf.fd.1.fd
  obtain ⟨T, hYT, hTr, hCov, hTm⟩ := th2.exists_representatives_cover_ell fK hY.dv Y.T
    (fun P hP => ⟨hY.reps.1 P hP, .inl (T_U hP)⟩) hY.reps.2
  have hCov' : Cov l K T (∅ ∪ Y.U K) := by rwa [Set.empty_union]
  have hTm' : ∀ P ∈ T, P.IsMaximal ∧ (P ∈ (∅ : Set (Ideal Zb)) ∪ Y.U K ∨ (l : Zb) ∈ P) := by
    rwa [Set.empty_union]
  have hne : T.Nonempty := by
    obtain ⟨P, hP, hlP⟩ := AutomorphyLiftingStatement.exists_over (Fact.out : l.Prime)
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    have := ((hCov P hP).1 fun P' hP' => by simp [h0] at hP').2
    exact this hlP
  obtain ⟨E₀, fE₀, hE₀⟩ := hC₁ l K ι π' R' Y T hk ⟨hl1, hLrg.2⟩ hY hYT hCov
  let sh : Ideal Zb → Fld := fun _ => K
  let Xs : Ideal Zb → GL (Fin a) (kl l) := fun _ => 1
  let ψs : Ideal Zb → Fin a → G → (kl l)ˣ := fun _ _ _ => 1
  have hsh : ∀ P ∈ (∅ : Set (Ideal Zb)), ShD K P (red R') (sh P) (Xs P) (ψs P) := fun P hP => hP.elim
  classical
  obtain ⟨E₀', hle, fE₀', hmem⟩ := exists_finiteDimensional_ge_mem E₀ fE₀ (Y.T.biUnion fun P => Finset.univ.image (Y.c P))
  obtain ⟨E₁, hle1, fE₁, hE₁⟩ := exists_coefficientField_adequate_large_entries hk hB hY.dv hTr hCov hTm hne E₀' fE₀' Xs
  have hFLi : FLi l a := fun E k P ρb R ρ Z => hC₂ l E k P ρb R ρ Z hl2
  have key : ∀ E : Cf l, E₁ ≤ E → FiniteDimensional ℚ_[l] E → ∃ (d : ℕ)
      (M₀ : Bool → HeckeModule E (Gal K) a (Fin d → OE E)), (∀ b x, ∃ π : AutomorphicRepresentationsGL.Cusp K (Fin a), Out ι π ((M₀ b).r x) (Y.U K) ∧
        Y.Lev ι b π) ∧
      (∀ b σ, GPt (kp K) K T (red R') (Fin.elim0 : Fin 0 → Ideal Zb) σ → (∀ P ∈ T, Y.S K b P σ) →
        (b = true → ∀ P ∈ Y.T, TameTaylorWilesSystems.Exact (Y.n P) (gen σ (Y.τ P)).val) →
          ∃ z, AutomorphyLiftingStatement.Iso (Gal K) (gen σ) (gen ((M₀ b).r z))) ∧
      ∀ (A : CompleteNoetherianLocalAlgebra E) (r : Rep a A.R), PolarisedTaylorWilesLift (kp K) K T (red R') (TaylorWilesData₂.nil E) A r →
        (∀ P ∈ T, ((l : Zb) ∈ P ∨ P ∈ Y.T) → Lim (loc K P) (red R') A r (Y.S K false P)) →
        ∀ g ∈ Gal K, ∀ i, IsIntegral (OE E) ((r g).val.charpoly.coeff i) := fun E hE fE => by
    obtain ⟨hRes, hAdq, hLar, hXr⟩ := hE₁ E hE fE
    obtain ⟨d, M₀, hSys, hOut⟩ := hE₀ E (hle.trans (hle1.trans hE)) hRes
    exact ⟨d, M₀, hOut, core2 hPA hCI hCF hRw hTD hChi hIA hTG hBR hDL hDE hFLi fK hY hla ha hLrg.2
      (fun P m h => (hk.bf.ell P m h).1) hTr hYT hTm' sh Xs ψs hsh fE hRes hAdq hLar hXr (fun P hP j => hle1.trans hE
        (hmem _ (Finset.mem_biUnion.2 ⟨P, hP, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩))) hSys⟩
  refine ⟨fun b R hT hS hE => ?_, E₁, fE₁, fun E hE fE A r hl polarization_condition hunr hLim => ?_⟩
  · obtain ⟨d, M₀, hOut, hA, -⟩ := key E₁ le_rfl fE₁
    obtain ⟨γ, hγ⟩ := lift_iso hT.iso
    have hG := gpt_cj_of_red_eq hT hCov hγ
    obtain ⟨z, hz⟩ := hA b (cj γ R) hG (fun P hP => S_iso hY b fK (hTm P hP).1
      (hT.rep.mono inf_le_right) (isRep_conjRep₂ (hT.rep.mono inf_le_right) γ) (Iso.gen (iso_conjRep₂ γ R))
      (hS P (hTm P hP).1)) fun hb P hP => by
        have := exact_conj_matrix (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) γ) (hE hb P hP)
        simpa [gen, cj, map_mul, map_inv] using this
    obtain ⟨π, hπ, hL⟩ := hOut b z
    exact ⟨π, out_iso hπ hT.rep ((Iso.gen (iso_conjRep₂ γ R)).trans hz).symm, hL⟩
  · obtain ⟨d, M₀, -, -, hB'⟩ := key E hE fE
    refine hB' A r ⟨hl, polarization_condition, fun P hP hO _ g hg => hunr P hP (fun h => ((hCov P hP).1 hO).1 h)
      ((hCov P hP).1 hO).2 g hg, fun i => i.elim0⟩ fun P hP h => hLim P (hTm P hP).1 h

end AutomorphyLifting.E

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing PolarisedDeformation
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace TotallyRealModularity.H.l
variable {l : ℕ} [Fact l.Prime] {a : ℕ}

open AutomorphyLifting.TameSmoothPoint in
open LocalLiftingRing.A LocalLiftingRing.B TameTaylorWilesSystems TameTaylorWilesSystems.TameRingComponents in
theorem smooth_point_unramified_vanishing (hTG : TameTaylorWilesSystems.T.TameGal) {n : ℕ} {E : Cf l} {k : Fld} {P : Ideal Zb} {ρb : Rep n (kl l)}
    {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R} (K : TameTaylorWilesSystems.Away l k P) (fd : FiniteDimensional ℚ_[l] E)
    (U : IsUniv E (loc k P) ρb R ρ) (u : Unram k P ρb) :
    ∃ I : Ideal R.R, quotientKrullDim R (I ⊔ lam R) ≤ (n ^ 2 : ℕ) ∧ IsGeometricallyIrreducibleSet R (V R I) ∧
      (∀ (y : Pt R) (σ : Rep n (Ol l)), IsPt (loc k P) ρ (y : R.R →+* Ql l) σ → Unram k P σ → y ∈ V R I ∧
        ∀ φ, IsFrob k P φ → (∀ α β, (gen σ φ⁻¹).val.charpoly.IsRoot α → (gen σ φ⁻¹).val.charpoly.IsRoot β →
          α ≠ (TameTaylorWilesSystems.residueFieldCard₃ k P : Ql l) * β) → ∀ 𝔭 : Ideal R.R, 𝔭.IsPrime → y ∈ V R 𝔭 → I ≤ 𝔭) ∧
      ∀ (A : CompleteNoetherianLocalAlgebra E) (w : R.R →ₐ[OE E] A.R), (∀ g ∈ Ine P ⊓ Gal k, push (w : R.R →+* A.R) ρ g = 1) →
        ∀ i ∈ van R (V R I), w i = 0 := by
  obtain ⟨τ, hτ⟩ := (hTG l n E k P K fd).1
  have o := over_of U.1
  have ex : ∀ φ, IsFrob k P φ → ∃ Φ₀ : Matrix (Fin n) (Fin n) (OE E), Φ₀.map (rs E) = (ρb φ).val :=
    fun φ hφ => by
      choose m hm using o.2.2 φ (LocalLiftingRing.frob_loc K.1 K.2.1 hφ)
      exact ⟨Matrix.of m, by ext i j; exact hm i j⟩
  have := K.2.1
  have := K.1
  have := nf k
  obtain ⟨φ₀, hφ₀⟩ := exists_frob k P
  obtain ⟨Φ₀, hΦ₀⟩ := ex φ₀ hφ₀
  obtain ⟨e⟩ := iso K fd U u hφ₀ hτ hΦ₀ hTG
  obtain ⟨hpr, hlI, -, h1, -, h2, -⟩ := PolarisedDeformation.th3.ps_facts fd PolarisedDeformation.C.copIrr e
  have ht := LocalLiftingRing.mem_loc_of_mem_inertia_inf_gal hτ.1
  refine ⟨EntriesSubOneIdeal ρ τ, h1.le, h2, fun y σ hy hσ => ?_, fun A w hw i hi => ?_⟩
  · have hv : ∀ g ∈ loc k P, ∀ i j, y ((ρ g).val i j) = (gen σ g).val i j := fun g hg i j => by
      rw [← hy g hg]; rfl
    have hyI : y ∈ PolarisedDeformation.V R (EntriesSubOneIdeal ρ τ) := Ideal.span_le.2 (by
      rintro _ ⟨p, rfl⟩
      have h3 : gen σ τ = 1 := by simp [gen, hσ τ hτ.1]
      simp only [SetLike.mem_coe, RingHom.mem_ker, Matrix.sub_apply, map_sub, hv τ ht, h3]
      by_cases hij : p.1 = p.2 <;> simp [hij, Matrix.one_apply])
    refine ⟨hyI, fun φ hφ hr 𝔭 hp hy𝔭 => ?_⟩
    have hf := LocalLiftingRing.frob_loc K.1 K.2.1 hφ
    obtain ⟨Φ₁, hΦ₁⟩ := ex φ hφ
    have T := (hTG l n E k P K fd).2 φ τ hφ hτ ρb Φ₁ o u hΦ₁
    refine core (K := Ql l) ((T R).1 ρ U.1).1 (y : R.R →+* Ql l) (Z := (gen σ φ⁻¹).val) ?_ hr rfl hyI hp hy𝔭
    have e1 : (ρ φ⁻¹).val * (ρ φ).val = 1 := congrArg Units.val (hom_inv U.1.1 hf)
    have e2 : (gen σ φ⁻¹).val = (ρ φ⁻¹).val.map (y : R.R →+* Ql l) := by
      ext i j; exact (hv _ (inv_mem hf) i j).symm
    rw [e2, ← Matrix.map_mul, e1]
    simp
  · have hi' : i ∈ EntriesSubOneIdeal ρ τ := ca1.van_le fd hpr hlI subset_rfl hi
    refine (Ideal.span_le (I := RingHom.ker (w : R.R →+* A.R))).2 ?_ hi'
    rintro _ ⟨p, rfl⟩
    have e : ∀ i j, w ((ρ τ).val i j) = (1 : Matrix (Fin n) (Fin n) A.R) i j := fun i j =>
      congrArg (fun M : GL (Fin n) A.R => M.val i j) (hw τ hτ.1)
    simp only [SetLike.mem_coe, RingHom.mem_ker, Matrix.sub_apply, map_sub]
    change w _ - w _ = 0
    rw [e, one_ent, sub_self]

theorem loc4 (hTG : TameTaylorWilesSystems.T.TameGal) {E : Cf l} (fE : FiniteDimensional ℚ_[l] E) {K : Fld}
    (fK : FiniteDimensional ℚ K) {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P)
    {ρb : Rep a (kl l)} (ov : Over E (loc K P) ρb) (ur : Unram K P ρb) :
    ∃ (Rv : CompleteNoetherianLocalAlgebra E) (ρv : Rep a Rv.R) (I : Ideal Rv.R), IsUniv E (loc K P) ρb Rv ρv ∧
      quotientKrullDim Rv (I ⊔ lam Rv) ≤ (a ^ 2 : ℕ) ∧ IsGeometricallyIrreducibleSet Rv (V Rv I) ∧
      (∀ (y : Pt Rv) (σ : Rep a (Ol l)), IsPt (loc K P) ρv (y : Rv.R →+* Ql l) σ → Unram K P σ → y ∈ V Rv I ∧
        ∀ φ, IsFrob K P φ → (∀ α β, (gen σ φ⁻¹).val.charpoly.IsRoot α → (gen σ φ⁻¹).val.charpoly.IsRoot β →
          α ≠ (TameTaylorWilesSystems.residueFieldCard₃ K P : Ql l) * β) → ∀ 𝔭 : Ideal Rv.R, 𝔭.IsPrime → y ∈ V Rv 𝔭 → I ≤ 𝔭) ∧
      ∀ (A : CompleteNoetherianLocalAlgebra E) (w : Rv.R →ₐ[OE E] A.R), (∀ g ∈ Ine P ⊓ Gal K, push (w : Rv.R →+* A.R) ρv g = 1) →
        ∀ i ∈ van Rv (V Rv I), w i = 0 := by
  have Q := BreuilKisin.deformationRing_hypotheses_holds
  obtain ⟨Rv, ρv, u⟩ := Q.a.univEx l a E (loc K P) ρb fE (Q.good fK hP) ov
  obtain ⟨I, k, g, w, v⟩ := smooth_point_unramified_vanishing hTG ⟨fK, hP, hl⟩ fE u ur
  exact ⟨Rv, ρv, I, u, k, g, w, v⟩

open PolarisedDeformation.th2 AutomorphyLifting.E.LiftingCoefficientField in
theorem exists_forall_coefficientField_res_adequate_large {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ} {π' : Cusp K (Fin a)} {R' : Rep a (Ol l)}
    (hk : AutomorphyLifting.E.Known K ι π' R') {T : Finset (Ideal Zb)}
    (hT : GreenbergWilesCohomology.Reps (kp K) T) (hO : ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out (kp K) T P → (l : Zb) ∉ P)
    (hsp : ∀ P ∈ T, Spl K P) (hne : T.Nonempty) (E₀ : Cf l) (h₀ : FiniteDimensional ℚ_[l] E₀) :
    ∃ E₁ : Cf l, E₀ ≤ E₁ ∧ FiniteDimensional ℚ_[l] E₁ ∧ ∀ E : Cf l, E₁ ≤ E → FiniteDimensional ℚ_[l] E →
      RankTwoModularityLifting.LI.Res (kp K) K T E (red R') ∧ (Big K (red R') → IsAdequateWithEigenvalues K E (red R')) ∧
      ∀ P ∈ T, (l : Zb) ∈ P → Large E K P := by
  have fdK : FiniteDimensional ℚ K := hk.bf.fd.1.fd
  have rep : IsRep (Gal K) R' := hk.att.1
  have hom := rep.1.red
  have sm := sm_red_of_isRep rep
  have img := fin_img fdK hom sm
  let s : Set (kl l) := ⋃ M ∈ red R' '' (Gal K : Set G),
    (Set.range (fun p : Fin a × Fin a => M.val p.1 p.2) ∪ {z | M.val.charpoly.IsRoot z})
  have hs : s.Finite := img.biUnion fun M _ => (Set.finite_range _).union
    (Polynomial.finite_setOfPred_isRoot (Matrix.charpoly_monic _).ne_zero)
  obtain ⟨E₁, le, fE₁, lar, sub⟩ := exE E₀ h₀ ((T.filter fun P => (l : Zb) ∈ P).image fun P => (K, P))
    (by intro p hp; obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 hp; exact fdK) s hs
  refine ⟨E₁, le, fE₁, fun E hE fE => ?_⟩
  have mem : ∀ z ∈ s, z ∈ (rs E).range := fun z h => th3.residue_range_mono_coeff hE (RingHom.mem_range.2 (sub h))
  have ent : ∀ g ∈ Gal K, ∀ i j, (red R' g).val i j ∈ (rs E).range := fun g hg i j =>
    mem _ (Set.mem_iUnion₂.2 ⟨red R' g, ⟨g, hg, rfl⟩, Or.inl ⟨(i, j), rfl⟩⟩)
  have eig : ∀ g ∈ Gal K, ∀ α, (red R' g).val.charpoly.IsRoot α → α ∈ (rs E).range :=
    fun g hg α hα => mem _ (Set.mem_iUnion₂.2 ⟨red R' g, ⟨g, hg, rfl⟩, Or.inr hα⟩)
  refine ⟨⟨hk.bf.fd.1, (by have := hk.one; omega), hk.two, fE, hT, hne, hO, hsp, ⟨hom, sm, ent⟩, pol_red E hk.pol,
    fun P hP hOut _ g hg => ?_, hk.irr⟩,
    fun hB => ⟨hB.2.1, eig, hB.2.2⟩, fun P hP hl j hj x hx => hE (lar (K, P) (Finset.mem_image_of_mem _
      (Finset.mem_filter.2 ⟨hP, hl⟩)) j hj x hx)⟩
  have := hk.unr P hP (hO P hP hOut) g hg
  simp [red, this]

theorem exists_field_entries_mem_on_decomposition {K : Fld} (fK : FiniteDimensional ℚ K) {R' : Rep a (Ol l)} (rep : IsRep (Gal K) R')
    (T : Finset (Ideal Zb)) (hm : ∀ P ∈ T, P.IsMaximal) (E₀ : Cf l) (h₀ : FiniteDimensional ℚ_[l] E₀) :
    ∃ E : Cf l, E₀ ≤ E ∧ FiniteDimensional ℚ_[l] E ∧
      ∀ P ∈ T, ∀ g ∈ loc K P, ∀ i j, (gen R' g).val i j ∈ E := by
  induction T using Finset.induction_on with
  | empty => exact ⟨E₀, le_rfl, h₀, by simp⟩
  | insert P T _ ih =>
    obtain ⟨E, le, f, h⟩ := ih fun P hP => hm P (Finset.mem_insert_of_mem hP)
    obtain ⟨E', f', e, -⟩ := BreuilKisin.deformationRing_hypotheses_holds.a.over_lift (BreuilKisin.deformationRing_hypotheses_holds.good fK (hm P (Finset.mem_insert_self _ _)))
      (σ := R') (ρb := red R') ⟨rep.mono loc_le, fun _ _ => rfl⟩
    refine ⟨E ⊔ E', le.trans le_sup_left, fd_sup' f f', fun Q hQ g hg i j => ?_⟩
    rcases Finset.mem_insert.1 hQ with rfl | hQ
    · exact (le_sup_right : E' ≤ E ⊔ E') (e g hg i j)
    · exact (le_sup_left : E ≤ E ⊔ E') (h Q hQ g hg i j)

theorem int_of {E : Cf l} (fd : FiniteDimensional ℚ_[l] E) {R A : CompleteNoetherianLocalAlgebra E} {h d : ℕ} {φ : PS E h →ₐ[OE E] R.R}
    {ψ : R.R →+* Matrix (Fin d) (Fin d) (PS E h)} (hM : Mod R h d φ ψ) {I : Ideal R.R}
    (c : RingHom.ker ψ ≤ I.radical) (z : R.R →ₐ[OE E] A.R) (hzφ : ∀ i, z (φ (MvPowerSeries.X i)) = 0)
    (hnil : ∀ i ∈ I, IsNilpotent (z i)) (r : R.R) : IsIntegral (OE E) (z r) := by
  set Q := (nilradical A.R).comap (z : R.R →+* A.R)
  have hQ : I ≤ Q := fun i hi => (mem_nilradical.2 (hnil i hi) :)
  have h1 : RingHom.ker ψ ≤ Q.radical := c.trans (Ideal.radical_mono hQ)
  have hsp : Ideal.span (Set.range fun i => φ (MvPowerSeries.X i)) ≤ Q :=
    Ideal.span_le.2 (Set.range_subset_iff.2 fun i => by
      change z _ ∈ nilradical A.R
      rw [hzφ]; exact zero_mem _)
  have hfin := (C.supp l E R h d φ ψ fd hM).2.2.2 Q h1
  obtain ⟨p, hp, hp0⟩ := Algebra.IsIntegral.isIntegral (R := OE E)
    (Ideal.Quotient.mk (Q ⊔ Ideal.span (Set.range fun i => φ (MvPowerSeries.X i))) r)
  have h2 : Polynomial.aeval r p ∈ Q := by
    have : Ideal.Quotient.mk (Q ⊔ Ideal.span (Set.range fun i => φ (MvPowerSeries.X i)))
        (Polynomial.aeval r p) = 0 := by
      have e := Polynomial.aeval_algHom_apply
        (Ideal.Quotient.mkₐ (OE E) (Q ⊔ Ideal.span (Set.range fun i => φ (MvPowerSeries.X i)))) r p
      rw [Ideal.Quotient.mkₐ_eq_mk] at e
      rw [← e]; exact hp0
    exact sup_le le_rfl hsp (Ideal.Quotient.eq_zero_iff_mem.1 this)
  obtain ⟨k, hk⟩ := mem_nilradical.1 (show z (Polynomial.aeval r p) ∈ nilradical A.R from h2)
  refine ⟨p ^ k, hp.pow k, ?_⟩
  rw [← Polynomial.aeval_def, map_pow, Polynomial.aeval_algHom_apply]
  exact hk

end TotallyRealModularity.H.l
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing Polynomial
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace TotallyRealModularity.H.l
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open PolarisedDeformation.th2 PolarisedDeformation.th3 AutomorphyLifting.AuxiliaryPlaceCoefficients AutomorphyLifting.E AutomorphyLifting.E.LiftingCoefficientField
variable {l : ℕ} [Fact l.Prime] {a : ℕ}

theorem fin0 (hPA : RankTwoModularityLifting.LI.GaloisPatchingTheorem₂) (hSY : AutomorphyLifting.E.SystemSmallAuxiliaryLevel) (hSV : AutomorphyLifting.T.SuppV) (hCF : C.CopFlat) (hBR : PerfectRingCohomology.T.BoxCrystallineQuotientExists)
    (hBE : PerfectRingCohomology.T.BoxEta) (hDL : PerfectRingCohomology.T.DimLe) (hE : BaseChangeAndInduction.LocalExponentBounds) (hTG : TameTaylorWilesSystems.T.TameGal)
    {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ} {π' : Cusp K (Fin a)} {R' : Rep a (Ol l)}
    (hk : Known K ι π' R') (hB : Big K (red R')) {P₃ : Ideal Zb} (m3 : P₃.IsMaximal)
    (s3 : Spl K P₃) (n3 : (l : Zb) ∉ P₃) (f3 : UnramifiedWithFrobeniusCharpoly ι K P₃ R' (hp π' (hf a) P₃ m3))
    {T : Finset (Ideal Zb)} (hT : GreenbergWilesCohomology.Reps (kp K) T) (hC : Cov l K T {P | Same (kp K) P₃ P})
    (h3 : P₃ ∈ T) (hTm : ∀ P ∈ T, P.IsMaximal ∧ (P = P₃ ∨ (l : Zb) ∈ P)) :
    ∃ E₂ : Cf l, FiniteDimensional ℚ_[l] E₂ ∧ ∀ E, E₂ ≤ E → FiniteDimensional ℚ_[l] E →
      ∀ (A : CompleteNoetherianLocalAlgebra E) (r : Rep a A.R), PolarisedTaylorWilesLift (kp K) K T (red R') (TaylorWilesData₂.nil E) A r →
        (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → Unram K P r) →
        (∀ P ∈ T, (l : Zb) ∈ P → Lim (loc K P) (red R') A r fun τ => simB PadicHodge.D a l K P τ R') →
        ∀ g ∈ Gal K, ∀ i, IsIntegral (OE E) ((r g).val.charpoly.coeff i) := by
  have fdK : FiniteDimensional ℚ K := hk.bf.fd.1.fd
  have ha : 0 < a := by have := hk.one; omega
  have hsp : ∀ P ∈ T, Spl K P := fun P hP => by
    rcases (hTm P hP).2 with rfl | h
    exacts [s3, (hk.bf.ell P (hTm P hP).1 h).1]
  have hO : ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out (kp K) T P → (l : Zb) ∉ P :=
    fun P hP h => ((hC P hP).1 h).2
  have unrR' : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → Unram K P R' :=
    fun P hP hl => hk.unr P hP hl
  have hnr : ∀ P ∈ T, (l : Zb) ∉ P → ∀ φ, IsFrob K P φ → ∀ α β, (gen R' φ⁻¹).val.charpoly.IsRoot α →
      (gen R' φ⁻¹).val.charpoly.IsRoot β → α ≠ (TameTaylorWilesSystems.residueFieldCard₃ K P : Ql l) * β := by
    intro P hP hl φ hφ α β h1 h2
    obtain rfl := (hTm P hP).2.resolve_right hl
    exact noRatio hE ha hk.w0.1.1 m3 (hk.sph P (by assumption)) f3 hφ α β h1 h2
  obtain ⟨E₀, f₀, hE₀⟩ := hSY l a K ι π' R' P₃ T hk m3 s3 n3 hC
  obtain ⟨E₁, le₁, f₁, hrat⟩ := exists_field_entries_mem_on_decomposition fdK hk.att.1 T (fun P hP => (hTm P hP).1) E₀ f₀
  obtain ⟨E₂, le₂, f₂, H⟩ := exists_forall_coefficientField_res_adequate_large hk hT hO hsp ⟨P₃, h3⟩ E₁ f₁
  refine ⟨E₂, f₂, fun E hE₂ fE A r hGL hunr hLim gg hgg i => ?_⟩
  obtain ⟨hres, hadq, lar⟩ := H E hE₂ fE
  have hadq := hadq hB
  obtain ⟨d, M₀, hsys, ⟨x₀, iso₀⟩, hout⟩ := hE₀ E (le₁.trans (le₂.trans hE₂)) hres
  have lc : ∀ P : T, ∃ (Rv : CompleteNoetherianLocalAlgebra E) (ρv : Rep a Rv.R) (J I : Ideal Rv.R) (e : ℕ),
      IsUniv E (loc K P.1) (red R') Rv ρv ∧
      Cuts (loc K P.1) (red R') Rv ρv (fun σ => (l : Zb) ∈ P.1 → TameTaylorWilesSystems.Box a (a - 1) K P.1 σ) J ∧
      quotientKrullDim Rv (I ⊔ lam Rv) ≤ e ∧
      e = a ^ 2 + (if (l : Zb) ∈ P.1 then PerfectRingCohomology.deg l K P.1 * (a * (a - 1) / 2) else 0) ∧
      ((l : Zb) ∈ P.1 → Box Rv J I e ∧ IsQuot (loc K P.1) Rv ρv (PadicHodge.D.S K K P.1 (eta l a)) I ∧
        ∀ y ∈ V Rv I, IsGeometricallyIrreducibleSet Rv (Comp Rv I y)) ∧
      ((l : Zb) ∉ P.1 → IsGeometricallyIrreducibleSet Rv (V Rv I) ∧
        (∀ (y : Pt Rv) (σ : Rep a (Ol l)), IsPt (loc K P.1) ρv (y : Rv.R →+* Ql l) σ → Unram K P.1 σ →
          y ∈ V Rv I ∧ ∀ φ, IsFrob K P.1 φ → (∀ α β, (gen σ φ⁻¹).val.charpoly.IsRoot α →
            (gen σ φ⁻¹).val.charpoly.IsRoot β → α ≠ (TameTaylorWilesSystems.residueFieldCard₃ K P.1 : Ql l) * β) →
            ∀ 𝔭 : Ideal Rv.R, 𝔭.IsPrime → y ∈ V Rv 𝔭 → I ≤ 𝔭) ∧
        ∀ (A : CompleteNoetherianLocalAlgebra E) (w : Rv.R →ₐ[OE E] A.R),
          (∀ g ∈ Ine P.1 ⊓ Gal K, push (w : Rv.R →+* A.R) ρv g = 1) → ∀ i ∈ van Rv (V Rv I), w i = 0) := by
    rintro ⟨P, hP⟩
    have ov := over_mono hres.ovr (loc_le (k := K) (P := P))
    by_cases hl : (l : Zb) ∈ P
    · obtain ⟨Rv, ρv, J, I, u, cu, bx, kd, q, gi⟩ :=
        localDeformation_at_ell hBR hBE hDL (fun _ _ _ _ _ s q => th2.compIrr s.at' s.fd s.univ q) fE fdK (hTm P hP).1 hl
          (lar P hP hl) ov
      exact ⟨Rv, ρv, J, I, _, u, cu, kd, by simp [hl], fun _ => ⟨bx, q, gi⟩, fun h => (h hl).elim⟩
    · have ur : Unram K P (red R') := fun g hg => by
        have := unrR' P (hTm P hP).1 hl g hg
        simp [red, this]
      obtain ⟨Rv, ρv, I, u, kd, gi, w, v⟩ := loc4 hTG fE fdK (hTm P hP).1 hl ov ur
      exact ⟨Rv, ρv, ⊥, I, a ^ 2, u, fun _ _ _ _ _ _ => Set.mem_ofPred.2 bot_le, kd,
        by simp [hl], fun h => (hl h).elim, fun _ => ⟨gi, w, v⟩⟩
  choose Rv ρv J I e hu hcu hkd he hLl hD using lc
  obtain ⟨g, h, R, f, x, φ, ψ, hcop, hh, hmod, -, hpts, hfin⟩ := hPA l a E (kp K) K T (red R') Unit
    (fun _ P σ => (l : Zb) ∈ P → TameTaylorWilesSystems.Box a (a - 1) K P σ) d M₀ Rv ρv (fun _ => J) hres hadq hsys hu
    (fun _ P => hcu P)
  have hsum : g + ∑ P, e P ≤ h := by
    have := sumBound fdK hT (fun P hP hl => hres.split P hP) e he
    omega
  have gR' : GPt (kp K) K T (red R') (Fin.elim0 : Fin 0 → Ideal Zb) R' :=
    ⟨⟨hk.att.1, fun _ _ => rfl⟩, hk.pol,
      fun P hP hO' _ g hg => hk.unr P hP ((hC P hP).1 hO').2 g hg⟩
  obtain ⟨y', py', ey'⟩ := hpts R' gR'
  have yV : y' ∈ V R (RingHom.ker (ψ ())) := (ey' ()).2 ⟨x₀, iso₀⟩
  have SL := hSV l E T Rv g R f x h d φ (ψ ()) J I e y' fE hcop (hmod ()).1 hsum (hmod ()).2 yV
    (fun v 𝔭 hp hJ hl hy => by
      by_cases h' : (l : Zb) ∈ v.1
      · exact (hLl v h').1 𝔭 hp hJ hl
      · have := (hTm _ v.2).1
        obtain ⟨φ', hφ'⟩ := exists_frob K v.1
        exact Or.inl (((hD v h').2.1 _ R' (py' v) (unrR' _ this h')).2 φ' hφ' (hnr _ v.2 h' φ' hφ') 𝔭 hp hy))
    hkd
  have c1 := SL.1
  have cl1 : ∀ P : T, (l : Zb) ∈ P.1 →
      PadicHodge.D.cris a l K P.1 R' ∧ PadicHodge.D.dR a l K P.1 R' (eta l a) := fun P hl =>
    let s := (((hLl P hl).2.1).pts (y'.comp (f P)) R' (py' P)).1 (c1 P); ⟨s.2, s.1⟩
  have hrep : ∀ P : T, R' ∈ Lifts (loc K P.1) (red R') := fun P => ⟨hk.att.1.mono loc_le, fun _ _ => rfl⟩
  have eqC : ∀ P : T, (l : Zb) ∉ P.1 → Comp _ (I P) (y'.comp (f P)) = V _ (I P) := fun P hl =>
    Set.Subset.antisymm (fun z ⟨Z, zI, _, _, hz⟩ => zI hz)
      (fun z hz => ⟨V _ (I P), subset_rfl, (hD P hl).1, c1 P, hz⟩)
  have gZ : ∀ P : T, IsGeometricallyIrreducibleSet _ (Comp _ (I P) (y'.comp (f P))) := fun P => by
    by_cases hl : (l : Zb) ∈ P.1
    · exact (hLl P hl).2.2 _ (c1 P)
    · rw [eqC P hl]; exact (hD P hl).1
  have hcl : ∀ P : T, V _ (van _ (Comp _ (I P) (y'.comp (f P)))) ⊆ Comp _ (I P) (y'.comp (f P)) := fun P => by
    by_cases hl : (l : Zb) ∈ P.1
    · exact TotallyRealModularity.H.l.comp_closed fE (fun r => pt_rat BreuilKisin.deformationRing_hypotheses_holds.a fE (BreuilKisin.deformationRing_hypotheses_holds.good fdK (hTm _ P.2).1) (hu P) (hrep P) (py' P)
        (fun g hg i j => le₂.trans hE₂ (hrat P.1 P.2 g hg i j)) r) (gZ P)
    · rw [eqC P hl, V_van]
  set Iv : ∀ P : T, Ideal (Rv P).R := fun P => van _ (Comp _ (I P) (y'.comp (f P))) with hIv
  have hTf : QuotientEllTorsionFree R (loI f Iv) := hCF l E T Rv g R f x Iv fE hcop fun P => quotientEllTorsionFree_van _
  have c3 : RingHom.ker (ψ ()) ≤ (loI f Iv).radical := by
    rw [← Ideal.sInf_minimalPrimes]
    refine le_sInf fun p hp => ?_
    have hlp : (l : R.R) ∉ p := fun hl' => by
      obtain ⟨y, hy, hy'⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes hp hl'
      exact hy (hTf y hy')
    refine (ca1.le_van le_rfl).trans (ca1.van_le fE hp.1.1 hlp fun y hy => SL.2 y fun P => ⟨gZ P, hcl P ?_⟩)
    exact ca1.mem_V.1 (hp.1.2.trans hy) P
  obtain ⟨z, γ, hγ, hCls, hzφ, hrange⟩ := hfin A r hGL
  have hnil : ∀ i ∈ loI f Iv, IsNilpotent (z i) := by
    have : loI f Iv ≤ (nilradical A.R).comap (z : R.R →+* A.R) := ca1.loI_le_iff_le_comap.2 fun P i hi => by
      change z (f P i) ∈ nilradical A.R
      rw [mem_nilradical]
      by_cases hl : (l : Zb) ∈ P.1
      · exact nil_comp fE hCF ⟨fdK, (hTm _ P.2).1, hl⟩ (hu P) (hLl P hl).2.1 (hrep P) (py' P)
          (cl1 P hl).1 (cl1 P hl).2 (hcl P) (hLim P.1 P.2 hl) (z.comp (f P)) (hγ P) (hCls P) i hi
      · rw [show Iv P = van _ (V _ (I P)) by rw [hIv]; simp only [eqC P hl]] at hi
        have e := (hD P hl).2.2 A (z.comp (f P)) (fun g hg => by
          rw [hCls P g (LocalLiftingRing.mem_loc_of_mem_inertia_inf_gal hg), cj, hunr _ (hTm _ P.2).1 hl g hg]
          simp) i hi
        change IsNilpotent ((z.comp (f P)) i)
        rw [e]
        exact IsNilpotent.zero
    exact fun i hi => mem_nilradical.1 (show z i ∈ nilradical A.R from this hi)
  obtain ⟨r', hr'⟩ := hrange gg hgg i
  rw [← hr']
  exact int_of fE (hmod ()).1 c3 z hzφ hnil r'

end TotallyRealModularity.H.l
end
end
