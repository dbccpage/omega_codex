import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.SteinbergParameter
import Gln.Functoriality.SmallRank.PadicGroups.UnitaryGeneric.CuspidalComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.LocalCharacters
import Gln.Functoriality.SmallRank.LFunctions.HeckeCharacters.Main
import Gln.Functoriality.SmallRank.PadicGroups.SymplecticLocalCoefficients.EqualityUpToMonomials
open NumberField Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealModularity.CasselmanNewVector₂.CasselmanNewVector
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc TotallyRealModularity.EllipticConductor
open AutomorphicComparison (Rp GLv)

theorem gen_sh {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {n : ℕ} {ρ : Rp (GLv (Fin n) v)}
    {ψ : AddChar (AdelicSymplecticBasics.Fv F v) Circle} (h : Generic ρ ψ) (a : (AdelicSymplecticBasics.Fv F v)ˣ) : Generic ρ (ψ.mulShift a) := by
  obtain ⟨W, hW, h0⟩ := h
  refine ⟨_, LocalLanglandsCorrespondence.psi.whittaker_mulShift hW a, fun e => h0 (funext fun g => ?_)⟩
  have := congrFun e ((LocalLanglandsCorrespondence.psi.dA n a)⁻¹ * g)
  simpa [← mul_assoc] using this

theorem gen_loc {k : Fld} [NumberField k] (π : Cusp k (Fin 2)) (v : Pl k) (ψ : AddChar (ptV k v).K Circle)
    (g : GoodPsi (ptV k v) ψ) : Generic (π.loc v) ψ := by
  have h0 := LocalHarmonicAnalysis.Ms.loc_gen two_pos (LocalCoefficients.locF_holds _ 2 π v).1
  obtain ⟨a, ha⟩ := ClassFieldsTheory.X.dual (x := ptV k v) ⟨LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont v, LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne v⟩ g
  have e : ψ = (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v).mulShift ((a : (ptV k v).K) : AdelicSymplecticBasics.Fv k v) :=
    AddChar.ext _ _ fun u => (ha u).trans (by rw [AddChar.mulShift_apply])
  rw [e]; exact gen_sh h0 (show (AdelicSymplecticBasics.Fv k v)ˣ from a)

theorem gen_one {k : Fld} [NumberField k] {v : Pl k} {τ : Rp (GLv (Fin 1) v)} (gτ : τ.Good)
    (ψ : AddChar (ptV k v).K Circle) : Generic τ ψ := by
  obtain ⟨χ, -, i⟩ := AutomorphicRepresentationsGL.Ld.exists_iso_character_twist_of_gl_one gτ
  exact ⟨_, (LocalCoefficients.Loc.mem_whittaker_iff_eq_wf (x := ptV k v) (AutomorphicRepresentationsGL.Lc.RIso.symm i)).2 ⟨1, rfl⟩,
    fun e => mul_ne_zero one_ne_zero (Units.ne_zero _) (congrFun e 1)⟩

theorem le_ex {k : Fld} [NumberField k] (π : Cusp k (Fin 2)) (v : Pl k) (ψ : AddChar (ptV k v).K Circle)
    (g : GoodPsi (ptV k v) ψ) (τ : Rp (GLv (Fin 1) v)) (gτ : τ.Good) : ∃ P Pd ε, LEpsilonFactorsOfLt (π.loc v) τ ψ P Pd ε := by
  obtain ⟨P, Pd, ε, L⟩ := LocalHarmonicAnalysis.rankinSelbergLocalFactors_holds (ptV k v) 2 1 (π.loc v) τ ψ two_pos one_pos (LocalCoefficients.locF_holds _ 2 π v).1.1 gτ g
    (gen_loc π v ψ g) (gen_one gτ ψ)
  rcases L with ⟨-, L⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · exact ⟨P, Pd, ε, L⟩
  · omega
  · omega

theorem rec_unr (S : SupercuspidalCorrespondenceExists) {k : Fld} [NumberField k] {v : Pl k} {τ : Rp (GLv (Fin 1) v)} (gτ : τ.Good)
    (hs : τ.Sph) : ∃ z : ℂ, ∀ φ : Par (ptV k v), tenP φ (rec' (ptV k v) (Fin 1) τ) = AutomorphicRepresentationsGL.Lc.twP z φ := by
  obtain ⟨χ, c, i⟩ := AutomorphicRepresentationsGL.Ld.exists_iso_character_twist_of_gl_one gτ
  have R := (LocalCoefficients.recs S).1 (ptV k v)
  haveI : Fact WeilGroupTheorems := ⟨LocalCoefficients.wlf⟩
  have gs := (LocalCoefficients.PrincipalSeriesSegments.sc_chr (x := ptV k v) c).2.1
  have r1 : rec' (ptV k v) (Fin 1) τ = parameterOfQuasicharacter (ptV k v) χ := by
    rw [← R.gl1 χ c]
    refine (R.iso (Fin 1) (Fin 1) (.refl _) _ τ gs (let ⟨e, he⟩ := i; ⟨e, fun g y => by
      have : AutomorphicRepresentationsGL.Lc.rx (.refl (Fin 1)) g = g := Units.ext rfl
      rw [AutomorphicRepresentationsGL.Lc.reidx_pi, this]; exact he g y⟩)).symm
  have o1 : LocalCoefficients.BaseChangeRankOne.One (twC (AutomorphicRepresentationsGL.triv (GLv (Fin 1) v)) (χ.comp GeneralLinearGroup.det)) χ :=
    ⟨fun g y => by simp [twC, AutomorphicRepresentationsGL.triv], Module.finrank_self ℂ⟩
  have U := ((o1.of_iso i).sph).1 hs
  obtain ⟨π0, hπ0⟩ := WeilDeligneTheory.F.ex_pi (ptV k v).v
  obtain ⟨z, hz⟩ := ClassFieldsTheory.D.exists_normCharacter_eq_zpow (ptV k v) (χ π0)
  have hU : ∀ u ∈ WeilDeligneTheory.F.CompletionUnits (ptV k v).v, χ u = 1 := fun u hu => U u (by
    have h1 : Valued.v (((u : WeilDeligneTheory.F.FinitePlaceCompletion (ptV k v).v) : AdelicSymplecticBasics.Fv k v)) = WithZero.exp (0 : ℤ) := by
      rw [WithZero.exp_zero]; exact WeilDeligneTheory.F.mem_completionUnits_iff_valued.1 hu
    exact (SymplecticTransfer.norm_of_val (v := v) h1).trans (zpow_zero _))
  have e : χ = E.om (ptV k v) z := MonoidHom.ext fun a => (ClassFieldsTheory.D.unr_val hU hπ0 a).trans (hz a).symm
  exact ⟨z, fun φ => by rw [r1, e, LocalCoefficients.PrincipalSeriesSegments.parameter_normCharacter_eq, AutomorphicRepresentationsGL.Lc.tenP_normCharacter_eq_twist]⟩

theorem poly_one {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {P : Polynomial ℂ}
    (h : ∀ s, P.eval (LocalHarmonicAnalysis.MirabolicRankinSelberg.Xs v s) = 1) : P = 1 := by
  by_contra hne
  obtain ⟨s, hs⟩ := (LocalHarmonicAnalysis.MirabolicRankinSelberg.poly_ev (v := v) (sub_ne_zero.2 hne)).exists
  exact hs (by simp [h s])

theorem cc_one {k : Fld} [NumberField k] (π : Cusp k (Fin 2)) (v : Pl k) (cc : π.IsCC (Hecke.one k))
    (z : (AdelicSymplecticBasics.Fv k v)ˣ) : (π.loc v).π (GT.diag z z) = 1 := by
  have h := (LocalCoefficients.locF_holds _ 2 π v).2.2.2.2.2.1 _ cc z
  have e : GT.diag z z = GeneralLinearGroup.scalar (Fin 2) z := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [GT.diag, GeneralLinearGroup.scalar]
  rw [e, h, Hecke.loc_apply]
  simp [Hecke.one]

theorem cpowAlg (Q : ℂ) (hQ : Q ≠ 0) (n : ℤ) (a : ℕ) (R c s z : ℂ) :
    (Q ^ ((n : ℂ) * (s + z))) ^ 2 * R ^ 2 * (c * Q ^ (-((((a : ℝ) + 2 * (n : ℝ) : ℝ) : ℂ) * (s + z)))) =
      R ^ 2 * c * Q ^ (-((a : ℂ) * z)) * (Q ^ (-s)) ^ a := by
  rw [← Complex.cpow_nat_mul, ← Complex.cpow_nat_mul]
  have e : Q ^ (((2 : ℕ) : ℂ) * ((n : ℂ) * (s + z))) * Q ^ (-((((a : ℝ) + 2 * (n : ℝ) : ℝ) : ℂ) * (s + z))) =
      Q ^ (-((a : ℂ) * z)) * Q ^ (((a : ℕ) : ℂ) * -s) := by
    rw [← Complex.cpow_add _ _ hQ, ← Complex.cpow_add _ _ hQ]; congr 1; push_cast; ring
  linear_combination R ^ 2 * c * e
end TotallyRealModularity.CasselmanNewVector₂.CasselmanNewVector

namespace TotallyRealModularity.CasselmanNewVector₂
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc TotallyRealModularity.EllipticConductor
open AutomorphicComparison (Rp GLv)

theorem newVectorOfLocalNewVector_holds : NewVectorOfLocalNewVector := by
  intro S hE hA hR hN k _ π v a t u cc ha he hL
  rcases Nat.lt_or_ge a 2 with h1 | h2
  · obtain rfl : a = 1 := by omega
    exact TotallyRealModularity.EllipticConductor.newVectorExistsExponentOne_holds S hE hA hR k π v t u cc (by simpa using he) hL
  have hφ := NewVectorUnramifiedExclusion.no_unr S hE hA hR π v cc h2 he
  have t0 : t = 0 := by
    have := hL 0
    rw [NewVectorSegmentConductor.parameterLFactorInv_eq_one_of_ramified _ hφ 0] at this
    simp only [neg_zero, Complex.cpow_zero, mul_one] at this
    linear_combination this
  subst t0
  obtain ⟨w, hw⟩ := NewVectorSegmentConductor.exists_weil_deg_eq_nPsi (ptV k v)
  have P := LocalCoefficients.wlf.psi
  have g : GoodPsi (ptV k v) (psi (ptV k v)) := (P.std _).2
  let ψ' : AddChar (ptV k v).K Circle := (psi (ptV k v)).mulShift (weilReciprocityMap (ptV k v) w : (ptV k v).K)
  have h' : ∀ u, ψ' u = psi (ptV k v) ((weilReciprocityMap (ptV k v) w : (ptV k v).K) * u) := fun u => rfl
  have g' : GoodPsi (ptV k v) ψ' := ⟨g.1.comp (continuous_const_mul _), fun e => g.2 (AddChar.ext _ _ fun y => by
    have := DFunLike.congr_fun e (((weilReciprocityMap (ptV k v) w)⁻¹ : (ptV k v).Kˣ) * y)
    rwa [h', ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] at this)⟩
  obtain ⟨Λ, hΛ⟩ := LocalHarmonicAnalysis.MirabolicRankinSelberg.exists_whittakerFunctionalData_of_generic g'.1 g'.2 (LocalCoefficients.locF_holds _ 2 π v).1.1 (CasselmanNewVector.gen_loc π v ψ' g')
  obtain ⟨c0, hc0⟩ := he
  have hq : ((SymplecticTransfer.qv v : ℝ) : ℂ) = ((ptV k v).q : ℂ) := by
    have h0 : SymplecticTransfer.qv (ptV k v).v = ((ptV k v).q : ℝ) := congrArg Nat.cast (LocalCoefficients.wlf.weil.phi _).2.2.2.symm
    rw [show SymplecticTransfer.qv v = ((ptV k v).q : ℝ) from h0]; push_cast; rfl
  have key : ∀ τ : Rp (GLv (Fin 1) v), τ.Good → τ.Sph → ∃ (c : ℂ) (ε : ℂ → ℂ), c ≠ 0 ∧
      AutomorphicRepresentationsGL.LEpsilonFactorsOfLt (π.loc v) τ ψ' 1 1 ε ∧ ∀ s, ε s = c * LocalHarmonicAnalysis.MirabolicRankinSelberg.Xs v s ^ a := by
    intro τ gτ hs
    obtain ⟨z, hz⟩ := CasselmanNewVector.rec_unr S gτ hs
    obtain ⟨P0, Pd, ε, L⟩ := CasselmanNewVector.le_ex π v ψ' g' τ gτ
    have p := ((LocalCoefficients.recs S).1 (ptV k v)).pair 2 1 (π.loc v) τ ψ' P0 Pd ε two_pos one_pos (LocalCoefficients.locF_holds _ 2 π v).1.1 gτ g'
      (CasselmanNewVector.gen_loc π v ψ' g') (CasselmanNewVector.gen_one gτ ψ') (Or.inl ⟨by norm_num, L⟩)
    simp only [hz] at p
    have hφ' : ∀ e ∈ AutomorphicRepresentationsGL.rec' (ptV k v) (Fin 2) (π.loc v), ¬ IsUnramifiedIrreducible e.1.1 := hφ
    have P1 : P0 = 1 := CasselmanNewVector.poly_one (v := v) fun s => (p s).1.trans (NewVectorSegmentConductor.parameterLFactorInv_eq_one_of_ramified _ (NewVectorSegmentConductor.tw_nu hφ' z) s)
    have Pd1 : Pd = 1 := CasselmanNewVector.poly_one (v := v) fun s =>
      (p s).2.1.trans (NewVectorSegmentConductor.parameterLFactorInv_eq_one_of_ramified _ (NewVectorSegmentConductor.dualP_not_unramified (NewVectorSegmentConductor.tw_nu hφ' z)) s)
    subst P1 Pd1
    have E := fun s => NewVectorSegmentConductor.epsPsi_par_change_addChar S π cc g g' h' w rfl hφ (s + z)
    have R0 : NewVectorSegmentConductor.tRat (psi (ptV k v)) ψ' ≠ 0 :=
      div_ne_zero (ClassFieldsTheory.tateNe _ _ _ _ g' (P.sd _ _ g').1 (ClassFieldsTheory.X.c1 _)) (ClassFieldsTheory.tateNe _ _ _ _ g (P.sd _ _ g).1 (ClassFieldsTheory.X.c1 _))
    have c00 : c0 ≠ 0 := fun h => (E (-z)).1 (by rw [neg_add_cancel, hc0, h, zero_mul])
    have hQ : ((ptV k v).q : ℂ) ≠ 0 := TotallyRealModularity.UnramifiedEpsilonExponents.q_ne _
    refine ⟨NewVectorSegmentConductor.tRat (psi (ptV k v)) ψ' ^ 2 * c0 * ((ptV k v).q : ℂ) ^ (-((a : ℂ) * z)), ε,
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ R0) c00) (by rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => hQ h.1),
      L, fun s => ?_⟩
    calc ε s = epsPsi (ptV k v) ψ' (AutomorphicRepresentationsGL.Lc.twP z (AutomorphicRepresentationsGL.rec' (ptV k v) (Fin 2) (π.loc v))) s := (p s).2.2
      _ = epsPsi (ptV k v) ψ' (Cusp.par (ptV k v) π) (s + z) := NewVectorSegmentConductor.epsPsi_twist ψ' hφ' z s
      _ = _ := (E s).2
      _ = _ := by rw [hc0]
      _ = _ := by
        show (((ptV k v).q : ℂ) ^ (((deg (ptV k v).k (ptV k v).P w : ℤ) : ℂ) * (s + z))) ^ 2 * _ * _ = _
        rw [hw, CasselmanNewVector.cpowAlg _ hQ, LocalHarmonicAnalysis.MirabolicRankinSelberg.Xs, hq]
  obtain ⟨y, y0, fy, ey⟩ := hN k v (π.loc v) ψ' Λ a hΛ (NewVectorSegmentConductor.hasUnitConductor_mulShift_psi v w hw) (CasselmanNewVector.cc_one π v cc) h2
    (fun τ gτ => CasselmanNewVector.le_ex π v ψ' g' τ gτ) key
  exact ⟨y, y0, fy, by simpa using ey⟩
end TotallyRealModularity.CasselmanNewVector₂
