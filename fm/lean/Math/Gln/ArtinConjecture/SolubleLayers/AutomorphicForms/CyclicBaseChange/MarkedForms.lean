import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CyclicBaseChange.Defs
import Gln.Functoriality.SmallRank.Statements.CMFields.TensorSymmetricPowers
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.GaloisGroups
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.WeakProductRanks
noncomputable section
open MeasureTheory Filter Matrix NumberField Topology
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ opR trR)
open scoped SimpleTraceFormula SimpleTraceFormula.SpectralComparison
namespace ArtinSoluble.X.CyclicBaseChange₂
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction LocalLanglandsCorrespondence
open AutomorphicTensorProduct hiding Pl
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
variable {k k' : IntermediateField ℚ (AlgebraicClosure ℚ)} [NumberField k] [NumberField k'] {d n : ℕ} {s σ η} (C : AutomorphicRepresentationsGL.CycExt k k' d s σ η) {v : Pl k} {w : Pl k'}

theorem MarkedForms.symm {H : Type} [Group H] {a b : Rp H} (h : IsIsomorphicRep a b) : IsIsomorphicRep b a :=
  let ⟨e, h⟩ := h; ⟨e.symm, fun g y => e.injective (by simp [h])⟩

theorem MarkedForms.exists_form {π : Rp (GLv (Fin n) v)} (h : AutomorphicRepresentationsGL.SC π) : ∃ (τ : AutomorphicRepresentationsGL.Cusp k (Fin n)) (z : ℂ) (u : Pl k) (t : SimpleTraceFormula.SimpleSupercuspidalType u n) (l : ℂ),
    τ.Unitary ∧ SplitIn C.le u ∧ t.In (τ.loc u) l ∧ AutomorphicRepresentationsGL.SC (τ.loc v) ∧ localComponentClass τ v = BaseChangeAndInduction.tw (BaseChangeAndInduction.nu _ z) (LocalHarmonicAnalysis.LinkedSegments.cl (x := ptV k v) π) := by
  classical
  obtain ⟨u, sp, ne⟩ := (BaseChangeAndInduction.splInf_le C.le).nontrivial.exists_ne v
  obtain ⟨⟨t⟩, ssc⟩ := SimpleTraceFormula.simpleSupercuspidal_types k u n (SimpleTraceFormula.SpectralComparison.mv n u) h.1
  obtain ⟨ρ, good, ty, -⟩ := (ssc t).1 1 one_ne_zero
  obtain ⟨R, rfl, rfl⟩ : ∃ R : ∀ w : Pl k, Rp (GLv (Fin n) w), R v = π ∧ R u = ρ :=
    ⟨Function.update (Function.update (fun _ => Classical.arbitrary _) u ρ) v π, Function.update_self .., by rw [Function.update_of_ne ne, Function.update_self]⟩
  obtain ⟨τ, -, un, ut, -⟩ := SimpleTraceFormula.supercuspidalGlobalises_holds k n 1 {v, u} R h.1 one_pos ⟨v, by simp⟩ (by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl | rfl)
    exacts [h, (((ssc t).2.2 _ good).2 1 ty).2.1])
  obtain ⟨l, ty⟩ := SimpleTraceFormula.LocalJacquetLanglandsExistence.simpleSupercuspidalType_unramifiedTwist ty (ut u (by simp))
  obtain ⟨χ, hχ, iso⟩ := ut v (by simp)
  obtain ⟨z, rfl⟩ := SimpleTraceFormula.Glob.unr_nu (ptV k v) χ hχ
  exact ⟨τ, z, u, t, l, un, sp, ty, AutomorphicRepresentationsGL.ZelevinskyClassification.Supercuspidal₂.iso (AutomorphicRepresentationsGL.ZelevinskyClassification.supercuspidal_charTwist h (nu_cont (x := ptV k v) z)) (MarkedForms.symm iso),
    (BaseChangeAndInduction.cl_of_iso (y := ptV k v) iso).trans (BaseChangeAndInduction.tw_cl (x := ptV k v) _ _).symm⟩

theorem MarkedForms.marked (hd : d.Prime) (tc : IsTotallyComplex k) (hn : 0 < n) {τ : AutomorphicRepresentationsGL.Cusp k (Fin n)} {t : SimpleTraceFormula.SimpleSupercuspidalType v n} {l} (un : τ.Unitary)
    (sp : SplitIn C.le v) (ty : t.In (τ.loc v) l) : ∃ T, Marked C hn τ T :=
  (SimpleTraceFormula.I1_of BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ BaseChangeAndInduction.Main.poleX BaseChangeAndInduction.Main.glob BaseChangeAndInduction.Main.exponentBounds_holds k k' d s σ η C hd tc n hn τ v t l un sp ty).imp
    fun _ h => ⟨un, h.1, ⟨v, t, l, sp, ty⟩, h.2.1⟩

theorem MarkedForms.re_eq_zero {x : Pt} {π : Rp (GLv (Fin n) x.v)} (h : AutomorphicRepresentationsGL.SC π) (u : LocalHarmonicAnalysis.IsUnitarizableSmooth π.π) {z : ℂ}
    (e : ∀ a, ‖(BaseChangeAndInduction.cc (BaseChangeAndInduction.tw (BaseChangeAndInduction.nu x z) (LocalHarmonicAnalysis.LinkedSegments.cl π)) a : ℂ)‖ = 1) : z.re = 0 := by
  obtain ⟨ip, pos, -, inv⟩ := u
  have good : (π.tw z).Good := by rw [Lc.tw_eq]; exact (AutomorphicRepresentationsGL.ZelevinskyClassification.supercuspidal_charTwist h (nu_cont z)).2.1
  have : Nontrivial π.Y := h.2.1.2.1
  obtain ⟨y, y0⟩ := exists_ne (0 : π.Y)
  let a : x.Kˣ := SymplecticTransfer.unif x.v
  let g : GLv (Fin n) x.v := GeneralLinearGroup.scalar _ a
  have ng : ‖g.val.det‖ = (SymplecticTransfer.qv x.v)⁻¹ ^ n := by
    rw [← SymplecticTransfer.norm_unif, ← norm_pow]
    exact congrArg _ ((det_diagonal (d := fun _ : Fin n => a.val)).trans (Fin.prod_const _ _))
  have g0 : 0 < ‖g.val.det‖ := ng ▸ pow_pos (SymplecticTransfer.inv_residueCard_pos₂ _) n
  have g1 : ‖g.val.det‖ < 1 := ng ▸ pow_lt_one₀ (SymplecticTransfer.inv_residueCard_pos₂ _).le (SymplecticTransfer.inv_residueCard_lt_one₂ _) h.1.ne'
  rw [BaseChangeAndInduction.tw_nu] at e
  have key : (‖g.val.det‖ : ℂ) ^ z • π.π g y = (BaseChangeAndInduction.cc (LocalHarmonicAnalysis.LinkedSegments.cl (π.tw z)) a : ℂ) • y := LinearMap.congr_fun (BaseChangeAndInduction.cc_spec good a) y
  have sq (c : ℂ) (y) : ‖ip (c • y) (c • y)‖ = ‖c‖ ^ 2 * ‖ip y y‖ := by simp [pow_two, mul_assoc]
  have := congrArg (fun y => ‖ip y y‖) key
  simp only [sq, inv, e, Complex.norm_cpow_eq_rpow_re_of_pos g0] at this
  have := mul_right_cancel₀ ((pos y y0).trans_le (Complex.re_le_norm _)).ne' this
  exact (Real.rpow_right_inj g0 g1.ne).1 (((sq_eq_sq₀ (by positivity) zero_le_one).1 this).trans (Real.rpow_zero _).symm)

theorem exists_marked (hd : d.Prime) (tc : IsTotallyComplex k) {π : Rp (GLv (Fin n) v)} (h : AutomorphicRepresentationsGL.SC π) (u : LocalHarmonicAnalysis.IsUnitarizableSmooth π.π) :
    ∃ τ T, Marked C h.1 τ T ∧ IsIsomorphicRep (τ.loc v) π := by
  obtain ⟨τ, z, v₁, t, l, un, sp, ty, -, e⟩ := MarkedForms.exists_form C h
  have re := MarkedForms.re_eq_zero (x := ptV k v) h u (z := z) fun a => by
    have : Ex (localComponentClass τ v) 0 := AutomorphicTensorProduct.cc_unit un v
    rw [← e, this a, mul_zero, Real.rpow_zero]
  replace un := un.abs (-z.im)
  rw [show (-z.im : ℝ) * Complex.I = -z by apply Complex.ext <;> simp [re]] at un
  have gl (τ v) := BaseChangeAndInduction.Main.glob k n τ v h.1
  obtain ⟨l, ty⟩ := BaseChangeAndInduction.Ai.type_mem_of_localComponentClass_twist t (gl τ v₁).1 ty (τ.twAbs (-z)) (-z) ((gl τ v₁).2.2.2.2.2.2.1 _)
  obtain ⟨T, m⟩ := MarkedForms.marked C hd tc h.1 un sp ty
  refine ⟨_, T, m, LocalHarmonicAnalysis.LinkedSegments.iso_of_class_eq₂ (x := ptV k v) (gl _ v).1 h.2.1 (((gl τ v).2.2.2.2.2.2.1 _).trans ?_)⟩
  rw [e, BaseChangeAndInduction.nu_neg, BaseChangeAndInduction.tw_inv]

theorem exists_marked_tw (hd : d.Prime) (tc : IsTotallyComplex k) {a : Cl (ptV k v)} (h : Cu a) :
    ∃ (hn : 0 < dm a) (τ T : _) (χ : Chr (ptV k v)), Marked C hn τ T ∧ AutomorphicRepresentationsGL.SC (τ.loc v) ∧ Continuous χ ∧ (isobaricSupport {cf τ hn} v).map (BaseChangeAndInduction.tw χ) = {a} := by
  obtain ⟨n, π, sc, e⟩ := id h
  rw [show dm a = n from e ▸ (LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card sc.2.1).trans (Fintype.card_fin n)]
  obtain ⟨τ, z, v₁, t, l, un, sp, ty, sc', eq⟩ := MarkedForms.exists_form (v := v) C sc
  obtain ⟨T, m⟩ := MarkedForms.marked C hd tc sc.1 un sp ty
  refine ⟨sc.1, τ, T, BaseChangeAndInduction.nu _ (-z), m, sc', nu_cont _, ?_⟩
  rw [show isobaricSupport {cf τ sc.1} v = {localComponentClass τ v} from (Multiset.singleton_bind _ _).trans (LocalHarmonicAnalysis.LinkedSegments.Cu.supp (c := localComponentClass τ v) ⟨n, _, sc', rfl⟩),
    Multiset.map_singleton, eq, BaseChangeAndInduction.nu_neg, BaseChangeAndInduction.tw_inv, e]

end ArtinSoluble.X.CyclicBaseChange₂
