import Gln.Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.Statement
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.UnitaryComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.ClassLemmas
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.Datum
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.ParahoricFixedVectors
import Gln.Functoriality.SmallRank.Assembly.GlobalComparison.ParameterTwists
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.SegmentsOfCharacters
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.DeligneTheorems
import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.Statement
section
open NumberField Filter Complex
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.SmallParameters
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SymmetricPowerDeduction.Loc SolubleTowers.Cv
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.GeometricLemma (nx)
variable {x : Pt} {ψ : AddChar x.K Circle}
def R (a : Cl x) : Par x := rec' x _ a.out.2
theorem rec_cl (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : Rp (GLv ι x.v)} (g : ρ.Good) :
    R (cl ρ) = rec' x _ ρ := by
  obtain ⟨e, h⟩ := LocalHarmonicAnalysis.LinkedSegments.cl_eq.1 (LocalHarmonicAnalysis.LinkedSegments.cl_out (cl ρ)).symm
  exact (((LocalCoefficients.recs Z).1 x).iso ι _ e ρ _ g h).symm
theorem sup_add (φ φ' : Par x) : sup (φ + φ') = sup φ + sup φ' := by simp [sup]
theorem sup_one (a : BoundedIrreducibleWeilCharacter x.k x.P) (t : ℝ) : sup ({((a, 0), t)} : Par x) = {((a, 0), t)} := by
  have h : (locOf x).len (a, 0) = 1 := rfl
  have h' : (locOf x).cu (a, 0) = (a, 0) := rfl
  simp [sup, h, h']
theorem sup_R (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) {S : Multiset (Cl x)} (c : AllCuspidal S) : sup (S.map R).sum = (S.map R).sum := by
  induction S using Multiset.induction_on with
  | empty => simp [sup]
  | cons b S ih =>
    have cS : AllCuspidal S := fun a m => c a (Multiset.mem_cons_of_mem m)
    obtain ⟨a, e⟩ := LocalLanglandsCorrespondence.exp.core Z (c b (Multiset.mem_cons_self _ _))
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [sup_add, ih cS, R, e, sup_one]
theorem parameter_character_sum_map {S : Multiset (Cl x)} : chP x (S.map R).sum = (S.map (LocalLanglandsCorrespondence.wc x)).sum := by
  induction S using Multiset.induction_on with
  | empty => simp [chP]
  | cons b S ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [LocalLanglandsCorrespondence.recs.paramChar_add, ih]; rfl
theorem sum_R (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) {n : ℕ} {ρ : Rp (GLv (Fin n) x.v)} (g : ρ.Good) (n0 : 0 < n) :
    ((supp (cl ρ)).map R).sum = sup (rec' x _ ρ) := by
  have c : AllCuspidal (supp (cl ρ)) := LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_mem_supp (by simpa [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g])
  rw [← sup_R Z c]
  exact ((LocalLanglandsCorrespondence.recs.paramChar_eq_iff_support_eq _ _).1 ((LocalLanglandsCorrespondence.recs.paramChar_rec_eq_sum_support Z g).trans parameter_character_sum_map.symm)).symm
theorem unl {φ : Par x} (h : LocalLanglandsCorrespondence.SmP φ) : Unlinked φ := fun a ha b hb => by
  rintro ⟨-, k, k1, -, e, l⟩
  have la : (locOf x).len a.1 = a.1.2 + 1 := rfl
  have lb : (locOf x).len b.1 = b.1.2 + 1 := rfl
  rw [la, lb] at e l
  have l' : ((a.1.2 : ℝ) + 1) + 1 ≤ k + (b.1.2 + 1) := by exact_mod_cast l
  have k1' : (1 : ℝ) ≤ k := by exact_mod_cast k1
  have := abs_lt.1 (h a ha)
  have := abs_lt.1 (h b hb)
  push_cast at e
  linarith
theorem par_zero {φ : Par x} (h : parameterDim φ = 0) : φ = 0 :=
  Multiset.eq_zero_of_forall_notMem fun a m => by
    have := Multiset.sum_eq_zero_iff.1 h _ (Multiset.mem_map_of_mem _ m)
    exact ((LocalCoefficients.wlf.laws x).dim_pos a.1).ne' this
theorem tensor_parameter_add (A φ φ' : Par x) : tenP A (φ + φ') = tenP A φ + tenP A φ' := by
  simp only [tenP, Multiset.add_bind, Multiset.bind_add]
theorem tensor_parameter_zero (A : Par x) : tenP A 0 = 0 := by simp [tenP]
theorem map_parameter_sum_eq_prod {α : Type*} (F : Par x → ℂ) (h0 : F 0 = 1) (h : ∀ a b, F (a + b) = F a * F b) (D : Multiset α) (f : α → Par x) :
    F (D.map f).sum = (D.map fun a => F (f a)).prod := by
  induction D using Multiset.induction_on with
  | empty => simpa
  | cons b S ih => simp [h, ih]
theorem fac {D : Multiset (Cl x)} (A : Par x) (s : ℂ) :
    ParameterLFactorInv (tenP A (D.map R).sum) s = (D.map fun a => ParameterLFactorInv (tenP A (R a)) s).prod ∧
    ParameterLFactorInv (dualP (tenP A (D.map R).sum)) s = (D.map fun a => ParameterLFactorInv (dualP (tenP A (R a))) s).prod ∧
    epsPsi x ψ (tenP A (D.map R).sum) s = (D.map fun a => epsPsi x ψ (tenP A (R a)) s).prod := by
  refine ⟨map_parameter_sum_eq_prod (fun φ => ParameterLFactorInv (tenP A φ) s) ?_ ?_ _ _, map_parameter_sum_eq_prod (fun φ => ParameterLFactorInv (dualP (tenP A φ)) s) ?_ ?_ _ _,
    map_parameter_sum_eq_prod (fun φ => epsPsi x ψ (tenP A φ) s) ?_ ?_ _ _⟩
  · simp [tensor_parameter_zero, ParameterLFactorInv]
  · intro a b; simp [tensor_parameter_add, ParameterLFactorInv]
  · simp [tensor_parameter_zero, ParameterLFactorInv, dualP]
  · intro a b; simp [tensor_parameter_add, ParameterLFactorInv, dualP]
  · simp [tensor_parameter_zero, epsPsi]
  · intro a b; simp [tensor_parameter_add, epsPsi]
end SolubleTowers.SmallParameters
end
end
section
open NumberField Filter Complex
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.SmallParameters
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SymmetricPowerDeduction.Loc SolubleTowers.Cv
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.GeometricLemma (nx)
variable {x : Pt} {ψ : AddChar x.K Circle}
def wt (φ : Par x) : ℝ := (φ.map fun a => ((locOf x).dim a.1 : ℝ) * a.2).sum
theorem wt_add (φ φ' : Par x) : wt (φ + φ') = wt φ + wt φ' := by simp [wt]
theorem gauss (k : ℕ) : ∑ j ∈ Finset.range (k + 1), ((k : ℝ) / 2 - j) = 0 := by
  have : ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), (j : ℝ) = m * (m + 1) / 2 := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [Finset.sum_sub_distrib, this]; simp; ring
theorem wt_one (a : (locOf x).Irr × ℝ) : wt (sup ({a} : Par x)) = wt ({a} : Par x) := by
  obtain ⟨⟨c, k⟩, t⟩ := a
  have d0 : (locOf x).dim (c, 0) = ⌊(c.1 1).re⌋₊ := by show ⌊(c.1 1).re⌋₊ * (0 + 1) = _; simp
  have d1 : (locOf x).dim (c, k) = ⌊(c.1 1).re⌋₊ * (k + 1) := rfl
  have e : wt (sup ({((c, k), t)} : Par x)) =
      ∑ j ∈ Finset.range (k + 1), (⌊(c.1 1).re⌋₊ : ℝ) * (t + ((k : ℝ) / 2 - j)) := by
    have l : (locOf x).len (c, k) = k + 1 := rfl
    have u : (locOf x).cu (c, k) = (c, 0) := rfl
    simp only [wt, sup, Multiset.singleton_bind, l, u, Multiset.map_map, Function.comp, d0]
    rw [Finset.sum, Finset.range_val]
    refine congrArg _ (Multiset.map_congr rfl fun j _ => ?_)
    push_cast; ring_nf
  rw [e, ← Finset.mul_sum, Finset.sum_add_distrib, gauss]
  simp [wt, d1]; ring
theorem wt_sup (φ : Par x) : wt (sup φ) = wt φ := by
  induction φ using Multiset.induction_on with
  | empty => simp [wt, sup]
  | cons a φ ih =>
    rw [LocalLanglandsCorrespondence.exp.sup_cons, wt_add, wt_one, ih, ← wt_add]; rfl
theorem good_of {a : Cl x} (h : 0 < dm a) : 0 < a.out.1 ∧ a.out.2.Good ∧ dm a = a.out.1 := by
  by_cases g : a.out.2.Good
  · have e : dm a = a.out.1 := if_pos g
    exact ⟨e ▸ h, g, e⟩
  · have e : dm a = 0 := if_neg g
    omega
theorem wt_R (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) {S : Multiset (Cl x)} (c : AllCuspidal S) : wt (S.map R).sum = (S.map fun b => (dm b : ℝ) * nx b).sum := by
  induction S using Multiset.induction_on with
  | empty => simp [wt]
  | cons b S ih =>
    have cS : AllCuspidal S := fun a m => c a (Multiset.mem_cons_of_mem m)
    have cb := c b (Multiset.mem_cons_self _ _)
    obtain ⟨a, e⟩ := LocalLanglandsCorrespondence.exp.core Z cb
    obtain ⟨-, g, hd⟩ := good_of cb.pos
    have dd := ((LocalCoefficients.recs Z).1 x).dim _ b.out.2 g
    rw [e] at dd
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [wt_add, ih cS, R, e]
    simp only [wt, Multiset.map_singleton, Multiset.sum_singleton]
    congr 2
    simp only [parameterDim, Multiset.map_singleton, Multiset.sum_singleton, Fintype.card_fin] at dd
    rw [dd, hd]
theorem norm_cc {S : Multiset (Cl x)} (c : AllCuspidal S) (u : x.Kˣ) :
    ‖(ccM S u : ℂ)‖ = ‖(u : x.K)‖ ^ (S.map fun b => (dm b : ℝ) * nx b).sum := by
  have up : 0 < ‖(u : x.K)‖ := norm_pos_iff.2 u.ne_zero
  induction S using Multiset.induction_on with
  | empty => simp [ccM]
  | cons b S ih =>
    have cS : AllCuspidal S := fun a m => c a (Multiset.mem_cons_of_mem m)
    have cb := c b (Multiset.mem_cons_self _ _)
    have e : ccM (b ::ₘ S) = cc b * ccM S := by simp [ccM]
    rw [e, MonoidHom.mul_apply, Units.val_mul, norm_mul, ih cS, AutomorphicTensorProduct.hasCentralExponent_of_cuspidal cb u, Multiset.map_cons, Multiset.sum_cons,
      Real.rpow_add up]
theorem unitary_centralCharacter_of_unitary_det (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) {n : ℕ} {ρ : Rp (GLv (Fin n) x.v)} (g : ρ.Good) (n0 : 0 < n) (h : HasUnitaryDeterminant (rec' x _ ρ)) :
    IsUnitaryLocalCharacter (ccM (supp (cl ρ))) := fun u => by
  have c : AllCuspidal (supp (cl ρ)) := LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_mem_supp (by simpa [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g])
  have e : ((supp (cl ρ)).map fun b => (dm b : ℝ) * nx b).sum = 0 := by
    rw [← wt_R Z c, sum_R Z g n0, wt_sup]; exact h
  rw [norm_cc c, e, Real.rpow_zero]
theorem sup_unr {φ : Par x} (h : ∀ a ∈ φ, a.1.2 = 0) : sup φ = φ := by
  induction φ using Multiset.induction_on with
  | empty => simp [sup]
  | cons a φ ih =>
    rw [LocalLanglandsCorrespondence.exp.sup_cons, ih fun b m => h b (Multiset.mem_cons_of_mem m)]
    obtain ⟨⟨c, k⟩, t⟩ := a
    obtain rfl : k = 0 := h _ (Multiset.mem_cons_self _ _)
    rw [sup_one]; rfl
theorem out_gen {a : Cl x} (h : 0 < dm a) (p : IsGenericClass ψ a) : Generic a.out.2 ψ :=
  (BaseChangeAndInduction.generic_class_iff_generic (good_of h).2.1).1 (by rwa [LocalHarmonicAnalysis.LinkedSegments.cl_out])
theorem mk (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (G : GoodPsi x ψ) {n : ℕ} {ρ : Rp (GLv (Fin n) x.v)} (n0 : 0 < n) (g : ρ.Good) {D : Multiset (Cl x)}
    (hG : AllClassesGenericPosDim ψ D) (hr : rk D = n) (hi : IrrM ψ D) (hb : D.bind supp = supp (cl ρ)) (hs : (D.map R).sum = rec' x _ ρ)
    (hu : Unr (l := locOf x) (rec' x _ ρ) → ∀ a ∈ D, ∃ z : ℂ, |z.re| ≤ 1 ∧ a = BaseChangeAndInduction.ch (nu x z)) : IsLocalDatumOfParameter x ψ (rec' x _ ρ) D := by
  have dd := ((LocalCoefficients.recs Z).1 x).dim _ ρ g
  have dm0 : 0 < dm (cl ρ) := by simpa [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g]
  refine ⟨hG, by rw [hr, dd]; simp, hi, ?_, ?_, ?_, hu, ?_⟩
  · rw [hb]; exact LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_mem_supp dm0
  · rw [hb]; exact (LocalLanglandsCorrespondence.recs.paramChar_rec_eq_sum_support Z g).symm
  · intro h; rw [hb]; exact unitary_centralCharacter_of_unitary_det Z g n0 h
  · intro m ρ' m0 g' w' h0 P Pd ε L s
    have F := fac (D := D) (ψ := ψ) (rec' x _ ρ') s
    rw [hs] at F
    have T : ∀ a ∈ D, evq x.v (P a) s = ParameterLFactorInv (tenP (rec' x _ ρ') (R a)) s ∧
        evq x.v (Pd a) s = ParameterLFactorInv (dualP (tenP (rec' x _ ρ') (R a))) s ∧ ε a s = epsPsi x ψ (tenP (rec' x _ ρ') (R a)) s := fun a ha =>
      ((LocalCoefficients.recs Z).1 x).pair m a.out.1 ρ' a.out.2 ψ (P a) (Pd a) (ε a) m0 (good_of (hG a ha).1).1 g' (good_of (hG a ha).1).2.1 G w'
        (out_gen (hG a ha).1 (hG a ha).2) (L a ha) s
    refine ⟨?_, ?_, ?_⟩
    · rw [F.1]; exact congrArg _ (Multiset.map_congr rfl fun a ha => (T a ha).1)
    · rw [F.2.1]; exact congrArg _ (Multiset.map_congr rfl fun a ha => (T a ha).2.1)
    · rw [F.2.2]; exact congrArg _ (Multiset.map_congr rfl fun a ha => (T a ha).2.2)
end SolubleTowers.SmallParameters
end
end
section
open NumberField Filter Complex
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.SmallParameters
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SymmetricPowerDeduction.Loc SolubleTowers.Cv
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.GeometricLemma (nx)
variable {x : Pt} {ψ : AddChar x.K Circle}
theorem exponent_normPower_eq_re (z : ℂ) : nx (BaseChangeAndInduction.ch (nu x z)) = z.re := by
  have k := BaseChangeAndInduction.nu_cont (x := x) z
  refine AutomorphicTensorProduct.Ex.nx ((BaseChangeAndInduction.dim_charClass k).symm ▸ one_pos) fun u => ?_
  have up : 0 < ‖(u : x.K)‖ := norm_pos_iff.2 u.ne_zero
  rw [BaseChangeAndInduction.centralChar_charClass k, AutomorphicRepresentationsGL.Lc.om_eq_norm_cpow, BaseChangeAndInduction.dim_charClass k, Complex.norm_cpow_eq_rpow_re_of_pos up]
  simp
theorem isD0 (G : GoodPsi x ψ) : IsLocalDatumOfParameter x ψ (0 : Par x) 0 := by
  refine ⟨fun a m => absurd m (Multiset.notMem_zero _), by simp [rk, parameterDim], (AutomorphicTensorProduct.segment_irreducible_product_holds x ψ 0 G fun a m => absurd m (Multiset.notMem_zero _)).2.1 fun a m => absurd m (Multiset.notMem_zero _), fun a m => absurd (by simpa using m) (Multiset.notMem_zero a), by simp [chP], fun _ u => by simp [ccM],
    fun _ a m => absurd m (Multiset.notMem_zero _), ?_⟩
  intro n ρ n0 g w h0 P Pd ε L s
  simp [ParameterLFactorInv, dualP, epsPsi]
theorem chars (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) {n : ℕ} {ρ : Rp (GLv (Fin n) x.v)} (n0 : 0 < n) (g : ρ.Good) (sm : LocalLanglandsCorrespondence.SmP (rec' x _ ρ))
    (u : Unr (l := locOf x) (rec' x _ ρ)) (e : ((supp (cl ρ)).map R).sum = rec' x _ ρ) :
    ∀ b ∈ supp (cl ρ), ∃ z : ℂ, |z.re| ≤ 1 ∧ b = BaseChangeAndInduction.ch (nu x z) := fun b m => by
  have P := LocalLanglandsCorrespondence.recs.locP Z
  have hb : Cu b := LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_mem_supp (by simpa [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g]) b m
  obtain ⟨c, ec⟩ := LocalLanglandsCorrespondence.exp.core Z hb
  have mem : ((c, 0), nx b) ∈ rec' x _ ρ := by
    rw [← e]
    exact Multiset.mem_of_le (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem R m)) (by rw [R, ec]; exact Multiset.mem_singleton_self _)
  have ub : Unr (l := locOf x) (rec' x _ b.out.2) := by
    rw [ec]; intro a ha; rw [Multiset.mem_singleton.1 ha]; exact u _ mem
  obtain ⟨y, y0, hy⟩ := (P.cas x _ b.out.2 (good_of hb.pos).2.1).2 ub
  obtain ⟨z, ez⟩ := AutomorphicTensorProduct.ParahoricSubgroups.cusp_fix (ρ := b.out.2) (μ := 0) (by rwa [LocalHarmonicAnalysis.LinkedSegments.cl_out]) ⟨y, y0, fun k hk => hy k (AutomorphicTensorProduct.ParahoricSubgroups.parahoricSubgroup_le_integralGL hk)⟩
  rw [LocalHarmonicAnalysis.LinkedSegments.cl_out] at ez
  refine ⟨z, ?_, ez⟩
  have := sm _ mem
  rw [← exponent_normPower_eq_re (x := x) z, ← ez]
  simp only at this
  linarith
theorem cvD (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) : SmallParameterDatumExists := fun x ψ φ G sm => by
  by_cases d : parameterDim φ = 0
  · obtain rfl := par_zero d
    exact ⟨0, isD0 G⟩
  have n0 := Nat.pos_of_ne_zero d
  obtain ⟨ρ, g, e⟩ := ((LocalCoefficients.recs Z).1 x).surj (Fin (parameterDim φ)) φ (by simp)
  generalize parameterDim φ = n at *
  subst e
  have P := LocalLanglandsCorrespondence.recs.locP Z
  have w := (P.z97 x n ρ ψ g G).2 (unl sm)
  have hp : 0 < dm (cl ρ) := by simpa [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g]
  have gp := (BaseChangeAndInduction.generic_class_iff_generic g).2 w
  by_cases u : Unr (l := locOf x) (rec' x _ ρ)
  · have hs : ((supp (cl ρ)).map R).sum = rec' x _ ρ := (sum_R Z g n0).trans (sup_unr fun a m => (u a m).1)
    have hc := chars Z n0 g sm u hs
    have cu : AllCuspidal (supp (cl ρ)) := LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_mem_supp hp
    refine ⟨supp (cl ρ), mk Z G n0 g (fun b m => ⟨(cu b m).pos, ?_⟩) ?_ ?_ ?_ hs fun _ => hc⟩
    · obtain ⟨z, -, rfl⟩ := hc b m
      exact BaseChangeAndInduction.Ai.GP_ch_of_continuous G (BaseChangeAndInduction.nu_cont z)
    · rw [BaseChangeAndInduction.rk_supp hp, LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g]; simp
    · exact AutomorphicTensorProduct.irr_of_sph G n0 g w ((P.cas x _ ρ g).2 u)
    · rw [Multiset.bind_congr (g := fun b => {b}) fun b m => (cu b m).supp, Multiset.bind_singleton, Multiset.map_id']
  · refine ⟨{cl ρ}, mk Z G n0 g ?_ ?_ (BaseChangeAndInduction.InductionLocalClassLemmas.irreducible_singleton_of_generic hp gp) (by simp) ?_ fun h => absurd h u⟩
    · intro a m; rw [Multiset.mem_singleton.1 m]; exact ⟨hp, gp⟩
    · simp [rk, LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g]
    · simpa using rec_cl Z g
end SolubleTowers.SmallParameters
end
end
section
open NumberField Filter Complex
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.SmallParameters
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SymmetricPowerDeduction.Loc SolubleTowers.Cv
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {x : Pt}
theorem hE : WeilDeligneTheory.T.EpsLoc := (WeilDeligneTheory.mainEps ClassFieldsTheory.classFieldTheory_of_reciprocity ClassFieldsTheory.deligne41 ClassFieldsTheory.deligne511).2.1
theorem mono (B : Par x) : AutomorphicComparison.Mono (parameterEpsilon (l := locOf x) B) := by
  induction B using Multiset.induction_on with
  | empty => exact ⟨1, 1, one_ne_zero, one_pos, by simp [parameterEpsilon]⟩
  | cons a B ih =>
    obtain ⟨c, A, c0, A0, e⟩ := ih
    obtain ⟨d, D, d0, D0, e'⟩ := hE.shape x a.1
    have a0 : (A : ℂ) ≠ 0 := by exact_mod_cast A0.ne'
    have b0 : (D : ℂ) ≠ 0 := by exact_mod_cast D0.ne'
    refine ⟨d * (D : ℂ) ^ (a.2 : ℂ) * c, D * A, mul_ne_zero (mul_ne_zero d0 (by simp [Complex.cpow_eq_zero_iff, b0])) c0, mul_pos D0 A0, fun s => ?_⟩
    have h : parameterEpsilon (l := locOf x) (a ::ₘ B) s = (locOf x).eps a.1 (s + a.2) * parameterEpsilon (l := locOf x) B s := by simp [parameterEpsilon]
    rw [h, e, e', Complex.cpow_add _ _ b0, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg D0.le A0.le]
    ring
def NormPowerParameter (x : Pt) (z : ℂ) : Par x := parameterOfCharacter x (nrm x.k x.P z * WeilDeligneTheory.triv x.W)
theorem eps_tw (A φ : Par x) (z s : ℂ) : epsPsi x (psi x) (tenP (tenP A (NormPowerParameter x z)) φ) s = epsPsi x (psi x) (tenP A φ) (s + z) := by
  have L := LocalCoefficients.wlf.laws x
  have e : tenP (tenP A (NormPowerParameter x z)) φ = AutomorphicRepresentationsGL.Gl.twP z (tenP A φ) := by
    rw [L.tensorAssoc₂, L.tensorComm₂ (NormPowerParameter x z), ← L.tensorAssoc₂]; exact AutomorphicRepresentationsGL.Gl.tensor_normCharacter_eq_twist _ _
  rw [e]; exact AutomorphicRepresentationsGL.Gl.eps_tw z _ s
theorem eps_fam (A φ : Par x) : ∃ (c : ℂ) (f : ℤ), c ≠ 0 ∧ ∀ z s : ℂ,
    epsPsi x (psi x) (tenP (tenP A (NormPowerParameter x z)) φ) s = c * ((x.q : ℂ) ^ (-z) * (x.q : ℂ) ^ (-s)) ^ f := by
  obtain ⟨⟨c, f⟩, c0, h⟩ := AutomorphicRepresentationsGL.Gl.eps_mono (mono (tenP A φ))
  refine ⟨c, f, c0, fun z s => ?_⟩
  have q0 : (x.q : ℂ) ≠ 0 := WeilDeligneTheory.q_ne WeilDeligneTheory.weil x
  rw [eps_tw]
  refine (h (s + z)).symm.trans ?_
  rw [← Complex.cpow_add _ _ q0, ← Complex.cpow_int_mul]
  simp only
  congr 2; ring
theorem local_irr_tensor_comm (a b : (locOf x).Irr) : (locOf x).ten a b = (locOf x).ten b a := by
  show (boundedConstituents x.k x.P (a.1.1 * b.1.1)).bind _ = (boundedConstituents x.k x.P (b.1.1 * a.1.1)).bind _
  rw [mul_comm a.1.1]
  simp only [min_comm a.2 b.2, add_comm a.2 b.2]
theorem non_unr {a : BoundedIrreducibleWeilCharacter x.k x.P} {t : ℝ} (ha : ¬ IsUnramifiedIrreducible a) {φ : Par x} (hφ : Unr (l := locOf x) φ) :
    ∀ m ∈ tenP ({((a, 0), t)} : Par x) φ, ¬ IsUnramifiedIrreducible m.1.1 := fun m hm um => by
  have L := LocalCoefficients.wlf.laws x
  simp only [tenP, Multiset.singleton_bind, Multiset.mem_bind, Multiset.mem_map] at hm
  obtain ⟨b, hb, c, hc, rfl⟩ := hm
  have ub := hφ b hb
  have c2 : c.2 = 0 := by
    obtain ⟨d, -, hd⟩ := Multiset.mem_bind.1 hc
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 hd
    have : (b.1 : IrrF x).2 = 0 := ub.1
    simp [this] at hi ⊢
  have uc : (locOf x).unr c := ⟨c2, um⟩
  rw [local_irr_tensor_comm] at hc
  have f := L.frob _ _ _ hc
  obtain ⟨e, h1, h2, -⟩ := L.unramifiedTensor₂ _ _ (L.unr_dual _ ub).1 uc
  rw [h1] at f
  obtain rfl := Multiset.mem_singleton.1 f
  exact ha h2.2
theorem L_one {ψ' : Par x} (h : ∀ a ∈ ψ', ¬ IsUnramifiedIrreducible a.1.1) (s : ℂ) : ParameterLFactorInv (l := locOf x) ψ' s = 1 ∧ ParameterLFactorInv (l := locOf x) (dualP ψ') s = 1 := by
  have L := LocalCoefficients.wlf.laws x
  refine ⟨Multiset.prod_eq_one fun c hc => ?_, Multiset.prod_eq_one fun c hc => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hc
    show (if IsUnramifiedIrreducible a.1.1 then _ else _) = _
    exact if_neg (h a ha)
  · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hc
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hb
    show (if IsUnramifiedIrreducible ((locOf x).dual a.1).1 then _ else _) = _
    refine if_neg fun u => h a ha ?_
    have u' : (locOf x).unr ((locOf x).dual (a.1.1, 0)) := ⟨rfl, u⟩
    have := (L.unr_dual _ u').1
    rw [L.dual_dual] at this
    exact this.2
end SolubleTowers.SmallParameters
end
end
section
open NumberField Filter Complex
open scoped Classical Pointwise SimpleTraceFormula.SpectralComparison
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.SmallParameters
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SymmetricPowerDeduction.Loc SolubleTowers.Cv
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {K : Fld} [NumberField K]
theorem unramified_twist_of_same_type₂ {n : ℕ} (hn : 0 < n) {v : AutomorphicTensorProduct.Pl K} (t : SimpleTraceFormula.SimpleSupercuspidalType v n) {ρ ρ₀ : Rp (GLv (Fin n) v)} (g : ρ.Good) (g₀ : ρ₀.Good) {l l₀ : ℂ}
    (hin : t.In ρ l) (hin₀ : t.In ρ₀ l₀) :
    l ≠ 0 ∧ AutomorphicRepresentationsGL.SC ρ ∧ ∃ Δ : ℂ, AutomorphicRepresentationsGL.IsIsomorphicRep ρ (ρ₀.tw Δ) ∧ l = (SymplecticTransfer.qv v : ℂ) ^ (-Δ) * l₀ := by
  obtain ⟨-, h⟩ := SimpleTraceFormula.simpleSupercuspidal_types K v n (SimpleTraceFormula.SpectralComparison.mv n v) hn
  obtain ⟨l0, sc, -, -, -, iso⟩ := ((h t).2.2 _ g).2 l hin
  obtain ⟨l₀0, -⟩ := ((h t).2.2 _ g₀).2 l₀ hin₀
  refine ⟨l0, sc, ?_⟩
  have q1 : (1 : ℝ) < SymplecticTransfer.qv v := SymplecticTransfer.one_lt_residueCard₇ v
  have qL : (Real.log (SymplecticTransfer.qv v) : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos q1).ne'
  have q0 : (SymplecticTransfer.qv v : ℂ) ≠ 0 := by exact_mod_cast SymplecticTransfer.residueCard_ne_zero₄ v
  set Δ : ℂ := -(Complex.log (l / l₀) / (Real.log (SymplecticTransfer.qv v) : ℂ)) with hΔ
  have eq : (SymplecticTransfer.qv v : ℂ) ^ (-Δ) = l / l₀ := by
    rw [Complex.cpow_def_of_ne_zero q0, ← Complex.ofReal_log (SymplecticTransfer.residueCard_pos₃ v).le, hΔ, neg_neg, mul_div_cancel₀ _ qL,
      Complex.exp_log (div_ne_zero l0 l₀0)]
  have e1 : l = (SymplecticTransfer.qv v : ℂ) ^ (-Δ) * l₀ := by rw [eq, div_mul_cancel₀ _ l₀0]
  refine ⟨Δ, ?_, e1⟩
  have h1 : (‖t.g.val.det‖ : ℂ) ^ Δ * l₀ = l := by
    have qi : (((SymplecticTransfer.qv v)⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast inv_ne_zero (SymplecticTransfer.residueCard_ne_zero₄ v)
    rw [t.det, e1, Complex.cpow_def_of_ne_zero qi, Complex.cpow_def_of_ne_zero q0,
      ← Complex.ofReal_log (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ v).le), ← Complex.ofReal_log (SymplecticTransfer.residueCard_pos₃ v).le, Real.log_inv]
    push_cast
    ring_nf
  have tin := BaseChangeAndInduction.Ai.in_tw hin₀ Δ
  rw [h1] at tin
  exact iso _ (AutomorphicRepresentationsGL.Lc.good_tw (x := ptV K v) g₀ Δ) tin
theorem q_eq' (u : AutomorphicTensorProduct.Pl K) : (SymplecticTransfer.qv u : ℂ) = ((ptV K u).q : ℂ) := by
  have := AutomorphicRepresentationsGL.Lc.q_eq (ptV K u)
  exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) this
theorem rec_twist_eq_tensor_normPowerParameter (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) {x : Pt} {n : ℕ} {ρ : Rp (GLv (Fin n) x.v)} (g : ρ.Good) (z : ℂ) :
    rec' x _ (ρ.tw z) = tenP (rec' x _ ρ) (NormPowerParameter x z) := by
  rw [NormPowerParameter, AutomorphicRepresentationsGL.Lc.tenP_normCharacter_eq_twist]
  exact AutomorphicRepresentationsGL.Red.rec_tw LocalCoefficients.wlf (LocalLanglandsCorrespondence.recs.locP Z).ht g z
theorem typ (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (u : AutomorphicTensorProduct.Pl K) (φ : Par (ptV K u)) (hφ : Unr (l := locOf _) φ) (n : ℕ) (t : SimpleTraceFormula.SimpleSupercuspidalType u n) (hn : 2 ≤ n) :
    ∃ (c : ℂ) (f : ℤ), c ≠ 0 ∧ ∀ (ρ : Rp (GLv (Fin n) u)) (l : ℂ), ρ.Good → t.In ρ l →
    (∀ a ∈ tenP (l := locOf _) (rec' (ptV K u) _ ρ) φ, ¬ IsUnramifiedIrreducible a.1.1) ∧
    ∀ s, epsPsi _ (ψv u) (tenP (l := locOf _) (rec' (ptV K u) _ ρ) φ) s = c * (l * (SymplecticTransfer.qv u : ℂ) ^ (-s)) ^ f := by
  have n0 : 0 < n := by omega
  by_cases hex : ∃ (ρ : Rp (GLv (Fin n) u)) (l : ℂ), ρ.Good ∧ t.In ρ l
  swap
  · exact ⟨1, 0, one_ne_zero, fun ρ l g i => absurd ⟨ρ, l, g, i⟩ hex⟩
  obtain ⟨ρ₀, l₀, g₀, i₀⟩ := hex
  obtain ⟨l₀0, -, -⟩ := unramified_twist_of_same_type₂ n0 t g₀ g₀ i₀ i₀
  obtain ⟨c, f, c0, hf⟩ := eps_fam (rec' (ptV K u) _ ρ₀) φ
  refine ⟨c * (l₀ ^ f)⁻¹, f, mul_ne_zero c0 (inv_ne_zero (zpow_ne_zero _ l₀0)), fun ρ l g i => ?_⟩
  obtain ⟨l0, sc, Δ, iso, el⟩ := unramified_twist_of_same_type₂ n0 t g g₀ i i₀
  have L := LocalCoefficients.wlf.laws (ptV K u)
  have Rr := (LocalCoefficients.recs Z).1 (ptV K u)
  have e : rec' (ptV K u) _ ρ = tenP (rec' (ptV K u) _ ρ₀) (NormPowerParameter (ptV K u) Δ) := by
    rw [← rec_twist_eq_tensor_normPowerParameter Z g₀, ← rec_cl Z g, LocalHarmonicAnalysis.LinkedSegments.cl_eq_of_rIso g iso, rec_cl Z (AutomorphicRepresentationsGL.Lc.good_tw (x := ptV K u) g₀ Δ)]
  obtain ⟨a, τ, ea⟩ := (Rr.sc _ ρ ⟨⟨0, n0⟩⟩ g).1 sc.2.2
  have ha : ¬ IsUnramifiedIrreducible a := fun ua => by
    have dd := Rr.dim _ ρ g
    rw [ea] at dd
    have d1 := (L.unr_dim (a, 0) ⟨rfl, ua⟩).1
    simp only [parameterDim, Multiset.map_singleton, Multiset.sum_singleton, Fintype.card_fin] at dd
    omega
  refine ⟨by rw [ea]; exact non_unr ha hφ, fun s => ?_⟩
  rw [e]
  refine (hf Δ s).trans ?_
  rw [el, q_eq', show ∀ A B : ℂ, A * l₀ * B = (A * B) * l₀ from fun _ _ => by ring, mul_zpow _ l₀ f]
  have := zpow_ne_zero f l₀0
  field_simp
theorem inv_cpow' {r : ℝ} (h : 0 < r) (z : ℂ) : ((r⁻¹ : ℝ) : ℂ) ^ z = (r : ℂ) ^ (-z) := by
  have q0 : (r : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  have qi : ((r⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast inv_ne_zero h.ne'
  rw [Complex.cpow_def_of_ne_zero qi, Complex.cpow_def_of_ne_zero q0, ← Complex.ofReal_log (inv_nonneg.2 h.le),
    ← Complex.ofReal_log h.le, Real.log_inv]
  push_cast
  ring_nf
theorem unr_nu {x : Pt} {μ : Chr x} (hu : ∀ y : x.Kˣ, ‖(y : x.K)‖ = 1 → μ y = 1) : ∃ z : ℂ, μ = nu x z := by
  obtain ⟨z, hz⟩ := LocalHarmonicAnalysis.Jac.unr_char (ι := Fin 1) (v := x.v) (μ.comp Matrix.GeneralLinearGroup.det) fun g hg => hu _ hg
  refine ⟨z, MonoidHom.ext fun y => Units.ext ?_⟩
  have := hz (Matrix.GeneralLinearGroup.scalar _ y)
  rw [MonoidHom.comp_apply, BaseChangeAndInduction.det_sc] at this
  rw [AutomorphicRepresentationsGL.Lc.om_eq_norm_cpow]; simpa using this
theorem chr (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (u : AutomorphicTensorProduct.Pl K) (φ : Par (ptV K u)) (hφ : Unr (l := locOf _) φ) (lam : Chr (ptV K u)) (hc : Continuous lam)
    (hl : ∃ y : (ptV K u).Kˣ, ‖(y : (ptV K u).K)‖ = 1 ∧ lam y ≠ 1) : ∃ (c : ℂ) (f : ℤ), c ≠ 0 ∧
    ∀ μ : Chr (ptV K u), Continuous μ → (∀ y : (ptV K u).Kˣ, ‖(y : (ptV K u).K)‖ = 1 → μ y = 1) →
      (∀ a ∈ tenP (l := locOf _) (parameterOfQuasicharacter _ (lam * μ)) φ, ¬ IsUnramifiedIrreducible a.1.1) ∧
      ∀ s, epsPsi _ (ψv u) (tenP (l := locOf _) (parameterOfQuasicharacter _ (lam * μ)) φ) s = c * ((μ (SymplecticTransfer.unif u) : ℂ) * (SymplecticTransfer.qv u : ℂ) ^ (-s)) ^ f := by
  obtain ⟨y, hy, ly⟩ := hl
  obtain ⟨c, f, c0, hf⟩ := eps_fam (parameterOfQuasicharacter (ptV K u) lam) φ
  refine ⟨c, f, c0, fun μ hμ hu => ?_⟩
  have : Fact WeilGroupTheorems := ⟨LocalCoefficients.wlf⟩
  have cm : Continuous (lam * μ) := hc.mul hμ
  obtain ⟨z, hz⟩ := unr_nu hu
  obtain ⟨a, τ, p⟩ := AutomorphicRepresentationsGL.ZelevinskyClassification.exists_parQ_eq_singleton LocalCoefficients.wlf cm
  have ha : ¬ IsUnramifiedIrreducible a := fun ua => ly (by
    have := (LocalCoefficients.PrincipalSeriesSegments.unr_iff cm p).1 ua y hy
    rwa [MonoidHom.mul_apply, hu y hy, mul_one] at this)
  refine ⟨by rw [p]; exact non_unr ha hφ, fun s => ?_⟩
  have e : parameterOfQuasicharacter (ptV K u) (lam * μ) = tenP (parameterOfQuasicharacter (ptV K u) lam) (NormPowerParameter (ptV K u) z) := by
    rw [← LocalCoefficients.PrincipalSeriesSegments.par_mul hc hμ, hz, BaseChangeAndInduction.nu, LocalCoefficients.PrincipalSeriesSegments.parameter_normCharacter_eq, NormPowerParameter]
  rw [e]
  refine (hf z s).trans ?_
  have e2 : (μ (SymplecticTransfer.unif u) : ℂ) = ((ptV K u).q : ℂ) ^ (-z) := by
    rw [hz, ← q_eq', AutomorphicRepresentationsGL.Lc.om_eq_norm_cpow]
    show ((‖(SymplecticTransfer.unif u).val‖ : ℝ) : ℂ) ^ z = _
    rw [SymplecticTransfer.norm_unif, inv_cpow' (SymplecticTransfer.residueCard_pos₃ u)]
  rw [e2, q_eq']
end SolubleTowers.SmallParameters
namespace SolubleTowers.Cv
theorem cvD (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) : SmallParameterDatumExists := SolubleTowers.SmallParameters.cvD Z
theorem monomialLocalFactor_holds (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) : MonomialLocalFactor := fun K _ u φ hφ =>
  ⟨fun n t hn => SolubleTowers.SmallParameters.typ Z u φ hφ n t hn, fun lam hc hl => SolubleTowers.SmallParameters.chr Z u φ hφ lam hc hl, fun _ h s => SolubleTowers.SmallParameters.L_one h s⟩
theorem supportsToSystems_of_correspondence (I : AutomorphicTensorProduct.In) (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (W : SolubleTowers.N.WsA) : SupportsToSystems := SolubleTowers.SmallParameters.supportsToSystems_holds I Z W
end SolubleTowers.Cv
end
end
