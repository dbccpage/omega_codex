import Gln.Functoriality.Statements.Statements.LanglandsQuotients.GlobalBlocks
import Gln.Functoriality.Statements.AutomorphicForms.CentralCharacter.DeterminantTwist
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.KSections
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Seminorms
import Gln.Functoriality.Statements.AutomorphicForms.FiniteVectors.StableMain
import Gln.Functoriality.Statements.AutomorphicForms.FiniteVectors.TestFunctions
import Gln.Functoriality.Statements.AutomorphicForms.FiniteVectors.Irreducible
import Gln.Functoriality.Statements.AutomorphicRepresentations.KFiniteVectors
import Gln.Functoriality.Statements.AutomorphicForms.CentralCharacter.DeterminantTwistGrowth
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open scoped Classical ContDiff Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent InIndI Fin')
open RamanujanSelberg (GK Pl)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI uI lc)
open RankinSelbergTheory.A1 (localChart_matrixRealisation unit_of_matrixRealisation)
open LocalHarmonicAnalysis.Lr.B (bP iwasawaCompactPart sm_kP_entry eq_bP_mul_kP kP_mem_KK)
open LocalHarmonicAnalysis.Lr.P (lP inP_lP_bP sm_lP_entry)
namespace SmoothSectionExtension
variable {K : Type} [Field K] [NumberField K] {n n' : ℕ}
def SmI {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ArchimedeanGL₃ K n → E) : Prop :=
  ContDiffOn ℝ ∞ (fun M : ArchimedeanMatrixAlgebra₂ K n => F (uI M)) (Set.range (rI : ArchimedeanGL₃ K n → ArchimedeanMatrixAlgebra₂ K n))
theorem smooth_of_forall_smooth_archimedean {φ : Fa K n} (h : ∀ a, SmI fun x : ArchimedeanGL₃ K n => φ (x, a)) : RankinSelbergTheory.Sm φ := fun g => by
  have c : ContDiff ℝ ∞ fun M : ArchimedeanMatrixAlgebra₂ K n => rI g.1 * M := contDiff_const.mul contDiff_id
  refine ((h g.2).comp c.contDiffOn ?_).congr ?_
  · rintro _ ⟨x, rfl⟩; exact ⟨g.1 * x, map_mul _ _ _⟩
  · rintro _ ⟨x, rfl⟩
    simp only [Function.comp, ← map_mul, unit_of_matrixRealisation, localChart_matrixRealisation]
    congr 1
    exact Prod.ext rfl (mul_one _)
theorem contDiff_matrix_of₂ {𝕜 : Type} [RCLike 𝕜] : ContDiff ℝ ∞ (fun x : Fin n → Fin n → 𝕜 => (Matrix.of x : Matrix (Fin n) (Fin n) 𝕜)) :=
  (LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℝ (m := Fin n) (n := Fin n) (α := 𝕜)).toLinearMap).contDiff
theorem contDiff_matrix_of_symm {𝕜 : Type} [RCLike 𝕜] : ContDiff ℝ ∞ (fun (x : Matrix (Fin n) (Fin n) 𝕜) => (Matrix.of.symm x : Fin n → Fin n → 𝕜)) :=
  (LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℝ (m := Fin n) (n := Fin n) (α := 𝕜)).symm.toLinearMap).contDiff
theorem loc {𝕜 : Type} [RCLike 𝕜] {θ : GL (Fin n) 𝕜 → GL (Fin n') 𝕜} (h : ∀ a b, LocalHarmonicAnalysis.Lr.B.IsSmoothInEntries₂ fun g => (θ g).val a b)
    (p : ArchimedeanGL₃ K n → GL (Fin n) 𝕜) (P : ArchimedeanMatrixAlgebra₂ K n → Matrix (Fin n) (Fin n) 𝕜) (hP : ContDiff ℝ ∞ P) (e : ∀ x, P (rI x) = (p x).val) :
    SmI fun x : ArchimedeanGL₃ K n => (θ (p x)).val := by
  choose F hF eF using h
  have a : ContDiffOn ℝ ∞ (fun M : ArchimedeanMatrixAlgebra₂ K n => fun a b => F a b (Matrix.of.symm (P M))) (Set.range rI) :=
    contDiffOn_pi.2 fun a => contDiffOn_pi.2 fun b => (hF a b).comp (contDiff_matrix_of_symm.comp hP).contDiffOn (by
      rintro _ ⟨x, rfl⟩
      show Matrix.of.symm (P (rI x)) ∈ _
      rw [e]; exact AutomorphicRepresentationsGL.Loc.ent_mem (p x))
  refine (contDiff_matrix_of₂.comp_contDiffOn a).congr ?_
  rintro _ ⟨x, rfl⟩
  ext a b
  simp only [Function.comp, unit_of_matrixRealisation, e, of_apply, eF]
  rfl
theorem smap {θR : GL (Fin n) ℝ → GL (Fin n') ℝ} {θC : GL (Fin n) ℂ → GL (Fin n') ℂ}
    (hR : ∀ a b, LocalHarmonicAnalysis.Lr.B.IsSmoothInEntries₂ fun g => (θR g).val a b) (hC : ∀ a b, LocalHarmonicAnalysis.Lr.B.IsSmoothInEntries₂ fun g => (θC g).val a b)
    {φ : Fa K n'} (h : RankinSelbergTheory.Sm φ) (a : GF K n') :
    SmI fun x : ArchimedeanGL₃ K n => φ ((fun w => θR (x.1 w), fun w => θC (x.2 w)), a) := by
  have c : SmI fun x : ArchimedeanGL₃ K n => (rI ((fun w => θR (x.1 w), fun w => θC (x.2 w)) : ArchimedeanGL₃ K n') : ArchimedeanMatrixAlgebra₂ K n') :=
    ContDiffOn.prodMk
      (contDiffOn_pi.2 fun w => loc hR (fun x => x.1 w) (fun M => M.1 w) ((contDiff_apply ℝ _ w).comp contDiff_fst) fun _ => rfl)
      (contDiffOn_pi.2 fun w => loc hC (fun x => x.2 w) (fun M => M.2 w) ((contDiff_apply ℝ _ w).comp contDiff_snd) fun _ => rfl)
  refine ((h (1, a)).comp c fun M _ => ⟨_, rfl⟩).congr fun M _ => ?_
  simp only [Function.comp, localChart_matrixRealisation, Prod.mk_mul_mk, one_mul, mul_one]
variable {r : ℕ} {m : Fin r → ℕ}
def kI (x : ArchimedeanGL₃ K n) : ArchimedeanGL₃ K n := (fun w => iwasawaCompactPart (x.1 w), fun w => iwasawaCompactPart (x.2 w))
def bI (x : ArchimedeanGL₃ K n) : ArchimedeanGL₃ K n := (fun w => bP (x.1 w), fun w => bP (x.2 w))
def lI (h : ∀ i, 0 < m i) (x : ArchimedeanGL₃ K (∑ i, m i)) (i : Fin r) : ArchimedeanGL₃ K (m i) :=
  (fun w => lP (β := blks h) (blockOrderIso h) (x.1 w) i, fun w => lP (β := blks h) (blockOrderIso h) (x.2 w) i)
theorem eq_borelPart_mul_compactPart (x : ArchimedeanGL₃ K n) : x = bI x * kI x := Prod.ext (funext fun _ => eq_bP_mul_kP _) (funext fun _ => eq_bP_mul_kP _)
theorem kI_mem_KI (x : ArchimedeanGL₃ K n) : kI x ∈ LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanMaximalCompactGL K n := ⟨fun _ _ => kP_mem_KK _, fun _ _ => kP_mem_KK _⟩
theorem lev_loc {𝕜 : Type} [RCLike 𝕜] (h : ∀ i, 0 < m i) (g : GL (Fin (∑ i, m i)) 𝕜) :
    HasLeviBlocks (bP g) (lP (β := blks h) (blockOrderIso h) g) := inP_lP_bP (β := blks h) (o := blockOrderIso h) g
theorem lev_bI (h : ∀ i, 0 < m i) (x : ArchimedeanGL₃ K (∑ i, m i)) {p y} (q : HasAdelicLeviComponent p y) :
    HasAdelicLeviComponent ((bI x, p.2) : GK K (∑ i, m i)) fun i => (lI h x i, (y i).2) :=
  ⟨fun _ => lev_loc h _, fun _ => lev_loc h _, q.2.2⟩
theorem smooth_comp_compactPart {φ : Fa K n} (h : RankinSelbergTheory.Sm φ) (a) : SmI fun x : ArchimedeanGL₃ K n => φ (kI x, a) := smap sm_kP_entry sm_kP_entry h a
theorem smooth_comp_leviPart (h : ∀ i, 0 < m i) (i) {φ : Fa K (m i)} (hφ : RankinSelbergTheory.Sm φ) (a) : SmI fun x : ArchimedeanGL₃ K (∑ i, m i) => φ (lI h x i, a) :=
  smap (θR := fun g => lP (β := blks h) (blockOrderIso h) g i) (θC := fun g => lP (β := blks h) (blockOrderIso h) g i) (sm_lP_entry (β := blks h) (o := blockOrderIso h) i)
    (sm_lP_entry (β := blks h) (o := blockOrderIso h) i) hφ a
theorem modulus_eq_prod_rho (y : AdelicLevi K m) : dlt y = ∏ i, AutomorphicRepComparison.DeterminantTwist₂.cx (rho m i) (y i) := by
  simp only [dlt, AutomorphicRepComparison.DeterminantTwist₂.cx, Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun i _ => Complex.ofReal_cpow (ideleNorm_pos₂ _).le _
theorem smooth_modulus_leviPart (h : ∀ i, 0 < m i) (a : ∀ i, GF K (m i)) : SmI fun x : ArchimedeanGL₃ K (∑ i, m i) => dlt fun i => (lI h x i, a i) := by
  simp only [modulus_eq_prod_rho]
  exact contDiffOn_prod fun i _ => smooth_comp_leviPart h i (AutomorphicRepComparison.DeterminantTwist₂.sm_cx_holds _) (a i)
theorem smooth_comp_leviPart_of_mem_products (h : ∀ i, 0 < m i) {V : ∀ i, Set (Fa K (m i))} (hV : ∀ i, ∀ φ ∈ V i, RankinSelbergTheory.Sm φ) (a : ∀ i, GF K (m i)) {u}
    (hu : u ∈ prods V) : SmI fun x : ArchimedeanGL₃ K (∑ i, m i) => u fun i => (lI h x i, a i) := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨φ, hφ, rfl⟩ := hu
    exact contDiffOn_prod fun i _ => smooth_comp_leviPart h i (hV i _ (hφ i)) (a i)
  | zero => exact contDiffOn_const
  | add u v _ _ hu hv => exact ContDiffOn.add hu hv
  | smul c u _ hu => exact ContDiffOn.mul contDiffOn_const hu
end SmoothSectionExtension
end InducedModule
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open scoped Classical ContDiff Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent InIndI Fin')
open RamanujanSelberg (GK Pl)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI uI lc)
open RankinSelbergTheory.A1 (localChart_matrixRealisation unit_of_matrixRealisation)
open LocalHarmonicAnalysis.Lr.B (bP iwasawaCompactPart sm_kP_entry eq_bP_mul_kP kP_mem_KK)
open LocalHarmonicAnalysis.Lr.P (lP inP_lP_bP sm_lP_entry)
namespace SmoothSectionExtension
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ}
theorem smooth_of_mem_cusp_finiteVectors {n : ℕ} (hn : 0 < n) (π : Cusp K (Fin n)) (φ) (h : φ ∈ π.fin) : RankinSelbergTheory.Sm φ :=
  ((AutomorphicRepComparison.u5 AutomorphicRepComparison.u1 AutomorphicRepComparison.u2 AutomorphicRepComparison.u4 AutomorphicRepComparison.twP K n hn π).1.2 φ (Submodule.subset_span h)).1.sm
def ex (Y : GK K (∑ i, m i) → AdelicLevi K m) (κ : GK K (∑ i, m i) → GK K (∑ i, m i)) (u : AdelicLeviFunction K m) :
    Fa K (∑ i, m i) →ₗ[ℂ] Fa K (∑ i, m i) where
  toFun d g := dlt (Y g) * (d (κ g) * u (Y g))
  map_add' _ _ := funext fun _ => by simp only [Pi.add_apply]; ring
  map_smul' _ _ := funext fun _ => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
end SmoothSectionExtension
open SmoothSectionExtension in
theorem asEx : AsEx := fun hG hF hI K _ _ r m h π s c u hc eqv => by
  obtain ⟨-, lv, mu, -, -, -, lmul, linv, -, iw, -⟩ := hG K r m
  choose P Y κ hκ hP e using iw
  set S : GK K (∑ i, m i) → AdelicLeviFunction K m := fun k => ∑ a, c a k • u a with hS
  let f : Fa K (∑ i, m i) := fun g => dlt (Y g) * S (κ g) (Y g)
  have key : ∀ p y, HasAdelicLeviComponent p y → ∀ k ∈ StandardMaximalCompactAdelic K _, f (p * k) = dlt y * S k y := fun p y q k hk => by
    show dlt (Y _) * S (κ _) (Y _) = _
    have e1 := e (p * k)
    have q' := hP (p * k)
    have hk' := hκ (p * k)
    generalize Y (p * k) = y', P (p * k) = p', κ (p * k) = k' at *
    have e2 : k' = p'⁻¹ * p * k := by rw [mul_assoc, e1]; simp
    have l := lmul _ _ _ _ (linv _ _ q').1 q
    have d1 := ((linv _ _ l).2.2 (by rw [eq_mul_inv_of_mul_eq e2.symm]; exact mul_mem hk' (inv_mem hk))).2
    have := eqv _ (by rw [eq_mul_inv_of_mul_eq e2.symm]; exact mul_mem hk' (inv_mem hk)) _ l k hk
    rw [e2, show S (p'⁻¹ * p * k) = _ from this, ← mul_one (dlt y'), ← d1, ← (mu _ _).2.1]
    change dlt _ * S k (y' * (y'⁻¹ * y)) = _
    rw [mul_inv_cancel_left]
  have Sap : ∀ k y, S k y = ∑ a, c a k * u a y := fun k y => by simp [hS]
  have rtk : ∀ k ∈ StandardMaximalCompactAdelic K _, rt k f = ∑ a, ex Y κ (u a) (rt k (c a)) := fun k hk => funext fun g => by
    show f (g * k) = _
    conv_lhs => rw [e g, mul_assoc, key _ _ (hP g) _ (mul_mem (hκ g) hk), Sap, Finset.mul_sum]
    rw [Finset.sum_apply]; rfl
  have fin : Fin' f := by
    refine ⟨smooth_of_forall_smooth_archimedean fun a => ?_, ?_, ?_⟩
    · have k0 := LocalHarmonicAnalysis.NumberFieldFlath.mem_KA'.1 (hκ (1, a))
      have : (fun x => f (x, a)) = fun x => dlt (fun i => (lI h x i, (Y (1, a) i).2)) *
          ∑ b, c b (kI x, (κ (1, a)).2) * u b fun i => (lI h x i, (Y (1, a) i).2) := funext fun x => by
        rw [← Sap, ← key _ _ (lev_bI h x (hP (1, a))) (kI x, (κ (1, a)).2) (LocalHarmonicAnalysis.NumberFieldFlath.mem_KA'.2 ⟨kI_mem_KI x, k0.2⟩)]
        congr 1
        have e2 := congrArg Prod.snd (e (1, a))
        exact Prod.ext (eq_borelPart_mul_compactPart x) e2
      rw [this]
      exact ContDiffOn.mul (smooth_modulus_leviPart h _) (ContDiffOn.sum fun b _ => ContDiffOn.mul (smooth_comp_compactPart (hc b).1.sm _)
        (smooth_comp_leviPart_of_mem_products h (fun i => smooth_of_mem_cusp_finiteVectors (h i) (π i)) _ (hc b).2))
    · choose U hU fU using fun a => (hc a).1.lev
      refine ⟨(⨅ a, U a) ⊓ Loc.Kf K _, IsOpen.inter ?_ LocalHarmonicAnalysis.NumberFieldFlath.Kf_open, fun x hx g => ?_⟩
      · show IsOpen ((⨅ a, U a : Subgroup (GF K (∑ i, m i))) : Set (GF K (∑ i, m i)))
        rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite hU
      · have hk : ((1, x) : GK K _) ∈ StandardMaximalCompactAdelic K _ := LocalHarmonicAnalysis.NumberFieldFlath.mem_KA'.2 ⟨one_mem _, hx.2⟩
        conv_lhs => rw [e g, mul_assoc, key _ _ (hP g) _ (mul_mem (hκ g) hk), Sap]
        simp only [fun a => fU a x (Subgroup.mem_iInf.1 hx.1 a)]
        rw [← Sap]
    · have := fun a => ((hF K _).2.2.1 _ (hc a).1).2.1
      unfold IsRightTranslationFinite at this
      refine BadulescuRenardClassification.finiteUnder_of_rightTranslate_mem (⨆ a, (Submodule.span ℂ ((fun k => rt k (c a)) '' (StandardMaximalCompactAdelic K (∑ i, m i) : Set _))).map (ex Y κ (u a))) ?_
      rintro _ ⟨k, hk, rfl⟩
      have hk : ((k, 1) : GK K _) ∈ StandardMaximalCompactAdelic K _ := LocalHarmonicAnalysis.NumberFieldFlath.mem_KA'.2 ⟨hk, one_mem _⟩
      rw [rtk _ hk]
      exact Submodule.sum_mem _ fun a _ => Submodule.mem_iSup_of_mem a ⟨_, Submodule.subset_span ⟨_, hk, rfl⟩, rfl⟩
  refine ⟨f, Submodule.subset_span ⟨fin, fun k hk => ⟨S k, Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hc a).2,
    fun p y q => key p y q k hk⟩⟩, fun k hk => funext fun y => ?_⟩
  exact (congrArg _ (key _ _ (lv y) k hk)).trans (inv_mul_cancel_left₀ (mu y y).2.2 _)
end InducedModule
end
end
