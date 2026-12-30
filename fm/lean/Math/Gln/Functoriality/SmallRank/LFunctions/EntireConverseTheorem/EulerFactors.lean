import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.LocalFactors
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Statement
import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.EulerProduct
import Gln.Functoriality.SmallRank.LFunctions.LandauSiegelZeros.GammaFactorShape
section
open NumberField Filter Topology Complex Matrix Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.C.CogdellPiatetskiShapiroConverse.Eu
open UnitaryConverseTheorem UnitaryConverseTheorem.Cp UnitaryConverseTheorem.Cp.Eu
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.G
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp dm IsGenericClass)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR emb Xs)
open RankinSelbergTheory (Adm ψb)
variable {k : Fld} [NumberField k] {n : ℕ} {v : AutomorphicTensorProduct.Pl k}
def LF (D : Dat k n) : Prop := LocFam (LocalWhittakerSpaces D.φ) ∧ ∀ v (hv : v ∉ D.S),
  (rho D.φ v).Good ∧ Generic (rho D.φ v) (ψv v) ∧ supp (LocalHarmonicAnalysis.LinkedSegments.cl (x := ptV k v) (rho D.φ v)) = (D.φ.D v).bind supp ∧
    IsLocalCentralCharacter (rho D.φ v) (lch D.ω v) ∧ (LocalWhittakerSpaces D.φ ⟨v, hv⟩ : Set _) = Wh (rho D.φ v) (ψv v)
theorem sat_bd {D : Dat k n} (F : LF D) (hv : v ∉ D.S) {α : Fin (n + 1) → ℂ} (hα : HeckeM (rho D.φ v) α) {b : ℝ}
    (hb : ∀ a ∈ D.φ.D v, ∃ z : ℂ, |z.re| ≤ b ∧ a = ch (nu _ z)) (i) : ‖α i‖ ≤ SymplecticTransfer.qv v ^ b ∧ ‖α⁻¹ i‖ ≤ SymplecticTransfer.qv v ^ b := by
  obtain ⟨g, gen, sp, -⟩ := F.2 v hv
  obtain ⟨-, z, q, ea⟩ := hα
  have s1 := BaseChangeAndInduction.CuspFormLocalComponents₂.supp_borel (x := ptV k v) g q
  rw [sp, LocalWhittakerBounds₃.bind_self _ fun a ha => by obtain ⟨z, -, rfl⟩ := hb a ha; exact (BaseChangeAndInduction.cuspidal_charClass (BaseChangeAndInduction.nu_cont z)).supp] at s1
  obtain ⟨z', h1, h2⟩ := hb (ch (nu (ptV k v) (z i))) (by
    rw [s1]; exact Multiset.mem_map.2 ⟨z i, Multiset.mem_map.2 ⟨i, Finset.mem_univ_val _ , rfl⟩, rfl⟩)
  constructor
  · rw [ea i, LocalWhittakerBounds₃.q_of h2, Complex.norm_cpow_eq_rpow_re_of_pos (SymplecticTransfer.residueCard_pos₃ v)]
    exact Real.rpow_le_rpow_of_exponent_le (SymplecticTransfer.one_lt_residueCard₇ v).le (by
      have := (abs_le.1 h1).1
      simp only [Complex.neg_re]; linarith)
  · rw [Pi.inv_apply, ea i, LocalWhittakerBounds₃.q_of h2, norm_inv, norm_cpow_eq_rpow_re_of_pos (SymplecticTransfer.residueCard_pos₃ v), neg_re,
      Real.rpow_neg (SymplecticTransfer.residueCard_pos₃ v).le, inv_inv]
    exact Real.rpow_le_rpow_of_exponent_le (SymplecticTransfer.one_lt_residueCard₇ v).le (abs_le.1 h1).2
def mq (D : Dat k n) (P : ∀ v, Cl (ptV k v) → ℂ[X]) (v : AutomorphicTensorProduct.Pl k) (s : ℂ) : ℂ := ((D.φ.D v).map fun a => evq v (P v a) s).prod
def mε (D : Dat k n) (ε : ∀ v, Cl (ptV k v) → ℂ → ℂ) (v : AutomorphicTensorProduct.Pl k) (s : ℂ) : ℂ := ((D.φ.D v).map fun a => ε v a s).prod
structure Loc (D : Dat k n) (X : ∀ v : AutomorphicTensorProduct.Pl k, GLv (Fin (n + 1)) v → ℂ) (π : Cusp k (Fin n)) (W' : ∀ v : AutomorphicTensorProduct.Pl k, GLv (Fin n) v → ℂ)
    (P Pd : ∀ v, Cl (ptV k v) → ℂ[X]) (ε : ∀ v, Cl (ptV k v) → ℂ → ℂ) (e e' : AutomorphicTensorProduct.Pl k → ℂ → ℂ) (T : Finset (AutomorphicTensorProduct.Pl k)) (x : ℝ) : Prop where
  dj : Disjoint D.S T
  ent : ∀ v ∉ D.S, Differentiable ℂ (e v) ∧ RankinSelbergTheory.Poly (e v) ∧ Differentiable ℂ (e' v) ∧ RankinSelbergTheory.Poly (e' v)
  fe : ∀ v ∉ D.S, ∀ s, e' v (1 - s) = centralCharacterNegOne (π.loc v) ^ n * mε D ε v s * e v s
  one : ∀ v ∉ D.S, v ∉ T → e v = 1 ∧ e' v = 1 ∧ (∀ s, mε D ε v s = 1) ∧ centralCharacterNegOne (π.loc v) = 1
  val : ∀ s : ℂ, x < s.re → ∀ v ∉ D.S, mq D P v s ≠ 0 ∧ mq D Pd v s ≠ 0 ∧
    PsiJ (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v) 0 (X v) (W' v) s = (mq D P v s)⁻¹ * e v s ∧
    PsiJ (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v) 0 (tilde (X v)) (tilde (W' v)) s = (mq D Pd v s)⁻¹ * e' v s
theorem mem_whittakerModel_outside {D : Dat k n} (F : LF D) {ξ} (hξ : Pure (LocalWhittakerSpaces D.φ) ξ) {X : ∀ v : AutomorphicTensorProduct.Pl k, GLv (Fin (n + 1)) v → ℂ}
    (hX : ∀ v (h : v ∉ D.S), X v = ξ ⟨v, h⟩) (v) (h : v ∉ D.S) : X v ∈ Wh (rho D.φ v) (ψv v) := by
  rw [hX v h, ← (F.2 v h).2.2.2.2]; exact hξ.1 ⟨v, h⟩
theorem generic_whittaker_rho_outside {D : Dat k n} (F : LF D) (v) (h : v ∉ D.S) : RankinSelbergTheory.IsIrreducibleGeneric₂ (rho D.φ v) (ψv v) :=
  RankinSelbergTheory.isIrreducibleGeneric_of_generic (F.2 v h).1 (CuspFormLocalComponents₂.psi_good v).1 (CuspFormLocalComponents₂.psi_good v).2 (F.2 v h).2.1
theorem loc_ex {D : Dat k n} (F : LF D) (hn : 0 < n) {ξ} (hξ : Pure (LocalWhittakerSpaces D.φ) ξ) {X : ∀ v : AutomorphicTensorProduct.Pl k, GLv (Fin (n + 1)) v → ℂ}
    (hX : ∀ v (h : v ∉ D.S), X v = ξ ⟨v, h⟩) {π : Cusp k (Fin n)} (u : π.Unitary) {W'} (hW : Adm false π W') :
    ∃ P Pd ε, D.φ.LE π P Pd ε ∧ ∃ e e' T x, Loc D X π W' P Pd ε e e' T x := by
  have G := fun v : AutomorphicTensorProduct.Pl k => CuspFormLocalComponents₂.psi_good v
  have fe := RankinSelbergTheory.Main.facEx k n π true hn u
  have gπ := fun v => (fe.1 v).1
  have wπ : ∀ v, Generic (π.loc v) (ψv v) := fun v => by rw [localAdditiveCharacter_eq]; simpa [ψb] using (fe.1 v).2.2
  have cπ : ∀ v, 0 < dm (localComponentClass π v) ∧ IsGenericClass (ψv v) (localComponentClass π v) := fun v =>
    ⟨by rw [CuspFormLocalComponents₂.rank_localComponent]; exact hn, (generic_class_iff_generic (gπ v)).2 (wπ v)⟩
  choose! P Pd ε hP using fun v (a : Cl (ptV k v)) (h : 0 < dm a ∧ IsGenericClass (ψv v) a) => exists_classRankinSelbergData (G v) (cπ v).1 h.1 (cπ v).2 h.2
  have L : ∀ v ∉ D.S, HasPairLAndEpsilonFactors (rho D.φ v) (π.loc v) (ψv v) ((D.φ.D v).map (P v)).prod ((D.φ.D v).map (Pd v)).prod
      fun s => ((D.φ.D v).map fun a => ε v a s).prod := fun v h => by
    obtain ⟨g, w, sp, -⟩ := F.2 v h
    obtain ⟨Q, Qd, η, q⟩ := exists_classRankinSelbergData (G v) (a := cl (rho D.φ v)) (by rw [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g]; simp) (cπ v).1 ((generic_class_iff_generic g).2 w) (cπ v).2
    obtain ⟨rfl, rfl, rfl⟩ := GL2ConverseAnalysis.gammaData_irreducible_product (G v) (D.φ.gen v h).1 (D.loc v h).1 sp (fun a m => hP v a ((D.φ.gen v h).1 a m)) q
    exact q.any g (gπ v)
  have gw := generic_whittaker_rho_outside F
  have gw' : ∀ v, RankinSelbergTheory.IsIrreducibleGeneric₂ (π.loc v) (ψv v) := fun v => RankinSelbergTheory.isIrreducibleGeneric_of_generic (gπ v) (G v).1 (G v).2 (wπ v)
  have wh := mem_whittakerModel_outside F hξ hX
  have hW' : ∀ v, W' v ∈ Wh (π.loc v) (ψv v)⁻¹ := fun v => by rw [localAdditiveCharacter_eq]; simpa [ψb] using hW.1 v
  have lt : ∀ v ∉ D.S, LEpsilonFactorsOfLt (rho D.φ v) (π.loc v) (ψv v) ((D.φ.D v).map (P v)).prod ((D.φ.D v).map (Pd v)).prod
      fun s => ((D.φ.D v).map fun a => ε v a s).prod := fun v h => RankinSelbergTheory.C4.le_lt (Nat.lt_succ_self n) (L v h)
  choose! e e' q1 q2 q3 using fun v (h : v ∉ D.S) => RankinSelbergTheory.feJ (gw v h) (Nat.lt_succ_self n) (lt v h) (wh v h) (hW' v)
  simp only [weylElement_succ_eq_one, SymplecticTransfer.rightTranslate_one₃, show n + 1 - n - 1 = 0 by omega, show n + 1 - 1 = n by omega] at q2 q3
  obtain ⟨b, hb⟩ := D.φ.unr
  obtain ⟨β, hβ⟩ := RankinSelbergTheory.C4.ae_hecke π
  obtain ⟨Cb, cb⟩ := RankinSelbergTheory.HeckeEigenvalueBound.crude_holds₂ k n π u
  have gd : ∀ᶠ v in cofinite, v ∉ D.S ∧ ∃ α, SymplecticTransfer.IsCasselmanShalika (ψv v) α (X v) ∧ SymplecticTransfer.IsCasselmanShalika (ψv v)⁻¹ (β v) (W' v) ∧ SymplecticTransfer.Unram v (ψv v) ∧
      HeckeM (rho D.φ v) α ∧ HeckeM (π.loc v) (β v) ∧
      (∀ i j, ‖α i * β v j‖ ≤ SymplecticTransfer.qv v ^ (b + Cb)) ∧ (∀ i j, ‖α⁻¹ i * (β v)⁻¹ j‖ ≤ SymplecticTransfer.qv v ^ (b + Cb)) ∧
      ((D.φ.D v).map (P v)).prod = RankinSelbergTheory.rankinSelbergEulerPolynomial α (β v) ∧ ((D.φ.D v).map (Pd v)).prod = RankinSelbergTheory.rankinSelbergEulerPolynomial α⁻¹ (β v)⁻¹ ∧
      (∀ s, ((D.φ.D v).map fun a => ε v a s).prod = 1) ∧ centralCharacterNegOne (π.loc v) = 1 := by
    have s : ∀ᶠ v in cofinite, ∀ h : v ∉ D.S, SymplecticTransfer.IsNormalizedSphericalGL (ξ ⟨v, h⟩) := by
      refine eventually_cofinite.2 (((eventually_cofinite.1 hξ.2).image Subtype.val).subset fun v hv => ?_)
      push Not at hv; obtain ⟨h, n⟩ := hv; exact ⟨⟨v, h⟩, n, rfl⟩
    filter_upwards [hb, s, D.S.eventually_cofinite_notMem, RankinSelbergTheory.psi_unr k, hβ, hW.2] with v a s h c d f
    refine ⟨h, ?_⟩
    obtain ⟨g, w, -⟩ := F.2 v h
    have s' : SymplecticTransfer.IsNormalizedSphericalGL (X v) := by rw [hX v h]; exact s h
    have hK : ∀ k₀ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (n + 1)), ∀ g, X v (g * k₀) = X v g := fun k₀ hk g => congrFun (s'.2 k₀ hk) g
    obtain ⟨Λ, S⟩ := gw v h
    obtain ⟨y, e⟩ := S.wh.1 (wh v h)
    obtain ⟨α, hα⟩ := RankinSelbergTheory.hecke_ex g ⟨y, fun z => by simpa [e, z, LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf] using s'.1, fun k₀ hk =>
      sub_eq_zero.1 (RankinSelbergTheory.eq_zero_of_whittakerFunctional_eq_zero S fun x => by
        have := hK k₀ hk x
        simp only [e, LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf, map_mul, Module.End.mul_apply] at this
        rw [map_sub, map_sub, this, sub_self])⟩
    obtain ⟨r1, r2, r3⟩ := RankinSelbergTheory.le_unr (Nat.succ_pos n) hn g (gπ v) hα d (G v).1 (G v).2 w (wπ v) (L v h)
    have cπ' := cb v _ d
    have sb := fun i => sat_bd F h hα a i
    have mm : ∀ {x y : ℂ}, ‖x‖ ≤ SymplecticTransfer.qv v ^ b → ‖y‖ ≤ SymplecticTransfer.qv v ^ Cb → ‖x * y‖ ≤ SymplecticTransfer.qv v ^ (b + Cb) := fun {x y} p q => by
      rw [norm_mul, Real.rpow_add (SymplecticTransfer.residueCard_pos₃ v)]; exact mul_le_mul p q (norm_nonneg _) ((norm_nonneg _).trans p)
    exact ⟨α, RankinSelbergTheory.cs_of_fix ⟨Λ, S⟩ hα c (wh v h) s'.1 hK,
      RankinSelbergTheory.cs_of_fix (gw' v).inv d (RankinSelbergTheory.unram_inv c) (hW' v) f.1 f.2, c, hα, d,
      fun i j => mm (sb i).1 (cπ' j).1, fun i j => mm (sb i).2 (cπ' j).2, r1, r2, congrFun (r3 c), RankinSelbergTheory.sgn_sph (gπ v) d.1⟩
  have fin := eventually_cofinite.1 gd
  let T := fin.toFinset \ D.S
  have good : ∀ v ∉ D.S, v ∉ T → ∃ α, SymplecticTransfer.IsCasselmanShalika (ψv v) α (X v) ∧ SymplecticTransfer.IsCasselmanShalika (ψv v)⁻¹ (β v) (W' v) ∧ SymplecticTransfer.Unram v (ψv v) ∧
      HeckeM (rho D.φ v) α ∧ HeckeM (π.loc v) (β v) ∧
      (∀ i j, ‖α i * β v j‖ ≤ SymplecticTransfer.qv v ^ (b + Cb)) ∧ (∀ i j, ‖α⁻¹ i * (β v)⁻¹ j‖ ≤ SymplecticTransfer.qv v ^ (b + Cb)) ∧
      ((D.φ.D v).map (P v)).prod = RankinSelbergTheory.rankinSelbergEulerPolynomial α (β v) ∧ ((D.φ.D v).map (Pd v)).prod = RankinSelbergTheory.rankinSelbergEulerPolynomial α⁻¹ (β v)⁻¹ ∧
      (∀ s, ((D.φ.D v).map fun a => ε v a s).prod = 1) ∧ centralCharacterNegOne (π.loc v) = 1 := fun v h t => by
    by_contra c
    exact t (Finset.mem_sdiff.2 ⟨fin.mem_toFinset.2 fun z => c z.2, h⟩)
  have hq : ∀ (Q : ∀ v, Cl (ptV k v) → ℂ[X]) v s, evq v ((D.φ.D v).map (Q v)).prod s = mq D Q v s := fun Q v s => GL2ConverseAnalysis.evq_multiset_prod₂ _ _ _
  have gv : ∀ v (h : v ∉ D.S), v ∉ T → ∀ s : ℂ, b + Cb < s.re →
      PsiJ (ψv v) 0 (X v) (W' v) s * evq v ((D.φ.D v).map (P v)).prod s = 1 ∧ evq v ((D.φ.D v).map (P v)).prod s ≠ 0 ∧
      PsiJ (ψv v) 0 (tilde (X v)) (tilde (W' v)) s * evq v ((D.φ.D v).map (Pd v)).prod s = 1 ∧
      evq v ((D.φ.D v).map (Pd v)).prod s ≠ 0 := fun v h t s hs => by
    obtain ⟨α, c1, c2, c, hα, hβ', b1, b2, p1, p2, -, -⟩ := good v h t
    have l := Real.rpow_lt_rpow_of_exponent_lt (SymplecticTransfer.one_lt_residueCard₇ v) hs
    have i := RankinSelbergTheory.hecke_ne hα
    have i' := RankinSelbergTheory.hecke_ne hβ'
    have n1 : evq v ((D.φ.D v).map (P v)).prod s ≠ 0 := by
      rw [p1, evq, RankinSelbergTheory.rankinSelbergEulerPolynomial_eval]; exact eul_ne fun i j => (b1 i j).trans_lt l
    have n2 : evq v ((D.φ.D v).map (Pd v)).prod s ≠ 0 := by
      rw [p2, evq, RankinSelbergTheory.rankinSelbergEulerPolynomial_eval]; exact eul_ne fun i j => (b2 i j).trans_lt l
    refine ⟨?_, n1, ?_, n2⟩
    · rw [RankinSelbergTheory.psiJ_eq_inv_eulerFactor (RankinSelbergTheory.selfDualVolume_of_unramified c) c c1 c2 (Nat.lt_succ_self n) i i' fun i j => (b1 i j).trans_lt l]
      rw [p1, evq, RankinSelbergTheory.rankinSelbergEulerPolynomial_eval] at n1 ⊢; exact inv_mul_cancel₀ n1
    · rw [RankinSelbergTheory.psiJ_eq_inv_eulerFactor (RankinSelbergTheory.selfDualVolume_of_unramified c) (RankinSelbergTheory.unram_inv c) (RankinSelbergTheory.cs_tilde c1 i) (RankinSelbergTheory.cs_tilde c2 i') (Nat.lt_succ_self n)
        (fun a => inv_ne_zero (i a)) (fun a => inv_ne_zero (i' a)) fun i j => (b2 i j).trans_lt l]
      rw [p2, evq, RankinSelbergTheory.rankinSelbergEulerPolynomial_eval] at n2 ⊢; exact inv_mul_cancel₀ n2
  have hT : ∀ v ∈ T, v ∉ D.S := fun v h => (Finset.mem_sdiff.1 h).2
  have ev : ∀ᶠ s in lR, ∀ v (h : v ∈ T), evq v ((D.φ.D v).map (P v)).prod s ≠ 0 ∧ evq v ((D.φ.D v).map (Pd v)).prod s ≠ 0 ∧
      e v s = PsiJ (ψv v) 0 (X v) (W' v) s * evq v ((D.φ.D v).map (P v)).prod s ∧
      e' v s = PsiJ (ψv v) 0 (tilde (X v)) (tilde (W' v)) s * evq v ((D.φ.D v).map (Pd v)).prod s := by
    refine (eventually_all_finset T).2 fun v h => ?_
    have z := RankinSelbergTheory.C4.le_zero (L v (hT v h))
    filter_upwards [LocalHarmonicAnalysis.MirabolicRankinSelberg.poly_ev (v := v) (P := ((D.φ.D v).map (P v)).prod) (fun e => by simpa [e] using z.1),
      LocalHarmonicAnalysis.MirabolicRankinSelberg.poly_ev (v := v) (P := ((D.φ.D v).map (Pd v)).prod) (fun e => by simpa [e] using z.2),
      (LocalHarmonicAnalysis.MirabolicRankinSelberg.quot_iff.1 (q1 v (hT v h))).2, (LocalHarmonicAnalysis.MirabolicRankinSelberg.quot_iff.1 (q2 v (hT v h))).2] with s a1 a2 a3 a4
    exact ⟨a1, a2, a3, a4⟩
  obtain ⟨x₀, hx₀⟩ := LocalHarmonicAnalysis.MirabolicRankinSelberg.ev_lR.1 ev
  have on : ∀ v (h : v ∉ D.S), v ∉ T → e v = 1 ∧ e' v = 1 := fun v h t => by
    refine ⟨RankinSelbergTheory.C4.ext_lR (RankinSelbergTheory.quot_ent (q1 v h)).1 (differentiable_const 1) ?_,
      RankinSelbergTheory.C4.ext_lR (RankinSelbergTheory.quot_ent (q2 v h)).1 (differentiable_const 1) ?_⟩
    · filter_upwards [LocalHarmonicAnalysis.MirabolicRankinSelberg.ev_lR.2 ⟨b + Cb, fun _ h => h⟩, (LocalHarmonicAnalysis.MirabolicRankinSelberg.quot_iff.1 (q1 v h)).2] with s a c
      rw [c]; exact (gv v h t s a).1
    · filter_upwards [LocalHarmonicAnalysis.MirabolicRankinSelberg.ev_lR.2 ⟨b + Cb, fun _ h => h⟩, (LocalHarmonicAnalysis.MirabolicRankinSelberg.quot_iff.1 (q2 v h)).2] with s a c
      rw [c]; exact (gv v h t s a).2.2.1
  refine ⟨P, Pd, ε, fun v h a m => IsClassRankinSelbergData.any (gπ v) (out_good ((D.φ.gen v h).1 a m).1).1
    (by rw [LocalHarmonicAnalysis.LinkedSegments.cl_out]; exact hP v a ((D.φ.gen v h).1 a m)), e, e', T, max x₀ (b + Cb),
    Finset.disjoint_sdiff, fun v h => ⟨(RankinSelbergTheory.quot_ent (q1 v h)).1, (RankinSelbergTheory.quot_ent (q1 v h)).2,
      (RankinSelbergTheory.quot_ent (q2 v h)).1, (RankinSelbergTheory.quot_ent (q2 v h)).2⟩, fun v h s => q3 v h s, fun v h t => ?_, fun s hs v h => ?_⟩
  · obtain ⟨α, -, -, -, -, -, -, -, -, -, f1, f2⟩ := good v h t
    exact ⟨(on v h t).1, (on v h t).2, f1, f2⟩
  · have s1 := (le_max_left _ _).trans_lt hs
    have s2 := (le_max_right _ _).trans_lt hs
    rw [← localAdditiveCharacter_eq, ← hq, ← hq]
    by_cases t : v ∈ T
    · obtain ⟨a1, a2, a3, a4⟩ := hx₀ s s1 v t
      exact ⟨a1, a2, by rw [a3]; field_simp, by rw [a4]; field_simp⟩
    · obtain ⟨a1, a2, a3, a4⟩ := gv v h t s s2
      rw [(on v h t).1, (on v h t).2]
      simp only [Pi.one_apply, mul_one]
      exact ⟨a2, a4, eq_inv_of_mul_eq_one_left a1, eq_inv_of_mul_eq_one_left a3⟩
end CyclicBaseChange.C.CogdellPiatetskiShapiroConverse.Eu

end
end
section
open NumberField Matrix MeasureTheory Filter Topology Complex
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.C.CogdellPiatetskiShapiroConverse.Eu
open UnitaryConverseTheorem UnitaryConverseTheorem.Cp UnitaryConverseTheorem.Cp.Eu
open AutomorphicRepresentationsGL hiding WBC
open RankinSelbergTheory RankinSelbergTheory.LocalIntegrandEulerProduct RankinSelbergTheory.C4
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv Rp)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular)
open SymplecticTransfer (IntegralGLSubgroup UniT supA)
open BaseChangeAndInduction.GL2ConverseAnalysis (PolyBoundedInVerticalStrips)
open CharactersWithLocalConditions (Fld)
variable {k : Fld} [NumberField k] {n : ℕ} {D : Dat k n}
def LocalWhittakerFamily (L : D.L) (b : Bool) (ξ : ∀ v : SymplecticTransfer.Pf k D.S, GLv (Fin (n + 1)) v.1 → ℂ) (v : AutomorphicTensorProduct.Pl k) : GLv (Fin (n + 1)) v → ℂ :=
  if h : v ∈ D.S then (L v).w b else ξ ⟨v, h⟩
theorem localWhittakerFamily_of_mem (L : D.L) (b ξ) {v} (h : v ∈ D.S) : LocalWhittakerFamily L b ξ v = (L v).w b := dif_pos h
theorem localWhittakerFamily_of_not_mem (L : D.L) (b ξ) {v} (h : v ∉ D.S) : LocalWhittakerFamily L b ξ v = ξ ⟨v, h⟩ := dif_neg h
end CyclicBaseChange.C.CogdellPiatetskiShapiroConverse.Eu

end
end
section
open NumberField Matrix MeasureTheory Filter Topology Complex
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.C.CogdellPiatetskiShapiroConverse.Eu
open UnitaryConverseTheorem UnitaryConverseTheorem.Cp UnitaryConverseTheorem.Cp.Eu
open AutomorphicRepresentationsGL hiding WBC
open RankinSelbergTheory RankinSelbergTheory.LocalIntegrandEulerProduct RankinSelbergTheory.C4
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv Rp)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular)
open SymplecticTransfer (IntegralGLSubgroup UniT supA)
open BaseChangeAndInduction.GL2ConverseAnalysis (PolyBoundedInVerticalStrips)
open CharactersWithLocalConditions (Fld)
variable {k : Fld} [NumberField k] {n : ℕ} {D : Dat k n} (L : D.L) {ξ : ∀ v : SymplecticTransfer.Pf k D.S, GLv (Fin (n + 1)) v.1 → ℂ}
theorem localWhittakerFamily_ae_spherical (hξ : Pure (LocalWhittakerSpaces D.φ) ξ) (b) : AeS (LocalWhittakerFamily L b ξ) := by
  have s : ∀ᶠ v in cofinite, ∀ h : v ∉ D.S, SymplecticTransfer.IsNormalizedSphericalGL (ξ ⟨v, h⟩) := by
    refine eventually_cofinite.2 (((eventually_cofinite.1 hξ.2).image Subtype.val).subset fun v hv => ?_)
    push Not at hv; obtain ⟨h, n⟩ := hv; exact ⟨⟨v, h⟩, n, rfl⟩
  filter_upwards [s, D.S.eventually_cofinite_notMem] with v a h
  rw [localWhittakerFamily_of_not_mem L b ξ h]
  exact ⟨(a h).1, fun k hk g => congrFun ((a h).2 k hk) g⟩
theorem globalWhittakerTensor_pure (hξ : Pure (LocalWhittakerSpaces D.φ) ξ) (b W) : GlobalWhittakerTensor L b W (productOutside ξ) = pW W (LocalWhittakerFamily L b ξ) := funext fun g => by
  have fin := finite_mulSupport_cp_of_aeS (localWhittakerFamily_ae_spherical L hξ b) g.2
  have e1 : ∏ᶠ v, LocalWhittakerFamily L b ξ v (cp v g.2) = (∏ u ∈ D.S, LocalWhittakerFamily L b ξ u (cp u g.2)) * ∏ v ∈ (fin.toFinset ∪ D.S) \ D.S, LocalWhittakerFamily L b ξ v (cp v g.2) := by
    rw [finprod_eq_prod_of_mulSupport_subset (s := fin.toFinset ∪ D.S) _ (fun v hv => Finset.mem_coe.2 (Finset.mem_union_left _ (fin.mem_toFinset.2 hv))), mul_comm,
      Finset.prod_sdiff Finset.subset_union_right]
  have e2 : productOutside ξ g.2 = ∏ v ∈ (fin.toFinset ∪ D.S) \ D.S, LocalWhittakerFamily L b ξ v (cp v g.2) := by
    rw [← BaseChangeAndInduction.Ai.fpS (S := D.S) (fun v => LocalWhittakerFamily L b ξ v (cp v g.2)) _ fun v h1 h2 => by_contra fun c => h1 (by simp [fin.mem_toFinset.2 c])]
    exact finprod_congr fun v => by rw [localWhittakerFamily_of_not_mem L b ξ v.2]
  rw [GlobalWhittakerTensor, pW, e1, e2, mul_assoc, mul_comm (∏ v ∈ (fin.toFinset ∪ D.S) \ D.S, _)]
  congr 2
  exact Finset.prod_congr rfl fun u h => by rw [localWhittakerFamily_of_mem L b ξ h]
variable {π : Cusp k (Fin n)} {W' : ∀ v : RankinSelbergTheory.Pl k, GLv (Fin n) v → ℂ}
theorem fam_localWhittakerFamily (F : LF D) (hn : 0 < n) (hξ : Pure (LocalWhittakerSpaces D.φ) ξ) (u : π.Unitary) (hW : Adm false π W') (b) :
    Fam (fun v => psi v) (LocalWhittakerFamily L b ξ) W' := by
  have wX : ∀ v (h : v ∉ D.S), LocalWhittakerFamily L b ξ v ∈ Wh (rho D.φ v) (psi v) := fun v h => by
    rw [← localAdditiveCharacter_eq]; exact mem_whittakerModel_outside F hξ (fun v h => localWhittakerFamily_of_not_mem L b ξ h) v h
  refine ⟨fun v => ?_, fun v => (genericWhittaker_loc_of_unitary hn u v).cont (mem_Wh_of_adm hW v), fun v u' hu g => ?_, fun v u' hu g => whittaker_unipotent_mul₅ (mem_Wh_of_adm hW v) hu g,
    localWhittakerFamily_ae_spherical L hξ b, hW.2⟩
  · by_cases h : v ∈ D.S
    · rw [localWhittakerFamily_of_mem L b ξ h]; exact (SymplecticTransfer.FSmooth.isLocallyConstant ((L v).sm b)).continuous
    · exact (localAdditiveCharacter_eq v ▸ generic_whittaker_rho_outside F v h : IsIrreducibleGeneric₂ (rho D.φ v) (psi v)).cont (wX v h)
  · by_cases h : v ∈ D.S
    · rw [localWhittakerFamily_of_mem L b ξ h]; exact (L v).wh b u' hu g
    · exact whittaker_unipotent_mul₅ (wX v h) hu g
theorem fam_tilde_localWhittakerFamily (F : LF D) (hn : 0 < n) (hξ : Pure (LocalWhittakerSpaces D.φ) ξ) (u : π.Unitary) (hW : Adm false π W') (b) :
    Fam (fun v => (psi v)⁻¹) (fun v => tilde (LocalWhittakerFamily L b ξ v)) fun v => tilde (W' v) := by
  have H := fam_localWhittakerFamily L F hn hξ u hW b
  exact ⟨fun v => tilde_cont (H.cA v), fun v => tilde_cont (H.cB v),
    fun v u hu g => tilde_N (fun u hu g => by simpa using H.nA v u hu g) u hu g,
    fun v u hu g => by simpa using tilde_N (H.nB v) u hu g, aeS_tilde H.aA, aeS_tilde H.aB⟩
end CyclicBaseChange.C.CogdellPiatetskiShapiroConverse.Eu

end
end
section
open NumberField Matrix MeasureTheory Filter Topology Complex
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.C.CogdellPiatetskiShapiroConverse.Eu
open UnitaryConverseTheorem UnitaryConverseTheorem.Cp UnitaryConverseTheorem.Cp.Eu
open AutomorphicRepresentationsGL hiding WBC
open RankinSelbergTheory RankinSelbergTheory.LocalIntegrandEulerProduct RankinSelbergTheory.C4
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv Rp)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular)
open SymplecticTransfer (IntegralGLSubgroup UniT supA)
open BaseChangeAndInduction.GL2ConverseAnalysis (PolyBoundedInVerticalStrips)
open CharactersWithLocalConditions (Fld)
variable {k : Fld} [NumberField k] {n : ℕ} {D : Dat k n} (L : D.L) {ξ : ∀ v : SymplecticTransfer.Pf k D.S, GLv (Fin (n + 1)) v.1 → ℂ}
  {π : Cusp k (Fin n)} {W' : ∀ v : RankinSelbergTheory.Pl k, GLv (Fin n) v → ℂ} {w : ArchimedeanGL₃ k n → ℂ}
def GW' (D : Dat k n) (L : D.L) : Prop :=
  ∀ W ∈ D.𝒲, ∀ ξ ∈ Pif (LocalWhittakerSpaces D.φ), ∀ b, IsGaugeBounded true (GlobalWhittakerTensor L b W ξ) ∧ IsGaugeBounded false (dualWhittaker₃ (GlobalWhittakerTensor L b W ξ))
theorem both (F : LF D) (hU : UnitaryConverseTheorem.Cp.Unfolding₂) (hG : GW' D L) (hn : 0 < n) {μ : Measure (G k n)} {DN ν c} (hμ : μ.IsHaarMeasure)
    (hDN : IsRationalFundamentalDomain 0 μ DN) (E : IsEulerConstant μ DN ν c) {W} (hW : W ∈ D.𝒲) (hξ : Pure (LocalWhittakerSpaces D.φ) ξ) (u : π.Unitary) (cw : Continuous w)
    (hF : Fac false π w) (hA : Adm false π W') (h0 : ∃ g, pW w W' g ≠ 0) : ∃ x₁ : ℝ, ∀ s : ℂ, x₁ < s.re →
      (∀ p, HasProd (fun v => PsiJ (psi v) 0 (LocalWhittakerFamily L true ξ v) (W' v) s) p →
        ∫ h in DN, GlobalWhittakerTensor L true W (productOutside ξ) (em n.le_succ h) * pW w W' h * ((ad h : ℝ) : ℂ) ^ (s - 1 / 2) ∂μ =
          c * (∫ x, W (archimedeanEmbedding n.le_succ x) * w x * ((adI x : ℝ) : ℂ) ^ (s - 1 / 2) ∂ν) * p) ∧
      (∀ p, HasProd (fun v => PsiJ (psi v) 0 (tilde (LocalWhittakerFamily L false ξ v)) (tilde (W' v)) s) p →
        ∫ h in DN, dualWhittaker₃ (GlobalWhittakerTensor L false W (productOutside ξ)) (em n.le_succ h) * dualWhittaker₃ (pW w W') h * ((ad h : ℝ) : ℂ) ^ (s - 1 / 2) ∂μ =
          c * (∫ x, TotallyRealFunctoriality.dualWhittakerArchimedean W (archimedeanEmbedding n.le_succ x) * TotallyRealFunctoriality.dualWhittakerArchimedean w x * ((adI x : ℝ) : ℂ) ^ (s - 1 / 2) ∂ν) * p) := by
  have mem : productOutside ξ ∈ Pif (LocalWhittakerSpaces D.φ) := Submodule.subset_span ⟨ξ, hξ, rfl⟩
  obtain ⟨x1, i1⟩ := int_of hU hn (hG W hW _ mem true).1 hμ hDN
  obtain ⟨x2, i2⟩ := int_of hU hn (hG W hW _ mem false).2 hμ hDN
  obtain ⟨cP, B, hB⟩ := continuous_and_bounded_pureTensorWhittaker hF hA
  obtain ⟨g₀, h₀⟩ := h0
  have nw := wN hF hA h₀
  have f := D.fam
  refine ⟨max x1 x2, fun s hs => ⟨fun p hp => ?_, fun p hp => ?_⟩⟩
  · refine side (fam_localWhittakerFamily L F hn hξ u hA true) E (a := fun x => W (archimedeanEmbedding n.le_succ x)) (b := w) (fun h => ?_) (fun h => rfl)
      ((f.cont W hW).comp continuous_archimedeanEmbedding₄) cw (fun u hu g => ?_) s (i1 _ cP ⟨B, hB⟩ s ((le_max_left _ _).trans_lt hs)) hp
    · rw [globalWhittakerTensor_pure L hξ, pW, RankinSelbergTheory.RootExchange₂.fst_em]
      congr 1
      exact finprod_congr fun v => by rw [RankinSelbergTheory.RootExchange₂.cp_em_eq_emb]
    · rw [archimedeanEmbedding_mul₃, f.wh W hW _ (archimedeanEmbedding_unipotent _ hu), cb_emI_eq, nw u hu]
      linear_combination (W (archimedeanEmbedding n.le_succ g) * w g) * archimedeanCharacter_true_mul_false u
  · refine side (fam_tilde_localWhittakerFamily L F hn hξ u hA false) E (a := fun x => TotallyRealFunctoriality.dualWhittakerArchimedean W (archimedeanEmbedding n.le_succ x)) (b := TotallyRealFunctoriality.dualWhittakerArchimedean w) (fun h => ?_)
      (fun h => pW_Jg_mul_iT w W' h) ((f.cont W hW).comp (continuous_archimedeanDualInvolution.comp continuous_archimedeanEmbedding₄)) (cw.comp continuous_archimedeanDualInvolution) (fun u hu g => ?_) s
      (i2 _ (cP.comp (continuous_const.mul RankinSelbergTheory.continuous_adelicInvTranspose)) ⟨B, fun h => hB _⟩ s ((le_max_right _ _).trans_lt hs)) hp
    · rw [globalWhittakerTensor_pure L hξ]
      refine (pW_Jg_mul_iT W (LocalWhittakerFamily L false ξ) (em n.le_succ h)).trans ?_
      rw [RankinSelbergTheory.RootExchange₂.fst_em]
      congr 1
      exact finprod_congr fun v => by rw [RankinSelbergTheory.RootExchange₂.cp_em_eq_emb]
    · show W (tI (archimedeanEmbedding n.le_succ (u * g))) * w (tI (u * g)) = W (tI (archimedeanEmbedding n.le_succ g)) * w (tI g)
      have c1 := archimedeanCharacter_true_mul_false (adelicOuterInvolution ((archimedeanEmbedding (K := k) n.le_succ u, 1) : G k (n + 1))).1
      rw [cb_false_starA_eq_cb_true (archimedeanEmbedding_unipotent _ hu), cb_emI_eq] at c1
      rw [archimedeanEmbedding_mul₃, tI_mul₂, tI_mul₂, f.wh W hW _ (star_archimedean_unipotent (archimedeanEmbedding_unipotent _ hu)), nw _ (star_archimedean_unipotent hu), cb_false_starA_eq_cb_true hu]
      linear_combination (W (tI (archimedeanEmbedding n.le_succ g)) * w (tI g)) * c1
theorem zero_case {C : ℂ} {μ : Measure (G k n)} {DN} {W} (h0 : ¬ ∃ g, pW w W' g ≠ 0) :
    ∃ (I : ℂ → ℂ) (x₁ : ℝ), Differentiable ℂ I ∧ Poly I ∧ ∀ s : ℂ, x₁ < s.re →
      I s = ∫ h in DN, GlobalWhittakerTensor L true W (productOutside ξ) (em n.le_succ h) * pW w W' h * ((ad h : ℝ) : ℂ) ^ (s - 1 / 2) ∂μ ∧
      I (1 - s) = C * ∫ h in DN, dualWhittaker₃ (GlobalWhittakerTensor L false W (productOutside ξ)) (em n.le_succ h) * dualWhittaker₃ (pW w W') h * ((ad h : ℝ) : ℂ) ^ (s - 1 / 2) ∂μ := by
  have z : ∀ g, pW w W' g = 0 := fun g => by_contra fun e => h0 ⟨g, e⟩
  exact ⟨0, 0, differentiable_const 0, polynomialGrowth_zero, fun s _ => by simp [z, dualWhittaker₃]⟩
theorem van_case (F : LF D) (hU : UnitaryConverseTheorem.Cp.Unfolding₂) (hG : GW' D L) (hn : 0 < n) {C : ℂ} {μ : Measure (G k n)} {DN ν c} (hμ : μ.IsHaarMeasure)
    (hDN : IsRationalFundamentalDomain 0 μ DN) (E : IsEulerConstant μ DN ν c) {W} (hW : W ∈ D.𝒲) (hξ : Pure (LocalWhittakerSpaces D.φ) ξ) (u : π.Unitary) (cw : Continuous w)
    (hF : Fac false π w) (hA : Adm false π W') {u₀} (hu : u₀ ∈ D.S) (hv : ¬ ∃ l, (D.t u₀).In (π.loc u₀) l) :
    ∃ (I : ℂ → ℂ) (x₁ : ℝ), Differentiable ℂ I ∧ Poly I ∧ ∀ s : ℂ, x₁ < s.re →
      I s = ∫ h in DN, GlobalWhittakerTensor L true W (productOutside ξ) (em n.le_succ h) * pW w W' h * ((ad h : ℝ) : ℂ) ^ (s - 1 / 2) ∂μ ∧
      I (1 - s) = C * ∫ h in DN, dualWhittaker₃ (GlobalWhittakerTensor L false W (productOutside ξ)) (em n.le_succ h) * dualWhittaker₃ (pW w W') h * ((ad h : ℝ) : ℂ) ^ (s - 1 / 2) ∂μ := by
  by_cases h0 : ∃ g, pW w W' g ≠ 0
  swap
  · exact zero_case L h0
  obtain ⟨x₁, hx⟩ := both L F hU hG hn hμ hDN E hW hξ u cw hF hA h0
  have g := ((RankinSelbergTheory.Main.facEx k n π false hn u).1 u₀).1
  refine ⟨0, x₁, differentiable_const 0, polynomialGrowth_zero, fun s hs => ?_⟩
  have z := fun s => (L u₀).van (π.loc u₀) g hv (W' u₀) (mem_Wh_of_adm hA u₀) s
  have p1 : HasProd (fun v => PsiJ (psi v) 0 (LocalWhittakerFamily L true ξ v) (W' v) s) 0 := hasProd_zero_of_exists_eq_zero ⟨u₀, by
    rw [localWhittakerFamily_of_mem L true ξ hu]; exact (z s).1⟩
  have p2 : HasProd (fun v => PsiJ (psi v) 0 (tilde (LocalWhittakerFamily L false ξ v)) (tilde (W' v)) s) 0 := hasProd_zero_of_exists_eq_zero ⟨u₀, by
    rw [localWhittakerFamily_of_mem L false ξ hu]; exact (z s).2⟩
  rw [((hx s hs).1 0 p1), ((hx s hs).2 0 p2)]
  simp
end CyclicBaseChange.C.CogdellPiatetskiShapiroConverse.Eu

end
end
section
open NumberField Matrix MeasureTheory Filter Topology Complex
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.C.CogdellPiatetskiShapiroConverse.Eu
open UnitaryConverseTheorem UnitaryConverseTheorem.Cp UnitaryConverseTheorem.Cp.Eu
open AutomorphicRepresentationsGL hiding WBC
open RankinSelbergTheory RankinSelbergTheory.LocalIntegrandEulerProduct RankinSelbergTheory.C4
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv Rp)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular)
open SymplecticTransfer (IntegralGLSubgroup UniT supA)
open BaseChangeAndInduction.GL2ConverseAnalysis (PolyBoundedInVerticalStrips)
open CharactersWithLocalConditions (Fld)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : RankinSelbergTheory.Pl K}
variable {k : Fld} [NumberField k] {D : Dat k n}
def FunctionalEquationConstant₂ (D : Dat k n) : ℂ := D.nice.choose * ((∏ u ∈ D.S, (D.t u).χ (GeneralLinearGroup.scalar _ (-1)) ^ n) *
  ∏ u ∈ D.S, ((SymplecticTransfer.qv u : ℂ) ^ (1 / 2 : ℂ)) ^ D.f u)⁻¹
theorem cc_id {π : Cusp k (Fin n)} (hn : 0 < n) (u : π.Unitary) {l} (hl : TotallyRealFunctoriality.TwS D.S D.t π l) {T : Finset (AutomorphicTensorProduct.Pl k)} (dj : Disjoint D.S T)
    (h1 : ∀ v ∉ D.S, v ∉ T → centralCharacterNegOne (π.loc v) = 1) :
    FunctionalEquationConstant₂ D * (∏ᶠ v, centralCharacterNegOne (π.loc v)) ^ n * (∏ v ∈ T, centralCharacterNegOne (π.loc v) ^ n) * ∏ u ∈ D.S, ((SymplecticTransfer.qv u : ℂ) ^ (1 / 2 : ℂ)) ^ D.f u = D.nice.choose := by
  have fe := RankinSelbergTheory.Main.facEx k n π true hn u
  have gn : ∀ v, Generic (π.loc v) (psi v) := fun v => by simpa [ψb] using (fe.1 v).2.2
  have wt := fun v => LocalHarmonicAnalysis.WhittakerTypeLFactors.wt_good (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont v) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne v) (fe.1 v).1 (gn v)
  have hA : (∏ u ∈ D.S, (D.t u).χ (GeneralLinearGroup.scalar _ (-1)) ^ n) = ∏ u ∈ D.S, centralCharacterNegOne (π.loc u) ^ n :=
    Finset.prod_congr rfl fun u h => by rw [sgn_in (fe.1 u).1 (gn u) (hl.2 u h)]
  have hS : (∏ᶠ v, centralCharacterNegOne (π.loc v)) ^ n = (∏ u ∈ D.S, centralCharacterNegOne (π.loc u) ^ n) * ∏ v ∈ T, centralCharacterNegOne (π.loc v) ^ n := by
    rw [finprod_eq_prod_of_mulSupport_subset (s := D.S ∪ T) _ (fun v hv => by
      by_contra c
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, not_or] at c
      exact hv (h1 v c.1 c.2)), Finset.prod_union dj, mul_pow, Finset.prod_pow, Finset.prod_pow]
  have hB : (∏ v ∈ T, centralCharacterNegOne (π.loc v) ^ n) * ∏ v ∈ T, centralCharacterNegOne (π.loc v) ^ n = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun v _ => by rw [← mul_pow, LocalHarmonicAnalysis.RankinSelbergGammaFactors.X.sgn_sq (wt v), one_pow]
  have A0 : (∏ u ∈ D.S, centralCharacterNegOne (π.loc u) ^ n) ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (LocalHarmonicAnalysis.MirabolicRankinSelberg.sgn_ne (fe.1 v).1)
  have Q0 : (∏ u ∈ D.S, ((SymplecticTransfer.qv u : ℂ) ^ (1 / 2 : ℂ)) ^ D.f u) ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => zpow_ne_zero _ (by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => LocalHarmonicAnalysis.MirabolicRankinSelberg.qc0 h.1)
  rw [FunctionalEquationConstant₂, hA, hS]
  generalize (∏ u ∈ D.S, centralCharacterNegOne (π.loc u) ^ n) = A at *
  generalize (∏ u ∈ D.S, ((SymplecticTransfer.qv u : ℂ) ^ (1 / 2 : ℂ)) ^ D.f u) = Q at *
  generalize (∏ v ∈ T, centralCharacterNegOne (π.loc v) ^ n) = B at *
  have e : D.nice.choose * (A * Q)⁻¹ * (A * B) * B * Q = D.nice.choose * (B * B) * ((A * Q)⁻¹ * (A * Q)) := by ring
  rw [e, hB, inv_mul_cancel₀ (mul_ne_zero A0 Q0)]; ring
end CyclicBaseChange.C.CogdellPiatetskiShapiroConverse.Eu

end
end
section
open NumberField Matrix MeasureTheory Filter Topology Complex
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.C.CogdellPiatetskiShapiroConverse.Eu
open UnitaryConverseTheorem UnitaryConverseTheorem.Cp UnitaryConverseTheorem.Cp.Eu
open AutomorphicRepresentationsGL hiding WBC
open RankinSelbergTheory RankinSelbergTheory.LocalIntegrandEulerProduct RankinSelbergTheory.C4
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv Rp)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular)
open SymplecticTransfer (IntegralGLSubgroup UniT supA)
open BaseChangeAndInduction.GL2ConverseAnalysis (PolyBoundedInVerticalStrips)
open CharactersWithLocalConditions (Fld)
variable {k : Fld} [NumberField k] {n : ℕ} {D : Dat k n} (L : D.L) {ξ : ∀ v : SymplecticTransfer.Pf k D.S, GLv (Fin (n + 1)) v.1 → ℂ}
  {π : Cusp k (Fin n)} {W' : ∀ v : RankinSelbergTheory.Pl k, GLv (Fin n) v → ℂ} {w : ArchimedeanGL₃ k n → ℂ}
theorem functional_equation_factor_identity {c c₀ C Sg Sb Qh Gs Es Ed1 Te T' Ss S' Ls Ep A B : ℂ} (hE : Es * B = c₀ * Ls * A * Ep * Ed1)
    (hT : T' = Sb * Ep * Te) (hS : S' = Qh * Ls * Ss) (hC : C * Sg * Sb * Qh = c₀) :
    c * Gs * (Es * Te * Ss) * B = C * (c * (Sg * Gs) * (Ed1 * T' * S')) * A := by
  subst hT hS hC
  linear_combination (c * Gs * Te * Ss) * hE
theorem dif_of {f : ℂ → ℂ} (h : ∀ α, PolyBoundedInVerticalStrips α f) : Differentiable ℂ f := fun s =>
  (h (s.re - 1)).1.differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds (by simp))
theorem poly_of_forall_hb {f : ℂ → ℂ} (h : ∀ α, PolyBoundedInVerticalStrips α f) : Poly f := fun a b => (h (a - 1)).2 a b (by linarith)
theorem tw_case (F : LF D) (hU : UnitaryConverseTheorem.Cp.Unfolding₂) (hG : GW' D L) (hn : 0 < n) {μ : Measure (G k n)} {DN ν c} (hμ : μ.IsHaarMeasure)
    (hDN : IsRationalFundamentalDomain 0 μ DN) (E : IsEulerConstant μ DN ν c) {W} (hW : W ∈ D.𝒲) (hξ : Pure (LocalWhittakerSpaces D.φ) ξ) (u : π.Unitary) (cw : Continuous w)
    (hF : Fac false π w) (hA : Adm false π W') {l} (hl : TotallyRealFunctoriality.TwS D.S D.t π l) {E' Ed a b Gf : ℂ → ℂ} {xG Tb : ℝ}
    (dG : Differentiable ℂ Gf)
    (hGs : ∀ s : ℂ, xG < s.re → Gf s = ArchimedeanWhittakerTheory.R.PsI ν W w s * a s ∧ Gf (1 - s) = ArchimedeanWhittakerTheory.R.DualZetaIntegral₃ ν W w s * b (1 - s))
    (hTb : ∀ s : ℂ, Tb ≤ |s.im| → a s ≠ 0 ∧ b s ≠ 0)
    (hP : ∀ p q : ℝ, ∃ (C : ℝ) (N : ℕ), ∀ s : ℂ, p ≤ s.re → s.re ≤ q → Tb ≤ |s.im| → ‖Gf s / a s‖ ≤ C * (1 + |s.im|) ^ N)
    (ab : IAb a b) (hLe : CyclicBaseChange.C.OrderLeInCriticalStrip a E') (dE : Differentiable ℂ E') (pE : Poly E') (dEd : Differentiable ℂ Ed) (pEd : Poly Ed)
    (H : ∀ P Pd ε, D.φ.LE π P Pd ε → (∀ s : ℂ, D.x₀ ≤ s.re →
      HasProd (fun v : {v // v ∉ D.S} => ((D.φ.D v).map fun a => evq v.1 (P v a) s).prod⁻¹) (E' s) ∧
      HasProd (fun v : {v // v ∉ D.S} => ((D.φ.D v).map fun a => evq v.1 (Pd v a) s).prod⁻¹) (Ed s)) ∧
      BaseChangeAndInduction.MeromorphicEq (fun s => E' s * b s) fun s => D.nice.choose * (∏ u ∈ D.S, (l u * (SymplecticTransfer.qv u : ℂ) ^ (-s)) ^ D.f u) * a s *
        (∏ᶠ v : {v // v ∉ D.S}, ((D.φ.D v).map fun a => ε v a s).prod) * Ed (1 - s))
    (h0 : ∃ g, pW w W' g ≠ 0) : ∃ (I : ℂ → ℂ) (x₁ : ℝ), Differentiable ℂ I ∧ Poly I ∧ ∀ s : ℂ, x₁ < s.re →
      I s = ∫ h in DN, GlobalWhittakerTensor L true W (productOutside ξ) (em n.le_succ h) * pW w W' h * ((ad h : ℝ) : ℂ) ^ (s - 1 / 2) ∂μ ∧
      I (1 - s) = FunctionalEquationConstant₂ D * ∫ h in DN, dualWhittaker₃ (GlobalWhittakerTensor L false W (productOutside ξ)) (em n.le_succ h) * dualWhittaker₃ (pW w W') h * ((ad h : ℝ) : ℂ) ^ (s - 1 / 2) ∂μ := by
  obtain ⟨P, Pd, ε, le, e, e', T, x, Lc⟩ := loc_ex F hn hξ (fun v h => localWhittakerFamily_of_not_mem L true ξ h) u hA
  obtain ⟨H1, H2⟩ := H P Pd ε le
  obtain ⟨xb, hb⟩ := both L F hU hG hn hμ hDN E hW hξ u cw hF hA h0
  have gπ := fun v => ((RankinSelbergTheory.Main.facEx k n π false hn u).1 v).1
  have hT : ∀ v ∈ T, v ∉ D.S := fun v h c => Finset.disjoint_left.1 Lc.dj c h
  let Ψ : AutomorphicTensorProduct.Pl k → ℂ → ℂ := fun u => PsiJ (psi u) 0 ((L u).w true) (W' u)
  let Ψ' : AutomorphicTensorProduct.Pl k → ℂ → ℂ := fun u => PsiJ (psi u) 0 (tilde ((L u).w false)) (tilde (W' u))
  let Sg : ℂ := (∏ᶠ v, centralCharacterNegOne (π.loc v)) ^ n
  let Fa : ℂ → ℂ := fun s => E' s * (∏ v ∈ T, e v s) * ∏ u ∈ D.S, Ψ u s
  let Fb : ℂ → ℂ := fun s => Ed s * (∏ v ∈ T, e' v s) * ∏ u ∈ D.S, Ψ' u s
  let Rr : ℂ → ℂ := fun s => c * Gf s * ((∏ v ∈ T, e v s) * ∏ u ∈ D.S, Ψ u s)
  let N1 : ℂ → ℂ := fun s => c * Gf s * Fa s
  let N2 : ℂ → ℂ := fun s => FunctionalEquationConstant₂ D * (c * (Sg * Gf s) * Fb (1 - s))
  have hc : ∀ α, PolyBoundedInVerticalStrips α fun s => (∏ v ∈ T, e v s) * ∏ u ∈ D.S, Ψ u s := fun α => (BaseChangeAndInduction.GL2ConverseAnalysis.PolyBoundedInVerticalStrips.prod T fun v m =>
    .of (Lc.ent v (hT v m)).1 (Lc.ent v (hT v m)).2.1).mul (BaseChangeAndInduction.GL2ConverseAnalysis.PolyBoundedInVerticalStrips.prod D.S fun u _ => halfPlaneBound_zetaIntegral_ramified (L u) (W' u) α)
  have ha : ∀ α, PolyBoundedInVerticalStrips α Fa := fun α => ((BaseChangeAndInduction.GL2ConverseAnalysis.PolyBoundedInVerticalStrips.of dE pE).mul (BaseChangeAndInduction.GL2ConverseAnalysis.PolyBoundedInVerticalStrips.prod T fun v m =>
    .of (Lc.ent v (hT v m)).1 (Lc.ent v (hT v m)).2.1)).mul (BaseChangeAndInduction.GL2ConverseAnalysis.PolyBoundedInVerticalStrips.prod D.S fun u _ => halfPlaneBound_zetaIntegral_ramified (L u) (W' u) α)
  have hb' : ∀ α, PolyBoundedInVerticalStrips α Fb := fun α => ((BaseChangeAndInduction.GL2ConverseAnalysis.PolyBoundedInVerticalStrips.of dEd pEd).mul (BaseChangeAndInduction.GL2ConverseAnalysis.PolyBoundedInVerticalStrips.prod T fun v m =>
    .of (Lc.ent v (hT v m)).2.2.1 (Lc.ent v (hT v m)).2.2.2)).mul
      (BaseChangeAndInduction.GL2ConverseAnalysis.PolyBoundedInVerticalStrips.prod D.S fun u m => halfPlaneBound_zetaIntegral_tilde_ramified (L u) (gπ u) (hl.2 u m) (mem_Wh_of_adm hA u) α)
  have dFa : Differentiable ℂ Fa := dif_of ha
  have dFb : Differentiable ℂ Fb := dif_of hb'
  have dR : Differentiable ℂ Rr := (dG.const_mul c).mul (dif_of hc)
  have dN1 : Differentiable ℂ N1 := (dG.const_mul c).mul dFa
  have dN2 : Differentiable ℂ N2 := (((dG.const_mul Sg).const_mul c).mul
    (dFb.comp ((differentiable_const (1 : ℂ)).sub differentiable_id))).const_mul _
  have idN : ∀ s, N1 s * b s = N2 s * a s := congrFun (BaseChangeAndInduction.MeromorphicEq.eq_of_cont (f := fun s => N1 s * b s) (g := fun s => N2 s * a s)
    (Filter.Eventually.mono H2 fun s h2 => by
      beta_reduce at h2
      have x3 : ∏ᶠ v : {v // v ∉ D.S}, ((D.φ.D v).map fun a => ε v a s).prod = ∏ v ∈ T, mε D ε v s := by
        refine (BaseChangeAndInduction.Ai.fpS (S := D.S) (fun v => mε D ε v s) T fun v m1 m2 => (Lc.one v m2 m1).2.2.1 s).trans ?_
        rw [Finset.sdiff_eq_self_of_disjoint Lc.dj.symm]
      have x4 : ∏ v ∈ T, e' v (1 - s) = (∏ v ∈ T, centralCharacterNegOne (π.loc v) ^ n) * (∏ v ∈ T, mε D ε v s) * ∏ v ∈ T, e v s := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun v m => Lc.fe v (hT v m) s
      have x5 : ∏ u ∈ D.S, Ψ' u (1 - s) = (∏ u ∈ D.S, ((SymplecticTransfer.qv u : ℂ) ^ (1 / 2 : ℂ)) ^ D.f u) *
          (∏ u ∈ D.S, (l u * (SymplecticTransfer.qv u : ℂ) ^ (-s)) ^ D.f u) * ∏ u ∈ D.S, Ψ u s := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun u m => ?_
        simp only [Ψ, Ψ']
        rw [(L u).fe (π.loc u) (l u) (gπ u) (hl.2 u m) (W' u) (mem_Wh_of_adm hA u) s, ← mul_zpow, sub_eq_add_neg (1 / 2 : ℂ) s,
          cpow_add _ _ LocalHarmonicAnalysis.MirabolicRankinSelberg.qc0, mul_left_comm]
      have := cc_id hn u hl Lc.dj fun v m1 m2 => (Lc.one v m1 m2).2.2.2
      rw [x3] at h2
      exact functional_equation_factor_identity h2 x4 x5 this)
    (dN1.continuous.mul ab.2.1.continuous) (dN2.continuous.mul ab.1.continuous))
  obtain ⟨I, dI, i1, i2⟩ := CyclicBaseChange.C.EntireQuotientOrder.ent_of dN1 dN2 ab.1 ab.2.1 dE dR ab.2.2.1 ab.2.2.2 hLe
    (fun s => by simp only [N1, Fa, Rr]; ring) idN
  have pI : Poly I := CyclicBaseChange.C.EntireQuotientOrder.poly_div (G := Gf) (F := Fa) (c := c) dI i1 (fun s t => (hTb s t).1) hP (poly_of_forall_hb ha)
  refine ⟨I, max (max 1 (max x D.x₀)) (max xb xG), dI, pI, fun s hs => ?_⟩
  have t1 : 1 < s.re := by simp only [max_lt_iff] at hs; exact hs.1.1
  have t2 : x < s.re := by simp only [max_lt_iff] at hs; exact hs.1.2.1
  have t3 : D.x₀ ≤ s.re := by simp only [max_lt_iff] at hs; exact hs.1.2.2.le
  have t4 : xb < s.re := by simp only [max_lt_iff] at hs; exact hs.2.1
  have t5 : xG < s.re := by simp only [max_lt_iff] at hs; exact hs.2.2
  have p1 := hp_all Lc.dj (Ψ := fun v => PsiJ (psi v) 0 (LocalWhittakerFamily L true ξ v) (W' v) s) (m := fun v => mq D P v s) (e := fun v => e v s)
    (H1 s t3).1 (fun v h => (Lc.val s t2 v h).2.2.1) fun v h t => by rw [(Lc.one v h t).1]; rfl
  have p2 := hp_all Lc.dj (Ψ := fun v => PsiJ (psi v) 0 (tilde (LocalWhittakerFamily L false ξ v)) (tilde (W' v)) s) (m := fun v => mq D Pd v s)
    (e := fun v => e' v s) (H1 s t3).2 (fun v h => by
      rw [localWhittakerFamily_of_not_mem L false ξ h, ← localWhittakerFamily_of_not_mem L true ξ h]; exact (Lc.val s t2 v h).2.2.2) fun v h t => by rw [(Lc.one v h t).2.1]; rfl
  have r1 : ∏ u ∈ D.S, PsiJ (psi u) 0 (LocalWhittakerFamily L true ξ u) (W' u) s = ∏ u ∈ D.S, Ψ u s :=
    Finset.prod_congr rfl fun u m => by simp only [Ψ]; rw [localWhittakerFamily_of_mem L true ξ m]
  have r2 : ∏ u ∈ D.S, PsiJ (psi u) 0 (tilde (LocalWhittakerFamily L false ξ u)) (tilde (W' u)) s = ∏ u ∈ D.S, Ψ' u s :=
    Finset.prod_congr rfl fun u m => by simp only [Ψ']; rw [localWhittakerFamily_of_mem L false ξ m]
  rw [r1] at p1
  rw [r2] at p2
  obtain ⟨g1, g2⟩ := hGs s t5
  have a0 := ab.2.2.1 s t1.le
  have b0 := ab.2.2.2 (1 - s) (by simp; linarith)
  refine ⟨?_, ?_⟩
  · have e1 : I s = c * ArchimedeanWhittakerTheory.R.PsI ν W w s * Fa s := mul_right_cancel₀ a0 (by
      rw [← i1 s]
      show c * Gf s * Fa s = _
      rw [g1]; ring)
    rw [e1, (hb s t4).1 _ p1] <;> rfl
  · have q : ∫ x, TotallyRealFunctoriality.dualWhittakerArchimedean W (archimedeanEmbedding n.le_succ x) * TotallyRealFunctoriality.dualWhittakerArchimedean w x * ((adI x : ℝ) : ℂ) ^ (s - 1 / 2) ∂ν = Sg * ArchimedeanWhittakerTheory.R.DualZetaIntegral₃ ν W w s := by
      rw [ArchimedeanWhittakerTheory.R.DualZetaIntegral₃, ArchimedeanWhittakerTheory.R.PsI, ← integral_const_mul]
      congr 1; funext y
      rw [← dualWhittaker_archimedeanSign_mul_finprod_sign hn u hF y]; ring
    have e2 : I (1 - s) = FunctionalEquationConstant₂ D * (c * (Sg * ArchimedeanWhittakerTheory.R.DualZetaIntegral₃ ν W w s) * Fb s) := mul_right_cancel₀ b0 (by
      rw [← i2 (1 - s)]
      show FunctionalEquationConstant₂ D * (c * (Sg * Gf (1 - s)) * Fb (1 - (1 - s))) = _
      rw [g2, sub_sub_cancel]; ring)
    rw [e2, (hb s t4).2 _ p2, q] <;> rfl
end CyclicBaseChange.C.CogdellPiatetskiShapiroConverse.Eu
namespace CyclicBaseChange.C.CogdellPiatetskiShapiroConverse
open UnitaryConverseTheorem UnitaryConverseTheorem.Cp
open Eu RankinSelbergTheory.LocalIntegrandEulerProduct
open CharactersWithLocalConditions (Fld)
theorem tEul : EulerProductImplication := by
  intro hS hLF hGW hU I k _ n D L
  have F : LF D := hLF I k n D
  have hG : GW' D L := hGW I k n D L
  have hn : 0 < n := by have := D.hn; omega
  obtain ⟨-, nice⟩ := D.nice.choose_spec.choose_spec
  refine ⟨FunctionalEquationConstant₂ D, fun μ DN hμ hDN π u => ?_⟩
  obtain ⟨ν, hν⟩ := (RankinSelbergTheory.L1.sec k n).1
  obtain ⟨c, -, E⟩ := euler_ex RankinSelbergTheory.Eu.euler hμ hDN hν
  by_cases hT : ∃ l, TotallyRealFunctoriality.TwS D.S D.t π l
  · obtain ⟨l, hl⟩ := hT
    obtain ⟨a, b, E', Ed, ⟨w, cw, w0, wF, hw⟩, ab, hLe, dE, pE, dEd, pEd, H⟩ := nice π l hl
    refine ⟨w, w0, wF, fun W hW ξ hξ W' hA => ?_⟩
    by_cases h0 : ∃ g, RankinSelbergTheory.pW w W' g ≠ 0
    · obtain ⟨Gf, xG, Tb, dG, hGs, hTb, hP⟩ := hw ν hν W hW
      exact CyclicBaseChange.C.CogdellPiatetskiShapiroConverse.Eu.tw_case L F hU hG hn hμ hDN E hW hξ u cw wF hA hl dG hGs hTb hP ab hLe dE pE dEd pEd H h0
    · exact CyclicBaseChange.C.CogdellPiatetskiShapiroConverse.Eu.zero_case L h0
  · obtain ⟨u₀, hu, hv⟩ : ∃ u₀ ∈ D.S, ¬ ∃ l, (D.t u₀).In (π.loc u₀) l := by
      by_contra c
      push Not at c
      choose! l hl using c
      exact hT ⟨l, u, hl⟩
    have fe := RankinSelbergTheory.Main.facEx k n π false hn u
    obtain ⟨-, i, w, cw, w1, -, hw⟩ := fe
    have wF := hw π u i
    refine ⟨w, fun z => by simp [z] at w1, wF, fun W hW ξ hξ W' hA => ?_⟩
    exact CyclicBaseChange.C.CogdellPiatetskiShapiroConverse.Eu.van_case L F hU hG hn hμ hDN E hW hξ u cw wF hA hu hv
end CyclicBaseChange.C.CogdellPiatetskiShapiroConverse

end
end
