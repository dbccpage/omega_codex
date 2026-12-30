import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.Statement
import Gln.Functoriality.SmallRank.LFunctions.GL2ConverseTheorem.MellinTransforms
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.HeckeEigenvalueBound
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DensityTheorem
open NumberField Filter Topology Complex Matrix Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryConverseTheorem.Cp.Eu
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
theorem localAdditiveCharacter_eq (v : AutomorphicTensorProduct.Pl k) : ψv v = LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v := RankinSelbergTheory.standard_characters_eq (ptV k v)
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
theorem weylElement_succ_eq_one : partialLongWeylElement₂ (n + 1) n v = 1 := LocalHarmonicAnalysis.MirabolicRankinSelberg.toGL_eq (Matrix.ext fun a b => by
  have := a.2; have := b.2
  simp only [Units.val_one, one_apply, of_apply, Fin.ext_iff]; split_ifs <;> first | rfl | omega)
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
theorem mem_whittakerModel_of_notMem {D : Dat k n} (F : LF D) {ξ} (hξ : Pure (LocalWhittakerSpaces D.φ) ξ) {X : ∀ v : AutomorphicTensorProduct.Pl k, GLv (Fin (n + 1)) v → ℂ}
    (hX : ∀ v (h : v ∉ D.S), X v = ξ ⟨v, h⟩) (v) (h : v ∉ D.S) : X v ∈ Wh (rho D.φ v) (ψv v) := by
  rw [hX v h, ← (F.2 v h).2.2.2.2]; exact hξ.1 ⟨v, h⟩
theorem genericWhittaker_localRep_of_notMem {D : Dat k n} (F : LF D) (v) (h : v ∉ D.S) : RankinSelbergTheory.IsIrreducibleGeneric₂ (rho D.φ v) (ψv v) :=
  RankinSelbergTheory.isIrreducibleGeneric_of_generic (F.2 v h).1 (CuspFormLocalComponents₂.psi_good v).1 (CuspFormLocalComponents₂.psi_good v).2 (F.2 v h).2.1
theorem eul_ne {α : Fin (n + 1) → ℂ} {β : Fin n → ℂ} {s : ℂ} (bb : ∀ i j, ‖α i * β j‖ < SymplecticTransfer.qv v ^ s.re) :
    RankinSelbergTheory.eul α β ((SymplecticTransfer.qv v : ℂ) ^ (-s)) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ => RankinSelbergTheory.one_sub_ne ?_
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (SymplecticTransfer.residueCard_pos₃ v), neg_re, Real.rpow_neg (SymplecticTransfer.residueCard_pos₃ v).le,
    mul_inv_lt_iff₀ (Real.rpow_pos_of_pos (SymplecticTransfer.residueCard_pos₃ v) _), one_mul]
  exact bb i j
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
  have gw := genericWhittaker_localRep_of_notMem F
  have gw' : ∀ v, RankinSelbergTheory.IsIrreducibleGeneric₂ (π.loc v) (ψv v) := fun v => RankinSelbergTheory.isIrreducibleGeneric_of_generic (gπ v) (G v).1 (G v).2 (wπ v)
  have wh := mem_whittakerModel_of_notMem F hξ hX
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
end UnitaryConverseTheorem.Cp.Eu
