import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.DualGauge
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LFunctions.GL2ConverseTheorem.WhittakerBounds
import Gln.Functoriality.SmallRank.LFunctions.LocalSections.SphericalLine
import Gln.Functoriality.SmallRank.RepresentationTheory.SchurFunctions.DualityAndBounds
import Gln.Functoriality.SmallRank.LFunctions.MirabolicIntegrals.ConjugationBasic
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.AdditiveCharacter
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.HeckeCharacterComponents
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.Cp.LocalGauges
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass ClassSubquotientOfProduct)
open SymplecticTransfer (qv IntegralGLSubgroup tμ dg UniT)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (WhittakerFunctionalData Wf)
variable {k : Fld} [NumberField k] {n : ℕ} {v : AutomorphicTensorProduct.Pl k}
theorem exists_torusExponentBound_whittaker {ρ : AutomorphicComparison.Rp (LocalGL₆ (n + 1) v)} {ψ Λ} (Sw : WhittakerFunctionalData ρ.π ψ Λ) (y) :
    ∃ (c : ℕ) (C : ℝ) (B : ℕ), 0 ≤ C ∧ TorusExponentBound c C B (Wf ρ.π Λ y) := by
  obtain ⟨c, C, A₁, h1, h⟩ := Sw.gauge y
  have C0 : 0 ≤ C := by
    have := (h 0 1 (one_mem _)).2
    simp only [Pi.zero_apply, Int.natAbs_zero, Finset.sum_const_zero, pow_zero, mul_one] at this
    exact (norm_nonneg _).trans this
  obtain ⟨B, hB⟩ := pow_unbounded_of_one_lt A₁ (one_lt_two : (1 : ℝ) < 2)
  refine ⟨c, C, B, C0, fun μ k hk => ⟨fun e i => (h μ k hk).1 e i.castSucc i.succ (by simp), (h μ k hk).2.trans ?_⟩⟩
  refine mul_le_mul_of_nonneg_left ?_ C0
  rw [pow_mul]
  exact pow_le_pow_left₀ (by linarith) (hB.le.trans (pow_le_pow_left₀ (by norm_num) (SymplecticTransfer.two_le_residueCard₃ v) B)) _
theorem norm_whittaker_unipotent_mul {ρ : AutomorphicComparison.Rp (LocalGL₆ (n + 1) v)} {ψ Λ} (Sw : WhittakerFunctionalData ρ.π ψ Λ) (y) (u) (hu : UniT u) (g) :
    ‖Wf ρ.π Λ y (u * g)‖ = ‖Wf ρ.π Λ y g‖ := by
  rw [Sw.uni hu, norm_mul, Circle.norm_coe, one_mul]
theorem norm_whittaker_scalar_mul {ρ : AutomorphicComparison.Rp (LocalGL₆ (n + 1) v)} {Λ ω} (hc : IsLocalCentralCharacter ρ ω) (hω : ∀ z, ‖(ω z : ℂ)‖ = 1) (y) (z) (g) :
    ‖Wf ρ.π Λ y (Matrix.GeneralLinearGroup.scalar _ z * g)‖ = ‖Wf ρ.π Λ y g‖ := by
  simp only [Wf, map_mul, Module.End.mul_apply]
  rw [hc z]
  simp [hω]
theorem loc_gen {ρ : AutomorphicComparison.Rp (LocalGL₆ (n + 1) v)} {ψ Λ ω} (Sw : WhittakerFunctionalData ρ.π ψ Λ) (hc : IsLocalCentralCharacter ρ ω) (hω : ∀ z, ‖(ω z : ℂ)‖ = 1) (y) :
    ∃ A₀ : ℕ, ∀ A, A₀ ≤ A → ∀ g, ∃ (c : ℕ) (C : ℝ), 0 ≤ C ∧ LocalGaugeBoundAt A c C (Wf ρ.π Λ y) g := by
  obtain ⟨c, C, B, C0, h⟩ := exists_torusExponentBound_whittaker Sw y
  have q0 := SymplecticTransfer.residueCard_pos₃ v
  exact ⟨(n + 1) * B, fun A hA g => exists_LH_of_LK (norm_whittaker_unipotent_mul Sw y) (LK_of_Gb_of_le (norm_whittaker_scalar_mul hc hω y) h C0 hA) (by positivity) g⟩
theorem sat_x {D : Multiset (Cl (ptV k v))} {ρ : AutomorphicComparison.Rp (LocalGL₆ (n + 1) v)} (g : ρ.Good)
    (sp : supp (cl (x := ptV k v) ρ) = D.bind supp) {α : Fin (n + 1) → ℂ} (hα : HeckeM ρ α) {b : ℝ}
    (hb : ∀ a ∈ D, ∃ z : ℂ, |z.re| ≤ b ∧ a = ch (nu _ z)) (i) : ∃ x : ℝ, ‖α i‖ = qv v ^ (-x) ∧ |x| ≤ b := by
  obtain ⟨-, z, q, ea⟩ := hα
  have s1 := BaseChangeAndInduction.CuspFormLocalComponents₂.supp_borel (x := ptV k v) g q
  have s2 : D.bind supp = D := BaseChangeAndInduction.LocalWhittakerBounds₃.bind_self _ fun a ha => by
    obtain ⟨z, -, rfl⟩ := hb a ha
    exact (BaseChangeAndInduction.cuspidal_charClass (BaseChangeAndInduction.nu_cont z)).supp
  rw [sp, s2] at s1
  have : ch (nu (ptV k v) (z i)) ∈ D := by
    rw [s1]; exact Multiset.mem_map.2 ⟨z i, Multiset.mem_map.2 ⟨i, Finset.mem_univ_val _ , rfl⟩, rfl⟩
  obtain ⟨z', h1, h2⟩ := hb _ this
  refine ⟨z'.re, ?_, h1⟩
  rw [ea i, BaseChangeAndInduction.LocalWhittakerBounds₃.q_of h2, Complex.norm_cpow_eq_rpow_re_of_pos (SymplecticTransfer.residueCard_pos₃ v)]
  simp
theorem delta_bd (μ : Fin (n + 1) → ℤ) : SymplecticTransfer.δnh v μ ≤ qv v ^ ((n + 1) * ∑ i, (μ i).natAbs) := by
  have q1 : 1 ≤ qv v := (SymplecticTransfer.one_lt_residueCard₇ v).le
  have q0 := SymplecticTransfer.residueCard_pos₃ v
  rw [SymplecticTransfer.δnh, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg q0.le _) fun i _ => ?_
  rw [← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le q1 ?_
  have a1 : ((i : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 i.2
  have a0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have e : (((μ i).natAbs : ℕ) : ℝ) = |(μ i : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  push_cast
  rw [e]
  have h1 : |((n : ℝ) + 1 - 1) / 2 - (i : ℕ)| ≤ n + 1 := by
    rw [abs_le]; constructor <;> linarith
  calc -(((n : ℝ) + 1 - 1) / 2 - (i : ℕ)) * μ i = -((((n : ℝ) + 1 - 1) / 2 - (i : ℕ)) * μ i) := by ring
    _ ≤ |((n : ℝ) + 1 - 1) / 2 - (i : ℕ)| * |(μ i : ℝ)| := by
        rw [← abs_mul]; exact neg_le_abs _
    _ ≤ (n + 1) * |(μ i : ℝ)| := by gcongr
theorem sum_abs (μ : Fin (n + 1) → ℤ) : ∑ i, |(μ i : ℝ)| = ((∑ i, (μ i).natAbs : ℕ) : ℝ) := by
  push_cast
  exact Finset.sum_congr rfl fun i _ => by rw [Nat.cast_natAbs, Int.cast_abs]
def SphericalGaugeExponent (n : ℕ) (b : ℝ) : ℕ := (n + 1) + ⌈b⌉₊ + (n + 1) * (n + 1 - 1) / 2
theorem torusExponentBound_of_whittakerBound {b : ℝ} {W : LocalGL₆ (n + 1) v → ℂ} (h : SymplecticTransfer.WhittakerSupportBound₂ v b 1 0 ((n + 1) * (n + 1 - 1) / 2) W) : TorusExponentBound 0 1 (SphericalGaugeExponent n b) W := by
  intro μ k hk
  obtain ⟨s1, s2⟩ := h μ k hk
  refine ⟨fun e i => by simpa using s1 e i.castSucc i.succ (by simp), s2.trans ?_⟩
  have q1 : 1 ≤ qv v := (SymplecticTransfer.one_lt_residueCard₇ v).le
  have q0 := SymplecticTransfer.residueCard_pos₃ v
  set S := ∑ i, (μ i).natAbs with hS
  rw [sum_abs, ← hS, one_mul, one_mul]
  set D := (n + 1) * (n + 1 - 1) / 2
  have l2 : qv v ^ (b * (S : ℝ)) ≤ qv v ^ (⌈b⌉₊ * S) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le q1 ?_
    push_cast
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil b) (Nat.cast_nonneg _)
  have l3 : (1 + (S : ℝ)) ^ D ≤ qv v ^ (D * S) := by
    rw [mul_comm, pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    calc 1 + (S : ℝ) ≤ 2 ^ S := by
          have := Nat.lt_two_pow_self (n := S)
          have : ((S + 1 : ℕ) : ℝ) ≤ ((2 ^ S : ℕ) : ℝ) := by exact_mod_cast this
          push_cast at this; linarith
      _ ≤ qv v ^ S := pow_le_pow_left₀ (by norm_num) (SymplecticTransfer.two_le_residueCard₃ v) _
  calc SymplecticTransfer.δnh v μ * qv v ^ (b * (S : ℝ)) * (1 + (S : ℝ)) ^ D
      ≤ qv v ^ ((n + 1) * S) * qv v ^ (⌈b⌉₊ * S) * qv v ^ (D * S) := by
        have := delta_bd (v := v) μ
        have d0 : 0 ≤ SymplecticTransfer.δnh v μ := Finset.prod_nonneg fun _ _ => Real.rpow_nonneg q0.le _
        gcongr
    _ = qv v ^ (SphericalGaugeExponent n b * S) := by rw [← pow_add, ← pow_add, SphericalGaugeExponent]; congr 1; ring
theorem spherical_whittaker_torusExponentBound {ρ : AutomorphicComparison.Rp (LocalGL₆ (n + 1) v)} (g : ρ.Good) {ψ Λ} (Sw : WhittakerFunctionalData ρ.π ψ Λ) {D : Multiset (Cl (ptV k v))}
    (sp : supp (cl (x := ptV k v) ρ) = D.bind supp) {b : ℝ} (hb : ∀ a ∈ D, ∃ z : ℂ, |z.re| ≤ b ∧ a = ch (nu _ z))
    (hψ : SymplecticTransfer.Unram v ψ) {W : LocalGL₆ (n + 1) v → ℂ} (hW : W ∈ Wh ρ ψ) (hs : SymplecticTransfer.IsNormalizedSphericalGL W) : TorusExponentBound 0 1 (SphericalGaugeExponent n b) W := by
  obtain ⟨y, rfl⟩ := Sw.wh.1 hW
  have hK : ∀ k₀ ∈ IntegralGLSubgroup v (Fin (n + 1)), ρ.π k₀ y = y := fun k₀ hk => sub_eq_zero.1 (RankinSelbergTheory.eq_zero_of_whittakerFunctional_eq_zero Sw fun h => by
    have := congrFun (hs.2 k₀ hk) h
    simp only [SymplecticTransfer.rightTranslate_apply₂, LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf, map_mul, Module.End.mul_apply] at this
    rw [map_sub, map_sub, this, sub_self])
  have l1 : Λ y = 1 := by
    have := hs.1
    rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf, map_one] at this
    exact this
  have y0 : y ≠ 0 := fun e => by simp [e] at l1
  obtain ⟨α, hα⟩ := RankinSelbergTheory.hecke_ex g ⟨y, y0, hK⟩
  obtain ⟨Wc, hWc⟩ := LocalHarmonicAnalysis.Sph.exists_isCasselmanShalika (n := n + 1) hψ α
  have e := RankinSelbergTheory.hecke_cs Sw.s hα hψ Sw.w hK hWc
  have hval : LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf ρ.π Λ y = Wc := funext fun g => by rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf, e, l1, one_mul]
  rw [hval]
  choose x hx1 hx2 using sat_x g sp hα hb
  exact torusExponentBound_of_whittakerBound (SymplecticTransfer.LF.WBd_of_isCasselmanShalika (WhittakerFunctionals.inSchurBd _) hWc x hx1 hx2)
theorem loc_sph {ρ : AutomorphicComparison.Rp (LocalGL₆ (n + 1) v)} (g : ρ.Good) {ψ Λ ω} (Sw : WhittakerFunctionalData ρ.π ψ Λ) (hc : IsLocalCentralCharacter ρ ω)
    (hω : ∀ z, ‖(ω z : ℂ)‖ = 1) {D : Multiset (Cl (ptV k v))}
    (sp : supp (cl (x := ptV k v) ρ) = D.bind supp) {b : ℝ} (hb : ∀ a ∈ D, ∃ z : ℂ, |z.re| ≤ b ∧ a = ch (nu _ z))
    (hψ : SymplecticTransfer.Unram v ψ) {W : LocalGL₆ (n + 1) v → ℂ} (hW : W ∈ Wh ρ ψ) (hs : SymplecticTransfer.IsNormalizedSphericalGL W) {A : ℕ} (hA : (n + 1) * SphericalGaugeExponent n b ≤ A) :
    GaugeBoundOnTorusTimesIntegral A 0 1 W := by
  obtain ⟨y, rfl⟩ := id (Sw.wh.1 hW)
  simpa using LK_of_Gb_of_le (norm_whittaker_scalar_mul hc hω y) (spherical_whittaker_torusExponentBound g Sw sp hb hψ hW hs) zero_le_one hA
end UnitaryConverseTheorem.Cp.LocalGauges
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.Cp.LocalGauges
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicRepresentationsGL.Loc (cp continuous_localComponent₂ eventually_localComponent_mem_integral₂)
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular genericUnipotentCharacter χK finiteAdeleAddChar psi)
open SymplecticTransfer (UniT supA)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem uni_parts {g : G K n} (h : UniT (jG g)) : IsArchimedeanUnitriangular g.1 ∧ UniT g.2 :=
  ⟨⟨fun w a b l => RankinSelbergTheory.AsC.uni_map (LocalHarmonicAnalysis.FlathNumberField.eR w) h a b l, fun w a b l => RankinSelbergTheory.AsC.uni_map (LocalHarmonicAnalysis.FlathNumberField.eC w) h a b l⟩,
    fun a b l => RankinSelbergTheory.AsC.uni_map (RingHom.snd (LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct K) (FiniteAdeles₄ K)) h a b l⟩
theorem chi_split (g : G K n) : χK K (supA (jG g).val) = genericUnipotentCharacter g.1 * finiteAdeleAddChar (supA g.2.val) := by
  rw [LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_ap, LocalHarmonicAnalysis.StrongMultiplicityOne₂.trI, genericUnipotentCharacter, show (supA (jG g).val).2 = _ from (RankinSelbergTheory.AsC.superdiagSum_map (RingHom.snd (LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct K) (FiniteAdeles₄ K)) _).symm,
    Finset.sum_congr rfl fun w _ => show (supA (jG g).val).1.1 w = _ from (RankinSelbergTheory.AsC.superdiagSum_map (LocalHarmonicAnalysis.FlathNumberField.eR w) _).symm,
    Finset.sum_congr rfl fun w _ => congrArg (fun z : ℂ => 2 * z.re)
      (show (supA (jG g).val).1.2 w = _ from (RankinSelbergTheory.AsC.superdiagSum_map (LocalHarmonicAnalysis.FlathNumberField.eC w) _).symm)]
  rfl
theorem finiteAddChar_eq_one_of_integral₂ {x : FiniteAdeles₄ K} (h : ∀ v, ‖ev v x‖ ≤ 1) : finiteAdeleAddChar x = 1 := by
  rw [LocalHarmonicAnalysis.StrongMultiplicityOne₂.finiteAdeleCharacter_eq_of_norm_sub_le (q := 0) fun v => by rw [map_zero, zero_sub, norm_neg]; exact h v]
  simp
theorem psi_int (v : Pl K) {z : Fv K v} (h : ‖z‖ ≤ 1) : psi v z = 1 := by
  rw [← LocalHarmonicAnalysis.StrongMultiplicityOne₂.finiteAdelicChar_update]
  refine finiteAddChar_eq_one_of_integral₂ fun w => ?_
  by_cases e : w = v
  · subst e; rwa [ev_update_self]
  · rw [ev_update_ne e, map_zero, norm_zero]; exact zero_le_one
def pv (x : FiniteAdeles₄ K) (v : Pl K) : ℂ := ((psi v (ev v x) : Circle) : ℂ)
theorem finite_mulSupport_localAddChar (x : FiniteAdeles₄ K) : (Function.mulSupport (pv x)).Finite :=
  (AutomorphicRepresentationsGL.ev_int x).mono fun v h => by simp only [pv, psi_int v h]; rfl
theorem finiteAddChar_sum (T : Finset (Pl K)) (f : Pl K → FiniteAdeles₄ K) : finiteAdeleAddChar (∑ v ∈ T, f v) = ∏ v ∈ T, finiteAdeleAddChar (f v) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert v T hv ih => rw [Finset.prod_insert hv, Finset.sum_insert hv, AddChar.map_add_eq_mul, ih]
theorem finiteAddChar_eq_finprod (x : FiniteAdeles₄ K) : ((finiteAdeleAddChar x : Circle) : ℂ) = ∏ᶠ v, pv x v := by
  let T := (finite_mulSupport_localAddChar x).toFinset ∪ (eventually_cofinite.1 (AutomorphicRepresentationsGL.ev_int x)).toFinset
  have hT : ∀ v, v ∉ T → ‖ev v x‖ ≤ 1 := fun v hv => by
    by_contra e
    exact hv (Finset.mem_union_right _ ((eventually_cofinite.1 (AutomorphicRepresentationsGL.ev_int x)).mem_toFinset.2 e))
  let y : FiniteAdeles₄ K := ∑ v ∈ T, upd v 0 (ev v x)
  have ey : ∀ w, ev w y = if w ∈ T then ev w x else 0 := fun w => by
    simp only [y, map_sum]
    split_ifs with h
    · rw [Finset.sum_eq_single w (fun v _ e => by rw [ev_update_ne (Ne.symm e), map_zero]) (fun h' => (h' h).elim), ev_update_self]
    · exact Finset.sum_eq_zero fun v hv => by
        rw [ev_update_ne (fun e : w = v => h (by rw [e]; exact hv)), map_zero]
  have hz : finiteAdeleAddChar (x - y) = 1 := finiteAddChar_eq_one_of_integral₂ fun w => by
    rw [map_sub, ey]
    split_ifs with h
    · rw [sub_self, norm_zero]; exact zero_le_one
    · rw [sub_zero]; exact hT w h
  have e : finiteAdeleAddChar x = ∏ v ∈ T, psi v (ev v x) := by
    have : x = (x - y) + y := by ring
    rw [this, AddChar.map_add_eq_mul, hz, one_mul, finiteAddChar_sum]
    simp only [sub_add_cancel]
    exact Finset.prod_congr rfl fun v _ => LocalHarmonicAnalysis.StrongMultiplicityOne₂.finiteAdelicChar_update v _
  rw [finprod_eq_prod_of_mulSupport_subset (s := T) _ fun v hv => Finset.mem_coe.2 (Finset.mem_union_left _ ((finite_mulSupport_localAddChar x).mem_toFinset.2 hv)), e]
  exact map_prod Circle.coeHom _ _
theorem finprod_split {g : Pl K → ℂ} (S : Finset (Pl K)) (hf : (Function.mulSupport g).Finite) :
    ∏ᶠ v, g v = (∏ᶠ v : SymplecticTransfer.Pf K S, g v.1) * ∏ u ∈ S, g u := by
  let Z := hf.toFinset ∪ S
  have h1 : ∏ᶠ v, g v = ∏ v ∈ Z, g v := finprod_eq_prod_of_mulSupport_subset _ fun v hv =>
    Finset.mem_coe.2 (Finset.mem_union_left _ (hf.mem_toFinset.2 hv))
  have h2 : ∏ᶠ v : SymplecticTransfer.Pf K S, g v.1 = ∏ v ∈ Z.subtype (fun v => v ∉ S), g v.1 :=
    finprod_eq_prod_of_mulSupport_subset _ fun v hv => by
      rw [Finset.mem_coe, Finset.mem_subtype]
      exact Finset.mem_union_left _ (hf.mem_toFinset.2 hv)
  rw [h1, h2, Finset.prod_subtype_eq_prod_filter (f := g), ← Finset.prod_filter_mul_prod_filter_not Z (fun v => v ∉ S) g]
  congr 2
  ext v
  simp only [Finset.mem_filter, not_not, Z, Finset.mem_union]
  tauto
end UnitaryConverseTheorem.Cp.LocalGauges
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.Cp.LocalGauges
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicRepresentationsGL.Loc (cp continuous_localComponent₂ eventually_localComponent_mem_integral₂)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass ClassSubquotientOfProduct)
open SymplecticTransfer (qv IntegralGLSubgroup tμ dg UniT supA)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (WhittakerFunctionalData Wf)
variable {k : Fld} [NumberField k] {n : ℕ} {D : Dat k n}
def LF (D : Dat k n) : Prop := LocFam (LocalWhittakerSpaces D.φ) ∧ ∀ v (hv : v ∉ D.S),
  (rho D.φ v).Good ∧ Generic (rho D.φ v) (ψv v) ∧ supp (LocalHarmonicAnalysis.LinkedSegments.cl (x := ptV k v) (rho D.φ v)) = (D.φ.D v).bind supp ∧
    IsLocalCentralCharacter (rho D.φ v) (lch D.ω v) ∧ (LocalWhittakerSpaces D.φ ⟨v, hv⟩ : Set _) = Wh (rho D.φ v) (ψv v)
theorem mem_whittakerModel_of_pure₂ (hl : LF D) {W : LocalFunctionFamily₃ D.S (n + 1)} (hW : Pure (LocalWhittakerSpaces D.φ) W) (v : SymplecticTransfer.Pf k D.S) :
    W v ∈ Wh (rho D.φ v.1) (ψv v.1) := by
  have := (hl.2 v.1 v.2).2.2.2.2
  rw [← this]; exact hW.1 v
theorem exists_whittakerFunctional_of_notMem₂ (hl : LF D) (v) (hv : v ∉ D.S) : ∃ Λ, WhittakerFunctionalData (rho D.φ v).π (ψv v) Λ :=
  LocalHarmonicAnalysis.MirabolicRankinSelberg.exists_whittakerFunctionalData_of_generic (F := k) (v := v) (ψ := ψv v) (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good v).1 (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good v).2 (hl.2 v hv).1 (hl.2 v hv).2.1
theorem ω_nrm (D : Dat k n) (v) (z) : ‖(lch D.ω v z : ℂ)‖ = 1 := by
  rw [BaseChangeAndInduction.localCharacter_apply]; exact D.uh _
theorem nrm (hl : LF D) {W : LocalFunctionFamily₃ D.S (n + 1)} (hW : Pure (LocalWhittakerSpaces D.φ) W) (v : SymplecticTransfer.Pf k D.S) (u) (hu : UniT u) (g) :
    ‖W v (u * g)‖ = ‖W v g‖ := by
  obtain ⟨Λ, Sw⟩ := exists_whittakerFunctional_of_notMem₂ hl v.1 v.2
  obtain ⟨y, hy⟩ := Sw.wh.1 (mem_whittakerModel_of_pure₂ hl hW v)
  rw [hy]; exact norm_whittaker_unipotent_mul Sw y u hu g
theorem whittaker_unipotent_mul_of_pure₂ (hl : LF D) {W : LocalFunctionFamily₃ D.S (n + 1)} (hW : Pure (LocalWhittakerSpaces D.φ) W) (v : SymplecticTransfer.Pf k D.S) (u) (hu : UniT u) (g) :
    W v (u * g) = ((LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v.1 (supA u.val) : Circle) : ℂ) * W v g := by
  obtain ⟨Λ, Sw⟩ := exists_whittakerFunctional_of_notMem₂ hl v.1 v.2
  obtain ⟨y, hy⟩ := Sw.wh.1 (mem_whittakerModel_of_pure₂ hl hW v)
  rw [hy, Sw.uni hu]
  have : ψv v.1 = LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v.1 := UnitaryLift.PsiM.std_eq (ptV k v.1)
  rw [this]
theorem exists_localGaugeBoundAt_of_pure (hl : LF D) {W : LocalFunctionFamily₃ D.S (n + 1)} (hW : Pure (LocalWhittakerSpaces D.φ) W) (v : SymplecticTransfer.Pf k D.S) :
    ∃ A₀ : ℕ, ∀ A, A₀ ≤ A → ∀ g, ∃ (c : ℕ) (C : ℝ), 0 ≤ C ∧ LocalGaugeBoundAt A c C (W v) g := by
  obtain ⟨Λ, Sw⟩ := exists_whittakerFunctional_of_notMem₂ hl v.1 v.2
  obtain ⟨y, hy⟩ := Sw.wh.1 (mem_whittakerModel_of_pure₂ hl hW v)
  rw [hy]
  exact loc_gen Sw (hl.2 v.1 v.2).2.2.2.1 (ω_nrm D v.1) y
theorem loc_good (hl : LF D) {W : LocalFunctionFamily₃ D.S (n + 1)} (hW : Pure (LocalWhittakerSpaces D.φ) W) (v : SymplecticTransfer.Pf k D.S) (hs : SymplecticTransfer.IsNormalizedSphericalGL (W v))
    (hu : SymplecticTransfer.Unram v.1 (ψv v.1)) {b : ℝ} (hb : ∀ a ∈ D.φ.D v.1, ∃ z : ℂ, |z.re| ≤ b ∧ a = ch (nu _ z)) {A : ℕ}
    (hA : (n + 1) * SphericalGaugeExponent n b ≤ A) : GaugeBoundOnTorusTimesIntegral A 0 1 (W v) := by
  obtain ⟨Λ, Sw⟩ := exists_whittakerFunctional_of_notMem₂ hl v.1 v.2
  obtain ⟨g, -, sp, cc, -⟩ := hl.2 v.1 v.2
  exact loc_sph g Sw cc (ω_nrm D v.1) sp hb hu (mem_whittakerModel_of_pure₂ hl hW v) hs hA
def φW (L : D.L) (b : Bool) (W : LocalFunctionFamily₃ D.S (n + 1)) (v : AutomorphicTensorProduct.Pl k) : LocalGL₆ (n + 1) v → ℂ :=
  if h : v ∈ D.S then (L v).w b else W ⟨v, h⟩
theorem φW_S (L : D.L) (b) (W : LocalFunctionFamily₃ D.S (n + 1)) {v} (h : v ∈ D.S) : φW L b W v = (L v).w b := dif_pos h
theorem φW_N (L : D.L) (b) (W : LocalFunctionFamily₃ D.S (n + 1)) {v} (h : v ∉ D.S) : φW L b W v = W ⟨v, h⟩ := dif_neg h
def fL (L : D.L) (b : Bool) (ξ : GLFiniteAdeles k (n + 1) → ℂ) (a : GLFiniteAdeles k (n + 1)) : ℂ := ξ a * ∏ u ∈ D.S, (L u).w b (cp u a)
theorem finiteWhittaker_pure_eq_finprod₃ (L : D.L) (b) {W : LocalFunctionFamily₃ D.S (n + 1)} (hW : Pure (LocalWhittakerSpaces D.φ) W) :
    fL L b (productOutside W) = fun a => ∏ᶠ v, φW L b W v (cp v a) := funext fun a => by
  have fin : (Function.mulSupport fun v => φW L b W v (cp v a)).Finite := by
    refine (((finite_mulSupport_local_factors hW.2 a).image Subtype.val).union D.S.finite_toSet).subset fun v hv => ?_
    by_cases h : v ∈ D.S
    · exact Or.inr h
    · refine Or.inl ⟨⟨v, h⟩, ?_, rfl⟩
      show W ⟨v, h⟩ (cp v a) ≠ 1
      have : φW L b W v (cp v a) ≠ 1 := hv
      rwa [φW_N L b W h] at this
  rw [finprod_split D.S fin, fL, productOutside_def]
  congr 1
  · exact finprod_congr fun v => by rw [φW_N L b W v.2]
  · exact Finset.prod_congr rfl fun u hu => by rw [φW_S L b W hu]
theorem pure_fg (hl : LF D) (L : D.L) (b) {W : LocalFunctionFamily₃ D.S (n + 1)} (hW : Pure (LocalWhittakerSpaces D.φ) W) :
    ∃ A₀ : ℕ, ∀ A, A₀ ≤ A → HasFiniteGauge A (fL L b (productOutside W)) := by
  obtain ⟨b₀, hb⟩ := D.φ.unr
  have good : ∀ᶠ v : SymplecticTransfer.Pf k D.S in cofinite, SymplecticTransfer.IsNormalizedSphericalGL (W v) ∧ SymplecticTransfer.Unram v.1 (ψv v.1) ∧
      ∀ a ∈ D.φ.D v.1, ∃ z : ℂ, |z.re| ≤ b₀ ∧ a = ch (nu _ z) :=
    hW.2.and (Subtype.val_injective.tendsto_cofinite.eventually ((RankinSelbergTheory.psi_unr k).and hb))
  let T : Finset (SymplecticTransfer.Pf k D.S) := (eventually_cofinite.1 good).toFinset
  have gv : ∀ v, v ∉ T → SymplecticTransfer.IsNormalizedSphericalGL (W v) ∧ SymplecticTransfer.Unram v.1 (ψv v.1) ∧
      ∀ a ∈ D.φ.D v.1, ∃ z : ℂ, |z.re| ≤ b₀ ∧ a = ch (nu _ z) := fun v h => by
    by_contra e; exact h ((eventually_cofinite.1 good).mem_toFinset.2 e)
  choose Av hAv using fun v : SymplecticTransfer.Pf k D.S => exists_localGaugeBoundAt_of_pure hl hW v
  refine ⟨(n + 1) * SphericalGaugeExponent n b₀ + ∑ v ∈ T, Av v, fun A hA => ?_⟩
  have h1 : (n + 1) * SphericalGaugeExponent n b₀ ≤ A := le_trans (Nat.le_add_right _ _) hA
  have h2 : ∀ v ∈ T, Av v ≤ A := fun v hv =>
    le_trans (Finset.single_le_sum (f := Av) (fun _ _ => Nat.zero_le _) hv) (le_trans (Nat.le_add_left _ _) hA)
  rw [finiteWhittaker_pure_eq_finprod₃ L b hW]
  refine fg_prod _ A ?_ fun v g => ?_
  · have : ∀ᶠ v : AutomorphicTensorProduct.Pl k in cofinite, v ∉ (T.image Subtype.val ∪ D.S) :=
      (Finset.finite_toSet _).eventually_cofinite_notMem
    filter_upwards [this] with v hv
    have hS : v ∉ D.S := fun h => hv (Finset.mem_union_right _ h)
    have hT : (⟨v, hS⟩ : SymplecticTransfer.Pf k D.S) ∉ T := fun h => hv (Finset.mem_union_left _ (Finset.mem_image.2 ⟨_, h, rfl⟩))
    obtain ⟨s, u, bb⟩ := gv _ hT
    rw [φW_N L b W hS]
    exact ⟨s, loc_good hl hW _ s u bb h1⟩
  · by_cases hS : v ∈ D.S
    · rw [φW_S L b W hS]; exact exists_localGaugeBoundAt_ramified (L v) b A g
    · rw [φW_N L b W hS]
      by_cases hT : (⟨v, hS⟩ : SymplecticTransfer.Pf k D.S) ∈ T
      · exact hAv _ A (h2 _ hT) g
      · obtain ⟨s, u, bb⟩ := gv _ hT
        exact exists_LH_of_LK (nrm hl hW _) (loc_good hl hW _ s u bb h1) zero_le_one g
theorem finiteWhittaker_add₃ (L : D.L) (b) (x y) : fL L b (x + y) = fL L b x + fL L b y := funext fun a => by simp [fL, add_mul]
theorem finiteWhittaker_smul₃ (L : D.L) (b) (c : ℂ) (x) : fL L b (c • x) = c • fL L b x := funext fun a => by simp [fL, mul_assoc]
theorem finiteWhittaker_zero₃ (L : D.L) (b) : fL L b 0 = 0 := funext fun a => by simp [fL]
theorem hasFiniteGauge_finiteWhittaker (hl : LF D) (L : D.L) (b) {ξ} (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ)) : ∃ A₀ : ℕ, ∀ A, A₀ ≤ A → HasFiniteGauge A (fL L b ξ) :=
  Pif_ind (p := fun ξ => ∃ A₀ : ℕ, ∀ A, A₀ ≤ A → HasFiniteGauge A (fL L b ξ)) (fun W hW => pure_fg hl L b hW)
    ⟨0, fun A _ => by rw [finiteWhittaker_zero₃]; exact HasFiniteGauge.zero A⟩
    (fun x _ y _ ⟨a, ha⟩ ⟨c, hc⟩ => ⟨max a c, fun A hA => by
      rw [finiteWhittaker_add₃]; exact (ha A (le_trans (le_max_left _ _) hA)).add (hc A (le_trans (le_max_right _ _) hA))⟩)
    (fun c x _ ⟨a, ha⟩ => ⟨a, fun A hA => by rw [finiteWhittaker_smul₃]; exact (ha A hA).smul c⟩) hξ
end UnitaryConverseTheorem.Cp.LocalGauges
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.Cp
namespace LocalGauges
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicRepresentationsGL.Loc (cp continuous_localComponent₂ eventually_localComponent_mem_integral₂)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.FlathNumberField (jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular genericUnipotentCharacter χK finiteAdeleAddChar psi)
open SymplecticTransfer (rt rightTranslate_apply₂ FSmooth UniT supA)
variable {k : Fld} [NumberField k] {n : ℕ} {D : Dat k n}
theorem fs_mul {f g : GLFiniteAdeles k (n + 1) → ℂ} (hf : FSmooth f) (hg : FSmooth g) : FSmooth (f * g) := by
  refine SymplecticTransfer.smooth_of_eventually_rightTranslate_eq ?_
  filter_upwards [hf.mem_nhds (by simp), hg.mem_nhds (by simp)] with j a b
  funext x
  have e1 := congrFun a x
  have e2 := congrFun b x
  simp only [rightTranslate_apply₂] at e1 e2
  simp only [rightTranslate_apply₂, Pi.mul_apply, e1, e2]
theorem fs_w {u : AutomorphicTensorProduct.Pl k} {w : LocalGL₆ (n + 1) u → ℂ} (hs : FSmooth w) : FSmooth fun a : GLFiniteAdeles k (n + 1) => w (cp u a) := by
  refine SymplecticTransfer.smooth_of_eventually_rightTranslate_eq ?_
  filter_upwards [(hs.preimage (continuous_localComponent₂ u)).mem_nhds (by simp)] with j hj
  funext x
  have := congrFun hj (cp u x)
  simp only [rightTranslate_apply₂] at this ⊢
  rw [map_mul]; exact this
theorem fs_prod (L : D.L) (b) (T : Finset (AutomorphicTensorProduct.Pl k)) : FSmooth fun a : GLFiniteAdeles k (n + 1) => ∏ u ∈ T, (L u).w b (cp u a) := by
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact (SymplecticTransfer.FSmooth.zero (H := GLFiniteAdeles k (n + 1)) (X := ℂ)).comp (fun _ => (1 : ℂ))
  | insert v T hv ih =>
    have := fs_mul (fs_w ((L v).sm b)) ih
    simp only [Finset.prod_insert hv]
    exact this
theorem finiteWhittaker_smooth₃ (hl : LF D) (L : D.L) (b) {ξ} (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ)) : FSmooth (fL L b ξ) :=
  fs_mul (fsmooth_Pif hl.1 hξ) (fs_prod L b D.S)
theorem uniT_cp₂ {u : GLFiniteAdeles k (n + 1)} (hu : UniT u) (v : AutomorphicTensorProduct.Pl k) : UniT (cp v u) := RankinSelbergTheory.AsC.uni_map (ev v) hu
theorem superdiagonalSum_localComponent (u : GLFiniteAdeles k (n + 1)) (v : AutomorphicTensorProduct.Pl k) : supA (cp v u).val = ev v (supA u.val) := RankinSelbergTheory.AsC.superdiagSum_map (ev v) u.val
def ph (S : Finset (AutomorphicTensorProduct.Pl k)) (x : FiniteAdeles₄ k) : ℂ := ∏ᶠ v : SymplecticTransfer.Pf k S, pv x v.1
theorem restrictedTensor_unipotent_mul (hl : LF D) {ξ} (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ)) {u : GLFiniteAdeles k (n + 1)} (hu : UniT u) (g) :
    ξ (u * g) = ph D.S (supA u.val) * ξ g := by
  refine Pif_ind (p := fun ξ => ξ (u * g) = ph D.S (supA u.val) * ξ g) (fun W hW => ?_) (by simp)
    (fun x _ y _ a b => by simp only [Pi.add_apply, a, b, mul_add])
    (fun c x _ a => by simp only [Pi.smul_apply, a, smul_eq_mul]; ring) hξ
  have f1 : (Function.mulSupport fun v : SymplecticTransfer.Pf k D.S => pv (supA u.val) v.1).Finite :=
    (finite_mulSupport_localAddChar _).preimage Subtype.val_injective.injOn
  rw [productOutside_def, productOutside_def, ph, ← finprod_mul_distrib f1 (finite_mulSupport_local_factors hW.2 g)]
  refine finprod_congr fun v => ?_
  rw [map_mul, whittaker_unipotent_mul_of_pure₂ hl hW v _ (uniT_cp₂ hu v.1), superdiagonalSum_localComponent]; rfl
theorem finiteWhittaker_unipotent_mul₂ (hl : LF D) (L : D.L) (b) {ξ} (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ)) {u : GLFiniteAdeles k (n + 1)} (hu : UniT u) (g) :
    fL L b ξ (u * g) = ((finiteAdeleAddChar (supA u.val) : Circle) : ℂ) * fL L b ξ g := by
  have e : ∏ w ∈ D.S, (L w).w b (cp w (u * g)) = (∏ w ∈ D.S, pv (supA u.val) w) * ∏ w ∈ D.S, (L w).w b (cp w g) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [map_mul, (L w).wh b _ (uniT_cp₂ hu w), superdiagonalSum_localComponent]; rfl
  rw [fL, fL, restrictedTensor_unipotent_mul hl hξ hu, e, finiteAddChar_eq_finprod, finprod_split D.S (finite_mulSupport_localAddChar _), ph]
  ring
theorem globalWhittakerProduct_apply₂ (L : D.L) (b W ξ) (g : G k (n + 1)) : GlobalWhittakerProduct₂ L b W ξ g = W g.1 * fL L b ξ g.2 := by
  rw [GlobalWhittakerProduct₂, fL, mul_assoc]
theorem gauge_nonneg₂ (A M : ℕ) (t : RankinSelbergTheory.ArchimedeanGL₃ k (n + 1)) : 0 ≤ TotallyRealFunctoriality.gau A M t :=
  mul_nonneg (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
    (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
theorem pow_aux {x : ℝ} (hx : 0 ≤ x) {A A₁ : ℕ} (h : A₁ ≤ A) (M : ℕ) :
    x ^ A * (1 + x) ^ M ≤ x ^ A₁ * (1 + x) ^ (M + (A - A₁)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, pow_add, pow_add, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx (by linarith) d) (by positivity)
theorem gauge_le_gauge_of_le {A A₁ : ℕ} (h : A₁ ≤ A) (M : ℕ) (t : RankinSelbergTheory.ArchimedeanGL₃ k (n + 1)) : TotallyRealFunctoriality.gau A M t ≤ TotallyRealFunctoriality.gau A₁ (M + (A - A₁)) t := by
  refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
    (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
  · exact Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => by positivity) fun w _ =>
      Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => pow_aux (norm_nonneg _) h M
  · exact Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => by positivity) fun w _ =>
      Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => pow_aux (norm_nonneg _) h M
theorem isGaugeBounded_globalWhittakerProduct (hl : LF D) (L : D.L) {W} (hW : W ∈ D.𝒲) {ξ} (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ)) (b) : IsGaugeBounded true (GlobalWhittakerProduct₂ L b W ξ) := by
  have hs := finiteWhittaker_smooth₃ hl L b hξ
  refine ⟨?_, fun u hu g => ?_, ?_, ?_⟩
  · have : GlobalWhittakerProduct₂ L b W ξ = fun g => W g.1 * fL L b ξ g.2 := funext (globalWhittakerProduct_apply₂ L b W ξ)
    rw [this]
    exact ((D.fam.cont W hW).comp continuous_fst).mul (hs.isLocallyConstant.continuous.comp continuous_snd)
  · obtain ⟨h1, h2⟩ := uni_parts hu
    rw [globalWhittakerProduct_apply₂, globalWhittakerProduct_apply₂, Prod.fst_mul, Prod.snd_mul, D.fam.wh W hW _ h1, finiteWhittaker_unipotent_mul₂ hl L b hξ h2]
    have : RankinSelbergTheory.χb k true (supA (jG u).val) = genericUnipotentCharacter u.1 * finiteAdeleAddChar (supA u.2.val) := chi_split u
    rw [this, RankinSelbergTheory.cb, if_pos rfl]
    ring
  · refine ⟨SymplecticTransfer.stab (fL L b ξ), SymplecticTransfer.iff_stab.1 hs, fun u hu g => ?_⟩
    rw [globalWhittakerProduct_apply₂, globalWhittakerProduct_apply₂, Prod.fst_mul, Prod.snd_mul]
    have := congrFun hu g.2
    rw [rightTranslate_apply₂] at this
    simp only [mul_one]
    rw [this]
  · obtain ⟨A₁, hA₁⟩ := D.fam.bd W hW
    obtain ⟨A₀, hF⟩ := hasFiniteGauge_finiteWhittaker hl L b hξ
    refine ⟨max A₁ A₀, fun Ω hΩ => ?_⟩
    obtain ⟨Lf, Cf, p, c0, hf⟩ := fg_cpt hs (hF _ (le_max_right _ _)) hΩ
    refine ⟨Lf, p, fun M => ?_⟩
    obtain ⟨C, B, h⟩ := hA₁ (M + (max A₁ A₀ - A₁))
    refine ⟨C * Cf, B, fun t g ht hd hg e => ?_⟩
    rw [globalWhittakerProduct_apply₂, Prod.fst_mul, Prod.snd_mul] at e
    obtain ⟨m1, m2⟩ := hf t.2 hd g.2 hg (right_ne_zero_of_mul e)
    refine ⟨m1, ?_⟩
    have l1 := h t.1 g.1 ht
    have l2 : ‖W (t.1 * g.1)‖ * TotallyRealFunctoriality.gau (max A₁ A₀) M t.1 ≤ C * hI (K := k) g ^ B :=
      (mul_le_mul_of_nonneg_left (gauge_le_gauge_of_le (le_max_left _ _) M t.1) (norm_nonneg _)).trans l1
    rw [globalWhittakerProduct_apply₂, Prod.fst_mul, Prod.snd_mul, norm_mul]
    have X : 0 ≤ (∏ i, af (rtF t.2 i)) ^ max A₁ A₀ := pow_nonneg (Finset.prod_nonneg fun _ _ => zero_le_af _) _
    calc ‖W (t.1 * g.1)‖ * ‖fL L b ξ (t.2 * g.2)‖ * TotallyRealFunctoriality.gau (max A₁ A₀) M t.1 * (∏ i, af (rtF t.2 i)) ^ max A₁ A₀
        = (‖W (t.1 * g.1)‖ * TotallyRealFunctoriality.gau (max A₁ A₀) M t.1) * (‖fL L b ξ (t.2 * g.2)‖ * (∏ i, af (rtF t.2 i)) ^ max A₁ A₀) := by ring
      _ ≤ (C * hI (K := k) g ^ B) * Cf := mul_le_mul l2 m2 (mul_nonneg (norm_nonneg _) X)
          ((mul_nonneg (norm_nonneg _) (gauge_nonneg₂ _ _ _)).trans l2)
      _ = C * Cf * hI (K := k) g ^ B := by ring
end LocalGauges
theorem gaugeBoundsOfLocalFamilies : GaugeBoundsOfLocalFamilies₂ := fun hLF hIn k _ n D L W hW ξ hξ b => by
  have hl : LocalGauges.LF D := hLF hIn k n D
  have h := LocalGauges.isGaugeBounded_globalWhittakerProduct hl L hW hξ b
  exact ⟨h, LocalGauges.isGaugeBounded_dualWhittaker h⟩
end UnitaryConverseTheorem.Cp
end
end
