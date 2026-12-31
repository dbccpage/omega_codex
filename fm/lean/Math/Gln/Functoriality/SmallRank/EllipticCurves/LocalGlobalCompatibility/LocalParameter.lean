import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.Statements
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.RankTwoParameters
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ExactParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.Basic
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.EigenvalueStatements
import Gln.Functoriality.SmallRank.Statements.CMFields.TensorSymmetricPowers
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
noncomputable section
namespace ModularityOverCMFields.LocalParameterDetOne
open WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
theorem tr_id {H : Subgroup G} (ρ : H →* Mat 2 ℂ) (d : ∀ w, (ρ w).det = 1) (g h : H) :
    (ρ (g * h)).trace + (ρ (g⁻¹ * h)).trace = (ρ g).trace * (ρ h).trace := by
  have e : ρ g * ρ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have a : ρ g⁻¹ = Matrix.adjugate (ρ g) := by
    have := congrArg (Matrix.adjugate (ρ g) * ·) e
    simp only [← mul_assoc, Matrix.adjugate_mul, d g, one_smul, one_mul, mul_one] at this
    exact this
  have e0 : ρ g⁻¹ 0 0 = ρ g 1 1 := by rw [a, Matrix.adjugate_fin_two]; simp
  have e1 : ρ g⁻¹ 0 1 = -ρ g 0 1 := by rw [a, Matrix.adjugate_fin_two]; simp
  have e2 : ρ g⁻¹ 1 0 = -ρ g 1 0 := by rw [a, Matrix.adjugate_fin_two]; simp
  have e3 : ρ g⁻¹ 1 1 = ρ g 0 0 := by rw [a, Matrix.adjugate_fin_two]; simp
  rw [map_mul, map_mul]
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, e0, e1, e2, e3]
  ring
theorem trace_mul_add_trace_inv_mul {H : Subgroup G} (ρ : H →* Mat 2 ℂ) (d : ∀ w, (ρ w).det = 1) {g h : G} (hg : g ∈ H) (hh : h ∈ H) :
    ch ρ (g * h) + ch ρ (g⁻¹ * h) = ch ρ g * ch ρ h := by
  have := tr_id ρ d ⟨g, hg⟩ ⟨h, hh⟩
  simp only [ch, subgroupExtendByZero_of_mem₂ _ hg, subgroupExtendByZero_of_mem₂ _ hh, subgroupExtendByZero_of_mem₂ _ (mul_mem hg hh), subgroupExtendByZero_of_mem₂ _ (mul_mem (inv_mem hg) hh)]
  exact this
theorem character_one_eq_two {H : Subgroup G} (ρ : H →* Mat 2 ℂ) : ch ρ 1 = 2 := by
  simp only [ch, subgroupExtendByZero_of_mem₂ _ (one_mem H)]
  show (ρ 1).trace = 2
  simp [map_one]
set_option backward.isDefEq.respectTransparency false in
theorem chP_of_mem_inertia {x : Pt} (φ : Par x) {g : G} (hg : g ∈ LocalInertiaGroup x.k x.P) :
    chP x φ g = (φ.map fun e : IrrF x × ℝ => e.1.1.1 g * ((e.1.2 : ℂ) + 1)).sum := by
  have W := LocalCoefficients.wlf.weil
  have e1 : chP x φ g = (φ.map fun e : IrrF x × ℝ => e.1.1.1 g * seg x e.1.2 e.2 g).sum := by
    have := map_multiset_sum (Pi.evalAddMonoidHom (fun _ : G => ℂ) g)
      (φ.map fun a : IrrF x × ℝ => a.1.1.1 * seg x a.1.2 a.2)
    rw [Multiset.map_map] at this
    exact this
  rw [e1]
  congr 1
  refine Multiset.map_congr rfl fun e _ => ?_
  congr 1
  simp only [seg, Finset.sum_apply, nrm_I W x _ hg, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  push_cast; ring
theorem eig_of {H : Subgroup G} {t : G → ℂ} (h1 : t 1 = 2)
    (hid : ∀ g ∈ H, ∀ h ∈ H, t (g * h) + t (g⁻¹ * h) = t g * t h) {g : G} (hg : g ∈ H) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ n : ℤ, t (g ^ n) = a ^ n + a⁻¹ ^ n := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (t g ^ 2 - 4) (n := 2) two_pos
  have ab : (t g + s) / 2 * ((t g - s) / 2) = 1 := by linear_combination (-1 / 4) * hs
  set a := (t g + s) / 2 with ha
  have a0 : a ≠ 0 := left_ne_zero_of_mul_eq_one ab
  have ai : a⁻¹ = (t g - s) / 2 := (eq_inv_of_mul_eq_one_right ab).symm
  have ts : t g = a + a⁻¹ := by rw [ai, ha]; ring
  have rr : ∀ n : ℤ, t (g ^ (n + 1)) + t (g ^ (n - 1)) = t g * t (g ^ n) := fun n => by
    have := hid g hg (g ^ n) (zpow_mem hg n)
    rwa [← zpow_one_add, ← zpow_neg_one, ← zpow_add, add_comm 1 n, neg_add_eq_sub] at this
  have ur : ∀ n : ℤ, (a ^ (n + 1) + a⁻¹ ^ (n + 1)) + (a ^ (n - 1) + a⁻¹ ^ (n - 1)) = (a + a⁻¹) * (a ^ n + a⁻¹ ^ n) := fun n => by
    have i0 : a⁻¹ ≠ 0 := inv_ne_zero a0
    rw [zpow_add₀ a0, zpow_add₀ i0, zpow_sub₀ a0, zpow_sub₀ i0, zpow_one, zpow_one, div_inv_eq_mul, div_eq_mul_inv]
    ring
  have key : ∀ n : ℤ, t (g ^ n) = a ^ n + a⁻¹ ^ n ∧ t (g ^ (n + 1)) = a ^ (n + 1) + a⁻¹ ^ (n + 1) := fun n => by
    induction n using Int.induction_on with
    | zero => simpa [h1, ts] using (by norm_num : (2 : ℂ) = 1 + 1)
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      have r := rr (i + 1)
      have u := ur (i + 1)
      simp only [add_sub_cancel_right] at r u
      rw [ih.1, ih.2, ts] at r
      linear_combination r - u
    | pred i ih =>
      refine ⟨?_, by simpa using ih.1⟩
      have r := rr (-i)
      have u := ur (-i)
      rw [ih.1, ih.2, ts] at r
      linear_combination r - u
  exact ⟨a, a0, fun n => (key n).1⟩
end ModularityOverCMFields.LocalParameterDetOne
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
noncomputable section
namespace ModularityOverCMFields.LocalParameterDetOne
open WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
open AutomorphicTensorProduct (cf)
open PolarisedDeformation (pt)
theorem wd_par (S : SupercuspidalCorrespondenceExists) (x : Pt) (π : Cusp x.k (Fin 2)) (cc : π.IsCC (Hecke.one x.k)) :
    ∃ ρ : x.W →* Mat 2 ℂ, ch ρ = chP x (Cusp.par x π) ∧ ∀ w, (ρ w).det = 1 := by
  obtain ⟨V, e⟩ := LocalCoefficients.Det.ex_wd (n := 2) (Cusp.par x π) ((LocalCoefficients.Det.parOps S 2 x π).2.2.2.2.1)
  obtain ⟨L1, -, -, -, -, L6, -⟩ := LocalCoefficients.locF_holds _ 2 π x.v
  have ct := (LocalCoefficients.wlf.par.chP x _ V).symm.trans (congrArg _ e)
  refine ⟨V.ρ, ct, fun w => ?_⟩
  have d := ((LocalCoefficients.recs S).1 x).cc _ _ _ 2 V.ρ L1.1 (L6 _ cc) V.smooth ct w
  rw [d, Hecke.loc_apply]; simp [Hecke.one]
theorem par_one {x : Pt} {φ : Par x} {N : Fld} (h : ∀ a ∈ φ, ∀ g ∈ LocalInertiaGroup x.k x.P, g ∈ Gal N → a.1.1.1 g = a.1.1.1 1)
    {g : G} (hg : g ∈ LocalInertiaGroup x.k x.P) (hN : g ∈ Gal N) : chP x φ g = chP x φ 1 := by
  rw [chP_of_mem_inertia φ hg, chP_of_mem_inertia φ (one_mem _)]
  congr 1
  exact Multiset.map_congr rfl fun e he => by rw [h e he g hg hN]
theorem kl_one (S : SupercuspidalCorrespondenceExists) (x : Pt) (π : Cusp x.k (Fin 2)) (cc : π.IsCC (Hecke.one x.k)) {N : Fld} (nm : (Gal N).Normal)
    (h : (π.loc x.v).Sph ∨ ∀ a ∈ Cusp.par (ptV x.k x.v) π, ∀ g ∈ LocalInertiaGroup x.k (ptV x.k x.v).P, g ∈ Gal N → a.1.1.1 g = a.1.1.1 1)
    {τ : G} (hτ : τ ∈ LocalInertiaGroup x.k x.P) (hN : τ ∈ Gal N) : chP x (Cusp.par x π) τ = 2 := by
  obtain ⟨ρ, ct, -⟩ := wd_par S x π cc
  have W := LocalCoefficients.wlf.weil
  have one : chP x (Cusp.par x π) 1 = 2 := by rw [← ct]; exact character_one_eq_two ρ
  rw [← one]
  rcases h with s | k
  · have u := (LocalCoefficients.Det.parOps S 2 x π).2.2.2.2.2.1.1 s
    exact par_one (N := N) (fun a ha g hg _ => by rw [(u a ha).2 g hg, (u a ha).2 1 (one_mem _)]) hτ hN
  set y := ptV x.k x.v with hy
  have m := W.mv y x le_rfl x.ov
  set c := WeilDeligneTheory.mv y x with hc
  have o : Ov y x c := ⟨le_rfl, m.1, m.2⟩
  have T : GaloisRepresentationBasics.Tr c y.k x.k := fun g => ⟨fun h => mul_mem (mul_mem m.1 h) (inv_mem m.1), fun h => by
    have := mul_mem (mul_mem (inv_mem m.1) h) m.1
    simpa [mul_assoc] using this⟩
  have e : Cusp.par x π = resP y x c (Cusp.par y π) :=
    (LocalCoefficients.Det.parOps S 2 y π).2.2.2.2.2.2 x c (RingEquiv.refl _) π m.2 (fun a => (mem_Gal.1 m.1 a a.2).symm) (isConj_refl π)
  rw [e, LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.paramChar_transport m.2 T, restrictConjCharacter_of_mem ((W.le x).1 hτ), restrictConjCharacter_of_mem (one_mem _)]
  have i : c⁻¹ * τ * c ∈ LocalInertiaGroup y.k y.P := o.memI.1 (o.leI hτ)
  have n : c⁻¹ * τ * c ∈ Gal N := by simpa using nm.conj_mem _ hN c⁻¹
  rw [par_one k i n]
  simp only [inv_mul_cancel, mul_one]
  rfl
theorem kl_all (S : SupercuspidalCorrespondenceExists) (K : Fld) [NumberField K] (π : Cusp K (Fin 2)) (cc : π.IsCC (Hecke.one K)) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ GalOver ⊥ N ∧ ∀ P hP, ∀ τ ∈ Ine P ⊓ Gal K, τ ∈ Gal N →
      chP (pt K P hP) (Cusp.par (pt K P hP) π) τ = 2 := by
  have fin : {v | ¬ (π.loc v).Sph}.Finite := BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π
  have := fin.to_subtype
  choose N₀ a nn b using fun v : {v | ¬ (π.loc v).Sph} => TotallyRealModularity.FrobeniusRootsBaseChange.kill (Cusp.par (ptV K v.1) π)
  obtain ⟨N, fN, nm, l⟩ := exists_big (fun v : {v | ¬ (π.loc v).Sph} => N₀ v) fun v => a v
  refine ⟨N, fN, ⟨bot_le, fun g _ h hh => nm.conj_mem h hh g⟩, fun P hP τ hτ hN => ?_⟩
  refine kl_one S (pt K P hP) π cc nm ?_ hτ hN
  by_cases s : (π.loc (pt K P hP).v).Sph
  · exact .inl s
  · exact .inr fun c hc g hg e => b ⟨_, s⟩ c hc g hg (l ⟨_, s⟩ e)
theorem localParameterDetOne_of_supercuspidal (S : SupercuspidalCorrespondenceExists) : ModularityOverCMFields.Z.LocalParameterDetOne₂ := by
  intro K _ π cc
  have e : ∀ P hP, ModularityOverCMFields.Z.tr π P hP = chP (pt K P hP) (Cusp.par (pt K P hP) π) := fun P hP => by
    show chP _ (LocalLanglandsCorrespondence.parI _ _) = _
    rw [show LocalLanglandsCorrespondence.parI (pt K P hP) {cf π two_pos} = Cusp.par (pt K P hP) π from Multiset.singleton_bind _ _]
  have W := LocalCoefficients.wlf.weil
  refine ⟨fun P hP => ?_, ?_⟩
  · obtain ⟨ρ, ct, d⟩ := wd_par S (pt K P hP) π cc
    have e' : ModularityOverCMFields.Z.tr π P hP = ch ρ := (e P hP).trans ct.symm
    have hid : ∀ g ∈ WW K P, ∀ h ∈ WW K P, ModularityOverCMFields.Z.tr π P hP (g * h) + ModularityOverCMFields.Z.tr π P hP (g⁻¹ * h) =
        ModularityOverCMFields.Z.tr π P hP g * ModularityOverCMFields.Z.tr π P hP h := fun g hg h hh => by
      rw [e']; exact trace_mul_add_trace_inv_mul ρ d hg hh
    have h1 : ModularityOverCMFields.Z.tr π P hP 1 = 2 := by rw [e']; exact character_one_eq_two ρ
    refine ⟨fun g hg => ?_, hid, fun g d D => ?_, (W.le (pt K P hP)).1⟩
    · obtain ⟨a, a0, h⟩ := eig_of h1 hid hg
      exact ⟨a, a0, h⟩
    · exact (W.mem (pt K P hP) g).2 ⟨d, D.1, d, 0, by simp, fun x => by simp only [pow_zero, pow_one]; exact D.2 x⟩
  · obtain ⟨N, f, n, k⟩ := kl_all S K π cc
    exact ⟨N, f, n, fun P hP τ hτ hN => by rw [e P hP]; exact k P hP τ hτ hN⟩
end ModularityOverCMFields.LocalParameterDetOne
end
end
section
noncomputable section
namespace ModularityOverCMFields.Z
theorem localParameterDetOne_of (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) : LocalParameterDetOne₂ := ModularityOverCMFields.LocalParameterDetOne.localParameterDetOne_of_supercuspidal S
end ModularityOverCMFields.Z
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
noncomputable section
namespace ModularityOverCMFields.TraceInvarianceTemperedness
open WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc

theorem fricke (A B : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.det = 1) (hB : B.det = 1) :
    (A * B * A.adjugate * B.adjugate).trace =
      A.trace ^ 2 + B.trace ^ 2 + (A * B).trace ^ 2 - A.trace * B.trace * (A * B).trace - 2 := by
  rw [Matrix.det_fin_two] at hA hB
  simp only [Matrix.trace_fin_two, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  linear_combination ((A 0 0 + A 1 1) ^ 2 - 2) * hB +
    ((B 0 0 + B 1 1) ^ 2 - 2 * (B 0 0 * B 1 1 - B 0 1 * B 1 0)) * hA

theorem inv_adj {H : Subgroup G} (ρ : H →* Mat 2 ℂ) (d : ∀ w, (ρ w).det = 1) (g : H) :
    ρ g⁻¹ = (ρ g).adjugate := by
  have e : ρ g * ρ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have := congrArg ((ρ g).adjugate * ·) e
  simp only [← mul_assoc, Matrix.adjugate_mul, d g, one_smul, one_mul, mul_one] at this
  exact this

theorem tr_inv {H I : Subgroup G} (ρ : H →* Mat 2 ℂ) (d : ∀ w, (ρ w).det = 1) (hI : I ≤ H)
    (nI : ∀ w ∈ H, ∀ τ ∈ I, w * τ * w⁻¹ ∈ I) (t2 : ∀ τ ∈ I, ch ρ τ = 2) {w τ : G} (hw : w ∈ H) (hτ : τ ∈ I) :
    ch ρ (τ * w) = ch ρ w := by
  have hτ' := hI hτ
  have key : ∀ g (hg : g ∈ H), ch ρ g = (ρ ⟨g, hg⟩).trace := fun g hg => by
    simp only [ch, subgroupExtendByZero_of_mem₂ _ hg] <;> rfl
  have c : τ * w * τ⁻¹ * w⁻¹ ∈ I := by
    have := mul_mem hτ (nI w hw _ (inv_mem hτ))
    simpa [mul_assoc] using this
  have e := t2 _ c
  have t := t2 τ hτ
  have m : (⟨τ * w * τ⁻¹ * w⁻¹, hI c⟩ : H) = ⟨τ, hτ'⟩ * ⟨w, hw⟩ * (⟨τ, hτ'⟩ : H)⁻¹ * (⟨w, hw⟩ : H)⁻¹ := rfl
  rw [key _ (hI c), m] at e
  rw [key _ hτ'] at t
  rw [key _ (mul_mem hτ' hw), key _ hw]
  change (ρ (⟨τ, hτ'⟩ * ⟨w, hw⟩)).trace = (ρ ⟨w, hw⟩).trace
  rw [map_mul, map_mul, map_mul, inv_adj ρ d, inv_adj ρ d, fricke _ _ (d _) (d _), t, ← map_mul] at e
  have : ((ρ (⟨τ, hτ'⟩ * ⟨w, hw⟩)).trace - (ρ ⟨w, hw⟩).trace) ^ 2 = 0 := by linear_combination e
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

end ModularityOverCMFields.TraceInvarianceTemperedness
end
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
noncomputable section
namespace ModularityOverCMFields.ExponentGrowthBound
open WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
theorem irr_bdd {k : Fld} {P : Ideal Zb} (a : BoundedIrreducibleWeilCharacter k P) : ∃ B : ℝ, 0 ≤ B ∧ ∀ g, ‖a.1 g‖ ≤ B := by
  obtain ⟨n, ρ, -, -, ⟨C, hC⟩, e⟩ := a.2
  refine ⟨n * |C|, by positivity, fun g => ?_⟩
  rw [e, ch, subgroupExtendByZero₃]
  split_ifs with h
  · refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ |C| fun i _ => (hC _ i i).trans (le_abs_self C)).trans ?_
    simp
  · simpa using (by positivity : 0 ≤ (n : ℝ) * |C|)
theorem sum_bd {x : Pt} {g : G} {d : ℕ} (hq : 1 < x.q) (d0 : 0 < d)
    (hdeg : ∀ n : ℕ, deg x.k x.P (g ^ n) = n * d) (φ : Par x) :
    (∀ c ∈ φ, |c.2| < 1 / 2) → (∀ c ∈ φ, c.1.2 = 0) →
    ∃ C s : ℝ, 0 ≤ C ∧ 1 ≤ s ∧ s ^ 2 < (x.q : ℝ) ^ d ∧ ∀ n : ℕ, ‖chP x φ (g ^ n)‖ ≤ C * s ^ n := by
  have Q1 : (1 : ℝ) < x.q := by exact_mod_cast hq
  have Q0 : (0 : ℝ) < x.q := by linarith
  induction φ using Multiset.induction_on with
  | empty =>
    intro _ _
    refine ⟨0, 1, le_rfl, le_rfl, ?_, fun n => by simp [chP]⟩
    rw [one_pow]
    exact one_lt_pow₀ Q1 d0.ne'
  | cons c φ ih =>
    intro h1 h2
    obtain ⟨C, s, C0, s1, s2, hb⟩ := ih (fun e he => h1 e (Multiset.mem_cons_of_mem he))
      fun e he => h2 e (Multiset.mem_cons_of_mem he)
    obtain ⟨B, B0, hB⟩ := irr_bdd c.1.1
    have ht := h1 c (Multiset.mem_cons_self _ _)
    have hj := h2 c (Multiset.mem_cons_self _ _)
    set t := c.2 with htd
    set s' := (x.q : ℝ) ^ ((d : ℝ) * |t|) with hs'
    have s'1 : 1 ≤ s' := Real.one_le_rpow Q1.le (by positivity)
    have s'2 : s' ^ 2 < (x.q : ℝ) ^ d := by
      rw [hs', ← Real.rpow_natCast, ← Real.rpow_mul Q0.le, ← Real.rpow_natCast]
      refine Real.rpow_lt_rpow_of_exponent_lt Q1 ?_
      have : (0 : ℝ) < d := by exact_mod_cast d0
      push_cast
      nlinarith
    refine ⟨B + C, max s s', by positivity, le_max_of_le_left s1, ?_, fun n => ?_⟩
    · rcases max_cases s s' with h | h <;> rw [h.1] <;> assumption
    · have e : chP x (c ::ₘ φ) (g ^ n) = c.1.1.1 (g ^ n) * nrm x.k x.P (t : ℂ) (g ^ n) + chP x φ (g ^ n) := by
        simp only [chP, Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, Pi.mul_apply, hj, seg]
        simp [htd]
      have nb : ‖nrm x.k x.P (t : ℂ) (g ^ n)‖ ≤ s' ^ n := by
        rw [nrm, Complex.norm_natCast_cpow_of_pos (lt_trans one_pos hq), hdeg, hs', ← Real.rpow_natCast, ← Real.rpow_mul Q0.le]
        refine Real.rpow_le_rpow_of_exponent_le Q1.le ?_
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        have : (0 : ℝ) ≤ (n : ℝ) * d := by positivity
        push_cast
        simp
        nlinarith [le_abs_self t]
      rw [e]
      have m1 : s' ^ n ≤ max s s' ^ n := pow_le_pow_left₀ (by linarith) (le_max_right _ _) n
      have m2 : s ^ n ≤ max s s' ^ n := pow_le_pow_left₀ (by linarith) (le_max_left _ _) n
      calc _ ≤ ‖c.1.1.1 (g ^ n)‖ * ‖nrm x.k x.P (t : ℂ) (g ^ n)‖ + ‖chP x φ (g ^ n)‖ := by
            rw [← norm_mul]; exact norm_add_le _ _
        _ ≤ B * max s s' ^ n + C * max s s' ^ n := by
            gcongr
            · exact hB _
            · exact nb.trans m1
            · exact (hb n).trans (by gcongr)
        _ = _ := by ring
theorem no_big {b : ℂ} {D C s : ℝ} (D1 : 1 < D) (hb : ‖b‖ ^ 2 = D) (C0 : 0 ≤ C) (s1 : 1 ≤ s) (s2 : s ^ 2 < D)
    (h : ∀ n : ℕ, ‖b ^ n + b⁻¹ ^ n‖ ≤ C * s ^ n) : False := by
  set r := ‖b‖ with hr
  have r0 : 0 ≤ r := norm_nonneg _
  have sr : s < r := lt_of_pow_lt_pow_left₀ 2 r0 (by rw [hb]; exact s2)
  have r1 : 1 < r := by linarith
  have s0 : 0 < s := by linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C + 1) ((one_lt_div s0).2 sr)
  have h1 : r ^ n ≤ ‖b ^ n + b⁻¹ ^ n‖ + 1 := by
    have e : r ^ n = ‖(b ^ n + b⁻¹ ^ n) - b⁻¹ ^ n‖ := by simp [hr]
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    gcongr
    rw [norm_pow, norm_inv]
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ r1.le)
  have h2 : (1 : ℝ) ≤ s ^ n := one_le_pow₀ s1
  have h3 : r ^ n ≤ (C + 1) * s ^ n := by nlinarith [h n]
  rw [div_pow, lt_div_iff₀ (by positivity)] at hn
  linarith
theorem sq_norm {a : ℂ} {D : ℝ} {E : ℂ} (hE : ‖E‖ = D) (D0 : 0 ≤ D) {f : ℕ} (f0 : 0 < f) (h : (a ^ 2) ^ f = E ^ f) : ‖a‖ ^ 2 = D := by
  have := congrArg (fun z : ℂ => ‖z‖) h
  rw [norm_pow, norm_pow, norm_pow, hE] at this
  exact (pow_left_inj₀ (by positivity) D0 f0.ne').1 this
end ModularityOverCMFields.ExponentGrowthBound
end
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
noncomputable section
namespace ModularityOverCMFields.ExponentGrowthBound
open WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
open AutomorphicTensorProduct (cf)
open PolarisedDeformation (pt)
theorem st_eig {x : Pt} {b : BoundedIrreducibleWeilCharacter x.k x.P} {t : ℝ} (b1 : b.1 1 = 1) {g : G} (hg : g ∈ x.W) {d : ℕ}
    (hd : deg x.k x.P g = d) {a : ℂ} (a0 : a ≠ 0) (tr : ∀ n : ℤ, ((b.1 : G → ℂ) * seg x 1 (t : ℂ)) (g ^ n) = a ^ n + a⁻¹ ^ n) :
    a ^ 2 = (x.q : ℂ) ^ d ∨ a⁻¹ ^ 2 = (x.q : ℂ) ^ d := by
  have W := LocalCoefficients.wlf.weil
  have hq : ((x.q : ℕ) : ℂ) ≠ 0 := by
    have := (W.phi x).2.2.1
    exact_mod_cast (by omega : x.q ≠ 0)
  set A := nrm x.k x.P ((t : ℂ) + 1 / 2) g with hA
  set B := nrm x.k x.P ((t : ℂ) - 1 / 2) g with hB
  have hs : ∀ h, seg x 1 (t : ℂ) h = nrm x.k x.P ((t : ℂ) + 1 / 2) h + nrm x.k x.P ((t : ℂ) - 1 / 2) h := fun h => by
    simp only [seg, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Finset.sum_apply]
    congr 2 <;> norm_num
    ring_nf
  have nn : ∀ z : ℂ, nrm x.k x.P z (g * g) = nrm x.k x.P z g ^ 2 := fun z => by
    rw [nrm, nrm, W.mul x _ hg _ hg, sq, ← Complex.cpow_add _ _ hq]
    push_cast; ring_nf
  have t1 := tr 1
  have t2 := tr 2
  rw [zpow_one, Pi.mul_apply, hs, zpow_one, zpow_one] at t1
  have e2 : g ^ (2 : ℤ) = g * g := by rw [zpow_ofNat, sq]
  rw [e2, Pi.mul_apply, hs, nn, nn, TotallyRealModularity.FrobeniusRootsBaseChange.hom1 b b1 _ hg _ hg, zpow_ofNat, zpow_ofNat] at t2
  set u := b.1 g with hu
  have AB : A = (x.q : ℂ) ^ d * B := by
    rw [hA, hB, nrm, nrm, hd, ← Complex.cpow_natCast, ← Complex.cpow_add _ _ hq]
    congr 1
    push_cast; ring
  have t1' : u * (A + B) = a + a⁻¹ := t1
  have t2' : u * u * (A ^ 2 + B ^ 2) = a ^ 2 + a⁻¹ ^ 2 := t2
  have aa : a * a⁻¹ = 1 := mul_inv_cancel₀ a0
  have P1 : (u * A) * (u * B) = 1 := by
    linear_combination (1 / 2) * (u * (A + B) + (a + a⁻¹)) * t1' - (1 / 2) * t2' + aa
  have R : (a - u * A) * (a - u * B) = 0 := by
    linear_combination (-a) * t1' + P1 - aa
  rcases mul_eq_zero.1 R with h | h
  · left
    have h' : a = u * A := sub_eq_zero.1 h
    rw [h']
    calc (u * A) ^ 2 = (u * A) * (u * B) * (x.q : ℂ) ^ d := by rw [AB]; ring
      _ = _ := by rw [P1, one_mul]
  · right
    have h' : a = u * B := sub_eq_zero.1 h
    have : a⁻¹ = u * A := by
      rw [h']; exact inv_eq_of_mul_eq_one_right (by rw [mul_comm]; exact P1)
    rw [this]
    calc (u * A) ^ 2 = (u * A) * (u * B) * (x.q : ℂ) ^ d := by rw [AB]; ring
      _ = _ := by rw [P1, one_mul]
theorem core {x : Pt} {φ : Par x} (dim : parameterDim φ = 2) (sm : SymmetricPowerDeduction.Loc.Small φ) {g : G} (hg : g ∈ x.W) {d : ℕ} (d0 : 0 < d)
    (hd : deg x.k x.P g = d) {a : ℂ} (a0 : a ≠ 0) (tr : ∀ n : ℤ, chP x φ (g ^ n) = a ^ n + a⁻¹ ^ n)
    (hy : ∃ f : ℕ, 0 < f ∧ ((a ^ 2) ^ f = ((x.q : ℂ) ^ d) ^ f ∨ (a⁻¹ ^ 2) ^ f = ((x.q : ℂ) ^ d) ^ f)) :
    a ^ 2 = (x.q : ℂ) ^ d ∨ a⁻¹ ^ 2 = (x.q : ℂ) ^ d := by
  have W := LocalCoefficients.wlf.weil
  by_cases hj : ∃ c ∈ φ, c.1.2 ≠ 0
  · obtain ⟨c, hc, j⟩ := hj
    obtain ⟨e1, e2, e3⟩ := TotallyRealModularity.FrobeniusRootsBaseChange.shape dim hc j
    obtain ⟨⟨b, j0⟩, t0⟩ := c
    obtain rfl : j0 = 1 := e2
    refine st_eig (b := b) (t := t0) e3 hg hd a0 fun n => ?_
    rw [← tr n, e1]
    exact (congrFun (TotallyRealModularity.FrobeniusRootsBaseChange.chP_singleton_eq_mul_seg x b 1 t0) _).symm
  exfalso
  have hj' : ∀ c ∈ φ, c.1.2 = 0 := fun c hc => by_contra fun j => hj ⟨c, hc, j⟩
  have hq := (W.phi x).2.2.1
  have Q1 : (1 : ℝ) < x.q := by exact_mod_cast hq
  have D1 : (1 : ℝ) < (x.q : ℝ) ^ d := one_lt_pow₀ Q1 d0.ne'
  have hdeg : ∀ n : ℕ, deg x.k x.P (g ^ n) = n * d := fun n => by
    induction n with
    | zero => simpa using ((W.ker x 1 (one_mem _)).1).2 (one_mem _)
    | succ n ih =>
      rw [pow_succ, W.mul x _ (pow_mem hg n) _ hg, ih, hd]
      push_cast; ring
  obtain ⟨C, s, C0, s1, s2, hb⟩ := sum_bd hq d0 hdeg φ sm hj'
  have tn : ∀ n : ℕ, chP x φ (g ^ n) = a ^ n + a⁻¹ ^ n := fun n => by
    simpa using tr n
  have nE : ‖((x.q : ℂ) ^ d)‖ = (x.q : ℝ) ^ d := by simp
  obtain ⟨f, f0, h | h⟩ := hy
  · exact no_big D1 (sq_norm nE (by positivity) f0 h) C0 s1 s2 fun n => by rw [← tn]; exact hb n
  · refine no_big (b := a⁻¹) D1 (sq_norm nE (by positivity) f0 h) C0 s1 s2 fun n => ?_
    rw [inv_inv, add_comm, ← tn]; exact hb n
theorem small_x (S : SupercuspidalCorrespondenceExists) (hs : TotallyRealFunctoriality.SmallExponentRigidity) (x : Pt) (π : Cusp x.k (Fin 2)) (u : π.Unitary) : SymmetricPowerDeduction.Loc.Small (Cusp.par x π) := by
  have W := LocalCoefficients.wlf.weil
  set y := ptV x.k x.v with hy
  have m := W.mv y x le_rfl x.ov
  have e : Cusp.par x π = resP y x (WeilDeligneTheory.mv y x) (Cusp.par y π) :=
    (LocalCoefficients.Det.parOps S 2 y π).2.2.2.2.2.2 x _ (RingEquiv.refl _) π m.2 (fun a => (mem_Gal.1 m.1 a a.2).symm) (isConj_refl π)
  have sm : SymmetricPowerDeduction.Loc.Small (Cusp.par y π) := ((hs S).2 x.k (⟨⟨2, π⟩, two_pos⟩ : AutomorphicTensorProduct.CF x.k) x.v u).1
  intro c hc
  rw [e] at hc
  obtain ⟨b, hb, -, -, rfl⟩ := TotallyRealModularity.FrobeniusRootsBaseChange.res_mem hc
  exact sm b hb
end ModularityOverCMFields.ExponentGrowthBound
namespace ModularityOverCMFields.Zz
theorem unitaryGenericParameterEigenvalue_of (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (hs : TotallyRealFunctoriality.SmallExponentRigidity) : UnitaryGenericParameterEigenvalue := by
  intro K _ _ π w P hP g d a D d0 E _ hy
  have W := LocalCoefficients.wlf.weil
  set x := PolarisedDeformation.pt K P hP with hx
  have tE : ModularityOverCMFields.Z.tr π P hP = WeilDeligneTheory.chP x (AutomorphicRepresentationsGL.Cusp.par x π) := by
    show WeilDeligneTheory.chP _ (LocalLanglandsCorrespondence.parI _ _) = _
    rw [show LocalLanglandsCorrespondence.parI x {AutomorphicTensorProduct.cf π two_pos} = AutomorphicRepresentationsGL.Cusp.par x π from Multiset.singleton_bind _ _]
  have hg : WeilDeligneTheory.IsDeg K P g d := ⟨D.1, d, 0, by simp, fun z => by simp only [pow_zero, pow_one]; exact D.2 z⟩
  have gw : g ∈ x.W := (W.mem x g).2 ⟨d, hg⟩
  have dg := W.uniq x g d hg
  exact ModularityOverCMFields.ExponentGrowthBound.core ((LocalCoefficients.Det.parOps S 2 x π).2.2.2.2.1) (ModularityOverCMFields.ExponentGrowthBound.small_x S hs x π w.1) gw d0 dg E.1
    (fun n => by rw [← tE]; exact E.2 n) hy
end ModularityOverCMFields.Zz
end
end
