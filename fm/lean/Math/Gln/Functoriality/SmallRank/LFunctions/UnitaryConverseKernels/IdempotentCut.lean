import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.Hypotheses
import Gln.ForMathlib.Compatibility.Lemmas
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.FiniteSupportCount
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.Minors
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.WhittakerLaws
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
namespace KernelLocalCharacters
open UnitaryLift (GG mat mkU oddFormMatrix_mul_self OddFormMatrix oddUnitaryMap OddUnitaryBorelRadical)
section gen
variable {A B : Type} [CommRing A] [StarRing A] [CommRing B] [StarRing B] {n : ℕ}
theorem cut_unit {ι : Type} [Fintype ι] [DecidableEq ι] (e : A) (he : e * e = e) (hs : star e = e)
    (S M : Matrix ι ι A) (hM : M * S * Mᴴ = S) :
    (e • M + (1 - e) • 1) * S * (e • M + (1 - e) • 1)ᴴ = S := by
  have h1 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he, sub_self]
  have h2 : (1 - e) * e = 0 := by rw [mul_comm, h1]
  have h3 : (1 - e) * (1 - e) = 1 - e := by rw [sub_mul, one_mul, h1, sub_zero]
  have hs' : star (1 - e) = 1 - e := by rw [star_sub, star_one, hs]
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, hs, hs', conjTranspose_one]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hM]
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, he, h1, h2, h3, zero_smul, zero_smul, add_zero,
    zero_add, ← add_smul, add_sub_cancel, one_smul]
def cut (e : A) (he : e * e = e) (hs : star e = e) (g : GG n A) : GG n A :=
  mkU oddFormMatrix_mul_self (e • mat g + (1 - e) • 1) (cut_unit e he hs _ _ g.2)
variable {e : A} {he : e * e = e} {hs : star e = e}
theorem mat_cut (g : GG n A) : mat (cut e he hs g) = e • mat g + (1 - e) • 1 := rfl
theorem rG_cut_apply (g : GG n A) (a b : Fin (2 * n + 1)) :
    (rG (cut e he hs g)).val a b = e * (rG g).val a b + (1 - e) * (1 : Matrix _ _ A) a b := by
  rw [reindexGL_val_apply, reindexGL_val_apply, mat_cut]
  simp [Matrix.one_apply]
theorem map_cut_of_map_eq_one (f : A →+* B) (hf : ∀ x, f (star x) = star (f x)) (h1 : f e = 1) (g : GG n A) :
    oddUnitaryMap f hf (cut e he hs g) = oddUnitaryMap f hf g := Subtype.ext (Units.ext (by
  show (mat (cut e he hs g)).map f = (mat g).map f
  ext i j; simp [mat_cut, h1]))
theorem map_cut_of_map_eq_zero (f : A →+* B) (hf : ∀ x, f (star x) = star (f x)) (h0 : f e = 0) (g : GG n A) :
    oddUnitaryMap f hf (cut e he hs g) = 1 := Subtype.ext (Units.ext (by
  show (mat (cut e he hs g)).map f = 1
  ext i j; simp [mat_cut, h0, Matrix.one_apply]; split_ifs <;> simp [h0]))
theorem cut_mem_unipotent {g : GG n A} (hg : g ∈ OddUnitaryBorelRadical n A) : cut e he hs g ∈ OddUnitaryBorelRadical n A := mem_NG_iff_unitriangular_reindex.2 fun i j h => by
  rw [rG_cut_apply, mem_NG_iff_unitriangular_reindex.1 hg i j h]; ring
theorem unipotentArg_cut (g : GG n A) : UnitaryLift.whittakerArgument (cut e he hs g) = e * UnitaryLift.whittakerArgument g := by
  rw [superdiagSum_eq_sum_lo, superdiagSum_eq_sum_lo, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rG_cut_apply, one_apply_ne (by simp [Fin.ext_iff, lo])]; ring
end gen
section ad
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC)
open UnitaryLift (V Ov orb cP prA RealSubfieldPlacesOutside)
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
def eS (S : Finset (Pl E)) : AdeleRingProduct E := (1, ∑ v ∈ S, AutomorphicRepresentationsGL.upd v 0 1)
open Classical in
theorem eval_semilocalIdempotent (S : Finset (Pl E)) (w : Pl E) : AutomorphicRepresentationsGL.ev w (eS S).2 = if w ∈ S then 1 else 0 := by
  show AutomorphicRepresentationsGL.ev w (∑ v ∈ S, AutomorphicRepresentationsGL.upd v 0 ((fun _ => (1 : Fv E _)) v)) = _
  rw [ev_sum]
theorem semilocalIdempotent_mul_self (S : Finset (Pl E)) : eS S * eS S = eS S :=
  Prod.ext (one_mul _) (AutomorphicRepresentationsGL.ext_ev fun w => by
    rw [Prod.snd_mul, map_mul, eval_semilocalIdempotent]; split_ifs <;> simp)
theorem star_semilocalIdempotent {S : Finset (Pl E)} (hS : ∀ w ∈ S, cP w ∈ S) : star (eS S) = eS S := by
  refine Prod.ext (star_one _) (AutomorphicRepresentationsGL.ext_ev fun w => ?_)
  have e : AutomorphicRepresentationsGL.ev w (star (eS S).2) = DefiniteUnitaryGroup.cw (UnitaryLift.cA E) (AutomorphyLiftingStatement.cPl_cPl w) (AutomorphicRepresentationsGL.ev (cP w) (eS S).2) :=
    DefiniteUnitaryGroup.c_apply (UnitaryLift.cA E) (AutomorphyLiftingStatement.cPl_cPl w) _
  have hw : cP w ∈ S ↔ w ∈ S := ⟨fun h => AutomorphyLiftingStatement.cPl_cPl w ▸ hS _ h, hS w⟩
  show AutomorphicRepresentationsGL.ev w (star (eS S).2) = _
  rw [e, eval_semilocalIdempotent, eval_semilocalIdempotent]
  by_cases h : w ∈ S
  · rw [if_pos (hw.2 h), if_pos h, map_one]
  · rw [if_neg (mt hw.1 h), if_neg h, map_zero]
theorem complexEval_semilocalIdempotent (S : Finset (Pl E)) (x : AutomorphicRepresentationsGL.CP E) : eC x (eS S) = 1 := rfl
theorem localProj_semilocalIdempotent_eq_one {S : Finset (Pl E)} {v : V E} (h : ∀ w ∈ v.1, w ∈ S) : prA v (eS S) = 1 := funext fun w => by
  show AutomorphicRepresentationsGL.ev w.1 (eS S).2 = 1
  rw [eval_semilocalIdempotent, if_pos (h w.1 w.2)]
theorem localProj_semilocalIdempotent_eq_zero {S : Finset (Pl E)} (v : RealSubfieldPlacesOutside S) : prA v.1 (eS S) = 0 := funext fun w => by
  show AutomorphicRepresentationsGL.ev w.1 (eS S).2 = 0
  rw [eval_semilocalIdempotent, if_neg (v.2 w.1 w.2)]
theorem addChar_semilocalIdempotent_mul (S : Finset (Pl E)) (χ : AddChar (AdeleRingProduct E) ℂ) (q : E) : χ (eS S * φK E q) = semilocalAddCharRational S χ q := by
  unfold semilocalAddCharRational semilocalAddChar
  congr 1
  refine Prod.ext (one_mul _) (AutomorphicRepresentationsGL.ext_ev fun w => ?_)
  classical
  rw [Prod.snd_mul, map_mul, eval_semilocalIdempotent, Finset.sum_coe_sort S (fun v => AutomorphicRepresentationsGL.upd v 0 (toV v q)), ev_sum]
  change _ * toV w q = _
  split_ifs <;> simp
end ad
end KernelLocalCharacters
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
namespace KernelLocalCharacters
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV)
open UnitaryLift (GG mat oddUnitaryMap OddUnitaryBorelRadical mG anisotropicDiagonalElement V Ov orb cP prA adeleProjection_star eC_map_star φK_star RealSubfieldPlacesOutside pV archimedeanProjection UnramifiedTraceCharacter)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {ψ : UnramifiedTraceCharacter E}
theorem unipotentArg_map {A B : Type} [CommRing A] [StarRing A] [CommRing B] [StarRing B] (f : A →+* B)
    (hf : ∀ x, f (star x) = star (f x)) (g : GG n A) : UnitaryLift.whittakerArgument (oddUnitaryMap f hf g) = f (UnitaryLift.whittakerArgument g) := by
  rw [superdiagSum_eq_sum_lo, superdiagSum_eq_sum_lo, rG_mapG_val_eq_map, map_sum]; rfl
theorem equivariant_of_semilocalFunctionConditions {S : Finset (Pl E)} (hS : ∀ w ∈ S, cP w ∈ S) {κ' : ℝ} {w : UnitaryLift.AdelicOddUnitary E n → ℂ}
    (h : SemilocalFunctionConditions ψ S κ' w) (ν : RationalUnitaryGroup E n) (hν : SymplecticTransfer.UniT ν.1) (g : UnitaryLift.AdelicOddUnitary E n) :
    w (oddUnitaryMap (φK E) φK_star (eQ ν) * g) = semilocalAddCharRational S ψ.χ (rationalSuperdiagSum ν) * w g := by
  have hxN : oddUnitaryMap (φK E) φK_star (eQ ν) ∈ OddUnitaryBorelRadical n (AdeleRingProduct E) := by
    rw [mem_NG_iff_unitriangular_reindex, rG_mapG_eq_map]; exact unitriangular_map (φK E) (mem_NG_iff_unitriangular_reindex.1 (eQ_mem_NG_iff_unitriangular.2 hν))
  have e1 : w (oddUnitaryMap (φK E) φK_star (eQ ν) * g) =
      w (cut (eS S) (semilocalIdempotent_mul_self S) (star_semilocalIdempotent hS) (oddUnitaryMap (φK E) φK_star (eQ ν)) * g) := by
    refine h.dep _ _ (fun c => ?_) (fun c hc => ?_)
    · show oddUnitaryMap (eC c) (eC_map_star c) _ = oddUnitaryMap (eC c) (eC_map_star c) _
      rw [map_mul, map_mul, map_cut_of_map_eq_one (eC c) (eC_map_star c) (complexEval_semilocalIdempotent S c)]
    · show oddUnitaryMap (prA (orb c)) (adeleProjection_star _) _ = oddUnitaryMap (prA (orb c)) (adeleProjection_star _) _
      have h1 : prA (orb c) (eS S) = 1 := localProj_semilocalIdempotent_eq_one fun u hu => by
        classical
        simp only [orb, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        exacts [hc, hS _ hc]
      rw [map_mul, map_mul, map_cut_of_map_eq_one (prA (orb c)) (adeleProjection_star _) h1]
  have e2 := h.eqv _ (cut_mem_unipotent (he := semilocalIdempotent_mul_self S) (hs := star_semilocalIdempotent hS) hxN)
    (fun v => map_cut_of_map_eq_zero (he := semilocalIdempotent_mul_self S) (hs := star_semilocalIdempotent hS) (prA v.1) (adeleProjection_star v.1) (localProj_semilocalIdempotent_eq_zero v) _) g
  rw [e1, e2, unipotentArg_cut, unipotentArg_map, superdiagSum_eQ, addChar_semilocalIdempotent_mul]
theorem minorNorm_bounds_of_semilocalFunctionConditions {S : Finset (Pl E)} (hS : ∀ w ∈ S, cP w ∈ S) {κ' : ℝ} {w : UnitaryLift.AdelicOddUnitary E n → ℂ}
    (h : SemilocalFunctionConditions ψ S κ' w) : ∃ C, ∀ g, w g ≠ 0 → ∀ v ∈ S, ∀ k, n ≤ k →
      C⁻¹ ≤ rh ((grU S hS n).mS g v) k ∧ rh ((grU S hS n).mS g v) k ≤ C :=
  fin_of_cpt (grU S hS n) w fun v hv => by
    obtain ⟨Ω, hΩ, hw⟩ := h.fin v hv
    refine ⟨Ω, hΩ, fun g hg => ?_⟩
    obtain ⟨ν, y, hy, hν, e⟩ := hw g hg
    exact ⟨ν, hν, y, hy, e⟩
theorem rpow_cmp {P Q a κ : ℝ} (hP : 0 < P) (hQ : 0 < Q) (ha : 1 ≤ a) (h1 : P ≤ a * Q) (h2 : Q ≤ a * P) :
    P ^ (-κ) ≤ a ^ |κ| * Q ^ (-κ) := by
  have ha0 : 0 < a := one_pos.trans_le ha
  have hL1 : Real.log P - Real.log Q ≤ Real.log a := by
    rw [← Real.log_div hP.ne' hQ.ne']
    exact Real.log_le_log (div_pos hP hQ) ((div_le_iff₀ hQ).2 h1)
  have hL2 : Real.log Q - Real.log P ≤ Real.log a := by
    rw [← Real.log_div hQ.ne' hP.ne']
    exact Real.log_le_log (div_pos hQ hP) ((div_le_iff₀ hP).2 h2)
  rw [Real.rpow_def_of_pos hP, Real.rpow_def_of_pos ha0, Real.rpow_def_of_pos hQ, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have : -κ * (Real.log P - Real.log Q) ≤ |κ| * Real.log a := by
    calc -κ * (Real.log P - Real.log Q) ≤ |-κ * (Real.log P - Real.log Q)| := le_abs_self _
      _ = |κ| * |Real.log P - Real.log Q| := by rw [abs_mul, abs_neg]
      _ ≤ |κ| * Real.log a := by gcongr; exact abs_sub_le_iff.2 ⟨hL1, hL2⟩
  nlinarith
theorem norm_le_of_semilocalFunctionConditions {S : Finset (Pl E)} (hS : ∀ w ∈ S, cP w ∈ S) {κ' : ℝ} {w : UnitaryLift.AdelicOddUnitary E n → ℂ}
    (h : SemilocalFunctionConditions ψ S κ' w) : ∃ C, ∀ g, ‖w g‖ ≤ C * (∏ x, tau n ((grU S hS n).mC g x)) ^ (-κ') := by
  obtain ⟨C, hC⟩ := h.inf
  obtain ⟨C1, hC1, hT⟩ := tau_comparable_prod_max_norm n
  refine ⟨C * (C1 ^ Fintype.card (AutomorphicRepresentationsGL.CP E)) ^ |κ'|, fun g => ?_⟩
  choose ν hν t ε k hk he using fun x => exists_iwasawa_complex_unitary (archimedeanProjection x g)
  have hw := hC g t fun x => ⟨ν x, hν x, ε x, k x, hk x, he x⟩
  have hτ : ∀ x, tau n ((grU S hS n).mC g x) = tau n (rG (ν x * mG (SymplecticTransfer.dg (t x)) * anisotropicDiagonalElement (ε x) * k x)).val :=
    fun x => by rw [adelicDatum_complexMatrix]; show tau n (rG (archimedeanProjection x g)).val = _; rw [he x]
  have hPpos : ∀ x, 0 < ∏ i, max ‖((t x i : ℂˣ) : ℂ)‖ ‖((t x i : ℂˣ) : ℂ)‖⁻¹ := fun x =>
    Finset.prod_pos fun i _ => lt_max_of_lt_left (norm_pos_iff.2 (Units.ne_zero (t x i)))
  have hQPositive : ∀ x, 0 < tau n ((grU S hS n).mC g x) := fun x => one_pos.trans_le (one_le_tau (SemilocalUnitaryGroup.complexComponent_det_ne_zero (grU S hS n) g x))
  have h1 : ∏ x, ∏ i, max ‖((t x i : ℂˣ) : ℂ)‖ ‖((t x i : ℂˣ) : ℂ)‖⁻¹ ≤
      C1 ^ Fintype.card (AutomorphicRepresentationsGL.CP E) * ∏ x, tau n ((grU S hS n).mC g x) := by
    rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun x _ => (hPpos x).le) fun x _ => by
      rw [hτ]; exact (hT _ (hν x) _ _ _ (hk x)).1
  have h2 : ∏ x, tau n ((grU S hS n).mC g x) ≤
      C1 ^ Fintype.card (AutomorphicRepresentationsGL.CP E) * ∏ x, ∏ i, max ‖((t x i : ℂˣ) : ℂ)‖ ‖((t x i : ℂˣ) : ℂ)‖⁻¹ := by
    rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun x _ => (hQPositive x).le) fun x _ => by
      rw [hτ]; exact (hT _ (hν x) _ _ _ (hk x)).2
  have hP0 := Finset.prod_pos fun x (_ : x ∈ Finset.univ) => hPpos x
  have hc := rpow_cmp (κ := κ') hP0 (Finset.prod_pos fun x _ => hQPositive x) (one_le_pow₀ hC1) h1 h2
  have C0 : 0 ≤ C := le_of_not_gt fun hC0 => by
    have := mul_neg_of_neg_of_pos hC0 (Real.rpow_pos_of_pos hP0 (-κ'))
    linarith [norm_nonneg (w g)]
  calc ‖w g‖ ≤ C * (∏ x, ∏ i, max ‖((t x i : ℂˣ) : ℂ)‖ ‖((t x i : ℂˣ) : ℂ)‖⁻¹) ^ (-κ') := hw
    _ ≤ C * ((C1 ^ Fintype.card (AutomorphicRepresentationsGL.CP E)) ^ |κ'| * (∏ x, tau n ((grU S hS n).mC g x)) ^ (-κ')) := by gcongr
    _ = _ := by ring
theorem whittakerClass_of_semilocalFunctionConditions {S : Finset (Pl E)} (hS : ∀ w ∈ S, cP w ∈ S) {κ' : ℝ} {w : UnitaryLift.AdelicOddUnitary E n → ℂ}
    (h : SemilocalFunctionConditions ψ S κ' w) : (grU S hS n).W2 ψ.χ κ' w where
  cont := h.cont
  eqv ν hν g := equivariant_of_semilocalFunctionConditions hS h ν hν g
  inf := norm_le_of_semilocalFunctionConditions hS h
  fin := minorNorm_bounds_of_semilocalFunctionConditions hS h
end KernelLocalCharacters
end UnitaryConverseTheorem
end
end
