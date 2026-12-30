import Gln.Functoriality.SmallRank.TraceFormula.EigenspaceSeparation.BlockTraces
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.ExtensionByZero
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.LocalEmbeddings
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.DiagonalConjugation
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.InertIwasawaDecomposition
open UnitaryLift
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem exists_norm_star_sub_eq_one (hU : Unr E) : ∃ x : SemilocalCompletion v, ‖x‖ ≤ 1 ∧ ∀ w : Ov v, cP w.1 = w.1 → ‖evO w (star x - x)‖ = 1 := by
  classical
  by_cases h : ∃ w : Ov v, cP w.1 = w.1
  · obtain ⟨w, hw⟩ := h
    obtain ⟨b, hb⟩ := hU w.1 hw
    refine ⟨prA v (LocalHarmonicAnalysis.FlathNumberField.φK E b), (pi_norm_le_iff_of_nonneg zero_le_one).2 fun w' => UnitaryWhittaker.Pl.norm_toCompletion_le_one w'.1 b,
      fun w' hw' => ?_⟩
    have e : w' = w := by
      have h0 : orb w'.1 = orb w.1 := (UnitaryWhittaker.Pl.orb_eq w'.2).trans (UnitaryWhittaker.Pl.orb_eq w.2).symm
      have h1 : w'.1 ∈ (orb w.1).1 := h0 ▸ UnitaryWhittaker.Pl.mem_orb w'.1
      simp only [orb, Finset.mem_insert, Finset.mem_singleton, hw, or_self] at h1
      exact Subtype.ext h1
    subst e
    rw [← UnitaryLift.adeleProjection_star, ← UnitaryLift.φK_star, ← map_sub, ← map_sub]
    exact UnitaryWhittaker.Pl.norm_toCompletion_eq_one w'.1 _ hb
  · exact ⟨0, by simp, fun w' hw' => absurd ⟨w', hw'⟩ h⟩
theorem theta (hU : Unr E) (hs : ¬ Split v) : ∃ θ : SemilocalCompletion v, ‖θ‖ ≤ 1 ∧ θ + star θ = 1 := by
  obtain ⟨x, hx, h1⟩ := exists_norm_star_sub_eq_one (v := v) hU
  replace h1 := fun w => h1 w ((not_split_iff w).1 hs)
  obtain ⟨δ, hδ⟩ := semilocalCompletion_isUnit_iff.2 fun w => norm_ne_zero_iff.1 ((h1 w).trans_ne one_ne_zero)
  have e : δ.val * (δ⁻¹).val = 1 := δ.mul_inv
  have n1 : ‖(δ⁻¹).val‖ = 1 := by
    have := norm_mul_of_not_split hs δ.val (δ⁻¹).val
    rwa [e, norm_one, semilocalCompletion_norm_eq_of_not_split hs (chosenPlaceAbove₂ v) δ.val, hδ, h1, one_mul, eq_comm] at this
  refine ⟨star x * (δ⁻¹).val, by rw [norm_mul_of_not_split hs, n1, norm_star, mul_one]; exact hx, ?_⟩
  have e' := congrArg star e
  rw [star_mul', hδ, star_sub, star_star, star_one] at e'
  rw [hδ] at e
  rw [star_mul', star_star]
  linear_combination (1 - x * star (δ⁻¹).val) * e - x * (δ⁻¹).val * e'
theorem exists_iwasawa_parabolic_inert (hU : Unr E) (hs : ¬ Split v) (g : LocalOddUnitary n v) :
    ∃ x ∈ UQ n n (SemilocalCompletion v), ∃ a ε, ∃ k ∈ UnitaryLift.OddUnitaryIntegralPoints n v, g = x * mG a * anisotropicDiagonalElement ε * k := by
  obtain ⟨θ, h2, hθ⟩ := theta (v := v) hU hs
  obtain ⟨a, U, R, iU, iR, e1, e2, e3, e4, e⟩ := q_frame oddFormMatrix_mul_self oddFormMatrix_conjTranspose norm_oddFormMatrix_apply_le_one h2 hθ g (.inl ∘ .inr) (.inl ∘ .inl)
    (Sum.inl_injective.comp Sum.inr_injective) rfl rfl
  obtain ⟨y, k, ek, hk', g4, hq⟩ := q_last g e1 e2 e3 e4 e
  obtain ⟨ε, hε⟩ := exists_eps (y ()) (fun i j => by
    have := IsIntegralMatrix₁₂.sub norm_oddFormMatrix_apply_le_one ((iU.star.mul iR).add (iR.star.mul iU)) i j
    rw [← hk'] at this; simpa [mul_apply] using this) fun w => by
      by_contra! hc
      have := congrArg (fun M => evO w (M () ())) g4
      simp [mul_apply, hc] at this
  refine ⟨g * (mG a * k)⁻¹, hq, a, ε, anisotropicDiagonalElement ε⁻¹ * k, mem_oddUnitaryIntegralPoints_iff.2 ?_, ?_⟩
  · rw [ek]; rintro ((i | i) | i) j; exacts [iU i j, iR i j, hε j]
  · have : anisotropicDiagonalElement (n := n) ε * anisotropicDiagonalElement ε⁻¹ = 1 := unitaryGroup_ext_mat (by
      simp [mat_oddUnitaryCorner, fromBlocks_multiply, ← Unitary.star_eq_inv])
    rw [mul_assoc _ (anisotropicDiagonalElement ε), ← mul_assoc (anisotropicDiagonalElement ε), this]; group
theorem exists_iwasawa_borel_inert (hU : Unr E) (hs : ¬ Split v) (g : LocalOddUnitary n v) :
    ∃ x ∈ OddUnitaryBorelRadical n (SemilocalCompletion v), ∃ μ ε, ∃ k ∈ UnitaryLift.OddUnitaryIntegralPoints n v, g = x * mG (tA μ) * anisotropicDiagonalElement ε * k := by
  obtain ⟨x, hx, a, ε, k, hk, rfl⟩ := exists_iwasawa_parabolic_inert hU hs g
  obtain ⟨u, μ, k', hk', hu, rfl⟩ := iwasawa_levi a
  refine ⟨x * mG u, mul_mem (oddUnitaryParabolicRadical_le_borelRadical hx) (emb_mem_oddUnitaryBorelRadical (evenLevi_mem_NH_iff.2 hu)), μ, ε, mG k' * k,
    mul_mem (emb_mem_oddUnitaryIntegralPoints_iff₂.2 (mH_mem_KH₂ hk')) hk, ?_⟩
  simp only [mG, map_mul, mul_assoc]
  rw [← mul_assoc (anisotropicDiagonalElement ε), ← emb_mul_oddUnitaryCorner_comm, mul_assoc]
end UnitaryBaseChange.InertIwasawaDecomposition
end
end
section
open NumberField Matrix Topology
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov evO ixE Split LocalOddUnitary chosenPlaceAbove₂ mat cL cP cO Psi IsUnramifiedAdditiveDatum)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.UnitaryIwahoriSubgroup
theorem exists_addChar_trivial_on_ne_one {A : Type} [AddCommGroup A] (O : AddSubgroup A) {z : A} (hz : z ∉ O) :
    ∃ ψ : AddChar A Circle, (∀ x ∈ O, ψ x = 1) ∧ ψ z ≠ 1 := by
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (a := (z : A ⧸ O)) (by rwa [Ne, QuotientAddGroup.eq_zero_iff])
  let φ : AddChar ℚ Circle := ⟨fun q => Circle.exp (2 * Real.pi * q), by simp, fun a b => by
    push_cast; rw [mul_add, Circle.exp_add]⟩
  have φe : ∀ q : ℚ, ((φ q : Circle) : ℂ) = Complex.exp ((q : ℂ) * (2 * Real.pi * Complex.I)) := fun q => by
    show ((Circle.exp (2 * Real.pi * q) : Circle) : ℂ) = _
    rw [Circle.coe_exp]; congr 1; push_cast; ring
  let e : AddCircle (1 : ℚ) →+ Additive Circle := QuotientAddGroup.lift _ φ.toAddMonoidHom (by
    rintro _ ⟨m, rfl⟩
    change φ (m • (1 : ℚ)) = 1
    apply Circle.ext
    rw [φe]
    simpa using Complex.exp_int_mul_two_pi_mul_I m)
  let c' : A ⧸ O →+ AddCircle (1 : ℚ) := c
  refine ⟨AddChar.toAddMonoidHomEquiv.symm (e.comp (c'.comp (QuotientAddGroup.mk' O))), fun x hx => ?_, ?_⟩
  · change (e (c' (x : A ⧸ O))).toMul = 1
    rw [(QuotientAddGroup.eq_zero_iff x).2 hx]; simp
  · change (e (c (z : A ⧸ O))).toMul ≠ 1
    obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective (c (z : A ⧸ O))
    rw [← hq] at hc ⊢
    intro h
    have h' : Complex.exp ((q : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
      rw [← φe]; exact congrArg (fun x : Circle => (x : ℂ)) h
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 h'
    refine hc ((QuotientAddGroup.eq_zero_iff q).2 ⟨m, ?_⟩)
    have : (q : ℂ) = m := mul_right_cancel₀ Complex.two_pi_I_ne_zero hm
    simpa using (by exact_mod_cast this : q = m).symm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem exists_chi {w : Pl E} (h : cP w = w) {θ : Fv E w} (hθ : θ + cL h θ = 1) :
    ∃ χ : AddChar (Fv E w) Circle, Continuous χ ∧ χ ≠ 1 ∧ ∀ x, χ (cL h x) = χ x := by
  have cc : ∀ x, cL h (cL h x) = x := UnitaryLift.cL_cL' h h
  let O : AddSubgroup (Fv E w) :=
    { carrier := {x | ‖x‖ ≤ 1}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
      neg_mem' := fun {a} ha => by simpa using ha }
  let a : Fv E w := ((SymplecticTransfer.unif w)⁻¹ : (Fv E w)ˣ).val
  have a0 : a ≠ 0 := Units.ne_zero _
  have a1 : 1 < ‖a‖ := by
    have := SymplecticTransfer.one_lt_residueCard₇ w
    have e : ‖a‖ = SymplecticTransfer.qv w := by
      have h1 : ‖(SymplecticTransfer.unif w).val‖ = (SymplecticTransfer.qv w)⁻¹ := SymplecticTransfer.norm_unif w
      have : ‖a‖ * ‖(SymplecticTransfer.unif w).val‖ = 1 := by
        rw [← norm_mul, show a * (SymplecticTransfer.unif w).val = 1 from Units.inv_mul _, norm_one]
      rw [h1] at this
      field_simp at this; linarith
    linarith
  obtain ⟨χ, c1, c2⟩ := exists_addChar_trivial_on_ne_one O (z := a) (not_le.2 a1)
  have ca0 : cL h a ≠ 0 := fun e => a0 (by rw [← cc a, e, map_zero])
  let c : Fv E w := (cL h a)⁻¹
  have c0 : c ≠ 0 := inv_ne_zero ca0
  let L : Fv E w →+ Fv E w :=
    { toFun := fun x => c * (x + cL h x), map_zero' := by simp, map_add' := fun x y => by rw [map_add]; ring }
  have Le : ∀ x, L x = c * (x + cL h x) := fun _ => rfl
  refine ⟨χ.compAddMonoidHom L, ?_, fun e => ?_, fun x => ?_⟩
  · have hb : ∀ x, ‖x‖ ≤ ‖c‖⁻¹ → χ.compAddMonoidHom L x = 1 := fun x hx => c1 _ (by
      show ‖L x‖ ≤ 1
      rw [Le, norm_mul]
      have : ‖x + cL h x‖ ≤ ‖c‖⁻¹ :=
        (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx (by rwa [UnitaryLift.norm_cL]))
      calc _ ≤ ‖c‖ * ‖c‖⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ (norm_ne_zero_iff.2 c0))
    refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_)
    refine Metric.eventually_nhds_iff.2 ⟨‖c‖⁻¹, inv_pos.2 (norm_pos_iff.2 c0), fun y hy => ?_⟩
    have : y = x + (y - x) := by ring
    rw [this, AddChar.map_add_eq_mul, hb (y - x) (by rw [dist_eq_norm] at hy; exact hy.le), mul_one]
  · have := DFunLike.congr_fun e (a * cL h a * θ)
    have k : L (a * cL h a * θ) = a := by
      rw [Le, map_mul, map_mul, cc]
      show (cL h a)⁻¹ * (a * cL h a * θ + cL h a * a * cL h θ) = a
      rw [show (cL h a)⁻¹ * (a * cL h a * θ + cL h a * a * cL h θ) = ((cL h a)⁻¹ * cL h a) * a * (θ + cL h θ) by ring,
        hθ, inv_mul_cancel₀ ca0, one_mul, mul_one]
    exact c2 (by simpa [AddChar.compAddMonoidHom_apply, k] using this)
  · simp only [AddChar.compAddMonoidHom_apply]
    congr 1
    rw [Le, Le, cc, add_comm]
theorem exists_ok_psi_of_unramified_of_not_split (hU : UnitaryLift.Unr E) (hs : ¬ Split v) : ∃ ψ : Psi v, IsUnramifiedAdditiveDatum ψ := by
  obtain ⟨θ, -, hθ⟩ := InertIwasawaDecomposition.theta (v := v) hU hs
  have ex : ∀ w : Ov v, ∃ χ : AddChar (Fv E w.1) Circle, Continuous χ ∧ χ ≠ 1 ∧
      ∀ (h : cP w.1 = w.1) x, χ (cL h x) = χ x := fun w => by
    have h := (UnitaryLift.not_split_iff w).1 hs
    obtain ⟨χ, a, b, c⟩ := exists_chi h (θ := evO w θ) (by
      rw [← UnitaryLift.semilocalEval_star_of_conjPlace_eq h, ← map_add, hθ, map_one])
    exact ⟨χ, a, b, fun _ x => c x⟩
  choose ψ p1 p2 p3 using ex
  refine ⟨ψ, p1, p2, fun w x => ?_, InertIwasawaDecomposition.exists_norm_star_sub_eq_one hU⟩
  have key : ∀ (u : Ov v) (e : u = w) (h' : cP w.1 = u.1), ψ u (cL h' x) = ψ w x := by
    rintro _ rfl h'; exact p3 _ h' x
  exact key _ (UnitaryLift.conjPlaceOver_of_not_split hs w) rfl
end UnitaryBaseChange.UnitaryIwahoriSubgroup
end
end
section
noncomputable section
namespace UnitaryBaseChange.UnitaryIwahoriSubgroup
theorem nakayama_not_top_le_smul_top {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] [Module.Finite R W] (I : Ideal R) {y : W}
    (hy : y ≠ 0) (hI : ∀ r ∈ I, ∃ m : ℕ, r ^ m • y = 0) : ¬ (⊤ : Submodule R W) ≤ I • ⊤ := fun h => by
  obtain ⟨r, hr, hz⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I ⊤ Module.Finite.fg_top h
  obtain ⟨m, hm⟩ := hI _ hr
  have e : (r - 1) • y = -y := by rw [sub_smul, hz y trivial, one_smul, zero_sub]
  have p : ∀ k : ℕ, ((r - 1) ^ k) • y = y ∨ ((r - 1) ^ k) • y = -y := fun k => by
    induction k with
    | zero => left; simp
    | succ k ih =>
      rw [pow_succ, mul_smul, e, smul_neg]
      rcases ih with h | h <;> rw [h]
      · right; rfl
      · left; simp
  rcases p m with h | h <;> rw [h] at hm
  · exact hy hm
  · exact hy (by simpa using hm)
theorem eig_R {R W ι : Type} [CommRing R] [Algebra ℂ R] [AddCommGroup W] [Module ℂ W] [Module R W] [IsScalarTower ℂ R W]
    [FiniteDimensional ℂ W] (a : ι → R) (c : ι → ℂ) {y : W} (hy : y ≠ 0)
    (hn : ∀ i, ∃ m : ℕ, (a i - algebraMap ℂ R (c i)) ^ m • y = 0) :
    ∃ ℓ : W →ₗ[ℂ] ℂ, ℓ ≠ 0 ∧ ∀ i w, ℓ (a i • w) = c i * ℓ w := by
  have fin : Module.Finite R W := Module.Finite.of_restrictScalars_finite ℂ R W
  let I : Ideal R := Ideal.span (Set.range fun i => a i - algebraMap ℂ R (c i))
  let J : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R W y)
  have hIJ : I ≤ J.radical := Ideal.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    obtain ⟨m, hm⟩ := hn i
    exact ⟨m, LinearMap.mem_ker.2 (by rw [LinearMap.toSpanSingleton_apply]; exact hm)⟩)
  have hI : ∀ r ∈ I, ∃ m : ℕ, r ^ m • y = 0 := fun r hr => by
    obtain ⟨m, hm⟩ := hIJ hr
    have := LinearMap.mem_ker.1 hm
    rw [LinearMap.toSpanSingleton_apply] at this
    exact ⟨m, this⟩
  have h := nakayama_not_top_le_smul_top I hy hI
  let P : Submodule ℂ W := (I • (⊤ : Submodule R W)).restrictScalars ℂ
  have hP : P < ⊤ := lt_top_iff_ne_top.2 fun e => h fun x _ => by
    have : x ∈ P := by rw [e]; exact Submodule.mem_top
    exact (Submodule.restrictScalars_mem ℂ _ x).1 this
  obtain ⟨ℓ, h1, h2⟩ := Submodule.exists_le_ker_of_lt_top P hP
  refine ⟨ℓ, h1, fun i w => ?_⟩
  have m : (a i - algebraMap ℂ R (c i)) • w ∈ P := (Submodule.restrictScalars_mem ℂ _ _).2
    (Submodule.smul_mem_smul (Ideal.subset_span ⟨i, rfl⟩) Submodule.mem_top)
  have k := LinearMap.mem_ker.1 (h2 m)
  rw [sub_smul, map_sub, algebraMap_smul, LinearMap.map_smul ℓ (c i) w, smul_eq_mul, sub_eq_zero] at k
  exact k
theorem exists_eig {W ι : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (A : ι → Module.End ℂ W)
    (c : ι → ℂ) (hc : ∀ i j, Commute (A i) (A j)) {y : W} (hy : y ≠ 0)
    (hn : ∀ i, ∃ m : ℕ, ((A i - algebraMap ℂ _ (c i)) ^ m) y = 0) :
    ∃ ℓ : W →ₗ[ℂ] ℂ, ℓ ≠ 0 ∧ ∀ i w, ℓ (A i w) = c i * ℓ w := by
  have hS : ∀ a ∈ Set.range A, ∀ b ∈ Set.range A, a * b = b * a := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact hc i j
  letI cr : CommRing (Algebra.adjoin ℂ (Set.range A)) := Algebra.adjoinCommRingOfComm ℂ (fun a_ ha_ b_ hb_ _ => (hS) a_ ha_ b_ hb_)
  let a : ι → Algebra.adjoin ℂ (Set.range A) := fun i => ⟨A i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  refine eig_R a c hy fun i => ?_
  obtain ⟨m, hm⟩ := hn i
  exact ⟨m, hm⟩
end UnitaryBaseChange.UnitaryIwahoriSubgroup
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.EquivariantSpanVanishing
open UnitaryLift
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
def Eqv (v : V E) (z : Fin n → ℂˣ) (f : LocalOddUnitary n v → ℂ) : Prop := ∀ u ∈ OddUnitaryBorelRadical n (SemilocalCompletion v), ∀ (μ : LocalCocharacter n v),
  ∀ k ∈ UnitaryLift.OddUnitaryIntegralPoints n v, (mat k).IsDiag → ∀ g, f (mG (tA μ) * k * u * g) = (∏ i, (z i : ℂ) ^ μ (chosenPlaceAbove₂ v) i) * (δG μ : ℂ) * f g
theorem span_eqv {z : Fin n → ℂˣ} {f : LocalOddUnitary n v → ℂ} (hf : f ∈ Submodule.span ℂ (unramifiedPrincipalSeriesInert v z)) :
    FSmooth f ∧ Eqv v z f := by
  induction hf using Submodule.span_induction with
  | mem x hx => exact ⟨hx.1, hx.2⟩
  | zero => exact ⟨FSmooth.zero, fun _ _ _ _ _ _ _ => by simp⟩
  | add x y _ _ hx hy => exact ⟨hx.1.add hy.1, fun u hu μ k hk hd g => by
      simp only [Pi.add_apply, hx.2 u hu μ k hk hd g, hy.2 u hu μ k hk hd g]; ring⟩
  | smul c x _ hx => exact ⟨hx.1.smul c, fun u hu μ k hk hd g => by
      simp only [Pi.smul_apply, smul_eq_mul, hx.2 u hu μ k hk hd g]; ring⟩
theorem isDiag_conj_mem_unipotent {d x : LocalOddUnitary n v} (hd : (mat d).IsDiag) (hx : x ∈ OddUnitaryBorelRadical n (SemilocalCompletion v)) : d⁻¹ * x * d ∈ OddUnitaryBorelRadical n (SemilocalCompletion v) := by
  rw [UnitaryMatrixIdentities.mem_oddUnitaryBorelRadical_iff_components] at hx ⊢
  intro w
  have hp : UnitaryMatrixIdentities.cw w d ∈ LocalHarmonicAnalysis.Jac.weightParabolicGL w.1 (wG (SymplecticTransfer.wtB n)) := by
    rw [LocalHarmonicAnalysis.Jac.mem_weightParabolicGL]; intro a b hab
    have hne : a ≠ b := fun e => by subst e; exact lt_irrefl _ hab
    show evO w (mat d a b) = 0
    rw [hd hne, map_zero]
  have := LocalHarmonicAnalysis.Jac.par_norm (inv_mem hp) (hx w)
  simpa [map_mul, map_inv] using this
theorem norm_unitary (hs : ¬ Split v) (ε : unitary (SemilocalCompletion v)) : ‖ε.1‖ ≤ 1 := by
  have h : ‖star ε.1 * ε.1‖ = 1 := by rw [Unitary.star_mul_self_of_mem ε.2, norm_one]
  rw [norm_mul_of_not_split hs, norm_star] at h
  nlinarith [norm_nonneg ε.1]
theorem vanish (hU : Unr E) (hs : ¬ Split v) {z : Fin n → ℂˣ} {f : LocalOddUnitary n v → ℂ} (he : Eqv v z f)
    (hK : ∀ k ∈ UnitaryLift.OddUnitaryIntegralPoints n v, rt k f = f) (h1 : f 1 = 0) : f = 0 := by
  funext g
  obtain ⟨x, hx, μ, ε, k, hk, rfl⟩ := InertIwasawaDecomposition.exists_iwasawa_borel_inert hU hs g
  have hε : anisotropicDiagonalElement ε ∈ UnitaryLift.OddUnitaryIntegralPoints n v := zG_mem_oddIntegralSubgroup.2 (norm_unitary hs ε)
  have hdz : (mat (anisotropicDiagonalElement (n := n) ε)).IsDiag := by
    rw [mat_oddUnitaryCorner]; exact Matrix.IsDiag.fromBlocks Matrix.isDiag_one (Matrix.isDiag_diagonal _)
  have hd : (mat (mG (tA μ) * anisotropicDiagonalElement (n := n) ε)).IsDiag := by rw [mat_oddLevi_mul_corner_eq_diagonal]; exact Matrix.isDiag_diagonal _
  have hu := isDiag_conj_mem_unipotent hd hx
  have e1 : f (x * mG (tA μ) * anisotropicDiagonalElement ε * k) = f (x * mG (tA μ) * anisotropicDiagonalElement ε) := congrFun (hK k hk) _
  have e2 : x * mG (tA μ) * anisotropicDiagonalElement ε = mG (tA μ) * anisotropicDiagonalElement ε * ((mG (tA μ) * anisotropicDiagonalElement ε)⁻¹ * x * (mG (tA μ) * anisotropicDiagonalElement ε)) * 1 := by group
  rw [e1, e2, he _ hu μ _ hε hdz 1, h1, mul_zero]
  rfl
theorem inertSatakeSeparation_second_condition : UnitaryBaseChange.InertSatakeSeparation.KGb := by
  intro E _ _ n v hU hs hn σ h1 h2 h3 hK z hsq
  obtain ⟨A, hA, hR, T, hT, hTe⟩ := hsq
  have hsm : ∀ f ∈ A, FSmooth f := fun f hf => (span_eqv (hA hf)).1
  have hs' : Smooth hR.rep := LocalHarmonicAnalysis.Jac.rep_smooth hR hsm
  let T' : A →ₗ[ℂ] σ.Y := T ∘ₗ A.subtype
  have e : LocalHarmonicAnalysis.Jac.EqOn hR.rep σ.π ⊤ T' := fun g x _ => hTe g x.1 x.2
  have lift : ∀ y, (∀ k ∈ UnitaryLift.OddUnitaryIntegralPoints n v, σ.π k y = y) →
      ∃ x : A, (∀ k ∈ UnitaryLift.OddUnitaryIntegralPoints n v, rt k x.1 = x.1) ∧ T x.1 = y := by
    intro y hy
    have hy' : y ∈ (⊤ : Submodule ℂ A).map T' := by
      have : y ∈ A.map T := hT ▸ Submodule.mem_top
      obtain ⟨f, hf, rfl⟩ := this
      exact ⟨⟨f, hf⟩, trivial, rfl⟩
    obtain ⟨x, -, hx, hTx⟩ := LocalHarmonicAnalysis.Jac.EqOn.fx (J := UnitaryLift.OddUnitaryIntegralPoints n v) hs' isCompact_oddIntegralSubgroup e LocalHarmonicAnalysis.Jac.inv_top h1 hy hy'
    exact ⟨x, fun k hk => congrArg Subtype.val (hx k hk), hTx⟩
  have inv : ∀ y, y ∈ fx σ (UnitaryLift.OddUnitaryIntegralPoints n v) ↔ ∀ k ∈ UnitaryLift.OddUnitaryIntegralPoints n v, σ.π k y = y := fun y =>
    ⟨fun h k hk => (Representation.mem_invariants _ _).1 h ⟨k, hk⟩,
     fun h => (Representation.mem_invariants _ _).2 fun k => h k.1 k.2⟩
  have : FiniteDimensional ℂ (fx σ (UnitaryLift.OddUnitaryIntegralPoints n v)) := by
    obtain ⟨W, hW, hW'⟩ := h3.2 _ isOpen_oddIntegralSubgroup
    exact Submodule.finiteDimensional_of_le (fun y hy => hW' y ((inv y).1 hy))
  obtain ⟨y0, hy0, hy0K⟩ := hK
  obtain ⟨x0, hx0K, hx0T⟩ := lift y0 hy0K
  have hc0 : x0.1 1 ≠ 0 := by
    intro h; apply hy0; rw [← hx0T, vanish hU hs (span_eqv (hA x0.2)).2 hx0K h, map_zero]
  rw [finrank_eq_one_iff_of_nonzero' (⟨y0, (inv y0).2 hy0K⟩ : fx σ (UnitaryLift.OddUnitaryIntegralPoints n v)) (fun h => hy0 (congrArg Subtype.val h))]
  rintro ⟨y, hy⟩
  obtain ⟨x, hxK, hxT⟩ := lift y ((inv y).1 hy)
  refine ⟨x.1 1 / x0.1 1, Subtype.ext ?_⟩
  have hfA : x0.1 1 • x.1 - x.1 1 • x0.1 ∈ Submodule.span ℂ (unramifiedPrincipalSeriesInert v z) :=
    sub_mem (Submodule.smul_mem _ _ (hA x.2)) (Submodule.smul_mem _ _ (hA x0.2))
  have hf0 := vanish hU hs (span_eqv hfA).2 (fun k hk => by
      funext g
      have a := congrFun (hxK k hk) g; have b := congrFun (hx0K k hk) g
      simp only [rt] at a b ⊢
      simp only [Pi.sub_apply, Pi.smul_apply, a, b]) (by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring)
  have h0 := congrArg T hf0
  rw [map_sub, map_smul, map_smul, hxT, hx0T, map_zero] at h0
  have h' : x0.1 1 • y = x.1 1 • y0 := sub_eq_zero.1 h0
  show (x.1 1 / x0.1 1) • y0 = y
  calc (x.1 1 / x0.1 1) • y0 = (x0.1 1)⁻¹ • (x.1 1 • y0) := by rw [smul_smul, div_eq_inv_mul]
    _ = (x0.1 1)⁻¹ • (x0.1 1 • y) := by rw [h']
    _ = y := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
end UnitaryBaseChange.EquivariantSpanVanishing
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.BorelEigenfunctional
open UnitaryLift
open SymplecticTransfer
open AutomorphicComparison (Rp)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
def stab {G : Type} [Group G] (σ : Rp G) (y : σ.Y) : Subgroup G where
  carrier := {h | σ.π h y = y}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    show σ.π (a * b) y = y
    rw [map_mul, Module.End.mul_apply, show σ.π b y = y from hb, show σ.π a y = y from ha]
  inv_mem' := fun {a} ha => by
    show σ.π a⁻¹ y = y
    conv_lhs => rw [← show σ.π a y = y from ha]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
def Φ {G : Type} [Group G] (σ : Rp G) (L : σ.Y →ₗ[ℂ] ℂ) : σ.Y →ₗ[ℂ] (G → ℂ) := LinearMap.pi fun g => L ∘ₗ σ.π g
@[simp] theorem Φ_apply {G : Type} [Group G] (σ : Rp G) (L : σ.Y →ₗ[ℂ] ℂ) (y : σ.Y) (g : G) :
    Φ σ L y g = L (σ.π g y) := rfl
theorem matrixCoefficient_rightTranslate {G : Type} [Group G] (σ : Rp G) (L : σ.Y →ₗ[ℂ] ℂ) (h : G) (y : σ.Y) :
    Φ σ L (σ.π h y) = rt h (Φ σ L y) := by
  funext g; simp only [Φ_apply, rt, map_mul, Module.End.mul_apply]
theorem emb (σ : Rp (LocalOddUnitary n v)) (h1 : Smooth σ.π) (h2 : Irred σ.π) (z : Fin n → ℂˣ) (L : σ.Y →ₗ[ℂ] ℂ)
    (hL : UnitaryBaseChange.SphericalIntertwinerFunctionals.IsUnramifiedEigenfunctional σ z L) (h0 : L ≠ 0) : AutomorphicComparison.IsSubquotientRep (Submodule.span ℂ (unramifiedPrincipalSeriesInert v z)) σ := by
  have mem : ∀ y, Φ σ L y ∈ unramifiedPrincipalSeriesInert v z := fun y => by
    refine ⟨smooth_iff_exists_open_subgroup.2 ⟨stab σ y, h1 y, fun j hj => ?_⟩, fun u hu μ k hk hd g => ?_⟩
    · rw [← matrixCoefficient_rightTranslate, show σ.π j y = y from hj]
    · simp only [Φ_apply]
      rw [map_mul, Module.End.mul_apply, hL u hu μ k hk hd]
  have hinj : Function.Injective (Φ σ L) := by
    rw [← LinearMap.ker_eq_bot]
    rcases h2.2 (LinearMap.ker (Φ σ L)) (fun h y hy => by
        rw [LinearMap.mem_ker] at hy ⊢; rw [matrixCoefficient_rightTranslate, hy]; rfl) with h | h
    · exact h
    · exfalso; apply h0; ext y
      have : Φ σ L y = 0 := (LinearMap.mem_ker).1 (h ▸ Submodule.mem_top)
      simpa using congrFun this 1
  obtain ⟨T, hT⟩ := LinearMap.exists_leftInverse_of_injective (Φ σ L) (LinearMap.ker_eq_bot.2 hinj)
  have hTΦ : ∀ y, T (Φ σ L y) = y := fun y => LinearMap.congr_fun hT y
  refine ⟨LinearMap.range (Φ σ L), ?_, ?_, T, ?_, ?_⟩
  · rintro _ ⟨y, rfl⟩; exact Submodule.subset_span (mem y)
  · rintro h _ ⟨y, rfl⟩; exact ⟨σ.π h y, matrixCoefficient_rightTranslate σ L h y⟩
  · rw [eq_top_iff]; intro y _; exact ⟨Φ σ L y, ⟨y, rfl⟩, hTΦ y⟩
  · rintro g _ ⟨y, rfl⟩; rw [← matrixCoefficient_rightTranslate, hTΦ, hTΦ]
def NN : Prop := UnitaryBaseChange.ForallInertPlace fun _ _ _ n v => ∀ σ : Rp (LocalOddUnitary n v), Smooth σ.π → Irred σ.π → Admis σ.π →
  AutomorphicRepresentationsGL.Fixes σ (UnitaryLift.OddUnitaryIntegralPoints n v) → ∃ z, UnitaryBaseChange.InertSatakeSeparation.Gen σ z ≠ ⊥
theorem borelEigenfunctional_of_frobenius (hN : NN) (hF : UnitaryBaseChange.SphericalIntertwinerFunctionals.FrobeniusEigenfunctional) : UnitaryBaseChange.InertSatakeSeparation.KGa := by
  intro E _ _ n v hU hs hn σ h1 h2 h3 hK
  obtain ⟨z, hz⟩ := hN E n v hU hs hn σ h1 h2 h3 hK
  obtain ⟨L, hL, y, -, hy⟩ := hF E n v hU hs hn σ h1 h3 z hz
  exact ⟨z, emb σ h1 h2 z L hL (fun h => hy (by rw [h]; rfl))⟩
end UnitaryBaseChange.BorelEigenfunctional
end
end
