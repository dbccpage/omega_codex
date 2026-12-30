import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.ThetaEisensteinHypotheses
import Gln.Functoriality.SmallRank.AutomorphicForms.FourierExpansion.PartialWhittaker
import Gln.Functoriality.SmallRank.AutomorphicForms.FourierExpansion.UnramifiedHeckeOperators
import Gln.Functoriality.SmallRank.Adeles.ReductionTheory.SymplecticFiniteVolume
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.PureTensors
section
open NumberField
namespace LocalHarmonicAnalysis
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
def HalfBd2 (ψ : GlobalAddCharacter F S0) (l : LeviMeasureData F S0 n) : Prop := ∀ ρ, l.Cusp ρ → ∀ 𝒰, IsCompL ψ l ρ 𝒰 →
  (∀ φ ∈ ρ, FinSmooth (ex φ) → ∀ h0 W, IsPureWhittakerTensorGL 𝒰 W → ∃ φ' ∈ ρ,
    ex φ' ∈ Submodule.span ℂ (Set.range fun h => rt ((1, h) : AdelicGL F S0 (Fin n)) (ex φ)) ∧
    ∀ g h, WL ψ l (ex φ') (g, h) = WL ψ l (ex φ) (g, h0) * whittakerEulerProduct W h) →
  ∀ v (𝔣 : Fam n v.1) z, 𝔣.Unr → 𝒰 v ≤ 𝔣.FamilyWhittakerModel (ψ.loc v) z → (∃ W ∈ 𝒰 v, IsNormalizedSphericalGL W) → ∀ i, |(z i).re| ≤ 1 / 2
end LocalHarmonicAnalysis
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
open scoped ComplexConjugate ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Four
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.Red AdelicThetaCover
open CellEstimates.MirabolicSeriesAndConstantTerms (rowGrp Col NN map_rowGrp)
variable {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
  {Φ : GG F S0 n → ℂ} {χ : AddChar (AA F S0) ℂ}
theorem hl_perm {K : Type} [NormedCommRing K] {a b : GL (Fin n) K} (σ : Fin n → Fin n)
    (h1 : ∀ i j, a.val i j = (b⁻¹).val (σ j) (σ i)) (h2 : ∀ i j, (a⁻¹).val i j = b.val (σ j) (σ i)) : hl a ≤ hl b :=
  max_le ((mnorm_le_iff (glHeight_nonneg _)).2 fun i j => h1 i j ▸ (le_mnorm _ _ _).trans (le_max_right _ _))
    ((mnorm_le_iff (glHeight_nonneg _)).2 fun i j => h2 i j ▸ (le_mnorm _ _ _).trans (le_max_left _ _))
variable [NeZero n]
theorem ht_perm {a b : GG F S0 n} (σ : Fin n → Fin n)
    (h1 : ∀ i j, en a i j = en b⁻¹ (σ j) (σ i)) (h2 : ∀ i j, en a⁻¹ i j = en b (σ j) (σ i)) : adelicHeightGL a ≤ adelicHeightGL b := by
  rw [adelicHeightGL_eq_prod, adelicHeightGL_eq_prod]
  refine mul_le_mul (mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => glHeight_nonneg _) fun w _ => hl_perm σ
      (fun i j => congrArg (·.1.1 w) (h1 i j)) fun i j => congrArg (·.1.1 w) (h2 i j))
    (Finset.prod_le_prod₀ (fun _ _ => glHeight_nonneg _) fun w _ => hl_perm σ
      (fun i j => congrArg (·.1.2 w) (h1 i j)) fun i j => congrArg (·.1.2 w) (h2 i j))
    (Finset.prod_nonneg fun _ _ => glHeight_nonneg _) (Finset.prod_nonneg fun _ _ => glHeight_nonneg _))
    (finprod_le_finprod₀ (finite_mulSupport_localHeightGL _) (fun _ => glHeight_nonneg _) (finite_mulSupport_localHeightGL _) fun v => hl_perm σ
      (fun i j => congrArg (fun x => finiteAdeleEval v x.2) (h1 i j)) fun i j => congrArg (fun x => finiteAdeleEval v x.2) (h2 i j))
    (finprod_nonneg fun _ => glHeight_nonneg _)
    (mul_nonneg (Finset.prod_nonneg fun _ _ => glHeight_nonneg _) (Finset.prod_nonneg fun _ _ => glHeight_nonneg _))
theorem le_height_siegelLevi (g : GG F S0 n) : adelicHeightGL g ≤ htA (mA g) := by
  have k : ∀ {K : Type} [NormedCommRing K] (a : GL (Fin n) K), hl a ≤ matrixEntrySupNorm (mS a).val := fun a =>
    max_le ((mnorm_le_iff (mnorm_nonneg' _)).2 fun i j => le_mnorm (mS a).val (.inl i) (.inl j))
      ((mnorm_le_iff (mnorm_nonneg' _)).2 fun i j => le_mnorm (mS a).val (.inr j) (.inr i))
  rw [htA, adelicHeightGL_eq_prod]
  refine mul_le_mul (mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => glHeight_nonneg _) fun w _ => k _)
    (Finset.prod_le_prod₀ (fun _ _ => glHeight_nonneg _) fun w _ => k _)
    (Finset.prod_nonneg fun _ _ => glHeight_nonneg _) (Finset.prod_nonneg fun _ _ => mnorm_nonneg' _))
    (finprod_le_finprod₀ (finite_mulSupport_localHeightGL _) (fun _ => glHeight_nonneg _) ?_ fun v => ?_)
    (finprod_nonneg fun _ => glHeight_nonneg _)
    (mul_nonneg (Finset.prod_nonneg fun _ _ => mnorm_nonneg' _) (Finset.prod_nonneg fun _ _ => mnorm_nonneg' _))
  · have e : (fun v => matrixEntrySupNorm (spMap (finiteAdeleEval v) (mA g).2).val) =
        fun v => hl (R := Fv F v.1) (GeneralLinearGroup.map (finiteAdeleEval v) (symplecticToGL (mA g).2)) := funext fun v =>
      (glHeight_symplecticToGL (spMap (finiteAdeleEval v) (mA g).2)).symm.trans (congrArg hl (Units.ext rfl))
    exact e ▸ finite_mulSupport_localHeightGL (symplecticToGL (mA g).2)
  · show _ ≤ matrixEntrySupNorm (spMap (finiteAdeleEval v) (mS g.2)).val
    rw [spMap_siegelLevi]; exact k _
def sq {A : Type} [CommRing A] (x : Fin n → A) : Sym n A := ⟨of fun i j => x i * x j, by ext i j; simp [mul_comm]⟩
theorem symSquare_transpose_sq {A : Type} [CommRing A] (g : Matrix (Fin n) (Fin n) A) (x : Fin n → A) : symCongruence gᵀ (sq x) = sq (x ᵥ* g) :=
  Subtype.ext (Matrix.ext fun i j => by
    simp only [symCongruence_val, sq, mul_apply, of_apply, transpose_apply, vecMul, dotProduct, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
theorem sq_inj {x y : Fin n → F} (h : sq x = sq y) : x = y ∨ x = -y := by
  have k : ∀ i j, x i * x j = y i * y j := fun i j => congrArg (fun b : Sym n F => b.1 i j) h
  by_cases h0 : ∀ i, x i = 0
  · exact .inl (funext fun i => by have := k i i; rw [h0] at this ⊢; simpa [eq_comm] using this)
  · push Not at h0
    obtain ⟨i, hi⟩ := h0
    rcases mul_self_eq_mul_self_iff.1 (k i i) with e | e
    · exact .inl (funext fun j => mul_left_cancel₀ hi (by rw [k, e]))
    · exact .inr (funext fun j => mul_left_cancel₀ hi (by rw [k, e]; simp))
theorem theta_bd {B : Set (Fin n → AA F S0)} (hB : IsCompact B) : ∃ C r : ℝ, ∀ g : GG F S0 n,
    ∑' x : Fin n → F, B.indicator (1 : (Fin n → AA F S0) → ℝ≥0∞) (rv x g) ≤ ENNReal.ofReal (C * (1 + adelicHeightGL g) ^ r) := by
  let N : (Fin n → AA F S0) → GA F S0 n := fun y => nA (sq fun i => (y i).1) (sq fun i => (y i).2)
  have sc : ∀ {A X : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [TopologicalSpace X]
      {f : X → Fin n → A}, (∀ i, Continuous fun x => f x i) → Continuous fun x => nS (sq (f x)) := fun h =>
    continuous_siegelUnipotent.comp (Continuous.subtype_mk (continuous_matrix fun i j => (h i).mul (h j)) _)
  have Nc : Continuous N := ((continuous_pi fun w => sc (f := fun (y : Fin n → AA F S0) i => (y i).1.1 w) fun i => by fun_prop).prodMk
    (continuous_pi fun w => sc (f := fun (y : Fin n → AA F S0) i => (y i).1.2 w) fun i => by fun_prop)).prodMk 
    (sc (f := fun (y : Fin n → AA F S0) i => (y i).2) fun i => by fun_prop)
  obtain ⟨C, r, h⟩ := tCount F S0 n _ (hB.image Nc)
  refine ⟨2 * |C|, |r|, fun g => ?_⟩
  let a : GG F S0 n := (invTranspose g.1, invTranspose g.2)
  obtain ⟨h1, h2⟩ := h (mA a) (mA a)
  set T := {γ : Sp n F | (mA a)⁻¹ * ιG S0 γ * mA a ∈ N '' B}
  have cj : ∀ {A : Type} [CommRing A] (g : GL (Fin n) A) (x), (mS (invTranspose g))⁻¹ * nS (sq x) * mS (invTranspose g) =
      nS (sq (x ᵥ* g.val)) := fun g x => by
    have := siegelLevi_conj_siegelUnipotent (invTranspose g)⁻¹ (sq x)
    rw [siegelLevi_inv, inv_inv] at this
    rw [this, ← symSquare_transpose_sq]; rfl
  have m : ∀ x, rv x g ∈ B → nS (sq x) ∈ T := fun x hx => ⟨_, hx, by
    have e1 : (fun i => (rv x g i).1) = (fun i => toSemilocalRing F S0 (x i)) ᵥ* g.1.val := funext fun i => by
      simp [rv, em, en, vecMul, dotProduct, Prod.fst_sum, toA]
    have e2 : (fun i => (rv x g i).2) = (fun i => toFiniteAdelesAway F S0 (x i)) ᵥ* g.2.val := funext fun i => by
      simp [rv, em, en, vecMul, dotProduct, Prod.snd_sum, toA]
    have sm : ∀ {A : Type} [CommRing A] (p : F →+* A), symMap p (sq x) = sq fun i => p (x i) := fun p =>
      Subtype.ext (Matrix.ext fun i j => map_mul p _ _)
    have k : ∀ {B : Type} [CommRing B] (f : RR F S0 →+* B), nS (symMap f (sq ((fun i => toSemilocalRing F S0 (x i)) ᵥ* g.1.val))) =
        (mS (GeneralLinearGroup.map f (invTranspose g.1)))⁻¹ * nS (symMap f (sq fun i => toSemilocalRing F S0 (x i))) *
          mS (GeneralLinearGroup.map f (invTranspose g.1)) := fun f => by
      rw [← spMap_siegelUnipotent, ← cj, spMap_mul, spMap_mul, ← siegelLevi_inv, spMap_siegelLevi, spMap_siegelLevi, spMap_siegelUnipotent, map_inv, siegelLevi_inv]
    simp only [N]
    rw [← adelicSiegelUnipotent_rational, e1, e2, sm, sm]
    exact Prod.ext (Prod.ext (funext fun w => k (evR w)) (funext fun w => k (evS w))) (cj _ _).symm⟩
  let s : Sp n F → Fin n → F := Function.invFun fun x => nS (sq x)
  have sub : {x | rv x g ∈ B} ⊆ s '' T ∪ (fun γ => -s γ) '' T := fun x hx => by
    rcases sq_inj (siegelUnipotent_injective (Function.invFun_eq (f := fun x => nS (sq x)) ⟨x, rfl⟩)) with e | e
    exacts [.inl ⟨_, m x hx, e⟩, .inr ⟨_, m x hx, neg_eq_iff_eq_neg.2 e⟩]
  have fin := (h1.image s).union (h1.image fun γ => -s γ)
  have c1 : ({x | rv x g ∈ B}.ncard : ℝ) ≤ 2 * T.ncard := by
    have := (Set.ncard_le_ncard sub fin).trans ((Set.ncard_union_le _ _).trans
      (add_le_add (Set.ncard_image_le h1) (Set.ncard_image_le h1)))
    rw [two_mul]; exact_mod_cast this
  have ha : htA (mA a) ≤ adelicHeightGL g := (height_siegelLevi_le a).trans (ht_perm id (fun _ _ => rfl) fun _ _ => rfl)
  have p := htA_pos (mA a)
  rw [show (fun x => B.indicator (1 : (Fin n → AA F S0) → ℝ≥0∞) (rv x g)) = {x | rv x g ∈ B}.indicator fun _ => 1 from rfl,
    ← tsum_subtype, ENNReal.tsum_set_const, mul_one, ← (fin.subset sub).cast_ncard_eq, ENat.toENNReal_coe,
    ← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal (c1.trans ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul (le_abs_self _) ((Real.rpow_le_rpow_of_exponent_le
    (by linarith) (le_abs_self r)).trans (Real.rpow_le_rpow (by linarith) (by linarith) (abs_nonneg _)))
    (by positivity) (abs_nonneg _))) two_pos.le
def RapidDecay (Φ : GG F S0 n → ℂ) : Prop := ∀ N : ℕ, ∃ B, ∀ g : NormOneAdelicGL F S0 n, ∃ γ, ‖Φ g.1‖ * (1 + adelicHeightGL (rationalToAdelicGL₃ γ * g.1)) ^ N ≤ B
theorem theta_int (hd : RapidDecay Φ) (l : GeneralLinearMeasureData F S0 (Fin n)) {B : Set (Fin n → AA F S0)} (hB : IsCompact B) :
    ∫⁻ g in l.D, (∑' x : Fin n → F, B.indicator 1 (rv x g.1)) * ‖Φ g.1‖ₑ ^ 2 ∂l.μ ≠ ∞ := by
  obtain ⟨C, r, h⟩ := theta_bd hB
  obtain ⟨N, hN⟩ := exists_nat_ge |r|
  obtain ⟨B1, h1⟩ := hd N
  refine ((lintegral_mono (g := fun _ => ENNReal.ofReal (|C| * (B1 * B1))) fun g => ?_).trans_lt ?_).ne
  · obtain ⟨γ, k⟩ := h1 g
    have p := adelicHeightGL_pos (rationalToAdelicGL₃ γ * g.1)
    have e : ∑' x : Fin n → F, B.indicator (1 : (Fin n → AA F S0) → ℝ≥0∞) (rv x g.1) =
        ∑' x : Fin n → F, B.indicator 1 (rv x (rationalToAdelicGL₃ γ * g.1)) := by
      simp only [rv_ratGL_mul]
      exact ((Equiv.mk (· ᵥ* γ.val) (· ᵥ* (γ⁻¹).val) (fun x => by simp) fun x => by simp).tsum_eq
        fun x => B.indicator (1 : (Fin n → AA F S0) → ℝ≥0∞) (rv x g.1)).symm
    simp only
    rw [e, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    refine (mul_le_mul_left ((h _).trans (CuspFormDecay.ofReal_mono (by linarith))) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    have a : (1 + adelicHeightGL (rationalToAdelicGL₃ γ * g.1)) ^ |r| ≤ (1 + adelicHeightGL (rationalToAdelicGL₃ γ * g.1)) ^ N := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) hN
    have b : 1 ≤ (1 + adelicHeightGL (rationalToAdelicGL₃ γ * g.1)) ^ N := one_le_pow₀ (by linarith)
    have c := (le_mul_of_one_le_right (norm_nonneg _) b).trans k
    nlinarith [norm_nonneg (Φ g.1), mul_le_mul k c (norm_nonneg _) ((norm_nonneg _).trans c),
      mul_le_mul_of_nonneg_right a (sq_nonneg ‖Φ g.1‖)]
  · rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (generalLinearFiniteVolume₂ F S0 _ l)
theorem theta_shift {B : Set (Fin n → AA F S0)} (t : Fin n → AA F S0) (g : GG F S0 n) :
    ∑' x : Fin n → F, {y | y - t ∈ B}.indicator (1 : (Fin n → AA F S0) → ℝ≥0∞) (rv x g) ≤
      ∑' x : Fin n → F, (B - B).indicator 1 (rv x g) := by
  by_cases h : ∃ x0, rv x0 g - t ∈ B
  · obtain ⟨x0, h0⟩ := h
    rw [← (Equiv.subRight x0).tsum_eq fun x => (B - B).indicator (1 : (Fin n → AA F S0) → ℝ≥0∞) (rv x g)]
    refine ENNReal.tsum_le_tsum fun x => ?_
    by_cases hx : rv x g - t ∈ B
    · rw [Set.indicator_of_mem (show rv x g ∈ {y | y - t ∈ B} from hx), Set.indicator_of_mem]
      · rfl
      · refine ⟨_, hx, _, h0, ?_⟩
        simp only [rv, Equiv.subRight_apply, Pi.sub_apply, map_sub, sub_sub_sub_cancel_right, ← sub_vecMul]; rfl
    · rw [Set.indicator_of_notMem (show rv x g ∉ {y | y - t ∈ B} from hx)]; exact zero_le
  · push Not at h
    simp [h]
variable (v : Pf F S0)
open Classical in
def sing (y : Fv F v.1) : AA F S0 := (0, Af.mk' (fun u => Pi.single (M := fun u : Pf F S0 => Fv F u.1) v y u)
  ((eventually_cofinite_ne v).mono fun u hu => by simp [Pi.single_eq_of_ne hu]))
theorem sing_self (y : Fv F v.1) : finiteAdeleEval v (sing v y).2 = y := by simp [sing, finiteAdeleEval_mk]
theorem sing_ne (y : Fv F v.1) {u} (h : u ≠ v) : finiteAdeleEval u (sing v y).2 = 0 := by
  classical
  simp [sing, finiteAdeleEval_mk, Pi.single_eq_of_ne h]
theorem sing_cpt (p : Fv F v.1) (hp : p ≠ 0) : ∃ K : Set (AA F S0), IsCompact K ∧ ∀ y, ‖y‖ ≤ ‖p‖ → sing v y ∈ K :=
  ⟨_, isCompact_integralFiniteAdeles₃.image (f := fun z => ((0, (sing v p).2 * z) : AA F S0)) (by fun_prop), fun y hy =>
    ⟨(sing v (y / p)).2, fun u => by
      show ‖finiteAdeleEval u _‖ ≤ 1
      by_cases e : u = v
      · subst e; rw [sing_self, norm_div]; exact div_le_one_of_le₀ hy (norm_nonneg _)
      · simp [sing_ne v _ e], Prod.ext rfl (finiteAdelesAway_ext fun u => by
      by_cases e : u = v
      · subst e; simp only [map_mul, sing_self]; field_simp
      · simp [sing_ne v _ e])⟩⟩
theorem upper (h : IsNondegenerateAdeleCharacter₂ χ) (hΦ : Aut Φ) (hd : RapidDecay Φ) (l : GeneralLinearMeasureData F S0 (Fin n)) {B : Set (Fin n → AA F S0)} (hB : IsCompact B) :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ m : ℕ, ∃ S D, IsClosed S ∧ IsFundamentalDomain (ΓR n F S0 0) D l.μ ∧
      ∫⁻ g in D, TruncatedWhittakerNormSq χ Φ S 1 g.1 ∂l.μ ≤ ENNReal.ofReal (qv v.1 ^ (m * n)) * M ∧ ∀ y ∈ B, ∀ x : Fin n → AA F S0,
        (∀ i, (x i).1 = (y i).1 ∧ (∀ u ≠ v, finiteAdeleEval u (x i).2 = finiteAdeleEval u (y i).2) ∧
          ‖finiteAdeleEval v (x i).2‖ ≤ qv v.1 ^ m * ‖finiteAdeleEval v (y i).2‖) → x ∈ S := by
  classical
  obtain ⟨R, hR⟩ := hB.exists_bound_of_continuousOn (f := fun y i => finiteAdeleEval v (y i).2)
    (continuous_pi fun i => (continuous_finiteAdeleEval v).comp (by fun_prop)).continuousOn
  obtain ⟨p, hp⟩ := NormedField.exists_lt_norm (Fv F v.1) |R|
  have p0 : p ≠ 0 := norm_pos_iff.1 ((abs_nonneg _).trans_lt hp)
  obtain ⟨K, hK, hs⟩ := sing_cpt v p p0
  have hB' := hB.add (isCompact_univ_pi fun _ : Fin n => hK)
  set B' := B + Set.univ.pi fun _ : Fin n => K
  refine ⟨_, theta_int hd l (B := B' - B') (by simpa [sub_eq_add_neg] using hB'.add hB'.neg), fun m => ?_⟩
  let J := Fintype.piFinset fun _ : Fin n => RR' v.1 m
  let t : (Fin n → Fv F v.1) → Fin n → AA F S0 := fun j i => sing v (p * ((unif v.1).val ^ m)⁻¹ * j i)
  have cl : IsClosed (⋃ j ∈ J, {y | y - t j ∈ B'}) :=
    J.finite_toSet.isClosed_biUnion fun j _ => hB'.isClosed.preimage (continuous_sub_right _)
  obtain ⟨D, hD, hI⟩ := chain h hΦ cl l (n - 1) 0 (by have := NeZero.pos n; omega)
  refine ⟨_, D, cl, hD, hI.trans ?_, fun y hy x hx => ?_⟩
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun g => ?_
    simp only
    rw [← mul_assoc]
    refine mul_le_mul_left ?_ _
    calc _ ≤ ∑' x : Fin n → F, ∑ j ∈ J, {y | y - t j ∈ B'}.indicator (1 : (Fin n → AA F S0) → ℝ≥0∞) (rv x g.1) :=
          ENNReal.tsum_le_tsum fun x => Set.indicator_apply_le' (fun hx => by
            obtain ⟨j, a, b⟩ := Set.mem_iUnion₂.1 hx
            exact (Set.indicator_of_mem b _).symm.trans_le (Finset.single_le_sum (f := fun j =>
              {y | y - t j ∈ B'}.indicator (1 : (Fin n → AA F S0) → ℝ≥0∞) (rv x g.1)) (fun _ _ => zero_le) a))
            fun _ => zero_le
      _ ≤ ∑ j ∈ J, ∑' x : Fin n → F, (B' - B').indicator 1 (rv x g.1) := by
          rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
          exact Finset.sum_le_sum fun j _ => theta_shift _ _
      _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, Fintype.card_piFinset, Nat.cast_prod]
          simp [(R_spec v.1 m).1, pow_mul]
  · have q0 := residueCard_pos₃ v.1
    have u0 : (unif v.1).val ^ m ≠ 0 := pow_ne_zero _ (unif v.1).ne_zero
    have b : ∀ i, ‖finiteAdeleEval v (y i).2‖ ≤ ‖p‖ := fun i =>
      ((norm_le_pi_norm (fun i => finiteAdeleEval v (y i).2) i).trans (hR y hy)).trans ((le_abs_self _).trans hp.le)
    choose j h1 h2 using fun i => (R_spec v.1 m).2.2.2 (finiteAdeleEval v (x i).2 * (unif v.1).val ^ m / p) (by
      rw [norm_div, norm_mul, norm_uniformizer_pow₃, div_le_one (norm_pos_iff.2 p0), inv_pow, ← div_eq_mul_inv,
        div_le_iff₀' (by positivity)]
      exact (hx i).2.2.trans (mul_le_mul_of_nonneg_left (b i) (by positivity)))
    refine Set.mem_iUnion₂.2 ⟨j, Fintype.mem_piFinset.2 h1, y, hy,
      fun i => sing v (finiteAdeleEval v (x i).2 - p * ((unif v.1).val ^ m)⁻¹ * j i - finiteAdeleEval v (y i).2), fun i _ => hs _
        (norm_sub_le_of_le_local ?_ (b i)), funext fun i => Prod.ext (by simp [t, sing, (hx i).1]) (finiteAdelesAway_ext fun u => ?_)⟩
    · rw [show finiteAdeleEval v (x i).2 - p * ((unif v.1).val ^ m)⁻¹ * j i = p * ((unif v.1).val ^ m)⁻¹ *
        (finiteAdeleEval v (x i).2 * (unif v.1).val ^ m / p - j i) by field_simp, norm_mul, norm_mul, norm_inv, norm_uniformizer_pow₃, mul_assoc]
      exact mul_le_of_le_one_right (norm_nonneg _) ((inv_mul_le_iff₀ (by positivity)).2 (by simpa using h2 i))
    · by_cases e : u = v
      · subst e; simp [t, sing_self]
      · simp [t, sing_ne v _ e, (hx i).2.1 u e]
end LocalHarmonicAnalysis.Four
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
open scoped ComplexConjugate ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Four
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.Red AdelicThetaCover
open CellEstimates.MirabolicSeriesAndConstantTerms (rowGrp Col NN map_rowGrp)
variable {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
  {Φ : GG F S0 n → ℂ} {χ : AddChar (AA F S0) ℂ} [NeZero n] {v : Pf F S0}
variable (v) in
def eV : GL (Fin n) (Fv F v.1) →* GG F S0 n := (MonoidHom.inr _ _).comp (embL v)
def cV (v : Pf F S0) : GG F S0 n →* GL (Fin n) (Fv F v.1) := (GeneralLinearGroup.map (finiteAdeleEval v)).comp (MonoidHom.snd _ _)
theorem cV_eV_eq_self (g : GL (Fin n) (Fv F v.1)) : cV v (eV v g) = g := (finitePlaceEmbeddingGL_spec v g).1
theorem eV_ne (g : GL (Fin n) (Fv F v.1)) {u} (h : u ≠ v) : cV u (eV v g) = 1 := (finitePlaceEmbeddingGL_spec v g).2 u h
theorem eV_fst (g : GL (Fin n) (Fv F v.1)) : (eV v g).1 = 1 := rfl
theorem GG_ext_of_components {a b : GG F S0 n} (h : a.1 = b.1) (h' : ∀ u, cV u a = cV u b) : a = b := Prod.ext h (finiteAdelicGL_ext h')
theorem eV_cont : Continuous (eV (n := n) v) := continuous_const.prodMk (continuous_finitePlaceEmbeddingGL v)
theorem eV_conj (t : GL (Fin n) (Fv F v.1)) (x : GG F S0 n) :
    eV v t * x * (eV v t)⁻¹ = x * eV v ((cV v x)⁻¹ * (t * cV v x * t⁻¹)) := GG_ext_of_components (by simp [eV_fst]) fun u => by
  by_cases e : u = v
  · subst e; simp [cV_eV_eq_self]
  · simp [eV_ne _ e]
theorem localEmbedding_mem_normOne {g : GL (Fin n) (Fv F v.1)} (h : ‖g.val.det‖ = 1) : eV v g ∈ G1 F S0 (Fin n) := by
  have k : ∀ u, finiteAdeleEval u (eV v g).2.val.det = (cV u (eV v g)).val.det := fun u => RingHom.map_det _ _
  rw [mem_normOneAdelicGL_iff, abDet, eV_fst, Units.val_one, det_one, semilocalAbs_one, one_mul, finiteAdelicAbs, finprod_eq_single _ v fun u e => by
    rw [k, eV_ne _ e]; simp, k, cV_eV_eq_self, h]
theorem eV_V {g : GL (Fin n) (Fv F v.1)} (h : UniT g) : eV v g ∈ ColumnUnipotentRadical n F S0 1 := by
  refine mem_columnUnipotentRadical_iff.2 ⟨rad_col.1 (Rad.one _), fun i j e => finiteAdelesAway_ext fun u => ?_⟩
  have hij : j ≤ i := Fin.le_def.2 (by omega)
  show (cV u (eV v g)).val i j = _
  rw [apply_ite (finiteAdeleEval u), map_one, map_zero]
  by_cases e : u = v
  · subst e; rw [cV_eV_eq_self, h i j hij, one_apply]; simp [eq_comm]
  · rw [eV_ne _ e, Units.val_one, one_apply]; simp [eq_comm]
def tm (n : ℕ) [NeZero n] (m : ℕ) : Fin n → ℤ := cst (e0 n (m * n)) + fun _ => -(m : ℤ)
theorem norm_det_tm_eq_one (v : Pl F) (m : ℕ) : ‖(tμ n v (tm n m)).val.det‖ = 1 := by
  rw [norm_det_tμ]; simp [tm, cst, e0, Finset.sum_add_distrib, ← Nat.cast_sum, mul_comm]
set_option maxHeartbeats 1000000 in
theorem whittaker_lower_bound_sq_mul_measure_le (h : IsNondegenerateAdeleCharacter₂ χ) (hΦ : Aut Φ) (hd : RapidDecay Φ) (l : GeneralLinearMeasureData F S0 (Fin n)) {Ω : Set (NormOneAdelicGL F S0 n)} (hΩ : IsCompact Ω)
    (hK : ∀ ω ∈ Ω, ∀ ω' ∈ Ω, cV v (ω.1 * ω'.1⁻¹) ∈ IntegralGLSubgroup v.1 (Fin n)) : ∃ C : ℝ, ∀ (m : ℕ) (c : ℝ), 0 ≤ c →
    (∀ ω ∈ Ω, c ≤ ‖PartialWhittakerFunction χ 1 Φ (eV v (tμ n v.1 (tm n m)) * ω.1)‖) →
      c ^ 2 * qv v.1 ^ (m * n * (n - 1)) * l.μ.real Ω ≤ C * qv v.1 ^ (m * n) := by
  classical
  have := l.haar
  have := unimodL l
  obtain ⟨M, hM, H⟩ := upper v h hΦ hd l (hΩ.image ((continuous_rowVector (eA n F)).comp continuous_subtype_val))
  have cK := (integralGLSubgroup_compact (v := v.1) (ι := Fin n)).image (eV_cont (v := v))
  have cO := hΩ.image continuous_subtype_val
  have fin := ΓL_inter (((cK.mul (cO.mul cO.inv)).mul cK).mul cK.inv)
  set T := (eV v '' IntegralGLSubgroup v.1 (Fin n) * (Subtype.val '' Ω * (Subtype.val '' Ω)⁻¹) * eV v '' IntegralGLSubgroup v.1 (Fin n) *
    (eV v '' IntegralGLSubgroup v.1 (Fin n))⁻¹) ∩ (ΓL F S0 (Fin n) : Set _)
  refine ⟨T.ncard * M.toReal, fun m c c0 hc => ?_⟩
  obtain ⟨S, D, hS, hD, hI, hmem⟩ := H m
  set μ := e0 n (m * n)
  set t := tμ n v.1 (tm n m) with ht
  have μ0 : ∀ i j : Fin n, i < j → μ j = 0 := fun i j e => Pi.single_eq_of_ne (fun e' => by simp [e'] at e) _
  have hUK : ∀ f ∈ UpperTriangularResidueArrays v.1 μ, hU μ f ∈ IntegralGLSubgroup v.1 (Fin n) := fun f hf => mem_integralGL_iff_norm_det.2 ⟨fun i j => by
    rw [hU, unitriangular_val]; split_ifs with a
    · simpa [μ0 i j a] using (R_spec v.1 _).2.1 _ ((mem_Hs.1 hf i j).1 a)
    all_goals simp, by rw [hU, (uniT_uU _).det, norm_one]⟩
  let y : (Fin n → Fin n → Fv F v.1) → NormOneAdelicGL F S0 n := fun f => ⟨eV v (hU μ f * t), localEmbedding_mem_normOne (by
    rw [Units.val_mul, det_mul, hU, (uniT_uU _).det, one_mul, norm_det_tm_eq_one])⟩
  let Y : (Fin n → Fin n → Fv F v.1) → Set (NormOneAdelicGL F S0 n) := fun f => ((y f)⁻¹ * ·) ⁻¹' Ω
  have Ym : ∀ f, MeasurableSet (Y f) := fun f => hΩ.measurableSet.preimage (measurable_const_mul _)
  have yv : ∀ f (g : NormOneAdelicGL F S0 n), g.1 = eV v (hU μ f) * (eV v t * ((y f)⁻¹ * g).1) := fun f g => by
    simp [y, mul_assoc]
  have dis : Set.PairwiseDisjoint (UpperTriangularResidueArrays v.1 μ : Set _) Y := fun f hf f' hf' e => Set.disjoint_left.2 fun g a b => e (by
    have := hK _ b _ a
    simp only [y, Subgroup.coe_mul, Subgroup.coe_inv, _root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left,
      map_mul, map_inv, cV_eV_eq_self, ht, tm, tμ_add] at this
    refine (hermiteNormalForm_unique hf hf' ?_).2
    rw [← mul_assoc (hU μ f), ← mul_assoc (hU μ f')⁻¹, ← mul_assoc (tμ n v.1 (cst μ))⁻¹, tμ_const_comm,
      inv_mul_cancel_left] at this
    simpa [Four.hM, mul_assoc] using this)
  have lo : ENNReal.ofReal (c ^ 2) * l.μ (⋃ f ∈ UpperTriangularResidueArrays v.1 μ, Y f) ≤ ∫⁻ g in ⋃ f ∈ UpperTriangularResidueArrays v.1 μ, Y f, TruncatedWhittakerNormSq χ Φ S 1 g.1 ∂l.μ := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono' (Finset.measurableSet_biUnion _ fun f _ => Ym f) fun g hg => ?_
    obtain ⟨f, hf, a⟩ := Set.mem_iUnion₂.1 hg
    have uV := eV_V (v := v) (g := hU μ f) (uniT_uU _)
    rw [yv f g, TruncatedWhittakerNormSq, rv_eA_mul_of_inR (inR_V uV), W_V h hΦ uV, Set.indicator_of_mem, Pi.one_apply, one_mul, ← ofReal_norm,
      norm_mul, h.nrm, one_mul, ← ENNReal.ofReal_pow (norm_nonneg _)]
    · exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ c0 (hc _ a) _)
    refine hmem _ ⟨_, a, rfl⟩ _ fun i => ?_
    simp only [Function.comp, rv_eA_eq_en_lst]
    generalize ((y f)⁻¹ * g).1 = ω
    have k : ∀ u (x : GG F S0 n), finiteAdeleEval u (en x (lastIndex₃ n) i).2 = (cV u x).val (lastIndex₃ n) i := fun _ _ => rfl
    refine ⟨by simp [en, eV_fst], fun u e => by rw [k, k, map_mul, eV_ne _ e, one_mul], ?_⟩
    rw [k, k, map_mul, cV_eV_eq_self, Units.val_mul, ht, tμ, dg, diagonal_mul, norm_mul, norm_unif_zpow, ← zpow_natCast]
    exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (one_lt_residueCard₇ _).le (by simp [tm, cst])) (norm_nonneg _)
  have up := WhittakerL2Bounds.lint_count hD (Finset.measurableSet_biUnion (UpperTriangularResidueArrays v.1 μ) fun f _ => Ym f) (N := T.ncard) (fun x => by
      rcases Set.eq_empty_or_nonempty {γ : ΓR n F S0 0 | γ.1 * x ∈ ⋃ f ∈ UpperTriangularResidueArrays v.1 μ, Y f} with e | ⟨γ0, h0⟩
      · rw [e]; simp
      have mp : Set.MapsTo (fun γ : ΓR n F S0 0 => (γ * γ0⁻¹).1.1) {γ | γ.1 * x ∈ ⋃ f ∈ UpperTriangularResidueArrays v.1 μ, Y f} T := fun γ hγ => by
        refine ⟨?_, ΓR_le _ (γ * γ0⁻¹).2⟩
        obtain ⟨f, hf, a⟩ := Set.mem_iUnion₂.1 hγ
        obtain ⟨f', hf', b⟩ := Set.mem_iUnion₂.1 h0
        obtain ⟨δ, d1, d2⟩ := mem_ΓR.1 (γ * γ0⁻¹).2
        set ω := ((y f)⁻¹ * (γ.1 * x)).1 * ((y f')⁻¹ * (γ0.1 * x)).1⁻¹ with hω
        have e : (γ * γ0⁻¹).1.1 = eV v (hU μ f) * (eV v t * ω * (eV v t)⁻¹) * (eV v (hU μ f'))⁻¹ := by
          simp [hω, y, mul_assoc]
        have e2 : t * cV v ω * t⁻¹ = (hU μ f)⁻¹ * cV v (rationalToAdelicGL₃ δ) * hU μ f' := by
          rw [d2, e]; simp [cV_eV_eq_self, mul_assoc]
        have u2 : UniT (t * cV v ω * t⁻¹) := by
          rw [e2]
          exact ((uniT_uU _).inv.mul (mem_unipotentGroup_iff_unitriangular.1 (map_rowGrp _ (map_rowGrp _ d1)))).mul (uniT_uU _)
        have k1 := hK _ a _ b
        have k2 : t * cV v ω * t⁻¹ ∈ IntegralGLSubgroup v.1 (Fin n) := mem_integralGL_iff_norm_det.2 ⟨fun i j => by
          rcases le_or_gt j i with c | c
          · rw [u2 i j c]; exact IsIntegralMatrix₃.one i j
          · rw [ht, norm_tμ_conj]
            exact mul_le_one₀ (zpow_le_one_of_nonpos₀ (one_lt_residueCard₇ _).le (by
              simp only [tm, cst, Pi.add_apply, show e0 n (m * n) j = 0 from μ0 i j c]; omega)) (norm_nonneg _)
              ((mem_integralGLSubgroup.1 k1).1 i j), by rw [u2.det, norm_one]⟩
        simp only
        rw [e, eV_conj, ← mul_assoc (eV v (hU μ f)) ω]
        exact Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul (Set.mem_image_of_mem _ (hUK f hf))
          (Set.mul_mem_mul (Set.mem_image_of_mem _ a) (Set.inv_mem_inv.2 (Set.mem_image_of_mem _ b))))
          (Set.mem_image_of_mem _ (mul_mem (inv_mem k1) k2))) (Set.inv_mem_inv.2 (Set.mem_image_of_mem _ (hUK f' hf')))
      have inj : Function.Injective fun γ : ΓR n F S0 0 => (γ * γ0⁻¹).1.1 := fun a b e =>
        mul_right_cancel (Subtype.ext (Subtype.ext e))
      exact ⟨fin.of_injOn mp inj.injOn, Nat.cast_le.2 (Set.ncard_le_ncard_of_injOn _ mp inj.injOn fin)⟩)
    (measurable_Gk h hΦ hS 1) fun δ ⟨γ, a, e⟩ z => by
      rw [Subgroup.coe_mul, ← show rationalToAdelicGL₃ γ = δ.1 from e, TruncatedWhittakerNormSq, TruncatedWhittakerNormSq, rv_eA_mul_of_inR (inR_rat (row_le (Nat.zero_le _) a)),
        show PartialWhittakerFunction χ 1 Φ (rationalToAdelicGL₃ γ * z.1) = _ from W_row (b := 0) h hΦ a z.1]; rfl
  have := (lo.trans up).trans (mul_le_mul_right hI _)
  rw [measure_biUnion_finset dis fun f _ => Ym f] at this
  simp only [Y, measure_preimage_mul, Finset.sum_const, nsmul_eq_mul] at this
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM)) this
  have q0 := residueCard_pos₃ v.1
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
    ENNReal.toReal_ofReal (Nat.cast_nonneg _), ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_natCast, card_Hs,
    Finset.prod_eq_single 0 (fun a _ e => by rw [show μ a = 0 from Pi.single_eq_of_ne e _, pow_zero]) (by simp)] at this
  refine le_of_eq_of_le ?_ (this.trans_eq (by ring))
  simp only [μ, e0, Pi.single_eq_same, Fin.val_zero, Nat.sub_zero, ← pow_mul, Measure.real, mul_comm (n - 1), mul_assoc]
def st : GG F S0 n →* GG F S0 n := starGLHom.prodMap starGLHom
theorem st_st (g : GG F S0 n) : st (st g) = g := Prod.ext (starGL_starGL _) (starGL_starGL _)
theorem st_cont : Continuous (st : GG F S0 n → _) := starGL_cont.prodMap starGL_cont
theorem st_rat (γ : GL (Fin n) F) : st (rationalToAdelicGL₃ γ : GG F S0 n) = rationalToAdelicGL₃ (starGL γ) :=
  Prod.ext (map_starGL _ _).symm (map_starGL _ _).symm
theorem st_ht (g : GG F S0 n) : adelicHeightGL (st g) ≤ adelicHeightGL g := ht_perm Fin.rev (fun _ _ => rfl) fun _ _ => rfl
theorem star_mem_normOne {g : GG F S0 n} (h : g ∈ G1 F S0 _) : st g ∈ G1 F S0 _ := by
  have := mem_normOneAdelicGL_iff.1 (inv_mem h)
  rw [mem_normOneAdelicGL_iff, ← this]
  exact congrArg₂ (fun a b => semilocalAbs F S0 a * finiteAdelicAbs F S0 b) (starGL_det _) (starGL_det _)
theorem mem_unipotent_iff_unitriangular {u : GG F S0 n} : u ∈ LeviUnipotentRadical F S0 n ↔ UniT u.1 ∧ UniT u.2 := by
  have k : ∀ a b : Fin n, -(a : ℤ) ≤ -(b : ℤ) ↔ b ≤ a := fun a b => by rw [Fin.le_def]; omega
  simp only [mem_adelicRadicalGL_iff, Rad, k]; rfl
theorem star_mem_unipotent {u : GG F S0 n} (h : u ∈ LeviUnipotentRadical F S0 n) : st u ∈ LeviUnipotentRadical F S0 n :=
  mem_unipotent_iff_unitriangular.2 ⟨(mem_unipotent_iff_unitriangular.1 h).1.star, (mem_unipotent_iff_unitriangular.1 h).2.star⟩
theorem Aut.st (h : Aut Φ) : Aut fun g => Φ (st g) :=
  ⟨h.1.comp st_cont, fun γ g => by simp only [map_mul, st_rat, h.2]⟩
theorem RapidDecay.st (h : RapidDecay Φ) : RapidDecay fun g => Φ (st g) := fun N => by
  obtain ⟨B, hB⟩ := h N
  refine ⟨B, fun g => ?_⟩
  obtain ⟨γ, k⟩ := hB ⟨_, star_mem_normOne g.2⟩
  refine ⟨starGL γ, le_trans ?_ k⟩
  have := st_ht (rationalToAdelicGL₃ γ * Four.st g.1)
  rw [map_mul, st_st, st_rat] at this
  have := adelicHeightGL_pos (rationalToAdelicGL₃ (starGL γ) * g.1)
  gcongr
theorem W_st (h : IsNondegenerateAdeleCharacter₂ χ) (hΦ : Aut Φ) (y) : PartialWhittakerFunction χ⁻¹ 1 (fun g => Φ (st g)) y = PartialWhittakerFunction χ 1 Φ (st y) := by
  obtain ⟨ν, E, q, -⟩ := e1Quot (F := F) (S0 := S0) (n := n) fun i => -(i : ℤ)
  let φ : LeviUnipotentRadical F S0 n ≃ₜ* LeviUnipotentRadical F S0 n :=
    { toFun := fun u => ⟨_, star_mem_unipotent u.2⟩
      invFun := fun u => ⟨_, star_mem_unipotent u.2⟩
      left_inv := fun u => Subtype.ext (st_st _)
      right_inv := fun u => Subtype.ext (st_st _)
      map_mul' := fun a b => Subtype.ext (map_mul st a.1 b.1)
      continuous_toFun := (st_cont.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (st_cont.comp continuous_subtype_val).subtype_mk _ }
  have k : ∀ u ∈ ΓL F S0 (Fin n), st u ∈ ΓL F S0 (Fin n) := fun u a => by
    obtain ⟨γ, rfl⟩ := mem_ΓL.1 a; exact mem_ΓL.2 ⟨_, (st_rat γ).symm⟩
  have q' := q.iso (Γ' := ΓL F S0 (Fin n)) φ fun u => ⟨k _, fun a => st_st u.1 ▸ k _ a⟩
  rw [← W_eq h.inv hΦ.st q, ← W_eq h hΦ q', show (φ '' E) = φ.toHomeomorph '' E from rfl,
    show ν.map φ = ν.map φ.toHomeomorph from rfl, integral_transport]
  refine integral_congr_ae (.of_forall fun u => ?_)
  have : sA (st u.1) = -sA u.1 :=
    Prod.ext (superdiagonalSum_starGL (mem_unipotent_iff_unitriangular.1 u.2).1) (superdiagonalSum_starGL (mem_unipotent_iff_unitriangular.1 u.2).2)
  show _ = Φ (st u.1 * st y) * conj (χ (sA (st u.1)))
  rw [this, ← map_mul]; rfl
end LocalHarmonicAnalysis.Four
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
open scoped ComplexConjugate ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Four
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.Red AdelicThetaCover LocalHarmonicAnalysis.CuspFormDecay
theorem near_avg {H : Type} [TopologicalSpace H] [MeasurableSpace H] [OpensMeasurableSpace H] {μ : Measure H}
    [IsFiniteMeasureOnCompacts μ] {a : H → ℝ} (ac : Continuous a) (as : HasCompactSupport a) (a0 : ∀ x, 0 ≤ a x)
    {f : H → ℂ} (fc : Continuous f) {c : ℂ} (h : ∀ x, a x ≠ 0 → ‖f x - c‖ ≤ ‖c‖ / 2) :
    (∫ x, a x ∂μ) * (‖c‖ / 2) ≤ ‖∫ x, (a x : ℂ) * f x ∂μ‖ := by
  have ai := ac.integrable_of_hasCompactSupport (μ := μ) as
  have i2 : Integrable (fun x => (a x : ℂ) * f x) μ := ((Complex.continuous_ofReal.comp ac).mul fc).integrable_of_hasCompactSupport
    (as.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)).mul_right
  have e : ∫ x, (a x : ℂ) * (f x - c) ∂μ = ∫ x, (a x : ℂ) * f x ∂μ - (∫ x, a x ∂μ : ℝ) * c := by
    simp only [mul_sub]
    refine (integral_sub i2 (ai.ofReal.mul_const c)).trans ?_
    rw [integral_mul_const]; exact congrArg (fun t => _ - t * c) integral_complex_ofReal
  have b := norm_integral_le_of_norm_le (f := fun x => (a x : ℂ) * (f x - c)) (ai.mul_const (‖c‖ / 2))
    (.of_forall fun x => (WhittakerL2Bounds.LocallyBoundedOnSupport.le fun hx => h x (by simpa using hx)).trans_eq (by
      rw [Complex.norm_real, Real.norm_of_nonneg (a0 x)]))
  rw [e, integral_mul_const] at b
  have := norm_sub_norm_le ((∫ x, a x ∂μ : ℝ) * c) (∫ x, (a x : ℂ) * f x ∂μ)
  rw [norm_sub_rev, norm_mul, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg a0)] at this
  linarith
variable {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} [NeZero n]
  {l : LeviMeasureData F S0 n} {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)}
theorem open_stab {A B : Type} [Group A] [Group B] [TopologicalSpace B] [IsTopologicalGroup B] {Φ : A × B → ℂ}
    (h : ∀ᶠ k in 𝓝 (1 : B), rt (1, k) Φ = Φ) : IsOpen {k : B | rt (1, k) Φ = Φ} :=
  ((stab Φ).comap (MonoidHom.inr A B)).isOpen_of_mem_nhds (g := 1) h
theorem finSmooth_of {Φ : GG F S0 n → ℂ} (h : ∀ᶠ k in 𝓝 (1 : FiniteAdelicGL₅ F S0 n), rt (1, k) Φ = Φ) : FinSmooth Φ := open_stab h
theorem smooth_mem (hρ : l.Cusp ρ) {φ} (hφ : φ ∈ ρ) {V : Set (GG F S0 n)} (hV : V ∈ 𝓝 1) : ∃ a : NormOneAdelicGL F S0 n → ℝ,
    Continuous a ∧ HasCompactSupport a ∧ (∀ x, 0 ≤ a x) ∧ 0 < ∫ x, a x ∂l.m.μ ∧ (∀ x, a x ≠ 0 → x.1 ∈ V) ∧
    cv l.m.μ (fun x => a x) φ ∈ ρ ∧ FinSmooth (ex (cv l.m.μ (fun x => a x) φ)) ∧ RapidDecay (ex (cv l.m.μ (fun x => a x) φ)) := by
  have := l.m.haar
  have := unimodL l.m
  obtain ⟨a, ta, ac, as, a0, a1, aV⟩ := bump_L hV
  have cl := (isClosed_normOneAdelicGL (F := F) (S0 := S0) (ι := Fin n)).isClosedEmbedding_subtypeVal
  have ac' := ac.comp (continuous_subtype_val (p := (· ∈ G1 F S0 (Fin n))))
  have as' := as.comp_isClosedEmbedding cl
  have sC := ta.2.1.comp_isClosedEmbedding cl
  refine ⟨fun x => a x.1, ac', as', fun x => a0 _,
    ac'.integral_pos_of_hasCompactSupport_nonneg_nonzero as' (fun x => a0 _) (x := 1) a1, fun x hx => aV _ hx,
    WhittakerL2Bounds.conv_mem l.m.fd measurable_id ((ta.1.comp continuous_subtype_val).integrable_of_hasCompactSupport sC)
      (WhittakerL2Bounds.LocallyBoundedOnSupport.of_cpt sC (hρ.1.1 hφ).1) hρ.1 hφ, ?_, fun N => ?_⟩
  · refine finSmooth_of ?_
    filter_upwards [((show Continuous fun k : FiniteAdelicGL₅ F S0 n => ((1, k) : GG F S0 n) by fun_prop).tendsto' 1 1 rfl).eventually
      ta.2.2.2,
      (isOpen_adelicCongruenceGL (m := 0) (.of_forall fun _ => rfl)).mem_nhds (one_mem _)] with h h1 h2
    funext g
    rw [rt, ex, ex, E2.normOneProjection_mul, E2.normOneProjection_of_mem (mem_normOneAdelicGL_iff.2 (E4.absDet_eq_one_of_mem_finiteMaximalCompact h2)), convolution_mul_right, cv]
    exact integral_congr_ae (.of_forall fun z => congrArg (· * _) (h1 (map_one _) z.1))
  · obtain ⟨B, hB⟩ := rapidL (OrderIso.refl _) (e2Siegel F S0) l.m (hρ.1.1 hφ) ta N
    refine ⟨B, fun g => (hB g).imp fun γ h => le_trans ?_ h⟩
    rw [E2.ex_coe]
    have := adelicHeightGL_pos (rationalToAdelicGL₃ γ * g.1)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add_right (le_height_siegelLevi _) _) _) (norm_nonneg _)
theorem central {v : Pl F} {ψ : AddChar (Fv F v) Circle} (𝔣 : Fam n v) (hu : 𝔣.Unr) {z : 𝔣.Z} {W} (hW : W ∈ 𝔣.FamilyWhittakerModel ψ z)
    (h1 : W 1 = 1) {B : ℝ} (hB : ∀ g, ‖W g‖ ≤ B) (k : ℤ) (g) : ‖W (g * tμ n v fun _ => k)‖ = ‖W g‖ := by
  obtain ⟨x, x1, x2⟩ := ind_val 𝔣 hu z
  have e : ∀ (k : ℤ) g, W (g * tμ n v fun _ => k) = (∏ a, x a) ^ k * W g := fun k g => by
    clear h1 hB
    induction hW using Submodule.span_induction with
    | mem W h =>
      obtain ⟨Λ, hΛ, ξ, hξ, rfl⟩ := h
      have : rt (tμ n v fun _ => k) ξ = (∏ a, x a) ^ k • ξ := funext fun y => by
        rw [rt, tμ_const_comm, ← one_mul (tμ n v _), x2 ξ hξ 1 (fun _ _ _ => rfl), Finset.prod_zpow]; rfl
      simp only [rightTranslate_mul₂, this, rightTranslate_smul, map_smul, smul_eq_mul]
    | zero => simp
    | add a b _ _ h1 h2 => simp only [Pi.add_apply, h1, h2, mul_add]
    | smul c a _ h1 => simp only [Pi.smul_apply, h1, smul_eq_mul, mul_left_comm]
  have p : 0 < ‖∏ a, x a‖ := by
    rw [norm_prod]; exact Finset.prod_pos fun a _ => x1 a ▸ Real.rpow_pos_of_pos (residueCard_pos₃ v) _
  have b : ∀ k : ℤ, ‖∏ a, x a‖ ^ k ≤ B := fun k => by simpa only [e, h1, mul_one, norm_zpow] using hB (1 * tμ n v fun _ => k)
  have o : ‖∏ a, x a‖ = 1 := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with c | c
    · obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt B ((one_lt_inv₀ p).2 c)
      have := b (-m)
      rw [_root_.zpow_neg, zpow_natCast, ← inv_pow] at this; linarith
    · obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt B c
      have := b m
      rw [zpow_natCast] at this; linarith
  rw [e, norm_mul, norm_zpow, o, _root_.one_zpow, one_mul]
theorem exists_smooth_partialWhittakerFunction_ne_zero {χ} (hχ : IsNondegenerateAdeleCharacter₂ χ) (hρ : l.Cusp ρ) : ∃ φ0 ∈ ρ, FinSmooth (ex φ0) ∧ ∃ y, PartialWhittakerFunction χ 1 (ex φ0) y ≠ 0 := by
  have := l.m.haar
  obtain ⟨φ, hφ, n0⟩ := (Submodule.ne_bot_iff _).1 hρ.2.1
  obtain ⟨g1, hg1⟩ := Function.ne_iff.1 n0
  have cφ : Continuous fun x => φ (g1 * x) := (hρ.1.1 hφ).1.comp (continuous_const_mul g1)
  obtain ⟨V, hV, hVU⟩ := (mem_nhds_induced _ _ _).1 (show {x : NormOneAdelicGL F S0 n | ‖φ (g1 * x) - φ g1‖ ≤ ‖φ g1‖ / 2} ∈ 𝓝 1 from
    ((cφ.sub continuous_const).norm.continuousAt.eventually_lt continuousAt_const
      (by simpa using hg1)).mono fun _ h => h.le)
  obtain ⟨a, ac, as, a0, ap, aV, m0, s0, -⟩ := smooth_mem hρ hφ hV
  have c0 := hρ.1.1 m0
  refine ⟨_, m0, s0, ?_⟩
  by_contra! e
  have := congrFun (W_inj hχ (aut_ex c0) (cusp_ex c0) (NeZero.pos n) (funext e)) g1.1
  rw [E2.ex_coe, cv, Pi.zero_apply] at this
  have k := near_avg (μ := l.m.μ) ac as a0 cφ fun x hx => hVU (aV x hx)
  rw [this, norm_zero] at k
  exact absurd k (not_le.2 (mul_pos ap (half_pos (norm_pos_iff.2 hg1))))
theorem ex_pure (ψ : GlobalAddCharacter F S0) {𝒰} (hU : IsCompL ψ l ρ 𝒰) {v W} (hW : W ∈ 𝒰 v) :
    ∃ Wf, IsPureWhittakerTensorGL 𝒰 Wf ∧ ∀ x, whittakerEulerProduct Wf (eV v x).2 = W x := by
  classical
  have : ∀ u, ∃ X ∈ 𝒰 u, X 1 = 1 ∧ ((∃ Y ∈ 𝒰 u, IsNormalizedSphericalGL Y) → IsNormalizedSphericalGL X) := fun u => by
    by_cases e : ∃ Y ∈ 𝒰 u, IsNormalizedSphericalGL Y
    · obtain ⟨Y, a, b⟩ := e; exact ⟨Y, a, b.1, fun _ => b⟩
    · obtain ⟨Y, a, b⟩ := (Submodule.ne_bot_iff _).1 (hU.1 u).1.2.1
      obtain ⟨g, hg⟩ := Function.ne_iff.1 b
      exact ⟨(Y g)⁻¹ • rt g Y, Submodule.smul_mem _ _ ((hU.1 u).1.1 g Y a), by
        simp [inv_mul_cancel₀ (show Y g ≠ 0 from hg)], fun h => absurd h e⟩
  choose X x1 x2 x3 using this
  refine ⟨Function.update X v W, ⟨fun u => by
    by_cases e : u = v
    · subst e; simpa using hW
    · simpa [e] using x1 u, sph_update (hU.2.1.mono x3) v W⟩, fun x => ?_⟩
  rw [whittakerEulerProduct, finprod_eq_single _ v fun u e => by
    rw [show GeneralLinearGroup.map (finiteAdeleEval u) (eV v x).2 = 1 from eV_ne x e]; simp [e, x2]]
  simp only [Function.update_self]; exact congrArg W (cV_eV_eq_self x)
theorem partialWhittakerFunction_convolution {χ} (hχ : IsNondegenerateAdeleCharacter₂ χ) {φ : NormOneAdelicGL F S0 n → ℂ} (hφ : Continuous φ) (μ : Measure (NormOneAdelicGL F S0 n)) [μ.IsHaarMeasure]
    {b : NormOneAdelicGL F S0 n → ℝ} (bc : Continuous b) (bs : HasCompactSupport b) (y) :
    PartialWhittakerFunction χ 1 (ex (cv μ (fun x => b x) φ)) y = ∫ x, PartialWhittakerFunction χ 1 (ex φ) (y * x.1) * b x ∂μ := by
  have c1 : Continuous fun p : ColumnUnipotentRadical n F S0 1 × NormOneAdelicGL F S0 n => p.1.1 := continuous_subtype_val.comp continuous_fst
  have c2 : Continuous fun p : ColumnUnipotentRadical n F S0 1 × NormOneAdelicGL F S0 n => p.2.1 := continuous_subtype_val.comp continuous_snd
  refine Eq.trans (integral_congr_ae (.of_forall fun u => ?_)) (ConstantTermBlocks.SymplecticTransfer.IsQ.swap (qV (F := F) (S0 := S0) (n := n) 1) μ
    (f := fun u x => ex φ (u.1 * (y * x.1)) * conj (χ (sA u.1)))
    (((E2.ex_cont hφ).comp (c1.mul (continuous_const.mul c2))).mul
      (Complex.continuous_conj.comp (hχ.cont.comp (sA_cont.comp c1))))
    (η := fun x => b x) (Complex.continuous_ofReal.comp bc) (bs.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)))
  simp only [ex, cv, ← integral_mul_const, ← mul_assoc u.1, E2.normOneProjection_mul (u.1 * y), E2.normOneProjection_coe]
  exact integral_congr_ae (.of_forall fun x => by simp only; ring)
theorem data (ψ : GlobalAddCharacter F S0) (hρ : l.Cusp ρ) {𝒰} (hU : IsCompL ψ l ρ 𝒰)
    (cl : ∀ φ ∈ ρ, FinSmooth (ex φ) → ∀ h0 W, IsPureWhittakerTensorGL 𝒰 W → ∃ φ' ∈ ρ,
      ex φ' ∈ Submodule.span ℂ (Set.range fun h => rt ((1, h) : AdelicGL F S0 (Fin n)) (ex φ)) ∧
      ∀ g h, WL ψ l (ex φ') (g, h) = WL ψ l (ex φ) (g, h0) * whittakerEulerProduct W h) {v W} (hW : W ∈ 𝒰 v) :
    ∃ (φ2 : NormOneAdelicGL F S0 n → ℂ) (W1 : GL (Fin n) (RR F S0) → ℂ) (Wf : FiniteAdelicGL₅ F S0 n → ℂ) (g0 : _) (c1 : ℝ), Aut (ex φ2) ∧
      RapidDecay (ex φ2) ∧ FSmooth Wf ∧ (∀ x, Wf (eV v x).2 = W x) ∧ (∀ y, PartialWhittakerFunction (x1psi0 ψ) 1 (ex φ2) y = W1 y.1 * Wf y.2) ∧
      0 < c1 ∧ ∃ N1 ∈ 𝓝 g0, ∀ g ∈ N1, c1 ≤ ‖W1 g‖ := by
  have := l.m.haar
  obtain ⟨φ0, m0, s0, ⟨g0, h0⟩, hw0⟩ := exists_smooth_partialWhittakerFunction_ne_zero (ps0 ψ) hρ
  obtain ⟨Wf, pu, pv⟩ := ex_pure ψ hU hW
  have c0 := hρ.1.1 m0
  obtain ⟨φ', m', -, e'⟩ := cl φ0 m0 s0 h0 Wf pu
  have c' := hρ.1.1 m'
  rw [whittaker_eq_partialWhittakerFunction_one ψ l (aut_ex c'), whittaker_eq_partialWhittakerFunction_one ψ l (aut_ex c0)] at e'
  obtain ⟨W0, hW0⟩ : ∃ W0 : GL (Fin n) (RR F S0) → ℂ, ∀ g, PartialWhittakerFunction (x1psi0 ψ) 1 (ex φ0) (g, h0) = W0 g := ⟨_, fun _ => rfl⟩
  have cW : Continuous W0 := by
    rw [← funext hW0]; exact (W_cont (ps0 ψ) (aut_ex c0).1 1).comp (continuous_id.prodMk continuous_const)
  simp only [hW0] at e' hw0
  have sm := smooth_pureTensor pu.2 fun u => (hU.1 u).1.2.2.1 _ (pu.1 u)
  have cc : Continuous fun p : GL (Fin n) (RR F S0) × GG F S0 n => ‖W0 (p.1 * p.2.1) - W0 g0‖ :=
    ((cW.comp (continuous_fst.mul (continuous_fst.comp continuous_snd))).sub continuous_const).norm
  obtain ⟨N1, n1, U1, u1, hN⟩ := mem_nhds_prod_iff.1 (show {p : GL (Fin n) (RR F S0) × GG F S0 n |
      ‖W0 (p.1 * p.2.1) - W0 g0‖ ≤ ‖W0 g0‖ / 2} ∈ 𝓝 (g0, 1) from
    (cc.continuousAt.eventually_lt continuousAt_const (by simpa using hw0)).mono fun _ h => h.le)
  have u2 : {x : GG F S0 n | rt x.2 (whittakerEulerProduct Wf) = whittakerEulerProduct Wf} ∈ 𝓝 1 :=
    (continuous_snd.tendsto' (1 : GG F S0 n) 1 rfl).eventually (sm.mem_nhds (rightTranslate_one₃ _))
  obtain ⟨b, bc, bs, b0, bp, bV, m2, -, d2⟩ := smooth_mem hρ m' (inter_mem u1 u2)
  refine ⟨_, fun g => ∫ x, (b x : ℂ) * W0 (g * x.1.1) ∂l.m.μ, _, g0, _, aut_ex (hρ.1.1 m2), d2, sm, pv, fun y => ?_,
    mul_pos bp (half_pos (norm_pos_iff.2 hw0)), N1, n1, fun g hg => near_avg bc bs b0 (f := fun x => W0 (g * x.1.1))
      (cW.comp (continuous_const.mul (continuous_fst.comp continuous_subtype_val)))
      fun x hx => hN (Set.mk_mem_prod hg (bV x hx).1)⟩
  rw [partialWhittakerFunction_convolution (ps0 ψ) c'.1 _ bc bs, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases hx : b x = 0
  · simp [hx]
  · have := e' (y * x.1).1 (y * x.1).2
    rw [Prod.snd_mul, show whittakerEulerProduct Wf (y.2 * x.1.2) = _ from congrFun (bV x hx).2 y.2, ← Prod.snd_mul] at this
    simp only
    rw [this, Prod.fst_mul]; ring
set_option maxHeartbeats 1000000 in
theorem halfBd (ψ : GlobalAddCharacter F S0) (l : LeviMeasureData F S0 n) : HalfBd2 ψ l := by
  intro ρ hρ 𝒰 hU cl v 𝔣 z hu hle ⟨W, hW, hs⟩
  have := l.m.haar
  obtain ⟨φ2, W1, Wf, g0, c1, A2, d2, sm, pv, key, c1p, N1, n1, lw⟩ := data ψ hρ hU cl hW
  set χ := x1psi0 ψ
  have hχ : IsNondegenerateAdeleCharacter₂ χ := ps0 ψ
  obtain ⟨B, hB⟩ := d2 0
  have cen := central 𝔣 hu (hle hW) hs.1 (B := B / c1) fun x => by
    have := ConstantTermBlocks.SymplecticTransfer.IsQ.norm_le (qV (F := F) (S0 := S0) (n := n) 1) (C := B) (f := fun u =>
      ex φ2 (u.1 * ((g0, 1) * eV v x)) * conj (χ (sA u.1))) (.of_forall fun u => by
        obtain ⟨γ, h⟩ := hB (pj (u.1 * ((g0, 1) * eV v x)))
        rw [norm_mul, Complex.norm_conj, hχ.nrm, mul_one]
        simpa [ex, E2.normOneProjection_coe] using h)
    rw [show ∫ u in UnipotentColumnFundamentalDomain n F S0 1, _ ∂_ = _ from key _, norm_mul, Prod.fst_mul, Prod.snd_mul, eV_fst, mul_one, one_mul,
      pv] at this
    rw [le_div_iff₀' c1p]
    exact (mul_le_mul_of_nonneg_right (lw g0 (mem_of_mem_nhds n1)) (norm_nonneg _)).trans this
  refine loc_bd (ψ.ne v) 𝔣 hu (hle hW) hs fun du h => ?_
  obtain ⟨τ, τc, ττ, τ1, τe, χ', Φ', hχ', A', d', eW⟩ : ∃ τ : GG F S0 n →* GG F S0 n, Continuous τ ∧ (∀ g, τ (τ g) = g) ∧
      (∀ g ∈ G1 F S0 _, τ g ∈ G1 F S0 _) ∧ (∀ x, τ (eV v x) = eV v (tw du x)) ∧ ∃ χ' Φ', IsNondegenerateAdeleCharacter₂ χ' ∧ Aut Φ' ∧ RapidDecay Φ' ∧
      ∀ y, PartialWhittakerFunction χ' 1 Φ' y = PartialWhittakerFunction χ 1 (ex φ2) (τ y) := by
    cases du
    · exact ⟨MonoidHom.id _, continuous_id, fun _ => rfl, fun _ h => h, fun _ => rfl, χ, _, hχ, A2, d2, fun _ => rfl⟩
    · refine ⟨st, st_cont, st_st, fun _ => star_mem_normOne, fun x => GG_ext_of_components starGL_one fun u => ?_, χ⁻¹, _, hχ.inv, A2.st, d2.st,
        W_st hχ A2⟩
      refine (map_starGL _ _).trans ?_
      show starGL (cV u (eV v x)) = _
      by_cases e : u = v
      · subst e; rw [cV_eV_eq_self, cV_eV_eq_self]; rfl
      · rw [eV_ne _ e, eV_ne _ e, starGL_one]
  set c : GG F S0 n := (g0, 1) * eV v (tw du h) with hc
  set s := E2.zA S0 n (E2.tA c)
  have ec : s * (pj c).1 = c := by rw [E2.normOneProjection_val, ← mul_assoc, ← E2.splitCenter_add, add_neg_cancel, E2.splitCenter_zero, one_mul]
  let p : NormOneAdelicGL F S0 n := ⟨_, τ1 _ (pj c).2⟩
  have cτ : Continuous fun ω : NormOneAdelicGL F S0 n => τ ω.1 := τc.comp continuous_subtype_val
  obtain ⟨Ω, o1, o2, hΩ⟩ := local_compact_nhds (show {ω : NormOneAdelicGL F S0 n | (s * τ ω.1).1 ∈ N1 ∧
      rt (c.2⁻¹ * (τ ω.1).2) Wf = Wf ∧ cV v (ω.1 * p.1⁻¹) ∈ IntegralGLSubgroup v.1 (Fin n)} ∈ 𝓝 p from
    ((show Continuous fun ω : NormOneAdelicGL F S0 n => (s * τ ω.1).1 by fun_prop).continuousAt.eventually (by
      simp only [p, ττ, ec]; simpa [hc, eV_fst] using n1)).and
    (((show Continuous fun ω : NormOneAdelicGL F S0 n => c.2⁻¹ * (τ ω.1).2 by fun_prop).continuousAt.eventually (sm.mem_nhds (by
      simp [p, ττ, E2.normOneProjection_snd]))).and
    ((show Continuous fun ω : NormOneAdelicGL F S0 n => cV v (ω.1 * p.1⁻¹) from (glMap_cont (continuous_finiteAdeleEval v)).comp
      (continuous_snd.comp (continuous_subtype_val.mul continuous_const))).continuousAt.eventually (integralGLSubgroup_open.mem_nhds (by
        simp only [mul_inv_cancel, map_one]; exact one_mem _)))))
  obtain ⟨C, hC⟩ := whittaker_lower_bound_sq_mul_measure_le hχ' A' d' l.m hΩ fun ω a ω' b => by
    simpa [mul_assoc] using mul_mem (o2 a).2.2 (inv_mem (o2 b).2.2)
  have Op : 0 < l.m.μ.real Ω := ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds _ o1).ne' hΩ.measure_lt_top.ne
  refine ⟨C / (c1 ^ 2 * l.m.μ.real Ω), fun m => ?_⟩
  have tm' : ∀ a b : GL (Fin n) (Fv F v.1), tw du (a * b) = tw du a * tw du b := fun a b => by
    cases du <;> simp [tw, starGL_mul]
  have e1 : ‖W (tw du (tμ n v.1 (tm n m) * h))‖ = ‖W (tw du (tμ n v.1 (cst (e0 n (m * n))) * h))‖ := by
    rw [tm, tμ_add, mul_assoc, ← tμ_const_comm, ← mul_assoc, tm']
    cases du
    · exact cen _ _
    · rw [show tw true (tμ n v.1 fun _ => -(m : ℤ)) = _ from starGL_tμ _]; exact cen _ _
  have := hC m (c1 * ‖W (tw du (tμ n v.1 (tm n m) * h))‖) (by positivity) fun ω hω => by
    have z1 : PartialWhittakerFunction χ 1 (ex φ2) (eV v (tw du (tμ n v.1 (tm n m))) * τ ω.1) =
        PartialWhittakerFunction χ 1 (ex φ2) (eV v (tw du (tμ n v.1 (tm n m))) * (s * τ ω.1)) := by
      simp only [PartialWhittakerFunction, ex, s, E2.normOneProjection_mul, E2.normOneProjection_splitCentre, one_mul]
    rw [eW, map_mul, τe, z1, key, norm_mul, Prod.fst_mul, eV_fst, one_mul]
    refine mul_le_mul (lw _ (o2 hω).1) (le_of_eq ?_) (norm_nonneg _) (norm_nonneg _)
    rw [← pv, tm', map_mul, ← congrFun (o2 hω).2.1]
    simp [hc, s, E2.zA, mul_assoc]
  rw [e1] at this
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact le_of_eq_of_le (by ring) this
end LocalHarmonicAnalysis.Four
namespace LocalHarmonicAnalysis
open SymplecticTransfer AdelicSymplecticBasics
variable {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
theorem inFourier (hn : 1 ≤ n) (ψ : GlobalAddCharacter F S0) (l : LeviMeasureData F S0 n) (hb : InBddL l) : InFourier ψ l :=
  Four.inFourier hn ψ l hb
theorem halfBdC (hn : 1 ≤ n) (ψ : GlobalAddCharacter F S0) (l : LeviMeasureData F S0 n) : HalfBd2 ψ l :=
  have : NeZero n := ⟨by omega⟩
  Four.halfBd ψ l
end LocalHarmonicAnalysis
end
end
