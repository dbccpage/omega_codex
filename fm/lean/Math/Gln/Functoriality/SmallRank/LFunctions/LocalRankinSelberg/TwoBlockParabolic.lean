import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.EpsilonMonomial
import Gln.Functoriality.SmallRank.PadicGroups.BernsteinZelevinsky.WhittakerHeredity
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.GammaMultiplicativity
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.WhittakerCompleteness
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
open scoped Pointwise
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.RankinSelbergGammaFactors
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL MirabolicRankinSelberg Jac WhittakerFunctionals SymplecticTransfer.GeometricLemmaDoubleCoset
section
variable {A : Type} [CommRing A] {n p q : ℕ}
def pe (n : ℕ) (a : GL (Fin p) A) (b : GL (Fin q) A) (x : Matrix (Fin q) (Fin p) A) : GL (Fin n) A :=
  eb n q a * eb n 0 b * uu n 0 q x
variable (h : p + q = n)
include h
theorem cbU : ComplementaryBlocks n q p 0 q := .inr ⟨rfl, rfl, by omega⟩
theorem parabolicElement_mul (a a' : GL (Fin p) A) (b b' : GL (Fin q) A) (x x') :
    pe n a b x * pe n a' b' x' = pe n (a * a') (b * b') ((b'⁻¹).val * (x * a'.val) + x') := by
  have e := eb_mul_uu_eq_uu_mul_left (n := n) (o := 0) (o' := q) (by omega) (by omega) b' ((b'⁻¹).val * (x * a'.val))
  rw [← Matrix.mul_assoc b'.val, Units.mul_inv, Matrix.one_mul] at e
  simp only [pe, map_mul, blockUnipotent_add₂, mul_assoc]
  rw [← mul_assoc (uu _ _ _ x), uu_mul_eb_eq_eb_mul_uu_right (by omega) (by omega), mul_assoc, ← mul_assoc (uu _ _ _ _) (eb n 0 b'), ← e,
    ← mul_assoc (eb n 0 b), eb_mul_eb_comm (by omega) (by omega) (by omega) b]
  simp only [mul_assoc]
theorem parabolicElement_inv (a : GL (Fin p) A) (b : GL (Fin q) A) (x) : (pe n a b x)⁻¹ = pe n a⁻¹ b⁻¹ (-(b.val * x * (a⁻¹).val)) :=
  (cbU h).inv a b x
theorem bk_pe_eq_left_block (a : GL (Fin p) A) (b : GL (Fin q) A) (x) : bk q p q p (pe n a b x).val = a.val := ((cbU h).bk a b x).1
theorem parabolicElement_upper_block (a : GL (Fin p) A) (b : GL (Fin q) A) (x) : bk 0 q 0 q (pe n a b x).val = b.val := ((cbU h).bk a b x).2.1
theorem om_mul_eq_pe_mul_om (a : GL (Fin p) A) (b : GL (Fin q) A) (x) : om A n p * (eb n 0 a * eb n p b * uu n p 0 x) = pe n a b x * om A n p := by
  rw [← mul_assoc, ← mul_assoc, om_mul_eb (o' := q) (by omega) (by omega) (by omega), mul_assoc (eb _ _ _),
    om_mul_eb (o' := 0) (by omega) (by omega) (by omega), mul_assoc, mul_assoc,
    om_mul_uu (a' := 0) (b' := q) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  simp only [pe, mul_assoc]
theorem transpose_Qm_mul_pe (a : GL (Fin p) A) (b : GL (Fin q) A) (x) : (ShiftedInclusionMatrix A n q p)ᵀ * (pe n a b x).val = a.val * (ShiftedInclusionMatrix A n q p)ᵀ := by
  have := (cbU h).mul ((ShiftedInclusionMatrix A n q p)ᵀ * (pe n a b x).val) (1 : Matrix (Fin n) (Fin n) A)
  rw [Matrix.mul_one, Matrix.mul_one, Matrix.mul_one] at this
  rw [this, pe, ((cbU h).bk a b x).1, ((cbU h).bk a b x).2.2.1]; simp
theorem low_dec {y : Matrix (Fin p) (Fin q) A} {a : GL (Fin p) A} {b : GL (Fin q) A} {x κ} (e : uu n q 0 y = pe n a b x * κ) :
    1 = a.val * bk q p q p κ.val ∧ y = a.val * bk q p 0 q κ.val := by
  have r : (ShiftedInclusionMatrix A n q p)ᵀ * (uu n q 0 y).val = a.val * ((ShiftedInclusionMatrix A n q p)ᵀ * κ.val) := by
    rw [e, Units.val_mul, ← Matrix.mul_assoc, transpose_Qm_mul_pe h, Matrix.mul_assoc]
  have r1 := congrArg (· * ShiftedInclusionMatrix A n q p) r
  have r2 := congrArg (· * ShiftedInclusionMatrix A n 0 q) r
  simp (disch := omega) only [blockUnipotent_val₂, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, transpose_shiftedInclusion_mul_self, transpose_shiftedInclusion_mul_eq_zero, transpose_shiftedInclusion_mul_cancel, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_zero, zero_add, add_zero, bk] at r1 r2 ⊢
  exact ⟨r1, r2⟩
omit h in
theorem parabolicElement_one : pe n (1 : GL (Fin p) A) (1 : GL (Fin q) A) 0 = 1 := by simp [pe, blockUnipotent_zero₃]
theorem det_pe_eq_mul (a : GL (Fin p) A) (b : GL (Fin q) A) (x) : (pe n a b x).val.det = a.val.det * b.val.det := by
  simp only [pe, Units.val_mul, det_mul, det_blockUnipotent₂, det_blockEmbed (show q + p ≤ n by omega), det_blockEmbed (show 0 + q ≤ n by omega), mul_one]
end
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n p q : ℕ}
def TwoBlockParabolic (v : Pl F) (n q : ℕ) : Subgroup (GG n v) := weightParabolicGL v fun a : Fin n => if a.val < q then 1 else 0
theorem isClosed_PU : IsClosed (TwoBlockParabolic v n q : Set (GG n v)) := (glD v (Fin n)).P_closed _
theorem mem_twoBlockParabolic_iff_entries {g : GG n v} : g ∈ TwoBlockParabolic v n q ↔ ∀ a b : Fin n, b.val < q → q ≤ a.val → g.val a b = 0 :=
  forall₂_congr fun a b => by dsimp only; split_ifs <;> simp [*] <;> (intros; omega)
variable (h : p + q = n)
include h
theorem mem_twoBlockParabolic_iff_exists {g : GG n v} : g ∈ TwoBlockParabolic v n q ↔ ∃ (a : GG p v) (b : GG q v), ∃ x, g = pe n a b x := by
  have z : ∀ g : GG n v, g ∈ TwoBlockParabolic v n q ↔ bk q p 0 q g.val = 0 := fun g => mem_twoBlockParabolic_iff_entries.trans ⟨fun e => Matrix.ext fun a b => by
    rw [matrixBlock_apply (by omega) (by omega)]; exact e _ _ (by simp) (by simp), fun e a b l l' => by
    have := a.2
    have := congrFun (congrFun e ⟨a - q, by omega⟩) ⟨b, l⟩
    rw [matrixBlock_apply (by omega) (by omega)] at this
    simpa [Nat.add_sub_cancel' l'] using this⟩
  refine ⟨fun e => ?_, ?_⟩
  · obtain ⟨a, b, x, -, -, r⟩ := (cbU h).dec ((z _).1 e) ((z _).1 (inv_mem e)); exact ⟨a, b, x, r⟩
  · rintro ⟨a, b, x, rfl⟩; exact (z _).2 ((cbU h).bk a b x).2.2.1
theorem parabolicElement_mem_twoBlockParabolic (a : GG p v) (b : GG q v) (x) : pe n a b x ∈ TwoBlockParabolic v n q := (mem_twoBlockParabolic_iff_exists h).2 ⟨a, b, x, rfl⟩
theorem parabolicElement_levi_inj {a a' : GG p v} {b b' : GG q v} {x x'} (e : pe n a b x = pe n a' b' x') : a = a' ∧ b = b' :=
  ⟨Units.ext (by rw [← bk_pe_eq_left_block h a b x, e, bk_pe_eq_left_block h]), Units.ext (by rw [← parabolicElement_upper_block h a b x, e, parabolicElement_upper_block h])⟩
theorem exists_twoBlock_leviProjection : ∃ l : TwoBlockParabolic v n q →* GG p v × GG q v, Continuous l ∧ ∀ a b x, l ⟨_, parabolicElement_mem_twoBlockParabolic h a b x⟩ = (a, b) := by
  choose a b x e using fun g : TwoBlockParabolic v n q => (mem_twoBlockParabolic_iff_exists h).1 g.2
  have k : ∀ a' b' x', (a ⟨_, parabolicElement_mem_twoBlockParabolic h a' b' x'⟩, b ⟨_, parabolicElement_mem_twoBlockParabolic h a' b' x'⟩) = (a', b') := fun a' b' x' =>
    Prod.ext (parabolicElement_levi_inj h (e ⟨_, parabolicElement_mem_twoBlockParabolic h a' b' x'⟩)).1.symm (parabolicElement_levi_inj h (e ⟨_, parabolicElement_mem_twoBlockParabolic h a' b' x'⟩)).2.symm
  let l : TwoBlockParabolic v n q →* GG p v × GG q v := MonoidHom.mk' (fun g => (a g, b g)) fun g g' => by
    have := parabolicElement_levi_inj h ((e (g * g')).symm.trans ((congrArg₂ (· * ·) (e g) (e g')).trans (parabolicElement_mul h _ _ _ _ _ _)))
    exact Prod.ext this.1 this.2
  have c : Continuous fun g : TwoBlockParabolic v n q => g.1.val := Units.continuous_val.comp continuous_subtype_val
  have c1 : Continuous fun g => (l g).1.val := (continuous_matrixBlock.comp c).congr fun g => by
    show bk q p q p g.1.val = _; rw [e g, bk_pe_eq_left_block h]; rfl
  have c2 : Continuous fun g => (l g).2.val := (continuous_matrixBlock.comp c).congr fun g => by
    show bk 0 q 0 q g.1.val = _; rw [e g, parabolicElement_upper_block h]; rfl
  exact ⟨l, (Units.continuous_iff.2 ⟨c1, (c1.comp continuous_inv).congr fun g => by simp only [Function.comp, map_inv]; rfl⟩).prodMk
    (Units.continuous_iff.2 ⟨c2, (c2.comp continuous_inv).congr fun g => by simp only [Function.comp, map_inv]; rfl⟩), k⟩
theorem iwasawa_decomposition_pe (g : GG n v) : ∃ (a : GG p v) (b : GG q v), ∃ x, ∃ κ ∈ IntegralGLSubgroup v (Fin n), g = pe n a b x * κ := by
  obtain ⟨y, hy, κ, hκ, e⟩ := iwasawa_decomposition_PL (p := p) ((om _ n p)⁻¹ * g)
  obtain ⟨a, b, x, rfl⟩ := (mem_PL_iff_exists_block_decomposition h).1 hy
  exact ⟨a, b, x, om _ n p * κ, mul_mem (permGL_mem _) hκ, by rw [← mul_assoc, ← om_mul_eq_pe_mul_om h, mul_assoc, ← e, mul_inv_cancel_left]⟩
omit h in
theorem intM_bk {o k o' k'} (h : o + k ≤ n) (h' : o' + k' ≤ n) {g : Matrix (Fin n) (Fin n) (Fv F v)} (i : IsIntegralMatrix₃ v g) :
    IsIntegralMatrix₃ v (bk o k o' k' g) := fun a b => by rw [matrixBlock_apply h h']; exact i _ _
theorem integral_blocks_of_parabolicElement_integral {a : GG p v} {b : GG q v} {x} (e : pe n a b x ∈ IntegralGLSubgroup v (Fin n)) : a ∈ IntegralGLSubgroup v (Fin p) ∧ b ∈ IntegralGLSubgroup v (Fin q) := by
  obtain ⟨i, j⟩ := mem_integralGLSubgroup.1 e
  rw [parabolicElement_inv h] at j
  exact ⟨mem_integralGLSubgroup.2 ⟨bk_pe_eq_left_block h a b x ▸ intM_bk (by omega) (by omega) i, bk_pe_eq_left_block h a⁻¹ b⁻¹ _ ▸ intM_bk (by omega) (by omega) j⟩,
    mem_integralGLSubgroup.2 ⟨parabolicElement_upper_block h a b x ▸ intM_bk (by omega) (by omega) i, parabolicElement_upper_block h a⁻¹ b⁻¹ _ ▸ intM_bk (by omega) (by omega) j⟩⟩
def ht (g : GG n v) : ℤ := vd (iwasawa_decomposition_pe h g).choose_spec.choose
theorem ht_eq (a : GG p v) (b : GG q v) (x) {κ} (hκ : κ ∈ IntegralGLSubgroup v (Fin n)) : ht h (pe n a b x * κ) = vd b := by
  obtain ⟨x', κ', hκ', e⟩ := (iwasawa_decomposition_pe h (pe n a b x * κ)).choose_spec.choose_spec
  have := mul_mem hκ (inv_mem hκ')
  rw [← inv_mul_eq_iff_eq_mul.2 ((eq_mul_inv_of_mul_eq e.symm).trans (mul_assoc _ _ _)), parabolicElement_inv h, parabolicElement_mul h] at this
  have := valuationDet_eq_zero_of_integral (integral_blocks_of_parabolicElement_integral h this).2
  rw [valuationDet_mul, valuationDet_inv] at this
  rw [ht]; omega
theorem height_parabolicElement_mul (a : GG p v) (b : GG q v) (x g) : ht h (pe n a b x * g) = vd b + ht h g := by
  obtain ⟨a', b', x', κ, hκ, rfl⟩ := iwasawa_decomposition_pe h g
  rw [← mul_assoc, parabolicElement_mul h, ht_eq h _ _ _ hκ, ht_eq h _ _ _ hκ, valuationDet_mul]
theorem ht_K (g) {κ} (hκ : κ ∈ IntegralGLSubgroup v (Fin n)) : ht h (g * κ) = ht h g := by
  obtain ⟨a', b', x', κ', hκ', rfl⟩ := iwasawa_decomposition_pe h g
  rw [mul_assoc, ht_eq h _ _ _ (mul_mem hκ' hκ), ht_eq h _ _ _ hκ']
theorem twoBlock_height_smooth : FSmooth (ht h : GG n v → ℤ) := smooth_iff_exists_open_subgroup.2 ⟨_, integralGLSubgroup_open, fun k hk => funext fun g => ht_K h g hk⟩
theorem ht_lc : IsLocallyConstant (ht h : GG n v → ℤ) := (twoBlock_height_smooth h).isLocallyConstant
theorem ht_low (y : LocalRectangularArray v p q) : y ∈ MatrixNormBall v p q (ht h (om _ n p * uu n 0 p (of y))) := by
  rw [om_mul_uu (a' := q) (b' := 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), ht_K h _ (show om _ n p ∈ _ from permGL_mem _)]
  obtain ⟨a, b, x, κ, hκ, e⟩ := iwasawa_decomposition_pe h (uu n q 0 (of y))
  rw [e, ht_eq h _ _ _ hκ]
  obtain ⟨r1, r2⟩ := low_dec h e
  have d := vd_eq_of_det_eq (g := uu n q 0 (of y)) (h := (1 : GG 0 v)) (by simp [det_blockUnipotent₂])
  rw [e, valuationDet_mul, valuationDet_eq_zero_of_integral hκ, valuationDet_one, pe, valuationDet_mul, valuationDet_mul, vd_eq_zero_of_uniT (blockUnipotent_unitriangular (by omega) _), vd_eq_of_det_eq (det_blockEmbed (by omega) a),
    vd_eq_of_det_eq (det_blockEmbed (by omega) b)] at d
  have i := (mem_integralGLSubgroup.1 hκ).1
  have r3 : a.val = a.val.det • (bk q p q p κ.val).adjugate := by
    have := congrArg (· * (bk q p q p κ.val).adjugate) r1
    simp only [Matrix.mul_assoc, mul_adjugate, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at this
    rw [this, smul_smul, ← det_mul, ← r1, det_one, one_smul]
  intro s t
  have := ((intM_bk (o := q) (o' := q) (k := p) (k' := p) (by omega) (by omega) i).adjugate.mul
    (intM_bk (o := q) (o' := 0) (k := p) (k' := q) (by omega) (by omega) i)) s t
  rw [show y s t = of y s t from rfl, r2, r3, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_det_eq_zpow_neg_detValuation,
    show -vd a = vd b by omega]
  exact mul_le_of_le_one_right (residueCard_zpow_pos _).le this
theorem ht_bd {C : Set (GG n v)} (hC : IsCompact C) : ∃ B : ℤ, ∀ g, ∀ c ∈ C, ht h g - B ≤ ht h (g * c) := by
  obtain ⟨B, hB⟩ := ((integralGLSubgroup_compact.mul hC).image (ht_lc h).continuous).finite_of_discrete.bddBelow
  refine ⟨-B, fun g c hc => ?_⟩
  obtain ⟨a, b, x, κ, hκ, rfl⟩ := iwasawa_decomposition_pe h g
  have := hB ⟨_, Set.mul_mem_mul hκ hc, rfl⟩
  rw [ht_eq h _ _ _ hκ, mul_assoc, height_parabolicElement_mul]; omega
theorem ht_cpt {C : Set (GG n v)} (hC : IsCompact C) (j : ℤ) : ∃ R, ∀ c ∈ C, ∀ y : LocalRectangularArray v p q,
    ht h (om _ n p * uu n 0 p (of y) * c) = j → y ∈ MatrixNormBall v p q R :=
  let ⟨B, hB⟩ := ht_bd h hC
  ⟨j + B, fun c hc y e s t => (ht_low h y s t).trans (residueCard_zpow_mono (by have := hB (om _ n p * uu n 0 p (of y)) c hc; omega))⟩
def b2 (hp : 0 < p) (hq : 0 < q) : Blocks n := ⟨2, fun a => if a.val < q then 0 else 1, fun a b l => by
    have : a.val ≤ b.val := l
    dsimp only; split_ifs <;> omega,
  fun i => by
    fin_cases i
    · exact ⟨⟨0, by omega⟩, if_pos hq⟩
    · exact ⟨⟨q, by omega⟩, if_neg (lt_irrefl q)⟩⟩
theorem b2_P (hp hq) : BernsteinZelevinskyTheory.PB v (b2 h hp hq) = TwoBlockParabolic v n q := Subgroup.ext fun g => ((BernsteinZelevinskyTheory.mem_blockParabolic_iff₂ _).trans
  (forall₂_congr fun a b => by simp only [b2]; split_ifs <;> simp [*] <;> (intros; omega))).trans mem_twoBlockParabolic_iff_entries.symm
theorem b2_w (hp hq) : blockPermutationMatrix₃ (b2 h hp hq) v = om _ n p := by
  have : StrictMono (pi0 (b2 h hp hq) ∘ sh n p) := fun a b l => (pi0_lt _ _ _).2 (by
    have : a.val < b.val := l
    have := a.2; have := b.2
    simp only [b2, Fin.lt_def, sh_val (show p ≤ n by omega)]
    split_ifs <;> omega)
  have e : ∀ a, pi0 (b2 h hp hq) (sh n p a) = a := fun a => le_antisymm (this.apply_le) (this.le_apply)
  refine Units.ext (Matrix.ext fun a b => ?_)
  obtain ⟨a, rfl⟩ := (sh n p).surjective a
  simp [blockPermutationMatrix₃, om, permGL, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, e, one_apply]
theorem N0_eq : UpperUnipotentGroup n v ⊓ Pw (TwoBlockParabolic v n q) (om _ n p) = N0 v n p := Subgroup.ext fun g => and_congr_right fun u => by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · obtain ⟨a, b, x, r⟩ := (mem_twoBlockParabolic_iff_exists h).1 (mem_conjSubgroup_iff_mul_mul_inv.1 e)
    exact (mem_PL_iff_exists_block_decomposition h).2 ⟨a, b, x, mul_left_cancel (a := om _ n p) (by rw [om_mul_eq_pe_mul_om h, ← r, inv_mul_cancel_right])⟩
  · obtain ⟨a, b, x, rfl⟩ := (mem_PL_iff_exists_block_decomposition h).1 e
    exact mem_conjSubgroup_iff_mul_mul_inv.2 (by rw [om_mul_eq_pe_mul_om h, mul_inv_cancel_right]; exact parabolicElement_mem_twoBlockParabolic h _ _ _)
end LocalHarmonicAnalysis.RankinSelbergGammaFactors
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
open scoped Pointwise ENNReal
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.RankinSelbergGammaFactors
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL MirabolicRankinSelberg WhittakerFunctionals SymplecticTransfer.GeometricLemmaDoubleCoset MeasureTheory.Measure
section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {Y : Type} [AddCommGroup Y] [Module ℂ Y] {P V : Subgroup G} {E : Representation ℂ P Y}
  {ν ν₁ : Measure G} {κ : G → ℂ} {N : ℕ} {w : Fin N → G} {j0 : Fin N}
theorem uniq' (S : Setup P V ν ν₁ κ w j0) (hb : ∀ j ≠ j0, Bad V κ E (w j)) (hE : Smooth E) {f} (hf : f ∈ compactInductionSubmodule E Set.univ)
    (h0 : EventuallyCompactOpen V fun J => ∀ ℓ, TW V κ E (w j0) ℓ → TwistedAverage ν κ J ℓ f (w j0) = 0) : f ∈ TwistedCoinvariantsKernel V κ E := by
  obtain ⟨a, ha, b, hb', rfl⟩ := S.split hb hf
  refine Submodule.add_mem _ ?_ hb'
  have la := ha.1.isLocallyConstant
  have lb := (mem_compactInduction_univ_of_mem_WK hb').1.isLocallyConstant
  obtain ⟨J, hJ, ⟨s, z⟩, z'⟩ := ((((S.cells.cell j0).supp S.big S.cP S.cV ha).and S.big
    (eventually_II_eq_zero_of_mem_WK S.big S.hν S.ch hb')).and S.big h0).ex
  simp only [twistedAverage_add S.hν S.ch hJ _ la lb, z, add_zero] at z'
  have ac : Act (V ⊓ Pw P (w j0)) fun r => κ r • rho E (w j0) r := ⟨fun x hx y hy u => by
      simp [S.ch.mul x hx.1 y hy.1, (rho_act hE (w j0)).mul x hx.2 y hy.2, smul_smul, mul_comm], fun y => by
    filter_upwards [(rho_act hE (w j0)).sm y, S.ch.lc.eventually_eq 1] with r a b hr
    simp [a hr.2, b, S.ch.one]⟩
  have v := van_of_inv (φ := fun x => κ x • a (w j0 * x)) S.big S.hν S.hν₁ S.cW inf_le_left le_rfl ac
    ((S.ch.lc.prodMk (la.comp_continuous (continuous_const_mul _))).comp fun m => m.1 • m.2)
    (fun r hr x => by simp [compactInduction_apply_mul_eq_rho ha _ r hr.2, S.ch.mul' r hr.1, smul_smul, mul_comm]) hJ
    (s.of fun x e => by simp [e]) fun ℓ hℓ => by
      simpa [TwistedAverage] using z' ℓ fun r hr h y => by simpa [rho_eq (E := E) (r := r) h] using hℓ r ⟨hr, h⟩ y
  have h1 := (S.cells.cell j0).step S.big S.hν S.ch S.cP S.cV ha
    (EventuallyCompactOpen.mono v fun J _ h ℓ => by simpa [TwistedAverage] using h ℓ)
  have h2 := S.down hb 0 j0 (Nat.zero_le _) j0.2.le (.inr le_rfl)
  have h3 : compactInductionSubmodule E (OO P V w 0) ≤ TwistedCoinvariantsKernel V κ E := fun f hf => by
    rw [show f = 0 from funext fun g => by_contra fun c => by simpa [OO] using hf.2.2.2 g c]
    exact zero_mem _
  exact sup_le (h2.trans (sup_le h3 le_rfl)) le_rfl h1
theorem surj (S : Setup P V ν ν₁ κ w j0) (hb : ∀ j ≠ j0, Bad V κ E (w j)) (hE : Smooth E) {L : (G → Y) →ₗ[ℂ] ℂ}
    (hL : ∀ u ∈ V, ∀ f ∈ compactInductionSubmodule E Set.univ, κ u * L (rt u f) = L f) : ∃ ℓ, TW V κ E (w j0) ℓ ∧
      ∀ f ∈ compactInductionSubmodule E Set.univ, EventuallyCompactOpen V fun J => AA P V ν ν₁ κ (w j0) ℓ J f = L f := by
  choose Lam hLam using fun ℓ : Y →ₗ[ℂ] ℂ => exists_Lam (P := P) (ν₁ := ν₁) S.big S.hν S.ch (w j0) ℓ
  have st : ∀ f ∈ compactInductionSubmodule E Set.univ, ∃ J0, IsCompactOpenIn V J0 ∧ (∀ ℓ, TW V κ E (w j0) ℓ → Lam ℓ f = AA P V ν ν₁ κ (w j0) ℓ J0 f) ∧
      EventuallyCompactOpen V fun J => ∀ ℓ, TW V κ E (w j0) ℓ → AA P V ν ν₁ κ (w j0) ℓ J f = Lam ℓ f := fun f hf => by
    obtain ⟨J0, c, h⟩ := S.stab hb hf
    have : ∀ ℓ, TW V κ E (w j0) ℓ → Lam ℓ f = AA P V ν ν₁ κ (w j0) ℓ J0 f := fun ℓ t =>
      hLam ℓ f hf.1.isLocallyConstant _ (h.mono fun J _ h => h ℓ t)
    exact ⟨J0, c, this, h.mono fun J _ h ℓ t => (h ℓ t).trans (this ℓ t).symm⟩
  let T : Submodule ℂ Y := Submodule.span ℂ {z | ∃ r ∈ V, ∃ h : w j0 * r * (w j0)⁻¹ ∈ P, ∃ y, z = κ r • E ⟨_, h⟩ y - y}
  let R : Submodule ℂ ((G → Y) × Y) :=
    { carrier := {x | x.1 ∈ compactInductionSubmodule E Set.univ ∧ ∀ ℓ, TW V κ E (w j0) ℓ → Lam ℓ x.1 = ℓ x.2}
      zero_mem' := ⟨zero_mem _, by simp⟩
      add_mem' := fun a b => ⟨add_mem a.1 b.1, fun ℓ t => by simp [a.2 ℓ t, b.2 ℓ t]⟩
      smul_mem' := fun c _ a => ⟨Submodule.smul_mem _ c a.1, fun ℓ t => by simp [a.2 ℓ t]⟩ }
  obtain ⟨s, hs⟩ := Jac.exists_fac (T.mkQ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ R.subtype) (L ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ R.subtype)
    fun x hx => by
    obtain ⟨J0, -, -, e⟩ := st _ x.2.1
    refine (Submodule.span_le (p := LinearMap.ker L)).2 ?_ (uniq' S hb hE x.2.1 (e.mono fun J hJ e ℓ t => ?_))
    · rintro _ ⟨u, hu, f, hf, rfl⟩
      simp [hL u hu f hf]
    have := e ℓ t
    rw [x.2.2 ℓ t, show ℓ x.1.2 = 0 from (Submodule.span_le (p := LinearMap.ker ℓ)).2 (by
      rintro _ ⟨r, hr, h, y, rfl⟩; simp [t r hr h y]) ((Submodule.Quotient.mk_eq_zero T).1 hx)] at this
    exact (div_eq_zero_iff.1 this).resolve_right (by exact_mod_cast (S.hν₁.real_pos (hJ.inf S.cW inf_le_left)).ne')
  have t : TW V κ E (w j0) (s ∘ₗ T.mkQ) := fun r hr h y => by
    have := congrArg s ((Submodule.Quotient.mk_eq_zero T).2 (Submodule.subset_span ⟨r, hr, h, y, rfl⟩))
    simpa [sub_eq_zero] using this
  refine ⟨_, t, fun f hf => ?_⟩
  obtain ⟨J0, c, e, e'⟩ := st f hf
  have := S.hν.fin
  obtain ⟨s', r, c', -, -, k⟩ := exists_finite_sum_twisted_average hf.1 S.ch.lc ν J0 c.2.1
  have m : (f, ((ν₁.real (J0 ⊓ (V ⊓ Pw P (w j0)) : Subgroup G) : ℝ) : ℂ)⁻¹ • (∑ m ∈ s', c' m • κ (r m) • rt (r m) f) (w j0)) ∈ R :=
    ⟨hf, fun ℓ t => by rw [e ℓ t, AA, k, map_smul, smul_eq_mul, div_eq_inv_mul]⟩
  exact e'.mono fun J _ h => ((h _ t).trans (m.2 _ t)).trans (hs ⟨_, m⟩)
end
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n p q : ℕ} {χ : AddChar (Fv F v) Circle}
  {Y : Type} [AddCommGroup Y] [Module ℂ Y] {σ : Representation ℂ (GG p v × GG q v) Y}
def I2 (n : ℕ) (σ : Representation ℂ (GG p v × GG q v) Y) : Submodule ℂ (GG n v → Y) where
  carrier := {f | FSmooth f ∧ ∀ a b x g, f (pe n a b x * g) = σ (a, b) (f g)}
  zero_mem' := ⟨FSmooth.zero, by simp⟩
  add_mem' := fun a b => ⟨a.1.add b.1, by simp [a.2, b.2]⟩
  smul_mem' := fun c _ a => ⟨a.1.smul c, by simp [a.2]⟩
theorem I2_inv : IsRightInvariantSpace (I2 n σ) := fun g f h => ⟨h.1.rt g, fun a b x y => by simp [rt, mul_assoc, h.2]⟩
def W2 (χ : AddChar (Fv F v) Circle) (σ : Representation ℂ (GG p v × GG q v) Y) (ℓ : Y →ₗ[ℂ] ℂ) : Prop :=
  ∀ a b, UniT a → UniT b → ∀ y, ℓ (σ (a, b) y) = χ (supA a.val + supA b.val) * ℓ y
def JacquetHeightIntegrand (h : p + q = n) (χ : AddChar (Fv F v) Circle) (φ : GG n v → ℂ) (j : ℤ) (g : GG n v) (x : LocalRectangularArray v p q) : ℂ :=
  if ht h (om _ n p * uu n 0 p (of x) * g) = j then χ⁻¹ (supA (uu n 0 p (of x)).val) * φ (om _ n p * uu n 0 p (of x) * g) else 0
def JacquetHeightIntegral (h : p + q = n) (χ : AddChar (Fv F v) Circle) (φ : GG n v → ℂ) (j : ℤ) (g : GG n v) : ℂ := ∫ x, JacquetHeightIntegrand h χ φ j g x ∂mM v p q
theorem setIntegral_unipotent_eq_radical_integral (h : p + q = n) : ∃ c : ℝ, c ≠ 0 ∧ ∀ (J : Subgroup (GG n v)) (φ : GG n v → ℂ), IsCompactOpenIn (UpperUnipotentGroup n v) J → Continuous φ →
    (∀ r ∈ N0 v n p, ∀ x ∈ UpperUnipotentGroup n v, φ (r * x) = φ x) → (∀ x : LocalRectangularArray v p q, φ (uu n 0 p (of x)) ≠ 0 → uu n 0 p (of x) ∈ J) →
    ∫ x in J, φ x ∂hN n v = c * (h0 v n p).real (J ⊓ N0 v n p : Subgroup _) * ∫ x, φ (uu n 0 p (of x)) ∂mM v p q := by
  obtain ⟨c, c0, c1, e⟩ := pr_hN_h0_comp_uM (v := v) h
  refine ⟨c.toReal, ENNReal.toReal_ne_zero.2 ⟨c0, c1⟩, fun J φ hJ cφ i s => ?_⟩
  have mJ := hJ.2.1.isClosed.measurableSet
  have : IsFiniteMeasureOnCompacts (hN n v) := (isLeftHaarOnSubgroup_haarAny isClosed_unitriangularGroup).fin
  have I : Integrable ((J : Set (GG n v)).indicator φ) (hN n v) :=
    (integrable_indicator_iff mJ).2 (cφ.continuousOn.integrableOn_compact hJ.2.1)
  rw [e, integrable_smul_measure c0 c1, mconv, integrable_map_measure (cφ.aestronglyMeasurable.indicator mJ)
    measurable_mul.aemeasurable] at I
  rw [← integral_indicator mJ, e, integral_smul_measure, mconv, integral_map measurable_mul.aemeasurable
    (cφ.aestronglyMeasurable.indicator mJ), integral_prod_symm (fun x => (J : Set (GG n v)).indicator φ (x.1 * x.2)) I, Complex.real_smul, mul_assoc]
  congr 1
  rw [uM] at I ⊢
  rw [← integral_const_mul]
  refine (integral_map continuous_blockUnipotent_of.measurable.aemeasurable I.integral_prod_right.aestronglyMeasurable).trans ?_
  refine integral_congr_ae (.of_forall fun x => ?_)
  have mJ' := (hJ.inf (N0_closed (p := p)) inf_le_left).2.1.isClosed.measurableSet
  simp only [Function.comp]
  rw [← smul_eq_mul, Complex.coe_smul, ← setIntegral_const, ← integral_indicator mJ']
  refine integral_congr_ae (Filter.Eventually.mono (isLeftHaarOnSubgroup_haarAny (N0_closed (v := v) (n := n) (p := p))).supp fun r hr => ?_)
  have u : uu n 0 p (of x) ∈ UpperUnipotentGroup n v := blockUnipotent_unitriangular (by omega) _
  by_cases z : φ (uu n 0 p (of x)) = 0
  · simp [Set.indicator, i r hr _ u, z]
  · classical
    simp only [Set.indicator, i r hr _ u]
    exact if_congr ((J.mul_mem_cancel_right (s x z)).trans ⟨fun a => ⟨a, hr⟩, fun a => a.1⟩) rfl rfl
theorem twoBlock_induction_whittaker_cells (h : p + q = n) (hp : 0 < p) (hq : 0 < q) (hc : Continuous χ) (h1 : χ ≠ 1) :
    ∃ (l : TwoBlockParabolic v n q →* GG p v × GG q v) (κ : _) (N : ℕ) (w : Fin N → GG n v) (j0 : Fin N), Continuous l ∧
      Setup (TwoBlockParabolic v n q) (UpperUnipotentGroup n v) (hN n v) (h0 v n p) κ w j0 ∧ w j0 = om _ n p ∧ (∀ a ∈ UpperUnipotentGroup n v, κ a = χ⁻¹ (supA a.val)) ∧
      ∀ (Y : Type) [AddCommGroup Y] [Module ℂ Y] (σ : Representation ℂ (GG p v × GG q v) Y),
        (∀ j ≠ j0, Bad (UpperUnipotentGroup n v) κ (σ.comp l) (w j)) ∧ (∀ f, f ∈ compactInductionSubmodule (σ.comp l) Set.univ ↔ f ∈ I2 n σ) ∧
        ∀ ℓ, TW (UpperUnipotentGroup n v) κ (σ.comp l) (om _ n p) ℓ ↔ W2 χ σ ℓ := by
  obtain ⟨ν, ν₁, κ, N, w, j0, S, e0, eκ, hb⟩ := BernsteinZelevinskyTheory.setup (b2 h hp hq) hc h1
  obtain ⟨l, lc, hl⟩ := exists_twoBlock_leviProjection (v := v) h
  rw [b2_P] at S
  rw [b2_w] at e0
  have eκ' : ∀ a ∈ UpperUnipotentGroup n v, κ a = χ⁻¹ (supA a.val) := fun a ha => by
    rw [eκ a ha, AddChar.inv_apply, AddChar.map_neg_eq_inv, Circle.coe_inv]
  refine ⟨l, κ, N, w, j0, lc, ⟨S.big, isSubgroupHaarMeasure_map_val isClosed_unitriangularGroup S.big _, by
    rw [e0, N0_eq h]; exact isSubgroupHaarMeasure_map_val N0_closed (S.big.sub N0_closed inf_le_left) _, S.ch, S.cP, S.cV, S.cells⟩, e0, eκ',
    fun Y _ _ σ => ⟨fun j hj => ?_, fun f => ⟨fun a => ⟨a.1, fun s t x g => ?_⟩, fun a => ⟨a.1, fun g x => ?_,
      ⟨_, integralGLSubgroup_compact, fun g _ => ?_⟩, fun _ _ => trivial⟩⟩, fun ℓ => ⟨fun t a b ua ub y => ?_, fun t r hr m y => ?_⟩⟩⟩
  · obtain ⟨r, hr, a, b⟩ := hb j hj
    have m : w j * r * (w j)⁻¹ ∈ TwoBlockParabolic v n q := b2_P (v := v) h hp hq ▸ (BernsteinZelevinskyTheory.mem_blockParabolic_iff₂ _).2 a.1
    refine ⟨r, hr, m, ?_, b⟩
    obtain ⟨s, t, x, e⟩ := (mem_twoBlockParabolic_iff_exists h).1 m
    have k := mem_unipotentRadicalGL.1 (Blocks.hasLeviComponent_one_iff.1 a)
    rw [e] at k
    have s1 : s = 1 := Units.ext (Matrix.ext fun i j => by
      rw [← bk_pe_eq_left_block h s t x, matrixBlock_apply (by omega) (by omega), k _ _ (by simp [b2])]; simp [one_apply, Fin.ext_iff])
    have t1 : t = 1 := Units.ext (Matrix.ext fun i j => by
      rw [← parabolicElement_upper_block h s t x, matrixBlock_apply (by omega) (by omega), k _ _ (by simp [b2])]; simp [one_apply, Fin.ext_iff])
    rw [show (⟨_, m⟩ : TwoBlockParabolic v n q) = ⟨_, parabolicElement_mem_twoBlockParabolic h s t x⟩ from Subtype.ext e, MonoidHom.comp_apply, hl, s1, t1]
    exact map_one σ
  · rw [← hl s t x]; exact a.2.1 ⟨_, parabolicElement_mem_twoBlockParabolic h s t x⟩ g
  · obtain ⟨g, hg⟩ := g
    obtain ⟨s, t, y, rfl⟩ := (mem_twoBlockParabolic_iff_exists h).1 hg
    rw [MonoidHom.comp_apply, hl]; exact a.2 s t y x
  · obtain ⟨s, t, y, k, hk, rfl⟩ := iwasawa_decomposition_pe h g
    exact Set.mul_mem_mul (parabolicElement_mem_twoBlockParabolic h s t y) hk
  · have e : om _ n p * (eb n 0 a * eb n p b) * (om _ n p)⁻¹ = pe n a b 0 := by
      rw [mul_inv_eq_iff_eq_mul, ← om_mul_eq_pe_mul_om h, blockUnipotent_zero₃, mul_one]
    have u1 := uniT_eb (n := n) (o := 0) (by omega) ua
    have u2 := uniT_eb (n := n) (o := p) (by omega) ub
    have := t _ (u1.mul u2) (e ▸ parabolicElement_mem_twoBlockParabolic h a b 0) y
    rw [show (⟨_, _⟩ : TwoBlockParabolic v n q) = ⟨_, parabolicElement_mem_twoBlockParabolic h a b 0⟩ from Subtype.ext e, MonoidHom.comp_apply, hl, eκ' _ (u1.mul u2),
      superdiagonalSum_mul u1 u2, supA_eb (by omega), supA_eb (by omega)] at this
    rw [← this, ← mul_assoc, mul_comm (χ _ : ℂ), inv_mul_val, one_mul]
  · obtain ⟨a, ua, b, ub, rfl⟩ := (mem_N0 h).1 (show r ∈ N0 v n p from N0_eq (v := v) h ▸ Subgroup.mem_inf.2 ⟨hr, m⟩)
    have e : om _ n p * (eb n 0 a * eb n p b) * (om _ n p)⁻¹ = pe n a b 0 := by
      rw [mul_inv_eq_iff_eq_mul, ← om_mul_eq_pe_mul_om h, blockUnipotent_zero₃, mul_one]
    rw [show (⟨_, m⟩ : TwoBlockParabolic v n q) = ⟨_, parabolicElement_mem_twoBlockParabolic h a b 0⟩ from Subtype.ext e, MonoidHom.comp_apply, hl, eκ' _ hr,
      superdiagonalSum_mul (uniT_eb (by omega) ua) (uniT_eb (by omega) ub), supA_eb (by omega), supA_eb (by omega), t a b ua ub, ← mul_assoc,
      inv_mul_val, one_mul]
end LocalHarmonicAnalysis.RankinSelbergGammaFactors
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
open scoped Pointwise ENNReal
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.RankinSelbergGammaFactors
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL MirabolicRankinSelberg WhittakerFunctionals SymplecticTransfer.GeometricLemmaDoubleCoset MeasureTheory.Measure
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n p q : ℕ} {χ : AddChar (Fv F v) Circle}
  {Y : Type} [AddCommGroup Y] [Module ℂ Y] {σ : Representation ℂ (GG p v × GG q v) Y}
def fam (σ : Representation ℂ (GG p v × GG q v) Y) : Representation ℂ (GG p v × GG q v) (ℤ →₀ Y) where
  toFun g := Finsupp.mapRange.linearMap (σ g) ∘ₗ Finsupp.lmapDomain Y ℂ (vd g.2 + ·)
  map_one' := by ext; simp [valuationDet_one]
  map_mul' g g' := by ext; simp [valuationDet_mul, add_assoc]
theorem fam_single (g j y) : fam σ g (Finsupp.single j y) = Finsupp.single (vd g.2 + j) (σ g y) := by simp [fam]
theorem smooth_twoBlockInduced : Smooth (I2_inv (n := n) (σ := σ)).rep := Jac.smooth_iff.2 fun f =>
  (show ∀ᶠ g in 𝓝 (1 : GG n v), rt g f.1 = f.1 from f.2.1.mem_nhds (by ext; simp [rt])).mono fun _ h => Subtype.ext h
theorem jac (h : p + q = n) (hp : 0 < p) (hq : 0 < q) (hc : Continuous χ) (h1 : χ ≠ 1) (hσ : Smooth σ) {Λ : I2 n σ →ₗ[ℂ] ℂ}
    (hΛ : IsWhittakerFunctionalGL I2_inv.rep χ Λ) : ∃ ℓ, W2 χ σ ℓ ∧ ∀ (f : I2 n σ) C, IsCompact C → ∃ S : Finset ℤ, ∀ g ∈ C,
      (∀ j ∉ S, JacquetHeightIntegral h χ (fun x => ℓ (f.1 x)) j g = 0) ∧ Λ (I2_inv.rep g f) = ∑ j ∈ S, JacquetHeightIntegral h χ (fun x => ℓ (f.1 x)) j g := by
  obtain ⟨l, κ, N, w, j0, lc, S, e0, eκ, H⟩ := twoBlock_induction_whittaker_cells h hp hq hc h1
  obtain ⟨b1, m1, t1⟩ := H Y σ
  obtain ⟨b2, m2, t2⟩ := H _ (fam σ)
  obtain ⟨L, rfl⟩ := LinearMap.exists_extend Λ
  obtain ⟨ℓ, tℓ, hℓ⟩ := surj S b1 (Jac.smooth_comp hσ l lc) (L := L) fun u hu f hf => by
    have := hΛ u hu ⟨f, (m1 f).1 hf⟩
    rw [eκ u hu]; erw [this]; rw [← mul_assoc, inv_mul_val, one_mul]; rfl
  rw [e0] at tℓ hℓ
  have wℓ := (t1 ℓ).1 tℓ
  obtain ⟨c, c0, hc⟩ := setIntegral_unipotent_eq_radical_integral (v := v) h
  let lj : ℤ → (ℤ →₀ Y) →ₗ[ℂ] ℂ := fun j => ℓ ∘ₗ Finsupp.lapply j
  let ls : (ℤ →₀ Y) →ₗ[ℂ] ℂ := ℓ ∘ₗ Finsupp.lsum ℂ fun _ => LinearMap.id
  have wj : ∀ j, TW (UpperUnipotentGroup n v) κ ((fam σ).comp l) (om _ n p) (lj j) := fun j => (t2 _).2 fun a b ua ub y => by
    simpa [lj, fam, vd_eq_zero_of_uniT ub, show (fun x : ℤ => x) = id from rfl] using wℓ a b ua ub (y j)
  have ws : TW (UpperUnipotentGroup n v) κ ((fam σ).comp l) (om _ n p) ls := (t2 _).2 fun a b ua ub y => by
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add x y a b => rw [map_add, map_add, a, b, map_add ls, mul_add]
    | single j y => simpa [ls, fam_single] using wℓ a b ua ub y
  let Ji : ℤ → (GG n v → ℤ →₀ Y) → ℂ := fun j Φ => c * ∫ x, κ (uu n 0 p (of x)) * lj j (Φ (om _ n p * uu n 0 p (of x))) ∂mM v p q
  have K : ∀ Φ ∈ I2 n (fam σ), (∀ j, ∃ R, ∀ x : LocalRectangularArray v p q, Φ (om _ n p * uu n 0 p (of x)) j ≠ 0 → x ∈ MatrixNormBall v p q R) →
      ∃ T : Finset ℤ, (∀ j ∉ T, Ji j Φ = 0) ∧
        EventuallyCompactOpen (UpperUnipotentGroup n v) fun J => AA (TwoBlockParabolic v n q) (UpperUnipotentGroup n v) (hN n v) (h0 v n p) κ (om _ n p) ls J Φ = ∑ j ∈ T, Ji j Φ := fun Φ hΦ s => by
    obtain ⟨J0, c0, st⟩ := S.stab b2 ((m2 Φ).2 hΦ)
    rw [e0] at st
    have lc := hΦ.1.isLocallyConstant
    have a : ∀ j, AA (TwoBlockParabolic v n q) (UpperUnipotentGroup n v) (hN n v) (h0 v n p) κ (om _ n p) (lj j) J0 Φ = Ji j Φ := fun j => by
      obtain ⟨R, hR⟩ := s j
      obtain ⟨J, hJ, x1, x2⟩ := (st.and S.big (ev_sub S.big ((isCompact_matrixNormBall (j := p) (m := q) R).image (continuous_blockUnipotent_of (n := n) (o := 0) (o' := p)))
        (by rintro _ ⟨x, -, rfl⟩; exact blockUnipotent_unitriangular (by omega) _))).ex
      rw [← x1 _ (wj j), AA, TwistedAverage, hc J (fun x => κ x * lj j (Φ (om _ n p * x))) hJ (S.ch.lc.mul ((lc.comp_continuous (continuous_const_mul _)).comp (lj j))).continuous
        (fun r hr x hx => ?_) fun x z => x2 ⟨x, hR x fun e => z (by simp [lj, e]), rfl⟩, N0_eq h]
      · have := (S.hν₁.real_pos (hJ.inf S.cW inf_le_left)).ne'
        rw [e0, N0_eq h] at this
        have : (((h0 v n p).real (J ⊓ N0 v n p : Subgroup _) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast this
        simp only [Ji]; field_simp
      · have m : r ∈ Pw (TwoBlockParabolic v n q) (om _ n p) := (N0_eq (v := v) h ▸ hr : r ∈ UpperUnipotentGroup n v ⊓ Pw (TwoBlockParabolic v n q) (om _ n p)).2
        rw [compactInduction_apply_mul_eq_rho ((m2 Φ).2 hΦ) _ r m, rho_eq m, S.ch.mul' r hr.1, mul_comm (κ r), mul_assoc, wj j r hr.1]
    have fin : ((fun x => Φ (om _ n p * x)) '' J0).Finite := by
      have := isCompact_iff_compactSpace.1 c0.2.1
      rw [Set.image_eq_range]
      exact ((lc.comp_continuous (continuous_const_mul _)).comp_continuous continuous_subtype_val).range_finite
    have mJ := c0.2.1.isClosed.measurableSet
    have sp : ∀ x ∈ J0, (Φ (om _ n p * x)).support ⊆ fin.toFinset.biUnion Finsupp.support := fun x hx =>
      Finset.subset_biUnion_of_mem _ (fin.mem_toFinset.2 ⟨x, hx, rfl⟩)
    refine ⟨fin.toFinset.biUnion Finsupp.support, fun j hj => ?_, st.mono fun J _ e => ?_⟩
    · rw [← a, AA, TwistedAverage, setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_, zero_div]
      simp [lj, Finsupp.notMem_support_iff.1 fun z => hj (sp x hx z)]
    · rw [e _ ws]
      simp only [← a, AA, ← Finset.sum_div, TwistedAverage]
      rw [← integral_finsetSum _ fun j _ => integrableOn_twistedAverage_integrand S.hν S.ch c0 _ lc _]
      congr 1
      refine setIntegral_congr_fun mJ fun x hx => ?_
      simp only [← Finset.mul_sum, ls, lj, LinearMap.comp_apply, ← _root_.map_sum, Finsupp.lsum_apply, Finsupp.lapply_apply]
      rw [Finsupp.sum_of_support_subset _ (sp x hx) _ (by simp)]; rfl
  refine ⟨(c : ℂ) • ℓ, fun a b ua ub y => by simp [wℓ a b ua ub, mul_left_comm], fun f C hC => ?_⟩
  let Φ : I2 n (fam σ) := ⟨fun g => Finsupp.single (ht h g) (f.1 g), smooth_iff_exists_open_subgroup.2 ⟨SymplecticTransfer.stab f.1 ⊓ IntegralGLSubgroup v _, f.2.1.inter integralGLSubgroup_open,
    fun k hk => funext fun g => by simp only [rt, ht_K h g hk.2]; exact congrArg _ (congrFun hk.1 g)⟩, fun a b x g => by
      simp only [fam_single, height_parabolicElement_mul, f.2.2]⟩
  have k : ∀ g, ∃ T : Finset ℤ, _ := fun g => K _ (I2_inv.rep g Φ).2 fun j =>
    let ⟨R, hR⟩ := ht_cpt h (isCompact_singleton (x := g)) j
    ⟨R, fun x z => hR g rfl x (by_contra fun e => z (Finsupp.single_eq_of_ne' e))⟩
  have fin := Jac.orb_fin smooth_twoBlockInduced hC Φ
  have k' : ∀ Ψ : I2 n (fam σ), ∃ T : Finset ℤ, ∀ g, I2_inv.rep g Φ = Ψ → (∀ j ∉ T, Ji j Ψ.1 = 0) ∧
      EventuallyCompactOpen (UpperUnipotentGroup n v) fun J => AA (TwoBlockParabolic v n q) (UpperUnipotentGroup n v) (hN n v) (h0 v n p) κ (om _ n p) ls J Ψ.1 = ∑ j ∈ T, Ji j Ψ.1 := fun Ψ => by
    by_cases e : ∃ g, I2_inv.rep g Φ = Ψ
    · obtain ⟨g, rfl⟩ := e
      exact let ⟨T, a⟩ := k g; ⟨T, fun _ _ => a⟩
    · exact ⟨∅, fun g z => (e ⟨g, z⟩).elim⟩
  choose T hT using k'
  refine ⟨fin.toFinset.biUnion T, fun g hg => ?_⟩
  obtain ⟨x1, x2⟩ := hT _ g rfl
  have sp : T (I2_inv.rep g Φ) ⊆ fin.toFinset.biUnion T := Finset.subset_biUnion_of_mem _ (fin.mem_toFinset.2 ⟨g, hg, rfl⟩)
  have e : ∀ j, JacquetHeightIntegral h χ (fun x => ((c : ℂ) • ℓ) (f.1 x)) j g = Ji j (I2_inv.rep g Φ).1 := fun j => by
    simp only [Ji, JacquetHeightIntegral, ← integral_const_mul]
    congr 1; funext x
    rw [eκ _ (blockUnipotent_unitriangular (by omega) _), JacquetHeightIntegrand]
    show _ = _ * (_ * ℓ (Finsupp.single (ht h (_ * g)) (f.1 (_ * g)) j))
    rw [Finsupp.single_apply]; split_ifs <;> simp [mul_left_comm]
  simp only [e]
  refine ⟨fun j hj => x1 j fun z => hj (sp z), ?_⟩
  obtain ⟨J, -, y1, y2⟩ := (x2.and S.big (hℓ _ ((m1 _).2 (I2_inv.rep g f).2))).ex
  rw [← Finset.sum_subset sp fun j _ z => x1 j z, ← y1]
  refine y2.symm.trans ?_
  simp only [AA, TwistedAverage]
  congr 2; funext x; congr 1
  show _ = ls (Finsupp.single _ _)
  simp [ls]
theorem jac_ex (h : p + q = n) (hp : 0 < p) (hq : 0 < q) (hc : Continuous χ) (h1 : χ ≠ 1) (hσ : Smooth σ) {ℓ} (w : W2 χ σ ℓ)
    (h0 : ℓ ≠ 0) (u : ∀ ℓ', W2 χ σ ℓ' → ∃ c : ℂ, ℓ' = c • ℓ) : ∃ Λ ≠ 0, IsWhittakerFunctionalGL (I2_inv (n := n) (σ := σ)).rep χ Λ ∧
      ∀ Λ', IsWhittakerFunctionalGL I2_inv.rep χ Λ' → ∃ c : ℂ, Λ' = c • Λ := by
  obtain ⟨l, κ, N, w', j0, lc, S, e0, eκ, H⟩ := twoBlock_induction_whittaker_cells h hp hq hc h1
  obtain ⟨b1, m1, t1⟩ := H Y σ
  obtain ⟨L, hL⟩ := exists_Lam (P := TwoBlockParabolic v n q) (ν₁ := RankinSelbergGammaFactors.h0 v n p) S.big S.hν S.ch (w' j0) ℓ
  obtain ⟨a, ⟨f, b, b'⟩, c⟩ := S.main b1 (Jac.smooth_comp hσ l lc)
    (fun s hs => let ⟨m, h⟩ := exists_principalCongruenceSubgroupGL hs; ⟨_, principalCongruenceSubgroupGL_open m, principalCongruenceSubgroupGL_compact m, h⟩) (e0 ▸ (t1 ℓ).2 w) h0
    (fun ℓ' t => u ℓ' ((t1 _).1 (e0 ▸ t))) hL
  refine ⟨L ∘ₗ Submodule.subtype _, fun z => b' (LinearMap.congr_fun z ⟨f, (m1 f).1 b⟩), fun x hx f => ?_, fun Λ' w => ?_⟩
  · have := a x hx f.1 ((m1 _).2 f.2)
    rw [eκ x hx] at this
    show L (rt x f.1) = _ * L f.1
    rw [← this, ← mul_assoc, mul_comm (χ _ : ℂ), inv_mul_val, one_mul]
  · obtain ⟨M, rfl⟩ := LinearMap.exists_extend Λ'
    obtain ⟨x, hx⟩ := c M fun u hu f hf => by
      have := w u hu ⟨f, (m1 f).1 hf⟩
      rw [eκ u hu]; erw [this]; rw [← mul_assoc, inv_mul_val, one_mul]; rfl
    exact ⟨x, LinearMap.ext fun f => hx f ((m1 _).2 f.2)⟩
end LocalHarmonicAnalysis.RankinSelbergGammaFactors
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.RankinSelbergGammaFactors
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL MirabolicRankinSelberg E2
open AutomorphicComparison (Rp)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {t r : ℕ}
def s1 (σ : Rp (GG t v)) : Representation ℂ (GG t v × GG 1 v) σ.Y where
  toFun g := (nd (-(1 / 2)) g.1 * nd (t / 2) g.2) • σ.π g.1
  map_one' := by simp [nd]
  map_mul' a b := by simp only [Prod.fst_mul, Prod.snd_mul, normDetPow_mul, map_mul, smul_mul_smul_comm, mul_mul_mul_comm]
theorem s1_app (σ : Rp (GG t v)) (a b y) : s1 σ (a, b) y = (nd (-(1 / 2)) a * nd (t / 2) b) • σ.π a y := rfl
def pd (σ : Rp (GG t v)) : Rp (GG (t + 1) v) := AutomorphicComparison.invariantSubrepresentation (I2 (t + 1) (s1 σ)) I2_inv
def Pad (ψ : AddChar (Fv F v) Circle) (t : ℕ) (σ : Rp (GG t v)) (π : Rp (GG (t + 1) v)) : Prop :=
  IsIrreducibleGeneric ψ π ∧ centralCharacterNegOne π = centralCharacterNegOne σ ∧ Wh π ψ ⊆ Wh (pd σ) ψ ∧ Wh π ψ⁻¹ ⊆ Wh (pd σ) ψ⁻¹
def WhittakerBallTestFunction (r : ℕ) (W : GG t v → ℂ) (j : ℕ) (γ : GG r v) : ℂ :=
  W (om _ t r * eb t 0 γ) * (bl (e1 r v) (-j)).1 ((γ⁻¹).val *ᵥ e1 r v)
end LocalHarmonicAnalysis.RankinSelbergGammaFactors
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
open scoped Pointwise
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.RankinSelbergGammaFactors
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL MirabolicRankinSelberg E2 WhittakerFunctionals SymplecticTransfer.GeometricLemmaDoubleCoset
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n p q j d r : ℕ} {χ : AddChar (Fv F v) Circle}
  {Y : Type} [AddCommGroup Y] [Module ℂ Y] {σ : Representation ℂ (GG p v × GG q v) Y}
section
variable {A : Type} [CommRing A]
theorem bk_mul_uu (h : p + q = n) (g : Matrix (Fin n) (Fin n) A) (y : Matrix (Fin p) (Fin q) A) :
    bk 0 p 0 p (g * (uu n 0 p y).val) = bk 0 p 0 p g ∧ bk 0 p p q (g * (uu n 0 p y).val) = bk 0 p p q g + bk 0 p 0 p g * y := by
  simp (disch := omega) only [bk, blockUnipotent_val₂, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, transpose_shiftedInclusion_mul_self, transpose_shiftedInclusion_mul_eq_zero, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_zero, add_zero, and_self]
theorem cell_mul (h : p + q = n) (a g : GL (Fin p) A) (b : GL (Fin q) A) (x : Matrix (Fin q) (Fin p) A) (y : Matrix (Fin p) (Fin q) A) :
    eb n 0 a * eb n p b * uu n p 0 x * uu n 0 p y * eb n 0 g =
      eb n 0 (a * g) * eb n p b * uu n p 0 (x * g.val) * uu n 0 p ((g⁻¹).val * y) := by
  have e := eb_mul_uu_eq_uu_mul_left (n := n) (o := 0) (o' := p) (by omega) (by omega) g ((g⁻¹).val * y)
  rw [← Matrix.mul_assoc g.val, Units.mul_inv, Matrix.one_mul] at e
  rw [mul_assoc _ (uu n 0 p y), ← e, ← mul_assoc, mul_assoc _ (uu n p 0 x), uu_mul_eb_eq_eb_mul_uu_right (by omega) (by omega), ← mul_assoc,
    mul_assoc (eb n 0 a), ← eb_mul_eb_comm (by omega) (by omega) (by omega) g, map_mul]
  simp only [mul_assoc]
theorem mv_eq {a : GL (Fin p) A} {x y : Matrix (Fin p) (Fin q) A} : (a⁻¹).val * x = y ↔ x = a.val * y :=
  ⟨fun e => by rw [← e, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul], fun e => by
    rw [e, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]⟩
end
theorem cell_dec (h : p + q = n) (g : GG n v) (a : GG p v) (y : Matrix (Fin p) (Fin q) (Fv F v)) (e : a.val = bk 0 p 0 p g.val)
    (e' : bk 0 p p q g.val = HMul.hMul a.val y) : ∃ (b : GG q v) (x : Matrix (Fin q) (Fin p) (Fv F v)),
      g = eb n 0 a * eb n p b * uu n p 0 x * uu n 0 p y := by
  have := bk_mul_uu h g.val (-y)
  obtain ⟨a', b, x, r⟩ := (mem_PL_iff_exists_block_decomposition h).1 ((mem_lowerParabolic_iff h (g := g * uu n 0 p (-y))).2 (by
    rw [Units.val_mul, this.2, e', ← e, Matrix.mul_neg, add_neg_cancel]))
  obtain rfl : a = a' := Units.ext (by
    rw [e, ← this.1, ← Units.val_mul, r]; exact ((show ComplementaryBlocks n 0 p p q from .inl ⟨rfl, rfl, h⟩).bk a' b x).1)
  exact ⟨b, x, by rw [← r, mul_assoc, ← blockUnipotent_add₂, neg_add_cancel, blockUnipotent_zero₃, mul_one]⟩
theorem congruence_diagonalBlock {o k} (h : o + k ≤ n) {g : Matrix (Fin n) (Fin n) (Fv F v)} (c : Cong v j g) : Cong v j (bk o k o k g) := fun a b => by
  have := c ⟨o + a, by omega⟩ ⟨o + b, by omega⟩
  simpa only [Matrix.sub_apply, matrixBlock_apply h h, one_apply, Fin.ext_iff, Nat.add_left_cancel_iff] using this
open Classical in
theorem exists_section_supported_on_cell (h : p + q = n) (hj : 0 < j) (y : Y)
    (hy : ∀ a ∈ PrincipalCongruenceSubgroupGL v (Fin p) j, ∀ b ∈ PrincipalCongruenceSubgroupGL v (Fin q) j, σ (a, b) y = y) (z0 : LocalRectangularArray v p q) : ∃ f ∈ I2 n σ, ∀ a b x (z : LocalRectangularArray v p q),
      f (pe n a b x * om _ n p * uu n 0 p (of z)) = if z - z0 ∈ MatrixNormBall v p q (-j) then σ (a, b) y else 0 := by
  obtain ⟨l, -, hl⟩ := exists_twoBlock_leviProjection (v := v) h
  have ok : om (Fv F v) n p ∈ IntegralGLSubgroup v (Fin n) := permGL_mem _
  obtain ⟨f, hf, f1, f2⟩ := exists_sec (E := σ.comp l) (om _ n p) y _ (principalCongruenceSubgroupGL_open j) (principalCongruenceSubgroupGL_compact j) fun g hg => by
    have k : g.1 ∈ PrincipalCongruenceSubgroupGL v _ j := by simpa [mul_assoc] using principalCongruenceSubgroupGL_conj ok hg
    obtain ⟨g, e⟩ := g
    obtain ⟨a, b, x, rfl⟩ := (mem_twoBlockParabolic_iff_exists h).1 e
    have c := ((mem_principalCongruenceSubgroupGL_pos hj).1 k)
    rw [MonoidHom.comp_apply, hl]
    exact hy a ((mem_principalCongruenceSubgroupGL_pos hj).2 (bk_pe_eq_left_block h a b x ▸ congruence_diagonalBlock (by omega) c)) b ((mem_principalCongruenceSubgroupGL_pos hj).2 (parabolicElement_upper_block h a b x ▸ congruence_diagonalBlock (by omega) c))
  have hf' : f ∈ I2 n σ := ⟨hf.1, fun s t x g => by rw [← hl s t x]; exact hf.2.1 ⟨_, parabolicElement_mem_twoBlockParabolic h s t x⟩ g⟩
  refine ⟨rt (uu n 0 p (of (-z0))) f, I2_inv _ _ hf', fun a b x z => ?_⟩
  rw [rt, mul_assoc, ← blockUnipotent_add₂, mul_assoc, hf'.2, show of z + of (-z0) = of (z - z0) from (sub_eq_add_neg z z0).symm]
  split_ifs with c
  · have := f1 1 (uu n 0 p (of (z - z0))) ((mem_principalCongruenceSubgroupGL_pos hj).2 fun s t => by
      rw [blockUnipotent_val₂ (by omega), add_sub_cancel_left, ← bm, placedBlock_apply, ← qn]
      split_ifs
      · exact c _ _
      · exact norm_zero.le.trans (residueCard_zpow_pos _).le)
    rw [OneMemClass.coe_one, one_mul, map_one] at this
    rw [this]; rfl
  rw [f2, map_zero]
  rintro ⟨g, hg⟩
  obtain ⟨a, b, x, e⟩ := (mem_twoBlockParabolic_iff_exists h).1 (inv_mem g.2)
  rw [e, mul_assoc, ← mul_assoc (pe _ _ _ _), ← om_mul_eq_pe_mul_om h, mul_assoc, inv_mul_cancel_left] at hg
  have k := (mem_principalCongruenceSubgroupGL_pos hj).1 hg
  have u := bk_mul_uu h (eb n 0 a * eb n p b * uu n p 0 x).val (of (z - z0))
  have cb := (show ComplementaryBlocks n 0 p p q from .inl ⟨rfl, rfl, h⟩).bk a b x
  rw [← Units.val_mul] at u
  rw [show bk 0 p 0 p _ = _ from cb.1, show bk 0 p p q (eb n 0 a * eb n p b * uu n p 0 x).val = _ from cb.2.2.1, zero_add] at u
  have ka : a ∈ IntegralGLSubgroup v _ := principalCongruenceSubgroupGL_le₄ j ((mem_principalCongruenceSubgroupGL_pos hj).2 (u.1 ▸ congruence_diagonalBlock (by omega) k))
  refine c fun s t => ?_
  have := norm_mul_entry_le_nonarchimedean zero_le_one (pow_pos (inv_residueCard_pos₂ v) j).le (mem_integralGLSubgroup.1 ka).2 (h := bk 0 p p q
    (eb n 0 a * eb n p b * uu n p 0 x * uu n 0 p (of (z - z0))).val) (fun s t => by
    have := k ⟨0 + s, by omega⟩ ⟨p + t, by omega⟩
    rw [Matrix.sub_apply, one_apply_ne (by simp [Fin.ext_iff]; omega), sub_zero] at this
    rwa [matrixBlock_apply (by omega) (by omega)]) s t
  rwa [mv_eq.2 u.2, one_mul, ← qn] at this
def cM (i : Fin n) (x : Fin n → Fv F v) : Matrix (Fin n) (Fin n) (Fv F v) := 1 + vecMulVec (x - Pi.single i 1) (Pi.single i 1)
theorem cM_apply (i : Fin n) (x : Fin n → Fv F v) (a c) : cM i x a c = if c = i then x a else (1 : Matrix _ _ _) a c := by
  simp only [cM, Matrix.add_apply, vecMulVec_apply, Pi.sub_apply, Pi.single_apply, one_apply]; split_ifs <;> simp_all
theorem cM_det (i : Fin n) (x : Fin n → Fv F v) : (cM i x).det = x i := by rw [cM, det_one_add_vecMulVec_eq]; simp
open Classical in
def cG (i : Fin n) (x : Fin n → Fv F v) : GG n v :=
  if h : x i = 0 then 1 else GeneralLinearGroup.mkOfDetNeZero (cM i x) (by rwa [cM_det])
theorem cG_val {i : Fin n} {x : Fin n → Fv F v} (h : x i ≠ 0) : (cG i x).val = cM i x := by rw [cG, dif_neg h]; rfl
theorem mul_shiftPermutation_apply {A κ : Type} [CommRing A] (X : Matrix κ (Fin n) A) (a b) : (X * (om A n p).val) a b = X a (sh n p b) := by
  simp [om, permGL, mul_apply, one_apply]
def gx (ξ : Fin (r + 1) → Fv F v) : GG (r + 1) v := cG 0 ξ * om _ (r + 1) r
theorem mul_embed_shiftPermutation_apply {A : Type} [CommRing A] {t : ℕ} (h : n ≤ t) (hp : p ≤ n) (X : Matrix (Fin t) (Fin t) A) (a c) :
    (X * (eb t 0 (om A n p)).val) a c = X a (if e : c.val < n then (sh n p ⟨c, e⟩).castLE h else c) := by
  have k : ∀ z, (eb t 0 (om A n p)).val z c = if z = (if e : c.val < n then (sh n p ⟨c, e⟩).castLE h else c) then 1 else 0 := fun z => by
    have := z.2; have := c.2
    simp only [blockEmbed_apply (show 0 + n ≤ t by omega), om, permGL, submatrix_apply, one_apply, id, Fin.ext_iff, apply_dite Fin.val,
      Fin.val_castLE, sh_val hp]
    split_ifs <;> first | omega | rfl
  simp [mul_apply, k]
variable (η : Fin d → Fv F v) (ξ : Fin (r + 1) → Fv F v)
theorem cG_app (h : ξ 0 ≠ 0) : cG (Fin.natAdd d 0) (Fin.append η ξ) =
    uu (d + (r + 1)) 0 d (cl ((ξ 0)⁻¹ • η)) * eb _ d (cG 0 ξ) := Units.ext (Matrix.ext fun a c => by
  have k : ∀ a, HMul.hMul (cl ((ξ 0)⁻¹ • η)) (HMul.hMul (ShiftedInclusionMatrix (Fv F v) (d + (r + 1)) d 1)ᵀ (eb (d + (r + 1)) d (cG 0 ξ)).val) a c =
      if c.val = d then η a else 0 := fun a => by
    have := c.2
    rw [mul_apply, Fin.sum_univ_one, shiftedInclusion_transpose_mul_apply (by omega), blockEmbed_apply le_rfl]
    simp only [cG_val h, cM_apply, cl, of_apply, one_apply, Fin.ext_iff, Fin.val_zero, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> first | omega | (simp; done) | (simp; field_simp)
  rw [Units.val_mul, blockUnipotent_val₂ (by omega), Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.add_apply,
    shiftedInclusionMatrix_mul_apply, cG_val (by rwa [Fin.append_right]), cM_apply]
  simp only [k, blockEmbed_apply (le_refl (d + (r + 1))), cG_val h, cM_apply, one_apply, Fin.ext_iff, Fin.val_natAdd, Fin.val_zero]
  refine Fin.addCases (fun a => ?_) (fun a => ?_) a <;>
    simp only [Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd] <;> have := a.2 <;> have := c.2 <;>
    split_ifs <;> first | omega | simp)
theorem unipotent_mul_shiftPermutation_val {t : ℕ} (x : Fin t → Fv F v) (i : Fin t) (a c : Fin (t + 1)) : (uu (t + 1) 0 t (cl x) * om _ _ p).val a c =
    if (sh (t + 1) p c).val = t ∧ a.val < t then x (if e : a.val < t then ⟨a, e⟩ else i) else if a = sh (t + 1) p c then 1 else 0 := by
  have := (sh (t + 1) p c).2
  rw [Units.val_mul, mul_shiftPermutation_apply, blockUnipotent_val₂ (by omega), Matrix.add_apply, ← bm, placedBlock_apply, one_apply]
  simp only [Fin.ext_iff]
  split_ifs <;> first | omega | simp [cl]
theorem unipotentWeyl_block_eq (x : Fin (d + (r + 1)) → Fv F v) (h : x (Fin.natAdd d 0) ≠ 0) :
    (cG (Fin.natAdd d 0) x * om _ _ (r + 1) * eb _ 0 (om _ (r + 1) r)).val =
      bk 0 _ 0 _ (uu (d + (r + 1) + 1) 0 (d + (r + 1)) (cl x) * om _ _ (r + 1)).val := Matrix.ext fun a c => by
  have := a.2; have := c.2
  rw [Units.val_mul, mul_embed_shiftPermutation_apply (by omega) (by omega), Units.val_mul, mul_shiftPermutation_apply, cG_val h, cM_apply, matrixBlock_apply (by omega) (by omega),
    unipotent_mul_shiftPermutation_val x a]
  simp only [one_apply, Fin.ext_iff, sh_val (show r + 1 ≤ d + (r + 1) + 1 by omega), sh_val (show r + 1 ≤ d + (r + 1) by omega),
    Fin.val_natAdd, Fin.val_zero, zero_add, apply_dite Fin.val, Fin.val_castLE, sh_val (Nat.le_succ r)]
  split_ifs <;> first | omega | rfl
theorem unipotentWeyl_last_column (x : Fin (d + (r + 1)) → Fv F v) : bk 0 (d + (r + 1)) (d + (r + 1)) 1
    (uu (d + (r + 1) + 1) 0 (d + (r + 1)) (cl x) * om _ _ (r + 1)).val = cl (Pi.single (Fin.natAdd d 0) 1) := Matrix.ext fun a c => by
  have := a.2; have := c.2
  rw [matrixBlock_apply (by omega) (by omega), unipotent_mul_shiftPermutation_val x a]
  simp only [Fin.ext_iff, sh_val (show r + 1 ≤ d + (r + 1) + 1 by omega), cl, of_apply, Pi.single_apply, Fin.val_natAdd, Fin.val_zero]
  split_ifs <;> first | omega | rfl
theorem y_eq {A : Type} [CommRing A] (η : Matrix (Fin d) (Fin 1) A) (γ : GL (Fin (r + 1)) A) (e : Matrix (Fin (r + 1)) (Fin 1) A)
    (he : (ShiftedInclusionMatrix A (r + 1) 0 1)ᵀ * e = 1) :
    (uu (d + (r + 1)) 0 d η * (om _ _ (r + 1) * eb _ 0 γ)).val * (ShiftedInclusionMatrix A (d + (r + 1)) 0 (r + 1) * ((γ⁻¹).val * e) +
      ShiftedInclusionMatrix A (d + (r + 1)) (r + 1) d * (-η)) = ShiftedInclusionMatrix A (d + (r + 1)) d (r + 1) * e := by
  have q1 := om_mul_Qm (A := A) (n := d + (r + 1)) (p := r + 1) (o := 0) (k := r + 1) (o' := d) (by omega) (by omega) (by omega)
  have q2 := om_mul_Qm (A := A) (n := d + (r + 1)) (p := r + 1) (o := r + 1) (k := d) (o' := 0) (by omega) (by omega) (by omega)
  have q3 : (ShiftedInclusionMatrix A (d + (r + 1)) d 1)ᵀ * ShiftedInclusionMatrix A (d + (r + 1)) d (r + 1) = (ShiftedInclusionMatrix A (r + 1) 0 1)ᵀ := by
    rw [← QQc (n := d + (r + 1)) (o := d) (o' := 0) (k := r + 1) (by omega) |>.trans (congrArg (ShiftedInclusionMatrix A _ · 1) (add_zero d)),
      transpose_mul, Matrix.mul_assoc, transpose_shiftedInclusion_mul_self le_rfl, Matrix.mul_one]
  simp (disch := omega) only [Units.val_mul (uu _ _ _ _), Units.val_mul (om _ _ _), blockEmbed_val, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_assoc, transpose_shiftedInclusion_mul_mul_eq_zero, transpose_shiftedInclusion_mul_cancel, Matrix.one_mul, Matrix.mul_zero, add_zero, Matrix.sub_mul, Matrix.mul_sub, mv_eq.1 rfl |>.symm]
  rw [add_sub_cancel]
  simp (disch := omega) only [← Matrix.mul_assoc (om _ _ _).val, q1, q2, blockUnipotent_val₂, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc,
    transpose_shiftedInclusion_mul_mul_eq_zero, Matrix.mul_zero, add_zero, ← Matrix.mul_assoc _ (ShiftedInclusionMatrix A _ d (r + 1)), q3, Matrix.mul_neg, he, Matrix.mul_one]
  abel
theorem shiftPermutation_cell_decomposition (h : ξ 0 ≠ 0) (g : GG (r + 1) v) :
    ∃ (b : GG 1 v) (x : Matrix (Fin 1) (Fin (d + (r + 1))) (Fv F v)) (y : LocalRectangularArray v (d + (r + 1)) 1),
      uu (d + (r + 1) + 1) 0 (d + (r + 1)) (cl (Fin.append η ξ)) * (om _ _ (r + 1) * eb _ 0 g) =
        eb _ 0 (uu (d + (r + 1)) 0 d (cl ((ξ 0)⁻¹ • η)) * (om _ _ (r + 1) * eb _ 0 (gx ξ * g))) * eb _ (d + (r + 1)) b *
          uu _ (d + (r + 1)) 0 x * uu _ 0 (d + (r + 1)) (of y) ∧
      ∀ a, y a 0 = if e : a.val < r + 1 then (((gx ξ * g)⁻¹).val *ᵥ e1 _ v) ⟨a, e⟩ else -((ξ 0)⁻¹ * η ⟨a - (r + 1), by omega⟩) := by
  have hi : Fin.append η ξ (Fin.natAdd d 0) ≠ 0 := by rwa [Fin.append_right]
  obtain ⟨a0, ha⟩ : ∃ a0, a0 = cG (Fin.natAdd d 0) (Fin.append η ξ) * om _ _ (r + 1) * eb _ 0 (om _ (r + 1) r) := ⟨_, rfl⟩
  have ea : a0 * eb _ 0 g = uu _ 0 d (cl ((ξ 0)⁻¹ • η)) * (om _ _ (r + 1) * eb _ 0 (gx ξ * g)) := by
    simp only [ha, cG_app η ξ h, gx, map_mul, mul_assoc]
    rw [← mul_assoc (om _ _ _) (eb _ 0 (cG 0 ξ)), om_mul_eb (o' := d) (by omega) (by omega) (by omega), mul_assoc]
  obtain ⟨b, x, e⟩ := cell_dec (q := 1) rfl _ a0 _ (ha ▸ unipotentWeyl_block_eq _ hi) ((unipotentWeyl_last_column _).trans (mv_eq.1 rfl))
  refine ⟨b, HMul.hMul x (eb _ 0 g).val, of.symm (HMul.hMul ((a0 * eb _ 0 g)⁻¹).val (cl (Pi.single (Fin.natAdd d 0) 1))), ?_, fun a => ?_⟩
  · rw [← mul_assoc, e, ← ea, ← blockEmbed_blockEmbed (n := d + (r + 1) + 1) (o := 0) (o' := 0) (k := d + (r + 1)) (by omega) (by omega) g, cell_mul rfl,
      ← Matrix.mul_assoc, ← Units.val_mul, ← _root_.mul_inv_rev]; rfl
  have := y_eq (cl ((ξ 0)⁻¹ • η)) (gx ξ * g) (cl (e1 _ v)) (by
    refine Matrix.ext fun a c => ?_
    rw [shiftedInclusion_transpose_mul_apply (by omega), Subsingleton.elim a c]; simp [cl, e1])
  rw [← ea, show HMul.hMul (ShiftedInclusionMatrix (Fv F v) (d + (r + 1)) d (r + 1)) (cl (e1 _ v)) = cl (Pi.single (Fin.natAdd d 0) 1) by
      refine Matrix.ext fun a c => ?_
      have := a.2
      rw [shiftedInclusionMatrix_mul_apply]
      simp only [cl, of_apply, e1, Pi.single_apply, Fin.ext_iff, Fin.val_natAdd, Fin.val_zero]
      split_ifs <;> first | omega | rfl] at this
  have l := a.2
  rw [of_symm_apply, mv_eq.2 this.symm, Matrix.add_apply, shiftedInclusionMatrix_mul_apply, shiftedInclusionMatrix_mul_apply]
  split_ifs <;> first | omega | simp [cl, mul_apply, mulVec, dotProduct]
end LocalHarmonicAnalysis.RankinSelbergGammaFactors
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
open scoped Pointwise
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.RankinSelbergGammaFactors
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL MirabolicRankinSelberg E2 WhittakerFunctionals MeasureTheory.Measure
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n p q e j m : ℕ} {ψ : AddChar (Fv F v) Circle}
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GG n v) V} {Λ : V →ₗ[ℂ] ℂ}
  {Y : Type} [AddCommGroup Y] [Module ℂ Y] {σ : Representation ℂ (GG p v × GG q v) Y}
theorem ae_mN_eq_torus_mul_integral : ∀ᵐ g ∂mN n v, ∃ μ, ∃ κ ∈ IntegralGLSubgroup v (Fin n), g = tμ n v μ * κ := by
  have o : IsOpen {g : GG n v | ∃ μ, ∃ κ ∈ IntegralGLSubgroup v (Fin n), g = tμ n v μ * κ} := isOpen_iff_mem_nhds.2 (by
    rintro _ ⟨μ, κ, h, rfl⟩
    filter_upwards [(integralGLSubgroup_open.preimage (continuous_const_mul (tμ n v μ)⁻¹)).mem_nhds (by simpa using h)] with g hg
    exact ⟨μ, _, hg, (mul_inv_cancel_left _ _).symm⟩)
  rw [mN, ae_sum_iff]
  exact fun μ => ae_smul_measure ((ae_map_iff (mt (v := v) μ).aemeasurable o.measurableSet).2 (.of_forall fun k : IntegralGLSubgroup v (Fin n) => ⟨μ, k, k.2, rfl⟩)) _
theorem exists_isCompact_torus_mul_integral {C : Set (GG n v)} (h : IsCompact C) : ∃ C', IsCompact C' ∧ ∀ μ, ∀ κ ∈ IntegralGLSubgroup v (Fin n),
    tμ n v μ * κ ∈ (UpperUnipotentGroup n v : Set (GG n v)) * C → tμ n v μ * κ ∈ C' := by
  choose u μ κ hκ hu e using iwasawa_GL (n := n) (v := v)
  have lc : IsLocallyConstant μ := (smooth_iff_exists_open_subgroup.2 ⟨_, integralGLSubgroup_open, fun k hk => funext fun g =>
    iwasawa_unique (hu (g * k)) (hu g) (hκ (g * k)) (mul_mem (hκ g) hk) ((e (g * k)).symm.trans (by rw [← mul_assoc, ← e]))⟩ : FSmooth μ).isLocallyConstant
  refine ⟨_, (h.image lc.continuous).finite_of_discrete.isCompact_biUnion fun μ _ =>
    integralGLSubgroup_compact.image (continuous_const_mul (tμ n v μ)), fun ν k hk ⟨x, hx, c, hc, r⟩ => Set.mem_biUnion (x := ν) ⟨c, hc, ?_⟩ ⟨k, hk, rfl⟩⟩
  exact iwasawa_unique (UniT.mul hx (hu c)) UniT.one (hκ c) hk (by
    rw [one_mul, ← r, mul_assoc, mul_assoc, ← mul_assoc (u c), ← e])
theorem m1_int {Φ : GG n v → ℂ} (c : Continuous Φ) (I : Integrable Φ (m1 v n p q)) :
    Integrable (fun g => ∫ x, Φ (uu n 0 p (of x) * g) ∂mM v p q) (mN n v) ∧
    ∫ g, Φ g ∂m1 v n p q = ∫ g, ∫ x, Φ (uu n 0 p (of x) * g) ∂mM v p q ∂mN n v := by
  have k : ∀ g, ∫ u, Φ (u * g) ∂uM v n 0 p p q = ∫ x, Φ (uu n 0 p (of x) * g) ∂mM v p q := fun g =>
    integral_map continuous_blockUnipotent_of.measurable.aemeasurable (c.comp (continuous_mul_const g)).aestronglyMeasurable
  rw [m1, mconv, integrable_map_measure c.aestronglyMeasurable measurable_mul.aemeasurable] at I
  simp only [← k]
  exact ⟨I.integral_prod_right, (integral_map measurable_mul.aemeasurable c.aestronglyMeasurable).trans (integral_prod_symm _ I)⟩
def eO (x : ((GG p v × GG q v) × LocalRectangularArray v q p) × IntegralGLSubgroup v (Fin (p + q))) : GG (p + q) v := hh x.1.1.1 x.1.1.2 (of x.1.2) * x.2.1
theorem continuous_eO : Continuous (eO : _ → GG (p + q) v) := by
  have a := continuous_eb (n := p + q) (o := 0) (k := p) (A := Fv F v)
  have b := continuous_eb (n := p + q) (o := p) (k := q) (A := Fv F v)
  have c := continuous_blockUnipotent_of (v := v) (n := p + q) (o := p) (o' := 0) (k := q) (k' := p)
  exact (((a.comp (by fun_prop)).mul (b.comp (by fun_prop))).mul (c.comp (by fun_prop))).mul (by fun_prop)
instance : SFinite (leviBlockProductMeasure v p q) := by unfold leviBlockProductMeasure; infer_instance
theorem m2_eq : m2 v (p + q) p q = ((leviBlockProductMeasure v p q).prod (normalizedHaar (IntegralGLSubgroup v (Fin (p + q))) Set.univ)).map eO :=
  ext_of_lintegral _ fun φ hφ => by
  have a := (continuous_eb (n := p + q) (o := 0) (k := p) (A := Fv F v)).measurable
  have b := (continuous_eb (n := p + q) (o := p) (k := q) (A := Fv F v)).measurable
  have c := (continuous_blockUnipotent_of (v := v) (n := p + q) (o := p) (o' := 0) (k := q) (k' := p)).measurable
  have d := (continuous_eO (v := v) (p := p) (q := q)).measurable
  rw [lintegral_map hφ d, lintegral_prod _ (by fun_prop), leviBlockProductMeasure, lintegral_prod _ (by fun_prop), lintegral_prod _ (by fun_prop),
    m2, lintegral_mconv hφ, lintegral_map (by fun_prop) a]
  refine lintegral_congr fun x => ?_
  rw [lintegral_mconv (by fun_prop), lintegral_map (by fun_prop) b]
  refine lintegral_congr fun y => ?_
  rw [lintegral_mconv (by fun_prop), uM, lintegral_map (by fun_prop) c]
  refine lintegral_congr fun z => ?_
  rw [integralSubgroupMeasure, lintegral_map (by fun_prop) measurable_subtype_coe]
  simp only [eO, hh, mul_assoc]
theorem unfold : ∃ c : ℂ, ∀ (D φ W' : GG (p + q) v → ℂ) (s : IntegralGLSubgroup v (Fin (p + q)) → GG p v × GG q v → ℂ), Continuous D → Continuous φ →
    (∀ u, UniT u → ∀ g, D (u * g) = ψ (supA u.val) * D g) → (∀ u, UniT u → ∀ g, W' (u * g) = ψ⁻¹ (supA u.val) * W' g) →
    (∀ k, ∃ C, IsCompact C ∧ ∀ g, vd g = k → D g ≠ 0 → g ∈ (UpperUnipotentGroup (p + q) v : Set (GG (p + q) v)) * C) →
    (∀ (a : GG p v) (b : GG q v), UniT a → UniT b → ∀ g, φ (pe _ a b 0 * g) = ψ⁻¹ (supA a.val + supA b.val) * φ g) →
    (∀ (a : GG p v) (b : GG q v) x (κ : IntegralGLSubgroup v (Fin (p + q))), φ (pe _ a b x * (om _ _ p * κ.1)) = s κ (a, b)) →
    (∀ C, IsCompact C → ∃ S : Finset ℤ, ∀ g ∈ C, (∀ j ∉ S, JacquetHeightIntegral (p := p) (q := q) rfl ψ⁻¹ φ j g = 0) ∧ W' g = ∑ j ∈ S, JacquetHeightIntegral (p := p) (q := q) rfl ψ⁻¹ φ j g) →
    (∀ k, Integrable (fun x => cI (fun h => D (h * x.2.1)) (s x.2) k x.1) ((leviBlockProductMeasure v p q).prod (normalizedHaar _ Set.univ))) ∧
    ∃ T : AntidiagonallyFinite, (∀ k, T.1 k = c * ∫ x, cI (fun h => D (h * x.2.1)) (s x.2) k x.1 ∂(leviBlockProductMeasure v p q).prod (normalizedHaar _ Set.univ)) ∧
      Zs (fun g => D g * W' g) = antidiagonalSum T := by
  obtain ⟨c, -, hc⟩ := quot_c N0_closed _ ((isProportionalMeasure_haar_first_decomposition (v := v) (p := p) (q := q) rfl).symm.trans (isProportionalMeasure_haar_second_decomposition rfl))
  refine ⟨c, fun D φ W' s cD cφ eD eW sD eφ es J => ?_⟩
  let Φ : ℤ → ℤ → GG (p + q) v → ℂ := fun k j g => if vd g = k then if ht (p := p) (q := q) rfl (om _ _ p * g) = j then D g * φ (om _ _ p * g) else 0 else 0
  have cΦ : ∀ k j, Continuous (Φ k j) := fun k j => cut_cont (cut_cont (cD.mul (cφ.comp (continuous_const_mul _)))
    ((ht_lc rfl).comp_continuous (continuous_const_mul _)) j) isLocallyConstant_valuationDet k
  have iΦ : ∀ k j, ∀ r ∈ N0 v (p + q) p, ∀ g, Φ k j (r * g) = Φ k j g := fun k j r hr g => by
    have u := hr.1
    obtain ⟨a, ua, b, ub, rfl⟩ := (mem_N0 rfl).1 hr
    have := om_mul_eq_pe_mul_om rfl a b 0
    rw [blockUnipotent_zero₃, mul_one] at this
    have e : ∀ g, om _ _ p * (eb (p + q) 0 a * eb (p + q) p b * g) = pe _ a b 0 * (om _ _ p * g) := fun g => by
      rw [← mul_assoc, this, mul_assoc]
    simp only [Φ, e, height_parabolicElement_mul, valuationDet_mul (_ * _), vd_eq_zero_of_uniT u, vd_eq_zero_of_uniT ub, zero_add, eD _ u, eφ a b ua ub,
      superdiagonalSum_mul (uniT_eb (n := p + q) (o := 0) (by omega) ua) (uniT_eb (n := p + q) (o := p) le_rfl ub), supA_eb (show 0 + p ≤ p + q by omega),
      supA_eb (le_refl (p + q))]
    rw [mul_mul_mul_comm, mul_comm (ψ _ : ℂ), inv_mul_val, one_mul]
  have sΦ : ∀ k j, ∃ C, IsCompact C ∧ ∀ g, Φ k j g ≠ 0 → g ∈ (N0 v (p + q) p : Set (GG (p + q) v)) * C := fun k j => by
    obtain ⟨C, hC, h⟩ := sD k
    obtain ⟨R, hR⟩ := ht_cpt (p := p) (q := q) rfl hC j
    refine ⟨_, ((isCompact_matrixNormBall (j := p) (m := q) R).image (continuous_blockUnipotent_of (n := p + q) (o := 0) (o' := p))).mul hC, fun g z => ?_⟩
    have z' := z
    simp only [Φ] at z'
    split_ifs at z' with a b <;> try exact (z' rfl).elim
    obtain ⟨u, hu, y, hy, rfl⟩ := h g a (left_ne_zero_of_mul z')
    obtain ⟨s, t, x, us, ut, rfl⟩ := N_dec rfl hu
    have m := (mem_N0 rfl).2 ⟨s, us, t, ut, rfl⟩
    simp only [mul_assoc (_ * _)] at z ⊢
    rw [iΦ k j _ m] at z
    refine Set.mul_mem_mul m (Set.mul_mem_mul ⟨of.symm x, hR y hy _ (by_contra fun c => z ?_), rfl⟩ hy)
    simp only [Φ, ← mul_assoc]; erw [if_neg c]; exact ite_self _
  have I : ∀ {m} [SFinite m], IsProportionalMeasure (haarAny _) (h0 v (p + q) p ∗ₘ m) → ∀ k j, Integrable (Φ k j) m := fun h k j =>
    let ⟨C, a, b⟩ := sΦ k j
    int_of a (quot_fin N0_closed _ h a) (cΦ k j) (fun u hu g => by rw [iΦ k j u hu]) b
  have e2 : ∀ k x, Φ (k.1 + k.2) k.2 (eO x) = cI (fun h => D (h * x.2.1)) (s x.2) k x.1 := fun k ⟨⟨⟨a, b⟩, x⟩, κ⟩ => by
    have : vd (hh a b (of x)) = vd a + vd b := by
      rw [hh, valuationDet_mul, valuationDet_mul, vd_eq_of_det_eq (det_blockEmbed (by omega) a), vd_eq_of_det_eq (det_blockEmbed (by omega) b), vd_eq_zero_of_norm_det_eq_one (g := uu _ _ _ _) (by rw [det_blockUnipotent₂, norm_one]), add_zero]
    simp only [Φ, eO, cI, valuationDet_mul, valuationDet_eq_zero_of_integral κ.2, this, add_zero, ← mul_assoc (om _ _ p)]
    rw [hh, om_mul_eq_pe_mul_om rfl, mul_assoc (pe _ _ _ _), es, ht_eq rfl _ _ _ (mul_mem (show om _ _ p ∈ _ from permGL_mem _) κ.2)]
    split_ifs <;> first | rfl | omega
  have e1 : ∀ k j g, ∫ x, Φ k j (uu _ 0 p (of x) * g) ∂mM v p q = if vd g = k then D g * JacquetHeightIntegral (p := p) (q := q) rfl ψ⁻¹ φ j g else 0 := fun k j g => by
    simp only [Φ, valuationDet_mul, fun x : LocalRectangularArray v p q => vd_eq_zero_of_uniT (blockUnipotent_unitriangular (n := p + q) (o := 0) (o' := p) (by omega) (of x)), zero_add]
    split_ifs
    · rw [JacquetHeightIntegral, ← integral_const_mul]; congr 1; funext x
      rw [JacquetHeightIntegrand, eD _ (blockUnipotent_unitriangular (by omega) _), inv_inv, mul_assoc (om _ _ p)]; split_ifs <;> ring
    · simp
  have Z : ∀ k, ∃ S : Finset ℤ, (∀ j ∉ S, ∫ g, Φ k j g ∂m1 v (p + q) p q = 0) ∧
      Zs (fun g => D g * W' g) k = ∑ j ∈ S, ∫ g, Φ k j g ∂m1 v (p + q) p q := fun k => by
    obtain ⟨C, hC, h⟩ := sD k
    obtain ⟨C', hC', h'⟩ := exists_isCompact_torus_mul_integral hC
    obtain ⟨S, hS⟩ := J C' hC'
    have a := fun j => m1_int (cΦ k j) (I (isProportionalMeasure_haar_first_decomposition rfl) k j)
    simp only [fun j => (a j).2]
    refine ⟨S, fun j hj => integral_eq_zero_of_ae (ae_mN_eq_torus_mul_integral.mono ?_), (integral_congr_ae (ae_mN_eq_torus_mul_integral.mono ?_)).trans
      (integral_finsetSum _ fun j _ => (a j).1)⟩ <;>
      rintro _ ⟨μ, κ, hκ, rfl⟩ <;> simp only [e1, Pi.zero_apply] <;> split_ifs with b <;> try simp only [Finset.sum_const_zero]
    all_goals by_cases z : D (tμ _ v μ * κ) = 0; simp [z]
    · rw [(hS _ (h' μ κ hκ (h _ b z))).1 j hj, mul_zero]
    · rw [(hS _ (h' μ κ hκ (h _ b z))).2, Finset.mul_sum]
  have T : ∀ k : ℤ × ℤ, ∫ g, Φ (k.1 + k.2) k.2 g ∂m1 v (p + q) p q =
      c * ∫ x, cI (fun h => D (h * x.2.1)) (s x.2) k x.1 ∂(leviBlockProductMeasure v p q).prod (normalizedHaar _ Set.univ) := fun k => by
    rw [hc _ (cΦ _ _).measurable (iΦ _ _), m2_eq, integral_map continuous_eO.measurable.aemeasurable (cΦ _ _).aestronglyMeasurable]
    simp only [e2]
  refine ⟨fun k => ?_, ⟨fun k => ∫ g, Φ (k.1 + k.2) k.2 g ∂m1 v (p + q) p q, fun k => ?_⟩, T, funext fun k => ?_⟩
  · have := I (isProportionalMeasure_haar_second_decomposition rfl) (k.1 + k.2) k.2
    rw [m2_eq, integrable_map_measure (cΦ _ _).aestronglyMeasurable continuous_eO.measurable.aemeasurable] at this
    simpa only [Function.comp_def, e2] using this
  · obtain ⟨S, a, -⟩ := Z k
    exact S.finite_toSet.subset fun j z => by_contra fun c => z (by simpa using a j c)
  · obtain ⟨S, a, b⟩ := Z k
    rw [b]; simp only [antidiagonalSum, LinearMap.coe_mk, AddHom.coe_mk, sub_add_cancel]
    exact (finsum_eq_sum_of_support_subset _ fun j z => by_contra fun c => z (a j c)).symm
variable (hc : Continuous ψ) (h1 : ψ ≠ 1)
include hc h1
theorem whittaker_compact_support_mod_unipotent (hs : Smooth π) (w : IsWhittakerFunctionalGL π ψ Λ) (hn : m < n) (hm : 0 < m) (z k) : ∃ C, IsCompact C ∧ ∀ g : GG m v, vd g = k →
    Λ (π (eb n 0 g) z) ≠ 0 → g ∈ (UpperUnipotentGroup m v : Set (GG m v)) * C := by
  obtain ⟨L, a⟩ := chn hc h1 (Jac.smooth_comp hs (eb n 0 : GG m v →* _) continuous_eb) z
  obtain ⟨M, b⟩ := xi_bd hc h1 (additiveActionData_column (m := m) hs 0 m) z
  obtain ⟨C, c, d⟩ := cpt_supp (n := m) (v := v) L M k
  refine ⟨C, c, fun g e z' => d g e (a Λ (fun u hu y => ?_) g z') (.inl (b (Λ ∘ₗ π _) _ (fun t => ?_) z'))⟩
  · exact (w _ (uniT_eb (by omega) hu) y).trans (by rw [supA_eb (by omega)])
  · obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [LinearMap.comp_apply, ← pi_mul]
    rw [eb_mul_uu_eq_uu_mul_left (by omega) (by omega), pi_mul, w _ (blockUnipotent_unitriangular (by omega) _), superdiagonalSum_blockUnipotent (by omega), dif_pos (by omega)]
    congr 3
    simp only [dotProduct, MirabolicRankinSelberg.lastBasisVector_vecMul₂, mul_apply, cl, of_apply, mul_comm]; rfl
omit hc h1 in
theorem whittakerFunctional_comp_shiftPermutation (w : IsWhittakerFunctionalGL π ψ Λ) (hn : m ≤ n) : IsWhittakerFunctionalGL (π.comp (eb n 0 : GG m v →* _)) ψ (Λ ∘ₗ π (om _ n m)) := fun u hu y => by
  simp only [LinearMap.comp_apply, MonoidHom.comp_apply, ← pi_mul]
  rw [whittaker_apply_unipotent_mul w (uniT_eb (by omega) hu) (om_mul_eb (o' := n - m) hn (by omega) (by omega) u), supA_eb (by omega)]
theorem whittaker_shifted_compact_support_mod_unipotent (hs : Smooth π) (w : IsWhittakerFunctionalGL π ψ Λ) (hn : m < n) (hm : 0 < m) (z k) : ∃ C, IsCompact C ∧ ∀ g : GG m v, vd g = k →
    Λ (π (om _ n m * eb n 0 g) z) ≠ 0 → g ∈ (UpperUnipotentGroup m v : Set (GG m v)) * C := by
  obtain ⟨L, a⟩ := chn hc h1 (Jac.smooth_comp hs (eb n 0 : GG m v →* _) continuous_eb) z
  obtain ⟨M, b⟩ := xi_bd hc h1 (additiveActionData_row (m := m) hs (n - m - 1 + m) 0) z
  obtain ⟨C, c, d⟩ := cpt_supp (n := m) (v := v) L M k
  refine ⟨C, c, fun g e z' => d g e (a _ (whittakerFunctional_comp_shiftPermutation w hn.le) g (by rwa [pi_mul] at z')) (.inr (b (Λ ∘ₗ π _) _ (fun t => ?_) z'))⟩
  simp only [LinearMap.comp_apply]
  rw [e0, whittaker_om_levi_uu_row w g _ (by omega) (by omega), superdiagonalSum_blockUnipotent (by omega), dif_pos (by omega), dotProduct_mulVec]
  congr 3
  rw [dotProduct, Finset.sum_eq_single ⟨0, hm⟩ (fun i _ e => by
    rw [e1, if_neg (fun c => e (Fin.ext c)), mul_zero]) (by simp), e1, if_pos rfl, mul_one]
  rfl
omit hc h1 in
theorem RJ_mul_of_norm_det_eq_one (W : GG n v → ℂ) (hn : m + e ≤ n) (h : GG m v) {κ} (hκ : ‖κ.val.det‖ = 1) :
    PartialUnipotentIntegral e W (h * κ) = PartialUnipotentIntegral e (fun g => W (g * eb n 0 κ)) h := by
  have := int_left' (m := e) κ fun x => W (om _ n m * eb n 0 h * uu n 0 (n - e) x * eb n 0 κ)
  simp only [nd, hκ, Complex.ofReal_one, Complex.one_cpow, one_mul, mul_assoc] at this
  simp only [PartialUnipotentIntegral, this, map_mul, mul_assoc, eb_mul_uu_eq_uu_mul_left (n := n) (o := 0) (o' := n - e) (j := e) (by omega) (by omega) κ]
theorem a2 {ρ : AutomorphicComparison.Rp (GG n v)} (hs : Smooth ρ.π) (hσ : Smooth σ) (hn : p + q + 1 + e = n) (hp : 0 < p) (hq : 0 < q)
    {𝒲 𝒲' A B A' B'} (f1 : FEl ψ (Wh ρ ψ) 𝒲 0 (n - p - 1) A B) (f2 : FEl ψ (Wh ρ ψ) 𝒲' 0 (n - q - 1) A' B')
    (s1 : ∀ ℓ, W2 ψ⁻¹ σ ℓ → ∀ y b, (fun a => nd (q / 2) a * ℓ (σ (a, b) y)) ∈ 𝒲)
    (s2 : ∀ ℓ, W2 ψ⁻¹ σ ℓ → ∀ y a, (fun b => nd (-(p / 2)) b * ℓ (σ (a, b) y)) ∈ 𝒲') :
    FEl ψ (Wh ρ ψ) (Wh (AutomorphicComparison.invariantSubrepresentation (I2 (p + q) σ) I2_inv) ψ⁻¹) 0 e (A * A') (B * B') := by
  rintro _ ⟨Λ, w, y, rfl⟩ _ ⟨Λ', w', f, rfl⟩
  obtain ⟨ℓ, wℓ, J⟩ := jac rfl hp hq (cont_inv hc) (inv_ne_one.2 h1) hσ (Λ := Λ') w'
  obtain ⟨c, U⟩ := unfold (v := v) (p := p) (q := q) (ψ := ψ)
  replace U := fun D cD eD sD => U D (fun x => ℓ (f.1 x)) (fun g => Λ' (I2_inv.rep g f)) (fun κ x => ℓ (σ x (f.1 (om _ _ p * κ.1)))) cD
    (f.2.1.isLocallyConstant.comp ℓ).continuous eD (fun u hu g => by rw [pi_mul]; exact w' u hu _) sD
    (fun a b ua ub g => by rw [f.2.2, wℓ a b ua ub]) (fun a b x κ => by rw [f.2.2]) (J f)
  obtain ⟨z, hz⟩ := exists_RJ_Wf_eq_and_integrable (m := p + q) (j := e) hc h1 hs w (by omega) y
  have lc := fun y => ((GelfandKazhdan.orb_lc hs y).comp Λ).continuous
  have nu : ∀ z, ∀ u : GG (p + q) v, UniT u → nd z u = 1 := fun z u hu => by simp [nd, WhittakerFunctionals.IsUpperUnitriangular₄.det hu]
  obtain ⟨i0, T0, t0, z0⟩ := U (D0 (Wf ρ.π Λ y)) (((lc y).comp continuous_eb).mul (continuous_normDetPow _)) (fun u hu g => by
    simp only [D0, Wf, map_mul, normDetPow_mul, nu _ u hu, Module.End.mul_apply, w _ (uniT_eb (o := 0) (by omega) hu), supA_eb (show 0 + (p + q) ≤ n by omega)]
    ring) fun k => let ⟨C, a, b⟩ := whittaker_compact_support_mod_unipotent hc h1 hs w (show p + q < n by omega) (by omega) y k
      ⟨C, a, fun g e z => b g e (left_ne_zero_of_mul z)⟩
  obtain ⟨i2, T2, t2, z2⟩ := U (D2 ψ e (Wf ρ.π Λ y)) (by
    simp only [funext₂ (D2.eq_1 ψ e), (hz _).1]
    exact (continuous_const.mul ((lc z).comp (continuous_const.mul continuous_eb))).mul (continuous_normDetPow _)) (fun u hu g => by
    have := whittakerFunctional_comp_shiftPermutation w (show p + q ≤ n by omega) u hu (ρ.π (eb n 0 g) z)
    simp only [LinearMap.comp_apply, MonoidHom.comp_apply] at this
    simp only [D2, (hz _).1, Wf, map_mul, normDetPow_mul, nu _ u hu, Module.End.mul_apply, this]
    ring) fun k => let ⟨C, a, b⟩ := whittaker_shifted_compact_support_mod_unipotent hc h1 hs w (show p + q < n by omega) (by omega) z k
      ⟨C, a, fun g e z => b g e (by rw [D2, (hz _).1] at z; exact right_ne_zero_of_mul (left_ne_zero_of_mul z))⟩
  have a : aS ψ 0 (Wf ρ.π Λ y) (fun g => Λ' (I2_inv.rep g f)) = antidiagonalSum T0 := by
    rw [← z0, aS]; congr 1; funext g; rw [LJ_zero_eq_apply_eb, D0]; simp; ring
  have b : bS ψ e (Wf ρ.π Λ y) (fun g => Λ' (I2_inv.rep g f)) = antidiagonalSum T2 := by
    rw [← z2, bS]; congr 1; funext g; rw [D2]; ring
  refine (congrArg _ b).trans ((diag ?_).trans (congrArg _ a.symm))
  rw [show T0.1 = c • _ from funext t0, show T2.1 = c • _ from funext t2]
  simp only [map_smul, fun k => integral_prod_symm _ (i0 k), fun k => integral_prod_symm _ (i2 k)]
  congr 1; funext k
  have p0 := fun k => int_aeval (fun i : ℤ × ℤ => (i.1 - 1, i.2)) B (fun k => (i0 k).integral_prod_right) k
  have p2 := fun k => int_aeval (fun i : ℤ × ℤ => (i.1, i.2 - 1)) A' (fun k => (i2 k).integral_prod_right) k
  rw [S1, S2, ← funext fun k => (p0 k).2, ← funext fun k => (p2 k).2, ← (int_aeval _ A (fun k => (p2 k).1) k).2,
    ← (int_aeval _ B' (fun k => (p0 k).1) k).2]
  refine integral_congr_ae (((ae_all_iff.2 fun k => (i0 k).prod_left_ae).and (ae_all_iff.2 fun k => (i2 k).prod_left_ae)).mono
    fun κ ⟨j0, j2⟩ => ?_)
  have d0 : (fun h => D0 (Wf ρ.π Λ y) (h * κ.1)) = D0 (Wf ρ.π Λ (ρ.π (eb n 0 κ.1) y)) := funext fun h => by
    simp only [D0, Wf, map_mul, normDetPow_mul, normDetPow_of_mem_integralGL _ κ.2, mul_one, Module.End.mul_apply]
  have d2 : (fun h => D2 ψ e (Wf ρ.π Λ y) (h * κ.1)) = D2 ψ e (Wf ρ.π Λ (ρ.π (eb n 0 κ.1) y)) := funext fun h => by
    simp only [D2, RJ_mul_of_norm_det_eq_one _ (show p + q + e ≤ n by omega) h (norm_det_integralGLSubgroup κ.2), normDetPow_mul, normDetPow_of_mem_integralGL _ κ.2, mul_one, Wf, pi_mul _ (eb n 0 κ.1)]
    rfl
  simp only [d0, d2] at j0 j2 ⊢
  exact congrFun (core hc h1 hs w hn hp hq (functionalEquation_all_indices hc h1 hs f1 _ _ (by omega)) (functionalEquation_all_indices hc h1 hs f2 _ _ (by omega))
    (s := fun x => ℓ (σ x (f.1 (om _ _ p * κ.1)))) ((GelfandKazhdan.orb_lc hσ _).comp ℓ).continuous (fun a b u u' hu hu' => by
      rw [← Prod.mk_mul_mk, pi_mul, wℓ u u' hu hu', norm_mul, Circle.norm_coe, one_mul]) (s1 ℓ wℓ _) (s2 ℓ wℓ _) _ j0 j2) k
end LocalHarmonicAnalysis.RankinSelbergGammaFactors
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
open scoped Pointwise
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.RankinSelbergGammaFactors
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL MirabolicRankinSelberg E2
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m p q o c l : ℕ} {ψ χ : AddChar (Fv F v) Circle}
  {Y : Type} [AddCommGroup Y] [Module ℂ Y] {k : ℕ → ℕ} {E : GG m v → Module.End ℂ Y}
def os (k : ℕ → ℕ) (i : ℕ) : ℕ := ∑ j ∈ Finset.range i, k j
theorem blockOffset_succ (i) : os k (i + 1) = os k i + k i := Finset.sum_range_succ _ _
theorem os_succ_eq_add_shift (i) : os k (i + 1) = k 0 + os (fun j => k (j + 1)) i := (Finset.sum_range_succ' _ _).trans (add_comm _ _)
theorem os_le_os_of_le {i j} (h : i ≤ j) : os k i ≤ os k j := Finset.sum_le_sum_of_subset (Finset.range_mono h)
def BlockParabolicSubgroup (v : Pl F) (m : ℕ) (k : ℕ → ℕ) : Subgroup (GG m v) := ⨅ i, TwoBlockParabolic v m (os k i)
theorem mem_blockParabolicSubgroup {g : GG m v} : g ∈ BlockParabolicSubgroup v m k ↔ ∀ i, ∀ a b : Fin m, b.val < os k i → os k i ≤ a.val → g.val a b = 0 := by
  simp only [BlockParabolicSubgroup, Subgroup.mem_iInf, mem_twoBlockParabolic_iff_entries]
theorem mem_blockParabolicSubgroup_of_unitriangular {g : GG m v} (h : UniT g) : g ∈ BlockParabolicSubgroup v m k := mem_blockParabolicSubgroup.2 fun i a b x y => by
  rw [h a b (by rw [Fin.le_def]; omega), one_apply_ne (by simp [Fin.ext_iff]; omega)]
theorem eb_os_mem_Pb (i) (g : GG (k i) v) : eb m (os k i) g ∈ BlockParabolicSubgroup v m k := by
  by_cases h : os k i + k i ≤ m
  swap; · rw [eb, dif_neg h]; exact one_mem _
  refine mem_blockParabolicSubgroup.2 fun j a b x y => ?_
  have : os k j ≤ os k i ∨ os k i + k i ≤ os k j := (le_or_gt j i).imp os_le_os_of_le fun c => blockOffset_succ (k := k) i ▸ os_le_os_of_le c
  rw [blockEmbed_apply h, dif_neg (by omega), one_apply_ne (by simp [Fin.ext_iff]; omega)]
theorem eb_mem_Pb_of_mem_Pb_shift (h : p + k 0 = m) {g : GG p v} (e : g ∈ BlockParabolicSubgroup v p fun j => k (j + 1)) : eb m (k 0) g ∈ BlockParabolicSubgroup v m k :=
  mem_blockParabolicSubgroup.2 fun i a b x y => by
    rcases i with _ | i
    · simp [os] at x
    rw [os_succ_eq_add_shift] at x y
    rw [blockEmbed_apply (by omega)]; split_ifs with z
    · exact mem_blockParabolicSubgroup.1 e i _ _ (by dsimp only; omega) (by dsimp only; omega)
    · exact one_apply_ne (by simp [Fin.ext_iff]; omega)
theorem iwasawa_decomposition_Pb (g : GG m v) : ∃ x ∈ BlockParabolicSubgroup v m k, ∃ κ ∈ IntegralGLSubgroup v (Fin m), g = x * κ := by
  obtain ⟨u, μ, κ, hκ, hu, e⟩ := iwasawa_GL g
  exact ⟨_, mul_mem (mem_blockParabolicSubgroup_of_unitriangular hu) (mem_blockParabolicSubgroup.2 fun i a b x y => diagonal_apply_ne _ (by simp [Fin.ext_iff]; omega)), κ, hκ, e⟩
structure PD (k : ℕ → ℕ) (E : GG m v → Module.End ℂ Y) : Prop where
  mul : ∀ g ∈ BlockParabolicSubgroup v m k, ∀ h ∈ BlockParabolicSubgroup v m k, E (g * h) = E g * E h
  one : E 1 = 1
  sm : ∀ y, ∀ᶠ g in 𝓝 (1 : GG m v), g ∈ BlockParabolicSubgroup v m k → E g y = y
  tr : ∀ i c j l (X : Matrix (Fin j) (Fin l) (Fv F v)), c + j ≤ os k i → os k i + l ≤ m → E (uu m c (os k i) X) = 1
def PD.rp (D : PD k E) (i) : Representation ℂ (GG (k i) v) Y where
  toFun g := E (eb m (os k i) g)
  map_one' := by rw [map_one, D.one]
  map_mul' g h := by rw [map_mul, D.mul _ (eb_os_mem_Pb i g) _ (eb_os_mem_Pb i h)]
theorem PD.smooth_blockRepresentation (D : PD k E) (i) : Smooth (D.rp i) := Jac.smooth_iff.2 fun y =>
  ((continuous_eb (n := m) (o := os k i)).continuousAt.eventually (show ∀ᶠ g in 𝓝 (eb m (os k i) (1 : GG (k i) v)), g ∈ BlockParabolicSubgroup v m k → E g y = y by
    rw [map_one]; exact D.sm y)).mono fun g h => h (eb_os_mem_Pb i g)
def BlockInducedSpace (k : ℕ → ℕ) (E : GG m v → Module.End ℂ Y) : Submodule ℂ (GG m v → Y) where
  carrier := {f | FSmooth f ∧ ∀ g ∈ BlockParabolicSubgroup v m k, ∀ x, f (g * x) = E g (f x)}
  zero_mem' := ⟨FSmooth.zero, by simp⟩
  add_mem' := fun a b => ⟨a.1.add b.1, by simp +contextual [a.2, b.2]⟩
  smul_mem' := fun c _ a => ⟨a.1.smul c, by simp +contextual [a.2]⟩
theorem rInv_IB : IsRightInvariantSpace (BlockInducedSpace k E) := fun g f h => ⟨h.1.rt g, fun a b x => by simp [rt, mul_assoc, h.2 a b]⟩
theorem smooth_IB : Smooth (rInv_IB (k := k) (E := E)).rep := Jac.smooth_iff.2 fun f =>
  (show ∀ᶠ g in 𝓝 (1 : GG m v), rt g f.1 = f.1 from f.2.1.mem_nhds (by ext; simp [rt])).mono fun _ h => Subtype.ext h
def tl (k : ℕ → ℕ) (E : GG m v → Module.End ℂ Y) (g : GG p v) : Module.End ℂ Y := nd (k 0 / 2) g • E (eb m (k 0) g)
theorem PD.tl (D : PD k E) (h : p + k 0 = m) : PD (fun j => k (j + 1)) (tl (p := p) k E) where
  mul g a g' b := by simp only [RankinSelbergGammaFactors.tl, map_mul, normDetPow_mul, D.mul _ (eb_mem_Pb_of_mem_Pb_shift h a) _ (eb_mem_Pb_of_mem_Pb_shift h b), smul_mul_smul_comm]
  one := by simp [RankinSelbergGammaFactors.tl, D.one, nd]
  sm y := by
    filter_upwards [(continuous_eb (n := m) (o := k 0)).continuousAt.eventually (show ∀ᶠ g in 𝓝 (eb m (k 0) (1 : GG p v)), _ by
      rw [map_one]; exact D.sm y), integralGLSubgroup_open.mem_nhds (one_mem _)] with g a b c
    simp [RankinSelbergGammaFactors.tl, normDetPow_of_mem_integralGL _ b, a (eb_mem_Pb_of_mem_Pb_shift h c)]
  tr i c j l X e z := by
    rw [RankinSelbergGammaFactors.tl, eb_uu_eq_uu_add (by omega) (by omega) z (by omega), ← os_succ_eq_add_shift, D.tr _ _ _ _ _ (by rw [os_succ_eq_add_shift]; omega)
      (by rw [os_succ_eq_add_shift]; omega), nd, det_blockUnipotent₂]; simp
theorem comm0 (D : PD k E) (h : p + k 0 = m) {g : GG p v} (e : g ∈ BlockParabolicSubgroup v p fun j => k (j + 1)) (b y) :
    D.rp 0 b (tl k E g y) = tl k E g (D.rp 0 b y) := by
  have := eb_mul_eb_comm (n := m) (o := 0) (o' := k 0) (by omega) (by omega) (by omega) b g
  have := (D.mul _ (eb_os_mem_Pb 0 b) _ (eb_mem_Pb_of_mem_Pb_shift h e)).symm.trans ((congrArg E this).trans (D.mul _ (eb_mem_Pb_of_mem_Pb_shift h e) _ (eb_os_mem_Pb 0 b)))
  simp only [tl, LinearMap.smul_apply, map_smul]
  exact congrArg _ (LinearMap.congr_fun this y)
def sg2 (D : PD k E) (h : p + k 0 = m) : Representation ℂ (GG p v × GG (k 0) v) (BlockInducedSpace (fun j => k (j + 1)) (tl (p := p) k E)) where
  toFun g :=
    { toFun := fun φ => ⟨fun x => nd (-(k 0 / 2)) g.1 • D.rp 0 g.2 (φ.1 (x * g.1)),
        (φ.2.1.rt g.1).comp fun y => nd (-(k 0 / 2)) g.1 • D.rp 0 g.2 y, fun a b x => by
          simp only [mul_assoc, φ.2.2 a b, comm0 D h b, map_smul]⟩
      map_add' := fun a b => Subtype.ext (funext fun x => by simp)
      map_smul' := fun a b => Subtype.ext (funext fun x => by simp [smul_smul, mul_comm]) }
  map_one' := LinearMap.ext fun a => Subtype.ext (funext fun x => by simp [nd])
  map_mul' a b := LinearMap.ext fun φ => Subtype.ext (funext fun x => by simp [normDetPow_mul, smul_smul, mul_assoc])
theorem sg2_app (D : PD k E) (h : p + k 0 = m) (a b φ x) :
    (sg2 D h (a, b) φ).1 x = nd (-(k 0 / 2)) a • D.rp 0 b (φ.1 (x * a)) := rfl
theorem smooth_twoBlockRepresentation (D : PD k E) (h : p + k 0 = m) : Smooth (sg2 D h) := Jac.smooth_iff.2 fun φ => by
  have fin := Jac.orb_fin smooth_IB integralGLSubgroup_compact φ
  have a : ∀ᶠ b in 𝓝 (1 : GG (k 0) v), ∀ x, D.rp 0 b (φ.1 x) = φ.1 x :=
    ((eventually_all_finite fin).2 fun y _ => Jac.smooth_iff.1 (D.smooth_blockRepresentation 0) (y.1 1)).mono fun b hb x => by
      obtain ⟨y, hy, κ, hκ, rfl⟩ := iwasawa_decomposition_Pb (k := fun j => k (j + 1)) x
      have := hb _ ⟨κ, hκ, rfl⟩
      rw [φ.2.2 y hy, comm0 D h hy]; exact congrArg _ (by rw [← one_mul κ]; exact this)
  filter_upwards [((Jac.smooth_iff.1 smooth_IB φ).and (integralGLSubgroup_open.mem_nhds (one_mem _))).prod_nhds a] with g hg
  refine Subtype.ext (funext fun x => ?_)
  rw [sg2_app, normDetPow_of_mem_integralGL _ hg.1.2, one_smul, hg.2]; exact congrFun (congrArg Subtype.val hg.1.1) x
theorem ext_fin (hc : Continuous χ) {V T : Type} [AddCommGroup V] [Module ℂ V] [Fintype T] {τ : Representation ℂ (GG m v) V}
    {η : Representation ℂ (GG m v) Y} (sτ : Smooth τ) (sη : Smooth η) (U : Submodule ℂ V) (hU : Jac.Inv τ U) (ev : T → V →ₗ[ℂ] Y)
    (eq : ∀ s g x, ev s (τ g x) = η g (ev s x)) (inj : ∀ x ∈ U, (∀ s, ev s x = 0) → x = 0) {ℓ} (w : IsWhittakerFunctionalGL τ χ ℓ) :
    ∃ L : T → Y →ₗ[ℂ] ℂ, (∀ s, IsWhittakerFunctionalGL η χ (L s)) ∧ ∀ x ∈ U, ℓ x = ∑ s, L s (ev s x) := by
  classical
  let η' : Representation ℂ (GG m v) (T → Y) := ⟨⟨fun g => (η g).compLeft T, by ext; simp⟩, fun a b => by ext; simp⟩
  obtain ⟨L, wL, hL⟩ := exists_isWhittakerFunctionalGL_extension hc (π := Jac.sub τ U hU) (σ := η') (Jac.smooth_iff.2 fun f =>
    (Jac.smooth_iff.1 sτ f.1).mono fun _ e => Subtype.ext e) (Jac.smooth_iff.2 fun f =>
    (eventually_all.2 fun s => Jac.smooth_iff.1 sη (f s)).mono fun _ e => funext e) (LinearMap.pi ev ∘ₗ U.subtype)
    ((injective_iff_map_eq_zero _).2 fun f z => Subtype.ext (inj _ f.2 (congrFun z))) (fun g f => funext fun s => eq s g f)
    (l := ℓ ∘ₗ U.subtype) fun u hu f => w u hu f.1
  refine ⟨fun s => L ∘ₗ LinearMap.single ℂ (fun _ => Y) s, fun s u hu y => ?_, fun x hx => (hL ⟨x, hx⟩).symm.trans ?_⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, ← wL u hu]; congr 1; funext s'
    by_cases e : s' = s <;> simp [η', e, LinearMap.compLeft]
  · simp only [LinearMap.comp_apply, ← map_sum, LinearMap.single_apply, Finset.univ_sum_single]; rfl
theorem slice (hc : Continuous χ) (D : PD k E) (h : p + k 0 = m) {𝒲 : Submodule ℂ (GG (k 0) v → ℂ)} {t : GG (k 0) v → ℂ}
    (H : ∀ ℓ, IsWhittakerFunctionalGL (D.rp 0) χ ℓ → ∀ y, (fun g => t g * ℓ (D.rp 0 g y)) ∈ 𝒲) {ℓ} (w : W2 χ (sg2 D h) ℓ) (φ) :
    (fun b => t b * ℓ (sg2 D h (1, b) φ)) ∈ 𝒲 := by
  obtain ⟨T, -, hT⟩ := cover_cosets (J := SymplecticTransfer.stab φ.1) φ.2.1 integralGLSubgroup_compact
  have e1 : ∀ b f x, (sg2 D h (1, b) f).1 x = D.rp 0 b (f.1 x) := fun b f x => by rw [sg2_app, mul_one, normDetPow_of_mem_integralGL _ (one_mem _), one_smul]
  obtain ⟨L, wL, hL⟩ := ext_fin hc (Jac.smooth_comp (smooth_twoBlockRepresentation D h) (MonoidHom.inr _ _) (continuous_const.prodMk continuous_id))
    (D.smooth_blockRepresentation 0)
    { carrier := {f | ∀ j ∈ SymplecticTransfer.stab φ.1, ∀ x, f.1 (x * j) = f.1 x}
      zero_mem' := by simp
      add_mem' := fun a b j c x => by simp [a j c, b j c]
      smul_mem' := fun c _ a j d x => by simp [a j d] }
    (fun b f a j c x => (e1 _ _ _).trans ((congrArg _ (a j c x)).trans (e1 _ _ _).symm))
    (fun s : T => LinearMap.proj s.1 ∘ₗ Submodule.subtype _) (fun s g x => e1 g x s) (fun f hf z => Subtype.ext (_root_.funext fun x => by
      obtain ⟨y, hy, κ, hκ, rfl⟩ := iwasawa_decomposition_Pb (k := fun j => k (j + 1)) x
      obtain ⟨s, hs, e⟩ := hT κ hκ
      have := hf _ e s
      rw [mul_inv_cancel_left] at this
      rw [f.2.2 y hy, this, show f.1 s = 0 from z ⟨s, hs⟩, map_zero]; rfl))
    (ℓ := ℓ) fun u hu f => (w 1 u UniT.one hu f).trans (by simp [superdiagonalSum_one])
  have : (fun b => t b * ℓ (sg2 D h (1, b) φ)) = ∑ s : T, fun b => t b * L s (D.rp 0 b (φ.1 s)) := by
    funext b
    rw [Finset.sum_apply, ← Finset.mul_sum, hL _ fun j c x => (e1 _ _ _).trans ((congrArg _ (congrFun c x)).trans (e1 _ _ _).symm)]
    simp only [← e1]; rfl
  rw [this]
  exact sum_mem fun s _ => H _ (wL s) _
theorem stage (hc : Continuous χ) (D : PD k E) (h : p + k 0 = m) :
    Wh (AutomorphicComparison.invariantSubrepresentation (BlockInducedSpace k E) rInv_IB) χ ⊆ Wh (AutomorphicComparison.invariantSubrepresentation (I2 m (sg2 D h)) I2_inv) χ := by
  rintro _ ⟨Λ, w, f, rfl⟩
  let T : BlockInducedSpace k E →ₗ[ℂ] I2 m (sg2 D h) :=
    { toFun := fun f => ⟨fun g => ⟨fun x => nd (k 0 / 2) x • f.1 (eb m (k 0) x * g), smooth_of_eventually_rightTranslate_eq (by
          filter_upwards [(show Continuous fun j : GG p v => g⁻¹ * eb m (k 0) j * g from (continuous_const.mul continuous_eb).mul
            continuous_const).continuousAt.eventually (show ∀ᶠ j in 𝓝 (g⁻¹ * eb m (k 0) (1 : GG p v) * g), rt j f.1 = f.1 by
              rw [map_one, mul_one, inv_mul_cancel]; exact f.2.1.mem_nhds (show rt 1 f.1 = f.1 by ext; simp [rt])), integralGLSubgroup_open.mem_nhds (one_mem _)] with j a b
          funext x
          have := congrFun a (eb m (k 0) x * g)
          simp only [rt, mul_assoc, mul_inv_cancel_left] at this
          simp only [rt, normDetPow_mul, normDetPow_of_mem_integralGL _ b, mul_one, map_mul, mul_assoc, this]), fun a b x => by
          simp only [tl, map_mul, normDetPow_mul, mul_assoc, f.2.2 _ (eb_mem_Pb_of_mem_Pb_shift h b), LinearMap.smul_apply, map_smul, smul_smul, mul_comm (nd _ a)]⟩,
        smooth_iff_exists_open_subgroup.2 ⟨SymplecticTransfer.stab f.1, f.2.1, fun j c => funext fun g => Subtype.ext (funext fun x => by
          simp only [rt, ← mul_assoc]; exact congrArg _ (congrFun c _))⟩, fun a b y g => Subtype.ext (funext fun x => by
          have e := uu_mul_eb_eq_eb_mul_uu_right (n := m) (o := k 0) (o' := 0) (by omega) (by omega) (x * a) (HMul.hMul y ((x * a)⁻¹).val)
          rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one] at e
          have t := D.tr 1 0 _ _ (HMul.hMul y ((x * a)⁻¹).val) (by simp [os]) (by simp [os]; omega)
          rw [show os k 1 = k 0 by simp [os]] at t
          rw [sg2_app]
          simp only [pe, ← mul_assoc, ← map_mul]
          rw [← eb_mul_eb_comm (by omega) (by omega) (by omega) b, mul_assoc (eb m 0 b), ← e, mul_assoc, mul_assoc, f.2.2 (eb m 0 b) (eb_os_mem_Pb 0 b),
            f.2.2 _ (mem_blockParabolicSubgroup_of_unitriangular (blockUnipotent_unitriangular (by omega) _)), t, map_smul, smul_smul, normDetPow_mul, mul_left_comm, ← normDetPow_add, neg_add_cancel,
            normDetPow_zero, mul_one]; rfl)⟩
      map_add' := fun a b => Subtype.ext (funext fun g => Subtype.ext (funext fun x => by simp))
      map_smul' := fun a b => Subtype.ext (funext fun g => Subtype.ext (funext fun x => by simp [smul_smul, mul_comm])) }
  have eq : ∀ g f, T (rInv_IB.rep g f) = I2_inv.rep g (T f) := fun g f =>
    Subtype.ext (funext fun y => Subtype.ext (funext fun x => congrArg (fun z => _ • f.1 z) (mul_assoc _ _ _)))
  obtain ⟨L, wL, hL⟩ := exists_isWhittakerFunctionalGL_extension hc smooth_IB smooth_twoBlockInduced T ((injective_iff_map_eq_zero _).2 fun f z => Subtype.ext (funext fun g => by
    simpa [T, nd] using congrFun (congrArg Subtype.val (congrFun (congrArg Subtype.val z) g)) 1)) eq (l := Λ) w
  exact ⟨L, wL, T f, funext fun g => (hL _).symm.trans (congrArg L (eq g f))⟩
theorem am (hc : Continuous ψ) (h1 : ψ ≠ 1) {ρ : AutomorphicComparison.Rp (GG n v)} (hs : Smooth ρ.π) (r : ℕ) : ∀ (k : ℕ → ℕ) (m : ℕ) (Y : Type)
    [AddCommGroup Y] [Module ℂ Y] (E : GG m v → Module.End ℂ Y) (D : PD k E) (𝒲 : ∀ i, Submodule ℂ (GG (k i) v → ℂ)) (A B : ℕ → ℂ[X]),
    m < n → os k (r + 1) = m → (∀ i ≤ r, 0 < k i) → (∀ i > r, k i = 0) → (∀ i ≤ r, FEl ψ (Wh ρ ψ) (𝒲 i : Set (GG (k i) v → ℂ)) 0 (n - k i - 1) (A i) (B i)) →
    (∀ i ≤ r, ∀ ℓ, IsWhittakerFunctionalGL (D.rp i) ψ⁻¹ ℓ → ∀ y,
      (fun g => nd (-(((m : ℂ) - os k (i + 1) - os k i) / 2)) g * ℓ (D.rp i g y)) ∈ 𝒲 i) →
    FEl ψ (Wh ρ ψ) (Wh (AutomorphicComparison.invariantSubrepresentation (BlockInducedSpace k E) rInv_IB) ψ⁻¹) 0 (n - m - 1) (∏ i ∈ Finset.range (r + 1), A i)
      (∏ i ∈ Finset.range (r + 1), B i) := by
  induction r with
  | zero =>
    intro k m Y _ _ E D 𝒲 A B hn hm k0 k1 fe H W hW
    obtain rfl : k 0 = m := by simpa [os] using hm
    rintro _ ⟨Λ, w, f, rfl⟩
    have P : ∀ g, g ∈ BlockParabolicSubgroup v (k 0) k := fun g => eb_zero_eq_self g ▸ eb_os_mem_Pb 0 g
    have eq : ∀ g (f : BlockInducedSpace k E), (rInv_IB.rep g f).1 1 = D.rp 0 g (f.1 1) := fun g f => by
      have := f.2.2 g (P g) 1
      rw [mul_one] at this
      show f.1 (1 * g) = E (eb _ 0 g) _
      rw [one_mul, this, eb_zero_eq_self]
    obtain ⟨L, wL, hL⟩ := exists_isWhittakerFunctionalGL_extension (cont_inv hc) smooth_IB (D.smooth_blockRepresentation 0) (LinearMap.proj 1 ∘ₗ Submodule.subtype _)
      ((injective_iff_map_eq_zero _).2 fun f z => Subtype.ext (funext fun g => by
        have := f.2.2 g (P g) 1
        rw [mul_one, show f.1 1 = 0 from z, map_zero] at this; exact this)) eq (l := Λ) w
    have := fe 0 le_rfl W hW _ (H 0 le_rfl L wL (f.1 1))
    simp only [hm, show os k 0 = 0 from rfl, Nat.cast_zero, sub_self, zero_div, neg_zero, normDetPow_zero, one_mul, ← eq] at this
    simp only [zero_add, Finset.prod_range_one]
    convert this using 3 <;> exact funext fun g => (hL _).symm
  | succ r ih =>
    intro k m Y _ _ E D 𝒲 A B hn hm k0 k1 fe H W hW W' hW'
    rw [os_succ_eq_add_shift] at hm
    set p := os (fun j => k (j + 1)) (r + 1) with hp
    obtain rfl : p + k 0 = m := by omega
    have p0 : 0 < p := by have := k0 (r + 1) le_rfl; rw [hp, blockOffset_succ]; omega
    have I := ih (fun j => k (j + 1)) p Y _ (D.tl rfl) (fun i => 𝒲 (i + 1)) (fun i => A (i + 1)) (fun i => B (i + 1)) (by omega) rfl
      (fun i h => k0 _ (by omega)) (fun i h => k1 _ (by omega)) (fun i h => fe _ (by omega)) fun i h ℓ w y => by
      have le : os (fun j => k (j + 1)) i + k (i + 1) ≤ p := blockOffset_succ (k := fun j => k (j + 1)) i ▸ os_le_os_of_le (by omega)
      have e : ∀ g, (D.tl rfl).rp i g = nd (k 0 / 2) g • D.rp (i + 1) g := fun g => by
        show nd _ _ • E _ = _ • E _
        rw [blockEmbed_blockEmbed (by omega) le, ← os_succ_eq_add_shift, nd_eq_of_det_eq (det_blockEmbed le g)]
      have := H (i + 1) (by omega) ℓ (fun u hu y => by simpa [e, nd, WhittakerFunctionals.IsUpperUnitriangular₄.det hu] using w u hu y) y
      simp only [e, LinearMap.smul_apply, map_smul, smul_eq_mul, ← mul_assoc, ← normDetPow_add]
      convert this using 4
      rw [os_succ_eq_add_shift (k := k) (i + 1), os_succ_eq_add_shift (k := k) i]; push_cast; ring
    rw [Finset.prod_range_succ' A, Finset.prod_range_succ' B]
    refine a2 hc h1 hs (smooth_twoBlockRepresentation D rfl) (by omega) p0 (k0 0 (by omega)) I (fe 0 (by omega)) (fun ℓ w φ b => ?_) (fun ℓ w φ a => ?_)
      W hW W' (stage (cont_inv hc) D rfl hW')
    · have e : ∀ a φ, nd (k 0 / 2) a • sg2 D rfl (a, 1) φ = rInv_IB.rep a φ := fun a φ => Subtype.ext (funext fun x => by
        show nd _ a • (sg2 D rfl (a, 1) φ).1 x = φ.1 (x * a)
        rw [sg2_app, smul_smul, ← normDetPow_add, add_neg_cancel, normDetPow_zero, one_smul, map_one]; rfl)
      refine ⟨ℓ, fun u hu φ => ?_, sg2 D rfl (1, b) φ, funext fun a => ?_⟩
      · have := w u 1 hu UniT.one φ
        refine (congrArg ℓ (e u φ).symm).trans ?_
        rw [map_smul, this]; simp [nd, WhittakerFunctionals.IsUpperUnitriangular₄.det hu, superdiagonalSum_one]; rfl
      · refine Eq.trans ?_ (congrArg ℓ (e a _))
        rw [map_smul, ← pi_mul, Prod.mk_mul_mk, one_mul, mul_one, smul_eq_mul]
    · have := slice (cont_inv hc) D rfl (H 0 (by omega)) w (sg2 D rfl (a, 1) φ)
      simp only [← pi_mul, Prod.mk_mul_mk, one_mul, mul_one] at this
      convert this using 4
      simp [os]
end LocalHarmonicAnalysis.RankinSelbergGammaFactors
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
open scoped Pointwise
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.RankinSelbergGammaFactors
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL MirabolicRankinSelberg E2 MeasureTheory.Measure
open AutomorphicComparison (Rp)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m t j d r : ℕ} {ψ : AddChar (Fv F v) Circle} {c : ℤ}
theorem vd_uu_eq_zero {o o' k k'} (X : Matrix (Fin k) (Fin k') (Fv F v)) : vd (uu n o o' X) = 0 := vd_eq_zero_of_norm_det_eq_one (by rw [det_blockUnipotent₂, norm_one])
def eV (v : Pl F) (m : ℕ) : (Fin m → Fv F v) ≃ₜ+ LocalRectangularArray v m 1 :=
  ⟨⟨⟨fun x a _ => x a, fun x a => x a 0, fun _ => rfl, fun x => funext fun a => funext fun b => by rw [Subsingleton.elim b 0]⟩,
    fun _ _ => rfl⟩, by fun_prop, by fun_prop⟩
theorem mem_box_iff_norm_le {k : ℤ} {x : LocalRectangularArray v m 1} : x ∈ MatrixNormBall v m 1 k ↔ ‖fun a => x a 0‖ ≤ qv v ^ k := by
  simp [MatrixNormBall, pi_norm_le_iff_of_nonneg (residueCard_zpow_pos k).le]
theorem eV_mp : MeasurePreserving (eV v m) (integralVectorHaar m v) (mM v m 1) :=
  map_box _ _ ((congrArg (integralVectorHaar m v) (Set.ext fun x => (mem_box_iff_norm_le (x := eV v m x)).trans (by rw [zpow_zero]; rfl))).trans vectorVolume_unitBall)
theorem int_c (f : LocalRectangularArray v m 1 → ℂ) : ∫ x, f x ∂mM v m 1 = ∫ x, f (fun a _ => x a) ∂integralVectorHaar m v :=
  (eV_mp.integral_comp (eV v m).toHomeomorph.measurableEmbedding f).symm
theorem ae_ne : ∀ᵐ x ∂mM v (m + 1) 1, x 0 0 ≠ 0 := by
  have c : IsClosed {x : LocalRectangularArray v (m + 1) 1 | x 0 0 = 0} := isClosed_eq (by fun_prop) continuous_const
  rw [ae_iff]; simp only [not_not]
  rw [← eV_mp.measure_preimage c.measurableSet.nullMeasurableSet, vectorVolume_eq_pi]
  exact pi_hyperplane _ 0 0
def ph1 (h : Cond ψ c) (m j : ℕ) : SchwartzBruhatSpace m v := ((qv v ^ (m * (-j : ℤ)) : ℝ) : ℂ) • h.mul (fun x => -(x ⬝ᵥ e1 m v)) (by fun_prop) (ind m v (c + j))
theorem ballFourierTransform_apply (h : Cond ψ c) (x) : (ph1 h m j).1 x = (qv v ^ (m * (-j : ℤ)) : ℝ) * (ψ (-(x ⬝ᵥ e1 m v)) * (ind m v (c + j)).1 x) := rfl
theorem fourier_ballFourierTransform (h : Cond ψ c) (y) : (h.W (ph1 h m j)).1 y = (qv v ^ (m * c) : ℝ) * (bl (e1 m v) (-j)).1 y := by
  have := congrArg (fun Φ => Φ.1 (y - e1 m v)) (h.W_ind (n := m) (c + j))
  simp only [Cond.W_apply, sub_add_cancel_left] at this
  simp only [Cond.W_apply, ballFourierTransform_apply, mul_assoc, integral_const_mul]
  rw [show (fun x => (ψ (-(x ⬝ᵥ e1 m v)) : ℂ) * ((ind m v (c + j)).1 x * ψ (x ⬝ᵥ y))) = _ from funext fun x => by
    rw [mul_left_comm, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, neg_add_eq_sub, ← dotProduct_sub], this]
  rw [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, ← zpow_add₀ (residueCard_ne_zero₄ v), show (m : ℤ) * -j + m * (c + j) = m * c by ring]; rfl
theorem integral_ballIndicator_mul_character (h : Cond ψ c) (ξ) : ∫ x, (bl (e1 m v) (-j)).1 x * ψ⁻¹ (ξ ⬝ᵥ x) ∂integralVectorHaar m v = (ph1 h m j).1 ξ := by
  have := congrArg (fun Φ => Φ.1 (-ξ)) (h.W_ind (n := m) (-j))
  simp only [Cond.W_apply, sub_neg_eq_add] at this
  rw [← integral_add_right_eq_self _ (e1 m v), ballFourierTransform_apply, mul_left_comm, show (fun x => (bl (e1 m v) (-j)).1 (x + e1 m v) *
    (ψ⁻¹ (ξ ⬝ᵥ (x + e1 m v)) : ℂ)) = fun x => ψ (-(ξ ⬝ᵥ e1 m v)) * ((ind m v (-j)).1 x * ψ (x ⬝ᵥ -ξ)) from funext fun x => by
      rw [mul_left_comm, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, AddChar.inv_apply, dotProduct_add, dotProduct_neg,
        dotProduct_comm x, neg_add, add_comm (-_), ballIndicator_apply, add_sub_cancel_right]; rfl, integral_const_mul, this]
  simp [ind]
def DualSideFourierFunction (ψ : AddChar (Fv F v) Circle) (Φ : GG (r + 1) v → ℂ) (g : GG (r + 1) v) : ℂ :=
  ∫ ξ, ψ⁻¹ (ξ (Fin.last r)) * Φ (gx ξ * g) ∂integralVectorHaar (r + 1) v
theorem z0_int (hj : 0 < j) {y : LocalRectangularArray v t 1} (h : y - (fun a _ => e1 t v a) ∈ MatrixNormBall v t 1 (-j)) : uu (t + 1) 0 t (of y) ∈ IntegralGLSubgroup v _ :=
  mem_integralGL_iff_norm_det.2 ⟨fun a b => by
    rw [blockUnipotent_val₂ (by omega), Matrix.add_apply, ← bm, placedBlock_apply]
    refine norm_add_le_of_le_local (IsIntegralMatrix₃.one a b) ?_
    split_ifs with e
    · have := norm_add_le_of_le_local ((h ⟨_, e.1.2⟩ ⟨_, e.2.2⟩).trans ((residueCard_zpow_mono (by omega)).trans_eq (zpow_zero _)))
        (show ‖e1 t v ⟨_, e.1.2⟩‖ ≤ 1 by rw [e1]; split_ifs <;> simp)
      simpa using this
    · simp, by rw [det_blockUnipotent₂, norm_one]⟩
variable {σ : Rp (GG t v)} {ℓ : σ.Y →ₗ[ℂ] ℂ} {y : σ.Y} {f : GG (t + 1) v → σ.Y} {𝒲 : GG (t + 1) v → ℂ}
structure CF (ψ : AddChar (Fv F v) Circle) (j : ℕ) (σ : Rp (GG t v)) (ℓ : σ.Y →ₗ[ℂ] ℂ) (y : σ.Y) (f : GG (t + 1) v → σ.Y)
    (𝒲 : GG (t + 1) v → ℂ) : Prop where
  j0 : 0 < j
  w : IsWhittakerFunctionalGL σ.π ψ ℓ
  hf : ∀ (a : GG t v) (b : GG 1 v) x (z : LocalRectangularArray v t 1), ℓ (f (pe _ a b x * om _ _ t * uu _ 0 t (of z))) =
    (bl (e1 t v) (-j)).1 (fun a => z a 0) * (nd (-(1 / 2)) a * nd (t / 2) b * ℓ (σ.π a y))
  s : ∀ g k, (∀ k' ≠ k, JacquetHeightIntegral (p := t) (q := 1) rfl ψ (fun x => ℓ (f x)) k' g = 0) → 𝒲 g = JacquetHeightIntegral (p := t) (q := 1) rfl ψ (fun x => ℓ (f x)) k g
theorem CF.ji (C : CF ψ j σ ℓ y f 𝒲) {g} {x : LocalRectangularArray v t 1} {a : GG t v} {b : GG 1 v} {X : Matrix (Fin 1) (Fin t) (Fv F v)} {z : LocalRectangularArray v t 1}
    (e : uu (t + 1) 0 t (of x) * g = eb _ 0 a * eb _ t b * uu _ t 0 X * uu _ 0 t (of z)) (k) :
    JacquetHeightIntegrand (p := t) (q := 1) rfl ψ (fun x => ℓ (f x)) k g x = if vd b = k then ψ⁻¹ (supA (uu (t + 1) 0 t (of x)).val) *
      ((bl (e1 t v) (-j)).1 (fun a => z a 0) * (nd (-(1 / 2)) a * nd (t / 2) b * ℓ (σ.π a y))) else 0 := by
  rw [JacquetHeightIntegrand, mul_assoc (om _ _ t), e, ← mul_assoc (om _ _ t), om_mul_eq_pe_mul_om rfl, C.hf]
  by_cases h : z - (fun a _ => e1 t v a) ∈ MatrixNormBall v t 1 (-j)
  · rw [mul_assoc (pe _ _ _ _), ht_eq rfl _ _ _ (mul_mem (show om _ _ t ∈ _ from permGL_mem _) (z0_int C.j0 h))]
  · rw [show (bl (e1 t v) (-j)).1 (fun a => z a 0) = 0 from if_neg fun c => h (mem_box_iff_norm_le.2 c)]; simp
theorem CF.prim {σ : Rp (GG (t + 1) v)} {ℓ y f 𝒲} (C : CF ψ j σ ℓ y f 𝒲) (h : Cond ψ c) (H) :
    𝒲 (eb _ 0 H) = nd (1 / 2) H * ℓ (σ.π H y) * (ph1 h (t + 1) j).1 (eA _ _ ᵥ* H.val) := by
  have k := fun (x : LocalRectangularArray v (t + 1) 1) => C.ji (g := eb _ 0 H) (x := x) (a := H) (b := 1) (X := 0) (z := of.symm (HMul.hMul (H⁻¹).val (of x))) (by
    rw [map_one, blockUnipotent_zero₃, mul_one, mul_one, eb_mul_uu_eq_uu_mul_left (by omega) (by omega)]
    exact congrArg (uu _ _ _ · * _) (mv_eq.1 rfl))
  rw [C.s _ 0 fun k' e => by simp only [JacquetHeightIntegral, k, valuationDet_one, if_neg e.symm, integral_zero]]
  simp only [JacquetHeightIntegral, k, valuationDet_one, if_true, superdiagonalSum_blockUnipotent (show 0 + (t + 1) ≤ t + 1 by omega),
    dif_pos (show (0 < t + 1 ∧ 0 < 1) ∧ 0 + (t + 1) = t + 1 ∧ t + 1 < t + 1 + 1 by omega)]
  have := int_left' (m := 1) H fun x => (ψ⁻¹ (x (Fin.last t) 0) : ℂ) * ((bl (e1 _ v) (-j)).1 (fun a => HMul.hMul (H⁻¹).val x a 0) *
    (nd (-(1 / 2)) H * nd ((t + 1 : ℕ) / 2) (1 : GG 1 v) * ℓ (σ.π H y)))
  simp only [mv_eq.2 rfl] at this
  refine (mul_left_cancel₀ (normDetPow_ne_zero (-(1 : ℕ)) H) (this.symm.trans ?_))
  rw [int_c, ← integral_ballIndicator_mul_character h, ← integral_const_mul, ← integral_const_mul]
  congr 1; funext x
  rw [show HMul.hMul H.val (of fun a (_ : Fin 1) => x a) (Fin.last t) 0 = (eA _ _ ᵥ* H.val) ⬝ᵥ x by
    simp only [dotProduct, MirabolicRankinSelberg.lastBasisVector_vecMul₂, mul_apply, of_apply], normDetPow_of_mem_integralGL _ (one_mem _), show -(1 / 2 : ℂ) = -(1 : ℕ) + 1 / 2 by norm_num, normDetPow_add]
  simp only [of_apply]; ring
theorem CF.dual {σ : Rp (GG (d + (r + 1)) v)} {ℓ y f 𝒲} (C : CF ψ j σ ℓ y f 𝒲) (h : Cond ψ c) (hj : -c ≤ j)
    (s : ∀ γ, WhittakerBallTestFunction (r + 1) (Wf σ.π ℓ y) j γ ≠ 0 → vd γ = 0) (g) : 𝒲 (om _ _ (r + 1) * eb _ 0 g) =
      (qv v ^ (d * (-j : ℤ)) : ℝ) * nd ((d + (r + 1) : ℕ) / 2 - d) g * DualSideFourierFunction ψ (WhittakerBallTestFunction (r + 1) (Wf σ.π ℓ y) j) g := by
  have k : ∀ k, JacquetHeightIntegral (p := d + (r + 1)) (q := 1) rfl ψ (fun x => ℓ (f x)) k (om _ _ (r + 1) * eb _ 0 g) = if vd g = k then
      (∫ η, (ind d v (vd g - j)).1 η ∂integralVectorHaar d v) * (nd ((d + (r + 1) : ℕ) / 2) g * DualSideFourierFunction ψ (WhittakerBallTestFunction (r + 1) (Wf σ.π ℓ y) j) g) else 0 := fun k => by
    rw [JacquetHeightIntegral, (int_R _).1, integral_congr_ae (g := fun x : LocalRectangularArray v d 1 × LocalRectangularArray v (r + 1) 1 => (if vd g = k then (ind d v (vd g - j)).1 (fun a => x.1 a 0) else 0) *
      (nd ((d + (r + 1) : ℕ) / 2) g * (ψ⁻¹ (x.2 (Fin.last r) 0) * WhittakerBallTestFunction (r + 1) (Wf σ.π ℓ y) j (gx (fun a => x.2 a 0) * g))))
      ((quasiMeasurePreserving_snd.ae ae_ne).mono fun x hx => ?_), integral_prod_mul (fun x : LocalRectangularArray v d 1 => if vd g = k then
        (ind d v (vd g - j)).1 (fun a => x a 0) else 0) fun x : LocalRectangularArray v (r + 1) 1 => nd ((d + (r + 1) : ℕ) / 2) g * (ψ⁻¹ (x (Fin.last r) 0) *
          WhittakerBallTestFunction (r + 1) (Wf σ.π ℓ y) j (gx (fun a => x a 0) * g)), int_c, int_c, integral_const_mul]
    · split_ifs <;> simp [DualSideFourierFunction]
    obtain ⟨η, ξ⟩ := x
    obtain ⟨b, X, z, e, ez⟩ := shiftPermutation_cell_decomposition (fun a => η a 0) (fun a => ξ a 0) hx g
    set γ := gx (fun a => ξ a 0) * g with hγ
    have ec : cl (Fin.append (fun a => η a 0) fun a => ξ a 0) = of (Fin.append η ξ) := Matrix.ext fun a b => by
      refine Fin.addCases (fun a => ?_) (fun a => ?_) a <;> simp [cl, Subsingleton.elim b 0]
    rw [ec] at e
    simp only [C.ji e]
    rw [superdiagonalSum_blockUnipotent (by omega), dif_pos (by omega), show of (Fin.append η ξ) ⟨d + (r + 1) - 1, _⟩ ⟨0, _⟩ = ξ (Fin.last r) 0 from
      congrFun (Fin.append_right η ξ (Fin.last r)) 0, pi_mul, C.w _ (blockUnipotent_unitriangular (by omega) _)]
    have B : (bl (e1 _ v) (-j)).1 (fun a => z a 0) = (bl (e1 _ v) (-j)).1 ((γ⁻¹).val *ᵥ e1 _ v) *
        (ind d v (-j)).1 ((ξ 0 0)⁻¹ • fun a => η a 0) := by
      have : ‖(fun a => z a 0) - e1 _ v‖ ≤ qv v ^ (-j : ℤ) ↔ ‖(γ⁻¹).val *ᵥ e1 _ v - e1 _ v‖ ≤ qv v ^ (-j : ℤ) ∧
          ‖(ξ 0 0)⁻¹ • fun a => η a 0‖ ≤ qv v ^ (-j : ℤ) := by
        simp only [pi_norm_le_iff_of_nonneg (residueCard_zpow_pos _).le, Pi.sub_apply, ez]
        refine ⟨fun a => ⟨fun i => ?_, fun i => ?_⟩, fun a i => ?_⟩
        · simpa [e1, i.2] using a ⟨i, by omega⟩
        · simpa [e1, show ¬ r + 1 + i.val ≤ r by omega] using a ⟨r + 1 + i, by omega⟩
        · split_ifs with l
          · exact a.1 ⟨i, l⟩
          · simpa [e1, show i.val ≠ 0 by omega] using a.2 ⟨i - (r + 1), by omega⟩
      simp only [ballIndicator_apply, ind, this, ite_and]; split_ifs <;> simp
    by_cases T : WhittakerBallTestFunction (r + 1) (Wf σ.π ℓ y) j γ = 0
    · rw [T]; rw [WhittakerBallTestFunction, Wf] at T; rw [B]; rcases mul_eq_zero.1 T with T | T <;> simp only [T, mul_zero, zero_mul, ite_self]
    have v0 := s γ T
    have va : vd (uu (d + (r + 1)) 0 d (cl ((ξ 0 0)⁻¹ • fun a => η a 0)) * (om _ _ (r + 1) * eb _ 0 γ)) = 0 := by
      rw [valuationDet_mul, valuationDet_mul, vd_eq_zero_of_uniT (blockUnipotent_unitriangular (by omega) _), valuationDet_eq_zero_of_integral (show om _ _ _ ∈ _ from permGL_mem _), vd_eq_of_det_eq (det_blockEmbed (by omega) γ), v0]; rfl
    have vb : vd b = vd g := by
      have := congrArg vd e
      simp only [valuationDet_mul _ (uu _ _ _ _), valuationDet_mul (eb _ _ _), valuationDet_mul (uu _ 0 (d + (r + 1)) _), valuationDet_mul (om _ (d + (r + 1) + 1) _),
        vd_uu_eq_zero, valuationDet_eq_zero_of_integral (show om _ (d + (r + 1) + 1) _ ∈ _ from permGL_mem _)] at this
      rw [vd_eq_of_det_eq (det_blockEmbed (by omega) _), vd_eq_of_det_eq (det_blockEmbed (by omega) _), vd_eq_of_det_eq (det_blockEmbed (by omega) b), va] at this
      omega
    have vx : ‖ξ 0 0‖ = qv v ^ vd g := by
      rw [hγ, gx, valuationDet_mul, valuationDet_mul, valuationDet_eq_zero_of_integral (show om _ _ _ ∈ _ from permGL_mem _)] at v0
      have := norm_det_eq_zpow_neg_detValuation (cG 0 fun a => ξ a 0)
      rwa [cG_val (x := fun a => ξ a 0) hx, cM_det, show -vd (cG 0 fun a => ξ a 0) = vd g by omega] at this
    have I : (ind d v (-j)).1 ((ξ 0 0)⁻¹ • fun a => η a 0) = (ind d v (vd g - j)).1 fun a => η a 0 := if_congr (by
      rw [norm_smul, norm_inv, vx, inv_mul_le_iff₀ (residueCard_zpow_pos _), ← zpow_add₀ (residueCard_ne_zero₄ v), sub_eq_add_neg]) rfl rfl
    have n1 : ∀ {k} (x : GG k v) (w : ℂ), nd w x = ((qv v ^ (-vd x) : ℝ) : ℂ) ^ w := fun x w => by rw [nd, norm_det_eq_zpow_neg_detValuation]
    rw [n1 b, vb, ← n1 g, n1 (_ * _), va, B, WhittakerBallTestFunction, Wf]
    by_cases u : ‖(ξ 0 0)⁻¹ • fun a => η a 0‖ ≤ qv v ^ (-j : ℤ)
    · rw [← I, h.1 (supA _) (by
        rw [superdiagonalSum_blockUnipotent (by omega)]; split_ifs
        · exact ((norm_le_pi_norm _ _).trans u).trans (residueCard_zpow_mono (by omega))
        · exact norm_zero.le.trans (residueCard_zpow_pos _).le)]
      rw [← hγ, Complex.ofReal_eq_one.2 (by simp), Complex.one_cpow, Circle.coe_one]
      split_ifs <;> ring
    · rw [← I, show (ind d v (-j)).1 _ = 0 from if_neg u]; simp
  rw [C.s _ (vd g) fun k' e => by rw [k, if_neg e.symm], k, if_pos rfl, show ∫ η, (ind d v (vd g - j)).1 η ∂integralVectorHaar d v = _ from J_ind _,
    sub_eq_add_neg _ (d : ℂ), normDetPow_add, show nd (-(d : ℂ)) g = (qv v ^ (d * vd g) : ℝ) by
      rw [nd, norm_det_eq_zpow_neg_detValuation, Complex.cpow_neg, Complex.cpow_natCast, mul_comm, _root_.zpow_mul]; simp,
    show (d : ℤ) * (vd g - j) = d * -j + d * vd g by ring, zpow_add₀ (residueCard_ne_zero₄ v)]
  push_cast; ring
theorem CF.dual' (C : CF ψ j σ ℓ y f 𝒲) (e : d + (r + 1) = t) (h : Cond ψ c) (hj : -c ≤ j)
    (s : ∀ γ, WhittakerBallTestFunction (r + 1) (Wf σ.π ℓ y) j γ ≠ 0 → vd γ = 0) (g) : 𝒲 (om _ _ (r + 1) * eb _ 0 g) =
      (qv v ^ (d * (-j : ℤ)) : ℝ) * nd (t / 2 - d) g * DualSideFourierFunction ψ (WhittakerBallTestFunction (r + 1) (Wf σ.π ℓ y) j) g := by
  subst e; exact C.dual h hj s g
end LocalHarmonicAnalysis.RankinSelbergGammaFactors
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.RankinSelbergGammaFactors.X
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL MirabolicRankinSelberg E2
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {t t' r k : ℕ} {ψ χ : AddChar (Fv F v) Circle} {c : ℤ}
  {V V' U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] [AddCommGroup U] [Module ℂ U]
  {ρ : Representation ℂ (GG t v) V} {ρ' : Representation ℂ (GG t' v) V'} {τ : Representation ℂ (GG r v) U}
  {Λ : V →ₗ[ℂ] ℂ} {Λ' : V' →ₗ[ℂ] ℂ} {L : U →ₗ[ℂ] ℂ}
def T3 (f f' w : GG k v → ℂ) : Prop := f = f' ∧ (∀ g, f g ≠ 0 → ‖g.val.det‖ = 1) ∧ Gd fun g => f g * w g
theorem ballIndicator_cutoff_whittaker_triple (hs : Smooth ρ) (hs' : Smooth ρ') (hτ : Smooth τ) (w : IsWhittakerFunctionalGL ρ χ Λ) (w' : IsWhittakerFunctionalGL ρ' χ Λ') (wτ : IsWhittakerFunctionalGL τ χ⁻¹ L)
    (h : k + 1 ≤ t) (h' : k + 1 ≤ t') (hr : k + 1 ≤ r) {z z' y}
    (T : T3 (fun g : GG k v => Wf ρ Λ z (emb (Nat.le_of_succ_le h) g)) (fun g => Wf ρ' Λ' z' (emb (Nat.le_of_succ_le h') g))
      fun g => Wf τ L y (emb (Nat.le_of_succ_le hr) g)) : ∀ᶠ j : ℕ in atTop,
    T3 (fun g : GG (k + 1) v => (bl (eA _ _) (-j)).1 (eA _ _ ᵥ* g.val) * Wf ρ Λ z (emb h g))
      (fun g => (bl (eA _ _) (-j)).1 (eA _ _ ᵥ* g.val) * Wf ρ' Λ' z' (emb h' g)) fun g => Wf τ L y (emb hr g) := by
  filter_upwards [eventually_isCommonLevel (Jac.smooth_comp hs _ (emb_cont h)) (Jac.smooth_comp hs' _ (emb_cont h')) z z',
    eventually_isCommonLevel (Jac.smooth_comp hs _ (emb_cont h)) (Jac.smooth_comp hτ _ (emb_cont hr)) z y] with j s s'
  have key : ∀ g : GG (k + 1) v, ‖eA _ _ ᵥ* g.val - eA _ _‖ ≤ qv v ^ (-(j : ℤ)) → ∃ (g' : GG k v) (a : Circle),
      ‖g.val.det‖ = ‖g'.val.det‖ ∧ Wf ρ Λ z (emb h g) = a * Wf ρ Λ z (emb (Nat.le_of_succ_le h) g') ∧
        Wf ρ' Λ' z' (emb h' g) = a * Wf ρ' Λ' z' (emb (Nat.le_of_succ_le h') g') := fun g q => by
    obtain ⟨κ, k1, k2⟩ := trK s.1 q
    obtain ⟨g', u, e⟩ := mirabolic_decomposition₂ (p := g * κ⁻¹) (by
      rw [Units.val_mul, ← vecMul_vecMul, ← k2, vecMul_vecMul, ← Units.val_mul]; simp)
    rw [mul_inv_eq_iff_eq_mul] at e
    have s1 : ρ (emb h κ) z = z := (s.2 κ k1).1
    have s2 : ρ' (emb h' κ) z' = z' := (s.2 κ k1).2
    refine ⟨g', χ (u ⬝ᵥ eA k _), ?_, ?_, ?_⟩
    · simp only [e, Units.val_mul, det_mul, norm_mul, emb_det, (uniT_xk _ _).det, norm_det_integralGLSubgroup (principalCongruenceSubgroupGL_le₄ _ k1), norm_one,
        one_mul, mul_one]
    · simp only [e, Wf, map_mul, Module.End.mul_apply, s1, emb_emb, emb_xk']; rw [w _ (uniT_xk _ _), supA_xk_eq_dotProduct]
    · simp only [e, Wf, map_mul, Module.End.mul_apply, s2, emb_emb, emb_xk']; rw [w' _ (uniT_xk _ _), supA_xk_eq_dotProduct]
  refine ⟨funext fun g => ?_, fun g z => ?_, by simpa only [mul_assoc, Wf] using isUnitDetIndicator_succ h hr w wτ s' T.2.2⟩
  · by_cases q : ‖eA _ _ ᵥ* g.val - eA _ _‖ ≤ qv v ^ (-(j : ℤ))
    · obtain ⟨g', a, -, b, c⟩ := key g q
      rw [b, c, congrFun T.1 g']
    · rw [ballIndicator_apply, if_neg q, zero_mul, zero_mul]
  · obtain ⟨g', a, p, b, -⟩ := key g (norm_sub_le_of_bl_ne_zero (left_ne_zero_of_mul z))
    exact p.trans (T.2.1 g' (right_ne_zero_of_mul ((right_ne_zero_of_mul z) ∘ b.trans)))
theorem kirillov_exists_whittaker_restrict_triple (hc : Cond χ c) (hs : Smooth ρ) (hs' : Smooth ρ') (hτ : Smooth τ) (w : IsWhittakerFunctionalGL ρ χ Λ) (w' : IsWhittakerFunctionalGL ρ' χ Λ') (wτ : IsWhittakerFunctionalGL τ χ⁻¹ L)
    {z1 z1' y} (e : Λ z1 = 1) (e' : Λ' z1' = 1) (eτ : L y = 1) (k : ℕ) : ∀ (h : k < t) (h' : k < t') (hr : k ≤ r), ∃ z z',
      T3 (fun g : GG k v => Wf ρ Λ z (emb h.le g)) (fun g => Wf ρ' Λ' z' (emb h'.le g)) fun g => Wf τ L y (emb hr g) := by
  induction k with
  | zero =>
    have o : ∀ g : GG 0 v, g = 1 := fun g => Units.ext (Subsingleton.elim _ _)
    exact fun h h' hr => ⟨z1, z1', funext fun g => by simp [o g, Wf, e, e'], by simp, by simp [Wf, e, eτ],
      fun g => .inr ⟨by rw [o g]; simp [Wf, e, eτ], by simp⟩⟩
  | succ k ih =>
    intro h h' hr
    obtain ⟨z, z', T⟩ := ih h.le h'.le (Nat.le_of_succ_le hr)
    obtain ⟨j, T⟩ := (ballIndicator_cutoff_whittaker_triple hs hs' hτ w w' wτ h.le h'.le hr T).exists
    have key : ∀ {n} {V : Type} [AddCommGroup V] [Module ℂ V] {Λ : V →ₗ[ℂ] ℂ} {ρ : Representation ℂ (GG n v) V} (hs : Smooth ρ)
        (hn : k + 1 < n), IsWhittakerFunctionalGL ρ χ Λ → ∀ y, (fun g => Wf ρ Λ ((XD_xk_of_smooth hn hs).act hc y (bl (eA _ _) (-j))) (emb hn.le g)) =
          fun g => (bl (eA _ _) (-j)).1 (eA _ _ ᵥ* g.val) * Wf ρ Λ y (emb hn.le g) := fun {n V _ _ Λ ρ} hs hn w y => funext fun g =>
      (XD_xk_of_smooth hn hs).functional_act_eq_apply_mul hc y _ (Λ ∘ₗ ρ (emb hn.le g)) _ fun u _ => by
        rw [LinearMap.comp_apply, ← pi_mul, embed_mul_columnUnipotent, pi_mul, w _ (uniT_xk _ _), supA_xk_eq_dotProduct, dotProduct_comm,
          dotProduct_mulVec, dotProduct_comm]; rfl
    exact ⟨_, _, by rw [key hs h w, key hs' h' w']; exact T⟩
theorem whittakerBallTestFunction_eq {σ : Rp (GG t v)} {Λ} (h : r + 1 ≤ t) (z) : ∃ y, ∀ j : ℕ, WhittakerBallTestFunction (r + 1) (Wf σ.π Λ y) j = fun γ =>
    (bl (eA _ _) (-j)).1 (eA _ _ ᵥ* (starGL γ).val) * Wf (tρ σ.π) (tΛ σ.π Λ) z (emb h (starGL γ)) := by
  refine ⟨σ.π (partialLongWeylElement₂ t (r + 1) v * emb h (Jn _ _)) z, fun j => funext fun γ => ?_⟩
  rw [WhittakerBallTestFunction, mul_comm, ← tilde_Wf, tilde_eq_antidiagonal_mul_inverseTranspose, Wf, Wf, ← pi_mul, inverseTranspose_embed, starGL_eq, inverseTranspose_mul₃, inverseTranspose_mul₃, WhittakerTypeLFactors.inverseTranspose_antidiagonal_eq_self, map_mul (emb h),
    map_mul (emb h), ← mul_assoc (Jn _ _), ← mul_assoc (Jn _ _), J_emb h, mul_assoc (om _ _ _) (partialLongWeylElement₂ _ _ _), w_emb, ← emb_eq_eb_zero h]
  congr 1
  · have e : eA (r + 1) _ ᵥ* (Jn (r + 1) (Fv F v)).val = e1 (r + 1) v := funext fun i => by
      rw [MirabolicRankinSelberg.lastBasisVector_vecMul₂, Jn_val, Fin.rev_last]; exact if_congr Fin.ext_iff rfl rfl
    rw [ballIndicator_apply, ballIndicator_apply, Units.val_mul, Units.val_mul, ← vecMul_vecMul, ← vecMul_vecMul, e,
      show e1 (r + 1) v ᵥ* (invTranspose γ).val = (γ⁻¹).val *ᵥ e1 (r + 1) v from vecMul_transpose _ _,
      ← norm_vecMul_K Jn_mem_integralGL (_ - eA _ _), sub_vecMul, e, vecMul_vecMul, ← Units.val_mul, Jn_mul_self_eq_one]; simp
  · simp only [mul_assoc]; rw [← mul_assoc (partialLongWeylElement₂ _ _ _), w_emb, mul_assoc, w_emb]; rfl
theorem tf (hc : Continuous ψ) (h1 : ψ ≠ 1) {σ : Rp (GG t v)} {σ' : Rp (GG t' v)} {τ : Rp (GG r v)} (g : IsIrreducibleGeneric ψ σ) (g' : IsIrreducibleGeneric ψ σ')
    (gτ : IsIrreducibleGeneric ψ τ) (h : r ≤ t) (h' : r ≤ t') : ∃ W ∈ Wh σ ψ, ∃ W' ∈ Wh σ' ψ, ∃ W0 ∈ Wh τ ψ⁻¹, ∀ᶠ j : ℕ in atTop,
      WhittakerBallTestFunction r W j = WhittakerBallTestFunction r W' j ∧ (∀ γ, WhittakerBallTestFunction r W j γ ≠ 0 → vd γ = 0) ∧ Zs (fun γ => WhittakerBallTestFunction r W j γ * W0 γ) 0 ≠ 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero gτ.1.ne'
  obtain ⟨Λ, S⟩ := isOfWhittakerType_of_irreducibleGeneric hc h1 g
  obtain ⟨Λ', S'⟩ := isOfWhittakerType_of_irreducibleGeneric hc h1 g'
  obtain ⟨L, T⟩ := (isOfWhittakerType_of_irreducibleGeneric hc h1 gτ).flip
  obtain ⟨c, cd⟩ := exists_conductor ψ⁻¹ S.tilde_whittakerType.c S.tilde_whittakerType.c1
  obtain ⟨z1, e⟩ := S.tilde_whittakerType.one
  obtain ⟨z1', e'⟩ := S'.tilde_whittakerType.one
  obtain ⟨y, eτ⟩ := T.tilde_whittakerType.one
  obtain ⟨z, z', K⟩ := kirillov_exists_whittaker_restrict_triple cd S.tilde_whittakerType.s S'.tilde_whittakerType.s T.tilde_whittakerType.s S.tilde_whittakerType.w S'.tilde_whittakerType.w T.tilde_whittakerType.w e e' eτ r h h' r.le_succ
  obtain ⟨y1, p⟩ := whittakerBallTestFunction_eq (Λ := Λ) h z
  obtain ⟨y1', p'⟩ := whittakerBallTestFunction_eq (Λ := Λ') h' z'
  refine ⟨_, S.wh.2 ⟨y1, rfl⟩, _, S'.wh.2 ⟨y1', rfl⟩, _, T.wh.2 ⟨τ.π (Jn _ _) y, rfl⟩, ?_⟩
  filter_upwards [ballIndicator_cutoff_whittaker_triple S.tilde_whittakerType.s S'.tilde_whittakerType.s T.tilde_whittakerType.s S.tilde_whittakerType.w S'.tilde_whittakerType.w T.tilde_whittakerType.w h h' le_rfl K] with j ⟨a, b, G⟩
  have vs : ∀ γ : GG (r + 1) v, vd (starGL γ) = -vd γ := fun γ => by
    rw [starGL_eq, valuationDet_mul, valuationDet_eq_zero_of_integral Jn_mem_integralGL, add_zero, vd_Jn_mul_invT]
  refine ⟨by rw [p, p']; exact funext fun γ => congrFun a _, fun γ z => by
    rw [p] at z; have := vd_eq_zero_of_norm_det_eq_one (b _ z); rw [vs] at this; omega, ?_⟩
  simp only [emb_self] at G
  set f : GG (r + 1) v → ℂ := fun g => (bl (eA _ _) (-j)).1 (eA _ _ ᵥ* g.val) * Wf (tρ σ.π) (tΛ σ.π Λ) z (emb h g) *
    Wf (tρ τ.π) (tΛ τ.π L) y g
  have cv : Cv f := by
    obtain ⟨c', _, _, -, a'⟩ := T.tilde_whittakerType.gauge y
    obtain ⟨l, hl⟩ := exists_bound_support_SB (bl (eA (r + 1) (Fv F v)) (-j))
    refine ⟨(((bl _ _).2.1.continuous.comp (continuous_const.matrix_vecMul Units.continuous_val)).mul
      ((S.tilde_whittakerType.cont z).comp (emb_cont h))).mul (T.tilde_whittakerType.cont y), fun u hu g => ?_, c' * r + l.toNat, 1, 1, le_rfl,
      fun μ k hk => ⟨fun z i => ?_, ?_⟩⟩
    · simp only [f, map_mul, S.tilde_whittakerType.uni (emb_uni _ hu), T.tilde_whittakerType.uni hu, emb_sup, Units.val_mul, ← vecMul_vecMul, SymplecticTransfer.lastBasisVector_vecMul hu,
        inv_inv]
      linear_combination ((bl (eA (r + 1) (Fv F v)) (-j)).1 (eA _ _ ᵥ* g.val) * Wf (tρ σ.π) (tΛ σ.π Λ) z (emb h g) *
        Wf (tρ τ.π) (tΛ τ.π L) y g) * inv_mul_val (ψ := ψ) (supA u.val)
    · have := chain ((a' _ _ hk).1 (right_ne_zero_of_mul z)) (r - i) i (Fin.last r) (by have := i.2; simp; omega)
      have l1 : c' * (r - i) ≤ c' * r := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have l2 := not_lt.1 fun e => left_ne_zero_of_mul (left_ne_zero_of_mul z) (hl _ e)
      rw [Units.val_mul, ← vecMul_vecMul, norm_vecMul_K hk] at l2
      have l3 := (norm_le_pi_norm _ (Fin.last r)).trans l2
      rw [MirabolicRankinSelberg.lastBasisVector_vecMul₂, tμ, diagonalGL_val, diagonal_apply_eq, norm_unif_zpow, zpow_le_zpow_iff_right₀ (one_lt_residueCard₇ v)] at l3
      simp only [← Nat.cast_mul] at this
      omega
    · rcases G.2 (tμ _ v μ * k) with e | e
      · simp [e]
      · simp [e.1]
  obtain ⟨A, A0, hA⟩ := exists_Zt_eventually_const cv G 0
  obtain ⟨s, s1, s2⟩ := (hA.and (cv.rt 0)).exists
  have : (fun γ => WhittakerBallTestFunction (r + 1) (Wf σ.π Λ y1) j γ * Wf τ.π L (τ.π (Jn _ _) y) γ) = fun γ => f (starGL γ) := funext fun γ => by
    rw [p]; simp only [f]; congr 1
    rw [← tilde_Wf, tilde_eq_antidiagonal_mul_inverseTranspose, Ja.antidiagonal_mul_inverseTranspose, starGL_starGL, Wf, Wf, pi_mul]
  rw [this, Zs]
  refine fun z => A0 (s1.symm.trans (s2.trans (Eq.trans ?_ z)))
  conv_lhs => rw [← map_starGL_mN, integral_map (f := fun g => f g * nd (s - 0) g) continuous_starGL.measurable.aemeasurable
    (cv.1.mul (continuous_normDetPow _)).aestronglyMeasurable]
  congr 1; funext γ
  rcases G.2 (starGL γ) with e | e
  · simp [e]
  · rw [if_pos (by have := vd_eq_zero_of_norm_det_eq_one e.2; rw [vs] at this; omega), nd, e.2]; simp
end LocalHarmonicAnalysis.RankinSelbergGammaFactors.X
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.RankinSelbergGammaFactors.X
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL MirabolicRankinSelberg E2
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {t r n : ℕ} {ψ χ : AddChar (Fv F v) Circle} {σ : Rp (GG t v)}
theorem smooth_auxiliaryRep (h : Smooth σ.π) : Smooth (s1 σ) := Jac.smooth_iff.2 fun y => by
  filter_upwards [continuous_fst.continuousAt.eventually (show ∀ᶠ g in 𝓝 (1 : GG t v × GG 1 v).1, σ.π g y = y ∧ g ∈ IntegralGLSubgroup v _ from
    (Jac.smooth_iff.1 h y).and (integralGLSubgroup_open.mem_nhds (one_mem _))), continuous_snd.continuousAt.eventually
    (show ∀ᶠ g in 𝓝 (1 : GG t v × GG 1 v).2, g ∈ IntegralGLSubgroup v _ from integralGLSubgroup_open.mem_nhds (one_mem _))] with g a b
  rw [s1_app, a.1, normDetPow_of_mem_integralGL _ a.2, normDetPow_of_mem_integralGL _ b, one_mul, one_smul]
theorem normDetPower_unitriangular (z : ℂ) {u : GG n v} (h : UniT u) : nd z u = 1 := by simp [nd, h.det]
theorem eq_one_of_unitriangular_rank_one {b : GG 1 v} (h : UniT b) : b = 1 := Units.ext (Matrix.ext fun i j => h i j (Subsingleton.elim j i).le)
theorem w2_iff {l} : W2 χ (s1 σ) l ↔ IsWhittakerFunctionalGL σ.π χ l :=
  ⟨fun h u hu y => by simpa [s1_app, normDetPower_unitriangular _ hu, normDetPower_unitriangular _ UniT.one, superdiagonalSum_one] using h u 1 hu UniT.one y,
    fun h a b ha hb y => by simp [s1_app, eq_one_of_unitriangular_rank_one hb, normDetPower_unitriangular _ ha, normDetPower_unitriangular _ UniT.one, superdiagonalSum_one, h a ha]⟩
theorem admissible_pd (g : σ.Good) : Admis (pd σ).π := (Jac.glD v _).adm_iff.2 ⟨smooth_twoBlockInduced, fun m hm => by
  show FiniteDimensional ℂ (fx (pd σ).π (PrincipalCongruenceSubgroupGL v _ m))
  obtain ⟨T, hT, h⟩ := cover_cosets (principalCongruenceSubgroupGL_open (v := v) (ι := Fin (t + 1)) m) integralGLSubgroup_compact
  have := fd_adm (admissible_of_smooth_irreducible_GL v _ g.1 g.2) (principalCongruenceSubgroupGL_open m)
  let E : fx (pd σ).π (PrincipalCongruenceSubgroupGL v _ m) →ₗ[ℂ] (T → fx σ.π (PrincipalCongruenceSubgroupGL v _ m)) := LinearMap.pi fun k =>
    (LinearMap.proj k.1 ∘ₗ (I2 (t + 1) (s1 σ)).subtype ∘ₗ Submodule.subtype _).codRestrict _ fun f j hj => by
      have m1 : pe (t + 1) j (1 : GG 1 v) 0 ∈ PrincipalCongruenceSubgroupGL v _ m := (mem_principalCongruenceSubgroupGL_pos hm).2 fun a b => by
        simp only [pe, map_one, blockUnipotent_zero₃, mul_one]
        rw [Matrix.sub_apply, blockEmbed_apply (by omega)]
        split_ifs with e
        · refine (congrArg norm ?_).trans_le (hj.1 ⟨a - 1, e.1.2⟩ ⟨b - 1, e.2.2⟩)
          rw [Matrix.sub_apply]; congr 1; simp only [one_apply, Fin.ext_iff]; exact if_congr (by omega) rfl rfl
        · rw [sub_self, norm_zero]; have := residueCard_pos₃ v; positivity
      have e := congrFun (congrArg Subtype.val (f.2 _ (principalCongruenceSubgroupGL_conj (inv_mem (hT _ k.2)) m1))) k.1
      have e2 := f.1.2.2 j 1 0 k.1
      rw [s1_app, normDetPow_of_mem_integralGL _ (principalCongruenceSubgroupGL_le₄ m hj), normDetPow_of_mem_integralGL _ (one_mem _), one_mul, one_smul] at e2
      exact e2.symm.trans ((congrArg f.1.1 (by simp [mul_assoc])).trans e)
  refine FiniteDimensional.of_injective E ((injective_iff_map_eq_zero _).2 fun f e => Subtype.ext (Subtype.ext (funext fun x => ?_)))
  obtain ⟨a, b, y, κ, hκ, rfl⟩ := iwasawa_decomposition_pe (p := t) (q := 1) rfl x
  obtain ⟨k, k1, k2⟩ := h κ hκ
  have z : f.1.1 k = 0 := congrArg Subtype.val (congrFun e ⟨k, k1⟩)
  have := congrFun (congrArg Subtype.val (f.2 _ k2)) k
  rw [f.1.2.2, show f.1.1 κ = 0 from ((congrArg f.1.1 (by simp)).trans this).trans z, map_zero]; rfl⟩
variable (hc : Continuous ψ) (h1 : ψ ≠ 1)
include hc h1
theorem exists_unique_whittaker_functional_pd (g : IsIrreducibleGeneric ψ σ) : ∃ Λ ≠ 0, IsWhittakerFunctionalGL (pd σ).π ψ Λ ∧ ∀ Λ', IsWhittakerFunctionalGL (pd σ).π ψ Λ' → ∃ c : ℂ, Λ' = c • Λ := by
  obtain ⟨l, S⟩ := isOfWhittakerType_of_irreducibleGeneric hc h1 g
  exact jac_ex rfl g.1 one_pos hc h1 (smooth_auxiliaryRep g.2.1.1) (w2_iff.2 S.w) S.ne fun l' h => S.u l' (w2_iff.1 h)
theorem sub_wt (g : IsIrreducibleGeneric ψ σ) (s : Finset (pd σ).Y) {l y} (hl : IsWhittakerFunctionalGL (pd σ).π ψ l) (hy : y ∈ s) (z : l y ≠ 0) :
    IsOfWhittakerType ψ (⟨_, Jac.sub (pd σ).π _ (Jac.gen_inv s)⟩ : Rp (GG (t + 1) v)) := by
  classical
  obtain ⟨Λ, -, w, u⟩ := exists_unique_whittaker_functional_pd hc h1 g
  obtain ⟨c, rfl⟩ := u l hl
  have ad := (Jac.glD v _).admissible_of_subquotient (admissible_pd g.2.1) (Jac.subquotient_subrepresentation (Jac.gen_inv (π := (pd σ).π) s))
  refine ⟨ad, ⟨s.attach.image fun x => ⟨x.1, Jac.mem_gen' x.2⟩, Submodule.map_injective_of_injective
    (Jac.gen (pd σ).π s).subtype_injective (by rw [(Jac.eqOn_val _).gen]; rw [Submodule.map_subtype_top]; congr 1; ext; simp; exact fun h => Jac.mem_gen' h)⟩,
    Λ ∘ₗ Submodule.subtype _, fun e => z (by simpa using .inr (LinearMap.congr_fun e ⟨y, Jac.mem_gen' hy⟩)),
    fun a b x => w a b x.1, fun l' h' => ?_⟩
  obtain ⟨L, a, b⟩ := exists_isWhittakerFunctionalGL_extension hc ad.1 smooth_twoBlockInduced (Submodule.subtype _) Subtype.val_injective (fun _ _ => rfl) h'
  obtain ⟨d, rfl⟩ := u L a
  exact ⟨d, LinearMap.ext fun x => (b x).symm⟩
theorem gen_adm {ρ : Rp (GG n v)} (ad0 : Admis ρ.π) {Λ} (l0 : Λ ≠ 0) (w : IsWhittakerFunctionalGL ρ.π ψ Λ) :
    ∃ g : Rp (GG n v), g.Good ∧ Generic g ψ ∧ WhittakerTypeLFactors.Sub g ρ ψ := by
  let N : Submodule ℂ ρ.Y := ⨅ g, LinearMap.ker (Λ ∘ₗ ρ.π g)
  have mN : ∀ y, y ∈ N ↔ ∀ g, Λ (ρ.π g y) = 0 := fun y => by simp [N]
  have hN : Jac.Inv ρ.π N := fun g y h => (mN _).2 fun a => by rw [← pi_mul]; exact (mN _).1 h _
  have ad : Admis (Jac.quo ρ.π N hN) := (Jac.glD v _).admissible_of_subquotient ad0 ⟨⊤, N.mkQ, Jac.inv_top, by simp, Jac.eqOn_mkQ hN⟩
  obtain ⟨y1, h1⟩ := DFunLike.ne_iff.1 l0
  obtain ⟨g, gg, T, e, inj, -⟩ := BernsteinZelevinskyTheory.sub_irr ad Jac.inv_top fun z => by
    have : N.mkQ y1 ∈ (⊥ : Submodule ℂ _) := z ▸ trivial
    exact h1 (by simpa using (mN _).1 ((Submodule.Quotient.mk_eq_zero _).1 this) 1)
  have le : N ≤ LinearMap.ker Λ := fun y h => by simpa using (mN _).1 h 1
  have : ∀ ψ : AddChar (Fv F v) Circle, Continuous ψ → Wh g ψ ⊆ Wh ρ ψ := by
    rintro ψ hc _ ⟨l, a, y, rfl⟩
    obtain ⟨L, b, c⟩ := exists_isWhittakerFunctionalGL_extension hc gg.1 ad.1 T inj (fun g y => e g y trivial) a
    obtain ⟨x, hx⟩ := N.mkQ_surjective (T y)
    exact ⟨L ∘ₗ N.mkQ, fun u hu y => b u hu (N.mkQ y), x, funext fun a => by rw [← c, e a y trivial, ← hx]; rfl⟩
  refine ⟨g, gg, Ld.gen_iff.2 ⟨N.liftQ Λ le ∘ₗ T, fun z => ?_, fun u hu y => ?_⟩, this _ hc, this _ (cont_inv hc)⟩
  · obtain ⟨y, hy⟩ := @exists_ne _ gg.2.1 0
    obtain ⟨x, hx⟩ := N.mkQ_surjective (T y)
    refine hy (inj (hx.symm.trans (((Submodule.Quotient.mk_eq_zero _).2 ((mN _).2 fun a => ?_)).trans (map_zero T).symm)))
    have := LinearMap.congr_fun z (g.π a y)
    rwa [LinearMap.comp_apply, e a y trivial, ← hx] at this
  · obtain ⟨x, hx⟩ := N.mkQ_surjective (T y)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, e u y trivial, ← hx]; exact w u hu x
theorem pad_ex (g : IsIrreducibleGeneric ψ σ) : ∃ π, Pad ψ t σ π := by
  classical
  obtain ⟨Λ, l0, w, -⟩ := exists_unique_whittaker_functional_pd hc h1 g
  obtain ⟨π, a, b, s⟩ := gen_adm hc h1 (admissible_pd g.2.1) l0 w
  refine ⟨π, ⟨t.succ_pos, a, b⟩, ?_, s.1, s.2⟩
  have wπ := WhittakerTypeLFactors.wt_good hc h1 a b
  obtain ⟨x, e⟩ := wπ.choose_spec.one
  have m := wπ.choose_spec.wh.2 ⟨x, rfl⟩
  have k := whittaker_mul_scalar_neg_one wπ m 1
  obtain ⟨l, -, f, e'⟩ := s.1 m
  have : (pd σ).π (GeneralLinearGroup.scalar _ (-1)) f = centralCharacterNegOne σ • f := Subtype.ext (funext fun x => by
    have := f.2.2 (GeneralLinearGroup.scalar _ (-1)) (GeneralLinearGroup.scalar _ (-1)) 0 x
    rw [s1_app, sgn_spec (isOfWhittakerType_of_irreducibleGeneric hc h1 g), show pe (t + 1) _ _ 0 = GeneralLinearGroup.scalar _ (-1) from
      Units.ext (Matrix.ext fun a b => by
        have := a.2; have := b.2
        simp only [pe, blockUnipotent_zero₃, mul_one, Units.val_mul, mul_apply]
        rw [Finset.sum_eq_single b (fun c _ e => by
          rw [blockEmbed_apply (o := 0) (by omega)]
          split_ifs with p
          · exact absurd (Fin.ext (by omega)) e
          · rw [one_apply_ne e, mul_zero]) (by simp), blockEmbed_apply (by omega), blockEmbed_apply (by omega)]
        simp only [GeneralLinearGroup.coe_scalar, scalar_apply, diagonal_apply, one_apply, Fin.ext_iff]
        split_ifs <;> first | omega | simp)] at this
    show f.1 (x * _) = _
    rw [← GeneralLinearGroup.scalar_commute, this]; simp [nd, det_neg]; rfl)
  have e1 := congrFun e' 1
  rw [e'] at k
  simp only [Wf, one_mul, map_one, Module.End.one_apply, this, map_smul, smul_eq_mul, e] at k e1
  simpa [← e1] using k.symm
theorem pad_a {π} {ρ : Rp (GG n v)} {A B A' B'} (g : IsIrreducibleGeneric ψ σ) (P : Pad ψ t σ π) (l : t + 1 < n) (hs : Smooth ρ.π)
    (f : FormalFunctionalEquation ψ ρ σ A B) (f' : FormalFunctionalEquation ψ ρ (triv (GG 1 v)) A' B') : FormalFunctionalEquation ψ ρ π (A * A') (B * B') := by
  refine .inl ⟨l, fun W p W' q => a2 hc h1 hs (smooth_auxiliaryRep g.2.1.1) (by omega) g.1 one_pos
    (f.resolve_right fun ⟨e, _⟩ => by omega).2 (f'.resolve_right fun ⟨e, _⟩ => by omega).2 (fun ℓ w y b => ?_)
    (fun ℓ w y a => ?_) W p W' (P.2.2.2 q)⟩
  · refine ⟨ℓ, w2_iff.1 w, nd (t / 2) b • y, funext fun a => ?_⟩
    have : nd (((1 : ℕ) : ℂ) / 2) a * nd (-(1 / 2)) a = 1 := by rw [← normDetPow_add]; simp [normDetPow_zero]
    simp only [s1_app, map_smul, smul_eq_mul]
    linear_combination nd (t / 2) b * ℓ (σ.π a y) * this
  · refine ⟨LinearMap.id, fun u hu y => by simp [superdiagonalSum_eq_sum, triv], (nd (-(1 / 2)) a * ℓ (σ.π a y) : ℂ), funext fun b => ?_⟩
    have : nd (-((t : ℂ) / 2)) b * nd (t / 2) b = 1 := by rw [← normDetPow_add]; simp [normDetPow_zero]
    simp only [s1_app, map_smul, smul_eq_mul]
    show _ = nd (-(1 / 2)) a * ℓ (σ.π a y)
    linear_combination nd (-(1 / 2)) a * ℓ (σ.π a y) * this
theorem exists_smooth_FEl_of_mem_Wh {π} {τ : Rp (GG r v)} {A B} (g : IsIrreducibleGeneric ψ σ) (P : Pad ψ t σ π) (gτ : IsIrreducibleGeneric ψ τ) (l : r ≤ t) (f : FormalFunctionalEquation ψ π τ A B) :
    ∀ W ∈ Wh (pd σ) ψ, ∃ ρ0 : Rp (GG (t + 1) v), Smooth ρ0.π ∧ W ∈ Wh ρ0 ψ ∧ ∃ A' B' : ℂ[X], A' ≠ 0 ∧ B' ≠ 0 ∧ A * B' = A' * B ∧
      FEl ψ (Wh ρ0 ψ) (Wh τ ψ⁻¹) 0 (t + 1 - r - 1) A' B' := by
  classical
  rintro _ ⟨l0, w0, y, rfl⟩
  obtain ⟨_, _, _, _, ⟨_, W1, p, W', q, rfl, -⟩ | ⟨e, -⟩, b, a0⟩ :=
    a_ne (isOfWhittakerType_of_irreducibleGeneric hc h1 P.1) (isOfWhittakerType_of_irreducibleGeneric hc h1 gτ) gτ.1 (l.trans t.le_succ)
  swap; · omega
  obtain ⟨l1, w1, y1, rfl⟩ := P.2.2.1 p
  obtain ⟨x, hx⟩ : ∃ x, l1 ((pd σ).π x y1) ≠ 0 := by
    by_contra! z
    exact a0 (funext fun k => by simp only [aS, Zs, LeftSideUnipotentIntegral, z]; simp)
  have W := sub_wt hc h1 g {y, y1, (pd σ).π x y1} w1 (by simp) hx
  obtain ⟨A', B', a, b', f'⟩ := exists_functionalEquation_of_lt hc h1 W gτ (Nat.lt_succ_of_le l)
  have f' := (f'.resolve_right fun ⟨e, _⟩ => by omega).2
  refine ⟨_, W.1.1, ⟨l0 ∘ₗ Submodule.subtype _, fun a b x => w0 a b x.1, ⟨y, Jac.mem_gen' (by simp)⟩, rfl⟩, A', B', a, b', ?_, f'⟩
  have e1 := (f.resolve_right fun ⟨e, _⟩ => by omega).2 _ p _ q
  have e2 := f' _ ⟨l1 ∘ₗ Submodule.subtype _, fun a b x => w1 a b x.1, ⟨y1, Jac.mem_gen' (by simp)⟩, rfl⟩ _ q
  refine sub_eq_zero.1 (b.tf a0 ?_)
  rw [map_sub, map_mul, map_mul, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, ← e1]
  erw [← e2]
  rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply]; exact sub_self _
end LocalHarmonicAnalysis.RankinSelbergGammaFactors.X
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.RankinSelbergGammaFactors.X
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL MirabolicRankinSelberg E2
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m : ℕ} {ψ χ : AddChar (Fv F v) Circle} {β : Blocks m}
def whS (hc : Continuous χ) (h1 : χ ≠ 1) {ρ : Rp (GG n v)} (g : ρ.Good) : Submodule ℂ (GG n v → ℂ) where
  carrier := Wh ρ χ
  zero_mem' := ⟨0, by simp, 0, rfl⟩
  smul_mem' := fun c _ h => WhittakerTypeLFactors.whittakerModel_smul_mem h c
  add_mem' := by
    rintro _ _ ⟨l, a, y, rfl⟩ ⟨l', a', y', rfl⟩
    by_cases z : l = 0
    · exact ⟨l', a', y', by simp [z]; rfl⟩
    · obtain ⟨c, rfl⟩ := whittaker_functional_unique hc h1 g.1 g.2 a a' z
      exact ⟨l, a, y + c • y', funext fun g => by simp⟩
def kk (β : Blocks m) (i : ℕ) : ℕ := (Finset.univ.filter fun a => (β.blk a).val = i).card
theorem blockSize_eq_card (i : Fin β.r) : kk β i = Fintype.card (β.B i) := by
  rw [kk, Fintype.card_subtype]; simp [Fin.ext_iff]
theorem os_kk_eq_card_filter (i) : os (kk β) i = (Finset.univ.filter fun a => (β.blk a).val < i).card := by
  induction i with
  | zero => simp [os]
  | succ i ih =>
    rw [blockOffset_succ, ih, kk, ← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun a _ h e => h.ne e), ← Finset.filter_or]
    simp only [Nat.lt_succ_iff_lt_or_eq]
theorem lt_blockOffset_iff {i} (a : Fin m) : a.val < os (kk β) i ↔ (β.blk a).val < i := by
  rw [os_kk_eq_card_filter]; exact Fin.lt_card_filter_univ_iff_apply_of_imp (fun a => (β.blk a).val < i)
    fun a b l h => lt_of_le_of_lt (show (β.blk b).val ≤ β.blk a from β.mono l) h
theorem blockOffset_le (i) : os (kk β) i ≤ m := by rw [os_kk_eq_card_filter]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
theorem blk_iff (i : Fin β.r) (a : Fin m) : β.blk a = i ↔ os (kk β) i ≤ a.val ∧ a.val - os (kk β) i < kk β i := by
  have := lt_blockOffset_iff (β := β) (i := i) a; have := lt_blockOffset_iff (β := β) (i := i + 1) a
  rw [blockOffset_succ] at this; rw [Fin.ext_iff]; omega
def eo (i : Fin β.r) : Fin (kk β i) ≃o β.B i := StrictMono.orderIsoOfSurjective
  (fun a => ⟨⟨os (kk β) i + a, by have := blockOffset_le (β := β) (i + 1); rw [blockOffset_succ] at this; omega⟩, (blk_iff i _).2 (by simp)⟩)
  (fun a b l => show os (kk β) i + a.val < os (kk β) i + b.val from Nat.add_lt_add_left l _) fun a =>
    have := (blk_iff i a.1).1 a.2
    ⟨⟨a.1 - os (kk β) i, this.2⟩, Subtype.ext (Fin.ext (by simp only; omega))⟩
theorem mem_blockParabolicSubgroup_iff_bernsteinZelevinsky {g : GG m v} : g ∈ BlockParabolicSubgroup v m (kk β) ↔ g ∈ BernsteinZelevinskyTheory.PB v β := by
  rw [mem_blockParabolicSubgroup, BernsteinZelevinskyTheory.mem_blockParabolic_iff₂]
  exact ⟨fun h a b l => h (β.blk a) a b ((lt_blockOffset_iff b).2 l) (not_lt.1 fun e => lt_irrefl _ ((lt_blockOffset_iff a).1 e)),
    fun h i a b p q => h a b (show (β.blk b).val < β.blk a from
      lt_of_lt_of_le ((lt_blockOffset_iff b).1 p) (not_lt.1 fun e => q.not_gt ((lt_blockOffset_iff a).2 e)))⟩
theorem blockEmbedding_in_parabolic_with_levi (i : Fin β.r) (g : GG (kk β i) v) :
    β.HasLeviComponent (Function.update 1 i (Lc.rx (eo i).toEquiv g)) (eb m (os (kk β) i) g) := by
  have le : os (kk β) i + kk β i ≤ m := blockOffset_succ (k := kk β) i ▸ blockOffset_le _
  refine ⟨(BernsteinZelevinskyTheory.mem_blockParabolic_iff₂ β).1 (mem_blockParabolicSubgroup_iff_bernsteinZelevinsky.1 (eb_os_mem_Pb _ g)), fun j a b => ?_⟩
  rw [blockEmbed_apply le]
  by_cases e : j = i
  · subst e
    obtain ⟨a, rfl⟩ := (eo j).surjective a; obtain ⟨b, rfl⟩ := (eo j).surjective b
    rw [dif_pos ⟨(blk_iff _ _).1 (eo j a).2, (blk_iff _ _).1 (eo j b).2⟩, Function.update_self, Lc.reindexGL_val₅]
    exact congrArg₂ g.val (Fin.ext ((Nat.add_sub_cancel_left _ _).trans (congrArg Fin.val ((eo j).symm_apply_apply a).symm)))
      (Fin.ext ((Nat.add_sub_cancel_left _ _).trans (congrArg Fin.val ((eo j).symm_apply_apply b).symm)))
  · rw [dif_neg fun c => e (a.2.symm.trans ((blk_iff _ _).2 c.1)), Function.update_of_ne e]
    simp [one_apply, Subtype.ext_iff]
variable (π : ∀ i, Rp (GLv (β.B i) v))
open Classical in
def BlockTensorAction (g : GG m v) : Module.End ℂ (⨂[ℂ] i, (π i).Y) := if h : g ∈ BernsteinZelevinskyTheory.PB v β then BernsteinZelevinskyTheory.BlockInducingRepresentation π ⟨g, h⟩ else 0
variable {π}
theorem EE_eq_act_of_inQ {l p} (h : β.HasLeviComponent l p) (y) : BlockTensorAction π p y = Lc.act β π 0 l y := by
  rw [BlockTensorAction, dif_pos ((BernsteinZelevinskyTheory.mem_blockParabolic_iff₂ β).2 h.1), BernsteinZelevinskyTheory.EB_eq_act_of_inQ h]
theorem PD_kk_EE_of_good (g : ∀ i, (π i).Good) : PD (kk β) (BlockTensorAction π) where
  mul a p b q := by
    rw [BlockTensorAction, BlockTensorAction, BlockTensorAction, dif_pos (mem_blockParabolicSubgroup_iff_bernsteinZelevinsky.1 p), dif_pos (mem_blockParabolicSubgroup_iff_bernsteinZelevinsky.1 q), dif_pos (mem_blockParabolicSubgroup_iff_bernsteinZelevinsky.1 (mul_mem p q)), ← map_mul]; rfl
  one := by rw [BlockTensorAction, dif_pos (one_mem _)]; exact map_one _
  sm y := by
    have := Jac.smooth_iff.1 (show Smooth (BernsteinZelevinskyTheory.BlockInducingRepresentation π) from (Red.lv β).E_smooth (Jac.smooth_nS (Red.smooth_ten g))) y
    rw [nhds_subtype, eventually_comap] at this
    exact this.mono fun a h p => by rw [BlockTensorAction, dif_pos (mem_blockParabolicSubgroup_iff_bernsteinZelevinsky.1 p)]; exact h _ rfl
  tr i c j l X p q := LinearMap.ext fun y => (EE_eq_act_of_inQ (Blocks.hasLeviComponent_one_iff.2 (mem_unipotentRadicalGL.2 fun a b e => by
    rw [blockUnipotent_val₂ (.inl p), Matrix.add_apply, ← bm, placedBlock_apply, dif_neg, add_zero]
    rintro ⟨x, z⟩
    have := (lt_blockOffset_iff (β := β) (i := i) a).1 (by omega)
    have := mt (lt_blockOffset_iff (β := β) (i := i) b).2 (by omega)
    simp at e; omega)) y).trans (Lc.act_one _ _ _ y)
theorem blockInducedSpace_eq_inducedSpace : BlockInducedSpace (kk β) (BlockTensorAction π) = AutomorphicComparison.ParabolicInducedSpace β π 0 := Submodule.ext fun f => Iff.trans (and_congr_right fun _ =>
  ⟨fun h l p x q => (h p (mem_blockParabolicSubgroup_iff_bernsteinZelevinsky.2 ((BernsteinZelevinskyTheory.mem_blockParabolic_iff₂ β).2 q.1)) x).trans (EE_eq_act_of_inQ q _), fun h p q x =>
    (h _ _ x (BernsteinZelevinskyTheory.diagonalBlocks_leviComponent ⟨p, mem_blockParabolicSubgroup_iff_bernsteinZelevinsky.1 q⟩)).trans (EE_eq_act_of_inQ (BernsteinZelevinskyTheory.diagonalBlocks_leviComponent ⟨p, mem_blockParabolicSubgroup_iff_bernsteinZelevinsky.1 q⟩) _).symm⟩) Lc.mem_I.symm
theorem whittakerModel_congr_subrepresentation {X : Type} [AddCommGroup X] [Module ℂ X] {A B : Submodule ℂ (GG n v → X)} (e : A = B) (hA : IsRightInvariantSpace A) (hB : IsRightInvariantSpace B) :
    Wh (AutomorphicComparison.invariantSubrepresentation A hA) χ = Wh (AutomorphicComparison.invariantSubrepresentation B hB) χ := by subst e; rfl
theorem rho_eq_blockOffset (i : Fin β.r) : β.rho i = ((m : ℂ) - os (kk β) (i + 1) - os (kk β) i) / 2 := by
  have := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun a => (β.blk a).val < i + 1
  rw [Finset.card_univ, Fintype.card_fin] at this
  rw [Blocks.rho, os_kk_eq_card_filter, os_kk_eq_card_filter, ← congrArg (Nat.cast (R := ℂ)) this]; push_cast
  simp only [add_sub_cancel_left, not_lt, Fin.lt_def, Nat.succ_le_iff]
theorem blockRepresentation_tprod (g : ∀ i, (π i).Good) (i : Fin β.r) (a) (x : ∀ i, (π i).Y) : (PD_kk_EE_of_good g).rp i a (PiTensorProduct.tprod ℂ x) =
    nd (β.rho i) a • PiTensorProduct.tprod ℂ (Function.update x i ((π i).π (Lc.rx (eo i).toEquiv a) (x i))) := by
  refine (EE_eq_act_of_inQ (blockEmbedding_in_parabolic_with_levi i a) _).trans ?_
  rw [Lc.act, LinearMap.smul_apply, PiTensorProduct.map_tprod, Finset.prod_eq_single i
    (fun j _ e => by simp [Function.update_of_ne e]) (by simp), Function.update_self, Lc.det_reindexGL₂, Pi.zero_apply, zero_add]
  congr 2; funext j
  by_cases e : j = i
  · subst e; simp
  · simp [Function.update_of_ne e]
theorem axA (hc : Continuous ψ) (h1 : ψ ≠ 1) : AxA ψ := fun n m ρ β π A B l m0 hs g f => by
  classical
  have ci := cont_inv hc
  have i1 := inv_ne_one.2 h1
  obtain ⟨r, hr⟩ : ∃ r, β.r = r + 1 := ⟨β.r - 1, by have := (β.blk ⟨0, m0⟩).2; omega⟩
  have := am hc h1 hs r (kk β) m _ _ (PD_kk_EE_of_good g)
    (fun i => if h : i < β.r then whS ci i1 (Lc.good_reidx (eo ⟨i, h⟩).toEquiv (g _)) else ⊤)
    (fun i => if h : i < β.r then A ⟨i, h⟩ else 1) (fun i => if h : i < β.r then B ⟨i, h⟩ else 1) l
    (by rw [os_kk_eq_card_filter, Finset.filter_true_of_mem fun a _ => hr ▸ (β.blk a).2]; simp)
    (fun i h => by
      obtain ⟨a, e⟩ := β.surj ⟨i, by omega⟩
      exact Finset.card_pos.2 ⟨a, by simp [e]⟩)
    (fun i h => Finset.card_eq_zero.2 (Finset.filter_false_of_mem fun a _ => by have := (β.blk a).2; omega))
    (fun i h => by
      have h' : i < β.r := by omega
      simp only [dif_pos h']
      have key : ∀ K (e : Fin K ≃ β.B ⟨i, h'⟩), FEl ψ (Wh ρ ψ) (Wh (reidx e (π _)) ψ⁻¹) 0 (n - K - 1) (A ⟨i, h'⟩) (B ⟨i, h'⟩) := fun K e => by
        obtain rfl : K = Fintype.card (β.B ⟨i, h'⟩) := by rw [← Fintype.card_congr e, Fintype.card_fin]
        rw [WhittakerTypeLFactors.Wh_reidx_independent e (Fintype.equivFin _).symm]; exact f _
      exact key _ _)
    (fun i h ℓ w y => by
      have h' : i < β.r := by omega
      simp only [dif_pos h']
      induction y using PiTensorProduct.induction_on with
      | add x y p q => simpa [mul_add, Pi.add_def] using add_mem p q
      | smul_tprod c x =>
        let j : Fin β.r := ⟨i, h'⟩
        have k : ∀ a x, ℓ ((PD_kk_EE_of_good g).rp i a (PiTensorProduct.tprod ℂ x)) = nd (β.rho j) a *
            ℓ (PiTensorProduct.tprod ℂ (Function.update x j ((π j).π (Lc.rx (eo j).toEquiv a) (x j)))) := fun a x => by
          rw [show (PD_kk_EE_of_good g).rp i a _ = _ from blockRepresentation_tprod g j a x, map_smul]; rfl
        refine ⟨ℓ ∘ₗ (PiTensorProduct.tprod ℂ).toLinearMap x j, fun u hu z => ?_, c • x j, funext fun a => ?_⟩
        · have := (k u (Function.update x j z)).symm.trans (w u hu _)
          rwa [normDetPower_unitriangular _ hu, one_mul, Function.update_idem, Function.update_self] at this
        · have e : nd (-β.rho j) a * nd (β.rho j) a = 1 := by rw [← normDetPow_add, neg_add_cancel, normDetPow_zero]
          rw [map_smul, map_smul, k, ← rho_eq_blockOffset j, map_smul, map_smul]
          show _ = c * ℓ (PiTensorProduct.tprod ℂ (Function.update x j ((π j).π (Lc.rx (eo j).toEquiv a) (x j))))
          rw [smul_eq_mul]
          linear_combination c * ℓ (PiTensorProduct.tprod ℂ (Function.update x j ((π j).π (Lc.rx (eo j).toEquiv a) (x j)))) * e)
  rw [whittakerModel_congr_subrepresentation blockInducedSpace_eq_inducedSpace _ (AutomorphicComparison.rightInvariant_parabolicInducedSpace β π 0), ← hr, Finset.prod_range, Finset.prod_range] at this
  simp only [Fin.is_lt, dif_pos, Fin.eta] at this
  exact this
end LocalHarmonicAnalysis.RankinSelbergGammaFactors.X
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
open scoped Pointwise
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.RankinSelbergGammaFactors
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL MirabolicRankinSelberg E2 MeasureTheory.Measure
open AutomorphicComparison (Rp)
open X
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m t j d r : ℕ} {ψ : AddChar (Fv F v) Circle} {c : ℤ}
theorem rw_e1 (hm : 0 < m) (z : Fin m → Fv F v) (a : GG m v) :
    HMul.hMul (rw' z) (a⁻¹).val 0 ⟨0, hm⟩ = z ⬝ᵥ ((a⁻¹).val *ᵥ e1 m v) := by
  rw [dotProduct_mulVec, dotProduct, Finset.sum_eq_single ⟨0, hm⟩ (fun i _ e => by
    rw [e1, if_neg (fun c => e (Fin.ext c)), mul_zero]) (by simp), e1, if_pos rfl, mul_one]
  rfl
theorem ballFourierTransform_append (h : Cond ψ c) (hj : -c ≤ j) (hm : 0 < m) {ξ : Fin (m + d) → Fv F v} {z : Fin m → Fv F v}
    (e : ∀ i, ξ (Fin.castAdd d i) = z i) (e' : ∀ i, ‖ξ (Fin.natAdd m i)‖ ≤ 1) :
    (ph1 h (m + d) j).1 ξ = (qv v ^ (d * (-j : ℤ)) : ℝ) * (ph1 h m j).1 z := by
  have a : ξ ⬝ᵥ e1 _ v = z ⬝ᵥ e1 _ v := by simp [dotProduct, Fin.sum_univ_add, e1, e, hm.ne']
  have b : (ind _ v (c + j)).1 ξ = (ind _ v (c + j)).1 z := if_congr (by
    simp only [pi_norm_le_iff_of_nonneg (residueCard_zpow_pos _).le, Fin.forall_fin_add, e]
    exact and_iff_left fun i => (e' i).trans ((zpow_zero _).symm.trans_le (residueCard_zpow_mono (by omega)))) rfl rfl
  rw [ballFourierTransform_apply, ballFourierTransform_apply, a, b, show ((m + d : ℕ) : ℤ) * -j = d * -j + m * -j by push_cast; ring, zpow_add₀ (residueCard_ne_zero₄ v)]
  push_cast; ring
variable (hc : Continuous ψ) (h1 : ψ ≠ 1)
include hc h1
theorem exists_eventually_whittakerModel_lift {σ : Rp (GG t v)} (g : IsIrreducibleGeneric ψ σ) {W} (hW : W ∈ Wh σ ψ) : ∃ ℓ y, W = Wf σ.π ℓ y ∧ ∀ᶠ j : ℕ in atTop,
    ∃ f, ∃ 𝒲 ∈ Wh (pd σ) ψ, CF ψ j σ ℓ y f 𝒲 := by
  obtain ⟨Λ, l0, w, -⟩ := exists_unique_whittaker_functional_pd hc h1 g
  obtain ⟨ℓ, wℓ, J⟩ := jac (p := t) (q := 1) rfl g.1 one_pos hc h1 (smooth_auxiliaryRep g.2.1.1) (Λ := Λ) w
  have S : WhittakerFunctionalData σ.π ψ ℓ := ⟨hc, h1, g.2.1.1, g.2.1.2, w2_iff.1 wℓ, fun z => l0 (LinearMap.ext fun f => by
    obtain ⟨S, h⟩ := J f {1} isCompact_singleton
    have := (h 1 rfl).2
    rw [map_one] at this
    exact this.trans (by simp [z, JacquetHeightIntegral, JacquetHeightIntegrand]))⟩
  obtain ⟨y, rfl⟩ := S.wh.1 hW
  refine ⟨ℓ, y, rfl, (eventually_isCommonLevel S.s S.s y y).mono fun j hj => ?_⟩
  obtain ⟨f, hf, e⟩ := exists_section_supported_on_cell (σ := s1 σ) (p := t) (q := 1) rfl hj.1 y (fun a ha b hb => by
    rw [s1_app, normDetPow_of_mem_integralGL _ (principalCongruenceSubgroupGL_le₄ _ ha), normDetPow_of_mem_integralGL _ (principalCongruenceSubgroupGL_le₄ _ hb), (hj.2 a ha).1, one_mul, one_smul]) fun a _ => e1 t v a
  refine ⟨f, _, ⟨Λ, w, ⟨f, hf⟩, rfl⟩, hj.1, S.w, fun a b x z => ?_, fun g k h => ?_⟩
  · rw [e]
    by_cases c : z - (fun a _ => e1 t v a) ∈ MatrixNormBall v t 1 (-j)
    · rw [if_pos c, show (bl (e1 t v) (-j)).1 (fun a => z a 0) = 1 from if_pos (mem_box_iff_norm_le.1 c), s1_app]; simp
    · rw [if_neg c, show (bl (e1 t v) (-j)).1 (fun a => z a 0) = 0 from if_neg fun d => c (mem_box_iff_norm_le.2 d)]; simp
  · obtain ⟨T, hT⟩ := J ⟨f, hf⟩ {g} isCompact_singleton
    exact (hT g rfl).2.trans (Finset.sum_eq_single k (fun b _ => h b) ((hT g rfl).1 k))
theorem zetaSeries_testFunction_eq_aeval {σ : Rp (GG (r + 1 + d) v)} {τ : Rp (GG (r + 1) v)} (hs : Smooth σ.π) {ℓ y f 𝒲} (C : CF ψ j σ ℓ y f 𝒲)
    (m : 𝒲 ∈ Wh (pd σ) ψ) (h : Cond ψ c) (hj : -c ≤ j) {A B} (fe : FormalFunctionalEquation ψ σ τ A B) {W'} (hW' : W' ∈ Wh τ ψ⁻¹) :
    aeval Sh A ((((qv v ^ (d * (-j : ℤ)) * (selfDualVolume₂ ψ ^ (r + 1) * qv v ^ ((r + 1 : ℕ) * c)) : ℝ)) : ℂ) •
      Zs fun γ => WhittakerBallTestFunction (r + 1) (Wf σ.π ℓ y) j γ * W' γ * nd (d / 2 - 1) γ) = aeval Sh B (aS ψ d 𝒲 W') := by
  rcases d with _ | d
  · obtain ⟨e, fe⟩ := fe.resolve_left fun a => lt_irrefl _ a.1
    have := fe _ ⟨ℓ, C.w, y, rfl⟩ W' hW' _ (ph1 h (r + 1) j).2
    convert this using 2
    · rw [bE, ← zetaSeriesCoefficient_smul]; congr 1; funext g
      rw [hat, ← h.W_apply, fourier_ballFourierTransform, WhittakerBallTestFunction, show om (Fv F v) (r + 1 + 0) (r + 1) = 1 from cyclicShift_self, one_mul, eb_zero_eq_self, Wf]
      push_cast; simp only [zero_mul, zpow_zero, zero_div, zero_sub]; ring
    · rw [aS, aE]; congr 1; funext g
      rw [LJ_zero_eq_apply_eb, CF.prim (t := r) C h, show -((((r + 1 + 0 + 1 : ℕ) : ℂ) - (r + 1 : ℕ)) / 2) = -(1 / 2) by push_cast; ring]
      have := normDetPow_add (1 / 2) (-(1 / 2)) g
      rw [add_neg_cancel, normDetPow_zero] at this
      simp only [zero_mul, pow_zero, Complex.ofReal_one]
      linear_combination (-(ℓ (σ.π g y) * W' g * (ph1 h (r + 1) j).1 (eA _ _ ᵥ* g.val))) * this
  let X := additiveActionData_row (m := r + 1) hs (r + 1 + d) 0
  have := functionalEquation_all_indices hc h1 hs (fe.resolve_right fun ⟨e, _⟩ => by omega).2 d 0 (by omega) _ ⟨ℓ, C.w, X.pf y (ph1 h (r + 1) j), rfl⟩ W' hW'
  have := congrArg (((qv v ^ ((d + 1 : ℕ) * (-j : ℤ)) * selfDualVolume₂ ψ ^ (r + 1) : ℝ) : ℂ) • ·) this
  simp only [← map_smul, aS, bS, ← zetaSeriesCoefficient_smul] at this ⊢
  convert this using 3 <;> funext g
  · have k := X.map_integratedAction_eq_integral y (ph1 h (r + 1) j) (ℓ ∘ₗ σ.π (om _ _ (r + 1) * eb _ 0 g))
    simp only [LinearMap.comp_apply] at k
    rw [RJ_zero_eq_apply_om_mul_eb, k]
    have o : ∀ z, ℓ (σ.π (om _ _ (r + 1) * eb _ 0 g) (σ.π (uu _ (r + 1 + d) 0 (rw' z)) y)) =
        ψ (z ⬝ᵥ ((g⁻¹).val *ᵥ e1 _ v)) * ℓ (σ.π (om _ _ (r + 1) * eb _ 0 g) y) := fun z => by
      rw [e0 g, whittaker_om_levi_uu_row C.w g _ (by omega) (by omega), superdiagonalSum_blockUnipotent (by omega), dif_pos (by omega), ← rw_e1 r.succ_pos z g]; rfl
    simp only [o, ← mul_assoc]
    rw [integral_mul_const, ← h.W_apply, fourier_ballFourierTransform, WhittakerBallTestFunction, Wf,
      show (((r + 1 + (d + 1) : ℕ) : ℂ) - (r + 1 : ℕ)) / 2 = (d + 1 : ℕ) / 2 by push_cast; ring]
    push_cast; ring
  obtain ⟨Λ, w, φ, rfl⟩ := m
  have I := (exists_LJ_Wf_eq_and_integrable (m := r + 1) (j := d + 1) hc h1 smooth_twoBlockInduced w (by omega) φ).choose_spec g |>.2
  have k : LeftSideUnipotentIntegral (d + 1) (fun g => Λ ((pd σ).π g φ)) g = (qv v ^ ((d + 1 : ℕ) * (-j : ℤ)) : ℝ) * nd (1 / 2) g *
      LeftSideUnipotentIntegral d (fun g => ℓ (σ.π g (X.pf y (ph1 h (r + 1) j)))) g := by
    rw [LeftSideUnipotentIntegral, (int_R _).1]
    refine (integral_prod _ ((int_R _).2 I)).trans ?_
    rw [LeftSideUnipotentIntegral, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have k := X.map_integratedAction_eq_integral y (ph1 h (r + 1) j) (ℓ ∘ₗ σ.π (eb _ 0 g * uu _ (r + 1) 0 (of x)))
    simp only [LinearMap.comp_apply, ← pi_mul] at k
    beta_reduce
    rw [k, int_1, ← integral_const_mul]
    congr 1; funext z
    have P := CF.prim (t := r + 1 + d) C h (eb _ 0 g * uu _ (r + 1) 0 (of (Fin.append x fun _ : Fin 1 => z)))
    rw [map_mul, blockEmbed_blockEmbed (by omega) (by omega), eb_uu_eq_uu_add (by omega) (by omega) (by omega) (by omega)] at P
    simp only [zero_add] at P
    have row : ∀ b : Fin (r + 1 + d + 1), (eA _ _ ᵥ* (eb (r + 1 + d + 1) 0 g * uu _ (r + 1) 0 (of (Fin.append x fun _ : Fin 1 => z))).val) b =
        if e : b.val < r + 1 then z ⟨b, e⟩ else (1 : Matrix _ _ (Fv F v)) (Fin.last _) b := fun b => by
      rw [MirabolicRankinSelberg.lastBasisVector_vecMul₂, ← emb_eq_eb_zero (by omega), ← lw_eq_uu (by omega), embed_mul_lowerUnipotent_val, Matrix.add_apply, upperLeftEmbedMatrix_apply, dif_neg (by simp; omega), lowerBlockMatrix_apply]
      split_ifs with p q q
      · rw [one_apply_ne (by simp [Fin.ext_iff]; omega), zero_add, show (⟨(Fin.last (r + 1 + d)).val - (r + 1), p.2.2⟩ : Fin (d + 1)) =
          Fin.natAdd d 0 from Fin.ext (by simp), of_apply, Fin.append_right]
      · exact (q p.1).elim
      · exact (p ⟨q, by simp, by simp⟩).elim
      · exact add_zero _
    have R := ballFourierTransform_append (m := r + 1) (d := d + 1) h hj r.succ_pos (z := z) (fun i => (row _).trans (dif_pos i.2)) fun i =>
      (congrArg _ ((row _).trans (dif_neg (by simp; omega)))).trans_le (IsIntegralMatrix₃.one _ _)
    refine (P.trans (congrArg _ R)).trans ?_
    rw [normDetPow_mul, nd_eq_of_det_eq (det_blockEmbed (by omega) g),
      nd_eq_of_det_eq (h := (1 : GG 0 v)) ((det_blockUnipotent₂ _).trans (by simp)), normDetPow_of_mem_integralGL _ (one_mem _), uu_eq_mul_split_rows (by omega), ← mul_assoc (eb _ _ _),
      show (of (Fin.append x fun _ : Fin 1 => z)).submatrix (Fin.castAdd 1) id = of x by ext; simp,
      show (of (Fin.append x fun _ : Fin 1 => z)).submatrix (Fin.natAdd d) id = rw' z by ext; simp [rw']]
    exact (fun a b c d : ℂ => (by ring : a * 1 * b * (c * d) = c * a * (d * b))) _ _ _ _
  rw [k, show -((((r + 1 + (d + 1) : ℕ) : ℂ) - (r + 1 : ℕ)) / 2) = 1 / 2 + -((((r + 1 + (d + 1) + 1 : ℕ) : ℂ) - (r + 1 : ℕ)) / 2) by
    push_cast; ring, normDetPow_add]
  push_cast; ring
def Z1 (Φ W' : GG (r + 1) v → ℂ) : ℤ → ℂ := Zs fun g => DualSideFourierFunction ψ Φ g * W' g * nd (r / 2) g
theorem key {σ : Rp (GG t v)} {π} {τ : Rp (GG (r + 1) v)} (g : IsIrreducibleGeneric ψ σ) (P : Pad ψ t σ π) (gτ : IsIrreducibleGeneric ψ τ) (l : r + 1 ≤ t)
    (h : Cond ψ c) {W W' A B A0 B0} (hW : W ∈ Wh σ ψ) (hW' : W' ∈ Wh τ ψ⁻¹) (fe : FormalFunctionalEquation ψ σ τ A B) (fe0 : FormalFunctionalEquation ψ π τ A0 B0) :
    ∀ᶠ j : ℕ in atTop, (∀ γ, WhittakerBallTestFunction (r + 1) W j γ ≠ 0 → vd γ = 0) → ∃ A' B' : ℂ[X], A' ≠ 0 ∧ B' ≠ 0 ∧ A0 * B' = A' * B0 ∧
      aeval Sh (A' * B) (Z1 (ψ := ψ) (WhittakerBallTestFunction (r + 1) W j) W') = ((selfDualVolume₂ ψ ^ (r + 1) * qv v ^ ((r + 1 : ℕ) * c) : ℝ) : ℂ) •
        aeval Sh (B' * A) (Zs fun γ => WhittakerBallTestFunction (r + 1) W j γ * W' γ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨ℓ, y, rfl, e⟩ := exists_eventually_whittakerModel_lift hc h1 g hW
  filter_upwards [e, eventually_ge_atTop (-c).toNat] with j ⟨f, 𝒲, m, C⟩ hj s
  obtain ⟨ρ0, s0, m0, A', B', a, b, e, fe'⟩ := exists_smooth_FEl_of_mem_Wh hc h1 g P gτ l fe0 _ m
  refine ⟨A', B', a, b, e, ?_⟩
  have u := zetaSeries_testFunction_eq_aeval hc h1 g.2.1.1 C m h (by omega) fe hW'
  have w := functionalEquation_all_indices hc h1 s0 fe' d 0 (by omega) _ m0 _ hW'
  rw [show bS ψ 0 𝒲 W' = ((qv v ^ (d * (-j : ℤ)) : ℝ) : ℂ) • Z1 (ψ := ψ) (WhittakerBallTestFunction (r + 1) (Wf σ.π ℓ y) j) W' by
    rw [bS, Z1, ← zetaSeriesCoefficient_smul]; congr 1; funext g
    rw [RJ_zero_eq_apply_om_mul_eb, C.dual' (add_comm _ _) h (by omega) s, show (r : ℂ) / 2 = ((r + 1 + d : ℕ) / 2 - d) +
      ((((r + 1 + d + 1 : ℕ) : ℂ) - (r + 1 : ℕ)) / 2 - 1) by push_cast; ring, normDetPow_add]
    simp only [zero_mul, pow_zero, Complex.ofReal_one]; ring] at w
  rw [show (fun γ => WhittakerBallTestFunction (r + 1) (Wf σ.π ℓ y) j γ * W' γ * nd (d / 2 - 1) γ) = fun γ => WhittakerBallTestFunction (r + 1) (Wf σ.π ℓ y) j γ * W' γ from
    funext fun γ => by
      by_cases z : WhittakerBallTestFunction (r + 1) (Wf σ.π ℓ y) j γ = 0
      · simp [z]
      · rw [nd, norm_det_eq_zpow_neg_detValuation, s γ z]; simp, Complex.ofReal_mul, mul_smul] at u
  apply smul_right_injective _ (qC (v := v) (d * (-j : ℤ)))
  simp only [map_smul] at u w
  simp only [mul_comm A', map_mul, Module.End.mul_apply, ← map_smul (aeval Sh B), w, ← map_smul (aeval Sh B'), u]
  rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply]
omit hc h1 in
theorem z2_bd {Φ W' : GG n v → ℂ} (s : ∀ γ, Φ γ ≠ 0 → vd γ = 0) : Bd (Zs fun γ => Φ γ * W' γ) := ⟨0, fun k hk => by
  refine integral_eq_zero_of_ae (.of_forall fun g => ?_)
  simp only [Pi.zero_apply]
  split_ifs with e
  · rw [show Φ g = 0 from by_contra fun z => by have := s g z; omega, zero_mul]
  · rfl⟩
omit hc h1 in
theorem shift_polynomial_cancel {a b : ℤ → ℂ} {κ : ℂ} {P Q P' Q' : ℂ[X]} (h : Bd b) (h0 : b ≠ 0) (k0 : κ ≠ 0) (e : aeval Sh P a = κ • aeval Sh Q b)
    (e' : aeval Sh P' a = κ • aeval Sh Q' b) : P' * Q = P * Q' := sub_eq_zero.1 (h.tf h0 (by
  apply smul_right_injective _ k0
  simp only [map_sub, map_mul, LinearMap.sub_apply, Module.End.mul_apply, smul_sub, smul_zero]
  rw [← map_smul (aeval Sh P'), ← map_smul (aeval Sh P), ← e, ← e', ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, mul_comm, sub_self]))
theorem pad_c {t'} {σ : Rp (GG t v)} {π} {σ' : Rp (GG t' v)} {π'} {τ : Rp (GG r v)} {γ δ γ' δ'} (g : IsIrreducibleGeneric ψ σ) (g' : IsIrreducibleGeneric ψ σ')
    (gτ : IsIrreducibleGeneric ψ τ) (P : Pad ψ t σ π) (P' : Pad ψ t' σ' π') (l : r ≤ t) (l' : r ≤ t') :
    IsRationalGammaFactor ψ σ τ γ → IsRationalGammaFactor ψ π τ δ → IsRationalGammaFactor ψ σ' τ γ' → IsRationalGammaFactor ψ π' τ δ' → δ * γ' = δ' * γ := by
  rintro ⟨A, B, a, b, fe, rfl⟩ ⟨A0, B0, a0, b0, fe0, rfl⟩ ⟨A1, B1, a1, b1, fe1, rfl⟩ ⟨A2, B2, a2, b2, fe2, rfl⟩
  obtain ⟨W, hW, W', hW', W0, h0, e⟩ := tf hc h1 g g' gτ l l'
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero gτ.1.ne'
  obtain ⟨c, h⟩ := exists_conductor ψ hc h1
  obtain ⟨j, ⟨e1, s, z⟩, k, k'⟩ := (e.and ((key hc h1 g P gτ l h hW h0 fe fe0).and (key hc h1 g' P' gτ l' h hW' h0 fe1 fe2))).exists
  obtain ⟨A', B', a', b', r1, k⟩ := k s
  obtain ⟨A'', B'', a'', b'', r2, k'⟩ := k' (e1 ▸ s)
  rw [← e1] at k'
  have n0 : ((selfDualVolume₂ ψ ^ (r + 1) * qv v ^ ((r + 1 : ℕ) * c) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_mul]; exact mul_ne_zero (Ja.selfDualVolume_pow_ne_zero hc h1 _) (qC _)
  have := sub_eq_zero.2 (shift_polynomial_cancel (z2_bd s) (fun c => z (congrFun c 0)) n0 k k')
  have inj := fun {x} => RatFunc.algebraMap_ne_zero (K := ℂ) (x := x)
  have p : B0 * B1 * (A2 * A) = B2 * B * (A0 * A1) := mul_left_cancel₀ (mul_ne_zero a' a'') (by
    linear_combination (A0 * A2) * this - (A'' * B1 * A * A2) * r1 + (A' * B * A1 * A0) * r2)
  have p := congrArg (algebraMap ℂ[X] (RatFunc ℂ)) p
  simp only [map_mul] at p
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero g.1.ne'
  obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero g'.1.ne'
  have := inj a; have := inj a0; have := inj a1; have := inj a2
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, map_pow]
  field_simp
  linear_combination (RatFunc.C (centralCharacterNegOne τ)) ^ (t + t' + 1) * p
end LocalHarmonicAnalysis.RankinSelbergGammaFactors
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.RankinSelbergGammaFactors
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL MirabolicRankinSelberg E2 MeasureTheory.Measure X
open AutomorphicComparison (Rp)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {j : ℕ} {ψ : AddChar (Fv F v) Circle} {c : ℤ}
theorem near_inv {a b : Fv F v} {ε : ℝ} (e : a * b = 1) (h : ε < 1) (l : ‖a - 1‖ ≤ ε) : ‖b - 1‖ ≤ ε := by
  have : ‖a‖ = 1 := by
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := a - 1) (y := 1) (by rw [norm_one]; exact (l.trans_lt h).ne)
    rwa [sub_add_cancel, norm_one, max_eq_right (l.trans h.le)] at this
  rw [← one_mul ‖_‖, ← this, ← norm_mul, mul_sub, e, mul_one, norm_sub_rev]; exact l
theorem ballIndicator_inv_rank_one (hj : 0 < j) (g : GG 1 v) : (bl (e1 1 v) (-j)).1 ((g⁻¹).val *ᵥ e1 1 v) = (bl (e1 1 v) (-j)).1 (eA 1 _ ᵥ* g.val) := by
  have l : qv v ^ (-j : ℤ) < 1 := zpow_lt_one_of_neg₀ (one_lt_residueCard₇ v) (by omega)
  have e : g.val 0 0 * (g⁻¹).val 0 0 = 1 := by simpa only [mul_apply, Fin.sum_univ_one, one_apply_eq] using congrFun (congrFun g.mul_inv 0) 0
  have a : ((g⁻¹).val *ᵥ e1 1 v) 0 = (g⁻¹).val 0 0 := by simp only [mulVec, dotProduct, Fin.sum_univ_one, e1]; simp
  have b : (eA 1 _ ᵥ* g.val) 0 = g.val 0 0 := MirabolicRankinSelberg.lastBasisVector_vecMul₂ (k := 0) _ _
  refine if_congr ?_ rfl rfl
  simp only [pi_norm_le_iff_of_nonneg (residueCard_zpow_pos _).le, Fin.forall_fin_one, Pi.sub_apply, show e1 1 v 0 = 1 from if_pos rfl]
  rw [← a, ← b] at e
  exact ⟨near_inv ((mul_comm _ _).trans e) l, near_inv e l⟩
theorem SF_rank_one (h : Cond ψ c) (hj : 0 < j) (w : ℂ) (g : GG 1 v) : DualSideFourierFunction (r := 0) ψ (WhittakerBallTestFunction (t := 1) 1 (fun _ => w) j) g =
    nd (-1) g * w * (h.W (bl (e1 1 v) (-j))).1 (-((g⁻¹).val *ᵥ e1 1 v)) := by
  have a : ∀ᵐ ξ ∂integralVectorHaar 1 v, ξ 0 ≠ 0 := by rw [vectorVolume_eq_pi]; exact ae_eval_ne _ 0 0
  have := vec_integral_vecMul (integralVectorHaar 1 v) g fun x => (bl (e1 1 v) (-j)).1 x * ψ (x ⬝ᵥ -((g⁻¹).val *ᵥ e1 1 v))
  rw [h.W_apply, mul_right_comm, show nd (-1) g = ((‖g.val.det‖⁻¹ : ℝ) : ℂ) by simp [nd, Complex.cpow_neg], ← this,
    ← integral_mul_const]
  refine integral_congr_ae (a.mono fun ξ x => ?_)
  have e : eA 1 _ ᵥ* (gx (r := 0) ξ).val = ξ := funext fun i => by
    rw [MirabolicRankinSelberg.lastBasisVector_vecMul₂ (k := 0), gx, Units.val_mul, mul_shiftPermutation_apply, cG_val x, cM_apply, if_pos (Subsingleton.elim (α := Fin 1) _ _), Subsingleton.elim (α := Fin 1) i 0]; rfl
  simp only [WhittakerBallTestFunction, ballIndicator_inv_rank_one hj, Units.val_mul, ← vecMul_vecMul, e]
  rw [dotProduct_neg, ← dotProduct_mulVec, mulVec_mulVec, Units.mul_inv, one_mulVec, AddChar.inv_apply,
    show ξ ⬝ᵥ e1 1 v = ξ (Fin.last 0) by simp [dotProduct, e1]]
  ring
theorem pad_one (hc : Continuous ψ) (h1 : ψ ≠ 1) {π γ δ} (P : Pad ψ 1 (triv _) π) :
    IsRationalGammaFactor ψ (triv (GG 1 v)) (triv (GG 1 v)) γ → IsRationalGammaFactor ψ π (triv (GG 1 v)) δ → δ = γ * γ := by
  rintro ⟨A, B, a, b, fe, rfl⟩ ⟨A0, B0, a0, b0, fe0, rfl⟩
  have g := isIrreducibleGeneric_trivial_gl_one hc h1
  obtain ⟨W, hW, _, -, W0, h0, e⟩ := tf hc h1 g g g le_rfl le_rfl
  obtain ⟨c, (h : Cond ψ c)⟩ := exists_conductor ψ hc h1
  obtain ⟨j, ⟨⟨-, s, z⟩, k⟩, hj⟩ := ((e.and (key (r := 0) hc h1 g P g le_rfl h hW h0 fe fe0)).and (eventually_gt_atTop 0)).exists
  obtain ⟨A', B', a', b', r1, k⟩ := k s
  obtain ⟨_, fe⟩ := fe.resolve_left fun a => lt_irrefl _ a.1
  have u := fe W hW W0 h0 _ (bl (e1 1 v) (-j)).2
  obtain ⟨w, rfl⟩ : ∃ w, W = fun _ => w := let ⟨Λ, _, y, e⟩ := hW; ⟨Λ y, e⟩
  obtain ⟨w0, rfl⟩ : ∃ w, W0 = fun _ => w := let ⟨Λ, _, y, e⟩ := h0; ⟨Λ y, e⟩
  have e1' : aE (fun _ => w) (fun _ => w0) (bl (e1 1 v) (-j)).1 = Zs fun γ => WhittakerBallTestFunction (t := 1) 1 (fun _ => w) j γ * (fun _ : GG 1 v => w0) γ := by
    rw [aE]; congr 1; funext g; rw [WhittakerBallTestFunction, ballIndicator_inv_rank_one hj]; ring
  have e2 : bE ψ (fun _ => w) (fun _ => w0) (bl (e1 1 v) (-j)).1 = (selfDualVolume₂ ψ : ℂ) • Z1 (r := 0) (ψ := ψ) (WhittakerBallTestFunction (t := 1) 1 (fun _ => w) j) fun _ => w0 := by
    let m : GG 1 v := dg fun _ => -1
    have km : m ∈ IntegralGLSubgroup v (Fin 1) := mem_integralGL_iff_norm_det.2 ⟨fun a b => by simp [m, diagonalGL_val, Subsingleton.elim a b], by simp [m, diagonalGL_val]⟩
    funext k
    rw [bE, ← add_zero k, ← valuationDet_eq_zero_of_integral km, ← Zs_mul_right_eq_shift, valuationDet_eq_zero_of_integral km, add_zero, Z1, ← zetaSeriesCoefficient_smul]
    · congr 1; funext g
      rw [SF_rank_one h hj, hat, ← h.W_apply, normDetPow_mul, normDetPow_of_mem_integralGL _ km, _root_.mul_inv_rev, Units.val_mul, ← mulVec_mulVec,
        show ∀ x, (m⁻¹).val *ᵥ x = -x from fun x => funext fun i => by
          rw [show m⁻¹ = m from inv_eq_of_mul_eq_one_right (Units.ext (by simp [m, diagonalGL_val])), diagonalGL_val, mulVec_diagonal]; simp]
      simp [normDetPow_zero]; ring
    · exact (continuous_const.mul (continuous_const.mul ((h.W _).2.1.continuous.comp
        (Units.continuous_coe_inv.matrix_mulVec continuous_const)))).mul (continuous_normDetPow _)
    · intro u hu g
      rw [show u = 1 from Units.ext (Matrix.ext fun a b => hu a b (Subsingleton.elim b a).le), one_mul]
  have s2 : (selfDualVolume₂ ψ : ℂ) * ((selfDualVolume₂ ψ ^ (0 + 1) * qv v ^ ((0 + 1 : ℕ) * c) : ℝ) : ℂ) = 1 := by
    have := selfDualVolume_sq_mul_zpow h
    rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← this]; simp; ring
  rw [e1', e2, map_smul] at u
  have := (z2_bd s).tf (fun c => z (congrFun c 0)) (p := A' * B * B - A * (B' * A)) (by
    rw [map_sub, LinearMap.sub_apply, map_mul _ (A' * B), Module.End.mul_apply, ← u, map_smul, ← Module.End.mul_apply, ← map_mul,
      mul_comm (A' * B), map_mul _ A (A' * B), Module.End.mul_apply, k, map_smul, smul_smul, s2, one_smul, map_mul _ A,
      Module.End.mul_apply, sub_self])
  have p : B0 * (A * A) = B * B * A0 := mul_left_cancel₀ a' (by linear_combination (-A0) * this - (A * A) * r1)
  have p := congrArg (algebraMap ℂ[X] (RatFunc ℂ)) p
  simp only [map_mul] at p
  have inj := fun {x} => RatFunc.algebraMap_ne_zero (K := ℂ) (x := x)
  have := inj a; have := inj a0
  rw [sgn_eq (isOfWhittakerType_of_irreducibleGeneric hc h1 g) (c := 1) fun y => (one_smul _ _).symm]
  simp only [one_pow, map_one]
  field_simp
  linear_combination p
theorem axP (hc : Continuous ψ) (h1 : ψ ≠ 1) : AxP ψ (Pad ψ) :=
  ⟨fun _ _ g => pad_ex hc h1 g, fun _ _ _ _ P => ⟨P.1, P.2.1⟩, fun _ _ _ _ _ _ _ _ _ g P l s f f' => pad_a hc h1 g P l s f f',
    fun _ _ _ _ _ _ _ _ _ _ _ _ g g' gτ P P' l l' => pad_c hc h1 g g' gτ P P' l l', fun _ _ _ P => pad_one hc h1 P⟩
end LocalHarmonicAnalysis.RankinSelbergGammaFactors
end
end
section
namespace LocalHarmonicAnalysis
theorem j31 : AutomorphicRepresentationsGL.RankinSelbergGammaMultiplicative := RankinSelbergGammaFactors.jpss_gamma_multiplicativity_of (fun _ _ h => RankinSelbergGammaFactors.X.axA h.1 h.2) fun _ _ h => ⟨_, RankinSelbergGammaFactors.axP h.1 h.2⟩
end LocalHarmonicAnalysis
end
