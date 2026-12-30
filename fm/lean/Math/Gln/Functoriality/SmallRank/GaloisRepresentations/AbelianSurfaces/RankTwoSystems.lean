import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.SystemDefs
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Main
import Gln.Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.ImaginaryQuadraticHeckeCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.BigImage
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.InertPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.Adequacy
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField Topology
open EllipticTateModule (IsOpenKernelHom ez um IsComplexConjugation₄ SplC normOfPlaceUnder IsQuadraticExtensionFld Full)
open scoped Classical Matrix Pointwise
noncomputable section
namespace AbelianSurfaceModularity.RankTwoSystemDeterminantField
variable {l : ℕ} [Fact l.Prime]
lemma zc : Continuous (zq l) := (continuous_algebraMap ℚ_[l] (Ql l)).comp continuous_subtype_val
lemma zi : Function.Injective (zq l) := fun _ _ e => Subtype.ext ((algebraMap ℚ_[l] (Ql l)).injective e)
lemma gle {k k' : Fld} (h : k ≤ k') : Gal k' ≤ Gal k := fun _ hg => mem_Gal.2 fun x hx => mem_Gal.1 hg x (h hx)
lemma padicCyclotomic_inv (g : G) : ez l g⁻¹ = (ez l g)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← EllipticTateModule.ComplexConjugationCMFields.padicCyclotomic_mul₂, inv_mul_cancel]
  exact map_one (cyclotomicCharacter Qb l)
def th (s : Rep 2 ℤ_[l]) (g : G) : ℤ_[l]ˣ := Matrix.GeneralLinearGroup.det (s g) * (ez l g)⁻¹
def om (s : Rep 2 ℤ_[l]) (g : G) : (Ql l)ˣ := Units.map (zq l).toMonoidHom (th s g)
lemma th_one (s : Rep 2 ℤ_[l]) (g : G) : th s g = 1 ↔ (s g).val.det = ez l g := by
  rw [th, mul_inv_eq_one, Units.ext_iff]; rfl
lemma th_hom {H : Subgroup G} {s : Rep 2 ℤ_[l]} (h : IsHom H s) : IsHom H (th s) := fun a ha b hb => by
  simp only [th, h a ha b hb, map_mul, EllipticTateModule.ComplexConjugationCMFields.padicCyclotomic_mul₂, mul_inv]
  exact mul_mul_mul_comm _ _ _ _
lemma detDivCyclotomic_val (s : Rep 2 ℤ_[l]) (g : G) : (om s g : Ql l) = zq l ((s g).val.det * (ez l g⁻¹ : ℤ_[l])) := by
  rw [padicCyclotomic_inv]; rfl
lemma eq_one_of_detDivCyclotomic_eq_one {s : Rep 2 ℤ_[l]} {g : G} (h : om s g = 1) : th s g = 1 :=
  Units.ext (zi (by simpa [om] using congrArg Units.val h))
lemma r1v (χ : G → (Ql l)ˣ) (g : G) (i j : Fin 1) : (WeilDeligneTheory.r1 χ g).val i j = (χ g : Ql l) := by
  obtain rfl := Subsingleton.elim i 0
  obtain rfl := Subsingleton.elim j 0
  simp [WeilDeligneTheory.r1, TensorProductLifting.dg]
lemma r1_hom {H : Subgroup G} {χ : G → (Ql l)ˣ} (h : IsHom H χ) : IsHom H (WeilDeligneTheory.r1 χ) := fun a ha b hb => by
  ext i j
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one, r1v, r1v, r1v, h a ha b hb]
  obtain rfl := Subsingleton.elim i 0
  obtain rfl := Subsingleton.elim j 0
  simp
variable {k M : Fld} {a d : Ideal Zb → M} {B : Finset ℕ} {lam : M →+* ℚ_[l]} {s : Rep 2 ℤ_[l]}
lemma Rp_r1_om_of_M2 (h : M2 k M a d B lam s) : IsContinuousFinitelyRamified k (WeilDeligneTheory.r1 (om s)) := by
  have c1 : ContinuousOn (fun g => (s g).val.det) (Gal k : Set G) := (continuous_id.matrix_det).comp_continuousOn h.cont
  have c2 : Continuous (fun g : G => (ez l g⁻¹ : ℤ_[l])) := EllipticTateModule.InertiaCyclotomicReciprocity.continuous_ez.comp continuous_inv
  have c3 : ContinuousOn (fun g => (om s g : Ql l)) (Gal k : Set G) := by
    simp only [detDivCyclotomic_val]
    exact zc.comp_continuousOn (c1.mul c2.continuousOn)
  refine ⟨r1_hom fun a ha b hb => ?_, ?_, insert l B, fun P hP off g hg => ?_⟩
  · have := th_hom h.hom a ha b hb
    simp [om, this]
  · refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    simpa only [r1v] using c3
  · have ho : Off B P := fun p h h' => off p (by simp [h]) h'
    have lP := off l (by simp) (Fact.out)
    have e1 := (h.frob P hP ho lP).1 g hg
    have e2 : ez l g = 1 := Units.ext (Subtype.ext ((algebraMap ℚ_[l] (Ql l)).injective
      ((LocalLiftingRing.B.cyclotomicChar_eq_one_of_mem_inertia hP lP hg.1).trans (by simp))))
    have : om s g = 1 := by simp [om, th, e1, e2]
    ext i j
    rw [r1v, this]
    obtain rfl := Subsingleton.elim i j
    simp
theorem cut (hF : T.UnramifiedAtLFiniteOrder) (hk : TR k) (h : M2 k M a d B lam s) :
    ∃ k' : Fld, k ≤ k' ∧ TR k' ∧ SolStep k k' ∧ ∀ g ∈ Gal k', (s g).val.det = ez l g := by
  have typ : HasInertiaType k (om s) 0 := fun P hP lP g hg => by
    have := (th_one s g).2 (h.ine P hP lP g hg)
    simp [om, this]
  obtain ⟨-, N, fN, hN⟩ := (hF l k (om s) hk.1).1 (Rp_r1_om_of_M2 h) typ
  let f : Gal k →* ℤ_[l]ˣ := MonoidHom.mk' (fun g => th s g) fun a b => th_hom h.hom a a.2 b b.2
  let H : Subgroup G := f.ker.map (Gal k).subtype
  have mH : ∀ g, g ∈ H ↔ g ∈ Gal k ∧ th s g = 1 := fun g => by
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2, hx⟩
    · rintro ⟨a, b⟩
      exact ⟨⟨g, a⟩, b, rfl⟩
  have := hk.1
  have le : Gal (k ⊔ N) ≤ H := fun g hg => by
    have a : g ∈ Gal k := gle le_sup_left hg
    exact (mH g).2 ⟨a, eq_one_of_detDivCyclotomic_eq_one (hN g ⟨a, gle le_sup_right hg⟩)⟩
  obtain ⟨E, fE, eE⟩ := TotallyRealModularity.SLTwoPerfect.fix H le
  have kE : k ≤ E := TotallyRealModularity.SLTwoPerfect.gal_le (by rw [eE]; exact fun g hg => ((mH g).1 hg).1)
  have e2 : (Gal E).subgroupOf (Gal k) = f.ker := by
    rw [eE]; exact Subgroup.comap_map_eq_self_of_injective Subtype.val_injective _
  refine ⟨E, kE, TotallyRealModularity.SLTwoPerfect.tr_of fE fun c hc => ?_, ⟨kE, fE, ?_⟩, fun g hg => (th_one s g).1 ((mH g).1 (eE ▸ hg)).2⟩
  · rw [eE, mH]
    refine ⟨TotallyRealModularity.SLTwoPerfect.cc_mem hk hc, (th_one s c).2 ?_⟩
    rw [h.odd c hc, EllipticTateModule.ComplexConjugationCMFields.ez_eq_neg_one_of_Cc hc]; rfl
  · rw [e2]
    exact ⟨inferInstance, Group.isSolvable_of_isSolvable_injective (QuotientGroup.kerLift_injective f)⟩
def fe (k k' : Fld) (P : Ideal Zb) : ℕ := Nat.log (normOfPlaceUnder k P) (normOfPlaceUnder k' P)
variable {k' : Fld}
lemma qP_eq_qP_pow_fe [NumberField k] [NumberField k'] (h : k ≤ k') {P : Ideal Zb} (hP : P.IsMaximal) : normOfPlaceUnder k' P = normOfPlaceUnder k P ^ fe k k' P := by
  have q1 : 1 < normOfPlaceUnder k P := (WeilDeligneTheory.weil.phi (AutomorphicRepresentationsGL.ptk k P hP)).2.2.1
  rw [fe, EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.qP_eq_qP_pow_fd h P hP, Nat.log_pow q1]
lemma fr_pow [NumberField k] [NumberField k'] (h : k ≤ k') {P : Ideal Zb} (hP : P.IsMaximal) {φ φ' : G} (f : IsFrob k P φ)
    (f' : IsFrob k' P φ') : (φ ^ fe k k' P)⁻¹ * φ' ∈ Ine P ⊓ Gal k := by
  refine Subgroup.mem_inf.2 ⟨?_, (Gal k).mul_mem ((Gal k).inv_mem ((Gal k).pow_mem f.1 _)) (gle h f'.1)⟩
  have key : ∀ y, Ideal.Quotient.mk P (φ ^ fe k k' P • y) = Ideal.Quotient.mk P y ^ normOfPlaceUnder k' P := fun y => by
    have := Ideal.Quotient.eq.2 (PolarisedDeformation.ke.frob_pow f (fe k k' P) y)
    rw [map_pow] at this
    rw [qP_eq_qP_pow_fe h hP]
    exact this
  have q1 : 1 < normOfPlaceUnder k' P := (WeilDeligneTheory.weil.phi (AutomorphicRepresentationsGL.ptk k' P hP)).2.2.1
  show ∀ x, ((φ ^ fe k k' P)⁻¹ * φ') • x - x ∈ P
  intro x
  have := hP.isPrime
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have a : φ ^ fe k k' P • (((φ ^ fe k k' P)⁻¹ * φ') • x - x) = φ' • x - φ ^ fe k k' P • x := by simp [smul_sub, smul_smul]
  have b := key (((φ ^ fe k k' P)⁻¹ * φ') • x - x)
  rw [a, map_sub, key x, Ideal.Quotient.eq.2 (f'.2 x), map_pow] at b
  have b' : Ideal.Quotient.mk P (((φ ^ fe k k' P)⁻¹ * φ') • x - x) ^ normOfPlaceUnder k' P = 0 := by rw [← b]; exact sub_self _
  exact (pow_eq_zero_iff (by omega)).1 b'
end AbelianSurfaceModularity.RankTwoSystemDeterminantField
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField Topology
open EllipticTateModule (IsOpenKernelHom ez um IsComplexConjugation₄ SplC normOfPlaceUnder IsQuadraticExtensionFld Full)
open TotallyRealModularity.ResidualImagePowerSums (ps ps_map ps_eq ps_int)
open scoped Classical Matrix Pointwise
noncomputable section
namespace AbelianSurfaceModularity.RankTwoSystemDeterminantField
lemma cay {R : Type} [CommRing R] (A : SquareMatrix₄ 2 R) : A * A = A.trace • A - A.det • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.trace_fin_two, Matrix.det_fin_two, Fin.sum_univ_two] <;> ring
lemma trace_pow_two_by_two {R : Type} [CommRing R] (A : SquareMatrix₄ 2 R) : ∀ n, (A ^ n).trace = ps A.trace A.det n
  | 0 => by simp [ps, Matrix.trace_one]
  | 1 => by simp [ps]
  | n + 2 => by
    rw [ps, ← trace_pow_two_by_two A (n + 1), ← trace_pow_two_by_two A n, pow_add, pow_two, cay, mul_sub, Matrix.trace_sub, mul_smul_comm, mul_smul_comm,
      Matrix.trace_smul, Matrix.trace_smul, mul_one, ← pow_succ, smul_eq_mul, smul_eq_mul]
variable {l : ℕ} [Fact l.Prime] {k k' M : Fld} {a d : Ideal Zb → M} {B : Finset ℕ} {lam : M →+* ℚ_[l]} {s : Rep 2 ℤ_[l]}
lemma s_pow {H : Subgroup G} (h : IsHom H s) (h1 : s 1 = 1) {g : G} (hg : g ∈ H) : ∀ n, s (g ^ n) = s g ^ n
  | 0 => by simpa using h1
  | n + 1 => by rw [pow_succ, pow_succ, h _ (H.pow_mem hg n) _ hg, s_pow h h1 hg n]
lemma cq (x : ℤ_[l]) : ((x : ℤ_[l]) : ℚ_[l]) = PadicInt.Coe.ringHom x := rfl
lemma pw [NumberField k] [NumberField k'] (h : M2 k M a d B lam s) (le : k ≤ k') {P : Ideal Zb} (hP : P.IsMaximal) (o : Off B P)
    (lP : (l : Zb) ∉ P) {φ' : G} (f' : IsFrob k' P φ') : (((s φ').val.det : ℤ_[l]) : ℚ_[l]) = lam (d P ^ fe k k' P) ∧
      (((s φ').val.trace : ℤ_[l]) : ℚ_[l]) = lam (ps (a P) (d P) (fe k k' P)) := by
  obtain ⟨φ, f⟩ := EllipticTateModule.ine.2.2.1 k P inferInstance hP
  have u := (h.frob P hP o lP).1 _ (fr_pow le hP f f')
  have m := (Subgroup.mem_inf.1 (fr_pow le hP f f')).2
  have e : s φ' = s φ ^ fe k k' P := by
    have : φ' = φ ^ fe k k' P * ((φ ^ fe k k' P)⁻¹ * φ') := by simp
    rw [this, h.hom _ ((Gal k).pow_mem f.1 _) _ m, u, mul_one, s_pow h.hom (TotallyRealModularity.ResidualImagePowerSums.rho_one h.hom) f.1]
  obtain ⟨e1, e2⟩ := (h.frob P hP o lP).2 φ f
  rw [e, Units.val_pow_eq_pow_val, Matrix.det_pow, trace_pow_two_by_two, cq, cq, map_pow, ps_map, map_pow, ps_map, ← e1, ← e2]
  exact ⟨rfl, rfl⟩
lemma dq [NumberField k] [NumberField k'] (h : M2 k M a d B lam s) (le : k ≤ k') (hd : ∀ g ∈ Gal k', (s g).val.det = ez l g)
    {P : Ideal Zb} (hP : P.IsMaximal) (o : Off B P) (lP : (l : Zb) ∉ P) : d P ^ fe k k' P = (normOfPlaceUnder k P : M) ^ fe k k' P := by
  obtain ⟨φ, f⟩ := EllipticTateModule.ine.2.2.1 k' P inferInstance hP
  have e := (pw h le hP o lP f).1
  rw [hd φ f.1, TotallyRealModularity.ResidualImagePowerSums.ez_eq_qP_of_isFrob inferInstance hP lP f, qP_eq_qP_pow_fe le hP] at e
  refine lam.injective (e.symm.trans ?_)
  simp
def ap (k k' : Fld) (a d : Ideal Zb → M) (P : Ideal Zb) : M :=
  if d P ^ fe k k' P = (normOfPlaceUnder k P : M) ^ fe k k' P then ps (a P) (d P) (fe k k' P) else 0
lemma det_all [NumberField k] [NumberField k'] {l₁ : ℕ} [Fact l₁.Prime] {lam₁ : M →+* ℚ_[l₁]} {s₁ : Rep 2 ℤ_[l₁]}
    (h₁ : M2 k M a d B lam₁ s₁) (hd : ∀ g ∈ Gal k', (s₁ g).val.det = ez l₁ g) (h : M2 k M a d B lam s) (le : k ≤ k') :
    ∀ g ∈ Gal k', (s g).val.det = ez l g := fun g hg => by
  have c : Continuous fun g : Gal k' => (s (g⁻¹ : Gal k')).val :=
    (h.cont.mono (SetLike.coe_subset_coe.2 (gle le))).domRestrict.comp continuous_inv
  have hZ : IsClosed {g : Gal k' | (s (g⁻¹ : Gal k')).val.det = ez l (g⁻¹ : Gal k')} :=
    isClosed_eq c.matrix_det (EllipticTateModule.InertiaCyclotomicReciprocity.continuous_ez.comp (continuous_subtype_val.comp continuous_inv))
  have all := EllipticTateModule.ImaginaryQuadraticHeckeChar.mem_of_isClosed_of_frobenius_inv_mem (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) (k := k') (insert l (insert l₁ (B.filter Nat.Prime)))
    (by simp +contextual [(Fact.out : l.Prime), (Fact.out : l₁.Prime)]) hZ fun P hP off φ hφ => by
      have ho : Off B P := fun p h h' => off p (by simp [h, h'])
      have lP := off l (by simp)
      have l₁P := off l₁ (by simp)
      simp only [Set.mem_ofPred_eq, inv_inv]
      rw [TotallyRealModularity.ResidualImagePowerSums.ez_eq_qP_of_isFrob inferInstance hP lP hφ]
      refine Subtype.ext ?_
      have e := (pw h le hP ho lP hφ).1
      rw [dq h₁ le hd hP ho l₁P] at e
      refine e.trans ?_
      rw [qP_eq_qP_pow_fe le hP]
      simp
  have := all (⟨g, hg⟩ : Gal k')⁻¹
  simpa using this
lemma mb [NumberField k] [NumberField k'] (h : M2 k M a d B lam s) (le : k ≤ k') (hd : ∀ g ∈ Gal k', (s g).val.det = ez l g) :
    TotallyRealModularity.LatticeSystemMember k' M (ap k k' a d) B lam s where
  hom := fun x hx y hy => h.hom x (gle le hx) y (gle le hy)
  cont := h.cont.mono (SetLike.coe_subset_coe.2 (gle le))
  det := hd
  frob := fun P hP o lP => ⟨fun g hg => (h.frob P hP o lP).1 g (inf_le_inf_left _ (gle le) hg), fun φ f => by
    rw [ap, if_pos (dq h le hd hP o lP)]
    exact (pw h le hP o lP f).2⟩
  ord := fun P hP lP => by
    obtain ⟨X, x, y, -⟩ := h.od P hP lP
    exact ⟨X, fun g hg => x g (inf_le_inf_left _ (gle le) hg), fun g hg => y g (inf_le_inf_left _ (gle le) hg)⟩
lemma sqrt_pow_eq_pow_sqrt (x : ℝ) (f : ℕ) (hx : 0 ≤ x) : √(x ^ f) = √x ^ f := by
  induction f with
  | zero => simp
  | succ n ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hx n), ih, pow_succ]
lemma cf [NumberField k] [NumberField k'] (hC : IsIntegralPureCoefficients k M a d B) (le : k ≤ k') : IsIntegralPureCoefficients k' M (ap k k' a d) (fun P => normOfPlaceUnder k' P) B := by
  refine ⟨hC.1, fun P => ⟨?_, by simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ M (normOfPlaceUnder k' P : ℤ)))⟩, fun P hP o σ α e => ?_⟩
  · rw [ap]
    split_ifs
    · exact ps_int (hC.2.1 P).1 (hC.2.1 P).2 _
    · exact isIntegral_zero
  have hq := qP_eq_qP_pow_fe le hP
  rw [ap] at e
  split_ifs at e with e0
  · obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (σ (a P) ^ 2 - 4 * σ (d P)) (n := 2) two_pos
    set A := σ (a P)
    set D := σ (d P)
    have b1 : ((A + w) / 2) ^ 2 - A * ((A + w) / 2) + D = 0 := by linear_combination hw / 4
    have b2 : ((A - w) / 2) ^ 2 - A * ((A - w) / 2) + D = 0 := by linear_combination hw / 4
    have n1 := hC.2.2 P hP o σ _ b1
    have n2 := hC.2.2 P hP o σ _ b2
    have eA : A = (A + w) / 2 + (A - w) / 2 := by ring
    have eD : D = (A + w) / 2 * ((A - w) / 2) := by linear_combination hw / 4
    generalize (A + w) / 2 = x at *
    generalize (A - w) / 2 = y at *
    have e1 : σ (ps (a P) (d P) (fe k k' P)) = x ^ fe k k' P + y ^ fe k k' P := by
      rw [ps_map, ← ps_eq, ← eA, ← eD]
    have e2 : σ ((fun P => (normOfPlaceUnder k' P : M)) P) = x ^ fe k k' P * y ^ fe k k' P := by
      show σ (normOfPlaceUnder k' P : M) = _
      rw [hq, Nat.cast_pow, ← e0, map_pow, ← mul_pow, ← eD]
    rw [e1, e2] at e
    have fac : (α - x ^ fe k k' P) * (α - y ^ fe k k' P) = 0 := by linear_combination e
    have nrm : ∀ z : ℂ, ‖z‖ = √(normOfPlaceUnder k P) → ‖z ^ fe k k' P‖ = √(normOfPlaceUnder k' P) := fun z h => by
      rw [norm_pow, h, hq, Nat.cast_pow, sqrt_pow_eq_pow_sqrt _ _ (Nat.cast_nonneg _)]
    rcases mul_eq_zero.1 fac with h | h
    · rw [sub_eq_zero.1 h]; exact nrm _ n1
    · rw [sub_eq_zero.1 h]; exact nrm _ n2
  · have e3 : α ^ 2 = -(normOfPlaceUnder k' P : ℂ) := by
      simp only [map_zero, zero_mul, sub_zero, map_natCast] at e
      linear_combination e
    have n : ‖α‖ ^ 2 = normOfPlaceUnder k' P := by rw [← norm_pow, e3, norm_neg, Complex.norm_natCast]
    rw [← n, Real.sqrt_sq (norm_nonneg _)]
lemma rp (h : M2 k M a d B lam s) : IsContinuousFinitelyRamified k (up s) := by
  refine ⟨fun x hx y hy => ?_, ?_, insert l B, fun P hP off g hg => ?_⟩
  · show Matrix.GeneralLinearGroup.map (zq l) (s (x * y)) = _
    rw [h.hom x hx y hy, map_mul]; rfl
  · exact (continuous_id.matrix_map zc).comp_continuousOn h.cont
  · have ho : Off B P := fun p h h' => off p (by simp [h]) h'
    show Matrix.GeneralLinearGroup.map (zq l) (s g) = 1
    rw [(h.frob P hP ho (off l (by simp) Fact.out)).1 g hg, map_one]
lemma tr_up (g : G) : (up s g).val.trace = zq l (s g).val.trace := by
  simp [up, Matrix.trace_fin_two]
lemma det_up (g : G) : (up s g).val.det = zq l (s g).val.det := by
  simp [up, Matrix.det_fin_two]
lemma wt (hC : IsIntegralPureCoefficients k M a d B) (h : M2 k M a d B lam s) : IsPureOfWeight₅ 1 k (up s) := by
  refine ⟨insert l B, fun P hP off φ f z hz ι => ?_⟩
  have ho : Off B P := fun p h h' => off p (by simp [h]) h'
  obtain ⟨e1, e2⟩ := (h.frob P hP ho (off l (by simp) Fact.out)).2 φ f
  have r := (Polynomial.mem_roots'.1 hz).2
  rw [Polynomial.IsRoot, Matrix.charpoly_fin_two] at r
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, tr_up, det_up] at r
  have i := congrArg ι r
  rw [pow_one]
  refine hC.2.2 P hP ho ((ι : Ql l →+* ℂ).comp ((algebraMap ℚ_[l] (Ql l)).comp lam)) (ι z) ?_
  simp only [RingHom.comp_apply, ← e1, ← e2]
  simp at i ⊢
  exact i
end AbelianSurfaceModularity.RankTwoSystemDeterminantField
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (IsOpenKernelHom ez um IsComplexConjugation₄ SplC normOfPlaceUnder IsQuadraticExtensionFld Full)
open scoped Classical Matrix Pointwise
noncomputable section
open AbelianSurfaceModularity.RankTwoSystemDeterminantField in
theorem AbelianSurfaceModularity.gl2 (hB : T.SystemBigImage) (hM : T.OrdinaryFontaineMazurDescent) (hW : T.WeightTwoModularity) (hF : T.UnramifiedAtLFiniteOrder) (hC : T.PotentiallyAbelianCriterion) : T.GL2 := by
  intro k M _ a d B hk hCf
  by_cases hex : ∃ (l : ℕ) (_ : Fact l.Prime) (lam : M →+* ℚ_[l]) (s : Rep 2 ℤ_[l]), M2 k M a d B lam s
  swap
  · exact ⟨⊥, inferInstance, fun c => ⟨0, fun l _ lam s ι _ _ _ h => absurd ⟨l, _, lam, s, h⟩ hex⟩⟩
  obtain ⟨l₁, _, lam₁, s₁, h₁⟩ := hex
  obtain ⟨k', le, tr, sol, hd₁⟩ := cut hF hk h₁
  have : NumberField k' := { to_finiteDimensional := tr.1 }
  refine ⟨k', tr.1, fun c => ?_⟩
  by_cases dih : ∃ K, IsQuadraticExtensionFld k' K ∧ ∃ B' : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B' P → ¬ loc k' P ≤ Gal K → ap k k' a d P = 0
  · obtain ⟨K, hK, B', h0⟩ := dih
    refine ⟨0, fun l _ lam s ι _ _ _ h => Or.inl ?_⟩
    refine (hC l 2 k (up s) (rp h) hk.1).2 rfl k' K (insert l (B ∪ B')) le hK fun P hP off nl φ f => ?_
    have m := (mb h le (det_all h₁ hd₁ h le)).frob P hP (fun p h h' => off p (by simp [h]) h') (off l (by simp) Fact.out)
    have e := m.2 φ f
    rw [h0 P hP (fun p h h' => off p (by simp [h]) h') nl, map_zero] at e
    rw [tr_up, show (s φ).val.trace = 0 from Subtype.ext e, map_zero]
  · obtain ⟨b, hb⟩ := hB k' M (ap k k' a d) B c tr (cf hCf le) dih
    obtain ⟨C, hC'⟩ := hM
    refine ⟨max b C, fun l _ lam s ι lb sp bd h => Or.inr ?_⟩
    have m := mb h le (det_all h₁ hd₁ h le)
    exact hW l k ι s hk h.hom (wt hCf h) (hC' l k k' ι s (lt_of_le_of_lt (le_max_right _ _) lb) hk tr sol sp (rp h) m.det h.od
      (hb l lam s (lt_of_le_of_lt (le_max_left _ _) lb) sp bd m))
end
end
