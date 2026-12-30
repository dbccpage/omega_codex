import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticProduct.ReferenceFunctionRows
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.KappaSymmetry
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.An (ref tn tt Under doms cfn)
open _root_.ArtinAllFieldsProofs.DistributionProduct _root_.ArtinAllFieldsProofs.DistributionProduct.ReferenceLeadingMinors
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool) {N a b : ℕ}
  [NeZero N] [NeZero a] [NeZero b] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Site K E) {Λ : Type} [CommRing Λ] [IsLocalRing Λ]
  [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]

structure Split {B : Type} [Mul B] (φ : GL (Fin (a + b)) K → B) (φ₁ : GL (Fin a) K → B) (φ₂ : GL (Fin b) K → B) : Prop where
  rad : ∀ (m : Matrix (Fin a) (Fin b) K) g, φ (rad m * g) = φ g
  levi : ∀ l, φ (levi l) = φ₁ l.1 * φ₂ l.2

structure Sm (ϰ : (Z2 p)ˣ →* Λˣ) (φ : GL (Fin N) K → Λ) : Prop where
  smooth : IsLocallyConstant φ
  cen : ∀ z g, φ (cen N F z * g) = ϰ z * φ g

theorem cen_apply (z) (g : GL (Fin N) K) (i j) : (cen N F z * g) i j = ofUnramifiedQuadraticIntegers F z * g i j := by
  show (algebraMap K (SquareMatrix₁₃ N K) (ofUnramifiedQuadraticIntegers F z) * g.val) i j = _
  rw [← Algebra.smul_def]; rfl

theorem cen_comm (z) (g : GL (Fin N) K) : cen N F z * g = g * cen N F z := Units.ext (Algebra.commutes (ofUnramifiedQuadraticIntegers F z) g.val)

theorem exists_fn {ϰ : (Z2 p)ˣ →* Λˣ} (h : IsLocallyConstant ϰ) :
    ∃ θ : K → Λ, IsLocallyConstant θ ∧ IsUnit (θ 1) ∧ ∀ (z : (Z2 p)ˣ) y, θ (ofUnramifiedQuadraticIntegers F z * y) = ϰ z * θ y := by
  have := CoefficientExtension₂.ultra K
  obtain ⟨pr, c, e⟩ := GroupRingFactorisation.exists_continuous_center_equivariant (N := 1) F
  let d : Kˣ →* GL (Fin 1) K := Units.map (algebraMap K (SquareMatrix₁₃ 1 K)).toMonoidHom
  have cd : Continuous d := Continuous.units_map _ (continuous_algebraMap K (SquareMatrix₁₃ 1 K))
  have sp : IsLocallyConstant fun y : K => ‖y‖ = 1 := (IsLocallyConstant.iff_eventually_eq _).2 fun y => by
    have o := IsUltrametricDist.isClopen_sphere (0 : K) one_ne_zero
    by_cases m : y ∈ Metric.sphere (0 : K) 1
    · filter_upwards [o.2.mem_nhds m] with z n
      rw [mem_sphere_zero_iff_norm.1 m, mem_sphere_zero_iff_norm.1 n]
    · filter_upwards [o.compl.2.mem_nhds m] with z n
      exact propext (iff_of_false (mt mem_sphere_zero_iff_norm.2 n) (mt mem_sphere_zero_iff_norm.2 m))
  obtain ⟨u, hu⟩ : ∃ u : K → Kˣ, ∀ y : Kˣ, u y = y := Units.val_injective.hasLeftInverse
  have un {y : K} (n : ‖y‖ = 1) : IsUnit y := (norm_ne_zero_iff.1 (n.trans_ne one_ne_zero)).isUnit
  refine ⟨fun y => if ‖y‖ = 1 then ϰ (pr (d (u y))) else 0, (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_, by simp, fun z y => ?_⟩
  · by_cases n : ‖y‖ = 1
    · obtain ⟨y, rfl⟩ := un n
      have : ∀ᶠ x in 𝓝 y.val, ϰ (pr (d (u x))) = ϰ (pr (d (u y))) := by
        rw [← Units.isOpenEmbedding_val.map_nhds_eq, eventually_map]
        simp only [hu]
        exact (h.comp_continuous (c.comp cd)).eventually_eq y
      filter_upwards [sp.eventually_eq y.val, this] with x a b
      simp only [a, b]
    · filter_upwards [sp.eventually_eq y] with x a
      simp only [a, if_neg n]
  · simp only [norm_mul, FarTwistSite.norm_ofUnramifiedQuadraticIntegers, one_mul]
    split_ifs with n
    · obtain ⟨y, rfl⟩ := un n
      rw [← Units.val_mul, ← map_mul, ← e, hu, show ofUnramifiedQuadraticIntegers F z * y = (Units.map (ofUnramifiedQuadraticIntegers F).toMonoidHom z * y).val from rfl, hu, map_mul]; rfl
    · simp

theorem exists_split {ϰ ϰ' : (Z2 p)ˣ →* Λˣ} (h : IsLocallyConstant ϰ) (h' : IsLocallyConstant ϰ') :
    ∃ (φ : GL (Fin (a + b)) K → Λ) (φ₁ : GL (Fin a) K → Λ) (φ₂ : GL (Fin b) K → Λ),
      Split φ φ₁ φ₂ ∧ Sm F (ϰ * ϰ') φ ∧ Sm F ϰ φ₁ ∧ Sm F ϰ' φ₂ ∧ IsUnit (φ₁ 1) ∧ IsUnit (φ₂ 1) := by
  obtain ⟨θ, l, u, e⟩ := exists_fn F (ϰ := ϰ⁻¹) h.inv
  obtain ⟨θ', l', u', e'⟩ := exists_fn F h'
  have A {N} [NeZero N] (i : Fin N) : Sm F ϰ fun g : GL (Fin N) K => θ (g⁻¹ i i) :=
    ⟨l.comp_continuous (Units.continuous_coe_inv.matrix_elem i i), fun z g => by rw [cen_comm, mul_inv_rev, ← map_inv, cen_apply, e]; simp⟩
  have B {N} [NeZero N] (i : Fin N) : Sm F ϰ' fun g : GL (Fin N) K => θ' (g i i) :=
    ⟨l'.comp_continuous (Units.continuous_val.matrix_elem i i), fun z g => by rw [cen_apply, e']⟩
  refine ⟨fun g => θ (g⁻¹ (.castAdd b 0) (.castAdd b 0)) * θ' (g (.natAdd a 0) (.natAdd a 0)), _, _, ⟨fun m g => ?_, fun l => ?_⟩,
    ⟨(A _).1.mul (B _).1, fun z g => ?_⟩, A 0, B 0, by simpa using u, by simpa using u'⟩
  · congr 2
    · rw [mul_inv_rev]
      show (g⁻¹.val * tri 1 (-m)) _ _ = _
      simp only [Matrix.mul_apply, Fin.sum_univ_add, ReferenceFunctionExponents.tri_cc, ReferenceFunctionExponents.blockTriangular_natAdd_castAdd₄, Prod.fst_one, Matrix.one_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, add_zero]
    · show (tri 1 m * g.val) _ _ = _
      simp only [Matrix.mul_apply, Fin.sum_univ_add, ReferenceFunctionExponents.tri_nn, ReferenceFunctionExponents.blockTriangular_natAdd_castAdd₄, Prod.snd_one, Matrix.one_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const_zero, zero_add]
  · congr 2
    · rw [← map_inv]; exact ReferenceFunctionExponents.tri_cc ..
    · exact ReferenceFunctionExponents.tri_nn ..
  · rw [(A _).2, (B _).2, MonoidHom.mul_apply, Units.val_mul]; ring

def cl (w : Fin N → ℤ) {x : Pt K} (alg : IsAlg x.χ) {φ : GL (Fin N) K → ℂ_[p]} (l : IsLocallyConstant φ) : DominantFunction F N :=
  ⟨fun g => φ (pc N (x.n / 2) * g) * Psi w x g, ⟨(l.comp_continuous (continuous_const_mul _)).mul (isCc_Psi w x alg).1, (isCc_Psi w x alg).2.mul_left⟩,
    PP F s w x.χ, RR F s w x.χ⟩

def Dom (x : Pt K) (f : GL (Fin N) K → ℂ_[p]) : Prop := ∃ h c, Under (doms N K s h) c fun g => (x.χ g.det : ℂ_[p])⁻¹ • f g

theorem normalizedValue_eq {x : Pt K} {f : GL (Fin N) K → ℂ_[p]} (d : Dom s x f) :
    tn F s f x = tt F s fun g => (x.χ (pc N (x.n / 2) * g * 1).det : ℂ_[p])⁻¹ • f (pc N (x.n / 2) * g * 1) := funext fun β => by
  obtain ⟨h, c, d⟩ := d
  have e (α) : F.pull (pc N (x.n / 2)) 1 (.single α) β = if α = scalePole (-(2 * (x.n / 2 : ℕ))) β then 1 else 0 := by
    simp only [Model.pull]
    rw [ReferenceLeadingMinors.val_primePowScalar, ← zpow_natCast, Units.val_one, Model.mulMat_zpow, LocalModelAction.pull_zpow, ArtinSoluble.C.Rec.M.single_apply]
    refine if_congr ⟨?_, ?_⟩ rfl rfl <;> rintro rfl <;> simp [scalePole_scalePole, scalePole_zero]
  rw [← (An.tt_translate F d _ 1 β).tsum_eq, tsum_eq_single (scalePole (-(2 * (x.n / 2 : ℕ))) β) fun α n => by rw [e, if_neg n, zero_smul], e, if_pos rfl, one_smul]
  rfl

theorem normalizedValue_eq_classicalVector {w : Fin N → ℤ} (anti : StrictAnti w) {x : Pt K} (alg : IsAlg x.χ) (hk : ∀ σ ∈ cmType K s, ∀ i, 1 ≤ integerWeights x.χ σ + w i)
    (hm : ∀ σ ∈ cmType K (!s), integerWeights x.χ σ + w 0 ≤ 0) {φ : GL (Fin N) K → ℂ_[p]} (l : IsLocallyConstant φ) (d : Dom s x (φ * rr w)) :
    tn F s (φ * rr w) x = (cl F s w alg l).vec s := by
  refine (normalizedValue_eq F s d).trans (.trans (congrArg _ (funext fun g => ?_)) (An.distribution_classicalFunction F s (LocalModelProperties.isCc_extendByZeroFromUnits (cl F s w alg l).cc) (RR F s w x.χ) (PP F s w x.χ) ▸ rfl :
    tt F s (cfn F s (ext0 (cl F s w alg l).Ψ) (RR F s w x.χ) (PP F s w x.χ)) = _))
  have e (Ψ : GL (Fin N) K → ℂ_[p]) : ext0 Ψ g.val = Ψ g := Units.val_injective.extend_apply ..
  rw [Pi.mul_apply, ← mul_smul_comm, twistedReference_translate_eq_classical F s anti x hk hm]
  simp only [cfn, e, cl, mul_one]
  ring

theorem normalizedValue_split_of_strictAnti {w : Fin a → ℤ} {w' : Fin b → ℤ} (anti : StrictAnti (Fin.append w w')) {β D} (hD : IsRow F s (a := a) (b := b) β D) {x : Pt K} (alg : IsAlg x.χ)
    (hk : ∀ σ ∈ cmType K s, ∀ i, 1 ≤ integerWeights x.χ σ + Fin.append w w' i) (hm : ∀ σ ∈ cmType K (!s), integerWeights x.χ σ + w 0 ≤ 0) {φ φ₁ φ₂}
    (h : Split (B := ℂ_[p]) (K := K) (a := a) (b := b) φ φ₁ φ₂) (l : IsLocallyConstant φ) (l₁ : IsLocallyConstant φ₁) (l₂ : IsLocallyConstant φ₂)
    (d : Dom s x (φ * rr (Fin.append w w'))) (d₁ : Dom s x (φ₁ * rr w)) (d₂ : Dom s x (φ₂ * rr w')) :
    ∑' α, (D α : ℂ_[p]) * tn F s (φ * rr (Fin.append w w')) x α = tn F s (φ₁ * rr w) x β.1 * tn F s (φ₂ * rr w') x β.2 := by
  rw [normalizedValue_eq_classicalVector F s anti alg hk (by rwa [append_zero]) l d, normalizedValue_eq_classicalVector F s (anti_left anti) alg (fun σ m i => by simpa using hk σ m (.castAdd b i)) hm l₁ d₁,
    normalizedValue_eq_classicalVector F s (anti_right anti) alg (fun σ m i => by simpa using hk σ m (.natAdd a i)) (fun σ m => by linarith [zero_lt anti 0, hm σ m]) l₂ d₂]
  refine hD _ (fun β => (cl F s w alg l₁).vec s β.1 * (cl F s w' alg l₂).vec s β.2) ⟨cl F s (Fin.append w w') alg l, Unit, inferInstance, fun _ => cl F s w alg l₁, fun _ => cl F s w' alg l₂,
    ⟨fun m k g => ?_, ?_, ?_⟩, rfl, by simp, fun k u y => ?_⟩ <;> dsimp only [cl]
  · rw [WeightPolyExponents.psi_radInv _ x m k, WeightPolyExponents.pc_mul_comm, mul_assoc, h.rad, WeightPolyExponents.pc_mul_comm]
  · exact WeightPolyExponents.evalAt_rigidProduct_unipotent_mul F s _ _
  · exact WeightPolyExponents.evalAt_movingProduct_unipotent_mul F s _ _
  · have := WeightPolyExponents.psi_term w w' x k
    simp only [WeightPolyExponents.primePowScalar_mul_radical_mul_levi, h.rad, h.levi, cosetSum, ← mul_finsum] at this ⊢
    rw [Fintype.sum_unique, mul_div_assoc, this, WeightPolyExponents.evalAt_PP_append_blockDiagonal F s anti x.χ (fun i => hk _ (by simp [cmType])) u,
      WeightPolyExponents.evalAt_RR_append_blockDiagonal F s anti x.χ (fun i => hm _ (by simp [cmType])) y]
    ring

def cch (w : Fin N → ℤ) (ϰ : (Z2 p)ˣ →* Λˣ) : (Z2 p)ˣ →* Λ where
  toFun z := ϰ z * ref Λ w (cen N F z)
  map_one' := by simp [ReferenceFunctionExponents.referenceFunction_one]
  map_mul' z z' := by simp only [map_mul, ReferenceFunctionExponents.reference_cen, Units.val_mul]; ring

theorem isLocallyConstant_centralCharacter_mod (w : Fin N → ℤ) {ϰ : (Z2 p)ˣ →* Λˣ} (h : IsLocallyConstant ϰ) (e : ℕ) : IsLocallyConstant (Ideal.Quotient.mk (maximalIdeal Λ ^ e) ∘ cch F w ϰ) :=
  (h.comp fun u => Ideal.Quotient.mk (maximalIdeal Λ ^ e) u.val).mul (((ReferenceFunctionExponents.isCont_referenceFunction Λ w).2 e).comp_continuous (CoefficientExtension₂.continuous_cen F))

variable (E) in
def both (x x' : (Z2 p)ˣ →* Λ) : (Z2 p)ˣ × (Z2 p)ˣ →* E.𝔸 Λ := (algebraMap Λ (E.𝔸 Λ)).toMonoidHom.comp (x.coprod x')

theorem both_apply (x x' : (Z2 p)ˣ →* Λ) (z) : both E x x' z = algebraMap Λ _ (x z.1 * x' z.2) := rfl

variable (w : Fin a → ℤ) (w' : Fin b → ℤ) {ϰ ϰ' : (Z2 p)ˣ →* Λˣ} (h : IsLocallyConstant ϰ) (h' : IsLocallyConstant ϰ')

include h h' in
theorem cont_both : IsCont (E.𝕀 Λ) (both E (cch F w ϰ) (cch F w' ϰ')) := An.ClassicalWeights.cont_alg (f := fun z : _ × _ => cch F w ϰ z.1 * cch F w' ϰ' z.2)
  ⟨.of_compactSpace _, fun e => ((isLocallyConstant_centralCharacter_mod F w h e).comp_continuous continuous_fst).mul ((isLocallyConstant_centralCharacter_mod F w' h' e).comp_continuous continuous_snd)⟩

theorem isCont_mul_reference {φ : GL (Fin a) K → Λ} (l : IsLocallyConstant φ) : IsCont (maximalIdeal Λ) (φ * ref Λ w) := (ReferenceFunctionExponents.isCont_referenceFunction Λ w).mul_left fun _ => l.comp _

def mr (φ : GL (Fin a) K → Λ) : Pole p (F.Idx a) → E.𝔸 Λ := mu F s S Λ (algebraMap Λ _ ∘ (φ * ref Λ w))

variable [Algebra (Witt p) Λ] [Agree p Λ]

variable (ϰ ϰ') in
def kap : E.𝔸 Λ := adic (E.𝕀 Λ) (kappa F s a b S Λ) (both E (cch F w ϰ) (cch F w' ϰ'))

include h h' in
theorem mu_split [IsDomain Λ] (κ : IsKappa F s a b S Λ (kappa F s a b S Λ)) {β D} (hD : IsRow F s (a := a) (b := b) β D) {φ φ₁ φ₂}
    (sp : Split (B := Λ) (K := K) (a := a) (b := b) φ φ₁ φ₂) (l : IsLocallyConstant φ) (l₁ : Sm F ϰ φ₁) (l₂ : Sm F ϰ' φ₂) :
    HasAdicSumModPowers (fun α => algebraMap (Witt p) Λ (D α) • mr F s S (Fin.append w w') φ α) (kap F s S w w' ϰ ϰ' * (mr F s S w φ₁ β.1 * mr F s S w' φ₂ β.2)) := by
  have : IsScalarTower (Z2 p) Λ (E.𝔸 Λ) := .of_algebraMap_eq fun _ => rfl
  have ct (k) : cterm (algebraMap Λ (E.𝔸 Λ) ∘ (φ * ref Λ (Fin.append w w'))) k = algebraMap Λ _ (φ₁ k.1 * φ₂ k.2 * (ref Λ w k.1 * ref Λ w' k.2)) := by
    rw [← ReferenceFunctionExponents.constantTerm_referenceFunction_append]
    simp only [cterm, cosetSum, comp_apply, Algebra.algebraMap_eq_smul_one, ← finsum_smul, Pi.mul_apply, sp.rad, sp.levi, ← mul_finsum, mul_smul_comm, smul_assoc]
  have sm {N} [NeZero N] (w : Fin N → ℤ) {φ : GL (Fin N) K → Λ} (l : IsLocallyConstant φ) {f : GL (Fin N) K → E.𝔸 Λ} (c : E.𝔸 Λ) (e : ∀ g, f g = c * algebraMap Λ _ (φ g * ref Λ w g)) (α) :
      mu F s S Λ f α = c * mr F s S w φ α := by
    rw [show f = c • (algebraMap Λ _ ∘ (φ * ref Λ w)) from funext e, An.mu_smul (An.MeasureScalarRules.cont_algebraMap (isCont_mul_reference w l))]; rfl
  have key := κ.eq β D hD (algebraMap Λ _ ∘ (φ * ref Λ (Fin.append w w'))) (An.ClassicalWeights.cont_alg (isCont_mul_reference _ l)) fun m k g => by
    simp only [comp_apply, Pi.mul_apply, sp.rad, ReferenceFunctionExponents.referenceFunction_radicalInvariant Λ _ m k g]
  rw [kap, ← adic_mul_const κ.dist (cont_both F w w' h h')]
  refine Eq.subst (motive := fun f => HasAdicSumModPowers _ (adic (E.𝕀 Λ) (kappa F s a b S Λ) f)) (funext fun z => ?_) key
  refine (sm w l₁.1 (both E (cch F w ϰ) (cch F w' ϰ') z * mr F s S w' φ₂ β.2) (fun g => ?_) _).trans (by ring)
  refine (sm w' l₂.1 (both E (cch F w ϰ) (cch F w' ϰ') z * algebraMap Λ _ (φ₁ g * ref Λ w g)) (fun g' => ?_) _).trans (by ring)
  rw [ct, both_apply, ← map_mul, ← map_mul]
  refine congrArg _ ?_
  simp only [l₁.2, l₂.2, ReferenceFunctionExponents.reference_cen, cch, MonoidHom.coe_mk, OneHom.coe_mk]
  ring

end ArtinAllFields.EF.Op.KappaSymmetry
