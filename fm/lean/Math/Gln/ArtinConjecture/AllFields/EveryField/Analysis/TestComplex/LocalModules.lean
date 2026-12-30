import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.CriticalModule.FreeSmoothCompact
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.WeightCharacter.SmallLattice
noncomputable section
open scoped Classical Polynomial TensorProduct
namespace ArtinAllFields.EF.An
open ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
variable {p N : ℕ} [P : Fact p.Prime] [NeZero N] {L : PField p} [FiniteDimensional ℚ_[p] L] {R R' M : Type} [CommRing R] [CommRing R']
  [AddCommGroup M] [Module (NormalClosureIntegers L)[X] M] {A : GL (Fin N) L → Module.End (NormalClosureIntegers L)[X] M} {Δ : Submonoid (GL (Fin N) L)} (𝒱 : Weight N) (k : ℤ) (j : NormalClosureIntegers L →+* R) (w : R)

theorem coe_normUnitPart (z : L) : (normUnitPart z).1 = algebraMap ℚ_[p] _ (Algebra.norm ℚ_[p] z / (p : ℚ_[p]) ^ (Algebra.norm ℚ_[p] z).valuation) := by
  refine Function.invFun_eq (f := Subtype.val) ⟨⟨_, WeightCharacter.mem_OK_iff.2 ⟨IntermediateField.algebraMap_mem _ _, ?_⟩⟩, rfl⟩
  generalize Algebra.norm ℚ_[p] z = a
  obtain rfl | n := eq_or_ne a 0
  · simp
  · rw [norm_algebraMap', norm_div, Padic.norm_eq_zpow_neg_valuation n, Padic.norm_p_zpow]; exact div_self_le_one _

@[simp] theorem normUnitPart_one : normUnitPart (1 : L) = 1 := Subtype.ext (by simp [coe_normUnitPart])

theorem normUnitPart_mul (a b : L) : normUnitPart (a * b) = normUnitPart a * normUnitPart b := Subtype.ext <| by
  simp only [Subring.coe_mul, coe_normUnitPart, map_mul (Algebra.norm ℚ_[p])]
  generalize Algebra.norm ℚ_[p] a = x, Algebra.norm ℚ_[p] b = y
  obtain rfl | m := eq_or_ne x 0; · simp
  obtain rfl | n := eq_or_ne y 0; · simp
  rw [← map_mul, Padic.valuation_mul m n, zpow_add₀ (by simpa using P.out.ne_zero), mul_div_mul_comm]

theorem normUnitPart_eq_prod_of_norm_eq_one {z : L} (h : ‖z‖ = 1) : (normUnitPart z).1 = ∏ σ : Emb p L, σ z := by
  have e := Algebra.norm_eq_prod_embeddings ℚ_[p] (PadicAlgCl p) z
  have n : ‖Algebra.norm ℚ_[p] z‖ = 1 := by rw [← norm_algebraMap' (PadicAlgCl p), e, norm_prod]; exact Finset.prod_eq_one fun σ _ => (LocalCharacterWeights.norm_emb σ z).trans h
  rw [Padic.norm_eq_zpow_neg_valuation (fun k => by simp [k] at n), zpow_eq_one_iff_right₀ (by positivity) (by simpa using P.out.ne_one), neg_eq_zero] at n
  rw [coe_normUnitPart, n, zpow_zero, div_one, e]

theorem isAct_iff {M : Type} [AddCommGroup M] [Module R M] {A : GL (Fin N) L → Module.End R M} :
    (IsAct Δ fun g => A g) ↔ (iwahoriSubgroup₈ L N).toSubmonoid ≤ Δ ∧ A 1 = 1 ∧ ∀ x ∈ Δ, ∀ y ∈ Δ, A (x * y) = A y * A x :=
  ⟨fun h => ⟨h.le, LinearMap.ext h.one, fun x a y b => LinearMap.ext (h.mul x a y b)⟩,
    fun h => ⟨h.1, fun _ => map_add _, LinearMap.congr_fun h.2.1, fun x a y b => LinearMap.congr_fun (h.2.2 x a y b)⟩⟩

theorem IsAct.eps {M : Type} [AddCommGroup M] [Module R M] {A : GL (Fin N) L → Module.End R M} (h : IsAct Δ fun g => A g) :
    IsAct Δ fun g => ⇑(j (normUnitPart (g.val.det ^ k)) • A g) := by
  rw [isAct_iff] at h ⊢
  exact ⟨h.1, by simp [h.2.1], fun x a y b => by simp [h.2.2 x a y b, mul_zpow, normUnitPart_mul, smul_smul]⟩

namespace LocalMonoidModule

theorem eventually_mem_iwahori : ∀ᶠ g in 𝓝 1, g ∈ iwahoriSubgroup₈ L N := isOpen_iwahori₇.mem_nhds (iwahoriSubgroup₈ L N).one_mem

theorem near_eq (nil : IsNilpotent (p : R)) {f : GL (Fin N) L → NormalClosureIntegers L} {F : GL (Fin N) L → PadicAlgCl p} (c : Continuous F) (e : ∀ g ∈ iwahoriSubgroup₈ L N, (f g).1 = F g) :
    ∀ᶠ g in 𝓝 1, j (f g) = j (f 1) := by
  obtain ⟨n, nil⟩ := nil
  filter_upwards [eventually_mem_iwahori, c.tendsto 1 (Metric.closedBall_mem_nhds _ (show 0 < (p : ℝ)⁻¹ ^ n by have := P.out.pos; positivity))] with g m d
  have : (p : NormalClosureIntegers L) ^ n ∣ f g - f 1 := WeightCharacter.dvd_iff.2 (by rw [WeightCharacter.norm_p_pow]; simpa [e g m, e 1 (one_mem _), dist_eq_norm] using d)
  simpa [nil, sub_eq_zero] using map_dvd j this

theorem near_eps (nil : IsNilpotent (p : R)) : ∀ᶠ g : GL (Fin N) L in 𝓝 1, j (normUnitPart (g.val.det ^ k)) = 1 := by
  have c : Continuous fun g : GL (Fin N) L => g.val.det ^ k := Units.continuous_val.matrix_det.zpow₀ k fun g : GL (Fin N) L => .inl g.det.ne_zero
  simpa using near_eq j nil (f := fun g : GL (Fin N) L => normUnitPart (g.val.det ^ k))
    (continuous_finset_prod .univ fun (σ : Emb p L) _ => σ.toLinearMap.continuous_of_finiteDimensional.comp c)
    fun g m => normUnitPart_eq_prod_of_norm_eq_one (by rw [norm_zpow, show ‖g.val.det‖ = 1 from (mem_iwahori_iff₆.1 m).1.2, one_zpow])

theorem isAct_of (h : IsAct Δ fun g => A g) : IsAct Δ fun g => (of A k j w).A g := by
  let _ := (Polynomial.eval₂RingHom j w).toAlgebra
  refine IsAct.eps k j (A := fun g => (A g).baseChange R) ?_
  rw [isAct_iff] at h ⊢
  exact ⟨h.1, by rw [h.2.1, LinearMap.baseChange_one], fun x a y b => by rw [h.2.2 x a y b, LinearMap.baseChange_mul]⟩

theorem baseChange_eq {O M : Type} [CommRing O] [AddCommGroup M] [Module O M] [Algebra O R] {B : Module.End O M} {n : ℕ} (nil : (p : R) ^ n = 0) {Q : O}
    (h : ∀ f, ∃ g, B f = Q • f + p ^ n • g) : B.baseChange R = algebraMap O R Q • 1 := by
  ext f
  obtain ⟨g, e⟩ := h f
  have : (1 : R) ⊗ₜ[O] (p ^ n • g) = 0 := by rw [← TensorProduct.smul_tmul]; simp [nil]
  simp [e, TensorProduct.tmul_add, this]

theorem smooth_of (nil : IsNilpotent (p : R)) (h : ∀ n : ℕ, ∀ᶠ x in 𝓝 1, ∀ f, ∃ g, A x f = f + p ^ n • g) : ∀ᶠ g in 𝓝 1, (of A k j w).A g = 1 := by
  let _ := (Polynomial.eval₂RingHom j w).toAlgebra
  filter_upwards [near_eps (N := N) k j nil, h nil.choose] with g a b
  change j _ • (A g).baseChange R = 1
  rw [a, baseChange_eq nil.choose_spec (Q := 1) (by simpa only [one_smul] using b), map_one, one_smul, one_smul]

theorem rho_one : rho 𝒱 (1 : GL (Fin N) L) = 1 := Matrix.ext_iff_vecMul.2 fun v => by simpa using (isAct_rho 𝒱).one v

theorem isAct_rows : IsAct (intg L N) fun g => (rows 𝒱 k j).A g := by
  have h := isAct_rho (K := L) 𝒱
  refine IsAct.eps k j (A := fun g => ((rho 𝒱 g).map j).vecMulLinear) ⟨h.le, fun _ => map_add _, by simp [rho_one], fun x a y b v => ?_⟩
  have : rho 𝒱 (x * y) = rho 𝒱 x * rho 𝒱 y := Matrix.ext_iff_vecMul.2 fun v => by simpa using h.mul x a y b v
  simp [this]

theorem smooth_rows (nil : IsNilpotent (p : R)) : ∀ᶠ g in 𝓝 1, (rows 𝒱 k j).A g = 1 := by
  have (σ : Emb p L) (a b) := near_eq j nil (f := fun g : GL (Fin N) L => integralEmbedding σ (g a b))
    (σ.toLinearMap.continuous_of_finiteDimensional.comp (Units.continuous_val.matrix_elem a b)) fun g m => coe_integralEmbedding σ ((mem_iwahori_iff₆.1 m).1.1 a b)
  simp only [← eventually_all] at this
  filter_upwards [near_eps (N := N) k j nil, this] with g a b
  have e (σ) : (𝒱.ρ (g.val.map (integralEmbedding σ))).map j = (𝒱.ρ ((1 : GL (Fin N) L).val.map (integralEmbedding σ))).map j := by
    rw [Weight.map_ρ, Weight.map_ρ]; exact congrArg _ (Matrix.ext (b σ))
  have : (rho 𝒱 g).map j = (rho 𝒱 1).map j := Matrix.ext fun u v =>
    (map_prod j ..).trans (.trans (Finset.prod_congr rfl fun σ _ => congrFun₂ (e σ) (u σ) (v σ)) (map_prod j ..).symm)
  change j _ • ((rho 𝒱 g).map j).vecMulLinear = 1
  rw [a, this, rho_one]; exact LinearMap.ext (by simp)

theorem ofRow_comp (s) (r) : ofRow s 𝒱 k j (j ∘ r) = letI := (Polynomial.eval₂RingHom j 0).toAlgebra; (1 : R) ⊗ₜ[(NormalClosureIntegers L)[X]] Crit.ofRow s 𝒱 r := by
  let _ := (Polynomial.eval₂RingHom j 0).toAlgebra
  change ∑ u, j (r u) • (1 : R) ⊗ₜ[(NormalClosureIntegers L)[X]] Crit.of s 𝒱 _ = (1 : R) ⊗ₜ[(NormalClosureIntegers L)[X]] ∑ u, _
  rw [TensorProduct.tmul_sum]
  exact Finset.sum_congr rfl fun u _ => by rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul']; simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra]

theorem single_eq {ι : Type} [DecidableEq ι] (u : ι) : (Pi.single u 1 : ι → R) = j ∘ Pi.single u 1 := by ext v; by_cases v = u <;> simp [*]

variable [HasQuad L]

theorem ofRow_aux (hp : 2 < p) (s) {g} (hg : g ∈ mon L N) [Algebra (NormalClosureIntegers L)[X] R] (h0 : algebraMap (NormalClosureIntegers L)[X] R .X = 0)
    (o : ((Emb p L → 𝒱.d) → R) →ₗ[R] R ⊗[(NormalClosureIntegers L)[X]] Crit L s 𝒱) (ho : ∀ r, o (j ∘ r) = 1 ⊗ₜ Crit.ofRow s 𝒱 r) (c : R) :
    o ∘ₗ (c • ((rho 𝒱 g).map j).vecMulLinear) = (c • (Crit.act s 𝒱 g).baseChange R) ∘ₗ o := by
  rw [LinearMap.comp_smul, LinearMap.smul_comp]
  refine congrArg _ ((Pi.basisFun R (Emb p L → 𝒱.d)).ext fun u => ?_)
  rw [Pi.basisFun_apply, single_eq j]
  generalize Pi.single (M := fun _ => NormalClosureIntegers L) u 1 = r
  obtain ⟨f, e⟩ := (Crit.X_dvd_iff L s 𝒱 hp (f := Crit.act s 𝒱 g (Crit.ofRow s 𝒱 r) - Crit.ofRow s 𝒱 (Matrix.vecMul r (rho 𝒱 g)))).2
    fun ω h => by rw [Crit.sub_apply, Crit.act_ofRow hp hg r h, sub_self]
  have m : ((rho 𝒱 g).map j).vecMulLinear (j ∘ r) = j ∘ Matrix.vecMul r (rho 𝒱 g) := funext fun i => (RingHom.map_vecMul j _ r i).symm
  simp only [LinearMap.comp_apply, m, ho, LinearMap.baseChange_tmul, eq_add_of_sub_eq e, TensorProduct.tmul_add]
  rw [← TensorProduct.smul_tmul, Algebra.smul_def, h0, zero_mul, TensorProduct.zero_tmul, zero_add]

theorem ofRow_act (hp : 2 < p) (s) {g} (hg : g ∈ mon L N) : ofRow s 𝒱 k j ∘ₗ (rows 𝒱 k j).A g = (of (Crit.act s 𝒱) k j 0).A g ∘ₗ ofRow s 𝒱 k j :=
  letI := (Polynomial.eval₂RingHom j 0).toAlgebra
  ofRow_aux 𝒱 j hp s hg (Polynomial.eval₂_X j 0) (ofRow s 𝒱 k j) (ofRow_comp 𝒱 k j s) _

theorem crit_centre (hp : 2 < p) (nil : IsNilpotent (p : R)) (s) {z : Lˣ} (hz : ‖z.val‖ ≤ 1) : (of (Crit.act s 𝒱) k j w).A (dg N 0 z) =
    (j (normUnitPart (z.val ^ (N * k)) * (∏ σ, integralEmbedding σ z.val) ^ ∑ i, 𝒱.hw i) * letI := (Polynomial.eval₂RingHom j w).toAlgebra; characterPow s R z.val) • 1 := by
  let _ := (Polynomial.eval₂RingHom j w).toAlgebra
  have := ArtinSoluble.PComplete.of_isNilpotent nil
  obtain ⟨n, nil⟩ := nil
  obtain ⟨Q, h⟩ := exists_near_pw_prod_embIn (s := s) hp z n
  have e : characterPow s R z.val = algebraMap _ R Q := sub_eq_zero.1 (zero_dvd_iff.1 (nil ▸ pow_dvd_evalAtWeight_sub (R := R) (exists_near_pw_prod_embIn hp z) h))
  have d : (dg N 0 z).val.det = z.val ^ N := (Matrix.det_diagonal).trans (by simp)
  change j _ • (Crit.act s 𝒱 _).baseChange R = _ • (1 : Module.End R (R ⊗[(NormalClosureIntegers L)[X]] Crit L s 𝒱))
  rw [baseChange_eq nil (Crit.act_centre hp hz h), e, smul_smul, map_mul, map_mul, d, zpow_mul, zpow_natCast, mul_assoc]
  congr 3
  exact Polynomial.eval₂_C _ _

structure LocalModuleBaseChange (f : R →+* R') (M : LocalMonoidModule N R L) (M' : LocalMonoidModule N R' L) where
  η : M.M →ₛₗ[f] M'.M
  bc : Sh.IsBC η
  act : ∀ g x, η (M.A g x) = M'.A g (η x)

def baseChangeRows (f : R →+* R') : LocalModuleBaseChange f (rows 𝒱 k j) (rows 𝒱 k (f.comp j)) where
  η := ⟨⟨(f ∘ ·), fun _ _ => funext fun _ => map_add f _ _⟩, fun _ _ => funext fun _ => map_mul f _ _⟩
  bc := ⟨_, Pi.basisFun R (Emb p L → 𝒱.d), Pi.basisFun R' _, fun u => funext fun v => by
    change f (Pi.basisFun R _ u v) = Pi.basisFun R' _ u v
    by_cases v = u <;> simp [*]⟩
  act _ x := funext fun u => (map_mul f _ _).trans (congrArg _ (RingHom.map_vecMul f _ x u))

theorem exists_baseChange_critical_action (hp : 2 < p) (nil : IsNilpotent (p : R)) (s) (f : R →+* R') {w'} (hw : f w = w') :
    ∃ b : LocalModuleBaseChange f (of (Crit.act s 𝒱) k j w) (of (Crit.act s 𝒱) k (f.comp j) w'), letI := (Polynomial.eval₂RingHom j w).toAlgebra
      letI := (Polynomial.eval₂RingHom (f.comp j) w').toAlgebra; ∀ x, b.η ((1 : R) ⊗ₜ[(NormalClosureIntegers L)[X]] x) = (1 : R') ⊗ₜ[(NormalClosureIntegers L)[X]] x := by
  let _ := (Polynomial.eval₂RingHom j w).toAlgebra
  let _ := (Polynomial.eval₂RingHom (f.comp j) w').toAlgebra
  let F : R →ₐ[(NormalClosureIntegers L)[X]] R' := ⟨f, fun Q => (Polynomial.hom_eval₂ Q j f w).trans (congrArg (Q.eval₂ _) hw)⟩
  obtain ⟨η, e⟩ : ∃ η : R ⊗[(NormalClosureIntegers L)[X]] Crit L s 𝒱 →ₛₗ[f] R' ⊗[(NormalClosureIntegers L)[X]] Crit L s 𝒱, ∀ a x, η (a ⊗ₜ x) = f a ⊗ₜ x :=
    ⟨⟨(F.toLinearMap.rTensor _).toAddHom, fun a x => by
      change F.toLinearMap.rTensor _ _ = F a • F.toLinearMap.rTensor _ _
      induction x with
      | zero => simp
      | tmul => simp [TensorProduct.smul_tmul']
      | add _ _ a b => simp only [smul_add, map_add, a, b]⟩, fun _ _ => rfl⟩
  obtain ⟨ι, b, h⟩ := Crit.exists_basis L s 𝒱 hp
  obtain ⟨B, hB⟩ := h R nil
  obtain ⟨B', hB'⟩ := h R' (by simpa using nil.map f)
  have o (x) : η (1 ⊗ₜ x) = 1 ⊗ₜ x := by rw [e, map_one]
  refine ⟨⟨η, ⟨ι, B, B', fun i => show η (B i) = B' i by rw [hB, hB', o]⟩, fun g (x : R ⊗[(NormalClosureIntegers L)[X]] Crit L s 𝒱) => ?_⟩, o⟩
  refine (η.map_smulₛₗ _ _).trans (congrArg _ (show η ((Crit.act s 𝒱 g).baseChange R x) = (Crit.act s 𝒱 g).baseChange R' (η x) from ?_))
  induction x with
  | zero => simp
  | tmul => simp [e]
  | add _ _ a b => simp only [map_add, a, b]

theorem exists_baseChange_comm_ofRow (hp : 2 < p) (nil : IsNilpotent (p : R)) (s) (f : R →+* R') : ∃ b : LocalModuleBaseChange f (of (Crit.act s 𝒱) k j 0) (of (Crit.act s 𝒱) k (f.comp j) 0),
    ∀ x, b.η (ofRow s 𝒱 k j x) = ofRow s 𝒱 k (f.comp j) ((baseChangeRows 𝒱 k j f).η x) :=
  have ⟨b, h⟩ := exists_baseChange_critical_action 𝒱 k j 0 hp nil s f (map_zero f)
  ⟨b, fun x => (map_sum b.η _ _).trans (Finset.sum_congr rfl fun u _ => (b.η.map_smulₛₗ (x u) _).trans (congrArg _ (h _)))⟩

end LocalMonoidModule
end ArtinAllFields.EF.An
