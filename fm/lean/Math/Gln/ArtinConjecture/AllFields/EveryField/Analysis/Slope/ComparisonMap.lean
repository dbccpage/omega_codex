import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Slope.AlgebraicCoefficients
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Slope.Classicality
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical Polynomial Matrix TensorProduct
namespace ArtinAllFields.EF.An.SmallSlope
open ArtinSoluble.L ArtinSoluble.L.Loc Filter

section
variable {O R C κ : Type} [CommRing O] [CommRing R] [AddCommGroup C] [Module O[X] C] [Algebra O[X] R] [Fintype κ] {F : κ → C} {w p k : ℕ} {a : O} {j : O →+* R} {A : Module.End O[X] C}

variable (R F) in
def comb (O : Type) [CommRing O] [Module O[X] C] [Algebra O[X] R] : (κ → R) →ₗ[R] R ⊗[O[X]] C := Fintype.linearCombination R fun u => 1 ⊗ₜ F u

variable (F w a) in
def Cong (f : C) (r : κ → O) : Prop := ∃ g g' : C, f - ∑ u, Polynomial.C (r u) • F u - (.X - w : O[X]) • g = Polynomial.C a • g'

variable (hj : ∀ Q : O[X], algebraMap _ R Q = j (Q.eval (w : O)))
include hj

theorem Cong.tmul {f r} : Cong F w a f r → ∃ z, 1 ⊗ₜ f = comb R F O (j ∘ r) + j a • z := fun ⟨g, g', h⟩ => by
  have (Q : O[X]) (g : C) : (1 : R) ⊗ₜ[O[X]] (Q • g) = j (Q.eval (w : O)) • (1 : R) ⊗ₜ[O[X]] g := by rw [← hj, algebraMap_smul, TensorProduct.tmul_smul]
  rw [sub_sub, sub_eq_iff_eq_add'] at h
  exact ⟨1 ⊗ₜ g', by simp only [h, TensorProduct.tmul_add, TensorProduct.tmul_sum, this]; simp [comb, Fintype.linearCombination_apply]⟩

theorem comb_act {B : Matrix κ κ O} (z : j a = 0) (h : ∀ u, Cong F w a (A (F u)) (B u)) (c : R) : comb R F O ∘ₗ (c • (B.map j).vecMulLinear) = (c • A.baseChange R) ∘ₗ comb R F O := by
  refine (Pi.basisFun R κ).ext fun u => ?_
  obtain ⟨_, e⟩ := (h u).tmul hj
  have : comb R F O (Pi.single u 1) = 1 ⊗ₜ F u := by simp [comb]
  simp [this, e, z]; rfl

theorem comb_near {n : ℕ} (h : ∀ f, ∃ r, Cong F w (a ^ n) ((p : O[X]) ^ k • A f) r) (c : R) (y) : (p : R) ^ k • (c • A.baseChange R) y ∈ near (comb R F O) (j a ^ n) := by
  induction y with
  | zero => simp
  | add _ _ a b => rw [map_add, smul_add]; exact add_mem a b
  | tmul b f =>
    obtain ⟨r, h⟩ := h f
    rw [← map_pow]
    convert (near (comb R F O) (j (a ^ n))).smul_mem (c * b) ⟨_, h.tmul hj⟩ using 1
    simp only [LinearMap.smul_apply, LinearMap.baseChange_tmul, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
    simp [Algebra.smul_def, mul_comm]

theorem comb_retr [DecidableEq κ] (h : ∀ u, ∃ Λ : C → O, (∀ f g, Λ (f + g) = Λ f + Λ g) ∧ (∀ (Q : O[X]) f, Λ (Q • f) = Q.eval (w : O) * Λ f) ∧ ∀ v, Λ (F v) = (if v = u then p ^ k else 0 : ℕ)) :
    Retr ((p : R) ^ k) (comb R F O) := by
  choose Λ a m e using h
  exact ⟨.pi fun u => .liftBaseChange R ⟨⟨fun f => j (Λ u f), by simp [a]⟩, by simp [m, Algebra.smul_def, hj]⟩,
    fun x => funext fun u => by simp [comb, Fintype.linearCombination_apply, e, apply_ite j, mul_comm]⟩
end

variable {p N w q : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {s : Bool} {𝒱 : Weight N} {𝒲 : Emb p K → Weight N} {ϖ : Kˣ}
  {R R' κ : Type} [CommRing R] [CommRing R'] [Fintype κ] (k : ℤ) (j : NormalClosureIntegers K →+* R)

theorem q_pow (h : IsUnif ϖ q) : ∃ f : ℕ, q = p ^ f :=
  have ⟨_, k⟩ := isUnif_of h.lt
  ⟨_, Nat.cast_injective ((eq_inv_of_mul_eq_one_left h.card).trans (eq_inv_of_mul_eq_one_left k.card).symm)⟩

theorem norm_q (h : IsUnif ϖ q) : ‖(q : NormalClosureIntegers K).1‖ = ‖ϖ.val‖ ^ Module.finrank ℚ_[p] K := by
  obtain ⟨f, rfl⟩ := q_pow h
  rw [eq_inv_of_mul_eq_one_right h.card, Nat.cast_pow, Nat.cast_pow, WeightCharacter.norm_p_pow, inv_pow]

variable (𝒱 ϖ q) in
def least : NormalClosureIntegers K := integralEmbedding K.val ϖ.val * q ^ ∑ i with i ≠ 0, 𝒱.hw i

theorem norm_least (h : IsUnif ϖ q) : ‖(least q 𝒱 ϖ).1‖ = ‖ϖ.val‖ ^ (Module.finrank ℚ_[p] K * ∑ i with i ≠ 0, 𝒱.hw i + 1) := by
  rw [least, Subring.coe_mul, Subring.coe_pow, norm_mul, norm_pow, norm_q h, coe_integralEmbedding _ ((h.lt _).2 le_rfl).le, pow_succ', pow_mul]; rfl

def mat (B : GL (Fin N) K → Matrix κ κ (NormalClosureIntegers K)) : LocalMonoidModule N R K := ⟨κ → R, fun x => j (normUnitPart (x.val.det ^ k)) • ((B x).map j).vecMulLinear⟩

def baseChangeMatrix (B : GL (Fin N) K → Matrix κ κ (NormalClosureIntegers K)) (f : R →+* R') : LocalMonoidModule.LocalModuleBaseChange f (mat k j B) (mat k (f.comp j) B) where
  η := ⟨⟨(f ∘ ·), fun _ _ => funext fun _ => map_add f _ _⟩, fun _ _ => funext fun _ => map_mul f _ _⟩
  bc := ⟨_, Pi.basisFun R κ, Pi.basisFun R' _, fun u => funext fun v => by
    change f (Pi.basisFun R _ u v) = Pi.basisFun R' _ u v
    by_cases v = u <;> simp [*]⟩
  act _ x := funext fun u => (map_mul f _ _).trans (congrArg _ (RingHom.map_vecMul f _ x u))

theorem IsExtendedAlgebraicAction.nice {B} (h : IsExtendedAlgebraicAction 𝒲 B) (nil : IsNilpotent (p : R)) : Nice (mat k j B) := by
  have one : (B 1).map j = 1 := by
    refine .trans (congrArg j.mapMatrix ((Matrix.map_injective integersInclusion_injective).eq_iff.1 (.trans ?_ io.mapMatrix.map_one.symm))) j.mapMatrix.map_one
    rw [h.eq 1 (one_mem _), map_tensorRepresentation, map_embO_map_io_eq_mats (one_mem _), ← tensorRepresentation_one]
    exact congrArg _ (funext fun σ => (embIn ℂ_[p] σ).mapMatrix.map_one)
  refine ⟨IsAct.eps k j (A := fun g => ((B g).map j).vecMulLinear) ⟨iwahori_le_monoid, fun _ => map_add _, by simp [one], fun x a y b v => by simp [h.mul x a y b]⟩,
    basis_lev.mem_iff.1 (show ∀ᶠ g in nhds 1, (mat k j B).A g = 1 from ?_), .function ..⟩
  have (σ : Emb p K) (a b) := LocalMonoidModule.near_eq j nil (f := fun g : GL (Fin N) K => integralEmbedding σ (g a b))
    (σ.toLinearMap.continuous_of_finiteDimensional.comp (Units.continuous_val.matrix_elem a b)) fun g m => coe_integralEmbedding σ ((mem_iwahori_iff₆.1 m).1.1 a b)
  simp only [← eventually_all] at this
  filter_upwards [LocalMonoidModule.near_eps (N := N) k j nil, this, LocalMonoidModule.eventually_mem_iwahori] with g a b m
  have : (B g).map j = 1 := by rw [← one, h.eq g m, h.eq 1 (one_mem _), map_tensorRepresentation, map_tensorRepresentation]; exact congrArg _ (funext fun σ => Matrix.ext (b σ))
  have (v : _) : j (normUnitPart (g.val.det ^ k)) • v ᵥ* (B g).map j = v := by rw [a, this, one_smul, Matrix.vecMul_one]
  exact LinearMap.ext this

variable [HasQuad K] (hp : 2 < p) {F : (∀ σ, (𝒲 σ).d) → Crit K s 𝒱} (hF : ∀ u (ω : AffinoidPoint K N), ω.w = w → F u ω = cf s w 𝒲 ω.y u)

theorem IsExtendedAlgebraicAction.mod_p {B} (h : IsExtendedAlgebraicAction 𝒲 B) : ∀ᶠ g in nhds 1, ∀ {R : Type} [CommRing R] (j : NormalClosureIntegers K →+* R) v, ∃ y, (mat k j B).A g v = v + p • y := by
  have key (O : Type) [CommRing O] : ∃ (Q : Type) (_ : CommRing Q) (π : O →+* Q), IsNilpotent (p : Q) ∧ ∀ {κ R : Type} [Fintype κ] [CommRing R] (j : O →+* R) (c) (B : Matrix κ κ O),
      (∀ v, π c • v ᵥ* B.map π = v) → ∀ v, ∃ y, j c • v ᵥ* B.map j = v + p • y := by
    refine ⟨_, inferInstance, Ideal.Quotient.mk (.span {(p : O)}), ⟨1, (pow_one _).trans (Ideal.Quotient.mk_singleton_self (p : O))⟩, fun j c B h v => ?_⟩
    have (a b : _) : (p : O) ∣ c * B a b - if b = a then 1 else 0 := (Ideal.Quotient.eq_zero_iff_dvd _ _).1 (by simpa [sub_eq_zero, Pi.single_apply] using congrFun (h (Pi.single a 1)) b)
    choose E e using this
    refine ⟨fun b => ∑ a, v a * j (E a b), funext fun b => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct, Finset.mul_sum, Matrix.map_apply, mul_left_comm (j c), ← map_mul, sub_eq_iff_eq_add'.1 (e _ _)]
    simp [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
  obtain ⟨Q, _, π, nil, H⟩ := key (NormalClosureIntegers K)
  obtain ⟨n, sm⟩ := (h.nice k π nil).smooth
  exact eventually_of_mem (basis_lev.mem n) fun g m R _ j => H j _ (B g) (LinearMap.congr_fun (sm g m))

def toC (B : GL (Fin N) K → Matrix κ κ (NormalClosureIntegers K)) (F : κ → Crit K s 𝒱) (w' : R) : (mat k j B).M →ₗ[R] (LocalMonoidModule.of (Crit.act s 𝒱) k j w').M :=
  letI := (Polynomial.eval₂RingHom j w').toAlgebra
  comb R F (NormalClosureIntegers K)

include hp

theorem centre (nil : IsNilpotent (p : R)) (h : IsUnif ϖ q) (w : R) : ∃ c : Rˣ, (LocalMonoidModule.of (Crit.act s 𝒱) k j w).A (dg N 0 ϖ) = ((q : R) ^ (∑ i, 𝒱.hw i) * c) • 1 := by
  have l := ((h.lt _).2 le_rfl).le
  have e : ‖(∏ σ, integralEmbedding σ ϖ.val).1‖ = ‖(q : NormalClosureIntegers K).1‖ := by
    rw [norm_q h, ← CritCl.norm_algebraMap_OK, map_prod]
    simp only [norm_prod, CritCl.algebraMap_integralEmbedding _ l, CritCl.norm_embedding₂, Finset.prod_const, Finset.card_univ, AlgHom.card]
  obtain ⟨u, hu⟩ := associated_of_dvd_dvd (NormalClosureIntegers.dvd_iff.2 e.le) (NormalClosureIntegers.dvd_iff.2 e.ge)
  rw [LocalMonoidModule.crit_centre 𝒱 k j w hp nil s l, ← hu]
  let _ := (Polynomial.eval₂RingHom j w).toAlgebra
  have := ArtinSoluble.PComplete.of_isNilpotent nil
  have a : IsUnit (normUnitPart (ϖ.val ^ (N * k))) := isUnit_iff_exists_inv.2 ⟨normUnitPart (ϖ.val ^ (N * k))⁻¹, by rw [← normUnitPart_mul, mul_inv_cancel₀ (zpow_ne_zero _ ϖ.ne_zero), normUnitPart_one]⟩
  have b : IsUnit (characterPow s R ϖ.val) := by
    obtain ⟨c, e⟩ := dvd_of_mul_right_dvd (mul_X_dvd_wpow_sub_one (R := R) (s := s) hp ϖ)
    rw [sub_eq_iff_eq_add.1 e]; exact ((Commute.all _ c).isNilpotent_mul_right nil).isUnit_add_one
  obtain ⟨c, hc⟩ := ((a.map j).mul ((u.isUnit.map j).pow (∑ i, 𝒱.hw i))).mul b
  exact ⟨c, congrArg₂ _ (by rw [hc, j.map_mul, j.map_pow, j.map_mul, map_natCast]; ring) rfl⟩

include hF

theorem cong_of {a : NormalClosureIntegers K} (pos : 0 < ‖a.1‖) {f : Crit K s 𝒱} {r} (h : ∀ ω : AffinoidPoint K N, ω.w = w → ‖f ω - ∑ u, io (r u) * cf s w 𝒲 ω.y u‖ ≤ ‖a.1‖) : Cong F w a f r :=
  mod_w hp pos fun ω e => by simpa only [Crit.sub_apply, RatioSeries.crit_sum, Crit.smul_apply, Polynomial.aeval_C, hF _ ω e, io] using h ω e

theorem eqvt_toC_of_isNilpotent {B : _ → Matrix _ _ (NormalClosureIntegers K)} (hB : ∀ x ∈ mon K N, ∀ ω : AffinoidPoint K N, cf s w 𝒲 (ω.mul x).y = (B x).map io *ᵥ cf s w 𝒲 ω.y) (nil : IsNilpotent (p : R)) {w' : R} (e : w' = w) :
    IsMonoidEquivariant _ _ (toC k j B F w') := fun g m => by
  subst e
  obtain ⟨n, z⟩ := nil
  have (u : _) : Cong F w ((p : NormalClosureIntegers K) ^ n) (Crit.act s 𝒱 g (F u)) (B g u) := cong_of hp hF (by rw [WeightCharacter.norm_p_pow]; exact RatioSeries.inv_prime_pow_pos₂ p n) fun ω e => by
    rw [Crit.act_apply hp m, hF _ _ ((ω.mul_w g).trans e), hB g m]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, sub_self, norm_zero, norm_nonneg]
  let _ := (Polynomial.eval₂RingHom j w).toAlgebra
  exact (comb_act (j := j) (fun _ => Polynomial.eval₂_at_natCast ..) (by rwa [j.map_pow, map_natCast]) this (j (normUnitPart (g.val.det ^ k))) :)

theorem steep_comparisonMap (dv : (p : ℤ) ^ 2 - 1 ∣ (w : ℤ)) (hw : ∀ σ, (𝒲 σ).hw = 𝒱.hw + Pi.single 0 (ell s w σ)) (h : IsUnif ϖ q) : ∃ c : ℕ, ∀ {R : Type} [CommRing R] (j : NormalClosureIntegers K →+* R) B {w' : R}, w' = w → Steep _ _ (toC k j B F w') 1 ϖ (p ^ c) (j (least q 𝒱 ϖ)) := by
  obtain ⟨c, re, sl⟩ := ((eventually_all.2 (exists_form hp dv hF)).and (norm_sub_sum_algebraicCoefficient_le hp hw)).exists
  have (n : ℕ) (f) : ∃ r, Cong F w (least q 𝒱 ϖ ^ n) ((p : (NormalClosureIntegers K)[X]) ^ c • Crit.act s 𝒱 (dg N 1 (ϖ ^ n)) f) r := by
    have l : ‖(ϖ ^ n).val‖ ≤ 1 := by rw [Units.val_pow_eq_pow_val, norm_pow]; exact pow_le_one₀ (norm_nonneg _) ((h.lt _).2 le_rfl).le
    have e : ‖(least q 𝒱 ϖ ^ n).1‖ = ‖(ϖ ^ n).val‖ ^ (Module.finrank ℚ_[p] K * ∑ i with i ≠ 0, 𝒱.hw i + 1) := by
      rw [Subring.coe_pow, norm_pow, norm_least h, Units.val_pow_eq_pow_val, norm_pow, pow_right_comm]
    refine (sl _ l f).imp fun r k => cong_of hp hF (e ▸ pow_pos (norm_pos_iff.2 (Units.ne_zero _)) _) fun ω z => ?_
    rw [e, Crit.smul_apply, Crit.act_apply hp (stepDiagonal_mem_monoid l), map_pow, map_natCast]
    exact k ω z
  refine ⟨c, fun {R _} j B w' e => ?_⟩
  subst e
  let _ := (Polynomial.eval₂RingHom j w).toAlgebra
  have hj (Q : (NormalClosureIntegers K)[X]) : algebraMap _ R Q = j (Q.eval (w : NormalClosureIntegers K)) := Polynomial.eval₂_at_natCast ..
  exact ⟨(comb_retr hj re :), fun n => (comb_near hj (this n) (j (normUnitPart ((dg N 1 (ϖ ^ n)).val.det ^ k))) :)⟩

end ArtinAllFields.EF.An.SmallSlope
