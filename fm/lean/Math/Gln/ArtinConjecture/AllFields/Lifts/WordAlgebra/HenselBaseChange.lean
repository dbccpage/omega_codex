import Gln.ArtinConjecture.AllFields.Lifts.WordAlgebra.AlgebraDefs
noncomputable section
namespace ArtinAllFields.GaloisLifts.WordAlgebraLifts
open CategoryTheory IsLocalRing ArtinSoluble ArtinSoluble.CA Polynomial TensorProduct
variable {B R R' V W U 𝔼 : Type} [CommRing B] [CommRing R] [CommRing R'] {g : B →+* R} {g' : R →+* R'} [AddCommGroup V] [Module B V]
  [AddCommGroup W] [Module R W] [AddCommGroup U] [Ring 𝔼] [Algebra B 𝔼] {I J : Ideal B} {z t : 𝔼}

namespace HenselBaseChange
theorem mul_mem (a : z ∈ I • (⊤ : Submodule B 𝔼)) (b : t ∈ J • (⊤ : Submodule B 𝔼)) : z * t ∈ (I * J) • (⊤ : Submodule B 𝔼) := by
  refine Submodule.smul_induction_on a (fun r h z _ => ?_) fun _ _ a b => by rw [add_mul]; exact add_mem a b
  rw [smul_mul_assoc, Submodule.mul_smul]
  exact Submodule.smul_mem_smul h (Submodule.smul_top_le_comap_smul_top J (LinearMap.mulLeft B z) b)

theorem left (z) (b : t ∈ I • (⊤ : Submodule B 𝔼)) : z * t ∈ I • (⊤ : Submodule B 𝔼) := Submodule.smul_top_le_comap_smul_top I (LinearMap.mulLeft B z) b
theorem right (z) (b : t ∈ I • (⊤ : Submodule B 𝔼)) : t * z ∈ I • (⊤ : Submodule B 𝔼) := Submodule.smul_top_le_comap_smul_top I (LinearMap.mulRight B z) b

theorem pow_mem (a : z ∈ I • (⊤ : Submodule B 𝔼)) (n : ℕ) : z ^ n ∈ I ^ n • (⊤ : Submodule B 𝔼) := by
  induction n with
  | zero => simp
  | succ n h => rw [pow_succ, pow_succ]; exact mul_mem h a

theorem exists_poly [Module.Finite B 𝔼] (h : z ∈ I • (⊤ : Submodule B 𝔼)) : ∃ (q : B[X]) (n : ℕ), aeval z q = 0 ∧ q.map (Ideal.Quotient.mk I) = X ^ n := by
  obtain ⟨q, m, -, c, e⟩ := LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero B (Algebra.lmul B 𝔼 z) I
    (by rintro _ ⟨a, rfl⟩; exact right a h)
  refine ⟨q, q.natDegree, Algebra.lmul_injective (R := B) (by rw [← aeval_algHom_apply, e, map_zero]), Polynomial.ext fun k => ?_⟩
  rcases lt_trichotomy k q.natDegree with l | rfl | l
  · simpa [l.ne, Ideal.Quotient.eq_zero_iff_mem] using Ideal.pow_le_self (by omega) (c k)
  · simp [m.leadingCoeff]
  · simp [l.ne', coeff_eq_zero_of_natDegree_lt l]

theorem coeff_mem {q : B[X]} {n : ℕ} (h : q.map (Ideal.Quotient.mk I) = X ^ n) (i) : (X ^ n - q).coeff i ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← coeff_map]; simp [h]

variable (B) in
theorem hensel [IsCNL B] [Algebra B R] [Module.Finite B R] (z : R) : ∃ u, z * u * (z * u) = z * u ∧ Small B (z * (1 - z * u)) := by
  let J := (maximalIdeal B).map (algebraMap B R)
  have : IsAdicComplete J R := (IsAdicComplete.map_algebraMap_iff ..).2 (isAdicComplete_of_finite _)
  have : IsArtinianRing (R ⧸ J) := let _ := Ideal.Quotient.field (maximalIdeal B); .of_finite (B ⧸ maximalIdeal B) _
  obtain ⟨n, u, e⟩ := IsArtinian.exists_pow_succ_smul_dvd (Ideal.Quotient.mk J z) (1 : R ⧸ J)
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨v, h⟩ : ∃ v, z ^ n * (1 - z ^ (n + 1) * v) ∈ J := ⟨u ^ (n + 1), by
    rw [← mul_pow]
    refine J.mem_of_dvd (mul_dvd_mul_left _ (one_sub_dvd_one_sub_pow _ _)) (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
    simp only [smul_eq_mul, map_mul, map_sub, map_pow, map_one, Nat.succ_eq_add_one] at e ⊢; linear_combination -e⟩
  obtain ⟨e, id, c⟩ := HenselianRing.is_henselian (I := J) (X * (X - C 1)) (monic_X.mul (monic_X_sub_C 1)) (z ^ (n + 1) * v)
    (J.mem_of_dvd ⟨-z * v, by simp; ring⟩ h) (.of_mul_eq_one (Ideal.Quotient.mk J (2 * z ^ (n + 1) * v - 1)) (by
      rw [← map_mul, Ideal.Quotient.mk_eq_one_iff_sub_mem]; exact J.mem_of_dvd ⟨-4 * z * v, by simp; ring⟩ h))
  have id : e * e = e := by simpa [mul_sub, sub_eq_zero] using id
  obtain ⟨w, hw⟩ := (Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot J c) (-1)).exists_right_inv
  have k : z * (z ^ n * v * e * w) = e := by linear_combination e * hw + w * id
  refine ⟨z ^ n * v * e * w, by rwa [k], n + 1, ?_⟩
  rw [k, Ideal.smul_top_eq_map, mul_pow, (IsIdempotentElem.one_sub id).pow_succ_eq]
  exact J.mem_of_dvd ⟨z, by ring⟩ (sub_mem h (J.mul_mem_left (z ^ n) c))

theorem vanish [IsCNL B] [Module.Finite B 𝔼] {a b : 𝔼} (s : Small B a ∨ Small B b) (e : a * t * b = t) : t = 0 := by
  have pw (n : ℕ) : a ^ n * t * b ^ n = t := by
    induction n with
    | zero => simp
    | succ n h =>
      conv_rhs => rw [← e, ← h]
      rw [pow_succ', pow_succ]; simp only [mul_assoc]
  refine IsHausdorff.haus (I := maximalIdeal B) inferInstance t fun k => SModEq.zero.2 ?_
  induction k with
  | zero => simp
  | succ k h =>
    rcases s with ⟨n, s⟩ | ⟨n, s⟩ <;> rw [← pw n]
    · rw [pow_succ']; exact right _ (mul_mem s h)
    · rw [pow_succ]; exact mul_mem (left _ h) s
end HenselBaseChange

def IsExt (η : V →ₛₗ[g] W) : Prop := letI := g.toAlgebra; ∃ e : R ⊗[B] V ≃ₗ[R] W, ∀ v, e (1 ⊗ₜ v) = η v

namespace IsExt
variable {η : V →ₛₗ[g] W}

variable (g) in
def of : letI := g.toAlgebra; (R ⊗[B] V ≃ₗ[R] W) → V →ₛₗ[g] W := letI := g.toAlgebra; fun e =>
  ⟨⟨fun v => e (1 ⊗ₜ v), by simp [tmul_add]⟩, fun c v => by dsimp only; rw [tmul_smul, ← algebraMap_smul R c, map_smul]; rfl⟩

theorem mk {e} : IsExt (of g (V := V) (W := W) e) := ⟨e, fun _ => rfl⟩

theorem ind (h : IsExt η) {P : W → Prop} (of : ∀ (r : R) v, P (r • η v)) (add : ∀ a b, P a → P b → P (a + b)) : ∀ w, P w := by
  let _ := g.toAlgebra
  obtain ⟨e, h⟩ := h
  refine e.surjective.forall.2 fun x => ?_
  induction x using TensorProduct.inductionOn with
  | tmul r v => rw [tmul_eq_smul_one_tmul, map_smul, h]; exact of r v
  | add _ _ a b => rw [map_add]; exact add _ _ a b

theorem lift [Module R U] (h : IsExt η) (f : V →ₛₗ[g] U) : ∃ F : W →ₗ[R] U, ∀ v, F (η v) = f v := by
  let _ := g.toAlgebra
  let _ := Module.compHom U g
  have : IsScalarTower B R U := .of_algebraMap_smul fun _ _ => rfl
  obtain ⟨e, h⟩ := h
  exact ⟨LinearMap.liftBaseChange R (⟨f.toAddHom, f.map_smulₛₗ⟩ : V →ₗ[B] U) ∘ₗ e.symm.toLinearMap, fun v => by
    rw [← h, LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply]; exact one_smul R (f v)⟩

theorem trans [Module R' U] {η' : W →ₛₗ[g'] U} (h : IsExt η) (h' : IsExt η') : ∃ θ : V →ₛₗ[g'.comp g] U, IsExt θ ∧ ∀ v, θ v = η' (η v) := by
  algebraize [g, g', g'.comp g]
  obtain ⟨e, h⟩ := h
  obtain ⟨e', h'⟩ := h'
  exact ⟨of _ ((AlgebraTensorModule.cancelBaseChange B R R' R' V).symm ≪≫ₗ e.baseChange R R' _ _ ≪≫ₗ e'), mk, fun v => by rw [← h', ← h]; rfl⟩

theorem cancel [Module R' U] {θ : V →ₛₗ[g'.comp g] U} (h : IsExt η) (h' : IsExt θ) : ∃ η' : W →ₛₗ[g'] U, IsExt η' ∧ ∀ v, η' (η v) = θ v := by
  algebraize [g, g', g'.comp g]
  obtain ⟨θ', ⟨e, k⟩, k'⟩ := h.trans (η' := of g' (.refl R' (R' ⊗[R] W))) mk
  obtain ⟨e', h'⟩ := h'
  exact ⟨of _ (e.symm ≪≫ₗ e'), mk, fun v => (congrArg e' (e.symm_apply_eq.2 ((k v).trans (k' v)).symm)).trans (h' v)⟩

theorem ker {P : Type} [AddCommGroup P] [Module B P] [Module R U] (h : IsExt η) (fl : g.Flat) (c : P →ₛₗ[g] U) (φ : P →ₗ[B] V) (φ' : U →ₗ[R] W)
    (co : ∀ f, φ' (c f) = η (φ f)) {K : Submodule B P} {F} (m : F ∈ Submodule.span R (c '' K)) (z : φ' F = 0) :
    F ∈ Submodule.span R (c '' ↑(φ.ker ⊓ K)) := by
  algebraize [g]
  obtain ⟨e, h⟩ := h
  obtain ⟨t, ht : ∀ k : K, t (1 ⊗ₜ k) = c k⟩ := lift (η := of g (.refl R (R ⊗[B] K))) mk (c.comp K.subtype)
  obtain ⟨x, rfl⟩ : F ∈ t.range := Submodule.span_le.2 (by rintro _ ⟨k, m, rfl⟩; exact ⟨_, ht ⟨k, m⟩⟩) m
  have : e.toLinearMap ∘ₗ (φ ∘ₗ K.subtype).baseChange R = φ' ∘ₗ t := LinearMap.ext fun x =>
    x.inductionOn (fun r k => by rw [tmul_eq_smul_one_tmul]; simp [h, ht, co]) fun _ _ a b => by simp only [map_add, a, b]
  obtain ⟨x, rfl⟩ := (Module.Flat.lTensor_exact R (φ ∘ₗ K.subtype).exact_subtype_ker_map x).1 (e.map_eq_zero_iff.1 ((LinearMap.congr_fun this x).trans z))
  clear m z
  induction x using TensorProduct.inductionOn with
  | tmul r v =>
    rw [LinearMap.lTensor_tmul, tmul_eq_smul_one_tmul, map_smul, ht]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨v.2, v.1.2⟩, rfl⟩)
  | add _ _ a b => simpa only [map_add] using add_mem a b

variable [IsLocalRing B] [IsLocalRing R] [IsLocalHom g]

theorem injective (h : IsExt η) (fl : g.Flat) : Function.Injective η := by
  algebraize [g]
  have : IsLocalHom (algebraMap B R) := ‹IsLocalHom g›
  have : Module.FaithfullyFlat B R := .of_flat_of_isLocalHom
  obtain ⟨e, h⟩ := h
  exact (injective_iff_map_eq_zero _).2 fun v => by simp [← h]

theorem mem_span (h : IsExt η) (fl : g.Flat) {v ξ} {r : R} (e : η v = r • η ξ) : v ∈ B ∙ ξ := by
  let _ := g.toAlgebra
  obtain ⟨F, hF⟩ := h.lift ((of g (.refl R (R ⊗[B] (V ⧸ B ∙ ξ)))).comp (B ∙ ξ).mkQ)
  refine (Submodule.Quotient.mk_eq_zero _).1 (injective (η := of g (.refl R _)) mk fl ?_)
  simpa [hF, (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton_self (R := B) ξ)] using congrArg F e

end IsExt

namespace HenselBaseChange
variable {y : (ℕ → B) →+* R}

variable (B V) in
theorem exists_coords [Module.Finite B V] : ∃ (k : ℕ) (v : Fin k → V), ∀ x, ∃ c : Fin k → B, ∑ i, c i • v i = x :=
  let ⟨k, v, e⟩ := Module.Finite.exists_fin (R := B) (M := V)
  ⟨k, v, fun _ => (Submodule.mem_span_range_iff_exists_fun B).1 (e ▸ trivial)⟩

variable (B) in
theorem seq_ind [Module.Finite B V] {P : (ℕ → V) → Prop} (of : ∀ (c : ℕ → B) v, P fun m => c m • v) (add : ∀ a b, P a → P b → P (a + b)) (f) : P f := by
  choose k v c e using exists_coords B V
  rw [show f = ∑ i, fun m => c (f m) i • v i from funext fun m => by simp [e]]
  exact Finset.sum_induction _ P add (by simpa using! of 0 0) fun _ _ => of _ _

theorem rel [IsNoetherianRing B] {ι : Type} [Fintype ι] (η : V →ₛₗ[cst y] W) {v : ι → V} {c : ι → ℕ → B} (h : ∀ m, ∑ i, c i m • v i = 0) :
    ∑ i, y (c i) • η (v i) = 0 := by
  refine seq_ind B (V := (Fintype.linearCombination B v).ker) (P := fun f => ∑ i, y (fun m => (f m).1 i) • η (v i) = 0) (fun d r => ?_)
    (fun a b h k => ?_) fun m => ⟨(c · m), h m⟩
  · have e (i) : y (fun m => (d m • r).1 i) = y d * cst y (r.1 i) := map_mul y d _
    simp only [e, mul_smul, ← Finset.smul_sum, ← η.map_smulₛₗ, ← map_sum, show ∑ i, r.1 i • v i = 0 from r.2, map_zero, smul_zero]
  · have e (i) : y (fun m => ((a + b) m).1 i) = y (fun m => (a m).1 i) + y fun m => (b m).1 i := map_add y _ _
    simp only [e, add_smul, Finset.sum_add_distrib, h, k, add_zero]

theorem exists_lim [IsNoetherianRing B] [Module.Finite B V] (η : V →ₛₗ[cst y] W) :
    ∃ L : (ℕ → V) →+ W, ∀ (c : ℕ → B) v, L (fun m => c m • v) = y c • η v := by
  choose k v c e using exists_coords B V
  have sp (f : ℕ → V) (d : Fin k → ℕ → B) (h : ∀ m, ∑ i, d i m • v i = f m) : ∑ i, y (fun m => c (f m) i) • η (v i) = ∑ i, y (d i) • η (v i) := by
    simpa [sub_smul, sub_eq_zero] using rel η (v := v) (c := fun i => (fun m => c (f m) i) - d i) (by simp [sub_smul, e, h])
  refine ⟨.mk' (fun f => ∑ i, y (fun m => c (f m) i) • η (v i)) fun a b => ?_, fun d x => ?_⟩
  · rw [sp (a + b) fun i => (fun m => c (a m) i) + fun m => c (b m) i] <;> simp [add_smul, Finset.sum_add_distrib, e]
  · refine (sp _ (fun i => d * Pi.constRingHom ℕ B (c x i)) (by simp [mul_smul, ← Finset.smul_sum, e])).trans ?_
    conv_rhs => rw [← e x]
    simp [Finset.smul_sum, mul_smul]

theorem exists_limHom [IsNoetherianRing B] [Module.Finite B 𝔼] {𝔼' : Type} [Ring 𝔼'] [Algebra R 𝔼'] (t : 𝔼 →+* 𝔼')
    (ht : ∀ (c : B) a, t (c • a) = cst y c • t a) : ∃ L : (ℕ → 𝔼) →+* 𝔼', ∀ (c : ℕ → B) v, L (fun m => c m • v) = y c • t v := by
  obtain ⟨L, h⟩ := exists_lim (y := y) ⟨t.toAddMonoidHom.toAddHom, ht⟩
  replace h : ∀ (c : ℕ → B) v, L (fun m => c m • v) = y c • t v := h
  have mul : ∀ a b, L (a * b) = L a * L b := seq_ind B (fun c v => seq_ind B (fun d w => by
    simp only [Pi.mul_def, smul_mul_smul_comm, h, ← map_mul]) (by simp +contextual [mul_add])) (by simp +contextual [add_mul])
  exact ⟨{ L with map_one' := by simpa using! h 1 1, map_mul' := mul }, h⟩

theorem corner [IsCNL B] [Module.Finite B 𝔼] {𝔼' : Type} [Ring 𝔼'] [Algebra R 𝔼'] {t : 𝔼 →+* 𝔼'} {L : (ℕ → 𝔼) →+* 𝔼'}
    (hL : ∀ (c : ℕ → B) v, L (fun m => c m • v) = y c • t v) (hy : Near y) {ε} (h : IsFit B z ε) : IsCorner (L (z ^ ·)) (t ε) := by
  have cs (v) : t v = L fun _ => v := by simpa using (hL 1 v).symm
  have id (n : ℕ) {e : 𝔼} (h : IsIdempotentElem e) : e ^ n * e = e := by rw [← pow_succ, h.pow_succ_eq]
  obtain ⟨N, hN⟩ := h.small
  obtain ⟨k, v, sp⟩ := Module.Finite.exists_fin (R := B) (M := 𝔼)
  have mem (n : ℕ) : z ^ n * (1 - ε) ∈ maximalIdeal B ^ (n / (N + 1)) • Submodule.span B (.range v) := by
    have := right (1 - ε) (right ((z * (1 - ε)) ^ (n % (N + 1))) (pow_mem (right (z * (1 - ε)) hN) (n / (N + 1))))
    rwa [← pow_succ, ← pow_mul, ← pow_add, Nat.div_add_mod, ((Commute.one_right z).sub_right h.comm).mul_pow, mul_assoc, id _ (.one_sub h.idem), ← sp] at this
  choose c hc e using fun n => (Submodule.mem_ideal_smul_span_iff_exists_sum _ _ _).1 (mem n)
  have : L (z ^ ·) * t (1 - ε) = 0 := by
    rw [cs, ← map_mul, show ((z ^ ·) * fun _ => 1 - ε) = ∑ i, fun n => c n i • v i from funext fun n => by simp [← e, Finsupp.sum_fintype], map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hL, hy _ fun k => ?_, zero_smul]
    exact ((Filter.eventually_ge_atTop (k * (N + 1))).filter_mono Nat.hyperfilter_le_atTop).mono fun n l =>
      Ideal.pow_le_pow_right ((Nat.le_div_iff_mul_le N.succ_pos).2 l) (hc n i)
  rw [map_sub, map_one, mul_one_sub, sub_eq_zero] at this
  obtain ⟨u, a, b⟩ := h.inv
  have zu : Commute z u := a.trans b.symm
  refine ⟨by rw [← map_mul, h.idem], .trans ?_ this.symm, this.symm, L (u ^ · * ε), ?_, ?_⟩ <;> simp only [cs, ← map_mul] <;>
    refine congrArg L (funext fun n => ?_) <;> simp only [Pi.mul_apply]
  · exact (h.comm.pow_left n).symm
  · rw [← mul_assoc, ← zu.mul_pow, a, id _ h.idem]
  · rw [mul_assoc, ← (h.comm.pow_left n).eq, ← mul_assoc, ← zu.symm.mul_pow, b, id _ h.idem]
end HenselBaseChange

theorem Perf.lift {Y : OperatorCalculus.Cx B} {Y'} (L : OperatorCalculus.Lift g Y Y') (h : Perf (g'.comp g) Y) : Perf g' Y' :=
  fun i => (h i).imp fun _ h => OperatorCalculus.RieszCalculus.of_eq (L.rankAt (z := 1) h) L.map.map_one

theorem Perf.map {Y : OperatorCalculus.Cx B} (h : Perf g Y) (g' : R →+* R') : Perf (g'.comp g) Y :=
  fun i => (h i).imp fun _ h => h.of_ker (by simp +contextual) fun _ u => u.map g'

theorem Perf.andThen {Y : OperatorCalculus.Cx B} {y : (ℕ → B) →+* R} {s : (ℕ → R) →+* R'} (h : Perf (s.comp (y.compLeft ℕ)) (OperatorCalculus.pi fun _ : ℕ => OperatorCalculus.pi fun _ : ℕ => Y)) :
    Perf (andThen y s) (OperatorCalculus.pi fun _ : ℕ => Y) := by
  obtain ⟨L, -⟩ := OperatorCalculus.Lift.exists_pi (Y := fun _ : ℕ => OperatorCalculus.pi fun _ : ℕ => Y) (fun k : ℕ => k.unpair.1)
    fun k => (OperatorCalculus.Lift.exists_eval (fun _ : ℕ => Y) k.unpair.2).choose
  refine .lift L ((congrArg (Perf · _) (RingHom.ext fun a => ?_)).mp h)
  exact congrArg s (funext fun n => congrArg y (funext fun m => show a n m = a (Nat.pair n m).unpair.1 (Nat.pair n m).unpair.2 by simp))

end ArtinAllFields.GaloisLifts.WordAlgebraLifts
