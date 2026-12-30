import Gln.GaussianModel.Arakelov.HermitianLineBundles.StrictInclusions.GradedModules
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

set_option maxHeartbeats 800000
noncomputable section
namespace Arakelov.Analysis
open MvPolynomial Finset Function
variable {σ A : Type} [CommRing A] [Algebra ℂ A] {r r' : ℝ}

theorem exists_character [Algebra.FiniteType ℂ A] {I : Ideal A} {a} (h : a ∉ I.radical) : ∃ φ : A →ₐ[ℂ] ℂ, (∀ x ∈ I, φ x = 0) ∧ φ a ≠ 0 := by
  have := isJacobsonRing_of_finiteType (A := ℂ) (B := A)
  obtain ⟨J, le, max, n⟩ : ∃ J, I ≤ J ∧ J.IsMaximal ∧ a ∉ J := by simpa [Ideal.radical_eq_jacobson, Ideal.jacobson] using h
  let := Ideal.Quotient.field J
  have := finite_of_finite_type_of_isJacobsonRing ℂ (A ⧸ J)
  exact ⟨IsAlgClosed.lift.comp (Ideal.Quotient.mkₐ ℂ J), fun x m => by simpa [Ideal.Quotient.eq_zero_iff_mem] using le m, by simpa [Ideal.Quotient.eq_zero_iff_mem]⟩

theorem exists_factor (R M : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ (n : ℕ) (f : (Fin n → R) →ₗ[R] M) (π : M →ₗ[R] Fin n → R) (δ : R), δ ≠ 0 ∧ ∀ a, f (π a) = δ • a := by
  obtain ⟨n, f, h⟩ := Module.Finite.exists_fin' R M
  obtain ⟨δ, π, ne, e⟩ := exists_retraction f.ker.injective_subtype
  exact ⟨n, f, f.ker.liftQ (δ • .id - f.ker.subtype ∘ₗ π) (fun x m => sub_eq_zero.2 congr($(e ⟨x, m⟩).1).symm) ∘ₗ (f.quotKerEquivOfSurjective h).symm.toLinearMap,
    δ, ne, h.forall.2 fun x => by simp; change f (δ • x - π x) = _; simp⟩

section
variable [Algebra (MvPolynomial σ ℂ) A] [IsScalarTower ℂ (MvPolynomial σ ℂ) A] (σ)

def below (φ : A →ₐ[ℂ] ℂ) (i : σ) : ℂ := φ (algebraMap (MvPolynomial σ ℂ) A (X i))

def AtMost (r : ℝ) (a : A) (S : ℝ) : Prop := 0 ≤ S ∧ ∀ φ, (∀ i, ‖below σ φ i‖ ≤ r) → ‖φ a‖ ≤ S

variable {σ}

theorem map_smul_below (φ : A →ₐ[ℂ] ℂ) (b : MvPolynomial σ ℂ) (a) : φ (b • a) = eval (below σ φ) b * φ a := by
  rw [Algebra.smul_def, map_mul]; exact congr($(aeval_unique (φ.comp (IsScalarTower.toAlgHom ℂ (MvPolynomial σ ℂ) A))) b * _)

variable [Finite σ] [Module.Finite (MvPolynomial σ ℂ) A]

variable (σ) in
theorem exists_atMost (pos : 0 ≤ r) (a : A) : ∃ S, AtMost σ r a S := by
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := MvPolynomial σ ℂ) (M := A)
  choose b e using fun x => (Submodule.mem_span_range_iff_exists_fun _).1 (hg.ge (x := x) trivial)
  refine ⟨∑ k, ∑ l, total r (b (a * g k) l), by positivity, fun φ h => ?_⟩
  have le x : ‖φ x‖ ≤ (∑ l, total r (b x l)) * ‖φ ∘ g‖ := by
    nth_rw 1 [← e x]; rw [map_sum, sum_mul]
    exact norm_sum_le_of_le _ fun l _ => by grw [map_smul_below, norm_mul, eval_le_total pos h, ← norm_le_pi_norm _ l]; rfl
  refine le_of_mul_le_mul_right ?_ (pos_of_mul_pos_right (lt_of_lt_of_le (by simp) (le 1)) (by positivity))
  rw [← norm_smul, pi_norm_le_iff_of_nonneg (by positivity)]
  exact fun k => by grw [← single_le_sum (by intros; positivity) (mem_univ k), ← le]; simp

variable (σ A) in
theorem exists_trace [IsReduced A] : ∃ (δ : MvPolynomial σ ℂ) (n : ℕ) (tr : A →ₗ[MvPolynomial σ ℂ] MvPolynomial σ ℂ), δ ≠ 0 ∧ (∀ a, (∀ x, tr (a * x) = 0) → δ • a = 0) ∧
    ∀ r a S z, AtMost σ r a S → (∀ i, ‖z i‖ ≤ r) → eval z δ ≠ 0 → ‖eval z (tr a)‖ ≤ n * (‖eval z δ‖ * S) := by
  have : Algebra.FiniteType ℂ A := .trans (S := MvPolynomial σ ℂ) inferInstance inferInstance
  obtain ⟨n, f, π, δ, ne, e⟩ := exists_factor (MvPolynomial σ ℂ) A
  obtain ⟨T, hT⟩ : ∃ T : A →ₗ[MvPolynomial σ ℂ] Matrix (Fin n) (Fin n) _, ∀ x u, (T x).mulVec u = π (x * f u) :=
    ⟨LinearMap.toMatrix'.toLinearMap ∘ₗ ((LinearMap.mul _ A).compl₂ f).compr₂ π, by simp⟩
  let ρ z x := (T x).map (eval z)
  have mul z x y : ρ z x * ρ z y = eval z δ • ρ z (x * y) := by
    rw [← Matrix.map_mul, show T x * T y = δ • T (x * y) from Matrix.ext_iff_mulVec.2 (by simp [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, hT, e, mul_assoc])]
    ext; simp [ρ]
  have root z x μ : μ ∈ (ρ z x).charpoly.roots ↔ (Matrix.scalar _ μ - ρ z x).det = 0 := by simp [(Matrix.charpoly_monic _).ne_zero, Matrix.eval_charpoly]
  have tr z x : eval z (T x).trace = (ρ z x).charpoly.roots.sum := by rw [← Matrix.trace_eq_sum_roots_charpoly, AddMonoidHom.map_trace]
  have up {z x μ} (d : eval z δ ≠ 0) (m : μ ∈ (ρ z x).charpoly.roots) : μ = 0 ∨ ∃ φ : A →ₐ[ℂ] ℂ, below σ φ = z ∧ μ = eval z δ * φ x := by
    refine or_iff_not_imp_left.2 fun μ0 => ?_
    obtain ⟨u, u0, h⟩ := Matrix.exists_mulVec_eq_zero_iff.2 ((root ..).1 m)
    obtain ⟨U, hU⟩ : ∃ U : A →+ Fin n → ℂ, ∀ a, U a = (ρ z a).mulVec u := ⟨.mk' (fun a => (ρ z a).mulVec u) (by simp [ρ, Matrix.map_add, Matrix.add_mulVec]), fun _ => rfl⟩
    have h : U x = μ • u := by simpa [hU, Matrix.sub_mulVec, sub_eq_zero, eq_comm] using h
    have mul a b : eval z δ • U (a * b) = (ρ z a).mulVec (U b) := by simp [hU, mul, Matrix.smul_mulVec]
    have smul (b : MvPolynomial σ ℂ) a : U (b • a) = eval z b • U a := by rw [hU, hU, ← Matrix.smul_mulVec]; congr; ext; simp [ρ]
    have one : eval z δ • U x = μ • U 1 := by rw [← one_mul x, mul, h, Matrix.mulVec_smul, hU]
    let I : Ideal A := ⟨U.ker.toAddSubmonoid, fun a b (k : U b = 0) => by simpa [k, d] using mul a b⟩
    obtain ⟨φ, k, -⟩ := exists_character (I := I) (a := 1) fun ⟨_, (k : U _ = 0)⟩ => by rw [one_pow] at k; simp [k, d, h, μ0, u0] at one
    refine ⟨φ, funext fun i => ?_, ?_⟩
    · simpa [map_smul_below, sub_eq_zero] using k (X (R := ℂ) i • 1 - C (σ := σ) (z i) • 1) (show U _ = 0 by simp [smul])
    · simpa [map_smul_below, sub_eq_zero] using k (C (σ := σ) μ • 1 - C (σ := σ) (eval z δ) • x) (show U _ = 0 by simp [smul, one])
  have down (φ : A →ₐ[ℂ] ℂ) x (d : eval (below σ φ) δ ≠ 0) : eval (below σ φ) δ * φ x ∈ (ρ (below σ φ) x).charpoly.roots := by
    have val u : φ (f u) = ∑ i, φ (f (Pi.single i 1)) * eval (below σ φ) (u i) := by nth_rw 1 [pi_eq_sum_univ' u]; simp [map_smul_below, mul_comm]
    refine (root ..).2 (Matrix.exists_vecMul_eq_zero_iff.1 ⟨fun i => φ (f (Pi.single i 1)), fun z => d ?_, funext fun j => ?_⟩)
    · simpa [e, map_smul_below, funext_iff.1 z] using val (π 1)
    · have := val ((T x).mulVec (Pi.single j 1))
      conv_lhs at this => rw [hT, e, map_smul_below, map_mul, ← mul_assoc]
      simp [Matrix.vecMul_sub, sub_eq_zero]; rw [mul_comm]; simpa using! this
  refine ⟨δ, n, Matrix.traceLinearMap _ _ _ ∘ₗ T, ne, fun a h => ?_, fun r a S z ⟨S0, h⟩ l d => ?_⟩
  · by_contra k
    obtain ⟨φ, -, k⟩ := exists_character (I := ⊥) (a := δ • a) fun h => k (IsNilpotent.eq_zero h)
    rw [map_smul_below] at k
    have d := left_ne_zero_of_mul k
    set z := below σ φ
    let x := ∏ μ ∈ (ρ z a).charpoly.roots.toFinset, (1 - a * algebraMap ℂ A (eval z δ / μ))
    obtain ⟨y, hy⟩ : a ∣ 1 - x := by rw [← Ideal.Quotient.eq_zero_iff_dvd]; simp [x]
    have val (ψ : A →ₐ[ℂ] ℂ) (e : below σ ψ = z) (n : ψ a ≠ 0) : ψ x = 0 := by
      rw [map_prod]; exact prod_eq_zero (Multiset.mem_toFinset.2 (e ▸ down ψ a (e ▸ d))) (by simp; field_simp; simp)
    have m := down φ (1 - x) d
    rw [map_sub φ, val φ rfl (right_ne_zero_of_mul k), map_one, sub_zero, mul_one] at m
    have sum := tr z (1 - x)
    rw [show (T (1 - x)).trace = 0 from hy ▸ h y, Multiset.sum_eq_nsmul_single (eval z δ) fun μ n m => ?_] at sum
    · simp [d] at sum; exact (Matrix.charpoly_monic _).ne_zero (sum (Polynomial.isRoot_of_mem_roots m))
    obtain e | ⟨ψ, e, rfl⟩ := up d m
    · exact e
    by_cases k : ψ a = 0
    · simp [x, k]
    · simp [val ψ e k] at n
  · refine (congrArg norm (tr z a)).trans_le ((norm_multiset_sum_le _).trans ?_)
    grw [Multiset.sum_le_card_nsmul _ (‖eval z δ‖ * S) (Multiset.forall_mem_map_iff.2 fun μ m => ?_), Multiset.card_map, nsmul_eq_mul, Polynomial.card_roots']
    · simp
    obtain rfl | ⟨φ, rfl, rfl⟩ := up d m
    · rw [norm_zero]; positivity
    · grw [norm_mul, h φ l]

theorem exists_traces [IsReduced A] (pos : 0 < r) (l : r < r') : ∃ (n : ℕ) (π : A →ₗ[MvPolynomial σ ℂ] Fin n → MvPolynomial σ ℂ), π.ker ≤ .torsion _ _ ∧
    ∀ k, ∃ C, ∀ a S, AtMost σ r' a S → total r (π a k) ≤ C * S := by
  obtain ⟨δ, m, tr, ne, ker, le⟩ := exists_trace σ A
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := MvPolynomial σ ℂ) (M := A)
  obtain ⟨C, -, hC⟩ := exists_total_le (σ := σ) pos l
  have p := (pos.trans l).le
  refine ⟨n, .pi fun k => δ • tr ∘ₗ .mulRight _ (g k), fun a h => ⟨⟨δ, by simpa⟩, ker a ?_⟩, fun k => ?_⟩
  · exact LinearMap.congr_fun (LinearMap.ext_on_range hg (f := tr ∘ₗ .mulLeft _ a) (g := 0) fun k => by simpa [ne] using congrFun h k)
  obtain ⟨K, K0, hK⟩ := exists_atMost σ p (g k)
  refine ⟨C * total r' δ ^ 2 * m * K, fun a S ⟨S0, h⟩ => (hC (δ * tr (a * g k)) (total r' δ * (m * (total r' δ * (S * K)))) fun z l => ?_).trans_eq (by ring)⟩
  rw [map_mul, norm_mul]
  by_cases d : eval z δ = 0
  · rw [d, norm_zero, zero_mul]; positivity
  · grw [le r' _ (S * K) z ⟨by positivity, fun φ l => by grw [map_mul, norm_mul, h φ l, hK φ l]⟩ l d, eval_le_total p l, eval_le_total p l]

theorem Grading.torsion (g : Grading σ A) : ∃ δ : MvPolynomial σ ℂ, (δ ≠ 0 ∧ ∃ k, δ.IsHomogeneous k) ∧ ∀ a : Submodule.torsion (MvPolynomial σ ℂ) A, δ • a = 0 := by
  let s := g.sub (.torsion _ _) fun a ⟨b, e⟩ => ⟨⟨dilate g.q b, mem_nonZeroDivisors_of_ne_zero <|
    (map_ne_zero_iff _ (dilate_injective (mod_cast g.one_lt.ne_bot))).2 (nonZeroDivisors.coe_ne_zero b)⟩, (g.map_smul' b a).symm.trans ((congrArg g.θ e).trans (map_zero _))⟩
  exact s.exists_kills (Submodule.span_eq_top_of_span_eq_top ℂ _ _ s.span) fun a h => ⟨h, a.2.elim fun b e => ⟨b, nonZeroDivisors.coe_ne_zero b, Subtype.ext e⟩⟩
end

theorem exists_le_sup {n} [Algebra (MvPolynomial (Fin n) ℂ) A] [IsScalarTower ℂ (MvPolynomial (Fin n) ℂ) A] [Module.Finite (MvPolynomial (Fin n) ℂ) A] [IsReduced A]
    (g : Grading (Fin n) A) (mul : ∀ x y, g.θ (x * y) = g.θ x * g.θ y) {p : Seminorm ℂ A} (pos : 0 < r) (l : r < r') (bd : Bounded (Fin n) p r) :
    ∃ C, ∀ a S, AtMost (Fin n) r' a S → p a ≤ C * S := by
  induction n using Nat.strong_induction_on generalizing A r r' with | _ n ih =>
  wlog tors : ∃ δ : MvPolynomial (Fin n) ℂ, δ ≠ 0 ∧ (∃ k, δ.IsHomogeneous k) ∧ algebraMap _ A δ = 0 generalizing A r with H
  swap
  · obtain ⟨δ, ne, ⟨k, hom⟩, z⟩ := tors
    have z' (a : A) : δ • a = 0 := by simp [Algebra.smul_def, z]
    obtain _ | n := n
    · exact ⟨0, fun a => by simp [eq_zero_of_smul ne (z' a)]⟩
    obtain ⟨s⟩ := exists_step ne hom pos l
    let := Algebra.compHom A (aeval (R := ℂ) s.t).toRingHom
    have a : s.Acts A := fun _ _ => rfl
    have := a.tower; have := a.finite z'
    exact (ih n n.lt_succ_self (a.grading g) mul s.pos s.lt (a.bd pos bd)).imp fun C h a S k => h a S ⟨k.1, fun φ l =>
      k.2 φ fun i => (s.norm_lt (φ.comp (IsScalarTower.toAlgHom ..)) (by simp [z]) (fun j => aeval_X (R := ℂ) s.t j ▸ l j) i).le⟩
  obtain ⟨ρ, l, l'⟩ := exists_between l
  obtain ⟨δ, ⟨ne, k, hom⟩, z⟩ := g.torsion
  obtain ⟨m, π, ker, h⟩ := exists_traces (σ := Fin n) (A := A) (pos.trans l) l'
  choose K hK using h
  let J := (Ideal.span {algebraMap _ A δ}).radical
  have mem {a} (h : a ∈ J) : ∃ (e : ℕ) (x : A), a ^ (e + 1) = δ • x :=
    h.imp fun e h => (Ideal.mem_span_singleton.1 h).elim fun x h => ⟨x * a, by rw [pow_succ, h, Algebra.smul_def, mul_assoc]⟩
  obtain ⟨q, hq, le⟩ := strict g (i := π.prod (Ideal.Quotient.mkₐ _ J).toLinearMap) ((injective_iff_map_eq_zero _).2 fun a h =>
    have ⟨e, x, k⟩ := mem (Ideal.Quotient.eq_zero_iff_mem.1 congr($h.2))
    IsNilpotent.eq_zero ⟨e + 2, by rw [pow_succ', k, mul_smul_comm, ← smul_mul_assoc, show δ • a = 0 from congr($(z ⟨a, ker congr($h.1)⟩).1), zero_mul]⟩) pos l bd
  have : IsReduced (A ⧸ J) := (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)
  have pow a e : g.θ a ^ (e + 1) = g.θ (a ^ (e + 1)) := by induction e <;> simp_all [pow_succ]
  obtain ⟨C, hC⟩ := H (A := A ⧸ J) (g.quot (J.restrictScalars _) fun a h => have ⟨e, x, k⟩ := mem h
      ⟨e + 1, by rw [pow, k, g.map_smul hom, smul_comm, Algebra.smul_def δ]; exact Ideal.mem_span_singleton.2 ⟨_, rfl⟩⟩)
    (Ideal.Quotient.mk_surjective.forall₂.2 fun x y => by exact congrArg (Ideal.Quotient.mk J) (mul x y)) (pos.trans l) l' (fun i => (hq i).comp (.inr ..))
    ⟨δ, ne, ⟨k, hom⟩, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.le_radical (Ideal.mem_span_singleton_self _))⟩
  refine ⟨∑ k, K k * q (Pi.single k 1, 0) + C, fun a S h => (le a).trans ?_⟩
  rw [show π.prod (Ideal.Quotient.mkₐ _ J).toLinearMap a = ∑ k, π a k • (Pi.single k 1, 0) + (0, Ideal.Quotient.mk J a) by
    ext1 <;> simp [Prod.fst_sum, Prod.snd_sum, ← pi_eq_sum_univ']]
  grw [map_add_le_add, map_sum_le, add_mul, sum_mul]
  refine add_le_add (sum_le_sum fun k _ => ?_) (hC _ S ⟨h.1, fun φ => h.2 (φ.comp (Ideal.Quotient.mkₐ ℂ J))⟩)
  grw [bd_total (pos.trans l).le hq _ _, hK k a S h, mul_right_comm]

end Arakelov.Analysis
