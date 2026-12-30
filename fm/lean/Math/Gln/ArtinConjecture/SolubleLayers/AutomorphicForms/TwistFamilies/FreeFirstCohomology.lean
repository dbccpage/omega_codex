import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.TwistFamilies.Defs
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.TwistFamilies.FiniteComplex
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs
noncomputable section
namespace ArtinSoluble.X.CohomologyInFamilies
open ArtinSoluble.P Filter Topology IsLocalRing
open PadicHodge (Qp Γ)
open scoped Matrix
variable {p : ℕ} [Fact p.Prime] {H : Subgroup (Γ p)} {d f r : ℕ}

theorem exists_basis (hp : p ≠ 2) (hH : IsOpen (H : Set (Γ p))) {A F : Type} [CommRing A] [CA.IsCNL A] [Finite (ResidueField A)] [Algebra ℤ_[p] A]
    (mem : (p : A) ∈ maximalIdeal A) [Field F] (red : A →+* F) {τ : Γ p → Matrix (Fin d) (Fin d) A} (hτ : IsMat (maximalIdeal A) H τ) {γ} (hγ : γ ∈ H)
    (h0 : red (τ γ - 1).det ≠ 0) (h2 : red (τ γ - algebraMap ℤ_[p] A (cyclotomicCharacter (Qp p) p γ.toRingEquiv) • 1).det ≠ 0) :
    ∃ (s : A) (c : Fin (H.index * d) → Γ p → Fin d → A) (m : ℕ) (k : Fin m → H × Fin d) (l : Matrix (Fin (H.index * d)) (Fin m) A),
      red s ≠ 0 ∧ (∀ j, IsCoc (maximalIdeal A) H τ (c j) ∧ l *ᵥ read k (c j) = Pi.single j s) ∧
      ∀ x : A →+* Qp p, IsPt (maximalIdeal A) x → x s ≠ 0 → ∀ y ∈ P.Z1 H (ofMatrix fun g => (τ g).map x),
        l.map x *ᵥ read k y = 0 ↔ y ∈ P.B1 H (ofMatrix fun g => (τ g).map x) := by
  obtain rfl | d0 := eq_zero_or_neZero d
  · exact ⟨1, 0, 0, Fin.elim0, 0, by simp, fun j => j.elim0, fun x _ _ y _ => by rw [Subsingleton.elim y 0]; exact iff_of_true (funext fun j => j.elim0) (zero_mem _)⟩
  have : CompactSpace H := isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen hH).isCompact
  have cts (k : ℕ) (i j) (a : H) := (eventually_nhds_subtype_iff (H : Set (Γ p)) a _).2 (hτ.cts i j k a a.2)
  have mul (a b : H) (i j) : τ (a * b) i j = ∑ l, τ a i l * τ b l j := by rw [hτ.mul _ a.2 _ b.2]; rfl
  obtain ⟨m, k, B, W, δ, hm, δ0, P, bw⟩ : ∃ (m : ℕ) (k : Fin m → H × Fin d) (B : Matrix (Fin d) (Fin m) A) (W : Matrix (Fin m) (Fin d) A) (δ : A),
      m = H.index * d + (d + d) ∧ red δ ≠ 0 ∧ FiniteComplex.Pres (fun (g : H) i j => τ g i j) k B ∧ B * W = δ • 1 := by
    obtain ⟨k, B, W, P⟩ := FiniteComplex.exists_pres (FiniteComplex.euler mem hH (ρ := fun g i j => τ g i j) (Matrix.ext_iff.2 hτ.one) mul (cts · · · 1) fun _ _ => rfl) (Prod.mk ⟨γ, hγ⟩)
    refine ⟨_, k, B, W, _, by simp; ring, ?_, P⟩
    rw [← Matrix.det_transpose]; convert h2 using 3; ext; simp [Matrix.one_apply, -algebraMap_smul]
  have cob (j) : (fun g : H × Fin d => (τ g.1 - 1) g.2 j) ∈ FiniteComplex.Z fun (g : H) i j => τ g i j :=
    FiniteComplex.mem_Z'.2 ⟨fun a b i => by simp [mul, mul_sub, Matrix.one_apply], fun k i a => (cts k i j a).mono fun _ h => by simpa using h⟩
  let D : Matrix (Fin m) (Fin d) A := .of fun l => (τ (k l).1 - 1) (k l).2
  have bd : B * D = 0 := Matrix.ext fun i j => P.rel (cob j) i
  obtain ⟨Q, bq, qw, qd⟩ : ∃ Q : Matrix (Fin m) (Fin m) A, B * Q = 0 ∧ Q * W = 0 ∧ Q * D = δ • D :=
    ⟨δ • 1 - W * B, by simp [Matrix.mul_sub, ← Matrix.mul_assoc, bw], by simp [Matrix.sub_mul, Matrix.mul_assoc, bw, bd]⟩
  obtain ⟨U, ud⟩ : ∃ U : Matrix (Fin d) (Fin m) A, U * D = δ • (τ γ - 1) := by
    choose u c e using P.lift bq
    refine ⟨.of fun i l => u l (⟨γ, hγ⟩, i), Matrix.ext fun i j => ?_⟩
    have h := P.inj (Submodule.sum_smul_mem _ (t := .univ) (D · j) fun l _ => c l) (Submodule.smul_mem _ δ (cob j))
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e, mul_comm (D _ _)] at h
    exact h (fun l => Matrix.ext_iff.2 qd l j) (⟨γ, hγ⟩, i)
  obtain ⟨s, C, l, s0, bc, lc, ex⟩ := FiniteComplex.split (r := H.index * d) red (B := B) (U := (τ γ - 1).adjugate * U * Q) (W := (δ * (τ γ - 1).det) • W) (D := D)
    (a := δ * (δ * (τ γ - 1).det)) (by simpa) (by simp [δ0, h0]) (by rw [Matrix.mul_smul, bw, smul_smul, mul_comm])
    (by simp [Matrix.mul_assoc, qd, ud, Matrix.adjugate_mul, smul_smul, mul_assoc]) bd (by simp [Matrix.mul_assoc, qw])
  choose c hc e using P.lift bc
  obtain ⟨c, rfl⟩ : ∃ b : _ → Γ p → Fin d → A, c = fun j g => b j g.1 g.2 := by
    classical exact ⟨fun j g i => if h : g ∈ H then c j (⟨g, h⟩, i) else 0, by simp⟩
  replace hc (j) := FiniteComplex.mem_Z'.1 (hc j)
  refine ⟨s, c, m, k, l, s0, fun j => ⟨⟨fun a x b y => funext ((hc j).1 ⟨a, x⟩ ⟨b, y⟩),
    fun i n a h => (eventually_nhds_subtype_iff (H : Set (Γ p)) ⟨a, h⟩ _).1 ((hc j).2 n i ⟨a, h⟩)⟩, ?_⟩, fun x pt x0 y hy => ?_⟩
  · rw [show read k (c j) = (C · j) from funext (e j)]
    exact funext fun i => (Matrix.ext_iff.2 lc i j).trans (by simp [Matrix.one_apply, Pi.single_apply])
  have point {y : H → Fin d → Qp p} (c) (h : ∀ a b : H, y (a * b) = y a + (τ a).map x *ᵥ y b) := P.point x pt.le pt.lt (y := y) c fun a b => congrFun (h a b)
  have cy : Continuous fun g : H => y g := continuous_pi fun i => (hy.2 (.proj i)).restrict
  have my (a b : H) : y (a * b) = y a + (τ a).map x *ᵥ y b := hy.1 a a.2 b b.2
  have hD (u l) : (D.map x *ᵥ u) l = ((τ (k l).1).map x *ᵥ u - u) (k l).2 := by
    change (x.mapMatrix (τ (k l).1 - 1) *ᵥ u) (k l).2 = _; rw [map_sub, map_one, Matrix.sub_mulVec, Matrix.one_mulVec]; rfl
  refine (ex x x0 (read k y) (funext (point cy my).1)).trans (exists_congr fun u => ⟨fun e g h => ?_, fun e => funext fun l => (congrFun (e _ (k l).1.2) _).trans (hD u l).symm⟩)
  have cτ : Continuous fun g : H => (τ g).map x := continuous_matrix fun i j => Metric.continuous_iff'.2 fun a ε ε0 => by
    let J : Ideal A := ⟨⟨⟨{a | ‖x a‖ < ε}, fun a b => by simpa using (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt a b)⟩, by simpa⟩,
      fun a v m => by simpa using (mul_le_of_le_one_left (norm_nonneg _) (pt.le a)).trans_lt m⟩
    obtain ⟨n, le⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := maximalIdeal A) (J := J)
      (fun a m => (exists_pow_lt_of_lt_one ε0 (pt.lt a m)).imp fun n l => by simpa [J]) (IsNoetherian.noetherian _)
    exact (cts n i j a).mono fun b m => by simpa [J, dist_eq_norm] using le m
  refine sub_eq_zero.1 (funext ((point (y := fun g => y g - ((τ g).map x *ᵥ u - u)) (cy.sub ((cτ.matrix_mulVec continuous_const).sub continuous_const))
    fun a b => ?_).2 (fun l => sub_eq_zero.2 ((congrFun e l).trans (hD u l))) ⟨g, h⟩))
  simp [my, hτ.mul _ a.2 _ b.2, Matrix.mulVec_sub]; abel

end ArtinSoluble.X.CohomologyInFamilies
