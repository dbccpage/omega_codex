import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.GroundField.Representations
import Gln.ArtinConjecture.SolubleLayers.Algebra.Density.SahLemma
noncomputable section
namespace ArtinSoluble.G.Base
open R Matrix Setting.PointWeights MatRep Submodule

section
variable {κ G V M : Type} [Field κ] [Group G] [AddCommGroup V] [Module κ V] [AddCommGroup M] [Module κ M]

theorem polarise (a b : G → V) (ha : ∀ x y, a (x * y) = a x + a y) (hb : ∀ x y, b (x * y) = b x + b y) {ζ ζ' : κ} (hζ : ζ ≠ ζ')
    (hz : ∀ x, ∃ y, a y = ζ • a x ∧ b y = ζ' • b x) (β : V →ₗ[κ] V →ₗ[κ] M) (a₀ b₀ : V) (N : Submodule κ M)
    (h : ∀ x, β (a x + a₀) (b x + b₀) ∈ N) : ∀ x ∈ span κ (Set.range a), ∀ y ∈ span κ (Set.range b), β x y ∈ N := by
  have a1 : a 1 = 0 := by simpa using ha 1 1
  have b1 : b 1 = 0 := by simpa using hb 1 1
  have k : ∀ x y, β (a x) (b y) + β (a y) (b x) ∈ N := fun x y => by
    convert N.sub_mem (N.add_mem (h (x * y)) (h 1)) (N.add_mem (h x) (h y)) using 1
    simp only [ha, hb, a1, b1, zero_add, map_add, LinearMap.add_apply]; abel
  rw [← map₂_le, map₂_span_span, span_le]
  rintro _ ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
  obtain ⟨x', e1, e2⟩ := hz x
  refine (N.smul_mem_iff (sub_ne_zero.mpr hζ)).mp ?_
  convert N.sub_mem (k x' y) (N.smul_mem ζ' (k x y)) using 1
  simp only [e1, e2, map_smul, LinearMap.smul_apply]; module

theorem exists_finite_span {I : Type} [FiniteDimensional κ M] (f : I → M) : ∃ (n : ℕ) (s : Fin n → I), ∀ i, f i ∈ span κ (Set.range fun k => f (s k)) := by
  obtain ⟨g, h1, h2, -⟩ := exists_fun_fin_finrank_span_eq κ (Set.range f)
  choose s hs using h1
  exact ⟨_, s, fun i => by simp only [hs]; exact h2.ge (subset_span ⟨i, rfl⟩)⟩

end

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {C : Ctx D} {v z : Place p} {I σ B : Type} {b : Bool} {F T : Set (Place p)}

namespace Pt
variable (P : Pt C)

theorem cocycle_mul {P : Pt C} [CommRing B] [Algebra P.A B] {ρ : MatRep D.GK (ZMod p) B} {k} (h : k ∈ ρ.cocycles P.A T) (a b : D.GK) :
    k (a * b) = k a + ρ a *ᵥ k b := h.mul a b

theorem η_H {γ : D.GK} (h : γ ∈ InducedSubgroupH D) : P.η γ = 1 := h.1.2 _ P.η

theorem U_H (b : Bool) {γ : D.GK} (h : γ ∈ InducedSubgroupH D) : P.U b γ = 1 := by simp [P.U_K1 b (g := γ) h.1.1, P.η_H h, xi_eq_one_of_mem (γ := γ.1) h]

theorem through_basePoint (b : Bool) : P.PassesThroughLine b P.z₀ := thr P.through fun _ => D.K1_le_Kω P.test.K1

theorem exists_central : ∃ (z : D.GK) (ζ : C.κˣ), ↑z ∈ D.K1 ∧ eps p z = 1 ∧ ¬ IsOfFinOrder ζ ∧ (∀ g, z * g * z⁻¹ * g⁻¹ ∈ InducedSubgroupH D) ∧
    ∀ b, P.U b z = (ζ : C.κ) • 1 ∧ P.U b (D.cK z) = (ζ⁻¹ : C.κˣ).1 • 1 := by
  have l := P.test.line
  have h1 : ↑(fr C P.z₀) ∈ D.K1 := (coe_fr C l).symm ▸ P.test.K1
  have key : ∀ s : Finset (ZMod p), ∃ z : D.GK, ↑z ∈ D.K1 ∧ eps p z = 1 ∧ P.η z = P.η (fr C P.z₀) ^ s.card ∧
      ∀ j, D.ξ j z = ∏ a ∈ s, D.ξ (j - a) (fr C P.z₀) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, one_mem _, by simp⟩
    | insert a s ha ih =>
      obtain ⟨z, z1, z2, z3, z4⟩ := ih
      obtain ⟨g, hK, hg, hr⟩ := Reached.rot_surj (D := D) .K a
      have := D.conj_mem_K1 (D.K_le_F hK) h1
      refine ⟨⟨g, hK⟩ * fr C P.z₀ * ⟨g, hK⟩⁻¹ * z, D.K1.mul_mem this z1, by simp [z2, Nine.eps_frob l.deep (isFrob_fr C l)],
        by simp [ha, z3, pow_succ'], fun j => (D.ξ_mul_K1 (D.K1_le_K this) z1 j).trans ?_⟩
      rw [Finset.prod_insert ha, z4, ← D.ξ_conj hK h1 (j - a), D.act_Kω hg, hr, add_sub_cancel]
  obtain ⟨z, z1, z2, z3, z4⟩ := key .univ
  replace z4 := fun j => (z4 j).trans ((Equiv.subLeft j).prod_comp (D.ξ · (fr C P.z₀)))
  refine ⟨z, P.η z * θ C (D.ξ 0 z), z1, z2, ?_, fun g => ⟨(comm_mem_Ab z1 g.2).1, fun j => ((comm_mem_Ab z1 g.2).2 j).trans ?_⟩, fun b => ⟨?_, ?_⟩⟩
  · rw [z3, (P.through_basePoint false).eq, ← (isIdx C l).val, Finset.card_univ, ZMod.card, inv_pow, ← map_pow, ← map_inv, ← map_mul,
      (θ_injective C).isOfFinOrder_iff, z4, coe_fr C l]
    exact not_isOfFinOrder_of_isMulTorsionFree fun e => P.test.prod _ (inv_mul_eq_one.mp e).symm
  · rw [wt_eq _ z.2, wt_eq _ z.2, z4, z4, div_self']
  · simp only [P.U_K1 b z1, smul_one_eq_diagonal, z4]
  · simp only [P.U_K1 b (g := D.cK z) (D.conj_mem_K1 D.c_mem_F z1), smul_one_eq_diagonal, η_c, D.coe_conj_complexConjugation, D.ξ_c _ _ z.2, z4, map_inv, mul_inv]

theorem _root_.ArtinSoluble.G.Base.ne_inv {ζ : C.κˣ} (h : ¬ IsOfFinOrder ζ) : (ζ : C.κ) ≠ (ζ⁻¹ : C.κˣ) := fun e =>
  h (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, by rw [pow_two, mul_eq_one_iff_eq_inv]; exact Units.ext e⟩)

theorem span_U (b : Bool) : span C.κ (Set.range fun g : {g : D.GK // eps p g = 1 ∧ ↑g ∈ D.Kω} => P.U b g) = ⊤ :=
  Nine.span_of_smul (.refl _ _) (Nine.span_V D (θ_injective C)) fun g => ⟨g, _, Units.ne_zero _, P.U_eq b g⟩

theorem sah_lin_and_sah_tate_lin (b : Bool) : Density.SahLemmaHypotheses (P.U b).lin (InducedSubgroupH D) ∧ Density.SahLemmaHypotheses ((P.U b).tate P.A).lin (InducedSubgroupH D) := by
  obtain ⟨z, ζ, z1, -, hζ, hz, e⟩ := P.exists_central
  have n : (InducedSubgroupH D).Normal := ⟨fun _ h g => conj_mem_commutatorKernelV g.2 h⟩
  have h1 : (ζ : C.κ) ≠ 1 := fun e => hζ (Units.val_eq_one.mp e ▸ .one)
  refine ⟨⟨n, fun γ h => LinearMap.ext (by simp [P.U_H b h]),
    Nine.span_of_smul toLin' (P.span_U b) fun g => ⟨g, 1, one_ne_zero, LinearMap.ext (by simp)⟩, z, hz,
    Density.isUnit_sub_one_of_scalar (by simp [(e b).1, smul_mulVec]) h1⟩,
    n, fun γ h => LinearMap.ext (by simp [tate_eq, P.U_H b (inv_mem h)]),
    Nine.span_of_smul ((transposeLinearEquiv _ _ C.κ C.κ).trans toLin') (P.span_U b) fun g => ⟨g.1⁻¹, 1, one_ne_zero, LinearMap.ext (by simp [tate_eq])⟩,
    z⁻¹, fun g => ?_, Density.isUnit_sub_one_of_scalar (by simp [P.tate_K1 b z1, (e b).1, smul_mulVec]) h1⟩
  simpa [mul_assoc] using n.conj_mem _ (inv_mem (hz g)) z⁻¹

variable {P}

theorem PassesThroughLine.conj (h : P.PassesThroughLine b v) : P.PassesThroughLine b (D.c • v) := by
  have l := h.line.smul D.conjugation_mem_conjugationFixedField
  have e := C.φ_smul h.line _ D.conjugation_mem_conjugationFixedField
  refine ⟨l, mt (P.cStable.mem_of_c_smul P.level.stable v) h.notMem, ?_, fun hb => e ▸ D.conj_mem_Kω D.c_mem_F (h.split hb)⟩
  rw [show fr C (D.c • v) = D.cK (fr C v) from Subtype.ext (by rw [coe_fr C l, D.coe_conj_complexConjugation, coe_fr C h.line, e]), η_c, h.eq, root_conj_smul_eq_inv C h.line]

theorem _root_.ArtinSoluble.G.Base.Near.fr_eq {γ : D.GK} (n : Near C T γ v z) (l : Line D v) : ∃ x : D.GK, ↑x ∈ ramKer D.K T ∧ fr C z = γ * fr C v * x :=
  ⟨(γ * fr C v)⁻¹ * fr C z, by simpa [coe_fr C l, coe_fr C n.line] using n.frob, (mul_inv_cancel_left _ _).symm⟩

theorem PassesThroughLine.near (h : P.PassesThroughLine b v) {γ : D.GK} (hγ : γ ∈ InducedSubgroupH D) (n : Near C T γ v z) (le : P.S ⊆ T) : P.PassesThroughLine b z := by
  obtain ⟨x, hx, e⟩ := n.fr_eq h.line
  have : P.η x = 1 := Units.ext (by rw [← alg_of, ← cl_coe, cl_eq_one_of_mem_ramKer (ramKer_mono le_rfl le hx), map_one, map_one]; rfl)
  exact ⟨n.line, fun e => n.new _ (le e) rfl, by simp [e, this, P.η_H hγ, h.eq, n.rt], fun _ => D.K1_le_Kω n.K1⟩

variable (P) in
structure Tests (F : Set (Place p)) (z : σ → Place p) : Prop where
  norm : Norm D (pairs D z) Sum.swap
  good : ∀ a, D.Good (pairs D z a)
  new : ∀ a, New F (pairs D z a)
  thr : ∀ b a, P.PassesThroughLine b (pairs D z a)

variable [CommRing B] [Algebra C.κ B] [Algebra P.A B]

variable (C) in
def _root_.ArtinSoluble.G.Base.fz (z : Place p) : (D.GK → ZMod p → B) →ₗ[B] B := ⟨⟨fun k => k (fr C z) (idx C z), fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem _root_.ArtinSoluble.G.Base.fz_apply (k : D.GK → ZMod p → B) : fz C z k = k (fr C z) (idx C z) := rfl

variable (P B) in
theorem exists_test_lines [Finite σ] (γ : σ → InducedSubgroupH D) (hT : IsPrimeSet D.K T) (hF : Bdd F) : ∃ z : σ → Place p, P.Tests F z ∧
    ∀ ρ : MatRep D.GK (ZMod p) B, (∀ γ ∈ InducedSubgroupH D, ρ γ = 1) → ∀ k ∈ ρ.cocycles P.A T, ∀ s,
      fz C (z s) k = k (γ s) (idx C P.z₀) + fz C P.z₀ k ∧
      fz C (D.c • z s) k = k (D.cK (γ s)) (idx C (D.c • P.z₀)) + fz C (D.c • P.z₀) k := by
  obtain ⟨z, n, h⟩ := P.test.exists_family (fun s => (γ s).1) (fun s => (γ s).2) (bdd_union (bdd_union hT.finite hF) P.level.finite)
  refine ⟨z, ⟨n, ?_, ?_, ?_⟩, fun ρ hρ k hk s => ?_⟩
  · rintro (s | s); exacts [(h s).1.good, (h s).2.good]
  · exact new_pairs fun s v hv => (h s).1.new v (.inl (.inr hv))
  · rintro b (s | s)
    exacts [(P.through_basePoint b).near (γ s).2 (h s).1 Set.subset_union_right,
      (P.through_basePoint b).conj.near (γ := D.cK (γ s)) (conj_mem_of_mem (γ s).2) (h s).2 Set.subset_union_right]
  have key : ∀ {v z} (γ : D.GK), γ ∈ InducedSubgroupH D → Line D v → Near C (T ∪ F ∪ P.S) γ v z → fz C z k = k γ (idx C v) + fz C v k := fun γ hγ l n => by
    obtain ⟨x, hx, e⟩ := n.fr_eq l
    have : k x = 0 := IsContCocycle.ramKer hk hT.stable (ramKer_mono le_rfl (fun _ h => .inl (.inl h)) hx)
    simp [fz_apply, e, n.idx, cocycle_mul hk, this, hρ γ hγ]
  exact ⟨key _ (γ s).2 P.test.line (h s).1, key (D.cK (γ s)) (conj_mem_of_mem (γ s).2) (P.test.line.smul D.conjugation_mem_conjugationFixedField) (h s).2⟩

theorem IsCyclotomicTwist.H {ν : D.GK →* Bˣ} {ρ : MatRep D.GK (ZMod p) B} (h : P.IsCyclotomicTwist b ν ρ) : ∀ γ ∈ InducedSubgroupH D, ρ γ = 1 := fun γ hγ => by
  simp [h.deep (g := γ) (eps_eq_one_of_mem hγ), P.U_H b hγ]

variable (C) in
def _root_.ArtinSoluble.G.Base.values (k : I → D.GK → ZMod p → B) (j : ZMod p) : Submodule C.κ (I → B) :=
  span C.κ (Set.range fun (γ : InducedSubgroupH D) i => k i γ j)

theorem mem_values [Fintype I] {k : I → D.GK → ZMod p → C.κ} (hk : ∀ i, k i ∈ (P.U b).cocycles P.A T) {x : I → C.κ}
    (h : ∀ a : I → C.κ, ∑ i, a i • k i ∈ LinearMap.range (cobd (P.U b).lin) → ∑ i, a i * x i = 0) (j) : x ∈ values C k j := by
  classical
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp fun l hl => ?_
  obtain ⟨a, rfl⟩ := (dotProductEquiv C.κ I).surjective l
  refine h a (Bundle.mem_range_iff.mpr (by_contra fun n => ?_))
  obtain ⟨γ, hγ, e⟩ := (P.sah_lin_and_sah_tate_lin b).1.exists_ne_zero (cocycle_mul (sum_mem fun i _ => smul_mem _ (a i) (hk i))) n (ℓ := LinearMap.proj j)
    fun e => one_ne_zero (LinearMap.congr_fun e 1)
  exact e (by simpa [dotProduct] using (mem_dualAnnihilator _).mp hl _ (subset_span ⟨⟨γ, hγ⟩, rfl⟩))

section
variable {b : I → Bool} {ν : D.GK →* Bˣ} {ρ : I → MatRep D.GK (ZMod p) B} {k : I → D.GK → ZMod p → B}
  (h : ∀ i, P.IsCyclotomicTwist (b i) ν (ρ i)) (hk : ∀ i, k i ∈ (ρ i).cocycles P.A T)
include h hk

theorem apply_conj {γ : D.GK} (hγ : γ ∈ InducedSubgroupH D) (g : D.GK) (i : I) : k i (g * γ * g⁻¹) = ρ i g *ᵥ k i γ :=
  Density.cocycle_conj (ρ := (ρ i).lin) (cocycle_mul (hk i)) (LinearMap.ext (by simp [(h i).H γ hγ])) g

theorem mul_mem_values (g : D.GK) {j} {x : I → B} (hx : x ∈ values C k j) :
    (fun i => (ν g : B) * algebraMap C.κ B (D.branch C.κ (b i) g)) * x ∈ values C k j := by
  refine (span_le (p := (values C k j).comap (LinearMap.mulLeft C.κ _))).mpr ?_ hx
  rintro _ ⟨γ, rfl⟩
  let Φ : Matrix (ZMod p) (ZMod p) C.κ →ₗ[C.κ] I → B := ∑ a, (entryLinearMap C.κ C.κ j a ∘ₗ LinearMap.mulLeft C.κ (P.U false g)).smulRight
    fun i => ν g * algebraMap C.κ B (D.branch C.κ (b i) g) * k i γ a
  have e : ∀ y i, Φ (P.U false y) i = ∑ a, P.U false (g * y) j a • (ν g * algebraMap C.κ B (D.branch C.κ (b i) g) * k i γ a) := by simp [Φ]
  have : ⊤ ≤ (values C k j).comap Φ := by
    rw [← P.span_U false, span_le]
    rintro _ ⟨y, rfl⟩
    refine subset_span ⟨⟨g * y * γ * (g * y)⁻¹, conj_mem_commutatorKernelV (g * y).2 γ.2⟩, funext fun i => ?_⟩
    simp only []
    rw [e, apply_conj h hk γ.2, (h i).eq, U_eq, U_eq, map_mul ν, (h i).triv y y.2.1, map_mul (D.branch _ (b i)), D.branch_Kω _ y.2.2]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Matrix.smul_apply, Matrix.map_apply]
    simp [Algebra.smul_def]; ring
  have := this (mem_top (x := P.U false g⁻¹))
  rw [SetLike.mem_coe, mem_comap] at *
  convert this using 1
  ext i
  rw [e, mul_inv_cancel]; simp [one_apply]

theorem exists_bilinear {M : Type} [AddCommGroup M] [Module C.κ M] [FiniteDimensional C.κ M] (β : (I → B) →ₗ[C.κ] (I → B) →ₗ[C.κ] M)
    (hT : IsPrimeSet D.K T) (hF : Bdd F) : ∃ (n : ℕ) (z : Fin n → Place p), P.Tests F z ∧
      ∀ x y, (∀ j, x ∈ values C k j) → (∀ j, y ∈ values C k j) →
        β x y ∈ span C.κ (Set.range fun s => β (fun i => fz C (z s) (k i)) fun i => fz C (D.c • z s) (k i)) := by
  let a := fun (γ : InducedSubgroupH D) i => k i γ (idx C P.z₀)
  let a' := fun (γ : InducedSubgroupH D) i => k i (D.cK γ) (idx C (D.c • P.z₀))
  obtain ⟨n, γ, hγ⟩ := exists_finite_span (κ := C.κ) fun γ => β (a γ + fun i => fz C P.z₀ (k i)) (a' γ + fun i => fz C (D.c • P.z₀) (k i))
  obtain ⟨z, hz, e⟩ := P.exists_test_lines B γ hT hF
  obtain ⟨u, ζ, -, ue, hζ, -, hu⟩ := P.exists_central
  have hc : ∀ γ : InducedSubgroupH D, D.cK γ ∈ InducedSubgroupH D := fun γ => conj_mem_of_mem γ.2
  refine ⟨n, z, hz, fun x y hx hy => ?_⟩
  simp only [fun i => e _ (h i).H _ (hk i)]
  refine polarise a a' (fun x y => funext fun i => ?_) (fun x y => funext fun i => ?_) (ne_inv hζ)
    (fun x => ⟨⟨u * x * u⁻¹, conj_mem_commutatorKernelV u.2 x.2⟩, funext fun i => ?_, funext fun i => ?_⟩) β _ _ _ hγ x (hx _) y (span_mono ?_ (hy (idx C (D.c • P.z₀))))
  · simp [a, cocycle_mul (hk i), (h i).H _ x.2]
  · simp [a', cocycle_mul (hk i), (h i).H _ (hc x)]
  · simp only [a, apply_conj h hk x.2, (h i).deep ue, (hu _).1, smul_one_eq_diagonal]
    simp [Algebra.smul_def]
  · simp only [a', map_mul, map_inv, apply_conj h hk (hc x), (h i).deep (g := D.cK u) (by simp [ue]), (hu _).2, smul_one_eq_diagonal]
    simp [Algebra.smul_def]
  · rintro _ ⟨x, rfl⟩
    have m := conj_mem_commutatorKernelV (inv_mem (D.N_le_K D.c_sq)) (conj_mem_of_mem (γ := x.1) x.2)
    exact ⟨⟨⟨_, D.K1_le_K m.1.1⟩, m⟩, funext fun i => congrArg (k i · _) (Subtype.ext (by simp [mul_assoc]))⟩

end

variable (P)

theorem exists_detect (hF : Bdd F) : ∃ (σ : Type) (_ : Fintype σ) (z : σ → Place p), P.Tests F z ∧
    ∀ b d : Bool, (cond d ((P.U b).tate P.A) (P.U b)).Detects P.A P.S (marks C z) (rows C C.κ z) := by
  let ρ := fun x : Bool × Bool => cond x.2 ((P.U x.1).tate P.A) (P.U x.1)
  have hs : ∀ x, Density.SahLemmaHypotheses (ρ x).lin (InducedSubgroupH D) := by rintro ⟨b, _ | _⟩; exacts [(P.sah_lin_and_sah_tate_lin b).1, (P.sah_lin_and_sah_tate_lin b).2]
  have : ∀ x, FiniteDimensional C.κ ((ρ x).cocycles P.A P.S) := fun x =>
    Bundle.finiteDim D.K_le_E P.level (by obtain ⟨b, _ | _⟩ := x; exacts [P.isRep b, (P.isRep b).tate P.level.pPlaces_subset]) le_rfl
  choose n γ hγ using fun x => exists_finite_span (κ := C.κ) (M := Module.Dual C.κ ((ρ x).cocycles P.A P.S))
    fun γ : InducedSubgroupH D => (⟨⟨fun k => k.1 γ (idx C P.z₀), fun _ _ => rfl⟩, fun _ _ => rfl⟩ + (fz C P.z₀).domRestrict _)
  obtain ⟨z, hz, e⟩ := P.exists_test_lines C.κ (fun s : Σ x, Fin (n x) => γ s.1 s.2) P.level.toIsPrimeSet hF
  refine ⟨_, inferInstance, z, hz, fun b d k hk h0 => by_contra fun hn => ?_⟩
  replace e := e (ρ (b, d)) (fun γ h => ext_of_mulVec_single fun i => by rw [one_mulVec]; exact LinearMap.congr_fun ((hs _).trivial γ h) _) k hk
  have key : ∀ γ : InducedSubgroupH D, k γ (idx C P.z₀) + fz C P.z₀ k = 0 := fun δ =>
    (span_le (p := LinearMap.ker (Module.Dual.eval C.κ ((ρ (b, d)).cocycles P.A P.S) ⟨k, hk⟩))).mpr
      (by rintro _ ⟨s, rfl⟩; exact (e ⟨_, s⟩).1.symm.trans (by simpa [fz_apply] using h0 ⟨_, s⟩)) (hγ (b, d) δ)
  obtain ⟨δ, hδ, h⟩ := (hs (b, d)).exists_ne_zero (cocycle_mul hk) hn (ℓ := LinearMap.proj (idx C P.z₀)) fun e => one_ne_zero (LinearMap.congr_fun e 1)
  exact h (by simpa [show k 1 = 0 by simpa using cocycle_mul hk 1 1] using (key ⟨δ, hδ⟩).trans (key 1).symm)

theorem exists_probe_ne_zero {k} (hk : k ∈ (P.U b).cocycles P.A P.S) (h0 : k ∉ LinearMap.range (cobd (P.U b).lin)) (hF : Bdd F) :
    ∃ q : D.Probe, New F q.w ∧ P.PassesThroughLine b q.w ∧ fz C q.w k ≠ 0 := by
  obtain ⟨z, ζ, -, -, hζ, -, hz⟩ := P.exists_central
  have l := P.test.line
  have u1 : ↑(fr C P.z₀) ∈ D.K1 := (coe_fr C l).symm ▸ P.test.K1
  have ue := Nine.eps_frob l.deep (isFrob_fr C l)
  have ui : Function.Injective (D.ξ · (fr C P.z₀)) := (coe_fr C l).symm ▸ P.test.inj
  generalize fr C P.z₀ = u at *
  obtain ⟨g₂, hg₂⟩ : ∃ g : D.GK, ↑g = (u * D.c) ^ 2 := ⟨⟨_, D.K1_le_K (sq_mem_K1 (by simpa))⟩, rfl⟩
  have m := (P.sah_lin_and_sah_tate_lin b).1.moves_inert ((MulAut.conj u).toMonoidHom.comp D.cK.toMonoidHom) (fun γ h => conj_mem_commutatorKernelV u.2 (conj_mem_of_mem h)) (z := z)
    (by simp [(hz b).1, smul_mulVec]) (fun x => by
      change P.U b (u * D.cK z * u⁻¹) *ᵥ x = _
      rw [map_mul, map_mul, (hz b).2, mul_smul_one, smul_mul_assoc, ← map_mul, mul_inv_cancel, map_one, smul_mulVec, one_mulVec])
    (mt Units.isOfFinOrder_val.mp hζ) (ne_inv hζ) (cocycle_mul hk) (mt Bundle.mem_range_iff.mpr h0) (ℓ := LinearMap.proj 0)
    (fun e => one_ne_zero (LinearMap.congr_fun e 1)) g₂
  obtain ⟨γ, hγ, hne⟩ := Density.Moves.exists_forall_ne_zero fun _ : Unit => m
  obtain ⟨q, hq, -, t, ht, r, r1, hr, e⟩ := Setting.PointWeights.exists_over (D := D) (u := γ.1 * u.1) (S := Place.char ⁻¹' (Place.char '' (F ∪ P.S))) (mul_mem hγ.1.1 u1)
    (by simp [ue, eps_eq_one_of_mem (γ := γ.1) hγ]) (fun j hj e => by
      simp only [D.ξ_mul_K1 γ.2 u1, xi_eq_one_of_mem (γ := γ.1) hγ, one_mul, div_eq_one] at e
      exact ZMod.ne_neg_self ((Fact.out : p.Prime).odd_of_ne_two (Nine.odd D)) hj (ui e))
    ⟨fun x _ v hv => by simpa using hv, Set.Finite.subset (bdd_union hF P.level.finite) (Set.image_preimage_subset _ _)⟩
  obtain ⟨lq, iq⟩ := probe_line_and_inert q .K
  have th : P.PassesThroughLine b q.w := thr (P.anti.through P.twist (isFld_K D) lq (I_le lq) iq) fun _ => C.frob_testPrime q ▸ D.K1_le_Kω q.φ_mem_K1
  refine ⟨q, fun v hv e => hq ⟨v, .inl hv, e⟩, th, fun h => hne () ?_⟩
  have := ArtinSoluble.Lines.dot_conj hk (Bundle.ℓ_φ ((P.tw b).lined (w := fun _ : Unit => q.w) (fun _ _ _ => rfl) (fun _ => th) false) ())
    (g := ⟨t, D.K1_le_K ht⟩) (y := γ * (u * D.cK γ * u⁻¹) * g₂ * ⟨r, D.K1_le_K r1⟩)
    (Subtype.ext (by simp only [Subgroup.coe_mul, coe_fr C lq]; simp [C.frob_testPrime, e, hg₂, pow_two, mul_assoc]))
  rw [cocycle_mul hk, IsContCocycle.ramKer hk P.level.stable (g := ⟨r, _⟩) (ramKer_mono le_rfl (fun v h => by exact ⟨v, .inr h, rfl⟩) hr),
    P.U_K1 b (g := ⟨t, _⟩) ht, single_vecMul_diagonal, single_dotProduct, single_dotProduct, ← fz_apply k, h] at this
  simpa [idx_eq_zero_of_probe] using this

end Pt
end ArtinSoluble.G.Base
