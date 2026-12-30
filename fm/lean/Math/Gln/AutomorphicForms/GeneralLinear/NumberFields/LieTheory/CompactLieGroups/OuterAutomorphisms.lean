import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.ActionOnSimpleRoots
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.InnerAutomorphisms
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.Pinnings
import Gln.GaussianModel.Foundations.CompactLieGroups.SimpleFactors
import Mathlib.Algebra.Lie.Sl2

open Matrix Function Complex Module Topology
open ModelCorollaries.Statement (Rep)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Unique.SixP
open GaussianFoundations.Lie ActP SimpleP IndepP
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
variable {d r l : ℕ} {T : RealCoordinateSpace₂ r → Mat d} {a : Fin l → RealWeightSpace r} {h : Fin l → RealCoordinateSpace₂ r} {e : Fin l → Mat d} {i k : Fin l}
theorem symm (N : Normed T a h) (i k) : a k (h i) = a i (h k) := ofReal_injective (by rw [← N, ← N, trace_mul_comm])

theorem T_ne (N : Normed T a h) (p : ∀ i, 0 < a i (h i)) (i) : T (h i) ≠ 0 := fun z => (p i).ne' (ofReal_injective (by rw [← N, z]; simp))

theorem half (L : Ladder T a h e) (N : Normed T a h) (p : ∀ i, 0 < a i (h i)) (n : i ≠ k) (z : a k (h i) ≠ 0) : 2 * a k (h i) ≤ -a i (h i) := by
  obtain ⟨t, w, c⟩ := L
  have q := (p i).ne'
  have s : IsSl2Triple ((2 / a i (h i)) • T (h i)) (e i) ((2 / a i (h i)) • (e i)ᴴ) :=
    ⟨smul_ne_zero (by positivity) (T_ne N p i), by rw [lie_smul, c, ite_eq_left rfl], by
      rw [smul_lie, w, smul_smul, div_mul_cancel₀ _ q, two_smul, two_smul], by
      rw [smul_lie, lie_smul, wt_adj t (w i), smul_comm _ ((-a i) (h i)), smul_smul, LinearMap.neg_apply, mul_neg, div_mul_cancel₀ _ q, neg_smul, two_smul, two_smul]⟩
  have v : s.HasPrimitiveVectorWith (e k)ᴴ (2 / a i (h i) * -a k (h i)) :=
    ⟨fun z => T_ne N p k (by rw [← ite_eq_left (c := k = k) (e := (0 : Mat d)) (t := T (h k)) rfl, ← c, z, lie_zero]),
      by rw [smul_lie, wt_adj t (w k), smul_smul, LinearMap.neg_apply], by rw [c, ite_eq_right n]⟩
  obtain ⟨m, E⟩ := v.exists_nat
  have m1 : (1 : ℝ) ≤ m := by
    exact_mod_cast Nat.pos_of_ne_zero fun z' => by simp [z', q, z] at E
  rw [← E, div_mul_eq_mul_div, le_div_iff₀ (p i)] at m1
  linarith

open scoped ComplexOrder in
theorem lie_zero' (L : Ladder T a h e) (n : i ≠ k) (z : a k (h i) = 0) : ⁅e i, e k⁆ = 0 := by
  obtain ⟨t, w, c⟩ := L
  have he : ⁅e i, (e i)ᴴ⁆ = T (h i) := by rw [c, ite_eq_left rfl]
  have z' : ⁅e k, (e i)ᴴ⁆ = 0 := by rw [c, ite_eq_right n.symm]
  have E : (a k (h i) : ℂ) * ((e k)ᴴ * e k).trace = -(⁅e i, e k⁆ᴴ * ⁅e i, e k⁆).trace := by
    rw [← real_smul, ← trace_smul, ← mul_smul_comm, ← w, ← he, lie_lie, ← lie_skew (e i)ᴴ (e k), z', lie_adj, tr_lie, neg_zero, lie_zero, zero_sub, mul_neg, trace_neg]
  rw [z, ofReal_zero, zero_mul, zero_eq_neg] at E
  exact trace_conjTranspose_mul_self_eq_zero_iff.1 E

def graph (_ : Normed T a h) : SimpleGraph (Fin l) := .fromRel fun i k => a k (h i) ≠ 0
theorem adj (N : Normed T a h) : (graph N).Adj i k ↔ i ≠ k ∧ a k (h i) ≠ 0 := by
  rw [graph, SimpleGraph.fromRel_adj, symm N k i, or_self]

theorem ineq [Nonempty (Fin l)] (L : Ladder T a h e) (N : Normed T a h) (p : ∀ i, 0 < a i (h i)) (I : Injective T) (J : LinearIndependent ℝ a) (x : Fin l → ℝ) (hx : ∀ i, 0 < x i) :
    ∑ i, ∑ k, (if (graph N).Adj i k then x i * x k else 0) < 2 * ∑ i, x i ^ 2 := by
  obtain ⟨s, s0, ss⟩ : ∃ s : Fin l → ℝ, (∀ i, 0 < s i) ∧ ∀ i, a i (h i) = s i ^ 2 :=
    ⟨fun i => √(a i (h i)), fun i => Real.sqrt_pos.2 (p i), fun i => (Real.sq_sqrt (p i).le).symm⟩
  obtain ⟨y, y0, rfl⟩ : ∃ y : Fin l → ℝ, (∀ i, 0 < y i) ∧ (fun i => y i * s i) = x :=
    ⟨fun i => x i / s i, fun i => div_pos (hx i) (s0 i), funext fun i => div_mul_cancel₀ _ (s0 i).ne'⟩
  have fa : ∀ i, form L.1 (h i) = a i := fun i => LinearMap.ext fun Z => congrArg re (N i Z)
  have n : ∑ i, y i • h i ≠ 0 := fun z => by
    have := congrArg (form L.1) z
    simp only [map_sum, map_smul, fa, map_zero] at this
    exact (y0 (Classical.arbitrary _)).ne' (Fintype.linearIndependent_iff.1 J y this _)
  have := form_pos L.1 I n
  simp only [map_sum, map_smul, fa, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum] at this
  have key (i k) : 2 * (y i * (y k * a k (h i))) + (if (graph N).Adj i k then y i * s i * (y k * s k) else 0) ≤ if k = i then 2 * (y i * s i) ^ 2 else 0 := by
    by_cases q : k = i
    · subst q; simp only [SimpleGraph.irrefl, ↓reduceIte, ss]; exact le_of_eq (by ring)
    rw [ite_eq_right q]
    by_cases z : a k (h i) = 0
    · simp [adj, z]
    rw [ite_eq_left ((adj N).2 ⟨Ne.symm q, z⟩)]
    have h1 := half L N p (Ne.symm q) z
    have h2 := half L N p q (symm N i k ▸ z)
    rw [← symm N i k, ss] at h2
    rw [ss] at h1
    have : 2 * a k (h i) + s i * s k ≤ 0 := by nlinarith [sq_nonneg (s i - s k)]
    nlinarith [mul_nonneg (mul_pos (y0 i) (y0 k)).le (neg_nonneg.2 this)]
  have S := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => key i k
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum _ _ (2 : ℝ)] at S
  linarith
end

variable {G : Cpt} [IsLie G] [ConnectedSpace G] {d r : ℕ} {j : RealCoordinateSpace₂ r →ₗ[ℝ] CompactLieAlgebra G} {H : RealCoordinateSpace₂ r} (P : Pin j H)

theorem top {M : Subgroup G} (k : IsClosed (M : Set G)) (t : ∀ Z, Exp (j Z) ∈ M) (x : ∀ i (u : ℝ), Exp (u • P.X i) ∈ M ∧ Exp (u • P.Y i) ∈ M) : M = ⊤ :=
  eq_top_of_Exp_mem fun W => Exp_mem k (LieSubalgebra.lieSpan_le.2 (by
    rintro _ ((⟨Z, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) <;> refine (mem_subAlg k).2 fun u => ?_
    exacts [map_smul j u Z ▸ t _, (x i u).1, (x i u).2]) (P.span.ge (LieSubalgebra.mem_top W)))

theorem nonempty (h24 : St_inner) (s : IsSimple G) : Nonempty (Fin P.l) := by
  by_contra! n
  have := top P (M := Subgroup.center G) inferInstance (fun Z => mem_center_iff_Ad.2 fun X => by rw [(h24.1 G r j H P).1 Z n.elim]; rfl) n.elim
  obtain ⟨a, b, q⟩ := s.noncomm
  exact q (Subgroup.mem_center_iff.1 (this.ge (Subgroup.mem_top b)) a)

theorem split (s : IsSimple G) (S : Set (Fin P.l)) (c : ∀ i ∈ S, ∀ k ∉ S, (⁅P.X k, P.X i⁆ = 0 ∧ ⁅P.X k, P.Y i⁆ = 0) ∧ ⁅P.Y k, P.X i⁆ = 0 ∧ ⁅P.Y k, P.Y i⁆ = 0)
    {i₀ k₀} (i0 : i₀ ∈ S) : k₀ ∈ S := by
  by_contra k0
  let N : Subgroup G := ⟨⟨⟨{g | ∀ i ∈ S, Ad g (P.X i) = P.X i ∧ Ad g (P.Y i) = P.Y i}, fun {a b} p q i m => by simp [p i m, q i m]⟩, by simp⟩,
    fun {a} p i m => ⟨Ad_inj a (by simp [p i m]), Ad_inj a (by simp [p i m])⟩⟩
  have kN : IsClosed (N : Set G) := by
    show IsClosed {g : G | ∀ i ∈ S, Ad g (P.X i) = P.X i ∧ Ad g (P.Y i) = P.Y i}
    simp only [Set.ofPred_forall]
    exact isClosed_biInter fun i _ => (isClosed_eq (continuous_Ad.clm_apply continuous_const) continuous_const).inter
      (isClosed_eq (continuous_Ad.clm_apply continuous_const) continuous_const)
  have out : ∀ k ∉ S, ∀ u : ℝ, Exp (u • P.X k) ∈ N ∧ Exp (u • P.Y k) ∈ N := fun k q u =>
    ⟨fun i m => ⟨lie_eq_zero_iff.1 (c i m k q).1.1 u, lie_eq_zero_iff.1 (c i m k q).1.2 u⟩,
      fun i m => ⟨lie_eq_zero_iff.1 (c i m k q).2.1 u, lie_eq_zero_iff.1 (c i m k q).2.2 u⟩⟩
  have mem (g : G) : g ∈ Subgroup.normalizer (N : Set G) ↔ ∀ n ∈ N, g * n * g⁻¹ ∈ N ∧ g⁻¹ * n * g ∈ N :=
    ⟨fun m n q => ⟨(m n).1 q, by simpa using (inv_mem m n).1 q⟩, fun m n => ⟨fun q => (m n q).1, fun q => by simpa [mul_assoc] using (m _ q).2⟩⟩
  have tor (Z) : ∀ n ∈ N, (Exp (j Z))⁻¹ * n * Exp (j Z) ∈ N := fun n q i m => by
    obtain ⟨x, y⟩ := InnerP.Ad_root (P.root i) Z
    rw [Ad_mul, Ad_mul, Ad_mul, Ad_mul, x, y, map_add, map_sub, map_smul, map_smul, map_smul, map_smul, (q i m).1, (q i m).2, ← x, ← y, Ad_inv_Ad, Ad_inv_Ad]
    exact ⟨rfl, rfl⟩
  have := top P (M := Subgroup.normalizer (N : Set G)) (by
    rw [show (Subgroup.normalizer (N : Set G) : Set G) = {g | _} from Set.ext mem]
    simp only [Set.ofPred_forall]
    exact isClosed_biInter fun n _ => (kN.preimage (by fun_prop)).inter (kN.preimage (by fun_prop)))
    (fun Z => (mem _).2 fun n q => ⟨by simpa using tor (-Z) n q, tor Z n q⟩) fun k u => by
      by_cases q : k ∈ S
      · exact ⟨Subgroup.centralizer_le_normalizer _ fun n m => (Ad_eq_iff.1 (m k q).1 u).eq, Subgroup.centralizer_le_normalizer _ fun n m => (Ad_eq_iff.1 (m k q).2 u).eq⟩
      · exact ⟨Subgroup.le_normalizer (out k q u).1, Subgroup.le_normalizer (out k q u).2⟩
  rcases s.normal N (Subgroup.normalizer_eq_top_iff.1 this) kN with e | e
  · exact X_ne P k₀ (eq_of_Exp_eq fun u => by simpa using e.le (out k₀ k0 u).1)
  · have : ⁅j H, P.Y i₀⁆ = 0 := lie_eq_zero_iff.2 fun u => (e.ge (Subgroup.mem_top _) i₀ i0).2
    rw [(P.root i₀ H).2] at this
    exact smul_ne_zero (neg_ne_zero.2 (P.pos i₀).1.ne') (X_ne P i₀) this

theorem four {V : Type} [AddCommGroup V] [Module ℝ V] {a b c e : V} (e1 : -(b + c) = 0) (e2 : a - e = 0) (e3 : a + e = 0) (e4 : b - c = 0) : (a = 0 ∧ b = 0) ∧ c = 0 ∧ e = 0 :=
  have two {W : V} (w : (2 : ℝ) • W = 0) : W = 0 := (smul_eq_zero.1 w).resolve_left two_ne_zero
  ⟨⟨two (by linear_combination (norm := module) e2 + e3), two (by linear_combination (norm := module) e4 - e1)⟩,
    two (by linear_combination (norm := module) -e4 - e1), two (by linear_combination (norm := module) e3 - e2)⟩

theorem connected (h21 : St_top) (h24 : St_inner) (s : IsSimple G) {π : Rep G d} (I : Injective π) (N : Normed (HermitianGenerator π ∘ j) P.a P.h) : (graph N).Connected := by
  have := nonempty P h24 s
  refine ⟨fun i₀ k₀ => split P s {k | (graph N).Reachable i₀ k} (fun i m k q => ?_) (SimpleGraph.Reachable.refl i₀)⟩
  have n : k ≠ i := by rintro rfl; exact q m
  have z : P.a i (P.h k) = 0 := by_contra fun z => q (SimpleGraph.Reachable.trans m ((adj N).2 ⟨n, z⟩).symm.reachable)
  have E : ⁅PinP.C π (P.X k) (P.Y k), PinP.C π (P.X i) (P.Y i)⁆ = 0 := lie_zero' (e := P.e π) (i := k) (k := i) (h21 G r j H P d π).1 n z
  rw [PinP.C_lie] at E
  obtain ⟨e1, e2⟩ := PinP.C_inj I (E.trans ((PinP.C_zero π 0).trans (hermitianGenerator_zero π)).symm)
  obtain ⟨e3, e4⟩ := P.cross k i
  rw [ite_eq_right n] at e4
  exact four e1 e2 e3 e4

omit [IsLie G] in
theorem perfect (s : IsSimple G) : Perfect G := by
  refine ⟨‹_›, (s.normal _ (Subgroup.is_normal_topologicalClosure _) (Subgroup.isClosed_topologicalClosure _)).resolve_left fun e => ?_⟩
  obtain ⟨a, b, q⟩ := s.noncomm
  have m (x : G) := (component_eq_top.2 ‹ConnectedSpace G›).ge (Subgroup.mem_top x)
  exact q (commutatorElement_eq_one_iff_mul_comm.1 (e.le (Subgroup.le_topologicalClosure _ (Subgroup.commutator_mem_commutator (m a) (m b)))))

include P in
theorem inner (f : G →* G) (c : Continuous f) (x : ∀ Z, f (Exp (j Z)) = Exp (j Z)) : ∃ y, ∀ g, f g = y * g * y⁻¹ := by
  obtain ⟨Z, w⟩ := InnerP.alg P (dmap f c) fun Z => (differential_eq_iff f c).2 fun t => by rw [← map_smul, x]
  have t : f.eqLocus (MulAut.conj (Exp (j Z))).toMonoidHom = ⊤ := eq_top_of_Exp_mem fun W =>
    show f _ = _ * _ * _ by rw [← Exp_differential f c, w, Exp_Ad]
  exact ⟨_, fun u => t.ge (Subgroup.mem_top u)⟩
end GeneralLinearForms.Unique.SixP

namespace GeneralLinearForms.Unique
open SixP GaussianFoundations.Lie
theorem s_six (h19 : St_roots) (h20 : St_pin) (h21 : St_top) (h24 : St_inner) (h53 : St_chamber) (h54 : St_tree) : St_six := by
  intro K _ _ B s cB
  obtain ⟨r, j, H, R⟩ := (h19 K).1
  obtain ⟨d, π, I⟩ := exists_faithful K
  obtain ⟨P, N⟩ := h20 K r d j H π I R
  obtain ⟨sp, ch⟩ := h53 K r j H P (perfect s)
  have := nonempty P h24 s
  refine dvd_trans ?_ (h54 _ _ (connected P h21 h24 s I N) fun x hx => by
    convert ineq (h21 K r j H P d π).1 N (fun i => (P.pos i).2) ((Hm_injective_of_injective π I).comp R.1.1) P.indep x hx)
  let T : Subgroup (MulAut K × (graph N ≃g graph N)) := ⟨⟨⟨{p | Continuous p.1 ∧ ∃ β : RealCoordinateSpace₂ r ≃ₗ[ℝ] RealCoordinateSpace₂ r, (∀ Z, p.1 (Exp (j Z)) = Exp (j (β Z))) ∧ ∀ i Z, P.a (p.2 i) (β Z) = P.a i Z},
    fun {p q} ⟨c, β, x, y⟩ ⟨c', β', x', y'⟩ => ⟨c.comp c', β'.trans β, fun Z => (congrArg p.1 (x' Z)).trans (x _), fun i Z => (y _ _).trans (y' _ _)⟩⟩,
    continuous_id, .refl _ _, fun _ => rfl, fun _ _ => rfl⟩, fun {p} ⟨c, β, x, y⟩ => ⟨c.continuous_symm_of_equiv_compact_to_t2 (f := p.1.toEquiv), β.symm,
      fun Z => p.1.injective (by simp [x]), fun i Z => by rw [← y]; simp⟩⟩
  have : (MulAut.conj : K →* MulAut K).range.Normal := ⟨by rintro _ ⟨y, rfl⟩ b; exact ⟨b y, by ext g; simp⟩⟩
  let q := QuotientGroup.mk' (MulAut.conj : K →* MulAut K).range
  let p₁ := q.comp ((MonoidHom.fst _ _).comp T.subtype)
  let p₂ := (MonoidHom.snd _ _).comp T.subtype
  have k : p₂.ker ≤ p₁.ker := by
    rintro ⟨⟨b, σ⟩, c, β, x, y⟩ (rfl : σ = 1)
    have e (Z) : β Z = Z := sub_eq_zero.1 ((forall_dual_apply_eq_zero_iff ℝ _).1 fun φ =>
      (Submodule.span_le (p := (Dual.eval ℝ _ (β Z - Z)).ker)).2 (by rintro _ ⟨i, rfl⟩; exact (map_sub _ _ _).trans (sub_eq_zero.2 (y i Z))) (sp.ge Submodule.mem_top))
    obtain ⟨z, w⟩ := SixP.inner P b.toMonoidHom c fun Z => (x Z).trans (by rw [e])
    exact (QuotientGroup.eq_one_iff _).2 ⟨z, MulEquiv.ext fun g => (w g).symm⟩
  have l : B.map q ≤ p₁.range := by
    rintro _ ⟨b, m, rfl⟩
    obtain ⟨y, β, σ, x, u, v⟩ := ch (equivOfBijective b.toMonoidHom (cB b m) b.bijective)
    refine ⟨⟨(MulAut.conj y * b, ⟨σ, fun {i k} => by simp only [adj, Ne, v, σ.injective.eq_iff]⟩), ?_, β, x, u⟩, ?_⟩
    · exact ((cB b m).const_mul y).mul_const _
    · show q (_ * _) = _
      rw [map_mul, show q (MulAut.conj y) = 1 from (QuotientGroup.eq_one_iff _).2 ⟨y, rfl⟩, one_mul]
  rw [← QuotientGroup.ker_mk' (MulAut.conj : K →* MulAut K).range, Subgroup.relIndex_ker]
  refine (Subgroup.card_dvd_of_le l).trans (dvd_trans ?_ p₂.range.card_subgroup_dvd_card)
  rw [← Subgroup.index_ker, ← Subgroup.index_ker]
  exact Subgroup.index_dvd_of_le k
end GeneralLinearForms.Unique
