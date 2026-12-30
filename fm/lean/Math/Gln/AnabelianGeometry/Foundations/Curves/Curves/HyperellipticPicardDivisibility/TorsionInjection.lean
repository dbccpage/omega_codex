import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPicardDivisibility.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupPTorsion

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

theorem finite_torsion_mul {A : Type u} [AddCommGroup A] (a b : ℕ)
    (ha : {x : A | a • x = 0}.Finite) (hb : {x : A | b • x = 0}.Finite) :
    {x : A | (a * b) • x = 0}.Finite := by
  classical
  let c : A → A := fun y => if h : ∃ x : A, (a * b) • x = 0 ∧ b • x = y then h.choose else 0
  have hc : ∀ x : A, (a * b) • x = 0 → b • c (b • x) = b • x := by
    intro x hx
    have h : ∃ z : A, (a * b) • z = 0 ∧ b • z = b • x := ⟨x, hx, rfl⟩
    simp only [c, dif_pos h]
    exact h.choose_spec.2
  refine (Set.Finite.image2 (· + ·) (ha.image c) hb).subset ?_
  intro x hx
  have hx' : (a * b) • x = 0 := hx
  refine ⟨c (b • x), ⟨b • x, ?_, rfl⟩, x - c (b • x), ?_, add_sub_cancel _ _⟩
  · show a • (b • x) = 0
    rw [smul_smul]; exact hx'
  · show b • (x - c (b • x)) = 0
    rw [smul_sub, hc x hx', sub_self]

theorem finite_torsion_of_finite_prime_torsion {A : Type u} [AddCommGroup A]
    (hp : ∀ p : ℕ, p.Prime → {x : A | p • x = 0}.Finite) :
    ∀ n : ℕ, 1 ≤ n → {x : A | n • x = 0}.Finite := by
  intro n
  refine Nat.recOnMul (motive := fun n => 1 ≤ n → {x : A | n • x = 0}.Finite) ?_ ?_ ?_ ?_ n
  · intro h; omega
  · intro _; exact (Set.finite_singleton (0 : A)).subset fun x hx => by simpa using hx
  · intro p hp' _; exact hp p hp'
  · intro a b iha ihb h
    have ha : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr fun h0 => by simp [h0] at h
    have hb : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr fun h0 => by simp [h0] at h
    exact finite_torsion_mul a b (iha ha) (ihb hb)

section Div

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

theorem isDivOf_mul_add₁₆ {f h : F} {D E : B.HDiv K F} (hf : B.IsDivOf K F f D)
    (hh : B.IsDivOf K F h E) : B.IsDivOf K F (f * h) (D + E) := fun V t ht => by
  rw [map_mul, hf V t ht, hh V t ht, Finsupp.add_apply, zpow_add₀ (B.Voc_unif_ne_zero V ht)]

theorem isDivOf_one_zero₇ : B.IsDivOf K F (1 : F) 0 := fun V t _ => by simp

theorem isDivOf_pow_smul₃ {f : F} {D : B.HDiv K F} (hf : B.IsDivOf K F f D) (m : ℕ) :
    B.IsDivOf K F (f ^ m) (m • D) := by
  induction m with
  | zero => simpa using (isDivOf_one_zero₇ (K := K) (F := F))
  | succ m ih => rw [pow_succ, succ_nsmul]; exact isDivOf_mul_add₁₆ ih hf

theorem isDivOf_finset_prod_sum {r : ℕ} (f : Fin r → F) (D : Fin r → B.HDiv K F)
    (h : ∀ i, B.IsDivOf K F (f i) (D i)) (s : Finset (Fin r)) :
    B.IsDivOf K F (∏ i ∈ s, f i) (∑ i ∈ s, D i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isDivOf_one_zero₇ (K := K) (F := F))
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]; exact isDivOf_mul_add₁₆ (h j) ih

theorem isDivOf_of_isDivOf_pow {g : F} {E : B.HDiv K F} (p : ℕ) (hp : p ≠ 0)
    (h : B.IsDivOf K F (g ^ p) (p • E)) : B.IsDivOf K F g E := fun V t ht => by
  have h1 := h V t ht
  rw [map_pow, Finsupp.smul_apply, nsmul_eq_mul, mul_comm, zpow_mul, zpow_natCast] at h1
  exact (pow_left_inj hp).mp h1

end Div

theorem finite_zmod_module_of_independence_bound {G : Type u} [AddCommGroup G] (p : ℕ) [Fact p.Prime] [Module (ZMod p) G]
    (N : ℕ)
    (hN : ∀ xs : Fin (N + 1) → G, ¬ ∀ a : Fin (N + 1) → ℕ, ∑ i, a i • xs i = 0 → ∀ i, p ∣ a i) :
    Finite G := by
  let b := Module.Basis.ofVectorSpace (ZMod p) G
  have hfi : Finite (Module.Basis.ofVectorSpaceIndex (ZMod p) G) := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    let e := Infinite.natEmbedding (Module.Basis.ofVectorSpaceIndex (ZMod p) G)
    have hli := b.linearIndependent.comp _ (e.injective.comp (Fin.val_injective (n := N + 1)))
    apply hN (⇑b ∘ ⇑e ∘ Fin.val)
    intro a ha i
    have h4 : ∑ j, (a j : ZMod p) • (⇑b ∘ ⇑e ∘ Fin.val) j = 0 := by
      simpa only [Nat.cast_smul_eq_nsmul] using ha
    exact (ZMod.natCast_eq_zero_iff _ _).1 (Fintype.linearIndependent_iff.1 hli _ h4 i)
  have hmf : Module.Finite (ZMod p) G := Module.Finite.of_basis b
  exact Module.finite_of_finite (ZMod p)

theorem finite_elementary_abelian_of_independence_bound {G : Type u} [AddCommGroup G] (p : ℕ) [Fact p.Prime]
    (hG : ∀ x : G, p • x = 0) (N : ℕ)
    (hN : ∀ xs : Fin (N + 1) → G, ¬ ∀ a : Fin (N + 1) → ℕ, ∑ i, a i • xs i = 0 → ∀ i, p ∣ a i) :
    Finite G := by
  letI : Module (ZMod p) G := AddCommGroup.zmodModule hG
  exact finite_zmod_module_of_independence_bound p N hN

section Kummer

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

theorem finite_pic0_prime_torsion_of_kummer_bound (p : ℕ) (hp : p.Prime) (N : ℕ)
    (hN : ∀ (r : ℕ) (f : Fin r → F), (∀ i, f i ≠ 0) →
      (∀ a : Fin r → ℕ, (∃ g : F, ∏ i, f i ^ a i = g ^ p) → ∀ i, p ∣ a i) →
      (∀ i, ∃ E : B.HDiv K F, B.IsDivOf K F (f i) (p • E)) → r ≤ N) :
    {x : B.PicardZero K F | p • x = 0}.Finite := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  have hfin : Finite (B.Pic0Tors K F p) := by
    refine finite_elementary_abelian_of_independence_bound p (fun x => Subtype.ext (by rw [AddSubgroup.coe_nsmul]; exact x.2)) N ?_
    intro xs hind
    have hrep : ∀ i, ∃ D : B.DegreeZeroDivisors K F, (QuotientAddGroup.mk D : B.PicardZero K F) = (xs i).1 :=
      fun i => QuotientAddGroup.mk_surjective _
    choose D hD using hrep
    have hf : ∀ i, ∃ f : F, f ≠ 0 ∧ B.IsDivOf K F f (p • (D i : B.HDiv K F)) := by
      intro i
      have h1 : (QuotientAddGroup.mk (p • D i) : B.PicardZero K F) = 0 := by
        rw [QuotientAddGroup.mk_nsmul, hD i]; exact (xs i).2
      rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_nsmul] at h1
      exact h1
    choose f hf0 hfd using hf
    have hle := hN (N + 1) f hf0 ?_ (fun i => ⟨_, hfd i⟩)
    · omega
    · rintro a ⟨g, hg⟩
      have hg0 : g ≠ 0 := by
        rintro rfl
        rw [zero_pow hp.ne_zero] at hg
        exact (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hf0 i)) hg
      have h2 : B.IsDivOf K F (g ^ p) (p • ∑ i, a i • (D i : B.HDiv K F)) := by
        rw [← hg, Finset.smul_sum]
        refine isDivOf_finset_prod_sum _ _ (fun i => ?_) _
        rw [smul_comm]
        exact isDivOf_pow_smul₃ (hfd i) (a i)
      have h3 := isDivOf_of_isDivOf_pow p hp.ne_zero h2
      have h5 : ((∑ i, a i • D i : B.DegreeZeroDivisors K F) : B.HDiv K F) ∈ B.Prin K F := by
        rw [AddSubgroup.val_finsetSum]
        simp only [AddSubgroup.coe_nsmul]
        exact ⟨g, hg0, h3⟩
      have h6 : (QuotientAddGroup.mk (∑ i, a i • D i) : B.PicardZero K F) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).2 ((AddSubgroup.mem_addSubgroupOf).2 h5)
      apply hind
      apply Subtype.ext
      rw [AddSubgroup.val_finsetSum]
      simp only [AddSubgroup.coe_nsmul, ← hD, AddSubgroup.coe_zero]
      rw [← h6]
      change _ = QuotientAddGroup.mk' _ (∑ i, a i • D i)
      rw [map_sum]
      simp only [map_nsmul]
      rfl
  exact Set.toFinite (B.Pic0Tors K F p : Set (B.PicardZero K F))

end Kummer

open AbsoluteGrothendieck.ResiduesAndForms.C.Res in
theorem dvd_ord_of_isDivOf_smul {K F : Type} [Field K] [CharZero K] [IsAlgClosed K] [Field F]
    [Algebra (RatFunc K) F] [FiniteDimensional (RatFunc K) F] [Algebra K F]
    [IsScalarTower K (RatFunc K) F] (p : ℕ) {f : F} {E : B.HDiv K F}
    (h : B.IsDivOf K F f (p • E)) (V : Place K F) : (p : ℤ) ∣ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord V f := by
  unfold AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord
  split_ifs with hV
  · obtain ⟨t, ht, hv⟩ := hV.choose_spec
    let W : B.HPlace K F := ⟨V.1, V.2⟩
    have h1 : V.1.valuation f = V.1.valuation t ^ ((p • E) W) := h W t ⟨ht.2.1, ht.2.2⟩
    have h3 : (p • E) W = (p : ℤ) * E W := by rw [Finsupp.smul_apply, nsmul_eq_mul]
    have hne : V.1.valuation t ≠ 0 := (Valuation.ne_zero_iff _).2 ht.1
    have h2 : V.1.valuation t ^ hV.choose = V.1.valuation t ^ ((p : ℤ) * E W) := by
      rw [← hv, h1, h3]
    rw [(zpow_right_strictAnti₀ (zero_lt_iff.2 hne) ht.2.1).injective h2]
    exact dvd_mul_right _ _
  · exact dvd_zero _

theorem hyperelliptic_finiteDimensional_over_ratFunc {K F : Type} [Field K] [Field F] [Algebra K F] [Algebra (RatFunc K) F]
    [IsScalarTower K (RatFunc K) F] {f : K[X]} (C : PadicSections.K.KCurve K F f)
    (hψ : ∀ q : K[X], algebraMap (RatFunc K) F (algebraMap K[X] (RatFunc K) q) =
      Polynomial.aeval C.x q) : FiniteDimensional (RatFunc K) F := by
  have hy : IsIntegral (RatFunc K) C.y := by
    refine IsIntegral.of_pow two_pos ?_
    rw [C.eq, ← hψ f]
    exact isIntegral_algebraMap
  have hx : C.x = algebraMap (RatFunc K) F RatFunc.X := by
    rw [← RatFunc.algebraMap_X, hψ, Polynomial.aeval_X]
  let L : IntermediateField (RatFunc K) F := IntermediateField.adjoin (RatFunc K) ({C.y} : Set F)
  have hxL : C.x ∈ L := by rw [hx]; exact L.algebraMap_mem RatFunc.X
  have hyL : C.y ∈ L := IntermediateField.mem_adjoin_simple_self (RatFunc K) C.y
  have htop : L = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hle : IntermediateField.adjoin K ({C.x, C.y} : Set F) ≤ L.restrictScalars K := by
      rw [IntermediateField.adjoin_le_iff]
      intro w hw
      rcases hw with hw | hw
      · rw [hw]; exact (IntermediateField.mem_restrictScalars K).2 hxL
      · rw [Set.mem_singleton_iff.1 hw]; exact (IntermediateField.mem_restrictScalars K).2 hyL
    have hz : z ∈ IntermediateField.adjoin K ({C.x, C.y} : Set F) := by
      rw [C.gen]; exact IntermediateField.mem_top
    exact (IntermediateField.mem_restrictScalars K).1 (hle hz)
  have hfd := IntermediateField.adjoin.finiteDimensional hy
  have htf : FiniteDimensional (RatFunc K) (⊤ : IntermediateField (RatFunc K) F) := htop ▸ hfd
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

theorem picZero_nTorsion_finite_of_finite_ratFunc {K F : Type} [Field K] [CharZero K] [IsAlgClosed K] [Field F]
    [Algebra (RatFunc K) F] [FiniteDimensional (RatFunc K) F] [Algebra K F]
    [IsScalarTower K (RatFunc K) F] (n : ℕ) (hn : 1 ≤ n) :
    {x : B.PicardZero K F | n • x = 0}.Finite := by
  have hp : ∀ p : ℕ, p.Prime → {x : B.PicardZero K F | p • x = 0}.Finite := by
    intro p hp
    haveI : Fact p.Prime := ⟨hp⟩
    refine finite_pic0_prime_torsion_of_kummer_bound p hp (2 * AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.gen K F) ?_
    intro r fs hne hind hdiv
    refine AbsoluteGrothendieck.ClassGroupPTorsion.picardClassesAndDivisors_holds p K F r fs ⟨hne, hind⟩ fun i V => ?_
    obtain ⟨E, hE⟩ := hdiv i
    exact dvd_ord_of_isDivOf_smul p hE V
  exact finite_torsion_of_finite_prime_torsion hp n hn

theorem picZero_nTorsion_finite : PadicSections.K.S1DivJ.{0} := by
  intro K F _ _ _ _ _ f g C hs n hn
  have hinj : Function.Injective (Polynomial.aeval C.x : K[X] →ₐ[K] F) :=
    transcendental_iff_injective.mp C.tr
  have hnz := nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hinj
  obtain ⟨ψ, hψ0⟩ : ∃ ψ : RatFunc K →ₐ[K] F, ∀ q : K[X],
      ψ (algebraMap K[X] (RatFunc K) q) = Polynomial.aeval C.x q := by
    refine ⟨RatFunc.liftAlgHom (Polynomial.aeval C.x) hnz, fun q => ?_⟩
    have h1 := RatFunc.liftAlgHom_apply_div (Polynomial.aeval C.x) hnz q 1
    rwa [map_one, div_one, map_one, div_one] at h1
  letI : Algebra (RatFunc K) F := ψ.toRingHom.toAlgebra
  have hT : IsScalarTower K (RatFunc K) F :=
    IsScalarTower.of_algebraMap_eq (R := K) (S := RatFunc K) (A := F)
      fun c => (ψ.commutes c).symm
  have hfd : FiniteDimensional (RatFunc K) F := hyperelliptic_finiteDimensional_over_ratFunc C hψ0
  exact picZero_nTorsion_finite_of_finite_ratFunc n hn

end K
end PadicSections

end
