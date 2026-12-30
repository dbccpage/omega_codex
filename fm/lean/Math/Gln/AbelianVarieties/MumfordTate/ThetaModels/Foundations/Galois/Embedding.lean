import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Data.Int.Star
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.RingTheory.Invariant.Profinite
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.Galois.ComplexAutomorphism

section

namespace Abc.Galois

open Matrix

theorem exists_action_on_quotient {A G Γ : Type} [AddCommGroup A] [AddCommGroup G] [Group Γ]
    {L : AddSubgroup A}
    (π : A →+ G) (hk : π.ker ≤ L) (α : Γ → G →+ G) (h1 : ∀ y, α 1 y = y)
    (hm : ∀ g g' y, α (g * g') y = α g (α g' y))
    (ex : ∀ g a, ∃ a', α g (π a) = π a' ∧ (a ∈ L → a' ∈ L)) :
    ∃ Φ : Γ →* AddMonoid.End (A ⧸ L), ∀ g (a a' : A), α g (π a) = π a' → Φ g a = a' := by
  choose r r1 r2 using ex
  have k : ∀ {a a' : A}, π a = π a' → (a : A ⧸ L) = a' := fun e =>
    QuotientAddGroup.eq_iff_sub_mem.2 (hk (by rw [AddMonoidHom.mem_ker, map_sub, e, sub_self]))
  let φ : Γ → AddMonoid.End (A ⧸ L) := fun g => QuotientAddGroup.lift L
    (AddMonoidHom.mk' (fun a => (r g a : A ⧸ L)) fun a b =>
      k (by rw [map_add, ← r1, ← r1, ← r1, map_add, map_add]))
    fun a ha => (QuotientAddGroup.eq_zero_iff _).2 (r2 g a ha)
  have e : ∀ g (a a' : A), α g (π a) = π a' → φ g a = a' :=
    fun g a a' h => k ((r1 g a).symm.trans h)
  refine ⟨⟨⟨φ, AddMonoidHom.ext fun y => ?_⟩, fun g g' => AddMonoidHom.ext fun y => ?_⟩, e⟩ <;>
    induction y using QuotientAddGroup.induction_on with | H a => ?_
  · exact e 1 a a (h1 _)
  · exact (e _ a _ (by rw [hm, r1, r1])).trans (e g _ _ (r1 g _)).symm

end Abc.Galois

namespace Abc.Galois

open Matrix MvPolynomial
section

theorem exists_dvd_coprime_mul_pow {r : ℕ} (A : ℕ) (hA : A ≠ 0) :
    ∃ k c, c.Coprime r ∧ A ∣ c * r ^ k := by
  induction A using Nat.strong_induction_on with
  | _ A ih =>
    by_cases h : A.Coprime r
    · exact ⟨0, A, h, by simp⟩
    obtain ⟨B, hB⟩ := Nat.gcd_dvd_left A r
    have B0 : B ≠ 0 := by rintro rfl; exact hA hB
    have : 1 < A.gcd r := lt_of_le_of_ne (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hA))
      (Ne.symm h)
    obtain ⟨k, c, h₁, h₂⟩ := ih B (by nlinarith [Nat.pos_of_ne_zero B0]) B0
    refine ⟨k + 1, c, h₁, ?_⟩
    rw [hB, pow_succ, ← mul_assoc, mul_comm (A.gcd r)]
    exact mul_dvd_mul h₂ (Nat.gcd_dvd_right A r)

end

end Abc.Galois

end

section

section
open Abc.AbelianVariety
namespace Abc.Galois

open CategoryTheory AlgebraicGeometry Matrix
variable {p : Fin 6 → ℂ × ℂ} {M : AlgNumberField} {e : AlgNumbers →+* ℂ} {B : Variety M}
    {σ τ : RingAut ℂ}
variable {w : B.X ⟶ B.X}

theorem exists_absGalois_restrict (e : AlgNumbers →+* ℂ) {K : AlgNumberField} {σ : RingAut ℂ}
    (hσ : ∀ x ∈ K, σ (e x) = e x) :
    ∃ g : AbsGalois K, ∀ x, σ (e x) = e (g.1 x) := by
  have : IsAlgClosure ℚ AlgNumbers := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ AlgNumbers := IsAlgClosure.isGalois ℚ AlgNumbers
  let _ : Algebra AlgNumbers ℂ := e.toAlgebra
  have : IsScalarTower ℚ AlgNumbers ℂ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let ψ : AlgNumbers →ₐ[ℚ] ℂ := (σ.toRingHom.comp e).toRatAlgHom
  have k : ∀ x, σ (e x) = e (ψ.restrictNormal' AlgNumbers x) := fun x =>
    (ψ.restrictNormal_commutes AlgNumbers x).symm
  exact ⟨⟨(ψ.restrictNormal' AlgNumbers).toRingEquiv, fun x hx =>
    e.injective ((k x).symm.trans (hσ x hx))⟩, k⟩

theorem ringAut_comp_embedding_eq (hσ : ∀ z ∈ M, σ (e z) = e z) :
    (σ : ℂ →+* ℂ).comp (e.comp (algebraMap M AlgNumbers)) = e.comp (algebraMap M AlgNumbers) :=
  RingHom.ext fun z => hσ z z.2

end Abc.Galois

end

namespace Abc.Galois

open NumberField IntermediateField
section
variable (k : Type) [Field k] [NumberField k] [Algebra k AlgNumbers]

theorem isGalois_algNumbers_of_numberField : IsGalois k AlgNumbers := by
  have : Algebra.IsAlgebraic ℚ AlgNumbers := AlgebraicClosure.isAlgebraic ℚ
  have : IsAlgClosure k AlgNumbers := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) k⟩
  exact IsAlgClosure.isGalois k AlgNumbers

instance : SMulCommClass (AlgNumbers ≃ₐ[k] AlgNumbers) (𝓞 k) (𝓞 AlgNumbers) :=
  ⟨fun g a x => RingOfIntegers.ext (by
  rw [Algebra.smul_def, Algebra.smul_def]
  change g (algebraMap k AlgNumbers a * x) = algebraMap k AlgNumbers a * g x
  rw [map_mul, g.commutes])⟩

theorem isInvariant_algIntegers :
    Algebra.IsInvariant (𝓞 k) (𝓞 AlgNumbers) (AlgNumbers ≃ₐ[k] AlgNumbers) := ⟨fun x hx => by
  have := isGalois_algNumbers_of_numberField k
  have h1 : (x : AlgNumbers) ∈ (⊥ : IntermediateField k AlgNumbers) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup ⊥, mem_fixedField_iff]
    exact fun g _ => congrArg Subtype.val (hx g)
  obtain ⟨q, hq⟩ := mem_bot.1 h1
  have h2 : IsIntegral ℤ q :=
    (isIntegral_algHom_iff (algebraMap k AlgNumbers).toIntAlgHom
      (algebraMap k AlgNumbers).injective).1
      (hq ▸ x.isIntegral_coe : IsIntegral ℤ (algebraMap k AlgNumbers q))
  exact ⟨⟨q, h2⟩, RingOfIntegers.ext hq⟩⟩

theorem exists_galois_conj_of_under_eq (P Q : Ideal (𝓞 AlgNumbers)) [P.IsPrime] [Q.IsPrime]
    (h : P.under (𝓞 k) = Q.under (𝓞 k)) :
    ∃ g : AlgNumbers ≃ₐ[k] AlgNumbers, ∀ x : 𝓞 AlgNumbers, x ∈ Q ↔ g • x ∈ P := by
  have := isGalois_algNumbers_of_numberField k
  have := isInvariant_algIntegers k
  let _ : TopologicalSpace (𝓞 AlgNumbers) := ⊥
  have : DiscreteTopology (𝓞 AlgNumbers) := ⟨rfl⟩
  have : ContinuousSMul (AlgNumbers ≃ₐ[k] AlgNumbers) (𝓞 AlgNumbers) :=
    continuousSMul_iff_stabilizer_isOpen.2 fun x => by
    convert stabilizer_isOpen_of_isIntegral (K := k) (x : AlgNumbers) using 2
    ext g
    exact RingOfIntegers.ext_iff
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (G := AlgNumbers ≃ₐ[k] AlgNumbers) P Q h
  exact ⟨g⁻¹, fun x => by rw [hg, Ideal.mem_pointwise_smul_iff_inv_smul_mem]⟩

end

end Abc.Galois

section
open Abc.AbelianVariety
namespace Abc.Galois

open CategoryTheory AlgebraicGeometry Matrix
variable {p : Fin 6 → ℂ × ℂ} {M : AlgNumberField} {e : AlgNumbers →+* ℂ} {B : Variety M}
    {σ τ : RingAut ℂ}

theorem exists_ringAut_complex_over (e : AlgNumbers →+* ℂ) (g : RingAut AlgNumbers) :
    ∃ σ : RingAut ℂ, ∀ z, σ (e z) = e (g z) := by
  exact exists_ringAut_complex_extend e g

theorem countable_algNumbers : Countable AlgNumbers :=
  Set.countable_univ_iff.1 ((Algebraic.countable ℚ AlgNumbers).mono
  fun x _ => (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x)

theorem exists_open_subset_of_countable_cover {ι : Type} [Countable ι] (S₀ : Finset AlgNumbers)
    (C : ι → Set (AbsGalois M))
    (h₁ : ∀ g : AbsGalois M, (∀ z ∈ S₀, g.1 z = z) → ∃ i, g ∈ C i)
    (h₂ : ∀ i (g : AbsGalois M), (∀ z ∈ S₀, g.1 z = z) → g ∉ C i → ∃ S : Finset AlgNumbers,
      ∀ g' : AbsGalois M,
      (∀ z ∈ S₀, g'.1 z = z) → (∀ z ∈ S, g'.1 z = g.1 z) → g' ∉ C i) :
    ∃ (i : ι) (g₀ : AbsGalois M) (S : Finset AlgNumbers), (∀ z ∈ S₀, g₀.1 z = z) ∧
      ∀ g : AbsGalois M,
      (∀ z ∈ S₀, g.1 z = z) → (∀ z ∈ S, g.1 z = g₀.1 z) → g ∈ C i := by
  classical
  have := countable_algNumbers
  obtain ⟨i₀, -⟩ := h₁ 1 fun _ _ => rfl
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨z, hz⟩ := exists_surjective_nat (ι × AlgNumbers)
  by_contra! H
  have st : ∀ (n : ℕ) (x : {g : AbsGalois M // ∀ z ∈ S₀, g.1 z = z} × Finset AlgNumbers),
      ∃ y : {g : AbsGalois M // ∀ z ∈ S₀, g.1 z = z} × Finset AlgNumbers, x.2 ⊆ y.2 ∧
        (z n).2 ∈ y.2 ∧
        (∀ a ∈ x.2, y.1.1.1 a = x.1.1.1 a) ∧ ∀ g : AbsGalois M, (∀ z ∈ S₀, g.1 z = z) →
          (∀ a ∈ y.2, g.1 a = y.1.1.1 a) → g ∉ C (z n).1 := fun n x => by
    obtain ⟨g, g1, g2, g3⟩ := H (z n).1 x.1.1 x.2 x.1.2
    obtain ⟨S, hS⟩ := h₂ _ g g1 g3
    exact ⟨(⟨g, g1⟩, insert (z n).2 (x.2 ∪ S)), fun a ha => by simp [ha], by simp, g2,
      fun g' a b => hS g' a fun c hc => b c (by simp [hc])⟩
  choose F f1 f2 f3 f4 using st
  let x : ℕ → {g : AbsGalois M // ∀ z ∈ S₀, g.1 z = z} × Finset AlgNumbers :=
    Nat.rec (⟨1, fun _ _ => rfl⟩, ∅) F
  have mono : ∀ n, ∀ a ∈ (x n).2, ∀ m, n ≤ m → a ∈ (x m).2 ∧ (x m).1.1.1 a = (x n).1.1.1 a :=
    fun n a ha m l => by
      induction l with
      | refl => exact ⟨ha, rfl⟩
      | step _ ih => exact ⟨f1 _ _ ih.1, (f3 _ _ a ih.1).trans ih.2⟩
  choose G hG using fun a : AlgNumbers => show ∃ b, ∀ᶠ m in Filter.atTop, (x m).1.1.1 a = b by
    obtain ⟨n, hn⟩ := hz (i₀, a)
    exact ⟨_, Filter.eventually_atTop.2 ⟨n + 1, fun m l =>
      (mono (n + 1) a (by simpa [hn] using f2 n (x n)) m l).2⟩⟩
  have tri : ∀ a b c, ∃ g : RingAut AlgNumbers, G a = g a ∧ G b = g b ∧ G c = g c := fun a b c =>
    ((hG a).and ((hG b).and (hG c))).exists.elim fun m k => ⟨_, k.1.symm, k.2.1.symm, k.2.2.symm⟩
  let r : AlgNumbers →+* AlgNumbers :=
    ⟨⟨⟨G, (tri 1 1 1).elim fun g k => k.1.trans (map_one g)⟩, fun a b =>
    (tri a b (a * b)).elim fun g k => by simp only [k, map_mul]⟩,
    (tri 0 0 0).elim fun g k => k.1.trans (map_zero g), fun a b =>
    (tri a b (a + b)).elim fun g k => by simp only [k, map_add]⟩
  let g : AbsGalois M := ⟨RingEquiv.ofBijective r
    ((AlgebraicClosure.isAlgebraic ℚ).algHom_bijective r.toRatAlgHom), fun a ha =>
      (hG a).exists.elim fun m k => k.symm.trans ((x m).1.1.2 a ha)⟩
  have g0 : ∀ a ∈ S₀, g.1 a = a := fun a ha =>
    (hG a).exists.elim fun m k => k.symm.trans ((x m).1.2 a ha)
  obtain ⟨i, hi⟩ := h₁ g g0
  obtain ⟨n, hn⟩ := hz (i, 0)
  refine f4 n (x n) g g0 (fun a ha => ?_) (hn ▸ hi)
  obtain ⟨m, k, l⟩ := ((hG a).and (Filter.eventually_ge_atTop (n + 1))).exists
  exact k.symm.trans (mono (n + 1) a ha m l).2

end Abc.Galois

end

namespace Abc.Galois

open Complex ComplexConjugate

variable {κ N : ℕ}
variable {J : Type} [Fintype J] {d : J → Type} [∀ j, Fintype (d j)] {φ : ∀ j, ℂ → d j → ℂ}
section

theorem exists_embedding_eq_of_isAlgebraic (ι : AlgNumbers →+* ℂ) {x : ℂ} (h : IsAlgebraic ℚ x) :
    ∃ y, ι y = x := by
  obtain ⟨p, p0, hp⟩ := h
  refine (IsAlgClosed.splits (p.map (algebraMap ℚ AlgNumbers))).mem_range_of_isRoot
    (Polynomial.map_ne_zero p0) ?_
  rwa [Polynomial.map_map, Subsingleton.elim (ι.comp _) (algebraMap ℚ ℂ), Polynomial.IsRoot,
    Polynomial.eval_map_algebraMap]

end

end Abc.Galois

namespace Abc.Galois

open Complex ComplexConjugate

theorem exists_apply_eq_of_isAlgebraic (e : AlgNumbers →+* ℂ) {x : ℂ} (h : IsAlgebraic ℚ x) :
    ∃ y, e y = x := by
  let _ : Algebra AlgNumbers ℂ := e.toAlgebra
  have : IsScalarTower ℚ AlgNumbers ℂ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have h1 : IsIntegral AlgNumbers x := (h.tower_top AlgNumbers).isIntegral
  exact minpoly.mem_range_of_degree_eq_one AlgNumbers x
    (IsAlgClosed.degree_eq_one_of_irreducible AlgNumbers (minpoly.irreducible h1))

end Abc.Galois

namespace Abc.Galois

variable {p : ℕ} [Fact p.Prime] {Ω Ω' : Type} [Field Ω] [Field Ω'] {e : AlgNumbers →+* Ω}
variable [IsAlgClosed Ω]

private theorem exists_ringAut_extending_mvPolynomial [Algebra AlgNumbers Ω] {s : Set Ω}
    (hs : IsTranscendenceBasis AlgNumbers ((↑) : s → Ω))
    (τ : MvPolynomial s AlgNumbers ≃+* MvPolynomial s AlgNumbers) : ∃ ψ : RingAut Ω, ∀ q,
      ψ (MvPolynomial.aeval ((↑) : s → Ω) q) = MvPolynomial.aeval ((↑) : s → Ω) (τ q) := by
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  refine ⟨IsAlgClosure.equivOfEquiv Ω Ω (hs.1.aevalEquiv.symm.toRingEquiv.trans
    (τ.trans hs.1.aevalEquiv.toRingEquiv)), fun q => ?_⟩
  rw [← hs.1.algebraMap_aevalEquiv, ← hs.1.algebraMap_aevalEquiv,
    IsAlgClosure.equivOfEquiv_algebraMap]
  simp

theorem exists_ringAut_extending_algNumbers (e : AlgNumbers →+* Ω) (σ : RingAut AlgNumbers) :
    ∃ ψ : RingAut Ω, ∀ a, ψ (e a) = e (σ a) := by
  let := e.toAlgebra
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis AlgNumbers Ω
  obtain ⟨ψ, h⟩ := exists_ringAut_extending_mvPolynomial hs (MvPolynomial.mapEquiv s σ)
  exact ⟨ψ, fun a => by simpa using! h (MvPolynomial.C a)⟩

end Abc.Galois

namespace Abc.Galois

variable {p : ℕ} [Fact p.Prime]

theorem exists_ringAut_comp_eq_embedding {Ω : Type} [Field Ω] [CharZero Ω]
    (e e' : AlgNumbers →+* Ω) :
    ∃ σ : RingAut AlgNumbers, ∀ z, e (σ z) = e' z := by
  have : IsAlgClosure ℚ AlgNumbers := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ AlgNumbers := IsAlgClosure.isGalois ℚ AlgNumbers
  let _ : Algebra AlgNumbers Ω := e.toAlgebra
  have : IsScalarTower ℚ AlgNumbers Ω := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  exact ⟨(e'.toRatAlgHom.restrictNormal' AlgNumbers).toRingEquiv,
    fun z => e'.toRatAlgHom.restrictNormal_commutes AlgNumbers z⟩

end Abc.Galois

end
