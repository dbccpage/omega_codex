import Mathlib
import Gln.Functoriality.SmallRank.Statements.SatoTate.GaloisData
import Gln.Functoriality.SmallRank.Statements.SatoTate.Defs
import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.DeepSets
import Gln.Functoriality.SmallRank.RepresentationTheory.BasedRings.IntegerGrading
section
open Polynomial
noncomputable section
namespace SchurFunctorLifts
namespace AlgebraicExtensionEmbeddings
set_option linter.unusedSectionVars false
variable {R A : Type} [CommRing R] [CommRing A] [IsDomain A]

abbrev FractionAlgebraicClosure (A : Type) [CommRing A] [IsDomain A] := AlgebraicClosure (FractionRing A)

theorem algebraMap_fractionAlgebraicClosure_injective : Function.Injective (algebraMap A (FractionAlgebraicClosure A)) := by
  rw [IsScalarTower.algebraMap_eq A (FractionRing A) (FractionAlgebraicClosure A)]
  exact (algebraMap (FractionRing A) (FractionAlgebraicClosure A)).injective.comp (IsFractionRing.injective A (FractionRing A))

theorem alg_range (k : R →+* A) (h : ∀ q : A, ∃ P : R[X], P.map k ≠ 0 ∧ P.eval₂ k q = 0) :
    Algebra.IsAlgebraic k.range A := ⟨fun q => by
  obtain ⟨P, h0, h1⟩ := h q
  refine ⟨P.map k.rangeRestrict, ?_, ?_⟩
  · intro hz
    apply h0
    have := congrArg (Polynomial.map k.range.subtype) hz
    rw [Polynomial.map_map, show k.range.subtype.comp k.rangeRestrict = k from RingHom.ext fun _ => rfl] at this
    simpa using this
  · rw [aeval_def, eval₂_map]
    exact h1⟩

theorem lift_gen {S A M : Type} [CommRing S] [IsDomain S] [CommRing A] [IsDomain A] [Algebra S A]
    [FaithfulSMul S A] [Algebra.IsAlgebraic S A] [Field M] [IsAlgClosed M] (f : S →+* M)
    (hf : Function.Injective f) : ∃ σ : A →+* M, ∀ x, σ (algebraMap S A x) = f x := by
  let _ := f.toAlgebra
  have : FaithfulSMul S M := (faithfulSMul_iff_algebraMap_injective S M).2 hf
  exact ⟨(IsAlgClosed.lift : A →ₐ[S] M).toRingHom, fun x => AlgHom.commutes _ x⟩

theorem descend (k φ : R →+* A) (hk : ∀ x, φ x = 0 ↔ k x = 0) :
    ∃ g : k.range →+* A, (∀ x, g (k.rangeRestrict x) = φ x) := by
  have hw : ∀ x y, k x = k y → φ x = φ y := fun x y h => by
    have := (hk (x - y)).2 (by simp [h])
    rwa [map_sub, sub_eq_zero] at this
  have hc : ∀ s : k.range, k (Classical.choose s.2) = s := fun s => Classical.choose_spec s.2
  refine ⟨{ toFun := fun s => φ (Classical.choose s.2), map_one' := ?_, map_mul' := ?_,
            map_zero' := ?_, map_add' := ?_ }, ?_⟩
  · exact (hw _ 1 ((hc _).trans (by simp))).trans (map_one φ)
  · intro a b
    rw [← map_mul]
    exact hw _ _ ((hc _).trans (by rw [map_mul, hc, hc]; rfl))
  · exact (hw _ 0 ((hc _).trans (by simp))).trans (map_zero φ)
  · intro a b
    rw [← map_add]
    exact hw _ _ ((hc _).trans (by rw [map_add, hc, hc]; rfl))
  · intro x
    exact hw _ _ ((hc _).trans rfl)

theorem ext_sigma (k φ : R →+* A) (hk : ∀ x, φ x = 0 ↔ k x = 0)
    (alg : ∀ q : A, ∃ P : R[X], P.map k ≠ 0 ∧ P.eval₂ k q = 0) :
    ∃ σ : A →+* FractionAlgebraicClosure A, ∀ x, σ (k x) = algebraMap A (FractionAlgebraicClosure A) (φ x) := by
  have := alg_range k alg
  obtain ⟨g, hg⟩ := descend k φ hk
  have hinj : Function.Injective ((algebraMap A (FractionAlgebraicClosure A)).comp g) := by
    refine (injective_iff_map_eq_zero _).2 fun s hs => ?_
    obtain ⟨x, rfl⟩ := k.rangeRestrict_surjective s
    have h0 : g (k.rangeRestrict x) = 0 := algebraMap_fractionAlgebraicClosure_injective (by simpa using hs)
    rw [hg] at h0
    exact Subtype.ext ((hk x).1 h0)
  obtain ⟨σ, hσ⟩ := lift_gen (A := A) _ hinj
  refine ⟨σ, fun x => ?_⟩
  have := hσ (k.rangeRestrict x)
  rw [RingHom.comp_apply, hg] at this
  exact this

theorem fix_gen [CharZero A] (k : R →+* A)
    (alg : ∀ q : A, ∃ P : R[X], P.map k ≠ 0 ∧ P.eval₂ k q = 0) (q : A)
    (hq : ∀ σ : A →+* FractionAlgebraicClosure A, (∀ x, σ (k x) = algebraMap A (FractionAlgebraicClosure A) (k x)) →
      σ q = algebraMap A (FractionAlgebraicClosure A) q) : ∃ y y', k y ≠ 0 ∧ k y * q = k y' := by
  have hAS := alg_range k alg
  let S := k.range
  let L := FractionRing A
  let K := FractionRing S
  let _ : Algebra K L := FractionRing.liftAlgebra S L
  have : IsScalarTower S K L := FractionRing.isScalarTower_liftAlgebra S L
  have hSL : Algebra.IsAlgebraic S L := (IsFractionRing.isAlgebraic_iff' S A L).1 hAS
  have : Algebra.IsAlgebraic K L :=
    ⟨fun x => (IsFractionRing.isAlgebraic_iff S K L).1 (hSL.isAlgebraic x)⟩
  have : CharZero S := (algebraMap S A).charZero_iff (FaithfulSMul.algebraMap_injective S A) |>.2 inferInstance
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective S K)
  let x : L := algebraMap A L q
  have hi : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have e : ∀ r, algebraMap A L (k r) = algebraMap K L (algebraMap S K (k.rangeRestrict r)) := fun r => by
    rw [← IsScalarTower.algebraMap_apply S K L]
    exact (IsScalarTower.algebraMap_apply S A L (k.rangeRestrict r)).symm
  have hall : ∀ y : FractionAlgebraicClosure A, aeval y (minpoly K x) = 0 → y = algebraMap A (FractionAlgebraicClosure A) q := by
    intro y hy
    obtain ⟨τ, hτ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval (F := K) (E := L) (K := FractionAlgebraicClosure A)
      (fun s => ⟨Algebra.IsIntegral.isIntegral s, IsAlgClosed.splits _⟩) hy
    have h1 := hq (τ.toRingHom.comp (algebraMap A L)) fun r => by
      change τ (algebraMap A L (k r)) = _
      rw [e r, AlgHom.commutes, IsScalarTower.algebraMap_apply K L (FractionAlgebraicClosure A), ← e r]
      exact (IsScalarTower.algebraMap_apply A L (FractionAlgebraicClosure A) (k r)).symm
    rw [← hτ]
    exact h1
  have hdeg : (minpoly K x).natDegree ≤ 1 := by
    have hsep : (minpoly K x).Separable := (minpoly.irreducible hi).separable
    have hnd := nodup_roots (hsep.map (f := algebraMap K (FractionAlgebraicClosure A)))
    rw [← natDegree_map (f := algebraMap K (FractionAlgebraicClosure A)), (IsAlgClosed.splits _).natDegree_eq_card_roots]
    classical
    rw [← Multiset.toFinset_card_of_nodup hnd]
    refine (Finset.card_le_card (t := {algebraMap A (FractionAlgebraicClosure A) q}) fun y hy => ?_).trans (by simp)
    rw [Multiset.mem_toFinset, mem_roots'] at hy
    exact Finset.mem_singleton.2 (hall y (by rw [← eval_map_algebraMap]; exact hy.2))
  have hd1 : (minpoly K x).degree = 1 := by
    have := minpoly.natDegree_pos hi
    rw [degree_eq_natDegree (minpoly.ne_zero hi)]
    exact_mod_cast le_antisymm hdeg this
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one K x hd1
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := S) c
  obtain ⟨y', rfl⟩ := k.rangeRestrict_surjective a
  obtain ⟨y, rfl⟩ := k.rangeRestrict_surjective b
  have hb0 := nonZeroDivisors.ne_zero hb
  have hky : k y ≠ 0 := fun h => hb0 (Subtype.ext h)
  refine ⟨y, y', hky, IsFractionRing.injective A L ?_⟩
  have hL : algebraMap A L (k y) ≠ 0 := fun h =>
    hky (IsFractionRing.injective A L (h.trans (map_zero _).symm))
  rw [map_div₀, ← e, ← e, div_eq_iff hL] at hc
  rw [map_mul, mul_comm]
  exact hc.symm
end AlgebraicExtensionEmbeddings
end SchurFunctorLifts
end
end
section
open Filter Equiv Polynomial
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace AlgebraicExtensionEmbeddings
variable {R B : Type} [CommRing R] {D : Dat R B} {n : ℕ}

instance : CharZero (IntLaurentPolynomialRing n) := (ev (0 : T n)).charZero

def stab (p : Pre D n) : Subgroup (Perm (Fin n)) where
  carrier := {s | ∀ x, act s (p.k x) = p.k x}
  one_mem' := fun x => act_one _
  mul_mem' := fun {a b} ha hb x => by rw [act_mul, hb, ha]
  inv_mem' := fun {a} ha x => by
    conv_lhs => rw [← ha x]
    exact act_inv_act a _

theorem alg_of (ha : LaurentAlgebraicOverImage) (p : Pre D n) (q : IntLaurentPolynomialRing n) :
    ∃ P : Polynomial R, P.map p.k ≠ 0 ∧ P.eval₂ p.k q = 0 :=
  ha n R p.k (p.lead.mono fun _ h => ⟨_, h⟩) q
end AlgebraicExtensionEmbeddings

theorem gFix (hs : SheetExtensionIsPermutation) (ha : LaurentAlgebraicOverImage) : SheetsConjugateAndFixingGroup := by
  intro n R B _ D hn p
  obtain ⟨hk, hst⟩ := hs n R B D hn p
  have alg := AlgebraicExtensionEmbeddings.alg_of ha p
  have inj := AlgebraicExtensionEmbeddings.algebraMap_fractionAlgebraicClosure_injective (A := IntLaurentPolynomialRing n)
  refine ⟨fun φ hφ => ?_, AlgebraicExtensionEmbeddings.stab p, fun s hs x => hs x, fun q hq => ?_⟩
  · obtain ⟨σ, hσ⟩ := AlgebraicExtensionEmbeddings.ext_sigma p.k φ (hk φ hφ) alg
    obtain ⟨s, hs'⟩ := hst φ _ (algebraMap (IntLaurentPolynomialRing n) (AlgebraicExtensionEmbeddings.FractionAlgebraicClosure (IntLaurentPolynomialRing n))) σ hφ inj hσ
    exact ⟨s, fun x => inj (by rw [← hσ, hs'])⟩
  · refine AlgebraicExtensionEmbeddings.fix_gen p.k alg q fun σ hσ => ?_
    obtain ⟨s, hs'⟩ := hst p.k _ (algebraMap (IntLaurentPolynomialRing n) (AlgebraicExtensionEmbeddings.FractionAlgebraicClosure (IntLaurentPolynomialRing n))) σ p.sh inj hσ
    rw [hs', hq s fun x => inj (by rw [← hs', hσ])]
end SchurFunctorLifts
end
end
section
open Filter Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace TraceAnnihilator
variable {n : ℕ}

def Tr (G : Subgroup (Perm (Fin n))) (q : IntLaurentPolynomialRing n) : IntLaurentPolynomialRing n := ∑ s : G, act s.1 q

theorem Tr_inv (G : Subgroup (Perm (Fin n))) (q : IntLaurentPolynomialRing n) (t : Perm (Fin n)) (ht : t ∈ G) :
    act t (Tr G q) = Tr G q := by
  simp only [Tr, map_sum, ← act_mul]
  exact Equiv.sum_comp (Equiv.mulLeft (⟨t, ht⟩ : G)) (fun s : G => act s.1 q)

def w0 (n : ℕ) : W n := fun i => (i.val : ℤ)

theorem w0_inj : Function.Injective (w0 n) := fun a b h => by
  have : (a.val : ℤ) = b.val := h
  exact Fin.ext (by exact_mod_cast this)

theorem eq_of_permWeight_w0_eq {s t : Perm (Fin n)} (h : pw s (w0 n) = pw t (w0 n)) : s = t := by
  have h1 : ∀ i, s⁻¹ i = t⁻¹ i := fun i => w0_inj (congrFun h i)
  exact inv_injective (Equiv.ext h1)

theorem eq_zero_of_trace_vandermonde (G : Subgroup (Perm (Fin n))) (X : IntLaurentPolynomialRing n)
    (h : ∀ i : Fin (Fintype.card G), Tr G (laurentMonomial₃ (w0 n) ^ i.1 * X) = 0) : X = 0 := by
  let e := Fintype.equivFin G
  have hf : Function.Injective fun i => laurentMonomial₃ (pw (e.symm i).1 (w0 n)) := fun a b hab => by
    have h1 := eq_of_permWeight_w0_eq (laurentMonomial_injective hab)
    exact e.symm.injective (Subtype.ext h1)
  have hv := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (v := fun i => act (e.symm i).1 X) hf
    (fun i => by
      have h2 := h i
      simp only [Tr, map_mul, map_pow, act_laurentMonomial] at h2
      rw [← Equiv.sum_comp e.symm] at h2
      rw [← h2]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _)
  have h3 := congrFun hv (e 1)
  simpa using h3

theorem common {R B : Type} [CommRing R] {D : Dat R B} (p : Pre D n)
    (G : Subgroup (Perm (Fin n))) (hF : Fix p G) (S : Finset (W n)) (T : W n → IntLaurentPolynomialRing n)
    (hT : ∀ g, ∀ s ∈ G, act s (T g) = T g) :
    ∃ Y : R, p.k Y ≠ 0 ∧ ∀ g ∈ S, ∃ z, p.k Y * T g = p.k z := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | insert a S _ ih =>
    obtain ⟨Y, hY, hz⟩ := ih
    obtain ⟨y, y', hy, hyy⟩ := hF.2 (T a) (hT a)
    refine ⟨Y * y, by simpa using ⟨hY, hy⟩, fun g hg => ?_⟩
    rcases Finset.mem_insert.1 hg with rfl | hg
    · exact ⟨Y * y', by simp only [map_mul]; rw [mul_assoc, hyy]⟩
    · obtain ⟨z, hz⟩ := hz g hg
      exact ⟨y * z, by simp only [map_mul]; rw [← hz]; ring⟩

theorem tr_rel (G : Subgroup (Perm (Fin n))) (F : W n →₀ IntLaurentPolynomialRing n)
    (hZ : ∀ s ∈ G, (F.sum fun g c => c * act s (laurentMonomial₃ g)) = 0) (ω : IntLaurentPolynomialRing n) :
    ∑ g ∈ F.support, Tr G (ω * F g) * laurentMonomial₃ g = 0 := by
  simp only [Tr, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun s _ => ?_
  have h := congrArg (fun q => act s.1 (ω * q)) (hZ _ (G.inv_mem s.2))
  simp only [Finsupp.sum, Finset.mul_sum, map_sum, map_mul, mul_zero, map_zero, act_act_inv] at h
  rw [← h]
  exact Finset.sum_congr rfl fun g _ => by simp only [map_mul]; ring

theorem tr_zero (hr : RelationsHoldOnDeepSets) {R B : Type} [CommRing R] (D : Dat R B) (hn : 2 ≤ n) (p : Pre D n)
    (G : Subgroup (Perm (Fin n))) (hF : Fix p G) (F : W n →₀ IntLaurentPolynomialRing n)
    (hZ : ∀ s ∈ G, (F.sum fun g c => c * act s (laurentMonomial₃ g)) = 0) (ω : IntLaurentPolynomialRing n) :
    ∀ᶠ M in deep n, Tr G (ω * F.sum fun g c => c * p.k (D.b (p.v (M + g)))) = 0 := by
  obtain ⟨Y, hY, hz⟩ := common p G hF F.support (fun g => Tr G (ω * F g))
    (fun g s hs => Tr_inv G _ s hs)
  choose! z hz using hz
  let y : W n →₀ R := Finsupp.onFinset F.support (fun g => if g ∈ F.support then z g else 0)
    (fun g hg => by
      by_contra h
      exact hg (if_neg h))
  have ysum : ∀ {A : Type} [AddCommMonoid A] (f : W n → R → A), (∀ g, f g 0 = 0) →
      y.sum f = ∑ g ∈ F.support, f g (z g) := fun f hf => by
    rw [Finsupp.onFinset_sum _ hf]
    exact Finset.sum_congr rfl fun g hg => by rw [if_pos hg]
  have hy : (y.sum fun g c => p.k c * laurentMonomial₃ g) = 0 := by
    rw [ysum _ (by simp)]
    have h1 : ∀ g ∈ F.support, p.k (z g) * laurentMonomial₃ g = p.k Y * (Tr G (ω * F g) * laurentMonomial₃ g) :=
      fun g hg => by rw [← hz g hg, mul_assoc]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, tr_rel G F hZ ω, mul_zero]
  filter_upwards [hr n R B D hn p y hy] with M hM
  rw [ysum _ (by simp)] at hM
  have h2 := congrArg p.k hM
  simp only [map_sum, map_mul, map_zero] at h2
  have h3 : ∀ g ∈ F.support, p.k (z g) * p.k (D.b (p.v (M + g))) =
      p.k Y * (Tr G (ω * F g) * p.k (D.b (p.v (M + g)))) :=
    fun g hg => by rw [← hz g hg, mul_assoc]
  rw [Finset.sum_congr rfl h3, ← Finset.mul_sum] at h2
  have h4 := (mul_eq_zero.1 h2).resolve_left hY
  rw [← h4]
  simp only [Tr, Finsupp.sum, Finset.mul_sum, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun s _ => ?_
  simp only [map_mul, hF.1 s.1 s.2]
  ring

end TraceAnnihilator
end SchurFunctorLifts
end
end
section
open Filter Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts

theorem gAnn (hr : RelationsHoldOnDeepSets) : VanishingOperatorsAnnihilate := by
  intro n R B _ D hn p G hF F hZ
  have h : ∀ i : Fin (Fintype.card G), ∀ᶠ M in deep n,
      TraceAnnihilator.Tr G (laurentMonomial₃ (TraceAnnihilator.w0 n) ^ i.1 * F.sum fun g c => c * p.k (D.b (p.v (M + g)))) = 0 :=
    fun i => TraceAnnihilator.tr_zero hr D hn p G hF F hZ _
  filter_upwards [eventually_all.2 h] with M hM
  exact TraceAnnihilator.eq_zero_of_trace_vandermonde G _ hM

end SchurFunctorLifts
end
end
section
open Polynomial
noncomputable section
namespace SchurFunctorLifts
namespace MinimalAnnihilator

section seq
variable {A B : Type} [CommRing A] [CommRing B]

lemma kills_iff (P : A[X]) (a : ℕ → A) (N : ℕ) (hN : P.natDegree < N) :
    Kills P a ↔ ∀ j, ∑ l ∈ Finset.range N, P.coeff l * a (j + l) = 0 := by
  unfold Kills
  refine forall_congr' fun j => ?_
  rw [Polynomial.sum_over_range' P (fun l => by simp) N hN]

lemma sum_add' (P Q : A[X]) (a : ℕ → A) (j : ℕ) :
    (P + Q).sum (fun l c => c * a (j + l)) =
      P.sum (fun l c => c * a (j + l)) + Q.sum (fun l c => c * a (j + l)) :=
  Polynomial.sum_add_index P Q _ (fun l => by simp) (fun l x y => by ring)

lemma sum_mon (m : ℕ) (c : A) (P : A[X]) (a : ℕ → A) (j : ℕ) :
    (monomial m c * P).sum (fun l x => x * a (j + l)) =
      c * P.sum (fun l x => x * a (j + m + l)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, sum_add', sum_add', hp, hq, mul_add]
  | monomial n d =>
    rw [monomial_mul_monomial, sum_monomial_index _ _ (by simp), sum_monomial_index _ _ (by simp),
      show j + (m + n) = j + m + n by ring]
    ring

lemma kills_mul (H P : A[X]) (a : ℕ → A) (h : Kills P a) : Kills (H * P) a := by
  intro j
  induction H using Polynomial.induction_on' with
  | add p q hp hq => rw [add_mul, sum_add', hp, hq, add_zero]
  | monomial m c => rw [sum_mon, h (j + m), mul_zero]

lemma kills_one {a : ℕ → A} (h : Kills (1 : A[X]) a) : a 0 = 0 := by
  have h0 := h 0
  rw [← Polynomial.C_1, Polynomial.sum_C_index (by simp)] at h0
  simpa using h0

lemma kills_map (f : A →+* B) {P : A[X]} {a : ℕ → A} (h : Kills P a) :
    Kills (P.map f) (fun j => f (a j)) := by
  rw [kills_iff _ _ (P.natDegree + 1) (Nat.lt_succ_of_le natDegree_map_le)]
  intro j
  have h1 := congrArg f ((kills_iff P a _ (Nat.lt_succ_self _)).1 h j)
  simpa [map_sum, coeff_map] using h1

end seq

lemma core {K Ω : Type} [Field K] [Field Ω] (h : K →+* Ω) (I : K[X]) (hI : Irreducible I)
    (b : ℕ → K) (hb : Kills I b) (Q : Polynomial Ω) (hQ : Q ≠ 0) (hk : Kills Q fun j => h (b j))
    (hd : Q.natDegree < I.natDegree) : b 0 = 0 := by
  let _ := h.toAlgebra
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual K Ω, f Q.leadingCoeff ≠ 0 := by
    by_contra hc
    have hc := not_exists.1 hc
    simp only [not_not] at hc
    exact hQ (leadingCoeff_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff K _).1 hc))
  let Q' : K[X] := ∑ i ∈ Finset.range (Q.natDegree + 1), monomial i (f (Q.coeff i))
  have hc : ∀ i, i < Q.natDegree + 1 → Q'.coeff i = f (Q.coeff i) := by
    intro i hi
    simp only [Q', finsetSum_coeff, coeff_monomial]
    rw [Finset.sum_ite_eq' ]
    simp [hi]
  have hdeg : Q'.natDegree ≤ Q.natDegree :=
    natDegree_sum_le_of_forall_le _ _ fun i hi =>
      (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  have hne : Q' ≠ 0 := by
    intro h0
    apply hf
    have := hc Q.natDegree (Nat.lt_succ_self _)
    rw [h0, coeff_zero] at this
    exact this.symm
  have hkQ : Kills Q' b := by
    rw [kills_iff _ _ (Q.natDegree + 1) (Nat.lt_succ_of_le hdeg)]
    intro j
    have h1 := congrArg f ((kills_iff Q _ (Q.natDegree + 1) (Nat.lt_succ_self _)).1 hk j)
    rw [map_zero, map_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [hc l (Finset.mem_range.1 hl)]
    have h2 : Q.coeff l * h (b (j + l)) = b (j + l) • Q.coeff l := by
      rw [Algebra.smul_def, mul_comm]
      rfl
    rw [h2, map_smul, smul_eq_mul, mul_comm]
  have hnd : ¬ I ∣ Q' := fun hdvd => by
    have := natDegree_le_of_dvd hdvd hne
    omega
  obtain ⟨u, v, huv⟩ := hI.coprime_iff_not_dvd.2 hnd
  have h1 : Kills (1 : K[X]) b := by
    rw [← huv]
    intro j
    rw [sum_add', kills_mul u I b hb j, kills_mul v Q' b hkQ j, add_zero]
  exact kills_one h1

lemma clear {R K : Type} [CommRing R] [Field K] (φ : R →+* K)
    (hφ : ∀ x : K, ∃ r s, φ s ≠ 0 ∧ x * φ s = φ r) (I : K[X]) :
    ∃ (P : R[X]) (s : R), φ s ≠ 0 ∧ P.map φ = C (φ s) * I := by
  induction I using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P1, s1, h1, e1⟩ := hp
    obtain ⟨P2, s2, h2, e2⟩ := hq
    refine ⟨C s2 * P1 + C s1 * P2, s1 * s2, by simp [h1, h2], ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, e1, e2, map_mul]
    ring
  | monomial n x =>
    obtain ⟨r, s, hs, e⟩ := hφ x
    refine ⟨monomial n r, s, hs, ?_⟩
    rw [map_monomial, C_mul_monomial, mul_comm, e]

lemma main_of {R L K F : Type} [CommRing R] [CommRing L] [Field K] [Field F] (k : R →+* L) (q : L)
    (φ : R →+* K) (hφ : ∀ x : K, ∃ r s, φ s ≠ 0 ∧ x * φ s = φ r)
    (j : L →+* F) (hj : Function.Injective j) (g : K →+* F) (hg : ∀ x, g (φ x) = j (k x))
    (hext : ∀ (Ω : Type) [Field Ω] (χ : R →+* Ω), (∀ x, χ x = 0 ↔ k x = 0) →
      ∃ h : K →+* Ω, ∀ x, h (φ x) = χ x)
    (hP : ∃ P : Polynomial R, P.map k ≠ 0 ∧ P.eval₂ k q = 0) :
    ∃ P : Polynomial R, P.map k ≠ 0 ∧ P.eval₂ k q = 0 ∧
    ∀ (Ω : Type) [Field Ω] (χ : R →+* Ω) (a : ℕ → R), (∀ x, χ x = 0 ↔ k x = 0) → χ (a 0) ≠ 0 →
      Kills P a → ∀ Q : Polynomial Ω, Q ≠ 0 → Kills Q (fun j => χ (a j)) →
        (P.map χ).natDegree ≤ Q.natDegree := by
  obtain ⟨P0, hP0, hq0⟩ := hP
  let _ := g.toAlgebra
  have hφ0 : ∀ x, φ x = 0 ↔ k x = 0 := fun x => by
    rw [← map_eq_zero g, hg, map_eq_zero_iff j hj]
  have key : ∀ P : R[X], (P.map φ).eval₂ g (j q) = j (P.eval₂ k q) := fun P => by
    rw [eval₂_map, hom_eval₂, show g.comp φ = j.comp k from RingHom.ext hg]
  have hmz : ∀ P : R[X], P.map φ = 0 ↔ P.map k = 0 := fun P => by
    simp only [Polynomial.ext_iff, coeff_map, coeff_zero, hφ0]
  have hint : IsIntegral K (j q) := by
    refine IsAlgebraic.isIntegral ⟨P0.map φ, fun h0 => hP0 ((hmz _).1 h0), ?_⟩
    change (P0.map φ).eval₂ g (j q) = 0
    rw [key, hq0, map_zero]
  have hirr := minpoly.irreducible hint
  have hmin : (minpoly K (j q)).eval₂ g (j q) = 0 := minpoly.aeval K (j q)
  obtain ⟨P, s, hs, e⟩ := clear φ hφ (minpoly K (j q))
  refine ⟨P, fun h0 => ?_, hj ?_, ?_⟩
  · have h1 := (hmz P).2 h0
    rw [e] at h1
    exact mul_ne_zero (C_ne_zero.2 hs) (minpoly.ne_zero hint) h1
  · rw [← key, e, eval₂_mul, hmin, mul_zero, map_zero]
  · intro Ω _ χ a hχ h0 hkills Q hQ hkQ
    by_contra hlt
    have hlt := not_le.1 hlt
    obtain ⟨h, hh⟩ := hext Ω χ hχ
    have hmap : P.map χ = (P.map φ).map h := by
      rw [Polynomial.map_map, show h.comp φ = χ from RingHom.ext hh]
    have hdeg : (P.map χ).natDegree = (minpoly K (j q)).natDegree := by
      rw [hmap, natDegree_map, e, natDegree_C_mul hs]
    have hb : Kills (minpoly K (j q)) (fun i => φ (a i)) := by
      have h1 := kills_mul (C (φ s)⁻¹) _ _ (kills_map φ hkills)
      rwa [e, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hs, C_1, one_mul] at h1
    have h2 := core h _ hirr _ hb Q hQ (by simpa only [hh] using hkQ) (by omega)
    apply h0
    rw [← hh, h2, map_zero]

end MinimalAnnihilator

theorem gMin : MinpolyIsMinimalRecurrence := by
  intro R L _ _ _ k q hP
  have : (RingHom.ker k).IsPrime := RingHom.ker_isPrime k
  have hinj : Function.Injective ((algebraMap L (FractionRing L)).comp (RingHom.kerLift k)) :=
    (IsFractionRing.injective L (FractionRing L)).comp (RingHom.kerLift_injective k)
  refine MinimalAnnihilator.main_of k q
    ((algebraMap (R ⧸ RingHom.ker k) (FractionRing (R ⧸ RingHom.ker k))).comp
      (Ideal.Quotient.mk _)) ?_ (algebraMap L (FractionRing L))
    (IsFractionRing.injective L (FractionRing L)) (IsFractionRing.lift hinj) ?_ ?_ hP
  · intro x
    obtain ⟨u, v, hv, rfl⟩ := IsFractionRing.div_surjective (A := R ⧸ RingHom.ker k) x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective v
    have hne := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (K := FractionRing (R ⧸ RingHom.ker k)) hv
    exact ⟨r, s, hne, div_mul_cancel₀ _ hne⟩
  · intro x
    simp [IsFractionRing.lift_algebraMap]
  · intro Ω _ χ hχ
    have hc : Function.Injective (Ideal.Quotient.lift (RingHom.ker k) χ
        (fun a ha => (hχ a).2 (RingHom.mem_ker.1 ha))) := by
      refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [Ideal.Quotient.lift_mk] at hx
      exact Ideal.Quotient.eq_zero_iff_mem.2 (RingHom.mem_ker.2 ((hχ r).1 hx))
    refine ⟨IsFractionRing.lift hc, fun x => ?_⟩
    simp [IsFractionRing.lift_algebraMap]

end SchurFunctorLifts
end
end
section
open Filter Equiv Polynomial
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace InvolutionRootEvaluation
variable {R B : Type} [CommRing R] {D : Dat R B} {n : ℕ}

theorem ker_of (p q : Pre D n) {x : R} (h : p.k x = 0) : q.k x = 0 := by
  obtain ⟨M, hM⟩ := (p.mul x).exists
  have h0 : x * D.b (p.v M) = 0 := by rw [hM, h]; simp
  have h1 := congrArg q.k h0
  rw [map_mul, map_zero] at h1
  exact (mul_eq_zero.1 h1).resolve_right (q.sh.1 _).2

theorem exists_pre (hl : LatticeTheorem) (hp : SheetPredatumExists) (hd : BasedRingDualityBasics) (hn : 2 ≤ n) {φ : R →+* IntLaurentPolynomialRing n} (hφ : D.Sh φ)
    (i : Fin n) : ∃ (s : Perm (Fin n)) (q : Pre D n), (s i).val = 0 ∧ (∀ x, q.k x = 0 ↔ φ x = 0) ∧
      D.toBased.IsLatticeLabelling D.π ((act s).comp φ) q.v := by
  obtain ⟨-, h2, -, -, -, h6, h7, -⟩ := hd R B D
  obtain ⟨s, hs, v, hv⟩ := hl n R B D.toBased D.π (D.θ D.π) φ D.πp h2 (fun a c => h6 D.π a c) hφ i
  obtain ⟨q, hq, hk⟩ := hp n R B D hn ((act s).comp φ) v (h7 n φ s hφ) hv
  refine ⟨s, q, hs, fun x => ?_, hq ▸ hv⟩
  rw [hk x, RingHom.comp_apply]
  exact ⟨fun h => act_injective s (by rw [h, map_zero]), fun h => by rw [h, map_zero]⟩

theorem sameKer (hl : LatticeTheorem) (hp : SheetPredatumExists) (hd : BasedRingDualityBasics) (hn : 2 ≤ n) (p : Pre D n) : SameKer p := by
  intro φ hφ x
  obtain ⟨s, q, -, hq, -⟩ := exists_pre hl hp hd hn hφ (⟨0, by omega⟩ : Fin n)
  exact (hq x).symm.trans ⟨ker_of q p, ker_of p q⟩

theorem ray {p : W n → Prop} (h : ∀ᶠ M in deep n, p M) (i₀ : Fin n) (hi : i₀.val = 0) :
    ∀ᶠ M in deep n, ∀ j : ℕ, p (M + j • er i₀) := by
  cases n with
  | zero => exact i₀.elim0
  | succ m =>
    have h0 : i₀ = 0 := Fin.ext hi
    subst h0
    exact deep_ray h

theorem kills_map {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A') (P : Polynomial A)
    (a : ℕ → A) (h : Kills P a) : Kills (P.map f) (fun j => f (a j)) := by
  intro j
  have h1 := congrArg f (h j)
  rw [map_zero, Polynomial.sum_over_range' _ (by simp) (P.natDegree + 1) (Nat.lt_succ_self _),
    map_sum] at h1
  rw [Polynomial.sum_over_range' _ (by simp) (P.natDegree + 1)
    (Nat.lt_succ_of_le Polynomial.natDegree_map_le)]
  simpa [Polynomial.coeff_map] using h1

theorem root_eval (hl : LatticeTheorem) (hp : SheetPredatumExists) (hro : GRoots) (hray : RayLeadingTermsGiveRoot) (hd : BasedRingDualityBasics) (hn : 2 ≤ n)
    (p : Pre D n) (i : Fin n) : ∃ P : Polynomial R, (P.map p.k).eval (laurentMonomial₃ (er i)) = 0 ∧
      ∀ ψ : R →+* IntLaurentPolynomialRing n, D.Sh ψ → P.map ψ ≠ 0 ∧
        ∀ (Ω : Type) [Field Ω] (ι : IntLaurentPolynomialRing n →+* Ω) (ξ : Ω), Function.Injective ι → ξ ≠ 0 →
          (P.map ψ).eval₂ ι ξ = 0 → ∃ (m : ℕ) (w : W n), 0 < m ∧ ξ ^ m = ι (laurentMonomial₃ w) := by
  obtain ⟨s, q, hs, -, hL⟩ := exists_pre hl hp hd hn p.sh i
  have hψ : D.Sh ((act s).comp p.k) := (hd R B D).2.2.2.2.2.2.1 n p.k s p.sh
  obtain ⟨P, hK, hP⟩ := hro n R B D hn q (s i) hs (sameKer hl hp hd hn q)
  refine ⟨P, ?_, hP⟩
  have hlead := ray (hL.mono fun M h => h.1) (s i) hs
  obtain ⟨M, hM1, hM2⟩ := (hK.and hlead).exists
  have h := hray n (P.map ((act s).comp p.k)) _ M (er (s i)) (hP _ hψ).1
    (kills_map _ P _ hM1) hM2 (hP _ hψ).2
  have h2 : act s ((P.map p.k).eval (laurentMonomial₃ (er i))) = 0 := by
    rw [← Polynomial.eval_map_apply, Polynomial.map_map, act_laurentMonomial, permWeight_unitVector]
    exact h
  exact act_injective s (by rw [h2, map_zero])

theorem laurent_ringHom_ext_variables {Ω : Type} [CommRing Ω] {f g : IntLaurentPolynomialRing n →+* Ω}
    (h : ∀ i, f (laurentMonomial₃ (er i)) = g (laurentMonomial₃ (er i))) : f = g := by
  let S : AddSubgroup (W n) :=
    { carrier := {w | f (laurentMonomial₃ w) = g (laurentMonomial₃ w)}
      zero_mem' := by
        have : (laurentMonomial₃ 0 : IntLaurentPolynomialRing n) = 1 := by simp
        simp [this]
      add_mem' := fun {a b} ha hb => by
        change f (laurentMonomial₃ a) = g (laurentMonomial₃ a) at ha
        change f (laurentMonomial₃ b) = g (laurentMonomial₃ b) at hb
        change f (laurentMonomial₃ (a + b)) = g (laurentMonomial₃ (a + b))
        rw [laurentMonomial_add, map_mul, map_mul, ha, hb]
      neg_mem' := fun {a} ha => by
        change f (laurentMonomial₃ a) = g (laurentMonomial₃ a) at ha
        change f (laurentMonomial₃ (-a)) = g (laurentMonomial₃ (-a))
        have h1 : f (laurentMonomial₃ (-a)) * f (laurentMonomial₃ a) = 1 := by rw [← map_mul, laurentMonomial_neg_mul, map_one]
        have h2 : f (laurentMonomial₃ a) * g (laurentMonomial₃ (-a)) = 1 := by rw [ha, ← map_mul, laurentMonomial_mul_neg, map_one]
        exact left_inv_eq_right_inv h1 h2 }
  refine laurent_ringHom_ext_monomial fun w => ?_
  have hw : w = ∑ i, w i • er i := by
    funext j
    simp [er, Finset.sum_apply, Pi.single_apply]
  have : w ∈ S := by
    rw [hw]
    exact S.sum_mem fun i _ => S.zsmul_mem (h i) _
  exact this

end InvolutionRootEvaluation

theorem gStar (hl : LatticeTheorem) (hp : SheetPredatumExists) (hro : GRoots) (hray : RayLeadingTermsGiveRoot) (hperm : MonomialRootsPermutation) (hd : BasedRingDualityBasics) :
    SheetExtensionIsPermutation := by
  intro n R B _ D hn p
  refine ⟨InvolutionRootEvaluation.sameKer hl hp hd hn p, ?_⟩
  intro φ Ω _ ι σ hφ hι hσ
  have hcomp : ι.comp φ = σ.comp p.k := RingHom.ext fun x => (hσ x).symm
  have hroot : ∀ i, ∃ (m : ℕ) (w : W n), 0 < m ∧ σ (laurentMonomial₃ (er i)) ^ m = ι (laurentMonomial₃ w) := by
    intro i
    obtain ⟨P, he, hP⟩ := InvolutionRootEvaluation.root_eval hl hp hro hray hd hn p i
    refine (hP φ hφ).2 Ω ι _ hι ((isUnit_laurentMonomial _).map σ).ne_zero ?_
    rw [Polynomial.eval₂_map, hcomp, ← Polynomial.eval₂_map, Polynomial.eval₂_at_apply, he, map_zero]
  have hsum : ∑ i, σ (laurentMonomial₃ (er i)) = ι (e1 n) := by
    have h := hσ D.π
    rw [p.sh.2.1, hφ.2.1] at h
    rw [← map_sum, ← e1, h]
  obtain ⟨s, hs⟩ := hperm n Ω ι (fun i => σ (laurentMonomial₃ (er i))) hι hroot hsum
  refine ⟨s, fun f => ?_⟩
  have : σ = ι.comp (act s) := InvolutionRootEvaluation.laurent_ringHom_ext_variables fun i => by
    rw [hs i, RingHom.comp_apply, act_laurentMonomial, permWeight_unitVector]
  rw [this, RingHom.comp_apply]

end SchurFunctorLifts
end
end
section
open Filter Topology Set
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace FibreRecurrence₂
namespace HarmonicRigidityBound
open SchurFunctorLifts.DeepHarmonicRigidity
variable {n : ℕ}

section
variable (F : W n → ℝ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
  (hF : ∀ᶠ M in deep n, 0 < F M ∧ ∑ r, F (M + er r) = a * F M ∧ ∑ r, F (M - er r) = b * F M)
include ha hb hF

theorem ub : ∀ w, ∃ C, 0 < C ∧ ∀ᶠ M in deep n, F (M + w) ≤ C * F M := by
  have hp : ∀ w, ∀ᶠ M in deep n, 0 < F (M + w) := fun w => deep_shift_ev w (hF.mono fun M h => h.1)
  refine all_of _ ⟨1, one_pos, Eventually.of_forall fun M => by simp⟩ ?_ ?_
  · rintro u v ⟨C, hC, h⟩ ⟨C', hC', h'⟩
    refine ⟨C' * C, mul_pos hC' hC, (h.and (deep_shift_ev u h')).mono fun M hM => ?_⟩
    rw [← add_assoc]
    calc F (M + u + v) ≤ C' * F (M + u) := hM.2
      _ ≤ C' * (C * F M) := mul_le_mul_of_nonneg_left hM.1 hC'.le
      _ = C' * C * F M := by ring
  · intro q
    refine ⟨⟨a, ha, (hF.and (eventually_all.2 fun q' => hp (er q'))).mono fun M hM => ?_⟩,
      ⟨b, hb, (hF.and (eventually_all.2 fun q' => hp (-er q'))).mono fun M hM => ?_⟩⟩
    · rw [← hM.1.2.1]
      exact Finset.single_le_sum (f := fun q' => F (M + er q')) (fun i _ => (hM.2 i).le)
        (Finset.mem_univ q)
    · rw [← hM.1.2.2, ← sub_eq_add_neg]
      refine Finset.single_le_sum (f := fun q' => F (M - er q')) (fun i _ => ?_) (Finset.mem_univ q)
      have := hM.2 i
      rw [← sub_eq_add_neg] at this
      exact this.le

theorem bd (w : W n) : ∃ c C, 0 < c ∧ ∀ᶠ M in deep n, F (M + w) / F M ∈ Icc c C := by
  obtain ⟨C, hC, h⟩ := ub F a b ha hb hF w
  obtain ⟨C', hC', h'⟩ := ub F a b ha hb hF (-w)
  have h'' := deep_shift_ev w h'
  refine ⟨1 / C', C, by positivity, ((h.and h'').and hF).mono fun M hM => ?_⟩
  have hFM := hM.2.1
  have e := hM.1.2
  rw [add_neg_cancel_right] at e
  constructor
  · rw [le_div_iff₀ hFM, div_mul_eq_mul_div, one_mul, div_le_iff₀ hC']; linarith
  · rw [div_le_iff₀ hFM]; exact hM.1.1

theorem exists_G (r : Fin n) : ∃ (G : W n → ℝ) (g : ℝ), (∀ w, 0 < G w) ∧
    (∀ w, ∑ q, G (w + er q) = a * G w) ∧ (∀ w, ∑ q, G (w - er q) = b * G w) ∧
    (∀ w, G (w + er r) ≤ g * G w) ∧ G (er r) = g * G 0 ∧
    ∀ δ, 0 < δ → ∀ᶠ M in deep n, F (M + er r) ≤ (g + δ) * F M := by
  set f : W n → W n → ℝ := fun w M => F (M + w) / F M with hf
  set Sg := {c : ℝ | ∀ᶠ M in deep n, F (M + er r) ≤ c * F M}
  have hSne : Sg.Nonempty := by
    obtain ⟨C, -, h⟩ := ub F a b ha hb hF (er r); exact ⟨C, h⟩
  have hSbdd : BddBelow Sg := by
    refine ⟨0, fun c hc => ?_⟩
    obtain ⟨M, h1, h2, h3⟩ :=
      (hc.and (hF.and (deep_shift_ev (er r) (hF.mono fun M h => h.1)))).exists
    by_contra hneg
    rw [not_le] at hneg
    nlinarith [mul_neg_of_neg_of_pos hneg h2.1]
  have hmono : ∀ c c', c ∈ Sg → c ≤ c' → c' ∈ Sg := fun c c' hc hcc =>
    (hc.and hF).mono fun M hM => hM.1.trans (mul_le_mul_of_nonneg_right hcc hM.2.1.le)
  set g := sInf Sg
  have hev : ∀ δ, 0 < δ → ∀ᶠ M in deep n, F (M + er r) ≤ (g + δ) * F M := by
    intro δ hδ
    obtain ⟨c, hc, hlt⟩ := exists_lt_of_csInf_lt hSne (by linarith : sInf Sg < g + δ)
    exact hmono c _ hc hlt.le
  have hfr : ∀ δ, 0 < δ → ∃ᶠ M in deep n, (g - δ) * F M < F (M + er r) := by
    intro δ hδ
    by_contra h
    rw [not_frequently] at h
    have hm : g - δ ∈ Sg := h.mono fun M hM => le_of_not_gt hM
    have := csInf_le hSbdd hm
    linarith
  have hcl : MapClusterPt g (deep n) (f (er r)) := by
    refine mapClusterPt_iff_frequently.2 fun s hs => ?_
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hs
    refine ((hfr δ hδ).and_eventually ((hev (δ / 2) (by positivity)).and hF)).mono fun M hM => ?_
    apply hball
    have hFM := hM.2.2.1
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    have h1 : g - δ < f (er r) M := by rw [hf]; dsimp only; rw [lt_div_iff₀ hFM]; exact hM.1
    have h2 : f (er r) M ≤ g + δ / 2 := by rw [hf]; dsimp only; rw [div_le_iff₀ hFM]; exact hM.2.1
    constructor <;> linarith
  obtain ⟨U, hU, hUt⟩ := mapClusterPt_iff_ultrafilter.1 hcl
  have hlim : ∀ w, ∃ x, 0 < x ∧ Tendsto (f w) U (𝓝 x) := by
    intro w
    obtain ⟨c, C, hc, h⟩ := bd F a b ha hb hF w
    have hU' : ∀ᶠ M in (U : Filter (W n)), f w M ∈ Icc c C := hU h
    obtain ⟨x, hx, hxl⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map (f w))
      (by rw [Ultrafilter.coe_map, le_principal_iff]; exact hU')
    exact ⟨x, hc.trans_le hx.1, by rw [Tendsto, ← Ultrafilter.coe_map]; exact hxl⟩
  choose G hGpos hG using hlim
  have hG0 : G 0 = 1 := by
    refine tendsto_nhds_unique (hG 0) (tendsto_const_nhds.congr' ?_)
    exact hU (hF.mono fun M hM => by rw [hf]; dsimp only; rw [add_zero, div_self hM.1.ne'])
  refine ⟨G, g, hGpos, fun w => ?_, fun w => ?_, fun w => ?_, ?_, hev⟩
  · refine tendsto_nhds_unique (tendsto_finsetSum _ fun q _ => hG (w + er q))
      (((hG w).const_mul a).congr' ?_)
    refine hU (((deep_shift_ev w hF).and hF).mono fun M hM => ?_)
    rw [hf]; dsimp only
    rw [← Finset.sum_div]
    simp_rw [← add_assoc]
    rw [hM.1.2.1]; ring
  · refine tendsto_nhds_unique (tendsto_finsetSum _ fun q _ => hG (w - er q))
      (((hG w).const_mul b).congr' ?_)
    refine hU (((deep_shift_ev w hF).and hF).mono fun M hM => ?_)
    rw [hf]; dsimp only
    rw [← Finset.sum_div]
    simp_rw [← add_sub_assoc]
    rw [hM.1.2.2]; ring
  · have hd : ∀ δ, 0 < δ → G (w + er r) ≤ (g + δ) * G w := by
      intro δ hδ
      refine le_of_tendsto_of_tendsto (hG (w + er r)) ((hG w).const_mul (g + δ)) ?_
      refine hU (((deep_shift_ev w (hev δ hδ)).and hF).mono fun M hM => ?_)
      rw [hf]; dsimp only
      rw [← add_assoc, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hM.1 hM.2.1.le
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := hd (ε / G w) (div_pos hε (hGpos w))
    rw [add_mul, div_mul_cancel₀ _ (hGpos w).ne'] at this
    exact this
  · rw [hG0, mul_one]
    exact tendsto_nhds_unique (hG (er r)) hUt

end
end HarmonicRigidityBound
end FibreRecurrence₂
end SchurFunctorLifts
end
end
section
open Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace SchurFunctorLifts.FibreRecurrence₂
abbrev O := IntLaurentPolynomialRing 1
abbrev ShiftOperatorAlgebra (n : ℕ) := AddMonoidAlgebra O (W n)
def yy (a : ℤ) : O := laurentMonomial₃ fun _ => a
def ex (m : ℕ) : O →+* O := spec fun _ : Fin 1 => (m : ℤ)
def vl (h : ℂˣ) : O →+* ℂ := evC fun _ => h
def rv (X : ℝ) (f : O) : ℝ := f.coeff.sum fun w c => (c : ℝ) * X ^ w 0
section
variable {n : ℕ}
def tau (g : W n) : ShiftOperatorAlgebra n := AddMonoidAlgebra.single g 1
def cst : O →+* ShiftOperatorAlgebra n := AddMonoidAlgebra.singleZeroRingHom
def op (c : ShiftOperatorAlgebra n) (F : W n → O) (M : W n) : O := c.coeff.sum fun g a => a * F (M + g)
def OperatorAnnihilates (c : ShiftOperatorAlgebra n) (F : W n → O) : Prop := ∀ᶠ M in deep n, op c F M = 0
def pol (P : O[X]) (g : W n) : ShiftOperatorAlgebra n := P.eval₂ cst (tau g)
def IsRadiallyDominated (F : W n → O) : Prop := ∀ X : ℝ, 1 < X → ∃ C : ℝ, ∀ᶠ M in deep n, 0 < rv X (F M) ∧
  ∀ h : ℂˣ, ‖(h : ℂ)‖ = X → ‖vl h (F M)‖ ≤ C * rv X (F M)
def Inv (F : W n → O) : Prop := IsRadiallyDominated F ∧ (∃ l l' : O, mass l = n ∧ mass l' = n ∧
  OperatorAnnihilates (∑ q, tau (er q) - cst l) F ∧ OperatorAnnihilates (∑ q, tau (-er q) - cst l') F) ∧ ∀ r, ∃ P : O[X], P ≠ 0 ∧ OperatorAnnihilates (pol P (er r)) F
def exO (m : ℕ) (c : ShiftOperatorAlgebra n) : ShiftOperatorAlgebra n := c.coeff.sum fun g x => AddMonoidAlgebra.single g (ex m x)
def red (w : ℤ) (c : ShiftOperatorAlgebra (n + 1)) : ShiftOperatorAlgebra n := c.coeff.sum fun g x => AddMonoidAlgebra.single (Fin.tail g) (x * yy (w * g 0))
def auxEvaluation (m : ℕ) (a : W n) (c : ShiftOperatorAlgebra n) : O := c.coeff.sum fun g x => ex m x * yy (∑ i, g i * a i)
end
def pp (m : ℕ) (T : Multiset ℤ) : O[X] := (T.map fun w => X ^ m - C (yy w)).prod
def OperatorRules : Prop := ∀ (n : ℕ) (F : W n → O), (∀ (c c' : ShiftOperatorAlgebra n) M, op (c + c') F M = op c F M + op c' F M) ∧
  (∀ (c c' : ShiftOperatorAlgebra n) M, op (c - c') F M = op c F M - op c' F M) ∧ (∀ (c c' : ShiftOperatorAlgebra n) M, op (c * c') F M = op c (op c' F) M) ∧
  (∀ g a M, op (AddMonoidAlgebra.single g a) F M = a * F (M + g)) ∧ (∀ g M, op (tau g) F M = F (M + g)) ∧
  (∀ a M, op (cst a) F M = a * F M) ∧ (∀ M, op 0 F M = 0) ∧
  (∀ P g M, op (pol P g) F M = P.sum fun i a => a * F (M + i • g)) ∧
  (∀ c c' : ShiftOperatorAlgebra n, OperatorAnnihilates c F → OperatorAnnihilates (c' * c) F) ∧ (∀ c c' : ShiftOperatorAlgebra n, OperatorAnnihilates c F → OperatorAnnihilates c (op c' F)) ∧
  (∀ (a : O) c, a ≠ 0 → OperatorAnnihilates (cst a * c) F → OperatorAnnihilates c F) ∧ (∀ g c, OperatorAnnihilates (tau g * c) F → OperatorAnnihilates c F) ∧
  (∀ c (G : W n → O), (∀ᶠ M in deep n, F M = G M) → ∀ᶠ M in deep n, op c F M = op c G M) ∧
  ∀ m c M, op (exO m c) (fun M => ex m (F M)) M = ex m (op c F M)
def MonomialValueRules : Prop := (∀ a b, yy (a + b) = yy a * yy b) ∧ yy 0 = 1 ∧ (∀ (m : ℕ) a, ex m (yy a) = yy (m * a)) ∧
  (∀ m, 0 < m → Function.Injective (ex m)) ∧ (∀ m m' f, ex m (ex m' f) = ex (m * m') f) ∧
  (∀ m f h, vl h (ex m f) = vl (h ^ m) f) ∧ (∀ m f X, 0 < X → rv X (ex m f) = rv (X ^ m) f) ∧ (∀ m f, mass (ex m f) = mass f) ∧
  (∀ h a, vl h (yy a) = (h : ℂ) ^ a) ∧ (∀ (X : ℝ) (h : ℂˣ) f, (h : ℂ) = X → vl h f = rv X f) ∧
  (∀ X : ℝ, 0 < X → ∃ ρ : O →+* ℝ, ∀ f, ρ f = rv X f) ∧ (∀ X a, rv X (yy a) = X ^ a) ∧
  (∀ f, Tendsto (fun X => rv X f) (𝓝 1) (𝓝 (mass f))) ∧
  (∀ (X : ℝ) f, 0 < X → HasNonnegCoeffs f → (f ≠ 0 → 0 < rv X f) ∧ 0 ≤ rv X f ∧ ∀ h : ℂˣ, ‖(h : ℂ)‖ = X → ‖vl h f‖ ≤ rv X f) ∧
  (∀ (X : ℝ) f, 0 < X → (∀ h : ℂˣ, ‖(h : ℂ)‖ = X → vl h f = 0) → f = 0) ∧
  (∀ (X : ℝ) f, 0 < X → ∃ K, ∀ h : ℂˣ, ‖(h : ℂ)‖ = X → ‖vl h f‖ ≤ K) ∧
  ∀ P : O[X], P ≠ 0 → ∃ τ : ℕ, ∀ a : ℕ → O, Kills P a → ∃ τ' : ℕ, ∀ (j : ℕ) (X K : ℝ), 1 ≤ X →
    (∀ h : ℂˣ, ‖(h : ℂ)‖ = X → ‖vl h (a j)‖ ≤ K) → ∀ t : T 1, ‖ev t (a j)‖ ≤ X ^ (τ * j + τ') * K
def NearHarmonicBound : Prop := ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ (F : W n → ℝ) (a b : ℝ), a ≤ n + d → b ≤ n + d →
  (∀ᶠ M in deep n, 0 < F M ∧ ∑ r, F (M + er r) = a * F M ∧ ∑ r, F (M - er r) = b * F M) →
  ∀ r, ∀ᶠ M in deep n, F (M + er r) ≤ (1 + ε) * F M
def Slow (μ : O[X]) : Prop := ∀ ε : ℝ, 0 < ε → ∃ (a : ℕ → O) (C : ℝ), Kills μ a ∧ a 0 ≠ 0 ∧
  ∀ j t, ‖ev t (a j)‖ ≤ C * (1 + ε) ^ j
def Br : Prop := OperatorRules → MonomialValueRules → NearHarmonicBound → ∀ (n : ℕ) (F : W (n + 1) → O), Inv F → ∀ H μ : O[X], μ ≠ 0 →
  OperatorAnnihilates (pol (μ * H) (er 0)) F → ¬ OperatorAnnihilates (pol H (er 0)) F → Slow μ
def PolynomialFactorCriterion : Prop := IntegralityBranchBound → UnitDiscRootsMonomialPower → ∀ P : O[X], P.coeff 0 ≠ 0 →
  (∀ (μ H : O[X]) (s : O), s ≠ 0 → μ * H = C s * P → 0 < μ.natDegree → Slow μ) →
  ∃ (m : ℕ) (T : Multiset ℤ) (s : O) (H : O[X]), 0 < m ∧ s ≠ 0 ∧ C s * pp m T = P * H
def Root : Prop := ∀ (n : ℕ) (F : W (n + 1) → O), Inv F → ∃ (m : ℕ) (T : Multiset ℤ), 0 < m ∧ OperatorAnnihilates (pol (pp m T) (er 0)) F
def RootOf : Prop := OperatorRules → MonomialValueRules → NearHarmonicBound → IntegralityBranchBound → UnitDiscRootsMonomialPower → Br → PolynomialFactorCriterion → Root
def Pos : Prop := OperatorRules → MonomialValueRules → ∀ (n : ℕ) (F : W (n + 1) → O) (m : ℕ) (T : Multiset ℤ), Inv F → 0 < m →
  OperatorAnnihilates (pol (pp m T) (er 0)) F → ∃ G, Inv G ∧ OperatorAnnihilates (pol (pp 1 T) (er 0)) G ∧ ∀ c, OperatorAnnihilates c F → OperatorAnnihilates (exO m c) G
def Lim : Prop := ∀ (μ : Multiset ℂ) (e : ℕ) (a : ℕ → ℂ) (b : ℂ), (∀ x ∈ μ, ‖x‖ < 1) →
  (∀ᶠ j in atTop, (((μ.map fun x => X - C x).prod * (X - 1) ^ e : ℂ[X]).sum fun i c => c * a (j + i)) = b) →
  Tendsto (fun j => a j / (j.choose e : ℂ)) atTop (𝓝 (b / (μ.map fun x => 1 - x).prod))
def TopA : Prop := ∀ (T : Multiset ℤ) (w : ℤ) (X C : ℝ), (∀ x ∈ T, x ≤ w) → 1 < X → ∃ C' : ℝ, ∀ (g : ℤ → O) (f : O),
  (∀ᶠ j in atTop, 0 ≤ rv X (g j) ∧ ∀ h : ℂˣ, ‖(h : ℂ)‖ = X → ‖vl h (g j)‖ ≤ C * rv X (g j)) →
  (∀ᶠ j in atTop, ((pp 1 T).sum fun i a => a * g (j + i)) = yy (w * j) * f) →
  0 ≤ rv X f ∧ ∀ h : ℂˣ, ‖(h : ℂ)‖ = X → ‖vl h f‖ ≤ C' * rv X f
def TopAOf : Prop := MonomialValueRules → Lim → TopA
def Top : Prop := OperatorRules → MonomialValueRules → TopA → ∀ (n : ℕ) (G : W (n + 1) → O) (T : Multiset ℤ), Inv G → OperatorAnnihilates (pol (pp 1 T) (er 0)) G →
  ∃ (w : ℤ) (F : W n → O), Inv F ∧ ∀ c, OperatorAnnihilates c G → OperatorAnnihilates (red w c) F
def Ind : Prop := ∀ (n : ℕ) (F : W n → O), Inv F → ∃ (m : ℕ) (a : W n), 0 < m ∧ ∀ c, OperatorAnnihilates c F → auxEvaluation m a c = 0
def IndOf : Prop := OperatorRules → MonomialValueRules → TopA → Root → Pos → Top → Ind
def Fib : Prop := OperatorRules → ForAllBasedRingData fun n R _ _ D => ∀ (g : Gal D n) (φ : R →+* O), (∀ ρ, φ (D.b ρ) ≠ 0) →
  ∀ r, ∃ P : O[X], P ≠ 0 ∧ OperatorAnnihilates (pol P (er r)) fun M => φ (D.b (g.v M))
def FibreInductionReduction : Prop := OperatorRules → MonomialValueRules → Fib → Ind → A1
end SchurFunctorLifts.FibreRecurrence₂
end
end
section
open Filter Topology Polynomial Asymptotics
open scoped Classical
noncomputable section
namespace SchurFunctorLifts.FibreRecurrence₂.LinearProductBounds

def L {A : Type} [CommRing A] (P : A[X]) (a : ℕ → A) (j : ℕ) : A := P.sum fun i c => c * a (j + i)

section
variable {A B : Type} [CommRing A] [CommRing B]

theorem L_add (P Q : A[X]) (a : ℕ → A) (j : ℕ) : L (P + Q) a j = L P a j + L Q a j := by
  unfold L
  exact Polynomial.sum_add_index _ _ _ (by simp) (by intros; ring)

theorem L_monomial (n : ℕ) (c : A) (a : ℕ → A) (j : ℕ) : L (monomial n c) a j = c * a (j + n) := by
  unfold L
  exact Polynomial.sum_monomial_index _ _ (by simp)

theorem L_mono_mul (n : ℕ) (c : A) (Q : A[X]) (a : ℕ → A) (j : ℕ) :
    L (monomial n c * Q) a j = c * L Q a (j + n) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, L_add, L_add, hp, hq, mul_add]
  | monomial m d =>
    rw [monomial_mul_monomial, L_monomial, L_monomial, add_assoc, mul_assoc]

theorem L_mul (P Q : A[X]) (a : ℕ → A) (j : ℕ) : L (P * Q) a j = L P (L Q a) j := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [add_mul, L_add, L_add, hp, hq]
  | monomial m d => rw [L_mono_mul, L_monomial]

theorem L_one (a : ℕ → A) (j : ℕ) : L (1 : A[X]) a j = a j := by
  have : (1 : A[X]) = monomial 0 1 := by simp
  rw [this, L_monomial]; simp

theorem L_X_sub (x : A) (a : ℕ → A) (j : ℕ) : L (X - C x) a j = a (j + 1) - x * a j := by
  have : (X - C x : A[X]) = monomial 1 1 + monomial 0 (-x) := by
    simp [sub_eq_add_neg, monomial_zero_left, monomial_one_one_eq_X]
  rw [this, L_add, L_monomial, L_monomial]; simp; ring

theorem L_map (φ : A →+* B) (P : A[X]) (a : ℕ → A) (j : ℕ) :
    L (P.map φ) (fun j => φ (a j)) j = φ (L P a j) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add, L_add, L_add, hp, hq, map_add]
  | monomial m d => rw [map_monomial, L_monomial, L_monomial, map_mul]
end

theorem contr {q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1) {v η : ℕ → ℝ} (hv0 : ∀ j, 0 ≤ v j)
    (hv : ∀ᶠ j in atTop, v (j + 1) ≤ q * v j + η j) (hη : Tendsto η atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1q : 0 < 1 - q := by linarith
  set δ := ε * (1 - q) / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hsmall : ∀ᶠ j in atTop, η j < δ := hη.eventually (gt_mem_nhds hδ0)
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hv.and hsmall)
  have key : ∀ k, v (J + k) ≤ q ^ k * v J + δ / (1 - q) := by
    intro k
    induction k with
    | zero => simp; positivity
    | succ k ih =>
      have h2 := hJ (J + k) (by omega)
      have h3 : δ / (1 - q) = q * (δ / (1 - q)) + δ := by field_simp; ring
      calc v (J + (k + 1)) ≤ q * v (J + k) + η (J + k) := h2.1
        _ ≤ q * (q ^ k * v J + δ / (1 - q)) + δ := by
            have := mul_le_mul_of_nonneg_left ih hq0
            linarith [h2.2]
        _ = q ^ (k + 1) * v J + (q * (δ / (1 - q)) + δ) := by ring
        _ = _ := by rw [← h3]
  have hpow : Tendsto (fun k => q ^ k * v J) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).mul_const (v J)
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hpow.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨J + K, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = J + k := ⟨n - J, by omega⟩
  have h4 := key k
  have h5 := hK k (by omega)
  have h6 : δ / (1 - q) = ε / 2 := by rw [hδ]; field_simp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hv0 _)]
  linarith

theorem choose_ratio (e : ℕ) :
    Tendsto (fun j : ℕ => (j.choose e : ℂ) / ((j + 1).choose e : ℂ)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun j : ℕ => 1 - (e : ℂ) * (1 / ((j : ℂ) + 1))) atTop (𝓝 (1 - (e : ℂ) * 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat))
  simp only [mul_zero, sub_zero] at h0
  refine h0.congr' ?_
  filter_upwards [eventually_ge_atTop e] with j hj
  have h1 := Nat.choose_mul_succ_eq j e
  have h2 : (j.choose e : ℂ) * ((j : ℂ) + 1) = ((j + 1).choose e : ℂ) * ((j : ℂ) + 1 - e) := by
    have := congrArg (Nat.cast : ℕ → ℂ) h1
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at this
    simpa using this
  have h3 : ((j + 1).choose e : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have h4 : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  field_simp
  linear_combination -h2

theorem tendsto_div_choose_of_recurrence (x : ℂ) (hx : ‖x‖ < 1) (e : ℕ) (a u : ℕ → ℂ) (B : ℂ)
    (hrec : ∀ j, a (j + 1) - x * a j = u j)
    (hu : Tendsto (fun j => u j / (j.choose e : ℂ)) atTop (𝓝 B)) :
    Tendsto (fun j => a j / (j.choose e : ℂ)) atTop (𝓝 (B / (1 - x))) := by
  have h1x : (1 - x) ≠ 0 := by
    intro h
    have : x = 1 := by linear_combination -h
    rw [this] at hx; simp at hx
  set D := B / (1 - x) with hD
  set ρ : ℕ → ℂ := fun j => (j.choose e : ℂ) / ((j + 1).choose e : ℂ) with hρ
  set t : ℕ → ℂ := fun j => u j / (j.choose e : ℂ) with ht
  set s : ℕ → ℂ := fun j => a j / (j.choose e : ℂ) - D with hs
  set η : ℕ → ℂ := fun j => ρ j * (x * D + t j) - D with hη
  have hρ1 : Tendsto ρ atTop (𝓝 1) := choose_ratio e
  have hη0 : Tendsto η atTop (𝓝 0) := by
    have : Tendsto η atTop (𝓝 (1 * (x * D + B) - D)) :=
      (hρ1.mul (tendsto_const_nhds.add hu)).sub tendsto_const_nhds
    have h2 : 1 * (x * D + B) - D = 0 := by
      rw [hD]; field_simp; ring
    rwa [h2] at this
  have hρn : ∀ j, ‖ρ j‖ ≤ 1 := by
    intro j
    simp only [hρ, norm_div, Complex.norm_natCast]
    exact div_le_one_of_le₀ (by exact_mod_cast Nat.choose_le_choose e (Nat.le_succ j)) (by positivity)
  have hstep : ∀ᶠ j in atTop, ‖s (j + 1)‖ ≤ ‖x‖ * ‖s j‖ + ‖η j‖ := by
    filter_upwards [eventually_ge_atTop e] with j hj
    have hc : (j.choose e : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
    have hc1 : ((j + 1).choose e : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
    have h3 : s (j + 1) = ρ j * x * s j + η j := by
      simp only [hs, hη, hρ, ht]
      rw [← hrec j]
      field_simp
      ring
    rw [h3]
    refine (norm_add_le _ _).trans ?_
    gcongr
    rw [norm_mul, norm_mul]
    calc ‖ρ j‖ * ‖x‖ * ‖s j‖ ≤ 1 * ‖x‖ * ‖s j‖ := by gcongr; exact hρn j
      _ = _ := by ring
  have hs0 : Tendsto (fun j => ‖s j‖) atTop (𝓝 0) :=
    contr (norm_nonneg x) hx (fun _ => norm_nonneg _) hstep (tendsto_zero_iff_norm_tendsto_zero.1 hη0)
  have := (tendsto_zero_iff_norm_tendsto_zero.2 hs0).add_const D
  simpa [hs] using this

theorem sum_choose (e n : ℕ) : ∑ i ∈ Finset.range n, i.choose e = n.choose (e + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ]; ring

theorem choose_grow (e n : ℕ) (hn : e ≤ n) : n ≤ n.choose (e + 1) + e := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have := Nat.choose_pos hn
    rw [Nat.choose_succ_succ']
    omega

theorem choose_top (e : ℕ) : Tendsto (fun n : ℕ => (n.choose (e + 1) : ℝ)) atTop atTop := by
  have h0 : Tendsto (fun n : ℕ => (n : ℝ) + (-(e : ℝ))) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono' _ ?_ h0
  filter_upwards [eventually_ge_atTop e] with n hn
  have : (n : ℝ) ≤ (n.choose (e + 1) : ℝ) + e := by exact_mod_cast choose_grow e n hn
  linarith

theorem stolz (e : ℕ) (a : ℕ → ℂ) (b : ℂ)
    (h : Tendsto (fun j => (a (j + 1) - a j) / (j.choose e : ℂ)) atTop (𝓝 b)) :
    Tendsto (fun j => a j / (j.choose (e + 1) : ℂ)) atTop (𝓝 b) := by
  set f : ℕ → ℂ := fun i => (a (i + 1) - a i) - b * (i.choose e : ℂ) with hf
  set g : ℕ → ℝ := fun i => (i.choose e : ℝ) with hg
  have hlo : f =o[atTop] g := by
    rw [isLittleO_iff]
    intro c hc
    filter_upwards [Metric.tendsto_nhds.1 h c hc, eventually_ge_atTop e] with j h1 h2
    rw [dist_eq_norm] at h1
    have hc0 : (j.choose e : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h2).ne'
    have h3 : f j = ((a (j + 1) - a j) / (j.choose e : ℂ) - b) * (j.choose e : ℂ) := by
      simp only [hf]; field_simp
    rw [h3, norm_mul, Complex.norm_natCast]
    simp only [hg, Real.norm_natCast]
    gcongr
  have hsum : ∀ n, ∑ i ∈ Finset.range n, g i = (n.choose (e + 1) : ℝ) := by
    intro n
    simp only [hg]
    exact_mod_cast sum_choose e n
  have hs := hlo.sum_range (fun i => by simp [hg]) (by simpa only [hsum] using choose_top e)
  simp only [hsum] at hs
  have hsf : ∀ n, ∑ i ∈ Finset.range n, f i = a n - a 0 - b * (n.choose (e + 1) : ℂ) := by
    intro n
    simp only [hf]
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub, ← Finset.mul_sum]
    have : ∑ i ∈ Finset.range n, (i.choose e : ℂ) = (n.choose (e + 1) : ℂ) := by
      exact_mod_cast sum_choose e n
    rw [this]
  have h1 : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, f i) / (n.choose (e + 1) : ℂ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have := hs.norm_left.tendsto_div_nhds_zero
    refine this.congr fun n => ?_
    rw [norm_div, Complex.norm_natCast]
  have h2 : Tendsto (fun n : ℕ => a 0 / (n.choose (e + 1) : ℂ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have := (choose_top e).const_div_atTop ‖a 0‖
    refine this.congr fun n => ?_
    rw [norm_div, Complex.norm_natCast]
  have h3 := (h1.add h2).add_const b
  rw [zero_add, zero_add] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop (e + 1)] with n hn
  have hc0 : (n.choose (e + 1) : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
  rw [hsf]
  field_simp
  ring

theorem tendsto_div_choose_of_finiteDifference (e : ℕ) : ∀ (a : ℕ → ℂ) (b : ℂ), (∀ᶠ j in atTop, L ((X - 1 : ℂ[X]) ^ e) a j = b) →
    Tendsto (fun j => a j / (j.choose e : ℂ)) atTop (𝓝 b) := by
  induction e with
  | zero =>
    intro a b h
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h] with j hj
    rw [pow_zero, L_one] at hj
    simp [hj]
  | succ e ih =>
    intro a b h
    refine stolz e a b (ih (fun j => a (j + 1) - a j) b ?_)
    filter_upwards [h] with j hj
    rw [pow_succ, L_mul] at hj
    have : L (X - 1 : ℂ[X]) a = fun j => a (j + 1) - a j := by
      funext i
      have := L_X_sub (1 : ℂ) a i
      simpa using this
    rwa [this] at hj

theorem L_step (Q R : ℂ[X]) (x : ℂ) (a : ℕ → ℂ) (j : ℕ) :
    L ((X - C x) * Q * R) a j = L (Q * R) (fun j => a (j + 1) - x * a j) j := by
  have hL : L (X - C x : ℂ[X]) a = fun j => a (j + 1) - x * a j := by
    funext i; exact L_X_sub x a i
  rw [← hL, ← L_mul, show (X - C x) * Q * R = Q * R * (X - C x) by ring]

end SchurFunctorLifts.FibreRecurrence₂.LinearProductBounds

namespace SchurFunctorLifts.FibreRecurrence₂
open LinearProductBounds

theorem lim : Lim := by
  intro μ e a b hμ h
  induction μ using Multiset.induction_on generalizing a b with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, one_mul, div_one] at h ⊢
    exact tendsto_div_choose_of_finiteDifference e a b h
  | cons x s ih =>
    have hx : ‖x‖ < 1 := hμ x (Multiset.mem_cons_self x s)
    have h1 := ih (fun j => a (j + 1) - x * a j) b (fun y hy => hμ y (Multiset.mem_cons_of_mem hy)) ?_
    · have h2 := tendsto_div_choose_of_recurrence x hx e a _ _ (fun _ => rfl) h1
      have h3 : b / ((s.map fun x => 1 - x).prod) / (1 - x) =
          b / ((x ::ₘ s).map fun x => 1 - x).prod := by
        rw [Multiset.map_cons, Multiset.prod_cons, mul_comm, div_div]
      rwa [h3] at h2
    · filter_upwards [h] with j hj
      rw [Multiset.map_cons, Multiset.prod_cons] at hj
      have h5 : L ((X - C x) * (s.map fun x => (X - C x : ℂ[X])).prod * (X - 1) ^ e) a j = b := hj
      rw [L_step] at h5
      exact h5

end SchurFunctorLifts.FibreRecurrence₂
end
end
section
open Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace SchurFunctorLifts.FibreRecurrence₂.LinearProductBounds

theorem L_scale (κ : ℂ) (hκ : κ ≠ 0) (y : ℤ → ℂ) (G : ℕ → ℂ) (T : Multiset ℤ) :
    ∀ j, L ((T.map fun x => (X - C (y x / κ) : ℂ[X])).prod) (fun j => (κ ^ j)⁻¹ * G j) j =
      (κ ^ (j + Multiset.card T))⁻¹ * L ((T.map fun x => (X - C (y x) : ℂ[X])).prod) G j := by
  induction T using Multiset.induction_on with
  | empty => intro j; simp [L_one]
  | cons x s ih =>
    intro j
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    rw [L_mul, L_mul, L_X_sub, L_X_sub, ih, ih]
    have : κ ^ (j + 1 + Multiset.card s) = κ ^ (j + Multiset.card s) * κ := by ring
    rw [this, show j + (Multiset.card s + 1) = j + Multiset.card s + 1 by ring, pow_succ]
    have h2 : κ ^ (j + Multiset.card s) ≠ 0 := pow_ne_zero _ hκ
    field_simp

theorem map_unitEval_linearFactorProd (hE : MonomialValueRules) (h : ℂˣ) (T : Multiset ℤ) :
    (pp 1 T).map (vl h) = (T.map fun x => (X - C ((h : ℂ) ^ x) : ℂ[X])).prod := by
  obtain ⟨-, -, -, -, -, -, -, -, hvy, -⟩ := hE
  unfold pp
  rw [Polynomial.map_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun x _ => ?_
  simp [hvy]

theorem poly_split (h : ℂˣ) (w : ℤ) (T : Multiset ℤ) :
    (T.map fun x => (X - C ((h : ℂ) ^ x / (h : ℂ) ^ w) : ℂ[X])).prod =
      ((((T.filter (· ≠ w)).map fun x => (h : ℂ) ^ (x - w)).map fun x => (X - C x : ℂ[X])).prod) *
        (X - 1) ^ T.count w := by
  have hh : (h : ℂ) ≠ 0 := h.ne_zero
  conv_lhs => rw [← Multiset.filter_add_not (· = w) T]
  rw [Multiset.map_add, Multiset.prod_add, mul_comm, Multiset.filter_eq', Multiset.map_replicate,
    Multiset.prod_replicate, Multiset.map_map]
  have h1 : (h : ℂ) ^ w / (h : ℂ) ^ w = 1 := div_self (zpow_ne_zero _ hh)
  rw [h1, C_1]
  congr 2
  refine Multiset.map_congr rfl fun x _ => ?_
  simp only [Function.comp]
  rw [zpow_sub₀ hh]

theorem recur (hE : MonomialValueRules) (hL : Lim) (T : Multiset ℤ) (w : ℤ) (h : ℂˣ) (hh : 1 < ‖(h : ℂ)‖)
    (hT : ∀ x ∈ T, x ≤ w) (g : ℤ → O) (f : O)
    (hrec : ∀ᶠ j : ℤ in atTop, ((pp 1 T).sum fun i a => a * g (j + i)) = yy (w * j) * f) :
    Tendsto (fun j : ℕ => ((((h : ℂ) ^ w) ^ j)⁻¹ * vl h (g j)) / (j.choose (T.count w) : ℂ)) atTop
      (𝓝 (((((h : ℂ) ^ w) ^ Multiset.card T)⁻¹ * vl h f) /
        ((T.filter (· ≠ w)).map fun x => 1 - (h : ℂ) ^ (x - w)).prod)) := by
  have hh0 : (h : ℂ) ≠ 0 := h.ne_zero
  have hκ : (h : ℂ) ^ w ≠ 0 := zpow_ne_zero _ hh0
  have hvy : ∀ a, vl h (yy a) = (h : ℂ) ^ a := hE.2.2.2.2.2.2.2.2.1 h
  have key := hL ((T.filter (· ≠ w)).map fun x => (h : ℂ) ^ (x - w)) (T.count w)
    (fun j => (((h : ℂ) ^ w) ^ j)⁻¹ * vl h (g j)) (((((h : ℂ) ^ w) ^ Multiset.card T)⁻¹ * vl h f)) ?_ ?_
  · rw [Multiset.map_map] at key
    exact key
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    obtain ⟨hy1, hy2⟩ := Multiset.mem_filter.1 hy
    have hlt : y - w < 0 := by
      have := hT y hy1
      omega
    rw [norm_zpow]
    exact zpow_lt_one_of_neg₀ hh hlt
  · have hn : ∀ᶠ j : ℕ in atTop, ((pp 1 T).sum fun i a => a * g ((j : ℤ) + i)) = yy (w * j) * f :=
      tendsto_natCast_atTop_atTop.eventually hrec
    filter_upwards [hn] with j hj
    have hg : L ((T.map fun x => (X - C ((h : ℂ) ^ x / (h : ℂ) ^ w) : ℂ[X])).prod)
        (fun j => (((h : ℂ) ^ w) ^ j)⁻¹ * vl h (g j)) j =
        (((h : ℂ) ^ w) ^ Multiset.card T)⁻¹ * vl h f := ?_
    · rw [poly_split] at hg
      exact hg
    rw [L_scale _ hκ (fun x => (h : ℂ) ^ x) (fun j => vl h (g j)) T j, ← map_unitEval_linearFactorProd hE,
      L_map (vl h) (pp 1 T) (fun j : ℕ => g j) j]
    have h3 : L (pp 1 T) (fun j : ℕ => g j) j = yy (w * j) * f := by
      rw [← hj]
      unfold L
      simp only [Nat.cast_add]
    rw [h3, map_mul, hvy, zpow_mul, zpow_natCast, pow_add]
    have h4 : ((h : ℂ) ^ w) ^ j ≠ 0 := pow_ne_zero _ hκ
    have h5 : ((h : ℂ) ^ w) ^ Multiset.card T ≠ 0 := pow_ne_zero _ hκ
    field_simp

theorem prod_bd (S : Multiset ℤ) (F : ℤ → ℂ) (hF : ∀ x ∈ S, ‖F x‖ ≤ 2 ∧ F x ≠ 0) :
    ‖(S.map F).prod‖ ≤ 2 ^ Multiset.card S ∧ (S.map F).prod ≠ 0 := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    obtain ⟨h1, h2⟩ := ih fun y hy => hF y (Multiset.mem_cons_of_mem hy)
    obtain ⟨h3, h4⟩ := hF x (Multiset.mem_cons_self x s)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, norm_mul]
    refine ⟨?_, mul_ne_zero h4 h2⟩
    rw [pow_succ, mul_comm]
    gcongr

theorem prod_pos' (S : Multiset ℤ) (F : ℤ → ℝ) (hF : ∀ x ∈ S, 0 < F x) : 0 < (S.map F).prod := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact mul_pos (hF x (Multiset.mem_cons_self x s)) (ih fun y hy => hF y (Multiset.mem_cons_of_mem hy))

end SchurFunctorLifts.FibreRecurrence₂.LinearProductBounds
end
end
section
open Filter Topology
open scoped Classical
noncomputable section
namespace SchurFunctorLifts.FibreRecurrence₂
open LinearProductBounds

theorem topAOf : TopAOf := by
  intro hE hL T w X C hT hX
  have hX0 : 0 < X := by linarith
  set S := T.filter (· ≠ w) with hS
  set B : ℝ := (S.map fun x => 1 - X ^ (x - w)).prod with hB
  have hlt : ∀ x ∈ S, x - w < 0 := by
    intro x hx
    obtain ⟨h1, h2⟩ := Multiset.mem_filter.1 hx
    have := hT x h1
    omega
  have hB0 : 0 < B := prod_pos' S _ fun x hx => by
    have := zpow_lt_one_of_neg₀ hX (hlt x hx)
    linarith
  refine ⟨|C| * 2 ^ Multiset.card S / B, fun g f hg hrec => ?_⟩
  have hreal : ∀ (X : ℝ) (h : ℂˣ) f, (h : ℂ) = X → vl h f = rv X f := hE.2.2.2.2.2.2.2.2.2.1
  set e := T.count w with he
  set n := Multiset.card T with hn
  obtain ⟨hat, hhat⟩ : ∃ u : ℂˣ, (u : ℂ) = X :=
    ⟨Units.mk0 (X : ℂ) (by exact_mod_cast hX0.ne'), rfl⟩
  have hnX : ‖(hat : ℂ)‖ = X := by
    rw [hhat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hX0]
  have tX := recur hE hL T w hat (by rw [hnX]; exact hX) hT g f hrec
  set A : ℕ → ℝ := fun j => (((X ^ w) ^ j)⁻¹ * rv X (g j)) / (j.choose e : ℝ) with hA
  set Lm : ℝ := (((X ^ w) ^ n)⁻¹ * rv X f) / B with hLm
  have hBc : ((S.map fun x => 1 - (hat : ℂ) ^ (x - w)).prod) = (B : ℂ) := by
    have h1 := map_multiset_prod Complex.ofRealHom (S.map fun x => 1 - X ^ (x - w))
    simp only [Complex.ofRealHom_eq_coe, Multiset.map_map] at h1
    rw [hB, h1]
    congr 1
    refine Multiset.map_congr rfl fun x _ => ?_
    simp [hhat]
  have tA : Tendsto A atTop (𝓝 Lm) := by
    have tC : Tendsto (fun j => ((A j : ℝ) : ℂ)) atTop (𝓝 (Lm : ℂ)) := by
      have h2 : (Lm : ℂ) = ((((hat : ℂ) ^ w) ^ n)⁻¹ * vl hat f) /
          ((S.map fun x => 1 - (hat : ℂ) ^ (x - w)).prod) := by
        rw [hBc, hreal X hat _ hhat, hhat, hLm]
        push_cast
        rfl
      rw [h2]
      refine tX.congr fun j => ?_
      rw [hreal X hat _ hhat, hhat, hA]
      push_cast
      rfl
    have := (Complex.continuous_re.tendsto _).comp tC
    simpa [Function.comp_def] using this
  have hgN : ∀ᶠ j : ℕ in atTop, 0 ≤ rv X (g j) ∧ ∀ h : ℂˣ, ‖(h : ℂ)‖ = X → ‖vl h (g j)‖ ≤ C * rv X (g j) :=
    tendsto_natCast_atTop_atTop.eventually hg
  have hXw : 0 < X ^ w := zpow_pos hX0 w
  have hc : 0 < (X ^ w) ^ n := pow_pos hXw n
  have hLm0 : 0 ≤ Lm := ge_of_tendsto tA (hgN.mono fun j hj => by
    have := hj.1
    simp only [hA]
    positivity)
  have hrv : 0 ≤ rv X f := by
    have h1 : rv X f = Lm * B * (X ^ w) ^ n := by
      rw [hLm]; field_simp
    rw [h1]
    positivity
  refine ⟨hrv, fun h hh => ?_⟩
  have hh1 : 1 < ‖(h : ℂ)‖ := by rw [hh]; exact hX
  have th := (recur hE hL T w h hh1 hT g f hrec).norm
  rw [← hS, ← he, ← hn] at th
  have hle := le_of_tendsto_of_tendsto th (tA.const_mul |C|) (hgN.mono fun j hj => by
    have h1 : ‖vl h (g j)‖ ≤ |C| * rv X (g j) :=
      (hj.2 h hh).trans (mul_le_mul_of_nonneg_right (le_abs_self C) hj.1)
    beta_reduce
    rw [norm_div, norm_mul, norm_inv, norm_pow, norm_zpow, hh, Complex.norm_natCast]
    have h2 : |C| * A j = ((X ^ w) ^ j)⁻¹ * (|C| * rv X (g j)) / (j.choose e : ℝ) := by
      simp only [hA]; ring
    rw [h2]
    gcongr)
  obtain ⟨hP1, hP2⟩ := prod_bd S (fun x => 1 - (h : ℂ) ^ (x - w)) (fun x hx => by
    have h3 : ‖(h : ℂ) ^ (x - w)‖ < 1 := by
      rw [norm_zpow, hh]
      exact zpow_lt_one_of_neg₀ hX (hlt x hx)
    refine ⟨?_, fun h0 => ?_⟩
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_one]
      linarith
    · have h4 : (h : ℂ) ^ (x - w) = 1 := by linear_combination -h0
      rw [h4, norm_one] at h3
      exact lt_irrefl _ h3)
  set P := (S.map fun x => 1 - (h : ℂ) ^ (x - w)).prod with hP
  have hPn : 0 < ‖P‖ := norm_pos_iff.2 hP2
  rw [norm_div, norm_mul, norm_inv, norm_pow, norm_zpow, hh, div_le_iff₀ hPn] at hle
  have h5 : ‖vl h f‖ = (X ^ w) ^ n * (((X ^ w) ^ n)⁻¹ * ‖vl h f‖) := by field_simp
  rw [h5]
  calc (X ^ w) ^ n * (((X ^ w) ^ n)⁻¹ * ‖vl h f‖)
      ≤ (X ^ w) ^ n * (|C| * Lm * ‖P‖) := by gcongr
    _ = |C| * ‖P‖ / B * rv X f := by rw [hLm]; field_simp
    _ ≤ |C| * 2 ^ Multiset.card S / B * rv X f := by gcongr

end SchurFunctorLifts.FibreRecurrence₂

end
end
section
open Filter Polynomial
open scoped Classical
noncomputable section
namespace SchurFunctorLifts.FibreRecurrence₂
namespace PolynomialShiftOperators
variable {n : ℕ}

theorem op_zero (F : W n → O) (M : W n) : op (0 : ShiftOperatorAlgebra n) F M = 0 := by simp [op]

theorem op_add (c c' : ShiftOperatorAlgebra n) (F : W n → O) (M : W n) : op (c + c') F M = op c F M + op c' F M := by
  unfold op
  rw [AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (by simp) (by intros; ring)

theorem op_single (g : W n) (a : O) (F : W n → O) (M : W n) :
    op (AddMonoidAlgebra.single g a : ShiftOperatorAlgebra n) F M = a * F (M + g) := by
  unfold op
  rw [AddMonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index (by simp)

def opH (F : W n → O) (M : W n) : ShiftOperatorAlgebra n →+ O := AddMonoidHom.mk' (fun c => op c F M) fun c c' => op_add c c' F M

theorem opH_apply (F : W n → O) (M : W n) (c : ShiftOperatorAlgebra n) : opH F M c = op c F M := rfl

theorem op_sub (c c' : ShiftOperatorAlgebra n) (F : W n → O) (M : W n) : op (c - c') F M = op c F M - op c' F M :=
  map_sub (opH F M) c c'

theorem op_mul (c c' : ShiftOperatorAlgebra n) (F : W n → O) (M : W n) : op (c * c') F M = op c (op c' F) M := by
  induction c using AddMonoidAlgebra.induction_linear generalizing M with
  | zero => simp [op_zero]
  | add f g hf hg => rw [add_mul, op_add, op_add, hf, hg]
  | single g a =>
    rw [op_single]
    induction c' using AddMonoidAlgebra.induction_linear with
    | zero => simp [op_zero]
    | add f h hf hg => rw [mul_add, op_add, hf, hg, op_add, mul_add]
    | single g' a' =>
      rw [AddMonoidAlgebra.single_mul_single, op_single, op_single, add_assoc, mul_assoc]

theorem op_tau (g : W n) (F : W n → O) (M : W n) : op (tau g) F M = F (M + g) := by
  unfold tau; rw [op_single, one_mul]

theorem op_cst (a : O) (F : W n → O) (M : W n) : op (cst a) F M = a * F M := by
  have : (cst a : ShiftOperatorAlgebra n) = AddMonoidAlgebra.single 0 a := rfl
  rw [this, op_single, add_zero]

theorem tau_pow (g : W n) (i : ℕ) : (tau g : ShiftOperatorAlgebra n) ^ i = tau (i • g) := by
  unfold tau; rw [AddMonoidAlgebra.single_pow, one_pow]

theorem op_pol (P : O[X]) (g : W n) (F : W n → O) (M : W n) :
    op (pol P g) F M = P.sum fun i a => a * F (M + i • g) := by
  unfold pol
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, Polynomial.sum_def, ← opH_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [opH_apply, op_mul, op_cst, tau_pow, op_tau]

theorem ev_op (c : ShiftOperatorAlgebra n) {F G : W n → O} (h : ∀ᶠ M in deep n, F M = G M) :
    ∀ᶠ M in deep n, op c F M = op c G M := by
  have h1 : ∀ᶠ M in deep n, ∀ g ∈ c.coeff.support, F (M + g) = G (M + g) :=
    (Filter.eventually_all_finset _).2 fun g _ => deep_shift_ev g h
  refine h1.mono fun M hM => ?_
  exact Finsupp.sum_congr fun g hg => by rw [hM g hg]

theorem kl_mul (c c' : ShiftOperatorAlgebra n) {F : W n → O} (h : OperatorAnnihilates c F) : OperatorAnnihilates (c' * c) F := by
  have h1 : ∀ᶠ M in deep n, op c F M = (fun _ => (0 : O)) M := h
  refine (ev_op c' h1).mono fun M hM => ?_
  rw [op_mul, hM]
  simp [op]

theorem kl_op (c c' : ShiftOperatorAlgebra n) {F : W n → O} (h : OperatorAnnihilates c F) : OperatorAnnihilates c (op c' F) := by
  refine (kl_mul c c' h).mono fun M hM => ?_
  rw [← op_mul, mul_comm]; exact hM

theorem kl_cst (a : O) (c : ShiftOperatorAlgebra n) {F : W n → O} (ha : a ≠ 0) (h : OperatorAnnihilates (cst a * c) F) : OperatorAnnihilates c F := by
  refine h.mono fun M hM => ?_
  rw [op_mul, op_cst] at hM
  exact (mul_eq_zero.1 hM).resolve_left ha

theorem kl_tau (g : W n) (c : ShiftOperatorAlgebra n) {F : W n → O} (h : OperatorAnnihilates (tau g * c) F) : OperatorAnnihilates c F := by
  have h1 : ∀ᶠ M in deep n, op c F (M + g) = 0 := h.mono fun M hM => by
    rw [op_mul, op_tau] at hM; exact hM
  refine (deep_shift_ev (-g) h1).mono fun M hM => ?_
  rwa [neg_add_cancel_right] at hM

theorem expandOperator_map_zero (m : ℕ) : exO m (0 : ShiftOperatorAlgebra n) = 0 := by simp [exO]

theorem expandOperator_map_add (m : ℕ) (c c' : ShiftOperatorAlgebra n) : exO m (c + c') = exO m c + exO m c' := by
  unfold exO
  rw [AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (by simp) (by intro g a b; rw [map_add, AddMonoidAlgebra.single_add])

theorem expandOperator_single_eq (m : ℕ) (g : W n) (a : O) :
    exO m (AddMonoidAlgebra.single g a : ShiftOperatorAlgebra n) = AddMonoidAlgebra.single g (ex m a) := by
  unfold exO
  rw [AddMonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index (by simp)

theorem op_expandOperator (m : ℕ) (c : ShiftOperatorAlgebra n) (F : W n → O) (M : W n) :
    op (exO m c) (fun M => ex m (F M)) M = ex m (op c F M) := by
  induction c using AddMonoidAlgebra.induction_linear with
  | zero => simp [expandOperator_map_zero, op_zero]
  | add f g hf hg => rw [expandOperator_map_add, op_add, op_add, hf, hg, map_add]
  | single g a => rw [expandOperator_single_eq, op_single, op_single, map_mul]

theorem pol_mul (P Q : O[X]) (g : W n) : pol (P * Q) g = pol P g * pol Q g := Polynomial.eval₂_mul _ _

theorem pol_C (s : O) (g : W n) : pol (C s) g = cst s := Polynomial.eval₂_C _ _

theorem pol_X (g : W n) : pol X g = tau g := Polynomial.eval₂_X _ _

end PolynomialShiftOperators
end SchurFunctorLifts.FibreRecurrence₂
end
end
section
open Filter Polynomial
open scoped Classical
noncomputable section
namespace SchurFunctorLifts.FibreRecurrence₂
open PolynomialShiftOperators

theorem op' : OperatorRules := fun _ F =>
  ⟨fun c c' M => op_add c c' F M, fun c c' M => op_sub c c' F M, fun c c' M => op_mul c c' F M,
    fun g a M => op_single g a F M, fun g M => op_tau g F M, fun a M => op_cst a F M, fun M => op_zero F M,
    fun P g M => op_pol P g F M, fun c c' h => kl_mul c c' h, fun c c' h => kl_op c c' h,
    fun a c ha h => kl_cst a c ha h, fun g c h => kl_tau g c h, fun c _ h => ev_op c h,
    fun m c M => op_expandOperator m c F M⟩

theorem rootOf : RootOf := by
  intro hop hev har gb mk br ra n F hF
  have hex : ∃ d, ∃ P : O[X], P ≠ 0 ∧ OperatorAnnihilates (pol P (er 0)) F ∧ P.natDegree = d := by
    obtain ⟨P, h0, hk⟩ := hF.2.2 0
    exact ⟨_, P, h0, hk, rfl⟩
  obtain ⟨P, hP0, hPk, hPd⟩ := Nat.find_spec hex
  have hmin : ∀ Q : O[X], Q ≠ 0 → OperatorAnnihilates (pol Q (er 0)) F → P.natDegree ≤ Q.natDegree := fun Q hQ hk => by
    rw [hPd]; exact Nat.find_min' hex ⟨Q, hQ, hk, rfl⟩
  have hc0 : P.coeff 0 ≠ 0 := by
    intro h0
    obtain ⟨Q, rfl⟩ := Polynomial.X_dvd_iff.2 h0
    have hQ : Q ≠ 0 := right_ne_zero_of_mul hP0
    have hk : OperatorAnnihilates (pol Q (er 0)) F := by
      refine kl_tau (er 0) _ ?_
      rw [← pol_X, ← pol_mul]; exact hPk
    have h1 := hmin Q hQ hk
    rw [natDegree_X_mul hQ] at h1
    omega
  have hslow : ∀ (μ H : O[X]) (s : O), s ≠ 0 → μ * H = C s * P → 0 < μ.natDegree → Slow μ := by
    intro μ H s hs he hd
    have hμ : μ ≠ 0 := by rintro rfl; simp at hd
    have hsP : C s * P ≠ 0 := mul_ne_zero (C_ne_zero.2 hs) hP0
    have hH : H ≠ 0 := by rintro rfl; exact hsP (by rw [← he, mul_zero])
    refine br hop hev har n F hF H μ hμ ?_ ?_
    · rw [he, pol_mul]; exact kl_mul _ _ hPk
    · intro hk
      have h1 := hmin H hH hk
      have h2 : (μ * H).natDegree = μ.natDegree + H.natDegree := natDegree_mul hμ hH
      rw [he, natDegree_C_mul hs] at h2
      omega
  obtain ⟨m, T, s, H, hm, hs, he⟩ := ra gb mk P hc0 hslow
  refine ⟨m, T, hm, kl_cst s _ hs ?_⟩
  rw [← pol_C, ← pol_mul, he, mul_comm, pol_mul]
  exact kl_mul _ _ hPk

end SchurFunctorLifts.FibreRecurrence₂
end
end
section
open Filter
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace FibreRecurrence₂
namespace HarmonicRigidityBound
open SchurFunctorLifts.DeepHarmonicRigidity
variable {n : ℕ}

theorem mult_pos (hn : 0 < n) (F : W n → ℝ) (a b : ℝ)
    (hF : ∀ᶠ M in deep n, 0 < F M ∧ ∑ r, F (M + er r) = a * F M ∧ ∑ r, F (M - er r) = b * F M) :
    0 < a ∧ 0 < b := by
  have hp : ∀ w, ∀ᶠ M in deep n, 0 < F (M + w) := fun w => deep_shift_ev w (hF.mono fun M h => h.1)
  obtain ⟨M, h1, h2, h3⟩ := (hF.and ((eventually_all.2 fun q => hp (er q)).and
    (eventually_all.2 fun q => hp (-er q)))).exists
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have sa : 0 < ∑ r, F (M + er r) := Finset.sum_pos (fun i _ => h2 i) hne
  have sb : 0 < ∑ r, F (M - er r) := Finset.sum_pos (fun i _ => by
    rw [sub_eq_add_neg]; exact h3 i) hne
  rw [h1.2.1] at sa
  rw [h1.2.2] at sb
  exact ⟨(mul_pos_iff_of_pos_right h1.1).1 sa, (mul_pos_iff_of_pos_right h1.1).1 sb⟩

theorem rigid (hn : 0 < n) (r : Fin n) (G : W n → ℝ) (g a b N : ℝ) (hGpos : ∀ w, 0 < G w)
    (hA : ∀ w, ∑ q, G (w + er q) = a * G w) (hB : ∀ w, ∑ q, G (w - er q) = b * G w)
    (hle : ∀ w, G (w + er r) ≤ g * G w) (heq : G (er r) = g * G 0) (haN : a ≤ N) (hbN : b ≤ N) :
    (g - 1) ^ 2 ≤ (N - 1) ^ 2 - ((n : ℝ) - 1) ^ 2 := by
  set D : W n → ℝ := fun w => g * G w - G (w + er r) with hD
  have hD0 : ∀ w, 0 ≤ D w := fun w => by simp only [hD]; linarith [hle w]
  have hDA : ∀ w, ∑ q, D (w + er q) = a * D w := by
    intro w
    simp only [hD]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hA]
    simp_rw [add_right_comm w _ (er r)]
    rw [hA]; ring
  have hDB : ∀ w, ∑ q, D (w - er q) = b * D w := by
    intro w
    simp only [hD]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hB]
    simp_rw [sub_add_eq_add_sub]
    rw [hB]; ring
  have hz : ∀ u, D u = 0 → ∀ q, D (u + er q) = 0 ∧ D (u - er q) = 0 := by
    intro u hu q
    have h1 : ∑ q, D (u + er q) = 0 := by rw [hDA, hu, mul_zero]
    have h2 : ∑ q, D (u - er q) = 0 := by rw [hDB, hu, mul_zero]
    exact ⟨(Finset.sum_eq_zero_iff_of_nonneg fun i _ => hD0 _).1 h1 q (Finset.mem_univ _),
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hD0 _).1 h2 q (Finset.mem_univ _)⟩
  have hall := all_of (fun w => ∀ u, D u = 0 → D (u + w) = 0) (fun u hu => by rwa [add_zero])
    (fun v w hv hw u hu => by rw [← add_assoc]; exact hw _ (hv u hu))
    (fun q => ⟨fun u hu => (hz u hu q).1,
      fun u hu => by rw [← sub_eq_add_neg]; exact (hz u hu q).2⟩)
  have hD00 : D 0 = 0 := by simp only [hD]; rw [zero_add, heq]; ring
  have hexp : ∀ w, G (w + er r) = g * G w := fun w => by
    have := hall w 0 hD00
    simp only [hD, zero_add] at this
    linarith
  have hg : 0 < g := by
    by_contra h
    rw [not_lt] at h
    have h0 := hexp 0
    rw [zero_add] at h0
    nlinarith [hGpos 0, hGpos (er r)]
  have hexp' : ∀ w, G (w - er r) = G w / g := fun w => by
    have := hexp (w - er r)
    rw [sub_add_cancel] at this
    rw [eq_div_iff hg.ne']
    linarith
  have hA' : ∀ w, ∑ q ∈ Finset.univ.erase r, G (w + er q) = (a - g) * G w := fun w => by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ r), hA, hexp]; ring
  have hB' : ∀ w, ∑ q ∈ Finset.univ.erase r, G (w - er q) = (b - 1 / g) * G w := fun w => by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ r), hB, hexp']; ring
  have hab := ab_ge (Finset.univ.erase r) G hGpos (a - g) (b - 1 / g) hA' hB'
  have hc : ((Finset.univ.erase r).card : ℝ) = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one]
  rw [hc] at hab
  have ha0 : 0 ≤ a - g := (mul_nonneg_iff_of_pos_right (hGpos 0)).1
    ((hA' 0).symm ▸ Finset.sum_nonneg fun _ _ => (hGpos _).le)
  have hb0 : 0 ≤ b - 1 / g := (mul_nonneg_iff_of_pos_right (hGpos 0)).1
    ((hB' 0).symm ▸ Finset.sum_nonneg fun _ _ => (hGpos _).le)
  have hgN : g ≤ N := by linarith
  have hN : 0 < N := hg.trans_le hgN
  have hab2 : ((n : ℝ) - 1) ^ 2 ≤ (N - g) * (N - 1 / g) :=
    hab.trans (mul_le_mul (by linarith) (by linarith) hb0 (by linarith))
  have h2 : g * ((n : ℝ) - 1) ^ 2 ≤ (N - g) * (N * g - 1) := by
    calc g * ((n : ℝ) - 1) ^ 2 ≤ g * ((N - g) * (N - 1 / g)) :=
          mul_le_mul_of_nonneg_left hab2 hg.le
      _ = (N - g) * (N * g - g * (1 / g)) := by ring
      _ = _ := by rw [mul_one_div_cancel hg.ne']
  set c := (N - 1) ^ 2 - ((n : ℝ) - 1) ^ 2 with hcd
  have h3 : N * (g - 1) ^ 2 ≤ g * c := by rw [hcd]; nlinarith [h2]
  have hc0 : 0 ≤ c := by
    by_contra h
    rw [not_le] at h
    nlinarith [mul_neg_of_pos_of_neg hg h, mul_nonneg hN.le (sq_nonneg (g - 1))]
  have h4 : N * (g - 1) ^ 2 ≤ N * c := h3.trans (mul_le_mul_of_nonneg_right hgN hc0)
  exact le_of_mul_le_mul_left h4 hN

end HarmonicRigidityBound

theorem har : NearHarmonicBound := by
  intro n hn ε hε
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨min 1 (ε ^ 2 / (4 * (2 * n + 1))), lt_min one_pos (by positivity), ?_⟩
  intro F a b haN hbN hF r
  set d := min 1 (ε ^ 2 / (4 * (2 * (n : ℝ) + 1))) with hd
  have hd0 : 0 < d := lt_min one_pos (by positivity)
  have hd1 : d ≤ 1 := min_le_left _ _
  have hd2 : d * (4 * (2 * (n : ℝ) + 1)) ≤ ε ^ 2 :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  obtain ⟨ha, hb⟩ := HarmonicRigidityBound.mult_pos hn F a b hF
  obtain ⟨G, g, hGpos, hA, hB, hle, heq, hev⟩ := HarmonicRigidityBound.exists_G F a b ha hb hF r
  have hg := HarmonicRigidityBound.rigid hn r G g a b (n + d) hGpos hA hB hle heq haN hbN
  have hc : ((n : ℝ) + d - 1) ^ 2 - ((n : ℝ) - 1) ^ 2 ≤ (ε / 2) ^ 2 := by nlinarith
  have hg2 : g - 1 ≤ ε / 2 := by
    have := abs_le_of_sq_le_sq' (hg.trans hc) (by positivity)
    exact this.2
  exact ((hev (ε / 2) (by positivity)).and hF).mono fun M hM =>
    hM.1.trans (mul_le_mul_of_nonneg_right (by linarith) hM.2.1.le)

end FibreRecurrence₂
end SchurFunctorLifts

end
end
section
open Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace SchurFunctorLifts.FibreRecurrence₂
namespace RayGrowthBound

theorem op_sum (hop : OperatorRules) {n : ℕ} (F : W n → O) {ι : Type} (s : Finset ι) (c : ι → ShiftOperatorAlgebra n) (M : W n) :
    op (∑ q ∈ s, c q) F M = ∑ q ∈ s, op (c q) F M := by
  obtain ⟨hadd, -, -, -, -, -, h0, -⟩ := hop n F
  induction s using Finset.induction_on with
  | empty => simpa using h0 M
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]

theorem rec_of (hop : OperatorRules) {n : ℕ} (F : W n → O) (l : O) (g : Fin n → W n)
    (h : OperatorAnnihilates (∑ q, tau (g q) - cst l) F) : ∀ᶠ M in deep n, ∑ q, F (M + g q) = l * F M := by
  obtain ⟨-, hsub, -, -, htau, hcst, -⟩ := hop n F
  refine Filter.Eventually.mono h fun M hM => ?_
  rw [hsub, op_sum hop, hcst, sub_eq_zero] at hM
  simpa only [htau] using hM

theorem pol_mul {n : ℕ} (P Q : O[X]) (g : W n) : pol (P * Q) g = pol P g * pol Q g := by
  simp only [pol, Polynomial.eval₂_mul]

theorem pick (htend : ∀ f : O, Tendsto (fun x : ℝ => rv x f) (𝓝 1) (𝓝 (mass f : ℝ)))
    (l l' : O) (m : ℕ) (hl : mass l = m) (hl' : mass l' = m) {d δ ε : ℝ} (τ : ℕ) (hd : 0 < d)
    (hδ : δ < ε) : ∃ x : ℝ, 1 < x ∧ rv x l ≤ m + d ∧ rv x l' ≤ m + d ∧ x ^ τ * (1 + δ) ≤ 1 + ε := by
  have h1 := (tendsto_order.1 (htend l)).2 (m + d) (by rw [hl]; simpa using hd)
  have h2 := (tendsto_order.1 (htend l')).2 (m + d) (by rw [hl']; simpa using hd)
  have h3 : Tendsto (fun x : ℝ => x ^ τ * (1 + δ)) (𝓝 1) (𝓝 ((1 : ℝ) ^ τ * (1 + δ))) :=
    ((continuous_pow τ).mul continuous_const).tendsto 1
  have h4 := (tendsto_order.1 h3).2 (1 + ε) (by simpa using hδ)
  have h5 := (h1.and (h2.and h4)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
  obtain ⟨x, ⟨a, b, c⟩, hx⟩ := (h5.and self_mem_nhdsWithin).exists
  exact ⟨x, hx, a.le, b.le, c.le⟩

theorem growth {n : ℕ} (F : W n → O) (g M : W n) {x δ : ℝ} (hδ : 0 ≤ δ)
    (hg : ∀ j : ℕ, rv x (F (M + j • g + g)) ≤ (1 + δ) * rv x (F (M + j • g))) (j : ℕ) :
    rv x (F (M + j • g)) ≤ (1 + δ) ^ j * rv x (F M) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : M + (j + 1) • g = M + j • g + g := by rw [succ_nsmul, add_assoc]
    rw [h1]
    calc _ ≤ (1 + δ) * rv x (F (M + j • g)) := hg j
      _ ≤ (1 + δ) * ((1 + δ) ^ j * rv x (F M)) := by gcongr
      _ = _ := by ring

theorem ray_bound (hop : OperatorRules) {n : ℕ} (F : W n → O) (H : O[X]) (g M : W n) {x C δ : ℝ} (Kf : O → ℝ)
    (hK : ∀ f, 0 ≤ Kf f) (hKb : ∀ f (h : ℂˣ), ‖(h : ℂ)‖ = x → ‖vl h f‖ ≤ Kf f) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hF : ∀ (j : ℕ) (h : ℂˣ), ‖(h : ℂ)‖ = x → ‖vl h (F (M + j • g))‖ ≤ C * rv x (F (M + j • g)))
    (hg : ∀ j : ℕ, rv x (F (M + j • g + g)) ≤ (1 + δ) * rv x (F (M + j • g))) (j : ℕ) (h : ℂˣ)
    (hh : ‖(h : ℂ)‖ = x) :
    ‖vl h (op (pol H g) F (M + j • g))‖ ≤
      (1 + δ) ^ j * (H.sum fun i b => Kf b * (C * ((1 + δ) ^ i * rv x (F M)))) := by
  obtain ⟨-, -, -, -, -, -, -, polarization_condition, -⟩ := hop n F
  rw [polarization_condition, Polynomial.sum_def, Polynomial.sum_def, map_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have e : M + j • g + i • g = M + (j + i) • g := by rw [add_smul, add_assoc]
  rw [map_mul, norm_mul, e]
  have h1 := hF (j + i) h hh
  have h2 := growth F g M hδ hg (j + i)
  calc _ ≤ Kf (H.coeff i) * (C * ((1 + δ) ^ (j + i) * rv x (F M))) := by
        refine mul_le_mul (hKb _ h hh) (h1.trans ?_) (norm_nonneg _) (hK _)
        gcongr
    _ = _ := by rw [pow_add]; ring

end RayGrowthBound
open RayGrowthBound

theorem br : Br := by
  intro hop hev hhar n F hInv H μ hμ hkill hnk ε hε
  obtain ⟨hDm, ⟨l, l', hl, hl', hk1, hk2⟩, -⟩ := hInv
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hring, -, htend, -, -, hbd, hlast⟩ := hev
  obtain ⟨τ, hτ⟩ := hlast μ hμ
  have hδ : 0 < ε / 2 := by positivity
  obtain ⟨d, hd, hHar⟩ := hhar (n + 1) (Nat.succ_pos n) (ε / 2) hδ
  obtain ⟨x, hx1, hxl, hxl', hxτ⟩ := pick htend l l' (n + 1) hl hl' τ hd (half_lt_self hε)
  have hx0 : 0 < x := by linarith
  obtain ⟨ρ, hρ⟩ := hring x hx0
  obtain ⟨C, hC⟩ := hDm x hx1
  have r1 : ∀ᶠ M in deep (n + 1), ∑ q, rv x (F (M + er q)) = rv x l * rv x (F M) :=
    (rec_of hop F l _ hk1).mono fun M h => by
      simp only [← hρ]; rw [← map_sum, h, map_mul]
  have r2 : ∀ᶠ M in deep (n + 1), ∑ q, rv x (F (M - er q)) = rv x l' * rv x (F M) :=
    (rec_of hop F l' _ hk2).mono fun M h => by
      simp only [← hρ, sub_eq_add_neg]; rw [← map_sum, h, map_mul]
  have hh := hHar (fun M => rv x (F M)) (rv x l) (rv x l') (by exact_mod_cast hxl) (by exact_mod_cast hxl')
    ((hC.and (r1.and r2)).mono fun M h => ⟨h.1.1, h.2.1, h.2.2⟩) 0
  have big := deep_ray (hC.and (hh.and hkill))
  have hnk' : ¬ ∀ᶠ M in deep (n + 1), op (pol H (er 0)) F M = 0 := hnk
  obtain ⟨M, hne, hM⟩ := ((not_eventually.1 hnk').and_eventually big).exists
  have hK : ∀ f : O, ∃ K : ℝ, 0 ≤ K ∧ ∀ h : ℂˣ, ‖(h : ℂ)‖ = x → ‖vl h f‖ ≤ K := fun f => by
    obtain ⟨K, hK⟩ := hbd x f hx0
    exact ⟨max K 0, le_max_right _ _, fun h hh => (hK h hh).trans (le_max_left _ _)⟩
  choose Kf hK0 hKb using hK
  set e : W (n + 1) := er 0 with he
  let a : ℕ → O := fun j => op (pol H e) F (M + j • e)
  have hkills : Kills μ a := fun j => by
    have h1 := (hM j).2.2
    obtain ⟨-, -, hm, -⟩ := hop (n + 1) F
    obtain ⟨-, -, -, -, -, -, -, polarization_condition, -⟩ := hop (n + 1) (op (pol H e) F)
    rw [pol_mul, hm, polarization_condition] at h1
    have e2 : ∀ i : ℕ, M + (j + i) • e = M + j • e + i • e := fun i => by rw [add_smul, add_assoc]
    simp only [a, e2]
    exact h1
  obtain ⟨τ', hτ'⟩ := hτ a hkills
  have hb := ray_bound hop F H e M (C := max C 0) (δ := ε / 2) Kf hK0 hKb (le_max_right _ _) hδ.le
    (fun j h hh => ((hM j).1.2 h hh).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hM j).1.1.le))
    (fun j => (hM j).2.1)
  set B : ℝ := H.sum fun i b => Kf b * (max C 0 * ((1 + ε / 2) ^ i * rv x (F M))) with hB
  have hM0 : 0 < rv x (F M) := by simpa using (hM 0).1.1
  have hB0 : 0 ≤ B := by
    rw [hB, Polynomial.sum_def]
    refine Finset.sum_nonneg fun i _ => mul_nonneg (hK0 _) (mul_nonneg (le_max_right _ _) ?_)
    positivity
  refine ⟨a, x ^ τ' * B, hkills, by simpa [a] using hne, fun j t => ?_⟩
  calc ‖ev t (a j)‖ ≤ x ^ (τ * j + τ') * ((1 + ε / 2) ^ j * B) := hτ' j x _ hx1.le (hb j) t
    _ = x ^ τ' * B * (x ^ τ * (1 + ε / 2)) ^ j := by rw [pow_add, pow_mul, mul_pow]; ring
    _ ≤ x ^ τ' * B * (1 + ε) ^ j := by gcongr

end SchurFunctorLifts.FibreRecurrence₂
end
end
section
open Polynomial
open scoped Classical
noncomputable section
namespace SchurFunctorLifts.FibreRecurrence₂
namespace CommonRootProduct

section gen
variable (A : Type) [CommRing A] [IsDomain A]
abbrev AlgClosureOfFractionRing := AlgebraicClosure (FractionRing A)
abbrev ph : A →+* FractionRing A := algebraMap A (FractionRing A)
abbrev gg : FractionRing A →+* AlgClosureOfFractionRing A := algebraMap (FractionRing A) (AlgClosureOfFractionRing A)
abbrev em : A →+* AlgClosureOfFractionRing A := (gg A).comp (ph A)

lemma ph_injective₂ : Function.Injective (ph A) := IsFractionRing.injective A (FractionRing A)

lemma em_inj : Function.Injective (em A) := (gg A).injective.comp (ph_injective₂ A)

lemma frac (x : FractionRing A) : ∃ r s, ph A s ≠ 0 ∧ x * ph A s = ph A r := by
  obtain ⟨u, v, hv, rfl⟩ := IsFractionRing.div_surjective (A := A) x
  have hne := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := FractionRing A) hv
  exact ⟨u, v, hne, div_mul_cancel₀ _ hne⟩

variable {A}

lemma factor (P : A[X]) (ξ : AlgClosureOfFractionRing A) (hξ : P.eval₂ (em A) ξ = 0) :
    ∃ (μ H : A[X]) (s : A) (I : (FractionRing A)[X]) (t : A), s ≠ 0 ∧ μ * H = C s * P ∧
      0 < μ.natDegree ∧ μ.eval₂ (em A) ξ = 0 ∧ Irreducible I ∧ ph A t ≠ 0 ∧
      μ.map (ph A) = C (ph A t) * I := by
  have hint : IsIntegral (FractionRing A) ξ := Algebra.IsIntegral.isIntegral ξ
  have hdvd : minpoly (FractionRing A) ξ ∣ P.map (ph A) := by
    refine minpoly.dvd _ _ ?_
    change (P.map (ph A)).eval₂ (gg A) ξ = 0
    rw [eval₂_map]
    exact hξ
  obtain ⟨G, hG⟩ := hdvd
  obtain ⟨μ, t, ht, e⟩ := MinimalAnnihilator.clear (ph A) (frac A) (minpoly (FractionRing A) ξ)
  obtain ⟨H, u, hu, e'⟩ := MinimalAnnihilator.clear (ph A) (frac A) G
  refine ⟨μ, H, t * u, _, t, fun h0 => ?_, ?_, ?_, ?_, minpoly.irreducible hint, ht, e⟩
  · rcases mul_eq_zero.1 h0 with h | h
    · exact ht (by simp [h])
    · exact hu (by simp [h])
  · apply map_injective (ph A) (ph_injective₂ A)
    rw [Polynomial.map_mul, Polynomial.map_mul, map_C, e, e', hG, map_mul, C_mul]
    ring
  · rw [← natDegree_map_eq_of_injective (ph_injective₂ A) μ, e, natDegree_C_mul ht]
    exact minpoly.natDegree_pos hint
  · have h1 : (minpoly (FractionRing A) ξ).eval₂ (gg A) ξ = 0 := minpoly.aeval _ ξ
    have h2 : μ.eval₂ (em A) ξ = (μ.map (ph A)).eval₂ (gg A) ξ := by rw [eval₂_map]
    rw [h2, e, eval₂_mul, h1, mul_zero]

lemma minimal (μ : A[X]) (I : (FractionRing A)[X]) (hI : Irreducible I) (s : A) (hs : ph A s ≠ 0)
    (e : μ.map (ph A) = C (ph A s) * I) (a : ℕ → A) (hk : Kills μ a) (h0 : a 0 ≠ 0)
    (Q : (AlgClosureOfFractionRing A)[X]) (hQ : Q ≠ 0) (hkQ : Kills Q fun j => em A (a j)) :
    μ.natDegree ≤ Q.natDegree := by
  by_contra hlt
  have hd : μ.natDegree = I.natDegree := by
    rw [← natDegree_map_eq_of_injective (ph_injective₂ A) μ, e, natDegree_C_mul hs]
  have hb : Kills I (fun i => ph A (a i)) := by
    have h1 := MinimalAnnihilator.kills_mul (C (ph A s)⁻¹) _ _ (MinimalAnnihilator.kills_map (ph A) hk)
    rwa [e, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hs, C_1, one_mul] at h1
  have h2 := MinimalAnnihilator.core (gg A) I hI _ hb Q hQ hkQ (by omega)
  exact h0 (ph_injective₂ A (by simpa using h2))

lemma dvd_of {F : Type} [Field F] (Pm B D : F[X]) (c : F) (hc : c ≠ 0) (h : Pm = C c * D)
    (hd : D ∣ B) : Pm ∣ B := by
  rw [h]
  exact (isUnit_C.2 hc.isUnit).mul_left_dvd.2 hd

end gen

lemma yy_natCast_mul (k : ℕ) (w : ℤ) : yy ((k : ℤ) * w) = yy w ^ k := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, pow_zero]
    exact laurentMonomial_zero₄
  | succ k ih =>
    rw [pow_succ, ← ih, Nat.cast_succ, add_one_mul]
    exact laurentMonomial_add _ _

lemma pow_em (w : ℤ) (k : ℕ) : em O (yy w) ^ k = em O (yy ((k : ℤ) * w)) := by
  rw [yy_natCast_mul, map_pow]

theorem root_pow (hG : IntegralityBranchBound) (hM : UnitDiscRootsMonomialPower) (P : O[X]) (hP0 : P.coeff 0 ≠ 0)
    (hS : ∀ (μ H : O[X]) (s : O), s ≠ 0 → μ * H = C s * P → 0 < μ.natDegree → Slow μ)
    (ξ : AlgClosureOfFractionRing O) (hξ : P.eval₂ (em O) ξ = 0) :
    ∃ (m : ℕ) (w : ℤ), 0 < m ∧ ξ ^ m = em O (yy w) := by
  obtain ⟨μ, H, s, I, t, hs, hμH, hdeg, hev, hI, ht, e⟩ := factor P ξ hξ
  have hμ : μ ≠ 0 := by
    rintro rfl
    simp at hdeg
  have hSl := hS μ H s hs hμH hdeg
  have hξ0 : ξ ≠ 0 := by
    rintro rfl
    rw [eval₂_at_zero] at hξ
    exact hP0 (em_inj O (by rw [hξ, map_zero]))
  obtain ⟨Q, hQm, hQξ, hQb⟩ := hG 1 μ (AlgClosureOfFractionRing O) (em O) ξ (em_inj O) hμ hev (fun ε hε => by
    obtain ⟨a, Cc, hk, h0, hb⟩ := hSl ε hε
    exact ⟨a, Cc, hk, hb, fun Q hQ hkQ => minimal μ I hI t ht e a hk h0 Q hQ hkQ⟩)
  obtain ⟨m, w, hm, e2⟩ := hM 1 Q hQm hQb (AlgClosureOfFractionRing O) (em O) (em_inj O) ξ hξ0 hQξ
  refine ⟨m, w 0, hm, ?_⟩
  rw [e2]
  have hw : w = fun _ => w 0 := by
    funext i
    rw [Subsingleton.elim i 0]
  exact congrArg (fun v => em O (laurentMonomial₃ v)) hw

lemma common (S : Finset (AlgClosureOfFractionRing O))
    (h : ∀ ξ ∈ S, ∃ (m : ℕ) (w : ℤ), 0 < m ∧ ξ ^ m = em O (yy w)) :
    ∃ m : ℕ, 0 < m ∧ ∀ ξ ∈ S, ∃ w : ℤ, ξ ^ m = em O (yy w) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert x S hx ih =>
    obtain ⟨m, hm, hw⟩ := ih fun ξ hξ => h ξ (Finset.mem_insert_of_mem hξ)
    obtain ⟨m1, w1, hm1, e1⟩ := h x (Finset.mem_insert_self _ _)
    refine ⟨m * m1, Nat.mul_pos hm hm1, fun ξ hξ => ?_⟩
    rcases Finset.mem_insert.1 hξ with rfl | hξ
    · refine ⟨(m : ℤ) * w1, ?_⟩
      rw [mul_comm, pow_mul, e1, pow_em]
    · obtain ⟨w, e⟩ := hw ξ hξ
      refine ⟨(m1 : ℤ) * w, ?_⟩
      rw [pow_mul, e, pow_em]

lemma prod_dvd (m : ℕ) (v : AlgClosureOfFractionRing O → ℤ) (R : Multiset (AlgClosureOfFractionRing O))
    (h : ∀ ξ ∈ R, ξ ^ m = em O (yy (v ξ))) :
    (R.map fun ξ => X - C ξ).prod ∣ (pp m (R.map v)).map (em O) := by
  induction R using Multiset.induction_on with
  | empty => simp [pp]
  | cons x R ih =>
    have h1 := ih fun ξ hξ => h ξ (Multiset.mem_cons_of_mem hξ)
    have h2 : (X - C x) ∣ (X ^ m - C (yy (v x)) : O[X]).map (em O) := by
      rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, ← h x (Multiset.mem_cons_self _ _),
        C_pow]
      exact sub_dvd_pow_sub_pow _ _ _
    have e : pp m ((x ::ₘ R).map v) = (X ^ m - C (yy (v x))) * pp m (R.map v) := by simp [pp]
    rw [Multiset.map_cons, Multiset.prod_cons, e, Polynomial.map_mul]
    exact mul_dvd_mul h2 h1

end CommonRootProduct
open CommonRootProduct

theorem ra : PolynomialFactorCriterion := by
  intro hG hM P hP0 hS
  have hP : P ≠ 0 := by
    rintro rfl
    simp at hP0
  have hPm : P.map (em O) ≠ 0 := (Polynomial.map_ne_zero_iff (em_inj O)).2 hP
  have hmem : ∀ ξ ∈ (P.map (em O)).roots, P.eval₂ (em O) ξ = 0 := fun ξ hξ => by
    have h1 := (mem_roots'.1 hξ).2
    rwa [IsRoot.def, eval_map] at h1
  obtain ⟨m, hm, hw⟩ := common (P.map (em O)).roots.toFinset fun ξ hξ =>
    root_pow hG hM P hP0 hS ξ (hmem ξ (Multiset.mem_toFinset.1 hξ))
  choose! v hv using hw
  have hd := prod_dvd m v (P.map (em O)).roots fun ξ hξ => hv ξ (Multiset.mem_toFinset.2 hξ)
  have hdvd := dvd_of _ _ _ _ (leadingCoeff_ne_zero.2 hPm)
    (IsAlgClosed.splits (P.map (em O))).eq_prod_roots hd
  have hdvd' : P.map (ph O) ∣ (pp m ((P.map (em O)).roots.map v)).map (ph O) :=
    (map_dvd_map' (gg O)).1 (by rw [Polynomial.map_map, Polynomial.map_map]; exact hdvd)
  obtain ⟨G, hG'⟩ := hdvd'
  obtain ⟨H, s, hs, e⟩ := MinimalAnnihilator.clear (ph O) (frac O) G
  refine ⟨m, (P.map (em O)).roots.map v, s, H, hm, fun h0 => hs (by rw [h0, map_zero]),
    map_injective (ph O) (ph_injective₂ O) ?_⟩
  rw [Polynomial.map_mul, Polynomial.map_mul, map_C, hG', e]
  ring

end SchurFunctorLifts.FibreRecurrence₂
end
end
