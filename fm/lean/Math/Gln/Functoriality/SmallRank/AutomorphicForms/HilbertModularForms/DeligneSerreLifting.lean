import Gln.Functoriality.SmallRank.AutomorphicForms.HilbertModularForms.FourierCoefficients
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.RealGroups.Capelli.DifferentialOperators
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.DeterminantCharacters
import Gln.Functoriality.SmallRank.RealGroups.Capelli.Transport
import Gln.Functoriality.SmallRank.Statements.JacquetLanglands.Correspondence
section
open Polynomial
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.H
namespace DeligneSerreLifting

theorem exists_mul_pow_mem_of_mem_minimalPrimes {A : Type} [CommRing A] {J P : Ideal A} (h : P ∈ J.minimalPrimes) {a : A} (ha : a ∈ P) :
    ∃ s ∉ P, ∃ n : ℕ, s * a ^ n ∈ J := by
  have := h.isPrime
  have e := IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes (A := Localization.AtPrime P) P J h
  have : algebraMap A (Localization.AtPrime P) a ∈ (J.map (algebraMap A (Localization.AtPrime P))).radical :=
    e ▸ Ideal.mem_map_of_mem _ ha
  obtain ⟨n, hn⟩ := this
  rw [← map_pow, IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl] at hn
  obtain ⟨s, hs, h⟩ := hn
  exact ⟨s, hs, n, h⟩

variable {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

theorem eig {A : Type} [CommRing A] (φ : A →+* Module.End ℂ W) (G : W) (P : Ideal A) (hP : P.IsPrime)
    (h0 : ∀ a, φ a G = 0 → a ∈ P) (h1 : ∀ a ∈ P, ∃ s ∉ P, ∃ n : ℕ, φ (s * a ^ n) G = 0) :
    ∃ x : W, x ≠ 0 ∧ ∀ a ∈ P, φ a x = 0 := by
  let X : Set W := {x | (∃ b, x = φ b G) ∧ ∀ s ∉ P, φ s x ≠ 0}
  let K : W → Submodule ℂ (Module.End ℂ W) := fun x =>
    { carrier := {f | (∀ a, f * φ a = φ a * f) ∧ f x = 0}
      add_mem' := fun {f g} hf hg => ⟨fun a => by rw [add_mul, mul_add, hf.1, hg.1], by simp [hf.2, hg.2]⟩
      zero_mem' := ⟨by simp, rfl⟩
      smul_mem' := fun c f hf => ⟨fun a => by rw [smul_mul_assoc, mul_smul_comm, hf.1], by simp [hf.2]⟩ }
  have mm : ∀ a b x, φ a (φ b x) = φ (a * b) x := fun a b x => by rw [map_mul]; rfl
  obtain ⟨_, ⟨x, hx, rfl⟩, hm⟩ := (set_has_maximal_iff_noetherian (R := ℂ) (M := Module.End ℂ W)).2 inferInstance
    (K '' X) ⟨_, G, ⟨⟨1, by simp⟩, fun s hs h => hs (h0 s h)⟩, rfl⟩
  obtain ⟨⟨b0, hb0⟩, hx⟩ := hx
  have key : ∀ a b, (∀ s ∉ P, φ s (φ b x) ≠ 0) → φ (a * b) x = 0 → φ a x = 0 := by
    intro a b hb hab
    have le : K x ≤ K (φ b x) := fun f hf => ⟨hf.1, by
      have := congrArg (fun g : Module.End ℂ W => g x) (hf.1 b)
      simp only [Module.End.mul_apply, hf.2, map_zero] at this
      exact this⟩
    have e : K x = K (φ b x) := by
      by_contra hne
      exact hm _ ⟨_, ⟨⟨b * b0, by rw [hb0, mm]⟩, hb⟩, rfl⟩ (lt_of_le_of_ne le hne)
    have : φ a ∈ K (φ b x) := ⟨fun c => by rw [← map_mul, ← map_mul, mul_comm], by rw [mm, hab]⟩
    rw [← e] at this
    exact this.2
  refine ⟨x, fun h => hx 1 (fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 h)) (by simp [h]), fun a ha => ?_⟩
  have ind : ∀ n : ℕ, ∀ s ∉ P, φ (s * a ^ n) x = 0 → φ a x = 0 := by
    intro n
    induction n with
    | zero => intro s hs h; exact absurd (by simpa using h) (hx s hs)
    | succ n ih =>
      intro s hs h
      have h2 : φ (a ^ (n + 1)) x = 0 := key _ s (fun s' hs' => by
        rw [mm]; exact hx _ fun h => (hP.mem_or_mem h).elim hs' hs) (by rw [mul_comm, h])
      by_cases h3 : ∀ s ∉ P, φ s (φ (a ^ n) x) ≠ 0
      · exact key a _ h3 (by rw [← pow_succ', h2])
      · push Not at h3
        obtain ⟨s', hs', h4⟩ := h3
        exact ih s' hs' (by rw [← mm, h4])
  obtain ⟨s, hs, n, h⟩ := h1 a ha
  exact ind n s hs (by rw [hb0, mm, mul_comm, ← mm, h, map_zero])

theorem exists_finset_separating_coordinates {Y : Type} (c : W →ₗ[ℂ] (Y → ℂ)) (hc : Function.Injective c) :
    ∃ s : Finset Y, ∀ x, (∀ y ∈ s, c x y = 0) → x = 0 := by
  let K : Finset Y → Submodule ℂ W := fun s => ⨅ y ∈ s, LinearMap.ker ((LinearMap.proj y).comp c)
  have hK : ∀ s x, x ∈ K s ↔ ∀ y ∈ s, c x y = 0 := fun s x => by simp [K]
  obtain ⟨_, ⟨s, rfl⟩, hm⟩ := (wellFounded_lt (α := Submodule ℂ W)).has_min (Set.range K) ⟨_, ∅, rfl⟩
  refine ⟨s, fun x hx => hc (funext fun y => ?_)⟩
  have le : K (insert y s) ≤ K s := fun z hz => (hK _ _).2 fun y' h => (hK _ _).1 hz _ (Finset.mem_insert_of_mem h)
  have e : K (insert y s) = K s := by
    by_contra hne
    exact hm _ ⟨_, rfl⟩ (lt_of_le_of_ne le hne)
  have := (hK _ _).1 (e ▸ (hK s x).2 hx) y (Finset.mem_insert_self _ _)
  simpa using this

theorem monic {Y : Type} (R : Subring ℂ) (hR : Module.Finite ℤ R) (c : W →ₗ[ℂ] (Y → ℂ)) (hc : Function.Injective c)
    (T : Module.End ℂ W) (hT : ∀ x, (∀ y, c x y ∈ R) → ∀ y, c (T x) y ∈ R) (G : W) (hG : ∀ y, c G y ∈ R) :
    ∃ f : ℤ[X], f.Monic ∧ f.eval₂ (Int.castRingHom _) T G = 0 := by
  let M : AddSubgroup W :=
    { carrier := {x | ∀ y, c x y ∈ R}
      add_mem' := fun {a b} ha hb y => by simpa using R.add_mem (ha y) (hb y)
      zero_mem' := fun y => by simp
      neg_mem' := fun {a} ha y => by simpa using ha y }
  obtain ⟨s, hs⟩ := exists_finset_separating_coordinates c hc
  let j : M →+ (s → R) :=
    { toFun := fun x y => ⟨c x y, x.2 y⟩
      map_zero' := by ext y; simp
      map_add' := fun a b => by ext y; simp }
  have hj : Function.Injective j.toIntLinearMap := (injective_iff_map_eq_zero _).2 fun x hx =>
    Subtype.ext (hs _ fun y hy => congrArg Subtype.val (congrFun hx ⟨y, hy⟩))
  have : Module.Finite ℤ M := Module.Finite.of_injective _ hj
  let τ0 : M →+ M :=
    { toFun := fun x => ⟨T x, hT x x.2⟩
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp }
  let τ : Module.End ℤ M := τ0.toIntLinearMap
  obtain ⟨f, hf, h⟩ := LinearMap.exists_monic_and_aeval_eq_zero ℤ τ
  refine ⟨f, hf, ?_⟩
  have pw : ∀ (n : ℕ) (x : M), ((τ ^ n) x : W) = (T ^ n) x := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; rw [pow_succ, pow_succ, Module.End.mul_apply, ih]; rfl
  have : ∀ (g : ℤ[X]) (x : M), (aeval τ g x : W) = g.eval₂ (Int.castRingHom _) T x := by
    intro g x
    induction g using Polynomial.induction_on' with
    | add p q hp hq => simp [eval₂_add, hp, hq]
    | monomial n a => simp [pw]
  rw [← this f ⟨G, hG⟩, h]; rfl

theorem split (f : ℤ[X]) (hf : f.Monic) : ∃ s : Multiset ComplexAlgebraicIntegers, ∀ (A : Type) [CommRing A] (ψ : ComplexAlgebraicIntegers →+* A) (a : A),
    f.eval₂ (Int.castRingHom A) a = (s.map fun l => a - ψ l).prod := by
  have h1 : ∀ z ∈ (f.map (algebraMap ℤ ℂ)).roots, z ∈ integralClosure ℤ ℂ := fun z hz =>
    ⟨f, hf, by rw [eval₂_eq_eval_map]; exact (mem_roots'.1 hz).2⟩
  let s : Multiset ComplexAlgebraicIntegers := (f.map (algebraMap ℤ ℂ)).roots.pmap Subtype.mk h1
  have hs : s.map Subtype.val = (f.map (algebraMap ℤ ℂ)).roots := by
    simp only [s, Multiset.map_pmap]
    exact (Multiset.pmap_eq_map _ id _ _).trans (Multiset.map_id _)
  have e : f.map (Int.castRingHom ComplexAlgebraicIntegers) = (s.map fun l => X - C l).prod := by
    apply Polynomial.map_injective (algebraMap ComplexAlgebraicIntegers ℂ) Subtype.val_injective
    rw [Polynomial.map_map, Subsingleton.elim ((algebraMap ComplexAlgebraicIntegers ℂ).comp _) (algebraMap ℤ ℂ),
      (IsAlgClosed.splits (f.map (algebraMap ℤ ℂ))).eq_prod_roots_of_monic (hf.map _), ← hs,
      Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun l _ => by simp
  refine ⟨s, fun A _ ψ a => ?_⟩
  rw [Subsingleton.elim (Int.castRingHom A) (ψ.comp (Int.castRingHom ComplexAlgebraicIntegers)), ← eval₂_map, e, eval₂_multiset_prod, Multiset.map_map]
  simp

section
variable {k : Type} [Field k] (red : ComplexAlgebraicIntegers →+* k)
theorem reduction_eq_of_isIntegral {x : ℂ} (h : IsIntegral ℤ x) : rd red x = red ⟨x, h⟩ := dif_pos h
theorem reduction_add_of_isIntegral {x y : ℂ} (h : IsIntegral ℤ x) (h' : IsIntegral ℤ y) : rd red (x + y) = rd red x + rd red y := by
  rw [reduction_eq_of_isIntegral red h, reduction_eq_of_isIntegral red h', reduction_eq_of_isIntegral red (h.add h'), ← map_add]; rfl
theorem reduction_mul_of_isIntegral {x y : ℂ} (h : IsIntegral ℤ x) (h' : IsIntegral ℤ y) : rd red (x * y) = rd red x * rd red y := by
  rw [reduction_eq_of_isIntegral red h, reduction_eq_of_isIntegral red h', reduction_eq_of_isIntegral red (h.mul h'), ← map_mul]; rfl
theorem reduction_sum_mul_of_isIntegral {Y : Type} (s : Finset Y) (u v : Y → ℂ) (hu : ∀ y, IsIntegral ℤ (u y)) (hv : ∀ y, IsIntegral ℤ (v y)) :
    IsIntegral ℤ (∑ y ∈ s, u y * v y) ∧ rd red (∑ y ∈ s, u y * v y) = ∑ y ∈ s, rd red (u y) * rd red (v y) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨isIntegral_zero, by rw [Finset.sum_empty, reduction_eq_of_isIntegral red isIntegral_zero]; exact map_zero red⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, reduction_add_of_isIntegral red ((hu a).mul (hv a)) ih.1, reduction_mul_of_isIntegral red (hu a) (hv a), ih.2]
    exact ⟨((hu a).mul (hv a)).add ih.1, rfl⟩
end

omit [FiniteDimensional ℂ W] in
open scoped IsMulCommutative in
theorem exφ {I : Type} (T : I → Module.End ℂ W) (h : ∀ i j, Commute (T i) (T j)) :
    ∃ φ : MvPolynomial I ComplexAlgebraicIntegers →+* Module.End ℂ W, (∀ i, φ (.X i) = T i) ∧ ∀ l x, φ (.C l) x = (l : ℂ) • x := by
  have := CompatibilityTheory.Algebra.isMulCommutative_adjoin ℂ (s := Set.range T) (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact h i j)
  refine ⟨(Algebra.adjoin ℂ (Set.range T)).val.toRingHom.comp (MvPolynomial.eval₂Hom
    ((algebraMap ℂ _).comp (algebraMap ComplexAlgebraicIntegers ℂ)) fun i => ⟨T i, Algebra.subset_adjoin ⟨i, rfl⟩⟩), fun i => ?_, fun l x => ?_⟩
  · simp
  · simp
end DeligneSerreLifting
open DeligneSerreLifting

theorem dS : DeligneSerreLifting₂ := by
  intro W Y I _ _ _ R c T p k _ _ red G t hp hR hc hT hl hG ⟨y0, hy0⟩ ht
  have hi : ∀ x ∈ R, IsIntegral ℤ x := fun x hx =>
    (Algebra.IsIntegral.isIntegral (R := ℤ) (⟨x, hx⟩ : R)).map R.subtype.toIntAlgHom
  obtain ⟨φ, hX, hC⟩ := exφ T hT
  let lam : MvPolynomial I ComplexAlgebraicIntegers →+* k := MvPolynomial.eval₂Hom red fun i => rd red (t i)
  have key : ∀ a, ∀ y, IsIntegral ℤ (c (φ a G) y) ∧ rd red (c (φ a G) y) = lam a * rd red (c G y) := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C l =>
      intro y
      rw [hC, map_smul, Pi.smul_apply, smul_eq_mul, reduction_mul_of_isIntegral red l.2 (hi _ (hG y)), reduction_eq_of_isIntegral red l.2]
      exact ⟨l.2.mul (hi _ (hG y)), by simp [lam]⟩
    | add a b ha hb =>
      intro y
      rw [map_add, LinearMap.add_apply, map_add, Pi.add_apply, reduction_add_of_isIntegral red (ha y).1 (hb y).1, (ha y).2, (hb y).2, map_add, add_mul]
      exact ⟨(ha y).1.add (hb y).1, rfl⟩
    | mul_X a i ha =>
      intro y
      obtain ⟨l, hl1, hl2⟩ := hl i y
      have h1 := reduction_sum_mul_of_isIntegral red l.support l _ (fun y => hi _ (hl1 y)) fun y => (ha y).1
      have h2 := (reduction_sum_mul_of_isIntegral red l.support l _ (fun y => hi _ (hl1 y)) fun y => hi _ (hG y)).2
      have h3 := (ht i).2 y
      rw [hl2, Finsupp.sum, h2, reduction_mul_of_isIntegral red (hi _ (ht i).1) (hi _ (hG y))] at h3
      rw [mul_comm a, map_mul, Module.End.mul_apply, hX, hl2, Finsupp.sum]
      refine ⟨h1.1, ?_⟩
      have h4 : lam (.X i) = rd red (t i) := by simp [lam]
      rw [h1.2, map_mul, h4, mul_right_comm, ← h3, Finset.sum_mul]
      exact Finset.sum_congr rfl fun y _ => by rw [(ha y).2]; ring
  let J : Ideal (MvPolynomial I ComplexAlgebraicIntegers) :=
    { carrier := {a | φ a G = 0}
      add_mem' := fun {a b} ha hb => by
        show φ (a + b) G = 0
        rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
      zero_mem' := by simp
      smul_mem' := fun a b hb => by
        show φ (a * b) G = 0
        rw [map_mul, Module.End.mul_apply, hb, map_zero] }
  have hJ : J ≤ RingHom.ker lam := fun a (ha : φ a G = 0) => by
    have := (key a y0).2
    rw [ha, map_zero, Pi.zero_apply, reduction_eq_of_isIntegral red isIntegral_zero] at this
    exact (mul_eq_zero.1 (this.symm.trans (map_zero red))).resolve_right hy0
  have := RingHom.ker_isPrime lam
  obtain ⟨P, hP, hPl⟩ := Ideal.exists_minimalPrimes_le hJ
  have hPp := hP.isPrime
  obtain ⟨x, hx, hx0⟩ := eig φ G P hPp (fun a ha => hP.le ha) fun a ha => exists_mul_pow_mem_of_mem_minimalPrimes hP ha
  refine ⟨x, hx, fun i => ?_⟩
  obtain ⟨f, hf, hf0⟩ := monic R hR c hc (T i) (fun z hz y => by
    obtain ⟨l, hl1, hl2⟩ := hl i y
    rw [hl2]
    exact R.sum_mem fun y _ => R.mul_mem (hl1 y) (hz y)) G hG
  obtain ⟨s, hs⟩ := split f hf
  have h1 : f.eval₂ (Int.castRingHom _) (MvPolynomial.X i) ∈ J := by
    show φ _ G = 0
    rw [hom_eval₂, hX, Subsingleton.elim (φ.comp _) (Int.castRingHom _), hf0]
  rw [hs _ MvPolynomial.C] at h1
  obtain ⟨_, h2, h3⟩ := (hPp.multiset_prod_mem_iff_exists_mem _).1 (hP.le h1)
  obtain ⟨l, -, rfl⟩ := Multiset.mem_map.1 h2
  refine ⟨l, ?_, ?_⟩
  · have := hx0 _ h3
    rwa [map_sub, LinearMap.sub_apply, hX, hC, sub_eq_zero] at this
  · have : lam _ = 0 := hPl h3
    rw [map_sub, sub_eq_zero] at this
    simpa [lam] using this.symm
end SolubleTowers.H
end
end
section
open NumberField IsDedekindDomain Matrix Complex
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.H.QuadraticGaussSums
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
variable {F : Type} [Field F] [NumberField F] {J : Type} [Fintype J] (S : Matrix J J ℤ)
variable [IsTotallyReal F]
structure Hy (a b c d : F) (N : ℕ) : Prop where
  det : a * d - b * c = 1
  ac : IsIntegral ℤ (a * c)
  bc : IsIntegral ℤ (b * c)
  bd : IsIntegral ℤ (b * d)
  c0 : c ≠ 0
  N0 : 0 < N
  Na : IsIntegral ℤ ((N : F) * a)
  IsIntegralMulC : IsIntegral ℤ ((N : F) * c)
  IsIntegralMulD : IsIntegral ℤ ((N : F) * d)
  IsIntegralMulInvC : IsIntegral ℤ ((N : F) * c⁻¹)
variable (J) in
def LL (a b : F) : AddSubgroup (J → F) where
  carrier := {x | IsIntegralVector₈ (a • x) ∧ IsIntegralVector₈ (b • x)}
  add_mem' h h' := ⟨by rw [smul_add]; exact h.1.add h'.1, by rw [smul_add]; exact h.2.add h'.2⟩
  zero_mem' := ⟨fun j => by simpa using isIntegral_zero, fun j => by simpa using isIntegral_zero⟩
  neg_mem' h := ⟨fun j => by simpa using (h.1 j).neg, fun j => by simpa using (h.2 j).neg⟩
def gg (a b c : F) (x : J → F) : ℂ := ch (LL J a b) x * e1 (a / c * GramQuadraticForm S x)
def mu (c : F) : (J → F) →+ (J → F) := DistribSMul.toAddMonoidHom _ c
variable {S} {a b c d : F} {N : ℕ} (H : Hy a b c d N)
include H
theorem Hy.ad : IsIntegral ℤ (a * d) := isI (isIntegral_one.add H.bc) (by linear_combination H.det)
theorem Hy.mc {u : J → F} (h : IsIntegralVector₈ u) : c • u ∈ LL J a b :=
  ⟨by rw [smul_smul]; exact h.smul H.ac, by rw [smul_smul]; exact h.smul H.bc⟩
theorem Hy.md {u : J → F} (h : IsIntegralVector₈ u) : d • u ∈ LL J a b :=
  ⟨by rw [smul_smul]; exact h.smul H.ad, by rw [smul_smul]; exact h.smul H.bd⟩
theorem Hy.mN (u : J → F) (h : IsIntegralVector₈ u) : (N : F) • u ∈ LL J a b := by
  have := H.mc (h.smul H.IsIntegralMulInvC)
  rwa [smul_smul, mul_left_comm, mul_inv_cancel₀ H.c0, mul_one] at this
theorem Hy.sup (u : J → F) (h : u ∈ LL J a b) : IsIntegralVector₈ ((N : F) • u) := by
  have := (h.1.smul H.IsIntegralMulD).sub (h.2.smul H.IsIntegralMulC)
  rwa [smul_smul, smul_smul, ← sub_smul, show (N : F) * d * a - N * c * b = N by linear_combination N * H.det] at this
theorem Hy.periodic_ch_LL : Per N (ch (LL J a b)) := fun x u hu => by simp only [ch, (LL J a b).add_mem_cancel_right (H.mN u hu)]
theorem Hy.per : Per N (gg S a b c) := fun x u hu => by
  rw [gg, gg, H.periodic_ch_LL x u hu]
  by_cases hx : x ∈ LL J a b
  · congr 1
    refine e1_congr (isI (((H.Na.mul H.IsIntegralMulInvC).mul (hu.Q (S := S))).add (H.IsIntegralMulInvC.mul (hx.1.B (S := S) hu))) ?_)
    rw [gramQuadraticForm_add, gramQuadraticForm_smul, BB_smul_right, BB_smul_left]; ring
  · simp [ch, hx]
theorem Hy.hasSchwartzLevel_characteristic : HasSchwartzLevel N (ch (LL J a b)) := hasSchwartzLevel_iff.2 ⟨H.N0, fun x hx => H.sup x (by by_contra h; simp [ch, h] at hx), H.periodic_ch_LL⟩
theorem Hy.hasSchwartzLevel_auxFunction : HasSchwartzLevel N (gg S a b c) := hasSchwartzLevel_iff.2 ⟨H.N0, fun x hx => H.sup x (by by_contra h; simp [gg, ch, h] at hx), H.per⟩
theorem Hy.coef (hS : IsPosDefIntMatrix S) (hD : ∀ u ∈ DualIntegralVectorLattice F S, c • u ∈ LL J a b ∧ IsIntegral ℤ (a * c * GramQuadraticForm S u)) (x : J → F) :
    tw S c (c * d) (FT S N (gg S a b c)) x = sm N (gg S a b c) * ch (IntegralVectorLattice F J) x := by
  have c0 := H.c0
  have e : FT S N (gg S a b c) (c⁻¹ • x) = if ∀ u : J → 𝓞 F, e1 (BB S ((N : F) • fun j => (u j : F)) (c⁻¹ • x)) = 1 then
    sm N (fun v => gg S a b c v * e1 (-BB S v (c⁻¹ • x))) else 0 := rfl
  rw [tw, e, ch, mem_integralVectorLattice]
  by_cases hx : IsIntegralVector₈ x
  · rw [if_pos hx, if_pos fun u => e1_int (isI (H.IsIntegralMulInvC.mul ((VI_coe_ringOfIntegers u).B (S := S) hx)) (by rw [BB_smul_left, BB_smul_right]; ring)),
      mul_one, mul_comm, ← residueSum_const_mul H.N0, ← H.per.shift H.N0 (H.sup _ ((LL J a b).neg_mem (H.md hx)))]
    congr 1
    funext v
    obtain ⟨v, rfl⟩ : ∃ v', v = v' + d • x := ⟨v - d • x, by simp⟩
    simp only [gg, ch, add_neg_cancel_right, (LL J a b).add_mem_cancel_right (H.md hx)]
    split_ifs with hv
    · simp only [one_mul, ← e1_add]
      refine e1_congr (isI ((H.bd.mul (hx.Q (S := S))).add (hv.2.B (S := S) hx)) ?_)
      rw [gramQuadraticForm_add, gramQuadraticForm_smul, gramQuadraticForm_smul, BB_smul_right, BB_smul_right, BB_add_left₂, BB_smul_left, BB_smul_left, BB_self_eq_two_mul_QQ]
      field_simp
      linear_combination (d * GramQuadraticForm S x + BB S v x) * H.det
    · simp
  · rw [if_neg hx, mul_zero]
    split_ifs with hc
    · obtain ⟨u, hu, hne⟩ : ∃ u ∈ DualIntegralVectorLattice F S, e1 (BB S u x) ≠ 1 := by
        by_contra hn; push Not at hn; exact hx (integral_of_mem_double_dual hS hn)
      rw [Per.van H.N0 ?_ (H.sup _ (hD u hu).1) (C := e1 (-BB S u x)) ?_ ?_, zero_mul]
      · intro v y hy
        obtain ⟨y, rfl⟩ := hy.ex
        simp only [H.per v _ (VI_coe_ringOfIntegers y), BB_add_left₂, neg_add, e1_add]
        rw [← e1_conj (BB S (_ • _) _), hc, map_one, mul_one]
      · intro h; rw [← e1_conj, map_eq_one_iff _ (RingHom.injective _)] at h; exact hne h
      · intro v
        simp only [gg, ch, (LL J a b).add_mem_cancel_right (hD u hu).1]
        split_ifs with hv
        · have := (mem_dualIntegralVectorLattice u).1 hu _ hv.1
          rw [one_mul, one_mul, ← mul_one (e1 (-BB S u x) * _), ← this]
          simp only [← e1_add]
          refine e1_congr (isI (hD u hu).2 ?_)
          rw [gramQuadraticForm_add, gramQuadraticForm_smul, BB_smul_right, BB_smul_right, BB_add_left₂, BB_smul_left, BB_smul_left, BB_smul_right]
          field_simp
          ring
        · simp
    · rw [zero_mul]
theorem Hy.corr (hD : ∀ u ∈ DualIntegralVectorLattice F S, c • u ∈ LL J a b ∧ IsIntegral ℤ (a * c * GramQuadraticForm S u)) (u : J → F) :
    sm N (fun v => gg S a b c (u + v) * (starRingEnd ℂ) (gg S a b c v)) = sm N (ch (LL J a b)) * ch ((DualIntegralVectorLattice F S).map (mu c)) u := by
  have c0 := H.c0
  by_cases hu : u ∈ LL J a b
  · have e : (fun v => gg S a b c (u + v) * (starRingEnd ℂ) (gg S a b c v)) =
        fun v => e1 (a / c * GramQuadraticForm S u) * (ch (LL J a b) v * e1 (a / c * BB S u v)) := by
      funext v
      simp only [gg, ch, (LL J a b).add_mem_cancel_left hu]
      split_ifs
      · simp only [one_mul, e1_conj, ← e1_add, gramQuadraticForm_add]; congr 1; ring
      · simp
    rw [e, residueSum_const_mul H.N0, ch]
    split_ifs with hR
    · obtain ⟨y, hy, rfl⟩ := hR
      change e1 (a / c * GramQuadraticForm S (c • y)) * sm N (fun v => _ * e1 (a / c * BB S (c • y) v)) = _
      rw [e1_int (isI (hD y hy).2 (by rw [gramQuadraticForm_smul]; field_simp)), one_mul, mul_one]
      congr 1
      funext v
      simp only [ch]
      split_ifs with hv
      · rw [one_mul, ← (mem_dualIntegralVectorLattice y).1 hy _ hv.1, BB_smul_left, BB_smul_left, gramBilinearForm_comm]; congr 1; field_simp
      · simp
    · obtain ⟨y, hy, hne⟩ : ∃ y, IsIntegralVector₈ y ∧ e1 (BB S y (c⁻¹ • u)) ≠ 1 := by
        by_contra hn; push Not at hn
        exact hR ⟨_, (mem_dualIntegralVectorLattice _).2 hn, by simp [mu, smul_smul, c0]⟩
      rw [Per.van H.N0 ?_ (H.sup _ (H.md hy)) hne ?_, mul_zero, mul_zero]
      · intro v y hy
        simp only [H.periodic_ch_LL v y hy]
        congr 1
        refine e1_congr (isI (H.IsIntegralMulInvC.mul (hu.1.B (S := S) hy)) ?_)
        rw [gramBilinearForm_comm _ u, BB_add_left₂, gramBilinearForm_comm _ v, BB_smul_left, BB_smul_left, gramBilinearForm_comm _ y]; ring
      · intro v
        simp only [ch, (LL J a b).add_mem_cancel_right (H.md hy)]
        rw [mul_left_comm, ← e1_add]
        congr 1
        refine e1_congr (isI (hu.2.B (S := S) hy) ?_)
        rw [gramBilinearForm_comm _ u, BB_add_left₂, gramBilinearForm_comm _ v, BB_smul_left, BB_smul_left, BB_smul_right, gramBilinearForm_comm _ y]
        field_simp
        linear_combination BB S u y * H.det
  · have hR : u ∉ (DualIntegralVectorLattice F S).map (mu c) := by rintro ⟨y, hy, rfl⟩; exact hu (hD y hy).1
    have e : (fun v => gg S a b c (u + v) * (starRingEnd ℂ) (gg S a b c v)) = fun v => 0 := by
      funext v
      by_cases hv : v ∈ LL J a b
      · simp [gg, ch, (LL J a b).add_mem_cancel_right hv, hu]
      · simp [gg, ch, hv]
    rw [e]; simp [ch, hR, sm]
theorem Hy.gaussSum_parseval (hD : ∀ u ∈ DualIntegralVectorLattice F S, c • u ∈ LL J a b ∧ IsIntegral ℤ (a * c * GramQuadraticForm S u)) :
    sm N (gg S a b c) * (starRingEnd ℂ) (sm N (gg S a b c)) = sm N (ch (LL J a b)) * sm N (ch ((DualIntegralVectorLattice F S).map (mu c))) := by
  have := finite_residueRing (F := F) H.N0
  have := Fintype.ofFinite (J → IntegersModSquare₃ F N)
  rw [← residueSum_const_mul H.N0]
  simp only [← H.corr hD]
  conv_rhs => simp only [sm, finsum_eq_sum_of_fintype]; rw [Finset.sum_comm]
  conv_lhs => arg 2; rw [sm, finsum_eq_sum_of_fintype]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← H.per.shift H.N0 (VI_natCast_smul_lf H.N0 v), sm, finsum_eq_sum_of_fintype, Finset.sum_mul]
theorem Hy.idx (hD : ∀ u ∈ DualIntegralVectorLattice F S, c • u ∈ LL J a b ∧ IsIntegral ℤ (a * c * GramQuadraticForm S u)) (β : 𝓞 F) (hβ : (β : F) = N * c⁻¹) :
    sm N (ch ((DualIntegralVectorLattice F S).map (mu c))) =
      (Ideal.absNorm (Ideal.span {β}) : ℂ) ^ Fintype.card J * ((IntegralVectorLattice F J).relIndex (DualIntegralVectorLattice F S) : ℕ) := by
  have c0 := H.c0
  have l1 : IntegralVectorLattice F J ≤ DualIntegralVectorLattice F S := fun x hx => (mem_dualIntegralVectorLattice x).2 fun u hu => e1_int (hu.B ((mem_integralVectorLattice x).1 hx))
  have l2 : (IntegralVectorLattice F J).map (mu ((N : F) * c⁻¹)) ≤ IntegralVectorLattice F J := by
    rintro _ ⟨y, hy, rfl⟩; exact (mem_integralVectorLattice _).2 (((mem_integralVectorLattice y).1 hy).smul H.IsIntegralMulInvC)
  have e (u : J → F) : mu c (mu ((N : F) * c⁻¹) u) = (N : F) • u := by
    simp only [mu, DistribSMul.toAddMonoidHom_apply, smul_smul]; congr 1; field_simp
  have io1 (y : J → 𝓞 F) (j) : io 1 y j = y j := by simp [io]
  rw [count2 H.N0 ((DualIntegralVectorLattice F S).map (mu c)) (fun u hu => ⟨_, l1 (l2 ⟨u, (mem_integralVectorLattice u).2 hu, rfl⟩), e u⟩) (by rintro _ ⟨y, hy, rfl⟩; exact H.sup _ (hD y hy).1)
    (((IntegralVectorLattice F J).map (mu ((N : F) * c⁻¹))).map (mu c)) fun x => ?_,
    AddSubgroup.relIndex_map_map_of_injective _ _ (smul_right_injective _ c0), ← AddSubgroup.relIndex_mul_relIndex _ _ _ l2 l1,
    Nat.cast_mul, ← Nat.cast_pow, ← idx_pi (Ideal.span {β}) (((IntegralVectorLattice F J).map (mu ((N : F) * c⁻¹))).comap (io 1)) fun y => ?_,
    ← AddSubgroup.relIndex_top_right, AddSubgroup.relIndex_comap]
  · congr 3
    ext x
    rw [mem_integralVectorLattice]
    constructor
    · intro hx; obtain ⟨u, rfl⟩ := hx.ex; exact ⟨u, trivial, funext (io1 u)⟩
    · rintro ⟨u, -, rfl⟩ j; rw [io1]; exact (u j).isIntegral_coe
  · simp only [Ideal.mem_span_singleton]
    constructor
    · rintro ⟨u, hu, e⟩ j
      exact ⟨⟨_, (mem_integralVectorLattice u).1 hu j⟩, RingOfIntegers.ext (((io1 y j).symm.trans (congrFun e j).symm).trans
        (by rw [← hβ]; rfl))⟩
    · intro h
      choose u hu using h
      exact ⟨_, (mem_integralVectorLattice _).2 (VI_coe_ringOfIntegers u), funext fun j => by rw [io1, hu j, ← hβ]; rfl⟩
  · constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, (mem_integralVectorLattice u).1 hu, e u⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨_, ⟨u, (mem_integralVectorLattice u).2 hu, rfl⟩, e u⟩
theorem Hy.conj_gaussSum_pow_four : (starRingEnd ℂ) (sm N (gg S a b c) ^ 4) = sm N (gg S a b c) ^ 4 := by
  have := finite_residueRing (F := F) H.N0
  have := Fintype.ofFinite (J → IntegersModSquare₃ F N)
  obtain ⟨p, q, r, s, hs⟩ := Nat.sum_four_squares (N ^ 4 - 1)
  have hs' : p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 + 1 = N ^ 4 := by have := Nat.pow_pos (n := 4) H.N0; omega
  have hF : (p : F) ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 + 1 = N ^ 4 := by exact_mod_cast hs'
  have hZ : (p : ℤ) ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 + 1 = N ^ 4 := by exact_mod_cast hs'
  have kill (y : J → 𝓞 F) : ((N : F) ^ 4) • io N y ∈ LL J a b := by
    have := H.mN _ ((VI_natCast_smul_io H.N0 y).smul ((isIntegral_int_natCast N).mul (isIntegral_int_natCast N)))
    rwa [smul_smul, smul_smul, show (N : F) * (N * N) * N = N ^ 4 by ring] at this
  rw [sm, finsum_eq_sum_of_fintype]
  refine four _ p q r s (fun x => ?_) fun x y z t => ?_
  · obtain ⟨y, rfl⟩ := residueMap_surjective₂ N x
    rw [hZ, ← map_zsmul, residueMap_eq_zero_iff₆ H.N0]
    refine ⟨_, (VI_natCast_smul_io H.N0 y).smul ((isIntegral_int_natCast N).mul (isIntegral_int_natCast N)), ?_⟩
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul F, smul_smul, smul_smul]; congr 1; push_cast; ring
  obtain ⟨x, rfl⟩ := residueMap_surjective₂ N x
  obtain ⟨y, rfl⟩ := residueMap_surjective₂ N y
  obtain ⟨z, rfl⟩ := residueMap_surjective₂ N z
  obtain ⟨t, rfl⟩ := residueMap_surjective₂ N t
  simp only [← map_zsmul, ← map_sub, ← map_add, H.per.periodic_lift_residueMap H.N0]
  simp only [map_nsmul, map_sub, map_add, natCast_zsmul]
  have kx := kill x; have ky := kill y; have kz := kill z; have kt := kill t
  have ix := VI_natCast_smul_io H.N0 x; have iy := VI_natCast_smul_io H.N0 y; have iz := VI_natCast_smul_io H.N0 z; have it := VI_natCast_smul_io H.N0 t
  generalize io N x = x at *; generalize io N y = y at *; generalize io N z = z at *; generalize io N t = t at *
  have n {x} (k : ℕ) (h : x ∈ LL J a b) := (LL J a b).nsmul_mem h k
  have sb {x y} (h : x ∈ LL J a b) (h' : y ∈ LL J a b) := (LL J a b).sub_mem h h'
  have ad {x y} (h : x ∈ LL J a b) (h' : y ∈ LL J a b) := (LL J a b).add_mem h h'
  have key : (p • x - q • y - r • z - s • t ∈ LL J a b ∧ q • x + p • y - s • z + r • t ∈ LL J a b ∧
      r • x + s • y + p • z - q • t ∈ LL J a b ∧ s • x - r • y + q • z + p • t ∈ LL J a b) ↔
      (x ∈ LL J a b ∧ y ∈ LL J a b ∧ z ∈ LL J a b ∧ t ∈ LL J a b) := by
    constructor
    · rintro ⟨e1, e2, e3, e4⟩
      rw [← hF] at kx ky kz kt
      refine ⟨?_, ?_, ?_, ?_⟩
      · convert sb (sb (sb (sb kx (n p e1)) (n q e2)) (n r e3)) (n s e4) using 1; module
      · convert ad (sb (sb (ad ky (n q e1)) (n p e2)) (n s e3)) (n r e4) using 1; module
      · convert sb (sb (ad (ad kz (n r e1)) (n s e2)) (n p e3)) (n q e4) using 1; module
      · convert sb (ad (sb (ad kt (n s e1)) (n r e2)) (n q e3)) (n p e4) using 1; module
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨sb (sb (sb (n _ h1) (n _ h2)) (n _ h3)) (n _ h4), ad (sb (ad (n _ h1) (n _ h2)) (n _ h3)) (n _ h4),
        sb (ad (ad (n _ h1) (n _ h2)) (n _ h3)) (n _ h4), ad (ad (sb (n _ h1) (n _ h2)) (n _ h3)) (n _ h4)⟩
  have g4 (x y z t : J → F) : gg S a b c x * gg S a b c y * gg S a b c z * gg S a b c t =
      if x ∈ LL J a b ∧ y ∈ LL J a b ∧ z ∈ LL J a b ∧ t ∈ LL J a b then e1 (a / c * (GramQuadraticForm S x + GramQuadraticForm S y + GramQuadraticForm S z + GramQuadraticForm S t)) else 0 := by
    simp only [gg, ch, mul_add, e1_add, ite_and]
    split_ifs <;> simp
  rw [g4, g4]
  simp only [key]
  split_ifs
  · rw [e1_conj]
    refine e1_congr (isI ((H.Na.mul H.IsIntegralMulInvC).mul ((((ix.Q (S := S)).add (iy.Q (S := S))).add (iz.Q (S := S))).add (it.Q (S := S)))) ?_)
    simp only [GramQuadraticForm, ← Nat.cast_smul_eq_nsmul F, mulVec_add, mulVec_sub, mulVec_smul, dotProduct_add, dotProduct_sub, dotProduct_smul,
      add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    linear_combination (a / c * (x ⬝ᵥ S.map Int.cast *ᵥ x + y ⬝ᵥ S.map Int.cast *ᵥ y + z ⬝ᵥ S.map Int.cast *ᵥ z +
      t ⬝ᵥ S.map Int.cast *ᵥ t)) * hF
  · simp
end SolubleTowers.H.QuadraticGaussSums
end
end
section
open NumberField IsDedekindDomain Matrix Complex
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.H.QuadraticGaussSums
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
variable {F : Type} [Field F] [NumberField F] {J : Type} [Fintype J] (S : Matrix J J ℤ)
variable [IsTotallyReal F]
theorem complex_norm_eq_prod_realPlaces (a : F) : ((Algebra.norm ℚ a : ℚ) : ℂ) = ∏ w : RP F, (reE w a : ℂ) := by
  have hb : Function.Bijective fun w : RP F => (w.1.embedding : F →+* ℂ) := by
    constructor
    · intro w w' h
      refine Subtype.ext ?_
      have := congrArg InfinitePlace.mk h
      simpa using this
    · intro φ
      have hw : (InfinitePlace.mk φ).IsReal := IsTotallyReal.isReal _
      exact ⟨⟨_, hw⟩, InfinitePlace.embedding_mk_eq_of_isReal (InfinitePlace.isReal_mk_iff.1 hw)⟩
  have h := Algebra.norm_eq_prod_embeddings ℚ ℂ a
  rw [← (RingHom.equivRatAlgHom F ℂ).prod_comp, ← (Equiv.ofBijective _ hb).prod_comp] at h
  have r (w : RP F) : ((reE w a : ℝ) : ℂ) = w.1.embedding a := InfinitePlace.embedding_of_isReal_apply w.2 a
  simp only [r]
  simpa using h
theorem quadraticForm_eightfold_eq_sum {R : Type} [CommRing R] {r : ℕ} (S : Matrix (Fin r) (Fin r) ℤ) (x : Fin r × Fin 8 → R) :
    x ⬝ᵥ ((S8 S).map (Int.cast : ℤ → R)) *ᵥ x = ∑ k, (fun i => x (i, k)) ⬝ᵥ (S.map (Int.cast : ℤ → R)) *ᵥ fun i => x (i, k) := by
  simp only [dotProduct, mulVec, map_apply, S8, blockDiagonal_apply, Fintype.sum_prod_type, apply_ite (Int.cast : ℤ → R),
    Int.cast_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact Finset.sum_comm
theorem pd8 {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ} (h : IsPosDefIntMatrix S) : IsPosDefIntMatrix (S8 S) := by
  obtain ⟨h1, h2⟩ := posDef_iff_dotProduct_mulVec.1 h
  refine posDef_iff_dotProduct_mulVec.2 ⟨?_, fun x hx => ?_⟩
  · ext ⟨i, k⟩ ⟨j, l⟩
    have := congrFun (congrFun h1 i) j
    simp only [conjTranspose_apply, map_apply, star_trivial, S8, blockDiagonal_apply] at this ⊢
    by_cases e : k = l
    · simp [e, this]
    · simp [e, Ne.symm e]
  · obtain ⟨⟨i, k⟩, hi⟩ := Function.ne_iff.1 hx
    rw [star_trivial, quadraticForm_eightfold_eq_sum]
    refine Finset.sum_pos' (fun l _ => ?_) ⟨k, Finset.mem_univ _, h2 (Function.ne_iff.2 ⟨i, hi⟩)⟩
    by_cases e : (fun i => x (i, l)) = 0
    · simp [e]
    · exact (h2 e).le
theorem e1_sum {ι : Type} (s : Finset ι) (f : ι → F) : e1 (∑ i ∈ s, f i) = ∏ i ∈ s, e1 (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [e1_zero]
  | insert i s h ih => rw [Finset.sum_insert h, Finset.prod_insert h, e1_add, ih]
theorem sm8 {r N : ℕ} (S : Matrix (Fin r) (Fin r) ℤ) (h : 0 < N) (a b c : F) : sm N (gg (S8 S) a b c) = sm N (gg S a b c) ^ 8 := by
  have := finite_residueRing (F := F) h
  have := Fintype.ofFinite (IntegersModSquare₃ F N)
  rw [sm, sm, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Fintype.sum_pow]
  refine Fintype.sum_equiv (((Equiv.prodComm _ _).arrowCongr (Equiv.refl _)).trans (Equiv.curry _ _ _)) _ _ fun x => ?_
  change _ = ∏ k, gg S a b c fun i => lf N x (i, k)
  generalize lf N x = y
  simp only [gg, Finset.prod_mul_distrib, ← e1_sum, GramQuadraticForm, quadraticForm_eightfold_eq_sum, Finset.mul_sum, ch, Finset.prod_boole]
  congr 1
  refine (if_congr ?_ rfl rfl).trans (ite_eq_ite _ _ _ |>.2 trivial)
  exact ⟨fun h k _ => ⟨fun i => h.1 _, fun i => h.2 _⟩, fun h => ⟨fun p => (h p.2 (Finset.mem_univ _)).1 p.1,
    fun p => (h p.2 (Finset.mem_univ _)).2 p.1⟩⟩
theorem lvO : HasSomeSchwartzLevel (ch (IntegralVectorLattice F J)) := ⟨1, hasSchwartzLevel_iff.2 ⟨one_pos, fun x hx => by
  by_contra h; simp at h; simp [ch, mem_integralVectorLattice, h] at hx, fun x u hu => by
  simp only [ch, Nat.cast_one, one_smul, (IntegralVectorLattice F J).add_mem_cancel_right ((mem_integralVectorLattice u).2 hu)]⟩⟩
theorem arith {r : ℕ} {τ κ ν ρ s 𝔑 β i P : ℝ} (hτ : 0 ≤ τ) (hκ : 0 < κ) (hP : 0 < P) (h1 : ρ ^ 4 = s * (β ^ (8 * r) * i))
    (h2 : s * 𝔑 ^ (8 * r) = (P ^ (8 * r)) ^ 2) (h3 : 𝔑 = P * τ) (h4 : β * |ν| = P) (h5 : κ ^ 2 * i = 1) :
    τ ^ (4 * r) * (κ / P ^ (8 * r) * ν ^ (4 * r) * ρ ^ 2) = 1 := by
  have hν : 0 ≤ ν ^ (4 * r) := Even.pow_nonneg ⟨2 * r, by ring⟩ _
  refine (pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero).1 ?_
  have h6 : β ^ (8 * r) * ν ^ (8 * r) = P ^ (8 * r) := by rw [← h4, mul_pow, Even.pow_abs ⟨4 * r, by ring⟩]
  rw [h3, mul_pow] at h2
  have e (x : ℝ) : x ^ (8 * r) = (x ^ (4 * r)) ^ 2 := by ring
  rw [e τ] at h2
  rw [e ν] at h6
  have hQ : 0 < P ^ (8 * r) := by positivity
  generalize P ^ (8 * r) = Q at *
  generalize τ ^ (4 * r) = T at *
  generalize ν ^ (4 * r) = V at *
  generalize β ^ (8 * r) = B at *
  have h7 : s * T ^ 2 = Q := mul_left_cancel₀ hQ.ne' (by linear_combination h2)
  field_simp
  linear_combination T ^ 2 * κ ^ 2 * V ^ 2 * h1 + s * T ^ 2 * B * V ^ 2 * h5 + B * V ^ 2 * h7 + Q * h6
theorem main1 {r N : ℕ} {S : Matrix (Fin r) (Fin r) ℤ} (hS : IsPosDefIntMatrix S) (hP : P1 (F := F) (S8 S)) {κ : ℝ} (hQ : P2 (F := F) (S8 S) (4 * r) κ)
    (hκ : 0 < κ) (hi : κ ^ 2 * ((IntegralVectorLattice F _).relIndex (DualIntegralVectorLattice F (S8 S)) : ℝ) = 1) {γ : GL (Fin 2) F} (h : γ.val.det = 1)
    (H : Hy (γ.val 0 0) (γ.val 0 1) (γ.val 1 0) (γ.val 1 1) N)
    (hD : ∀ u ∈ DualIntegralVectorLattice F (S8 S), γ.val 1 0 • u ∈ LL _ (γ.val 0 0) (γ.val 0 1) ∧ IsIntegral ℤ (γ.val 0 0 * γ.val 1 0 * GramQuadraticForm (S8 S) u))
    {τ : ℝ} (hτ : 0 ≤ τ) (𝔞 : Ideal (𝓞 F))
    (h𝔞 : ∀ y : 𝓞 F, (IsIntegral ℤ (γ.val 0 0 * (y / N)) ∧ IsIntegral ℤ (γ.val 0 1 * (y / N))) ↔ y ∈ 𝔞)
    (hn : (Ideal.absNorm 𝔞 : ℝ) = (N : ℝ) ^ Module.finrank ℚ F * τ) {z : Pt F} (hz : Up z) :
    (τ : ℂ) ^ (4 * r) * ser (cf (S8 S) (ch (LL _ (γ.val 0 0) (γ.val 0 1)))) (act (re2 γ) z) =
      jk (4 * r) (re2 γ) z * ser (cf (S8 S) (ch (IntegralVectorLattice F _))) z := by
  have e : tw (S8 S) 1 (γ.val 0 0 / γ.val 1 0) (ch (LL _ (γ.val 0 0) (γ.val 0 1))) = gg (S8 S) (γ.val 0 0) (γ.val 0 1) (γ.val 1 0) := by
    funext x; simp [tw, gg]
  rw [(fwd1 _ hP hQ h H.c0 ⟨N, H.hasSchwartzLevel_characteristic⟩ (e ▸ H.hasSchwartzLevel_auxFunction) hz).2, e, funext (H.coef (pd8 hS) hD), ser_smul _ hP _ lvO hz]
  have p := H.gaussSum_parseval hD
  have c1 := count1 H.N0 _ H.mN 𝔞 (J := Fin r × Fin 8) fun y =>
    ⟨fun h j => (h𝔞 _).1 ⟨h.1 j, h.2 j⟩, fun h => ⟨fun j => ((h𝔞 _).2 (h j)).1, fun j => ((h𝔞 _).2 (h j)).2⟩⟩
  obtain ⟨β, hβ⟩ : ∃ β : 𝓞 F, (β : F) = N * (γ.val 1 0)⁻¹ := ⟨⟨_, H.IsIntegralMulInvC⟩, rfl⟩
  obtain ⟨ρ, hρ⟩ := conj_eq_iff_real.1 (H.conj_gaussSum_pow_four (S := S))
  have g8 : sm N (gg (S8 S) (γ.val 0 0) (γ.val 0 1) (γ.val 1 0)) = (ρ : ℂ) ^ 2 := by rw [sm8 S H.N0, ← hρ]; ring
  rw [H.idx hD β hβ, g8, count H.N0 _ H.mN, map_pow, conj_ofReal] at p
  rw [count H.N0 _ H.mN] at c1
  have hJ : Fintype.card (Fin r × Fin 8) = 8 * r := by simp [mul_comm]
  have hI : (∏ w' : RP F, (reE w' (γ.val 1 0) : ℂ) / I) ^ (4 * r) = (((Algebra.norm ℚ (γ.val 1 0) : ℚ) : ℝ) : ℂ) ^ (4 * r) := by
    rw [Finset.prod_div_distrib, ← complex_norm_eq_prod_realPlaces, div_pow, ← Finset.prod_pow, pow_mul I]; simp
  rw [hJ, pow_mul (N : ℂ)] at c1
  rw [hJ] at p
  have h4 : (Ideal.absNorm (Ideal.span {β}) : ℝ) * |((Algebra.norm ℚ (γ.val 1 0) : ℚ) : ℝ)| = (N : ℝ) ^ Module.finrank ℚ F := by
    have : Algebra.norm ℚ (β : F) * Algebra.norm ℚ (γ.val 1 0) = (N : ℚ) ^ Module.finrank ℚ F := by
      rw [← map_mul, hβ, inv_mul_cancel_right₀ H.c0, ← Algebra.norm_algebraMap]; simp
    rw [← Algebra.coe_norm_int] at this
    rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs, ← abs_mul, ← abs_of_nonneg (a := (N : ℝ) ^ _) (by positivity)]
    congr 1
    exact_mod_cast this
  have := arith (r := r) (ρ := ρ) (s := ((pr N).ker.relIndex ((LL (Fin r × Fin 8) (γ.val 0 0) (γ.val 0 1)).comap (io N)) : ℕ)) hτ hκ
    (by have := H.N0; positivity) (by rw [← pow_add] at p; exact_mod_cast p) (by exact_mod_cast c1) hn h4 hi
  have := congrArg (fun x : ℝ => (x : ℂ)) this
  rw [g8, hI, hJ, pow_mul (N : ℂ)]
  push_cast at this ⊢
  linear_combination jk (4 * r) (re2 γ) z * ser (cf (S8 S) (ch (IntegralVectorLattice F _))) z * this
theorem main0 (hP : P1 (F := F) S) {γ : GL (Fin 2) F} (h : γ.val.det = 1) (hc : γ.val 1 0 = 0)
    (hb : IsIntegral ℤ (γ.val 0 1 * γ.val 1 1)) {r : ℕ} {z : Pt F} (hz : Up z) :
    ((|Algebra.norm ℚ (γ.val 1 1)| : ℚ) : ℂ) ^ (4 * r) * ser (cf S (ch (LL _ (γ.val 0 0) (γ.val 0 1)))) (act (re2 γ) z) =
      jk (4 * r) (re2 γ) z * ser (cf S (ch (IntegralVectorLattice F _))) z := by
  have hd : γ.val 0 0 * γ.val 1 1 = 1 := by simpa [hc] using entries_det_eq_one h
  have ha : γ.val 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hd
  have hd' : (γ.val 0 0)⁻¹ = γ.val 1 1 := inv_eq_of_mul_eq_one_right hd
  have m (x : J → F) : x ∈ LL J (γ.val 0 0) (γ.val 0 1) ↔ γ.val 0 0 • x ∈ IntegralVectorLattice F J := by
    rw [mem_integralVectorLattice]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    have := h.smul hb
    rwa [smul_smul, mul_assoc, mul_comm (γ.val 1 1), hd, mul_one] at this
  have l : HasSomeSchwartzLevel (ch (LL J (γ.val 0 0) (γ.val 0 1))) := by
    convert hasLevel_twist S 0 (inv_ne_zero ha) (lvO (F := F) (J := J)) using 1
    funext x; simp [tw, ch, m, e1_zero]
  rw [(fwd0 S hP h hc l hz).2]
  congr 1
  · rw [← Rat.cast_pow, Even.pow_abs ⟨2 * r, by ring⟩, Rat.cast_pow, complex_norm_eq_prod_realPlaces, jk]; simp [automorphyFactor_eq_of_det_one h, hc]
  · congr 2
    funext x
    simp only [tw, ch, m, smul_inv_smul₀ ha]
    split_ifs with hx
    · rw [one_mul]
      refine e1_int (isI (hb.mul (((mem_integralVectorLattice x).1 hx).Q (S := S))) ?_)
      rw [gramQuadraticForm_smul, ← hd']; field_simp
    · simp
end SolubleTowers.H.QuadraticGaussSums
end
end
section
open NumberField IsDedekindDomain Matrix Complex
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.H.QuadraticGaussSums
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
variable {F : Type} [Field F] [NumberField F] {J : Type} [Fintype J] (S : Matrix J J ℤ)
theorem int_iff (x : F) : IsIntegral ℤ x ↔ ∀ w : FinitePlace F, w x ≤ 1 := by
  constructor
  · intro h w
    rw [← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one F w.maximalIdeal (⟨x, h⟩ : 𝓞 F)
  · intro h
    obtain ⟨y, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one F x (R := 𝓞 F) fun v => by
      have := h (FinitePlace.mk v)
      rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at this
      exact (WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal v)).1 (by exact_mod_cast this)
    exact y.isIntegral_coe
theorem ev_alg (w : FinitePlace F) (x : F) : ‖ev w.maximalIdeal (algebraMap F (FiniteAdeles₄ F) x)‖ = w x :=
  FinitePlace.norm_embedding_eq w x
def ta (t : (FiniteAdeles₄ F)ˣ) (w : FinitePlace F) : ℝ := ‖ev w.maximalIdeal t.val‖
theorem abs_mul_norm_component_inv (t : (FiniteAdeles₄ F)ˣ) (w : FinitePlace F) : ta t w * ‖ev w.maximalIdeal t⁻¹.val‖ = 1 := by
  rw [ta, ← norm_mul, ← map_mul]; simp
theorem zero_lt_ta (t : (FiniteAdeles₄ F)ˣ) (w : FinitePlace F) : 0 < ta t w :=
  (norm_nonneg _).lt_of_ne' (left_ne_zero_of_mul_eq_one (abs_mul_norm_component_inv t w))
theorem ab_eq (t : (FiniteAdeles₄ F)ˣ) : ab t = ∏ᶠ w, ta t w := (finprod_comp_equiv FinitePlace.equivHeightOneSpectrum).symm
theorem lat_eq (t : (FiniteAdeles₄ F)ˣ) (R : AddSubgroup (J → F)) (h : ∀ x, x ∈ R ↔ ∀ j w, ta t w * w (x j) ≤ 1) : lat J t = ch R := by
  funext x
  simp only [lat, ch, h, ← FinitePlace.equivHeightOneSpectrum.forall_congr_right, map_mul, norm_mul, ← ev_alg, ta]
  rfl
theorem loc {N : ℕ} {t : (FiniteAdeles₄ F)ˣ} {γ : GL (Fin 2) F} (h : γ.val.det = 1) (hK : K0 N ((ι γ)⁻¹ * dd t t⁻¹)) (w : FinitePlace F) :
    w (γ.val 0 0) ≤ ta t w ∧ w (γ.val 0 1) ≤ ta t w ∧ w (γ.val 1 0) * ta t w ≤ w N ∧ w (γ.val 1 1) * ta t w ≤ 1 := by
  have hi : (γ⁻¹).val = !![γ.val 1 1, -γ.val 0 1; -γ.val 1 0, γ.val 0 0] := by
    rw [coe_units_inv, Matrix.inv_def, h, adjugate_fin_two]; simp
  have e : ((ι γ)⁻¹ * dd t t⁻¹).val = !![algebraMap F _ (γ.val 1 1) * t.val, algebraMap F _ (-γ.val 0 1) * t⁻¹.val;
      algebraMap F _ (-γ.val 1 0) * t.val, algebraMap F _ (γ.val 0 0) * t⁻¹.val] := by
    rw [← map_inv, Units.val_mul]
    change (γ⁻¹).val.map (algebraMap F (FiniteAdeles₄ F)) * !![t.val, 0; 0, t⁻¹.val] = _
    rw [hi]
    ext i j : 2
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]
  obtain ⟨h1, h2⟩ := hK
  have a1 := h1 1 1 w.maximalIdeal
  have a2 := h1 0 1 w.maximalIdeal
  have a3 := h2 w.maximalIdeal
  have a4 := h1 0 0 w.maximalIdeal
  have hN : ‖(N : AdelicSymplecticBasics.Fv F w.maximalIdeal)‖ = w N := by rw [← ev_alg]; simp
  have p := zero_lt_ta t w
  rw [e] at a1 a2 a3 a4
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, map_mul, norm_mul, ev_alg, map_neg_eq_map,
    eq_inv_of_mul_eq_one_right (abs_mul_norm_component_inv t w), hN, ← div_eq_mul_inv, div_le_one p] at a1 a2 a3 a4
  exact ⟨a1, a2, a3, a4⟩
theorem sub_le (w : FinitePlace F) (x y : F) : w (x - y) ≤ max (w x) (w y) := by
  simpa [sub_eq_add_neg] using FinitePlace.add_le w x (-y)
variable [IsTotallyReal F]
theorem thK' (hP : ThP) : ThK := by
  intro F _ _ _ r S hS
  obtain ⟨p1, κ, hκ, hi, p2⟩ := hP F (Fin r × Fin 8) (S8 S) (4 * r) (pd8 hS) (by simp; ring)
  have p1' : P1 (F := F) (S8 S) := fun φ h => (p1 φ h).2
  obtain ⟨n, hn⟩ : ∃ n, n = (IntegralVectorLattice F (Fin r × Fin 8)).relIndex (DualIntegralVectorLattice F (S8 S)) := ⟨_, rfl⟩
  have n0 : n ≠ 0 := fun e => by simp [← hn, e] at hi
  have n1 : (n : F) ≠ 0 := by exact_mod_cast n0
  have hnD : ∀ u ∈ DualIntegralVectorLattice F (S8 S), IsIntegralVector₈ ((n : F) • u) := fun u hu => by
    rw [← mem_integralVectorLattice, Nat.cast_smul_eq_nsmul, hn]; exact AddSubgroup.nsmul_relIndex_mem _ hu
  refine ⟨n ^ 2, by positivity, fun t γ h hK z hz => ?_⟩
  have L := loc h hK
  have hd := entries_det_eq_one h
  have tp := zero_lt_ta t
  have wn (w : FinitePlace F) : 0 < w ((n ^ 2 : ℕ) : F) := FinitePlace.pos_iff.2 (by exact_mod_cast pow_ne_zero 2 n0)
  have wn' (w : FinitePlace F) : w ((n ^ 2 : ℕ) : F) ≤ 1 := (int_iff _).1 (isIntegral_int_natCast _) w
  have k {x : F} (hx : ∀ w : FinitePlace F, w x ≤ ta t w) : IsIntegral ℤ (x * γ.val 1 0 / (n ^ 2 : ℕ)) ∧ IsIntegral ℤ (x * γ.val 1 1) := by
    refine ⟨(int_iff _).2 fun w => ?_, (int_iff _).2 fun w => ?_⟩
    · rw [map_div₀, map_mul, div_le_one (wn w), mul_comm]
      exact (mul_le_mul_of_nonneg_left (hx w) (apply_nonneg _ _)).trans (L w).2.2.1
    · rw [map_mul, mul_comm]
      exact (mul_le_mul_of_nonneg_left (hx w) (apply_nonneg _ _)).trans (L w).2.2.2
  have ka := k fun w => (L w).1
  have kb := k fun w => (L w).2.1
  have mx (w : FinitePlace F) : ta t w * max (w (γ.val 1 0)) (w (γ.val 1 1)) = 1 := by
    obtain ⟨l1, l2, l3, l4⟩ := L w
    rw [mul_max_of_nonneg _ _ (tp w).le]
    refine le_antisymm (max_le (by linarith [wn' w]) (by linarith)) ?_
    have := sub_le w (γ.val 0 0 * γ.val 1 1) (γ.val 0 1 * γ.val 1 0)
    rw [hd, map_one, map_mul, map_mul, max_comm] at this
    exact this.trans (max_le_max (mul_le_mul_of_nonneg_right l2 (apply_nonneg _ _)) (mul_le_mul_of_nonneg_right l1 (apply_nonneg _ _)))
  have l1 : lat (Fin r × Fin 8) (1 : (FiniteAdeles₄ F)ˣ) = ch (IntegralVectorLattice F _) := lat_eq _ _ fun x => by simp [mem_integralVectorLattice, IsIntegralVector₈, int_iff, ta]
  have l2 : lat (Fin r × Fin 8) t = ch (LL _ (γ.val 0 0) (γ.val 0 1)) := lat_eq _ _ fun x => by
    constructor
    · rintro ⟨h1, h2⟩ j w
      have a1 : w (γ.val 0 0 * x j) ≤ 1 := (int_iff _).1 (h1 j) w
      have a2 : w (γ.val 0 1 * x j) ≤ 1 := (int_iff _).1 (h2 j) w
      have := sub_le w (γ.val 1 1 * (γ.val 0 0 * x j)) (γ.val 1 0 * (γ.val 0 1 * x j))
      rw [show γ.val 1 1 * (γ.val 0 0 * x j) - γ.val 1 0 * (γ.val 0 1 * x j) = x j by linear_combination x j * hd, map_mul,
        map_mul w (γ.val 1 0), max_comm] at this
      rw [← mx w]
      exact mul_le_mul_of_nonneg_left (this.trans (max_le_max (mul_le_of_le_one_right (apply_nonneg _ _) a2)
        (mul_le_of_le_one_right (apply_nonneg _ _) a1))) (tp w).le
    · intro hx
      refine ⟨fun j => (int_iff _).2 fun w => ?_, fun j => (int_iff _).2 fun w => ?_⟩
      · rw [Pi.smul_apply, smul_eq_mul, map_mul]
        exact (mul_le_mul_of_nonneg_right (L w).1 (apply_nonneg _ _)).trans (hx j w)
      · rw [Pi.smul_apply, smul_eq_mul, map_mul]
        exact (mul_le_mul_of_nonneg_right (L w).2.1 (apply_nonneg _ _)).trans (hx j w)
  rw [l1, l2, ab_eq]
  by_cases hc : γ.val 1 0 = 0
  · have d0 : γ.val 1 1 ≠ 0 := fun e => by simp [e, hc] at hd
    rw [← main0 _ p1' h hc kb.2 hz, finprod_congr (g := fun w : FinitePlace F => (w (γ.val 1 1))⁻¹) fun w =>
      eq_inv_of_mul_eq_one_left (by simpa [hc] using mx w), finprod_inv_distrib, FinitePlace.prod_eq_inv_abs_norm d0]
    congr 2
    rw [Rat.cast_inv, inv_inv]; norm_cast
  obtain ⟨m1, q1, i1⟩ := ex_den (γ.val 0 0)
  obtain ⟨m2, q2, i2⟩ := ex_den (γ.val 1 0)
  obtain ⟨m3, q3, i3⟩ := ex_den (γ.val 1 1)
  obtain ⟨m4, q4, i4⟩ := ex_den (γ.val 1 0)⁻¹
  have H : Hy (γ.val 0 0) (γ.val 0 1) (γ.val 1 0) (γ.val 1 1) (m1 * m2 * m3 * m4) :=
    ⟨hd, isI (ka.1.mul (isIntegral_int_natCast (n ^ 2))) (by push_cast; field_simp), isI (kb.1.mul (isIntegral_int_natCast (n ^ 2))) (by push_cast; field_simp), kb.2, hc,
      by positivity, isI (i1.mul (isIntegral_int_natCast (m2 * m3 * m4))) (by push_cast; ring), isI (i2.mul (isIntegral_int_natCast (m1 * m3 * m4))) (by push_cast; ring),
      isI (i3.mul (isIntegral_int_natCast (m1 * m2 * m4))) (by push_cast; ring), isI (i4.mul (isIntegral_int_natCast (m1 * m2 * m3))) (by push_cast; ring)⟩
  generalize m1 * m2 * m3 * m4 = N at H
  have N0 : (N : F) ≠ 0 := by exact_mod_cast H.N0.ne'
  obtain ⟨c', hc'⟩ : ∃ β : 𝓞 F, (β : F) = N * γ.val 1 0 := ⟨⟨_, H.IsIntegralMulC⟩, rfl⟩
  obtain ⟨d', hd'⟩ : ∃ β : 𝓞 F, (β : F) = N * γ.val 1 1 := ⟨⟨_, H.IsIntegralMulD⟩, rfl⟩
  have c0 : (c' : F) ≠ 0 := hc' ▸ mul_ne_zero N0 hc
  refine main1 hS p1' p2 hκ hi h H (fun u hu => ⟨⟨?_, ?_⟩, ?_⟩) (finprod_nonneg fun w => (tp w).le) (Ideal.span {c', d'})
    (fun y => ?_) ?_ hz
  · convert (hnD u hu).smul (ka.1.mul (isIntegral_int_natCast n)) using 1
    rw [smul_smul, smul_smul]; congr 1; push_cast; field_simp
  · convert (hnD u hu).smul (kb.1.mul (isIntegral_int_natCast n)) using 1
    rw [smul_smul, smul_smul]; congr 1; push_cast; field_simp
  · refine isI (ka.1.mul ((hnD u hu).Q (S := S8 S))) ?_
    rw [gramQuadraticForm_smul]; push_cast; field_simp
  · rw [Ideal.mem_span_pair]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨p, hp⟩ : ∃ β : 𝓞 F, (β : F) = γ.val 0 0 * (y / N) := ⟨⟨_, h1⟩, rfl⟩
      obtain ⟨q, hq⟩ : ∃ β : 𝓞 F, (β : F) = γ.val 0 1 * (y / N) := ⟨⟨_, h2⟩, rfl⟩
      refine ⟨-q, p, RingOfIntegers.ext ?_⟩
      change -(q : F) * c' + p * d' = y
      rw [hp, hq, hc', hd']; field_simp
      linear_combination (y : F) * hd
    · rintro ⟨p, q, rfl⟩
      have e : ((p * c' + q * d' : 𝓞 F) : F) / N = p * γ.val 1 0 + q * γ.val 1 1 := by
        change ((p : F) * c' + q * d') / N = _
        rw [hc', hd']; field_simp
      rw [e]
      exact ⟨isI ((H.ac.mul p.isIntegral_coe).add (H.ad.mul q.isIntegral_coe)) (by ring),
        isI ((H.bc.mul p.isIntegral_coe).add (H.bd.mul q.isIntegral_coe)) (by ring)⟩
  · have a := absNorm_mul_finprod_finitePlace_eq_one (x := ![c', d']) (fun e => c0 (by simpa using congrFun e 0))
    have s (w : FinitePlace F) : (⨆ i, w (![c', d'] i : 𝓞 F)) = max (w c') (w d') := by
      refine le_antisymm (ciSup_le fun i => ?_) (max_le (Finite.le_ciSup_of_le 0 le_rfl) (Finite.le_ciSup_of_le 1 le_rfl))
      fin_cases i <;> simp
    rw [Matrix.range_cons_cons_empty, finprod_congr s] at a
    have f2 : (fun w : FinitePlace F => max (w c') (w d')).HasFiniteMulSupport :=
      (FinitePlace.hasFiniteMulSupport c0).subset fun w hw e => hw (by
        have e' : w c' = 1 := e
        simp only [e']; exact max_eq_left ((int_iff _).1 d'.isIntegral_coe w))
    have e (w : FinitePlace F) : ta t w = w N * (max (w c') (w d'))⁻¹ := by
      have wN : 0 < w N := FinitePlace.pos_iff.2 N0
      rw [hc', hd', map_mul, map_mul, ← mul_max_of_nonneg _ _ wN.le, mul_inv, mul_inv_cancel_left₀ wN.ne']
      exact eq_inv_of_mul_eq_one_left (mx w)
    have nN : Algebra.norm ℚ (N : F) = (N : ℚ) ^ Module.finrank ℚ F := by rw [← Algebra.norm_algebraMap]; simp
    rw [finprod_congr e, finprod_mul_distrib (g := fun w : FinitePlace F => (max (w c') (w d'))⁻¹) (FinitePlace.hasFiniteMulSupport N0) f2.inv, finprod_inv_distrib,
      FinitePlace.prod_eq_inv_abs_norm N0, nN, eq_inv_of_mul_eq_one_left a, abs_of_nonneg (by positivity)]
    have : (N : ℝ) ≠ 0 := by exact_mod_cast H.N0.ne'
    push_cast
    field_simp
end SolubleTowers.H.QuadraticGaussSums
theorem SolubleTowers.H.thA (hP : SolubleTowers.H.ThP) : SolubleTowers.H.ThetaSeriesSL2Stable := SolubleTowers.H.QuadraticGaussSums.thetaSeriesSL2Stable_of_hypothesis hP
theorem SolubleTowers.H.thK (hP : SolubleTowers.H.ThP) : SolubleTowers.H.ThK := SolubleTowers.H.QuadraticGaussSums.thK' hP
end
end
section
open Matrix Complex
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.H
namespace MatrixExponentialEntries
theorem cdet_fin_two {A : Type} [Ring A] [Algebra ℂ A] (E : Fin 2 → Fin 2 → A) (u : ℂ) : RamanujanSelberg.capelliColumnDet E u =
    (E 0 0 + algebraMap ℂ A (u + 1 / 2)) * (E 1 1 + algebraMap ℂ A (u - 1 / 2)) - E 1 0 * E 0 1 := by
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hl : List.finRange 2 = [0, 1] := by decide
  have e2 : u + (((2 : ℕ) : ℂ) - 1) / 2 - ((((1 : Fin 2).val : ℕ)) : ℂ) = u - 1 / 2 := by norm_num; ring
  have e3 : u + (((2 : ℕ) : ℂ) - 1) / 2 - ((((0 : Fin 2).val : ℕ)) : ℂ) = u + 1 / 2 := by norm_num
  simp only [RamanujanSelberg.capelliColumnDet, hu, hl, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, e2, e3]
  rw [Finset.sum_pair (by decide)]
  simp [Equiv.Perm.sign_swap, sub_eq_add_neg]
theorem alg {V : Type} [AddCommGroup V] [Module ℂ V] (E : Fin 2 → Fin 2 → Module.End ℂ V) (hE : UnitaryBaseChange.ChevalleyEilenbergAlgebra.SatisfiesGLCommutationRelations E) (f : V) (k u : ℂ)
    (h1 : E 0 0 f + E 1 1 f = 0) (h2 : E 0 1 f - E 1 0 f = (I * k) • f) (h3 : E 0 0 f - E 1 1 f = I • (E 0 1 f + E 1 0 f)) :
    RamanujanSelberg.capelliColumnDet E u f = ((u + (k - 1) / 2) * (u + (1 - k) / 2)) • f := by
  have hI : I * I = -1 := I_mul_I
  have hmx : E 1 0 (E 0 0 f) = E 0 0 (E 1 0 f) + E 1 0 f := by
    have := congrArg (fun T : Module.End ℂ V => T f) (hE 0 0 1 0)
    simp at this
    rw [sub_eq_iff_eq_add] at this
    rw [this]; abel
  rw [cdet_fin_two]
  simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.add_apply, Module.algebraMap_end_apply, map_add, map_smul]
  generalize hx : E 0 0 f = x at *
  generalize hp : E 1 0 f = p at *
  have hy : E 1 1 f = -x := eq_neg_of_add_eq_zero_right h1
  have he : E 0 1 f = p + (I * k) • f := sub_eq_iff_eq_add'.1 h2
  rw [hy, he] at h3
  have h5 : (2 * I) • p = (2 : ℂ) • x - (I * (I * k)) • f := by
    have : x - -x = I • (p + (I * k) • f + p) := h3
    rw [sub_neg_eq_add] at this
    have e : (2 : ℂ) • x = x + x := two_smul ℂ x
    rw [e, this]; module
  have hpv : p = (-I) • x - ((I * k) / 2) • f := by
    have e : p = (-I / 2) • ((2 * I) • p) := by
      rw [smul_smul, show -I / 2 * (2 * I) = 1 by linear_combination -hI, one_smul]
    rw [e, h5]
    match_scalars <;> grind
  have hXp : E 0 0 p = (-I) • E 0 0 x - ((I * k) / 2) • x := by
    conv_lhs => rw [hpv]
    rw [map_sub, map_smul, map_smul, hx]
  have hmp : E 1 0 p = (-I) • (E 0 0 p + p) - ((I * k) / 2) • p := by
    conv_lhs => rw [hpv]
    rw [map_sub, map_smul, map_smul, hmx, hp]
  rw [hy, he, map_add, map_smul, hp, hmp, hXp, map_neg, hpv]
  generalize E 0 0 x = X
  match_scalars <;> grind
end MatrixExponentialEntries
end SolubleTowers.H
end
end
section
open NumberField Matrix Complex
open scoped Classical ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace SolubleTowers.H
namespace MatrixExponentialEntries
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.Loc (exp_deriv expG_zero expG_add)
open RamanujanSelberg (GK Cb)
variable {F : Type} [Field F] [NumberField F] {k : ℕ} {φ : GK F 2 → ℂ}
def ent (g : GL (Fin 2) ℝ) : MM := fun a b => g.val a b
theorem dt_ent_eq_det (g : GL (Fin 2) ℝ) : dt (ent g) = g.val.det := by simp [dt, ent, det_fin_two]
theorem mobius_I_eq_div_entries (g : GL (Fin 2) ℝ) : moebiusAction₃ g I = pp (ent g) / qq (ent g) := rfl
theorem inv_jj_I_eq_sqrt_dt_div_qq (g : GL (Fin 2) ℝ) : (jj g I)⁻¹ = ((√(dt (ent g)) : ℝ) : ℂ) / qq (ent g) := by
  rw [dt_ent_eq_det, jj, inv_div]; rfl
theorem det_ne (g : GL (Fin 2) ℝ) : g.val.det ≠ 0 := (Matrix.isUnits_det_units g).ne_zero
theorem automorphyFactor_I_ne_zero {g : GL (Fin 2) ℝ} (h : 0 < g.val.det) : jj g I ≠ 0 := by
  have h' : 0 < dt (ent g) := by rwa [dt_ent_eq_det]
  have := auxValue_ne_zero_of_det_pos h'
  have s : ((√g.val.det : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 h).ne'
  exact div_ne_zero this s
theorem rep (hol : IsHolomorphicOfParallelWeight k φ) (g : GK F 2) (hg : ∀ w, 0 < (g.1.1 w).val.det) (w : RP F) :
    ∃ (f : ℂ → ℂ) (c : ℂ), DifferentiableOn ℂ f {s | 0 < s.im} ∧ ∀ h : GL (Fin 2) ℝ, 0 < h.val.det →
      φ (g * jR w h) = c * WeightLiftToGroup f k (ent (g.1.1 w * h)) := by
  set z0 : Pt F := act g.1.1 fun _ => I with hz
  have up : Up z0 := fun w' => im_pos (x := ent (g.1.1 w')) (by rw [dt_ent_eq_det]; exact hg w')
  set P := ∏ w' ∈ Finset.univ.erase w, jj (g.1.1 w') I with hP
  have P0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun w' _ => automorphyFactor_I_ne_zero (hg w')
  refine ⟨fun s => cl k φ g.2 (Function.update z0 w s), (P⁻¹) ^ k, hol.2 g.2 z0 w up, fun h hh => ?_⟩
  set B := g.1.1 w * h with hBd
  have hB : 0 < B.val.det := by
    rw [hBd, Units.val_mul, det_mul]; exact mul_pos (hg w) hh
  have e1 : (g * jR w h).1.1 = Function.update g.1.1 w B := by
    funext w'
    by_cases e : w' = w
    · subst e; simp [B, jR]
    · simp [jR, e]
  have e2 : (g * jR w h).2 = g.2 := by simp [jR]
  have pos : ∀ w', 0 < ((g * jR w h).1.1 w').val.det := fun w' => by
    rw [e1]
    by_cases e : w' = w
    · subst e; simpa using hB
    · simpa [e] using hg w'
  have H := hol.1 _ pos
  rw [e2, e1] at H
  have e3 : act (Function.update g.1.1 w B) (fun _ => I) = Function.update z0 w (moebiusAction₃ B I) := by
    funext w'
    by_cases e : w' = w
    · subst e; simp [act]
    · simp [act, e, hz]
  have e4 : jk k (Function.update g.1.1 w B) (fun _ => I) = (jj B I * P) ^ k := by
    rw [jk, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w)]
    simp only [Function.update_self]
    congr 2
    exact Finset.prod_congr rfl fun w' hw' => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hw')]
  rw [e3, e4] at H
  have e5 : WeightLiftToGroup (fun s => cl k φ g.2 (Function.update z0 w s)) k (ent B) =
      cl k φ g.2 (Function.update z0 w (moebiusAction₃ B I)) * ((jj B I)⁻¹) ^ k := by
    simp only [WeightLiftToGroup]; rw [inv_jj_I_eq_sqrt_dt_div_qq B]; rfl
  rw [e5, ← H]
  have hj := automorphyFactor_I_ne_zero hB
  rw [mul_pow, inv_pow, inv_pow]
  field_simp
def ProductEntries (A : GL (Fin 2) ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ) : MM := fun a b => ∑ c, A.val a c * X c b
theorem exp_pos (X : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) : 0 < (matrixExpGL X t).val.det := by
  have e : matrixExpGL X t = matrixExpGL X (t / 2) * matrixExpGL X (t / 2) := by rw [← expG_add]; congr 1; ring
  rw [e, Units.val_mul, det_mul]
  exact mul_self_pos.2 (det_ne _)
theorem curve (A : GL (Fin 2) ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ) (a b : Fin 2) :
    HasDerivAt (fun t => ent (A * matrixExpGL X t) a b) (ProductEntries A X a b) 0 := by
  have e1 := fun c => exp_deriv X 0 c b
  simp only [expG_zero, Units.val_one, one_mul] at e1
  have : HasDerivAt (fun t => A.val a 0 * (matrixExpGL X t).val 0 b + A.val a 1 * (matrixExpGL X t).val 1 b) (A.val a 0 * X 0 b + A.val a 1 * X 1 b) 0 :=
    ((e1 0).const_mul (A.val a 0)).add ((e1 1).const_mul (A.val a 1))
  simpa [ent, ProductEntries, Matrix.mul_apply, Fin.sum_univ_two] using this
def LieDerivativeAtRealPlace (φ : GK F 2 → ℂ) (g : GK F 2) (w : RP F) (X : Matrix (Fin 2) (Fin 2) ℝ) : ℂ :=
  deriv (fun t : ℝ => φ (g * jR w (matrixExpGL X t))) 0
abbrev E (a b : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ := single a b 1
theorem rel_pos (hol : IsHolomorphicOfParallelWeight k φ) (g : GK F 2) (hg : ∀ w, 0 < (g.1.1 w).val.det) (w : RP F) :
    LieDerivativeAtRealPlace φ g w (E 0 0) + LieDerivativeAtRealPlace φ g w (E 1 1) = 0 ∧ LieDerivativeAtRealPlace φ g w (E 0 1) - LieDerivativeAtRealPlace φ g w (E 1 0) = I * k * φ g ∧
      LieDerivativeAtRealPlace φ g w (E 0 0) - LieDerivativeAtRealPlace φ g w (E 1 1) = I * (LieDerivativeAtRealPlace φ g w (E 0 1) + LieDerivativeAtRealPlace φ g w (E 1 0)) := by
  obtain ⟨f, c, hf, hr⟩ := rep hol g hg w
  set A := g.1.1 w with hA
  have h0 : 0 < dt (ent A) := by rw [dt_ent_eq_det]; exact hg w
  obtain ⟨α, β, r, hqr, hβ, hder⟩ := ps_der hf k (ent A) h0
  have hD : ∀ X, LieDerivativeAtRealPlace φ g w X = c * (α * (qq (ent A) * pp (ProductEntries A X) - pp (ent A) * qq (ProductEntries A X)) +
      β * ((detPolarization (ent A) (ProductEntries A X) : ℂ) / (2 * dt (ent A)) - qq (ProductEntries A X) * r)) := fun X => by
    have e : (fun t : ℝ => φ (g * jR w (matrixExpGL X t))) = fun t => c * WeightLiftToGroup f k (ent (A * matrixExpGL X t)) :=
      funext fun t => hr _ (exp_pos X t)
    rw [LieDerivativeAtRealPlace, e]
    refine ((hder (fun t => ent (A * matrixExpGL X t)) (ProductEntries A X) ?_ fun a b => curve A X a b).const_mul c).deriv
    simp [expG_zero]
  have hφ : φ g = c * WeightLiftToGroup f k (ent A) := by simpa using hr 1 (by simp)
  have hkφ : (k : ℂ) * φ g = c * β := by rw [hφ, hβ]; ring
  have hI : I * I = -1 := I_mul_I
  have d0 : (dt (ent A) : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have hdd : (dt (ent A) : ℂ) / (2 * dt (ent A)) = 1 / 2 := by field_simp
  have t0 : detPolarization (ent A) (ProductEntries A (E 0 0)) = dt (ent A) := by simp [detPolarization, dt, ProductEntries, ent, Fin.sum_univ_two, single_apply]
  have t1 : detPolarization (ent A) (ProductEntries A (E 1 1)) = dt (ent A) := by simp [detPolarization, dt, ProductEntries, ent, Fin.sum_univ_two, single_apply]
  have t2 : detPolarization (ent A) (ProductEntries A (E 0 1)) = 0 := by simp [detPolarization, ProductEntries, ent, Fin.sum_univ_two, single_apply]
  have t3 : detPolarization (ent A) (ProductEntries A (E 1 0)) = 0 := by simp [detPolarization, ProductEntries, ent, Fin.sum_univ_two, single_apply]
  have p0 : pp (ProductEntries A (E 0 0)) = A.val 0 0 * I := by simp [pp, ProductEntries, Fin.sum_univ_two, single_apply]
  have q0 : qq (ProductEntries A (E 0 0)) = A.val 1 0 * I := by simp [qq, ProductEntries, Fin.sum_univ_two, single_apply]
  have p1 : pp (ProductEntries A (E 1 1)) = A.val 0 1 := by simp [pp, ProductEntries, Fin.sum_univ_two, single_apply]
  have q1 : qq (ProductEntries A (E 1 1)) = A.val 1 1 := by simp [qq, ProductEntries, Fin.sum_univ_two, single_apply]
  have p2 : pp (ProductEntries A (E 0 1)) = A.val 0 0 := by simp [pp, ProductEntries, Fin.sum_univ_two, single_apply]
  have q2 : qq (ProductEntries A (E 0 1)) = A.val 1 0 := by simp [qq, ProductEntries, Fin.sum_univ_two, single_apply]
  have p3 : pp (ProductEntries A (E 1 0)) = A.val 0 1 * I := by simp [pp, ProductEntries, Fin.sum_univ_two, single_apply]
  have q3 : qq (ProductEntries A (E 1 0)) = A.val 1 1 * I := by simp [qq, ProductEntries, Fin.sum_univ_two, single_apply]
  have hp : pp (ent A) = A.val 0 0 * I + A.val 0 1 := rfl
  have hq : qq (ent A) = A.val 1 0 * I + A.val 1 1 := rfl
  simp only [hD, t0, t1, t2, t3, p0, q0, p1, q1, p2, q2, p3, q3, hdd]
  simp only [Complex.ofReal_zero, zero_div]
  rw [hq] at hqr
  rw [hp, hq]
  generalize ((A.val 0 0 : ℝ) : ℂ) = a at *
  generalize ((A.val 0 1 : ℝ) : ℂ) = b at *
  generalize ((A.val 1 0 : ℝ) : ℂ) = c' at *
  generalize ((A.val 1 1 : ℝ) : ℂ) = d at *
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-c * β) * hqr
  · linear_combination (c * α * ((c' * I + d) * a - (a * I + b) * c') - c * β * r * c') * hI + c * β * I * hqr - I * hkφ
  · linear_combination (c * α * (-(c' * I + d) * b + (a * I + b) * d) + c * β * d * r) * hI
end MatrixExponentialEntries
end SolubleTowers.H
end
end
section
open NumberField Matrix Complex
open scoped Classical ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace SolubleTowers.H
namespace MatrixExponentialEntries
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK Cb)
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {k : ℕ} {φ : GK F 2 → ℂ}
theorem mk_pos (cb : Cb φ) (g : GK F 2) : ∃ g' : GK F 2, (∀ w, 0 < (g'.1.1 w).val.det) ∧ ∀ x, φ (g' * x) = φ (g * x) := by
  obtain ⟨a, ha⟩ := QuaternionJacquetLanglands.OneDimensionalForms.exists_sign (fun w : RP F => Units.mk0 (g.1.1 w).val.det (det_ne _))
  refine ⟨rationalToAdelicGL₄ F _ (dd a 1) * g, fun w => ?_, fun x => by rw [mul_assoc, cb.inv]⟩
  have e : ((rationalToAdelicGL₄ F (Fin 2) (dd a 1) * g).1.1 w).val.det = reE w (a : F) * (g.1.1 w).val.det := by
    show ((GeneralLinearGroup.map (reE w) (dd a 1)) * g.1.1 w).val.det = _
    rw [Units.val_mul, det_mul]
    congr 1
    rw [det_fin_two]
    simp [dd, GeneralLinearGroup.map_apply]
  rw [e, mul_comm]
  simpa using ha w
theorem rel (hol : IsHolomorphicOfParallelWeight k φ) (cb : Cb φ) (g : GK F 2) (w : RP F) :
    LieDerivativeAtRealPlace φ g w (E 0 0) + LieDerivativeAtRealPlace φ g w (E 1 1) = 0 ∧ LieDerivativeAtRealPlace φ g w (E 0 1) - LieDerivativeAtRealPlace φ g w (E 1 0) = I * k * φ g ∧
      LieDerivativeAtRealPlace φ g w (E 0 0) - LieDerivativeAtRealPlace φ g w (E 1 1) = I * (LieDerivativeAtRealPlace φ g w (E 0 1) + LieDerivativeAtRealPlace φ g w (E 1 0)) := by
  obtain ⟨g', hp, he⟩ := mk_pos cb g
  have hL : ∀ X, LieDerivativeAtRealPlace φ g' w X = LieDerivativeAtRealPlace φ g w X := fun X => by simp only [LieDerivativeAtRealPlace, he]
  have h := rel_pos hol g' hp w
  simp only [hL] at h
  have e : φ g' = φ g := by simpa using he 1
  rwa [e] at h
def LL (B : GL (Fin 2) ℝ) (x : MM) : MM := fun a b => ∑ c, B.val a c * x c b
theorem ent_mul (B h : GL (Fin 2) ℝ) : ent (B * h) = LL B (ent h) := funext fun a => funext fun b => by
  simp [ent, LL, Matrix.mul_apply]
theorem dt_LL_eq_det_mul (B : GL (Fin 2) ℝ) (x : MM) : dt (LL B x) = B.val.det * dt x := by
  simp only [dt, LL, det_fin_two, Fin.sum_univ_two]; ring
theorem contDiff_LL (B : GL (Fin 2) ℝ) : ContDiff ℝ ∞ (LL B) :=
  contDiff_pi.2 fun a => contDiff_pi.2 fun b => by
    simp only [LL, Fin.sum_univ_two]; fun_prop
theorem det_inv (s : GL (Fin 2) ℝ) : (s⁻¹).val.det * s.val.det = 1 := by
  rw [← det_mul, ← Units.val_mul]; simp
theorem pos_inv {s : GL (Fin 2) ℝ} {y : ℝ} (h : 0 < s.val.det * y) : 0 < (s⁻¹).val.det * y := by
  have u0 : (s⁻¹).val.det ≠ 0 := det_ne _
  have e : (s⁻¹).val.det * y = (s⁻¹).val.det * (s⁻¹).val.det * (s.val.det * y) := by
    rw [mul_assoc, ← mul_assoc (s⁻¹).val.det s.val.det, det_inv, one_mul]
  rw [e]
  exact mul_pos (mul_self_pos.2 u0) h
theorem exists_contDiffOn_entries (hol : IsHolomorphicOfParallelWeight k φ) (cb : Cb φ) (g : GK F 2) (w : RP F) (s : GL (Fin 2) ℝ) : ∃ Φ : MM → ℂ,
    ContDiffOn ℝ ∞ Φ {x | 0 < s.val.det * dt x} ∧ ∀ h : GL (Fin 2) ℝ, 0 < s.val.det * h.val.det → φ (g * jR w h) = Φ (ent h) := by
  obtain ⟨g', hp, he⟩ := mk_pos cb (g * jR w s)
  obtain ⟨f, c, hf, hr⟩ := rep hol g' hp w
  set B := g'.1.1 w * s⁻¹ with hBd
  have key : ∀ x ∈ {x : MM | 0 < s.val.det * dt x}, LL B x ∈ {x | 0 < dt x} := fun x hx => by
    show 0 < dt (LL B x)
    rw [dt_LL_eq_det_mul, hBd, Units.val_mul, det_mul, mul_assoc]
    exact mul_pos (hp w) (pos_inv hx)
  refine ⟨fun x => c * WeightLiftToGroup f k (LL B x), contDiffOn_const.mul ((ps_smooth hf k).comp (contDiff_LL B).contDiffOn key), fun h hh => ?_⟩
  have e1 : φ (g * jR w h) = φ (g' * jR w (s⁻¹ * h)) := by
    rw [he, mul_assoc, ← map_mul]; simp
  have hd : 0 < (s⁻¹ * h).val.det := by
    rw [Units.val_mul, det_mul]; exact pos_inv hh
  rw [e1, hr _ hd, ← mul_assoc, ← hBd, ent_mul]
theorem smoothAt (hol : IsHolomorphicOfParallelWeight k φ) (cb : Cb φ) (w : RP F) : RamanujanSelberg.SmoothAt (jR w) φ := fun g => by
  obtain ⟨Φ₁, h1, e1⟩ := exists_contDiffOn_entries hol cb g w 1
  obtain ⟨Φ₂, h2, e2⟩ := exists_contDiffOn_entries hol cb g w (dd (-1) 1)
  have d1 : (dd (-1 : ℝˣ) 1 : GL (Fin 2) ℝ).val.det = -1 := by simp [dd, det_fin_two]
  have d2 : (1 : GL (Fin 2) ℝ).val.det = 1 := by simp
  rw [d1] at h2 e2
  rw [d2] at h1 e1
  have cd : Continuous dt := by unfold dt; fun_prop
  have o1 : IsOpen {x : MM | 0 < 1 * dt x} := isOpen_lt continuous_const (continuous_const.mul cd)
  have o2 : IsOpen {x : MM | 0 < -1 * dt x} := isOpen_lt continuous_const (continuous_const.mul cd)
  refine ⟨fun x => if 0 < dt x then Φ₁ x else Φ₂ x, fun x hx => ?_, fun h => ?_⟩
  · have hx' : dt x ≠ 0 := by
      have : (Matrix.of x).det ≠ 0 := hx
      rw [det_fin_two] at this
      exact this
    refine ContDiffAt.contDiffWithinAt ?_
    rcases lt_or_gt_of_ne hx' with n | p
    · have o := o2.mem_nhds (show x ∈ {x : MM | 0 < -1 * dt x} by simpa using n)
      refine (h2.contDiffAt o).congr_of_eventuallyEq ?_
      filter_upwards [o] with y hy
      have : ¬ 0 < dt y := by
        have : 0 < -1 * dt y := hy
        linarith
      simp [this]
    · have o := o1.mem_nhds (show x ∈ {x : MM | 0 < 1 * dt x} by simpa using p)
      refine (h1.contDiffAt o).congr_of_eventuallyEq ?_
      filter_upwards [o] with y hy
      have : 0 < dt y := by
        have : 0 < 1 * dt y := hy
        linarith
      simp [this]
  · have hd := dt_ent_eq_det h
    have h0 := det_ne h
    show φ (g * jR w h) = if 0 < dt (ent h) then Φ₁ (ent h) else Φ₂ (ent h)
    rw [hd]
    rcases lt_or_gt_of_ne h0 with n | p
    · rw [if_neg (not_lt.2 n.le)]
      exact e2 h (by linarith)
    · rw [if_pos p]
      exact e1 h (by linarith)
theorem Ee_apply_eq_deriv_mul_expG (f : RamanujanSelberg.CapelliOperatorCalculus.Sm ℝ 2) (a b : Fin 2) (h : GL (Fin 2) ℝ) :
    (RamanujanSelberg.CapelliOperatorCalculus.ElementaryMatrixOperator a b f).1 h = deriv (fun t : ℝ => f.1 (h * matrixExpGL (E a b) t)) 0 := by
  show (RamanujanSelberg.CapelliOperatorCalculus.Q (single a b (1 : ℝ)) f).1 h = _
  rw [RamanujanSelberg.CapelliOperatorCalculus.Q_0 (by simp)]
  rfl
theorem infAt (hol : IsHolomorphicOfParallelWeight k φ) (cb : Cb φ) (w : RP F) : RamanujanSelberg.InfAt (jR w) φ {((k : ℂ) - 1) / 2, (1 - (k : ℂ)) / 2} := by
  have hs := smoothAt hol cb w
  refine ⟨by simp, hs, fun u g => ?_⟩
  set f : RamanujanSelberg.CapelliOperatorCalculus.Sm ℝ 2 := ⟨fun x => φ (g * jR w x), RamanujanSelberg.CapelliAlongHomomorphism.smooth_translate_of_smoothAt hs g⟩ with hf
  have hv : ∀ a b h, (RamanujanSelberg.CapelliOperatorCalculus.ElementaryMatrixOperator a b f).1 h = LieDerivativeAtRealPlace φ (g * jR w h) w (E a b) := fun a b h => by
    rw [Ee_apply_eq_deriv_mul_expG]
    simp only [LieDerivativeAtRealPlace, hf, map_mul, mul_assoc]
  have R := fun h => rel hol cb (g * jR w h) w
  have key := alg (RamanujanSelberg.CapelliOperatorCalculus.ElementaryMatrixOperator (𝕜 := ℝ) (n := 2)) RamanujanSelberg.CapelliOperatorCalculus.elementaryMatrixOperator_gl_relations f (k : ℂ) u
    (Subtype.ext (funext fun h => by
      show (RamanujanSelberg.CapelliOperatorCalculus.ElementaryMatrixOperator 0 0 f).1 h + (RamanujanSelberg.CapelliOperatorCalculus.ElementaryMatrixOperator 1 1 f).1 h = 0
      rw [hv, hv]; exact (R h).1))
    (Subtype.ext (funext fun h => by
      show (RamanujanSelberg.CapelliOperatorCalculus.ElementaryMatrixOperator 0 1 f).1 h - (RamanujanSelberg.CapelliOperatorCalculus.ElementaryMatrixOperator 1 0 f).1 h = (I * k) * φ (g * jR w h)
      rw [hv, hv]; exact (R h).2.1))
    (Subtype.ext (funext fun h => by
      show (RamanujanSelberg.CapelliOperatorCalculus.ElementaryMatrixOperator 0 0 f).1 h - (RamanujanSelberg.CapelliOperatorCalculus.ElementaryMatrixOperator 1 1 f).1 h = I * ((RamanujanSelberg.CapelliOperatorCalculus.ElementaryMatrixOperator 0 1 f).1 h + (RamanujanSelberg.CapelliOperatorCalculus.ElementaryMatrixOperator 1 0 f).1 h)
      rw [hv, hv, hv, hv]; exact (R h).2.2))
  have e : (RamanujanSelberg.capelliColumnDet (RamanujanSelberg.CapelliOperatorCalculus.ElementaryMatrixOperator (𝕜 := ℝ) (n := 2)) u f).1 1 = _ := congrArg (fun x : RamanujanSelberg.CapelliOperatorCalculus.Sm ℝ 2 => x.1 1) key
  rw [RamanujanSelberg.CapelliOperatorCalculus.capelliColumnDet_elementaryMatrixOperator_val] at e
  rw [RamanujanSelberg.CapelliAlongHomomorphism.cap_one]
  refine e.trans ?_
  show _ * φ (g * jR w 1) = _
  simp
end MatrixExponentialEntries
end SolubleTowers.H
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped nonZeroDivisors
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.RealEmbeddingTraceNorm
open AutomorphicRepresentationsGL (RP FiniteAdeles₄ ev reE ev_alg)
open AdelicSymplecticBasics (Pl Fv toV)
open SolubleTowers.H
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem emb_bij : Function.Bijective fun w : RP F => (w.1.embedding : F →+* ℂ) := by
  constructor
  · intro w w' h
    refine Subtype.ext ?_
    have := congrArg InfinitePlace.mk h
    simpa using this
  · intro φ
    have hw : (InfinitePlace.mk φ).IsReal := IsTotallyReal.isReal _
    exact ⟨⟨_, hw⟩, InfinitePlace.embedding_mk_eq_of_isReal (InfinitePlace.isReal_mk_iff.1 hw)⟩

theorem re_coe (w : RP F) (a : F) : ((reE w a : ℝ) : ℂ) = w.1.embedding a :=
  InfinitePlace.embedding_of_isReal_apply w.2 a

theorem tr_eq (a : F) : ((Algebra.trace ℚ F a : ℚ) : ℝ) = ∑ w : RP F, reE w a := by
  have h := trace_eq_sum_embeddings ℂ (K := ℚ) (x := a)
  rw [← (RingHom.equivRatAlgHom F ℂ).sum_comp, ← (Equiv.ofBijective _ (emb_bij (F := F))).sum_comp] at h
  have h2 : (((Algebra.trace ℚ F a : ℚ) : ℝ) : ℂ) = ((∑ w : RP F, reE w a : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp only [re_coe]
    simpa using h
  exact_mod_cast h2

theorem real_norm_eq_prod_realPlaces (a : F) : ((Algebra.norm ℚ a : ℚ) : ℝ) = ∏ w : RP F, reE w a := by
  have h := Algebra.norm_eq_prod_embeddings ℚ ℂ a
  rw [← (RingHom.equivRatAlgHom F ℂ).prod_comp, ← (Equiv.ofBijective _ (emb_bij (F := F))).prod_comp] at h
  have h2 : (((Algebra.norm ℚ a : ℚ) : ℝ) : ℂ) = ((∏ w : RP F, reE w a : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    simp only [re_coe]
    simpa using h
  exact_mod_cast h2

theorem realPlaces_nonempty : Nonempty (RP F) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  exact ⟨⟨w, IsTotallyReal.isReal w⟩⟩

theorem pos_ne {x : F} (h : Pos x) : x ≠ 0 := by
  obtain ⟨w⟩ := realPlaces_nonempty (F := F)
  rintro rfl
  simpa using h w

theorem one_le_prod {x : F} (hx : IsIntegral ℤ x) (h : Pos x) : 1 ≤ ∏ w : RP F, reE w x := by
  have hn := Algebra.isIntegral_norm ℚ hx
  obtain ⟨n, hn'⟩ := IsIntegrallyClosed.isIntegral_iff.1 hn
  have h0 : Algebra.norm ℚ x ≠ 0 := Algebra.norm_ne_zero_iff.2 (pos_ne h)
  have hp : 0 < ∏ w : RP F, reE w x := Finset.prod_pos fun w _ => h w
  rw [← real_norm_eq_prod_realPlaces, ← hn'] at hp ⊢
  have : (0 : ℝ) < n := by simpa using hp
  have : 1 ≤ n := by exact_mod_cast this
  simpa using (by exact_mod_cast this : (1 : ℝ) ≤ n)

theorem prod_lower {N : ℕ} (hN : 0 < N) {x : F} (hx : IsIntegral ℤ ((N : F) * x)) (h : Pos x) :
    ((N : ℝ) ^ Fintype.card (RP F))⁻¹ ≤ ∏ w : RP F, reE w x := by
  have hp : Pos ((N : F) * x) := fun w => by
    rw [map_mul, map_natCast]
    exact mul_pos (by exact_mod_cast hN) (h w)
  have h1 := one_le_prod hx hp
  have e : ∏ w : RP F, reE w ((N : F) * x) = (N : ℝ) ^ Fintype.card (RP F) * ∏ w : RP F, reE w x := by
    simp [Finset.prod_mul_distrib]
  rw [e] at h1
  have hNp : (0 : ℝ) < (N : ℝ) ^ Fintype.card (RP F) := by positivity
  rw [inv_le_iff_one_le_mul₀ hNp, mul_comm]
  exact h1

theorem dual_den : ∃ D : ℕ, 0 < D ∧ ∀ y : F, (∀ x : 𝓞 F, ∃ n : ℤ, ∑ w : RP F, reE w (y * x) = n) →
    IsIntegral ℤ ((D : F) * y) := by
  let I : FractionalIdeal (𝓞 F)⁰ F := FractionalIdeal.dual ℤ ℚ 1
  obtain ⟨a, ha, hI⟩ := I.isFractional
  have a0 : a ≠ 0 := nonZeroDivisors.ne_zero ha
  have hD : Ideal.absNorm (Ideal.span {a}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact a0
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 (Ideal.absNorm_mem (Ideal.span {a}))
  refine ⟨Ideal.absNorm (Ideal.span {a}), Nat.pos_of_ne_zero hD, fun y hy => ?_⟩
  have hm : y ∈ I := by
    refine (FractionalIdeal.mem_dual (I := (1 : FractionalIdeal (𝓞 F)⁰ F)) one_ne_zero).2 fun u hu => ?_
    obtain ⟨x, hx, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 hu
    obtain ⟨n, hn⟩ := hy x
    refine ⟨n, ?_⟩
    have : ((Algebra.trace ℚ F (y * algebraMap (𝓞 F) F x) : ℚ) : ℝ) = ((n : ℚ) : ℝ) := by
      rw [tr_eq]; simpa using hn
    simpa using (Rat.cast_injective this).symm
  obtain ⟨c, hc⟩ := hI y (by exact_mod_cast hm)
  have e : ((Ideal.absNorm (Ideal.span {a}) : ℕ) : F) * y = ((c * b : 𝓞 F) : F) := by
    have e1 : ((Ideal.absNorm (Ideal.span {a}) : ℕ) : F) = (a : F) * (b : F) := by
      have := congrArg (fun r : 𝓞 F => (r : F)) hb
      simpa using this
    have e2 : (c : F) = (a : F) * y := by simpa [Algebra.smul_def] using hc
    rw [e1, show ((c * b : 𝓞 F) : F) = (c : F) * (b : F) from rfl, e2]
    ring
  rw [e]
  exact (c * b).2

theorem iota_nn (x : F) : ι (nn x) = nn (algebraMap F (FiniteAdeles₄ F) x) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ι, nn]

theorem nn_cont : Continuous (nn : FiniteAdeles₄ F → FiniteAdelicGL2₂ F) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [nn] <;> fun_prop
  · show Continuous fun e : FiniteAdeles₄ F => (!![1, -e; 0, 1] : Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ F))
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop

theorem conj_small (t : FiniteAdelicGL2₂ F) {K : Subgroup (FiniteAdelicGL2₂ F)} (hK : IsOpen (K : Set (FiniteAdelicGL2₂ F))) :
    ∃ N : ℕ, 0 < N ∧ ∀ x : 𝓞 F, t⁻¹ * ι (nn ((N : F) * x)) * t ∈ K := by
  have hc : Continuous fun e : FiniteAdeles₄ F => t⁻¹ * nn e * t := (continuous_const.mul nn_cont).mul continuous_const
  have ho := hK.preimage hc
  have h0 : (0 : FiniteAdeles₄ F) ∈ (fun e : FiniteAdeles₄ F => t⁻¹ * nn e * t) ⁻¹' (K : Set (FiniteAdelicGL2₂ F)) := by
    have : (nn (0 : FiniteAdeles₄ F)) = 1 := by
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [nn]
    simp [this, K.one_mem]
  obtain ⟨c, c0, hcU⟩ := QuaternionJacquetLanglands.QuaternionWeakApproximation.nb0 (ho.mem_nhds h0)
  refine ⟨c, Nat.pos_of_ne_zero c0, fun x => ?_⟩
  rw [iota_nn]
  refine hcU _ fun u => ?_
  rw [ev_alg, map_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (SymplecticTransfer.norm_toCompletion_integer_le_one x)
end SolubleTowers.RealEmbeddingTraceNorm
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Nat
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.RealEmbeddingTraceNorm
open AutomorphicRepresentationsGL (RP FiniteAdeles₄ reE)
open SolubleTowers.H
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

def hh (k : ℕ) (c : F → ℂ) (z : Pt F) : ℝ := ‖ser c z‖ * (∏ w, √(z w).im) ^ k

theorem moebius_im₂ (g : GL (Fin 2) ℝ) (hg : 0 < g.val.det) {s : ℂ} (hs : 0 < s.im) :
    0 < (moebiusAction₃ g s).im ∧ ‖jj g s‖ * √(moebiusAction₃ g s).im = √s.im := by
  have hdet : g.val.det = g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 := Matrix.det_fin_two _
  set a := g.val 0 0
  set b := g.val 0 1
  set c := g.val 1 0
  set d := g.val 1 1
  set D : ℂ := (c : ℂ) * s + d with hDd
  set M : ℂ := (a : ℂ) * s + b with hMd
  have hDre : D.re = c * s.re + d := by simp [hDd]
  have hDim : D.im = c * s.im := by simp [hDd]
  have hMre : M.re = a * s.re + b := by simp [hMd]
  have hMim : M.im = a * s.im := by simp [hMd]
  have hD : D ≠ 0 := by
    intro h0
    have h1 : c * s.im = 0 := by rw [← hDim, h0]; rfl
    have h2 : c = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact h
      · exact absurd h hs.ne'
    have h3 : c * s.re + d = 0 := by rw [← hDre, h0]; rfl
    have h4 : d = 0 := by simpa [h2] using h3
    rw [hdet, h2, h4] at hg
    simp at hg
  have hn : 0 < Complex.normSq D := Complex.normSq_pos.2 hD
  have him : (moebiusAction₃ g s).im = g.val.det * s.im / Complex.normSq D := by
    show (M / D).im = _
    rw [Complex.div_im, hDre, hDim, hMre, hMim, hdet]
    field_simp
    ring
  have hp : 0 < (moebiusAction₃ g s).im := by rw [him]; exact div_pos (mul_pos hg hs) hn
  refine ⟨hp, ?_⟩
  have hj : ‖jj g s‖ = ‖D‖ / √g.val.det := by
    show ‖D / ((√g.val.det : ℝ) : ℂ)‖ = _
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hDn : 0 < ‖D‖ := norm_pos_iff.2 hD
  have hs2 : √(g.val.det * s.im / Complex.normSq D) = √g.val.det * √s.im / ‖D‖ := by
    rw [Complex.normSq_eq_norm_sq, Real.sqrt_div (mul_pos hg hs).le, Real.sqrt_mul hg.le, Real.sqrt_sq hDn.le]
  rw [him, hj, hs2]
  have : 0 < √g.val.det := Real.sqrt_pos.2 hg
  field_simp

theorem realEmbedding_matrix_det (γ : GL (Fin 2) F) (w : RP F) : (re2 γ w).val.det = reE w γ.val.det :=
  ((RingHom.map_det (reE w) γ.val)).symm

theorem act_up {γ : GL (Fin 2) F} (h : Pos γ.val.det) {z : Pt F} (hz : Up z) : Up (act (re2 γ) z) := fun w =>
  (moebius_im₂ (re2 γ w) (by rw [realEmbedding_matrix_det]; exact h w) (hz w)).1

theorem norm_weightFactor_realEmbedding_mul_im {γ : GL (Fin 2) F} (h : Pos γ.val.det) {z : Pt F} (hz : Up z) (k : ℕ) :
    ‖jk k (re2 γ) z‖ * (∏ w, √(act (re2 γ) z w).im) ^ k = (∏ w, √(z w).im) ^ k := by
  rw [jk, norm_pow, norm_prod, ← mul_pow, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun w _ => (moebius_im₂ (re2 γ w) (by rw [realEmbedding_matrix_det]; exact h w) (hz w)).2

theorem norm_traceExp (ξ : F) (z : Pt F) : ‖ee ξ z‖ = Real.exp (-(2 * Real.pi * ∑ w, reE w ξ * (z w).im)) := by
  rw [ee, Complex.norm_exp]
  congr 1
  have e1 : (∑ w, ((reE w ξ : ℝ) : ℂ) * z w).im = ∑ w, reE w ξ * (z w).im := by
    rw [Complex.im_sum]; simp
  have e2 : ∀ S : ℂ, (2 * (Real.pi : ℂ) * Complex.I * S).re = -(2 * Real.pi * S.im) := fun S => by
    simp [Complex.mul_re, Complex.mul_im]
  rw [e2, e1]

theorem ser_smul (r : ℂ) (c : F → ℂ) (z : Pt F) : ser (r • c) z = r * ser c z := by
  simp only [ser, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]

theorem height_eq_of_mem_level {k : ℕ} {K : Subgroup (FiniteAdelicGL2₂ F)} {ω : (FiniteAdeles₄ F)ˣ →* ℂˣ} {a : FourierCoefficientFamily F} (ha : IsHilbertCuspForm k K ω a) (hω : IsUnitaryFiniteIdeleCharacter ω)
    {γ : GL (Fin 2) F} {g t : FiniteAdelicGL2₂ F} {c : (FiniteAdeles₄ F)ˣ} {z : Pt F} (hp : Pos γ.val.det) (hz : Up z)
    (hu : (dd c c * t)⁻¹ * (ι γ * g) ∈ K) : hh k (a g) z = hh k (a t) (act (re2 γ) z) := by
  have e : ι γ * g = dd c c * (t * ((dd c c * t)⁻¹ * (ι γ * g))) := by
    rw [← mul_assoc, mul_inv_cancel_left]
  have e1 : a (ι γ * g) = (ω c : ℂ) • a t := by
    rw [e, ha.2.2.2, ha.2.2.1 _ hu]
  have tr := ha.1.2 γ hp g z hz
  rw [e1, ser_smul] at tr
  have n := congrArg norm tr
  rw [norm_mul, norm_mul, hω c, one_mul] at n
  simp only [hh]
  rw [n, mul_comm ‖jk k (re2 γ) z‖, mul_assoc, norm_weightFactor_realEmbedding_mul_im hp hz]

theorem aux_exp (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : (√t) ^ k * Real.exp (-(Real.pi * t)) ≤ (k ! : ℝ) * Real.exp 1 := by
  have h1 := Real.pow_div_factorial_le_exp (√t) (Real.sqrt_nonneg t) k
  have hf : (0 : ℝ) < (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_iff₀ hf] at h1
  have h2 : √t ≤ 1 + t := by nlinarith [Real.sq_sqrt ht, sq_nonneg (√t - 1), Real.sqrt_nonneg t]
  have h3 : Real.exp (√t) * Real.exp (-(Real.pi * t)) ≤ Real.exp 1 := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [Real.pi_gt_three]
  calc (√t) ^ k * Real.exp (-(Real.pi * t)) ≤ (Real.exp (√t) * (k ! : ℝ)) * Real.exp (-(Real.pi * t)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = (k ! : ℝ) * (Real.exp (√t) * Real.exp (-(Real.pi * t))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 hf.le

theorem series_term_le_mul_norm_ee_half_height (k : ℕ) {ν δ : ℝ} (hν : 0 < ν) (hδ : 0 < δ) {ξ : F} (hξ : Pos ξ) (hn : ν ≤ ∏ w : RP F, reE w ξ)
    {z z₀ : Pt F} (hz : ∀ w, δ ≤ (z w).im) (h0 : ∀ w, (z₀ w).im = δ / 2) :
    ‖ee ξ z‖ * (∏ w, √(z w).im) ^ k ≤
      (((k ! : ℝ) * Real.exp 1) ^ Fintype.card (RP F) / (√ν) ^ k) * ‖ee ξ z₀‖ := by
  set E := (k ! : ℝ) * Real.exp 1
  set x : RP F → ℝ := fun w => reE w ξ
  set y : RP F → ℝ := fun w => (z w).im
  have hy : ∀ w, 0 < y w := fun w => lt_of_lt_of_le hδ (hz w)
  have hx : ∀ w, 0 < x w := hξ
  have hE : 0 ≤ E := by positivity
  have s1 : ∑ w, x w * (δ / 2) * 2 ≤ ∑ w, x w * y w := Finset.sum_le_sum fun w _ => by
    have := mul_le_mul_of_nonneg_left (hz w) (hx w).le
    simp only [y]; linarith
  have s1' : 2 * ∑ w, x w * (δ / 2) ≤ ∑ w, x w * y w := by
    rw [Finset.mul_sum]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun w _ => by ring)) s1
  set Q := (∏ w, √(y w)) ^ k * Real.exp (-(Real.pi * ∑ w, x w * y w))
  have hQ : (√ν) ^ k * Q ≤ E ^ Fintype.card (RP F) := by
    have p1 : ∏ w, ((√(x w * y w)) ^ k * Real.exp (-(Real.pi * (x w * y w)))) ≤ E ^ Fintype.card (RP F) := by
      calc _ ≤ ∏ w : RP F, E := Finset.prod_le_prod₀ (fun w _ => by positivity)
            fun w _ => aux_exp k (mul_pos (hx w) (hy w)).le
        _ = _ := by simp
    have p2 : ∏ w, ((√(x w * y w)) ^ k * Real.exp (-(Real.pi * (x w * y w)))) = (∏ w, √(x w)) ^ k * Q := by
      simp only [Q, Real.sqrt_mul (hx _).le, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow, Finset.mul_sum,
        ← Finset.sum_neg_distrib, Real.exp_sum]
      ring
    have p3 : √ν ≤ ∏ w, √(x w) := by
      have : (∏ w, √(x w)) ^ 2 = ∏ w, x w := by
        rw [← Finset.prod_pow]
        exact Finset.prod_congr rfl fun w _ => Real.sq_sqrt (hx w).le
      rw [← Real.sqrt_sq (Finset.prod_nonneg fun w _ => Real.sqrt_nonneg (x w)), this]
      exact Real.sqrt_le_sqrt hn
    have hQ0 : 0 ≤ Q := mul_nonneg (pow_nonneg (Finset.prod_nonneg fun w _ => Real.sqrt_nonneg _) _) (Real.exp_pos _).le
    rw [p2] at p1
    exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) p3 k) hQ0) p1
  have hsν : 0 < (√ν) ^ k := pow_pos (Real.sqrt_pos.2 hν) k
  have hQ' : Q ≤ E ^ Fintype.card (RP F) / (√ν) ^ k := by
    rw [le_div_iff₀' hsν]; exact hQ
  rw [norm_traceExp, norm_traceExp]
  have e0 : ∑ w, reE w ξ * (z₀ w).im = ∑ w, x w * (δ / 2) := Finset.sum_congr rfl fun w _ => by rw [h0]
  rw [e0]
  have e1 : Real.exp (-(2 * Real.pi * ∑ w, reE w ξ * (z w).im)) ≤
      Real.exp (-(Real.pi * ∑ w, x w * y w)) * Real.exp (-(2 * Real.pi * ∑ w, x w * (δ / 2))) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hpi := Real.pi_pos
    show -(2 * Real.pi * ∑ w, x w * y w) ≤ _
    nlinarith [mul_le_mul_of_nonneg_left s1' hpi.le]
  calc _ ≤ (Real.exp (-(Real.pi * ∑ w, x w * y w)) * Real.exp (-(2 * Real.pi * ∑ w, x w * (δ / 2)))) *
        (∏ w, √(y w)) ^ k := mul_le_mul_of_nonneg_right e1 (pow_nonneg (Finset.prod_nonneg fun w _ => Real.sqrt_nonneg _) _)
    _ = Q * Real.exp (-(2 * Real.pi * ∑ w, x w * (δ / 2))) := by simp only [Q]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hQ' (Real.exp_pos _).le

theorem bound (S1 : ∀ (c : F → ℂ) z, HasPolynomialGrowthCoeffs c → Up z → Summable fun ξ => ‖c ξ * ee ξ z‖) (k : ℕ) {c : F → ℂ} (hc : HasPolynomialGrowthCoeffs c)
    (h0 : c 0 = 0) {δ : ℝ} (hδ : 0 < δ) : ∃ B : ℝ, ∀ z : Pt F, (∀ w, δ ≤ (z w).im) → hh k c z ≤ B := by
  obtain ⟨N, A, C, hN, h⟩ := id hc
  let z₀ : Pt F := fun _ => ((δ / 2 : ℝ) : ℂ) * Complex.I
  have hz₀ : ∀ w, (z₀ w).im = δ / 2 := fun w => by simp [z₀]
  have up₀ : Up z₀ := fun w => by rw [hz₀ w]; positivity
  set ν : ℝ := ((N : ℝ) ^ Fintype.card (RP F))⁻¹
  have hν : 0 < ν := by positivity
  set Cs := (((k ! : ℝ) * Real.exp 1) ^ Fintype.card (RP F) / (√ν) ^ k)
  have hCs : 0 ≤ Cs := by positivity
  refine ⟨Cs * ∑' ξ, ‖c ξ * ee ξ z₀‖, fun z hz => ?_⟩
  have up : Up z := fun w => lt_of_lt_of_le hδ (hz w)
  set P := (∏ w, √(z w).im) ^ k
  have hP : 0 ≤ P := pow_nonneg (Finset.prod_nonneg fun w _ => Real.sqrt_nonneg _) _
  have term : ∀ ξ, ‖c ξ * ee ξ z‖ * P ≤ Cs * ‖c ξ * ee ξ z₀‖ := fun ξ => by
    by_cases hξ : c ξ = 0
    · simp [hξ]
    have h1 := (h ξ).1 hξ
    have hp : Pos ξ := h1.1.resolve_left (by rintro rfl; exact hξ h0)
    have t := series_term_le_mul_norm_ee_half_height k hν hδ hp (prod_lower hN h1.2 hp) hz hz₀
    rw [norm_mul, norm_mul]
    calc ‖c ξ‖ * ‖ee ξ z‖ * P = ‖c ξ‖ * (‖ee ξ z‖ * P) := by ring
      _ ≤ ‖c ξ‖ * (Cs * ‖ee ξ z₀‖) := mul_le_mul_of_nonneg_left t (norm_nonneg _)
      _ = _ := by ring
  have sz := S1 c z hc up
  calc hh k c z = ‖ser c z‖ * P := rfl
    _ ≤ (∑' ξ, ‖c ξ * ee ξ z‖) * P := mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm sz) hP
    _ = ∑' ξ, ‖c ξ * ee ξ z‖ * P := tsum_mul_right.symm
    _ ≤ ∑' ξ, Cs * ‖c ξ * ee ξ z₀‖ := Summable.tsum_le_tsum term (sz.mul_right _) ((S1 c z₀ hc up₀).mul_left _)
    _ = _ := tsum_mul_left

theorem den (S1 : ∀ (c : F → ℂ) z, HasPolynomialGrowthCoeffs c → Up z → Summable fun ξ => ‖c ξ * ee ξ z‖)
    (S2 : ∀ c c' : F → ℂ, HasPolynomialGrowthCoeffs c → HasPolynomialGrowthCoeffs c' → (∀ z, Up z → ser c z = ser c' z) → c = c') {k : ℕ} {K : Subgroup (FiniteAdelicGL2₂ F)} {a : FourierCoefficientFamily F}
    (ha : IsParallelWeightModularForm k a) (hK : ∀ u ∈ K, ∀ g, a (g * u) = a g) {t : FiniteAdelicGL2₂ F} {N : ℕ}
    (hN : ∀ x : 𝓞 F, t⁻¹ * ι (nn ((N : F) * x)) * t ∈ K) {ξ : F} (hξ : a t ξ ≠ 0) (x : 𝓞 F) :
    ∃ n : ℤ, ∑ w : RP F, reE w ((N : F) * ξ * x) = n := by
  set b : F := (N : F) * x
  let γ : GL (Fin 2) F := nn b
  have hdet : γ.val.det = 1 := by simp [γ, nn, Matrix.det_fin_two]
  have hp : Pos γ.val.det := fun w => by rw [hdet]; simp
  have hinv : a (ι γ * t) = a t := by
    have := hK _ (hN x) t
    simpa [mul_assoc] using this
  let r : Pt F := fun w => ((reE w b : ℝ) : ℂ)
  have hact : ∀ z : Pt F, act (re2 γ) z = z + r := fun z => by
    funext w
    simp [act, moebiusAction₃, re2, γ, nn, r, GeneralLinearGroup.map]
  have hjk : ∀ z : Pt F, jk k (re2 γ) z = 1 := fun z => by
    simp [jk, jj, re2, γ, nn, GeneralLinearGroup.map, Matrix.det_fin_two]
  have hee : ∀ (η : F) (z : Pt F), ee η (z + r) = ee η z * ee η r := fun η z => by
    simp only [ee, ← Complex.exp_add, ← mul_add, ← Finset.sum_add_distrib, Pi.add_apply]
  have hr : ∀ η : F, ‖ee η r‖ = 1 := fun η => by
    rw [norm_traceExp]; simp [r]
  set c := a t
  let c' : F → ℂ := fun η => c η * ee η r
  have g0 : HasPolynomialGrowthCoeffs c := ha.1 t
  have g1 : HasPolynomialGrowthCoeffs c' := by
    obtain ⟨N', A, C, h0, h⟩ := g0
    refine ⟨N', A, C, h0, fun η => ⟨fun h1 => (h η).1 (left_ne_zero_of_mul h1), ?_⟩⟩
    simpa [c', norm_mul, hr] using (h η).2
  have e : c' = c := S2 c' c g1 g0 fun z hz => by
    have tr := ha.2 γ hp t z hz
    rw [hinv, hact, hjk, one_mul] at tr
    rw [← tr]
    simp only [ser, c', hee]
    exact tsum_congr fun η => by ring
  have e1 : ee ξ r = 1 := by
    have := congrFun e ξ
    simp only [c'] at this
    exact mul_left_cancel₀ hξ (by rw [this, mul_one])
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 e1
  refine ⟨n, ?_⟩
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
  have h2 : ∑ w, ((reE w ξ : ℝ) : ℂ) * r w = n := by
    refine mul_left_cancel₀ hpi ?_
    rw [hn]; ring
  have h3 : ((∑ w : RP F, reE w ((N : F) * ξ * x) : ℝ) : ℂ) = n := by
    rw [← h2, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [r, b, map_mul, Complex.ofReal_mul]
    ring
  exact_mod_cast h3
end SolubleTowers.RealEmbeddingTraceNorm
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.RealEmbeddingTraceNorm
open AutomorphicRepresentationsGL (RP FiniteAdeles₄ reE)
open SolubleTowers.H
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem gr_zero : HasPolynomialGrowthCoeffs (0 : F → ℂ) := ⟨1, 0, 0, one_pos, fun ξ => ⟨fun h => absurd rfl h, by simp⟩⟩

theorem ser_zero (z : Pt F) : ser (0 : F → ℂ) z = 0 := by simp [ser]

theorem ser_add (S1 : ∀ (c : F → ℂ) z, HasPolynomialGrowthCoeffs c → Up z → Summable fun ξ => ‖c ξ * ee ξ z‖) {c c' : F → ℂ} (r : ℂ)
    (h : HasPolynomialGrowthCoeffs c) (h' : HasPolynomialGrowthCoeffs c') {z : Pt F} (hz : Up z) : ser (c + r • c') z = ser c z + r * ser c' z := by
  have s := (S1 c z h hz).of_norm
  have s' := ((S1 c' z h' hz).of_norm).mul_left r
  simp only [ser]
  rw [← tsum_mul_left, ← s.tsum_add s']
  exact tsum_congr fun ξ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem cuspForm_zero {k : ℕ} {K : Subgroup (FiniteAdelicGL2₂ F)} {ω : (FiniteAdeles₄ F)ˣ →* ℂˣ} : IsHilbertCuspForm k K ω (0 : FourierCoefficientFamily F) := by
  refine ⟨⟨fun g => gr_zero, fun γ hp g z hz => ?_⟩, fun g => rfl, fun u _ g => rfl, fun z g => ?_⟩
  · simp only [Pi.zero_apply, ser_zero, mul_zero]
  · simp

theorem cuspForm_add_smul (S1 : ∀ (c : F → ℂ) z, HasPolynomialGrowthCoeffs c → Up z → Summable fun ξ => ‖c ξ * ee ξ z‖)
    (S5 : ∀ (c c' : F → ℂ) (t : ℂ), HasPolynomialGrowthCoeffs c → HasPolynomialGrowthCoeffs c' → HasPolynomialGrowthCoeffs (c + t • c')) {k : ℕ} {K : Subgroup (FiniteAdelicGL2₂ F)} {ω : (FiniteAdeles₄ F)ˣ →* ℂˣ}
    {a b : FourierCoefficientFamily F} (r : ℂ) (ha : IsHilbertCuspForm k K ω a) (hb : IsHilbertCuspForm k K ω b) : IsHilbertCuspForm k K ω (a + r • b) := by
  refine ⟨⟨fun g => S5 _ _ r (ha.1.1 g) (hb.1.1 g), fun γ hp g z hz => ?_⟩, fun g => ?_, fun u hu g => ?_, fun z g => ?_⟩
  · show ser (a (ι γ * g) + r • b (ι γ * g)) _ = _ * ser (a g + r • b g) _
    rw [ser_add S1 r (ha.1.1 _) (hb.1.1 _) (act_up hp hz), ser_add S1 r (ha.1.1 _) (hb.1.1 _) hz, ha.1.2 γ hp g z hz,
      hb.1.2 γ hp g z hz]
    ring
  · show a g 0 + r * b g 0 = 0
    rw [ha.2.1, hb.2.1]; simp
  · show a (g * u) + r • b (g * u) = a g + r • b g
    rw [ha.2.2.1 u hu, hb.2.2.1 u hu]
  · show a (dd z z * g) + r • b (dd z z * g) = (ω z : ℂ) • (a g + r • b g)
    rw [ha.2.2.2, hb.2.2.2, smul_add, smul_comm]

theorem coef (S3 : ∀ (c : F → ℂ) (y : RP F → ℝ) (B : ℝ), HasPolynomialGrowthCoeffs c → (∀ w, 0 < y w) → (∀ x : RP F → ℝ, ‖ser c fun w => x w + y w * Complex.I‖ ≤ B) →
      ∀ ξ, ‖c ξ‖ ≤ B * Real.exp (2 * Real.pi * ∑ w, reE w ξ * y w)) {k : ℕ} {c : F → ℂ} (hc : HasPolynomialGrowthCoeffs c) {B : ℝ}
    (hB : ∀ z, Up z → hh k c z ≤ B) {ξ : F} (hξ : Pos ξ) :
    ‖c ξ‖ ≤ B * Real.exp (2 * Real.pi * Fintype.card (RP F)) * (∏ w, √|reE w ξ|) ^ k := by
  have hs : ∀ w : RP F, 0 < √(reE w ξ) := fun w => Real.sqrt_pos.2 (hξ w)
  have habs : ∀ w : RP F, √|reE w ξ| = √(reE w ξ) := fun w => by rw [abs_of_pos (hξ w)]
  simp only [habs]
  set R := (∏ w : RP F, √(reE w ξ)) ^ k
  have hR : 0 < R := pow_pos (Finset.prod_pos fun w _ => hs w) _
  let y : RP F → ℝ := fun w => (reE w ξ)⁻¹
  have hy : ∀ w, 0 < y w := fun w => inv_pos.2 (hξ w)
  have t := S3 c y (B * R) hc hy (fun x => by
    have up : Up fun w => (x w : ℂ) + y w * Complex.I := fun w => by simpa using hy w
    have h1 := hB _ up
    have e : (∏ w : RP F, √((x w : ℂ) + y w * Complex.I).im) ^ k * R = 1 := by
      rw [← mul_pow, ← Finset.prod_mul_distrib]
      have : ∀ w : RP F, √(((x w : ℂ) + y w * Complex.I).im) * √(reE w ξ) = 1 := fun w => by
        have : ((x w : ℂ) + y w * Complex.I).im = (reE w ξ)⁻¹ := by simp [y]
        rw [this, Real.sqrt_inv]
        exact inv_mul_cancel₀ (hs w).ne'
      rw [Finset.prod_congr rfl fun w _ => this w, Finset.prod_const_one, one_pow]
    calc _ = hh k c (fun w => (x w : ℂ) + y w * Complex.I) * R := by
          simp only [hh]; rw [mul_assoc, e, mul_one]
      _ ≤ B * R := mul_le_mul_of_nonneg_right h1 hR.le) ξ
  have e : ∑ w, reE w ξ * y w = Fintype.card (RP F) := by
    simp only [y]
    rw [Finset.sum_congr rfl fun w _ => mul_inv_cancel₀ (hξ w).ne']
    simp
  rw [e] at t
  linarith

end SolubleTowers.RealEmbeddingTraceNorm
namespace SolubleTowers.H
open AutomorphicRepresentationsGL (RP FiniteAdeles₄ reE)
open SolubleTowers.RealEmbeddingTraceNorm

theorem finD (hA : FourierSeriesBasicProperties) (hR : Red) : CuspFormBoundedFiniteDetermination := by
  intro F _ _ _ k K ω hK hω
  obtain ⟨S1, S2, S3, S4, S5, S6, S7⟩ := hA F
  obtain ⟨T, δ, hδ, hT⟩ := hR F K hK
  have hred : ∀ a, IsHilbertCuspForm k K ω a → ∀ (g : FiniteAdelicGL2₂ F) (z : Pt F), Up z → ∃ t ∈ T, ∃ z' : Pt F, (∀ w, δ ≤ (z' w).im) ∧
      hh k (a g) z = hh k (a t) z' := fun a ha g z hz => by
    obtain ⟨γ, t, c, hp, ht, hu, hi⟩ := hT g z hz
    exact ⟨t, ht, _, hi, height_eq_of_mem_level ha hω hp hz hu⟩
  have hbd : ∀ a, IsHilbertCuspForm k K ω a → ∃ B : ℝ, ∀ (g : FiniteAdelicGL2₂ F) (z : Pt F), Up z → hh k (a g) z ≤ B := fun a ha => by
    choose B hB using fun t => bound S1 k (ha.1.1 t) (ha.2.1 t) hδ
    refine ⟨∑ t ∈ T, |B t|, fun g z hz => ?_⟩
    obtain ⟨t, ht, z', hz', e⟩ := hred a ha g z hz
    rw [e]
    exact ((hB t z' hz').trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun t => |B t|) (fun _ _ => abs_nonneg _) ht)
  refine ⟨hbd, ?_⟩
  let W : Submodule ℂ (FourierCoefficientFamily F) :=
    { carrier := {a | IsHilbertCuspForm k K ω a}
      zero_mem' := cuspForm_zero
      add_mem' := fun {a b} ha hb => by
        have := cuspForm_add_smul S1 S5 1 ha hb
        simpa using this
      smul_mem' := fun r a ha => by
        have := cuspForm_add_smul S1 S5 r cuspForm_zero ha
        simpa using this }
  refine ⟨W, fun a => Iff.rfl, ?_⟩
  choose Nt hNt0 hNt using fun t : FiniteAdelicGL2₂ F => conj_small t hK
  obtain ⟨D, hD0, hD⟩ := dual_den (F := F)
  set NN : ℕ := D * ∏ t ∈ T, Nt t
  have hNN : 0 < NN := Nat.mul_pos hD0 (Finset.prod_pos fun t _ => hNt0 t)
  have hsupp : ∀ a, IsHilbertCuspForm k K ω a → ∀ t ∈ T, ∀ ξ, a t ξ ≠ 0 → Pos ξ ∧ IsIntegral ℤ ((NN : F) * ξ) := fun a ha t ht ξ hξ => by
    obtain ⟨N', A, C, h0, h⟩ := ha.1.1 t
    refine ⟨((h ξ).1 hξ).1.resolve_left (by rintro rfl; exact hξ (ha.2.1 t)), ?_⟩
    have h1 := hD ((Nt t : F) * ξ) (den S1 S2 ha.1 ha.2.2.1 (hNt t) hξ)
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem Nt ht
    have e : (NN : F) * ξ = (m : F) * ((D : F) * ((Nt t : F) * ξ)) := by
      simp only [NN, hm]; push_cast; ring
    rw [e]
    have hm' : IsIntegral ℤ (m : F) := by simpa using isIntegral_algebraMap (R := ℤ) (A := F) (x := (m : ℤ))
    exact hm'.mul h1
  set d := Fintype.card (RP F)
  set ex := Real.exp (2 * Real.pi * d)
  have hex : 0 < ex := Real.exp_pos _
  obtain ⟨X, C, hX⟩ := S7 NN k δ (2 * ex)⁻¹ hNN hδ (by positivity)
  have hvan : ∀ a, IsHilbertCuspForm k K ω a → (∀ t ∈ T, ∀ ξ ∈ X, a t ξ = 0) → a = 0 := fun a ha h0 => by
    obtain ⟨B₀, hB₀⟩ := hbd a ha
    let Z : Set ℝ := {r | ∃ (g : FiniteAdelicGL2₂ F) (z : Pt F), Up z ∧ r = hh k (a g) z}
    have hZb : BddAbove Z := ⟨B₀, by rintro _ ⟨g, z, hz, rfl⟩; exact hB₀ g z hz⟩
    have upI : Up (fun _ => Complex.I : Pt F) := fun w => by simp
    have hZn : Z.Nonempty := ⟨_, 1, _, upI, rfl⟩
    set B := sSup Z
    have hle : ∀ (g : FiniteAdelicGL2₂ F) (z : Pt F), Up z → hh k (a g) z ≤ B := fun g z hz => le_csSup hZb ⟨g, z, hz, rfl⟩
    have hh0 : ∀ (g : FiniteAdelicGL2₂ F) (z : Pt F), 0 ≤ hh k (a g) z := fun g z =>
      mul_nonneg (norm_nonneg _) (pow_nonneg (Finset.prod_nonneg fun w _ => Real.sqrt_nonneg _) _)
    have hB0 : 0 ≤ B := (hh0 1 _).trans (hle 1 _ upI)
    have half : ∀ r ∈ Z, r ≤ B / 2 := by
      rintro _ ⟨g, z, hz, rfl⟩
      obtain ⟨t, ht, z', hz', e⟩ := hred a ha g z hz
      have up' : Up z' := fun w => lt_of_lt_of_le hδ (hz' w)
      have := (hX z' hz' (a t) (B * ex) (by positivity) fun ξ => ⟨hsupp a ha t ht ξ, by
        by_cases hξ : a t ξ = 0
        · rw [hξ, norm_zero]
          exact mul_nonneg (by positivity) (pow_nonneg (Finset.prod_nonneg fun w _ => Real.sqrt_nonneg _) _)
        · exact coef S3 (ha.1.1 t) (hle t) (hsupp a ha t ht ξ hξ).1⟩).2 (h0 t ht)
      rw [e]
      refine le_trans this (le_of_eq ?_)
      field_simp
    have hB : B = 0 := le_antisymm (by linarith [csSup_le hZn half]) hB0
    funext g
    show a g = (0 : F → ℂ)
    refine S2 _ _ (ha.1.1 g) gr_zero fun z hz => ?_
    rw [ser_zero]
    have h1 : hh k (a g) z ≤ 0 := hB ▸ hle g z hz
    have h2 : 0 < (∏ w, √(z w).im) ^ k := pow_pos (Finset.prod_pos fun w _ => Real.sqrt_pos.2 (hz w)) _
    by_contra hne
    have : 0 < hh k (a g) z := mul_pos (norm_pos_iff.2 hne) h2
    linarith
  let Φ : W →ₗ[ℂ] (T × X → ℂ) :=
    { toFun := fun a p => a.1 p.1.1 p.2.1
      map_add' := fun a b => rfl
      map_smul' := fun r a => rfl }
  refine FiniteDimensional.of_injective Φ ((injective_iff_map_eq_zero Φ).2 fun a h => ?_)
  refine Subtype.ext (hvan a.1 a.2 fun t ht ξ hξ => ?_)
  exact congrFun h (⟨t, ht⟩, ⟨ξ, hξ⟩)
end SolubleTowers.H
end
end
