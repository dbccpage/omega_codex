import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.BranchLemmas
open Polynomial IsLocalRing TensorProduct
variable {T A B R κ : Type} [CommRing T] [CommRing A] [CommRing B] [CommRing R] [Field κ] {ρ : B →+* κ}

def IsRes (ρ : B →+* κ) : Prop := ∀ y, IsUnit y ↔ ρ y ≠ 0

namespace IsRes
variable (h : IsRes ρ)
include h
theorem isLocal : IsLocalRing B :=
  have := ρ.domain_nontrivial
  .of_nonunits_add fun a b => by simp +contextual [h _]

theorem max [IsLocalRing B] : maximalIdeal B = RingHom.ker ρ := Ideal.ext fun y => (h y).not_left

theorem quot {I : Ideal B} (l : ∀ y ∈ I, ρ y = 0) : IsRes (Ideal.Quotient.lift I ρ l) :=
  Ideal.Quotient.mk_surjective.forall.2 fun y => ⟨fun u => (u.map _).ne_zero, fun n => ((h y).2 n).map _⟩
end IsRes

theorem exists_res (g : T →+* κ) (B : Type) [CommRing B] [Algebra T B] [(RingHom.ker g).IsPrime] [IsLocalization.AtPrime B (RingHom.ker g)] :
    ∃ ρ : B →+* κ, IsRes ρ ∧ ∀ t, ρ (algebraMap T B t) = g t := by
  refine ⟨IsLocalization.lift (M := (RingHom.ker g).primeCompl) (g := g) fun y => Ne.isUnit y.2, fun y => ?_, IsLocalization.lift_eq _⟩
  obtain ⟨a, u, rfl⟩ := IsLocalization.exists_mk'_eq (RingHom.ker g).primeCompl y
  rw [IsLocalization.AtPrime.isUnit_mk'_iff, Ne, IsLocalization.lift_mk'_spec, mul_zero]; rfl

theorem root_eq {P : R[X]} {a b : R} (ha : P.eval a = 0) (hb : P.eval b = 0) (u : IsUnit (P.derivative.eval a)) (n : (b - a) ^ 2 = 0) : a = b := by
  obtain ⟨k, e⟩ := P.binomExpansion a (b - a)
  exact Eq.symm (by simpa [ha, hb, n, u.mul_right_eq_zero, sub_eq_zero] using e.symm)

theorem map_root_eq {α : A →+* B} {f g : B →+* R} (e : f.comp α = g.comp α) {P : A[X]} {x} (r : P.eval₂ α x = 0) (u : IsUnit (P.derivative.eval₂ α x))
    (n : (g x - f x) ^ 2 = 0) : f x = g x :=
  root_eq (P := P.map (f.comp α)) (by rw [eval_map, ← hom_eval₂, r, map_zero]) (by rw [e, eval_map, ← hom_eval₂, r, map_zero])
    (by rw [derivative_map, eval_map, ← hom_eval₂]; exact u.map f) n

theorem unram_of [Algebra T B] (h : ∀ (R : Type) [CommRing R] [Algebra T R] (f g : B →ₐ[T] R), (∀ x, (g x - f x) ^ 2 = 0) → ∀ x, f x = g x) :
    Algebra.FormallyUnramified T B := Algebra.FormallyUnramified.iff_comp_injective.2 fun R _ _ _ sq f g e => AlgHom.ext <| h R f g fun x =>
  sq.le (Ideal.pow_mem_pow (Ideal.Quotient.eq.1 (AlgHom.congr_fun e x).symm) 2)

variable (T) in
structure Et [Algebra T B] (ρ : B →+* κ) (x : B) : Prop where
  res : IsRes ρ
  frac : ∀ y, ∃ Q P : T[X], IsUnit (aeval x Q) ∧ aeval x Q * y = aeval x P
  ess : Algebra.EssFiniteType T B
  unram : Algebra.FormallyUnramified T B

theorem Et.quot [Algebra T B] {x} (h : Et T ρ x) {I : Ideal B} (l : ∀ y ∈ I, ρ y = 0) : Et T (Ideal.Quotient.lift I ρ l) (Ideal.Quotient.mkₐ T I x) := by
  obtain ⟨r, fr, _, _⟩ := h
  refine ⟨r.quot l, (Ideal.Quotient.mkₐ_surjective T I).forall.2 fun y => (fr y).imp fun Q => .imp fun P h => ?_, inferInstance, inferInstance⟩
  simp only [aeval_algHom_apply, ← map_mul, h.2, h.1.map, and_self]

theorem Et.ext [Algebra T B] {x} (h : Et T ρ x) {f g : B →+* R} (e : f.comp (algebraMap T B) = g.comp (algebraMap T B)) (k : f x = g x) (y) : f y = g y := by
  have (Q : T[X]) : f (aeval x Q) = g (aeval x Q) := by simp only [aeval_def, hom_eval₂, e, k]
  obtain ⟨Q, P, u, e⟩ := h.frac y
  exact (u.map f).mul_left_cancel (by rw [← map_mul, this Q, ← map_mul, e, this])

theorem exists_et [Algebra T A] (M : Submonoid T) [IsLocalization M A] (g : A →+* κ) {χ : A[X]} (mo : χ.Monic) {t} (rt : χ.eval₂ g t = 0)
    (si : χ.derivative.eval₂ g t ≠ 0) : ∃ (B : Type) (_ : CommRing B) (_ : Algebra T B) (ρ : B →+* κ) (x : B) (α : A →+* B),
    Et T ρ x ∧ (∀ r, α (algebraMap T A r) = algebraMap T B r) ∧ ρ.comp α = g ∧ ρ x = t ∧ χ.eval₂ α x = 0 ∧
    ∀ (R : Type) [CommRing R] [IsLocalRing R] [HenselianRing R (maximalIdeal R)] (γ : A →+* R) μ, χ.eval₂ ((residue R).comp γ) μ = 0 →
      (∀ Q : T[X], Q.eval₂ ((residue R).comp (γ.comp (algebraMap T A))) μ = 0 → Q.eval₂ (g.comp (algebraMap T A)) t = 0) →
      ∃ ψ : B →+* R, ψ.comp α = γ ∧ residue R (ψ x) = μ := by
  let ε := eval₂RingHom (g.comp (algebraMap T A)) t
  have := RingHom.ker_isPrime ε
  obtain ⟨B, _, _, _, _, _, _⟩ : ∃ (B : Type) (_ : CommRing B) (_ : Algebra T B) (_ : Algebra T[X] B), IsScalarTower T T[X] B ∧ Algebra.EssFiniteType T B ∧
    IsLocalization.AtPrime B (RingHom.ker ε) := ⟨Localization.AtPrime (RingHom.ker ε), inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
  obtain ⟨ρ, res, hρ⟩ := exists_res ε B
  have c (r) : algebraMap T B r = algebraMap T[X] B (C r) := IsScalarTower.algebraMap_apply ..
  have ρc (r) : ρ (algebraMap T B r) = g (algebraMap T A r) := by simp [c, hρ, ε]
  obtain ⟨α, hα⟩ : ∃ α : A →+* B, ∀ r, α (algebraMap T A r) = algebraMap T B r :=
    ⟨_, IsLocalization.lift_eq (M := M) fun y => (res _).2 (by rw [ρc]; exact ((IsLocalization.map_units A y).map g).ne_zero)⟩
  have ρα : ρ.comp α = g := IsLocalization.ringHom_ext M (by ext; simp [hα, ρc])
  let x := algebraMap T[X] B X
  have ρx : ρ x = t := by simp [x, hρ, ε]
  let I : Ideal B := .span {χ.eval₂ α x}
  have l : ∀ y ∈ I, ρ y = 0 := (Ideal.span_singleton_le_iff_mem (RingHom.ker ρ)).2 (by rwa [RingHom.mem_ker, hom_eval₂, ρα, ρx])
  have fr (y : B ⧸ I) : ∃ Q P : T[X], IsUnit (aeval (Ideal.Quotient.mkₐ T I x) Q) ∧ aeval (Ideal.Quotient.mkₐ T I x) Q * y = aeval (Ideal.Quotient.mkₐ T I x) P := by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mkₐ_surjective T I y
    obtain ⟨z, e⟩ := IsLocalization.surj (RingHom.ker ε).primeCompl y
    simp only [aeval_algHom_apply, x, aeval_algebraMap_apply, aeval_X_left_apply]
    exact ⟨z.2, z.1, (IsLocalization.map_units B z.2).map _, by rw [← map_mul, mul_comm, e]⟩
  have r : χ.eval₂ ((Ideal.Quotient.mk I).comp α) (Ideal.Quotient.mk I x) = 0 := by rw [← hom_eval₂]; exact Ideal.Quotient.mk_singleton_self _
  refine ⟨B ⧸ I, inferInstance, inferInstance, Ideal.Quotient.lift I ρ l, Ideal.Quotient.mk I x, (Ideal.Quotient.mk I).comp α,
    ⟨res.quot l, fr, inferInstance, unram_of fun R _ _ f f' n y => ?_⟩, fun r => congrArg (Ideal.Quotient.mk I) (hα r), ρα, ρx, r, fun R _ _ _ γ μ rt le => ?_⟩
  · have k : f (Ideal.Quotient.mkₐ T I x) = f' (Ideal.Quotient.mkₐ T I x) :=
      map_root_eq (x := Ideal.Quotient.mk I x) (f := f.toRingHom) (g := f'.toRingHom) (IsLocalization.ringHom_ext M (by ext; simp [hα])) r
        (by rw [← hom_eval₂]; exact ((res _).2 (by rwa [hom_eval₂, ρα, ρx])).map _) (n _)
    obtain ⟨Q, P, u, e⟩ := fr y
    have (Q : T[X]) : f (aeval (Ideal.Quotient.mkₐ T I x) Q) = f' (aeval (Ideal.Quotient.mkₐ T I x) Q) := by rw [← aeval_algHom_apply, k, aeval_algHom_apply]
    exact (u.map f).mul_left_cancel (by rw [← map_mul, this Q, ← map_mul, e, this])
  have key (z) (e : residue R z = μ) : ∃ ψ : B →+* R, ψ.comp α = γ ∧ ψ x = z :=
    ⟨IsLocalization.lift (M := (RingHom.ker ε).primeCompl) (g := eval₂RingHom (γ.comp (algebraMap T A)) z)
      fun y => (residue_ne_zero_iff_isUnit _).1 fun h => y.2 (le _ (by rw [← e, ← hom_eval₂]; exact h)),
      IsLocalization.ringHom_ext M (by ext; simp [hα, c]), by simp [x]⟩
  obtain ⟨z, hz⟩ := residue_surjective μ
  obtain ⟨z', r', e⟩ := HenselianRing.is_henselian (I := maximalIdeal R) _ (mo.map γ) z (by rwa [← residue_eq_zero_iff, eval_map, hom_eval₂, hz]) (by
    obtain ⟨ψ, h, k⟩ := key z hz
    rw [derivative_map, eval_map, ← h, ← k, ← hom_eval₂]
    exact (((res _).2 (by rwa [hom_eval₂, ρα, ρx])).map _).map _)
  replace e : residue R z' = μ := (Ideal.Quotient.eq.2 e).trans hz
  obtain ⟨ψ, h, rfl⟩ := key z' e
  exact ⟨Ideal.Quotient.lift I ψ ((Ideal.span_singleton_le_iff_mem (RingHom.ker ψ)).2 (by rwa [RingHom.mem_ker, hom_eval₂, h, ← eval_map])), h, e⟩

theorem noeth_of_ess [Algebra T B] [Algebra.EssFiniteType T B] (N : Ideal T) [IsNoetherianRing (T ⧸ N)] (l : ∀ r ∈ N, algebraMap T B r = 0) : IsNoetherianRing B := by
  let := (Ideal.Quotient.lift N _ l).toAlgebra
  have : IsScalarTower T (T ⧸ N) B := .of_algebraMap_eq' rfl
  have := Algebra.EssFiniteType.of_comp T (T ⧸ N) B
  exact Algebra.EssFiniteType.isNoetherianRing (T ⧸ N) B

theorem IsRes.le_map [Algebra T B] [Algebra.EssFiniteType T B] [Algebra.FormallyUnramified T B] (h : IsRes ρ) :
    RingHom.ker ρ ≤ (RingHom.ker (ρ.comp (algebraMap T B))).map (algebraMap T B) := by
  have := h.isLocal
  let P := RingHom.ker (ρ.comp (algebraMap T B))
  have : P.IsPrime := RingHom.ker_isPrime _
  let := (IsLocalization.lift (S := Localization.AtPrime P) (M := P.primeCompl) (g := algebraMap T B) fun y => (h _).2 y.2).toAlgebra
  have : IsScalarTower T (Localization.AtPrime P) B := .of_algebraMap_eq' (IsLocalization.lift_comp _).symm
  have := Algebra.EssFiniteType.of_comp T (Localization.AtPrime P) B
  have := Algebra.FormallyUnramified.of_restrictScalars T (Localization.AtPrime P) B
  have e : (maximalIdeal _).map (algebraMap (Localization.AtPrime P) B) = P.map (algebraMap T B) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  have : IsLocalHom (algebraMap (Localization.AtPrime P) B) := ⟨fun a u => by_contra fun n => (h _).1 u <|
    (Ideal.map_comap_le (K := RingHom.ker ρ)) (e.le (Ideal.mem_map_of_mem _ n))⟩
  rw [← e, Algebra.FormallyUnramified.map_maximalIdeal, h.max]

variable [CharZero κ]

theorem IsRes.embed [IsArtinianRing B] (h : IsRes ρ) : ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (_ : IsArtinianRing R) (i : B →+* R) (σ : κ →+* ResidueField R),
    Function.Injective i ∧ ∀ y, residue R (i y) = σ (ρ y) := by
  have := h.isLocal
  have nil : IsNilpotent (maximalIdeal B) := (isArtinianRing_iff_isNilpotent_maximalIdeal B).1 ‹_›
  obtain ⟨k, _, r, su, ker⟩ : ∃ (k : Type) (_ : Field k) (r : B →+* k), Function.Surjective r ∧ RingHom.ker r = maximalIdeal B :=
    ⟨_, inferInstance, residue B, residue_surjective, ker_residue⟩
  obtain ⟨s, hs⟩ : ∃ s : k →+* B, ∀ a, r (s a) = a := by
    let q : ℚ →+* B := IsLocalization.lift (M := nonZeroDivisors ℤ) (g := Int.castRingHom B) fun n => (h _).2 (by simp)
    let := q.toAlgebra
    have : CharZero k := charZero_of_injective_ringHom (r.comp q).injective
    obtain ⟨S, b⟩ := exists_isTranscendenceBasis ℚ k
    have := b.isAlgebraic_field
    have : Algebra.FormallySmooth ℚ k := .of_algebraicIndependent_of_isSeparable b.1
    exact ⟨AlgHom.toRingHom _, Algebra.FormallySmooth.liftOfSurjective_apply (.id ℚ k) r.toRatAlgHom su (show IsNilpotent (RingHom.ker r) from ker ▸ nil)⟩
  let := s.toAlgebra
  let := (ρ.comp s).toAlgebra
  have z {y} (e : r y = 0) : IsNilpotent y := nil.imp fun n k => k.le (Ideal.pow_mem_pow (ker.le e) n)
  have : Module.Finite k B := Module.finite_of_surjective_of_ker_le_nilradical (⟨r, hs⟩ : B →ₐ[k] k) su (fun _ => z) (IsNoetherian.noetherian _)
  let i : B →ₐ[k] κ ⊗[k] B := Algebra.TensorProduct.includeRight
  have n1 (y) : IsNilpotent (i y - algebraMap κ _ (ρ y)) := by
    have : IsNilpotent (y - s (r y)) := z (by simp [hs])
    have e := (this.map ρ).eq_zero
    rw [map_sub, sub_eq_zero] at e
    rw [e, show algebraMap κ (κ ⊗[k] B) (ρ (s (r y))) = i (s (r y)) from (i.commutes _).symm, ← map_sub]
    exact this.map i
  have n2 (y : κ ⊗[k] B) : ∃ t, y - algebraMap κ _ t ∈ nilradical _ := by
    induction y with
    | zero => exact ⟨0, by simp⟩
    | add _ _ a b => exact ⟨_ + _, by rw [map_add, add_sub_add_comm]; exact add_mem a.choose_spec b.choose_spec⟩
    | tmul t y => exact ⟨t * ρ y, by simpa [i, mul_sub] using (nilradical _).mul_mem_left (algebraMap κ _ t) (n1 y)⟩
  have inj : Function.Injective i := Algebra.TensorProduct.includeRight_injective (algebraMap k κ).injective
  have := inj.nontrivial
  have n3 (y : κ ⊗[k] B) (n : ¬ IsUnit y) : y ∈ nilradical _ := by
    obtain ⟨t, e⟩ := n2 y
    obtain rfl | ne := eq_or_ne t 0
    · simpa using e
    · exact (n (by simpa using IsNilpotent.isUnit_add_right_of_commute e (ne.isUnit.map (algebraMap κ _)) (.all ..))).elim
  have : IsLocalRing (κ ⊗[k] B) := .of_nonunits_add fun a b ha hb => IsNilpotent.not_isUnit (Ideal.add_mem _ (n3 a ha) (n3 b hb))
  exact ⟨κ ⊗[k] B, inferInstance, this, .of_finite κ _, i, (residue _).comp (algebraMap κ _), inj, fun y => sub_eq_zero.1 ((n1 y).map (residue _)).eq_zero⟩

variable (ρ) in
def Tests (I : Ideal B) (y : B) : Prop := ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsArtinianRing R] (ψ : B →+* R) (σ : κ →+* ResidueField R),
  (∀ y, residue R (ψ y) = σ (ρ y)) → (∀ y ∈ I, ψ y = 0) → ψ y = 0

theorem IsRes.test (h : IsRes ρ) {I : Ideal B} [IsNoetherianRing (B ⧸ I)] {y} (t : Tests ρ I y) : y ∈ I := by
  by_cases! l : ∃ y ∈ I, ρ y ≠ 0
  · obtain ⟨u, m, n⟩ := l; exact I.mem_of_dvd ((h u).2 n).dvd m
  have q := h.quot l
  have := q.isLocal
  refine Ideal.Quotient.eq_zero_iff_mem.1 ((Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal (B ⧸ I)).ne_top).le (Ideal.mem_iInf.2 fun n =>
    Ideal.pow_le_pow_right n.le_succ ?_))
  have q' := q.quot (I := maximalIdeal _ ^ (n + 1)) fun y m => q.max.le (Ideal.pow_le_self n.succ_ne_zero m)
  have := q'.isLocal
  have : IsArtinianRing ((B ⧸ I) ⧸ maximalIdeal (B ⧸ I) ^ (n + 1)) := (isArtinianRing_iff_isNilpotent_maximalIdeal _).2
    ⟨n + 1, by rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk (maximalIdeal (B ⧸ I) ^ (n + 1))) Ideal.Quotient.mk_surjective, ← Ideal.map_pow, Ideal.map_quotient_self]; rfl⟩
  obtain ⟨R, _, _, _, i, σ, inj, e⟩ := q'.embed
  exact Ideal.Quotient.eq_zero_iff_mem.1 <| (map_eq_zero_iff i inj).1 <| t R ((i.comp (Ideal.Quotient.mk _)).comp (Ideal.Quotient.mk I)) σ (fun _ => e _)
    fun y m => by rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 m, map_zero]
end ArtinAllFields.EF.RankInduction₂.Purity₃.BranchLemmas
