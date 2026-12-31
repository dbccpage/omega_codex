import Mathlib
import Gln.ForMathlib.Compatibility.Statements
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
section
open scoped TensorProduct
set_option linter.style.haveILetI false
noncomputable section
namespace ModularityOverCMFields.ValuationRingReducedAlgebra

attribute [local instance] Ideal.Quotient.field in
theorem red_field {R A Ω K : Type} [CommRing R] [IsDomain R] [CharZero R] [CommRing A] [Algebra R A]
    [Field Ω] [Algebra R Ω] [Field K] [Algebra R K] [IsFractionRing R K] [Algebra K Ω] [IsScalarTower R K Ω]
    [Module.Finite R A] [IsReduced A] : IsReduced (Ω ⊗[R] A) := by
  haveI : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective R K)
  have hB : IsReduced (K ⊗[R] A) := by
    letI := Algebra.TensorProduct.rightAlgebra (R := R) (A := K) (B := A)
    exact isReduced_localizationPreserves (Algebra.algebraMapSubmonoid A (nonZeroDivisors R)) (K ⊗[R] A) ‹_›
  haveI : IsArtinianRing (K ⊗[R] A) := .of_finite K _
  have hE : Algebra.FormallyEtale K (K ⊗[R] A) := by
    have (I : MaximalSpectrum (K ⊗[R] A)) : Algebra.FormallyEtale K ((K ⊗[R] A) ⧸ I.asIdeal) := by
      rw [Algebra.FormallyEtale.iff_isSeparable]
      infer_instance
    exact .of_equiv ((IsArtinianRing.equivPi (K ⊗[R] A)).restrictScalars K).symm
  have h2 := Algebra.FormallyUnramified.isReduced_of_field Ω (Ω ⊗[K] (K ⊗[R] A))
  exact isReduced_of_injective (Algebra.TensorProduct.cancelBaseChange R K Ω Ω A).symm.toRingEquiv.toRingHom
    (Algebra.TensorProduct.cancelBaseChange R K Ω Ω A).symm.injective

theorem red_base {R A Ω : Type} [CommRing R] [IsDomain R] [CharZero R] [CommRing A] [Algebra R A]
    [Field Ω] [Algebra R Ω] [FaithfulSMul R Ω] [Module.Finite R A] [IsReduced A] :
    IsReduced (Ω ⊗[R] A) := by
  letI : Algebra (FractionRing R) Ω := FractionRing.liftAlgebra R Ω
  exact red_field (K := FractionRing R)

attribute [local instance] Ideal.Quotient.field in
theorem pts_sep {Ω C : Type} [Field Ω] [IsAlgClosed Ω] [CommRing C] [Algebra Ω C] [Module.Finite Ω C] [IsReduced C]
    (t : C) (h : ∀ φ : C →ₐ[Ω] Ω, φ t = 0) : t = 0 := by
  haveI : IsArtinianRing C := .of_finite Ω C
  apply (IsArtinianRing.equivPi C).injective
  rw [map_zero]
  funext m
  have hs : Function.Bijective (Algebra.ofId Ω (C ⧸ m.asIdeal)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let e := AlgEquiv.ofBijective (Algebra.ofId Ω (C ⧸ m.asIdeal)) hs
  have h1 := h (e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ Ω m.asIdeal))
  have h2 : Ideal.Quotient.mk m.asIdeal t = 0 := by
    have : e.symm (Ideal.Quotient.mk m.asIdeal t) = 0 := h1
    simpa using this
  rw [IsArtinianRing.equivPi_apply]
  exact h2

section Abs
variable {R A Ω J : Type} [CommRing R] [IsDomain R] [ValuationRing R] [CharZero R] [Field Ω] [IsAlgClosed Ω]
  [Algebra R Ω] [FaithfulSMul R Ω] {S : ValuationSubring Ω} [Algebra R S] [IsScalarTower R S Ω]
  [CommRing A] [Algebra R A] [Module.Finite R A] [Module.IsTorsionFree R A]

theorem inj_abs (θ : J → A →ₐ[R] S) (sep : ∀ a, (∀ j, θ j a = 0) → a = 0)
    (all : ∀ φ : A →ₐ[R] S, ∃ j, φ = θ j) (t : S ⊗[R] A)
    (ht : ∀ j, Algebra.TensorProduct.productMap (AlgHom.id R S) (θ j) t = 0) : t = 0 := by
  haveI : IsReduced A := isReduced_of_injective (RingHom.pi fun j => (θ j : A →+* S)) (by
    rw [injective_iff_map_eq_zero]
    intro a ha
    exact sep a fun j => congrFun ha j)
  haveI : IsReduced (Ω ⊗[R] A) := red_base
  haveI : Module.Flat R A := (Module.Flat.flat_iff_torsion_eq_bot_of_isBezout).2
    (Submodule.isTorsionFree_iff_torsion_eq_bot.1 inferInstance)
  let i : S →ₗ[R] Ω := (IsScalarTower.toAlgHom R S Ω).toLinearMap
  have hi : Function.Injective i := Subtype.val_injective
  have h0 : LinearMap.rTensor A i t = 0 := by
    refine pts_sep (Ω := Ω) _ fun φ => ?_
    let ψ : A →ₐ[R] Ω := (φ.restrictScalars R).comp Algebra.TensorProduct.includeRight
    have hint : ∀ a, ψ a ∈ S := by
      intro a
      have h1 : IsIntegral R (ψ a) := (Algebra.IsIntegral.isIntegral a).map ψ
      have h2 : IsIntegral S (ψ a) := h1.tower_top
      obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h2
      rw [← hy]
      exact y.2
    let φ' : A →ₐ[R] S :=
      { toRingHom := (ψ : A →+* Ω).codRestrict S.toSubring hint
        commutes' := fun r => Subtype.ext (by
          have := ψ.commutes r
          exact this.trans (IsScalarTower.algebraMap_apply R S Ω r)) }
    obtain ⟨j, hj⟩ := all φ'
    have key : ∀ u : S ⊗[R] A, φ (LinearMap.rTensor A i u) =
        ((Algebra.TensorProduct.productMap (AlgHom.id R S) (θ j) u : S) : Ω) := by
      intro u
      induction u with
      | zero => simp
      | add a b ha hb => simp [ha, hb]
      | tmul s a =>
        have h3 : (s : Ω) ⊗ₜ[R] a = (s : Ω) • ((1 : Ω) ⊗ₜ[R] a) := by
          simp [TensorProduct.smul_tmul']
        have h4 : φ ((1 : Ω) ⊗ₜ[R] a) = ((θ j a : S) : Ω) := by
          rw [← hj]; rfl
        have h5 : i s = (s : Ω) := rfl
        simp only [LinearMap.rTensor_tmul, h5, Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply]
        rw [h3, map_smul, h4]
        simp
    rw [key, ht j]
    rfl
  exact Module.Flat.rTensor_preserves_injective_linearMap i hi (by rw [h0, map_zero])

theorem mvPolynomial_eval_eq_zero_of_points {X T B : Type} [CommRing T] [Algebra R T] [CommRing B] (θ : J → A →ₐ[R] S)
    (sep : ∀ a, (∀ j, θ j a = 0) → a = 0) (all : ∀ φ : A →ₐ[R] S, ∃ j, φ = θ j) (x : X → T) (c : X → A)
    (rel : ∀ p : MvPolynomial X R, MvPolynomial.aeval c p = 0 → MvPolynomial.aeval x p = 0)
    (u : S →+* B) (v : T →+* B) (cmp : ∀ r, u (algebraMap R S r) = v (algebraMap R T r))
    (Q : MvPolynomial X S) (hQ : ∀ j, MvPolynomial.eval (fun i => θ j (c i)) Q = 0) :
    MvPolynomial.eval₂ u (fun i => v (x i)) Q = 0 := by
  haveI : Module.IsTorsionFree R Ω := Module.isTorsionFree_iff_faithfulSMul.2 inferInstance
  have hS : Module.IsTorsionFree R S := Function.Injective.moduleIsTorsionFree (N := Ω)
    (IsScalarTower.toAlgHom R S Ω).toLinearMap Subtype.val_injective (fun r s => map_smul _ r s)
  haveI : Module.Flat R S := (Module.Flat.flat_iff_torsion_eq_bot_of_isBezout).2
    (Submodule.isTorsionFree_iff_torsion_eq_bot.1 hS)
  let ev : MvPolynomial X R →ₐ[R] A := MvPolynomial.aeval c
  let f : (MvPolynomial X R ⧸ RingHom.ker ev) →ₐ[R] A := Ideal.kerLiftAlg ev
  have hf : Function.Injective f := Ideal.kerLiftAlg_injective ev
  let g : (MvPolynomial X R ⧸ RingHom.ker ev) →ₐ[R] T :=
    Ideal.Quotient.liftₐ (RingHom.ker ev) (MvPolynomial.aeval x) (fun p hp => rel p hp)
  letI : Algebra R B := (u.comp (algebraMap R S)).toAlgebra
  let u' : S →ₐ[R] B := { u with commutes' := fun r => rfl }
  let v' : T →ₐ[R] B := { v with commutes' := fun r => (cmp r).symm }
  let w : S ⊗[R] (MvPolynomial X R ⧸ RingHom.ker ev) →ₐ[R] B :=
    Algebra.TensorProduct.productMap u' (v'.comp g)
  let y : X → S ⊗[R] (MvPolynomial X R ⧸ RingHom.ker ev) :=
    fun i => 1 ⊗ₜ Ideal.Quotient.mk _ (MvPolynomial.X i)
  let q := MvPolynomial.eval₂ (Algebra.TensorProduct.includeLeftRingHom) y Q
  let m := Algebra.TensorProduct.map (AlgHom.id R S) f
  have hm : Function.Injective m :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := S) f.toLinearMap hf
  have hq : m q = 0 := by
    refine inj_abs θ sep all _ fun j => ?_
    let k : S ⊗[R] (MvPolynomial X R ⧸ RingHom.ker ev) →+* S :=
      ((Algebra.TensorProduct.productMap (AlgHom.id R S) (θ j)).comp m : _ →ₐ[R] S)
    have h1 : k q = MvPolynomial.eval (fun i => θ j (c i)) Q := by
      refine (MvPolynomial.eval₂_comp_left (S₁ := S ⊗[R] (MvPolynomial X R ⧸ RingHom.ker ev)) (S₂ := S) k _ _ Q).trans ?_
      have h2 : k.comp Algebra.TensorProduct.includeLeftRingHom = RingHom.id S := by
        ext s
        simp [k, m]
      have h3 : k ∘ y = fun i => θ j (c i) := by
        funext i
        simp [k, m, y, f, ev]
      rw [h2, h3]
      rfl
    rw [← hQ j, ← h1]
    rfl
  have hq0 : q = 0 := hm (by rw [hq, map_zero])
  have h1 : w.toRingHom q = MvPolynomial.eval₂ u (fun i => v (x i)) Q := by
    refine (MvPolynomial.eval₂_comp_left (S₁ := S ⊗[R] (MvPolynomial X R ⧸ RingHom.ker ev)) (S₂ := B) w.toRingHom _ _ Q).trans ?_
    have h2 : w.toRingHom.comp Algebra.TensorProduct.includeLeftRingHom = u := by
      ext s
      simp [w, u']
    have h3 : w.toRingHom ∘ y = fun i => v (x i) := by
      funext i
      have hg : g (Ideal.Quotient.mk _ (MvPolynomial.X i)) = x i := MvPolynomial.aeval_X x i
      change u' 1 * v' (g (Ideal.Quotient.mk _ (MvPolynomial.X i))) = v (x i)
      rw [hg, map_one, one_mul]
      rfl
    rw [h2, h3]
  rw [← h1, hq0, map_zero]

end Abs
end ModularityOverCMFields.ValuationRingReducedAlgebra
end
end
section
open Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.CohomologyVanishingAdicLift
variable {R : Type} [CommRing R]
def SerSum (w : R) (P : Type) [AddCommGroup P] [Module R P] : Prop :=
  ∀ u : ℕ → P, ∃ L, ∀ N, ∃ y, L = ∑ n ∈ range N, w ^ n • u n + w ^ N • y
def IsHausdorffAdicallySeparatedBy (w : R) (P : Type) [AddCommGroup P] [Module R P] : Prop :=
  ∀ z : P, (∀ N : ℕ, ∃ y, z = w ^ N • y) → z = 0
variable {P Q : Type} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
theorem mem_pow_iff (w : R) (N : ℕ) (x : P) :
    x ∈ ((Ideal.span {w}) ^ N • ⊤ : Submodule R P) ↔ ∃ y, x = w ^ N • y := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨fun ⟨y, _, h⟩ => ⟨y, h.symm⟩, fun ⟨y, h⟩ => ⟨y, trivial, h.symm⟩⟩
theorem serSum_of (w : R) [h : IsPrecomplete (Ideal.span {w}) P] : SerSum w P := by
  intro u
  have hf : ∀ {m n : ℕ}, m ≤ n → (∑ k ∈ range m, w ^ k • u k) ≡ (∑ k ∈ range n, w ^ k • u k)
      [SMOD ((Ideal.span {w}) ^ m • ⊤ : Submodule R P)] := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact SModEq.rfl
    | succ n hmn ih =>
      refine ih.trans ?_
      rw [SModEq.sub_mem, sum_range_succ, sub_add_cancel_left, neg_mem_iff, mem_pow_iff]
      exact ⟨w ^ (n - m) • u n, by rw [smul_smul, ← pow_add, Nat.add_sub_cancel' hmn]⟩
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := Ideal.span {w}) _ hf
  refine ⟨L, fun N => ?_⟩
  have := hL N
  rw [SModEq.sub_mem, mem_pow_iff] at this
  obtain ⟨y, hy⟩ := this
  exact ⟨-y, by rw [smul_neg, ← hy]; abel⟩
theorem isAdicallySeparatedBy_of_isHausdorff (w : R) [h : IsHausdorff (Ideal.span {w}) P] : IsHausdorffAdicallySeparatedBy w P := by
  intro z hz
  refine IsHausdorff.haus' (I := Ideal.span {w}) z fun n => ?_
  rw [SModEq.sub_mem, sub_zero, mem_pow_iff]
  exact hz n
theorem serSum_pi {ι : Type} {w : R} (h : SerSum w P) : SerSum w (ι → P) := by
  intro u
  choose L hL using fun i => h fun n => u n i
  refine ⟨L, fun N => ?_⟩
  choose y hy using fun i => hL i N
  exact ⟨y, funext fun i => by simp [hy i, Finset.sum_apply]⟩
theorem isHausdorffAdicallySeparatedBy_pi {ι : Type} {w : R} (h : IsHausdorffAdicallySeparatedBy w P) : IsHausdorffAdicallySeparatedBy w (ι → P) := by
  intro z hz
  funext i
  refine h _ fun N => ?_
  obtain ⟨y, hy⟩ := hz N
  exact ⟨y i, by rw [hy]; rfl⟩
theorem serSum_prod {w : R} (h : SerSum w P) (h' : SerSum w Q) : SerSum w (P × Q) := by
  intro u
  obtain ⟨L, hL⟩ := h fun n => (u n).1
  obtain ⟨L', hL'⟩ := h' fun n => (u n).2
  refine ⟨(L, L'), fun N => ?_⟩
  obtain ⟨y, hy⟩ := hL N
  obtain ⟨y', hy'⟩ := hL' N
  exact ⟨(y, y'), Prod.ext (by simp [hy, Prod.fst_sum]) (by simp [hy', Prod.snd_sum])⟩
theorem isHausdorffAdicallySeparatedBy_of_injective {w : R} (f : P →ₗ[R] Q) (hf : Function.Injective f) (h : IsHausdorffAdicallySeparatedBy w Q) : IsHausdorffAdicallySeparatedBy w P := by
  intro z hz
  refine hf ?_
  rw [map_zero]
  refine h _ fun N => ?_
  obtain ⟨y, hy⟩ := hz N
  exact ⟨f y, by rw [hy, map_smul]⟩
theorem serSum_restrict {S : Type} [CommRing S] [Algebra R S] [Module S P] [IsScalarTower R S P] {w : R}
    (h : SerSum (algebraMap R S w) P) : SerSum w P := by
  intro u
  obtain ⟨L, hL⟩ := h u
  exact ⟨L, fun N => by simpa only [← map_pow, algebraMap_smul] using hL N⟩
theorem isHausdorffAdicallySeparatedBy_of_algebraMap {S : Type} [CommRing S] [Algebra R S] [Module S P] [IsScalarTower R S P] {w : R}
    (h : IsHausdorffAdicallySeparatedBy (algebraMap R S w) P) : IsHausdorffAdicallySeparatedBy w P := by
  intro z hz
  exact h z fun N => by simpa only [← map_pow, algebraMap_smul] using hz N
theorem nakayama_surjective_of_separated {w : R} (φ : P →ₗ[R] Q) (hs : SerSum w P) (hh : IsHausdorffAdicallySeparatedBy w Q)
    (step : ∀ z, ∃ p z₁, z = φ p + w • z₁) : Function.Surjective φ := by
  intro z
  choose s t hst using step
  have key : ∀ N, z = φ (∑ n ∈ range N, w ^ n • s (t^[n] z)) + w ^ N • t^[N] z := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have e : t^[N + 1] z = t (t^[N] z) := Function.iterate_succ_apply' t N z
      rw [sum_range_succ, map_add, map_smul, e, pow_succ, mul_smul, add_assoc, ← smul_add, ← hst]
      exact ih
  obtain ⟨L, hL⟩ := hs fun n => s (t^[n] z)
  refine ⟨L, ?_⟩
  have h0 : z - φ L = 0 := hh _ fun N => by
    obtain ⟨y, hy⟩ := hL N
    refine ⟨t^[N] z - φ y, ?_⟩
    have k := key N
    rw [smul_sub, hy, map_add, map_smul]
    generalize φ (∑ n ∈ range N, w ^ n • s (t^[n] z)) = a at k ⊢
    generalize w ^ N • t^[N] z = b at k ⊢
    subst k
    abel
  exact (sub_eq_zero.1 h0).symm
theorem fin_core [IsNoetherianRing R] {Y Z H H' : Type} [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    [AddCommGroup H] [Module R H] [AddCommGroup H'] [Module R H'] [Module.Finite R H'] {w : R}
    (hR : SerSum w R) (hY : SerSum w Y) (hZ : IsHausdorffAdicallySeparatedBy w Z) (b : Y →ₗ[R] Z) (π : Z →ₗ[R] H) (q : H →ₗ[R] H')
    (hπ : Function.Surjective π) (hb : ∀ z, π z = 0 → ∃ y, b y = z) (hbz : ∀ y, π (b y) = 0)
    (hq : ∀ h, q h = 0 → ∃ h₁, h = w • h₁) : Module.Finite R H := by
  have fg : (LinearMap.range q).FG := IsNoetherian.noetherian _
  obtain ⟨n, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.1 fg
  have hx : ∀ i, ∃ z, q (π z) = s i := fun i => by
    have h1 : s i ∈ LinearMap.range q := hs ▸ Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨h, hh⟩ := h1
    obtain ⟨z, rfl⟩ := hπ h
    exact ⟨z, hh⟩
  choose x hx using hx
  let ψ : (Fin n → R) →ₗ[R] Z := Fintype.linearCombination R x
  have hψ : ∀ c, q (π (ψ c)) = ∑ i, c i • s i := fun c => by
    simp [ψ, Fintype.linearCombination_apply, hx]
  have hsurj := nakayama_surjective_of_separated (ψ.coprod b) (serSum_prod (serSum_pi hR) hY) hZ (fun z => by
    have h1 : q (π z) ∈ Submodule.span R (Set.range s) := hs ▸ ⟨π z, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 h1
    have h0 : q (π (z - ψ c)) = 0 := by rw [map_sub, map_sub, hψ, hc, sub_self]
    obtain ⟨h₁, hh⟩ := hq _ h0
    obtain ⟨z₁, rfl⟩ := hπ h₁
    have h2 : π (z - ψ c - w • z₁) = 0 := by rw [map_sub, hh, map_smul, sub_self]
    obtain ⟨y, hy⟩ := hb _ h2
    refine ⟨(c, y), z₁, ?_⟩
    rw [LinearMap.coprod_apply, hy]
    abel)
  refine Module.Finite.of_surjective (π ∘ₗ ψ) fun h => ?_
  obtain ⟨z, rfl⟩ := hπ h
  obtain ⟨⟨c, y⟩, rfl⟩ := hsurj z
  exact ⟨c, by simp [hbz]⟩
theorem cayleyHamilton_exists_not_mem_smul_eq_zero {T H : Type} [CommRing T] [Algebra R T] [AddCommGroup H] [Module T H] [Module R H]
    [IsScalarTower R T H] [Module.Finite R H] (w : R) (m : Ideal T) (hm : m.IsPrime) (hw : algebraMap R T w ∈ m)
    (t : T) (ht : t ∉ m) (h : ∀ x : H, ∃ y, t • x = w • y) : ∃ s, s ∉ m ∧ ∀ x : H, s • x = 0 := by
  let f : H →ₗ[R] H := Algebra.lsmul R R H t
  have hf : LinearMap.range f ≤ Ideal.span {w} • ⊤ := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := h x
    have := (mem_pow_iff (P := H) w 1 (f x)).2 ⟨y, by simpa [f] using hy⟩
    simpa using this
  obtain ⟨p, hp, -, hc, h0⟩ := LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero R f (Ideal.span {w}) hf
  refine ⟨Polynomial.aeval t p, fun hs => ?_, fun x => ?_⟩
  · rw [Polynomial.aeval_eq_sum_range, sum_range_succ, hp.coeff_natDegree, one_smul] at hs
    refine ht (hm.mem_of_pow_mem p.natDegree ((Ideal.add_mem_iff_right _ ?_).1 hs))
    refine Ideal.sum_mem _ fun k hk => ?_
    have hk' : k < p.natDegree := mem_range.1 hk
    have h2 : p.coeff k ∈ Ideal.span {w} := Ideal.pow_le_self (Nat.sub_ne_zero_of_lt hk') (hc k)
    obtain ⟨c, hc'⟩ := Ideal.mem_span_singleton'.1 h2
    rw [Algebra.smul_def, ← hc', map_mul]
    exact m.mul_mem_right _ (m.mul_mem_left _ hw)
  · have h3 : Polynomial.aeval f p = Algebra.lsmul R R H (Polynomial.aeval t p) :=
      Polynomial.aeval_algHom_apply (Algebra.lsmul R R H) t p
    have := congr($(h3.symm.trans h0) x)
    simpa using this
end ModularityOverCMFields.CohomologyVanishingAdicLift
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ModularityOverCMFields.CohomologyVanishingAdicLift
variable {O T Γ : Type} [CommRing O] [CommRing T] [Algebra O T] [Group Γ]
def restrictScalarsMap (O : Type) [CommRing O] [Algebra O T] {A B : Type} [AddCommGroup A] [Module T A] [AddCommGroup B] [Module T B]
    (f : A →ₗ[T] B) : RestrictScalars O T A →ₗ[O] RestrictScalars O T B where
  toFun x := f x
  map_add' := f.map_add
  map_smul' a x := f.map_smul (algebraMap O T a) x
theorem coh_smul (w : T) (M : Rep T Γ) (i : M ⟶ M) (hi : ∀ x, i.hom x = w • x) (j : ℕ)
    (x : groupCohomology M j) : ((functor T Γ j).map i).hom x = w • x := by
  induction x using groupCohomology_induction_on with
  | h z =>
    have h1 := π_map_apply (MonoidHom.id Γ) i j z
    have h2 : cocyclesMap (MonoidHom.id Γ) i j z = w • z := by
      apply (ModuleCat.mono_iff_injective (iCocycles M j)).1 inferInstance
      have := congr($(HomologicalComplex.cyclesMap_i (cochainsMap (MonoidHom.id Γ) i) j).hom z)
      refine Eq.trans this ?_
      rw [map_smul]
      funext x
      exact hi _
    rw [h2, map_smul] at h1
    exact h1
theorem serSum_restrictScalars {A : Type} [AddCommGroup A] [Module T A] {w : O} (h : SerSum (algebraMap O T w) A) :
    SerSum w (RestrictScalars O T A) := by
  intro u
  obtain ⟨L, hL⟩ := h u
  refine ⟨L, fun N => ?_⟩
  have := hL N
  simp only [← map_pow] at this
  exact this
theorem isHausdorffAdicallySeparatedBy_restrictScalars {A : Type} [AddCommGroup A] [Module T A] {w : O} (h : IsHausdorffAdicallySeparatedBy (algebraMap O T w) A) :
    IsHausdorffAdicallySeparatedBy w (RestrictScalars O T A) := by
  intro z hz
  refine h z fun N => ?_
  have := hz N
  simp only [← map_pow]
  exact this
theorem cyc_exact {c : ComplexShape ℕ} (K : HomologicalComplex (ModuleCat T) c) (i j : ℕ) (hij : c.prev j = i)
    (z : K.cycles j) (hz : (K.homologyπ j).hom z = 0) : ∃ y, (K.toCycles i j).hom y = z := by
  have hS := (ShortComplex.mk (K.toCycles i j) (K.homologyπ j) (by simp)).exact_of_g_is_cokernel
    (K.homologyIsCokernel i j hij)
  exact ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hS z).1 hz
theorem lift_core [IsNoetherianRing O] (ϖ : O) (M M' : Rep T Γ) (i : M ⟶ M) (p : M ⟶ M') (h : i ≫ p = 0)
    (hO : IsAdicComplete (Ideal.span {ϖ}) O) (hM : IsAdicComplete (Ideal.span {algebraMap O T ϖ}) M.V)
    (hi : ∀ x, i.hom x = algebraMap O T ϖ • x) (hse : (ShortComplex.mk i p h).ShortExact) (j : ℕ) :
    (Module.Finite O (RestrictScalars O T (groupCohomology M' j)) →
      Module.Finite O (RestrictScalars O T (groupCohomology M j))) ∧
    ∀ 𝔪 : Ideal T, 𝔪.IsPrime → algebraMap O T ϖ ∈ 𝔪 → Module.Finite O (RestrictScalars O T (groupCohomology M' j)) →
      ArithmeticGroupCohomology.LocalisationVanishes 𝔪 (groupCohomology M' j) → ArithmeticGroupCohomology.LocalisationVanishes 𝔪 (groupCohomology M j) := by
  have hser : SerSum (algebraMap O T ϖ) M.V := serSum_of _
  have hhaus : IsHausdorffAdicallySeparatedBy (algebraMap O T ϖ) M.V := isAdicallySeparatedBy_of_isHausdorff _
  have hq : ∀ x : groupCohomology M j, ((functor T Γ j).map p).hom x = 0 → ∃ y, x = algebraMap O T ϖ • y := by
    intro x hx
    have hE := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (mapShortComplex₂_exact hse j)
    obtain ⟨y, hy⟩ := (hE x).1 hx
    exact ⟨y, hy.symm.trans (coh_smul _ M i hi j y)⟩
  have hfin : Module.Finite O (RestrictScalars O T (groupCohomology M' j)) →
      Module.Finite O (RestrictScalars O T (groupCohomology M j)) := by
    intro hf
    have hY : SerSum (algebraMap O T ϖ) ((inhomogeneousCochains M).X ((ComplexShape.up ℕ).prev j)) :=
      serSum_pi (ι := Fin _ → Γ) (P := M.V) hser
    have hZ0 : IsHausdorffAdicallySeparatedBy (algebraMap O T ϖ) ((inhomogeneousCochains M).cycles j) :=
      isHausdorffAdicallySeparatedBy_of_injective (iCocycles M j).hom ((ModuleCat.mono_iff_injective (iCocycles M j)).1 inferInstance)
        (isHausdorffAdicallySeparatedBy_pi (ι := Fin j → Γ) (P := M.V) hhaus)
    exact fin_core (H := RestrictScalars O T (groupCohomology M j)) (H' := RestrictScalars O T (groupCohomology M' j))
      (serSum_of ϖ) (serSum_restrictScalars hY) (isHausdorffAdicallySeparatedBy_restrictScalars hZ0)
      (restrictScalarsMap O ((inhomogeneousCochains M).toCycles _ j).hom) (restrictScalarsMap O (π M j).hom)
      (restrictScalarsMap O ((functor T Γ j).map p).hom)
      ((ModuleCat.epi_iff_surjective (π M j)).1 inferInstance)
      (fun z hz => cyc_exact _ _ j rfl z hz)
      (fun y => by
        have := congr($(HomologicalComplex.toCycles_comp_homologyπ (inhomogeneousCochains M) ((ComplexShape.up ℕ).prev j) j).hom y)
        exact this)
      hq
  refine ⟨hfin, fun 𝔪 h𝔪 hϖ hf hD => ?_⟩
  obtain ⟨t, ht, hk⟩ := hD
  have := hfin hf
  letI : Module T (RestrictScalars O T (groupCohomology M j)) := RestrictScalars.moduleOrig O T _
  have : IsScalarTower O T (RestrictScalars O T (groupCohomology M j)) := RestrictScalars.isScalarTower O T _
  exact cayleyHamilton_exists_not_mem_smul_eq_zero (R := O) (T := T) (H := RestrictScalars O T (groupCohomology M j)) ϖ 𝔪 h𝔪 hϖ t ht fun x => by
    have hx : ∃ y : groupCohomology M j, t • (show groupCohomology M j from x) = algebraMap O T ϖ • y := hq _ (by
      rw [map_smul]
      exact hk _)
    exact hx
end ModularityOverCMFields.CohomologyVanishingAdicLift
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
theorem ArithmeticGroupCohomology.diesLift : ArithmeticGroupCohomology.DiesAdicLift := by
  intro O T Γ _ _ _ _ _ ϖ M M' i p h hO hM hi hse j
  exact ModularityOverCMFields.CohomologyVanishingAdicLift.lift_core ϖ M M' i p h hO hM hi hse j
end
end
