import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.PadicPoints.Branches
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.Coordinates.FiniteFibres

open Matrix
noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l N t s p : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} {k : IntermediateField ℚ_[p] ℂ_[p]}

theorem exists_ringHom_comp_algebraMap_of_isIntegral {A B F : Type} [CommRing A] [CommRing B] [Field F] [IsAlgClosed F] [Algebra A B]
    [Algebra.IsIntegral A B] (hinj : Function.Injective (algebraMap A B)) (φ₀ : A →+* F) :
    ∃ φ : B →+* F, φ.comp (algebraMap A B) = φ₀ := by
  classical
  haveI : (RingHom.ker φ₀).IsPrime := RingHom.ker_isPrime φ₀
  have hIP : (⊥ : Ideal B).under A ≤ RingHom.ker φ₀ := by
    intro a ha
    rw [Ideal.mem_under, Ideal.mem_bot] at ha
    have : a = 0 := hinj (by rw [ha, map_zero])
    rw [this]; exact zero_mem _
  obtain ⟨Q, -, hQp, hQu⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker φ₀) ⊥ hIP
  haveI := hQp
  have hQa : ∀ a, a ∈ Q.comap (algebraMap A B) ↔ φ₀ a = 0 := fun a => by
    rw [← RingHom.mem_ker, ← hQu]
  let ψ : A ⧸ Q.comap (algebraMap A B) →+* F := Ideal.Quotient.lift _ φ₀ (fun a ha => (hQa a).1 ha)
  have hψ : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((hQa a).2 hx)
  letI : Algebra (A ⧸ Q.comap (algebraMap A B)) F := ψ.toAlgebra
  haveI : Module.IsTorsionFree (A ⧸ Q.comap (algebraMap A B)) F :=
    Module.isTorsionFree_iff_algebraMap_injective.2 hψ
  haveI : Module.IsTorsionFree (A ⧸ Q.comap (algebraMap A B)) (B ⧸ Q) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 Ideal.algebraMap_quotient_injective
  let f : (B ⧸ Q) →ₐ[A ⧸ Q.comap (algebraMap A B)] F := IsAlgClosed.lift
  exact ⟨f.toRingHom.comp (Ideal.Quotient.mk Q), RingHom.ext fun a => f.commutes (Ideal.Quotient.mk _ a)⟩

theorem mem_subring_of_mem_regular (h : Std Φ K l) (X : Tow Φ K N) (kk : ℕ) (T : Subring X.S) (hP : ∀ f : X.S, f.1 ∈ Pol Φ K → f ∈ T)
    (hθ : (⟨_, X.le (pow_mul_mem_regularRing kk)⟩ : X.S) ∈ T) (hinv : ∀ u v : X.S, u.1 ∈ Pol Φ K → u * v = 1 → v ∈ T) :
    ∀ f : X.S, f.1 ∈ RegK Φ K → f ∈ T := by
  have hb0 : (Φ.b : ℂ) ≠ 0 := by exact_mod_cast h.fam.b_dvd.2.1
  have hb : cst Φ (Φ.b : ℂ)⁻¹ ∈ T.map X.S.subtype :=
    (mem_map_sub (⟨_, X.le bi_mem⟩ : X.S)).2 (hinv ⟨cst Φ (Φ.b : ℂ), X.le (pol_le (cst_pol (natCast_mem _ Φ.b)))⟩ _
      (cst_pol (natCast_mem _ Φ.b))
      (Subtype.ext (by show cst Φ (Φ.b : ℂ) * cst Φ (Φ.b : ℂ)⁻¹ = 1; rw [← map_mul, mul_inv_cancel₀ hb0, map_one])))
  have hle : RegK Φ K ≤ T.map X.S.subtype := by
    refine reg_le (fun f hf => (mem_map_sub (⟨f, X.le (pol_le hf)⟩ : X.S)).2 (hP _ hf)) ?_ ?_ hb
    · rw [a_eq h.fam kk]
      exact mul_mem (pow_mem hb kk) ((mem_map_sub (⟨_, X.le (pow_mul_mem_regularRing kk)⟩ : X.S)).2 hθ)
    · exact (mem_map_sub (⟨_, X.le inv_mem_regularFunctions⟩ : X.S)).2 (hinv ⟨bd Φ, X.le (pol_le (bd_mem h))⟩ _ (bd_mem h)
        (Subtype.ext (funext fun τ => mul_inv_cancel₀ (bd_ne h.fam τ))))
  exact fun f hf => (mem_map_sub f).1 (hle hf)

def polynomialValueHom (X : Tow Φ K N) (k₀ : IntermediateField ℚ_[p] ℂ_[p]) (φ : X.S →+* ℂ_[p])
    (hk₀ : ∀ f : X.S, f.1 ∈ Pol Φ K → φ f ∈ k₀) : Pol Φ K →+* k₀ :=
  (φ.comp (Subring.inclusion (pol_le.trans X.le))).codRestrict k₀ (fun c => hk₀ _ c.2)

theorem aeval_branch_map_eq_zero (X : Tow Φ K N) {kk : ℕ} {A : Polynomial (Pol Φ K)}
    (hA0 : Polynomial.aeval (fun τ => Φ.b ^ kk * Φ.a τ : BaseFunction Φ) A = 0) (k₀ : IntermediateField ℚ_[p] ℂ_[p])
    (φ φ' : X.S →+* ℂ_[p]) (hk₀ : ∀ f : X.S, f.1 ∈ Pol Φ K → φ f ∈ k₀) (e : RelatedPadicPoints X φ φ') :
    Polynomial.aeval (φ' ⟨_, X.le (pow_mul_mem_regularRing kk)⟩) (A.map (polynomialValueHom X k₀ φ hk₀)) = 0 := by
  let ι : Pol Φ K →+* X.S := Subring.inclusion (pol_le.trans X.le)
  have h0 : A.eval₂ ι ⟨_, X.le (pow_mul_mem_regularRing kk)⟩ = 0 := Subtype.ext (by
    have := Polynomial.hom_eval₂ A ι X.S.subtype ⟨_, X.le (pow_mul_mem_regularRing kk)⟩
    exact this.trans hA0)
  have hc : (algebraMap k₀ ℂ_[p]).comp (polynomialValueHom X k₀ φ hk₀) = φ'.comp ι :=
    RingHom.ext fun c => (e (ι c) c.2).symm
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hc, ← Polynomial.hom_eval₂, h0, map_zero]

set_option maxHeartbeats 1000000 in
theorem exists_intermediateField_finrank_le_natDegree_mul (h : Std Φ K l) {kk : ℕ} {A : Polynomial (Pol Φ K)} (hAm : A.Monic)
    (hA0 : Polynomial.aeval (fun τ => Φ.b ^ kk * Φ.a τ : BaseFunction Φ) A = 0) (X : Tow Φ K N) (B : X.Frame t s)
    (k₀ : IntermediateField ℚ_[p] ℂ_[p]) (φ φ' : X.S →+* ℂ_[p]) (hk₀ : ∀ f : X.S, f.1 ∈ Pol Φ K → φ f ∈ k₀)
    (e : RelatedPadicPoints X φ φ') (hB : φ' B.h ≠ 0) :
    ∃ M : IntermediateField k₀ ℂ_[p], FiniteDimensional k₀ M ∧
      Module.finrank k₀ M ≤ A.natDegree * Fintype.card X.G ∧ ∀ f, φ' f ∈ M := by
  classical
  have hr := aeval_branch_map_eq_zero X hA0 k₀ φ φ' hk₀ e
  have hint : IsIntegral k₀ (φ' ⟨_, X.le (pow_mul_mem_regularRing kk)⟩) :=
    ⟨_, hAm.map _, by rwa [Polynomial.aeval_def] at hr⟩
  let Kθ := IntermediateField.adjoin k₀ {φ' ⟨_, X.le (pow_mul_mem_regularRing kk)⟩}
  have hKd : Module.finrank k₀ Kθ ≤ A.natDegree := by
    rw [IntermediateField.adjoin.finrank hint]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ hr) (hAm.map _).ne_zero).trans
      Polynomial.natDegree_map_le
  haveI : FiniteDimensional k₀ Kθ := IntermediateField.adjoin.finiteDimensional hint
  have hPol : ∀ f : X.S, f.1 ∈ Pol Φ K → φ' f ∈ Kθ := fun f hf => by
    rw [e f hf]; exact Kθ.algebraMap_mem (⟨φ f, hk₀ f hf⟩ : k₀)
  have hreg : ∀ f : X.S, f.1 ∈ RegK Φ K → φ' f ∈ Kθ :=
    mem_subring_of_mem_regular h X kk (Kθ.toSubfield.toSubring.comap φ') hPol
      (IntermediateField.mem_adjoin_simple_self k₀ _) (fun u v hu huv => by
        show φ' v ∈ Kθ
        have e1 : φ' u * φ' v = 1 := by rw [← map_mul, huv, map_one]
        rw [eq_inv_of_mul_eq_one_right e1]; exact inv_mem (hPol u hu))
  let W : Submodule Kθ ℂ_[p] := Submodule.span Kθ (Set.range fun a => φ' (B.b a))
  haveI : FiniteDimensional Kθ W := FiniteDimensional.span_of_finite Kθ (Set.finite_range _)
  have hW : Module.finrank Kθ W ≤ Fintype.card X.G := finrank_range_le_card (R := Kθ) fun a => φ' (B.b a)
  haveI : FiniteDimensional k₀ W := Module.Finite.trans Kθ W
  have hWd : Module.finrank k₀ W ≤ A.natDegree * Fintype.card X.G := by
    haveI : Module.Free k₀ Kθ := Module.Free.of_divisionRing _ _
    haveI : Module.Free Kθ W := Module.Free.of_divisionRing _ _
    rw [← Module.finrank_mul_finrank k₀ Kθ W]; exact Nat.mul_le_mul hKd hW
  have hcW : ∀ f, φ' B.h * φ' f ∈ W := fun f => by
    rw [← map_mul, B.sum f, map_sum]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [map_mul]
    have hm : φ' (B.co f a) ∈ Kθ := hreg _ (B.mem f a)
    have := W.smul_mem (⟨_, hm⟩ : Kθ) (Submodule.subset_span ⟨a, rfl⟩ : φ' (B.b a) ∈ W)
    rwa [Algebra.smul_def] at this
  let S' : Submodule k₀ ℂ_[p] := Submodule.span k₀ (Set.range φ')
  have hS'W : ∀ v ∈ S', φ' B.h * v ∈ W := fun v hv => by
    induction hv using Submodule.span_induction with
    | mem x hx => obtain ⟨f, rfl⟩ := hx; exact hcW f
    | zero => rw [mul_zero]; exact W.zero_mem
    | add x y _ _ hx hy => rw [mul_add]; exact W.add_mem hx hy
    | smul r x _ hx => rw [mul_smul_comm]; exact W.smul_of_tower_mem r hx
  let L : S' →ₗ[k₀] W :=
    { toFun := fun v => ⟨φ' B.h * v.1, hS'W v.1 v.2⟩
      map_add' := fun v w => Subtype.ext (mul_add _ _ _)
      map_smul' := fun r v => Subtype.ext (mul_smul_comm r (φ' B.h) v.1) }
  have hLi : Function.Injective L := fun v w hvw => Subtype.ext (mul_left_cancel₀ hB (congrArg Subtype.val hvw))
  haveI : FiniteDimensional k₀ S' := FiniteDimensional.of_injective L hLi
  have hS'd : Module.finrank k₀ S' ≤ A.natDegree * Fintype.card X.G :=
    (LinearMap.finrank_le_finrank_of_injective hLi).trans hWd
  have h1 : (1 : ℂ_[p]) ∈ S' := Submodule.subset_span ⟨1, map_one φ'⟩
  have hmul : ∀ x ∈ S', ∀ y ∈ S', x * y ∈ S' := fun x hx y hy => by
    have := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at this
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨f, rfl⟩, _, ⟨f', rfl⟩, rfl⟩
    exact ⟨f * f', map_mul _ _ _⟩
  let P : Subalgebra k₀ ℂ_[p] :=
    { carrier := S'
      add_mem' := S'.add_mem
      zero_mem' := S'.zero_mem
      mul_mem' := fun hx hy => hmul _ hx _ hy
      one_mem' := h1
      algebraMap_mem' := fun r => by rw [Algebra.algebraMap_eq_smul_one]; exact S'.smul_mem r h1 }
  have hfg : (Subalgebra.toSubmodule P).FG := (Submodule.fg_iff_finiteDimensional S').2 inferInstance
  have halg : ∀ x ∈ Set.range φ', IsAlgebraic k₀ x := fun x hx =>
    (IsIntegral.of_mem_of_fg P hfg x (Submodule.subset_span hx)).isAlgebraic
  let M := IntermediateField.adjoin k₀ (Set.range φ')
  have hMle : ∀ x ∈ M, x ∈ S' := fun x hx => by
    have hx' : x ∈ M.toSubalgebra := hx
    rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg] at hx'
    exact (Algebra.adjoin_le (S := P) fun y hy => Submodule.subset_span hy) hx'
  let L2 : M →ₗ[k₀] S' :=
    { toFun := fun x => ⟨x.1, hMle x.1 x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL2 : Function.Injective L2 := fun x y e => Subtype.ext (congrArg Subtype.val e : (L2 x).1 = (L2 y).1)
  haveI : FiniteDimensional k₀ M := FiniteDimensional.of_injective L2 hL2
  exact ⟨M, inferInstance, (LinearMap.finrank_le_finrank_of_injective hL2).trans hS'd,
    fun f => IntermediateField.subset_adjoin _ _ ⟨f, rfl⟩⟩

theorem exists_finite_field_containing_branch_values (h : Std Φ K l) : ∃ D : ℕ, ∀ (p : ℕ) [Fact p.Prime] N (X : Tow Φ K N) t s (B : X.Frame t s) (k₀ : IntermediateField ℚ_[p] ℂ_[p]) (φ : X.S →+* ℂ_[p]),
    FiniteDimensional ℚ_[p] k₀ → (∀ f, f.1 ∈ Pol Φ K → φ f ∈ k₀) → (∀ φ', RelatedPadicPoints X φ φ' → φ' B.h ≠ 0) → ∃ k ≥ k₀, FiniteDimensional ℚ_[p] k ∧
      Module.finrank ℚ_[p] k ≤ Module.finrank ℚ_[p] k₀ * (D * Fintype.card X.G) ^ D ∧ ∀ φ', RelatedPadicPoints X φ φ' → ∀ f, φ' f ∈ k := by
  obtain ⟨kk, C, A, w, hAm, hA0, -⟩ := a_root h
  refine ⟨A.natDegree + 1, ?_⟩
  intro p _ N X t s B k₀ φ hfin hk₀ hh
  classical
  have H : ∀ φ' : X.S →+* ℂ_[p], RelatedPadicPoints X φ φ' → ∃ M : IntermediateField k₀ ℂ_[p], FiniteDimensional k₀ M ∧
      Module.finrank k₀ M ≤ A.natDegree * Fintype.card X.G ∧ ∀ f, φ' f ∈ M :=
    fun φ' e => exists_intermediateField_finrank_le_natDegree_mul h hAm hA0 X B k₀ φ φ' hk₀ e (hh φ' e)
  choose! Mf hMf using H
  let θ : X.S := ⟨_, X.le (pow_mul_mem_regularRing kk)⟩
  let AF := A.map (polynomialValueHom X k₀ φ hk₀)
  let R := (AF.aroots ℂ_[p]).toFinset
  have hR : R.card ≤ A.natDegree + 1 :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      (Polynomial.natDegree_map_le.trans (Polynomial.natDegree_map_le.trans (Nat.le_succ _))))
  have hmemR : ∀ φ', RelatedPadicPoints X φ φ' → φ' θ ∈ R := fun φ' e => by
    rw [Multiset.mem_toFinset, Polynomial.mem_aroots']
    exact ⟨((hAm.map _).map _).ne_zero, aeval_branch_map_eq_zero X hA0 k₀ φ φ' hk₀ e⟩
  let c := (A.natDegree + 1) * Fintype.card X.G
  have hc : 0 < c := Nat.mul_pos (Nat.succ_pos _) Fintype.card_pos
  let gg : ℂ_[p] → IntermediateField k₀ ℂ_[p] := fun α =>
    if hα : ∃ φ', RelatedPadicPoints X φ φ' ∧ φ' θ = α then Mf (Classical.choose hα) else ⊥
  have hg : ∀ α, FiniteDimensional k₀ ↥(gg α) ∧ Module.finrank k₀ ↥(gg α) ≤ c := fun α => by
    by_cases hα : ∃ φ', RelatedPadicPoints X φ φ' ∧ φ' θ = α
    · have hs := hMf _ (Classical.choose_spec hα).1
      have e0 : gg α = Mf (Classical.choose hα) := dif_pos hα
      rw [e0]
      exact ⟨hs.1, hs.2.1.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩
    · have e0 : gg α = ⊥ := dif_neg hα
      rw [e0, IntermediateField.finrank_bot]
      exact ⟨inferInstance, hc⟩
  have key : ∀ S : Finset ℂ_[p], FiniteDimensional k₀ ↥(S.sup gg) ∧ Module.finrank k₀ ↥(S.sup gg) ≤ c ^ S.card := by
    intro S
    induction S using Finset.induction_on with
    | empty => rw [Finset.sup_empty, IntermediateField.finrank_bot, Finset.card_empty, pow_zero]; exact ⟨inferInstance, le_rfl⟩
    | insert a S ha ih =>
      rw [Finset.sup_insert, Finset.card_insert_of_notMem ha]
      haveI := (hg a).1
      haveI := ih.1
      refine ⟨inferInstance, (IntermediateField.finrank_sup_le _ _).trans ?_⟩
      rw [pow_succ']
      exact Nat.mul_le_mul (hg a).2 ih.2
  obtain ⟨hkf, hkd⟩ := key R
  let k' := R.sup gg
  let ek : k' ≃ₗ[ℚ_[p]] (k'.restrictScalars ℚ_[p]) :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  haveI : FiniteDimensional ℚ_[p] k' := Module.Finite.trans k₀ k'
  refine ⟨k'.restrictScalars ℚ_[p], fun x hx => ?_, Module.Finite.equiv ek, ?_, ?_⟩
  · exact (IntermediateField.mem_restrictScalars _).2 (k'.algebraMap_mem (⟨x, hx⟩ : k₀))
  · haveI : Module.Free ℚ_[p] k₀ := Module.Free.of_divisionRing _ _
    haveI : Module.Free k₀ k' := Module.Free.of_divisionRing _ _
    rw [← ek.finrank_eq, ← Module.finrank_mul_finrank ℚ_[p] k₀ k']
    exact Nat.mul_le_mul_left _ (hkd.trans (Nat.pow_le_pow_right hc hR))
  · intro φ' e f
    have hα : ∃ φ'', RelatedPadicPoints X φ φ'' ∧ φ'' θ = φ' θ := ⟨φ', e, rfl⟩
    obtain ⟨e1, e2⟩ := Classical.choose_spec hα
    have hagree : ∀ f : X.S, f.1 ∈ RegK Φ K → f ∈ φ'.eqLocus (Classical.choose hα) :=
      mem_subring_of_mem_regular h X kk (φ'.eqLocus (Classical.choose hα)) (fun f hf => (e f hf).trans (e1 f hf).symm) e2.symm
        (fun u v hu huv => by
          show φ' v = (Classical.choose hα) v
          have f1 : φ' u * φ' v = 1 := by rw [← map_mul, huv, map_one]
          have f2 : (Classical.choose hα) u * (Classical.choose hα) v = 1 := by rw [← map_mul, huv, map_one]
          rw [eq_inv_of_mul_eq_one_right f1, eq_inv_of_mul_eq_one_right f2, e u hu, e1 u hu])
    obtain ⟨σ, -, hσ⟩ := (X.sep ℂ_[p] (Classical.choose hα)).2.1 φ' hagree
    have hm : φ' f ∈ gg (φ' θ) := by
      have e0 : gg (φ' θ) = Mf (Classical.choose hα) := dif_pos hα
      rw [e0, hσ f]
      exact (hMf _ e1).2.2 (σ f)
    exact (IntermediateField.mem_restrictScalars _).2 (Finset.le_sup (f := gg) (hmemR φ' e) hm)
theorem vlift (X : Tow Φ K N) (φ₀ : RegK Φ K →+* ℂ_[p]) : ∃ φ : X.S →+* ℂ_[p], φ.comp (Subring.inclusion X.le) = φ₀ := by
  letI : Algebra (RegK Φ K) X.S := (Subring.inclusion X.le).toAlgebra
  haveI : Algebra.IsIntegral (RegK Φ K) X.S := ⟨fun x => by
    obtain ⟨P, hPm, hP0⟩ := X.int x.1 x.2
    refine ⟨P, hPm, Subtype.ext ?_⟩
    exact (Polynomial.hom_eval₂ P (algebraMap (RegK Φ K) X.S) X.S.subtype x).trans hP0⟩
  exact exists_ringHom_comp_algebraMap_of_isIntegral (fun a b e => Subtype.ext (congrArg Subtype.val e : (algebraMap (RegK Φ K) X.S a).1 = (algebraMap (RegK Φ K) X.S b).1)) φ₀
end MumfordTateTateForms.LU
