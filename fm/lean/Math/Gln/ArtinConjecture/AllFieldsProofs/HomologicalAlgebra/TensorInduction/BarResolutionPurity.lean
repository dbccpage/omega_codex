import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.TensorInduction.FreePermutationModules

set_option autoImplicit false

namespace ArtinAllFieldsLemmas.HomologyBoundFreeResolution

open Finsupp CategoryTheory Limits

variable {Δ : Type} [Group Δ]

noncomputable def barVal (n : ℕ) (x : Fin (n + 1) → Δ) : ((Fin n → Δ) × Δ) →₀ ℤ :=
  single (Fin.tail x, x 0) 1 +
    ∑ j : Fin (n + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) • single (Fin.contractNth j (· * ·) x, (1 : Δ)) 1

noncomputable def dC (n : ℕ) :
    (((Fin (n + 1) → Δ) × Δ) →₀ ℤ) →ₗ[ℤ] (((Fin n → Δ) × Δ) →₀ ℤ) :=
  lift (barVal n)

theorem equivariant_barDifferential (n : ℕ) : Eqv (dC (Δ := Δ) n) := eqv_lift _

noncomputable def eps : (((Fin 0 → Δ) × Δ) →₀ ℤ) →ₗ[ℤ] ℤ :=
  linearCombination ℤ fun _ => 1

theorem eps_act (g : Δ) (c : ((Fin 0 → Δ) × Δ) →₀ ℤ) : eps (act g c) = eps c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single p n => obtain ⟨y, h⟩ := p; simp [eps]

noncomputable def hty (n : ℕ) :
    (((Fin n → Δ) × Δ) →₀ ℤ) →ₗ[ℤ] (((Fin (n + 1) → Δ) × Δ) →₀ ℤ) :=
  lmapDomain ℤ ℤ fun p => (Fin.cons p.2 p.1, (1 : Δ))

@[simp]
theorem barHomotopy_single (n : ℕ) (x : Fin n → Δ) (h : Δ) (c : ℤ) :
    hty n (single (x, h) c) = single (Fin.cons h x, (1 : Δ)) c := by
  simp [hty]

theorem contract_zero (n : ℕ) (h : Δ) (x : Fin (n + 1) → Δ) :
    Fin.contractNth 0 (· * ·) (Fin.cons h x : Fin (n + 2) → Δ) =
      Fin.cons (h * x 0) (Fin.tail x) := by
  funext i
  induction i using Fin.cases with
  | zero => simp [Fin.contractNth]
  | succ i => simp [Fin.contractNth, Fin.tail]

theorem contract_succ (n : ℕ) (h : Δ) (x : Fin (n + 1) → Δ) (j : Fin (n + 1)) :
    Fin.contractNth j.succ (· * ·) (Fin.cons h x : Fin (n + 2) → Δ) =
      Fin.cons h (Fin.contractNth j (· * ·) x) := by
  funext i
  induction i using Fin.cases with
  | zero => simp [Fin.contractNth]
  | succ i =>
    simp only [Fin.contractNth, Fin.val_succ, Fin.cons_succ, ← Fin.succ_castSucc]
    split_ifs <;> first | rfl | omega

theorem homotopy_zero (c : ((Fin 0 → Δ) × Δ) →₀ ℤ) :
    dC 0 (hty 0 c) + eps c • single ((Fin.elim0 : Fin 0 → Δ), (1 : Δ)) (1 : ℤ) = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    conv_rhs => rw [← ha, ← hb]
    simp only [map_add, add_smul]
    abel
  | single p n =>
    obtain ⟨x, h⟩ := p
    have e1 : Fin.contractNth (0 : Fin 1) (· * ·) (Fin.cons h x : Fin 1 → Δ) = Fin.elim0 :=
      Subsingleton.elim _ _
    simp [dC, barVal, eps, e1]

theorem homotopy_succ (n : ℕ) (c : ((Fin (n + 1) → Δ) × Δ) →₀ ℤ) :
    dC (n + 1) (hty (n + 1) c) + hty n (dC n c) = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    conv_rhs => rw [← ha, ← hb]
    simp only [map_add]
    abel
  | single p m =>
    obtain ⟨x, h⟩ := p
    simp only [barHomotopy_single, dC, lift_single, act_one, map_smul, barVal, map_add, map_sum,
      act_single, mul_one]
    rw [Fin.sum_univ_succ (n := n + 1)]
    simp only [contract_zero, contract_succ, Fin.tail_cons, Fin.cons_zero, Fin.val_zero,
      Fin.val_succ, pow_succ, pow_zero, one_mul, mul_neg, mul_one, neg_neg, neg_smul, one_smul,
      Finset.sum_neg_distrib]
    rw [← smul_add, ← smul_single_one (x, h) m]
    congr 1
    abel

theorem augmentation_barDifferential (c : ((Fin 1 → Δ) × Δ) →₀ ℤ) : eps (dC 0 c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single p n =>
    obtain ⟨x, h⟩ := p
    simp [dC, barVal, eps]

theorem barDifferential_barDifferential : ∀ (n : ℕ) (c : ((Fin (n + 2) → Δ) × Δ) →₀ ℤ), dC n (dC (n + 1) c) = 0 := by
  intro n
  induction n with
  | zero =>
    intro c
    have : dC (Δ := Δ) 0 ∘ₗ dC 1 = 0 := by
      refine ((equivariant_barDifferential 1).comp (equivariant_barDifferential 0)).ext eqv_zero fun x => ?_
      have e : single (x, (1 : Δ)) (1 : ℤ) = hty 1 (single (Fin.tail x, x 0) 1) := by
        rw [barHomotopy_single, Fin.cons_self_tail]
      rw [e, LinearMap.comp_apply, LinearMap.zero_apply]
      generalize single (Fin.tail x, x 0) (1 : ℤ) = u
      rw [eq_sub_of_add_eq (homotopy_succ 0 u), map_sub, sub_eq_zero]
      have := homotopy_zero (dC 0 u)
      rw [augmentation_barDifferential, zero_smul, add_zero] at this
      exact this.symm
    exact LinearMap.congr_fun this c
  | succ n ih =>
    intro c
    have : dC (Δ := Δ) (n + 1) ∘ₗ dC (n + 2) = 0 := by
      refine ((equivariant_barDifferential (n + 2)).comp (equivariant_barDifferential (n + 1))).ext eqv_zero fun x => ?_
      have e : single (x, (1 : Δ)) (1 : ℤ) = hty (n + 2) (single (Fin.tail x, x 0) 1) := by
        rw [barHomotopy_single, Fin.cons_self_tail]
      rw [e, LinearMap.comp_apply, LinearMap.zero_apply]
      generalize single (Fin.tail x, x 0) (1 : ℤ) = u
      rw [eq_sub_of_add_eq (homotopy_succ (n + 1) u), map_sub, sub_eq_zero]
      have := homotopy_succ n (dC (n + 1) u)
      rw [ih u, map_zero, add_zero] at this
      exact this.symm
    exact LinearMap.congr_fun this c

theorem range_barDifferential_zero : LinearMap.range (dC (Δ := Δ) 0) = LinearMap.ker eps := by
  ext c
  constructor
  · rintro ⟨u, rfl⟩
    exact augmentation_barDifferential u
  · intro hc
    refine ⟨hty 0 c, ?_⟩
    simpa [LinearMap.mem_ker.1 hc] using homotopy_zero c

theorem range_barDifferential_succ (n : ℕ) :
    LinearMap.range (dC (Δ := Δ) (n + 1)) = LinearMap.ker (dC n) := by
  ext c
  constructor
  · rintro ⟨u, rfl⟩
    exact barDifferential_barDifferential n u
  · intro hc
    refine ⟨hty (n + 1) c, ?_⟩
    simpa [LinearMap.mem_ker.1 hc] using homotopy_succ n c

theorem eps_surjective : Function.Surjective (eps (Δ := Δ)) := fun n =>
  ⟨single ((Fin.elim0 : Fin 0 → Δ), (1 : Δ)) n, by simp [eps]⟩

noncomputable def rmul (h : Δ) : (Δ →₀ ℤ) →ₗ[ℤ] (Δ →₀ ℤ) := lmapDomain ℤ ℤ (· * h)

noncomputable def coeffIdeal {Y : Type} (k : (Y × Δ) →₀ ℤ) : AddSubgroup (Δ →₀ ℤ) :=
  AddSubgroup.closure (Set.range fun p : Y × Δ => rmul p.2 (comp p.1 k))

abbrev Quot' {Y : Type} (k : (Y × Δ) →₀ ℤ) : Type := (Δ →₀ ℤ) ⧸ coeffIdeal k

theorem rmul_mem {Y : Type} (k : (Y × Δ) →₀ ℤ) (g : Δ) (a : Δ →₀ ℤ) (ha : a ∈ coeffIdeal k) :
    rmul g a ∈ coeffIdeal k := by
  induction ha using AddSubgroup.closure_induction with
  | mem a ha =>
    obtain ⟨⟨y, h⟩, rfl⟩ := ha
    refine AddSubgroup.subset_closure ⟨(y, h * g), ?_⟩
    simp [rmul, ← mapDomain_comp, Function.comp_def, mul_assoc]
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | neg a _ ha => rw [map_neg]; exact neg_mem ha

noncomputable def quotRep {Y : Type} (k : (Y × Δ) →₀ ℤ) : Representation ℤ Δ (Quot' k) where
  toFun g := (QuotientAddGroup.map (coeffIdeal k) (coeffIdeal k) (rmul g⁻¹).toAddMonoidHom
    fun a ha => rmul_mem k g⁻¹ a ha).toIntLinearMap
  map_one' := by
    refine LinearMap.ext fun a => ?_
    induction a using QuotientAddGroup.induction_on with
    | _ a =>
      have e : mapDomain (fun x : Δ => x) a = a := mapDomain_id
      simp [rmul, e]
  map_mul' g h := by
    refine LinearMap.ext fun a => ?_
    induction a using QuotientAddGroup.induction_on with
    | _ a => simp [rmul, ← mapDomain_comp, Function.comp_def, mul_assoc]

noncomputable def red {Y : Type} (k : (Y × Δ) →₀ ℤ) (n : ℕ) :
    (((Fin n → Δ) × Δ) →₀ ℤ) →ₗ[ℤ] ((Fin n → Δ) →₀ Quot' k) :=
  linearCombination ℤ fun p => single p.1 (QuotientAddGroup.mk (single p.2 (1 : ℤ)))

theorem red_single {Y : Type} (k : (Y × Δ) →₀ ℤ) (n : ℕ) (x : Fin n → Δ) (h : Δ) (c : ℤ) :
    red k n (single (x, h) c) = single x (QuotientAddGroup.mk (single h c)) := by
  simp only [red, linearCombination_single, smul_single, ← QuotientAddGroup.mk_zsmul]
  simp

theorem red_inc {Y : Type} (k : (Y × Δ) →₀ ℤ) (n : ℕ) (x : Fin n → Δ) (a : Δ →₀ ℤ) :
    red k n (inc x a) = single x (QuotientAddGroup.mk a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single h c => rw [inc_single, red_single]

theorem red_surjective {Y : Type} (k : (Y × Δ) →₀ ℤ) (n : ℕ) :
    Function.Surjective (red k n) := by
  intro v
  induction v using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add a b ha hb =>
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    exact ⟨a + b, map_add _ _ _⟩
  | single x a =>
    induction a using QuotientAddGroup.induction_on with
    | _ a => exact ⟨inc x a, red_inc k n x a⟩

theorem red_apply {Y : Type} (k : (Y × Δ) →₀ ℤ) (n : ℕ) (m : ((Fin n → Δ) × Δ) →₀ ℤ)
    (x : Fin n → Δ) : red k n m x = QuotientAddGroup.mk (comp x m) := by
  classical
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single p c =>
    obtain ⟨z, h⟩ := p
    rw [red_single, comp_single, Finsupp.single_apply]
    split_ifs <;> simp

theorem reduction_barDifferential {Y : Type} (k : (Y × Δ) →₀ ℤ) (n : ℕ) (m : ((Fin (n + 1) → Δ) × Δ) →₀ ℤ) :
    red k n (dC n m) =
      (groupHomology.inhomogeneousChains.d (Rep.of (quotRep k)) n).hom (red k (n + 1) m) := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single p c =>
    obtain ⟨x, h⟩ := p
    rw [red_single]
    erw [groupHomology.inhomogeneousChains.d_single]
    simp only [dC, lift_single, barVal, map_add, map_sum, map_smul, act_single, mul_one, smul_add,
      Finset.smul_sum]
    simp [red_single, quotRep, rmul, smul_single, ← QuotientAddGroup.mk_zsmul, smul_smul,
      mul_comm]
    rfl

theorem exists_fix {b : ℕ} (hb : ArtinAllFieldsProofs.Dim.HomologicalDimensionLE Δ b) (k : ((Fin b → Δ) × Δ) →₀ ℤ)
    (hk : k ∈ LinearMap.range (dC b)) :
    ∃ θ : (((Fin b → Δ) × Δ) →₀ ℤ) →ₗ[ℤ] (((Fin b → Δ) × Δ) →₀ ℤ),
      Eqv θ ∧ (∀ m, θ m ∈ LinearMap.range (dC b)) ∧ θ k = k := by
  classical
  obtain ⟨u, hu⟩ := hk
  have hsub : ∀ y, comp y k ∈ coeffIdeal k := by
    intro y
    refine AddSubgroup.subset_closure ⟨(y, 1), ?_⟩
    have e : mapDomain (fun x : Δ => x) (comp y k) = comp y k := mapDomain_id
    simp [rmul, e]
  have hk0 : red k b k = 0 := by
    ext x
    rw [red_apply, Finsupp.zero_apply, QuotientAddGroup.eq_zero_iff]
    exact hsub x
  have hz := hb (Quot' k) (quotRep k) (b + 1) (Nat.lt_succ_self b)
  have hex : (groupHomology.inhomogeneousChains (Rep.of (quotRep k))).ExactAt (b + 1) :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).2 hz
  rw [HomologicalComplex.exactAt_iff' _ (b + 2) (b + 1) b (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at hex
  obtain ⟨v, hv⟩ := hex (red k (b + 1) u) (by
    show ((groupHomology.inhomogeneousChains (Rep.of (quotRep k))).d (b + 1) b).hom
      (red k (b + 1) u) = 0
    rw [groupHomology.inhomogeneousChains.d_def]
    exact ((reduction_barDifferential k b u).symm.trans (congrArg (red k b) hu)).trans hk0)
  obtain ⟨w, rfl⟩ := red_surjective k (b + 2) v
  change ((groupHomology.inhomogeneousChains (Rep.of (quotRep k))).d (b + 2) (b + 1)).hom
    (red k (b + 2) w) = red k (b + 1) u at hv
  rw [groupHomology.inhomogeneousChains.d_def] at hv
  have hv' : red k (b + 1) (dC (b + 1) w) = red k (b + 1) u := (reduction_barDifferential k (b + 1) w).trans hv
  have hJ : u - dC (b + 1) w ∈ LinearMap.range (liftAt (Fin (b + 1) → Δ) k) := by
    refine mem_of_comp _ fun x => ?_
    have hx : comp x (u - dC (b + 1) w) ∈ coeffIdeal k := by
      rw [← QuotientAddGroup.eq_zero_iff, ← red_apply, map_sub, hv', sub_self, Finsupp.zero_apply]
    generalize comp x (u - dC (b + 1) w) = a at hx
    induction hx using AddSubgroup.closure_induction with
    | mem a ha =>
      obtain ⟨⟨y, h⟩, rfl⟩ := ha
      refine ⟨Pi.single y (single (x, h) 1), ?_⟩
      show lift _ k = inc x (rmul h (comp y k))
      clear hu hk0 hsub hz hex hv hv'
      induction k using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => simp [ha, hb]
      | single p c =>
        obtain ⟨z, g⟩ := p
        rw [lift_single, comp_single]
        split_ifs with e
        · subst e; simp [rmul]
        · simp [Pi.single_eq_of_ne e]
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | neg a _ ha => rw [map_neg]; exact neg_mem ha
  obtain ⟨f, hf⟩ := hJ
  refine ⟨dC b ∘ₗ lift f, (eqv_lift f).comp (equivariant_barDifferential b), fun m => ⟨lift f m, rfl⟩, ?_⟩
  rw [LinearMap.comp_apply, show lift f k = u - dC (b + 1) w from hf, map_sub, barDifferential_barDifferential, sub_zero,
    hu]

end ArtinAllFieldsLemmas.HomologyBoundFreeResolution
