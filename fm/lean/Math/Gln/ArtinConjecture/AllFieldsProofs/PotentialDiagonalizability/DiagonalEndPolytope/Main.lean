import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.DiagonalEndPolytope.TightSets
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DiagonalChainTightSets
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped Matrix Classical

variable {p : ℕ} [Fact p.Prime] {n : ℕ}
variable {𝒦 E : PadicCoeffField p} [FiniteDimensional ℚ_[p] 𝒦] [FiniteDimensional ℚ_[p] E] {N : ℕ}

theorem cs_eq (X : DistinguishedElementData 𝒦 E) (st : Fin N → SgK 𝒦 E × ℕ) (w : SpecialFibreComponents E → Fin N → Equiv.Perm (Fin n)) (ψ : SpecialFibreComponents E) :
    PhiModuleTheory.P.A1.cs (X.sf n st) (fun ψ i => ψ = X.j (st i).1) w ψ = fun l =>
      ∑ t ∈ Finset.univ.filter (fun t => ψ = X.j (st t).1),
        if ((w ψ t)⁻¹ l).val < (st t).2 then (1 : ℤ) else 0 := by
  funext l
  rw [Finset.sum_boole, Finset.filter_filter]
  simp only [PhiModuleTheory.P.A1.cs, PadicHodge.TriangularMinors.cT, PadicHodge.TriangularMinors.cn]
  rfl

theorem cs_one (X : DistinguishedElementData 𝒦 E) (st : Fin N → SgK 𝒦 E × ℕ) (ψ : SpecialFibreComponents E) :
    PhiModuleTheory.P.A1.cs (X.sf n st) (fun ψ i => ψ = X.j (st i).1) (fun _ _ => 1) ψ = fun l =>
      ∑ t ∈ Finset.univ.filter (fun t => ψ = X.j (st t).1), if l.val < (st t).2 then (1 : ℤ) else 0 := by
  funext l
  rw [Finset.sum_boole, Finset.filter_filter]
  simp only [PhiModuleTheory.P.A1.cs, PadicHodge.TriangularMinors.cT, PadicHodge.TriangularMinors.cn, inv_one, Equiv.Perm.coe_one, id]
  rfl

theorem columnSum_mem_polytope (X : DistinguishedElementData 𝒦 E) (st : Fin N → SgK 𝒦 E × ℕ) (w : SpecialFibreComponents E → Fin N → Equiv.Perm (Fin n)) (ψ : SpecialFibreComponents E) :
    PhiModuleTheory.P.InP (PhiModuleTheory.P.A1.cs (X.sf n st) (fun ψ i => ψ = X.j (st i).1) (fun _ _ => 1) ψ)
      (PhiModuleTheory.P.A1.cs (X.sf n st) (fun ψ i => ψ = X.j (st i).1) w ψ) := by
  rw [cs_one, cs_eq]
  exact (PhiModuleTheory.P.AlignedDiagonalPoints.inPolytope_sum_and_tight_sum_iff (Finset.univ.filter (fun t => ψ = X.j (st t).1))
    (fun t l => if l.val < (st t).2 then (1 : ℤ) else 0)
    (fun t l => if ((w ψ t)⁻¹ l).val < (st t).2 then (1 : ℤ) else 0) fun t => indicator_perm_mem_polytope _ _).1

theorem tight_cs (X : DistinguishedElementData 𝒦 E) (st : Fin N → SgK 𝒦 E × ℕ) (w : SpecialFibreComponents E → Fin N → Equiv.Perm (Fin n)) (ψ : SpecialFibreComponents E)
    (I : Finset (Fin n)) :
    PhiModuleTheory.P.Tight (PhiModuleTheory.P.A1.cs (X.sf n st) (fun ψ i => ψ = X.j (st i).1) (fun _ _ => 1) ψ)
      (PhiModuleTheory.P.A1.cs (X.sf n st) (fun ψ i => ψ = X.j (st i).1) w ψ) I ↔
    ∀ t ∈ Finset.univ.filter (fun t => ψ = X.j (st t).1), (I.filter fun l => ((w ψ t)⁻¹ l).val < (st t).2).card =
      (Finset.univ.filter fun l : Fin n => n ≤ l.val + I.card ∧ l.val < (st t).2).card := by
  rw [cs_one, cs_eq, ((PhiModuleTheory.P.AlignedDiagonalPoints.inPolytope_sum_and_tight_sum_iff (Finset.univ.filter (fun t => ψ = X.j (st t).1))
    (fun t l => if l.val < (st t).2 then (1 : ℤ) else 0)
    (fun t l => if ((w ψ t)⁻¹ l).val < (st t).2 then (1 : ℤ) else 0) fun t => indicator_perm_mem_polytope _ _).2 I)]
  exact forall₂_congr fun t _ => tight_one _ _ _

theorem cs_one_val (X : DistinguishedElementData 𝒦 E) (st : Fin N → SgK 𝒦 E × ℕ) (ψ : SpecialFibreComponents E) (l : Fin n) :
    PhiModuleTheory.P.A1.cs (X.sf n st) (fun ψ i => ψ = X.j (st i).1) (fun _ _ => 1) ψ l =
      ((∑ τ ∈ Finset.univ.filter (fun τ => X.j τ = ψ), lamOfK n st τ l : ℕ) : ℤ) := by
  rw [cs_one]
  beta_reduce
  rw [Finset.sum_boole, Finset.filter_filter]
  congr 1
  rw [Finset.card_eq_sum_card_fiberwise (f := fun t => (st t).1) (t := Finset.univ.filter fun τ => X.j τ = ψ)
    (fun t ht => by simp only [Finset.coe_filter, Finset.mem_univ, true_and] at ht ⊢; exact ht.1.symm)]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
  simp only [lamOfK]
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
  · rintro ⟨h3, h2⟩; exact ⟨⟨by rw [h3, hτ], h2⟩, h3⟩

omit [FiniteDimensional ℚ_[p] 𝒦] [FiniteDimensional ℚ_[p] E] in
theorem lamOfK_anti (st : Fin N → SgK 𝒦 E × ℕ) (τ : SgK 𝒦 E) : Antitone (lamOfK n st τ) := fun a b hab =>
  Finset.card_le_card fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨hi.1, lt_of_le_of_lt (Fin.le_iff_val_le_val.1 hab) hi.2⟩

omit [FiniteDimensional ℚ_[p] E] in
theorem c_eq {M : Type} [CommMonoid M] (x : SgK 𝒦 E → M) (st : Fin N → SgK 𝒦 E × ℕ) (i : ℕ) :
    ∏ τ, x τ ^ sLeast i (lamOfK n st τ) =
      ∏ t, x (st t).1 ^ (Finset.univ.filter fun l : Fin n => n ≤ l.val + i ∧ l.val < (st t).2).card := by
  rw [← Finset.prod_fiberwise Finset.univ (fun t => (st t).1)
    (fun t => x (st t).1 ^ (Finset.univ.filter fun l : Fin n => n ≤ l.val + i ∧ l.val < (st t).2).card)]
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [Finset.prod_congr rfl (fun t ht => by rw [(Finset.mem_filter.1 ht).2]), Finset.prod_pow_eq_pow_sum,
    sLeast_eq _ _ (lamOfK_anti st τ)]
  congr 1
  simp only [lamOfK, Finset.card_eq_sum_ones]
  exact Finset.sum_comm' fun l t => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto

theorem red_ne (X : DistinguishedElementData 𝒦 E) (ψ : SpecialFibreComponents E) (τ : SgK 𝒦 E) : PadicHodge.red ψ (X.ξ τ) ≠ 0 := by
  by_cases h : ψ = X.j τ
  · subst h; exact (X.act τ).ne_zero_iff.2 X.u0
  · exact (X.inact τ ψ h).ne_zero

theorem chainMatrix_map_eq_diagonal (X : DistinguishedElementData 𝒦 E) (st : Fin N → SgK 𝒦 E × ℕ) (z : (X.sf n st).Tp X.S)
    (w : SpecialFibreComponents E → Fin N → Equiv.Perm (Fin n)) (v : SpecialFibreComponents E → Fin n → X.S)
    (hv : ∀ ψ i, ((z ψ i : GL (Fin n) X.S) : Matrix (Fin n) (Fin n) X.S) = dgT (w ψ) (v ψ) i) (ψ : SpecialFibreComponents E) :
    ((X.sf n st).mat z ψ).map X.S.subtype = Matrix.diagonal fun l =>
      (∏ t, if ((w ψ t)⁻¹ l).val < (st t).2 then PadicHodge.red ψ (X.ξ (st t).1) else 1) * (v ψ l : Fl p) := by
  have e : (X.sf n st).mat z ψ = Matrix.diagonal fun l =>
      (∏ t, if ((w ψ t)⁻¹ l).val < (X.sf n st).a t then (X.sf n st).d ψ t else 1) * v ψ l := by
    simp only [PadicHodge.SpecialFibreDatum.mat, hv ψ, PadicHodge.dgT]
    rw [PadicHodge.tup_Dm_eq_pm_mul_diagonal, inv_one, PadicHodge.pm_one, Matrix.one_mul]
  rw [e, Matrix.diagonal_map (map_zero _)]
  congr 1
  funext l
  simp only [map_mul, map_prod, apply_ite X.S.subtype, map_one]
  rfl

theorem iter_unit (k : ℕ) (x : Fl p) (h : IsUnit x) : IsUnit ((frobenius (Fl p) p)^[k] x) := by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.map _

theorem no_tight (X : DistinguishedElementData 𝒦 E) (st : Fin N → SgK 𝒦 E × ℕ) (z : (X.sf n st).Tp X.S)
    (w : SpecialFibreComponents E → Fin N → Equiv.Perm (Fin n)) (hd : (X.sf n st).IsDiagonalChain w z) (hu : X.IsUnbrokenTuple st z)
    (I : Finset (Fin n)) (h0 : 0 < I.card) (h1 : I.card < n)
    (hT : ∀ ψ t, X.j (st t).1 = ψ → (I.filter fun l => ((w ψ t)⁻¹ l).val < (st t).2).card =
      (Finset.univ.filter fun l : Fin n => n ≤ l.val + I.card ∧ l.val < (st t).2).card)
    (ψ0 : SpecialFibreComponents E) : False := by
  obtain ⟨v, hv⟩ := hd
  obtain ⟨Bm, hB, hN⟩ := hu I.card h0 h1
  let sI : {s : Finset (Fin n) // s.card = I.card} := ⟨I, rfl⟩
  have hvu : ∀ ψ l, IsUnit (v ψ l) := fun ψ => by
    have h1 := hv ψ (Fin.last N)
    rw [PadicHodge.dgT, if_pos rfl, ← PadicHodge.permMatrix_map_mul₂] at h1
    generalize ((Fin.cons 1 (w ψ) : Fin (N + 1) → _) (Fin.last N))⁻¹ *
      (Fin.snoc (w ψ) 1 : Fin (N + 1) → _) (Fin.last N) = s at h1
    have := ((PadicHodge.pmU X.S s)⁻¹ * z ψ (Fin.last N)).isUnit
    rw [Units.val_mul, h1, show PadicHodge.pm X.S s = (PadicHodge.pmU X.S s).val from rfl, Units.inv_mul_cancel_left] at this
    exact Pi.isUnit_iff.1 (Matrix.isUnit_diagonal.1 this)
  have hc0 : ∀ ψ, (∏ τ, (PadicHodge.red ψ (X.ξ τ)) ^ sLeast I.card (lamOfK n st τ)) ≠ 0 := fun ψ =>
    Finset.prod_ne_zero_iff.2 fun τ _ => pow_ne_zero _ (red_ne X ψ τ)
  have hE : ∀ ψ s t, (∏ τ, (PadicHodge.red ψ (X.ξ τ)) ^ sLeast I.card (lamOfK n st τ)) * Bm ψ s t =
      if s = t then ∏ l ∈ s.1, ((∏ t, if ((w ψ t)⁻¹ l).val < (st t).2 then PadicHodge.red ψ (X.ξ (st t).1) else 1) *
        (v ψ l : Fl p)) else 0 := fun ψ s t => by
    have := congrFun (congrFun (hB ψ) s) t
    rw [chainMatrix_map_eq_diagonal X st z w v hv ψ, minorsM_diag, Matrix.smul_apply, smul_eq_mul] at this
    exact this.symm
  have hBd : ∀ ψ, Bm ψ = Matrix.diagonal fun s => Bm ψ s s := fun ψ => by
    ext s t
    by_cases h : s = t
    · subst h; simp
    · rw [Matrix.diagonal_apply_ne _ h]
      have := hE ψ s t
      rw [if_neg h] at this
      exact (mul_eq_zero.1 this).resolve_left (hc0 ψ)
  have hBu : ∀ ψ, IsUnit (Bm ψ sI sI) := fun ψ => by
    have := hE ψ sI sI
    rw [if_pos rfl, c_eq (fun τ => PadicHodge.red ψ (X.ξ τ)) st I.card, Finset.prod_mul_distrib, Finset.prod_comm] at this
    simp only [prod_ite_one'] at this
    exact unit_of_cancel (fun t => PadicHodge.red ψ (X.ξ (st t).1)) (fun t => X.j (st t).1 = ψ)
      (fun t ht => by rw [← ht]; exact (X.act _).ne_zero_iff.2 X.u0)
      (fun t ht => X.inact _ _ fun h => ht h.symm) _ _ (fun t ht => hT ψ t ht) _ _
      (IsUnit.prod_iff.2 fun l _ => (hvu ψ l).map X.S.subtype) this
  have hterm : (fun k => (Bm (frobeniusInvComponent^[k] ψ0)).map ((frobenius (Fl p) p)^[k])) =
      fun k => Matrix.diagonal fun s => (frobenius (Fl p) p)^[k] (Bm (frobeniusInvComponent^[k] ψ0) s s) := funext fun k => by
    conv_lhs => rw [hBd (frobeniusInvComponent^[k] ψ0)]
    rw [Matrix.diagonal_map (iterate_map_zero _ _)]
  have hcyc : cycProd Bm ψ0 = Matrix.diagonal fun s => ((List.range (Function.minimalPeriod frobeniusInvComponent ψ0)).map
      fun k => (frobenius (Fl p) p)^[k] (Bm (frobeniusInvComponent^[k] ψ0) s s)).prod := by
    unfold cycProd
    rw [hterm, list_prod_diag]
  have := hN ψ0
  rw [hcyc, Matrix.diagonal_map (map_zero _)] at this
  refine not_nil_diag _ sI ?_ this
  refine (List.prod_isUnit fun m hm => ?_).map (pi0 p)
  obtain ⟨k, _, rfl⟩ := List.mem_map.1 hm
  exact iter_unit k _ (hBu _)

theorem main (X : DistinguishedElementData 𝒦 E) (st : Fin N → SgK 𝒦 E × ℕ) (z z' : (X.sf n st).Tp X.S)
    (w w' : SpecialFibreComponents E → Fin N → Equiv.Perm (Fin n)) (hd : (X.sf n st).IsDiagonalChain w z) (hd' : (X.sf n st).IsDiagonalChain w' z')
    (hf : ∀ ψ : SpecialFibreComponents E, frobeniusInvComponent ψ ≠ ψ)
    (hreg : ∀ ψ : SpecialFibreComponents E, StrictAnti fun l : Fin n =>
      ∑ τ ∈ Finset.univ.filter (fun τ => X.j τ = ψ), lamOfK n st τ l)
    (hu : X.IsUnbrokenTuple st z) (hu' : X.IsUnbrokenTuple st z') :
    ∃ m : ℕ, 0 < m ∧ Relation.ReflTransGen
      (PhiModuleTheory.P.Step p frobeniusInvComponent ((m : ℤ) • PhiModuleTheory.P.A1.cs (X.sf n st) (fun ψ i => ψ = X.j (st i).1) fun _ _ => 1))
      ((m : ℤ) • PhiModuleTheory.P.A1.cs (X.sf n st) (fun ψ i => ψ = X.j (st i).1) w)
      ((m : ℤ) • PhiModuleTheory.P.A1.cs (X.sf n st) (fun ψ i => ψ = X.j (st i).1) w') := by
  have : Finite (SpecialFibreComponents E) := PadicHodge.O.J_fin
  have noT : ∀ (w : SpecialFibreComponents E → Fin N → Equiv.Perm (Fin n)) (z : (X.sf n st).Tp X.S), (X.sf n st).IsDiagonalChain w z →
      X.IsUnbrokenTuple st z → ∀ I : Finset (Fin n), 0 < I.card → I.card < n →
      (∀ ψ, PhiModuleTheory.P.Tight (PhiModuleTheory.P.A1.cs (X.sf n st) (fun ψ i => ψ = X.j (st i).1) (fun _ _ => 1) ψ)
        (PhiModuleTheory.P.A1.cs (X.sf n st) (fun ψ i => ψ = X.j (st i).1) w ψ) I) → ∀ ψ0 : SpecialFibreComponents E, False :=
    fun w z hd hu I h0 h1 hT ψ0 => no_tight X st z w hd hu I h0 h1 (fun ψ t ht =>
      (tight_cs X st w ψ I).1 (hT ψ) t (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ht.symm)) ψ0
  exact PhiModuleTheory.P.pol_thm p n (SpecialFibreComponents E) frobeniusInvComponent _ _ _ (Fact.out : p.Prime).two_le PhiModuleTheory.P.FrobeniusOnEmbeddings.prev_inj
    PhiModuleTheory.P.FrobeniusOnEmbeddings.one_cycle hf
    (fun ψ a b hab => by rw [cs_one_val, cs_one_val]; exact_mod_cast hreg ψ hab)
    (fun ψ => columnSum_mem_polytope X st w ψ) (fun ψ => columnSum_mem_polytope X st w' ψ) fun I => by
      by_cases c0 : I.card = 0
      · rw [Finset.card_eq_zero.1 c0]
        exact ⟨fun _ _ => tight_empty _ _, fun _ _ => tight_empty _ _⟩
      by_cases c1 : I.card = n
      · rw [Finset.eq_univ_of_card I (by rw [c1, Fintype.card_fin])]
        exact ⟨fun _ ψ => tight_univ _ _ (columnSum_mem_polytope X st w' ψ), fun _ ψ => tight_univ _ _ (columnSum_mem_polytope X st w ψ)⟩
      have h0 : 0 < I.card := Nat.pos_of_ne_zero c0
      have h1 : I.card < n := lt_of_le_of_ne (by simpa using Finset.card_le_univ I) c1
      exact ⟨fun h ψ => (noT w z hd hu I h0 h1 h ψ).elim, fun h ψ => (noT w' z' hd' hu' I h0 h1 h ψ).elim⟩

end ArtinAllFieldsProofs.DiagonalChainTightSets
