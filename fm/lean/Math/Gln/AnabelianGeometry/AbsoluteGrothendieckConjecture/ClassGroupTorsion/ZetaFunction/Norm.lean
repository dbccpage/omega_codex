import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.IntermediateStatements

namespace AbsoluteGrothendieck.ClassGroupPTorsion
noncomputable section
variable {X : Type}

theorem zetaNorm_degree_add (a b : X →₀ ℤ) : dg (a + b) = dg a + dg b :=
  Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl

def degreeAddHom : (X →₀ ℤ) →+ ℤ := AddMonoidHom.mk' dg zetaNorm_degree_add

theorem zetaNorm_degree_single (x : X) (n : ℤ) : dg (Finsupp.single x n) = n := by simp [dg]

theorem zetaNorm_degree_sub (a b : X →₀ ℤ) : dg (a - b) = dg a - dg b := map_sub degreeAddHom a b

theorem zetaNorm_degree_zsmul (n : ℤ) (a : X →₀ ℤ) : dg (n • a) = n * dg a := map_zsmul degreeAddHom n a

theorem zetaNorm_degree_nsmul (n : ℕ) (a : X →₀ ℤ) : dg (n • a) = n * dg a := by
  have := map_nsmul degreeAddHom n a
  rw [nsmul_eq_mul] at this
  exact this

def divisorNorm (τ : Equiv.Perm X) (p : ℕ) : (X →₀ ℤ) →+ (X →₀ ℤ) :=
  ∑ i ∈ Finset.range p, Finsupp.mapDomain.addMonoidHom ⇑(τ ^ i)

theorem divisorNorm_eq_sum_mapDomain (τ : Equiv.Perm X) (p : ℕ) (E : X →₀ ℤ) :
    divisorNorm τ p E = ∑ i ∈ Finset.range p, Finsupp.mapDomain ⇑(τ ^ i) E := by
  rw [divisorNorm, AddMonoidHom.finsetSum_apply]; rfl

theorem divisorNorm_apply (τ : Equiv.Perm X) (p : ℕ) (E : X →₀ ℤ) (x : X) :
    divisorNorm τ p E x = ∑ i ∈ Finset.range p, E ((τ ^ i).symm x) := by
  rw [divisorNorm_eq_sum_mapDomain, Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun i _ => Finsupp.mapDomain_equiv_apply E x

theorem invariant_perm_pow {τ : Equiv.Perm X} {E : X →₀ ℤ} (h : Inv τ E) (i : ℕ) : Inv (τ ^ i) E := by
  induction i with
  | zero => intro x; rfl
  | succ i ih => intro x; rw [pow_succ', Equiv.Perm.mul_apply, h, ih]

theorem invariant_apply_symm {τ : Equiv.Perm X} {E : X →₀ ℤ} (h : Inv τ E) (x : X) : E (τ.symm x) = E x := by
  rw [← h (τ.symm x), Equiv.apply_symm_apply]

theorem invariant_divisorNorm {τ : Equiv.Perm X} {p : ℕ} {E : X →₀ ℤ} (h : Inv (τ ^ p) E) : Inv τ (divisorNorm τ p E) := by
  intro x
  rw [divisorNorm_apply, divisorNorm_apply]
  have h1 := Finset.sum_range_succ (fun i => E ((τ ^ i).symm (τ x))) p
  rw [Finset.sum_range_succ', invariant_apply_symm h] at h1
  have h2 : ∀ i : ℕ, (τ ^ (i + 1)).symm (τ x) = (τ ^ i).symm x := fun i => by
    rw [Equiv.symm_apply_eq, pow_succ', Equiv.Perm.mul_apply, Equiv.apply_symm_apply]
  simp only [h2] at h1
  exact (add_right_cancel h1).symm

theorem degree_divisorNorm (τ : Equiv.Perm X) (p : ℕ) (E : X →₀ ℤ) : dg (divisorNorm τ p E) = p * dg E := by
  have h : ∀ i : ℕ, degreeAddHom (Finsupp.mapDomain ⇑(τ ^ i) E) = dg E := fun i =>
    Finsupp.sum_mapDomain_index (h := fun (_ : X) (n : ℤ) => n) (fun _ => rfl) fun _ _ _ => rfl
  change degreeAddHom _ = _
  rw [divisorNorm_eq_sum_mapDomain, map_sum]
  simp [h]

theorem divisorNorm_of_invariant {τ : Equiv.Perm X} (p : ℕ) {E : X →₀ ℤ} (h : Inv τ E) : divisorNorm τ p E = p • E := by
  ext x
  rw [divisorNorm_apply]
  simp [invariant_apply_symm (invariant_perm_pow h _)]

theorem invariant_single_of_fixed {τ : Equiv.Perm X} {x : X} (h : τ x = x) (n : ℤ) : Inv τ (Finsupp.single x n) := by
  classical
  intro y
  have : x = τ y ↔ x = y := by
    constructor
    · intro e; exact τ.injective (h.trans e)
    · intro e; rw [← e, h]
  simp [Finsupp.single_apply, this]

theorem orbitSum_eq_divisorNorm_single (τ : Equiv.Perm X) (m : ℕ) (x : X) : nm τ m x = divisorNorm τ m (Finsupp.single x 1) := by
  rw [divisorNorm_eq_sum_mapDomain, nm]; simp [Finsupp.mapDomain_single]

theorem divisorNorm_orbitSum (τ : Equiv.Perm X) (p m : ℕ) (x : X) : divisorNorm τ p (nm (τ ^ p) m x) = nm τ (p * m) x := by
  induction m with
  | zero => simp [nm]
  | succ m ih =>
    rw [nm, Finset.sum_range_succ, map_add, ← nm, ih, Nat.mul_succ, nm, nm, Finset.sum_range_add, ← orbitSum_eq_divisorNorm_single, nm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← pow_mul, ← Equiv.Perm.mul_apply, ← pow_add, add_comm]

theorem equivMapDomain_pow_mem {τ : Equiv.Perm X} {Pr : AddSubgroup (X →₀ ℤ)} (hPr : ∀ E ∈ Pr, Finsupp.equivMapDomain τ E ∈ Pr)
    (i : ℕ) : ∀ E ∈ Pr, Finsupp.equivMapDomain (τ ^ i) E ∈ Pr := by
  induction i with
  | zero => intro E hE; have : Finsupp.equivMapDomain (τ ^ 0) E = E := by ext x; rfl
            rwa [this]
  | succ i ih =>
    intro E hE
    have : Finsupp.equivMapDomain (τ ^ (i + 1)) E = Finsupp.equivMapDomain τ (Finsupp.equivMapDomain (τ ^ i) E) := by
      ext x; rw [pow_succ']; rfl
    rw [this]; exact hPr _ (ih E hE)

def divisorClassNorm (τ : Equiv.Perm X) (Pr : AddSubgroup (X →₀ ℤ)) (hPr : ∀ E ∈ Pr, Finsupp.equivMapDomain τ E ∈ Pr) (p : ℕ) :
    (X →₀ ℤ) ⧸ Pr →+ (X →₀ ℤ) ⧸ Pr :=
  QuotientAddGroup.map Pr Pr (divisorNorm τ p) fun E hE => by
    rw [AddSubgroup.mem_comap, divisorNorm_eq_sum_mapDomain]
    exact sum_mem fun i _ => by rw [← Finsupp.equivMapDomain_eq_mapDomain]; exact equivMapDomain_pow_mem hPr i E hE

def invariantClassNorm (τ : Equiv.Perm X) (Pr : AddSubgroup (X →₀ ℤ)) (hPr : ∀ E ∈ Pr, Finsupp.equivMapDomain τ E ∈ Pr) (p : ℕ) :
    InvariantDegreeZeroClasses (τ ^ p) Pr →+ InvariantDegreeZeroClasses τ Pr :=
  ((divisorClassNorm τ Pr hPr p).comp (InvariantDegreeZeroClasses (τ ^ p) Pr).subtype).codRestrict (InvariantDegreeZeroClasses τ Pr) fun c => by
    obtain ⟨_, E, hE, rfl⟩ := c
    refine ⟨divisorNorm τ p E, ⟨invariant_divisorNorm hE.1, ?_⟩, rfl⟩
    rw [degree_divisorNorm, hE.2, mul_zero]

theorem N_mk (τ : Equiv.Perm X) (Pr : AddSubgroup (X →₀ ℤ)) (hPr : ∀ E ∈ Pr, Finsupp.equivMapDomain τ E ∈ Pr)
    (p : ℕ) (c : InvariantDegreeZeroClasses (τ ^ p) Pr) (E : X →₀ ℤ) (h : (c : (X →₀ ℤ) ⧸ Pr) = QuotientAddGroup.mk' Pr E) :
    (invariantClassNorm τ Pr hPr p c : (X →₀ ℤ) ⧸ Pr) = QuotientAddGroup.mk' Pr (divisorNorm τ p E) := by
  change divisorClassNorm τ Pr hPr p c = _
  rw [h]; rfl

end
end AbsoluteGrothendieck.ClassGroupPTorsion
