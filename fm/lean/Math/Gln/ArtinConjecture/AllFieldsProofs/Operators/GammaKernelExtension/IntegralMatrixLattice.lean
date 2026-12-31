import Gln.ArtinConjecture.AllFieldsProofs.Operators.GammaKernel.ProductFunctions
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section

namespace ArtinAllFieldsProofs.BlockIntegralLattice
open ArtinSoluble.L.Op (IsLattice away)

section away
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]

theorem mem_away_comap (f : V →+ W) {B : AddSubgroup W} {m : ℕ} {x : V} :
    x ∈ away m (B.comap f) ↔ f x ∈ away m B := by
  constructor
  · rintro ⟨n, h⟩
    exact ⟨n, by simpa [AddSubgroup.mem_comap, map_nsmul] using h⟩
  · rintro ⟨n, h⟩
    exact ⟨n, by simpa [AddSubgroup.mem_comap, map_nsmul] using h⟩

theorem mem_away_prod {A : AddSubgroup V} {B : AddSubgroup W} {m : ℕ} {x : V × W} :
    x ∈ away m (A.prod B) ↔ x.1 ∈ away m A ∧ x.2 ∈ away m B := by
  constructor
  · rintro ⟨n, h⟩
    rw [AddSubgroup.mem_prod] at h
    exact ⟨⟨n, by simpa using h.1⟩, ⟨n, by simpa using h.2⟩⟩
  · rintro ⟨⟨n₁, h₁⟩, ⟨n₂, h₂⟩⟩
    refine ⟨n₁ + n₂, AddSubgroup.mem_prod.2 ⟨?_, ?_⟩⟩
    · rw [Prod.smul_fst, pow_add, mul_comm (m ^ n₁), mul_smul]
      exact nsmul_mem h₁ _
    · rw [Prod.smul_snd, pow_add, mul_smul]
      exact nsmul_mem h₂ _

theorem fg_of_int {A : AddSubgroup V} (h : A.FG) : (AddSubgroup.toIntSubmodule A).FG := by
  rw [Submodule.fg_iff_addSubgroup_fg]
  simpa using h

theorem fg_of_int' {A : AddSubgroup V} (h : (AddSubgroup.toIntSubmodule A).FG) : A.FG := by
  rw [Submodule.fg_iff_addSubgroup_fg] at h
  simpa using h

theorem isLattice_map_fg {A : AddSubgroup V} (f : V →+ W) (h : A.FG) : (A.map f).FG := by
  have := (fg_of_int h).map f.toIntLinearMap
  refine fg_of_int' ?_
  convert this using 1
  ext x
  simp

theorem isLattice_prod {A : AddSubgroup V} {B : AddSubgroup W} (hA : IsLattice A) (hB : IsLattice B) :
    IsLattice (A.prod B) := by
  refine ⟨?_, fun x => ?_⟩
  · have hA' := isLattice_map_fg (AddMonoidHom.inl V W) hA.fg
    have hB' := isLattice_map_fg (AddMonoidHom.inr V W) hB.fg
    have hs : (A.map (AddMonoidHom.inl V W) ⊔ B.map (AddMonoidHom.inr V W)).FG :=
      fg_of_int' (by rw [map_sup]; exact (fg_of_int hA').sup (fg_of_int hB'))
    have e : A.prod B = A.map (AddMonoidHom.inl V W) ⊔ B.map (AddMonoidHom.inr V W) := by
      refine le_antisymm (fun x hx => ?_) (sup_le ?_ ?_)
      · rw [AddSubgroup.mem_prod] at hx
        have : x = (x.1, 0) + (0, x.2) := by simp
        rw [this]
        exact add_mem (AddSubgroup.mem_sup_left ⟨x.1, hx.1, rfl⟩) (AddSubgroup.mem_sup_right ⟨x.2, hx.2, rfl⟩)
      · rintro _ ⟨y, hy, rfl⟩
        exact AddSubgroup.mem_prod.2 ⟨hy, by simp⟩
      · rintro _ ⟨y, hy, rfl⟩
        exact AddSubgroup.mem_prod.2 ⟨by simp, hy⟩
    rw [e]; exact hs
  · obtain ⟨n₁, h₁, hx₁⟩ := hA.full x.1
    obtain ⟨n₂, h₂, hx₂⟩ := hB.full x.2
    refine ⟨n₁ * n₂, mul_ne_zero h₁ h₂, AddSubgroup.mem_prod.2 ⟨?_, ?_⟩⟩
    · rw [Prod.smul_fst, mul_comm, mul_smul]
      exact nsmul_mem hx₁ _
    · rw [Prod.smul_snd, mul_smul]
      exact nsmul_mem hx₂ _

theorem isLattice_comap (f : V ≃+ W) {B : AddSubgroup W} (hB : IsLattice B) :
    IsLattice (B.comap f.toAddMonoidHom) := by
  refine ⟨?_, fun x => ?_⟩
  · have := (fg_of_int hB.fg).map (f.symm.toAddMonoidHom.toIntLinearMap)
    refine fg_of_int' ?_
    convert this using 1
    ext x
    constructor
    · intro hx
      exact ⟨f x, hx, by simp⟩
    · rintro ⟨y, hy, rfl⟩
      show f (f.symm y) ∈ B
      simpa using hy
  · obtain ⟨n, hn, h⟩ := hB.full (f x)
    exact ⟨n, hn, by simpa [AddSubgroup.mem_comap, map_nsmul] using h⟩

end away

section lattice
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V] {ι : Type} [Fintype ι] (e : Module.Basis ι k V)

def cLat (M : ι → AddSubgroup k) : AddSubgroup V :=
  ⨅ i, (M i).comap ((e.coord i).toAddMonoidHom)

theorem mem_cLat {M : ι → AddSubgroup k} {x : V} : x ∈ cLat e M ↔ ∀ i, e.repr x i ∈ M i := by
  simp [cLat, AddSubgroup.mem_iInf]

theorem mem_away_cLat {M : ι → AddSubgroup k} {m : ℕ} {x : V} :
    x ∈ away m (cLat e M) ↔ ∀ i, e.repr x i ∈ away m (M i) := by
  constructor
  · rintro ⟨n, h⟩ i
    exact ⟨n, by simpa [map_nsmul] using (mem_cLat e).1 h i⟩
  · intro h
    choose n hn using h
    refine ⟨∑ i, n i, (mem_cLat e).2 fun i => ?_⟩
    have hle : n i ≤ ∑ j, n j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have : m ^ (∑ j, n j) = m ^ (∑ j, n j - n i) * m ^ n i := by rw [← pow_add, Nat.sub_add_cancel hle]
    rw [map_nsmul, Finsupp.smul_apply, this, mul_smul]
    exact nsmul_mem (hn i) _

theorem isLattice_cLat {M : ι → AddSubgroup k} (h : ∀ i, IsLattice (M i)) : IsLattice (cLat e M) := by
  classical
  choose S hS using fun i => (h i).fg
  let f : ι → k →+ V := fun i => (LinearMap.smulRight (LinearMap.id : k →ₗ[k] k) (e i)).toAddMonoidHom
  let G : Finset V := Finset.univ.biUnion fun i => (S i).image (f i)
  have le1 : AddSubgroup.closure (G : Set V) ≤ cLat e M := by
    rw [AddSubgroup.closure_le]
    intro x hx
    simp only [G, Finset.coe_biUnion, Finset.coe_image, Set.mem_iUnion, Set.mem_image, Finset.mem_coe, Finset.mem_univ, Set.iUnion_true] at hx
    obtain ⟨i, y, hy, rfl⟩ := hx
    refine (mem_cLat e).2 fun j => ?_
    simp only [f, LinearMap.toAddMonoidHom_coe, LinearMap.smulRight_apply, LinearMap.id_coe, id_eq, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    split_ifs
    · rename_i hij; subst hij; rw [← hS _, mul_one]; exact AddSubgroup.subset_closure hy
    · simp
  have le2 : cLat e M ≤ AddSubgroup.closure (G : Set V) := by
    intro x hx
    rw [← e.sum_repr x]
    refine AddSubgroup.sum_mem _ fun i _ => ?_
    have hi : e.repr x i ∈ AddSubgroup.closure (S i : Set k) := (hS i).symm ▸ (mem_cLat e).1 hx i
    have : (AddSubgroup.closure (S i : Set k)).map (f i) ≤ AddSubgroup.closure (G : Set V) := by
      rw [AddMonoidHom.map_closure]
      refine AddSubgroup.closure_mono ?_
      rintro _ ⟨y, hy, rfl⟩
      simp only [G, Finset.coe_biUnion, Finset.coe_image, Set.mem_iUnion, Set.mem_image, Finset.mem_coe, Finset.mem_univ, Set.iUnion_true]
      exact ⟨i, y, hy, rfl⟩
    exact this ⟨_, hi, rfl⟩
  refine ⟨⟨G, le_antisymm le1 le2⟩, fun x => ?_⟩
  choose n hn0 hn using fun i => (h i).full (e.repr x i)
  refine ⟨∏ i, n i, Finset.prod_ne_zero_iff.2 fun i _ => hn0 i, (mem_cLat e).2 fun i => ?_⟩
  rw [map_nsmul, Finsupp.smul_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_comm, mul_smul]
  exact nsmul_mem (hn i) _

end lattice

section intMat
variable (L : Type) [Field L] [NumberField L]

def intMat (m n : Type) : AddSubgroup (Matrix m n L) where
  carrier := {w | ∀ r c, ∃ x : NumberField.RingOfIntegers L, (x : L) = w r c}
  add_mem' := by
    intro x y hx hy r c
    obtain ⟨u, hu⟩ := hx r c
    obtain ⟨v, hv⟩ := hy r c
    exact ⟨u + v, by simp [hu, hv]⟩
  zero_mem' := fun r c => ⟨0, by simp⟩
  neg_mem' := by
    intro x hx r c
    obtain ⟨u, hu⟩ := hx r c
    exact ⟨-u, by simp [hu]⟩

theorem mem_intMat {m n : Type} {w : Matrix m n L} :
    w ∈ intMat L m n ↔ ∀ r c, ∃ x : NumberField.RingOfIntegers L, (x : L) = w r c := Iff.rfl

theorem exists_int_mul (s : Finset L) : ∃ N : ℕ, N ≠ 0 ∧ ∀ x ∈ s, ∃ y : NumberField.RingOfIntegers L, (y : L) = N * x := by
  obtain ⟨y, hy0, hy⟩ := exists_integral_multiples ℤ ℚ s
  refine ⟨y.natAbs, Int.natAbs_ne_zero.2 hy0, fun x hx => ?_⟩
  have hi := hy x hx
  have hc : ((y.natAbs : ℕ) : L) = (y : L) ∨ ((y.natAbs : ℕ) : L) = -(y : L) := by
    rcases Int.natAbs_eq y with h | h
    · left; conv_rhs => rw [h]
      simp only [Int.cast_natCast]
    · right; conv_rhs => rw [h]
      simp only [Int.cast_neg, neg_neg, Int.cast_natCast]
  rcases hc with hc | hc
  · refine ⟨⟨y • x, hi⟩, ?_⟩
    show y • x = _
    rw [zsmul_eq_mul, hc]
  · refine ⟨⟨-(y • x), hi.neg⟩, ?_⟩
    show -(y • x) = _
    rw [zsmul_eq_mul, hc]; ring

theorem isLattice_intMat (m n : Type) [Fintype m] [Fintype n] : IsLattice (intMat L m n) := by
  classical
  refine ⟨?_, fun w => ?_⟩
  · let g : Matrix m n (NumberField.RingOfIntegers L) →+ Matrix m n L :=
      (algebraMap (NumberField.RingOfIntegers L) L).toAddMonoidHom.mapMatrix
    have hfg : (⊤ : AddSubgroup (Matrix m n (NumberField.RingOfIntegers L))).FG := by
      have h0 : Module.Finite ℤ (m → n → NumberField.RingOfIntegers L) := inferInstance
      have : Module.Finite ℤ (Matrix m n (NumberField.RingOfIntegers L)) :=
        Module.Finite.equiv (Matrix.ofLinearEquiv ℤ)
      exact AddGroup.fg_def.1 (Module.Finite.iff_addGroup_fg.1 this)
    convert isLattice_map_fg g hfg using 1
    ext x
    constructor
    · intro hx
      choose y hy using hx
      exact ⟨Matrix.of y, trivial, by ext r c; simp [g, hy]⟩
    · rintro ⟨y, -, rfl⟩ r c
      exact ⟨y r c, by simp [g]⟩
  · obtain ⟨N, hN, h⟩ := exists_int_mul L (Finset.univ.image fun rc : m × n => w rc.1 rc.2)
    refine ⟨N, hN, fun r c => ?_⟩
    obtain ⟨y, hy⟩ := h (w r c) (Finset.mem_image.2 ⟨(r, c), Finset.mem_univ _, rfl⟩)
    exact ⟨y, by simp [hy, nsmul_eq_mul]⟩

end intMat

end ArtinAllFieldsProofs.BlockIntegralLattice
