import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.GroupRingMinimalModel.ResidueFibreReduction
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.GroupRingMinimalModel
open CategoryTheory IsLocalRing Module

structure Setup (A : Type) [CommRing A] (P : Type) [Group P] where
  Y : ArtinAllFields.OperatorCalculus.Cx A
  act : P → (Y ⟶ Y)
  act_one : act 1 = 𝟙 Y
  act_mul : ∀ q q', act (q * q') = act q ≫ act q'
  ι : ℤ → Type
  bas : ∀ m, Module.Basis (ι m × P) A (Y.X m)
  hb : ∀ m j q, bas m (j, q) = ((act q).f m).hom (bas m (j, 1))
  p : ℕ
  pp : Fact p.Prime
  hp : IsNilpotent (p : A)
  pg : IsPGroup p P

theorem exists_compl_in {K V : Type} [Field K] [AddCommGroup V] [Module K V] {R N : Submodule K V} (h : R ≤ N) :
    ∃ H : Submodule K V, Disjoint R H ∧ R ⊔ H = N := by
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (R.comap N.subtype)
  refine ⟨Q.map N.subtype, ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    rintro x hxR hxH
    obtain ⟨y, hyQ, rfl⟩ := Submodule.mem_map.1 hxH
    have hy : y ∈ R.comap N.subtype := hxR
    have := Submodule.disjoint_def.1 hQ.disjoint y hy hyQ
    simp [this]
  · apply le_antisymm
    · exact sup_le h (Submodule.map_subtype_le _ _)
    · intro x hx
      have hm : (⟨x, hx⟩ : N) ∈ R.comap N.subtype ⊔ Q := hQ.sup_eq_top ▸ Submodule.mem_top
      obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 hm
      rw [Submodule.mem_sup]
      exact ⟨y, hy, z, Submodule.mem_map_of_mem hz, by simpa using congrArg Subtype.val e⟩

namespace Setup
set_option linter.unusedSectionVars false
variable {A : Type} [CommRing A] [IsLocalRing A] {P : Type} [Group P] (S : Setup A P)


def ρ (m : ℤ) (q : P) : S.Y.X m →ₗ[A] S.Y.X m := ((S.act q).f m).hom

theorem isRAct (m : ℤ) : IsRAct (S.ρ m) :=
  ⟨by simp [ρ, S.act_one], fun q q' => by simp [ρ, S.act_mul]⟩

theorem ρ_mul (m : ℤ) (q q' : P) (x : S.Y.X m) : S.ρ m (q * q') x = S.ρ m q' (S.ρ m q x) := by
  rw [(S.isRAct m).2]; rfl

theorem d_ρ (i j : ℤ) (q : P) (x : S.Y.X i) : (S.Y.d i j).hom (S.ρ i q x) = S.ρ j q ((S.Y.d i j).hom x) := by
  have := (S.act q).comm i j
  exact congr(($this).hom x)

theorem d_d (i j l : ℤ) (x : S.Y.X i) : (S.Y.d j l).hom ((S.Y.d i j).hom x) = 0 := by
  show ((S.Y.d i j ≫ S.Y.d j l).hom) x = 0
  rw [S.Y.d_comp_d]; rfl

abbrev r (m : ℤ) : S.Y.X m →ₗ[A] (S.ι m →₀ (ResidueField A)) := red (S.bas m)

def db (i j : ℤ) : (S.ι i →₀ (ResidueField A)) →ₗ[(ResidueField A)] (S.ι j →₀ (ResidueField A)) :=
  Finsupp.linearCombination (ResidueField A) (fun j' => S.r j ((S.Y.d i j).hom (S.bas i (j', 1))))

theorem r_d (i j : ℤ) (x : S.Y.X i) : S.r j ((S.Y.d i j).hom x) = S.db i j (S.r i x) := by
  have : S.r j ∘ₗ (S.Y.d i j).hom = (S.db i j).restrictScalars A ∘ₗ S.r i := by
    refine (S.bas i).ext fun jq => ?_
    obtain ⟨j', q⟩ := jq
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, red_bas, db, Finsupp.linearCombination_single,
      one_smul]
    rw [S.hb i j' q]
    exact (congrArg (S.r j) (S.d_ρ i j q _)).trans (red_act (S.ρ j) (S.isRAct j) (S.bas j) (S.hb j) q _)
  exact congr($this x)

theorem db_comp_db_eq_zero (i j l : ℤ) (v : S.ι i →₀ (ResidueField A)) : S.db j l (S.db i j v) = 0 := by
  obtain ⟨x, rfl⟩ := red_surj (S.bas i) v
  rw [← S.r_d, ← S.r_d, S.d_d, map_zero]

theorem range_le_ker (m : ℤ) : LinearMap.range (S.db (m - 1) m) ≤ LinearMap.ker (S.db m (m + 1)) := by
  rintro _ ⟨v, rfl⟩; exact S.db_comp_db_eq_zero _ _ _ v

def FibreCycleComplement (m : ℤ) : Submodule (ResidueField A) (S.ι m →₀ (ResidueField A)) := (Submodule.exists_isCompl (LinearMap.ker (S.db m (m + 1)))).choose

theorem isCompl_ker_db_Cb (m : ℤ) : IsCompl (LinearMap.ker (S.db m (m + 1))) (S.FibreCycleComplement m) :=
  (Submodule.exists_isCompl (LinearMap.ker (S.db m (m + 1)))).choose_spec

def BoundaryComplementInCycles (m : ℤ) : Submodule (ResidueField A) (S.ι m →₀ (ResidueField A)) := (exists_compl_in (S.range_le_ker m)).choose

theorem disjoint_range_Hb_and_sup_eq_ker (m : ℤ) : Disjoint (LinearMap.range (S.db (m - 1) m)) (S.BoundaryComplementInCycles m) ∧
    LinearMap.range (S.db (m - 1) m) ⊔ S.BoundaryComplementInCycles m = LinearMap.ker (S.db m (m + 1)) :=
  (exists_compl_in (S.range_le_ker m)).choose_spec

def IC (m : ℤ) : Type := Basis.ofVectorSpaceIndex (ResidueField A) (S.FibreCycleComplement m)
def HomologyBasisIndex₂ (m : ℤ) : Type := Basis.ofVectorSpaceIndex (ResidueField A) (S.BoundaryComplementInCycles m)

def kC (m : ℤ) : Basis (S.IC m) (ResidueField A) (S.FibreCycleComplement m) := Basis.ofVectorSpace (ResidueField A) (S.FibreCycleComplement m)
def kH (m : ℤ) : Basis (S.HomologyBasisIndex₂ m) (ResidueField A) (S.BoundaryComplementInCycles m) := Basis.ofVectorSpace (ResidueField A) (S.BoundaryComplementInCycles m)

def c (m : ℤ) (α : S.IC m) : S.Y.X m := Function.surjInv (red_surj (S.bas m)) (S.kC m α : S.ι m →₀ (ResidueField A))
def hh (m : ℤ) (β : S.HomologyBasisIndex₂ m) : S.Y.X m := Function.surjInv (red_surj (S.bas m)) (S.kH m β : S.ι m →₀ (ResidueField A))

theorem r_c (m : ℤ) (α : S.IC m) : S.r m (S.c m α) = S.kC m α := Function.surjInv_eq _ _
theorem reduction_lift_eq_homologyBasis (m : ℤ) (β : S.HomologyBasisIndex₂ m) : S.r m (S.hh m β) = S.kH m β := Function.surjInv_eq _ _

abbrev BoundaryBasisIndex (m : ℤ) : Type := Σ i : {i : ℤ // i + 1 = m}, S.IC i.1
abbrev T (m : ℤ) : Type := (S.BoundaryBasisIndex m ⊕ S.HomologyBasisIndex₂ m) ⊕ S.IC m

def x (m : ℤ) : S.T m → S.Y.X m :=
  Sum.elim (Sum.elim (fun a => (S.Y.d a.1.1 m).hom (S.c a.1.1 a.2)) (S.hh m)) (S.c m)

def fB (m : ℤ) (a : S.BoundaryBasisIndex m) : S.ι m →₀ (ResidueField A) := S.db a.1.1 m (S.kC a.1.1 a.2 : S.ι a.1.1 →₀ (ResidueField A))

theorem linearIndependent_complementBasis (m : ℤ) : LinearIndependent (ResidueField A) (fun α => (S.kC m α : S.ι m →₀ (ResidueField A))) :=
  (S.kC m).linearIndependent.map' (S.FibreCycleComplement m).subtype (Submodule.ker_subtype _)

theorem span_C (m : ℤ) : Submodule.span (ResidueField A) (Set.range fun α => (S.kC m α : S.ι m →₀ (ResidueField A))) = S.FibreCycleComplement m := by
  rw [show (fun α => (S.kC m α : S.ι m →₀ (ResidueField A))) = (S.FibreCycleComplement m).subtype ∘ S.kC m from rfl, Set.range_comp,
    ← Submodule.map_span, (S.kC m).span_eq, Submodule.map_top, Submodule.range_subtype]

theorem linearIndependent_homologyBasis (m : ℤ) : LinearIndependent (ResidueField A) (fun β => (S.kH m β : S.ι m →₀ (ResidueField A))) :=
  (S.kH m).linearIndependent.map' (S.BoundaryComplementInCycles m).subtype (Submodule.ker_subtype _)

theorem span_H (m : ℤ) : Submodule.span (ResidueField A) (Set.range fun β => (S.kH m β : S.ι m →₀ (ResidueField A))) = S.BoundaryComplementInCycles m := by
  rw [show (fun β => (S.kH m β : S.ι m →₀ (ResidueField A))) = (S.BoundaryComplementInCycles m).subtype ∘ S.kH m from rfl, Set.range_comp,
    ← Submodule.map_span, (S.kH m).span_eq, Submodule.map_top, Submodule.range_subtype]

theorem B_props (i m : ℤ) (h : i + 1 = m) :
    LinearIndependent (ResidueField A) (S.fB m) ∧ Submodule.span (ResidueField A) (Set.range (S.fB m)) = LinearMap.range (S.db i m) := by
  subst h
  let e : S.IC i → S.BoundaryBasisIndex (i + 1) := fun α => ⟨⟨i, rfl⟩, α⟩
  have einj : Function.Injective e := by
    intro α α' hα
    simp only [e, Sigma.mk.inj_iff, true_and, heq_eq_eq] at hα
    exact hα
  have esurj : Function.Surjective e := by
    rintro ⟨⟨i', hi'⟩, α⟩
    have : i' = i := by omega
    subst this
    exact ⟨α, rfl⟩
  have hfe : S.fB (i + 1) ∘ e = S.db i (i + 1) ∘ fun α => (S.kC i α : S.ι i →₀ (ResidueField A)) := rfl
  constructor
  · rw [← linearIndependent_equiv (Equiv.ofBijective e ⟨einj, esurj⟩)]
    show LinearIndependent (ResidueField A) (S.fB (i + 1) ∘ e)
    rw [hfe]
    refine (S.linearIndependent_complementBasis i).map ?_
    rw [S.span_C]
    exact (S.isCompl_ker_db_Cb i).symm.disjoint
  · rw [← esurj.range_comp, hfe, Set.range_comp, Submodule.span_image, S.span_C, LinearMap.range_eq_map]
    apply le_antisymm (Submodule.map_mono le_top)
    rw [← (S.isCompl_ker_db_Cb i).sup_eq_top, Submodule.map_sup]
    refine sup_le ?_ le_rfl
    rintro _ ⟨v, hv, rfl⟩
    rw [LinearMap.mem_ker.1 hv]
    exact zero_mem _


theorem r_x (m : ℤ) : S.r m ∘ S.x m =
    Sum.elim (Sum.elim (S.fB m) (fun β => (S.kH m β : S.ι m →₀ (ResidueField A)))) (fun α => (S.kC m α : S.ι m →₀ (ResidueField A))) := by
  funext t
  rcases t with (a | β) | α
  · simp only [Function.comp_apply, x, Sum.elim_inl, fB]
    rw [S.r_d, S.r_c]
  · simp only [Function.comp_apply, x, Sum.elim_inl, Sum.elim_inr]
    rw [S.reduction_lift_eq_homologyBasis]
  · simp only [Function.comp_apply, x, Sum.elim_inr]
    rw [S.r_c]

theorem fam (m : ℤ) : LinearIndependent (ResidueField A) (S.r m ∘ S.x m) ∧ Submodule.span (ResidueField A) (Set.range (S.r m ∘ S.x m)) = ⊤ := by
  obtain ⟨liB, spB⟩ := S.B_props (m - 1) m (by omega)
  obtain ⟨dis, sup⟩ := S.disjoint_range_Hb_and_sup_eq_ker m
  have spBH : Submodule.span (ResidueField A) (Set.range (Sum.elim (S.fB m) fun β => (S.kH m β : S.ι m →₀ (ResidueField A)))) =
      LinearMap.ker (S.db m (m + 1)) := by
    rw [Set.Sum.elim_range, Submodule.span_union, spB, S.span_H, sup]
  rw [S.r_x]
  refine ⟨(liB.sum_type (S.linearIndependent_homologyBasis m) ?_).sum_type (S.linearIndependent_complementBasis m) ?_, ?_⟩
  · rw [spB, S.span_H]; exact dis
  · rw [spBH, S.span_C]; exact (S.isCompl_ker_db_Cb m).disjoint
  · rw [Set.Sum.elim_range, Submodule.span_union, spBH, S.span_C, (S.isCompl_ker_db_Cb m).sup_eq_top]

variable [IsArtinianRing A] [Finite P]

def b (m : ℤ) : Basis (S.T m × P) A (S.Y.X m) :=
  haveI := S.pp
  Basis.mk (lift_basis S.hp S.pg (S.ρ m) (S.isRAct m) (S.bas m) (S.hb m) (S.x m) (S.fam m).1 (S.fam m).2).1
    (lift_basis S.hp S.pg (S.ρ m) (S.isRAct m) (S.bas m) (S.hb m) (S.x m) (S.fam m).1 (S.fam m).2).2.ge

theorem b_apply (m : ℤ) (t : S.T m) (q : P) : S.b m (t, q) = S.ρ m q (S.x m t) := by
  simp [b]

theorem ρ_b (m : ℤ) (q q' : P) (t : S.T m) : S.ρ m q (S.b m (t, q')) = S.b m (t, q' * q) := by
  rw [S.b_apply, S.b_apply, S.ρ_mul]

abbrev MinimalComplexTerm (m : ℤ) : Type := S.HomologyBasisIndex₂ m × P →₀ A

def ρG (m : ℤ) (q : P) : S.MinimalComplexTerm m →ₗ[A] S.MinimalComplexTerm m :=
  Finsupp.lmapDomain A A (fun bq : S.HomologyBasisIndex₂ m × P => (bq.1, bq.2 * q))

theorem ρG_single (m : ℤ) (q : P) (β : S.HomologyBasisIndex₂ m) (q' : P) (a : A) :
    S.ρG m q (Finsupp.single (β, q') a) = Finsupp.single (β, q' * q) a := by
  simp [ρG]

def φ (m : ℤ) : S.Y.X m →ₗ[A] S.MinimalComplexTerm m :=
  (S.b m).constr A fun tq => Sum.elim (Sum.elim (fun _ => 0) (fun β => Finsupp.single (β, tq.2) 1)) (fun _ => 0) tq.1

def s (i m : ℤ) : S.Y.X m →ₗ[A] S.Y.X i :=
  (S.b m).constr A fun tq => Sum.elim (Sum.elim (fun a : S.BoundaryBasisIndex m => if h : a.1.1 = i then
    (S.Y.XIsoOfEq h).hom.hom (S.ρ a.1.1 tq.2 (S.c a.1.1 a.2)) else 0) (fun _ => 0)) (fun _ => 0) tq.1

def ιH (m : ℤ) : S.MinimalComplexTerm m →ₗ[A] S.Y.X m :=
  Finsupp.linearCombination A (fun bq : S.HomologyBasisIndex₂ m × P => S.b m (Sum.inl (Sum.inr bq.1), bq.2))

def ψ (m : ℤ) : S.MinimalComplexTerm m →ₗ[A] S.Y.X m := S.ιH m - S.s m (m + 1) ∘ₗ (S.Y.d m (m + 1)).hom ∘ₗ S.ιH m

@[simp] theorem φ_B (m : ℤ) (a : S.BoundaryBasisIndex m) (q : P) : S.φ m (S.b m (Sum.inl (Sum.inl a), q)) = 0 := by simp [φ]
@[simp] theorem φ_H (m : ℤ) (β : S.HomologyBasisIndex₂ m) (q : P) :
    S.φ m (S.b m (Sum.inl (Sum.inr β), q)) = Finsupp.single (β, q) 1 := by simp [φ]
@[simp] theorem φ_C (m : ℤ) (α : S.IC m) (q : P) : S.φ m (S.b m (Sum.inr α, q)) = 0 := by simp [φ]
@[simp] theorem s_H (i m : ℤ) (β : S.HomologyBasisIndex₂ m) (q : P) : S.s i m (S.b m (Sum.inl (Sum.inr β), q)) = 0 := by simp [s]
@[simp] theorem s_C (i m : ℤ) (α : S.IC m) (q : P) : S.s i m (S.b m (Sum.inr α, q)) = 0 := by simp [s]
theorem s_B (i m : ℤ) (h : i + 1 = m) (α : S.IC i) (q : P) :
    S.s i m (S.b m (Sum.inl (Sum.inl ⟨⟨i, h⟩, α⟩), q)) = S.b i (Sum.inr α, q) := by
  unfold s; rw [Basis.constr_basis]; simp [S.b_apply, x]
theorem s_B_ne (i m : ℤ) (a : S.BoundaryBasisIndex m) (h : a.1.1 ≠ i) (q : P) : S.s i m (S.b m (Sum.inl (Sum.inl a), q)) = 0 := by
  simp [s, h]
@[simp] theorem ιH_single (m : ℤ) (β : S.HomologyBasisIndex₂ m) (q : P) (a : A) :
    S.ιH m (Finsupp.single (β, q) a) = a • S.b m (Sum.inl (Sum.inr β), q) := by simp [ιH]

theorem d_C (i m : ℤ) (h : i + 1 = m) (α : S.IC i) (q : P) :
    (S.Y.d i m).hom (S.b i (Sum.inr α, q)) = S.b m (Sum.inl (Sum.inl ⟨⟨i, h⟩, α⟩), q) := by
  rw [S.b_apply, S.b_apply, S.d_ρ]; rfl

theorem d_B (m l : ℤ) (a : S.BoundaryBasisIndex m) (q : P) : (S.Y.d m l).hom (S.b m (Sum.inl (Sum.inl a), q)) = 0 := by
  rw [S.b_apply, S.d_ρ]; simp [x, S.d_d]


theorem φ_ρ (m : ℤ) (q : P) (y : S.Y.X m) : S.φ m (S.ρ m q y) = S.ρG m q (S.φ m y) := by
  have : S.φ m ∘ₗ S.ρ m q = S.ρG m q ∘ₗ S.φ m := (S.b m).ext fun tq => by
    obtain ⟨t, q'⟩ := tq
    rcases t with (a | β) | α <;> simp [S.ρ_b, S.ρG_single]
  exact congr($this y)

theorem s_ρ (i m : ℤ) (q : P) (y : S.Y.X m) : S.s i m (S.ρ m q y) = S.ρ i q (S.s i m y) := by
  have : S.s i m ∘ₗ S.ρ m q = S.ρ i q ∘ₗ S.s i m := (S.b m).ext fun tq => by
    obtain ⟨t, q'⟩ := tq
    rcases t with (⟨⟨i', h'⟩, α⟩ | β) | α
    · by_cases hi : i' = i
      · subst hi
        simp only [LinearMap.comp_apply, S.ρ_b, S.s_B _ _ h']
      · simp only [LinearMap.comp_apply, S.ρ_b, S.s_B_ne _ _ ⟨⟨i', h'⟩, α⟩ hi, map_zero]
    · simp [S.ρ_b]
    · simp [S.ρ_b]
  exact congr($this y)

theorem ιH_ρG (m : ℤ) (q : P) (g : S.MinimalComplexTerm m) : S.ιH m (S.ρG m q g) = S.ρ m q (S.ιH m g) := by
  have : S.ιH m ∘ₗ S.ρG m q = S.ρ m q ∘ₗ S.ιH m := by
    refine Finsupp.lhom_ext' fun bq => LinearMap.ext_ring ?_
    obtain ⟨β, q'⟩ := bq
    simp [S.ρG_single, S.ρ_b]
  exact congr($this g)

theorem ψ_ρG (m : ℤ) (q : P) (g : S.MinimalComplexTerm m) : S.ψ m (S.ρG m q g) = S.ρ m q (S.ψ m g) := by
  simp only [ψ, LinearMap.sub_apply, LinearMap.comp_apply, S.ιH_ρG, S.d_ρ, S.s_ρ, map_sub]

theorem s_eq_zero (i m : ℤ) (h : ¬ i + 1 = m) : S.s i m = 0 := (S.b m).ext fun tq => by
  obtain ⟨t, q'⟩ := tq
  rcases t with (⟨⟨i', h'⟩, α⟩ | β) | α
  · rw [S.s_B_ne _ _ _ (by rintro rfl; exact h h'), LinearMap.zero_apply]
  · simp
  · simp

theorem φ_s (j l : ℤ) (y : S.Y.X l) : S.φ j (S.s j l y) = 0 := by
  have : S.φ j ∘ₗ S.s j l = 0 := (S.b l).ext fun tq => by
    obtain ⟨t, q'⟩ := tq
    rcases t with (⟨⟨i', h'⟩, α⟩ | β) | α
    · by_cases hi : i' = j
      · subst hi
        simp only [LinearMap.comp_apply, S.s_B _ _ h', S.φ_C, LinearMap.zero_apply]
      · simp only [LinearMap.comp_apply, S.s_B_ne _ _ ⟨⟨i', h'⟩, α⟩ hi, map_zero, LinearMap.zero_apply]
    · simp
    · simp
  exact congr($this y)

theorem φ_d_s (i j : ℤ) (y : S.Y.X j) : S.φ j ((S.Y.d i j).hom (S.s i j y)) = 0 := by
  have : S.φ j ∘ₗ (S.Y.d i j).hom ∘ₗ S.s i j = 0 := (S.b j).ext fun tq => by
    obtain ⟨t, q'⟩ := tq
    rcases t with (⟨⟨i', h'⟩, α⟩ | β) | α
    · by_cases hi : i' = i
      · subst hi
        simp only [LinearMap.comp_apply, S.s_B _ _ h', S.d_C _ _ h', S.φ_B, LinearMap.zero_apply]
      · simp only [LinearMap.comp_apply, S.s_B_ne _ _ ⟨⟨i', h'⟩, α⟩ hi, map_zero, LinearMap.zero_apply]
    · simp
    · simp
  exact congr($this y)

theorem s_d_s (i m : ℤ) (y : S.Y.X m) : S.s i m ((S.Y.d i m).hom (S.s i m y)) = S.s i m y := by
  have : S.s i m ∘ₗ (S.Y.d i m).hom ∘ₗ S.s i m = S.s i m := (S.b m).ext fun tq => by
    obtain ⟨t, q'⟩ := tq
    rcases t with (⟨⟨i', h'⟩, α⟩ | β) | α
    · by_cases hi : i' = i
      · subst hi
        simp only [LinearMap.comp_apply, S.s_B _ _ h', S.d_C _ _ h']
      · simp only [LinearMap.comp_apply, S.s_B_ne _ _ ⟨⟨i', h'⟩, α⟩ hi, map_zero]
    · simp
    · simp
  exact congr($this y)

theorem A1 (i j : ℤ) (hij : i + 1 = j) (y : S.Y.X j) :
    S.ψ j (S.φ j y) = -S.s j (j + 1) ((S.Y.d j (j + 1)).hom y) - (S.Y.d i j).hom (S.s i j y) + y := by
  have : S.ψ j ∘ₗ S.φ j = -(S.s j (j + 1) ∘ₗ (S.Y.d j (j + 1)).hom) - (S.Y.d i j).hom ∘ₗ S.s i j + LinearMap.id :=
    (S.b j).ext fun tq => by
    obtain ⟨t, q⟩ := tq
    rcases t with (⟨⟨i', h'⟩, α⟩ | β) | α
    · obtain rfl : i' = i := by omega
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.id_apply,
        S.φ_B, map_zero, S.d_B, S.s_B _ _ h', S.d_C _ _ h']
      abel
    · simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.id_apply,
        S.φ_H, ψ, S.ιH_single, one_smul, S.s_H, map_zero]
      abel
    · simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.id_apply,
        S.φ_C, map_zero, S.d_C _ _ rfl, S.s_B _ _ rfl, S.s_C]
      abel
  exact congr($this y)

theorem A2 (j : ℤ) (g : S.MinimalComplexTerm j) : S.φ j (S.ψ j g) = g := by
  have : S.φ j ∘ₗ S.ψ j = LinearMap.id := by
    refine Finsupp.lhom_ext' fun bq => LinearMap.ext_ring ?_
    obtain ⟨β, q⟩ := bq
    simp [ψ, S.φ_s]
  exact congr($this g)

theorem A4 (j : ℤ) (g : S.MinimalComplexTerm j) : S.s j (j + 1) ((S.Y.d j (j + 1)).hom (S.ψ j g)) = 0 := by
  simp only [ψ, LinearMap.sub_apply, LinearMap.comp_apply, map_sub, S.s_d_s, sub_self]

def dG (m : ℤ) : S.MinimalComplexTerm m →ₗ[A] S.MinimalComplexTerm (m + 1) := S.φ (m + 1) ∘ₗ (S.Y.d m (m + 1)).hom ∘ₗ S.ψ m

theorem minimalDifferential_comp_self (m : ℤ) (g : S.MinimalComplexTerm m) : S.dG (m + 1) (S.dG m g) = 0 := by
  simp only [dG, LinearMap.comp_apply]
  rw [S.A1 m (m + 1) rfl]
  simp [S.d_d]

theorem dG_equivariant (m : ℤ) (q : P) (g : S.MinimalComplexTerm m) : S.dG m (S.ρG m q g) = S.ρG (m + 1) q (S.dG m g) := by
  simp only [dG, LinearMap.comp_apply, S.ψ_ρG, S.d_ρ, S.φ_ρ]


theorem ρG_one (m : ℤ) (g : S.MinimalComplexTerm m) : S.ρG m 1 g = g := by
  simp only [ρG, Finsupp.lmapDomain_apply, mul_one]
  exact Finsupp.mapDomain_id

theorem ρG_mul (m : ℤ) (q q' : P) (g : S.MinimalComplexTerm m) : S.ρG m (q * q') g = S.ρG m q' (S.ρG m q g) := by
  simp only [ρG, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
  congr 1
  funext bq
  simp [mul_assoc]

theorem isRActG (m : ℤ) : IsRAct (S.ρG m) :=
  ⟨LinearMap.ext (S.ρG_one m), fun q q' => LinearMap.ext (S.ρG_mul m q q')⟩

theorem dG_mem_radical (m : ℤ) (g : S.MinimalComplexTerm m) : S.dG m g ∈ radicalSubmodule (S.ρG (m + 1)) ⊤ := by
  have key (β : S.HomologyBasisIndex₂ m) : S.φ (m + 1) ((S.Y.d m (m + 1)).hom (S.hh m β)) ∈ radicalSubmodule (S.ρG (m + 1)) ⊤ := by
    have hk : (S.Y.d m (m + 1)).hom (S.hh m β) ∈ radicalSubmodule (S.ρ (m + 1)) ⊤ := by
      apply ker_red_le (S.ρ (m + 1)) (S.bas (m + 1)) (S.hb (m + 1))
      rw [LinearMap.mem_ker, S.r_d, S.reduction_lift_eq_homologyBasis]
      have : (S.kH m β : S.ι m →₀ (ResidueField A)) ∈ LinearMap.ker (S.db m (m + 1)) :=
        (S.disjoint_range_Hb_and_sup_eq_ker m).2 ▸ Submodule.mem_sup_right (S.kH m β).2
      exact this
    have := map_radicalSubmodule_le (S.ρ (m + 1)) (S.ρG (m + 1)) (S.φ (m + 1))
      (fun q => LinearMap.ext fun y => S.φ_ρ (m + 1) q y) ⊤ (Submodule.mem_map_of_mem hk)
    exact radicalSubmodule_mono _ le_top this
  have stab : Stab (S.ρG (m + 1)) (radicalSubmodule (S.ρG (m + 1)) ⊤) := stable_radicalSubmodule (fun _ => le_top)
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add]; exact add_mem hf hg
  | single bq a =>
    obtain ⟨β, q⟩ := bq
    have e : S.dG m (Finsupp.single (β, q) a) = a • S.ρG (m + 1) q (S.φ (m + 1) ((S.Y.d m (m + 1)).hom (S.hh m β))) := by
      simp only [dG, ψ, LinearMap.comp_apply, LinearMap.sub_apply, map_sub, S.φ_d_s, S.ιH_single, map_smul]
      rw [S.b_apply, S.d_ρ, S.φ_ρ]; simp [x]
    rw [e]
    exact Submodule.smul_mem _ _ (stab q (Submodule.mem_map_of_mem (key β)))

def G : ArtinAllFields.OperatorCalculus.Cx A where
  X m := ModuleCat.of A (S.MinimalComplexTerm m)
  d i j := if i + 1 = j then ModuleCat.ofHom (S.φ j ∘ₗ (S.Y.d i j).hom ∘ₗ S.ψ i) else 0
  shape i j h := if_neg h
  d_comp_d' i j l hij hjl := by
    simp only [ComplexShape.up_Rel] at hij hjl
    subst hij hjl
    rw [if_pos rfl, if_pos rfl]
    exact ModuleCat.hom_ext (LinearMap.ext fun g => by simpa [dG] using S.minimalDifferential_comp_self i g)

theorem G_d (m : ℤ) : S.G.d m (m + 1) = ModuleCat.ofHom (S.dG m) := by
  simp only [G]; rfl

theorem G_X (m : ℤ) : S.G.X m = ModuleCat.of A (S.MinimalComplexTerm m) := rfl

def φc : S.Y ⟶ S.G where
  f m := ModuleCat.ofHom (S.φ m)
  comm' := by
    rintro i _ rfl
    rw [S.G_d]
    refine ModuleCat.hom_ext (LinearMap.ext fun (y : S.Y.X i) => ?_)
    show S.φ (i + 1) ((S.Y.d i (i + 1)).hom (S.ψ i (S.φ i y))) = S.φ (i + 1) ((S.Y.d i (i + 1)).hom y)
    rw [S.A1 (i - 1) i (by omega)]
    simp [S.φ_d_s, S.d_d]

def ψc : S.G ⟶ S.Y where
  f m := ModuleCat.ofHom (S.ψ m)
  comm' := by
    rintro i _ rfl
    rw [S.G_d]
    refine ModuleCat.hom_ext (LinearMap.ext fun (g : S.MinimalComplexTerm i) => ?_)
    show (S.Y.d i (i + 1)).hom (S.ψ i g) = S.ψ (i + 1) (S.φ (i + 1) ((S.Y.d i (i + 1)).hom (S.ψ i g)))
    rw [S.A1 i (i + 1) rfl, S.A4, S.d_d]
    simp

def minimalComplexAction (q : P) : S.G ⟶ S.G where
  f m := ModuleCat.ofHom (S.ρG m q)
  comm' := by
    rintro i _ rfl
    rw [S.G_d]
    refine ModuleCat.hom_ext (LinearMap.ext fun (g : S.MinimalComplexTerm i) => ?_)
    show S.dG i (S.ρG i q g) = S.ρG (i + 1) q (S.dG i g)
    exact S.dG_equivariant i q g

def h₁ : Homotopy (S.φc ≫ S.ψc) (𝟙 S.Y) where
  hom i j := ModuleCat.ofHom (-S.s j i)
  zero i j h := by
    have : S.s j i = 0 := S.s_eq_zero j i (by simpa using h)
    rw [this, neg_zero]; rfl
  comm i := by
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i by simp)]
    refine ModuleCat.hom_ext (LinearMap.ext fun (y : S.Y.X i) => ?_)
    show S.ψ i (S.φ i y) = -S.s i (i + 1) ((S.Y.d i (i + 1)).hom y) + (S.Y.d (i - 1) i).hom (-S.s (i - 1) i y) + y
    rw [S.A1 (i - 1) i (by omega), map_neg]
    abel

def h₂ : Homotopy (S.ψc ≫ S.φc) (𝟙 S.G) where
  hom := 0
  zero _ _ _ := rfl
  comm i := by
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i by simp)]
    simp only [Pi.zero_apply, Limits.comp_zero, Limits.zero_comp, zero_add]
    refine ModuleCat.hom_ext (LinearMap.ext fun (g : S.MinimalComplexTerm i) => ?_)
    show S.φ i (S.ψ i g) = g
    exact S.A2 i g

end Setup

theorem main {A : Type} [CommRing A] [IsLocalRing A] [IsArtinianRing A] {p : ℕ} [Fact p.Prime]
    (hp : IsNilpotent (p : A)) {P : Type} [Group P] [Finite P] (pg : IsPGroup p P) (Y : ArtinAllFields.OperatorCalculus.Cx A)
    (act : P → (Y ⟶ Y)) (act_one : act 1 = 𝟙 Y) (act_mul : ∀ q q', act (q * q') = act q ≫ act q')
    (free : ∀ m, ∃ (ι : Type) (bas : Module.Basis (ι × P) A (Y.X m)), ∀ j q,
      bas (j, q) = ((act q).f m).hom (bas (j, 1))) :
    ∃ (G : ArtinAllFields.OperatorCalculus.Cx A) (actG : P → (G ⟶ G)) (φ : Y ⟶ G) (ψ : G ⟶ Y) (h₁ : Homotopy (φ ≫ ψ) (𝟙 Y))
      (h₂ : Homotopy (ψ ≫ φ) (𝟙 G)),
      actG 1 = 𝟙 G ∧ (∀ q q', actG (q * q') = actG q ≫ actG q') ∧
      (∀ m, ∃ (ι : Type) (bas : Module.Basis (ι × P) A (G.X m)), ∀ j q, bas (j, q) = ((actG q).f m).hom (bas (j, 1))) ∧
      (∀ q, act q ≫ φ = φ ≫ actG q) ∧ (∀ q, actG q ≫ ψ = ψ ≫ act q) ∧
      (∀ q i j, (act q).f i ≫ h₁.hom i j = h₁.hom i j ≫ (act q).f j) ∧
      (∀ q i j, (actG q).f i ≫ h₂.hom i j = h₂.hom i j ≫ (actG q).f j) ∧
      ∀ m (x : G.X m), (G.d m (m + 1)).hom x ∈ (maximalIdeal A • ⊤ : Submodule A (G.X (m + 1))) ⊔
        Submodule.span A (⋃ q : P, Set.range fun v : G.X (m + 1) => ((actG q).f (m + 1)).hom v - v) := by
  choose ι bas hb using free
  let S : Setup A P := ⟨Y, act, act_one, act_mul, ι, bas, hb, p, inferInstance, hp, pg⟩
  refine ⟨S.G, S.minimalComplexAction, S.φc, S.ψc, S.h₁, S.h₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine HomologicalComplex.hom_ext _ _ fun m => ModuleCat.hom_ext (LinearMap.ext fun (g : S.MinimalComplexTerm m) => ?_)
    exact S.ρG_one m g
  · intro q q'
    refine HomologicalComplex.hom_ext _ _ fun m => ModuleCat.hom_ext (LinearMap.ext fun (g : S.MinimalComplexTerm m) => ?_)
    exact S.ρG_mul m q q' g
  · intro m
    refine ⟨S.HomologyBasisIndex₂ m, (Finsupp.basisSingleOne : Module.Basis (S.HomologyBasisIndex₂ m × P) A (S.MinimalComplexTerm m)), fun j q => ?_⟩
    show Finsupp.single (j, q) 1 = S.ρG m q (Finsupp.single (j, 1) 1)
    rw [S.ρG_single, one_mul]
  · intro q
    refine HomologicalComplex.hom_ext _ _ fun m => ModuleCat.hom_ext (LinearMap.ext fun (y : Y.X m) => ?_)
    exact S.φ_ρ m q y
  · intro q
    refine HomologicalComplex.hom_ext _ _ fun m => ModuleCat.hom_ext (LinearMap.ext fun (g : S.MinimalComplexTerm m) => ?_)
    exact S.ψ_ρG m q g
  · intro q i j
    refine ModuleCat.hom_ext (LinearMap.ext fun (y : Y.X i) => ?_)
    show -S.s j i (S.ρ i q y) = S.ρ j q (-S.s j i y)
    rw [S.s_ρ, map_neg]
  · intro q i j
    simp [Setup.h₂]
  · intro m x
    rw [S.G_d]
    have hle : radicalSubmodule (S.ρG (m + 1)) ⊤ ≤ maximalIdeal A • ⊤ ⊔
        Submodule.span A (⋃ q : P, Set.range fun v : S.MinimalComplexTerm (m + 1) => S.ρG (m + 1) q v - v) := by
      refine sup_le_sup_left (iSup_le fun q => ?_) _
      rintro _ ⟨v, -, rfl⟩
      exact Submodule.subset_span (Set.mem_iUnion.2 ⟨q, v, rfl⟩)
    exact hle (S.dG_mem_radical m x)

end ArtinAllFieldsProofs.GroupRingMinimalModel
