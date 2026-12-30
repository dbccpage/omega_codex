import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.ParabolicInduction.HeckeOperatorLiftsKey

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Classical TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection.MackeyLc
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open TensorProduct (mapIncl)
open LinearMap (trace)
open Module (finrank)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {n m m' : ℕ} {e : Level v} {L : Pairs.Place v} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {par : Map v t}
theorem geometric {h : m + m' = n} {π : Irr v n} {τ τ' ℓ} (j : π.IsJacquet h τ τ' ℓ) (h0 : ℓ ≠ 0) {k c y} (hk : k ≤ n) (a : π.Eigenvector L k c e y) :
    ∃ i j c₁ c₂, i + j = k ∧ c = c₁ * c₂ ∧ τ.Exponent L i c₁ ∧ τ'.Exponent L j c₂ ∧ (k = m → ℓ y = 0 → 0 < j) := by
  obtain ⟨⟨I, l, b⟩, A⟩ := s_induced L n m m' h τ τ'
  obtain ⟨f, d⟩ := (A I l b).frobenius π.toAdm ℓ j
  obtain ⟨g, hg⟩ := π.exists_apply_ne h0 a.2.1
  exact d y ▸ s_geometric L n m m' h I τ τ' l k c e (f y) b hk
    (a.map f.toLinearMap (f.isIntertwining _ _) fun z => hg (by rw [← d, f.isIntertwining, show f y = 0 from z, map_zero, map_zero]))
theorem cusp_exponent {ρ : Irr v n} (a : ρ.Supercuspidal) {k c} (b : ρ.Exponent L k c) : k = 0 ∧ c = 1 ∨ k = n ∧ c = ρ.central L.ϖ := by
  obtain rfl | h := k.eq_zero_or_pos
  · exact .inl ⟨rfl, (JacquetExponents.exponent_zero ρ).1 b⟩
  obtain rfl | h' := b.1.eq_or_lt
  · exact .inr ⟨rfl, (JacquetExponents.exponent_top ρ).1 b⟩
  exact (((s_decay L).supercuspidal n ρ).1 a k c h h' b).elim
theorem cusp_tempered {ρ : Irr v n} (a : ρ.Supercuspidal) (b : ‖ρ.central L.ϖ‖ = 1) : ρ.Tempered := ((s_decay L).tempered n ρ).2 fun k c h => by
  have : order v c = 0 := by obtain ⟨-, rfl⟩ | ⟨-, rfl⟩ := cusp_exponent a h <;> simp [order, b]
  simp [this]

variable {ι : Type} {ρ : ι → Σ d, Irr v d} (J : St_induce v) (T : St_theta par) (P : IsBijection par) (hρ : ∀ i, (ρ i).2.Supercuspidal) (ht : ∀ i, (ρ i).2.Tempered)
include J hρ
omit [AdeleTopologyProperties K] in
theorem exists_prod (A : Finset ι) (pos : 0 < n) (h : ∑ i ∈ A, (ρ i).1 = n) : ∃ Q : Adm v n, Q.Product (A.val.map ρ) := (J.product _ n).2
  ⟨fun a => by rw [Multiset.map_eq_zero, Finset.val_eq_zero] at a; subst a; simp at h; omega, Multiset.forall_mem_map_iff.2 fun i _ => hρ i, by rw [Multiset.map_map]; exact h⟩
include T ht
omit [AdeleTopologyProperties K] in
theorem exists_unit (A : Finset ι) (pos : 0 < n) (h : ∑ i ∈ A, (ρ i).1 = n) : ∃ π : Irr v n, π.toAdm.Product (A.val.map ρ) ∧ π.Tempered ∧ par π = ∑ i ∈ A, par (ρ i).2 := by
  obtain ⟨Q, a⟩ := exists_prod J hρ A pos h
  obtain ⟨π, rfl, b, c⟩ := T.unitary n Q _ a (Multiset.forall_mem_map_iff.2 fun i _ => ht i)
  exact ⟨π, a, b, by rw [c, Multiset.map_map]; rfl⟩
include P
theorem exponents (A : Finset ι) : ∀ {n} (π : Irr v n), ∑ i ∈ A, (ρ i).1 = n → par π = ∑ i ∈ A, par (ρ i).2 → ∀ {k c}, π.Exponent L k c →
    ∃ B ⊆ A, ∑ i ∈ B, (ρ i).1 = k ∧ c = ∏ i ∈ B, (ρ i).2.central L.ϖ := by
  induction A using Finset.induction_on with
  | empty => exact fun π a => (π.pos.ne a).elim
  | insert i A hi ih =>
    intro n π a b k c d
    rw [Finset.sum_insert hi] at a b
    obtain rfl | ⟨j, hj⟩ := A.eq_empty_or_nonempty
    · rw [Finset.sum_empty, add_zero] at a b
      subst a
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := cusp_exponent (hρ i) (((P.injective _ _).1 b).exponent.1 d)
      exacts [⟨∅, by simp⟩, ⟨{i}, by simp⟩]
    obtain ⟨τ, -, f, g⟩ := exists_unit J T hρ ht A (Finset.sum_pos (fun i _ => (ρ i).2.pos) ⟨j, hj⟩) rfl
    obtain ⟨ℓ, h0, jq⟩ := (P.sum a π _ τ (ht i) f).2 (g ▸ b)
    obtain ⟨hk, e, y, hy⟩ := d
    obtain ⟨k₁, k₂, c₁, c₂, rfl, rfl, s₁, s₂, -⟩ := geometric jq h0 hk hy
    obtain ⟨B, hB, rfl, rfl⟩ := ih τ rfl g s₂
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := cusp_exponent (hρ i) s₁
    · exact ⟨B, hB.trans (Finset.subset_insert _ _), (zero_add _).symm, one_mul _⟩
    · exact ⟨insert i B, Finset.insert_subset_insert _ hB, Finset.sum_insert fun c => hi (hB c), (Finset.prod_insert (f := fun i => (ρ i).2.central L.ϖ) fun c => hi (hB c)).symm⟩
theorem central {A : Finset ι} (π : Irr v n) (a : ∑ i ∈ A, (ρ i).1 = n) (b : par π = ∑ i ∈ A, par (ρ i).2) : π.central L.ϖ = ∏ i ∈ A, (ρ i).2.central L.ϖ := by
  obtain ⟨B, hB, c, d⟩ := exponents J T P hρ ht A π a b ((JacquetExponents.exponent_top (L := L) π).2 rfl)
  rwa [hB.antisymm fun i hi => by_contra fun k => (Finset.sum_lt_sum_of_subset hB hi k (ρ i).2.pos fun _ _ _ => Nat.zero_le _).ne (c.trans a.symm)] at d
theorem formula [Fintype ι] [DecidableEq ι] (h : m + m' = n) (hn : ∑ i, (ρ i).1 = n) (inj : Function.Injective fun A : Finset ι => ∏ i ∈ A, (ρ i).2.central L.ϖ) (π : Irr v n) (hπ : par π = ∑ i, par (ρ i).2)
    (τ : {A : Finset ι // ∑ i ∈ A, (ρ i).1 = m} → Irr v m) (τ' : {A : Finset ι // ∑ i ∈ A, (ρ i).1 = m} → Irr v m') (hτ : ∀ A, (τ A).Tempered ∧ par (τ A) = ∑ i ∈ A.1, par (ρ i).2)
    (hτ' : ∀ A, (τ' A).Tempered ∧ par (τ' A) = ∑ i ∈ A.1ᶜ, par (ρ i).2) {B X₁ X₂ d} (hd : finrank ℂ (π.fixed e) = d) (l : Lift h (B * Top n e L m ^ d) X₁ X₂) :
    trace ℂ _ ((B * Top n e L m ^ d) π.toAdm) = ∑ A, trace ℂ _ (X₁ (τ A).toAdm) * trace ℂ _ (X₂ (τ' A).toAdm) := by
  subst hd
  choose ℓ h0 jq using fun A => (P.sum h π _ _ (hτ A).1 (hτ' A).1).2 (by rw [hπ, (hτ A).2, (hτ' A).2, Finset.sum_add_sum_compl])
  choose ℓ' r onto using fun A => exists_res e L (jq A) (h0 A)
  have c A := central (L := L) J T P hρ ht (τ A) A.2 (hτ A).2
  simp only [← LinearMap.trace_tensorProduct']
  refine trace_sum ℓ' onto (Top n e L m π.toAdm) (B π.toAdm) (fun A => (τ A).central L.ϖ) (fun A A' a => Subtype.ext (inj ((c A).symm.trans (a.trans (c A'))))) (fun A => (r A).top)
    (fun x μ a b k => by_contra fun x0 => ?_) _ fun A => l _ _ _ _ _ (r A)
  have E : π.Eigenvector L m μ e x := ⟨a, fun z => x0 (Subtype.ext z), (π.coe_heckeOnFixed e L m x).symm.trans (congrArg Subtype.val b)⟩
  obtain ⟨A, -, hA, rfl⟩ := exponents J T P hρ ht Finset.univ π hn hπ ⟨by omega, e, _, E⟩
  obtain ⟨k₁, k₂, c₁, c₂, -, s, s₁, s₂, u⟩ := geometric (jq ⟨A, hA⟩) (h0 _) (by omega) E
  obtain ⟨B₁, b₁, -, rfl⟩ := exponents J T P hρ ht A _ hA (hτ ⟨A, hA⟩).2 s₁
  obtain ⟨B₂, b₂, rfl, rfl⟩ := exponents J T P hρ ht Aᶜ _ (by have := Finset.sum_add_sum_compl A fun i => (ρ i).1; omega) (hτ' ⟨A, hA⟩).2 s₂
  rw [← Finset.prod_union (disjoint_compl_right.mono b₁ b₂)] at s
  obtain ⟨i, hi⟩ := Finset.nonempty_of_sum_ne_zero (u rfl (by rw [← (r _).2, k, map_zero])).ne'
  exact Finset.mem_compl.1 (b₂ hi) ((inj s).symm ▸ Finset.mem_union_right _ hi)

end GeneralLinearForms.LocalBijection.MackeyLc
