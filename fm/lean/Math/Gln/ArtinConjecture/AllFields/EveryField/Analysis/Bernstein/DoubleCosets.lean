import Gln.ArtinConjecture.AllFields.EveryField.Analysis.IwahoriHecke.Action
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.An.Bern
open ArtinSoluble ArtinSoluble.L IwahoriModuleEnd
variable {p N q : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {x y k : GL (Fin N) K}
  {ι : Type} [Fintype ι] {r : ι → GL (Fin N) K}

theorem cv (h : x ∈ iwahoriSubgroup₈ K N) (e : x = y := by group) : y ∈ iwahoriSubgroup₈ K N := e ▸ h

def dl (g : GL (Fin N) K) : GL (Fin N) K ⧸ iwahoriSubgroup₈ K N →₀ ℤ := .single g 1

theorem cosetDelta_mul_iwahori (h : k ∈ iwahoriSubgroup₈ K N) (g) : dl (g * k) = dl g := by rw [dl, QuotientGroup.mk_mul_of_mem _ h]; rfl

open Classical in
theorem cosetDelta_apply₂ (g h : GL (Fin N) K) : dl g h = if h⁻¹ * g ∈ iwahoriSubgroup₈ K N then 1 else 0 := by
  rw [dl, Finsupp.single_apply]; exact if_congr (eq_comm.trans QuotientGroup.eq) rfl rfl

theorem ext_cosetDelta {a b : IwahoriModuleEnd K N} (h : ∀ g, a (dl g) = b (dl g)) : a = b :=
  Finsupp.lhom_ext' fun c => LinearMap.ext_ring (QuotientGroup.induction_on c h)

def Reps (x : GL (Fin N) K) (r : ι → GL (Fin N) K) : Prop := (∀ i, r i ∈ iwahoriSubgroup₈ K N) ∧ ∀ k ∈ iwahoriSubgroup₈ K N, ∃! i, x * k * (x * r i)⁻¹ ∈ iwahoriSubgroup₈ K N

open Classical in
theorem T_val (x g h : GL (Fin N) K) : T x (dl g) h = if ∃ k ∈ iwahoriSubgroup₈ K N, h⁻¹ * (g * (x * k)⁻¹) ∈ iwahoriSubgroup₈ K N then 1 else 0 := by
  have fin : (MulAction.orbit (iwahoriSubgroup₈ K N) ((x⁻¹ : GL (Fin N) K) : GL (Fin N) K ⧸ iwahoriSubgroup₈ K N)).Finite := by
    obtain ⟨n, r, hr⟩ := exists_reps x
    refine (Set.finite_range fun i => QuotientGroup.mk (x * r i)⁻¹).subset ?_
    rintro _ ⟨⟨k, hk⟩, rfl⟩
    obtain ⟨i, hi, -⟩ := hr _ (inv_mem hk)
    exact ⟨i, (QuotientGroup.eq (b := k * x⁻¹)).2 (cv (inv_mem hi))⟩
  obtain ⟨⟨u, hu⟩, e⟩ := QuotientGroup.mk_out_eq_mul (iwahoriSubgroup₈ K N) g
  rw [T, dl, Finsupp.linearCombination_single, one_smul, finsum_mem_eq_finite_toFinset_sum _ fin, Finset.sum_apply', e]
  simp only [Finsupp.single_apply, smul_eq_iff_eq_inv_smul, Finset.sum_ite_eq', Set.Finite.mem_toFinset]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨⟨k, hk⟩, e⟩
    exact ⟨_, inv_mem (mul_mem hu hk), cv ((QuotientGroup.eq (a := (g * u)⁻¹ * h) (b := k * x⁻¹)).1 e.symm)⟩
  · rintro ⟨k, hk, e⟩
    exact ⟨⟨_, inv_mem (mul_mem hk hu)⟩, (QuotientGroup.eq (b := (g * u)⁻¹ * h) (a := (k * u)⁻¹ * x⁻¹)).2 (cv (inv_mem e))⟩

theorem Reps.heckeOperator_cosetDelta (hr : Reps x r) (g) : T x (dl g) = ∑ i, dl (g * (x * r i)⁻¹) := by
  ext c
  induction c using QuotientGroup.induction_on with | H h => ?_
  rw [T_val, Finset.sum_apply']
  split_ifs with H <;> simp only [cosetDelta_apply₂]
  · obtain ⟨k, hk, e⟩ := H
    obtain ⟨i, hi, u⟩ := hr.2 k hk
    rw [Fintype.sum_eq_single i, if_pos]
    · exact cv (mul_mem e hi)
    · exact fun j n => if_neg fun m => n (u j (cv (mul_mem (inv_mem e) m)))
  · exact (Finset.sum_eq_zero fun i _ => if_neg fun m => H ⟨_, hr.1 i, m⟩).symm

theorem T_unit : T (1 : GL (Fin N) K) = 1 := ext_cosetDelta fun g => by
  rw [Reps.heckeOperator_cosetDelta (r := fun _ : Unit => 1) (by simp [Reps])]; simp

theorem T_prod (h1 : ∀ k ∈ iwahoriSubgroup₈ K N, ∃ c ∈ iwahoriSubgroup₈ K N, y⁻¹ * c * y ∈ iwahoriSubgroup₈ K N ∧ x * (k * c⁻¹) * x⁻¹ ∈ iwahoriSubgroup₈ K N)
    (h2 : ∀ g, x * g * x⁻¹ ∈ iwahoriSubgroup₈ K N → y⁻¹ * g * y ∈ iwahoriSubgroup₈ K N → g ∈ iwahoriSubgroup₈ K N) : T x * T y = T (x * y) := by
  obtain ⟨n, s, hs⟩ := exists_reps x
  obtain ⟨m, t, ht⟩ := exists_reps y
  choose r r1 r2 r3 using fun i => h1 _ (s i).2
  have hr : Reps x r := ⟨r1, fun k hk => by
    obtain ⟨i, hi, u⟩ := hs k hk
    exact ⟨i, cv (mul_mem hi (r3 i)), fun j hj => u j (cv (mul_mem hj (inv_mem (r3 j))))⟩⟩
  have : Reps (x * y) fun i : Fin m × Fin n => y⁻¹ * r i.2 * y * t i.1 := by
    refine ⟨fun i => mul_mem (r2 _) (t _).2, fun k hk => ?_⟩
    obtain ⟨j, hj, u⟩ := ht k hk
    obtain ⟨i, hi, v⟩ := hr.2 _ hj
    refine ⟨(j, i), cv hi, ?_⟩
    rintro ⟨j', i'⟩ H
    have := h2 (y * k * (y * t j')⁻¹ * (r i')⁻¹) (cv H) (cv (mul_mem hk (inv_mem (mul_mem (r2 i') (t j').2))))
    obtain rfl := u j' (cv (mul_mem this (r1 i')))
    rw [v i' (cv H)]
  refine ext_cosetDelta fun g => ?_
  rw [this.heckeOperator_cosetDelta, Module.End.mul_apply, Reps.heckeOperator_cosetDelta (r := fun j => (t j).1) ⟨fun j => (t j).2, ht⟩, map_sum, Fintype.sum_prod_type]
  simp only [hr.heckeOperator_cosetDelta]
  congr! 3; group

theorem T_quad {r : Fin q → GL (Fin N) K} (hr : Reps x r) (hx : x⁻¹ = x) (n : x ∉ iwahoriSubgroup₈ K N)
    (H : ∀ k ∈ iwahoriSubgroup₈ K N, x * k * x⁻¹ ∈ iwahoriSubgroup₈ K N ∨ ∃ l ∈ iwahoriSubgroup₈ K N, x * l * (x * k * x⁻¹) ∈ iwahoriSubgroup₈ K N) : (T x + 1) * T x = q • (T x + 1) := by
  classical
  let D (g : GL (Fin N) K) := (∃ k ∈ iwahoriSubgroup₈ K N, g * (x * k)⁻¹ ∈ iwahoriSubgroup₈ K N) ∨ g ∈ iwahoriSubgroup₈ K N
  have val (g h : GL (Fin N) K) : (T x + 1) (dl g) h = if D (h⁻¹ * g) then 1 else 0 := by
    rw [LinearMap.add_apply, Finsupp.add_apply, T_val, Module.End.one_apply, cosetDelta_apply₂]
    by_cases m : h⁻¹ * g ∈ iwahoriSubgroup₈ K N
    · rw [if_neg, if_pos m, if_pos (Or.inr m), zero_add]
      exact fun ⟨k, hk, e⟩ => n (cv (mul_mem (mul_mem (inv_mem e) m) (inv_mem hk)))
    · simp only [D, m, mul_assoc, or_false, if_false, add_zero]
  have xx : x⁻¹ * x⁻¹ = 1 := by nth_rw 1 [hx, mul_inv_cancel]
  have st (g) : D g → D (g * x⁻¹) := by
    rintro (⟨k, hk, e⟩ | e)
    · obtain m | ⟨l, hl, m⟩ := H _ (inv_mem hk)
      · exact .inr (cv (mul_mem e (inv_mem m)))
      · exact .inl ⟨l, hl, cv (mul_mem e (inv_mem m))⟩
    · exact .inl ⟨1, one_mem _, by rwa [mul_one, mul_assoc, xx, mul_one]⟩
  have inv (g) : (T x + 1) (dl (g * x⁻¹)) = (T x + 1) (dl g) := by
    ext c
    induction c using QuotientGroup.induction_on with | H h => ?_
    rw [val, val, ← mul_assoc]
    exact if_congr ⟨fun d => by simpa only [mul_assoc, xx, mul_one] using st _ d, st _⟩ rfl rfl
  refine ext_cosetDelta fun g => ?_
  simp only [Module.End.mul_apply, hr.heckeOperator_cosetDelta, map_sum, mul_inv_rev, ← mul_assoc, inv, cosetDelta_mul_iwahori (inv_mem (hr.1 _)), Fin.sum_const, LinearMap.smul_apply]

end ArtinAllFields.EF.An.Bern
