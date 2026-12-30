import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArithmeticRepresentations.Steps
open NumberField Filter RamanujanSelberg Matrix
open scoped Classical
noncomputable section
namespace GeneralLinearForms.Reciprocity.ArithmeticRepresentations₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Link GeneralLinearForms.Local
open GeneralLinearForms.LanglandsGroupStatements (pol)
open FiniteCoverTheory.Statement (GaloisGroup HasPolynomial)
open FiniteCoverTheory.Join (under)
open GaussianFoundations.Motives (Qbar GalQ InInertia)
open GaussianFoundations.SlidingFunctions GaussianFoundations.SlidingFunctions.Systems
variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime]

theorem s_integers (B : Base K ℓ) : St_integers K ℓ := by
  intro d A b r u h
  obtain ⟨C⟩ := Chart.nonempty K
  obtain ⟨j⟩ := SteinbergRankThree.Full.nonempty_ringEquiv ℓ
  have : CompactSpace C.H := C.g.toHomeomorph.compactSpace
  let ρ : C.H →* Matrix (Fin d) (Fin d) (PadicAlgCl ℓ) := (Units.coeHom _).comp (r.toMonoidHom.comp C.g.toMulEquiv.symm.toMonoidHom)
  have hρ σ : ρ (C.g σ) = (r σ).val := congrArg (fun x => (r x).val) (C.g.symm_apply_apply σ)
  obtain ⟨s, n, R, one, tr, sub⟩ := SteinbergRankThree.Full.exists_restriction ρ (Units.continuous_val.comp (r.continuous.comp C.g.symm.continuous)) (j : PadicAlgCl ℓ →+* ℂ)
  have c := (under C.e).symm.injective.tendsto_cofinite
  refine (GaussianFoundations.Fourth.basics.semisimplify C.k ℓ s R ?_ ⟨b, n * A, Back.densityOne ?_⟩).elim fun S ⟨_, hS⟩ => ?_
  rotate_right
  · refine ((B.dict C j).int d r).2 ⟨u, isChar_char _, fun x m => ⟨S.char (emb j), S.isSystem _, ?_⟩⟩
    convert sub m using 2
    funext σ
    rw [System.char, S.f_eq_char]
    refine congrArg (emb j) ?_
    unfold char
    split_ifs with m
    exacts [(hS _).1, rfl]
  · filter_upwards [c.eventually u] with 𝔭 ⟨P, u⟩ σ m
    obtain ⟨v, rfl⟩ := (under C.e).surjective 𝔭
    obtain ⟨σ, rfl⟩ := C.g.surjective σ
    rw [Equiv.symm_apply_apply] at u
    obtain ⟨𝔓, p, l, x⟩ := (C.ok v σ 1).2 (by simp only [pow_one]; exact m)
    refine one _ ?_
    rw [hρ, (u 𝔓 p l σ).1 (by simpa only [pow_one] using x), Units.val_one]
  · filter_upwards [c.eventually h] with 𝔭 i σ f
    obtain ⟨v, rfl⟩ := (under C.e).surjective 𝔭
    obtain ⟨σ, rfl⟩ := C.g.surjective σ
    rw [Equiv.symm_apply_apply] at i
    obtain ⟨a, t, l⟩ := i σ ((MotiveRepresentation.frob_iff C.ok v σ).2 f)
    refine ⟨n * a, by rw [tr _ a (by rw [hρ, t])]; push_cast; rfl, ?_⟩
    rw [Real.rpow_natCast, FiniteCoverTheory.Join.normOf_under, mul_assoc]
    push_cast
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left l n.cast_nonneg

namespace ExAux
theorem arithmetic {d : ℕ} {r : LAdicRep K ℓ d} : Integral r → Arithmetic r := fun ⟨u, h⟩ => ⟨u, 0, h⟩

theorem finite (B : Base K ℓ) (n : ℕ) (r : LAdicRep K ℓ n) (h : (Set.range r).Finite) : Arithmetic r := by
  obtain ⟨C⟩ := Chart.nonempty K
  obtain ⟨j⟩ := SteinbergRankThree.Full.nonempty_ringEquiv ℓ
  let s : C.H →ₜ* GL (Fin n) (PadicAlgCl ℓ) := r.comp (C.g.symm : _ →ₜ* GaloisGroup K)
  have hs σ : s (C.g σ) = r σ := congrArg r (C.g.symm_apply_apply σ)
  let H₀ : Subgroup GalQ := s.toMonoidHom.ker.map C.H.subtype
  have le : H₀ ≤ C.H := Subgroup.map_subtype_le _
  have : T2Space (Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) := inferInstanceAs (T2Space (Fin n → Fin n → PadicAlgCl ℓ))
  have : T1Space (GL (Fin n) (PadicAlgCl ℓ)) := t1Space_of_injective_of_continuous Units.val_injective Units.continuous_val
  have o : IsOpen (H₀ : Set GalQ) := C.k.fixingSubgroup_isOpen.isOpenMap_subtype_val _
    (FiniteCoverTheory.Join.isOpen_ker s (h.subset (by rintro _ ⟨σ, rfl⟩; exact ⟨_, rfl⟩)))
  have one σ (m : (C.g σ).1 ∈ H₀) : r σ = 1 := by
    obtain ⟨τ, t, e⟩ := m
    obtain rfl : τ = C.g σ := Subtype.ext e
    exact (hs σ).symm.trans t
  have c : IsChar C.H (C.ch j r) := isChar_char _
  have ker : H₀ ≤ kernel (C.ch j r) := fun τ m => mem_kernel.2 fun σ => by
    obtain ⟨τ', e⟩ := C.g.surjective ⟨τ, le m⟩
    obtain rfl : (C.g τ').1 = τ := congrArg Subtype.val e
    by_cases hσ : σ ∈ C.H
    · obtain ⟨σ', e⟩ := C.g.surjective ⟨σ, hσ⟩
      obtain rfl : (C.g σ').1 = σ := congrArg Subtype.val e
      rw [← Subgroup.coe_mul, ← map_mul, ((B.chart C j).val n r _).1, ((B.chart C j).val n r _).1, map_mul, one _ m, mul_one]
    · rw [c.eq_zero hσ, c.eq_zero fun x => hσ ((C.H.mul_mem_cancel_right (le m)).1 x)]
  refine arithmetic (((B.dict C j).int n r).2 ⟨((B.chart C j).unr n r).2 ?_, c, fun u m => ?_⟩)
  · filter_upwards [inertia_le_of_isOpen o] with p i pp σ m
    exact one σ (i pp (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure m)))
  · have := finiteIndex_of_isOpen o
    have irr := isIrr_of_mem m
    have e : unit H₀ * u = dim u • unit H₀ := by
      funext σ
      by_cases hσ : σ ∈ H₀
      · have := mem_kernel.1 (c.kernel_le_of_mem m (ker hσ)) 1
        rw [one_mul] at this
        simp [unit_of_mem hσ, irr.isChar.cast_dim, this]
      · simp [unit_of_notMem hσ]
    exact ⟨_, ((IsSystem.unit o).nsmul (dim u)).induce le, e ▸ irr.mem_induce_restrict le⟩
end ExAux

theorem s_examples (B : Base K ℓ) : Examples K ℓ := by
  refine ⟨fun E _ _ n A b t r h bd μ => ?_, ExAux.finite B⟩
  obtain ⟨C⟩ := Chart.nonempty K
  obtain ⟨j⟩ := SteinbergRankThree.Full.nonempty_ringEquiv ℓ
  let e := (Fintype.equivFin (E →+* PadicAlgCl ℓ)).symm
  obtain ⟨s, -, -, tr, po⟩ := s_sum K ℓ _ (fun _ => n) fun i => r (e i)
  have int : Integral s := by
    refine s_integers B _ (Fintype.card (E →+* ℂ) * A) b s ?_ ?_
    · filter_upwards [eventually_all.2 fun i => (h (e i)).1] with v u
      choose P hP using u
      exact ⟨_, po v P hP⟩
    · filter_upwards [eventually_all.2 fun i => (h (e i)).2, bd] with v u bd σ f
      obtain ⟨a, ha, l⟩ := SteinbergRankThree.Full.exists_trace (ℓ := ℓ) (t v).isIntegral_coe bd
      refine ⟨a, ?_, by push_cast; rwa [mul_assoc]⟩
      rw [tr, ← ha, Finset.sum_congr rfl fun i _ => u i σ f]
      convert e.sum_comp fun μ => μ (t v)
  have c (i) : IsChar C.H (C.ch j (r (e i))) := isChar_char _
  obtain ⟨-, cs, G⟩ := ((B.dict C j).int _ s).1 int
  have sum : C.ch j s = ∑ i, C.ch j (r (e i)) := by
    funext σ
    by_cases hσ : σ ∈ C.H
    · obtain ⟨σ', e⟩ := C.g.surjective ⟨σ, hσ⟩
      obtain rfl : (C.g σ').1 = σ := congrArg Subtype.val e
      simp only [Finset.sum_apply, ((B.chart C j).val _ _ _).1, tr, map_sum]
    · rw [cs.eq_zero hσ, (IsChar.sum fun i _ => c i).eq_zero hσ]
  obtain ⟨i, rfl⟩ := e.surjective μ
  refine ExAux.arithmetic (((B.dict C j).int _ _).2 ⟨(h _).1, c i, fun u m => G u ?_⟩)
  rw [sum, pieces_sum fun i _ => c i]
  exact Multiset.mem_sum.2 ⟨i, Finset.mem_univ _, m⟩

end GeneralLinearForms.Reciprocity.ArithmeticRepresentations₂
