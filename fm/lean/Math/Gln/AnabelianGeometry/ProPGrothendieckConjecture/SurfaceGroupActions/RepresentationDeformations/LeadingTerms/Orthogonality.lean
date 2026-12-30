import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.LeadingTerms.MatrixSubalgebraGraph

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

theorem exists_J_mulVec_eq_mul_swap {F : Type} [Field F] {g : ℕ} (v : Fin g ⊕ Fin g → F) (k : Fin g ⊕ Fin g) :
    ∃ e : F, e ≠ 0 ∧ (J (Fin g) F *ᵥ v) k = e * v k.swap := by
  rcases k with k | k
  · exact ⟨-1, by simp, by simp [J_mulVec_inl]⟩
  · exact ⟨1, by simp, by simp [J_mulVec_inr]⟩

theorem eq_top_of_transvection_matrices_mem {F K : Type} [Field F] [Field K] [Algebra F K] {g : ℕ} (o : Fin g)
    (S : Subalgebra K (Matrix {i : Fin g ⊕ Fin g // i.elim id id ≠ o} {i : Fin g ⊕ Fin g // i.elim id id ≠ o} K))
    (h : ∀ v : Fin g ⊕ Fin g → F, (∀ i, v i ≠ 0 → i.elim id id ≠ o) → (of fun i k => algebraMap F K (tv v i.1 k.1)) ∈ S) : S = ⊤ := by
  have sw : ∀ i : Fin g ⊕ Fin g, i.swap.elim id id = i.elim id id := fun i => by cases i <;> rfl
  have un : ∀ i k (c : K), c ≠ 0 → single i k c ∈ S → ∀ d, single i k d ∈ S := fun i k c hc m d => by
    simpa [smul_single, hc] using S.smul_mem m (d / c)
  have a : ∀ i k : {i : Fin g ⊕ Fin g // i.elim id id ≠ o}, k.1.swap = i.1 → single i k (1 : K) ∈ S := fun i k e => by
    obtain ⟨c, hc, q⟩ := exists_J_mulVec_eq_mul_swap (Pi.single i.1 (1 : F)) k.1
    refine un i k (algebraMap F K c) (by simpa using hc) ?_ 1
    have m := h (Pi.single i.1 1) fun j hj => by
      obtain rfl : j = i.1 := by
        by_contra c
        exact hj (Pi.single_eq_of_ne c _)
      exact i.2
    convert m using 1
    refine Matrix.ext fun j l => ?_
    simp only [of_apply, tv, vecMulVec_apply]
    by_cases x : i = j
    · subst x
      by_cases y : k = l
      · subst y
        rw [q, e]; simp
      · obtain ⟨c', -, q'⟩ := exists_J_mulVec_eq_mul_swap (Pi.single i.1 (1 : F)) l.1
        rw [q', Pi.single_eq_of_ne (i' := l.1.swap) fun z => y (Subtype.ext (Sum.swap_leftInverse.injective (e.trans z.symm)))]
        simp [y]
    · rw [Pi.single_eq_of_ne (i' := j.1) fun z => x (Subtype.ext z.symm)]
      simp [x]
  have b : ∀ i, single i i (1 : K) ∈ S := fun i => by
    simpa using S.mul_mem (a i ⟨i.1.swap, (sw i.1).trans_ne i.2⟩ (Sum.swap_swap _)) (a ⟨i.1.swap, (sw i.1).trans_ne i.2⟩ i rfl)
  have c : ∀ i k d, single i k d ∈ S := fun i k => by
    have m := h (fun i => if i.elim id id = o then 0 else 1) fun j hj z => hj (if_pos z)
    have m' := S.mul_mem (S.mul_mem (b i) m) (b k)
    rw [single_mul_mul_single] at m'
    refine un i k _ ?_ m'
    obtain ⟨c, hc, q⟩ := exists_J_mulVec_eq_mul_swap (fun i : Fin g ⊕ Fin g => if i.elim id id = o then (0 : F) else 1) k.1
    simp only [of_apply, tv, vecMulVec_apply]
    rw [q, sw, if_neg i.2, if_neg k.2]
    simpa using hc
  refine eq_top_iff.mpr fun M _ => ?_
  rw [matrix_eq_sum_single M]
  exact sum_mem fun i _ => sum_mem fun k _ => c i k _

theorem transvection_mul_eq_zero_of_orthogonal {F : Type} [Field F] {g : ℕ} (u v : Fin g ⊕ Fin g → F) (h : spw u v = 0) : tv u * tv v = 0 := by
  apply matrix_eq_of_forall_mulVec_eq
  intro x
  rw [← mulVec_mulVec, infinitesimalTransvection_mulVec v x, mulVec_smul, infinitesimalTransvection_mulVec u v, h, zero_smul, smul_zero, zero_mulVec]

theorem noProjectiveDeformation_of_hypothesis (sp : HandleSymplecticLieAlgebra) : NoProjectiveDeformation := by
  intro p _ g o W σ A A₀ B L t hg on cl k0 l0 l1 b fl
  obtain ⟨o', ho⟩ : ∃ o' : Fin g, o' ≠ o := by
    have : Nontrivial (Fin g) := Fin.nontrivial_iff_two_le.mpr hg
    exact exists_ne o
  have : Nonempty {i : Fin g ⊕ Fin g // i.elim id id ≠ o} := ⟨⟨.inl o', ho⟩⟩
  have tm : ∀ v : Fin g ⊕ Fin g → ℚ_[p], IsSymplecticSupportedOnHandles (fun _ => True) (tv v) := fun v => ((sp ℚ_[p] g _).1 v).1 fun _ _ => trivial
  have key : ∀ Z, (∀ v : Fin g ⊕ Fin g → ℚ_[p], (∀ i, v i ≠ 0 → i.elim id id ≠ o) → ∃ w, σ w = tv v ∧ Z * A₀ w = A₀ w * Z) →
      ∃ s, Z = scalar _ s := by
    intro Z h
    let G := flatSectionValuePairs L B t ⊓ (Subalgebra.centralizer ℂ_[p] {Z}).comap (AlgHom.snd ℂ_[p] _ _)
    have s : G.map (AlgHom.fst ℂ_[p] _ _) = ⊤ := by
      refine eq_top_of_transvection_matrices_mem (F := ℚ_[p]) o _ fun v hv => ?_
      obtain ⟨w, e, c⟩ := h v hv
      obtain ⟨⟨s, f⟩, f'⟩ := fl w (e ▸ (((sp ℚ_[p] g (· ≠ o)).1 v).1 hv).2)
      obtain ⟨a, m⟩ := exists_add_scalar_mem_flatSectionValuePairs (t := t) (M := A₀ w) f fun i k => (f' i k).2
      refine ⟨_, ⟨m, ?_⟩, Matrix.ext fun i k => ?_⟩
      · rintro _ rfl
        change _ * (A₀ w + _) = (A₀ w + _) * _
        rw [mul_add, add_mul, c, (scalar_commute a (fun _ => Commute.all _ _) _).eq]
      · simpa [e] using (f' i k).1
    obtain ⟨s, e⟩ := mem_range_scalar_of_commute_single (M := Z) fun i k _ => by
      obtain ⟨P, m, e⟩ := exists_mem_subalgebra_snd_eq G (fun P m => flatSectionValuePairs_eq_zero_of_fst l0 l1 b m.1) s (single i k 1)
      exact e ▸ (m.2 Z rfl).symm
    exact ⟨s, e.symm⟩
  obtain ⟨w0, h0⟩ := on 0 (zero_mem _)
  let N : Submodule ℚ_[p] (Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℚ_[p]) :=
    { carrier := {M | ∃ w, σ w = M ∧ ∃ s, A₀ w = scalar _ s}
      add_mem' := by
        rintro _ _ ⟨w, rfl, s, e⟩ ⟨w', rfl, s', e'⟩
        obtain ⟨u, a, c⟩ := (cl w w' 1).1
        exact ⟨u, by rw [a, one_smul], s + s', by rw [c, e, e', one_smul, map_add]⟩
      zero_mem' := ⟨w0, h0, k0 w0 h0⟩
      smul_mem' := by
        rintro r _ ⟨w, rfl, s, e⟩
        obtain ⟨u, a, c⟩ := (cl w0 w r).1
        obtain ⟨s', e'⟩ := k0 w0 h0
        refine ⟨u, by rw [a, h0, zero_add], s' + r • s, ?_⟩
        rw [c, e, e', map_add, scalar_apply s, scalar_apply (r • s), ← diagonal_smul]
        rfl }
  let x : Fin g ⊕ Fin g → ℚ_[p] := Pi.single (.inl o) 1
  have all := (sp ℚ_[p] g fun _ => True).2.2.1 N ?_ (tv x) ?_ (tm x) ?_
  · obtain ⟨s, e⟩ := key (single ⟨.inl o', ho⟩ ⟨.inr o', ho⟩ 1) fun v _ => by
      obtain ⟨w, e, s, c⟩ := all _ (tm v)
      exact ⟨w, e, by rw [c, (scalar_commute s (fun _ => Commute.all _ _) _).eq]⟩
    have q := congrFun₂ e ⟨.inl o', ho⟩ ⟨.inr o', ho⟩
    rw [single_apply_same, scalar_apply, diagonal_apply, if_neg fun z => Sum.inl_ne_inr (congrArg Subtype.val z)] at q
    exact one_ne_zero q
  · rintro M m _ ⟨w, rfl, s, e⟩
    obtain ⟨w', rfl⟩ := on M m.1
    obtain ⟨u, a, c⟩ := (cl w' w 1).2
    exact ⟨u, a, 0, by rw [c, e, Ring.lie_def, (scalar_commute s (fun _ => Commute.all _ _) _).eq, sub_self, map_zero]⟩
  · obtain ⟨w, e⟩ := on _ (tm x).1
    refine ⟨w, e, key _ fun v hv => ?_⟩
    obtain ⟨w', e'⟩ := on _ (tm v).1
    obtain ⟨u, a, c⟩ := (cl w w' 1).2
    have z : spw v x = 0 := by
      have : v (.inr o) = 0 := by_contra fun y => hv _ y rfl
      simp [spw, x, J_mulVec_inl, this]
    rw [e, e', Ring.lie_def, transvection_mul_eq_zero_of_orthogonal v x z, transvection_mul_eq_zero_of_orthogonal x v (by rw [symplecticForm_antisymm, z, neg_zero]), sub_self] at a
    obtain ⟨s, q⟩ := k0 u a
    rw [c, Ring.lie_def] at q
    have r := congrArg trace q
    rw [trace_sub, trace_mul_comm, sub_self, scalar_apply, trace_diagonal, Finset.sum_const, nsmul_eq_mul] at r
    obtain rfl : s = 0 := (mul_eq_zero.mp r.symm).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    exact ⟨w', e', sub_eq_zero.mp (q.trans (map_zero _))⟩
  · intro z
    have := congrFun₂ z (.inl o) (.inr o)
    rw [tv, vecMulVec_apply, J_mulVec_inr] at this
    simp [x] at this
end ProPGrothendieck.SurfaceGroupOuterActions.A
