import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
import Gln.ArtinConjecture.SolubleLayers.Algebra.Measures.TorusCoordinates
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.GeneralPosition
namespace ArtinSoluble.Transversal
open Iwasawa
variable {p : ℕ} [Fact p.Prime] (k : Type) [Field k] [CharP k p] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]

include p in
theorem of_eq_one {a : G} (h : of k a = 1) : a = 1 := by
  by_contra ha
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := a)) (Ne.symm ha)
  have := congrArg (proj U.toOpenSubgroup) h
  rw [proj_of, map_one, MonoidAlgebra.one_def] at this
  exact hU ((QuotientGroup.eq_one_iff a).1 (MonoidAlgebra.single_left_injective one_ne_zero this)) rfl

section
variable {m : ℕ} (e : G ≃ₜ* Multiplicative (Fin m → ℤ_[p]))

noncomputable def subtorusIdeal (N : Submodule ℤ_[p] (Fin m → ℤ_[p])) : Ideal (Iwasawa k G) := augIdeal k {g | (e g).toAdd ∈ sat N}

theorem subtorusIdeal_isPrime_and_mem_sat (N : Submodule ℤ_[p] (Fin m → ℤ_[p])) : (subtorusIdeal k e N).IsPrime ∧ ∀ g, of k g - 1 ∈ subtorusIdeal k e N → (e g).toAdd ∈ sat N := by
  obtain ⟨r, ℓ, hℓ⟩ : ∃ (r : ℕ) (ℓ : (Fin m → ℤ_[p]) →ₗ[ℤ_[p]] Fin r → ℤ_[p]), ∀ a, ℓ a = 0 ↔ a ∈ sat N := by
    let T := Submodule.torsion ℤ_[p] ((Fin m → ℤ_[p]) ⧸ N)
    refine ⟨_, (Module.finBasis ℤ_[p] (_ ⧸ T)).equivFun.toLinearMap ∘ₗ T.mkQ ∘ₗ N.mkQ, fun a => ?_⟩
    exact (Module.finBasis ℤ_[p] (_ ⧸ T)).equivFun.map_eq_zero_iff.trans (Submodule.Quotient.mk_eq_zero T)
  let φ : G →ₜ* Multiplicative (Fin r → ℤ_[p]) :=
    ⟨.mk' (fun g => .ofAdd (ℓ (e g).toAdd)) (by simp), ℓ.continuous_on_pi.comp e.continuous⟩
  have h : subtorusIdeal k e N = RingHom.ker (push k φ) := by
    rw [ker_push, subtorusIdeal]; exact congrArg (augIdeal k) (Set.ext fun g => (hℓ (e g).toAdd).symm)
  rw [h]
  exact ⟨RingHom.ker_isPrime _, fun g hg => (hℓ _).1 (of_eq_one k (a := φ g) (by simpa [sub_eq_zero] using hg))⟩

theorem le_height_ideal_of_linearIndependent {n : ℕ} (v : Fin n → Fin m → ℤ_[p]) (hv : LinearIndependent ℤ_[p] v) :
    n ≤ (subtorusIdeal k e (Submodule.span _ (Set.range v))).height := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := fun N => (subtorusIdeal_isPrime_and_mem_sat k e N).1
    have hle : Submodule.span ℤ_[p] (Set.range (v ∘ Fin.succ)) ≤ Submodule.span _ (Set.range v) :=
      Submodule.span_mono (Set.range_comp_subset_range _ _)
    have hlt : subtorusIdeal k e (Submodule.span _ (Set.range (v ∘ Fin.succ))) < subtorusIdeal k e (Submodule.span _ (Set.range v)) := by
      refine lt_of_le_not_ge (Ideal.span_mono (Set.image_mono fun g hg => mem_sat.2 ((mem_sat.1 hg).imp fun _ h => ⟨h.1, hle h.2⟩))) fun h => ?_
      have := (subtorusIdeal_isPrime_and_mem_sat k e _).2 (e.symm (.ofAdd (v 0))) (h (Ideal.subset_span ⟨_, le_sat _ (Submodule.subset_span (by simp)), rfl⟩))
      obtain ⟨r, hr, h⟩ := mem_sat.1 this
      rw [e.apply_symm_apply] at h
      refine hr (hv.eq_zero_of_smul_mem_span 0 r (Submodule.span_mono ?_ h))
      rintro _ ⟨i, rfl⟩; exact ⟨i.succ, by simp, rfl⟩
    refine le_trans ?_ (Ideal.height_add_one_le_of_lt_of_isPrime hlt)
    push_cast; gcongr; exact ih _ (hv.comp _ (Fin.succ_injective _))
end

variable (p) in
def RankGE (n : ℕ) (H : Subgroup G) : Prop :=
  ∃ (g : Fin n → G) (a : Fin n → G →ₜ* Multiplicative ℤ_[p]), (∀ i, g i ∈ H) ∧ ∀ i j, a i (g j) = 1 ↔ i ≠ j

theorem exists_cover [IsMulTorsionFree G] {ι : Type} [Finite ι] (H : ι → Subgroup G) {n : ℕ} (h : ∀ t, RankGE p n (H t)) :
    ∃ a : Fin n → ι → G, (∀ i t, a i t ∈ H t) ∧ (∀ i t, a i t ≠ 1) ∧ ∀ (P : Ideal (Iwasawa k G)) (N : Subgroup G), IsClosed (N : Set G) →
      (∀ g (m : ℕ), m ≠ 0 → g ^ m ∈ N → g ∈ N) → (∀ g ∈ N, of k g - 1 ∈ P) → (∀ i, ∃ t, a i t ∈ N) → n ≤ P.height := by
  obtain ⟨m, ⟨e⟩⟩ := IsFiniteZpModule.exists_basis (p := p) G
  let E : (Fin m → ℤ_[p]) → G := fun v => e.symm (.ofAdd v)
  have hE : Continuous E := e.symm.continuous
  let sub (N : Subgroup G) : AddSubgroup (Fin m → ℤ_[p]) := (N.comap e.symm.toMonoidHom).toAddSubgroup'
  have hsub N v : v ∈ sub N ↔ E v ∈ N := .rfl
  obtain ⟨a, ha, hi⟩ := exists_general (R := ℤ_[p]) (fun t => sub (H t)) n fun t => by
    obtain ⟨g, a, hg, ha⟩ := h t
    refine ⟨fun i => (e (g i)).toAdd, fun i => by simpa [hsub, E] using hg i, Fintype.linearIndependent_iff.2 fun c hc i => ?_⟩
    let f : (Fin m → ℤ_[p]) →+ ℤ_[p] := .mk' (fun v => (a i (E v)).toAdd) (by simp [E])
    have hf : Continuous f := (a i).continuous.comp hE
    have hl (c : ℤ_[p]) v : f (c • v) = c * f v :=
      PadicInt.denseRange_natCast.induction_on c (isClosed_eq (by fun_prop) (by fun_prop))
        fun n => by rw [Nat.cast_smul_eq_nsmul, map_nsmul, nsmul_eq_mul]
    have h0 j : f (e (g j)).toAdd = 0 ↔ i ≠ j := by simpa [f, E] using ha i j
    have := congrArg f hc
    rw [map_sum, Fintype.sum_eq_single i fun j hj => by rw [hl, (h0 j).2 hj.symm, mul_zero]] at this
    simpa [hl, h0] using this
  refine ⟨fun i t => E (a i t), ha, fun i t => by simpa [E] using (hi fun _ => t).ne_zero i, fun P N hc hs hP ht => ?_⟩
  choose t ht using ht
  refine (le_height_ideal_of_linearIndependent k e _ (hi t)).trans (Ideal.height_mono (Ideal.span_le.2 ?_))
  rintro _ ⟨g, hg, rfl⟩
  let N' : Submodule ℤ_[p] (Fin m → ℤ_[p]) :=
    { sub N with smul_mem' := fun c _ => TorusCoord.smul_mem_of_isClosed (sub N) (hc.preimage hE) c }
  obtain ⟨r, hr, h⟩ := mem_sat.1 hg
  replace h : r • (e g).toAdd ∈ N' := (Submodule.span_le (p := N')).2 (Set.range_subset_iff.2 ht) h
  rw [PadicInt.unitCoeff_spec hr, mul_smul, N'.smul_mem_iff_of_isUnit (Units.isUnit _), ← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at h
  refine hP g (hs g _ (pow_ne_zero r.valuation (Fact.out : p.Prime).ne_zero) ?_)
  simpa only [E, ofAdd_nsmul, map_pow, ofAdd_toAdd, e.symm_apply_apply] using (hsub N _).1 h
end ArtinSoluble.Transversal
