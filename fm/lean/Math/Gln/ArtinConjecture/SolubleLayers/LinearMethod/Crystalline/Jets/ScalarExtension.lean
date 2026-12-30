import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Jets.Order
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Jets.Unipotent
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Coefficients.Rings
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.WeilGroup
noncomputable section
namespace ArtinSoluble.L.Crys.CrystallineJets
open Module TensorProduct
section
variable (k C : Type) {C' Q A A' : Type} [Field k] [Field C] [Field C'] [CommRing Q] [CommRing A] [CommRing A'] [Algebra k Q] [Algebra C A] [Algebra C' A']

def Bases (q : Q →+* A) : Prop := ∀ d (f : Basis (Fin d) k Q), ∃ g : Basis (Fin d) C A, ∀ k, q (f k) = g k

variable {k C}

theorem Bases.comp {q : Q →+* A} {q' : A →+* A'} (h' : Bases C C' q') (h : Bases k C q) : Bases k C' (q'.comp q) := fun d f =>
  (h d f).elim fun g e => (h' d g).imp fun _ e' i => (congrArg q' (e i)).trans (e' i)

theorem Bases.isBaseChange [Algebra k C] [Algebra k A] [IsScalarTower k C A] [Module.Finite k Q] {q : Q →ₐ[k] A} (h : Bases k C q.toRingHom) :
    IsBaseChange C q.toLinearMap := by
  have f := finBasis k Q
  obtain ⟨g, h⟩ := h _ f
  let e := (f.baseChange C).equiv g (.refl _)
  refine .of_equiv e (LinearMap.congr_fun (f.ext (f₁ := e.toLinearMap.restrictScalars k ∘ₗ TensorProduct.mk k C Q 1) fun i => .trans ?_ (h i).symm))
  exact (congrArg e (f.baseChange_apply C i).symm).trans (Basis.equiv_apply ..)

theorem injective_of_basis {W : Type} [CommRing W] [Algebra W Q] {v : W →+* C} (hv : Function.Injective v) {ι : Q →+* A}
    (h : ∀ x, ι (algebraMap W Q x) = algebraMap C A (v x)) (b : ∃ (d : ℕ) (e : Basis (Fin d) W Q) (f : Basis (Fin d) C A), ∀ k, ι (e k) = f k) :
    Function.Injective ι := (injective_iff_map_eq_zero _).2 fun x z => by
  obtain ⟨d, e, f, k⟩ := b
  rw [← e.sum_repr x] at z
  exact e.forall_coord_eq_zero_iff.1 fun i => (map_eq_zero_iff v hv).1 (Fintype.linearIndependent_iff.1 f.linearIndependent (fun i => v (e.repr x i))
    (by simpa only [map_sum, Algebra.smul_def, map_mul, h, k] using z) i)

theorem red_eq [IsLocalRing Q] [Module.Finite k Q] (a : Q →ₐ[k] k) (r : A →ₐ[C] C) (q : Q →+* A) {v : k → C}
    (h : ∀ x, q (algebraMap k Q x) = algebraMap C A (v x)) (x) : r (q x) = v (a x) := by
  simpa [h, sub_eq_zero] using ((nil_of a (x := x - algebraMap k Q (a x)) (by simp)).map q).map r

theorem exists_finite (F : Type) [Field F] [Algebra F k] [FiniteDimensional F k] [Module.Finite k Q] (v : F →+* A) (q : Q →+* A)
    (h : ∀ x, q (algebraMap k Q (algebraMap F k x)) = v x) : letI := v.toAlgebra; ∃ B : Subalgebra F A, Module.Finite F B ∧ ∀ x, q x ∈ B :=
  let _ := v.toAlgebra
  let _ := ((algebraMap k Q).comp (algebraMap F k)).toAlgebra
  have : IsScalarTower F k Q := .of_algebraMap_eq' rfl
  have : Module.Finite F Q := .trans k Q
  let f : Q →ₐ[F] A := ⟨q, h⟩
  ⟨f.range, .range f.toLinearMap, f.mem_range_self⟩
end

theorem exists_jet {k Q : Type} [Field k] [CommRing Q] [IsLocalRing Q] [Algebra k Q] [Module.Finite k Q] (a : Q →ₐ[k] k) (C : Type)
    [NontriviallyNormedField C] [CompleteSpace C] [IsUltrametricDist C] [Algebra k C] : ∃ (A : Type) (_ : NormedCommRing A) (_ : NormedAlgebra C A)
    (_ : Algebra Q A) (_ : A →ₐ[C] C), NormOneClass A ∧ IsUltrametricDist A ∧ Module.Finite C A ∧ CompleteSpace A ∧ IsLocalRing A ∧ Free Q A ∧
    Bases k C (algebraMap Q A) ∧ ∀ x, algebraMap Q A (algebraMap k Q x) = algebraMap C A (algebraMap k C x) := by
  obtain ⟨r, -, nil⟩ := exists_aug C a fun _ => nil_of a
  have := isLocal_of_nil r nil
  obtain ⟨A, _, _, h₁, h₂, ⟨e⟩⟩ := exists_norm (C ⊗[k] Q) C
  have fin := e.toLinearEquiv.finiteDimensional
  let i : Algebra Q A := (e.toRingEquiv.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom).toAlgebra
  exact ⟨A, _, _, i, r.comp e.symm.toAlgHom, h₁, h₂, fin, FiniteDimensional.complete C A, e.toRingEquiv.isLocalRing,
    .of_equiv (AlgEquiv.ofRingEquiv (R := Q) (f := (Algebra.TensorProduct.comm k Q C).toRingEquiv.trans e.toRingEquiv) fun _ => rfl).toLinearEquiv,
    fun d f => ⟨(f.baseChange C).map e.toLinearEquiv, fun i => congrArg e (f.baseChange_apply C i).symm⟩,
    fun x => (congrArg e (Algebra.TensorProduct.includeRight.commutes x)).trans (e.commutes (algebraMap k C x))⟩

theorem unr_mem {p : ℕ} [hp : Fact p.Prime] (O : Fam.Coef p) {u} (h : u ∈ Blk.Unr p) : algebraMap ℂ_[p] _ (algebraMap (PadicAlgCl p) ℂ_[p] u) ∈ O.WW := by
  refine O.mem_ultralimitRing.2 ⟨_, fun _ => ?_, .const _⟩
  induction h using Algebra.adjoin_induction with
  | add _ _ _ _ h k => rw [map_add]; exact add_mem h k
  | mul _ _ _ _ h k => rw [map_mul]; exact mul_mem h k
  | algebraMap t => exact Fam.Coef.Oc_le_Br ((O.mem_integersInComplexPadic _).2 ⟨algebraMap ℚ_[p] _ t, (norm_algebraMap' (PadicAlgCl p) t.1).trans_le t.2, rfl⟩)
  | mem x h =>
    obtain ⟨n, n0, e⟩ := h
    obtain rfl | ne := eq_or_ne x 0
    · rw [map_zero]; exact zero_mem _
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_one.2 (pow_pos hp.out.pos n)
    rw [hm, pow_succ, mul_eq_right₀ ne] at e
    exact Fam.Coef.Wr_le_unramifiedCompositumRing (subset_closure (Subring.subset_closure ⟨m, fun d => hp.out.not_dvd_one ((Nat.dvd_add_right d).1 (hm ▸ dvd_pow_self p n0.ne')),
      by rw [← map_pow, e, map_one]⟩))

end ArtinSoluble.L.Crys.CrystallineJets
