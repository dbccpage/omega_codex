import Gln.AnabelianGeometry.Foundations.PadicGroups.CentralElement.OperatorLieAlgebra
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
namespace PadicSections.G.FunctionFieldLanglands
variable {k B : Type} [Field k] [Ring B] [Algebra k B] [FiniteDimensional k B]

def ConjAlgHom (k : Type) [Field k] [Algebra k B] {G : Type} [Group G] (π : G →* B) (g : G) :
    B →ₐ[k] B where
  toFun x := π g * x * π g⁻¹
  map_one' := by simp [← map_mul]
  map_mul' x y := by
    simp only [mul_assoc]
    rw [← mul_assoc (π g⁻¹), ← map_mul, inv_mul_cancel, map_one, one_mul]
  map_zero' := by simp
  map_add' x y := by simp [mul_add, add_mul]
  commutes' c := by
    rw [← Algebra.commutes, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

variable {G : Type} [Group G] (π : G →* B)

omit [FiniteDimensional k B] in
theorem conjAlgHom_conjAlgHom (g h : G) (x : B) :
    ConjAlgHom k π g (ConjAlgHom k π h x) = ConjAlgHom k π (g * h) x := by
  show π g * (π h * x * π h⁻¹) * π g⁻¹ = π (g * h) * x * π (g * h)⁻¹
  simp only [mul_inv_rev, map_mul, mul_assoc]

omit [FiniteDimensional k B] in
theorem conjAlgHom_one (x : B) : ConjAlgHom k π 1 x = x := by
  show π 1 * x * π 1⁻¹ = x
  simp

omit [FiniteDimensional k B] in
theorem leftMulTrace_conjAlgHom_mul (g : G) (x y : B) :
    LeftMulTrace k B (ConjAlgHom k π g x * y) = LeftMulTrace k B (x * ConjAlgHom k π g⁻¹ y) := by
  show LeftMulTrace k B (π g * x * π g⁻¹ * y) = LeftMulTrace k B (x * (π g⁻¹ * y * π g⁻¹⁻¹))
  rw [mul_assoc, mul_assoc, leftMulTrace_comm, inv_inv]
  simp only [mul_assoc]

theorem eq_zero_of_isNilpotent_of_conj_stable (hP : ∀ b, (∀ g, b * π g * b = 0) → b = 0) (S : Submodule k B)
    (h : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x) (hs : ∀ g, ∀ x ∈ S, ConjAlgHom k π g x ∈ S) :
    ∀ x ∈ S, IsNilpotent x → x = 0 := by
  let T : Submodule k B :=
    { carrier := {x | x ∈ S ∧ IsNilpotent x}
      add_mem' := fun ha hb => ⟨S.add_mem ha.1 hb.1,
        Commute.isNilpotent_add (h _ ha.1 _ hb.1) ha.2 hb.2⟩
      zero_mem' := ⟨S.zero_mem, IsNilpotent.zero⟩
      smul_mem' := fun c a ha => ⟨S.smul_mem c ha.1, ha.2.smul c⟩ }
  intro x hx hn
  refine engel_eq_zero_of_isNilpotent π hP T (fun a ha b hb => ?_)
    (fun g a ha => ⟨hs g a ha.1, ha.2.map (ConjAlgHom k π g)⟩) (fun a ha => ha.2) x ⟨hx, hn⟩
  rw [h a ha.1 b hb.1, sub_self]
  exact T.zero_mem

open scoped IsMulCommutative in
theorem finite_range_conjAlgHom (hP : ∀ b, (∀ g, b * π g * b = 0) → b = 0) (S : Submodule k B)
    (h : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x) (hs : ∀ g, ∀ x ∈ S, ConjAlgHom k π g x ∈ S)
    (Y : B) (hY : Y ∈ S) : (Set.range fun g => ConjAlgHom k π g Y).Finite := by
  let C := Algebra.adjoin k (S : Set B)
  have : IsMulCommutative C := CompatibilityTheory.Algebra.isMulCommutative_adjoin k h
  have : IsArtinianRing C := IsArtinianRing.of_finite k C
  have hC : ∀ g, ∀ x ∈ C, ConjAlgHom k π g x ∈ C := fun g =>
    show C ≤ C.comap (ConjAlgHom k π g) from
      Algebra.adjoin_le fun x hx => Algebra.subset_adjoin (hs g x hx)
  have : IsReduced C := ⟨fun x hx => Subtype.ext
    (eq_zero_of_isNilpotent_of_conj_stable π hP (Subalgebra.toSubmodule C) (fun a ha b hb =>
      congrArg Subtype.val (mul_comm (⟨a, ha⟩ : C) ⟨b, hb⟩)) hC x.1 x.2 (hx.map C.val))⟩
  have hp : minpoly k Y ≠ 0 := minpoly.ne_zero (IsIntegral.of_finite k Y)
  have h1 : {x : C | Polynomial.aeval x (minpoly k Y) = 0}.Finite := by
    refine Set.Finite.of_finite_image (f := IsArtinianRing.equivPi C) ?_
      (IsArtinianRing.equivPi C).injective.injOn
    refine (Set.Finite.pi' (t := fun I : MaximalSpectrum C =>
      haveI := I.isMaximal.isPrime
      (minpoly k Y).rootSet (C ⧸ I.asIdeal)) fun I => Polynomial.rootSet_finite _ _).subset ?_
    rintro _ ⟨x, hx, rfl⟩ I
    haveI := I.isMaximal.isPrime
    rw [Polynomial.mem_rootSet_of_ne hp]
    have := Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ k I.asIdeal) x (minpoly k Y)
    rw [show Polynomial.aeval x (minpoly k Y) = 0 from hx, map_zero] at this
    exact this
  refine (h1.image Subtype.val).subset ?_
  rintro _ ⟨g, rfl⟩
  refine ⟨⟨_, Algebra.subset_adjoin (hs g Y hY)⟩, Subtype.ext ?_, rfl⟩
  have := Polynomial.aeval_algHom_apply C.val ⟨_, Algebra.subset_adjoin (hs g Y hY)⟩ (minpoly k Y)
  refine this.symm.trans ?_
  show Polynomial.aeval (ConjAlgHom k π g Y) _ = 0
  rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]

theorem comm_of_leftMulTrace_eq_zero [CharZero k] (hP : ∀ b, (∀ g, b * π g * b = 0) → b = 0) (S : Submodule k B)
    (h : ∀ x ∈ S, ∀ y ∈ S, x * y - y * x ∈ S) (hs : ∀ g, ∀ x ∈ S, ConjAlgHom k π g x ∈ S)
    (ht : ∀ x ∈ S, ∀ y ∈ S, LeftMulTrace k B (x * y) = 0) : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x := by
  intro x hx y hy
  have hle : Submodule.span k {z | ∃ x ∈ S, ∃ y ∈ S, z = x * y - y * x} ≤ S :=
    Submodule.span_le.2 (by rintro _ ⟨x, hx, y, hy, rfl⟩; exact h x hx y hy)
  refine sub_eq_zero.1 (engel_eq_zero_of_isNilpotent π hP _ (fun a ha b hb => ?_) (fun g => ?_)
    (cartan_isNilpotent_of_trace_eq_zero S h ht) _ (Submodule.subset_span ⟨x, hx, y, hy, rfl⟩))
  · exact Submodule.subset_span ⟨a, hle ha, b, hle hb, rfl⟩
  · show Submodule.span k _ ≤ Submodule.comap (ConjAlgHom k π g).toLinearMap
      (Submodule.span k {z | ∃ x ∈ S, ∃ y ∈ S, z = x * y - y * x})
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact Submodule.subset_span ⟨_, hs g x hx, _, hs g y hy, by simp⟩

theorem le_of_commutator_mem_of_conj_sub_mem [CharZero k] (hP : ∀ b, (∀ g, b * π g * b = 0) → b = 0)
    (L L₀ : Submodule k B) (hle : L₀ ≤ L) (hb : ∀ x ∈ L, ∀ y ∈ L, x * y - y * x ∈ L₀)
    (hs : ∀ g, ∀ x ∈ L, ConjAlgHom k π g x - x ∈ L₀)
    (hc : ∀ x, (∀ g, ConjAlgHom k π g x = x) → x ∈ L₀) : L ≤ L₀ := by
  classical
  have sL : ∀ g, ∀ x ∈ L, ConjAlgHom k π g x ∈ L := fun g x hx => by
    simpa using L.add_mem (hle (hs g x hx)) hx
  have sL₀ : ∀ g, ∀ x ∈ L₀, ConjAlgHom k π g x ∈ L₀ := fun g x hx => by
    simpa using L₀.add_mem (hs g x (hle hx)) hx
  let K : Submodule k B :=
    { carrier := {y | y ∈ L ∧ ∀ x ∈ L₀, LeftMulTrace k B (y * x) = 0}
      add_mem' := fun ha hb => ⟨L.add_mem ha.1 hb.1, fun x hx => by
        rw [add_mul, map_add, ha.2 x hx, hb.2 x hx, add_zero]⟩
      zero_mem' := ⟨L.zero_mem, by simp⟩
      smul_mem' := fun c a ha => ⟨L.smul_mem c ha.1, fun x hx => by
        rw [smul_mul_assoc, map_smul, ha.2 x hx, smul_zero]⟩ }
  have sK : ∀ g, ∀ x ∈ K, ConjAlgHom k π g x ∈ K := fun g x hx =>
    ⟨sL g x hx.1, fun y hy => by rw [leftMulTrace_conjAlgHom_mul]; exact hx.2 _ (sL₀ _ _ hy)⟩
  have sK₀ : ∀ g, ∀ x ∈ K ⊓ L₀, ConjAlgHom k π g x ∈ K ⊓ L₀ := fun g x hx =>
    ⟨sK g x hx.1, sL₀ g x hx.2⟩
  have bK : ∀ x ∈ K, ∀ y ∈ K, x * y - y * x ∈ K ⊓ L₀ := fun x hx y hy =>
    ⟨⟨hle (hb x hx.1 y hy.1), fun z hz => by
      have := hx.2 _ (hb y hy.1 z (hle hz))
      rw [mul_sub, map_sub] at this
      rw [sub_mul, map_sub, mul_assoc y, leftMulTrace_comm y, mul_assoc, mul_assoc]
      exact this⟩, hb x hx.1 y hy.1⟩
  have c0 := comm_of_leftMulTrace_eq_zero π hP (K ⊓ L₀) (fun x hx y hy => bK x hx.1 y hy.1) sK₀
    fun x hx y hy => hx.1.2 y hy.2
  have r0 := eq_zero_of_isNilpotent_of_conj_stable π hP _ c0 sK₀
  have c1 : ∀ x ∈ K, ∀ y ∈ K ⊓ L₀, x * y = y * x := fun x hx y hy =>
    sub_eq_zero.1 (r0 _ (bK x hx y hy.1) (jacobson_isNilpotent_commutator k x y (c0 _ hy _ (bK x hx y hy.1))))
  have c2 : ∀ x ∈ K, ∀ y ∈ K, x * y = y * x := fun x hx y hy =>
    sub_eq_zero.1 (r0 _ (bK x hx y hy) (jacobson_isNilpotent_commutator k x y (c1 _ hy _ (bK x hx y hy))))
  have key : ∀ Y ∈ K, Y ∈ L₀ ∧ ∀ x ∈ L, LeftMulTrace k B (Y * x) = 0 := by
    intro Y hY
    have hf := finite_range_conjAlgHom π hP K c2 sK Y hY
    have hm : ∀ z, z ∈ hf.toFinset ↔ ∃ g, ConjAlgHom k π g Y = z := fun z => by simp
    generalize hf.toFinset = O at hm
    have hn : (O.card : k) ≠ 0 :=
      Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨_, (hm _).2 ⟨1, rfl⟩⟩)
    have hK : ∑ z ∈ O, z ∈ K := K.sum_mem fun z hz => by
      obtain ⟨g, rfl⟩ := (hm z).1 hz
      exact sK g Y hY
    have hO : ∀ g, ∀ z ∈ O, ConjAlgHom k π g z ∈ O := fun g z hz => by
      obtain ⟨g', rfl⟩ := (hm z).1 hz
      exact (hm _).2 ⟨_, (conjAlgHom_conjAlgHom π _ _ _).symm⟩
    have hi : ∀ g, ConjAlgHom k π g (∑ z ∈ O, z) = ∑ z ∈ O, z := fun g => by
      rw [map_sum]
      refine Finset.sum_nbij' (ConjAlgHom k π g) (ConjAlgHom k π g⁻¹) (hO g) (hO g⁻¹) ?_ ?_
        fun _ _ => rfl <;> intro a _ <;> simp [conjAlgHom_conjAlgHom, conjAlgHom_one]
    have h0 : ∑ z ∈ O, z = 0 := eq_zero_of_isNilpotent_of_conj_stable π hP K c2 sK _ hK
      (isNilpotent_of_leftMulTrace_eq_zero (k := k) _ fun y hy => hK.2 y (hc y fun g =>
        (show _ ≤ AlgHom.equalizer (ConjAlgHom k π g) (AlgHom.id k B) from
          Algebra.adjoin_le (Set.singleton_subset_iff.2 (hi g))) hy))
    constructor
    · have : ∑ z ∈ O, (z - Y) ∈ L₀ := L₀.sum_mem fun z hz => by
        obtain ⟨g, rfl⟩ := (hm z).1 hz
        exact hs g Y hY.1
      rw [Finset.sum_sub_distrib, h0, zero_sub, neg_mem_iff, Finset.sum_const,
        ← Nat.cast_smul_eq_nsmul k] at this
      exact (L₀.smul_mem_iff hn).1 this
    · intro x hx
      have : ∑ z ∈ O, LeftMulTrace k B (z * x) = ∑ z ∈ O, LeftMulTrace k B (Y * x) :=
        Finset.sum_congr rfl fun z hz => by
          obtain ⟨g, rfl⟩ := (hm z).1 hz
          have := hY.2 _ (hs g⁻¹ x hx)
          rw [mul_sub, map_sub, sub_eq_zero] at this
          rw [leftMulTrace_conjAlgHom_mul, this]
      rw [← map_sum, ← Finset.sum_mul, h0, zero_mul, map_zero, Finset.sum_const, nsmul_eq_mul] at this
      exact (mul_eq_zero.1 this.symm).resolve_left hn
  let β : LinearMap.BilinForm k L :=
    ((LinearMap.mul k B).compr₂ (LeftMulTrace k B)).domRestrict₁₂ L L
  have hβ : ∀ x y : L, β x y = LeftMulTrace k B (x.1 * y.1) := fun _ _ => rfl
  have e := β.finrank_add_finrank_orthogonal' (L₀.comap L.subtype)
  have e2 : L₀.comap L.subtype ⊓ β.ker = β.orthogonal (L₀.comap L.subtype) := by
    ext y
    constructor
    · intro hy x _
      have := LinearMap.congr_fun (LinearMap.mem_ker.1 hy.2) x
      exact (leftMulTrace_comm _ _).trans this
    · intro hy
      have := key y.1 ⟨y.2, fun x hx => (leftMulTrace_comm _ _).trans (hy ⟨x, hle hx⟩ hx)⟩
      exact ⟨this.1, LinearMap.mem_ker.2 (LinearMap.ext fun x => this.2 x.1 x.2)⟩
  rw [e2] at e
  exact Submodule.comap_subtype_eq_top.1 (Submodule.eq_top_of_finrank_eq (by omega))
end PadicSections.G.FunctionFieldLanglands
