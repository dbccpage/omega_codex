import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WildCyclicCovers.KummerCovers.Genus
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WildCyclicCovers.Statement

namespace AbsoluteGrothendieck.WildCyclicCovers.Cy
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv IsRiemannGenus)
noncomputable section
variable {K : Type} [Field K] [IsAlgClosed K] {X : Cv K} {N : ℕ} {x : J X} {f : X.F} {ω : K}

theorem ord_eq_mul_of_isDiv_nsmul {E : Dv K X.F} (h : IsDiv X f (N • E)) (V : Place K X.F) : ord V f = N * E V := by
  rw [← h.2 V, Finsupp.smul_apply, nsmul_eq_mul]

theorem irreducible_X_pow_sub_C_of_addOrderOf_class (hC : ClassStatement) (hN : N ≠ 0) (hx : addOrderOf x = N)
    (h : ∃ E : Dv K X.F, Rep x E ∧ IsDiv X f (N • E)) :
    Irreducible (Polynomial.X ^ N - Polynomial.C f : Polynomial X.F) := by
  obtain ⟨E, hE, hf⟩ := h
  obtain ⟨-, -, -, c4, c5⟩ := hC K X
  refine irreducible_X_pow_sub_C_of_pow_eq_imp_dvd hN fun b d e => ?_
  have hb : b ≠ 0 := fun h0 => pow_ne_zero d hf.1 (by rw [← e, h0, zero_pow hN])
  have h1 : IsDiv X b ((d : ℤ) • E - 0) := ⟨hb, fun V => by
    have h2 := congrArg (ord V) e
    rw [ClassGroupPTorsion.C.ord_pow, ClassGroupPTorsion.C.ord_pow, ord_eq_mul_of_isDiv_nsmul hf] at h2
    rw [sub_zero, Finsupp.smul_apply, smul_eq_mul]
    exact mul_left_cancel₀ (show (N : ℤ) ≠ 0 by exact_mod_cast hN) (by linear_combination -h2)⟩
  have h3 := (c4 _ 0 _ 0 (c5 x E d hE) ⟨zero_mem _, rfl⟩).2.2.2 ⟨b, h1⟩
  rw [← hx]
  exact addOrderOf_dvd_of_nsmul_eq_zero (by rwa [natCast_zsmul] at h3)

theorem adjoin_singleton_eq_top_of_adjoin_range_union {Z : Cv K} (i : X.F →ₐ[K] Z.F) (y : Z.F)
    (hgen : IntermediateField.adjoin K (Set.range i ∪ {y}) = ⊤) :
    letI : Algebra X.F Z.F := i.toRingHom.toAlgebra
    IntermediateField.adjoin X.F {y} = ⊤ := by
  let _ : Algebra X.F Z.F := i.toRingHom.toAlgebra
  have : IsScalarTower K X.F Z.F := IsScalarTower.of_algebraMap_eq fun a => (i.commutes a).symm
  rw [eq_top_iff]
  have hle : IntermediateField.adjoin K (Set.range i ∪ {y}) ≤
      (IntermediateField.adjoin X.F {y}).restrictScalars K := by
    rw [IntermediateField.adjoin_le_iff]
    rintro z (⟨a, rfl⟩ | hz)
    · exact (IntermediateField.adjoin X.F {y}).algebraMap_mem a
    · exact IntermediateField.subset_adjoin X.F {y} hz
  intro z _
  exact hle (by rw [hgen]; exact IntermediateField.mem_top)

theorem cyclicCover_exists_ringHom_of_pow_eq (hC : ClassStatement) (hN : N ≠ 0) (c : Cy X N x f ω) {M : Type} [Field M] (φ : X.F →+* M) (w : M)
    (hw : w ^ N = φ f) : ∃ ψ : c.Y.F →+* M, (∀ a : X.F, ψ (c.i a) = φ a) ∧ ψ c.y = w := by
  let _ : Algebra X.F c.Y.F := c.i.toRingHom.toAlgebra
  exact exists_ringHom_extend_of_pow_eq hN (irreducible_X_pow_sub_C_of_addOrderOf_class hC hN c.addOrderOf_x c.dv) c.pw (adjoin_singleton_eq_top_of_adjoin_range_union c.i c.y c.gen) φ w hw

theorem cyclicCover_powers_basis_and_finrank (hC : ClassStatement) (hN : N ≠ 0) (c : Cy X N x f ω) :
    (∀ p : Fin N → X.F, ∑ n : Fin N, c.i (p n) * c.y ^ (n : ℕ) = 0 → p = 0) ∧
    (∀ z : c.Y.F, ∃ p : Fin N → X.F, z = ∑ n : Fin N, c.i (p n) * c.y ^ (n : ℕ)) ∧
    Module.finrank c.i.fieldRange c.Y.F = N := by
  let _ : Algebra X.F c.Y.F := c.i.toRingHom.toAlgebra
  obtain ⟨b, hb⟩ := exists_basis_pow_of_kummer_generator hN (irreducible_X_pow_sub_C_of_addOrderOf_class hC hN c.addOrderOf_x c.dv) c.pw (adjoin_singleton_eq_top_of_adjoin_range_union c.i c.y c.gen)
  have e : ∀ p : Fin N → X.F, ∑ n : Fin N, c.i (p n) * c.y ^ (n : ℕ) = ∑ n : Fin N, p n • b n := fun p =>
    Finset.sum_congr rfl fun n _ => by rw [hb]; rfl
  refine ⟨fun p hp => funext (Fintype.linearIndependent_iff.1 b.linearIndependent p (by rw [← e, hp])),
    fun z => ⟨b.repr z, by rw [e, b.sum_repr]⟩, ?_⟩
  refine Eq.trans ?_ ((Module.finrank_eq_card_basis b).trans (Fintype.card_fin N))
  exact (Algebra.finrank_eq_of_equiv_equiv (AlgEquiv.ofInjectiveField c.i).toRingEquiv (RingEquiv.refl c.Y.F)
    (RingHom.ext fun _ => rfl)).symm

theorem cyclicCover_unramified_and_genus (hC : ClassStatement) (hN : N ≠ 0) (c : Cy X N x f ω) :
    (∀ (P : Place K c.Y.F) (V : Place K X.F) (t : X.F), P.1.comap c.i.toRingHom = V.1 → IsUnif V t →
      IsUnif P (c.i t)) ∧ ∀ g : ℤ, IsRiemannGenus K X.F g → IsRiemannGenus K c.Y.F (N * (g - 1) + 1) := by
  let _ : Algebra X.F c.Y.F := c.i.toRingHom.toAlgebra
  have : IsScalarTower K X.F c.Y.F := IsScalarTower.of_algebraMap_eq fun a => (c.i.commutes a).symm
  obtain ⟨b, hb⟩ := exists_basis_pow_of_kummer_generator hN (irreducible_X_pow_sub_C_of_addOrderOf_class hC hN c.addOrderOf_x c.dv) c.pw (adjoin_singleton_eq_top_of_adjoin_range_union c.i c.y c.gen)
  have : FiniteDimensional X.F c.Y.F := Module.Finite.of_basis b
  obtain ⟨E, hE, hf⟩ := c.dv
  let s : c.Y.F ≃ₐ[X.F] c.Y.F := { (c.σ : c.Y.F ≃+* c.Y.F) with commutes' := c.deck.1 }
  have hs : s c.y = algebraMap K c.Y.F ω * c.y := c.deck.2
  refine ⟨fun P V t h ht => ClassGroupPTorsion.C.isUnif_of_ord P (ord_algebraMap_unif_eq_one_of_kummer_cover hN c.pw hf.1 (ord_eq_mul_of_isDiv_nsmul hf) c.prim hs
    (by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]) h ht), fun g hg => ?_⟩
  exact genus_kummer_cover_eq hN c.pw hf.1 (ord_eq_mul_of_isDiv_nsmul hf) (((hC K X).2.1 E).2 ⟨x, hE⟩) c.prim hs b hb hg

theorem nonempty_cyclicCoverWithGenerator (hC : ClassStatement) (hN : N ≠ 0) (hx : addOrderOf x = N)
    (h : ∃ E : Dv K X.F, Rep x E ∧ IsDiv X f (N • E)) (hω : IsPrimitiveRoot ω N) : Nonempty (Cy X N x f ω) := by
  have hirr := irreducible_X_pow_sub_C_of_addOrderOf_class hC hN hx h
  set p : Polynomial X.F := Polynomial.X ^ N - Polynomial.C f with hp
  have : Fact (Irreducible p) := ⟨hirr⟩
  have : FiniteDimensional X.F (AdjoinRoot p) := (AdjoinRoot.powerBasis hirr.ne_zero).finite
  have : FiniteDimensional (RatFunc K) (AdjoinRoot p) := Module.Finite.trans X.F _
  let Z : Cv K := ⟨AdjoinRoot p⟩
  let i : X.F →ₐ[K] Z.F := IsScalarTower.toAlgHom K X.F (AdjoinRoot p)
  have hy : AdjoinRoot.root p ^ N = algebraMap X.F (AdjoinRoot p) f := by
    have h1 : Polynomial.aeval (AdjoinRoot.root p) (Polynomial.X ^ N - Polynomial.C f : Polynomial X.F) = 0 :=
      (AdjoinRoot.aeval_eq (f := p) p).trans AdjoinRoot.mk_self
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at h1
    exact sub_eq_zero.1 h1
  have hg : IntermediateField.adjoin X.F {AdjoinRoot.root p} = ⊤ :=
    IntermediateField.adjoin_eq_top_of_algebra _ _ AdjoinRoot.adjoinRoot_eq_top
  obtain ⟨ψ, h1, h2⟩ := exists_ringHom_extend_of_pow_eq hN hirr hy hg (algebraMap X.F (AdjoinRoot p))
    (algebraMap K (AdjoinRoot p) ω * AdjoinRoot.root p) (by
      rw [mul_pow, ← map_pow, hω.pow_eq_one, map_one, one_mul, hy])
  let ψ' : AdjoinRoot p →ₐ[X.F] AdjoinRoot p := { ψ with commutes' := h1 }
  refine ⟨⟨Z, i, AdjoinRoot.root p, RingEquiv.ofBijective ψ ψ'.bijective, hx, h, hy, ?_,
    (IsScalarTower.algebraMap_apply (RatFunc K) X.F (AdjoinRoot p) _).symm, ⟨h1, h2⟩, hω⟩⟩
  obtain ⟨b, hb⟩ := exists_basis_pow_of_kummer_generator hN hirr hy hg
  refine eq_top_iff.2 fun z _ => ?_
  rw [← b.sum_repr (show AdjoinRoot p from z)]
  refine sum_mem fun n _ => ?_
  rw [hb, Algebra.smul_def]
  refine mul_mem (IntermediateField.subset_adjoin K _ ?_) (pow_mem (IntermediateField.subset_adjoin K _ ?_) _)
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr rfl

end
end AbsoluteGrothendieck.WildCyclicCovers.Cy
