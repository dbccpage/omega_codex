import Gln.GaussianModel.Cohomology.Window.Point

noncomputable section
namespace GaussianCohomology.Window
open RamanujanBound RamanujanBound.Variety Function TensorProduct GaussianFoundations GaussianFoundations.Laurent
variable {k : Type} [Field k] {X Y : Variety k} [X.Projective] [Y.Projective] {B B' R : Type} [Ring B] [Algebra k B] [Ring B'] [Algebra k B'] {W : Window X B} {W' : Window Y B'}
  [OpField R] [Algebra k R] [Module.Finite k B] [Module.Finite k B'] {ρ : B →ₐ[k] R} {t : R}

theorem exists_sites {ρ' : B' →ₐ[k] R} {t' : R} (a : ∀ b b', (t, ρ b) ⫫ (t', ρ' b')) : ∃ (g : Laurent.Sym) (φ : R →ₐ[k] R), (∀ r, φ r = g • r) ∧
    φ t = (Pairing.sites k R).left t ∧ φ t' = (Pairing.sites k R).right t' ∧ φ.comp ρ = (Pairing.sites k R).left.comp ρ ∧ φ.comp ρ' = (Pairing.sites k R).right.comp ρ' := by
  let β := Module.finBasis k B
  let β' := Module.finBasis k B'
  have : (t, fun i => ρ (β i)) ⫫ (t', fun i => ρ' (β' i)) :=
    have q (b) : (t, ρ b) ⫫ (t', fun i => ρ' (β' i)) := apart_prod.2 ⟨(apart_prod.1 (a b 0)).1, (pi_apart.2 fun i => (apart_prod.1 (a b (β' i))).2.symm).symm⟩
    prod_apart.2 ⟨(prod_apart.1 (q 0)).1, pi_apart.2 fun _ => (prod_apart.1 (q _)).2⟩
  obtain ⟨u, d, l⟩ := this.exists_frame
  obtain ⟨v, d, l'⟩ := d.symm.exists_frame
  have n := Frame.apart_frame.1 d
  have o (x y) : TestsBoundedBy.even x ≠ TestsBoundedBy.odd y := Set.disjoint_range_iff.1 disjoint_even_odd x y
  obtain ⟨g, e⟩ : ∃ g : Laurent.Sym, ∀ i, g (Sum.elim u v i) = Sum.elim (TestsBoundedBy.even ∘ u) (TestsBoundedBy.odd ∘ v) i := Site.exists_perm fun _ _ =>
    (u.injective.sumElim v.injective fun i j => (n j i).symm).eq_iff.trans
      ((TestsBoundedBy.even.injective.comp u.injective).sumElim (TestsBoundedBy.odd.injective.comp v.injective) fun _ _ => o _ _).eq_iff.symm
  have p {x : R} (h : Lies (.range u) x) : g • x = (Pairing.sites k R).left x := (copyAlong_eq h (Set.forall_mem_range.2 fun i => e (.inl i))).symm
  have q {x : R} (h : Lies (.range v) x) : g • x = (Pairing.sites k R).right x := (copyAlong_eq h (Set.forall_mem_range.2 fun i => e (.inr i))).symm
  rw [lies_prod, lies_pi] at l l'
  exact ⟨g, ⟨MulSemiringAction.toRingHom _ R g, fun c => (exists_lies (algebraMap k R c)).elim fun _ h => (copyAlong_eq (e := g.toEmbedding) h.2 fun _ _ => rfl).symm.trans (copyAlong_algebraMap c)⟩,
    fun _ => rfl, p l.1, q l'.1, AlgHom.toLinearMap_injective (β.ext fun i => p (l.2 i)), AlgHom.toLinearMap_injective (β'.ext fun i => q (l'.2 i))⟩

omit [Module.Finite k B] in
theorem of_copy {g : Laurent.Sym} {φ : R →ₐ[k] R} (e : ∀ r, φ r = g • r) {x} (h : W.Regular (φ.comp ρ) (φ t) ∧ W.cl (φ.comp ρ) (φ t) = x) : W.Regular ρ t ∧ W.cl ρ t = x :=
  have r := (regular_map φ).1 h.1
  ⟨r, by rw [← h.2, r.cl_map, ClassSpace.map_of_copy (φ := .id k R) g e, ClassSpace.map_id]⟩

theorem Regular.apart (h : W.Regular ρ t) {e : R} (a : ∀ b, e ⫫ ρ b) (a' : e ⫫ t) : W.Regular ρ (e * t) ∧ W.cl ρ (e * t) = ‖e‖ • W.cl ρ t := by
  obtain ⟨g, φ, c, l, r, -, q⟩ := exists_sites (ρ := Algebra.ofId k R) (ρ' := ρ) fun c b => prod_apart.2 ⟨apart_prod.2 ⟨a', a b⟩, .of_fixed fun g =>
    (exists_lies (algebraMap k R c)).elim fun _ h => (copyAlong_eq (e := g.toEmbedding) h.2 fun _ _ => rfl).symm.trans (copyAlong_algebraMap c)⟩
  refine of_copy c ?_
  rw [map_mul, l, r, q, ← ClassSpace.map_sites_right (W.cl ρ t)]
  exact h.scale ..

theorem Regular.box_apart (h : W.Regular ρ t) {ρ' : B' →ₐ[k] R} {t' : R} (h' : W'.Regular ρ' t') (a : ∀ b b', (t, ρ b) ⫫ (t', ρ' b')) {σ : B ⊗[k] B' →ₐ[k] R}
    (e : ∀ b b', σ (b ⊗ₜ b') = ρ b * ρ' b') : (W.prod W').Regular σ (t * t') ∧ (W.prod W').cl σ (t * t') = ClassSpace.box (.sites k R) (W.cl ρ t) (W'.cl ρ' t') := by
  obtain ⟨g, φ, c, l, r, p, q⟩ := exists_sites a
  refine of_copy c ?_
  rw [map_mul, l, r, show φ.comp σ = (Pairing.sites k R).rep ρ ρ' from Algebra.TensorProduct.ext' fun b b' =>
    (congrArg φ (e b b')).trans ((map_mul ..).trans congr($p b * $q b'))]
  exact h.box h' _

theorem regular_mean {ι : Type} [Fintype ι] {e : ι → R} (o : CompleteOrthogonalIdempotents e) {ρ : ι → B →ₐ[k] R} (a : ∀ i b, e i ⫫ ρ i b) (h : ∀ i, W.Regular (ρ i) 1)
    {σ : B →ₐ[k] R} (q : ∀ b, σ b = ∑ i, e i * ρ i b) : W.Regular σ 1 ∧ W.cl σ 1 = ∑ i, ‖e i‖ • W.cl (ρ i) 1 := by
  classical
  have l (i b) : e i * σ b = e i * ρ i b := by simp [q, Finset.mul_sum, ← mul_assoc, o.mul_eq]
  have r (i b) : σ b * e i = e i * ρ i b := by simp [q, Finset.sum_mul, (a _ b).commute.eq, mul_assoc, o.mul_eq]
  have s (i) := (h i).apart (a i) Apart.one.symm
  have c (i) := (s i).1.congr (σ := σ) (s := e i * 1) (by simp [commute_iff_eq, l, r]) 1 (by simp [l]) (by simp) (by simp) rfl
  exact (regular_sum o (by simp) fun i => (c i).1).imp_right fun e => e.trans (Finset.sum_congr rfl fun i _ => (c i).2.trans (s i).2)

end GaussianCohomology.Window
