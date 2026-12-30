import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Finiteness.End
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Integers
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.TupleDescent.LocalCharacterField
open ArtinSoluble.CA IsLocalRing Function Polynomial
variable {p n : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {Q : F.Lev} {O R : Type} [CommRing O] [CommRing R]

theorem exists_denom {G I : Type} [Monoid G] [Fintype I] [IsDomain R] [CharZero R] (T : Subring R) (χ : I → G →* R) (tr : ∀ g, ∑ i, χ i g ∈ T)
    (sep : ∀ i k, χ i ≠ χ k → ∃ g, χ i g ≠ χ k g ∧ ∀ l, χ l g ∈ T) (i g) : ∃ c ∈ T, c ≠ 0 ∧ c * χ i g ∈ T := by
  have key (s : Finset I) : ∃ a : (G →* R) → R, a (χ i) ∈ T ∧ a (χ i) ≠ 0 ∧ (∀ k ∈ s, χ i ≠ χ k → a (χ k) = 0) ∧ ∀ g, ∑ l, a (χ l) * χ l g ∈ T := by
    induction s using Finset.induction with
    | empty => exact ⟨1, T.one_mem, one_ne_zero, by simp, by simpa⟩
    | insert k s _ ih =>
      obtain ⟨a, m, ne, z, t⟩ := ih
      simp only [Finset.forall_mem_insert]
      by_cases c : χ i = χ k
      · exact ⟨a, m, ne, ⟨absurd c, z⟩, t⟩
      obtain ⟨x, d, mx⟩ := sep i k c
      refine ⟨fun ψ => a ψ * (ψ x - χ k x), mul_mem m (sub_mem (mx i) (mx k)), mul_ne_zero ne (sub_ne_zero.2 d), ⟨by simp, fun l a b => by simp [z l a b]⟩, fun g => ?_⟩
      convert sub_mem (t (x * g)) (mul_mem (mx k) (t g)) using 1
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by rw [map_mul]; ring
  obtain ⟨a, m, ne, z, t⟩ := key .univ
  have t := t g
  rw [← Finset.sum_filter_of_ne (p := (χ i = χ ·)) fun k m h => not_imp_comm.1 (z k m) (left_ne_zero_of_mul h),
    Finset.sum_eq_card_nsmul (b := a (χ i) * χ i g) fun k h => by rw [(Finset.mem_filter.1 h).2], ← smul_mul_assoc] at t
  exact ⟨_, nsmul_mem m _, smul_ne_zero (Finset.card_ne_zero.2 ⟨i, by simp⟩) ne, t⟩

theorem mem_range [IsDomain O] [ValuationRing O] [IsDomain R] (g : O →+* R) [IsLocalHom g] {x : Rˣ} (h : ∃ c ∈ g.range, c ≠ 0 ∧ c * x ∈ g.range) :
    x ∈ (Units.map g.toMonoidHom).range := by
  have k (x : Rˣ) d (e : g d = x) : x ∈ (Units.map g.toMonoidHom).range := ⟨(IsUnit.of_map g d (e ▸ x.isUnit)).unit, Units.ext e⟩
  obtain ⟨_, ⟨c, rfl⟩, ne, b, e⟩ := h
  obtain ⟨d, rfl | rfl⟩ := ValuationRing.cond c b
  · exact k x d (mul_left_cancel₀ ne (by rw [← e, map_mul]))
  · rw [map_mul] at ne e
    exact inv_mem_iff.1 (k _ d (Units.eq_inv_of_mul_eq_one_right (mul_left_cancel₀ (left_ne_zero_of_mul ne) (by linear_combination -e))))

theorem trace_eq {P : Rep p n R} {δ : _ → Q.H →* Rˣ} (nb : Numbers δ P) {w g} (m : w ∈ Q) (d : g ∈ w.D ⊓ F.G) : (Gal.toMat P.t (P.x g)).trace = ∑ i, (δ i (Q.loc w g)).1 := by
  rw [Matrix.trace_eq_neg_charpoly_nextCoeff, nb.roots w m g d, prod_X_sub_C_nextCoeff, neg_neg]

theorem toMat_map (P : Rep p n O) (f : O →+* R) (g) : Gal.toMat (P.map f).t ((P.map f).x g) = (Gal.toMat P.t (P.x g)).map f := (Gal.map_toMat ..).symm

theorem numbers_of_map {P : Rep p n O} {δ : _ → Q.H →* Oˣ} {f : O →+* R} (inj : Injective f) (nb : Numbers (fun i => (Units.map f.toMonoidHom).comp (δ i)) (P.map f)) : Numbers δ P :=
  ⟨fun w m g d i => inj (nb.wild w m g d i), fun w m g d => map_injective f inj (by rw [← Matrix.charpoly_map, ← toMat_map, nb.roots w m g d]; simp [Polynomial.map_prod])⟩

variable (p R) in
theorem isScal [IsCNL R] [Ints p R] : IsScal p R := by
  have := Ints.isDomain p R; have := Ints.isDiscreteValuationRing_integers₂ p R; have := Ints.charZero p R
  suffices IsAlgClosed (ResidueField R) from { p_mem := Ints.p_mem p R }
  refine .of_exists_root _ fun q mo irr => Splits.exists_eval_eq_zero ?_ (degree_pos_of_irreducible irr).ne'
  obtain ⟨q, rfl, -, mo⟩ := lifts_and_degree_eq_and_monic (map_surjective _ residue_surjective q) mo
  obtain ⟨O, _, _, _, _, i, _, e, s⟩ := Ints.exists_splits (p := p) mo
  refine .of_splits_map (ResidueField.map i) ?_ fun a _ => (Ints.residue_onto e a).elim fun b h => ⟨residue R b, h⟩
  rw [map_map, ResidueField.map_comp_residue, ← map_map]; exact s.map _

theorem exists_range [IsCNL O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] [IsScal p R] {P : Rep p n O} (f : O →+* R) {δ : _ → Q.H →* Rˣ} (nb : Numbers δ (P.map f)) :
    ∃ (O' : Type) (_ : CommRing O') (_ : IsCNL O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O') (_ : Algebra ℤ_[p] O') (a : O →ₐ[ℤ_[p]] O') (g : O' →+* R),
      Module.Finite ℤ_[p] O' ∧ IsLocalHom g ∧ Injective g ∧ g.comp a = f ∧ ∀ i x, δ i x ∈ (Units.map g.toMonoidHom).range := by
  let χ (v : Q.primes) (i) := (Units.coeHom R).comp ((δ i).comp (Q.locHom v.1.place).toMonoidHom)
  have ex (v i k) : ∃ g, χ v i ≠ χ v k → χ v i g ≠ χ v k g := (em (χ v i = χ v k)).elim (fun e => ⟨1, absurd e⟩) fun h => (DFunLike.ne_iff.1 h).imp fun _ h _ => h
  choose x sep using ex
  algebraize [f, f.comp (algebraMap ℤ_[p] O)]
  obtain ⟨B, fin, mem⟩ : ∃ B : Subalgebra O R, Module.Finite O B ∧ ∀ v i k l, χ v l (x v i k) ∈ B := by
    refine ⟨_, Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range fun y : _ × _ × _ × _ => χ y.1 y.2.1 (x y.1 y.2.2.1 y.2.2.2)) ?_,
      fun v i k l => Algebra.subset_adjoin ⟨(v, l, i, k), rfl⟩⟩
    rintro _ ⟨⟨v, l, i, k⟩, rfl⟩
    refine ⟨_, (Gal.toMat P.t (P.x (x v i k))).charpoly_monic, show eval₂ f (δ l (Q.loc v.1.place (x v i k))).1 _ = 0 from ?_⟩
    rw [← eval_map, ← Matrix.charpoly_map, ← toMat_map, nb.roots _ (Q.mem_primes.1 v.2) _ (x v i k).2, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp)
  have := isCNL_of_finite_of_isDomain (algebraMap O B) (RingHom.finite_algebraMap.2 fin)
  have := Module.Finite.trans (R := ℤ_[p]) O B
  obtain ⟨O', _, d, dvr, cnl, _, a, g, fin, inj, loc, e⟩ := TupleFiniteness.exists_finite_discreteValuationRing_factor B.val.toRingHom
  replace e := RingHom.congr_fun e
  refine ⟨O', _, cnl, d, dvr, _, a.comp (IsScalarTower.toAlgHom _ O B), g, fin, loc, inj, RingHom.ext fun _ => e _, fun i y => ?_⟩
  obtain ⟨y, m, rfl⟩ := Q.exists_prod_loc y
  have le {b} (m : b ∈ B) : b ∈ g.range := ⟨_, e ⟨b, m⟩⟩
  rw [map_prod]
  refine prod_mem fun v _ => mem_range g (exists_denom g.range (χ v) (fun s => le ?_) (fun i k h => ⟨_, sep v i k h, fun l => le (mem ..)⟩) i ⟨y v, m v⟩)
  change ∑ i, (δ i (Q.loc v.1.place s)).1 ∈ B
  rw [← trace_eq nb (Q.mem_primes.1 v.2) s.2, toMat_map]
  exact sum_mem fun _ _ => B.algebraMap_mem _

end ArtinAllFields.EF.MC.TupleDescent.LocalCharacterField
