import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part05

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open Polynomial IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.F
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
section
variable {F k E : Type} [Field F] [Algebra (Qb p) F] [Field k] [Field E] [Algebra k E] {v : AbsoluteValue F ℝ} {L : IntermediateField (Qb p) F} {A : Subring F} {r : A →+* E} {x : A}
  (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (m : ∀ a, a ∈ A ↔ a ∈ L ∧ v a ≤ 1) (z : ∀ a, r a = 0 ↔ v a < 1)
  (c : ∀ (a : A) (c : Qb p), a = algebraMap _ F c → ∃ e, r a = algebraMap k E e) (hx : ∀ c : Qb p, 1 ≤ v (x - algebraMap _ F c))
include na vc m z c hx
theorem exists_lift_aeval_div_residue_mem_adjoin (P Q : (Qb p)[X]) (l : v (aeval x.1 P / aeval x.1 Q) ≤ 1) : ∃ b : A, r b ∈ k⟮r x⟯ ∧ b.1 = aeval x.1 P / aeval x.1 Q := by
  have x1 := ((m _).1 x.2).2
  have g := norm_coeff_le_aeval na vc x1 hx
  have xm : x.1 ∈ (k⟮r x⟯.toSubring.comap r).map A.subtype := ⟨x, mem_adjoin_simple_self k (r x), rfl⟩
  have pol : ∀ P : (Qb p)[X], v (aeval x.1 P) ≤ 1 → aeval x.1 P ∈ (k⟮r x⟯.toSubring.comap r).map A.subtype := fun P l => by
    rw [aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    obtain ⟨e, o⟩ := c ⟨_, (m _).2 ⟨L.algebraMap_mem _, (vc _).trans_le ((g P i).trans l)⟩⟩ _ rfl
    rw [Algebra.smul_def]
    exact Subring.mul_mem _ ⟨_, show r _ ∈ k⟮r x⟯ from o ▸ IntermediateField.algebraMap_mem _ e, rfl⟩ (Subring.pow_mem _ xm i)
  by_cases q0 : aeval x.1 Q = 0
  · exact ⟨0, by simp, by simp [q0]⟩
  obtain ⟨j, hj⟩ := exists_val_aeval_le_norm_coeff na vc x1 Q
  have e := le_antisymm hj (g Q j)
  have u0 : Q.coeff j ≠ 0 := norm_pos_iff.1 (e ▸ v.pos q0)
  have q1 : v (aeval x.1 (C (Q.coeff j)⁻¹ * Q)) = 1 := by rw [map_mul, aeval_C, map_mul, vc, e, ← norm_mul, inv_mul_cancel₀ u0, norm_one]
  have q2 : aeval x.1 (C (Q.coeff j)⁻¹ * P) / aeval x.1 (C (Q.coeff j)⁻¹ * Q) = aeval x.1 P / aeval x.1 Q := by
    rw [map_mul, map_mul, mul_div_mul_left _ _ (by simpa using u0)]
  rw [← q2] at l ⊢
  obtain ⟨a, a1, a2⟩ := pol _ (by rwa [map_div₀, q1, div_one] at l)
  obtain ⟨b, b1, b2⟩ := pol _ q1.le
  rw [← a2, ← b2] at l ⊢
  rw [← b2] at q1
  refine ⟨⟨a / b, (m _).2 ⟨div_mem ((m _).1 a.2).1 ((m _).1 b.2).1, l⟩⟩, ?_, rfl⟩
  convert div_mem (show r a ∈ k⟮r x⟯ from a1) (show r b ∈ k⟮r x⟯ from b1) using 1
  rw [eq_div_iff fun o => ((z b).1 o).ne q1, ← map_mul]
  exact congrArg r (Subtype.ext (div_mul_cancel₀ _ (v.pos_iff.1 (one_pos.trans_eq q1.symm))))
theorem finiteDimensional_adjoin_residue_of_surjective {g} (gn : IsFunctionFieldOfGenus (Qb p) L g) (s : Function.Surjective r) : FiniteDimensional k⟮r x⟯ E := by
  let t : L := ⟨x, ((m _).1 x.2).1⟩
  have := S.finiteDimensional_adjoin_transcendental_of_genus gn (t := t) fun a => by
    obtain ⟨c, e⟩ := minpoly.mem_range_of_degree_eq_one (Qb p) t (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible a.isIntegral))
    have := hx c
    rw [show algebraMap _ F c = x from congrArg Subtype.val e] at this
    norm_num at this
  refine Module.rank_lt_aleph0_iff.1 ((rank_le (n := Module.finrank (Qb p)⟮t⟯ L) fun S li => ?_).trans_lt (Cardinal.natCast_lt_aleph0))
  choose a a2 using fun i : S => s i
  rw [← Fintype.card_coe]
  refine LinearIndependent.fintype_card_le_finrank (b := fun i => (⟨a i, ((m _).1 (a i).2).1⟩ : L)) (Fintype.linearIndependent_iff.2 fun c' hc j => by_contra fun n => ?_)
  obtain ⟨u, -, hm⟩ := Finset.exists_max_image Finset.univ (fun i => v (c' i).1.1) ⟨j, Finset.mem_univ _⟩
  have cp : 0 < v (c' u).1.1 := (v.pos fun z => n (Subtype.ext (Subtype.ext z))).trans_le (hm j (Finset.mem_univ _))
  have w : ∀ i, ∃ b : A, r b ∈ k⟮r x⟯ ∧ b.1 = (c' i).1.1 / (c' u).1.1 := fun i => by
    obtain ⟨P, Q, e⟩ := (mem_adjoin_simple_iff _ _).1 (c' i / c' u).2
    have e : (c' i).1.1 / (c' u).1.1 = aeval x.1 P / aeval x.1 Q := by
      have := congrArg L.val e
      rwa [map_div₀, ← aeval_algHom_apply, ← aeval_algHom_apply] at this
    rw [e]
    exact exists_lift_aeval_div_residue_mem_adjoin na vc m z c hx P Q (by rw [← e, map_div₀, div_le_one cp]; exact hm i (Finset.mem_univ _))
  choose b b1 b2 using w
  have y : ∑ i, b i * a i = 0 := Subtype.ext (by
    have := congrArg L.val hc
    rw [map_sum, map_zero] at this
    simp only [AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, b2, div_mul_eq_mul_div, ← Finset.sum_div]
    exact div_eq_zero_iff.2 (.inl this))
  have := Fintype.linearIndependent_iff.1 li (fun i => ⟨r (b i), b1 i⟩) (by
    have := congrArg r y
    simp only [map_sum, map_mul, map_zero, a2] at this
    exact this) u
  have := (z _).1 (congrArg Subtype.val this)
  rw [b2, div_self (v.pos_iff.1 cp), map_one] at this
  exact this.false
end
theorem reductionExists_of_reductionBasicStatement (rc : ReductionBasicStatement) : ReductionExists := fun p hp F _ _ v D L _ na vc g x gn dx sm k _ ρ h => by
  obtain ⟨_, -⟩ := (rc p).2 k ρ h
  obtain ⟨π, ks, hπ⟩ := rc_hom h
  obtain ⟨A, E, _, _, r, m, rs, z⟩ := s0_res (p := p) na (by rw [s0_nat vc]; exact Padic.norm_p_lt_one) L.toSubfield
  replace m : ∀ a, a ∈ A ↔ a ∈ L ∧ v a ≤ 1 := m
  have hD : ∀ a ∈ L, D a ∈ L ∧ v (D a) ≤ v a := by simpa [dx] using sm.2.2.2.2
  let f : unitBallValuationSubring₂ p →+* A := ((algebraMap (Qb p) F).comp (unitBallValuationSubring₂ p).subtype).codRestrict A fun a => (m _).2 ⟨L.algebraMap_mem _, (vc _).trans_le a.2⟩
  let _ : Algebra k E := (π.liftOfSurjective ks ⟨r.comp f, fun a o => (z _).2 ((vc _).trans_lt ((hπ a).2.1 o))⟩).toAlgebra
  have al : ∀ a, algebraMap k E (π a) = r (f a) := π.liftOfSurjective_comp_apply ks _
  choose σ hσ using id rs
  let G : A → A := fun a => ⟨D a, (m _).2 ((hD _ ((m _).1 a.2).1).imp_right fun o => o.trans ((m _).1 a.2).2)⟩
  let d0 : E → E := fun b => r (G (σ b))
  have a : ∀ a : A, d0 (r a) = r (G a) := fun a => by
    rw [← sub_eq_zero, ← map_sub, z]
    refine lt_of_le_of_lt ?_ ((z (σ (r a) - a)).1 (by rw [map_sub, hσ, sub_self]))
    simpa [G] using (hD _ ((m _).1 (σ (r a) - a).2).1).2
  have lb : ∀ y z, d0 (y * z) = y • d0 z + z • d0 y := rs.forall₂.2 fun y z => by
    rw [← map_mul, a, a, a, smul_eq_mul, smul_eq_mul, ← map_mul, ← map_mul, ← map_add]
    congr 1; ext; simp [G]
  let d : Derivation k E E := Derivation.mk'
    { toFun := d0
      map_add' := rs.forall₂.2 fun y z => by
        rw [← map_add, a, a, a, ← map_add]
        congr 1; ext; simp [G]
      map_smul' := ks.forall.2 fun c y => by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, lb, al, a, show G (f c) = 0 from Subtype.ext (D.map_algebraMap _), map_zero, smul_zero, add_zero, smul_eq_mul] } lb
  lift x to A using (m _).2 ⟨sm.1.1, sm.1.2.1⟩
  have fd := finiteDimensional_adjoin_residue_of_surjective (k := k) (x := x) na vc m z (fun a c e => ⟨π ⟨c, show ‖c‖ ≤ 1 by rw [← vc, ← e]; exact ((m _).1 a.2).2⟩, (congrArg r (Subtype.ext e)).trans (al _).symm⟩) (fun c => by
    obtain ⟨b, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hp.out.pos
    rw [map_pow]
    exact sm.1.2.2 _ (L.algebraMap_mem b)) gn rs
  have tr : Transcendental k (r x) := fun o => by
    obtain ⟨c, e⟩ := minpoly.mem_range_of_degree_eq_one _ _ (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible o.isIntegral))
    have : d (r x) = 1 := (a x).trans ((congrArg r (Subtype.ext dx)).trans r.map_one)
    rw [← e, d.map_algebraMap] at this
    exact zero_ne_one this
  let φ := RatFunc.algEquivOfTranscendental _ tr
  let _ : Algebra (RatFunc k) E := ((algebraMap k⟮r x⟯ E).comp φ.toRingEquiv.toRingHom).toAlgebra
  have : IsScalarTower k (RatFunc k) E := .of_algebraMap_eq fun c => (congrArg Subtype.val (φ.commutes c)).symm
  have : FiniteDimensional (RatFunc k) E := Module.finite_of_finrank_pos
    (Module.finrank_pos.trans_eq (Algebra.finrank_eq_of_equiv_equiv φ.toRingEquiv (RingEquiv.refl E) (RingHom.ext fun _ => rfl)).symm)
  have e : ∀ a : A, Function.extend Subtype.val r 0 a.1 = r a := Subtype.val_injective.extend_apply _ _
  refine ⟨{ F := E }, d, Function.extend Subtype.val r 0, fun y h1 w h2 h3 h4 => ?_, fun c l => ?_, fun y => ⟨σ y, ((m _).1 (σ y).2).1, ((m _).1 (σ y).2).2, (e _).trans (hσ y)⟩⟩
  · lift y to A using (m _).2 ⟨h1, h3⟩
    lift w to A using (m _).2 ⟨h2, h4⟩
    rw [← Subring.coe_add, ← Subring.coe_mul, e, e, e, e]
    exact ⟨map_add _ _ _, map_mul _ _ _, z y, (a y).trans (e (G y)).symm⟩
  · exact (e (f ⟨c, l⟩)).trans ((al _).symm.trans (congrArg _ (hπ _).1))
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
