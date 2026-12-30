import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.FunctionFieldTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.FiniteOrderExponent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.UnitriangularMatrices

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.G
open IntermediateField NumberField ProPGrothendieck.MeasureValuedCocycles Multiplicative
theorem b6_lift {K Ω M : Type} [Field K] [Field Ω] [Field M] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [IsAlgClosed M] (f : K →+* M) : Nonempty (Ω →+* M) :=
  let _ := f.toAlgebra
  ⟨(IsAlgClosed.lift (R := K) (S := Ω) (M := M)).toRingHom⟩
def b6_map {K Ω M : Type} [Field K] [Field Ω] [Field M] [Algebra K Ω] [Algebra K M] {t : Ω} {y : M} (ht : Transcendental K t) (hy : Transcendental K y) : K⟮t⟯ →+* M :=
  K⟮y⟯.val.toRingHom.comp ((RatFunc.algEquivOfTranscendental t ht).symm.trans (RatFunc.algEquivOfTranscendental y hy)).toRingEquiv.toRingHom
theorem b6_emb (p : ℕ) [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {t : Ω} (ht : Transcendental ℚ t) (ha : Algebra.IsAlgebraic ℚ⟮t⟯ Ω) : Nonempty (Ω →+* PadicAlgCl p) := by
  have u : Uncountable ℚ_[p] := Cardinal.aleph0_lt_mk_iff.1 (Cardinal.aleph0_lt_continuum.trans_le (continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]))
  obtain ⟨y, hy⟩ : ∃ y : ℚ_[p], Transcendental ℚ y := by
    by_contra! h
    exact Set.not_countable_univ ((Algebraic.countable ℚ ℚ_[p]).mono fun y _ => not_not.1 (h y))
  exact b6_lift ((algebraMap ℚ_[p] (PadicAlgCl p)).comp (b6_map ht hy))
theorem b6_grp {p : ℕ} [Fact p.Prime] {B : Type} [Group B] [TopologicalSpace B] {χ : B →* ℤ_[p]ˣ} (X : MovingFourthPointWithInvolution χ) (d : X.D) (h : ∀ q, Commute d (X.A.N.j q)) (n : X.P) :
    Commute (X.A.N.π d) (X.M.j n) := by
  obtain ⟨d', a, b, c⟩ := X.A.pt (X.A.N.π d)
  obtain ⟨q, e⟩ := (X.A.N.ex (d⁻¹ * d')).1 (by rw [map_mul, map_inv, a, inv_mul_cancel])
  obtain rfl : d' = d * X.A.N.j q := by rw [e, mul_inv_cancel_left]
  obtain ⟨-, u, v⟩ := (CuspidalExtension.unitriangular_CU_of_CZ CuspidalExtension.finiteOrderExponent_CZ_holds p 0 4 _ X.A.N.S (by norm_num)).2.2 (Fin.last 3)
  have k := X.A.N.inj (show X.A.N.j (q * X.A.N.S.c (Fin.last 3) (ofAdd 1) * q⁻¹) = _ from by
    rw [← c, ← (h _).mul_inv_cancel, map_mul, map_mul, map_inv]; group)
  rw [(v _ _ (isConj_iff.2 ⟨q, k⟩).symm).2] at k
  obtain ⟨s, rfl⟩ := u q (mul_inv_eq_iff_eq_mul.1 k)
  have z : X.A.φ (X.A.N.S.c (Fin.last 3) (ofAdd 1)) = 1 := (X.A.ker.ge (subset_closure (Subgroup.subset_normalClosure rfl)) :)
  have y : X.A.φ (X.A.N.S.c (Fin.last 3) s) = 1 := by
    refine PadicInt.denseRange_natCast.induction_on (p := fun s : ℤ_[p] => X.A.φ (X.A.N.S.c (Fin.last 3) (ofAdd s)) = 1) s.toAdd (isClosed_eq (by fun_prop) continuous_const) fun m => ?_
    rw [← nsmul_one, ofAdd_nsmul, map_pow, map_pow, z, one_pow]
  rw [map_mul, X.A.fj, y, map_one, mul_one, MonoidHom.id_apply] at b
  obtain ⟨q, rfl⟩ := X.A.onto n
  rw [← b, ← X.A.fj]
  exact (h q).map _
theorem b6_of (cz : InertiaLiftsToCentraliser) (il : InertiaLiftsToGaussPoint) : B6 := by
  intro p _ Ω _ A _ _ t hp ht ha X j l g w e hw hq hi
  obtain rfl : A = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  obtain ⟨T, u, P, l1, l2, -⟩ := l
  obtain ⟨O, s, o1, o2, o3, o4⟩ := il p Ω t w _ ht ha hw hq hi
  obtain ⟨τ, v⟩ := cz p Ω _ _ T t u P hp (b6_emb p ht ha) l1 O s.toRingEquiv o1 (s.commutes (AdjoinSimple.gen ℚ t)) o3 o4
  obtain ⟨d, d1, d2⟩ := l2 s τ 1 v
  obtain ⟨n, e1⟩ := (X.M.ex (e⁻¹ * j s)).1 (by
    rw [map_mul, map_inv, show X.M.π (j s) = X.M.π e from AlgEquiv.ext fun z => Subtype.ext ((g.2.2.2.1 s z).trans (o2 z)), inv_mul_cancel])
  have c : ∀ q, Commute d (X.A.N.j q) := fun q => mul_inv_eq_iff_eq_mul.1 (d2 q).symm
  have k : X.A.N.π d = e * X.M.j n := by rw [e1, mul_inv_cancel_left, d1]
  exact ⟨d, n, fun q => ⟨k, c q, k ▸ b6_grp X d c⟩⟩
end ProPGrothendieck.FourPuncturedLine.G
