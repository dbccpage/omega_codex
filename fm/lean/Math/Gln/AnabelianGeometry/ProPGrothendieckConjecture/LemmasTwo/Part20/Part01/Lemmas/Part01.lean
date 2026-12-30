import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part01.Lemmas.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part01.Lemmas.Part03

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open Filter Module ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.CurvesOverTowers ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
theorem auxiliary_tower_statement_holds : S.PointsToValuations := by
  intro p _ X hp A m r c g o χ v C d s S _ ev hm ig om o1 ke d1 s1 ⟨t, ht, jt, gt⟩ vx
  have pp : p.Prime := Fact.out
  have := isAlgebraic_of_fixingSubgroup_le hp ht fun u a => jt ((ke u).1 a).1
  have dk (k : ℕ) (z) : (d ^ k).1.1 z = (o ^ k) z := by
    induction k generalizing z with
    | zero => rfl
    | succ k ih => rw [pow_succ, pow_succ]; exact (ih _).trans (congrArg _ (DFunLike.congr_fun d1 z))
  have d0 (z) : d.1.1 z = o z := DFunLike.congr_fun d1 z
  have s0 (z) : s.1.1 z = g z := DFunLike.congr_fun s1 z
  obtain ⟨⟨U, le, j⟩, rk⟩ := finrank_new_part_le hp ev hm om o1 ke _ (dk _)
  have mc {z} : z ∈ C ↔ ∀ u ∈ A.J, χ u = 0 → u z = z := ⟨fun a u b e => mem_Fx_iff_forall_apply_eq.1 ((ke u).2 ⟨b, e⟩) z a, fun a => mem_of_fixed_by_fx fun u b => a u ((ke u).1 b).1 ((ke u).1 b).2⟩
  have cj {g u} (i : IsInertiaFixingCharacter A χ g) : (g⁻¹ * u * g ∈ A.J ↔ u ∈ A.J) ∧ χ (g⁻¹ * u * g) = χ u := ⟨by simpa [mul_assoc] using (i.1.1 (g⁻¹ * u * g)).symm, congrFun i.2.2 u⟩
  have nm {g z} (i : IsInertiaFixingCharacter A χ g) : g z ∈ C ↔ z ∈ C := by
    rw [mc, mc]
    refine ⟨fun a u b e => g.injective ?_, fun a u b e => g.symm_apply_eq.1 (a _ ((cj i).1.2 b) ((cj i).2.trans e))⟩
    have q := cj (u := g * u * g⁻¹) i
    simp only [mul_assoc, inv_mul_cancel, inv_mul_cancel_left, mul_one] at q
    simpa using a _ (q.1.1 b) (q.2.symm.trans e)
  have ij {u} (a : u ∈ A.J) : IsInertiaFixingCharacter A χ u := ⟨geometric_le_curveStabilizer A a, res_eq_one_of_mem_J a ▸ one_mem _, cj_eq_self_of_mem_J hm a⟩
  have ck (k : ℕ) : χ (o ^ k) = k := by rw [additiveMap_pow hm om, o1, nsmul_one]
  have cs {u} (a : u ∈ A.J) (c) : u (X.c c) = X.c c := mem_Fx_iff_forall_apply_eq.1 ((l1_cs A).1 a) _ ⟨c, rfl⟩
  obtain ⟨ρ, rd⟩ := exists_Rd (p := p)
  choose H h using fun i => s2_mk hp hm le (fun u => j ▸ ke u) (vx i).1 rd
  choose Z z1 z2 z3 z4 z5 z6 using fun i => exists_gauss_valuation_of_sheet (h i)
  have mu {z} : z ∈ C ↔ ∀ u ∈ U.J, u z = z := ⟨fun a u b => mem_Fx_iff_forall_apply_eq.1 (j.le b) z a, fun a => mem_of_fixed_by_fx fun u b => a u (j.ge b)⟩
  have xf i {u} (a : u ∈ A.J) : u (discCoordinate₂ (v i)) = discCoordinate₂ (v i) := by
    simp only [discCoordinate₂, map_mul, map_sub, cs a, mem_Fx_iff_forall_apply_eq.1 ((vx i).1.2.1 a) _ rfl]
  have xc i : discCoordinate₂ (v i) ∈ C := mc.2 fun u a _ => xf i a
  refine ⟨cv_empty_of_j_eq_fx j, RingEquiv.ext fun c => X.c.injective ((d.2 c).symm.trans ((d0 _).trans (cs om c))), fun z => ⟨d0 z ▸ nm (ij om), s0 z ▸ nm ig⟩,
    fun z a => ⟨(dk _ _).trans (mc.1 a _ (pow_mem om _) (by rw [ck, pow_succ, ZMod.natCast_self])), ?_⟩,
    ⟨t, mc.2 fun u a _ => mem_Fx_iff_forall_apply_eq.1 (jt a) t rfl, ht, (d0 t).trans (mem_Fx_iff_forall_apply_eq.1 (jt om) t rfl), (s0 t).trans gt⟩, r, Z, rk, fun i => ⟨fun i' k e => ?_, ?_, _, xc i, _, mu.2 fun u => (h i).yj, z1 i, z2 i, z3 i, (d0 _).trans (xf i om), ?_⟩⟩
  · have b := (cj (u := o⁻¹) ig).1.2 (inv_mem om)
    have := mc.1 a _ (mul_mem b om) (by rw [hm.1 _ b _ om, (cj ig).2, vertexHom_map_inv hm om, neg_add_cancel])
    show s.1.1 (d.1.1 z) = d.1.1 (s.1.1 z)
    rw [d0, d0, s0, s0]
    exact o.symm_apply_eq.1 (g.symm_apply_eq.1 this)
  · simp only [dk] at e
    have bc : (v i).b - 1 ∈ C := sub_mem (mu.2 fun u a => (h i).sh.2.2.1 u ((h i).uh a)) (one_mem _)
    obtain ⟨W, w, ⟨a1, a2⟩, a3, a4⟩ := z5 i' _ ((o ^ k) ((v i).b - 1)) ((e _ (xc i)).2 (by simpa using ((Z i).valuation_le_one_iff _).1 ((z1 i 0).2 (by simp)).le))
      (Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem.2 ((Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem.1 (z4 i)).imp (fun q => by rw [q, map_zero]) fun q => by rwa [← map_inv₀, e _ (inv_mem bc)]))
    obtain ⟨Y, rfl⟩ : ∃ Y, o ^ k • Y = W := ⟨_, smul_inv_smul _ W⟩
    have y : IsPlaceTrivialOnConstants ℚ_[p] Y := by simpa using Pl_smul_valuationSubring w.1.1 (o ^ k)⁻¹
    rw [apply_mem_smul_valuationSubring_iff] at a1 a3
    rw [ev_smul_apply_of_fixes_c y (cs (pow_mem om k))] at a2 a4 <;> try assumption
    exact (vx i).2.1 i' _ (pow_mem om k) Y (place_mem_of_discCoordinate_norm_le_one (h i).sh.1 y a1 a2 a3 a4) w
  · obtain ⟨u, a, b, e⟩ := (vx i).2.2
    refine ⟨_, e, fun z n q => ?_⟩
    have := NeZero.mk (mul_ne_zero (pow_ne_zero m pp.ne_zero) pp.ne_zero)
    have k := pow_mem om (χ u).val
    have f := mc.1 ((nm (ij (inv_mem a))).2 ((nm ig).2 n)) _ (mul_mem (inv_mem k) a) (by rw [hm.1 _ (inv_mem k) _ a, vertexHom_map_inv hm k, ck, ZMod.natCast_zmod_val, neg_add_cancel])
    convert ((z6 i _ 0 (by rw [map_mul, res_eq_one_of_mem_J (inv_mem a), one_mul]; exact ig.2.1) b).2 z (mu.1 n) q).2 rfl using 3
    refine (d ^ (χ u).val).1.1.symm_apply_eq.2 ?_
    rw [dk]
    exact (s0 z).trans <| (o ^ (χ u).val).symm_apply_eq.1 ((congrArg _ (u.apply_symm_apply _).symm).trans f)
  obtain ⟨b, n, n0, ac⟩ := s5_ac hm (vx i).1 (pow_mem om (p ^ m)) (by rw [ck, nsmul_eq_mul, ← Nat.cast_mul, mul_comm, ZMod.natCast_self]) (by
    rw [ck, ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (pow_pos pp.pos m) (lt_mul_of_one_lt_right (pow_pos pp.pos m) pp.one_lt))
  refine ⟨⟨(-(n : ZMod p)⁻¹).val, ?_⟩, fun z a q => dk _ z ▸ ((z6 i _ n b.2.1 ac).2 z (mu.1 a) q).1⟩
  obtain ⟨e, he⟩ := (ZMod.natCast_eq_zero_iff (n * (-(n : ZMod p)⁻¹).val + 1) p).1 (by
    simp [mul_inv_cancel₀ (mt (ZMod.natCast_eq_zero_iff n p).1 n0)])
  generalize (-(n : ZMod p)⁻¹).val = k at he
  have l : (Z i).valuation (p : X.Ω) < 1 := Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem.2 (.inr fun q => by
    rw [← map_natCast X.c, ← map_inv₀, (z1 i _).1, norm_inv, ← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap', Padic.norm_p, inv_inv] at q
    exact q.not_gt (Nat.one_lt_cast.2 pp.one_lt))
  have l' : (Z i).valuation ((p * e : ℕ) : X.Ω) < 1 := by
    rw [Nat.cast_mul, map_mul]; exact (mul_le_of_le_one_right' (((Z i).valuation_le_one_iff _).2 (natCast_mem _ e))).trans_lt l
  rw [dk, pow_mul]
  convert (Z i).valuation.map_sub_lt (z6 i _ _ (ij (pow_mem (pow_mem om _) k)).2.1 (ac_pow_mul ac k)).1 l' using 2
  rw [← he]; push_cast; ring
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
