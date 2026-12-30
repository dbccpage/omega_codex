import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.KernelLemma.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.AffineCocycle

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {ψ ψ' : Q → ℂ_[p]}
theorem character_mul₂ (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0) (z' : NodalCurveWithGroup.IsCharacterCocyclePair O ψ' 0) : NodalCurveWithGroup.IsCharacterCocyclePair O (ψ * ψ') 0 :=
  ⟨z.1.mul z'.1, continuousOn_const, by simp [z.2.2.1, z'.2.2.1], fun a h b k => ⟨by simp only [Pi.mul_apply, (z.2.2.2 a h b k).1, (z'.2.2.2 a h b k).1]; ring, by simp⟩⟩
theorem character_pow₂ (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0) (n : ℕ) : NodalCurveWithGroup.IsCharacterCocyclePair O (ψ ^ n) 0 := by
  induction n with
  | zero => exact pow_zero ψ ▸ d1_zero O
  | succ n h => exact pow_succ ψ n ▸ character_mul₂ h z
theorem character_list_prod (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0) (l : List Q) (h : ∀ u ∈ l, u ∈ O) : ψ l.prod = (l.map ψ).prod := by
  induction l with
  | nil => exact z.2.2.1
  | cons a l k =>
    have m := List.forall_mem_cons.1 h
    rw [List.prod_cons, (z.2.2.2 a m.1 _ (list_prod_mem m.2)).1, k m.2, List.map_cons, List.prod_cons]
theorem exists_torsion_character_with_cusp_values (ec : CharactersCocyclesFromValues) [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (hp : p ≠ 2) {g n : ℕ} {a b : Fin g → Q} {y : Fin (n + 2 + 1) → Q}
    (h : IsSurfaceMarking p O a b y) : (∀ k, y k ∈ O) ∧ ∀ m (d : Fin (n + 2 + 1) → ℂ_[p]), (∀ k, d k ^ p ^ m = 1) → ∏ k, d k = 1 → ∃ ψ : CharacterSpace₂ p O, (∀ k, ψ.1 (y k) = d k) ∧ ∀ u ∈ O, ψ.1 u ^ p ^ m = 1 := by
  obtain ⟨e1, -, -, e2, -⟩ := ec p Q O (g + g + (n + 1)) _ hp (by omega) h.1
  obtain ⟨⟨-, -, z, hz, -⟩, r⟩ := h
  have m : ∀ i, Fin.append (Fin.append a b) (y ∘ Fin.succ) i ∈ O := fun i => hz i ▸ (z i).2
  have ma : ∀ i, a i ∈ O := fun i => by simpa using m (.castAdd _ (.castAdd _ i))
  have mb : ∀ i, b i ∈ O := fun i => by simpa only [Fin.append_left, Fin.append_right] using m (.castAdd _ (.natAdd _ i))
  have my : ∀ i : Fin (n + 2), y i.succ ∈ O := fun i => by simpa using m (.natAdd _ i)
  have mc : ∀ u ∈ List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹, u ∈ O := List.forall_mem_ofFn_iff.2 fun i =>
    mul_mem (mul_mem (mul_mem (ma i) (mb i)) (inv_mem (ma i))) (inv_mem (mb i))
  have m0 : ∀ k, y k ∈ O := Fin.cases (by
    have := r ▸ O.one_mem
    rwa [rel, List.ofFn_succ (f := y), List.prod_cons, mul_mem_cancel_left (list_prod_mem mc), mul_mem_cancel_right (list_prod_mem (List.forall_mem_ofFn_iff.2 my))] at this) my
  refine ⟨m0, fun k d d1 d2 => ?_⟩
  have D : ∀ i, Fin.append (1 : Fin (g + g) → ℂ_[p]) (d ∘ Fin.succ) i ^ p ^ k = 1 := fun i => Fin.addCases (by simp) (by simp [d1]) i
  obtain ⟨ψ, e⟩ := (e1 _).1 fun i => SurfaceActionWeightCriterion.norm_sub_one_lt_one_of_pow_prime_pow (D i)
  have ey : ∀ i : Fin (n + 2), ψ.1 (y i.succ) = d i.succ := fun i => by simpa using congrFun e (Fin.natAdd (g + g) i)
  have z := ψ.2.1
  refine ⟨ψ, Fin.cases ?_ ey, ((e2 1 _ (d1_zero O)).2.2.2 _ 0 (character_pow₂ z (p ^ k)) (funext fun i => (congrArg (· ^ p ^ k) (congrFun e i)).trans (D i)) rfl).1⟩
  have iv : ∀ u ∈ O, ψ.1 u * ψ.1 u⁻¹ = 1 := fun u o => by rw [← (z.2.2.2 u o _ (inv_mem o)).1, mul_inv_cancel, z.2.2.1]
  have c1 : ψ.1 (rel a b) = 1 := by
    rw [rel, character_list_prod z _ mc, List.map_ofFn, List.prod_ofFn]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [Function.comp_apply, (z.2.2.2 _ (mul_mem (mul_mem (ma i) (mb i)) (inv_mem (ma i))) _ (inv_mem (mb i))).1, (z.2.2.2 _ (mul_mem (ma i) (mb i)) _ (inv_mem (ma i))).1,
      (z.2.2.2 _ (ma i) _ (mb i)).1]
    linear_combination ψ.1 (b i) * ψ.1 (b i)⁻¹ * iv _ (ma i) + iv _ (mb i)
  have := congrArg ψ.1 r
  rw [rel, (z.2.2.2 _ (list_prod_mem mc) _ (list_prod_mem (List.forall_mem_ofFn_iff.2 m0))).1, z.2.2.1, character_list_prod z _ (List.forall_mem_ofFn_iff.2 m0), List.map_ofFn, List.prod_ofFn,
    Fin.prod_univ_succ] at this
  rw [Fin.prod_univ_succ] at d2
  simp only [Function.comp_apply, ey] at this
  change ψ.1 (rel a b) * _ = _ at this
  rw [c1] at this
  linear_combination d 0 * this - ψ.1 (y 0) * d2
end
theorem deepLayersGood_of (hP : CharactersCocyclesFromValues ∧ RingLawsAndGerms ∧ FX ∧ SmallGrowthVanishing ∧ FreeLineConnected ∧ TT ∧ SL ∧ RestrictionCompositionFormRules ∧ InfiniteZerosVanishing ∧ OrderOfZeroOfForms ∧ F1 ∧ F3 ∧ FZ ∧ ExistsUnramifiedContinuousMap ∧ GaloisActionAndLayers) (mk : MarkingStatement) (cw : KernelDimension) (cb : TopDigitManyTranslates) (e1 : E1) : DeepLayersGood := by
  intro p pp X hp Q _ _ _ _ _ _ A tg na cs
  obtain ⟨ec, -, -, -, -, -, -, -, -, -, -, -, -, -, ga⟩ := hP
  obtain ⟨-, -, g1, g2⟩ := ga p X hp Q A tg
  obtain ⟨N, hN⟩ := mk p X hp Q A tg na cs
  obtain ⟨-, ⟨O, o1, o2⟩, -⟩ := g1 N
  obtain ⟨r, x, r1, fr⟩ := (g2 na cs).2 O
  obtain ⟨g, n, a, b, y, -, -, n4, mc⟩ := hN _ o1 r x o2 r1 fr
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have nm : ∀ U : Subgroup Q, SubgroupLayerCondition U → U.Normal := fun U h => ⟨fun u m q => (h (MulAut.conj q) (IsTopologicalGroup.continuous_conj q) u).2 m⟩
  obtain ⟨my, ch⟩ := exists_torsion_character_with_cusp_values ec hp mc.1
  have pz : ∀ m, IsPrimitiveRoot (X.ζ m : ℂ_[p]) (p ^ m) := fun m => (X.ep m).1.map_of_injective (algebraMap (Qb p) ℂ_[p]).injective
  have z0 : ∀ m, (X.ζ m : ℂ_[p]) ≠ 0 := fun m => (pz m).ne_zero (pow_ne_zero _ pp.out.ne_zero)
  have zk : ∀ k, (X.ζ (k + 1) : ℂ_[p]) ^ p ^ k = X.ζ 1 := fun k => by
    induction k with
    | zero => simp
    | succ k h => rw [pow_succ', pow_mul, ← h, ← (X.ep (k + 1)).2]; exact congrArg (· ^ p ^ k) (map_pow (algebraMap (Qb p) ℂ_[p]) _ _).symm
  obtain ⟨η, h1, h2⟩ := ch 1 (Fin.cons (X.ζ 1 : ℂ_[p])⁻¹ (Fin.cons (X.ζ 1) 1)) (Fin.cases (pz 1).inv.pow_eq_one (Fin.cases (pz 1).pow_eq_one fun _ => one_pow _)) (by simp [z0])
  obtain ⟨K, hK⟩ := d1_ker O η.2.1 h2
  refine ⟨K.toOpenSubgroup, fun U u1 d x' u2 _ u3 nr => ?_⟩
  obtain ⟨e, he⟩ := u3.2.1 ⟨U, u3.1⟩
  obtain ⟨k, k1, k2⟩ := ((cb p ((d + 1) ^ 2) pp.out hp).and (eventually_ge_atTop e)).exists
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ pp.out.ne_zero⟩
  let E := AddChar.zmodChar _ (pz (k + 1)).pow_eq_one
  have E1 : E 1 = X.ζ (k + 1) := by simpa using AddChar.zmodChar_apply' (pz (k + 1)).pow_eq_one 1
  have Ek : E (p ^ k) = X.ζ 1 := by simpa [zk] using AddChar.zmodChar_apply' (pz (k + 1)).pow_eq_one (p ^ k)
  obtain ⟨ζ, s1, s2⟩ := ch (k + 1) (fun i => E (-(Fin.cons 1 (Fin.cons 1 (Fin.cons (-2) 0)) : _ → ZMod _) i)) (fun i => by rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul, E.map_zero_eq_one])
    (by simp [Fin.prod_univ_succ, ← AddChar.map_add_eq_mul]; norm_num)
  let ξ : CharacterSpace₂ p O.toSubgroup := ⟨ζ.1 * η.1, character_mul₂ ζ.2.1 η.2.1, fun u o => by simp [ζ.2.2 u o]⟩
  have t2 : ∀ u ∈ O.toSubgroup, ξ.1 u ^ p ^ (k + 1) = 1 := fun u o => by
    rw [show ξ.1 u = ζ.1 u * η.1 u from rfl, mul_pow, s2 u o, add_comm k, pow_add, pow_mul, h2 u o, one_pow, one_mul]
  have eq : Set.EqOn ζ.1 ξ.1 U := fun u o => by rw [show ξ.1 u = ζ.1 u * η.1 u from rfl, (hK u (u1 o)).2, mul_one]
  have := nm U u2
  have w1 : y 0 ^ p ^ e ∈ U := he ▸ U.pow_index_mem _
  have w2 : ζ.1 (y 0 ^ p ^ e) ≠ 1 := fun o => by
    rw [← List.prod_replicate, character_list_prod ζ.2.1 _ fun u m => List.eq_of_mem_replicate m ▸ my 0, List.map_replicate, List.prod_replicate, s1, Fin.cons_zero, E.map_neg_eq_inv, E1] at o
    have := (Nat.pow_dvd_pow_iff_le_right pp.out.one_lt).1 ((pz (k + 1)).inv.dvd_of_pow_eq_one _ o)
    omega
  have key : ∀ (ψ : CharacterSpace₂ p O.toSubgroup) (c : _ → ZMod (p ^ (k + 1))) (j : (ZMod (p ^ (k + 1)))ˣ), (∀ u ∈ O.toSubgroup, ψ.1 u ^ p ^ (k + 1) = 1) → ψ.1 (y 0 ^ p ^ e) ≠ 1 → (∀ i, ψ.1 (y i) * E (c i) = 1) →
      (p : ℚ) ^ (k + 1) * Module.finrank ℂ_[p] (A.Fi O.toSubgroup x (ψ.1 ^ j.1.val)) = p ^ (k + 1) * g + ∑ i, ((j.1 * c i).val : ℚ) := fun ψ c j a1 a2 a3 => by
    have m := pow_mem (my 0) (p ^ e)
    have a4 : ψ.1 (y 0 ^ p ^ e) ^ j.1.val ≠ 1 := fun o => a2 ((pow_eq_one_iff_of_coprime (ZMod.val_coe_unit_coprime j)).1 ⟨o, a1 _ m⟩)
    exact_mod_cast cw p X hp Q A _ r x r1 fr g _ a b y ⟨ψ.1 ^ j.1.val, character_pow₂ ψ.2.1 _, fun u o => by
      rw [Pi.pow_apply, ψ.2.2 u o, zero_pow fun z => a4 (by rw [z, pow_zero])]⟩ (k + 1) (fun i => (j.1 * c i).val) tg (nm _ o2) mc
      ⟨k + 1, fun u o => (pow_right_comm ..).trans (by rw [a1 u o, one_pow])⟩ ⟨_, m, a4⟩ fun i => ⟨ZMod.val_lt _, by
        change ψ.1 (y i) ^ j.1.val * E (j.1 * c i) = 1
        conv_lhs => rw [← ZMod.natCast_zmod_val j.1, ← nsmul_eq_mul, E.map_nsmul_eq_pow, ZMod.natCast_zmod_val, ← mul_pow, a3, one_pow]⟩
  have q0 : (p : ℚ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 pp.out.ne_zero)
  refine (k1 (fun j => (2 * j.val - (j * (1 + p ^ k)).val - (j * (1 - p ^ k)).val) / p ^ (k + 1)) fun j => mul_div_cancel₀ _ q0).not_ge
    ((congrArg Matrix.rank (Matrix.ext fun i j => ?_)).trans_le (e1 p X hp Q A _ r x r1 fr tg (nm _ o2) U _ x' (fun u o => (hK u (u1 o)).1) u2 u3 nr (k + 1) ζ ξ
      (fun u o => ⟨s2 u o, t2 u o⟩) eq ⟨_, w1, w2⟩))
  have b1 := key ζ _ (i * j) s2 w2 fun i => by rw [s1, ← E.map_add_eq_mul, neg_add_cancel, E.map_zero_eq_one]
  have b2 := key ξ (Fin.cons (1 + p ^ k) (Fin.cons (1 - p ^ k) (Fin.cons (-2) 0))) (i * j) t2 (eq w1 ▸ w2) fun i => by
    rw [show ξ.1 (y i) = ζ.1 (y i) * η.1 (y i) from rfl, s1, h1, ← Ek, ← E.map_neg_eq_inv]
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun _ => ?_)) i <;>
      simp only [Fin.cons_zero, Fin.cons_succ, Pi.one_apply, Pi.zero_apply, mul_one, ← AddChar.map_add_eq_mul] <;> exact (congrArg E (by ring)).trans E.map_zero_eq_one
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_one, Units.val_mul] at b1 b2
  rw [Matrix.of_apply, Matrix.of_apply, div_eq_iff q0]
  linear_combination b2 - b1
end ProPGrothendieck.HyperbolicCurves
