import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.DeterminantWeights
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.NormalizedGraphs.ConjugationGraph.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
theorem isContinuousActionFixing_conj {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {q : Q} (m : q ∈ O) : ActsByScalars p O (MulAut.conj q) := fun ψ => ⟨ψ.1 q, fun c z => ⟨-c q, fun u o => by
  have a := (z.2.2.2 1 O.one_mem 1 O.one_mem).2
  have b := (z.2.2.2 q m _ (inv_mem m)).2
  rw [mul_one, z.2.2.1] at a
  rw [mul_inv_cancel] at b
  simp only [Pi.sub_apply, Function.comp_apply, MulAut.conj_apply, Pi.smul_apply, smul_eq_mul]
  rw [(z.2.2.2 _ (mul_mem m o) _ (inv_mem m)).2, (z.2.2.2 _ m _ o).1, (z.2.2.2 _ m _ o).2]
  linear_combination (-ψ.1 u) * b - ψ.1 u * a⟩⟩
theorem determinantWeightStatement_of (e2 : E2) : DeterminantWeightStatement := by
  intro p pp X hp Q _ _ _ _ _ _ A tg na cs f W ρ cρ hn
  obtain ⟨-, uq, g1, g2⟩ := galoisActionAndLayers_holds p X hp Q A tg
  obtain ⟨N, hN⟩ := j_mk p X hp Q A tg na cs
  obtain ⟨-, ⟨O, o1, o2⟩, -⟩ := g1 N
  obtain ⟨r, x, r1, fr⟩ := (g2 na cs).2 O
  obtain ⟨g, n, a, b, y, -, -, n4, mc⟩ := hN _ o1 r x o2 r1 fr
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have nm : ∀ U : Subgroup Q, SubgroupLayerCondition U → U.Normal := fun U h => ⟨fun u m q => (h (MulAut.conj q) (IsTopologicalGroup.continuous_conj q) u).2 m⟩
  obtain ⟨my, ch⟩ := exists_torsion_character_with_cusp_values exponentialLogarithm_ec_holds hp mc.1
  have pz : ∀ m, IsPrimitiveRoot (X.ζ m : ℂ_[p]) (p ^ m) := fun m => (X.ep m).1.map_of_injective (algebraMap (Qb p) ℂ_[p]).injective
  have z0 : ∀ m, (X.ζ m : ℂ_[p]) ≠ 0 := fun m => (pz m).ne_zero (pow_ne_zero _ pp.out.ne_zero)
  have zk : ∀ k, (X.ζ (k + 1) : ℂ_[p]) ^ p ^ k = X.ζ 1 := fun k => by
    induction k with
    | zero => simp
    | succ k h => rw [pow_succ', pow_mul, ← h, ← (X.ep (k + 1)).2]; exact congrArg (· ^ p ^ k) (map_pow (algebraMap (Qb p) ℂ_[p]) _ _).symm
  obtain ⟨η, h1, h2⟩ := ch 1 (Fin.cons (X.ζ 1 : ℂ_[p])⁻¹ (Fin.cons (X.ζ 1) 1)) (Fin.cases (pz 1).inv.pow_eq_one (Fin.cases (pz 1).pow_eq_one fun _ => one_pow _)) (by simp [z0])
  obtain ⟨K, hK⟩ := d1_ker O η.2.1 h2
  obtain ⟨-, ⟨U0, u1, u2⟩, -⟩ := g1 K.toOpenSubgroup
  obtain ⟨d, x', -, u3⟩ := (g2 na cs).2 U0
  obtain ⟨M, hM⟩ := exists_mem_conj_eq_of_nearly_central U0
  have nr : HoldsNearIdentity₃ X fun s => ∀ κ, A.IsCompatibleAutomorphismPair s κ → (∃ σ ∈ ρ.ker, σ.1 = X.res s) → IsTrivialOnHoms p U0.toSubgroup κ → ActsByScalars p U0.toSubgroup κ := by
    refine nearOne_mono (nearOne_and hn (g1 M).1) fun s ⟨n1, κ, gκ, t⟩ κ' gk hσ _ => ?_
    obtain rfl := uq s _ _ gκ gk
    obtain ⟨q, rfl⟩ := n1 κ gκ hσ
    obtain ⟨v, mv, ev⟩ := hM q t
    exact ev ▸ isContinuousActionFixing_conj mv
  replace u1 : U0.toSubgroup ≤ K.toOpenSubgroup.toSubgroup := u1
  generalize U0.toSubgroup = U at u1 u2 u3 nr
  obtain ⟨e, he⟩ := u3.2.1 ⟨U, u3.1⟩
  obtain ⟨k, k1, k2⟩ := ((topDigitManyTranslates_holds p ((d + 1 + f) ^ 2) pp.out hp).and (eventually_ge_atTop e)).exists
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
    exact_mod_cast kernelDimension_holds p X hp Q A _ r x r1 fr g _ a b y ⟨ψ.1 ^ j.1.val, character_pow₂ ψ.2.1 _, fun u o => by
      rw [Pi.pow_apply, ψ.2.2 u o, zero_pow fun z => a4 (by rw [z, pow_zero])]⟩ (k + 1) (fun i => (j.1 * c i).val) tg (nm _ o2) mc
      ⟨k + 1, fun u o => (pow_right_comm ..).trans (by rw [a1 u o, one_pow])⟩ ⟨_, m, a4⟩ fun i => ⟨ZMod.val_lt _, by
        change ψ.1 (y i) ^ j.1.val * E (j.1 * c i) = 1
        conv_lhs => rw [← ZMod.natCast_zmod_val j.1, ← nsmul_eq_mul, E.map_nsmul_eq_pow, ZMod.natCast_zmod_val, ← mul_pow, a3, one_pow]⟩
  have q0 : (p : ℚ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 pp.out.ne_zero)
  refine (k1 (fun j => (2 * j.val - (j * (1 + p ^ k)).val - (j * (1 - p ^ k)).val) / p ^ (k + 1)) fun j => mul_div_cancel₀ _ q0).not_ge
    ((congrArg Matrix.rank (Matrix.ext fun i j => ?_)).trans_le (e2 p X hp Q A _ r x r1 fr tg (nm _ o2) U _ x' f W ρ cρ (fun u o => (hK u (u1 o)).1) u2 u3 nr (k + 1) ζ ξ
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
