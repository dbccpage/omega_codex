import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.CoreDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Main

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.Y
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions
variable {p : ℕ} [Fact p.Prime] {X : Fr p}
theorem pow_mem_of_differencesVanishAtLength {N : Subgroup X.Q} {L r : ℕ} (h : DifferencesVanishAtLength N L) (u : L ≤ p ^ r) (x : X.Q) : x ^ p ^ r ∈ N := by
  classical
  let τ : Module.End (ZMod p) (X.Q → ZMod p) := LinearMap.funLeft _ _ (x * ·)
  have a : ∀ n f, IteratedDifference₂ (List.replicate n x) f = ((τ - 1) ^ n) f ∧ ∀ y, (τ ^ n) f y = f (x ^ n * y) := fun n f => by
    induction n with
    | zero => simp [IteratedDifference₂]
    | succ n i => exact ⟨by rw [pow_succ', Module.End.mul_apply, ← i.1]; rfl, fun y => by rw [pow_succ', pow_succ, mul_assoc, ← i.2]; rfl⟩
  have := charP_of_injective_algebraMap' (ZMod p) (A := Module.End (ZMod p) (X.Q → ZMod p)) p
  have b := congrArg (· (fun y => if y ∈ N then 1 else 0) 1) (sub_pow_char_pow_of_commute p r (Commute.one_right τ))
  rw [← pow_sub_mul_pow (τ - 1) u, Module.End.mul_apply, ← (a L _).1, h _ (fun y q m => by simp [N.mul_mem_cancel_right m]) _ List.length_replicate] at b
  by_contra n
  simp [(a _ _).2, n] at b
theorem exists_openNormal_avoiding_closed_set {S : Set X.Q} (c : IsClosed S) {x : X.Q} (h : ∀ q : X.Q, q * x * q⁻¹ ∉ S) : ∃ O : OpenNormalSubgroup X.Q, AvoidsConjugacyClasses S O.toSubgroup x := by
  have k := (c.isCompact.prod isCompact_univ).image (show Continuous fun z : X.Q × X.Q => z.1⁻¹ * (z.2 * x * z.2⁻¹) by fun_prop)
  obtain ⟨O, o⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one k.isClosed.isOpen_compl fun ⟨z, a, e⟩ => h z.2 (inv_mul_eq_one.1 e ▸ a.1)
  exact ⟨O, fun y s a w => o w ⟨(s, y), ⟨a, trivial⟩, rfl⟩⟩
theorem nf_holds : LargeOrbitsNotFinite := by
  intro p _ X S cl go x hx U
  by_contra! h
  have pp : p.Prime := Fact.out
  obtain ⟨O, o⟩ := exists_openNormal_avoiding_closed_set cl hx
  obtain ⟨c, b⟩ := (unipotent_o2_holds p X S go O 2).exists
  obtain ⟨c', b, ob⟩ := (b.and ((unipotent_o1_holds p X).2 c)).exists
  let V := U.toSubgroup.subgroupOf X.G
  have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  have := U.toSubgroup.finiteIndex_of_finite_quotient
  obtain ⟨N, e, ly⟩ := ob (V.index + 2 * c' + 1) (by omega)
  replace b := b _ (by omega) N e x o
  generalize hm : V.index + 2 * c' + 1 = m at e ly b
  have st : ∀ u, ∀ q ∈ N.toSubgroup, X.κ u q ∈ N.toSubgroup := fun u q w => e.ge (action_mem_level_subgroup (e.le w) u)
  have := N.isNormal'
  let π := QuotientGroup.mk' N.toSubgroup
  have cj : ∀ u {y z}, IsConj (π y) (π z) → IsConj (π (X.κ u y)) (π (X.κ u z)) := fun u _ _ => (QuotientGroup.map _ _ (X.κ u).toMonoidHom (st u)).map_isConj
  let R : Subgroup X.G := ⟨⟨⟨{u | IsConj (π x) (π (X.κ u x))}, fun {u v} s t => s.trans (by simpa using cj u t)⟩, by simpa [-isConj_iff] using IsConj.refl (π x)⟩, fun {u} s => IsConj.symm (by simpa using cj u.1⁻¹ s)⟩
  have ex := pow_mem_of_differencesVanishAtLength (r := m + c') ly (by rw [pow_add, mul_comm]; exact Nat.mul_le_mul_left _ (Nat.lt_pow_self pp.one_lt).le) x
  choose n hn using fun u : V => show ∃ n : Fin (p ^ (m + c')), IsConj (π x ^ n.1) (π (X.κ u.1 x)) by
    obtain ⟨q, w⟩ := h u.1 u.2
    have := QuotientGroup.discreteTopology N.isOpen
    have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
    obtain ⟨t, w⟩ := mem_powers_iff_mem_zpowers.2 (Subgroup.topologicalClosure_minimal (t := (Subgroup.zpowers (π (q * x * q⁻¹))).comap π) _
      (Subgroup.zpowers_le.2 (Subgroup.mem_zpowers _)) ((isClosed_discrete (Subgroup.zpowers (π (q * x * q⁻¹)) : Set (X.Q ⧸ N.toSubgroup))).preimage QuotientGroup.continuous_mk) w)
    refine ⟨⟨_, Nat.mod_lt t (pow_pos pp.pos _)⟩, ?_⟩
    rw [← pow_eq_pow_mod t ((map_pow π _ _).symm.trans ((QuotientGroup.eq_one_iff _).2 ex)), ← w]
    exact isConj_iff.2 ⟨π q, by simp only [conj_pow, map_mul, map_inv]⟩
  choose t ht using QuotientGroup.mk_out_eq_mul V
  have i : Function.Injective fun s : X.G ⧸ R => ((s.out : X.G ⧸ V), n (t s.out)⁻¹) := fun s s' w => by
    obtain ⟨w, w'⟩ := Prod.mk.inj w
    rw [← s.out_eq', ← s'.out_eq']
    refine QuotientGroup.eq.2 ?_
    rw [show s.out⁻¹ * s'.out = t s.out * (t s'.out).1⁻¹ by rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← ht, ← w, ht, inv_mul_cancel_left]]
    have := cj (t s.out).1 ((hn _).symm.trans (by rw [w']; exact hn (t s'.out)⁻¹))
    rwa [← MulAut.mul_apply, ← MulAut.mul_apply, ← map_mul, ← map_mul, show ((t s.out).1 : X.E) * ((t s.out)⁻¹ : V).1 = 1 from mul_inv_cancel _, map_one] at this
  have := Finite.of_injective _ i
  have k := (Nat.le_of_dvd (mul_pos (pow_pos pp.pos _) Nat.card_pos) (b R fun u => isConj_iff.trans ((QuotientGroup.mk'_surjective _).exists.trans
    (exists_congr fun y => QuotientGroup.eq)))).trans (Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective _ i))
  rw [Nat.card_prod, Nat.card_fin, mul_left_comm, ← pow_add, show 2 * m = V.index + 1 + (c' + (m + c')) by omega, pow_add] at k
  exact ((Nat.lt_succ_self _).trans (Nat.lt_pow_self pp.one_lt)).not_ge (Nat.le_of_mul_le_mul_right k (pow_pos pp.pos _))
end ProPGrothendieck.SurfaceGroupOuterActions.K.Y
