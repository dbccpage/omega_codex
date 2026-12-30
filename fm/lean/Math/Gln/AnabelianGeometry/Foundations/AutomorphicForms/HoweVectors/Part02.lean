import Gln.AnabelianGeometry.Foundations.AutomorphicForms.HoweVectors.CosetRepresentatives
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ}

theorem congruent_one_mul {V : P ka K} {n : ℤ} {x y : GL (Fin k) K} (hx : Cong V n x) (hy : Cong V n y) : Cong V n (x * y) := by
  simpa using cong_inv_mul (cong_inv₂ hx) hy

theorem local_global_hecke_holds : LevelOffBadSetForLocalGroups := by
  intro ka K Om _ _ _ _ gen K0 om ψ k fr pi S N H hpi hN hH
  have := fr.1
  have := fr.2.2.1
  have hB : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K := FunctionFieldLFunctionRoots.base_holds ka K fr.2.1
  have fQ : {c : Fam ka K (k + 1) ⧸ AdelicCongruenceSubgroup (k + 1) N | IsInPrincipalCongruenceLevel 0 c.out}.Finite :=
    (finite_cosets_out_mem_of_relIndex_ne_zero (relIndex_adelicCongruenceSubgroup_ne_zero hB hN)).subset fun c hc => (mem_congruenceSubgroup_iff_level _ _).2 hc
  have hm : ∀ z : S, ∃ m : ℤ, ∀ h ∈ H z, ∀ i j, z.1.1.valuation (h.val i j) ≤ z.1.1.valuation (pi z : K) ^ (-m) := fun z => by
    obtain ⟨b, b0, hb⟩ := (hH z z.2).2
    obtain ⟨D, hD⟩ := hB.2.2.2.2.1 b b0
    refine ⟨D z, fun h hh i j => ?_⟩
    have := (z.1.1.valuation_le_one_iff _).2 (hb h hh i j)
    rw [zpow_neg, ← hD z _ (hpi z), ← mul_one _⁻¹, le_inv_mul_iff₀ (zero_lt_iff.2 (by simpa using b0)), ← map_mul]
    exact this
  choose m hm using hm
  let T : Set ((Fin (k + 1) → B.HDiv ka K) × (Fam ka K (k + 1) ⧸ AdelicCongruenceSubgroup (k + 1) N)) := {x | (∀ i V, V ∉ S → x.1 i V = 0) ∧ IsInPrincipalCongruenceLevel 0 x.2.out ∧
    (∀ V, V ∉ S → Cong V (N V) (x.2.out V)) ∧ ∀ z ∈ S, ∃ n, ∃ h ∈ H z, Lo.Up n ∧ tp pi x.1 z * x.2.out z = n * h}
  have loc : ∀ x ∈ T, ∀ z : S, ∑ i, x.1 i z = 0 ∧ ∀ i, x.1 i z ∈ Set.Icc (m z - (k + 1 : ℕ) * m z) (m z) := fun x hx z => by
    obtain ⟨n, h, hh, hn, e⟩ := hx.2.2.2 z z.2
    exact torus_exponent_sum_eq_zero_and_mem_Icc (hpi z) (hm z) (hx.2.1 z).1 hh hn e
  have fT : T.Finite := by
    refine Set.Finite.of_injOn (f := fun x => ((fun i (z : S) => x.1 i z), x.2)) (fun x hx => ?_) (fun x hx y hy e => ?_)
      ((Set.Finite.pi' fun _ : Fin (k + 1) => Set.Finite.pi' fun z : S => Set.finite_Icc (m z - (k + 1 : ℕ) * m z) (m z)).prod fQ)
    · exact ⟨fun i z => (loc x hx z).2 i, hx.2.1⟩
    · refine Prod.ext (funext fun i => Finsupp.ext fun V => ?_) (Prod.ext_iff.1 e).2
      by_cases q : V ∈ S
      · exact congrFun (congrFun (Prod.ext_iff.1 e).1 i) ⟨V, q⟩
      · rw [hx.1 i V q, hy.1 i V q]
  have dT : ∀ x ∈ T, hd x.1 (k + 1) = 0 := fun x hx => by
    have : ∑ i, x.1 i = 0 := Finsupp.ext fun V => by
      rw [Finsupp.finset_sum_apply]
      by_cases q : V ∈ S
      · exact (loc x hx ⟨V, q⟩).1
      · exact Finset.sum_eq_zero fun i _ => hx.1 i V q
    have := congrArg (B.degHom ka K) this
    rw [map_sum, map_zero] at this
    exact (Finset.sum_congr rfl fun i _ => if_pos i.2).trans this
  have u1 : Lo.Up (1 : GL (Fin (k + 1)) K) := fun a b _ => by simp [Matrix.one_apply]
  have q0 : 0 < Nat.card ka := Nat.card_pos
  refine ⟨∑ x ∈ fT.toFinset, (Nat.card ka : ℚ) ^ de x.1, Finset.sum_pos (fun _ _ => zpow_pos (by exact_mod_cast q0) _)
    ⟨(0, ((1 : Fam ka K (k + 1)) : _ ⧸ AdelicCongruenceSubgroup (k + 1) N)), fT.mem_toFinset.2 ?_⟩, fun d F au hu hF fin => ?_⟩
  · obtain ⟨j, hj, e⟩ := exists_adelicCongruence_out_eq_mul N (1 : Fam ka K (k + 1))
    rw [one_mul] at e
    refine ⟨fun _ _ _ => rfl, ?_⟩
    dsimp only
    rw [e]
    exact ⟨fun V => cong_zero_of_mem_Kx (hj V).1, fun V _ => hj V, fun z hz => ⟨1, j z, (hH z hz).1 _ (hj z), u1,
      congrArg (· * j z) (torusPow_eq_one_of_forall_eq_zero _ fun _ => rfl)⟩⟩
  have fP : {x : (Fin (k + 1) → B.HDiv ka K) × (Fam ka K (k + 1) ⧸ AdelicCongruenceSubgroup (k + 1) N) |
      hd x.1 (k + 1) = d ∧ IsInPrincipalCongruenceLevel 0 x.2.out ∧ F (tp pi x.1 * x.2.out) ≠ 0}.Finite :=
    (fin.prod fQ).subset fun x hx => ⟨⟨hx.1, _, hx.2.1, hx.2.2⟩, hx.2.1⟩
  have fR : {x : (Fin (k + 1) → B.HDiv ka K) × (Fam ka K (k + 1) ⧸ AdelicCongruenceSubgroup (k + 1) N) |
      ((∀ i, ∀ z ∈ S, x.1 i z = 0) ∧ hd x.1 (k + 1) = d) ∧ (IsInPrincipalCongruenceLevel 0 x.2.out ∧ ∀ z ∈ S, Cong z (N z) (x.2.out z)) ∧
        F (tp pi x.1 * x.2.out) ≠ 0}.Finite := fP.subset fun x hx => ⟨hx.1.2, hx.2.1.1, hx.2.2⟩
  have e1 := finsum_mul_finsum_eq_sum_toFinset (fun a => hd a (k + 1) = d) _ fQ (fun a => (Nat.card ka : Om) ^ de a) (fun a c => F (tp pi a * c.out)) fP
  have e2 := finsum_mul_finsum_eq_sum_toFinset (fun a => (∀ i, ∀ z ∈ S, a i z = 0) ∧ hd a (k + 1) = d)
    (fun c : _ ⧸ AdelicCongruenceSubgroup (k + 1) N => IsInPrincipalCongruenceLevel 0 c.out ∧ ∀ z ∈ S, Cong z (N z) (c.out z)) (fQ.subset fun c hc => hc.1)
    (fun a => (Nat.card ka : Om) ^ de a) (fun a c => F (tp pi a * c.out)) fR
  unfold TorusDivisorSum DoubleCosetMass.hk
  simp only [SetLike.mem_coe, mem_congruenceSubgroup_iff_level]
  refine e1.trans (Eq.trans ?_ (congrArg _ e2.symm))
  push_cast
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  let w (x y : Fam ka K (k + 1)) : Fam ka K (k + 1) := fun V => if V ∈ S then x V else y V
  have w1 : ∀ x y, ∀ V ∈ S, w x y V = x V := fun _ _ _ h => if_pos h
  have w2 : ∀ x y, ∀ V ∉ S, w x y V = y V := fun _ _ _ h => if_neg h
  have wK : ∀ x y, IsInPrincipalCongruenceLevel 0 x → IsInPrincipalCongruenceLevel 0 y → IsInPrincipalCongruenceLevel 0 (w x y : _ ⧸ AdelicCongruenceSubgroup (k + 1) N).out := fun x y hx hy V => by
    obtain ⟨j, hj, e⟩ := exists_adelicCongruence_out_eq_mul N (w x y)
    rw [e]
    refine cong_zero_of_mem_Kx (mul_mem ?_ (hj V).1)
    by_cases q : V ∈ S
    · rw [w1 _ _ _ q]; exact (hx V).1
    · rw [w2 _ _ _ q]; exact (hy V).1
  have ad : ∀ a (x : Fam ka K (k + 1)), IsInPrincipalCongruenceLevel 0 x → IsAdelicFamily (tp pi a * x) := fun a x hx =>
    adelic_mul (adelic_torus_power _ _) (ad_of_forall_mem_Kx fun V => (hx V).1)
  have val : ∀ t ∈ T, ∀ (a : Fin (k + 1) → B.HDiv ka K) y, (∀ i, ∀ z ∈ S, a i z = 0) → IsInPrincipalCongruenceLevel 0 y → (∀ z ∈ S, Cong z (N z) (y z)) →
      F (tp pi (t.1 + a) * (w t.2.out y : _ ⧸ AdelicCongruenceSubgroup (k + 1) N).out) = F (tp pi a * y) := fun t ht a y ha hy hy' => by
    obtain ⟨j, hj, e⟩ := exists_adelicCongruence_out_eq_mul N (w t.2.out y)
    refine eq_of_local_unipotent_coset_and_congruent au hu (ad _ _ hy) S (fun g a z hz => (hF g a z hz).2) _ (ad _ _ (wK _ _ ht.2.1 hy)) (fun z hz => ?_) fun V hV => ?_
    · obtain ⟨n, h, hh, hn, e'⟩ := ht.2.2.2 z hz
      refine ⟨n, (y z)⁻¹ * h * j z, mul_mem (mul_mem (inv_mem ((hH z hz).1 _ (hy' z hz))) hh) ((hH z hz).1 _ (hj z)), hn, ?_⟩
      have a1 : tp pi (t.1 + a) z = tp pi t.1 z := by simp [tp, ha _ z hz]
      have a2 : tp pi a z = 1 := torusPow_eq_one_of_forall_eq_zero _ fun i => ha i z hz
      rw [e]
      simp only [Pi.mul_apply, a1, a2, w1 _ _ _ hz]
      rw [← mul_assoc, e']
      group
    · have a1 : tp pi (t.1 + a) V = tp pi a V := by simp [tp, ht.1 _ V hV]
      rw [e]
      simpa [a1, w2 _ _ _ hV, mul_assoc] using hj V
  refine (Finset.sum_bij (fun x _ => (x.1.1 + x.2.1, (w x.1.2.out x.2.2.out : _ ⧸ AdelicCongruenceSubgroup (k + 1) N))) ?_ ?_ ?_ ?_).symm
  all_goals simp only [Finset.mem_product, Set.Finite.mem_toFinset]
  · rintro ⟨t, r⟩ ⟨ht, hr⟩
    refine ⟨?_, wK _ _ ht.2.1 hr.2.1.1, (val t ht _ _ hr.1.1 hr.2.1.1 hr.2.1.2).trans_ne hr.2.2⟩
    rw [divisor_partial_sum_add, dT t ht, zero_add]
    exact hr.1.2
  · rintro ⟨t, r⟩ ⟨ht, hr⟩ ⟨t', r'⟩ ⟨ht', hr'⟩ e
    obtain ⟨ea, eq⟩ := Prod.ext_iff.1 e
    have eq := adelicCongruenceSubgroup_quotient_eq_iff.1 eq
    have et : t.1 = t'.1 := funext fun i => Finsupp.ext fun V => by
      by_cases q : V ∈ S
      · simpa [hr.1.1 i V q, hr'.1.1 i V q] using DFunLike.congr_fun (congrFun ea i) V
      · rw [ht.1 i V q, ht'.1 i V q]
    refine Prod.ext (Prod.ext et ?_) (Prod.ext (add_left_cancel (a := t.1) (ea.trans (congrArg (· + r'.1) et.symm))) ?_)
    all_goals
      refine (QuotientGroup.out_eq' _).symm.trans (Eq.trans (adelicCongruenceSubgroup_quotient_eq_iff.2 fun V => ?_) (QuotientGroup.out_eq' _))
      have := eq V
      by_cases q : V ∈ S
    · rwa [w1 _ _ _ q, w1 _ _ _ q] at this
    · exact cong_inv_mul (ht.2.2.1 V q) (ht'.2.2.1 V q)
    · exact cong_inv_mul (hr.2.1.2 V q) (hr'.2.1.2 V q)
    · rwa [w2 _ _ _ q, w2 _ _ _ q] at this
  · rintro ⟨a, c⟩ ⟨h1, h2, h3⟩
    have k1 : IsInPrincipalCongruenceLevel 0 (1 : Fam ka K (k + 1)) := fun V => cong_one₂ V _
    obtain ⟨j, hj, e⟩ := exists_adelicCongruence_out_eq_mul N (w c.out 1)
    obtain ⟨j', hj', e'⟩ := exists_adelicCongruence_out_eq_mul N (w 1 c.out)
    have ht : ((fun i => (a i).filter (· ∈ S), (w c.out 1 : _ ⧸ AdelicCongruenceSubgroup (k + 1) N)) : _ × _) ∈ T := by
      refine ⟨fun i V hV => Finsupp.filter_apply_neg _ _ hV, wK _ _ h2 k1, fun V hV => ?_, fun z hz => ?_⟩
      · dsimp only
        rw [e]
        simpa [w2 _ _ _ hV] using hj V
      · obtain ⟨n, h, hh, hn, q⟩ := (hF _ (ad _ _ h2) z hz).1 h3
        refine ⟨n, h * j z, mul_mem hh ((hH z hz).1 _ (hj z)), hn, ?_⟩
        dsimp only
        rw [e, ← mul_assoc, ← q]
        simp [tp, hz, w1 _ _ _ hz, mul_assoc]
    have ea : ((fun i => (a i).filter (· ∈ S)) + fun i => (a i).filter (· ∉ S)) = a :=
      funext fun i => Finsupp.filter_pos_add_filter_neg _ _
    have ec : (w (w c.out 1 : _ ⧸ AdelicCongruenceSubgroup (k + 1) N).out (w 1 c.out : _ ⧸ AdelicCongruenceSubgroup (k + 1) N).out : _ ⧸ AdelicCongruenceSubgroup (k + 1) N) = c := by
      refine Eq.trans (adelicCongruenceSubgroup_quotient_eq_iff.2 fun V => ?_).symm (QuotientGroup.out_eq' c)
      rw [e, e']
      by_cases q : V ∈ S
      · simpa [w1 _ _ _ q] using hj V
      · simpa [w2 _ _ _ q] using hj' V
    have r1 : ∀ i, ∀ z ∈ S, (a i).filter (· ∉ S) z = 0 := fun i z hz => Finsupp.filter_apply_neg _ _ (not_not.2 hz)
    have r2 : ∀ z ∈ S, Cong z (N z) ((w 1 c.out : _ ⧸ AdelicCongruenceSubgroup (k + 1) N).out z) := fun z hz => by
      rw [e']
      simpa [w1 _ _ _ hz] using hj' z
    have v := val _ ht _ _ r1 (wK _ _ k1 h2) r2
    dsimp only at v
    rw [ea, ec] at v
    refine ⟨(_, (_, _)), ⟨ht, ⟨r1, ?_⟩, ⟨wK _ _ k1 h2, r2⟩, v ▸ h3⟩, Prod.ext ea ec⟩
    have := divisor_partial_sum_add (fun i => (a i).filter (· ∈ S)) (fun i => (a i).filter (· ∉ S)) (k + 1)
    rw [ea, dT _ ht, zero_add] at this
    exact this.symm.trans h1
  · rintro ⟨t, r⟩ ⟨ht, hr⟩
    rw [val t ht _ _ hr.1.1 hr.2.1.1 hr.2.1.2, modulus_degree_add, zpow_add₀ (by exact_mod_cast q0.ne'), mul_assoc]
end PadicSections.G.FunctionFieldLanglands.B2
