import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part22

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter Multiplicative ProPGrothendieck.CurveTowers.F
variable {p : ℕ} [Fact p.Prime] {Y : Su p} {r : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Y.Q) {G : Type} [AddCommGroup G] {ρ : Y.Q → G} {F : Y.Q → G → ℤ_[p]} {n : ℤ_[p]}
theorem exists_closed_subgroup_mem_iff_forall_dvd (f : ∀ g h x, n ∣ F (g * h) x - (F g x + F h (x - ρ g))) (c : ∀ x, Continuous (F · x)) : ∃ H : Subgroup Y.Q, IsClosed (H : Set Y.Q) ∧ ∀ g, g ∈ H ↔ ∀ x, n ∣ F g x := by
  have o : ∀ x, n ∣ F 1 x := fun x => by simpa using f 1 1 (x + ρ 1)
  refine ⟨⟨⟨⟨{g | ∀ x, n ∣ F g x}, fun {g h} a b x => by simpa using dvd_add (f g h x) (dvd_add (a x) (b (x - ρ g)))⟩, o⟩, fun {g} a x => by
    simpa using dvd_sub (dvd_sub (o (x + ρ g)) (a (x + ρ g))) (f g g⁻¹ (x + ρ g))⟩, ?_, fun _ => Iff.rfl⟩
  change IsClosed {g | ∀ x, n ∣ F g x}
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun x => IsClosed.preimage (t := {z | n ∣ z}) (c x) ?_
  convert (isCompact_range (continuous_const_mul n)).isClosed using 1
  exact Set.ext fun _ => exists_congr fun _ => eq_comm
theorem k1_ext (f : ∀ g h x, n ∣ F (g * h) x - (F g x + F h (x - ρ g))) (c : ∀ x, Continuous (F · x)) (a : ∀ g ∈ ({S.a 0, S.b 0} : Set _), ∀ x, n ∣ F g x) (h : ∀ (i : Fin r) x, F (S.c i.succ (ofAdd 1)) x = 0) (g x) : n ∣ F g x := by
  obtain ⟨H, k, m⟩ := exists_closed_subgroup_mem_iff_forall_dvd f c
  exact (m g).1 (m2_top S H k ((m _).2 (a _ (.inl rfl))) ((m _).2 (a _ (.inr rfl))) (fun i => (m _).2 fun x => h i x ▸ dvd_zero n) g) x
theorem k1_hom {E : Y.Q → ℤ_[p]} (f : ∀ g h, n ∣ E (g * h) - (E g + E h)) (c : Continuous E) (a : ∀ g ∈ ({S.a 0, S.b 0} : Set _), n ∣ E g) (h : ∀ i : Fin r, E (S.c i.succ (ofAdd 1)) = 0) (g) : n ∣ E g :=
  k1_ext S (ρ := fun _ => (0 : ℤ)) (F := fun g _ => E g) (fun g h _ => f g h) (fun _ => c) (fun g m _ => a g m) (fun i _ => h i) g 0
variable (ρ F) in
def K1e (H : AddSubgroup G) : Prop := (∀ g h x, F (g * h) x = F g x + F h (x - ρ g)) ∧ (∀ x, Continuous (F · x)) ∧ (∀ g x, ∀ z ∈ H, F g (x + z) = F g x) ∧ ∀ (i : Fin r) x, F (S.c i.succ (ofAdd 1)) x = 0
variable {H : AddSubgroup G}
theorem k1_sh [TopologicalSpace G] [IsTopologicalAddGroup G] (m : ∀ g h, ρ (g * h) = ρ g + ρ h) (c : Continuous ρ) (o : IsOpen (H : Set G)) (α : Y.Q → G → ℤ_[p]) (a : ∀ g x, ∀ z ∈ H, α g (x + z) = α g x) :
    ∃ F, K1e S ρ F H ∧ ∀ g ∈ ({S.a 0, S.b 0} : Set _), ∀ x, F g x = α g x := by
  have r1 : ρ 1 = 0 := by simpa using m 1 1
  let _ : MulAction Y.Q (G ⧸ H) :=
    { smul := fun g x => x + ρ g
      one_smul := fun x => show x + ρ 1 = x by simp [r1]
      mul_smul := fun g h x => show x + ρ _ = x + ρ h + ρ g by rw [m, QuotientAddGroup.mk_add, add_assoc, add_comm (ρ g : G ⧸ H)] }
  have := QuotientAddGroup.discreteTopology o
  have : ContinuousSMul Y.Q (G ⧸ H) := ⟨continuous_snd.add (QuotientAddGroup.continuous_mk.comp (c.comp continuous_fst))⟩
  obtain ⟨F, f, fc, fa, fb, f3⟩ := m2_sh S (X := G ⧸ H) (fun x => ofAdd (α (S.a 0) x.out)) fun x => ofAdd (α (S.b 0) x.out)
  have k : ∀ g (x : G), α g (x : G ⧸ H).out = α g x := fun g x => by
    obtain ⟨z, e⟩ := QuotientAddGroup.mk_out_eq_add H x
    rw [e, a g x z z.2]
  refine ⟨fun g x => toAdd (F g x), ⟨fun g h x => ?_, fun x => continuous_toAdd.comp ((continuous_apply _).comp fc), fun g x z b => by simp only [QuotientAddGroup.mk_add_of_mem x b], fun i x => by simp [f3]⟩, ?_⟩
  · beta_reduce
    rw [f, toAdd_mul, sub_eq_add_neg, neg_eq_of_add_eq_zero_right ((m g g⁻¹).symm.trans (by rw [mul_inv_cancel, r1]))]
    rfl
  · rintro _ (rfl | rfl) x
    · simp only [fa, k, toAdd_ofAdd]
    · simp only [fb, k, toAdd_ofAdd]
variable {S} (f : K1e S ρ F H)
include f
theorem cocycle_conj_eq_translate {d} (m : ρ d ∈ H) (g x) : F (g⁻¹ * d * g) x = F d (x + ρ g) := by
  have := f.1 g (g⁻¹ * d * g) (x + ρ g)
  rw [← mul_assoc, mul_inv_cancel_left, f.1, sub_eq_add_neg, f.2.2.1 _ _ _ (neg_mem m), add_sub_cancel_right] at this
  linear_combination -this
theorem k1_cl (O : Subgroup Y.Q) (o : IsOpen (O : Set Y.Q)) (m : ∀ d, d ∈ O ↔ ρ d ∈ H) (k : ∀ (i : Fin r) q, ρ (cu S i.succ q) = 0) :
    ∃ e : O →* Multiplicative ℤ_[p], Continuous e ∧ KillsSubgroup (MarkPowerSubgroup S 0) e ∧ ∀ d, toAdd (e d) = F d 0 := by
  let e : O →* Multiplicative ℤ_[p] := .mk' (fun d => ofAdd (F d 0)) fun a b => by
    rw [← ofAdd_add, Subgroup.coe_mul, f.1, sub_eq_add_neg, f.2.2.1 _ _ _ (neg_mem ((m _).1 a.2))]
  have c : Continuous e := continuous_ofAdd.comp ((f.2.1 0).comp continuous_subtype_val)
  refine ⟨e, c, m2_kl S ⟨O, o⟩ e c 0 fun i q => ⟨pow_mem ((m _).2 (k i q ▸ zero_mem H)) _, congrArg ofAdd ?_⟩, fun _ => rfl⟩
  have := cocycle_conj_eq_translate f (d := S.c i.succ (ofAdd 1)) (by simpa [cu] using show ρ (cu S i.succ 1) ∈ H from k i 1 ▸ zero_mem H) q⁻¹ 0
  simpa [cu, f.2.2.2] using this
omit f
variable (p) in
theorem exists_padicInt_floor_functions : ∃ (f : ℕ → ℤ_[p] → ℤ_[p]) (c : ℤ_[p]), (∀ x, f 0 x = x) ∧ ∀ k x, (∀ z, f k (x + p ^ k * z) = f k x + z) ∧ ∑ i : Fin p, f (k + 1) (x + (i * p ^ k : ℕ)) = f k x + c := by
  choose f hf using fun x : ℤ_[p] => g2_as x 1
  have p0 : (p : ℤ_[p]) ≠ 0 := NeZero.ne _
  have a : ∀ x z, f (x + p * z) = f x + z := fun x z => mul_left_cancel₀ p0 (by
    have e : (x + p * z).appr 1 = x.appr 1 := Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff _ _ _).1 (show PadicInt.toZModPow 1 _ = PadicInt.toZModPow 1 _ by
      rw [map_add, map_mul, map_natCast, show (p : ZMod (p ^ 1)) = 0 from (ZMod.natCast_eq_zero_iff _ _).2 (by simp), zero_mul, add_zero])) (PadicInt.appr_lt _ _) (PadicInt.appr_lt _ _)
    have := hf (x + p * z)
    rw [e] at this
    linear_combination hf x - this)
  have b : ∀ n : ℕ, ∑ i ∈ Finset.range p, f (n + i) = n + ∑ i ∈ Finset.range p, f i := fun n => by
    induction n with
    | zero => simp
    | succ n o =>
      have := (Finset.sum_range_succ' (fun i => f (n + i)) p).symm.trans (Finset.sum_range_succ _ p)
      have e := a n 1
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, mul_one, ← add_assoc, add_right_comm _ _ (1 : ℤ_[p])] at this e ⊢
      linear_combination this + e + o
  have c : ∀ k x z, f^[k] (x + p ^ k * z) = f^[k] x + z := fun k => by
    induction k with
    | zero => simp
    | succ k o => exact fun x z => by rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ, mul_assoc, o, a]
  refine ⟨fun k => f^[k], ∑ i ∈ Finset.range p, f i, fun _ => rfl, fun k x => ⟨c k x, ?_⟩⟩
  simp only [Function.iterate_succ_apply', Nat.cast_mul, Nat.cast_pow, mul_comm _ ((p : ℤ_[p]) ^ k), c]
  generalize f^[k] x = y
  rw [Fin.sum_univ_eq_sum_range fun i => f (y + i), Finset.sum_congr rfl fun (i : ℕ) _ => show f (y + i) = f (y.appr 1 + i) + f y by rw [← a]; congr 1; linear_combination hf y, Finset.sum_add_distrib, b]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  linear_combination -hf y
variable (p) in
def padicPairSubgroup (k j : ℕ) : AddSubgroup (ℤ_[p] × ℤ_[p]) := (Ideal.span {(p : ℤ_[p]) ^ k}).toAddSubgroup.prod (Ideal.span {(p : ℤ_[p]) ^ j}).toAddSubgroup
theorem k1_m {k j z} : z ∈ padicPairSubgroup p k j ↔ (p : ℤ_[p]) ^ k ∣ z.1 ∧ (p : ℤ_[p]) ^ j ∣ z.2 := and_congr Ideal.mem_span_singleton Ideal.mem_span_singleton
theorem k1_o (k j) : IsOpen (padicPairSubgroup p k j : Set (ℤ_[p] × ℤ_[p])) := by
  have : ∀ k, IsOpen (Ideal.span {(p : ℤ_[p]) ^ k} : Set ℤ_[p]) := fun k => by rw [← PadicInt.ker_toZModPow]; exact (MeasureValuedCocycles.isLocallyConstant_toZModPow₉ k).isOpen_fiber 0
  exact (this k).prod (this j)
variable (S) in
theorem k1_grp {ρ : Y.Q → ℤ_[p] × ℤ_[p]} (m : ∀ g h, ρ (g * h) = ρ g + ρ h) (c : Continuous ρ) (z : ∀ i : Fin r, ρ (S.c i.succ (ofAdd 1)) = 0) : ∃ F : ℕ → Y.Q → ℤ_[p] × ℤ_[p] → ℤ_[p],
    (∀ k, K1e S ρ (F k) (padicPairSubgroup p k 1) ∧ (∀ g, F k g 0 = ∑ i : Fin p, F (k + 1) g (0 + (((i * p ^ k : ℕ) : ℤ_[p]), 0))) ∧ ∀ a, ∃ W, K1e S ρ W (padicPairSubgroup p k 0) ∧ ∀ d, ρ d ∈ padicPairSubgroup p k 1 → (p : ℤ_[p]) ∣ W d 0 - (F k d (0 + (a, 0)) - F k d 0)) ∧
      (∀ g h, (p : ℤ_[p]) ∣ F 0 (g * h) 0 - (F 0 g 0 + F 0 h 0 - 2 * (ρ g).2 * (ρ h).1)) ∧ ∀ g ∈ ({S.a 0, S.b 0} : Set _), (p : ℤ_[p]) ∣ F 0 g 0 + (ρ g).1 * (ρ g).2 := by
  obtain ⟨f, κ, f0, hf⟩ := exists_padicInt_floor_functions p
  have f1 : ∀ x z, f 1 (x + p * z) = f 1 x + z := by simpa using fun x => (hf 1 x).1
  choose F e b using fun k => k1_sh S m c (k1_o k 1) (fun g x => (f k x.1 - f k (x.1 - (ρ g).1)) * (2 * (x.2 - p * f 1 x.2) - (ρ g).2)) fun g x ⟨u, w⟩ o => by
    obtain ⟨⟨u, rfl : _ = _⟩, w, rfl : _ = _⟩ := k1_m.1 o
    simp only [Prod.fst_add, Prod.snd_add, add_sub_right_comm x.1, (hf _ _).1]
    ring
  refine ⟨F, fun k => ⟨e k, fun g => ?_, fun a => ?_⟩, fun g h => ?_, fun g o => ?_⟩
  · refine sub_eq_zero.1 (zero_dvd_iff.1 (k1_ext S (ρ := ρ) (F := fun g x => F k g x - ∑ i : Fin p, F (k + 1) g (x + (((i * p ^ k : ℕ) : ℤ_[p]), 0))) (fun g h x => zero_dvd_iff.2 ?_)
      (fun x => ((e _).2.1 _).sub (continuous_finsetSum _ fun _ _ => (e _).2.1 _)) (fun g o x => zero_dvd_iff.2 ?_) (fun i x => by simp [(e _).2.2.2]) g 0))
    · simp only [(e _).1, Finset.sum_add_distrib, add_sub_right_comm x]
      ring
    · simp only [b _ g o, Prod.fst_add, Prod.snd_add, add_zero, add_sub_right_comm x.1, ← Finset.sum_mul, Finset.sum_sub_distrib, (hf _ _).2]
      ring
  · obtain ⟨W, w, wb⟩ := k1_sh S m c (k1_o k 0) (fun g x => -(ρ g).2 * (f k (x.1 + a) - f k x.1 + (f k (x.1 - (ρ g).1 + a) - f k (x.1 - (ρ g).1)))) fun g x ⟨u, w⟩ o => by
      obtain ⟨u, rfl : _ = _⟩ := (k1_m.1 o).1
      simp only [Prod.fst_add, add_sub_right_comm x.1, add_right_comm _ _ a, (hf _ _).1]
      ring
    let γ : ℤ_[p] × ℤ_[p] → ℤ_[p] := fun x => 2 * (f k (x.1 + a) - f k x.1) * (x.2 - p * f 1 x.2)
    have pe : ∀ x, ∀ z ∈ padicPairSubgroup p k 1, γ (x + z) = γ x := fun x ⟨u, w⟩ o => by
      obtain ⟨⟨u, rfl : _ = _⟩, w, rfl : _ = _⟩ := k1_m.1 o
      simp only [γ, Prod.fst_add, Prod.snd_add, add_right_comm _ _ a, (hf _ _).1]
      ring
    have cγ : Continuous γ := IsLocallyConstant.continuous ((IsLocallyConstant.iff_exists_open _).2 fun x => ⟨(· - x) ⁻¹' padicPairSubgroup p k 1, (k1_o k 1).preimage (by fun_prop), by simp, fun y o => by simpa using pe x _ o⟩)
    refine ⟨W, w, fun d o => ?_⟩
    have := k1_ext S (ρ := ρ) (n := p) (F := fun g x => W g x - (F k g (x + (a, 0)) - F k g x) + (γ x - γ (x - ρ g))) (fun g h x => ⟨0, by
      simp only [(e _).1, w.1, add_sub_right_comm x, m, sub_add_eq_sub_sub x]
      ring⟩) (fun x => ((w.2.1 _).sub (((e _).2.1 _).sub ((e _).2.1 _))).add (by fun_prop)) (fun g o x => ⟨2 * (f k (x.1 - (ρ g).1 + a) - f k (x.1 - (ρ g).1)) * (f 1 (x.2 - (ρ g).2) - f 1 x.2), by
      simp only [b _ g o, wb g o, γ, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, add_zero, add_sub_right_comm x.1]
      ring⟩) (fun i x => by simp [(e _).2.2.2, w.2.2.2, z]) d 0
    rwa [sub_eq_add_neg 0, pe _ _ (neg_mem o), sub_self, add_zero] at this
  · have := k1_ext S (ρ := ρ) (n := p) (F := fun h x => F 0 h (x - ρ g) - F 0 h x + 2 * (ρ g).2 * (ρ h).1) (fun h h' x => ⟨0, by
      simp only [(e _).1, sub_right_comm x (ρ g), m, Prod.fst_add]
      ring⟩) (fun x => (((e _).2.1 _).sub ((e _).2.1 _)).add (by fun_prop)) (fun h o x => ⟨2 * (ρ h).1 * (f 1 x.2 - f 1 (x.2 - (ρ g).2)), by
      simp only [b _ h o, f0, Prod.fst_sub, Prod.snd_sub]
      ring⟩) (fun i x => by simp [(e _).2.2.2, z]) h 0
    convert this using 1
    rw [(e 0).1]
    ring
  · exact ⟨-2 * (ρ g).1 * f 1 0, by simp only [b _ g o, f0, Prod.fst_zero, Prod.snd_zero]; ring⟩
end ProPGrothendieck.CurveTowers.A.P
