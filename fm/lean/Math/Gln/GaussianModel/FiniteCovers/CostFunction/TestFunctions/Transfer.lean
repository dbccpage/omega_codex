import Gln.GaussianModel.FiniteCovers.CostFunction.TestFunctions.InductionStep

noncomputable section
namespace FiniteCoverTheory.Cost.Tests
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Set Filter Function Plane.Band Entropy

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {G : Gauss P.c.C} [Fact (G.sites ⊆ P.sitesᶜ)]
  {Ω A S X α : Type} {D N : ℕ} {η : ℝ}

@[simps] def spill [AddCommGroup X] (l : Lens Ω (A × X)) (k : S → X) : Equiv.Perm (Ω × S) :=
  ⟨fun s => (l.set ((l.get s.1).1, (l.get s.1).2 + k s.2) s.1, s.2), fun s => (l.set ((l.get s.1).1, (l.get s.1).2 - k s.2) s.1, s.2),
    fun _ => by simp, fun _ => by simp⟩

@[simps] def spills [AddCommGroup X] (l : Lens Ω (A × X)) (k : S → X) : Perms Z (Ω × S) := ⟨fun _ => spill l k, .const _⟩

def push (M : Model G (A × (Fin D → ZMod N))) {f : Z → A → Fin D → ℤ} (h : Stepwise f) : P.Gates := M.gates (records (h.comp fun f s j => ((f s j : ℤ) : ZMod N)))

def Blurred {B : P.Band} (M : Model G (A × (Fin D → ZMod N))) (Y : B.BandFlag) (η : ℝ) : Prop :=
  ∀ ⦃f : Z → A → Fin D → ℤ⦄ (h : Stepwise f), (∀ z s j, |f z s j| ≤ 10) → moves (push M h) Y ≤ η

def high (q : ℕ) (x : Fin D → ZMod N) (j : Fin D) : ℕ := (x j).val / q

theorem given_high_le [NeZero N] {q : ℕ} (p : 0 < q) : given id (high (D := D) (N := N) q) ≤ D * Real.logb 2 q :=
  (given_pi_le_mul (b := Real.logb 2 q) fun j => by
    refine (given_le_of_carry (fun x : Fin D → ZMod N => (x j).val % q) fun x y e f => ?_).trans ?_
    · exact ZMod.val_injective _ (Nat.ext_div_mod (congrFun e j) f)
    · exact (ent_le_of_mem (s := .range q) fun _ => Finset.mem_range.2 (Nat.mod_lt _ p)).trans_eq (by simp)).trans_eq (by simp)

theorem Forgets.blurred [NeZero N] [Fintype A] [Nonempty A] {B : P.Band} {M : Model G (A × (Fin D → ZMod N))} {Y : B.BandFlag} {q : ℕ} {K : ℝ}
    (h : Forgets M (high q) Y K) (d : q ∣ N) (p : 0 ≤ η) (l : 80 * D * (1 + Real.logb 2 N) / √q ≤ η ^ 8) : Blurred M Y (K * η) := fun f st small => by
  refine h _ (fun _ _ => rfl) η p fun z => le_trans ?_ l
  have qp := Nat.pos_of_dvd_of_pos d (NeZero.pos N)
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have rare (j) (b : ℕ) : pr (fun s : A × (Fin D → ZMod N) => (s.2 j).val % q ∈ Finset.Ico b (b + 10)) ≤ 10 / q := by
    refine (((Lens.snd (A := A)).trans (.apply (A := fun _ : Fin D => ZMod N) j)).uniform.prob_comp_eq fun x : ZMod N => x.val % q ∈ Finset.Ico b (b + 10)).trans_le ?_
    rw [prob_eq_card, ZMod.card]
    grw [Nat.card_le_card_of_injective (fun x : {x : ZMod N // x.val % q ∈ Finset.Ico b (b + 10)} =>
      ((⟨_, Nat.div_lt_div_of_lt_of_dvd d x.1.val_lt⟩ : Fin (N / q)), (⟨_, x.2⟩ : Finset.Ico b (b + 10)))) fun x y e =>
        Subtype.ext (ZMod.val_injective _ (Nat.ext_div_mod (congrArg (·.1.1) e) (congrArg (·.2.1) e)))]
    rw [Nat.card_prod, Nat.card_eq_finsetCard]; exact le_of_eq (by simp [d]; field_simp)
  have same (s : A × (Fin D → ZMod N)) (j) (n : ¬((s.2 j).val % q ∈ Finset.Ico 0 (0 + 10) ∨ (s.2 j).val % q ∈ Finset.Ico (q - 10) (q - 10 + 10))) :
      (s.2 j - f z s.1 j).val / q = (s.2 j).val / q := by
    have a := abs_le.1 (small z s.1 j)
    have b := Nat.div_add_mod (s.2 j).val q
    have c := Nat.mod_lt (s.2 j).val qp
    have e := (Nat.mul_le_mul_left q (Nat.div_lt_div_of_lt_of_dvd d (s.2 j).val_lt)).trans (Nat.mul_div_le ..)
    simp only [Finset.mem_Ico, Nat.mul_succ] at n e
    have : ((s.2 j - f z s.1 j).val : ℤ) = (s.2 j).val - f z s.1 j := by
      rw [show s.2 j - f z s.1 j = ((s.2 j).val - f z s.1 j : ℤ) by simp, ZMod.val_intCast, Int.emod_eq_of_lt] <;> omega
    exact Nat.div_eq_of_lt_le (by rw [mul_comm]; omega) (by rw [mul_comm, Nat.mul_succ]; omega)
  have main (j) : gap (fun s : A × (Fin D → ZMod N) => (s.2 j - f z s.1 j).val / q) (fun s => (s.2 j).val / q) ≤ 40 * (1 + Real.logb 2 N) / √q := by
    have r := (prob_or_le₃ _ _).trans (add_le_add (rare j 0) (rare j (q - 10)))
    have m (x : ZMod N) : x.val / q ∈ Finset.range N := Finset.mem_range.2 ((Nat.div_le_self ..).trans_lt x.val_lt)
    refine (add_le_add (given_le_of_rare _ N1 r (fun s s' a b e => by rwa [same s j a, same s' j b]) fun _ => ⟨.range N, by simp, fun _ _ => m _⟩)
      (given_le_of_rare _ N1 r (fun s s' a b e => by rwa [← same s j a, ← same s' j b]) fun _ => ⟨.range N, by simp, fun _ _ => m _⟩)).trans ?_
    obtain ⟨y, y1, e⟩ : ∃ y ≥ (1 : ℝ), q = y ^ 2 := ⟨√q, Real.one_le_sqrt.2 (by exact_mod_cast qp), by simp⟩
    have : √(10 / y ^ 2 + 10 / y ^ 2) ≤ 5 / y := Real.sqrt_le_iff.2 ⟨by positivity, by field_simp; norm_num⟩
    grw [e, this, Real.sqrt_sq (by linarith)]; field_simp; nlinarith [Real.logb_nonneg one_lt_two N1]
  refine (mul_le_mul_of_nonneg_left ((gap_pi_le _ _).trans (Finset.sum_le_sum fun j _ => main j)) two_pos.le).trans_eq (by simp; ring)

theorem exists_steady [NeZero N] [Finite Ω] [Nonempty Ω] [Nonempty A] {B : P.Band} {M : Model G Ω} {l : Lens Ω (A × (Fin D → ZMod N))} {Y : B.BandFlag} {v : Z → A → α} (u : M.Uses Y)
    (st : Stepwise v) (kn : Knows N M Y (fun z s => v z (l.get s).1) η) (bl : Blurred (M.restrict l) Y η) (p : 0 < η) :
    ∃ (S : Type) (_ : Fintype S) (_ : Nonempty S) (M' : Model G (Ω × S)) (Y' : B.BandFlag), M'.restrict .fst = M ∧
      (∀ Q : B.BandFlag → Prop, (∀ X X', Q X → Q X' → Q (mid X X')) → (∀ k, Q (M'.gates (spills l k) • Y)) → Q Y') ∧
      ∀ ⦃f : Z → A → Fin D → ℤ⦄ (h : Stepwise f), (∀ z, B.ψ z ≠ 0 → ∀ s s', v z s = v z s' → ∀ j, |f z s j - f z s' j| ≤ 10) →
        moves (push (M.restrict l) h) Y' ≤ 5 * η := by
  obtain ⟨r, big⟩ := exists_nat_gt ((2 * ‖Y‖ / η) ^ 2)
  have rp : (0 : ℝ) < r := lt_of_le_of_lt (by positivity) big
  obtain ⟨M, rfl⟩ := M.exists_extend (Lens.trans .fst .fst : Lens ((Ω × (Fin r → Fin D → ZMod N)) × (Fin D → ZMod N)) Ω)
  obtain ⟨s, -, h⟩ := exists_forced (Nat.cast_pos.1 rp) M (spills l id) u
  have h := (h _ rfl).2.trans (by rw [div_le_comm₀ (by positivity) p]; exact Real.le_sqrt_of_sq_le big.le : _ ≤ η)
  let H : Submonoid P.Gates := ⟨⟨range fun k => (M.restrict .fst).gates (spills l k), by
    rintro _ _ ⟨k, rfl⟩ ⟨k', rfl⟩; exact ⟨k' + k, (congrArg _ (perms_ext (by simp [add_assoc]))).trans (map_mul (M.restrict .fst).gates ..)⟩⟩,
      0, (congrArg _ (perms_ext (by simp))).trans (map_one (M.restrict .fst).gates)⟩
  have mem : ∀ g ∈ s.map fun i => ((M.restrict .fst).restrict (.prod .id (.apply i))).gates (spills l id), g ∈ H := List.forall_mem_map.2 fun i _ =>
    ⟨(· i), by rw [(M.restrict .fst).gates_restrict]; exact congrArg _ (perms_ext (by simp [Lens.apply]))⟩
  generalize s.map _ = gs at h mem
  refine ⟨_, inferInstance, inferInstance, M.restrict .fst, force gs Y, rfl, fun Q m k => force_induction m fun t l => ?_, fun f sf near => ?_⟩
  · obtain ⟨_, e⟩ := list_prod_mem fun g m => mem g (l.subset m); exact e ▸ k _
  have s₀ := st.map₂ sf fun v f s j => (f (invFun v (v (l.get s).1)) j : ZMod N)
  have s₁ := st.map₂ sf fun v f s j => max (-10) (min 10 (f s j - f (invFun v (v s)) j))
  have a := (moves_force_le (gs := gs) (fun g m => by
    obtain ⟨k, rfl⟩ := mem g m; simp only [Model.gates_restrict]; exact Commute.map (perms_ext (by simp)) _) Y).trans
      (kn (M.restrict (.prod .fst .id)) (restrict_prod_fst ..) s₀ fun z _ _ _ e => by dsimp only at e ⊢; rw [e])
  have b := (moves_force_le (gs := gs) (fun g m => by
    obtain ⟨k, rfl⟩ := mem g m; simp only [push, Model.gates_restrict]; exact Commute.map (perms_ext (by simp [add_right_comm])) _) Y).trans
      (bl s₁ fun _ _ _ => abs_le.2 (by omega))
  generalize force gs Y = Y' at *
  set x := (M.restrict (.prod .fst .id)).gates (spills l id) with hx
  set y := (M.restrict (.prod .fst .id)).gates (records s₀) with hy
  rw [moves, gate_smul_congr (h := y⁻¹ * x * y * x⁻¹ * push ((M.restrict (.trans .fst .fst)).restrict l) s₁) Y' fun z n => ?_]
  · grw [← moves, moves_mul, moves_mul, moves_mul, moves_mul, moves_inv, moves_inv]; linarith
  have (s : A) (j : Fin D) : max (-10) (min 10 (f z s j - f z (invFun (v z) (v z s)) j)) = f z s j - f z (invFun (v z) (v z s)) j := by
    have := abs_le.1 (near z n s _ (invFun_eq ⟨s, rfl⟩).symm j); omega
  simp only [hx, hy, push, Model.gates_restrict, ← map_inv, ← map_mul]
  refine congrArg M.gate (Equiv.ext fun s => ?_)
  simp [this]; congr 2; ext; simp; ring

theorem abs_transfer_le {a : ℕ} {ζ : ℂ} (n : ζ ≠ 0) (Δ B : Arr a) (φ : ℝ) : |sigma (Δ * B) - coord Δ origin * φ| ≤
    (a + 1) ^ 2 * (‖(monom ζ⁻¹ : Arr a)‖ * ‖err (monom ζ) Δ‖ * ‖B‖) + ‖Δ‖ * ‖∑ k, monom ζ⁻¹ k * B k - φ‖ := by
  have : sigma (Δ * B) - coord Δ origin * φ = sigma (monom ζ⁻¹ * err (monom ζ) Δ * B) + coord Δ origin * (∑ k, monom ζ⁻¹ k * B k - φ).re := by
    rw [err_apply, mul_sub, ← mul_assoc, monom_inv_mul n, one_mul, sub_mul, mul_smul_one, smul_mul_assoc, map_sub, map_smul, sigma_eq_re (monom _ * B)]
    simp only [Complex.sub_re, Complex.ofReal_re, Pi.mul_apply, smul_eq_mul]; ring
  grw [this, abs_add_le, abs_sigma_le, abs_mul, abs_coord_le, Complex.abs_re_le_norm, norm_mul_le, norm_mul_le]

variable (G) in
theorem transfer [Linear Z] [P.HasInfinity] (T : Target P) (a : ℕ) : ∃ C > 0, ∀ {D N : ℕ} [NeZero N] {Ω A I : Type} [Finite Ω] [Nonempty Ω] [Nonempty A] [Fintype I] {M : Model G Ω}
    {l : Lens Ω (A × (Fin D → ZMod N))} {Y : T.B.BandFlag} {ω : A → I → Arr a} {φ : I → Fin D → Z → ℝ} {f : Z → A → Fin D → ℤ} {c b x B K e η : ℝ} (h : Fine 2 x f),
    M.Uses Y → T.FunctionalBoundedBy c Y → ‖Y‖ ≤ b → KnowsErrors N M Y (l.get · |>.1) ω e η → Blurred (M.restrict l) Y η → (∀ i j, T.IsPolynomial a K (φ i j)) →
    (∀ z, T.B.ψ z ≠ 0 → ∀ s j, |f z s j - ∑ i, coord (ω s i) origin * φ i j z| ≤ 2) → (∀ s i, ‖ω s i‖ ≤ B) → 1 ≤ b → 1 ≤ x → 0 < η → 5 * η ≤ x⁻¹ ^ 4 →
    Fintype.card I * D ≤ (2 : ℝ) ^ x → K ∈ Icc 1 (2 ^ x) → 0 ≤ e → 2 * B * 2⁻¹ ^ x ≤ e → Fintype.card I * (C * K * e) ≤ 1 →
      ∃ (S : Type) (_ : Fintype S) (_ : Nonempty S) (M' : Model G (Ω × S)) (Y' : T.B.BandFlag), M'.restrict .fst = M ∧
        (∀ Q : T.B.BandFlag → Prop, (∀ X X', Q X → Q X' → Q (mid X X')) → (∀ k, Q (M'.gates (spills l k) • Y)) → Q Y') ∧ ‖Y'‖ ≤ b ∧
          T.FunctionalBoundedBy (c + C * b) (push (M.restrict l) h.1 • Y') := by
  obtain ⟨C, Cp, tr⟩ := T.bounded_gate_smul_of_dist_le a
  refine ⟨max C ((a + 1) ^ 2 * Real.exp (1 / 2) ^ (2 * a) * C + 1), by positivity, ?_⟩
  intro D N _ Ω A I _ _ _ _ M l Y ω φ f c b x B K e η fine u ch nY ⟨v, st, kn, er⟩ bl poly near size b1 x1 ηp ηx card K1 e0 Be small
  obtain ⟨S, _, _, M', Y', ext, hull, steady⟩ := exists_steady u st kn bl ηp
  have nY : ‖Y'‖ ≤ b := by simpa using hull (d2 · 0 ≤ b) (fun _ _ => d2_mid_le_of) fun _ => by simpa using nY
  refine ⟨S, ‹_›, ‹_›, M', Y', ext, hull, nY, (tr c b x K _ Y' (I × Fin D) (fun i => φ i.1 i.2)
    (fun B => (M.restrict l).gate (record fun s j => ⌊∑ i, sigma (ω s i * B (i, j))⌋)) (hull _ (fun _ _ => .mid) fun _ => ch.bounded_smul_of_gate_const fun _ _ => rfl) nY b1 x1
    (fine.comp fun f => (M.restrict l).gate (record fun s j => f s j)) (by simpa using card) K1.1 K1.2 (fun _ => poly _ _) (fun _ => Model.model_gate_mem_gate _ _)
    fun R h sR eq hR => ?_).mono (by grw [← le_max_left])⟩
  have sδ := sR.map₂ fine.1 fun B f s j => ⌊∑ i, sigma (ω s i * B (i, j))⌋ - f s j
  have : h = push (M.restrict l) fine.1 * push (M.restrict l) sδ := by
    rw [push, push, ← map_mul]
    exact Subtype.ext (funext fun z => (eq z).trans (congrArg (M.restrict l).gate (Equiv.ext fun s => Prod.ext rfl (funext fun j => by simp; ring))))
  rw [this, mul_smul, dist_gate_smul]
  refine (steady sδ fun z n s s' k j => (Int.cast_le (R := ℝ)).1 ?_).trans ηx
  have m := mem_zone n le_rfl
  have : |∑ i, (sigma ((ω s i - ω s' i) * R z (i, j)) - coord (ω s i - ω s' i) origin * φ i j z)| ≤ 1 := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_).trans (by rwa [nsmul_eq_mul]))
    have K0 : 0 ≤ K := by linarith [K1.1]
    grw [abs_transfer_le (chi_ne m.1), (hR z n (i, j)).2, er z n s s' k i, (pi_norm_le_iff_of_nonempty _).2 (hR z n (i, j)).1,
      norm_monom_le (norm_chi_le m).2 (by simp), norm_sub_le, size, size, ← le_max_right]
    linarith [le_mul_of_one_le_left e0 K1.1]
  simp only [sub_mul, map_sub, Pi.sub_apply, Finset.sum_sub_distrib, abs_le] at this
  have p (s) := Int.floor_le (∑ i, sigma (ω s i * R z (i, j))); have q (s) := Int.lt_floor_add_one (∑ i, sigma (ω s i * R z (i, j)))
  push_cast; rw [abs_le]; constructor <;> linarith [abs_le.1 (near z n s j), abs_le.1 (near z n s' j), p s, p s', q s, q s']

end FiniteCoverTheory.Cost.Tests
