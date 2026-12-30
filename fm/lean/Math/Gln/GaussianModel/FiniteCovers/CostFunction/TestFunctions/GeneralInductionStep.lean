import Gln.GaussianModel.FiniteCovers.CostFunction.TestFunctions.DeterminedVariables
import Gln.GaussianModel.FiniteCovers.CostFunction.Locality.Main

noncomputable section
namespace FiniteCoverTheory.Cost.Tests
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Set Filter Function Plane.Band Entropy

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {G : Gauss P.c.C} {Ω Ω' S α β κ : Type}
  [Fact (G.sites ⊆ P.sitesᶜ)] {N : ℕ} {v : Z → Ω → α} {w : Z → Ω → β} {η η' c x : ℝ} [AddCommGroup S] {gs : List P.Gates}

def recordsOf (M : Model G (Ω × S)) (a : Stepwise v) : Submonoid P.Gates where
  carrier := {g | ∃ F : (Ω → α) → Ω → S, (∀ k, (F k).FactorsThrough k) ∧ M.gates (records (a.comp F)) = g}
  one_mem' := ⟨0, fun _ _ _ _ => rfl, (congrArg _ (perms_ext (by simp))).trans (map_one M.gates)⟩
  mul_mem' := by
    rintro _ _ ⟨F, f, rfl⟩ ⟨F', f', rfl⟩
    exact ⟨F' + F, fun k _ _ e => by simp [f k e, f' k e], (congrArg _ (perms_ext (by simp [add_assoc]))).trans (map_mul M.gates ..)⟩

theorem mixed_force {B : P.Band} {M : Model G (Ω × S)} {a : Stepwise v} (h : ∀ g ∈ gs, g ∈ recordsOf M a) (X : B.BandFlag) :
    Mixed M .fst v X (force gs X) := force_induction (fun _ _ => .mid) fun s l => by
  obtain ⟨F, f, e⟩ := list_prod_mem fun g m => h g (l.subset m)
  exact e ▸ Mixed.refl.gate fun z a s x => by simpa using f _ x

abbrev Tables (N r : ℕ) (Ω : Type) := (Ω × (Fin r → Ω → ZMod N)) × (Ω → ZMod N)

theorem exists_knows [NeZero N] [Finite Ω] [Nonempty Ω] {B : P.Band} {X : B.BandFlag} {r : ℕ} (p : 0 < r) (M : Model G (Tables N r Ω)) (a : Stepwise v)
    (u : (M.restrict (.trans .fst .fst)).Uses X) : ∃ gs : List P.Gates, gs.length ≤ r ∧ (∀ g ∈ gs, g ∈ recordsOf (M.restrict .fst) a) ∧
      Knows N M (force gs X) (fun z s => v z s.1.1) (4 * ‖X‖ / √r) := by
  classical
  have := Fintype.ofFinite Ω
  obtain ⟨s, nd, h⟩ := exists_forced p M (records (a.comp (entry N))) u
  obtain ⟨u, h⟩ := h _ rfl
  refine ⟨s.map fun i => ((M.restrict .fst).restrict (.prod .id (.apply i))).gates (records (a.comp (entry N))), by simpa using nd.length_le_card,
    List.forall_mem_map.2 fun i _ => ⟨fun k s => Pi.single i (entry N k s), fun k _ _ e => by simp only [entry_factors N k e], ?_⟩, ?_⟩
  · rw [(M.restrict .fst).gates_restrict]
    refine congrArg _ (perms_ext fun z s => Prod.ext rfl (funext fun j => ?_))
    by_cases e : j = i <;> simp [e]
  generalize force _ X = Y at *
  rintro S _ _ _ M' rfl φ st f
  let g (φ : Tables N r Ω → S) := record fun s : Tables N r Ω => ∑ c, s.2 c • φ ((c, 0), 0)
  set y := ((M'.restrict .fst).restrict (.prod .fst .id)).gates (records (a.comp (entry N))) with hy
  let b := M'.gates ⟨_, st.comp g⟩
  have : moves b Y = 0 := dist_eq_zero.2 (Model.Uses.fixed (l := .trans .fst .fst) u fun _ _ _ => rfl)
  have e : moves (M'.gates (records st)) Y = moves (y⁻¹ * b * y * b⁻¹) Y := congrArg (dist · Y) (gate_smul_congr Y fun z n => by
    simp only [hy, b, Model.gates_restrict, ← map_inv, ← map_mul]
    refine congrArg M'.gate (Equiv.ext fun ⟨s, t⟩ => ?_)
    have : ∑ c, entry N (v z) s.1.1 c • φ z ((c, 0), 0) = φ z s := by
      simpa [entry, Pi.single_apply] using f z n (a := ((invFun (v z) (v z s.1.1), 0), 0)) (b := s) (invFun_eq ⟨_, rfl⟩)
    simp [g, add_smul, Finset.sum_add_distrib, this]; abel)
  rw [mul_div_assoc] at h ⊢
  linarith [moves_mul (y⁻¹ * b * y) b⁻¹ Y, moves_mul (y⁻¹ * b) y Y, moves_mul y⁻¹ b Y, moves_inv y Y, moves_inv b Y]

variable [Linear Z] {T : Target P} {M : Model G Ω} {X Y : T.B.BandFlag} {r : Nat.Primes → Z → Ω → κ}

def Leaks (N : ℕ) (M : Model G Ω) (X : T.B.BandFlag) (x : ℝ) (r : Nat.Primes → Z → Ω → κ) (η : ℝ) : Prop :=
  ∀ ⦃S : Type⦄ [Finite S] [AddCommGroup S] [Module (ZMod N) S] (M' : Model G (Ω × S)), M'.restrict .fst = M →
    ∀ ⦃φ : Nat.Primes → Z → Ω → S⦄ (h : ∀ p, Fine 2 x (φ p)), (∀ p z, (φ p z).FactorsThrough (r p z)) →
      T.flagDefectAtScaleLeak x (fun p => M'.gates (records (h p).1)) X ≤ η

theorem Knows.leaks (s : T.Scale x) (h : ∀ p, Knows N M X (r p) 0) (c : T.FunctionalBoundedBy x X) (n : Size x X) : Leaks N M X x r x⁻¹ :=
  fun _ _ _ _ M' e _ f k => (s.defect_le_of_displacement_leak le_rfl fun p _ => h p M' e (f p).1 fun z _ => k p z).trans (by
    have := s.two_le
    simpa using (s.defect_leak_one_mem_Icc c n).2.trans (pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by simp)))

namespace Leaks

theorem mono (h : Leaks N M X x r η) (l : η ≤ η') : Leaks N M X x r η' := fun _ _ _ _ M' e _ s f => (h M' e s f).trans l

theorem add (h : Leaks N M X x r η) (k : Leaks N M Y x r η') (s : T.Scale x) (a : T.FunctionalBoundedBy x X) (b : T.FunctionalBoundedBy x Y) (m : ‖X‖ ≤ x) (n : ‖Y‖ ≤ x) :
    Leaks N M (X + Y) x r (η + η' + x⁻¹) := fun _ _ _ _ M' e _ f d => have := s.two_le
  (s.flagDefectLeakAddLe a b m n).trans (add_le_add (add_le_add (h M' e f d) (k M' e f d))
    (pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by simp)))

theorem smul (h : Leaks N M X x r η) (p : 0 ≤ c) : Leaks N M (c • X) x r (c * η) :=
  fun _ _ _ _ M' e _ s f => (Target.flagDefectAtScaleLeak_const_smul p).trans_le (mul_le_mul_of_nonneg_left (h M' e s f) p)

theorem gate (h : Leaks N M X x r η) {g : Perms Z Ω} (k : ∀ p z s, r p z (g.1 z s) = r p z s) : Leaks N M (M.gates g • X) x r η := by
  rintro S _ _ _ M' rfl φ s f
  simpa only [Target.flagDefectAtScaleLeak_gate_eq_conj, mul_assoc, fun p => (commute_records (M := M') (s p).1 fun z s => f p z (k p z s)).eq, inv_mul_cancel_left] using h M' rfl s f

theorem lift [Nonempty Ω'] {M : Model G Ω'} {l : Lens Ω' Ω} (h : Leaks N (M.restrict l) X x r η) : Leaks N M X x (fun p z s => r p z (l.get s)) η := by
  rintro S _ _ _ M' rfl φ s f
  obtain ⟨o⟩ := ‹Nonempty Ω'›
  have s' (p) := (s p).comp fun φ a => φ (l.set a o)
  rw [Target.flagDefectAtScaleLeak_congr fun p _ => gate_smul_congr X fun z _ => gates_records M' l (s p).1 (s' p).1 fun _ => f p z (by simp)]
  exact h _ (restrict_prod_fst ..) s' fun p z _ _ e => f p z (by simpa)

theorem force (h : Leaks N M X x r η) (s : T.Scale x) (c : T.FunctionalBoundedBy x X) (n : ‖X‖ ≤ x) (e : ∀ g ∈ gs, ∀ y z, g.1 y = g.1 z)
    (k : ∀ g ∈ gs, ∃ a, M.gates a = g ∧ ∀ p z s, r p z (a.1 z s) = r p z s) : Leaks N M (force gs X) x r (η + gs.length * x⁻¹ ^ 300) := by
  rintro S _ _ _ M' rfl φ st f
  refine (s.leak_defect_force_le c n e fun g m p => ?_).trans (by linarith [h M' rfl st f])
  obtain ⟨a, rfl, k⟩ := k g m
  exact commute_records _ fun z s => f p z (k p z s)

theorem moves_le [NeZero N] [Finite Ω] [Nonempty Ω] [Finite S] [Module (ZMod N) S] {M : Model G (Ω × S)} (h : Leaks N (M.restrict .fst) X x r η)
    (k : Knows N (M.restrict .fst) X w η') (s : T.Scale x) (u : (M.restrict .fst).Uses X) (c : T.FunctionalBoundedBy x X) (n : Size x X) (a : Stepwise w)
    (b : ∀ p, Fine 2 x (r p)) {φ : Z → Ω → S} (st : Stepwise φ) (c' : T.FunctionalBoundedBy (x ^ 3) (M.gates (records st) • X))
    (f : ∀ p ∈ T.primes x, ∀ z, T.B.ψ z ≠ 0 → (φ z).FactorsThrough fun s => (w z s, r p z s)) :
    moves (M.gates (records st)) X ≤ 8 * (x ^ 110 * η') + 4 * η + 3 * x⁻¹ := by
  obtain ⟨M₁, M₂, e₁, e₂, H⟩ := exists_word (α := β) (β := κ) N M
  choose g sp e using fun p => H a (b p).1 st
  have k := k M₁ e₁ (a.comp (entry N)) fun _ _ => entry_factors _ _
  have h := h M₂ e₂ (fun p => (b p).comp (entry N)) fun _ _ => entry_factors _ _
  have k := s.defect_le_of_displacement_leak (g := fun _ => _) ((moves_nonneg ..).trans k) fun _ _ => k
  have w := word_le (ℓ := fun g => T.flagDefectAtScaleLeak x g X - T.flagDefectAtScaleLeak x 1 X) (fun a b => by linarith [T.flagDefectAtScaleLeak_mul_add_one_le (x := x) (g := a) (g' := b) (Y := X)])
    (fun a => by rw [Target.flagDefectAtScaleLeak_inv]) (fun _ => M₁.gates (records (a.comp (entry N)))) (fun p => M₂.gates (records ((b p).1.comp (entry N)))) g
  rw [Target.flagDefectAtScaleLeak_congr (g := g) (g' := 1) fun p _ => (u _ (sp p)).trans (one_smul ..).symm, sub_le_iff_le_add] at w
  have w : T.flagDefectAtScaleLeak x (fun _ => M.gates (records st)) X ≤ _ := w.trans_eq' (Target.flagDefectAtScaleLeak_congr fun p m => (gate_smul_congr X fun z n => e p z (f p m z n)).symm)
  linarith [s.moves_le (c.mono (le_self_pow₀ (by linarith [s.two_le]) (by simp))) c' n, (s.defect_leak_one_mem_Icc c n).1]

end Leaks

variable (T) in
theorem learn [P.HasInfinity] : ∀ᶠ b : ℝ in atTop, ∀ x ≥ b ^ 17, T.Scale x → ∀ η > 0, ∀ (N) [NeZero N] (Ω : Type) [Finite Ω] [Nonempty Ω],
    ∃ (Ω' : Type) (_ : Fintype Ω') (_ : Nonempty Ω') (l : Lens Ω' Ω), ∀ (M : Model G Ω') {X : T.B.BandFlag} {c} {α β κ μ : Type}
      {v : Z → Ω → α} {w : Z → Ω → β} {r : Nat.Primes → Z → Ω → κ} (γ : Ω → μ), (M.restrict l).Uses X → T.FunctionalBoundedBy c X → c ≤ b → Size b X →
      Fine 2 b v → Stepwise w → (∀ p, Fine 2 x (r p)) → Knows N (M.restrict l) X w (x⁻¹ ^ 111) → Leaks N (M.restrict l) X x r (b⁻¹ ^ 17) →
      (∀ p ∈ T.primes x, ∀ z, T.B.ψ z ≠ 0 → ∀ s s', w z s = w z s' → γ s = γ s' → r p z s = r p z s' → v z s = v z s') →
        ∃ Y, Mixed M l (fun z s => (γ s, v z s)) X Y ∧ T.FunctionalBoundedBy (c + b⁻¹) Y ∧ Knows N M Y (fun z s => v z (l.get s)) η := by
  obtain ⟨C, Cp, gate⟩ := T.functionalBoundedBy_gate_smul
  filter_upwards [eventually_ge_atTop C, eventually_ge_atTop 100] with b bC big x bx s η ηp N _ Ω _ _
  have b1 : 1 ≤ b := by linarith
  have lx : b ≤ x := (le_self_pow₀ b1 (by simp)).trans bx
  have x1 : 1 ≤ x := by linarith
  obtain ⟨n, n1, n2⟩ : ∃ n : ℕ, (x ^ 113) ^ 2 ≤ n ∧ n ≤ x ^ 299 := ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le.trans (by
    have a : x ^ 226 * x ≤ x ^ 299 := by rw [← pow_succ]; exact pow_le_pow_right₀ x1 (by simp)
    have := one_le_pow₀ x1 (n := 226)
    rw [← pow_mul]; generalize x ^ 226 = y at *; generalize x ^ 299 = y' at *; nlinarith)⟩
  obtain ⟨m, m1⟩ := exists_nat_gt ((4 * b / η) ^ 2)
  have np : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) n1
  have mp : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) m1
  have (r : ℕ) (Ω : Type) [Finite Ω] : Finite (Tables N r Ω) := inferInstance
  refine ⟨Tables N m (Tables N n Ω), .ofFinite _, inferInstance, (Lens.fst.trans .fst).trans (.trans .fst .fst),
    fun M X c α β κ μ v w r γ u ch cb sz fv sw fr kw lk det => ?_⟩
  let M₁ := M.restrict (.trans .fst .fst)
  obtain ⟨gs, len, mem, kγ⟩ := exists_knows (Nat.cast_pos.1 np) M₁ (.const γ) u
  have const : ∀ g ∈ gs, ∀ y z, g.1 y = g.1 z := fun g h _ _ => by obtain ⟨F, _, rfl⟩ := mem g h; rfl
  have mix : Mixed M₁ (.trans .fst .fst) _ X _ := (mixed_force mem X).lift
  have lk := ((lk.lift (M := M₁) (l := .trans .fst .fst)).force s (ch.mono (cb.trans lx)) (sz.norm_le.trans lx) const fun g h => by
    obtain ⟨F, _, rfl⟩ := mem g h; exact ⟨_, (M₁.gates_restrict ..).symm, fun _ _ _ => rfl⟩).mono (η' := b⁻¹ ^ 17 + x⁻¹) (by
      grw [len, n2]; refine le_of_eq ?_; field_simp)
  have ch := ch.force const
  have nX := sz.norm_le
  generalize force gs X = X₁ at *
  have u := mix.uses (.of_restrict (l := .trans .fst .fst) u)
  have sz := mix.size sz
  have sw := sw.comp fun w (s : Tables N n Ω) => w s.1.1
  have fv := fv.comp fun w (s : Tables N n Ω) => w s.1.1
  have kn := (mix.knows (kw.lift (M := M₁) (l := .trans .fst .fst))).pair (kγ.mono (η' := x⁻¹ ^ 111) (by
    calc _ ≤ x * x / x ^ 113 := by grw [nX, ← Real.le_sqrt_of_sq_le n1]; gcongr; linarith
      _ = _ := by field_simp)) u sw (.const _)
  obtain ⟨gs, _, mem, kv⟩ := exists_knows (Nat.cast_pos.1 mp) M fv.1 u
  refine ⟨force gs X₁, (mix.lift.mono (w := fun z s => (γ s, v z s)) fun _ _ _ => congrArg Prod.fst).trans ?_, force_induction (fun _ _ => .mid) fun t l => ?_, kv.mono ?_⟩
  · refine force_induction (fun _ _ => .mid) fun t l => ?_
    obtain ⟨F, f, e⟩ := list_prod_mem fun g m => mem g (l.subset m)
    rw [← e, M.gates_restrict]
    exact Mixed.refl.gate fun z => ((controls_record (l := .trans .fst .fst) (v := v z) (f _)).lift .fst).mono fun _ _ e => congr($e.2)
  · obtain ⟨F, f, e⟩ := list_prod_mem fun g m => mem g (l.subset m)
    have gate (δ) := gate c b b δ ((M.restrict .fst).gates (records (fv.1.comp F))) X₁ ch sz.norm_le b1 b1 (fv.comp fun k => Model.gate _ (record (F k)))
    have xb : x⁻¹ ≤ b⁻¹ ^ 17 := by rw [inv_pow]; gcongr
    refine e ▸ (gate (b⁻¹ ^ 4) (by positivity) fun _ => ?_).mono (by grw [bC]; exact le_of_eq (by field_simp))
    refine (lk.moves_le (M := M.restrict .fst) kn s u (ch.mono (cb.trans lx)) (sz.mono lx) (sw.comp fun w s => (w s, γ s.1.1))
      (fun p => (fr p).comp fun w (s : Tables N n Ω) => w s.1.1) _ ((gate 1 one_pos (by simp)).mono ?_)
      fun p h z n s s' e => f _ (det p h z n _ _ congr($e.1.1) congr($e.1.2) congr($e.2))).trans ?_
    · have : b ^ 4 ≤ x ^ 3 := ((pow_le_pow_right₀ b1 (by simp)).trans bx).trans (le_self_pow₀ x1 (by simp))
      have h3 : b ≤ b ^ 3 := le_self_pow₀ b1 (by simp)
      grw [bC, cb, ← this]; linarith [mul_le_mul_of_nonneg_left big (by positivity : 0 ≤ b ^ 3)]
    · rw [show x ^ 110 * (4 * x⁻¹ ^ 111 + 2 * x⁻¹ ^ 111) = 6 * x⁻¹ by field_simp; norm_num, show (b⁻¹ ^ 4) ^ 4 = b * b⁻¹ ^ 17 by field_simp]
      linarith [mul_le_mul_of_nonneg_right big (by positivity : 0 ≤ b⁻¹ ^ 17), (by positivity : 0 ≤ x⁻¹)]
  · grw [sz.norm_le, ← Real.le_sqrt_of_sq_le m1.le]; exact le_of_eq (by field_simp)

end FiniteCoverTheory.Cost.Tests
