import Gln.GaussianModel.FormsAsCovers.NearClass.ProductWithLine.Main
import Gln.GaussianModel.FormsAsCovers.NearClass.RealPlaces.LatticeTubes

namespace FormsAsCovers.Infinity.True

open GaussianFoundations.Laurent Filter Topology Grand.Limit FormsAsCovers.Graph Tests Tests.Cox Near Near.Arch
open Near.Copy (whole)
open Near.Line (stages eventually_stages)
open FormsAsCovers.Infinity.Norm (Setup)
open Grand (PolyFun)
open Grand.GradedComplexes (hilbert)
open RamanujanBound (BigLength)

noncomputable section

variable {K X P : Type} [OpField K] {d : ℕ}

variable (K d X) in
def towers [Divisors X] : Filter (Tower K d X) := countableGenerate ((fun u => {T | u ∈ T.space.Convex}) '' {u | IsConvex u})

instance [Divisors X] : CountableInterFilter (towers K X d) := inferInstanceAs (CountableInterFilter (countableGenerate _))

theorem eventually_tower [Divisors X] {u : X → ℝ} (h : IsConvex u) : ∀ᶠ T in towers K X d, u ∈ T.space.Convex := CountableGenerateSets.basic ⟨u, h, rfl⟩

theorem exists_of_towers [Divisors X] {p : Tower K d X → Prop} (h : ∀ᶠ T in towers K X d, p T) :
    ∃ s : Set (X → ℝ), s.Countable ∧ (∀ u ∈ s, IsConvex u) ∧ ∀ T : Tower K d X, (∀ u ∈ s, u ∈ T.space.Convex) → p T := by
  obtain ⟨S, sub, count, le⟩ := mem_countableGenerate_iff.1 h
  have := count.to_subtype
  choose u c e using fun s : S => sub s.2
  exact ⟨.range u, Set.countable_range _, Set.forall_mem_range.2 c, fun T m => le fun s i => by rw [← show _ = s from e ⟨s, i⟩]; exact m _ ⟨_, rfl⟩⟩

variable [Algebra ℚ K]

omit [Algebra ℚ K] in
theorem eventually_stage [Meets d P] {p : Tower K (d + 1) P → Prop} (h : ∀ᶠ T in towers K P (d + 1), p T) : ∀ᶠ S in stages K P, ∀ big, p (Stage.tower S big) := by
  obtain ⟨s, count, cv, k⟩ := exists_of_towers h
  exact ((eventually_countable_ball count).2 fun u m => eventually_stages.2 (Stage.exists_near (K := K) (cv u m))).mono fun S m _ => k _ m

theorem eventually_line [Meets d P] {p : Tower K (d + 1 + 1) (P × ℝ) → Prop} (h : ∀ᶠ T in towers K (P × ℝ) (d + 1 + 1), p T) :
    ∀ᶠ S in stages K P, ∀ big, p (Near.Line.tower S big) :=
  let ⟨_, count, cv, k⟩ := exists_of_towers h
  (Near.Line.eventually_convex K count cv).mono fun _ m big => k _ (m big)

abbrev thick [NeZero d] (T : Tower K d X) (H : T.space.Convex) (γ : Tests.Space.under H) (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] : Sheaves X :=
  thickSheaves R (T.whole.cox H) (T.whole.regular H) γ

theorem built_mono {T : Sheaves X} {Q a b M} (h : T.Built Q a M) (l : a ≤ b) : T.Built Q b M := by
  cases h with
  | zero z p => exact .zero z (p.trans l)
  | of q m => exact .of q (m.trans l)
  | ext e x y m => exact .ext e x y (m.trans l)

theorem rules_mono {T : Sheaves X} {C a b} (r : Rules T C a) (l : a ≤ b) : Rules T C b where
  const := r.const
  one_le := r.one_le.trans l
  segre u v h := (r.segre u v fun n k => h n (k.trans l)).trans
    (mul_le_mul_of_nonneg_right l ((T.mass_nonneg _).trans (h 0 (by linarith [r.one_le, Nat.cast_zero (R := ℝ)]))))
  summand := r.summand
  cut p d k := built_mono (r.cut p d k) (mul_le_mul_of_nonneg_right l (T.mass_nonneg _))
  even {_ _ M _ _} p d n a t x y := (r.even p d n a t x y).trans (by have := T.mass_nonneg M; gcongr)

theorem isNear_mono {κ : Type} {Y : Tests.Space X} {F : Setup Y} {τ W D} {u : κ → X → ℝ} {π a b B ζ} (h : IsNear F τ W D u π b B ζ) (l : a ≤ b) :
    IsNear F τ W D u π a B ζ :=
  ⟨h.mem, h.near, h.isTest.mono fun _ k s x => k s ⟨rules_mono x.rules l, x.shallow.mono le_rfl l, x.pos, x.le_one, x.fibre, x.band, x.point, x.base⟩⟩

def IsExact (ζ : ℕ → Tests.Poly X) (N B : ℝ) (S : Sheaves X) : Prop := ∀ χ, S.IsTest (fun _ => True) 1 χ →
  (∀ M, Tendsto (fun j => S.op (ζ j) χ M) (hyperfilter ℕ) (𝓝 (nearTest S ζ χ M))) ∧ S.IsTest (fun _ => True) B (N • nearTest S ζ χ)

variable [NeZero d] [Divisors X]

variable (d) in
def AtScales (γ Z : X → ℝ) (Q : ℝ → Sheaves X → Prop) : Prop := ∃ H₁ : X → ℝ, IsConvex H₁ ∧ ∀ (K : Type) [OpField K] [Algebra ℚ K], ∀ᶠ T in towers K X d,
  ∀ N ≥ (1 : ℝ), ∀ H : T.space.Convex, H.1 - (H₁ + N • Z) ∈ T.space.Convex →
    ∃ m : γ ∈ Tests.Space.under H, ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], Q N (thick T H ⟨γ, m⟩ R)

theorem AtScales.mono {γ Z : X → ℝ} {Q Q'} (h : AtScales d γ Z Q) (l : ∀ N ≥ 1, ∀ S, Q N S → Q' N S) : AtScales d γ Z Q' :=
  h.imp fun _ h => ⟨h.1, fun K _ _ => (h.2 K).mono fun _ k N one H m => (k N one H m).imp fun _ x R _ _ _ => l N one _ (x R)⟩

variable (d) in
theorem eventually_long : ∀ᶠ L in atTop, ∀ {X κ : Type} [Divisors X] [Countable κ] (F : Setup (whole X)) {τ W D Z} {u : κ → X → ℝ} {Q : Sheaves X → Prop},
    F.C = const d 0 → IsDivisor τ →
    (∀ v ∈ {F.z, W ⊔ 0, D} ∪ Set.range u, (whole X).Dominates Z v) → (∀ᶠ S in F.theories, Q S) →
      AtScales d (F.z + τ ⊔ 0) Z fun N S => Q S ∧ IsLong F τ W D u L S N⁻¹ := by
  obtain ⟨L₀, rules⟩ := Near.exists_thick d 0
  filter_upwards [eventually_ge_atTop L₀] with L le X κ _ _ F τ W D Z u Q dim dτ dom rich
  obtain ⟨t, sub, count, rich⟩ := Tests.Space.exists_countable_of_eventually_rich (eventually_inf_principal.1 rich)
  obtain ⟨G, dG⟩ := Tests.Space.exists_dominates (Y := whole X) (add_mem F.dom.div (Tests.Space.sup_div (Copy.isWhole.div.2 dτ) (zero_mem _)))
  let A := insert (G + (F.z + τ ⊔ 0)) (insert G (insert F.H t))
  have cA : A.Countable := ((count.insert _).insert _).insert _
  have all : ∀ v ∈ A, IsConvex v := Set.forall_mem_insert.2 ⟨dG.1, Set.forall_mem_insert.2 ⟨dG.convex, Set.forall_mem_insert.2 ⟨F.dom.convex, sub⟩⟩⟩
  obtain ⟨H₀, c₀, k⟩ := Tests.exists_dominates cA all
  choose! c pos k using k
  refine ⟨H₀ + F.H, Divisors.add_mem c₀ F.dom.convex, fun K _ _ => ?_⟩
  filter_upwards [eventually_tower c₀, eventually_tower (dom F.z (by simp)).convex,
    (eventually_countable_ball cA).2 fun v m => (eventually_tower (all v m)).and (eventually_tower (k v m)),
    (eventually_countable_ball ((Set.to_countable {F.z, W ⊔ 0, D}).union (Set.countable_range u))).2 fun v m =>
      (eventually_tower (dom v m).1).and (eventually_tower (dom v m).2)] with T m₀ mZ mA base N one H rest
  have pN := one_pos.trans_le one
  have mF := (mA F.H (by simp [A])).1
  have mN := add_mem rest (T.space.Convex.smul_mem pN.le mZ)
  have under v (i : v ∈ A) : v ∈ Tests.Space.under H := ⟨c v, add_mem (T.space.Convex.smul_mem (pos v i).le H.2) (mA v i).1, by
    convert add_mem (mA v i).2 (T.space.Convex.smul_mem (pos v i).le (add_mem mF mN)) using 1; module⟩
  have mγ : F.z + τ ⊔ 0 ∈ Tests.Space.under H := by simpa using sub_mem (under _ (.inl rfl)) (under G (.inr (.inl rfl)))
  refine ⟨mγ, fun R _ _ _ => ?_⟩
  obtain ⟨r, deep⟩ := rules (T.whole.cox H) (T.whole.regular H) R ⟨_, mγ⟩ (add_nonneg F.nonneg le_sup_right)
  have nef {v} (a : v ∈ T.space.Convex) (b : v ∈ Tests.Space.under H) : v ∈ (thick T H ⟨_, mγ⟩ R).Nef := (T.whole.mem_nef H).2 ⟨a, b⟩
  have top (c : ℝ) : c • H.1 ∈ Tests.Space.under H := Submodule.smul_mem _ c (Tests.Space.polar H).2
  have long v (m : v ∈ {F.z, W ⊔ 0, D} ∪ Set.range u) : (thick T H ⟨_, mγ⟩ R).Dom N⁻¹ v := by
    have x := T.space.Convex.smul_mem (inv_pos.2 pN).le (add_mem rest (add_mem m₀ mF))
    have e : N⁻¹ • H.1 = N⁻¹ • (H.1 - (H₀ + F.H + N • Z) + (H₀ + F.H)) + Z := by rw [← sub_sub, sub_right_comm, sub_add_cancel, smul_sub, inv_smul_smul₀ pN.ne', sub_add_cancel]
    have k : T.space.Dominates (N⁻¹ • H.1) v := by rw [e]; exact ⟨by rw [add_assoc _ Z]; exact add_mem x (base v m).1, by rw [add_sub_assoc]; exact add_mem x (base v m).2⟩
    exact ⟨nef k.1 (add_mem (top _) ⟨_, k⟩), nef k.2 (sub_mem (top _) ⟨_, k⟩)⟩
  refine ⟨rich _ (fun v i => nef (mA v (by simp [A, i])).1 (under v (by simp [A, i]))) ⟨dim.symm, nef ?_ (sub_mem (top _) (under _ (by simp [A]))),
    (deep _ (le_add_of_nonneg_right le_sup_right)).1⟩, dim ▸ rules_mono r le, (deep _ (le_add_of_nonneg_left F.nonneg)).2.mono le_rfl le, inv_pos.2 pN,
    inv_le_one_of_one_le₀ one, long _ (by simp), long _ (by simp), long _ (by simp), fun _ => long _ (by simp)⟩
  show F.R • H.1 - F.H ∈ _
  convert add_mem (T.space.Convex.smul_mem (sub_nonneg.2 F.one_le) H.2) (add_mem m₀ mN) using 1; module

variable (d) in
theorem eventually_exact : ∀ᶠ L in atTop, ∀ {X κ : Type} [Divisors X] [Countable κ] {F : Setup (whole X)} {τ W D Z} {u : κ → X → ℝ} {π B ζ} {Q : Sheaves X → Prop},
    IsNear F τ W D u π L B ζ →
    F.C = const d 0 → IsDivisor τ → (∀ v ∈ {F.z, W ⊔ 0, D} ∪ Set.range u, (whole X).Dominates Z v) → (∀ᶠ S in (whole X).rich, Q S) →
      AtScales d (F.z + τ ⊔ 0) Z fun N S => Q S ∧ IsExact ζ N B S := by
  filter_upwards [eventually_long d] with L k X κ _ _ F τ W D Z u π B ζ Q near dim dτ dom rich
  refine (k F dim dτ dom ((F.rich rich).and near.isTest_nearTest)).mono fun N one S h => ⟨h.1.1, fun χ t => (h.1.2 _ h.2 χ t).imp_right fun x => (x.smul N).of_le ?_⟩
  have pN := one_pos.trans_le one
  exact le_of_eq (by rw [abs_of_pos pN]; field_simp)

omit [Divisors X] in
theorem exists_linear (T : Tower K d X) (H γ) (ζ : ℕ → Tests.Poly X) (N : ℝ) : ∃ ν : PolyFun (Tests.Space.under H) →ₗ[ℝ] ℝ,
    ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] {B}, IsExact ζ N B (thick T H γ R) → ∀ (M : (T.whole.axes H).Mod R) (h : ThickOn (T.whole.cox H) γ M),
      ν (hilbert M) = N * nearTest (thick T H γ R) ζ (fun M => hilbert (IsomorphismClass.out M.1) 0) (thickObject _ h) ∧ |ν (hilbert M)| ≤ B * ‖M‖ := by
  obtain ⟨ν, eq⟩ := exists_functional (fun u => (PolyFun.shift ((T.whole.cox H).deg u)).restrictScalars ℝ) (.span ℝ ((T.whole.cox H).nef.map (T.whole.cox H).ord))
    (const d 0) ζ (V := PolyFun (Tests.Space.under H)) ⟨⟨fun f => f 0, by simp⟩, by simp⟩
  refine ⟨N • ν, fun R _ _ _ B x M h => ?_⟩
  have chi := (T.whole.cox H).isTest_chi (R := R) (T.whole.regular H) fun _ => True
  obtain ⟨lim, test⟩ := x (fun M => hilbert (IsomorphismClass.out M.1) 0) (by
    simp only [Grand.GradedComplexes.coe_hilbert]; exact ⟨fun _ _ _ e => chi.additive e, zero_le_one, fun {M} => chi.le (M := M.1)⟩)
  have e : (N • ν) (hilbert M) = N * nearTest (thick T H γ R) ζ (fun M => hilbert (IsomorphismClass.out M.1) 0) (thickObject _ h) :=
    congrArg (N * ·) ((congrArg ν (Grand.GradedComplexes.hilbert_additive.iso (outIso M)).symm).trans (eq _ _ (isHilbert _ _ γ R) (thickObject _ h) _ (lim _)))
  exact ⟨e, by rw [e, ← mass_thickObject (reg := T.whole.regular H) h]; exact test.le trivial⟩

end

end FormsAsCovers.Infinity.True
