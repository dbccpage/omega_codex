import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.ReadingAtLargePrimes

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S
open JetTheory (NameSampleSpace Ren coord iv nm FZ finsetBoxSum sN Loc)
open MumfordTateTateForms.N (mx)
open PeriodBoundJetGap (Fld)
open U JetTheory.FiniteVariables
open JetTheory (CoordinateRestriction₂ Indep FunOf pair FixX)
variable {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld}
namespace Rc
variable {c : Rc A 𝕂 k ℛ 𝒞} {v : Win c.F} {σ : Type} [Fintype σ] {r : σ → ℕ} {e : c.Fm σ} {f f' : ℕ → σ → NameSampleSpace → ℤ} {Γ : ℕ → Type} {Y : ∀ j, NameSampleSpace → Γ j}
variable (v) in
abbrev atomEndomap : c.K.S.X (WindowMonomialIndex v) → c.K.S.X (WindowMonomialIndex v) := c.K.S.op fun j => evM v j _
variable (v r e f) in
abbrev AtomVector : IntegerVariableFamily (WindowMonomialIndex v) σ := fun j s α => form j (ur v (r α) j s) (e j α) + f j α
variable (c) in
def NameSetCondition (𝓘 : ℕ → Finset Name) : Prop := ∃ I : ℕ, ∀ᶠ j in c.UU, ∀ s : c.Co j, I ≤ s.2 → nm (c.μ s.1 j) (c.nc j s) ∉ 𝓘 j
theorem NameSetCondition.union {𝓘 𝓘'} (h : c.NameSetCondition 𝓘) (h' : c.NameSetCondition 𝓘') : c.NameSetCondition fun j => 𝓘 j ∪ 𝓘' j := let ⟨I, h⟩ := h; let ⟨I', h'⟩ := h'
  ⟨max I I', (h.and h').mono fun _ a s l => Finset.notMem_union.2 ⟨a.1 s (le_of_max_le_left l), a.2 s (le_of_max_le_right l)⟩⟩
theorem Pv.av (h : c.Pv Y) : ∃ 𝓘, c.NameSetCondition 𝓘 ∧ ∀ᶠ j in c.UU, DependsOn (Y j) (𝓘 j : Set Name) := let ⟨_, I, h⟩ := h.2
  let ⟨𝓘, a⟩ := (h.mono fun _ a => a.2).choice; ⟨𝓘, ⟨I, a.mono fun _ a => a.2⟩, a.mono fun _ a => a.1⟩
theorem Gen.one (G : Gen r e f) (α) : c.Sm' (σ := Unit) (fun j _ => e j α) fun j _ => f j α :=
  ⟨let ⟨b, I, a⟩ := G.2.1; ⟨fun j _ => b j α, I, a.mono fun _ ⟨J, a, a'⟩ => ⟨J, fun _ => a α, a'⟩⟩,
    (G.2.2 (r α)).2.mono fun _ a => ⟨a.1.comp (fun _ : Unit => ⟨α, rfl⟩) fun _ _ _ => rfl, fun _ => a.2 ⟨α, rfl⟩⟩⟩
theorem Ad.loc' (h : c.Ad f) : ∀ᶠ j in c.UU, ∀ α, Loc (f j α) := let ⟨b, _, a⟩ := h
  a.mono fun j ⟨J, a, _⟩ α => by
    simpa [lin, ξ, Function.comp_def, pair] using ((show Loc _ from ⟨J, a α⟩).pair (JetTheory.Loc.pi fun s : c.Co j => U.loc_iv (c.μ s.1 j) (c.nc j s))).comp fun y => y.1 + ∑ s, b j α s * y.2 s
variable (v) in
def AtomCondition : Prop := HatS v ∧ ∀ {σ : Type} [Fintype σ] {τ : ℕ → Type} [∀ j, Fintype (τ j)] {e : ∀ j, σ → τ j → ℤ} (C : ℕ),
  (∀ᶠ j in c.UU, LinearIndependent ℤ (e j) ∧ card (τ j) ≤ c.Q j ∧ ∀ α y, |e j α y| ≤ c.Q j ^ C) → ∀ᶠ P in c.mostP, Ind (c := c) (pp P) e
theorem Gen.hat (G : Gen r e f) (T : AtomCondition v) {𝓘} (a : c.NameSetCondition 𝓘) : ∃ E : ∀ P, HatVariableFamily (WindowMonomialIndex v) σ (pp P) 1, ∀ᶠ P in c.mostP, HatI (pp P) 1 𝓘 (AtomVector v r e f) (E P) := by
  let ε : ∀ j, σ → c.LevelRowIndex j × Fin (2 * k) → ℤ := fun j α y => if (y.2 : ℕ) = r α then e j α y.1 else 0
  have s := (eventually_all_finset (Finset.range (2 * k))).2 fun i _ => (G.2.2 i).2
  have := T.2 (e := ε) (3 * c.lam) ((s.and (((c.J_τ' 1).const (card ℛ * (2 * k))).trans (by simpa using c.τ_Q 1)).lt).mono fun j ⟨s, u⟩ => ⟨Fintype.linearIndependent_iff.2 fun g z α => Fintype.linearIndependent_iff.1 (s _ (Finset.mem_range.2 (G.1 α))).1 (g ·.1)
    (funext fun y => by
      have := congrFun z (y, ⟨_, G.1 α⟩)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ε, mul_ite, mul_zero, Pi.zero_apply] at this ⊢
      rwa [← Finset.sum_filter, Finset.sum_subtype _ (p := (r · = r α)) (by simp [eq_comm])] at this) ⟨α, rfl⟩, le_trans (by simp [mul_right_comm]) u.le, fun α y => by
    simp only [ε]; split_ifs; exacts [by exact_mod_cast ((s _ (Finset.mem_range.2 (G.1 α))).2 ⟨α, rfl⟩).1 _, by simp]⟩)
  obtain ⟨I, a⟩ := a
  refine Filter.skolem.1 ((this.and inP).mono fun P ⟨i, p⟩ => ?_)
  convert T.1 σ (pp P) 1 I false ε f 𝓘 G.2.1 i ((p.and a).mono fun j ⟨p, a⟩ => ⟨by simpa using p.2, p.1, a⟩) using 7 with E j s α
  ext ω
  simp only [form, gf, ur, dif_pos (G.1 α), ε, Fintype.sum_prod_type (f := fun y : c.LevelEntryIndex j × Fin (2 * k) => _), ite_mul, zero_mul]
  exact Finset.sum_congr rfl fun y _ => by rw [Finset.sum_eq_single ⟨_, G.1 α⟩ (fun i _ n => if_neg fun z => n (Fin.ext z)) (by simp)]; simp
variable (i : c.WindowInRange v) (al : Alg v) (H : c.AllK fun v _ _ r e f => PartsDef9 v r e f)
include al in
theorem evaluation_quasiInvertible : IsQuasiIsomorphism₂ (ι := WindowMonomialIndex v) (κ := WindowMonomialIndex v) fun j => evM v j (c.F.L j) := .unit (.of_forall fun j => al.ev j _ fun _ p _ => Nat.cast_ne_zero.2 p.ne')
include al in
theorem evaluation_iso : Iso (atomEndomap v) := c.K.S.op_iso _ (evaluation_quasiInvertible al)
include al in
theorem evaluation_point_reading (a : ∀ j, Loc (Y j)) {C : ℝ} (h : ∀ᶠ j in c.UU, JetTheory.H (Y j) ≤ C * c.lg j) : Rd (atomEndomap v (c.K.pt _ Y)) fun _ j _ => U.sc (c.lg j) • FZ _ (Y j) := by
  have t : Tight c.K.W (ι := WindowMonomialIndex v) fun j _ => U.sc (c.lg j) • FZ (c.K.W j) (Y j) := tight_of (C := √C) (by
    filter_upwards [h, c.tendsto_logScale_atTop₃.eventually_gt_atTop 0] with j h o _
    refine Real.le_sqrt_of_sq_le ?_
    rwa [nrm_smul, mul_pow, sc_sq o.le, JetTheory.norm_sq_varFiltration (a j), inv_mul_le_iff₀' o]) fun j _ => ⟨_, _, JetTheory.plus_F (a j), rfl⟩
  rw [show atomEndomap v (c.K.pt _ Y) = c.K.pt _ Y from c.K.S.par_op _ _ _ (evaluation_quasiInvertible al) t t (.of_forall fun _ _ _ _ => rfl)]
  exact Rd.pt a h
include i H
theorem Gen.at (G : Gen r e f) (α) : At (2 * k - 1 - r α) (fun j s => AtomVector v r e f j s α) (atomEndomap v (atm v r e f α)) ∧ Has fun j s => AtomVector v r e f j s α := by
  have h := H v i Unit _ (G.1 α) _ _ (G.one α)
  obtain ⟨y, a, b⟩ := h.split
  exact ⟨by rw [atomEndomap, atm, b]; simpa [finsetBoxSum] using a (), (h.has ()).1⟩
theorem Gen.rd (G : Gen r e f) {E : ∀ P, HatVariableFamily (WindowMonomialIndex v) σ (pp P) 1} (h : ∀ᶠ P in c.mostP, IsUniformHatOf c.lg (E P) (AtomVector v r e f)) (α) :
    Rd (atomEndomap v (atm v r e f α)) fun P j s => zc c.𝒮₁ _ (c.lg j) (c.bw (2 * k - 1 - r α) P j) fun _ => E P j s α :=
  (at_iff.1 (G.at i H α).1).congr ((h.and (scP.and (has_iff.1 (G.at i H α).2))).mono fun P ⟨w, s, u⟩ =>
    ⟨tight_scaledJetSum s (fun _ => sum_jetCoeff_le_one _) fun j s _ => E P j s α, limit_intJetSum_eq_limit_scaledJetSum s (fun _ => sum_jetCoeff_le_one _) _ u (w.sub (e := fun _ => α) fun _ _ _ => rfl)⟩)
omit i H in
variable (r) in
def cw (P : Win c.F) (j : ℕ) : JetWeights₂ σ (P j).p.1 1 := fun x => c.bw (2 * k - 1 - r x.1) P j ((), x.2)
omit i H [Fintype σ] in
theorem atomWeight_le_one (P : Win c.F) (j) : U.Wt 1 (cw r P j) := fun α x => sum_jetCoeff_le_one (a := c.wa (2 * k - 1 - r α) j) (b := c.wb (2 * k - 1 - r α) j) (fun _ : Unit => 1) () x
theorem Gen.reading_box_atoms (G : Gen r e f) {E : ∀ P, HatVariableFamily (WindowMonomialIndex v) σ (pp P) 1} (h : ∀ᶠ P in c.mostP, IsUniformHatOf c.lg (E P) (AtomVector v r e f)) :
    Rd (finsetBoxSum Finset.univ fun α => atomEndomap v (atm v r e f α)) fun P j s => zc c.𝒮₁ _ (c.lg j) (cw r P j) (E P j s) := by
  refine (Rd.reading_finset_box _ (G.rd i H h)).nea ((h.and scP).mono fun P ⟨w, s⟩ => ⟨tight_scaledJetSum s (atomWeight_le_one P) _, .of_eq ((w.1.and s.seven).mono fun x u => ?_)⟩)
  exact (scaledJetSum_eq_finsetBoxSum (a := cw r P x.1) u.2 u.1).symm
include al
omit i al H in
variable (v r e f) in
def AtomElementSet (α : σ) : Set (c.K.S.X (WindowMonomialIndex v)) := {x | ∃ 𝓘, c.NameSetCondition 𝓘 ∧ ∀ (𝓘' : ℕ → Finset Name) (E : ∀ P, HatVariableFamily (WindowMonomialIndex v) σ (pp P) 1), (∀ j, 𝓘 j ⊆ 𝓘' j) → (∀ᶠ P in c.mostP, IsUniformHatOf c.lg (E P) (AtomVector v r e f)) →
  ∃ z, Rd x z ∧ ∀ P, ∀ᶠ u in ae (WindowMonomialIndex v), FixX (A.res (P u.1).p) (pair (CoordinateRestriction₂ (𝓘' u.1)) fun ω (γ : {γ // γ ≠ α}) => E P u.1 u.2 γ ω) (z P u.1 u.2)}
omit i al H in
theorem av₀ : c.NameSetCondition fun _ => ∅ := ⟨0, .of_forall fun _ _ _ => Finset.notMem_empty _⟩
omit i al H in
theorem convex_atomSet (α) : IsClosedUnderAddSmul (AtomElementSet v r e f α) := by
  refine ⟨⟨_, av₀, fun _ _ _ _ => ⟨_, Rd.zero, fun _ => .of_forall fun _ => (fix_cone _).zero⟩⟩, fun s x ⟨𝓘, a, h⟩ => ⟨𝓘, a, fun 𝓘' E l t => ?_⟩,
    fun x ⟨𝓘, a, h⟩ y ⟨𝓙, b, g⟩ => ⟨_, a.union b, fun 𝓘' E l t => ?_⟩⟩
  · obtain ⟨_, h, h'⟩ := h 𝓘' E l t
    exact ⟨_, h.smul s, fun P => (h' P).mono fun _ u => (fix_cone _).smul s u⟩
  obtain ⟨_, h, h'⟩ := h 𝓘' E (fun j => Finset.subset_union_left.trans (l j)) t
  obtain ⟨_, g, g'⟩ := g 𝓘' E (fun j => Finset.subset_union_right.trans (l j)) t
  exact ⟨_, h.box g, fun P => ((h' P).and (g' P)).mono fun _ u => (fix_cone _).box u.1 u.2⟩
omit i al H in
theorem ind_off {R Δ : Type} [Fintype R] {E : σ → NameSampleSpace → R} {Z : NameSampleSpace → Δ} (u : JointlyUniform E) (t : Indep (fun ω α => E α ω) Z) (α) :
    Indep (fun ω (_ : Unit) => E α ω) (pair Z fun ω (γ : {γ // γ ≠ α}) => E γ ω) :=
  (Indep.assoc (Z₂ := E α) (t.symm.mono (fun _ _ e => e) fun _ _ e => Prod.ext (congrFun e α) (funext fun γ => congrFun e γ.1))
    (u.indep_of_ne fun γ : {γ // γ ≠ α} => γ.2)).2.mono (fun _ _ e => funext fun _ => e) fun _ _ e => e
omit al in
theorem Gen.kc (G : Gen r e f) (T : AtomCondition v) (α) : ∀ x ∈ AtomElementSet v r e f α, ip (atomEndomap v (atm v r e f α)) x = 0 := fun x ⟨𝓘, a, h⟩ => by
  obtain ⟨E, t⟩ := G.hat T a
  have w := (t.and scP).mono fun _ t => t.1.wh t.2
  obtain ⟨z, h, h'⟩ := h 𝓘 E (fun _ => le_rfl) w
  refine (G.rd i H w α).inner_eq_of_tendsto h (t.mono fun P t => tendsto_const_nhds.congr' ((h' P).mono fun u a => ?_))
  exact (inner_scaledJetSum_eq_zero_of_indep (ind_off (t.1 _ _).1 (t.1 _ _).2 α) a).symm
theorem Gen.orth (G : Gen r e f) (T : AtomCondition v) (α) : HadamardCones.Perp {atm v r e f α}
    (atm v r e f '' {α}ᶜ ∪ {y | ∃ (Γ : ℕ → Type) (Y : ∀ j, NameSampleSpace → Γ j), c.Pv Y ∧ y = c.K.pt (WindowMonomialIndex v) Y}) := by
  have o := evaluation_iso al
  have n := convex_atomSet (v := v) (r := r) (e := e) (f := f) α
  have z : ∀ x, atomEndomap v x ∈ AtomElementSet v r e f α → ip (atm v r e f α) x = 0 := fun x h => (o.cone_inner_map_map _ _).symm.trans (G.kc i H T α _ h)
  have m : ∀ x ∈ atm v r e f '' {α}ᶜ ∪ {y | ∃ (Γ : ℕ → Type) (Y : ∀ j, NameSampleSpace → Γ j), c.Pv Y ∧ y = c.K.pt (WindowMonomialIndex v) Y}, atomEndomap v x ∈ AtomElementSet v r e f α := by
    rintro _ (⟨γ, n, rfl⟩ | ⟨Γ, Y, p, rfl⟩)
    · exact ⟨_, av₀, fun 𝓘 E _ t => ⟨_, G.rd i H t γ, fun P => .of_forall fun u =>
        fix_mono scaledJetSum_fixed fun _ _ e => funext fun _ => congrFun (congrArg Prod.snd e) ⟨γ, n⟩⟩⟩
    · obtain ⟨𝓘, a, d⟩ := p.av
      obtain ⟨l, C, I, p⟩ := p
      refine ⟨𝓘, a, fun 𝓘' E s _ => ⟨_, evaluation_point_reading al l (p.mono fun _ p => p.1), fun P => (ae_lev d).mono fun u d => (fix_cone _).smul _ (fix_mono (fix_FZ (l _)) ?_)⟩⟩
      exact fun _ _ e => JetTheory.FreshCopies.funOf_coordinateRestriction₂ (d.mono (Finset.coe_subset.2 (s _))) _ _ (congrArg Prod.fst e)
  generalize AtomElementSet v r e f α = K, atomEndomap v = g, atm v r e f α = x at *
  refine .of_le (isCone_ray₂ _) (K' := {x | g x ∈ K}) ⟨(congrArg (· ∈ K) o.zero).mpr n.zero, fun s x h => (congrArg (· ∈ K) (o.smul s x)).mpr (n.smul s h),
    fun x h y h' => (congrArg (· ∈ K) (o.box x y)).mpr (n.box h h')⟩ (Set.singleton_subset_iff.2 ⟨1, one_smul _ _⟩) m (by rintro _ rfl y h; exact (z y (m y h)).ge) ?_
  rintro _ ⟨s, rfl⟩ y h
  rw [coneInner_comm, coneInner_smul_right, coneInner_comm, z y h, mul_zero]
theorem Gen.nrm (G : Gen r e f) (T : AtomCondition v) (α) : Tendsto (fun j => Real.log (c.sc 4 j) / c.lg j) c.UU (𝓝 (nrm (atm v r e f α) ^ 2)) := by
  have E := c.E_pos
  have u := (c.sc_Q 0 (r := 0) (i := 4) (by omega) (by omega)).lt
  obtain ⟨s, -, t⟩ := isCompact_Icc.ultrafilter_le_nhds (c.b.U.map fun j => Real.log (c.sc 4 j) / c.lg j) (le_principal_iff.2 (show ∀ᶠ j in c.UU, _ ∈ Set.Icc (0 : ℝ) 1 by
    filter_upwards [u, c.tendsto_logScale_atTop₃.eventually_gt_atTop 0, (c.sc_top (i := 4) (by omega)).eventually_gt_atTop 0] with j u o p
    exact ⟨div_nonneg (Real.log_natCast_nonneg _) o.le, (div_le_one o).2 (Real.log_le_log (Nat.cast_pos.2 p) (Nat.cast_le.2 (by simpa using u.le)))⟩))
  obtain ⟨E, h⟩ := G.hat T av₀
  have R := G.rd i H ((h.and scP).mono fun _ t => t.1.wh t.2) α
  have d : Tendsto (fun j => om (c.wa (2 * k - 1 - r α) j) (c.wb (2 * k - 1 - r α) j) / c.lg j) c.UU (𝓝 s) := by
    refine Tendsto.congr_dist t (squeeze_zero' (g := fun j => (c.lg j)⁻¹ + 3 * c.C * (Real.log (c.lg j) / c.lg j)) (.of_forall fun _ => dist_nonneg) ?_ (by
      simpa using (c.tendsto_logScale_atTop₃.inv_tendsto_atTop.add (((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp c.tendsto_logScale_atTop₃).const_mul (3 * c.C : ℝ)))))
    filter_upwards [c.tau_le_log_and_log_lt_tau_add_one, c.τ_top.eventually_ge_atTop 2, (c.τ_sc (3 * c.C) (i := 4) (by omega)).lt, c.Q_top.eventually_ge_atTop 1] with j l p a q
    have p' : (2 : ℝ) ≤ c.τ j := by exact_mod_cast p
    have o : 0 < c.lg j := by linarith [l.1]
    have q' : (1 : ℝ) ≤ c.Q j ^ (2 * k - 1 - r α) := one_le_pow₀ (Nat.one_le_cast.2 q)
    have a2 : (2 : ℝ) ≤ c.a₀ j := by exact_mod_cast p.trans (Nat.le_self_pow (by have := c.C_pos; omega) _)
    have a3 : (c.a₀ j : ℝ) ≤ c.sc 4 j := Nat.cast_le.2 a.le
    have n := abs_sub_log_div_le_one (a := c.wa (2 * k - 1 - r α) j) (b := c.wb (2 * k - 1 - r α) j) (a2.trans (le_mul_of_one_le_left (by linarith) q')) (mul_le_mul_of_nonneg_left a3 (by linarith))
    rw [mul_div_mul_left _ _ (by linarith), Real.log_div (by linarith) (by linarith), a₀, Nat.cast_pow, Real.log_pow, abs_le] at n
    have g := mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) l.1) (Nat.cast_nonneg (α := ℝ) (3 * c.C))
    have g' := mul_nonneg (Nat.cast_nonneg (α := ℝ) (3 * c.C)) (Real.log_natCast_nonneg (c.τ j))
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos o, div_le_iff₀ o, add_mul, inv_mul_cancel₀ o.ne', mul_assoc, div_mul_cancel₀ _ o.ne', abs_le]
    push_cast at g g' n
    constructor <;> linarith [n.1, n.2]
  rw [← coneInner_self, ← (evaluation_iso al).cone_inner_map_map, R.inner_eq_of_tendsto R (s := s) ((h.and (scP.and inP)).mono fun P ⟨h, s, p⟩ => (d.comp ae_fst).congr' ?_)]
  · exact t
  filter_upwards [s.seven, ae_lev ((p.and u).and (c.Q_top.eventually_ge_atTop 2)), ae_lev (c.tendsto_logScale_atTop₃.eventually_ge_atTop 0)] with x s ⟨⟨p, u⟩, q⟩ o
  have n := jointlyUniform_single ((h.1 x.1 x.2).1.one α)
  rw [scaledJetSum_eq_smul_comb s n, coneInner_smul_smul, ← sq, sc_sq o, ← jetSum_eq_comb, (depthJetSum_laws _).gram _ _ _ _ _ n (by simp) ?_]
  · simp [div_eq_inv_mul]
  have := c.lam_ge
  have z : 2 * (c.Q x.1 ^ (2 * k - 1 - r α) * c.sc 4 x.1) ≤ (P x.1).p.1 := ((Nat.mul_le_mul q (Nat.mul_le_mul_left _ (show c.sc 4 x.1 ≤ c.Q x.1 by simpa using u.le))).trans
    ((show _ = c.Q x.1 ^ (2 * k - 1 - r α + 2) by ring).trans_le (Nat.pow_le_pow_right (by omega) (by omega)))).trans p.1
  unfold wb
  exact_mod_cast z
theorem regX (G : Gen r e f) (T : AtomCondition v) : RegX v r e f := have o := evaluation_iso al; have p := HadamardCones.perp_range_and_flat_range _ (G.orth i al H T)
  { split := fun t l h => by
      have s := G.2.2 t
      obtain ⟨y, a, b⟩ := (H v i σ t l e f ⟨G.2.1, s.2.mono fun _ s => ⟨s.1.comp (fun α => ⟨α, h α⟩) fun _ _ => congrArg Subtype.val, fun α => s.2 ⟨α, h α⟩⟩⟩).split
      exact o.1.injective (b.trans ((JetTheory.finsetBoxSum_congr₃ fun α _ => (a α).uniq (by simpa only [AtomVector, h α] using (G.at i H α).1)).trans (map_finsetBoxSum_of_iso o _ _).symm))
    flat := ⟨p.2, fun α γ n => (G.orth i al H T α).ip0 rfl (.inl ⟨γ, n.symm, rfl⟩)⟩
    nrm := G.nrm i al H T
    perp := p.1
    pos := fun α _ Y C l h => let ⟨_, t⟩ := G.hat T av₀
      ((evaluation_point_reading al l h).le_inner_of_readings (G.rd i H ((t.and scP).mono fun _ t => t.1.wh t.2) α)
        (.of_forall fun _ => .of_forall fun _ => inner_scaledJetSum_nonneg (l _) ((fix_cone _).smul _ (fix_FZ (l _))))).trans_eq ((o.cone_inner_map_map _ _).trans (coneInner_comm _ _))
    shift := fun {Γ} Y f' y G' h => by
      obtain ⟨𝓘, a, d⟩ := y.av
      obtain ⟨l, C, I, y⟩ := y
      obtain ⟨E, t⟩ := G.hat T a
      obtain ⟨κ, h⟩ := Filter.skolem.1 (h.mono fun j h => show ∃ κ : σ → Γ j → ℤ, ∀ α ω, f' j α ω - f j α ω = κ α (Y j ω) from
        ⟨fun α => Function.extend (Y j) (f' j α - f j α) 0, fun α ω => (Function.FactorsThrough.extend_apply (fun a b => h α a b) _ ω).symm⟩)
      have w := (t.and scP).mono fun _ t => t.1.wh t.2
      have n : ∀ᶠ P in c.mostP, ∀ᶠ u in ae (WindowMonomialIndex v), JointlyUniform (E P u.1 u.2) ∧ Indep (fun ω α => E P u.1 u.2 α ω) (Y u.1) := t.mono fun P t =>
        (ae_lev d).mono fun u d => ⟨(t.1 _ _).1, (t.1 _ _).2.mono (fun _ _ e => e) (JetTheory.FreshCopies.funOf_coordinateRestriction₂ d)⟩
      have b := evaluation_point_reading al l (y.mono fun _ p => p.1)
      refine o.1.injective ?_
      rw [o.box, o.box, map_finsetBoxSum_of_iso o, map_finsetBoxSum_of_iso o]
      refine ((G'.reading_box_atoms i H (E := fun P j s α ω => E P j s α ω + κ j α (Y j ω)) ((w.and n).mono fun P ⟨w, n⟩ => ⟨n.mono fun u n =>
        (JetTheory.ShiftOrder.shift n.1 n.2 fun z α => κ _ α z).1, fun α => (w.2 α).mono ((ae_lev h).mono fun u h ω ω' e => ?_)⟩)).box b).eq_of_eventually_near ((G.reading_box_atoms i H w).box b)
        ((n.and scP).mono fun P ⟨n, s⟩ => .of_eq ((n.and s.seven).mono fun u ⟨n, s⟩ => scaledJetSum_shift_boxAdd_eq s n.1 n.2 (atomWeight_le_one P _) fun α z => κ _ α z))
      simp only [← h, Pi.add_apply] at e ⊢
      push_cast at e ⊢
      linear_combination e
    small := fun f' G' h => funext fun α => o.1.injective ((at_iff.1 (G'.at i H α).1).eq (at_iff.1 (G.at i H α).1)
      ((scP.and ((has_iff.1 (G'.at i H α).2).and (has_iff.1 (G.at i H α).2))).mono fun P ⟨s, u, u'⟩ => limit_intJetSum_congr_of_small_entropy s (fun _ => sum_jetCoeff_le_one _) _ u u' fun _ ε p => by
        filter_upwards [ae_lev ((h α).eventually (gt_mem_nhds p)), ae_lev G.2.1.loc', ae_lev G'.2.1.loc', ae_lev (c.tendsto_logScale_atTop₃.eventually_gt_atTop 0)] with x h l l' o
        simp only [Pi.add_apply, add_sub_add_left_eq_sub]
        exact ⟨JetTheory.Vars.loc₂ (l' α) (l α) (· - ·), ((div_lt_iff₀ o).1 h).le⟩)) }
end Rc

end TranscendenceDegreeOne.E
