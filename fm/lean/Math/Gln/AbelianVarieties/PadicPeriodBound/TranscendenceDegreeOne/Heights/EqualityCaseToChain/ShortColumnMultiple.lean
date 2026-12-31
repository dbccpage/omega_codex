import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.EqualityCaseToChain.CentreIntegerShift

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx Cx.Pt X TE
open JetTheory (NameSampleSpace Ren coord iv nm)
open HadamardCones (IsometryFamily)
open MumfordTateTateForms.LU.S (Tiny jt)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
namespace FN
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax}
variable (s : Bse c p)
theorem num : ∀ᶠ j in c.UU, 2 ≤ c.κ j ∧ c.κ j ^ 8 ≤ c.Q₀ j ∧ c.Q₀ j ^ 8 ≤ s.π.r j ∧ s.π.r j ^ 6 ≤ c.Q j ∧ c.τ j ^ c.C ≤ c.Q₀ j ^ 4 ∧ c.Q₀ j ≤ 2 ^ c.κ j ∧ 2 ≤ c.μ' j ∧
    c.κ j ^ 70 ≤ s.N.K j ∧ (∀ u, s.e.e j u ≤ c.Q₀ j) ∧ c.κ j ^ s.b ≤ s.π.r j ∧ s.π.r j ≤ c.κ j ^ (s.b + 1) := by
  obtain ⟨C, a⟩ := s.num
  obtain ⟨C', t, ρ₀, -, f⟩ := s.fre.1.2.2
  filter_upwards [a, f, c.κ_top.eventually_ge_atTop 2, c.κ_top.eventually
    ((tendsto_pow_const_div_const_pow_of_one_lt (8 * c.E) one_lt_two).eventually_lt_const one_pos)] with j a f κ e
  have E := c.CE.2.1
  have q : c.κ j ^ 8 ≤ c.Q₀ j := a.1 ▸ Nat.pow_le_pow_right (by omega) (by omega)
  have h : c.Q₀ j ^ 4 ≤ t j := (Nat.le_self_pow (Nat.succ_ne_zero _) _).trans f.2.1
  refine ⟨κ, q, le_trans ?_ f.2.2.1, a.2.1.2.2, f.2.2.2.2, ?_, le_trans ?_ a.2.2.2.2.1, a.2.2.1, fun u => ?_, a.2.1.1, a.2.1.2.1⟩
  · exact (pow_add _ 4 4).le.trans (Nat.mul_le_mul h (h.trans (Nat.le_add_left _ _)))
  · rw [div_lt_one (by positivity)] at e
    rw [a.1]; exact_mod_cast e.le
  · have := c.pos
    rw [Rc.sc, a.1, Nat.pow_div (by omega) (by omega), ← pow_mul]
    exact κ.trans (Nat.le_self_pow (Nat.mul_ne_zero (by omega) (by omega)) _)
  · rw [a.2.2.2.1]; cases u
    exacts [le_rfl, Nat.div_le_self _ _]
theorem isNegligibleSize {f : ℕ → ℝ} (h : ∀ᶠ j in c.UU, 0 ≤ f j ∧ f j ≤ c.Q₀ j ^ 7) : Lil c.b f (s.π.r ·) := littleO_of_eventually_le (by
  filter_upwards [h, num s] with j h a
  have : c.Q₀ j ^ 7 * c.κ j ≤ s.π.r j := (Nat.mul_le_mul_left _ ((Nat.le_self_pow (by omega) _).trans a.2.1)).trans a.2.2.1
  exact ⟨h.1, (mul_le_mul_of_nonneg_right h.2 (Nat.cast_nonneg _)).trans (by exact_mod_cast this)⟩)
include s in
theorem Q2 : ∀ᶠ j in c.UU, 2 ≤ c.Q₀ j := (num s).mono fun _ a => a.1.trans ((Nat.le_self_pow (by omega) _).trans a.2.1)
theorem dp' : s.π.w.SmallJetsCondition (c := c.toRc) := s.hul.2.2.2.2.2.dp (isNegligibleSize s (by
  filter_upwards [num s, Q2 s, c.num] with j a q b
  refine ⟨le_max_of_le_left (sq_nonneg _), max_le ?_ ?_⟩
  · have : c.τ j ^ (c.h * 2) ≤ c.Q₀ j ^ 7 := by
      rcases (c.τ j).eq_zero_or_pos with z | z
      · rw [z, zero_pow (by have := c.CE.2.2.1; omega)]; exact Nat.zero_le _
      · exact (Nat.pow_le_pow_right z (by have := s.s2.2; omega)).trans (a.2.2.2.2.1.trans (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [b.2.1, ← pow_mul]; exact_mod_cast this
  · exact_mod_cast (Nat.div_le_self _ _).trans (Nat.le_self_pow (by omega) _)))
theorem tl : HullAuxiliaryLaws s.h := ⟨s.hul.1, s.hul.2.1, s.hul.2.2.1⟩
def mm (i j : ℕ) (ω : NameSampleSpace) : ℤ := s.T.n₁ j * sho (c := c) i j ω
theorem short_column_multiple_dependence (i) {Γ : ℕ → Type} (f : ∀ j, ℤ → Γ j) : Dep c.toRc (Base (c := c)) fun j ω => f j (mm s i j ω) := .of_forall fun j _ _ z => by
  simp only [mm, sho, iv, coord, z _ (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))))]
theorem short_column_multiple_of_disjoint (i) {I} (d : c.DisjointNames I (Base (c := c))) {Γ : ℕ → Type} (f : ∀ j, ℤ → Γ j) : c.Fr I fun j ω => f j (mm s i j ω) := fr_of (short_column_multiple_dependence s i f) (namesDisjoint_symm d)
theorem short_column_multiple_fit (i) {σ : Type} [Fintype σ] {M : c.PartialDegreeName c.V σ} (d : c.DisjointNames M.I (Base (c := c))) : M.Fit fun j ω (_ : Unit) => .C (mm s i j ω) :=
  ⟨short_column_multiple_of_disjoint s i d fun _ x (_ : Unit) => (.C x : PolynomialsIn c.V), lo_C (TE.big M) (3 * c.lam) (by
    filter_upwards [num s, s.T.dvd, c.ν_eq] with j a d e ω _
    have h := intValue_coord_nonneg_and_lt (l := c.nl j (.inr (Fin.ofNat _ i))) a.2.2.2.2.2.2.1 ω
    have := (Nat.le_of_dvd (NeZero.pos _) d).trans e.2.1
    rw [mm, sho, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) h.1)]
    exact (mul_le_mul_of_nonneg_left h.2.le (Nat.cast_nonneg _)).trans (by exact_mod_cast this))⟩
def col {σ : Type} (G : ℕ → σ → PolynomialsIn c.V) : NameMap₂ c.V σ Unit := fun j => .of fun x _ => G j x
theorem col_ap (i) {σ : Type} (G : ℕ → σ → PolynomialsIn c.V) : (col G).ap (fun j ω _ => .C (mm s i j ω)) = fun j ω x => mm s i j ω • G j x := by
  funext j ω x; simp [col, NameMap₂.ap, mulVec, dotProduct, mul_comm]
variable {s} (χ : s.Cut)
theorem ex' : χ.Λ'.SidesAgreeExceptOrderOne s.e (· = s.i) := by
  have := χ.ex.1
  unfold Loc.SidesAgreeExceptOrderOne at this ⊢
  rwa [χ.ex.2.1, χ.ex.2.2.1]
abbrev sq {j : ℕ} (q : χ.Λ'.B.ι j) : c.V → ℕ := sv (q.2 ·)
theorem sd : ∀ᶠ j in c.UU, (∀ i, χ.Λ'.o.e j i ≤ c.Q₀ j) ∧ ∀ q : χ.Λ'.B.ι j, ∀ u, sq χ q u ≤ c.Q₀ j := by
  filter_upwards [(ex' χ).2, num s, Q2 s] with j a b q
  refine ⟨fun i => ?_, fun q u => ?_⟩
  · rw [a.2]; split_ifs
    exacts [by omega, b.2.2.2.2.2.2.2.2.1 _]
  · cases u with
    | inl => exact Nat.zero_le _
    | inr u => exact (q.2 u).2.le.trans ((a.1 u).trans_le (b.2.2.2.2.2.2.2.2.1 _))
def ce (j : ℕ) (q : χ.Λ'.B.ι j) (u : c.V) : MvPolynomial (Fin n) K := .C (χ.z.N j : K)⁻¹ * (χ.z.a j u + .C (χ.z.N j * sq χ q u)).map (algebraMap _ _)
theorem nr : ∀ᶠ j in c.UU, ∀ q, ∀ w ∈ [fun u => χ.w j u + sq χ q u, χ.Λ'.ctr j q], InC s.π.io (χ.Λ'.N j) w ∧ Nr' s.π.io (s.π.r j) (χ.Λ'.o.e j) w (ce χ j q) := by
  filter_upwards [χ.ok, centre_add_natShift_eq χ.z] with j a e q
  have t : χ.Λ'.ctr j q = fun u => Sum.elim (s.π.xs j) (χ.Λ'.w j) u + (sq χ q u : MvPowerSeries (Fin n) ℂ_[p]) := by
    funext u; cases u <;> simp [Loc.ctr, sv, Pt.xs]
  have := a.2.2.2.1
  simp only [List.forall_mem_cons] at this ⊢
  rw [t, show ce χ j q = _ from e _]
  exact ⟨⟨inc_add _ this.1.1, nr_add _ this.1.2⟩, ⟨inc_add _ this.2.1.1, nr_add _ this.2.1.2⟩, by simp⟩
theorem short_column_multiple_isLittleO : Lil c.b (fun j => (χ.Λ'.N j + 1) * ((c.κ j ^ 7 : ℕ) + 1) * c.sc 2 j) (s.π.r ·) ∧ Lil c.b (fun j => χ.Λ'.N j * c.sc 2 j) (s.π.r ·) := by
  have : ∀ᶠ j in c.UU, (χ.Λ'.N j + 1) * (c.κ j ^ 7 + 1) * c.sc 2 j ≤ c.Q₀ j ^ 7 := by
    filter_upwards [χ.ok, num s, Q2 s] with j a b q
    have e : c.κ j ^ 7 + 1 ≤ c.Q₀ j := (Nat.pow_lt_pow_right b.1 (by omega)).trans_le b.2.1
    have e' : χ.Λ'.N j + 1 ≤ c.Q₀ j ^ 5 := a.2.2.1.trans_lt (Nat.pow_lt_pow_right q (by omega))
    exact (Nat.mul_le_mul (Nat.mul_le_mul e' e) (Nat.div_le_self _ _)).trans_eq (by ring)
  refine ⟨isNegligibleSize s (this.mono fun j a => ⟨by positivity, by exact_mod_cast a⟩), isNegligibleSize s (this.mono fun j a => ⟨by positivity, ?_⟩)⟩
  exact_mod_cast le_trans (Nat.mul_le_mul_right _ ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))) a
theorem low (L : MumfordTateTateForms.LU.S.TruncationLowPolynomialProperty) : ∀ᶠ j in c.UU, ∀ q : χ.Λ'.B.ι j, (∀ α, Low (c.κ j ^ 7) (sf (sq χ q) ((s.T.pr.F j - χ.S j *ᵥ χ.G j) α))) ∧
    ∀ m, Low (c.κ j ^ 7) (sf (sq χ q) (χ.G j m)) ∧ ∀ α, Low (c.κ j ^ 7) (sf (sq χ q) (χ.S j α m)) := by
  obtain ⟨C, L⟩ := L c.V c.V χ.J
  filter_upwards [χ.ok, s.T.pr.ok, num s, sd χ, c.κ_top.eventually_ge_atTop (2 * C * (2 * C + 2))] with j a b d e f q
  have k5 : 0 < c.κ j ^ 5 := Nat.pow_pos (by omega)
  have h : ∀ t P, t ≤ (2 * C + 1) * c.κ j ^ 5 → Low t P → Low (c.κ j ^ 7) (sf (sq χ q) P) := fun t P l m => by
    have u := (L t).1 (c.κ j) id (sq χ q ·) P m fun v => by rw [Nat.abs_cast]; exact_mod_cast (e.2 q v).trans d.2.2.2.2.2.1
    have : C * (t + 1) * (c.κ j + 1) ≤ c.κ j ^ 7 := calc
      _ ≤ C * ((2 * C + 2) * c.κ j ^ 5) * (2 * c.κ j) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by nlinarith)) (by omega)
      _ = 2 * C * (2 * C + 2) * c.κ j ^ 6 := by ring
      _ ≤ _ := (Nat.mul_le_mul_right _ f).trans_eq (by ring)
    exact ⟨u.1.trans this, fun μ => (u.2 μ).trans (pow_le_pow_right₀ one_le_two this)⟩
  have m := a.2.2.2.2.1
  exact ⟨fun α => h _ _ (by nlinarith) ((L _).2 _ (χ.S j α) _ (b.2.2 α).1 fun i => ⟨(m i).2.2 α, (m i).1⟩),
    fun i => ⟨h _ _ (by nlinarith) (m i).1, fun α => h _ _ (by nlinarith) ((m i).2.2 α)⟩⟩
variable (ψ : PolynomialModuleFamily c.F.L (Fin n) χ.Λ'.o.ix) (q : ∀ j, χ.Λ'.B.ι j)
abbrev β₀ := (s.π.w.wi (dp' s)).bar s.h (pull (fun j => ce χ j (q j)) ψ)
def β (y : s.h.X) : s.π.w.S.X (c.F₁.mul χ.Λ'.o.ix) := renamedCopies s.π.w.S 1 (β₀ χ ψ q y)
variable {ψ} (J : IsJ (c := c.toRc) χ.Λ'.o ψ)
include J
theorem br : s.h.Br s.π.w.S.ren (β χ ψ q) :=
  have B := (s.hul.2.2.2.2.2.br (dp' s) _ ψ _ _ (fun j => ce χ j (q j)) J (short_column_multiple_isLittleO χ).2 ((nr χ).mono fun j a => a (q j) _ (.head _))).1
  have i := spread_isometry (S := s.π.w.S) (ι := c.F₁) (ν := χ.Λ'.o.ix)
  { iso := s.law.rename_iso, mul := s.law.ren_mul, one := fun g y e => s.law.rename_one₂ g e y
    ren := fun g y m => (congrArg _ (B.ren g y m)).trans (rename_spread_eq _ _).symm
    sh := fun y y' m m' => ⟨(i.dist_eq _ _).trans_le (B.sh y y' m m').1, (i.nrm_eq _).trans (B.sh y y' m m').2⟩
    eqv := fun 𝒯 => ⟨fun r x m => (congrArg _ ((B.eqv 𝒯).1 r x m)).trans (i.2.1 r _), fun x m y m' =>
      ⟨(i.dist_eq _ _).trans ((B.eqv 𝒯).2 x m y m').1, (congrArg _ ((B.eqv 𝒯).2 x m y m').2).trans (i.2.2 _ _)⟩⟩ }
omit J in
theorem column_fit_of_disjoint (i) {σ : Type} [Fintype σ] {M : c.PartialDegreeName c.V σ} (d : c.DisjointNames M.I (Base (c := c))) (e : M.K = c.κ ^ 20) {G : ℕ → σ → PolynomialsIn c.V}
    (h : ∀ᶠ j in c.UU, ∀ x, Low (c.κ j ^ 7) (G j x)) : c.IsLowMap M.K (col G) ∧ M.Fit fun j ω x => mm s i j ω • G j x := by
  have a : c.IsLowMap M.K (col G) := lo_low ((h.and c.κ_pos).mono fun j h => ⟨e ▸ Nat.pow_le_pow_right h.2 (by omega), fun _ x => h.1 x.1⟩)
  exact ⟨a, col_ap s i G ▸ ⟨fr_ap (short_column_multiple_fit s i d).1 _, lo_ap (TE.big M) a (short_column_multiple_fit s i d).2⟩⟩
theorem star (L : MumfordTateTateForms.LU.S.TruncationLowPolynomialProperty) (i) {M : c.PartialDegreeName c.V _} (d : c.DisjointNames M.I (Base (c := c))) (e : M.K = c.κ ^ 20) :
    s.π.w.S.ren (M.add fun j ω α => mm s i j ω • sf (sq χ (q j)) ((s.T.pr.F j - χ.S j *ᵥ χ.G j) α)) (β χ ψ q (s.h.hp false (fun _ => 2 * k) M.G)) =
      β χ ψ q (s.h.hp false (fun _ => 2 * k) M.G) := by
  obtain ⟨C, st⟩ := s.hul.2.2.2.2.2.star
  have f := column_fit_of_disjoint (s := s) i d e ((low χ L).mono fun j a => (a (q j)).1)
  rw [← col_ap] at f ⊢
  refine (rename_spread_eq _ _).trans (congrArg _ (st (dp' s) _ ψ χ.Λ'.N (c.κ · ^ 7) (fun j u => χ.w j u + sq χ (q j) u) _ _ _ _ χ.U M _ _ J (short_column_multiple_isLittleO χ).1 f.1 (short_column_multiple_fit s i d) f.2 ?_))
  filter_upwards [nr χ, num s, sd χ, χ.ok, χ.tiny C, low χ L, Q2 s, c.κ_top.eventually_ge_atTop (C + n + 3)] with j a b o u t w q2 κ
  obtain ⟨κ2, b₁, b₂, b₃, -, -, -, -, -, b₄, b₅⟩ := b
  have r₁ : ∀ m ≤ 8, c.Q₀ j ^ m ≤ s.π.r j := fun m h => (Nat.pow_le_pow_right (by omega) h).trans b₂
  have hb : 8 * 8 ≤ s.b + 1 := (Nat.pow_le_pow_iff_right κ2).1 (by rw [pow_mul]; exact (Nat.pow_le_pow_left b₁ 8).trans (b₂.trans b₅))
  refine ⟨(a _ _ (.head _)).1, (a _ _ (.head _)).2, ?_, ?_, e ▸ Nat.pow_le_pow_right (by omega) (by omega),
    fun i _ => ⟨fun α => degreeOf_natShift_eq_zero _ (u.2.2.2.2.2 α i), fun _ => MvPolynomial.degreeOf_C _ _⟩, fun α _ => ⟨(w _).1 α, fun α' β' h h' => ?_⟩⟩
  · have s₁ : ∑ i, χ.Λ'.o.e j i ≤ n * s.π.r j := by
      simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => (o.1 i).trans ((pow_one _).ge.trans (r₁ 1 (by omega)))
    have s₂ := u.2.2.1.trans (r₁ 3 (by omega))
    have s₃ := r₁ 0 (by omega)
    have s₄ : (n + 3) * s.π.r j ≤ c.κ j * c.κ j ^ (s.b + 1) := Nat.mul_le_mul (by omega) b₅
    calc _ ≤ c.κ j * (c.κ j ^ 8) ^ 2 * (c.κ j * c.κ j ^ (s.b + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (Nat.pow_lt_pow_right κ2 (by omega)) 2)) (by rw [pow_zero] at s₃; nlinarith)
      _ = c.κ j ^ (s.b + 19) := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  · calc _ ≤ s.π.r j ^ 3 * s.π.r j := Nat.mul_le_mul (by rw [mul_comm 3, pow_mul]; exact Nat.pow_le_pow_left b₄ 3) ((pow_one _).ge.trans (r₁ 1 (by omega)))
      _ ≤ s.π.r j ^ 6 := Nat.pow_le_pow_right (i := 4) (r₁ 0 (by omega)) (by omega)
      _ ≤ _ := b₃
  · exact (congrArg (fun P : MvPolynomial c.V _ => ‖MvPowerSeries.coeff β' (P.coeff α')‖) (jet_natShift _ _ _)).trans_le (t α α' β' h h')
theorem ol (L : MumfordTateTateForms.LU.S.TruncationLowPolynomialProperty) (i) {M : c.PartialDegreeName c.V _} (d : c.DisjointNames M.I (Base (c := c))) (e : M.K = c.κ ^ 20) :
    s.π.w.S.ren (M.add fun j ω m => mm s i j ω • sf (sq χ (q j)) (χ.G j m)) (β χ ψ q (s.h.hp true (fun _ => 2 * k) M.G)) = β χ ψ q (s.h.hp true (fun _ => 2 * k) M.G) := by
  have f := (column_fit_of_disjoint (s := s) i d e ((low χ L).mono fun j a m => ((a (q j)).2 m).1)).2
  have D : HullContext.DepthCondition k fun _ : χ.J => 2 * k := fun _ => le_rfl
  have D' : HullContext.DepthCondition k fun _ : Empty => 0 := fun _ => Nat.zero_le _
  obtain ⟨M', -, d'⟩ := (s.hul.1.new Empty M.I).1 _ (TE.big M)
  let z := cz χ.z (fun j => sq χ (q j)) (by
    filter_upwards [num s, sd χ, Q2 s] with j a b q2
    exact ⟨by omega, fun u => (Nat.mul_le_mul_right _ (b.2 _ u)).trans ((pow_two _).ge.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans
      (a.2.2.1.trans ((Nat.le_self_pow (by omega) _).trans a.2.2.2.1))))⟩)
  have B := (tl s).X.vl _ (pull z.w ψ)
  have g₀ := gd_G s.hul.1 M'
  have m₀ := ((tl s).H.ex false _ _ D' g₀).1.2.1
  have z₀ : s.h.vl (pull z.w ψ) (s.h.hp false (fun _ => 0) M'.G) = 0 := nrm_eq_zero.1 ((B.sh _ _ m₀ m₀).2.trans (pow_eq_zero_iff two_ne_zero |>.1 (by
    rw [← coneInner_self, (tl s).H.gram _ _ _ _ _ D' D' g₀]; simp)))
  have e₀ : ∀ R : Nam c.V χ.J, NameMap₂.ap 0 M'.G + R = R := fun R => by funext j ω x; simp [NameMap₂.ap]
  have o := s.hul.2.2.2.2.1 _ _ _ z _ ψ M M' 0 (fun j ω m => mm s i j ω • sf (sq χ (q j)) (χ.G j m)) true _ _ _ D D' (namesDisjoint_symm d') (by rw [e₀]; exact f) (by
    filter_upwards [χ.ok, centre_add_natShift_eq χ.z] with j a e m
    refine ⟨fun x => x.elim, fun ω => ?_⟩
    rw [show z.w j = _ from e _]
    exact order_smul_natShift (a.2.2.2.2.1 m).2.1 _ _) rfl
  rw [z₀, box_zero, e₀, act_nameAdd_hullPoint B (tl s) D f] at o
  rw [act_nameAdd_hullPoint (br χ q J) (tl s) D f]
  exact congrArg (fun y => renamedCopies s.π.w.S 1 (s.π.w.D.red y)) o

end FN
end TranscendenceDegreeOne.E
