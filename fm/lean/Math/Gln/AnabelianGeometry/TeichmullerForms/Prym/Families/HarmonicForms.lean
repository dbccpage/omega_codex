import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.Main
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Main

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym.Families.Harmonic
open AbcNumberFields.Torelli Surf Filter Topology ComplexConjugate
open scoped InnerProductSpace Real

theorem exact : Exact := Abel.done.exact Abel.done.localPrim Abel.done.joinLaws

theorem thom : Thom := Abel.done.thom Abel.done.weakLaws (Abel.done.thomStep Abel.done.localPrim)

theorem solvable : Solvable := Abel.done.solvable
  (Abel.done.dirichlet Abel.done.weyl (Abel.done.riesz (Abel.done.topExact Abel.done.divergence)))
  Abel.done.weakLaws thom exact

theorem periodPairing : Pairing := Abel.done.pairing Abel.done.joinLaws exact Abel.done.weakLaws thom solvable

variable {S : Surf} {a b a' b' f : S.C → ℂ} {P : S.C} {q : ℤ}

theorem del_eq_zero (h : ∀ᶠ Q in 𝓝 P, a Q = 0) : S.del q a P = 0 := by
  rw [del_congr (b := fun Q => 0 * a Q) (h.mono fun _ h => by simp [h]), del_const_mul, zero_mul]

theorem dbar_eq_zero_of_eventually (h : ∀ᶠ Q in 𝓝 P, a Q = 0) : S.delBar₂ q a P = 0 := by
  rw [delBar_congr₂ (b := fun Q => 0 * a Q) (h.mono fun _ h => by simp [h]), delBar_const_mul, zero_mul]

theorem smoothAt_of_eq_zero {p : ℤ} (h : ∀ᶠ Q in 𝓝 P, a Q = 0) : S.SmoothAt p q a P :=
  SmoothAt.zero.congr (h.mono fun _ h => h.symm)

theorem smoothAt_neg {p : ℤ} (h : S.SmoothAt p q a P) : S.SmoothAt p q (fun Q => -a Q) P := by
  simpa using h.const_mul (-1)

theorem del_neg : S.del q (fun Q => -a Q) P = -S.del q a P := by
  simpa using del_const_mul (q := q) (a := a) (P := P) (-1)

theorem delbar_sub (h : S.SmoothAt q 0 a P) (h' : S.SmoothAt q 0 b P) :
    S.delBar₂ q (fun Q => a Q - b Q) P = S.delBar₂ q a P - S.delBar₂ q b P := by
  rw [eq_sub_iff_add_eq, ← delBar_add ((h.sub h').surfaceContDiffAt_of_smoothAt 1) (h'.surfaceContDiffAt_of_smoothAt 1)]
  simp

theorem int_neg : (S.int fun P => -a P) = -S.int a := by simpa using int_const_mul (h := a) (-1)

theorem intble_mul (ha : S.IsSmoothEverywhere 1 0 a) (hb : S.IsSmoothEverywhere 0 1 b) : S.AreaIntegrable fun P => a P * b P :=
  areaIntegrable_of_surfaceContDiffAt fun P => ((ha P).mul (hb P)).surfaceContDiffAt_of_smoothAt 0

theorem intble_mul' (hb : S.IsSmoothEverywhere 0 1 b) (ha : S.IsSmoothEverywhere 1 0 a) : S.AreaIntegrable fun P => b P * a P :=
  areaIntegrable_of_surfaceContDiffAt fun P => ((hb P).mul (ha P)).surfaceContDiffAt_of_smoothAt 0

theorem cl_holomorphic (ha : ∀ P, S.HolAt 1 a P) (hb : ∀ P, S.HolAt 1 b P) : S.IsClosedForm a fun P => -conj (b P) :=
  ⟨fun P => (ha P).smoothAt, fun P => smoothAt_neg (hb P).smoothAt.conj, funext fun P => by
    rw [del_neg, del_conj, (ha P).delBar_eq_zero_of_holAt, (hb P).delBar_eq_zero_of_holAt, map_zero, neg_zero]⟩

theorem cl_const_mul (h : S.IsClosedForm a b) (r : ℂ) : S.IsClosedForm (fun P => r * a P) fun P => r * b P :=
  ⟨fun P => (h.1 P).const_mul r, fun P => (h.2.1 P).const_mul r, funext fun P => by
    rw [del_const_mul, delBar_const_mul, h.2.2]⟩

def wedge (a b a' b' : S.C → ℂ) : ℂ := S.int fun P => a P * b' P - b P * a' P

theorem wedge_comm (a b a' b' : S.C → ℂ) : wedge a b a' b' = -wedge a' b' a b := by
  simp only [wedge, ← int_neg, neg_sub, mul_comm]

theorem wedge_add_del (h : S.IsClosedForm a' b') (hf : ∀ P, S.SmoothAt 0 0 f P ∨ ∀ᶠ Q in 𝓝 P, a' Q = 0 ∧ b' Q = 0)
    (ha : S.IsSmoothEverywhere 1 0 a) (hb : S.IsSmoothEverywhere 0 1 b) :
    wedge (fun P => S.del 0 f P + a P) (fun P => S.delBar₂ 0 f P + b P) a' b' = wedge a b a' b' := by
  have key (P) : S.SmoothAt 1 0 (fun Q => f Q * a' Q) P ∧ S.SmoothAt 0 1 (fun Q => f Q * b' Q) P ∧
      S.del 1 (fun Q => f Q * b' Q) P - S.delBar₂ 1 (fun Q => f Q * a' Q) P = S.del 0 f P * b' P - S.delBar₂ 0 f P * a' P := by
    rcases hf P with hf | h₀
    · refine ⟨hf.fun_mul (h.1 P), hf.fun_mul (h.2.1 P), ?_⟩
      have h₁ := del_mul (hf.surfaceContDiffAt_of_smoothAt 1) ((h.2.1 P).surfaceContDiffAt_of_smoothAt 1)
      have h₂ := delBar_mul₂ (hf.surfaceContDiffAt_of_smoothAt 1) ((h.1 P).surfaceContDiffAt_of_smoothAt 1)
      rw [zero_add] at h₁ h₂
      rw [h₁, h₂, h.2.2]
      ring
    · have h₁ : ∀ᶠ Q in 𝓝 P, f Q * a' Q = 0 := h₀.mono fun _ h => by simp [h]
      have h₂ : ∀ᶠ Q in 𝓝 P, f Q * b' Q = 0 := h₀.mono fun _ h => by simp [h]
      exact ⟨smoothAt_of_eq_zero h₁, smoothAt_of_eq_zero h₂, by
        simp [del_eq_zero h₂, dbar_eq_zero_of_eventually h₁, h₀.self_of_nhds]⟩
  have i₁ := areaIntegrable_of_surfaceContDiffAt fun P => (key P).2.1.del.surfaceContDiffAt_of_smoothAt 0
  have i₂ := areaIntegrable_of_surfaceContDiffAt fun P => (key P).1.delBar_smoothAt.surfaceContDiffAt_of_smoothAt 0
  have := int_add (i₁.sub i₂) ((intble_mul ha h.2.1).sub (intble_mul' hb h.1))
  rw [int_sub i₁ i₂, int_del fun P => (key P).2.1.surfaceContDiffAt_of_smoothAt 1, integral_delBar_eq_zero fun P => (key P).1.surfaceContDiffAt_of_smoothAt 1, sub_zero, zero_add] at this
  refine (congrArg S.int (funext fun P => ?_)).trans this
  rw [(key P).2.2]
  ring

variable (S) in
abbrev Space := EuclideanSpace ℂ (Fin S.genus)

variable (S) in
def basis : Fin S.genus → S.C → ℂ := (Abel.done.basisExists S).choose

theorem isBasis : S.IsBasis (basis S) := (Abel.done.basisExists S).choose_spec

def form : Space S →ₗ[ℂ] S.C → ℂ where
  toFun v P := ∑ j, v j * basis S j P
  map_add' v w := funext fun P => by simp [add_mul, Finset.sum_add_distrib]
  map_smul' r v := funext fun P => by simp [Finset.mul_sum, mul_assoc]

theorem form_apply (v : Space S) (P : S.C) : form v P = ∑ j, v j * basis S j P := rfl

theorem holAt_form (v : Space S) (P : S.C) : S.HolAt 1 (form v) P :=
  HolAt.sum .univ (fun j P => v j * basis S j P) fun j _ => (isBasis.hol j P).const_mul _

theorem smooth_form₂ (v : Space S) : S.IsSmoothEverywhere 1 0 (form v) := fun P => (holAt_form v P).smoothAt

theorem smooth_conj_form (v : Space S) : S.IsSmoothEverywhere 0 1 fun P => conj (form v P) := fun P => (smooth_form₂ v P).conj

theorem cl_form (v w : Space S) : S.IsClosedForm (form v) fun P => -conj (form w P) :=
  cl_holomorphic (holAt_form v) (holAt_form w)

theorem exists_form_eq (h : ∀ P, S.HolAt 1 a P) : ∃ v, form v = a := by
  obtain ⟨v, rfl⟩ := isBasis.all a h
  exact ⟨.toLp 2 v, funext fun P => by simp [form_apply]⟩

theorem int_form_mul (v : Space S) (hb : S.IsSmoothEverywhere 0 1 b) :
    (S.int fun P => form v P * b P) = ∑ j, v j * S.int fun P => basis S j P * b P := by
  simp only [form_apply, Finset.sum_mul, mul_assoc]
  rw [int_sum _ _ fun j _ => (intble_mul (fun P => (isBasis.hol j P).smoothAt) hb).const_mul _]
  simp only [int_const_mul]

theorem int_form_mul_conj (v w : Space S) : (S.int fun P => form v P * conj (form w P)) = ⟪w, v⟫_ℂ := by
  have (j : Fin S.genus) : (S.int fun P => basis S j P * conj (form w P)) = conj (w j) := by
    have := congrArg conj (int_form_mul w fun P => (isBasis.hol j P).smoothAt.conj)
    simp only [isBasis.on, ← int_conj] at this
    simpa [mul_comm] using this
  simp [int_form_mul v (smooth_conj_form w), this, PiLp.inner_apply]

theorem int_conj_mul_form (v w : Space S) : (S.int fun P => conj (form v P) * form w P) = ⟪v, w⟫_ℂ := by
  simpa only [mul_comm] using int_form_mul_conj w v

def IsCohomologous (a b : S.C → ℂ) (v w : Space S) : Prop :=
  S.IsClosedForm a b ∧ ∃ f, S.IsSmoothEverywhere 0 0 f ∧ a = (fun P => S.del 0 f P + form v P) ∧ b = fun P => S.delBar₂ 0 f P + -conj (form w P)

theorem isCohomologous_form (v w : Space S) : IsCohomologous (form v) (fun P => -conj (form w P)) v w :=
  ⟨cl_form v w, fun _ => 0, fun _ => .zero, by simp [del_eq_zero], by simp [dbar_eq_zero_of_eventually]⟩

theorem exists_isCohomologous (h : S.IsClosedForm a b) : ∃ v w, IsCohomologous a b v w := by
  let w : Space S := .toLp 2 fun j => -conj (S.int fun P => basis S j P * b P)
  obtain ⟨f, hf, e⟩ := (solvable S).2 (fun P => b P + conj (form w P)) (fun P => (h.2.1 P).add (smooth_conj_form w P))
    fun c hc => by
      obtain ⟨v, rfl⟩ := exists_form_eq hc
      simp only [mul_add]
      rw [int_add (intble_mul (smooth_form₂ v) h.2.1) (intble_mul (smooth_form₂ v) (smooth_conj_form w)), int_form_mul_conj,
        int_form_mul v h.2.1]
      simp [w, PiLp.inner_apply]
  obtain ⟨v, hv⟩ := exists_form_eq fun P => holAt_of_delBar_eq_zero (((h.1 P).sub (hf P).del).surfaceContDiffAt_of_smoothAt 1) (.of_forall fun Q => by
    have := del_delBar_eq_laplacian ((hf Q).surfaceContDiffAt_of_smoothAt 2)
    rw [e, del_add ((h.2.1 Q).surfaceContDiffAt_of_smoothAt 1) ((smooth_conj_form w Q).surfaceContDiffAt_of_smoothAt 1), del_conj, (holAt_form w Q).delBar_eq_zero_of_holAt, map_zero,
      add_zero] at this
    rw [delbar_sub (h.1 Q) (hf Q).del, h.2.2, this, lap, sub_self])
  exact ⟨v, w, h, f, hf, by simp [hv], by simp [e]⟩

variable {v w v' w' : Space S}

theorem IsCohomologous.wedge_eq (h : IsCohomologous a b v w) (h' : IsCohomologous a' b' v' w') :
    wedge a b a' b' = ⟪w, v'⟫_ℂ - ⟪w', v⟫_ℂ := by
  obtain ⟨-, f, hf, rfl, rfl⟩ := h
  obtain ⟨h', f', hf', rfl, rfl⟩ := h'
  rw [wedge_add_del h' (fun P => .inl (hf P)) (smooth_form₂ v) (cl_form v w).2.1, wedge_comm,
    wedge_add_del (cl_form v w) (fun P => .inl (hf' P)) (smooth_form₂ v') (cl_form v' w').2.1, wedge,
    int_sub (intble_mul (smooth_form₂ v') (cl_form v w).2.1) (intble_mul' (cl_form v' w').2.1 (smooth_form₂ v))]
  simp only [mul_neg, neg_mul, int_neg, int_form_mul_conj, int_conj_mul_form]
  ring

theorem IsCohomologous.period_eq (h : IsCohomologous a b v w) (u : Space S) :
    -(S.int fun P => b P * form u P) = ⟪w, u⟫_ℂ := by
  simpa [wedge, int_neg] using h.wedge_eq (isCohomologous_form u 0)

def bar : Space S →+ Space S := .mk' (fun v => .toLp 2 fun j => conj (v j)) fun v w => by ext; simp

@[simp] theorem bar_bar (v : Space S) : bar (bar v) = v := by ext; simp [bar]

theorem sy_bar_swap (v w : Space S) : sy (bar v) w = sy (bar w) v := by
  simp only [sy, PiLp.inner_apply]
  congr 2 with j
  simp [bar, mul_comm]

theorem symplecticForm_swap₂ (v w : Space S) : sy v w = -sy w v := inner_im_symm (𝕜 := ℂ) v w

variable {Q : S.C} {I : (S.C → ℂ) → (S.C → ℂ) → ℂ}

def dual (I : (S.C → ℂ) → (S.C → ℂ) → ℂ) : Space S := bar (S.vecOf (basis S) I)

theorem chain_linear (hI : S.Joins P Q I) (r : ℂ) (ha : S.IsSmoothEverywhere 1 0 a) (hb : S.IsSmoothEverywhere 0 1 b) (ha' : S.IsSmoothEverywhere 1 0 a')
    (hb' : S.IsSmoothEverywhere 0 1 b') : I (fun R => r * a R + a' R) (fun R => r * b R + b' R) = r * I a b + I a' b' :=
  ((Abel.done.joinLaws S).2 P Q I hI).2.1 a b a' b' r ha hb ha' hb'

theorem smooth_zero₄ {p : ℤ} : S.IsSmoothEverywhere p q fun _ => 0 := fun _ => .zero

theorem chain_zero (hI : S.Joins P Q I) : I (fun _ => 0) (fun _ => 0) = 0 := by
  simpa using chain_linear hI (-1) smooth_zero₄ smooth_zero₄ smooth_zero₄ smooth_zero₄

theorem chain_const_mul (hI : S.Joins P Q I) (r : ℂ) (h : S.IsClosedForm a b) :
    I (fun R => r * a R) (fun R => r * b R) = r * I a b := by
  simpa [chain_zero hI] using chain_linear hI r h.1 h.2.1 smooth_zero₄ smooth_zero₄

theorem chain_form (hI : S.Joins P Q I) (v : Space S) : I (form v) (fun _ => 0) = ⟪dual I, v⟫_ℂ := by
  have (s : Finset _) : I (fun R => ∑ j ∈ s, v j * basis S j R) (fun _ => 0) = ∑ j ∈ s, v j * I (basis S j) fun _ => 0 := by
    induction s using Finset.induction_on with
    | empty => simpa using chain_zero hI
    | insert i s hi ih =>
      simpa [Finset.sum_insert hi, ih] using chain_linear hI (v i) (fun R => (isBasis.hol i R).smoothAt) smooth_zero₄
        (fun R => (HolAt.sum s _ fun j _ => (isBasis.hol j R).const_mul (v j)).smoothAt) smooth_zero₄
  refine (this .univ).trans ?_
  simp [dual, bar, vecOf, PiLp.inner_apply, Pi.zero_def]

theorem IsCohomologous.chain_eq (h : IsCohomologous a b v w) (hI : S.Joins P P I) :
    I a b = ⟪dual I, v⟫_ℂ - conj ⟪dual I, w⟫_ℂ := by
  obtain ⟨-, f, hf, rfl, rfl⟩ := h
  obtain ⟨-, -, hc, hd⟩ := (Abel.done.joinLaws S).2 P P I hI
  have h₁ := chain_linear hI 1 (fun R => (hf R).del) (fun R => (hf R).delBar_smoothAt) (smooth_form₂ v) (cl_form v w).2.1
  have h₂ := chain_linear hI (-1) smooth_zero₄ (smooth_conj_form w) (smooth_form₂ v) smooth_zero₄
  have h₃ := hc (form w) fun _ => 0
  simp only [one_mul, mul_zero, zero_add, add_zero, neg_mul, map_zero] at h₁ h₂ h₃
  rw [h₁, h₂, h₃, (hd f hf).1, chain_form hI, chain_form hI]
  ring

variable (S) in
def periodLattice : AddSubgroup (Space S) := (S.lattice (basis S)).comap bar

theorem dual_mem (hI : S.Joins P P I) : dual I ∈ periodLattice S :=
  AddSubgroup.subset_closure ⟨P, I, hI, bar_bar _⟩

theorem symplecticForm_mem_of_joins (Z : AddSubgroup ℝ) (h : ∀ P I, S.Joins P P I → sy (dual I) v ∈ Z) :
    ∀ y ∈ S.lattice (basis S), sy (bar v) y ∈ Z := by
  refine (AddSubgroup.closure_le (Z.comap (.mk' (sy (bar v)) fun _ _ => by simp [sy]))).2 ?_
  rintro _ ⟨P, I, hI, rfl⟩
  have := h P I hI
  rwa [dual, sy_bar_swap] at this

theorem eq_zero_of_re (h : ∀ P I, S.Joins P P I → (⟪dual I, v⟫_ℂ).re = 0) : v = 0 := by
  have := (periodPairing S _ _ isBasis).2.1 (bar (Complex.I • v))
    (symplecticForm_mem_of_joins ⊥ fun P I hI => by simpa [sy, inner_smul_right] using h P I hI)
  simpa using congrArg bar this

theorem exists_int_symplecticForm_eq (hv : v ∈ periodLattice S) (hw : w ∈ periodLattice S) : ∃ m : ℤ, sy v w = m := by
  have := (periodPairing S _ _ isBasis).1 _ hw _ hv
  rwa [sy_bar_swap, bar_bar] at this

theorem mem_lattice_iff : v ∈ periodLattice S ↔ ∀ P I, S.Joins P P I → ∃ m : ℤ, sy (dual I) v = m := by
  refine ⟨fun h P I hI => exists_int_symplecticForm_eq (dual_mem hI) h, fun h => ?_⟩
  have h' := symplecticForm_mem_of_joins (Int.castAddHom ℝ).range fun P I hI => (h P I hI).imp fun _ h => h.symm
  have := (periodPairing S _ _ isBasis).2.2
  obtain ⟨m, -, hx⟩ := Abel.done.abelMap Abel.done.localPrim Abel.done.joinLaws S _ _ isBasis
  obtain ⟨n, P, Q, I, hJ, e⟩ := Abel.done.onto Abel.done.localPrim Abel.done.joinLaws S _ _ (bar v) isBasis
  obtain ⟨a, ha⟩ := Abel.done.abelDual Abel.done.joinLaws exact Abel.done.weakLaws thom solvable S _ _ n P Q I isBasis hJ
    fun y hy => e ▸ (h' y hy).imp fun _ h => h.symm
  have hs : Finsupp.linearCombination ℤ m.curve.x _ ∈ _ := Abel.done.abelSum _ _ m.curve a _ ha
  have := sub_mem hs (sum_mem fun k (_ : k ∈ Finset.univ) => hx _ _ _ (hJ k))
  rw [periodLattice, AddSubgroup.mem_comap, e]
  simpa using this

theorem principal : Principal (periodLattice S) := by
  have := (periodPairing S _ _ isBasis).2.2
  refine ⟨.of_continuous_injective (β := S.lattice (basis S)) (f := fun v => ⟨bar v.1, v.2⟩) ?_ fun v w e => ?_,
    fun v => ⟨fun hv w => exists_int_symplecticForm_eq hv, fun h => mem_lattice_iff.2 fun P I hI => ?_⟩⟩
  · refine .subtype_mk (.comp (g := fun v : Space S => WithLp.toLp 2 fun j => conj (v j)) ?_ continuous_subtype_val) _
    fun_prop
  · simpa using congrArg (bar ·.1) e
  · obtain ⟨m, hm⟩ := h _ (dual_mem hI)
    exact ⟨-m, by rw [symplecticForm_swap₂, hm, Int.cast_neg]⟩

theorem exists_abelMap {ι : Type} [Fintype ι] (v : ι → Space S) : ∃ φ : S.C → ι → ℂ, ∀ P, ∃ f : ℂ → ι → ℂ,
    AnalyticAt ℂ f (S.pt P) ∧ deriv f (S.pt P) = (fun i => form (v i) P) ∧
      ∀ᶠ Q in 𝓝 P, ∃ l ∈ periodLattice S, φ Q - f (chartAt ℂ P Q) = fun i => ⟪l, v i⟫_ℂ := by
  choose I hI using (Abel.done.joinLaws S).1 (Classical.arbitrary _)
  refine ⟨fun Q i => I Q (form (v i)) fun _ => 0, fun P => ?_⟩
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.1 (chartAt ℂ P).open_target _ (pt_mem P)
  have hψ := (param_loc P).mono Metric.isOpen_ball hs
  have h₀ := Metric.mem_ball_self (x := S.pt P) hr
  choose F hF hd using fun i => Abel.done.localPrim S (form (v i)) (fun _ => 0) _ _ _ (by simpa using cl_form (v i) 0) hψ
  have hF' (i) : AnalyticAt ℂ (F i) (S.pt P) := by
    refine DifferentiableOn.analyticAt (fun z hz => DifferentiableAt.differentiableWithinAt ?_) (Metric.ball_mem_nhds _ hr)
    refine differentiableAt_complex_iff_differentiableAt_real.2
      ⟨((hF i).contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by simp), ?_⟩
    have := (hd i z hz).2.1
    simp only [dzBar, pull, zero_mul] at this
    rw [smul_eq_mul]
    linear_combination -2 * Complex.I * this + fderiv ℝ (F i) z Complex.I * Complex.I_sq
  refine ⟨fun z i => F i z + (I P (form (v i)) (fun _ => 0) - F i (S.pt P)),
    analyticAt_pi_iff.2 fun i => (hF' i).add analyticAt_const, ?_, basic_ev_of P ?_⟩
  · rw [deriv_pi fun i => (hF' i).differentiableAt.add_const _]
    ext i
    rw [deriv_add_const, ← dz_eq_deriv_of_holomorphic (hF' i).differentiableAt, (hd i _ h₀).1]
    exact chartCoeff_center ..
  filter_upwards [Metric.ball_mem_nhds _ hr] with z hz
  have h := Joins.step hψ hz h₀
  rw [loc_pt] at h
  have h := ((hI _).trans h).trans ((Abel.done.joinLaws S).2 _ _ _ (hI P)).1
  refine ⟨_, dual_mem h, funext fun i => ?_⟩
  rw [← chain_form h, basic_chart_loc (hs hz)]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, (hd i z hz).2.2 _ h₀]
  ring

theorem exists_extension {T : Set S.C} (hT : T.Finite) (g : S.C → S.C → ℂ)
    (hg : ∀ P ∈ T, ∀ᶠ Q in 𝓝[≠] P, S.SmoothAt 0 0 (g P) Q) :
    ∃ f, (∀ P ∈ T, f =ᶠ[𝓝 P] g P) ∧ ∀ Q ∉ T, S.SmoothAt 0 0 f Q := by
  lift T to Finset S.C using hT
  have (P) (hP : P ∈ T) : ∀ᶠ Q in 𝓝 P, Q ≠ P → S.SmoothAt 0 0 (g P) Q ∧ Q ∉ T :=
    eventually_nhdsWithin_iff.1 ((hg P hP).and (Surf.nhdsNE_le_cofinite P T.eventually_cofinite_notMem))
  choose! χ h₁ _ h₂ h₃ using fun P hP => basic_local_bump P (this P hP)
  have h₀ (P Q) (h : Q ∉ tsupport (χ P)) : ∀ᶠ R in 𝓝 Q, χ P R * g P R = 0 :=
    (notMem_tsupport_iff_eventuallyEq.1 h).mono fun R h => by simp [h]
  refine ⟨fun Q => ∑ P ∈ T, χ P Q * g P Q, fun P hP => ?_, fun Q hQ => SmoothAt.sum _ _ fun P hP => ?_⟩
  · filter_upwards [h₂ P hP, T.eventually_all.2 fun R hR => eventually_imp_distrib_left.2
      fun h : R ≠ P => h₀ R P fun h' => (h₃ R hR h' h.symm).2 hP] with Q (hQ : χ P Q = 1) h
    simp [Finset.sum_eq_single_of_mem P hP h, hQ]
  · by_cases h : Q ∈ tsupport (χ P)
    · exact (h₁ P hP Q).fun_mul (h₃ P hP h fun e => hQ (e ▸ hP)).1
    · exact smoothAt_of_eq_zero (h₀ P Q h)

theorem exists_smooth_extension {T : Set S.C} (hT : T.Finite) (g : S.C → S.C → ℂ)
    (hg : ∀ P, S.SmoothAt 0 0 (g P) P) : ∃ f, (∀ P ∈ T, f =ᶠ[𝓝 P] g P) ∧ S.IsSmoothEverywhere 0 0 f := by
  obtain ⟨f, h₁, h₂⟩ := exists_extension hT g fun P _ => nhdsWithin_le_nhds (hg P).eventually
  exact ⟨f, h₁, fun P => (em (P ∈ T)).elim (fun h => (hg P).congr (h₁ P h).symm) (h₂ P)⟩

theorem smoothAt_comp {φ : ℂ → ℂ} (h : S.SmoothAt 0 0 a P) (hφ : AnalyticAt ℂ φ (a P)) :
    S.SmoothAt 0 0 (fun Q => φ (a Q)) P := by
  refine smoothAt_of_surfaceContDiffAt ?_
  filter_upwards [h.eventually, (h.surfaceContDiffAt_of_smoothAt 0).continuousAt.eventually hφ.eventually_analyticAt] with Q h hφ n
  exact .comp (hφ.contDiffAt.restrict_scalars ℝ) (h.surfaceContDiffAt_of_smoothAt n)

theorem delbar_exp (h : S.SmoothAt 0 0 f P) :
    S.delBar₂ 0 (fun Q => Complex.exp (f Q)) P = Complex.exp (f P) * S.delBar₂ 0 f P := by
  have := (h.surfaceContDiffAt_of_smoothAt 1).differentiableAt (by simp)
  rw [chartCoeff_type_zero_zero] at this
  simp only [delBar₂, chartCoeff_type_zero_zero, dzBar, this.hasFDerivAt.cexp.fderiv, loc_pt]
  simp
  ring

theorem exists_primitive {g : ℂ → ℂ} {c : ℂ} (hg : MeromorphicAt g c) (h : planeResidue g c = 0) :
    ∃ m, MeromorphicAt m c ∧ deriv m =ᶠ[𝓝[≠] c] g := by
  have key (n : ℕ) : ∀ k : ℂ → ℂ, AnalyticAt ℂ k c → ∃ (r : ℂ) (m : ℂ → ℂ), MeromorphicAt m c ∧
      ∀ᶠ z in 𝓝[≠] c, HasDerivAt m (k z / (z - c) ^ (n + 1) - r / (z - c)) z := by
    induction n with
    | zero =>
      rintro k ⟨_, hk⟩
      obtain ⟨r, hr, hk⟩ := hk.has_fpower_series_dslope_fslope.analyticAt.exists_ball_analyticOnNhd
      obtain ⟨m, hm⟩ := hk.differentiableOn.isExactOn_ball
      refine ⟨k c, m, (DifferentiableOn.analyticAt (fun z hz => (hm z hz).differentiableAt.differentiableWithinAt)
        (Metric.ball_mem_nhds _ hr)).meromorphicAt, ?_⟩
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds c hr), self_mem_nhdsWithin] with z hz hc
      simpa [dslope_of_ne _ hc, slope_def_field, sub_div] using hm z hz
    | succ n ih =>
      intro k hk
      obtain ⟨r, m, hm, h⟩ := ih _ hk.deriv
      have := hk.meromorphicAt
      refine ⟨r / (n + 1), fun z => (m z - k z / (z - c) ^ (n + 1)) / (n + 1), by fun_prop, ?_⟩
      filter_upwards [h, nhdsWithin_le_nhds hk.eventually_analyticAt, self_mem_nhdsWithin] with z h (hk : AnalyticAt ℂ k z) hc
      have hc : z - c ≠ 0 := sub_ne_zero.2 hc
      refine ((h.fun_sub (hk.differentiableAt.hasDerivAt.fun_div (((hasDerivAt_id' z).sub_const c).fun_pow (n + 1))
        (pow_ne_zero _ hc))).div_const _).congr_deriv ?_
      have := Nat.cast_add_one_ne_zero (R := ℂ) n
      generalize z - c = y at hc
      push_cast
      field_simp
      ring
  have ⟨n, hn⟩ := hg
  obtain ⟨r, m, hm, e⟩ := key n _ ((analyticAt_id.fun_sub (analyticAt_const (v := c))).fun_mul hn)
  have e : g =ᶠ[𝓝[≠] c] fun z => deriv m z + r / (z - c) ^ (0 + 1) := by
    filter_upwards [e, self_mem_nhdsWithin] with z h hc
    have hc : z - c ≠ 0 := sub_ne_zero.2 hc
    simp [h.deriv, ← mul_assoc, ← pow_succ', hc]
  rw [planeResidue_congr e, planeResidue_add hm.deriv (by fun_prop), planeResidue_deriv hm, planeResidue_div_pow analyticAt_const] at h
  obtain rfl : r = 0 := by simpa using h
  exact ⟨m, hm, by simpa using e.symm⟩

end MainClauses.AnabelianReciprocity.Forms.Prym.Families.Harmonic
