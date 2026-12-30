import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Ascent.Shapiro
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Ascent.LineChoice
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Ascent.DualGreenClasses
open Matrix Function
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinSoluble.L.Crys.CrystallineAscent
open Lines
variable {p : ℕ} [Fact p.Prime] {C A ν : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] {S : Site p C A ν}
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  {S' : Site p C A ν} {X : Geo S} {X' : Geo S'} (E : X.Step X') {χ : S.X} {R n : Type} [NormedCommRing R] [NormedAlgebra C R]
  {γ g : X.K.toSubgroup} {q : Marked p} {Q : n → Marked p}

abbrev pivotMovingSubgroup : Subgroup X.K.toSubgroup := (((ramKer X'.K X'.T₀).subgroupOf X'.K ⊓ X'.tor.toMonoidHom.ker).map (inc E)).normalCore

def IsSplitPivot (γ : X.K.toSubgroup) : Prop := γ ∈ X.pivots ∧ ∀ a, ∃ γ' ∈ X'.pivots, inc E γ' = a * γ * a⁻¹

theorem exists_isSplitPivot : ∃ γ, IsSplitPivot E γ := E.pivot.imp fun _ h => ⟨h.1, fun a => (h.2 a a.2).imp fun _ h => ⟨h.1, Subtype.ext h.2⟩⟩

theorem inc_τ : inc E X'.τ ∈ inertiaOff X.K.toSubgroup X.T₀ := E.T₀_eq ▸ X'.τ_mem

theorem ramKer_pivotMovingSubgroup : (ramKer X.K E.T₁).subgroupOf X.K ≤ pivotMovingSubgroup E := Subgroup.normal_le_normalCore.2 fun g m => by
  have m : g.1 ∈ ramKer X'.K X'.T := ramKer_mono le_rfl E.sub₁ ((ramKer_eq E.level.stable E.le E.unr).ge m)
  exact ⟨⟨g, ramKer_le _ _ m⟩, ⟨ramKer_mono le_rfl X'.sub m, mem_of_mem_ramKer (H := X'.tor.toMonoidHom.ker) X'.level.stable
    (isClosed_singleton.preimage X'.tor.continuous) X'.tor_unr m⟩, rfl⟩

theorem core_pivotMovingSubgroup : core (inc E X'.τ) ≤ pivotMovingSubgroup E := by
  obtain ⟨w, n, m⟩ := inc_τ E
  have : Subgroup.normalClosure {inc E X'.τ} ≤ ((ramKer X'.K X'.T₀).subgroupOf X'.K).map (inc E) :=
    Subgroup.normal_le_normalCore.1 (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 fun a => ⟨cj E a X'.τ,
      I_le_ramKer (w := a.1 • w) _ (by rwa [E.T₀_eq, X.level₀.stable.smul_mem_iff a.2]) ⟨Place.conj_mem_I_smul.2 m, Subtype.prop _⟩, rfl⟩))
  refine Subgroup.normal_le_normalCore.2 ((Subgroup.commutator_mono this this).trans ?_)
  rw [← Subgroup.map_commutator]
  exact Subgroup.map_mono (le_inf (Subgroup.commutator_le_left _ _) ((Subgroup.commutator_mono le_top le_top).trans (Abelianization.commutator_subset_ker _)))

theorem inc_inK {x} (m : x ∈ X'.K.toSubgroup) : inc E (inK _ x) = inK _ x := by rw [inK_of_mem m, inK_of_mem (E.le m)]; rfl

theorem inK_conj {x} (m : x ∈ X'.K.toSubgroup) (a : X.K.toSubgroup) : inK _ (a.1 * x * a.1⁻¹) = cj E a (inK _ x) := by
  rw [inK_of_mem m]; exact inK_of_mem (cj E a ⟨x, m⟩).2

include E in
theorem conj_iff (a : X.K.toSubgroup) (x) : a.1 * x * a.1⁻¹ ∈ X'.K.toSubgroup ↔ x ∈ X'.K.toSubgroup :=
  ⟨fun m => by simpa [mul_assoc] using show a.1⁻¹ * (a.1 * x * a.1⁻¹) * a.1⁻¹⁻¹ ∈ X'.K from (cj E a⁻¹ ⟨_, m⟩).2, fun m => (cj E a ⟨x, m⟩).2⟩

theorem spans_up : Submodule.span C (.range fun g => twr X X.ι₀ χ (inc E g)) = ⊤ := by
  simp only [← twistedRep_map_reduction]
  exact spans_map (W := (twr X X.ι χ).pull (inc E)) (twr_comp_eq_pull E ▸ span_range_twistedRep_eq_top X' _) (f := (IsJet.r (C := C)).toRingHom) fun c => ⟨_, (IsJet.r (C := C)).commutes c⟩

variable (γ q) in
structure IsSplitLine : Prop where
  std : D.IsStd X.K q
  unr : q.w.I ≤ X.K
  not_mem : q.w ∉ E.T₁
  pv : IsSplitPivot E (inK _ q.φ)
  eq : X.ρ (inK _ q.φ) = X.ρ γ

variable {E}

theorem τ_ne (F : E.Fine χ) : (χ (X.tor (inc E X'.τ)) : C) ≠ (χ (X.tor (inc E X'.τ)) : C)⁻¹ := fun e =>
  X'.clean_τ _ F.gen'.1 (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by
    rw [show χ.comp E.φ _ = χ (X.tor (inc E X'.τ)) from congrArg χ (E.φ_tor _), sq, mul_eq_one_iff_eq_inv]; exact Units.ext (by simpa)⟩)

theorem IsSplitPivot.ω (v : IsSplitPivot E γ) : E.ω γ = 1 := let ⟨_, _, e⟩ := v.2 1; by simpa using congrArg E.ω e.symm

theorem IsSplitPivot.mul (v : IsSplitPivot E γ) (m : g ∈ pivotMovingSubgroup E) : IsSplitPivot E (g * γ) ∧ X.ρ (g * γ) = X.ρ γ := by
  obtain ⟨g, m, e⟩ : ∃ h ∈ pivotMovingSubgroup E, g * γ = γ * h := ⟨_, Subgroup.Normal.conj_mem' inferInstance _ m γ, by group⟩
  obtain ⟨g, ⟨a, b⟩, rfl⟩ := Subgroup.normalCore_le _ m
  have r : (inc E g).1 ∈ ramKer X.K X.T₀ := ramKer_mono E.le E.T₀_eq.ge a
  rw [e, map_mul, X.rep.ramKer X.level₀.stable r, mul_one]
  refine ⟨⟨X.pivot_mul _ v.1 _ r ((E.φ_tor g).symm.trans ((congrArg E.φ b).trans (map_one _))), fun a => ?_⟩, rfl⟩
  obtain ⟨x, hx, e⟩ := v.2 a
  obtain ⟨y, hy, e'⟩ := m a
  exact ⟨_, X'.pivot_mul x hx y hy.1 hy.2, by simp [e, e']⟩

theorem IsSplitPivot.frequently_isSplitLine (v : IsSplitPivot E γ) (m : g ∈ core (inc E X'.τ)) : ∃ᶠ q in D.near X.K (g * γ : X.K.toSubgroup), IsSplitLine E γ q := by
  obtain ⟨v, e⟩ := v.mul (core_pivotMovingSubgroup E m)
  generalize g * γ = x at v e
  have : ∀ᶠ y in D.nd x, ∀ M ∈ _, (y * x⁻¹).1 ∈ M := (eventually_countable_ball (Cheb.countable_unramOutside E.level.toIsPrimeSet)).2 fun M _ =>
    D.countableNhds_le_nhds x ((M.isOpen.preimage (continuous_mul_const x⁻¹).subtype_val).mem_nhds (by simp))
  refine (D.frequently_split x.2 (X.pivot_triv _ v.1).2).mp ?_
  filter_upwards [D.near_std, D.near_le_fresh (D.fresh_notMem E.level.finite), (D.tendsto_frobenius_near x).eventually this] with q s n H d
  have := v.mul (g := inK _ q.φ * x⁻¹) (ramKer_pivotMovingSubgroup E ((ProfiniteGrp.closedSubgroup_eq_sInf_open ⟨_, isClosed_ramKer X.K.toSubgroup E.T₁⟩).ge
    (Subgroup.mem_sInf.2 fun U hU => H ⟨U, hU.1⟩ fun w hw => (I_le_ramKer _ hw).trans hU.2)))
  rw [inv_mul_cancel_right] at this
  exact ⟨s, q.w.I_le_D.trans d, by simpa using n 1, this.1, this.2.trans e⟩

namespace IsSplitLine
variable (l : IsSplitLine E γ q)
include l

theorem φ_mem : q.φ ∈ X'.K.toSubgroup := (E.ker ⟨_, l.std.isFrob.mem⟩).1 (inK_of_mem l.std.isFrob.mem ▸ l.pv.ω)
theorem τ_mem : q.τ ∈ X'.K.toSubgroup := E.unr _ l.not_mem l.std.isTau.1
theorem split : q.w.Split X.K X'.K := l.std.D_le X'.K.isClosed l.τ_mem l.φ_mem

theorem twr_inK_eq_of_isSplitPivot (v : IsSplitPivot E γ) (f : X.Λ →+* R) : twr X f χ (inK _ q.φ) = twr X f χ γ := by
  simp only [twistedRep_apply, MatRep.map_apply, l.eq, (X.pivot_triv _ v.1).1, (X.pivot_triv _ l.pv.1).1]

theorem shift (n) : IsSplitLine E γ (shift q n) := by
  have d := l.std.1
  have t := pow_mem d.isTau.1 n
  have f : q.w.IsFrob X.K (q.τ ^ n * q.φ) := d.isFrob.isFrob_iff.2 (by
    rwa [(d.deep.commute ⟨q.w.I_le_D t.1, t.2⟩ ⟨d.isFrob.mem_D, d.isFrob.mem⟩).eq, inv_mul_cancel_left])
  have := l.pv.mul (g := ⟨_, t.2⟩) (ramKer_pivotMovingSubgroup E (I_le_ramKer _ l.not_mem t))
  rw [show ⟨_, t.2⟩ * inK X.K.toSubgroup q.φ = inK _ (q.τ ^ n * q.φ) by rw [inK_of_mem f.mem, inK_of_mem d.isFrob.mem]; rfl] at this
  exact ⟨.of_frob d.moving d.isTau.1 l.std.tame f (d.deep.2 ⟨f.mem_D, f.mem⟩), l.unr, l.not_mem, this.1, this.2.trans l.eq⟩

end IsSplitLine

variable (E γ Q) in
structure IsSplitLineFamily : Prop where
  ln : ∀ i, IsSplitLine E γ (Q i)
  inj : ∀ i j, ∀ g ∈ X.K.toSubgroup, g • (Q i).w = (Q j).w → i = j

theorem IsSplitLineFamily.lines (l : IsSplitLineFamily E γ Q) : X.AreLines Q :=
  ⟨⟨fun i => (l.ln i).std.1, fun i h => (l.ln i).not_mem (E.sub₁ (E.sub h)), l.inj⟩, fun i => (l.ln i).unr, fun i => (l.ln i).pv.1⟩

theorem IsSplitLineFamily.above (l : IsSplitLineFamily E γ Q) : X'.AreLines (E.above Q) where
  deep i := ((l.ln i.1).std.1.of_split E.le (l.ln _).split).conj (conj_iff E (sg E ^ i.2.1))
  not_mem i h := (l.ln i.1).not_mem ((E.level.stable.smul_mem_iff (sg E ^ i.2.1).2).1 (E.sub₁ h))
  inj := fun ⟨i, a⟩ ⟨j, b⟩ g m e => by
    have e : ((sg E ^ b.1)⁻¹ * (inc E ⟨g, m⟩ * sg E ^ a.1)).1 • (Q i).w = (Q j).w := by
      rw [Subgroup.coe_mul, Subgroup.coe_mul, mul_smul, mul_smul]; exact inv_smul_eq_iff.2 e
    obtain rfl := l.inj _ _ _ (Subtype.prop _) e
    have : E.ω (sg E) ^ b.1 = E.ω (sg E) ^ a.1 := by simpa [inv_mul_eq_one] using (E.ker _).2 ((l.ln i).split ⟨e, Subtype.prop _⟩)
    rw [Fin.ext ((primitive E).pow_inj b.2 a.2 (congrArg Units.val this))]
  unr i x m := by
    have m := Place.mem_I_smul.1 m
    rw [← conj_iff E (sg E ^ i.2.1)⁻¹, Subgroup.coe_inv, inv_inv]
    exact E.unr _ (l.ln i.1).not_mem ⟨m, (l.ln _).unr m⟩
  frob i := by
    obtain ⟨x, m, e⟩ := (l.ln i.1).pv.2 (sg E ^ i.2.1)
    rw [← inc_inK E (l.ln _).φ_mem, ← inc_cj_eq_mul_mul_inv, ← inK_conj E (l.ln _).φ_mem] at e
    rwa [inc_inj E e] at m

variable {x : Fin p → S.Pos A} {x' y' : S'.Pos A} {y : S.Pos A}

variable (E χ) in
theorem atPoint_ω (i : ℕ) : AtPoint (PointedIwasawaAlgebra X χ) E.T₁ (reducedRepTwist X χ (E.ω ^ i)) :=
  atPoint_reducedRepTwist χ (ω_pow E i) (E.sub.trans E.sub₁) fun g ⟨w, n, m⟩ => by simp [(E.ker g).2 (E.unr w n ⟨m, g.2⟩)]

theorem splitLines_abundant (F : E.Fine χ) (v : IsSplitPivot E γ) {e} (he : X.ι₀ ∘ X.ℓ (X.ρ γ) ⬝ᵥ e = 1 ∧ twr X X.ι₀ χ γ *ᵥ e = e) (sp : E.IsSplit χ x x') (i : Fin p) :
    Rich (PointedIwasawaAlgebra X χ) (reducedRepTwist X χ (E.ω ^ i.1)) E.T₁ (pPlaces p) (cnd X (reducedRepTwist X χ (E.ω ^ i.1)) (.span C (.range (S.vec₀ (x i))))) {q | IsSplitLine E γ q}
      (inc E X'.τ) γ (χ (X.tor (inc E X'.τ))) (X.ι₀ ∘ X.ℓ (X.ρ γ)) e where
  reg := isRegular (ω_pow E i) F.gen.1 (span_le_normalisedSemilocalCocycles_pow sp i) (sp.indep i) (atPoint_ω E χ i) E.level fun w m =>
    (F.tame w m).imp fun g h => ⟨h.1, by simp [(E.ker g).2 h.2.1], h.2.2.2⟩
  nonempty := ⟨_, X.reps.mem S.v⟩
  line q l := by
    have : reducedRepTwist X χ (E.ω ^ i.1) (inK _ q.φ) = twr X X.ι₀ χ γ := by simp [l.pv.ω, l.twr_inK_eq_of_isSplitPivot v]
    exact ⟨l.std, l.unr, l.not_mem, this ▸ twistedRep_isLineMat X _ _ v.1, he.1, this ▸ he.2⟩
  shift _ := IsSplitLine.shift
  frequentlyMem _ := v.frequently_isSplitLine
  scalar := by simp [twistedRep_inertia_eq_scalar X (inc_τ E)]
  eps := eps_τ X (inc_τ E)
  ne := τ_ne F
  spans := top_unique ((spans_up E (χ := χ)).ge.trans (Submodule.span_mono (Set.range_subset_iff.2 fun g => ⟨inc E g, by simp⟩)))

theorem reducedRepTwist_pow_zero : reducedRepTwist X χ (E.ω ^ (0 : Fin p).1) = twr X X.ι₀ χ := by rw [Fin.val_zero, pow_zero, twist_one_eq_twr]

variable (E χ Q) in
def IsGreenFunctionAt (o : n) (i : Fin p) (y : S.Pos A) (Γ : C) : Prop := ∀ h ∈ sel X (reducedRepTwist X χ (E.ω ^ i.1)) (E.T₁ ∪ primes X.K Q) (S.vec₀ y),
  let f := sf _ Q (X.rows X.ι₀ Q) h
  (∀ a ≠ o, f (.inr a) = 0) → f (.inl o) = f (.inr o) * Γ ∧ (f (.inr o) = 0 → h ∈ Cob (reducedRepTwist X χ (E.ω ^ i.1)))

theorem exists_choice (F : E.Fine χ) (v : IsSplitPivot E γ) (sp : E.IsSplit χ x x') (sp' : E.IsSplit χ (update x 0 y) y')
    (ne : ¬ Submodule.span C (.range (S.vec₀ (x 0))) ≤ .span C (.range (S.vec₀ y))) {G} (lt : G < Submodule.span C (.range (S.vec₀ (x 0)))) :
    ∃ (n : Type) (_ : Fintype n) (Q : n → _) (o : n) (Γ : Option (Fin p) → C), IsSplitLineFamily E γ Q ∧ (∀ c ≠ some 0, Γ c ≠ Γ (some 0)) ∧
      (∀ c, IsGreenFunctionAt E χ Q o (c.getD 0) (c.elim y x) (Γ c)) ∧ ∀ h ∈ sel X (twr X X.ι₀ χ) (E.T₁ ∪ primes X.K Q) (S.vec₀ (x 0)),
      (∀ a ≠ o, sf _ Q (X.rows X.ι₀ Q) h (.inr a) = 0) → ∀ z ∈ G, (h, z) ∈ Cls X (twr X X.ι₀ χ) → sf _ Q (X.rows X.ι₀ Q) h (.inr o) = 0 := by
  have := S.charZero
  obtain ⟨e, he⟩ := (twistedRep_isLineMat X X.ι₀ χ v.1).exists_fixed
  have r := splitLines_abundant F v he sp
  have r' := splitLines_abundant F v he sp' 0
  have lz := span_le_normalisedSemilocalCocycles_pow sp' 0
  rw [update_self] at r' lz
  have u : IsUnit ((χ (X.tor (inc E X'.τ)) : C) - 1) := Ne.isUnit fun e => τ_ne F (by simp [sub_eq_zero.1 e])
  have bd {W : MatRep _ ν C} {N h} (c : h ∈ Cob W) : D.Cond.locs X.place h ∈ cnd X W N := locs_mem_condition_iff.2 ⟨0, zero_mem _, fun u => c.imp fun t e g => by simp [e]⟩
  obtain ⟨I, Γ, ok, ac, ne, o, mo, H⟩ := exists_lines (ι := Option (Fin p)) (ρ := fun c => reducedRepTwist X χ (E.ω ^ (c.getD 0).1))
    (L := fun c => cnd X (reducedRepTwist X χ (E.ω ^ (c.getD 0).1)) (.span C (.range (S.vec₀ (c.elim y x))))) (Option.forall.2 ⟨r', r⟩) (some 0)
    (fun s => cnd X (reducedRepTwist X χ (E.ω ^ (0 : Fin p).1)) (cond s G (.span C (.range (S.vec₀ y))))) (fun _ => le_sup_left)
    (Bool.forall_bool.2 ⟨mt (le_of_condition_le (ω_pow E _) F.gen.1 (span_le_normalisedSemilocalCocycles_pow sp 0) lz) ne,
      mt (le_of_condition_le (ω_pow E _) F.gen.1 (span_le_normalisedSemilocalCocycles_pow sp 0) (lt.le.trans (span_le_normalisedSemilocalCocycles_pow sp 0))) lt.not_ge⟩) (by
      rintro (_ | i) n h c h' c' m eq
      · exact (Submodule.sub_mem_iff_left _ m).1 (bd (sees (r 0).scalar u (right_zero (r 0).spans he.1) (sub_mem c c') fun η m => by simp [eq η m]))
      exact bd (sees_twist (r 0).scalar (r i).scalar u (fun t H => right_zero (spans_up E (χ := χ)) he.1 t fun g => by simpa using H (inc E g))
        (s := sg E) (by rw [reducedRepTwist_pow_zero, reducedRepTwist_pow_apply]) (sub_ne_zero.2 ((primitive E).pow_ne_one_of_pos_of_lt (by simpa using n) i.2)).isUnit c c' eq))
  have rows : X.rows X.ι₀ (Subtype.val : I → _) = fun _ => X.ι₀ ∘ X.ℓ (X.ρ γ) := funext fun i => by rw [Geo.rows, IsSplitLine.eq (ok.1 i.2)]
  have Y {i y h} := (mem_sel_iff_cocycles (y := y) (h := h) ((atPoint_ω E χ i).mono Set.subset_union_left) (Bundle.level E.level (Subtype.val : I → _))).1
  refine ⟨I, inferInstance, Subtype.val, ⟨o, mo⟩, Γ, ⟨fun i => ok.1 i.2, fun i j g m e => Subtype.ext (ok.2 i i.2 j j.2 g m e)⟩, ne, ?_⟩
  unfold IsGreenFunctionAt
  rw [rows, ← reducedRepTwist_pow_zero (E := E)]
  refine ⟨fun c h m f => ?_, fun h m f z mz cl => (H (some 0) h (Y m) fun a m n => f ⟨a, m⟩ (mt Subtype.mk.inj n)).2 rfl (locs_mem_condition_iff.2 ⟨z, mz, cl⟩)⟩
  have f (a m n) := f ⟨a, m⟩ (mt Subtype.mk.inj n)
  exact ⟨(H c h (Y m) f).1, fun z => Bundle.mem_range_iff.1 (ac c (mem_Sel_iff.2 ⟨Y m, fun a m => (eq_or_ne a o).elim (· ▸ z) (f a m)⟩))⟩

end ArtinSoluble.L.Crys.CrystallineAscent
