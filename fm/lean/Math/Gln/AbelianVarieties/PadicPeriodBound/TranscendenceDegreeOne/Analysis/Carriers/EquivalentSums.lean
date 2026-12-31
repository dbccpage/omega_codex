import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.ScalesAndPlaces
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.ClosedConvexHull

open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Ca
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems HadamardCones
open JetTheory (NameSampleSpace Ren coord variableMap₂ Loc Indep FunOf pair finsetBoxSum)
open JetModuleSystems JetModuleSystems.S Classical Rc JetTheory.FiniteVariables
variable {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : PeriodBoundJetGap.Fld} {c : Rc A 𝕂 k ℛ 𝒞} {v : Win c.F}
  {σ σ' σ₁ σ₂ : Type} [Fintype σ] [Fintype σ'] [Fintype σ₁] [Fintype σ₂] {e e' : c.Fm σ} {f f' : ℕ → σ → NameSampleSpace → ℤ} {Γ Δ : ℕ → Type} {Y : Vr Γ} {Y' : Vr Δ}
def ut (c : Rc A 𝕂 k ℛ 𝒞) : Ut c.b := ⟨c.lg, fun _ => Real.log_natCast_nonneg _, c.tendsto_logScale_atTop₃⟩
abbrev pp (v : Win c.F) (Y : Vr Γ) : c.K.S.X (WindowMonomialIndex v) := (ut c).pt c.K.S (WindowMonomialIndex v) Y
theorem point_eq_auxPoint : c.K.pt (WindowMonomialIndex v) Y = pp v Y := rfl
theorem small_of_variable_property (h : c.Pv Y) : (ut c).Sm Y := let ⟨C, _, a⟩ := h.2; ⟨C, a.mono fun j a => ⟨h.1 j, a.1⟩⟩
abbrev xa (v : Win c.F) (e : c.Fm σ) (f : ℕ → σ → NameSampleSpace → ℤ) := run v 0 (2 * k) e f
def a1 (v : Win c.F) (e : c.Fm σ) (f : ℕ → σ → NameSampleSpace → ℤ) : σ × Fin (2 * k) → c.K.S.X (WindowMonomialIndex v) :=
  atm v (fun p => p.2) (fun j p => e j p.1) fun j p => f j p.1
abbrev Pts (v : Win c.F) : Set (c.K.S.X (WindowMonomialIndex v)) := {y | ∃ (Γ : ℕ → Type) (Y : Vr Γ), c.Pv Y ∧ y = c.K.pt (WindowMonomialIndex v) Y}
theorem point_mem_convexHull (h : c.Pv Y) : pp v Y ∈ co (Pts v) := sub_co _ ⟨_, _, h, rfl⟩
def al (c : Rc A 𝕂 k ℛ 𝒞) : ℝ := 2 * k * limUnder c.UU fun j => Real.log (c.sc 4 j) / c.lg j
theorem ad_sub (h : c.Ad f) (i : σ' → σ) : c.Ad fun j α => f j (i α) :=
  let ⟨b, I, a⟩ := h; ⟨fun j α => b j (i α), I, a.mono fun _ ⟨T, a⟩ => ⟨T, fun _ => a.1 _, a.2⟩⟩
theorem equivalentSums_comp_injective (h : c.Sm' e f) {i : σ' → σ} (hi : i.Injective) : c.Sm' (fun j α => e j (i α)) fun j α => f j (i α) :=
  ⟨ad_sub h.1 i, h.2.mono fun _ q => ⟨q.1.comp i hi, fun _ => q.2 _⟩⟩
theorem gen_of (h : c.Sm' e f) : Gen (σ := σ × Fin (2 * k)) (fun p => p.2) (fun j p => e j p.1) fun j p => f j p.1 :=
  ⟨fun p => p.2.2, ad_sub h.1 Prod.fst, fun r => equivalentSums_comp_injective h (σ' := {p : σ × Fin (2 * k) // (p.2 : ℕ) = r}) (i := fun p => p.1.1) fun p q a => Subtype.ext (Prod.ext a (Fin.ext (p.2.trans q.2.symm)))⟩
variable (H : c.Regs) (I : c.WindowInRange v) (h : c.Sm' e f)
include H I h
theorem rx : RegX v (σ := σ × Fin (2 * k)) (fun p => p.2) (fun j p => e j p.1) fun j p => f j p.1 := H.x v I _ _ _ _ (gen_of h)
theorem xa_spec {B} (fl : Flat B) (m : ∀ p, a1 v e f p ∈ co B) : xa v e f ∈ co B ∧ ∀ z ∈ co B, ip z (xa v e f) = ∑ p, ip z (a1 v e f p) := by
  have s : ∀ r (l : r < 2 * k), hon v (0 + r) e f = finsetBoxSum Finset.univ fun α => a1 v e f (α, ⟨r, l⟩) := fun r l =>
    (zero_add r).symm ▸ (H.x v I σ (fun _ => r) e f ⟨fun _ => l, h.1, fun _ => equivalentSums_comp_injective h Subtype.val_injective⟩).split r l fun _ => rfl
  have q := fun r l => s r l ▸ boxSum_mem_convexHull_and_inner_eq_sum fl (fun α => m (α, ⟨r, l⟩)) Finset.univ
  refine ⟨(cone_convexHull B).boxSum fun r l => (q r l).1, fun z a => ?_⟩
  rw [xa, run, flatCone_inner_boxSum fl a fun r l => (q r l).1, Finset.sum_range, sum_prod_type_right]
  exact Finset.sum_congr rfl fun r _ => (q r r.2).2 z a
theorem xa_sub {i : σ' → σ} (hi : i.Injective) : xa v (fun j α => e j (i α)) (fun j α => f j (i α)) ∈ co (Set.range (a1 v e f)) ∧
    ∀ z ∈ co (Set.range (a1 v e f)), ip z (xa v (fun j α => e j (i α)) fun j α => f j (i α)) = ∑ p : σ' × Fin (2 * k), ip z (a1 v e f (i p.1, p.2)) :=
  xa_spec H I (equivalentSums_comp_injective h hi) (rx H I h).flat.1 fun p => sub_co _ ⟨(i p.1, p.2), rfl⟩
theorem atomPoint_eq_box_univ : xa v e f = finsetBoxSum Finset.univ (a1 v e f) := by
  have a := xa_sub H I h Function.injective_id
  have b := boxSum_mem_convexHull_and_inner_eq_sum (rx H I h).flat.1 (fun p => sub_co _ ⟨p, rfl⟩) Finset.univ
  exact flat_ext (by rintro _ (rfl | rfl); exacts [(a.2 _ a.1).trans (b.2 _ a.1).symm, (a.2 _ b.1).trans (b.2 _ b.1).symm])
theorem xa_nrm : nrm (xa v e f) ^ 2 = card σ * al c := by
  have a := xa_sub H I h Function.injective_id
  have r := rx H I h
  have e : ∀ p, nrm (a1 v e f p) ^ 2 = limUnder c.UU fun j => Real.log (c.sc 4 j) / c.lg j := fun p => (r.nrm p).limUnder_eq.symm
  rw [← coneInner_self]
  refine (a.2 _ a.1).trans ((Finset.sum_congr rfl fun p _ => (coneInner_comm _ _).trans ((a.2 _ (sub_co _ ⟨p, rfl⟩)).trans
    ((Finset.sum_eq_single p (fun q _ n => r.flat.2 p q n.symm) (by simp)).trans ((coneInner_self _).trans (e p))))).trans ?_)
  simp [al, mul_assoc]
theorem xa_perp : Perp (Pts v) {xa v e f} := (rx H I h).perp.symm.mono' (sub_co _) (Set.singleton_subset_iff.2 (xa_sub H I h Function.injective_id).1)
theorem xa_mem : xa v e f ∈ c.BoundedElements₂ (fun j => c.wt (pw v 1) j * c.τ j ^ 2) _ := (c.isCone_boundCone _ _).boxSum fun r l => (H.hon v I σ _ (by omega) e f h).1.ex.1
theorem xa_join {i₁ : σ₁ → σ} {i₂ : σ₂ → σ} (b : (Sum.elim i₁ i₂).Bijective) {x₁ x₂} (e₁ : x₁ = xa v (fun j α => e j (i₁ α)) fun j α => f j (i₁ α))
    (e₂ : x₂ = xa v (fun j α => e j (i₂ α)) fun j α => f j (i₂ α)) : xa v e f = x₁ ⊞₂ x₂ ∧ ip x₁ x₂ = 0 ∧ Perp (Pts v) {x₁, x₂} := by
  have j₁ : i₁.Injective := b.1.comp Sum.inl_injective
  have j₂ : i₂.Injective := b.1.comp Sum.inr_injective
  have a := xa_sub H I h Function.injective_id
  have a₁ := e₁ ▸ xa_sub H I h j₁
  have a₂ := e₂ ▸ xa_sub H I h j₂
  have q : xa v e f = x₁ ⊞₂ x₂ := flat_ext fun z m => by
    have m : z ∈ co (Set.range (a1 v e f)) := by rcases m with rfl | rfl; exacts [a.1, (cone_convexHull _).box a₁.1 a₂.1]
    rw [(rx H I h).flat.1.inner_box_add_of_flat a₁.1 a₂.1 m, a₁.2 z m, a₂.2 z m]
    refine (a.2 z m).trans ?_
    simp only [sum_prod_type, id]
    rw [← b.sum_comp, sum_sum_type]; rfl
  refine ⟨q, ?_, (rx H I h).perp.symm.mono' (sub_co _) (by rintro _ (rfl | rfl); exacts [a₁.1, a₂.1])⟩
  have := xa_nrm H I h
  rw [q, nrm_box_sq, ← card_of_bijective b, card_sum] at this
  have n₁ := e₁ ▸ xa_nrm H I (equivalentSums_comp_injective h j₁)
  have n₂ := e₂ ▸ xa_nrm H I (equivalentSums_comp_injective h j₂)
  push_cast at this; linarith
omit H I h in
theorem boxSum_congr_of_lt₂ {X : Type*} [MetricSpace X] [Hadamard X] [HCone X] {u u' : ℕ → X} {n : ℕ} (a : ∀ i < n, u i = u' i) : boxSum u n = boxSum u' n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [boxSum, boxSum, ih fun i l => a i (by omega), a n (by omega)]
omit H I h in
theorem boxSum_map_auxiliary {X Y : Type*} [MetricSpace X] [Hadamard X] [HCone X] [MetricSpace Y] [Hadamard Y] [HCone Y] {r : X → Y} (i : Iso r) (u : ℕ → X) (n : ℕ) :
    r (boxSum u n) = boxSum (fun a => r (u a)) n := by
  induction n with
  | zero => exact i.zero
  | succ n ih => rw [boxSum, boxSum, i.box, ih]
theorem xa_gl (h' : c.Sm' e' f') (M : ℕ → Matrix σ σ ℤ) (q : ∀ᶠ j in c.UU, ∀ α, e' j α = ∑ γ, M j α γ • e j γ ∧ f' j α = ∑ γ, M j α γ • f j γ) :
    xa v e' f' = xa v e f := boxSum_congr_of_lt₂ fun r l => (H.hon v I σ _ (by omega) e f h).1.gl M e' f' h' q
theorem xa_congr (h' : c.Sm' e' f') (q : ∀ᶠ j in c.UU, e' j = e j ∧ f' j = f j) : xa v e' f' = xa v e f :=
  xa_gl H I h h' 1 (q.mono fun j a α => by simp [a.1, a.2, one_apply])
theorem xa_shift (h' : c.Sm' e f') (p : c.Pv Y) (q : ∀ᶠ j in c.UU, ∀ α, FunOf (f' j α - f j α) (Y j)) : pp v Y ⊞₂ xa v e f' = pp v Y ⊞₂ xa v e f := by
  rw [atomPoint_eq_box_univ H I h, atomPoint_eq_box_univ H I h', box_comm, box_comm (pp v Y)]
  exact (rx H I h).shift Y _ p (gen_of h') (q.mono fun _ a _ => a _)
theorem rename_atomPoint {g : ℕ → Ren} (a : ∀ j s, c.ξ j s ∘ (g j).1 = c.ξ j s) (d : c.Ad fun j α => f j α ∘ (g j).1.symm) :
    c.K.S.ren g (xa v e f) = xa v e fun j α => f j α ∘ (g j).1.symm :=
  (boxSum_map_auxiliary (c.K.S.rename_iso g) _ _).trans (boxSum_congr_of_lt₂ fun r l => (H.hon v I σ _ (by omega) e f h).1.ren g a d)
omit H I h in
theorem xa_op {o : c.CommutativeCoefficients₂ c.K.K} {t} (q : IsQuasiIsomorphism₂ (o.on (M := WindowMonomialIndex v) t)) (a : ∀ r < 2 * k, c.K.S.op (o.on (M := WindowMonomialIndex v) t) (c.K.S.cp 1 (hon v r e f)) = c.K.S.cp 1 (hon v r e' f'))
    (p : (ut c).Sm Y) : c.K.S.op (o.on (M := WindowMonomialIndex v) t) (c.K.S.cp 1 (pp v Y ⊞₂ xa v e f)) = c.K.S.cp 1 (pp v Y ⊞₂ xa v e' f') := by
  have i := c.K.S.cp_iso (ι := WindowMonomialIndex v) (ν := o.ν) 1
  rw [i.box, i.box, (c.K.S.op_iso _ q).box, cp_pt (Y' := Y) p (.of_forall fun _ _ => ⟨funOf_refl _, funOf_refl _⟩), op_pt p q, xa, xa, run, run, boxSum_map_auxiliary i, boxSum_map_auxiliary i,
    boxSum_map_auxiliary (c.K.S.op_iso _ q), boxSum_congr_of_lt₂ fun r l => a _ (by omega)]
theorem xa_aff (h' : c.Sm' e' f) (o : c.CommutativeCoefficients₂ c.K.K) (g : ∀ j, c.LevelAffineMap j (o.𝔞 j)) (q : IsQuasiIsomorphism₂ (o.on (M := WindowMonomialIndex v) fun j => affM v j fun _ => g j))
    (a : ∀ᶠ j in c.UU, ∀ α, (fun y => (e j α y : o.𝔞 j)) ᵥ* (g j).a = (fun y => (e' j α y : o.𝔞 j)) ∧ (fun y => (e j α y : o.𝔞 j)) ᵥ* (g j).b = 0) (p : (ut c).Sm Y) :
    c.K.S.op (o.on (M := WindowMonomialIndex v) fun j => affM v j fun _ => g j) (c.K.S.cp 1 (pp v Y ⊞₂ xa v e f)) = c.K.S.cp 1 (pp v Y ⊞₂ xa v e' f) :=
  xa_op q (fun r l => (H.hon v I σ r l e f h).2.aff o _ 0 e' f h' q (by
    filter_upwards [a, D₁_pos (c := c), c.Q_top.eventually_gt_atTop 0] with j a d o α
    refine ⟨funext fun _ => by simp [lin], fun y => ?_⟩
    rw [vecMul_fromCols, (a α).1, (a α).2]
    cases y <;> simp [d.ne', o.ne'])) p
theorem w_nrm {p} (m : p ∈ co (Pts v)) : ip p (xa v e f) = 0 ∧ nrm (p ⊞₂ xa v e f) ^ 2 = nrm p ^ 2 + card σ * al c := by
  have := xa_perp H I h p m _ (sub_co _ rfl)
  exact ⟨this, by rw [nrm_box_sq, this, xa_nrm H I h]; ring⟩
theorem w_sum {p : ℕ → c.K.S.X (WindowMonomialIndex v)} (m : ∀ a, p a ∈ co (Pts v)) (n : ℕ) :
    nrm (boxSum (fun a => p a ⊞₂ xa v e f) n) ^ 2 = nrm (boxSum p n) ^ 2 + n ^ 2 * (card σ * al c) := by
  rw [(xa_perp H I h).sum fun a _ => ⟨m a, sub_co _ rfl⟩, boxSum_const, nrm_box_sq, coneInner_smul_right, (w_nrm H I h ((cone_convexHull _).boxSum fun a _ => m a)).1,
    nrm_smul, mul_pow, xa_nrm H I h]; simp
theorem w_eqv (h' : c.Sm' e' f') (M : ℕ → Matrix σ σ ℤ) {f''} (h'' : c.Sm' e' f'') (q : ∀ᶠ j in c.UU, ∀ α, e' j α = ∑ γ, M j α γ • e j γ ∧ f'' j α = ∑ γ, M j α γ • f j γ)
    {Θ : ℕ → Type} {U : Vr Θ} (p : c.Pv U) {m : ℕ} (d : ∀ᶠ j in c.UU, (FunOf (Y j) (U j) ∧ Dt m (Y j) (U j)) ∧ (FunOf (Y' j) (U j) ∧ Dt m (Y' j) (U j)) ∧
      ∀ α, FunOf (f' j α - f'' j α) (U j)) : pp v Y' ⊞₂ xa v e' f' = pp v Y ⊞₂ xa v e f := by
  have t : ∀ {Γ} {Y : Vr Γ}, (∀ᶠ j in c.UU, FunOf (Y j) (U j) ∧ Dt m (Y j) (U j)) → pp v U = pp v Y := fun a => pt_det (small_of_variable_property p) (m := fun _ => m + 1)
    (tendsto_const_nhds.div_atTop c.tendsto_logScale_atTop₃) (a.mono fun j a => ⟨(p.1 j).funOf a.1, (Det.of_le (ker_le_ker a.1)).mono (by omega), a.2.mono (by omega)⟩)
  rw [← t (d.mono fun _ a => a.1), ← t (d.mono fun _ a => a.2.1), xa_shift H I h'' h' p (d.mono fun _ a => a.2.2), xa_gl H I h h'' M q]

end TranscendenceDegreeOne.E.Ca
