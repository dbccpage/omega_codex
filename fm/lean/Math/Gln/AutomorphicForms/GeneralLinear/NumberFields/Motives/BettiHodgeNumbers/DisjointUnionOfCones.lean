import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.BettiHodgeNumbers.FormsOnCones
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

open Filter ComplexConjugate Topology Matrix
open scoped ContDiff Classical

noncomputable section
namespace GeneralLinearForms.DeRham
variable {ι σ T : Type} [Fintype ι] [Fintype σ] [Fintype T] {n : ℕ}

section
variable {Z : Set (ι → ℂ)} {α β : ComplexDifferentialForm ι n} (e : ∀ x ≠ 0, α x = β x)
include e
theorem IsForm.congr (h : IsForm β) : IsForm α := ⟨h.1.congr e, fun x hx t ht c v => by rw [e _ hx, e _ (smul_ne_zero ht hx), h.2 x hx t ht]⟩
theorem extDeriv_congr {x} (hx : x ≠ 0) : extDeriv α x = extDeriv β x := EventuallyEq.extDeriv_eq (mem_of_superset (isOpen_compl_singleton.mem_nhds hx) e)
variable (h0 : 0 ∉ Z)
include h0
theorem Closed.congr (h : Closed Z β) : Closed Z α := ⟨h.1.congr e, fun x v t => extDeriv_congr e (t.ne h0) ▸ h.2 x v t⟩
theorem Exact.congr (h : Exact Z β) : Exact Z α := by
  have : Exact Z (α - β) := IsZeroOnTangents.exact fun x v t => by rw [Pi.sub_apply, e _ (t.ne h0), sub_self]; rfl
  exact sub_add_cancel α β ▸ (exactS h0 n).add_mem this h
theorem IsClosedOfBidegree.congr {p q} (h : IsClosedOfBidegree Z p q β) : IsClosedOfBidegree Z p q α := ⟨h.1, h.2.1.congr e h0, fun x v z t => e _ (t.ne h0) ▸ h.2.2 x v z t⟩
end

structure Slots (c : T → (ι → ℂ) →L[ℝ] σ → ℂ) (w : T → (σ → ℂ) →L[ℝ] ι → ℂ) : Prop where
  cs (r) (z : ℂ) (x) : c r (z • x) = RingHom.id ℂ z • c r x
  ws (r) (z : ℂ) (x) : w r (z • x) = z • w r x
  wc (r r' x) : w r (c r' x) = if r = r' then x else 0
  ne : ∀ y ≠ 0, ∃ r, w r y ≠ 0

namespace Slots
def sq (x : ι → ℂ) : ℝ := ∑ i, ‖x i‖ ^ 2
theorem sq_nonneg' (x : ι → ℂ) : 0 ≤ sq x := Finset.sum_nonneg fun _ _ => by positivity
theorem sq_pos {x : ι → ℂ} (h : x ≠ 0) : 0 < sq x := let ⟨i, k⟩ := Function.ne_iff.1 h
  Finset.sum_pos' (fun _ _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 k) 2⟩
theorem sq_smul (t : ℂ) (x : ι → ℂ) : sq (t • x) = ‖t‖ ^ 2 * sq x := by simp [sq, Finset.mul_sum, mul_pow]
theorem sq_zero : sq (0 : ι → ℂ) = 0 := by simp [sq]
theorem contDiff_sq : ContDiff ℝ ∞ (sq (ι := ι)) := ContDiff.sum fun i _ => (contDiff_apply ℝ ℂ i).norm_sq ℂ

variable (w : T → (σ → ℂ) →L[ℝ] ι → ℂ)
def arg (r : T) (y : σ → ℂ) : ℝ := 2 * (sq (w r y) / ∑ r', sq (w r' y)) - 1

def ext (r : T) : ComplexDifferentialForm ι n →ₗ[ℂ] ComplexDifferentialForm σ n where
  toFun α y := Real.smoothTransition (arg w r y) • pb (w r) α y
  map_add' a b := by ext y v; simp [pullbackForm_apply]
  map_smul' z a := by ext y v; simp [pullbackForm_apply, mul_left_comm]

theorem ext_apply (r) (α : ComplexDifferentialForm ι n) (y v) : ext w r α y v = Real.smoothTransition (arg w r y) • α (w r y) (w r ∘ v) := rfl
theorem arg_zero {r y} (h : w r y = 0) : arg w r y = -1 := by simp [arg, h, sq_zero]

variable {w} {c : T → (ι → ℂ) →L[ℝ] σ → ℂ} (S : Slots c w)
include S

theorem inj (r) : Function.Injective (c r) := Function.LeftInverse.injective (g := w r) fun x => by simp [S.wc]

theorem isForm_ext (r) {α : ComplexDifferentialForm ι n} (h : IsForm α) : IsForm (ext w r α) := by
  refine ⟨fun y hy => ContDiffAt.contDiffWithinAt ?_, fun y hy t ht k v => ?_⟩
  · have a : ContDiffAt ℝ ∞ (arg w r) y := by
      obtain ⟨r', k⟩ := S.ne y hy
      have d (r) : ContDiffAt ℝ ∞ (fun y => sq (w r y)) y := (contDiff_sq.comp (w r).contDiff).contDiffAt
      have p : 0 < ∑ r, sq (w r y) := Finset.sum_pos' (fun _ _ => sq_nonneg' _) ⟨r', Finset.mem_univ _, sq_pos k⟩
      exact (contDiffAt_const.mul ((d r).div (ContDiffAt.sum fun r _ => d r) p.ne')).sub contDiffAt_const
    by_cases k : w r y = 0
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ((a.continuousAt.eventually_lt continuousAt_const (g := fun _ => 0) (by simp [arg_zero w k])).mono fun x l => ?_)
      ext v; simp [ext_apply, Real.smoothTransition.zero_of_nonpos l.le]
    · have b : ContDiffAt ℝ ∞ (α ∘ w r) y := (h.1.contDiffAt (isOpen_compl_singleton.mem_nhds k)).comp y (w r).contDiff.contDiffAt
      exact (Real.smoothTransition.contDiffAt.comp y a).smul ((pbC (w r)).contDiff.contDiffAt.comp y b)
  have a : arg w r (t • y) = arg w r y := by
    simp only [arg, S.ws, sq_smul, ← Finset.mul_sum]
    rw [mul_div_mul_left _ _ (by simpa using ht)]
  rw [ext_apply, ext_apply, a]
  by_cases l : w r y = 0
  · simp [arg_zero w l, Real.smoothTransition.zero_of_nonpos]
  · rw [← h.2 _ l t ht k, S.ws]
    exact congrArg _ (congrArg _ (funext fun i => by simp [S.ws]))

theorem pb_ext_eq_ite (r r') (α : ComplexDifferentialForm ι n) {x} (hx : x ≠ 0) : pb (c r') (ext w r α) x = if r = r' then α x else 0 := by
  ext v
  rw [pullbackForm_apply, ext_apply]
  split_ifs with e
  · subst e
    have : arg w r (c r x) = 1 := by
      simp only [arg, S.wc, apply_ite sq, sq_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, div_self (sq_pos hx).ne']; norm_num
    simp [this, S.wc, Function.comp_def]
  · simp [arg_zero w (show w r (c r' x) = 0 by simp [S.wc, e]), Real.smoothTransition.zero_of_nonpos]

variable {Z : T → Set (ι → ℂ)} (h0 : ∀ r, 0 ∉ Z r)
include h0

theorem zero : 0 ∉ ⋃ r, c r '' Z r := by
  simp only [Set.mem_iUnion]
  rintro ⟨r, x, m, e⟩
  exact h0 r (S.inj r (e.trans (map_zero _).symm) ▸ m)

theorem tangent {y} {v : Fin n → σ → ℂ} (t : Tangent (⋃ r, c r '' Z r) y v) : ∃ r x u, Tangent (Z r) x u ∧ y = c r x ∧ v = c r ∘ u := by
  obtain ⟨r, x, m, rfl⟩ := Set.mem_iUnion.1 t.1
  choose γ a b d using t.2
  have x0 (i) : w r (γ i 0) = x := by simp [a, S.wc]
  have b' (i) : HasDerivAt (w r ∘ γ i) (w r (v i)) 0 := (w r).hasFDerivAt.comp_hasDerivAt 0 (b i)
  have k (i) : ∀ᶠ s in 𝓝 0, w r (γ i s) ∈ Z r ∧ γ i s = c r (w r (γ i s)) := by
    filter_upwards [d i, (b' i).continuousAt.eventually_ne (y := 0) fun e => h0 r (((x0 i).symm.trans e) ▸ m)] with s l ne
    obtain ⟨r', x', m', e⟩ := Set.mem_iUnion.1 l
    rw [Function.comp_apply, ← e, S.wc] at ne
    obtain rfl : r = r' := by_contra fun q => ne (ite_eq_right q)
    simp [← e, S.wc, m']
  exact ⟨r, x, w r ∘ v, ⟨m, fun i => ⟨_, x0 i, b' i, (k i).mono fun _ => And.left⟩⟩, rfl, funext fun i =>
    (b i).unique (((c r).hasFDerivAt.comp_hasDerivAt 0 (b' i)).congr_of_eventuallyEq ((k i).mono fun _ => And.right))⟩

theorem null {α : ComplexDifferentialForm σ n} (h : ∀ r, IsZeroOnTangents (Z r) (pb (c r) α)) : IsZeroOnTangents (⋃ r, c r '' Z r) α := fun _ _ t => by
  obtain ⟨r, x, u, t', rfl, rfl⟩ := S.tangent h0 t
  exact h r x u t'

theorem extDeriv_pullbackForm_of_ne_zero {α : ComplexDifferentialForm σ n} (a : IsForm α) (r) {x} (hx : x ≠ 0) : extDeriv (pb (c r) α) x = pb (c r) (extDeriv α) x :=
  extDeriv_pullbackForm (a.diff fun e => hx (S.inj r (e.trans (map_zero _).symm)))

theorem closed {α : ComplexDifferentialForm σ n} (a : IsForm α) (h : ∀ r, Closed (Z r) (pb (c r) α)) : Closed (⋃ r, c r '' Z r) α :=
  ⟨a, S.null h0 fun r x v t => S.extDeriv_pullbackForm_of_ne_zero h0 a r (t.ne (h0 r)) ▸ (h r).2 x v t⟩

theorem pure {p q} {α : ComplexDifferentialForm σ n} (e : p + q = n) (a : IsForm α) (h : ∀ r, IsClosedOfBidegree (Z r) p q (pb (c r) α)) : IsClosedOfBidegree (⋃ r, c r '' Z r) p q α :=
  ⟨e, S.closed h0 a fun r => (h r).2.1, fun _ _ z t => by
    obtain ⟨r, x, u, t', rfl, rfl⟩ := S.tangent h0 t
    exact (congrArg _ (funext fun i => (S.cs ..).symm)).trans ((h r).2.2 x u z t')⟩

theorem exact {α : ComplexDifferentialForm σ n} (h : ∀ r, Exact (Z r) (pb (c r) α)) : Exact (⋃ r, c r '' Z r) α := by
  cases n with
  | zero => exact S.null h0 h
  | succ m =>
    choose β b k using h
    have f : IsForm (∑ r, ext w r (β r)) := Finset.sum_induction _ IsForm (fun _ _ => IsForm.add) isForm_zero fun r _ => S.isForm_ext r (b r)
    refine ⟨_, f, S.null h0 fun r x v t => .trans ?_ (k r x v t)⟩
    have e (y) (hy : y ≠ 0) : pb (c r) (∑ r, ext w r (β r)) y = β r y := by
      refine (congrFun (map_sum (pbL (c r)) ..) y).trans ((Finset.sum_apply ..).trans ((Finset.sum_congr rfl fun r' _ => S.pb_ext_eq_ite r' r _ hy).trans ?_))
      simp
    rw [Pi.sub_apply, ← extDeriv_congr e (t.ne (h0 r)), S.extDeriv_pullbackForm_of_ne_zero h0 f r (t.ne (h0 r))]
    rfl

theorem iso {V : Type 1} [AddCommGroup V] [Module ℂ V] {s t : T} {k : ComplexDifferentialForm σ n →ₗ[ℂ] V} {U A} {F : Module.End ℂ V} (st : s ≠ t) (zz : Z s = Z t)
    (M : (σ → ℂ) →L[ℝ] σ → ℂ) (Ms : ∀ (z : ℂ) x, M (z • x) = RingHom.id ℂ z • M x) (Mi : Function.Injective M) (Mc : ∀ r x, M (c r x) = c (Equiv.swap s t r) x)
    (I : Iso (⋃ r, c r '' Z r) k U A) (hF : ∀ α, Closed (⋃ r, c r '' Z r) α → k (pb M α) = F (k α)) :
    ∃ k' : ComplexDifferentialForm ι n →ₗ[ℂ] V, Iso (Z s) k' (U ⊓ LinearMap.ker (F + 1)) A := by
  let g : ComplexDifferentialForm ι n →ₗ[ℂ] ComplexDifferentialForm σ n := ext w s - ext w t
  let ε (r : T) : ℂ := (if s = r then 1 else 0) - if t = r then 1 else 0
  have y0 := S.zero h0
  have res (r) (α) (x) (hx : x ≠ 0) : pb (c r) (g α) x = (ε r • α) x := by
    refine (congrArg₂ (· - ·) (S.pb_ext_eq_ite s r α hx) (S.pb_ext_eq_ite t r α hx)).trans ?_
    simp only [ε, sub_smul, Pi.sub_apply]; split_ifs <;> simp
  have cases (r) : r = s ∨ r = t ∨ ε r = 0 ∧ Equiv.swap s t r = r := by
    by_cases a : r = s; · exact .inl a
    by_cases b : r = t; · exact .inr (.inl b)
    exact .inr (.inr ⟨by simp [ε, Ne.symm a, Ne.symm b], Equiv.swap_apply_of_ne_of_ne a b⟩)
  have εs : ε s = 1 := by simp [ε, st.symm]
  have εt : ε t = -1 := by simp [ε, st]
  have all {P : Set (ι → ℂ) → ComplexDifferentialForm ι n → Prop} {α} (z : ∀ r, P (Z r) 0) (h : ∀ a : ℂ, P (Z s) (a • α)) (r) : P (Z r) (ε r • α) := by
    obtain rfl | rfl | ⟨e, -⟩ := cases r
    exacts [h _, zz ▸ h _, by rw [e, zero_smul]; exact z r]
  have fm {α} (h : IsForm α) : IsForm (g α) := by
    have := (S.isForm_ext s h).add ((S.isForm_ext t h).smul (-1))
    rwa [neg_one_smul, ← sub_eq_add_neg] at this
  have cl {α} (h : Closed (Z s) α) : Closed (⋃ r, c r '' Z r) (g α) := S.closed h0 (fm h.1) fun r =>
    .congr (res r α) (h0 r) (all (P := (Closed · ·)) (fun r => (closedS (h0 r) n).zero_mem) (fun a => (closedS (h0 s) n).smul_mem a h) r)
  have mp (r) : Set.MapsTo (c r) (Z r) (⋃ r, c r '' Z r) := fun x m => Set.mem_iUnion.2 ⟨r, x, m, rfl⟩
  have mM : Set.MapsTo M (⋃ r, c r '' Z r) (⋃ r, c r '' Z r) := fun y m => by
    obtain ⟨r, x, m, rfl⟩ := Set.mem_iUnion.1 m
    refine Mc r x ▸ mp _ ?_
    obtain rfl | rfl | ⟨-, e⟩ := cases r
    exacts [by rwa [Equiv.swap_apply_left, ← zz], by rwa [Equiv.swap_apply_right, zz], by rwa [e]]
  have pM (r) (β : ComplexDifferentialForm σ n) : pb (c r) (pb M β) = pb (c (Equiv.swap s t r)) β := by
    ext x v; simp only [pullbackForm_apply, Mc, Function.comp_def]
  have same {a b} (ha : Closed (⋃ r, c r '' Z r) a) (hb : Closed (⋃ r, c r '' Z r) b) (e : ∀ r x, x ≠ 0 → pb (c r) a x = pb (c r) b x) : k a = k b :=
    sub_eq_zero.1 ((map_sub ..).symm.trans ((I.ker ((closedS y0 n).sub_mem ha hb)).2 (IsZeroOnTangents.exact (S.null h0 fun r x v t =>
      sub_eq_zero.2 (DFunLike.congr_fun (e r x (t.ne (h0 r))) v)))))
  refine ⟨k ∘ₗ g, fun {α} h => ⟨I.mem (cl h), ?_⟩, fun {α} h => (I.ker (cl h)).trans ⟨fun e => ?_, fun e => S.exact h0 fun r => ?_⟩, fun y ⟨m, l⟩ => ?_, fun {p q α} h =>
    I.act (S.pure h0 h.1 (fm h.2.1.1) fun r => .congr (res r α) (h0 r) (all (P := (IsClosedOfBidegree · p q ·))
      (fun r => ⟨h.1, (closedS (h0 r) n).zero_mem, fun _ _ _ _ => (mul_zero _).symm⟩) (h.smul (h0 s)) r))⟩
  · change F (k (g α)) + k (g α) = 0
    rw [← hF _ (cl h), add_eq_zero_iff_eq_neg, ← map_neg, ← map_neg]
    refine same ((cl h).pb Ms Mi y0 mM) (cl ((closedS (h0 s) n).neg_mem h)) fun r x hx => ?_
    rw [pM, res _ _ _ hx, res _ _ _ hx]
    obtain rfl | rfl | ⟨e, e'⟩ := cases r <;> simp [*]
  · exact (e.pb (S.cs s) (S.inj s) y0 (mp s)).congr (fun x hx => by rw [res _ _ _ hx, εs, one_smul]) (h0 s)
  · exact .congr (res r α) (h0 r) (all (P := (Exact · ·)) (fun r => (exactS (h0 r) n).zero_mem) (fun a => (exactS (h0 s) n).smul_mem a e) r)
  · have e : y = (2⁻¹ : ℂ) • (1 - F) y := by
      rw [LinearMap.sub_apply, add_eq_zero_iff_eq_neg.1 (show F y + y = 0 from l), sub_neg_eq_add, Module.End.one_apply]; module
    refine e ▸ Submodule.smul_mem _ _ (Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (I.span m)))
    rintro _ ⟨β, p, q, h, rfl⟩
    have pu (r) : IsClosedOfBidegree (Z r) p q (pb (c r) β) := ⟨h.1, h.2.1.pb (S.cs r) (S.inj r) y0 (mp r), h.pullbackForm_smul_of_bidegree (S.cs r) (S.inj r) y0 (mp r)⟩
    have pu := (pu s).add (h0 s) (IsClosedOfBidegree.smul (h0 s) (zz ▸ pu t) (-1))
    refine Submodule.subset_span ⟨_, p, q, pu, ?_⟩
    change k (g _) = k β - F (k β)
    rw [← hF _ h.2.1, ← map_sub]
    refine same (cl pu.2.1) ((closedS y0 n).sub_mem h.2.1 (h.2.1.pb Ms Mi y0 mM)) fun r x hx => ?_
    rw [res _ _ _ hx, show pb (c r) (β - pb M β) = pb (c r) β - pb (c r) (pb M β) from rfl, pM]
    obtain rfl | rfl | ⟨e, e'⟩ := cases r <;> simp [*, sub_eq_add_neg, add_comm]
end Slots

theorem lin_apply (M : Matrix σ ι ℂ) (x) : lin M x = M *ᵥ x := rfl

theorem s_slot : St_slot := by
  intro _ T ι σ V _ _ _ _ _ W C Z s t n k U A F wc cw h0 st zz Y I hF
  have e (r x) : lin (C.submatrix id (r, ·)) x = C *ᵥ fun j => if j.1 = r then x j.2 else 0 := by
    ext a; simp [lin_apply, mulVec, dotProduct, Fintype.sum_prod_type]
  have iW {y} (h : W *ᵥ y = 0) : y = 0 := by simpa [cw] using congrArg (C *ᵥ ·) h
  have S : Slots (fun r => lin (C.submatrix id (r, ·))) fun r => lin (W.submatrix (r, ·) id) :=
    { cs _ _ _ := mulVec_smul ..
      ws _ _ _ := mulVec_smul ..
      wc r r' x := by
        ext i
        rw [e]
        change (W *ᵥ C *ᵥ _) (r, i) = _
        rw [mulVec_mulVec, wc, one_mulVec]; split_ifs <;> rfl
      ne y hy := by_contra fun h => hy (iW (funext fun j => congrFun (not_not.1 (not_exists.1 h j.1)) j.2)) }
  have m (y) : lin (C * W.submatrix (Prod.map (Equiv.swap s t) id) id) y = C *ᵥ fun j => (W *ᵥ y) (Equiv.swap s t j.1, j.2) := (mulVec_mulVec ..).symm
  refine S.iso h0 st zz _ (fun _ _ => mulVec_smul ..) ((injective_iff_map_eq_zero _).2 fun y h => iW (funext fun j => ?_)) (fun r x => ?_) I hF
  · have := congrFun (congrArg (W *ᵥ ·) ((m y).symm.trans h)) (Equiv.swap s t j.1, j.2)
    simpa [wc] using this
  · rw [m, e, e, mulVec_mulVec, wc, one_mulVec]
    simp only [Equiv.swap_apply_eq_iff]

end GeneralLinearForms.DeRham
