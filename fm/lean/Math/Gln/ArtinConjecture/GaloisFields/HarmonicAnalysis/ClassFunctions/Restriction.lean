import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.ClassFunctions.ConjugationAverage
set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ClassFunctionL1Bound
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.BalanceStatements

instance grpBorel (n : ℕ) (sp : Prop) : BorelSpace (grp n sp) := ⟨rfl⟩

instance grpSecond (n : ℕ) (sp : Prop) : SecondCountableTopology (grp n sp) := by
  haveI : SecondCountableTopology (Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin (2 * n + 1) → Fin (2 * n + 1) → ℂ))
  haveI : SecondCountableTopology (OddUnitaryGroup n) := TopologicalSpace.Subtype.secondCountableTopology _
  exact TopologicalSpace.Subtype.secondCountableTopology _

section general
variable {V : Type} [Fintype V] {G : V → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
  {q : V → ℕ} {E : ∀ v, ℕ → Submodule ℂ (G v → ℂ)} {M : ℕ} {nq : ℕ → ℕ}

theorem localLengthSpace_mono {a b : ℝ} (h : a ≤ b) : BoundedLengthSpan q E a ≤ BoundedLengthSpan q E b :=
  Submodule.span_mono fun _ ⟨j, f, hf, hl, hF⟩ => ⟨j, f, hf, hl.trans h, hF⟩

theorem continuous_of_mem_localLengthSpace (hG : Graded q E M nq) {a : ℝ} {F : (∀ v, G v) → ℂ} (hF : F ∈ BoundedLengthSpan q E a) : Continuous F := by
  induction hF using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, f, hf, _, rfl⟩ := hx
    exact continuous_finsetProd _ fun v _ => (hG.cont v _ _ (hf v)).comp (continuous_apply v)
  | zero => exact continuous_const
  | add x y _ _ hx hy => exact hx.add hy
  | smul z x _ hx => exact hx.const_smul z

theorem one_mem_localLengthSpace (hG : Graded q E M nq) : (1 : (∀ v, G v) → ℂ) ∈ BoundedLengthSpan q E 1 :=
  Submodule.subset_span ⟨0, 1, fun v => by
    rw [Pi.zero_apply, hG.zero]; exact Submodule.mem_span_singleton_self _, by simp, by funext g; simp⟩

theorem mul_mem_localLengthSpace (hG : Graded q E M nq) {a b : ℝ} (ha : 0 ≤ a) {F F' : (∀ v, G v) → ℂ} (hF : F ∈ BoundedLengthSpan q E a)
    (hF' : F' ∈ BoundedLengthSpan q E b) : F * F' ∈ BoundedLengthSpan q E (a * b) := by
  induction hF using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, f, hf, hj, rfl⟩ := hx
    induction hF' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j', f', hf', hj', rfl⟩ := hy
      refine Submodule.subset_span ⟨j + j', fun v => f v * f' v, fun v => hG.mul v _ _ _ (hf v) _ (hf' v), ?_,
        by funext g; simp [Finset.prod_mul_distrib]⟩
      simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, Nat.cast_mul]
      exact mul_le_mul hj hj' (Nat.cast_nonneg _) ha
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul z x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ z hx
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul z x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ z hx

theorem comp_eval_mem_localLengthSpace (hG : Graded q E M nq) (v₀ : V) {d : ℕ} {f₀ : G v₀ → ℂ} (h : f₀ ∈ E v₀ d) :
    (fun g => f₀ (g v₀)) ∈ BoundedLengthSpan q E ((q v₀ ^ d : ℕ) : ℝ) := by
  refine Submodule.subset_span ⟨Pi.single v₀ d, Function.update 1 v₀ f₀, fun v => ?_, ?_, ?_⟩
  · by_cases hv : v = v₀
    · subst hv; simpa using h
    · rw [Function.update_of_ne hv, Pi.single_eq_of_ne hv, Pi.one_apply, hG.zero]
      exact Submodule.mem_span_singleton_self _
  · rw [Finset.prod_eq_single v₀ (fun v _ hv => by rw [Pi.single_eq_of_ne hv, pow_zero]) (by simp),
      Pi.single_eq_same]
  · funext g
    rw [Finset.prod_eq_single v₀ (fun v _ hv => by rw [Function.update_of_ne hv]; rfl) (by simp),
      Function.update_self]

theorem class_mul {H : Type} [Group H] {f f' : H → ℂ} (h : IsClass f) (h' : IsClass f') : IsClass (f * f') :=
  fun a g => by simp only [Pi.mul_apply, h a g, h' a g]

end general

variable {B : Base} (W : TowerWithFamilies B)

abbrev LocalGroupProduct (Vs : Finset B.V) : Type := (v : Vs) → grp W.n (B.split v.1)
abbrev qV (Vs : Finset B.V) : Vs → ℕ := fun v => B.q v.1
abbrev LocalDegreeFiltration (Vs : Finset B.V) : (v : Vs) → ℕ → Submodule ℂ (grp W.n (B.split v.1) → ℂ) :=
  fun v => Deg W.n (B.split v.1)
def restrictToPlaces (Vs : Finset B.V) (g : W.K) : LocalGroupProduct W Vs := fun v => g v.1

def loc (i : W.Fam) (p : B.P) (h : grp W.n (B.split (pl p))) : ℂ :=
  ((if B.split (pl p) then
    (if p.1.2.1 then conj (((W.ζ i (pl p) : ℂ) • h.val.val) ^ deg p).trace
      else (((W.ζ i (pl p) : ℂ) • h.val.val) ^ deg p).trace)
  else (h.val.val ^ deg p).trace) - mu p) / (Real.sqrt (deg p) : ℂ)

theorem x_loc (i : W.Fam) (p : B.P) (g : W.K) : W.x i p g = loc W i p (g (pl p)) := rfl

theorem deg_tr (sp : Prop) (m : ℕ) (z : ℂ) :
    (fun g : grp W.n sp => ((z • g.val.val) ^ m).trace) ∈ Deg W.n sp m := by
  have h : ∀ (m : ℕ) a b, (fun g : grp W.n sp => (g.val.val ^ m) a b) ∈ Deg W.n sp m := by
    intro m
    induction m with
    | zero => intro a b; simp only [pow_zero]; exact deg_const 0 _
    | succ m ih =>
      intro a b
      have e : (fun g : grp W.n sp => (g.val.val ^ (m + 1)) a b) =
          ∑ k, fun g : grp W.n sp => (g.val.val ^ m) a k * g.val.val k b := by
        funext g; simp [pow_succ, Matrix.mul_apply]
      rw [e]; exact sum_mem fun k _ => (deg_step (ih a k) k b).1
  have e : (fun g : grp W.n sp => ((z • g.val.val) ^ m).trace) =
      z ^ m • ∑ k, fun g : grp W.n sp => (g.val.val ^ m) k k := by
    funext g; simp [smul_pow, Matrix.trace, Finset.mul_sum]
  rw [e]; exact Submodule.smul_mem _ _ (sum_mem fun k _ => h m k k)

theorem tr_class {sp : Prop} (a g : grp W.n sp) (m : ℕ) :
    ((a * g * a⁻¹).val.val ^ m).trace = (g.val.val ^ m).trace := by
  have e : ∀ x : grp W.n sp, x.val.val ^ m = (x ^ m).val.val := fun x => by simp
  rw [e, e, conj_pow]
  simp only [Subgroup.coe_mul, Submonoid.coe_mul]
  rw [Matrix.trace_mul_cycle, ← Submonoid.coe_mul, ← Submonoid.coe_mul, ← Subgroup.coe_mul, ← Subgroup.coe_mul,
    inv_mul_cancel, one_mul]

theorem loc_deg (i : W.Fam) (p : B.P) : loc W i p ∈ Deg W.n (B.split (pl p)) (deg p) := by
  have hs : ∀ f ∈ Deg W.n (B.split (pl p)) (deg p),
      (fun h => (f h - mu p) / (Real.sqrt (deg p) : ℂ)) ∈ Deg W.n (B.split (pl p)) (deg p) := by
    intro f hf
    have := Submodule.smul_mem _ ((Real.sqrt (deg p) : ℂ))⁻¹ (sub_mem hf (deg_const _ (mu p)))
    convert this using 1
    funext h; simp [div_eq_inv_mul]
  unfold loc
  split_ifs with h1 h2
  · exact hs _ (deg_star (deg_tr W _ _ _))
  · exact hs _ (deg_tr W _ _ _)
  · refine hs _ ?_
    simpa only [one_smul] using deg_tr W (B.split (pl p)) (deg p) 1

theorem loc_class (i : W.Fam) (p : B.P) : IsClass (loc W i p) := by
  intro a g
  simp only [loc, smul_pow, Matrix.trace_smul, tr_class]

theorem one_le_placeNorm (hq : ∀ v, 2 ≤ B.q v) (p : B.P) : 1 ≤ nm p :=
  Nat.one_le_pow _ _ (by have := hq (pl p); omega)

theorem residueCard_le_placeNorm (_hq : ∀ v, 2 ≤ B.q v) (p : B.P) : B.q (pl p) ≤ nm p :=
  Nat.le_self_pow (by unfold deg; exact (p.1.2.2).ne_zero) _

theorem placeNorm_le_length_of_two_le (hq : ∀ v, 2 ≤ B.q v) {μ : B.P →₀ ℕ} {p : B.P} (hp : p ∈ μ.support) : nm p ≤ len μ :=
  (Nat.le_self_pow (Finsupp.mem_support_iff.mp hp) _).trans
    (Finset.single_le_prod' (f := fun p => nm p ^ μ p) (fun x _ => Nat.one_le_pow _ _ (one_le_placeNorm hq x)) hp)

theorem toG {Vs : Finset B.V} {M : ℕ} {nq : ℕ → ℕ} (hG : Graded (qV Vs) (LocalDegreeFiltration W Vs) M nq) (hq : ∀ v, 2 ≤ B.q v)
    (i : W.Fam) {l : ℝ} (hVs : ∀ v, v ∉ W.S → (B.q v : ℝ) ≤ l → v ∈ Vs) {f : W.K → ℂ} (hf : f ∈ W.LenK i l) :
    ∃ F ∈ BoundedLengthSpan (qV Vs) (LocalDegreeFiltration W Vs) l, IsClass F ∧ f = fun g => F (restrictToPlaces W Vs g) := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨μ, hS, hl, rfl⟩ := hx
    suffices H : ∀ s ⊆ μ.support, ∃ F ∈ BoundedLengthSpan (qV Vs) (LocalDegreeFiltration W Vs) ((∏ p ∈ s, nm p ^ μ p : ℕ) : ℝ),
        IsClass F ∧ (fun g => ∏ p ∈ s, W.x i p g ^ μ p) = fun g => F (restrictToPlaces W Vs g) by
      obtain ⟨F, h1, h2, h3⟩ := H _ subset_rfl
      exact ⟨F, localLengthSpace_mono hl h1, h2, h3⟩
    intro s hs
    induction s using Finset.induction with
    | empty => exact ⟨1, by simpa using one_mem_localLengthSpace hG, fun _ _ => rfl, by simp⟩
    | @insert p s hp ih =>
      obtain ⟨F, h1, h2, h3⟩ := ih ((Finset.subset_insert p s).trans hs)
      have hps : p ∈ μ.support := hs (Finset.mem_insert_self p s)
      have hv : pl p ∈ Vs := hVs _ (hS p hps)
        (le_trans (Nat.cast_le.mpr ((residueCard_le_placeNorm hq p).trans (placeNorm_le_length_of_two_le hq hps))) hl)
      let F₀ : LocalGroupProduct W Vs → ℂ := fun g => loc W i p (g ⟨pl p, hv⟩)
      have hF₀ : F₀ ∈ BoundedLengthSpan (qV Vs) (LocalDegreeFiltration W Vs) ((nm p : ℕ) : ℝ) :=
        comp_eval_mem_localLengthSpace hG (⟨pl p, hv⟩ : Vs) (loc_deg W i p)
      have hcl : IsClass F₀ := fun a g => loc_class W i p _ _
      have hpow : ∀ k : ℕ, F₀ ^ k ∈ BoundedLengthSpan (qV Vs) (LocalDegreeFiltration W Vs) ((nm p ^ k : ℕ) : ℝ) ∧ IsClass (F₀ ^ k) := by
        intro k
        induction k with
        | zero => exact ⟨by simpa using one_mem_localLengthSpace hG, fun _ _ => by simp⟩
        | succ k ih =>
          simp only [pow_succ, Nat.cast_mul]
          exact ⟨mul_mem_localLengthSpace hG (Nat.cast_nonneg _) ih.1 hF₀, class_mul ih.2 hcl⟩
      refine ⟨F₀ ^ μ p * F, ?_, class_mul (hpow _).2 h2, ?_⟩
      · rw [Finset.prod_insert hp, Nat.cast_mul]
        exact mul_mem_localLengthSpace hG (Nat.cast_nonneg _) (hpow _).1 h1
      · funext g
        rw [Finset.prod_insert hp, congrFun h3 g]
        rfl
  | zero => exact ⟨0, zero_mem _, fun _ _ => rfl, rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨F, h1, h2, rfl⟩ := hx
    obtain ⟨F', h1', h2', rfl⟩ := hy
    exact ⟨F + F', add_mem h1 h1', fun a g => by simp only [Pi.add_apply, h2 a g, h2' a g], rfl⟩
  | smul z x _ hx =>
    obtain ⟨F, h1, h2, rfl⟩ := hx
    exact ⟨z • F, Submodule.smul_mem _ _ h1, fun a g => by simp only [Pi.smul_apply, h2 a g], rfl⟩

theorem mul_mem_compactLengthSpace_of_poly (hP : B.toPlaces.HasBoundedNormMultiplicity) {c : Consts} (h3 : W.A3 c) (hPoly : ArtinGalois.MeanValueSeriesProperties.Poly) (i : W.Fam) {a b : ℝ}
    {f f' : W.K → ℂ} (hf : f ∈ W.LenK i a) (hf' : f' ∈ W.LenK i b) : f * f' ∈ W.LenK i (a * b) :=
  (((hPoly B c W hP h3).2 i).2.2.2.1 a f hf).2.2.2.2 b f' hf'

theorem one_mem_compactLengthSpace (i : W.Fam) : (1 : W.K → ℂ) ∈ W.LenK i 1 :=
  Submodule.subset_span ⟨0, by simp, by simp [len], by funext g; simp [mono]⟩

theorem x_mem (i : W.Fam) (p : B.P) (hp : pl p ∉ W.S) : W.x i p ∈ W.LenK i (nm p) :=
  Submodule.subset_span ⟨Finsupp.single p 1,
    fun r hr => by rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hr)]; exact hp,
    by simp [len], by funext g; simp [mono]⟩

theorem tr_mem (hP : B.toPlaces.HasBoundedNormMultiplicity) {c : Consts} (h3 : W.A3 c) (hPoly : ArtinGalois.MeanValueSeriesProperties.Poly) (i : W.Fam) (v : B.V)
    (hv : v ∉ W.S) (m : ℤ) :
    (fun g : W.K => ((g v) ^ m).val.val.trace) ∈ W.LenK i ((B.q v ^ m.natAbs : ℕ) : ℝ) := by
  obtain ⟨hmono, -, -, hK, -⟩ := (hPoly B c W hP h3).2 i
  have hnat : ∀ k : ℕ, (fun g : W.K => ((g v).val.val ^ k).trace) ∈ W.LenK i ((B.q v ^ k : ℕ) : ℝ) := by
    intro k
    have h1 : ∀ z : ℂ, (fun _ : W.K => z) ∈ W.LenK i ((B.q v ^ k : ℕ) : ℝ) := fun z => by
      have := Submodule.smul_mem _ z (hmono (show (1 : ℝ) ≤ ((B.q v ^ k : ℕ) : ℝ) by
        exact_mod_cast Nat.one_le_pow _ _ (by have := hP.1 v; omega)) (one_mem_compactLengthSpace W i))
      convert this using 1
      funext g; simp
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using h1 (Matrix.trace (1 : Matrix (Fin (2 * W.n + 1)) (Fin (2 * W.n + 1)) ℂ))
    let p : B.P := ⟨(v, false, ⟨k, hk⟩), fun h => absurd h (by simp)⟩
    have hx : W.x i p ∈ W.LenK i ((B.q v ^ k : ℕ) : ℝ) := x_mem W i p hv
    let z : ℂ := if B.split v then (W.ζ i v : ℂ) ^ k else 1
    have hz : z ≠ 0 := by
      show (if B.split v then _ else _) ≠ 0
      split_ifs
      · exact pow_ne_zero _ (Circle.coe_ne_zero _)
      · exact one_ne_zero
    have hs : (Real.sqrt k : ℂ) ≠ 0 := by
      simp [Real.sqrt_eq_zero', Nat.pos_iff_ne_zero.mp hk, hk]
    have e : ∀ g : W.K, W.x i p g = (z * ((g v).val.val ^ k).trace - mu p) / (Real.sqrt k : ℂ) := fun g => by
      show ((if B.split v then (if false = true then conj (((W.ζ i v : ℂ) • (g v).val.val) ^ k).trace
        else (((W.ζ i v : ℂ) • (g v).val.val) ^ k).trace) else ((g v).val.val ^ k).trace) - mu p) /
          (Real.sqrt k : ℂ) = _
      by_cases hsp : B.split v
      · simp [z, hsp, smul_pow, Matrix.trace_smul]
      · simp [z, hsp]
    have := Submodule.smul_mem _ z⁻¹ (add_mem (Submodule.smul_mem _ (Real.sqrt k : ℂ) hx) (h1 (mu p)))
    convert this using 1
    funext g
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, e]
    field_simp
    ring
  rcases m with k | k
  · simpa using hnat k
  · have := (hK _ _ (hnat (k + 1))).2.2.1
    rw [Int.natAbs_negSucc]
    convert this using 1
    funext g
    show ((g v) ^ Int.negSucc k).val.val.trace = star (((g v).val.val ^ (k + 1)).trace)
    rw [zpow_negSucc]
    rw [show (g v).val.val ^ (k + 1) = ((g v) ^ (k + 1)).val.val by simp]
    simp [Matrix.trace, ← star_pow, Matrix.star_apply]

theorem comp_restrict_mem_compactLengthSpace {Vs : Finset B.V} (hS : ∀ v ∈ Vs, v ∉ W.S) [∀ v, CompactSpace (grp W.n (B.split v))]
    (μ : (v : Vs) → Measure (grp W.n (B.split v.1))) [∀ v, IsProbabilityMeasure (μ v)]
    [∀ v, (μ v).IsMulLeftInvariant]
    {M : ℕ} {nq : ℕ → ℕ} (hG : Graded (qV Vs) (LocalDegreeFiltration W Vs) M nq) (hCD : ClassDeg) (hP : B.toPlaces.HasBoundedNormMultiplicity)
    {c : Consts} (h3 : W.A3 c) (hPoly : ArtinGalois.MeanValueSeriesProperties.Poly) (i : W.Fam) {l : ℝ} {F : LocalGroupProduct W Vs → ℂ}
    (hF : F ∈ BoundedLengthSpan (qV Vs) (LocalDegreeFiltration W Vs) l) (hc : IsClass F) : (fun g => F (restrictToPlaces W Vs g)) ∈ W.LenK i l := by
  obtain ⟨hmono, -, -, -⟩ := (hPoly B c W hP h3).2 i
  suffices H : Continuous F ∧ (fun g => avg (Measure.pi μ) F (restrictToPlaces W Vs g)) ∈ W.LenK i l by
    have := H.2
    rwa [avg_of_class _ hc] at this
  clear hc
  have hi : ∀ {F : LocalGroupProduct W Vs → ℂ}, Continuous F → ∀ g, Integrable (fun a => F (a⁻¹ * g * a)) (Measure.pi μ) :=
    fun h g => integrable_of_continuous_compact_group (h.comp ((continuous_inv.mul continuous_const).mul continuous_id))
  induction hF using Submodule.span_induction with
  | mem x hx =>
    refine ⟨continuous_of_mem_localLengthSpace hG (Submodule.subset_span hx), ?_⟩
    obtain ⟨j, f, hf, hl, rfl⟩ := hx
    refine hmono hl ?_
    have e : (fun g => avg (Measure.pi μ) (fun g => ∏ v, f v (g v)) (restrictToPlaces W Vs g)) =
        ∏ v : Vs, fun g : W.K => avg (μ v) (f v) (g v.1) := by
      funext g
      rw [Finset.prod_apply]
      exact integral_fintype_prod_eq_prod (μ := μ) (fun v a => f v (a⁻¹ * g v.1 * a))
    rw [e]
    have hone : ∀ v : Vs, (fun g : W.K => avg (μ v) (f v) (g v.1)) ∈ W.LenK i ((B.q v.1 ^ j v : ℕ) : ℝ) := by
      intro v
      have h := hCD W.n (B.split v.1) (j v) _ (deg_avg (μ v) (hf v)) (avg_class _ _)
      generalize avg (μ v) (f v) = F at h ⊢
      induction h using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨s, hs, rfl⟩ := hy
        refine hmono (show ((B.q v.1 ^ (s.map Int.natAbs).sum : ℕ) : ℝ) ≤ _ by
          exact_mod_cast Nat.pow_le_pow_right (by have := hP.1 v.1; omega) hs) ?_
        clear hs
        induction s using Multiset.induction with
        | empty => simp; exact one_mem_compactLengthSpace W i
        | cons m s ih =>
          simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons, pow_add, Nat.cast_mul]
          exact mul_mem_compactLengthSpace_of_poly W hP h3 hPoly i (tr_mem W hP h3 hPoly i v.1 (hS _ v.2) m) ih
      | zero => exact zero_mem _
      | add x y _ _ hx hy => exact add_mem hx hy
      | smul z x _ hx => exact Submodule.smul_mem _ z hx
    generalize (Finset.univ : Finset Vs) = s
    induction s using Finset.induction with
    | empty => simpa using one_mem_compactLengthSpace W i
    | @insert v s hv ih =>
      rw [Finset.prod_insert hv, Finset.prod_insert hv, Nat.cast_mul]
      exact mul_mem_compactLengthSpace_of_poly W hP h3 hPoly i (hone v) ih
  | zero => exact ⟨continuous_const, by simp only [avg, Pi.zero_apply, integral_zero]; exact zero_mem _⟩
  | add x y _ _ hx hy =>
    refine ⟨hx.1.add hy.1, ?_⟩
    have e : (fun g => avg (Measure.pi μ) (x + y) (restrictToPlaces W Vs g)) =
        (fun g => avg (Measure.pi μ) x (restrictToPlaces W Vs g)) + fun g => avg (Measure.pi μ) y (restrictToPlaces W Vs g) := by
      funext g; exact integral_add (hi hx.1 _) (hi hy.1 _)
    rw [e]; exact add_mem hx.2 hy.2
  | smul z x _ hx =>
    refine ⟨hx.1.const_smul z, ?_⟩
    have e : (fun g => avg (Measure.pi μ) (z • x) (restrictToPlaces W Vs g)) =
        z • fun g => avg (Measure.pi μ) x (restrictToPlaces W Vs g) := by
      funext g; exact integral_const_mul z _
    rw [e]; exact Submodule.smul_mem _ _ hx.2

theorem integral_comp_restrict_eq_integral_pi (h3 : ∀ v, IsProbabilityMeasure (W.hμ v)) (Vs : Finset B.V) {E' : Type} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [SecondCountableTopology E'] {F : LocalGroupProduct W Vs → E'} (hF : Continuous F) :
    ∫ g, F (restrictToPlaces W Vs g) ∂W.μK = ∫ x, F x ∂(Measure.pi fun v : Vs => W.hμ v.1) := by
  haveI := h3
  rw [← Measure.infinitePi_map_restrict (μ := W.hμ) (I := Vs)]
  exact (integral_map (Finset.measurable_restrict Vs).aemeasurable hF.aestronglyMeasurable).symm

end ArtinGaloisProofs.ClassFunctionL1Bound
