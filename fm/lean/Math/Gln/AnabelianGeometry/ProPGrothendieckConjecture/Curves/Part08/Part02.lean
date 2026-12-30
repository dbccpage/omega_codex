import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.CurveGroupAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.BasisSurjection
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.GroupGenus

noncomputable section
namespace ProPGrothendieck.CurveTowers.N
open IntermediateField Module Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal TensorProduct ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.AbsoluteGenusZero.N
open AbsoluteGrothendieck.L0 (Qb)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {L : Subfield F} {C : IntermediateField (Qb p) F} {y : F} {π : (F ≃ₐ[L] F) →* padicAbsGaloisGroup p} {d : F ≃ₐ[L] F} {m : ℕ}
omit [Algebra (Qb p) F] in
theorem exists_apply_eq_algebraMap_mul_of_pow_mem (y0 : y ≠ 0) (hy : y ^ p ^ (m + 1) ∈ L) {ζ : L} (z : IsPrimitiveRoot ζ (p ^ (m + 1))) (γ : F ≃ₐ[L] F) : ∃ c : L, γ y = algebraMap L F c * y := by
  have : NeZero (p ^ (m + 1)) := ⟨(pow_pos (Fact.out : p.Prime).pos _).ne'⟩
  obtain ⟨j, -, e⟩ := (z.map_of_injective (algebraMap L F).injective).eq_pow_of_pow_eq_one (ξ := γ y / y) (by
    rw [div_pow, ← map_pow, show γ (y ^ _) = y ^ _ from γ.commutes ⟨_, hy⟩, div_self (pow_ne_zero _ y0)])
  exact ⟨ζ ^ j, by rw [map_pow, e, div_mul_cancel₀ _ y0]⟩
theorem apply_mem_of_isCyclicCovering (h : IsCyclicCovering C π d m) (γ : F ≃ₐ[L] F) {z} (hz : z ∈ C) : γ z ∈ C := by
  obtain ⟨-, -, -, k, -, y, y0, rfl, hy, ζ, t, -⟩ := h
  induction hz using adjoin_induction with
  | mem x o =>
    rcases o with rfl | o
    · obtain ⟨c, e⟩ := exists_apply_eq_algebraMap_mul_of_pow_mem y0 hy t γ
      rw [e]
      exact mul_mem (subset_adjoin _ _ (.inr c.2)) (subset_adjoin _ _ (.inl rfl))
    · rw [show γ x = x from γ.commutes ⟨x, o⟩]; exact subset_adjoin _ _ (.inr o)
  | algebraMap c => rw [k]; exact _root_.algebraMap_mem _ _
  | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
  | inv _ _ a => rw [map_inv₀]; exact inv_mem a
  | mul _ _ _ _ a b => rw [map_mul]; exact mul_mem a b
theorem additive_function_fixed_of_fix_curve (h : IsCyclicCovering C π d m) (hC : C = adjoin _ (insert y L)) {γ : F ≃ₐ[L] F} (e : π γ = 1) (f : γ y = y) {R : Type} [AddCommGroup R] {l : Ge C → R} (a : ∀ x y, l (x * y) = l x + l y) : CarriesFunctionTo γ l l := by
  obtain ⟨w, o⟩ := ge_fix (C := C) γ.toRingEquiv fun z hz => show γ z = z by
    rw [hC] at hz
    induction hz using adjoin_induction with
    | mem x o => rcases o with rfl | o; exacts [f, γ.commutes ⟨x, o⟩]
    | algebraMap c => rw [h.2.2.2.1, e]; rfl
    | add _ _ _ _ a b => rw [map_add, a, b]
    | inv _ _ a => rw [map_inv₀, a]
    | mul _ _ _ _ a b => rw [map_mul, a, b]
  intro s v q
  have : v * w = w * s := Subtype.ext (AlgEquiv.ext fun z => show v.1 (w.1 z) = w.1 (s.1 z) by rw [← o, ← o]; exact q z)
  have t := congrArg l this
  rwa [a, a, add_comm, add_left_cancel_iff] at t
theorem exists_action_on_curve_group [IsAlgClosed F] (h : IsCyclicCovering C π d m) : ∃ r : (F ≃ₐ[L] F) → Ge C → Ge C, (∀ γ δ, r (γ * δ) = r δ ∘ r γ) ∧
    (∀ γ, ∀ l ∈ PadicH1OfSubfield p C, l ∘ r γ ∈ PadicH1OfSubfield p C) ∧ ∀ (γ : F ≃ₐ[L] F) (R : Type) (l l' : _ → R), CarriesFunctionTo γ l l' ↔ l' = l ∘ r γ := by
  choose r hr using fun γ : F ≃ₐ[L] F => exists_conj_of_mapsTo (C := C) (C' := C) γ.toRingEquiv fun _ => apply_mem_of_isCyclicCovering h γ
  replace hr : ∀ (γ : F ≃ₐ[L] F) v z, v.1 (γ z) = γ ((r γ v).1 z) := hr
  have un : ∀ (γ : F ≃ₐ[L] F) v s, (∀ z, v.1 (γ z) = γ (s.1 z)) → r γ v = s := fun γ v s e => Subtype.ext (AlgEquiv.ext fun z => γ.injective ((hr γ v z).symm.trans (e z)))
  have mv : ∀ (γ : F ≃ₐ[L] F) (R : Type) (l l' : _ → R), CarriesFunctionTo γ l l' ↔ l' = l ∘ r γ := fun γ R l l' =>
    ⟨fun e => funext fun v => e _ v (hr γ v), fun e s v o => by rw [e, Function.comp, un γ v s o]⟩
  refine ⟨r, fun γ δ => funext fun v => un _ _ _ fun z => by rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hr, hr]; rfl, fun γ l o => ?_, mv⟩
  obtain ⟨l', e⟩ := (ge_mv h.2.2.1 h.2.2.1 ⟨(γ.toRingEquiv, (π γ).toRingEquiv), h.2.2.2.1 γ⟩ (fun _ => apply_mem_of_isCyclicCovering h γ) ⟨l, o⟩ (gof_groupMapGerm l)).1
  exact (mv γ _ _ _).1 e ▸ l'.2
theorem eigenspace_eq_span_and_finrank_eq : ForAllGaloisRepresentations fun p _ _ _ _ _ C _ d m V _ _ ι g => FiniteDimensional ℚ_[p] V ∧ aeval (g d) (cyclotomic (p ^ (m + 1)) ℤ) = 0 ∧ (∀ γ, Commute (g γ) (g d)) ∧ ∀ θ : ℂ_[p], IsPrimitiveRoot θ (p ^ (m + 1)) →
  ∀ (H : Submodule ℂ_[p] (Ge C → ℂ_[p])) (P : V → _ → _), (∀ l, l ∈ H ↔ l ∈ AbsoluteGenusZero.PadicComplexHoms p (MaxProPUnramifiedKernel C ∅ p : Set (Ge C)) ∧ CarriesFunctionTo d l (θ • l)) →
    (∀ v x, P v x = ∑ i ∈ Finset.range (p ^ (m + 1)), ι (g (d ^ i) v) x • θ⁻¹ ^ i) → H = Submodule.span _ (Set.range P) ∧ finrank ℚ_[p] V = finrank ℂ_[p] H * (p ^ m * (p - 1)) := by
  intro p _ F _ _ _ L C π d m h V _ _ ι g ⟨ij, gm, rg⟩
  obtain ⟨y, y0, hC, hy, ζ, z, dy⟩ := h.2.2.2.2.2
  replace dy : d y = algebraMap L F ζ * y := dy
  have pp : p.Prime := Fact.out
  have n0 : 0 < p ^ (m + 1) := pow_pos pp.pos _
  obtain ⟨r, rm, rq, mv⟩ := exists_action_on_curve_group h
  obtain ⟨N, x, -, b, c⟩ := completeCurveMapsFreeValues_holds p (Qb p) F _ ⟨RingHom.id _⟩ h.2.2.1
  replace gm := fun γ v => (mv γ _ _ _).1 (gm γ v)
  have iq : ∀ v, ι v ∈ PadicH1OfSubfield p C := fun v => let ⟨a, a', _, e⟩ := (rg _).1 ⟨v, rfl⟩; e ▸ sub_mem a'.2 a.2
  have fd : FiniteDimensional ℚ_[p] V := .of_injective (LinearMap.funLeft ℚ_[p] ℚ_[p] x ∘ₗ ι) fun v w e => ij (congrArg Subtype.val (b.1 (a₁ := ⟨_, iq v⟩) (a₂ := ⟨_, iq w⟩) e))
  have fx : ∀ γ, π γ = 1 → γ y = y → ∀ l ∈ PadicH1OfSubfield p C, l ∘ r γ = l := fun γ e f l o => ((mv γ _ _ _).1 (additive_function_fixed_of_fix_curve h hC e f (h1_mem.1 o).2.1)).symm
  have g1 : ∀ γ, π γ = 1 → γ y = y → g γ = 1 := fun γ e f => LinearMap.ext fun v => ij ((gm γ v).trans (fx γ e f _ (iq v)))
  have d1 := h.2.2.2.2.1
  have dp : ∀ i : ℕ, (d ^ i) y = algebraMap L F (ζ ^ i) * y := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, AlgEquiv.commutes, dy, pow_succ, map_mul, mul_assoc]
  have e1 : π (d ^ p ^ (m + 1)) = 1 := by rw [map_pow, d1, one_pow]
  have e2 : (d ^ p ^ (m + 1)) y = y := by rw [dp, z.pow_eq_one, map_one, one_mul]
  have cy : ∑ i ∈ Finset.range p, (g d ^ p ^ m) ^ i = 0 := LinearMap.ext fun v => ij (by
    obtain ⟨a, a', o, e⟩ := (rg _).1 ⟨v, rfl⟩
    rw [mv] at o
    have t := Finset.sum_range_sub (fun i => a.1 ∘ r ((d ^ p ^ m) ^ i)) p
    rw [← pow_mul, ← pow_succ, pow_zero, fx _ e1 e2 _ a.2, fx 1 (map_one _) rfl _ a.2, sub_self] at t
    rw [LinearMap.sum_apply, map_sum, LinearMap.zero_apply, map_zero, ← t]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_pow, ← map_pow, gm, e, o, pow_succ, rm]
    rfl)
  refine ⟨fd, by simpa [cyclotomic_prime_pow_eq_geom_sum pp] using cy, fun γ => ?_, fun θ t H P hH hP => ?_⟩
  · obtain ⟨a, e⟩ := exists_apply_eq_algebraMap_mul_of_pow_mem y0 hy z γ
    have := g1 ((d * γ)⁻¹ * (γ * d)) (by simp [d1]) ((d * γ).symm_apply_eq.2 (show γ (d y) = d (γ y) by
      simp only [dy, e, map_mul, AlgEquiv.commutes]; ring))
    exact (map_mul g _ _).symm.trans (((congrArg g (mul_inv_cancel_left (d * γ) _)).symm.trans (by rw [map_mul, this, mul_one])).trans (map_mul g _ _))
  let J := functionsBaseChange ℂ_[p] ι
  have ji : Function.Injective J := functionsBaseChange_injective ι ij
  have jc := functionsBaseChange_baseChange_comp (L := ℂ_[p]) ι (gm d)
  have key : H = (End.eigenspace ((g d).baseChange ℂ_[p]) θ).map J := by
    ext w
    rw [hH, mv]
    refine ⟨fun ⟨o, e⟩ => ?_, ?_⟩
    · suffices w ∈ J.range by
        obtain ⟨s, rfl⟩ := this
        exact ⟨s, End.mem_eigenspace_iff.2 (ji (by rw [jc, ← e, map_smul])), rfl⟩
      have pw : ∀ i : ℕ, w ∘ r (d ^ i) = θ ^ i • w := fun i => by
        induction i with
        | zero => rw [pow_zero, pow_zero, one_smul, ← (mv 1 _ _ _).1 (additive_function_fixed_of_fix_curve h hC (map_one _) rfl o.2.1)]
        | succ i ih => rw [pow_succ', rm, ← Function.comp_assoc, ih, Pi.smul_comp, ← e, smul_smul, pow_succ]
      choose l hl using fun j => b.2 (Pi.single j 1)
      have q : w = ∑ j, fun u => (l j).1 u • w (x j) := c.injOn o (hc_mem.1 (sum_mem fun j _ => j1_up (l j).2 _)) (funext fun i => by
        have : ∀ j, (l j).1 (x i) = (Pi.single j 1 : _ → ℚ_[p]) i := fun j => congrFun (hl j) i
        simp [this, Pi.single_apply, -Fintype.sum_sum_type])
      choose v hv using fun j => (rg _).2 ⟨l j, ⟨_, rq (d ^ p ^ m) _ (l j).2⟩, (mv _ _ _ _).2 rfl, rfl⟩
      have t1 : θ ^ p ^ m - 1 ≠ 0 := sub_ne_zero.2 (t.pow_ne_one_of_pos_of_lt (pow_pos pp.pos _).ne' (Nat.pow_lt_pow_right pp.one_lt m.lt_succ_self))
      rw [← Submodule.smul_mem_iff _ t1, sub_smul, one_smul, ← pw]
      refine ⟨∑ j, w (x j) ⊗ₜ v j, funext fun s => ?_⟩
      rw [Pi.sub_apply, Function.comp, congrFun q s, congrFun q (r _ s), map_sum]
      simp only [Finset.sum_apply, J, functionsBaseChange_tmul, hv, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, Function.comp]
    · rintro ⟨s, o, rfl⟩
      refine ⟨hc_mem.1 ?_, by rw [← jc, End.mem_eigenspace_iff.1 o, map_smul]⟩
      clear o
      induction s with
      | zero => simp
      | tmul a v => exact (funext (functionsBaseChange_tmul ι a v) : J _ = _) ▸ j1_up (iq v) a
      | add _ _ a a' => rw [map_add]; exact add_mem a a'
  constructor
  · rw [key, v1_span n0 (by rw [← map_pow, g1 _ e1 e2]) t.pow_eq_one, Submodule.map_span, ← Set.range_comp]
    congr 2
    funext v s
    simp only [Function.comp, map_sum, Finset.sum_apply, J, functionsBaseChange_tmul, hP, map_pow]
  · rw [key, ← (Submodule.equivMapOfInjective J ji _).finrank_eq, ← Nat.totient_prime_pow_succ pp]
    exact v1_rank n0 (s1_irr p m) (by simpa [cyclotomic_prime_pow_eq_geom_sum pp] using cy) t
theorem finrank_eq_and_adjoin_range_eq_top : ForAllGaloisRepresentations fun p _ F _ _ L C π d m V _ _ _ g => ∀ (Y : Fin 1 → IntermediateField (Qb p) F) θ (τ : (F ≃ₐ[L] F) → End ℂ_[p] (AbsoluteGenusZero.CurveHomProduct p Y)) (H : Type) [AddCommGroup H] [Module ℂ_[p] H] (j : H →ₗ[ℂ_[p]] AbsoluteGenusZero.CurveHomProduct p Y) (η : (F ≃ₐ[L] F) →* End ℂ_[p] H),
    Function.Injective j → j.range = (τ d).eigenspace θ → Y 0 = C → IsPrimitiveRoot θ (p ^ (m + 1)) → (∀ γ, AbsoluteGenusZero.IsCurvePermutingAction Y (π γ) 1 (fun _ => γ.toRingEquiv) (τ γ) ∧ ∀ l, j (η γ l) = τ γ (j l)) →
    finrank ℚ_[p] V = finrank ℂ_[p] H * (p ^ m * (p - 1)) ∧ (CyclicCoveringSecondCondition d g → Algebra.adjoin ℂ_[p] (Set.range η) = ⊤) := by
  intro p _ F _ _ _ L C π d m cc V _ _ ι g nw Y θ τ H _ _ j η ji jr hY hθ sy
  obtain rfl : Y = fun _ => C := funext fun i => Subsingleton.elim i 0 ▸ hY
  obtain ⟨fd, hD, cm, h⟩ := eigenspace_eq_span_and_finrank_eq p F L C π d m cc V ι g nw
  let J : H →ₗ[ℂ_[p]] (Ge C → ℂ_[p]) := Submodule.subtype _ ∘ₗ LinearMap.proj 0 ∘ₗ j
  have Ji : Function.Injective J := fun a b e => ji (funext fun i => Subsingleton.elim 0 i ▸ Subtype.ext e)
  have mv : ∀ (γ : F ≃ₐ[L] F) w, CarriesFunctionTo γ (w 0).1 (τ γ w 0).1 := fun γ w => ((sy γ).1 0).2.2 w
  have un : ∀ (γ : F ≃ₐ[L] F) {l a b : Ge C → ℂ_[p]}, CarriesFunctionTo γ l a → CarriesFunctionTo γ l b → a = b := fun γ _ _ _ => j1_mv γ.toRingEquiv fun z o => (((sy γ).1 0).2.1 z).2 o
  have ev : ∀ x, η d x = θ • x := fun x => ji (by
    rw [(sy d).2, map_smul]
    exact End.mem_eigenspace_iff.1 (jr.le ⟨x, rfl⟩))
  have mJ : ∀ (γ : F ≃ₐ[L] F) x, CarriesFunctionTo γ (J x) (J (η γ x)) := fun γ x => by
    have := mv γ (j x)
    rwa [← (sy γ).2] at this
  let Q : V → Ge C → ℂ_[p] := fun v x => ∑ i ∈ Finset.range (p ^ (m + 1)), ι (g (d ^ i) v) x • θ⁻¹ ^ i
  obtain ⟨sp, rk⟩ := h θ hθ J.range Q (fun l => ⟨by
    rintro ⟨x, rfl⟩
    exact ⟨hc_mem.1 (j x 0).2, by rw [← map_smul, ← ev]; exact mJ d x⟩, fun ⟨a, b⟩ => by
    obtain ⟨x, e⟩ : (fun _ => ⟨l, hc_mem.2 a⟩) ∈ j.range := jr.ge <| End.mem_eigenspace_iff.2 (funext fun i => Subsingleton.elim 0 i ▸ Subtype.ext (un d (mv d _) b))
    exact ⟨x, congrArg (fun w => (w 0).1) e⟩⟩) fun _ _ => rfl
  choose P₀ hP using fun v => show Q v ∈ J.range from sp ▸ Submodule.subset_span ⟨v, rfl⟩
  let P : V →ₛₗ[algebraMap ℚ_[p] ℂ_[p]] H := ⟨⟨P₀, fun a b => Ji (by
    rw [map_add, hP, hP, hP]; funext x; simp [Q, add_smul, Finset.sum_add_distrib])⟩, fun c a => Ji (by
    rw [map_smul]; simp only [hP]; funext x; simp [Q, ← Finset.smul_sum, mul_smul, ← Algebra.smul_def])⟩
  have eq : ∀ γ v, P (g γ v) = η γ (P v) := fun γ v => Ji (un γ (l := J (P v)) (by
    show CarriesFunctionTo γ (J (P₀ v)) (J (P₀ _))
    rw [hP, hP]
    intro a b e
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← nw.2.1 γ _ a b e, map_pow, ← End.mul_apply, ← End.mul_apply, ((cm γ).pow_right i).eq]) (mJ γ _))
  have pp : p.Prime := Fact.out
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ pp.ne_zero⟩
  have ir := s1_irr p m
  rw [LinearMap.finrank_range_of_inj Ji] at rk
  exact ⟨rk, fun si => (j0_mid P g η (g d) θ _ ir (by rwa [← map_cyclotomic_int, ← algebraMap_int_eq, aeval_map_algebraMap])
    (by rw [hθ.minpoly_eq_cyclotomic_of_irreducible ir, minpoly.aeval]) (fun v => by rw [eq, ev])
    (Submodule.map_injective_of_injective Ji (by
      rw [Submodule.map_top, sp, Submodule.map_span, ← Set.range_comp]
      exact congrArg (fun f => Submodule.span _ (Set.range f)) (funext hP)))
    (by rw [rk, natDegree_cyclotomic, Nat.totient_prime_pow_succ pp]) eq cm Set.univ fun e _ b => si.2 e fun γ => b γ trivial).1 si.1⟩
end ProPGrothendieck.CurveTowers.N
