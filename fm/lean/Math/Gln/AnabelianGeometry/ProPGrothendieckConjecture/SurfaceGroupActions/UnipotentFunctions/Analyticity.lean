import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.PolynomialFunctionBasis
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Analytic.LogarithmBound
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceGroups.ReductionContinuity

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter
open ProPGrothendieck.SurfaceGroupOuterActions.A (iteratedDifference_addMonoidHom_comp iteratedDifference_comp_of_equivariant iteratedDifference_append tendsto_iteratedDifference exists_length_iteratedDifference_mem_addSubgroup padicComplex_p_ne_zero_and_norm_lt_one padicComplex_norm_sub_le_of_le₂ continuous_toZModPow_reduction)
section
variable {p : ℕ} [Fact p.Prime] {V I : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] [TotallyDisconnectedSpace V] {z : I → V} (hP : ProP p V) (h : IsFreeProPOn₄ p z)
include hP h
theorem exists_continuous_hom_padicInt_eq (α : I → ℤ_[p]) : ∃ l : V →* Multiplicative ℤ_[p], Continuous l ∧ ∀ i, (l (z i)).toAdd = α i := by
  have := fun n => NeZero.mk (pow_ne_zero n (Fact.out : p.Prime).ne_zero)
  let F := MonoidHom.pi fun n => (PadicInt.toZModPow (p := p) n).toAddMonoidHom.toMultiplicative
  have j : Function.Injective F := fun _ _ e => PadicInt.ext_of_toZModPow.1 (congrFun e)
  have c : Topology.IsClosedEmbedding F := (continuous_pi continuous_toZModPow_reduction).isClosedEmbedding j
  choose t a using fun n => (h (Multiplicative (ZMod (p ^ n))) (.of_card (n := n) (by simp)) fun i => F (.ofAdd (α i)) n).exists
  have d : Continuous (MonoidHom.pi t) := continuous_pi fun n => (a n).1.continuous
  have e : ∀ i, F (.ofAdd (α i)) = MonoidHom.pi t (z i) := fun i => funext fun n => (congrFun (a n).2 i).symm
  choose l u using mem_closed_subgroup_of_generators hP h (F.range.comap (MonoidHom.pi t)) (c.isClosed_range.preimage d) fun i => ⟨_, e i⟩
  exact ⟨.mk' l fun x y => j (by simp only [map_mul, u]), c.isInducing.continuous_iff.2 (d.congr fun y => (u y).symm), fun i => congrArg _ (j ((u _).trans (e i).symm))⟩
theorem mem_of_forall_continuous_hom_dvd [Fintype I] (D : Subgroup V) (c : IsClosed (D : Set V)) (k : ∀ x y : V, x * y * x⁻¹ * y⁻¹ ∈ D) (m : ∀ x : V, x ^ p ∈ D) (q)
    (s : ∀ l : V →* Multiplicative ℤ_[p], Continuous l → (p : ℤ_[p]) ∣ (l q).toAdd) : q ∈ D := by
  classical
  have : D.Normal := ⟨fun d hd x => by simpa [mul_assoc] using D.mul_mem (k x d) hd⟩
  let _ : CommGroup (V ⧸ D) := { (inferInstance : Group (V ⧸ D)) with
    mul_comm := fun u v => u.inductionOn₂ v fun x y => QuotientGroup.eq.2 (by simpa [mul_assoc] using k y⁻¹ x⁻¹) }
  let _ := AddCommGroup.zmodModule (n := p ^ 1) (G := Additive (V ⧸ D)) fun u => Quotient.inductionOn u fun x => (QuotientGroup.eq_one_iff (x ^ p ^ 1)).2 (by simpa using m x)
  choose l a b using fun i => exists_continuous_hom_padicInt_eq hP h (Pi.single i 1)
  obtain ⟨τ, w⟩ : ∃ τ : (I → ZMod (p ^ 1)) →+ Additive (V ⧸ D), ∀ i, τ (Pi.single i 1) = .ofMul (z i : V ⧸ D) :=
    ⟨(Fintype.linearCombination _ _).toAddMonoidHom, fun i => (Fintype.linearCombination_apply_single _ _ _ _).trans (one_smul _ _)⟩
  let φ := fun y i => PadicInt.toZModPow 1 (l i y).toAdd
  have := mem_closed_subgroup_of_generators hP h ((QuotientGroup.mk' D).eqLocus (.mk' (fun y => (τ (φ y)).toMul) fun x y => by
      rw [← toMul_add, ← map_add]; congr 2; funext i; simp [φ]))
    (isClosed_eq QuotientGroup.continuous_mk ((continuous_of_discreteTopology (f := fun v => (τ v).toMul)).comp (continuous_pi fun i => (continuous_toZModPow_reduction 1).comp (a i))))
    (fun i => show _ = (τ (φ _)).toMul by
      rw [show φ (z i) = Pi.single i 1 from funext fun j => by simp [φ, b, Pi.single_apply, eq_comm, apply_ite (PadicInt.toZModPow (p := p) 1)], w]; rfl) q
  refine (QuotientGroup.eq_one_iff q).1 (Eq.trans this (show (τ (φ q)).toMul = 1 from ?_))
  rw [show φ q = 0 from funext fun i => RingHom.mem_ker.1 (by rw [PadicInt.ker_toZModPow, pow_one]; exact Ideal.mem_span_singleton.2 (s _ (a i))), map_zero]; rfl
end
section
variable {p : ℕ} [Fact p.Prime] {X : Fr p}
theorem iteratedDifference_sub₆ (l : List X.Q) (f h : X.F) : IteratedDifference₂ l (f - h) = IteratedDifference₂ l f - IteratedDifference₂ l h := (iteratedDifferenceLinearMap l).map_sub f h
theorem norm_iteratedDifference_le₃ {f : X.F} {M : ℝ} (h : ∀ y, ‖f y‖ ≤ M) (l y) : ‖IteratedDifference₂ l f y‖ ≤ M := by
  induction l generalizing y with
  | nil => exact h y
  | cons x l i => exact padicComplex_norm_sub_le_of_le₂ (i _) (i _)
def anB (N : Subgroup X.Q) (c : ℕ) (M : ℝ) (h : 0 ≤ M) : AddSubgroup X.F where
  carrier := {f | ∀ l : List X.Q, l.length = c → (∀ x ∈ l, x ∈ N) → ∀ y, ‖iteratedDifferenceLinearMap l f y‖ ≤ M}
  zero_mem' l _ _ y := by simpa using h
  add_mem' a b l u v y := by rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (a l u v y) (b l u v y))
  neg_mem' a l u v y := by rw [map_neg, Pi.neg_apply, norm_neg]; exact a l u v y
theorem translate_mem_anB {N : Subgroup X.Q} [n : N.Normal] {c M h} {f : X.F} (a : f ∈ anB N c M h) (x) : (fun y => f (x * y)) ∈ anB N c M h := fun l u v y =>
  (congrArg _ (iteratedDifference_comp_of_equivariant (fun a => x * a * x⁻¹) (x * ·) (fun _ _ => by group) f l y)).trans_le (a _ (by simpa using u) (by
    simpa using fun z m => n.conj_mem _ (v z m) x) _)
theorem iteratedDifference_mem_anB {N : Subgroup X.Q} [N.Normal] {c M h} {f : X.F} (a : f ∈ anB N c M h) (l) : IteratedDifference₂ l f ∈ anB N c M h := by
  induction l with
  | nil => exact a
  | cons x l i => exact sub_mem (translate_mem_anB i x) i
theorem hasAugmentationDecay_of_unipotent {O : Subgroup X.Q} {c : ℕ} (o : IsOpen (O : Set X.Q)) {f : X.F} (h : IsKilledByIteratedDifferences O c f) : ∃ M, ∃ δ < 1, HasAugmentationDecay M δ f := by
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o O.one_mem
  obtain ⟨n, e⟩ := X.pro N.toSubgroup N.isOpen N.isNormal'
  obtain ⟨m, k⟩ := exists_length_iteratedDifference_mem_addSubgroup N.toSubgroup e
  have ⟨p0, p1⟩ := padicComplex_p_ne_zero_and_norm_lt_one (p := p)
  set r := ‖(p : ℂ_[p])‖ with hr
  have r0 : 0 < r := norm_pos_iff.2 p0
  have s : ∀ c M (f : X.F) h, (∀ y, ‖f y‖ ≤ M) → f ∈ anB N.toSubgroup c (r * M) h → ∀ l : List X.Q, c * m ≤ l.length → ∀ y, ‖IteratedDifference₂ l f y‖ ≤ r * M := fun c M => by
    induction c with
    | zero => exact fun f h _ b l _ => norm_iteratedDifference_le₃ (b [] rfl (by simp)) l
    | succ c i =>
      intro f h a b l u
      rw [← l.take_append_drop (l.length - m), iteratedDifference_append]
      rw [add_mul] at u
      refine i _ h (norm_iteratedDifference_le₃ a _) ?_ _ (by simp; omega)
      convert k X.F (anB N.toSubgroup c (r * M) h) (fun x y => f (x * y)) (fun x l _ _ y => ?_) (fun u w x => ?_) (l.drop (l.length - m)) (by simp; omega) 1 using 1
      · funext y
        refine Eq.trans ?_ (iteratedDifference_addMonoidHom_comp (Pi.evalAddMonoidHom (fun _ => ℂ_[p]) y) _ _ 1)
        simpa using (iteratedDifference_comp_of_equivariant id (· * y) (fun _ _ => mul_assoc _ _ _) f (l.drop (l.length - m)) 1).symm
      · rw [map_nsmul, Pi.smul_apply, nsmul_eq_mul, norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_iteratedDifference_le₃ (fun _ => a _) l y) r0.le
      · have : IteratedDifference₂ [u] f ∈ anB N.toSubgroup c (r * M) h := fun l z t y => (congrArg (‖· y‖) (iteratedDifference_append l [u] f).symm).trans_le (b _ (by simp [z]) (by
          intro j hj; rcases List.mem_append.1 hj with hj | hj; exacts [t j hj, List.mem_singleton.1 hj ▸ w]) y)
        convert translate_mem_anB this x using 1
        funext y; simp [IteratedDifference₂, mul_assoc]
  obtain ⟨M, b⟩ := isCompact_univ.exists_bound_of_continuousOn h.1.continuousOn
  have M0 : 0 ≤ M := (norm_nonneg _).trans (b 1 trivial)
  have z : f ∈ anB N.toSubgroup c 0 le_rfl := fun l u v y => by rw [show iteratedDifferenceLinearMap l f = 0 from h.2 l u fun x m => hN (v x m)]; simp
  have t : ∀ j (l : List X.Q), j * (c * m + 1) ≤ l.length → ∀ y, ‖IteratedDifference₂ l f y‖ ≤ r ^ j * M := fun j => by
    induction j with
    | zero => exact fun l _ y => by simpa using norm_iteratedDifference_le₃ (fun y => b y trivial) l y
    | succ j i =>
      intro l u
      rw [add_mul] at u
      rw [← l.take_append_drop (c * m), iteratedDifference_append, pow_succ', mul_assoc]
      exact s c _ _ (by positivity) (i _ (by simp; omega)) (fun l u v y => (iteratedDifference_mem_anB z _ l u v y).trans (by positivity)) _ (by simp; omega)
  have d := Real.rpow_inv_natCast_pow r0.le (c * m).succ_ne_zero
  set δ := r ^ (((c * m).succ : ℕ) : ℝ)⁻¹
  have d0 : 0 ≤ δ := by positivity
  have d1 : δ < 1 := lt_of_pow_lt_pow_left₀ (c * m).succ zero_le_one (by rwa [d, one_pow])
  refine ⟨M / r, δ, d1, h.1, fun l y => (t _ l (Nat.div_mul_le_self _ _) y).trans ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ r0, mul_right_comm, ← pow_succ, mul_comm, ← d, ← pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one d0 d1.le (Nat.lt_mul_div_succ _ (Nat.succ_pos _)).le) M0
end
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {δ c d : ℝ} {S T U : Module.End ℂ_[p] X.F}
def opNormLe (δ c : ℝ) (T : Module.End ℂ_[p] X.F) : Prop := ∀ M f, HasAugmentationDecay M δ f → HasAugmentationDecay (c * M) δ (T f)
def anC (ψ : X.Q → X.Q) : Module.End ℂ_[p] X.F := LinearMap.funLeft _ _ ψ
theorem opNormLe.mul (a : opNormLe δ c S) (b : opNormLe δ d T) : opNormLe δ (c * d) (S * T) := fun M _ h => mul_assoc c d M ▸ a _ _ (b _ _ h)
theorem opNormLe.mono (a : opNormLe δ c S) (b : c ≤ d) (o : 0 ≤ δ) : opNormLe δ d S := fun _ _ h => ev_mono (a _ _ h) (mul_le_mul_of_nonneg_right b (ev_nn h)) le_rfl o
theorem opNormLe.sub (a : opNormLe δ c S) (b : opNormLe δ c T) : opNormLe δ c (S - T) := fun M f h => ⟨(a _ _ h).1.sub (b _ _ h).1, fun l y => by
  rw [LinearMap.sub_apply, iteratedDifference_sub₆]
  exact padicComplex_norm_sub_le_of_le₂ ((a _ _ h).2 l y) ((b _ _ h).2 l y)⟩
theorem opNormLe.smul (a : opNormLe δ c S) (x : ℂ_[p]) : opNormLe δ (‖x‖ * c) (x • S) := fun M _ h => mul_assoc ‖x‖ c M ▸ hasAugmentationDecay_smul x (a _ _ h)
theorem opNormLe.neg (a : opNormLe δ c S) : opNormLe δ c (-S) := by simpa using a.smul (-1)
theorem opNormLe.add (a : opNormLe δ c S) (b : opNormLe δ c T) : opNormLe δ c (S + T) := by simpa using a.sub b.neg
theorem opNormLe_one : opNormLe δ 1 (1 : Module.End ℂ_[p] X.F) := fun M f h => by simpa using h
theorem opNormLe.sq (a : opNormLe δ 1 U) (b : opNormLe δ c (U - 1)) (o : 0 ≤ δ) (n : ℕ) : opNormLe δ (c * c) (U ^ n - 1 - (n : ℂ_[p]) • (U - 1)) := by
  induction n with
  | zero => simpa using (b.mul b).sub (b.mul b)
  | succ n i =>
    convert ((a.mul i).mono (one_mul _).le o).add (((b.mul b).smul n).mono (mul_le_of_le_one_left (mul_self_nonneg c) (IsUltrametricDist.norm_natCast_le_one _ n)) o) using 1
    simp only [Nat.cast_smul_eq_nsmul, pow_succ', add_smul, one_smul, mul_sub, sub_mul, mul_smul_comm, smul_sub, mul_one, one_mul]
    abel
theorem opNormLe.un (b : opNormLe δ c (U - 1)) (h : c ≤ 1) (o : 0 ≤ δ) : opNormLe δ 1 U := by simpa using (b.mono h o).add opNormLe_one
theorem opNormLe.pw (b : opNormLe δ c (U - 1)) (h : c ≤ 1) (r : ‖(p : ℂ_[p])‖ ≤ c) (o : 0 ≤ δ) (k : ℕ) : opNormLe δ (c ^ (k + 1)) (U ^ p ^ k - 1) := by
  have c0 := (norm_nonneg _).trans r
  induction k with
  | zero => simpa using b
  | succ k i =>
    have := (((i.un (pow_le_one₀ c0 h) o).sq i o p).mono (mul_le_mul_of_nonneg_right (pow_le_of_le_one c0 h k.succ_ne_zero) (pow_nonneg c0 _)) o).add
      ((i.smul p).mono (mul_le_mul_of_nonneg_right r (pow_nonneg c0 _)) o)
    rwa [sub_add_cancel, ← pow_mul, ← pow_succ, ← pow_succ'] at this
theorem opNormLe_translate_sub_one (x : X.Q) : opNormLe δ δ (anC (x * ·) - 1) := fun M f h => ⟨(h.1.comp (continuous_const_mul x)).sub h.1, fun l y => by
  refine (congrArg (‖· y‖) (iteratedDifference_append l [x] f).symm).trans_le ((h.2 _ y).trans_eq ?_)
  simp only [List.length_append, List.length_singleton]; ring⟩
theorem anC_mul_left_mul (x y : X.Q) : anC (x * y * ·) = anC (y * ·) * anC (x * ·) := LinearMap.ext fun f => funext fun _ => congrArg f (mul_assoc _ _ _)
theorem anC_mul_left_one : anC ((1 : X.Q) * ·) = 1 := LinearMap.ext fun f => funext fun _ => congrArg f (one_mul _)
theorem anC_mul_left_pow (x : X.Q) (n : ℕ) : anC (x ^ n * ·) = anC (x * ·) ^ n := by
  induction n with
  | zero => simpa using anC_mul_left_one
  | succ n i => rw [pow_succ', anC_mul_left_mul, i, pow_succ]
theorem anC_action_pow (e : X.E) (n : ℕ) : anC (X.κ (e ^ n)) = anC (X.κ e) ^ n := by
  induction n with
  | zero => rw [pow_zero, map_one]; rfl
  | succ n i => rw [pow_succ', map_mul, pow_succ, ← i]; rfl
theorem opNormLe_sq_action_div_sub_one (h : δ ≤ 1) (r : ‖(p : ℂ_[p])‖ ≤ δ) (e : X.E) (q) : opNormLe δ (δ * δ) (anC (X.κ e q / q * ·) - 1) := by
  have o := (norm_nonneg _).trans r
  have u := fun x : X.Q => (opNormLe_translate_sub_one x).un h o
  refine mem_of_forall_continuous_hom_dvd X.pro X.fr ⟨⟨⟨{x | opNormLe δ (δ * δ) (anC (x * ·) - 1)}, fun {x y} s t => ?_⟩, ?_⟩, fun {x} s => ?_⟩ (isClosed_of_closure_subset fun x m M f w => ?_) (fun x y => ?_)
    (fun x => ?_) _ fun l a => X.sm e l a q
  · show opNormLe _ _ _
    convert (((u y).mul s).mono (one_mul _).le o).add t using 1
    rw [anC_mul_left_mul]; noncomm_ring
  · show opNormLe _ _ _
    simpa only [anC_mul_left_one, sub_self] using ((opNormLe_translate_sub_one (δ := δ) (1 : X.Q)).mul (opNormLe_translate_sub_one 1)).sub ((opNormLe_translate_sub_one 1).mul (opNormLe_translate_sub_one 1))
  · show opNormLe _ _ _
    convert (((u x⁻¹).mul s).mono (one_mul _).le o).neg using 1
    rw [mul_sub, ← anC_mul_left_mul, mul_inv_cancel, anC_mul_left_one]; noncomm_ring
  · refine ⟨(opNormLe_translate_sub_one x _ _ w).1, fun j y => ?_⟩
    refine closure_minimal (fun z t => (t M f w).2 j y) (isClosed_le (f := fun z => ‖IteratedDifference₂ j ((anC (z * ·) - 1) f) y‖) (continuous_iff_continuousAt.2 fun z =>
      (tendsto_iteratedDifference (fun y => ((w.1.comp (continuous_mul_const y)).sub continuous_const).tendsto z) j y).norm) continuous_const) m
  · show opNormLe _ _ _
    convert (((u (y * x)⁻¹).mul (((opNormLe_translate_sub_one y).mul (opNormLe_translate_sub_one x)).sub ((opNormLe_translate_sub_one x).mul (opNormLe_translate_sub_one y)))).mono (one_mul _).le o) using 1
    rw [show x * y * x⁻¹ * y⁻¹ = x * y * (y * x)⁻¹ by group, show (anC (y * ·) - 1) * _ - _ = anC (x * y * ·) - anC (y * x * ·) by rw [anC_mul_left_mul, anC_mul_left_mul]; noncomm_ring,
      mul_sub, ← anC_mul_left_mul, ← anC_mul_left_mul, mul_inv_cancel, anC_mul_left_one]
  · show opNormLe _ _ _
    simpa only [anC_mul_left_pow, pow_one, one_add_one_eq_two, pow_two] using (opNormLe_translate_sub_one x).pw h r o 1
theorem continuous_action₂ (e : X.E) : Continuous (X.κ e) := X.con.2.2.comp (Continuous.prodMk_right e)
theorem an_k (h : δ ≤ 1) (r : ‖(p : ℂ_[p])‖ ≤ δ) (e : X.E) : opNormLe δ δ (anC (X.κ e) - 1) := by
  have o := (norm_nonneg _).trans r
  have c : ∀ (x : X.Q) l, iteratedDifferenceLinearMap (x :: l) = (anC (x * ·) - 1) * iteratedDifferenceLinearMap l := fun _ _ => rfl
  have s : ∀ l : List X.Q, opNormLe δ (δ ^ l.length) (iteratedDifferenceLinearMap l) ∧ opNormLe δ (δ * δ ^ l.length) (iteratedDifferenceLinearMap (l.map (X.κ e)) - iteratedDifferenceLinearMap l) := fun l => by
    induction l with
    | nil => exact ⟨(pow_zero δ).symm ▸ opNormLe_one, by simpa using (opNormLe_translate_sub_one (δ := δ) (1 : X.Q)).sub (opNormLe_translate_sub_one 1)⟩
    | cons x l i =>
      rw [List.length_cons, pow_succ', List.map_cons, c, c]
      refine ⟨(opNormLe_translate_sub_one x).mul i.1, ?_⟩
      convert ((opNormLe_translate_sub_one (X.κ e x)).mul i.2).add (((((opNormLe_translate_sub_one x).un h o).mul (opNormLe_sq_action_div_sub_one h r e x)).mul i.1).mono (le_of_eq (by ring)) o) using 1
      rw [mul_sub (anC (x * ·)), ← anC_mul_left_mul, div_mul_cancel]; noncomm_ring
  refine fun M f w => ⟨(w.1.comp (continuous_action₂ e)).sub w.1, fun l y => ?_⟩
  have a := w.2 (X.κ e y / y :: l.map (X.κ e)) y
  have b := ((s l).2.neg M f w).2 [] y
  convert padicComplex_norm_sub_le_of_le₂ (M := δ * M * δ ^ l.length) (a.trans_eq (by simp; ring)) (b.trans_eq (by simp; ring)) using 2
  rw [show IteratedDifference₂ l ((anC (X.κ e) - 1) f) = IteratedDifference₂ l (fun q => f (X.κ e q)) - IteratedDifference₂ l f from iteratedDifference_sub₆ l _ _, Pi.sub_apply, iteratedDifference_comp_of_equivariant _ _ (map_mul (X.κ e))]
  simp [IteratedDifference₂, iteratedDifferenceLinearMap]
theorem log_action_decay_and_tendstoUniformly (δ : ℝ) (h : δ < 1) : ∃ δ' < 1, ∃ C, ∀ (e : X.E) M f, HasAugmentationDecay M δ f → HasAugmentationDecay (C * M) δ' (ActionLogarithm₂ e f) ∧ TendstoUniformly
    (fun (k : ℕ) q => ((p : ℂ_[p]) ^ k)⁻¹ * (f (X.κ (e ^ p ^ k) q) - f q)) (ActionLogarithm₂ e f) atTop := by
  have ⟨p0, p1⟩ := padicComplex_p_ne_zero_and_norm_lt_one (p := p)
  have r0 := norm_pos_iff.2 p0
  wlog r : ‖(p : ℂ_[p])‖ ≤ δ generalizing δ
  · obtain ⟨ε, a, C, b⟩ := this _ p1 le_rfl
    exact ⟨ε, a, C, fun e M f w => b e M f (ev_mono w le_rfl (not_le.1 r).le r0.le)⟩
  have o := r0.le.trans r
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one r0 h
  set s := ‖(p : ℂ_[p])‖ with hs
  refine ⟨δ, h, (s ^ n)⁻¹, fun e M f w => ?_⟩
  have a := (an_k h.le r e).pw h.le r o
  have u := fun k => (a k).mono (pow_le_one₀ o h.le) o
  have b : ∀ k, opNormLe δ (s ^ k * (s ^ n)⁻¹) (anC (X.κ e) ^ p ^ k - 1) := fun k => by
    rcases le_total k n with j | j
    · exact (u k).mono ((one_le_div₀ (by positivity)).2 (pow_le_pow_of_le_one r0.le p1.le j)) o
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le j
    rw [pow_add p, pow_mul]
    refine (((a n).mono ((pow_le_pow_of_le_one o h.le n.le_succ).trans hn.le) o).pw p1.le le_rfl o k).mono ?_ o
    rw [add_comm n, pow_add s k n, mul_inv_cancel_right₀ (by positivity)]
    exact pow_le_pow_of_le_one r0.le p1.le k.le_succ
  set F := fun (k : ℕ) q => ((p : ℂ_[p]) ^ k)⁻¹ * (f (X.κ (e ^ p ^ k) q) - f q)
  have hF : ∀ k, F k = (((p : ℂ_[p]) ^ k)⁻¹ • (anC (X.κ e) ^ p ^ k - 1)) f := fun k => by rw [← anC_action_pow]; rfl
  have c : ∀ k, HasAugmentationDecay ((s ^ n)⁻¹ * M) δ (F k) := fun k => by
    convert (b k).smul ((p : ℂ_[p]) ^ k)⁻¹ M f w using 2
    exacts [by rw [norm_inv, norm_pow, inv_mul_cancel_left₀ (by positivity)], hF k]
  have d : ∀ q k, dist (F k q) (F (k + 1) q) ≤ (s⁻¹ * (s ^ n)⁻¹ ^ 2 * M) * s ^ k := fun q k => by
    convert (((((u k).un le_rfl o).sq (b k) o p).smul ((p : ℂ_[p]) ^ (k + 1))⁻¹) M f w).2 [] q using 1
    · rw [dist_comm, dist_eq_norm, hF, hF, smul_sub _ (_ - _), smul_smul, ← pow_mul, ← pow_succ, pow_succ (p : ℂ_[p]), mul_inv, inv_mul_cancel_right₀ p0]; rfl
    · rw [norm_inv, norm_pow, ← hs]; simp only [List.length_nil]; field_simp; ring
  have t : ∀ q, Tendsto (F · q) atTop (nhds (ActionLogarithm₂ e f q)) := fun q => (cauchySeq_of_le_geometric s _ p1 (d q)).tendsto_limUnder
  have v : TendstoUniformly F (ActionLogarithm₂ e f) atTop := Metric.tendstoUniformly_iff.2 fun ε e0 =>
    (((((tendsto_pow_atTop_nhds_zero_of_lt_one r0.le p1).const_mul _).div_const (1 - s)).eventually_lt_const (by simpa using e0)).mono fun k j q =>
      (dist_comm _ _).trans_lt ((dist_le_of_le_geometric_of_tendsto s _ p1 (d q) (t q) k).trans_lt j))
  exact ⟨⟨v.continuous (.of_forall fun k => (c k).1), fun l y => le_of_tendsto' (tendsto_iteratedDifference t l y).norm fun k => (c k).2 l y⟩, v⟩
theorem an_holds₄ : LogarithmConvergenceBounds₂ := fun p _ X => by
  classical
  refine ⟨log_action_decay_and_tendstoUniformly, fun O c o => ⟨fun f => hasAugmentationDecay_of_unipotent o, fun f e h => ?_, a2_main p X O c o⟩⟩
  have t : ∀ c f, IsKilledByIteratedDifferences O c f → Continuous (ActionLogarithm₂ e f) ∧ ∀ q, Tendsto (fun k : ℕ => ((p : ℂ_[p]) ^ k)⁻¹ * (f (X.κ (e ^ p ^ k) q) - f q)) atTop (nhds (ActionLogarithm₂ e f q)) := fun c f h =>
    let ⟨_, δ, a, b⟩ := hasAugmentationDecay_of_unipotent o h; let ⟨_, _, _, d⟩ := log_action_decay_and_tendstoUniformly δ a; ⟨(d e _ f b).1.1, (d e _ f b).2.tendsto_at⟩
  have s : ∀ x ∈ O, ∀ᶠ k : ℕ in atTop, X.κ (e ^ p ^ k) x ∈ O := fun x m => by
    have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one padicComplex_p_ne_zero_and_norm_lt_one.2).mul ((t 1 ((O : Set X.Q).indicator 1) ⟨IsClopen.continuous_indicator ⟨O.isClosed_of_isOpen o, o⟩ continuous_one,
      fun l u v => funext fun y => by
        obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 u
        simp [IteratedDifference₂, Set.indicator, O.mul_mem_cancel_left (v a (by simp))]⟩).2 x)
    exact (this.eventually_ne (b₂ := -1) (by simp)).mono fun k j => not_not.1 fun n => j (by simpa [padicComplex_p_ne_zero_and_norm_lt_one.1, m] using n)
  refine ⟨(t c f h).1, fun l u v => funext fun y => tendsto_nhds_unique (tendsto_iteratedDifference (t c f h).2 l y) (tendsto_const_nhds.congr' ?_)⟩
  filter_upwards [(eventually_all_finite l.finite_toSet).2 fun x m => s x (v x m)] with k j
  refine Eq.trans ?_ (iteratedDifference_addMonoidHom_comp (AddMonoidHom.mulLeft ((p : ℂ_[p]) ^ k)⁻¹) ((fun q => f (X.κ (e ^ p ^ k) q)) - f) l y).symm
  rw [iteratedDifference_sub₆,
    Pi.sub_apply, iteratedDifference_comp_of_equivariant _ _ (map_mul (X.κ _)), h.2 l u v, h.2 _ (by simpa using u) (by simpa using j)]
  simp
end ProPGrothendieck.SurfaceGroupOuterActions.K
