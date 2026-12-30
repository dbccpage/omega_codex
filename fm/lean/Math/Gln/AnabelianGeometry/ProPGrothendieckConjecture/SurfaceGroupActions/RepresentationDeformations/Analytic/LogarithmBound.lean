import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CocycleClause.SimilitudeLifting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.FunctionCoefficients
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.GoodThickening

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter
section
variable {Q P A B : Type} [Group Q] [Group P] [AddCommGroup A] [AddCommGroup B]
theorem iteratedDifference_addMonoidHom_comp (φ : A →+ B) (f : Q → A) (l : List Q) (y) : IteratedDifference₂ l (fun q => φ (f q)) y = φ (IteratedDifference₂ l f y) := by
  induction l generalizing y with
  | nil => rfl
  | cons x l i => simp only [IteratedDifference₂, i, map_sub]
theorem iteratedDifference_comp_of_equivariant (κ ψ : Q → P) (h : ∀ a y, ψ (a * y) = κ a * ψ y) (f : P → A) (l : List Q) (y) : IteratedDifference₂ l (fun q => f (ψ q)) y = IteratedDifference₂ (l.map κ) f (ψ y) := by
  induction l generalizing y with
  | nil => rfl
  | cons x l i => simp only [IteratedDifference₂, i, h, List.map_cons]
theorem iteratedDifference_append (l l' : List Q) (f : Q → A) : IteratedDifference₂ (l ++ l') f = IteratedDifference₂ l (IteratedDifference₂ l' f) := by
  induction l with
  | nil => rfl
  | cons x l i => simp only [IteratedDifference₂, List.cons_append, i]
theorem tendsto_iteratedDifference [TopologicalSpace A] [IsTopologicalAddGroup A] {ι : Type} {u : Filter ι} {F : ι → Q → A} {f : Q → A} (h : ∀ y, Tendsto (F · y) u (nhds (f y))) (l : List Q) (y) :
    Tendsto (fun k => IteratedDifference₂ l (F k) y) u (nhds (IteratedDifference₂ l f y)) := by
  induction l generalizing y with
  | nil => exact h y
  | cons x l i => exact (i _).sub (i _)
variable {p : ℕ} [Fact p.Prime]
theorem exists_iteratedDifference_eq_zero_of_pGroup {n : ℕ} (h : Nat.card P = p ^ n) : ∃ m, ∀ (f : P → ZMod p) (l : List P), l.length = m → IteratedDifference₂ l f = 0 := by
  have : Finite P := Nat.finite_of_card_ne_zero (h ▸ pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  obtain ⟨m, e⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.1 (IsPGroup.of_card (G := Multiplicative (ZMod p) ≀ᵣ P) (p := p) (n := p ^ n + n)
    (by rw [RegularWreathProduct.card, h, pow_add]; simp)).isNilpotent
  refine ⟨m, fun f l u => ?_⟩
  have : (⟨fun y => .ofAdd (IteratedDifference₂ l f y), 1⟩ : Multiplicative (ZMod p) ≀ᵣ P) ∈ Subgroup.lowerCentralSeries ⊤ l.length := by
    clear u
    induction l with
    | nil => trivial
    | cons x l i =>
      rw [List.length_cons, Subgroup.lowerCentralSeries_succ, Subgroup.commutator_comm]
      convert Subgroup.commutator_mem_commutator (Subgroup.mem_top (RegularWreathProduct.inl x⁻¹)) i using 1
      ext <;> simp [commutatorElement_def, IteratedDifference₂, sub_eq_add_neg]
  rw [u, e, Subgroup.mem_bot] at this
  exact funext fun y => congrArg (fun w => (w.left y).toAdd) this
theorem exists_length_iteratedDifference_mem_addSubgroup (N : Subgroup Q) [N.Normal] {n : ℕ} (h : N.index = p ^ n) : ∃ m, ∀ (A : Type) [AddCommGroup A] (B : AddSubgroup A) (f : Q → A), (∀ x, p • f x ∈ B) →
    (∀ u ∈ N, ∀ x, f (u * x) - f x ∈ B) → ∀ l : List Q, l.length = m → ∀ y, IteratedDifference₂ l f y ∈ B := by
  classical
  obtain ⟨m, e⟩ := exists_iteratedDifference_eq_zero_of_pGroup (P := Q ⧸ N) h
  have : Finite (Q ⧸ N) := Nat.finite_of_card_ne_zero (h.trans_ne (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  have := Fintype.ofFinite (Q ⧸ N)
  refine ⟨m, fun A _ B f a b l u y => ?_⟩
  let π := QuotientAddGroup.mk' B
  let φ := (Fintype.linearCombination ℤ fun g : Q ⧸ N => π (f g.out)).toAddMonoidHom
  have k : ∀ q : Q, π (f q) = φ (Pi.single (q : Q ⧸ N) 1) := fun q => by
    obtain ⟨w, o⟩ := QuotientGroup.mk_out_eq_mul N q
    have := b _ (‹N.Normal›.conj_mem _ w.2 q) q
    simp only [φ, LinearMap.toAddMonoidHom_coe, Fintype.linearCombination_apply_single, one_smul, o]
    rw [eq_comm, ← sub_eq_zero, ← map_sub]
    exact (QuotientAddGroup.eq_zero_iff _).2 (by simpa using this)
  rw [← QuotientAddGroup.eq_zero_iff, show ((IteratedDifference₂ l f y : A) : A ⧸ B) = π _ from rfl, ← iteratedDifference_addMonoidHom_comp, funext k, iteratedDifference_addMonoidHom_comp]
  refine (Fintype.linearCombination_apply _ _ _).trans (Finset.sum_eq_zero fun g _ => ?_)
  obtain ⟨c, w⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 ((iteratedDifference_addMonoidHom_comp ((Int.castAddHom (ZMod p)).comp (Pi.evalAddMonoidHom (fun _ => ℤ) g))
    (fun q : Q => Pi.single (q : Q ⧸ N) 1) l y).symm.trans ((iteratedDifference_comp_of_equivariant (QuotientGroup.mk) QuotientGroup.mk (fun _ _ => rfl)
      (fun q : Q ⧸ N => (((Pi.single q 1 : Q ⧸ N → ℤ) g : ℤ) : ZMod p)) l y).trans (congrFun (e _ _ (by simpa using u)) _)))
  rw [Pi.evalAddMonoidHom_apply] at w
  rw [w, mul_comm, mul_smul, natCast_zsmul, ← map_nsmul, show π _ = 0 from (QuotientAddGroup.eq_zero_iff _).2 (a _), smul_zero]
end
section
variable {p : ℕ} [Fact p.Prime] {X : Fr p}
theorem padicComplex_p_ne_zero_and_norm_lt_one : (p : ℂ_[p]) ≠ 0 ∧ ‖(p : ℂ_[p])‖ < 1 :=
  ⟨Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero, by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one⟩
theorem padicComplex_norm_sub_le_of_le₂ {a b : ℂ_[p]} {M : ℝ} (u : ‖a‖ ≤ M) (v : ‖b‖ ≤ M) : ‖a - b‖ ≤ M := by
  rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le u (by rwa [norm_neg]))
theorem iteratedDifference_sub_padicComplex (l : List X.Q) (f h : X.F) : IteratedDifference₂ l (f - h) = IteratedDifference₂ l f - IteratedDifference₂ l h := (iteratedDifferenceLinearMap l).map_sub f h
theorem norm_iteratedDifference_le₂ {f : X.F} {M : ℝ} (h : ∀ y, ‖f y‖ ≤ M) (l y) : ‖IteratedDifference₂ l f y‖ ≤ M := by
  induction l generalizing y with
  | nil => exact h y
  | cons x l i => exact padicComplex_norm_sub_le_of_le₂ (i _) (i _)
def anB (N : Subgroup X.Q) (c : ℕ) (M : ℝ) (h : 0 ≤ M) : AddSubgroup X.F where
  carrier := {f | ∀ l : List X.Q, l.length = c → (∀ x ∈ l, x ∈ N) → ∀ y, ‖iteratedDifferenceLinearMap l f y‖ ≤ M}
  zero_mem' l _ _ y := by simpa using h
  add_mem' a b l u v y := by rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (a l u v y) (b l u v y))
  neg_mem' a l u v y := by rw [map_neg, Pi.neg_apply, norm_neg]; exact a l u v y
theorem leftTranslate_mem_boundedClass {N : Subgroup X.Q} [n : N.Normal] {c M h} {f : X.F} (a : f ∈ anB N c M h) (x) : (fun y => f (x * y)) ∈ anB N c M h := fun l u v y =>
  (congrArg _ (iteratedDifference_comp_of_equivariant (fun a => x * a * x⁻¹) (x * ·) (fun _ _ => by group) f l y)).trans_le (a _ (by simpa using u) (by
    simpa using fun z m => n.conj_mem _ (v z m) x) _)
theorem iteratedDifference_mem_boundedClass {N : Subgroup X.Q} [N.Normal] {c M h} {f : X.F} (a : f ∈ anB N c M h) (l) : IteratedDifference₂ l f ∈ anB N c M h := by
  induction l with
  | nil => exact a
  | cons x l i => exact sub_mem (leftTranslate_mem_boundedClass i x) i
theorem hasGeometricDifferenceBound_of_polynomial {O : Subgroup X.Q} {c : ℕ} (o : IsOpen (O : Set X.Q)) {f : X.F} (h : IsKilledByAugmentationPower O c f) : ∃ M, ∃ δ < 1, HasGeometricDifferenceBound M δ f := by
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o O.one_mem
  obtain ⟨n, e⟩ := X.pro N.toSubgroup N.isOpen N.isNormal'
  obtain ⟨m, k⟩ := exists_length_iteratedDifference_mem_addSubgroup N.toSubgroup e
  have ⟨p0, p1⟩ := padicComplex_p_ne_zero_and_norm_lt_one (p := p)
  set r := ‖(p : ℂ_[p])‖ with hr
  have r0 : 0 < r := norm_pos_iff.2 p0
  have s : ∀ c M (f : X.F) h, (∀ y, ‖f y‖ ≤ M) → f ∈ anB N.toSubgroup c (r * M) h → ∀ l : List X.Q, c * m ≤ l.length → ∀ y, ‖IteratedDifference₂ l f y‖ ≤ r * M := fun c M => by
    induction c with
    | zero => exact fun f h _ b l _ => norm_iteratedDifference_le₂ (b [] rfl (by simp)) l
    | succ c i =>
      intro f h a b l u
      rw [← l.take_append_drop (l.length - m), iteratedDifference_append]
      rw [add_mul] at u
      refine i _ h (norm_iteratedDifference_le₂ a _) ?_ _ (by simp; omega)
      convert k X.F (anB N.toSubgroup c (r * M) h) (fun x y => f (x * y)) (fun x l _ _ y => ?_) (fun u w x => ?_) (l.drop (l.length - m)) (by simp; omega) 1 using 1
      · funext y
        refine Eq.trans ?_ (iteratedDifference_addMonoidHom_comp (Pi.evalAddMonoidHom (fun _ => ℂ_[p]) y) _ _ 1)
        simpa using (iteratedDifference_comp_of_equivariant id (· * y) (fun _ _ => mul_assoc _ _ _) f (l.drop (l.length - m)) 1).symm
      · rw [map_nsmul, Pi.smul_apply, nsmul_eq_mul, norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_iteratedDifference_le₂ (fun _ => a _) l y) r0.le
      · have : IteratedDifference₂ [u] f ∈ anB N.toSubgroup c (r * M) h := fun l z t y => (congrArg (‖· y‖) (iteratedDifference_append l [u] f).symm).trans_le (b _ (by simp [z]) (by
          intro j hj; rcases List.mem_append.1 hj with hj | hj; exacts [t j hj, List.mem_singleton.1 hj ▸ w]) y)
        convert leftTranslate_mem_boundedClass this x using 1
        funext y; simp [IteratedDifference₂, mul_assoc]
  obtain ⟨M, b⟩ := isCompact_univ.exists_bound_of_continuousOn h.1.continuousOn
  have M0 : 0 ≤ M := (norm_nonneg _).trans (b 1 trivial)
  have z : f ∈ anB N.toSubgroup c 0 le_rfl := fun l u v y => by rw [show iteratedDifferenceLinearMap l f = 0 from h.2 l u fun x m => hN (v x m)]; simp
  have t : ∀ j (l : List X.Q), j * (c * m + 1) ≤ l.length → ∀ y, ‖IteratedDifference₂ l f y‖ ≤ r ^ j * M := fun j => by
    induction j with
    | zero => exact fun l _ y => by simpa using norm_iteratedDifference_le₂ (fun y => b y trivial) l y
    | succ j i =>
      intro l u
      rw [add_mul] at u
      rw [← l.take_append_drop (c * m), iteratedDifference_append, pow_succ', mul_assoc]
      exact s c _ _ (by positivity) (i _ (by simp; omega)) (fun l u v y => (iteratedDifference_mem_boundedClass z _ l u v y).trans (by positivity)) _ (by simp; omega)
  have d := Real.rpow_inv_natCast_pow r0.le (c * m).succ_ne_zero
  set δ := r ^ (((c * m).succ : ℕ) : ℝ)⁻¹
  have d0 : 0 ≤ δ := by positivity
  have d1 : δ < 1 := lt_of_pow_lt_pow_left₀ (c * m).succ zero_le_one (by rwa [d, one_pow])
  refine ⟨M / r, δ, d1, h.1, fun l y => (t _ l (Nat.div_mul_le_self _ _) y).trans ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ r0, mul_right_comm, ← pow_succ, mul_comm, ← d, ← pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one d0 d1.le (Nat.lt_mul_div_succ _ (Nat.succ_pos _)).le) M0
end
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {δ c d : ℝ} {S T U : Module.End ℂ_[p] X.F}
def opNormLe (δ c : ℝ) (T : Module.End ℂ_[p] X.F) : Prop := ∀ M f, HasGeometricDifferenceBound M δ f → HasGeometricDifferenceBound (c * M) δ (T f)
def anC (ψ : X.Q → X.Q) : Module.End ℂ_[p] X.F := LinearMap.funLeft _ _ ψ
theorem opNormLe.mul (a : opNormLe δ c S) (b : opNormLe δ d T) : opNormLe δ (c * d) (S * T) := fun M _ h => mul_assoc c d M ▸ a _ _ (b _ _ h)
theorem opNormLe.mono (a : opNormLe δ c S) (b : c ≤ d) (o : 0 ≤ δ) : opNormLe δ d S := fun _ _ h => ev_mono (a _ _ h) (mul_le_mul_of_nonneg_right b (ev_nn h)) le_rfl o
theorem opNormLe.sub (a : opNormLe δ c S) (b : opNormLe δ c T) : opNormLe δ c (S - T) := fun M f h => ⟨(a _ _ h).1.sub (b _ _ h).1, fun l y => by
  rw [LinearMap.sub_apply, iteratedDifference_sub_padicComplex]
  exact padicComplex_norm_sub_le_of_le₂ ((a _ _ h).2 l y) ((b _ _ h).2 l y)⟩
theorem opNormLe.smul (a : opNormLe δ c S) (x : ℂ_[p]) : opNormLe δ (‖x‖ * c) (x • S) := fun M _ h => mul_assoc ‖x‖ c M ▸ hasGeometricDifferenceBound_smul x (a _ _ h)
theorem opNormLe.neg (a : opNormLe δ c S) : opNormLe δ c (-S) := by simpa using a.smul (-1)
theorem opNormLe.add (a : opNormLe δ c S) (b : opNormLe δ c T) : opNormLe δ c (S + T) := by simpa using a.sub b.neg
theorem opNormLe_one_one : opNormLe δ 1 (1 : Module.End ℂ_[p] X.F) := fun M f h => by simpa using h
theorem opNormLe.sq (a : opNormLe δ 1 U) (b : opNormLe δ c (U - 1)) (o : 0 ≤ δ) (n : ℕ) : opNormLe δ (c * c) (U ^ n - 1 - (n : ℂ_[p]) • (U - 1)) := by
  induction n with
  | zero => simpa using (b.mul b).sub (b.mul b)
  | succ n i =>
    convert ((a.mul i).mono (one_mul _).le o).add (((b.mul b).smul n).mono (mul_le_of_le_one_left (mul_self_nonneg c) (IsUltrametricDist.norm_natCast_le_one _ n)) o) using 1
    simp only [Nat.cast_smul_eq_nsmul, pow_succ', add_smul, one_smul, mul_sub, sub_mul, mul_smul_comm, smul_sub, mul_one, one_mul]
    abel
theorem opNormLe.un (b : opNormLe δ c (U - 1)) (h : c ≤ 1) (o : 0 ≤ δ) : opNormLe δ 1 U := by simpa using (b.mono h o).add opNormLe_one_one
theorem opNormLe.pw (b : opNormLe δ c (U - 1)) (h : c ≤ 1) (r : ‖(p : ℂ_[p])‖ ≤ c) (o : 0 ≤ δ) (k : ℕ) : opNormLe δ (c ^ (k + 1)) (U ^ p ^ k - 1) := by
  have c0 := (norm_nonneg _).trans r
  induction k with
  | zero => simpa using b
  | succ k i =>
    have := (((i.un (pow_le_one₀ c0 h) o).sq i o p).mono (mul_le_mul_of_nonneg_right (pow_le_of_le_one c0 h k.succ_ne_zero) (pow_nonneg c0 _)) o).add
      ((i.smul p).mono (mul_le_mul_of_nonneg_right r (pow_nonneg c0 _)) o)
    rwa [sub_add_cancel, ← pow_mul, ← pow_succ, ← pow_succ'] at this
theorem opNormLe_leftTranslate_sub_one (x : X.Q) : opNormLe δ δ (anC (x * ·) - 1) := fun M f h => ⟨(h.1.comp (continuous_const_mul x)).sub h.1, fun l y => by
  refine (congrArg (‖· y‖) (iteratedDifference_append l [x] f).symm).trans_le ((h.2 _ y).trans_eq ?_)
  simp only [List.length_append, List.length_singleton]; ring⟩
theorem precomp_mulLeft_mul (x y : X.Q) : anC (x * y * ·) = anC (y * ·) * anC (x * ·) := LinearMap.ext fun f => funext fun _ => congrArg f (mul_assoc _ _ _)
theorem precomp_mulLeft_one : anC ((1 : X.Q) * ·) = 1 := LinearMap.ext fun f => funext fun _ => congrArg f (one_mul _)
theorem precomp_mulLeft_pow (x : X.Q) (n : ℕ) : anC (x ^ n * ·) = anC (x * ·) ^ n := by
  induction n with
  | zero => simpa using precomp_mulLeft_one
  | succ n i => rw [pow_succ', precomp_mulLeft_mul, i, pow_succ]
theorem precomp_action_pow (e : X.E) (n : ℕ) : anC (X.κ (e ^ n)) = anC (X.κ e) ^ n := by
  induction n with
  | zero => rw [pow_zero, map_one]; rfl
  | succ n i => rw [pow_succ', map_mul, pow_succ, ← i]; rfl
theorem opNormLe_translate_action_div_sub_one (hl : PadicCharacterCoordinates) (h : δ ≤ 1) (r : ‖(p : ℂ_[p])‖ ≤ δ) (e : X.E) (q) : opNormLe δ (δ * δ) (anC (X.κ e q / q * ·) - 1) := by
  have o := (norm_nonneg _).trans r
  have u := fun x : X.Q => (opNormLe_leftTranslate_sub_one x).un h o
  obtain ⟨l, a, -, -, -, b⟩ := hl p X.Q X.g X.a X.b X.pro X.sf
  refine b ⟨⟨⟨{x | opNormLe δ (δ * δ) (anC (x * ·) - 1)}, fun {x y} s t => ?_⟩, ?_⟩, fun {x} s => ?_⟩ (isClosed_of_closure_subset fun x m M f w => ?_) (fun x y => ?_) _
    (.inr ⟨fun x => ?_, fun i => X.sm e _ (a i).1 q⟩)
  · show opNormLe _ _ _
    convert (((u y).mul s).mono (one_mul _).le o).add t using 1
    rw [precomp_mulLeft_mul]; noncomm_ring
  · show opNormLe _ _ _
    simpa only [precomp_mulLeft_one, sub_self] using ((opNormLe_leftTranslate_sub_one (δ := δ) (1 : X.Q)).mul (opNormLe_leftTranslate_sub_one 1)).sub ((opNormLe_leftTranslate_sub_one 1).mul (opNormLe_leftTranslate_sub_one 1))
  · show opNormLe _ _ _
    convert (((u x⁻¹).mul s).mono (one_mul _).le o).neg using 1
    rw [mul_sub, ← precomp_mulLeft_mul, mul_inv_cancel, precomp_mulLeft_one]; noncomm_ring
  · refine ⟨(opNormLe_leftTranslate_sub_one x _ _ w).1, fun j y => ?_⟩
    refine closure_minimal (fun z t => (t M f w).2 j y) (isClosed_le (f := fun z => ‖IteratedDifference₂ j ((anC (z * ·) - 1) f) y‖) (continuous_iff_continuousAt.2 fun z =>
      (tendsto_iteratedDifference (fun y => ((w.1.comp (continuous_mul_const y)).sub continuous_const).tendsto z) j y).norm) continuous_const) m
  · show opNormLe _ _ _
    convert (((u (y * x)⁻¹).mul (((opNormLe_leftTranslate_sub_one y).mul (opNormLe_leftTranslate_sub_one x)).sub ((opNormLe_leftTranslate_sub_one x).mul (opNormLe_leftTranslate_sub_one y)))).mono (one_mul _).le o) using 1
    rw [show x * y * x⁻¹ * y⁻¹ = x * y * (y * x)⁻¹ by group, show (anC (y * ·) - 1) * _ - _ = anC (x * y * ·) - anC (y * x * ·) by rw [precomp_mulLeft_mul, precomp_mulLeft_mul]; noncomm_ring,
      mul_sub, ← precomp_mulLeft_mul, ← precomp_mulLeft_mul, mul_inv_cancel, precomp_mulLeft_one]
  · show opNormLe _ _ _
    simpa only [precomp_mulLeft_pow, pow_one, one_add_one_eq_two, pow_two] using (opNormLe_leftTranslate_sub_one x).pw h r o 1
theorem continuous_action_apply₅ (e : X.E) : Continuous (X.κ e) := X.con.2.2.comp (Continuous.prodMk_right e)
theorem an_k (hl : PadicCharacterCoordinates) (h : δ ≤ 1) (r : ‖(p : ℂ_[p])‖ ≤ δ) (e : X.E) : opNormLe δ δ (anC (X.κ e) - 1) := by
  have o := (norm_nonneg _).trans r
  have c : ∀ (x : X.Q) l, iteratedDifferenceLinearMap (x :: l) = (anC (x * ·) - 1) * iteratedDifferenceLinearMap l := fun _ _ => rfl
  have s : ∀ l : List X.Q, opNormLe δ (δ ^ l.length) (iteratedDifferenceLinearMap l) ∧ opNormLe δ (δ * δ ^ l.length) (iteratedDifferenceLinearMap (l.map (X.κ e)) - iteratedDifferenceLinearMap l) := fun l => by
    induction l with
    | nil => exact ⟨(pow_zero δ).symm ▸ opNormLe_one_one, by simpa using (opNormLe_leftTranslate_sub_one (δ := δ) (1 : X.Q)).sub (opNormLe_leftTranslate_sub_one 1)⟩
    | cons x l i =>
      rw [List.length_cons, pow_succ', List.map_cons, c, c]
      refine ⟨(opNormLe_leftTranslate_sub_one x).mul i.1, ?_⟩
      convert ((opNormLe_leftTranslate_sub_one (X.κ e x)).mul i.2).add (((((opNormLe_leftTranslate_sub_one x).un h o).mul (opNormLe_translate_action_div_sub_one hl h r e x)).mul i.1).mono (le_of_eq (by ring)) o) using 1
      rw [mul_sub (anC (x * ·)), ← precomp_mulLeft_mul, div_mul_cancel]; noncomm_ring
  refine fun M f w => ⟨(w.1.comp (continuous_action_apply₅ e)).sub w.1, fun l y => ?_⟩
  have a := w.2 (X.κ e y / y :: l.map (X.κ e)) y
  have b := ((s l).2.neg M f w).2 [] y
  convert padicComplex_norm_sub_le_of_le₂ (M := δ * M * δ ^ l.length) (a.trans_eq (by simp; ring)) (b.trans_eq (by simp; ring)) using 2
  rw [show IteratedDifference₂ l ((anC (X.κ e) - 1) f) = IteratedDifference₂ l (fun q => f (X.κ e q)) - IteratedDifference₂ l f from iteratedDifference_sub_padicComplex l _ _, Pi.sub_apply, iteratedDifference_comp_of_equivariant _ _ (map_mul (X.κ e))]
  simp [IteratedDifference₂, iteratedDifferenceLinearMap]
theorem logarithm_bound_and_tendstoUniformly (hl : PadicCharacterCoordinates) (δ : ℝ) (h : δ < 1) : ∃ δ' < 1, ∃ C, ∀ (e : X.E) M f, HasGeometricDifferenceBound M δ f → HasGeometricDifferenceBound (C * M) δ' (ActionLogarithm e f) ∧ TendstoUniformly
    (fun (k : ℕ) q => ((p : ℂ_[p]) ^ k)⁻¹ * (f (X.κ (e ^ p ^ k) q) - f q)) (ActionLogarithm e f) atTop := by
  have ⟨p0, p1⟩ := padicComplex_p_ne_zero_and_norm_lt_one (p := p)
  have r0 := norm_pos_iff.2 p0
  wlog r : ‖(p : ℂ_[p])‖ ≤ δ generalizing δ
  · obtain ⟨ε, a, C, b⟩ := this _ p1 le_rfl
    exact ⟨ε, a, C, fun e M f w => b e M f (ev_mono w le_rfl (not_le.1 r).le r0.le)⟩
  have o := r0.le.trans r
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one r0 h
  set s := ‖(p : ℂ_[p])‖ with hs
  refine ⟨δ, h, (s ^ n)⁻¹, fun e M f w => ?_⟩
  have a := (an_k hl h.le r e).pw h.le r o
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
  have hF : ∀ k, F k = (((p : ℂ_[p]) ^ k)⁻¹ • (anC (X.κ e) ^ p ^ k - 1)) f := fun k => by rw [← precomp_action_pow]; rfl
  have c : ∀ k, HasGeometricDifferenceBound ((s ^ n)⁻¹ * M) δ (F k) := fun k => by
    convert (b k).smul ((p : ℂ_[p]) ^ k)⁻¹ M f w using 2
    exacts [by rw [norm_inv, norm_pow, inv_mul_cancel_left₀ (by positivity)], hF k]
  have d : ∀ q k, dist (F k q) (F (k + 1) q) ≤ (s⁻¹ * (s ^ n)⁻¹ ^ 2 * M) * s ^ k := fun q k => by
    convert (((((u k).un le_rfl o).sq (b k) o p).smul ((p : ℂ_[p]) ^ (k + 1))⁻¹) M f w).2 [] q using 1
    · rw [dist_comm, dist_eq_norm, hF, hF, smul_sub _ (_ - _), smul_smul, ← pow_mul, ← pow_succ, pow_succ (p : ℂ_[p]), mul_inv, inv_mul_cancel_right₀ p0]; rfl
    · rw [norm_inv, norm_pow, ← hs]; simp only [List.length_nil]; field_simp; ring
  have t : ∀ q, Tendsto (F · q) atTop (nhds (ActionLogarithm e f q)) := fun q => (cauchySeq_of_le_geometric s _ p1 (d q)).tendsto_limUnder
  have v : TendstoUniformly F (ActionLogarithm e f) atTop := Metric.tendstoUniformly_iff.2 fun ε e0 =>
    (((((tendsto_pow_atTop_nhds_zero_of_lt_one r0.le p1).const_mul _).div_const (1 - s)).eventually_lt_const (by simpa using e0)).mono fun k j q =>
      (dist_comm _ _).trans_lt ((dist_le_of_le_geometric_of_tendsto s _ p1 (d q) (t q) k).trans_lt j))
  exact ⟨⟨v.continuous (.of_forall fun k => (c k).1), fun l y => le_of_tendsto' (tendsto_iteratedDifference t l y).norm fun k => (c k).2 l y⟩, v⟩
theorem a1_main (hl : PadicCharacterCoordinates) : A1 := fun p _ X => by
  classical
  refine ⟨logarithm_bound_and_tendstoUniformly hl, fun O c o => ⟨fun f => hasGeometricDifferenceBound_of_polynomial o, fun f e h => ?_⟩⟩
  have t : ∀ c f, IsKilledByAugmentationPower O c f → Continuous (ActionLogarithm e f) ∧ ∀ q, Tendsto (fun k : ℕ => ((p : ℂ_[p]) ^ k)⁻¹ * (f (X.κ (e ^ p ^ k) q) - f q)) atTop (nhds (ActionLogarithm e f q)) := fun c f h =>
    let ⟨_, δ, a, b⟩ := hasGeometricDifferenceBound_of_polynomial o h; let ⟨_, _, _, d⟩ := logarithm_bound_and_tendstoUniformly hl δ a; ⟨(d e _ f b).1.1, (d e _ f b).2.tendsto_at⟩
  have s : ∀ x ∈ O, ∀ᶠ k : ℕ in atTop, X.κ (e ^ p ^ k) x ∈ O := fun x m => by
    have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one padicComplex_p_ne_zero_and_norm_lt_one.2).mul ((t 1 ((O : Set X.Q).indicator 1) ⟨IsClopen.continuous_indicator ⟨O.isClosed_of_isOpen o, o⟩ continuous_one,
      fun l u v => funext fun y => by
        obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 u
        simp [IteratedDifference₂, Set.indicator, O.mul_mem_cancel_left (v a (by simp))]⟩).2 x)
    exact (this.eventually_ne (b₂ := -1) (by simp)).mono fun k j => not_not.1 fun n => j (by simpa [padicComplex_p_ne_zero_and_norm_lt_one.1, m] using n)
  refine ⟨(t c f h).1, fun l u v => funext fun y => tendsto_nhds_unique (tendsto_iteratedDifference (t c f h).2 l y) (tendsto_const_nhds.congr' ?_)⟩
  filter_upwards [(eventually_all_finite l.finite_toSet).2 fun x m => s x (v x m)] with k j
  refine Eq.trans ?_ (iteratedDifference_addMonoidHom_comp (AddMonoidHom.mulLeft ((p : ℂ_[p]) ^ k)⁻¹) ((fun q => f (X.κ (e ^ p ^ k) q)) - f) l y).symm
  rw [iteratedDifference_sub_padicComplex,
    Pi.sub_apply, iteratedDifference_comp_of_equivariant _ _ (map_mul (X.κ _)), h.2 l u v, h.2 _ (by simpa using u) (by simpa using j)]
  simp
end ProPGrothendieck.SurfaceGroupOuterActions.A
