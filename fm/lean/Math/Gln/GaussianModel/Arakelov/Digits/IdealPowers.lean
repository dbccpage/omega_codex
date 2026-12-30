import Gln.GaussianModel.Arakelov.Digits.AdmissibleFrames

set_option backward.isDefEq.respectTransparency false
attribute [local instance high] Pi.smul' Pi.module'
noncomputable section
namespace Arakelov.Digit
open Finset Filter RamanujanBound RamanujanBound.Variety MvPolynomial Standard
variable {k I σ τ ι A : Type} [CommRing k] [Fintype σ] [Fintype τ] [Fintype ι] [DecidableEq ι] {d : ℕ} {u : I → ℕ} {X : Variety k} {b : σ → ι}

@[elab_as_elim] theorem homog_induction {g} {C : MvPolynomial σ k → Prop} {p} (h : p ∈ homog k b g) (zero : C 0)
    (term : ∀ m c, Finsupp.weight (fun s => Pi.single (b s) 1) m = g → C (monomial m c)) (add : ∀ p q, C p → C q → C (p + q)) : C p :=
  p.as_sum ▸ sum_induction _ C add zero fun _ z => term _ _ (h (mem_support_iff.1 z))

theorem aeval_mem (φ : (ι → ℤ) →+ X.G) {y : σ → X.A} (mem : ∀ j, y j ∈ X.deg (φ (Pi.single (b j) 1))) {g p} (h : p ∈ homog k b g) : aeval y p ∈ X.deg (φ g) := by
  refine homog_induction h (by simp) (fun m c e => ?_) fun _ _ a b => by simpa using add_mem a b
  rw [aeval_monomial, ← Algebra.smul_def, ← e, Finsupp.weight_apply, Finsupp.sum, map_sum]
  simp only [map_nsmul]
  exact Submodule.smul_mem _ _ (SetLike.prod_pow_mem_graded X.deg _ _ _ fun j _ => mem j)

theorem homog_add {g g' : ι → ℤ} (p : 0 ≤ g) (q : 0 ≤ g') : homog k b (g + g') ≤ homog k b g * homog k b g' := fun f h => by
  refine homog_induction h (zero_mem _) (fun m c e => ?_) fun _ _ => add_mem
  have w (m : σ →₀ ℕ) (a) : Finsupp.weight (fun s => (Pi.single (b s) 1 : ι → ℤ)) m a = ∑ j with b j = a, m j := by
    simp [Finsupp.weight_eq_sum, Pi.single_apply, sum_filter, eq_comm]
  choose n le eq using fun a => (m.filter (b · = a)).exists_le_degree_eq (g a).toNat (Int.toNat_le.2 ((le_add_of_nonneg_right (q a)).trans_eq
    ((congrFun e a).symm.trans (by simp [w, Finsupp.degree_eq_sum, sum_filter, Finsupp.filter_apply]))))
  let m' := Finsupp.equivFunOnFinite.symm fun j => n (b j) j
  have e' : Finsupp.weight (fun s => Pi.single (b s) 1) m' = g := funext fun a => by
    rw [w, ← Int.toNat_of_nonneg (p a), ← eq, Finsupp.degree_eq_sum, sum_filter]
    exact congrArg _ (sum_congr rfl fun j _ => by have := le a j; by_cases c : b j = a <;> simp_all [m'])
  obtain ⟨r, s⟩ := exists_add_of_le (show m' ≤ m from fun j => by simpa [m'] using le (b j) j)
  rw [s, map_add, e'] at e
  rw [s, ← mul_one c, ← monomial_mul_monomial]
  exact Submodule.mul_mem_mul (isWeightedHomogeneous_monomial _ _ _ e') (isWeightedHomogeneous_monomial _ _ _ (add_left_cancel e))

variable (b u) in
def Comes (ρ : MvPolynomial σ k → A) (g : I → ι → ℤ) (f : I → A) : Prop := ∃ p, Digits u p ∧ ∀ i, p i ∈ homog k b (g i) ∧ ρ (p i) = f i

theorem eventually_comes [IsNoetherianRing k] [CommRing A] [LinearOrder τ] (ρ : MvPolynomial σ k →+* A) (S : Finset ι) {s : τ → _} {d : τ → ι → ℤ}
    (mem : ∀ j, s j ∈ homog k b (d j)) (pos : ∀ j, 0 ≤ d j)
    (rad : ∏ a ∈ S, Ideal.span (MvPolynomial.X '' (b ⁻¹' {a})) ≤ (Ideal.span (.range s) ⊔ .span {y | (∃ g, y ∈ homog k b g) ∧ ρ y = 0}).radical) :
    ∀ᶠ m : ℕ in atTop, ∀ (I : Type) (u : I → ℕ) (n : τ → I → ℕ) (g : I → ι → ℤ) (c : I → Finset τ → A), (∀ j, Short u (n j)) → (∀ i, ∀ a ∈ S, m ≤ g i a) →
      (∀ T, Comes u b ρ (fun i => g i + ∑ j ∈ T, n j i • d j) (c · T)) → (∀ i, Koszul.d (fun j => ρ (s j) ^ n j i) (c i) = 0) → ∃ x : I → Finset τ → A,
        (∀ T, Comes u b ρ (fun i => g i + ∑ j ∈ T, n j i • d j) (x · T)) ∧ ∀ i, Koszul.d (fun j => ρ (s j) ^ n j i) (x i) = c i := by
  let := ρ.toModule
  obtain ⟨Y, sub, span⟩ := (Submodule.fg_span_iff_fg_span_finset_subset {y | (∃ g, y ∈ homog k b g) ∧ ρ y = 0}).1 (IsNoetherian.noetherian (R := MvPolynomial σ k) _)
  refine (eventually_exact (fun _ : Unit => (1 : A)) 0 S mem pos (y := ((↑) : Y → _)) (fun y => ⟨(sub y.2).1, mul_eq_zero_of_left (sub y.2).2⟩)
    (by rwa [Set.Sum.elim_range, Ideal.span_union, Subtype.range_coe_subtype, setOfPred_mem, show Ideal.span (Y : Set (MvPolynomial σ k)) = _ from span.symm])).mono fun m exact I u n g c short big h z => ?_
  have iff (g f) : f ∈ spanned k b u (fun _ : Unit => (1 : A)) 0 g ↔ Comes u b ρ g f := by
    have e (p : I → Unit → _) (i) : combine (k := k) (σ := σ) (fun _ => (1 : A)) p i = ρ (p i ()) := (Fintype.sum_unique fun j => ρ (p i j) * 1).trans (mul_one _)
    exact ⟨fun ⟨p, h, q⟩ => ⟨_, (h.1 ()).1, fun i => ⟨by simpa using (h.1 ()).2 i, q ▸ (e p i).symm⟩⟩,
      fun ⟨p, h, q⟩ => ⟨fun i _ => p i, ⟨fun _ => ⟨h, fun i => by simpa using (q i).1⟩, by simp⟩, funext fun i => (e (fun i _ => p i) i).trans (q i).2⟩⟩
  have deg (T : Finset τ) : (g + ∑ j ∈ T, fun i => n j i • d j) = fun i => g i + ∑ j ∈ T, n j i • d j := by rw [sum_fn]; rfl
  have eq (x : Finset τ → I → A) (T i) : Koszul.d (fun j i => s j ^ n j i) x T i = Koszul.d (fun j => ρ (s j) ^ n j i) (x · i) T := by
    simp only [Koszul.d_apply, Finset.sum_apply, ← map_pow]; rfl
  obtain ⟨x, p, q⟩ := exact I u n g short big (fun T i => c i T) (fun T => deg T ▸ (iff ..).2 (h T)) (by simp) (funext₂ fun T i => (eq ..).trans (congrFun (z i) T))
  exact ⟨fun i T => x T i, fun T => deg T ▸ (iff ..).1 (p T), fun i => funext fun T => (eq ..).symm.trans (congrFun₂ q T i)⟩

variable [e : Standard X]

theorem Standard.rad {s : τ → X.Form} (h : X.NoZero s) {p : τ → _} (eq : ∀ j, e.reduce (p j) = (s j).val) : ∏ a, Ideal.span (MvPolynomial.X '' (e.block ⁻¹' {a})) ≤
    (Ideal.span (.range p) ⊔ .span {y | (∃ g, y ∈ homog k e.block g) ∧ e.reduce y = 0}).radical := by
  refine (Ideal.map_le_iff_le_comap.1 (e.irr_eq.ge.trans h)).trans ((Ideal.comap_radical ..).trans_le (Ideal.radical_mono ?_))
  simp only [← eq]
  rw [Set.range_comp' e.reduce, ← Ideal.map_span, Ideal.comap_map_of_surjective _ onto]
  refine sup_le_sup_left (fun y z => ?_) _
  rw [← (spaces k e.block).O.sum_proj y]
  exact sum_mem fun g _ => Ideal.subset_span ⟨⟨g, (spaces k e.block).O.proj_mem g y⟩,
    ((spaces k e.block).O.proj_comm X.O e.reduce e.degree.symm.injective (fun _ _ => reduce_mem) g y).symm.trans ((congrArg _ z).trans (map_zero _))⟩

theorem Standard.comes_iff {g : I → X.G} {f} : Comes u e.block e.reduce (e.degree <| g ·) f ↔ Digits u f ∧ ∀ i, f i ∈ X.deg (g i) := by
  refine ⟨fun ⟨p, h, q⟩ => ⟨(h.map e.reduce).congr (q · |>.2), fun i => mem_deg.2 ⟨_, q i⟩⟩, fun ⟨h, m⟩ => ?_⟩
  obtain ⟨p, h, q⟩ := h.lift (φ := e.reduce.toRingHom) onto
  have : Algebra.FiniteType k (spaces k e.block).A := inferInstanceAs (Algebra.FiniteType k (MvPolynomial e.σ k))
  refine ⟨_, h.proj (X := spaces k e.block) (e.degree <| g ·), fun i => ⟨(spaces k e.block).O.proj_mem .., ?_⟩⟩
  exact ((spaces k e.block).O.proj_comm X.O e.reduce e.degree.symm.injective (fun _ _ => reduce_mem) ..).symm.trans ((congrArg _ (q i)).trans (X.O.proj_of_mem (by simpa using m i)))

theorem exists_koszul [IsNoetherianRing k] [LinearOrder σ] {s : σ → X.Form} (h : X.NoZero s)
    (pos : ∀ j, 0 ≤ e.degree (s j).deg) : ∃ m : ℕ, ∀ (I : Type) (u : I → ℕ) (g : I → X.G) (n : σ → I → ℕ) (c : I → Finset σ → X.A),
      (∀ i a, m ≤ e.degree (g i) a) → (∀ j, Short u (n j)) → (∀ T, Digits u (c · T) ∧ ∀ i, c i T ∈ X.deg (g i + ∑ j ∈ T, n j i • (s j).deg)) →
      (∀ i, Koszul.d (fun j => (s j).val ^ n j i) (c i) = 0) → ∃ b : I → Finset σ → X.A,
        (∀ T, Digits u (b · T) ∧ ∀ i, b i T ∈ X.deg (g i + ∑ j ∈ T, n j i • (s j).deg)) ∧ ∀ i, Koszul.d (fun j => (s j).val ^ n j i) (b i) = c i := by
  choose p mem eq using fun j => mem_deg.1 (s j).mem
  refine (eventually_comes e.reduce.toRingHom univ mem pos (rad h eq)).exists.imp fun m H I u g n c big short => ?_
  simpa [← comes_iff, eq] using H I u n (e.degree <| g ·) c short fun i a _ => big i a

variable (X) in
class IsFlatProjectiveOverPID : Prop where
  [domain : IsDomain k]
  [principal : IsPrincipalIdealRing k]
  ground : IsField k ∨ NumberField (FractionRing k)
  [projective : X.Projective]
  [flat : Module.IsTorsionFree k X.A]

instance [b : Base X d] : IsFlatProjectiveOverPID X := {b with}

variable [base : IsFlatProjectiveOverPID X]
attribute [local instance] IsFlatProjectiveOverPID.projective IsFlatProjectiveOverPID.flat

variable (X τ) in
abbrev blocks : e.σ ⊕ τ → e.ι ⊕ Unit := Sum.map e.block fun _ => ()

def rees (y : τ → X.A) : MvPolynomial (e.σ ⊕ τ) k →ₐ[k] X.A := aeval (Sum.elim (e.reduce ∘ .X) y)

def both (g : X.G) (t : ℤ) : e.ι ⊕ Unit → ℤ := Sum.elim (e.degree g) fun _ => t

variable {y : τ → X.A} {w g : X.G}

@[simp] theorem rees_left (p) : rees y (rename .inl p) = e.reduce p := by rw [rees, aeval_rename, Sum.elim_comp_inl, ← aeval_unique]
@[simp] theorem rees_right (p) : rees y (rename .inr p) = aeval y p := aeval_rename ..

theorem left_mem {p} (h : p ∈ homog k e.block (e.degree g)) : rename .inl p ∈ homog k (blocks τ X) (both g 0) := by
  refine homog_induction h (by simp) (fun m c q => ?_) fun _ _ a b => by rw [map_add]; exact add_mem a b
  rw [rename_monomial]
  refine isWeightedHomogeneous_monomial _ _ _ ((Finsupp.linearCombination_mapDomain ..).trans ?_)
  ext (a | a) <;> simp [both, ← q, Finsupp.weight_apply, Finsupp.linearCombination_apply, Finsupp.sum, Pi.single_apply]

theorem right_mem (m : τ →₀ ℕ) : rename .inr (monomial m (1 : k)) ∈ homog k (blocks τ X) (both 0 m.degree) := by
  rw [rename_monomial]
  refine isWeightedHomogeneous_monomial _ _ _ ((Finsupp.linearCombination_mapDomain ..).trans ?_)
  ext (a | a) <;> simp [both, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.degree_apply]

theorem both_add (g g' : X.G) (t t') : both g t + both g' t' = both (g + g') (t + t') := by ext (a | a) <;> simp [both]

omit e in
theorem word_mem (mem : ∀ j, y j ∈ X.deg w) (m : τ →₀ ℕ) : aeval y (monomial m (1 : k)) ∈ X.deg (m.degree • w) := by
  simpa [aeval_monomial, Finsupp.degree_eq_sum, sum_smul] using SetLike.prod_pow_mem_graded X.deg _ _ m (F := univ) fun j _ => mem j

omit e in
theorem proj_word (mem : ∀ j, y j ∈ X.deg w) (g) (a : X.A) (m : τ →₀ ℕ) :
    X.O.proj (g + m.degree • w) (a * aeval y (monomial m (1 : k))) = X.O.proj g a * aeval y (monomial m (1 : k)) := by
  simpa using X.O.proj_smul_right (word_mem mem m) (g + m.degree • w) a

theorem exists_rees (mem : ∀ j, y j ∈ X.deg w) {t : ℕ} {f} (deg : f ∈ X.deg (g + t • w)) (pow : f ∈ Ideal.span (.range y) ^ t) :
    ∃ p ∈ homog k (blocks τ X) (both g t), rees y p = f := by
  obtain ⟨p, hp, q⟩ := (Ideal.mem_span_pow_iff_exists_isHomogeneous ..).1 pow
  rw [← X.O.proj_of_mem deg, ← q, p.as_sum, map_sum, map_sum]
  refine ((homog k (blocks τ X) (both g t)).map (rees y).toLinearMap).sum_mem fun m z => ?_
  obtain ⟨c, hc, q⟩ := mem_deg.1 (X.O.proj_mem g (p.coeff m))
  rw [← show m.degree = t by simpa [Finsupp.degree_eq_weight_one] using! hp (mem_support_iff.1 z)]
  exact ⟨_, homog_mul (left_mem hc) (right_mem m) (by simp [both_add]), by simpa [q, aeval_monomial, eval_monomial] using (proj_word mem g (p.coeff m) m).symm⟩

omit [Fintype σ] [Fintype τ] in
theorem exists_word {m : σ ⊕ τ →₀ ℕ} {t : ℕ} (h : t ≤ (m.comapDomain Sum.inr Sum.inr_injective.injOn).degree) :
    ∃ (a : σ ⊕ τ →₀ ℕ) (n : τ →₀ ℕ), n.degree = t ∧ m = a + n.mapDomain Sum.inr := by
  obtain ⟨n, l, e⟩ := Finsupp.exists_le_degree_eq _ _ h
  suffices n.mapDomain Sum.inr ≤ m from (le_iff_exists_add'.1 this).imp fun _ q => ⟨n, e, q⟩
  rintro (j | j)
  · simp [Finsupp.mapDomain_of_notMem_range]
  · simpa [Finsupp.mapDomain_apply_of_injective, Sum.inr_injective] using l j

def order : (e.σ ⊕ τ →₀ ℕ) →+ ℕ := Finsupp.degree.comp (Finsupp.comapDomain.addMonoidHom Sum.inr_injective)

theorem order_eq {m : e.σ ⊕ τ →₀ ℕ} {t : ℕ} (h : Finsupp.weight (fun s => Pi.single (blocks τ X s) 1) m = both g t) : order m = t := by
  simpa [order, Finsupp.degree_eq_sum, Finsupp.weight_eq_sum, both, ← Nat.cast_inj (R := ℤ)] using congrFun h (.inr ())

theorem comes_term (mem : ∀ j, y j ∈ X.deg w) (g : I → X.G) {t : I → ℕ} {m : I → e.σ ⊕ τ →₀ ℕ} {c} (hm : Short u (m · |>.degree)) (hc : Digits u c) (l : ∀ i, t i ≤ order (m i)) :
    Comes u (blocks τ X) (rees y) (fun i => both (g i) (t i)) fun i => X.O.proj (g i + t i • w) (rees y (monomial (m i) (c i))) := by
  choose a n total sum using fun i => exists_word (m := m i) (l i)
  obtain ⟨p, hp, lift⟩ := (comes_iff (g := g)).2 ⟨((Digits.monomial (m := a) (hm.mono (by simp [sum])) hc).map (rees y)).proj g, fun i => X.O.proj_mem (g i) _⟩
  refine ⟨fun i => rename Sum.inl (p i) * rename Sum.inr (monomial (n i) 1), (hp.map _).mul ((Digits.monomial (hm.mono (by simp [sum])) (.const 1)).map _),
    fun i => ⟨homog_mul (left_mem (lift i).1) (right_mem _) (by simp [both_add, total]), ?_⟩⟩
  rw [map_mul, rees_left, rees_right, (lift _).2, ← proj_word mem, total, ← rees_right, ← map_mul, rename_monomial, monomial_mul_monomial, ← sum, mul_one]

theorem comes_rees (mem : ∀ j, y j ∈ X.deg w) {g : I → X.G} {t : I → ℕ} {f} (hg : ShortDeg u g) (ht : Short u t) (h : Digits u f)
    (deg : ∀ i, f i ∈ X.deg (g i + t i • w)) (pow : ∀ i, f i ∈ Ideal.span (.range y) ^ t i) : Comes u (blocks τ X) (rees y) (fun i => both (g i) (t i)) f := by
  have := base.domain; have := base.principal
  choose p hp eq using fun i => exists_rees mem (deg i) (pow i)
  obtain ⟨q, hq, spec⟩ := exists_high base.ground (ρ := rees y) (onto.forall.2 fun p => ⟨_, rees_left p⟩) order (f := p) ht
    (((short_size hg).add ht).mono fun i => Finset.sup_le fun m z => (degree_le (hp i (mem_support_iff.1 z))).trans (by simp [both, size]))
    (fun i m z => (order_eq (hp i (mem_support_iff.1 z))).ge) (h.congr (eq · |>.symm))
  obtain ⟨c, hc, term⟩ := comes_term mem (g ·.1) hq.degree ((hq.comp Sigma.fst).coeff (·.2.1)) fun v => (spec v.1).1 v.2.2
  refine ⟨fun i => ∑ m, c ⟨i, m⟩, .univ_sum hc (by simpa using hq.support), fun i => ⟨sum_mem fun m _ => (term ⟨i, m⟩).1, ?_⟩⟩
  rw [← X.O.proj_of_mem (deg i), ← (spec i).2.trans (eq i), congrArg (rees y) ((q i).as_sum.trans (sum_coe_sort ..).symm), map_sum, map_sum, map_sum]
  exact sum_congr rfl fun m _ => (term ⟨i, m⟩).2

theorem rees_mem (mem : ∀ j, y j ∈ X.deg w) {t : ℕ} {p} (h : p ∈ homog k (blocks τ X) (both g t)) : rees y p ∈ X.deg (g + t • w) ∧ rees y p ∈ Ideal.span (.range y) ^ t := by
  constructor
  · convert! aeval_mem (X := X) (.mk' (fun a => e.degree.symm (a ∘ .inl) + a (.inr ()) • w) fun a b => by simp [Pi.add_comp]; module) ?_ h
    · simp [both]
    rintro (j | j)
    · simpa [show (Pi.single (.inl (e.block j)) 1 : e.ι ⊕ Unit → ℤ) ∘ .inl = Pi.single (e.block j) 1 by ext; simp [Pi.single_apply]] using reduce_mem (X := X) (isWeightedHomogeneous_X k _ j)
    · simpa [Function.comp_def, ← Pi.zero_def] using mem j
  refine homog_induction h (by simp) (fun m c q => ?_) fun _ _ a b => by rw [map_add]; exact add_mem a b
  obtain rfl : ∑ j, m (.inr j) = t := by simpa [Finsupp.weight_eq_sum, both, ← Nat.cast_inj (R := ℤ)] using congrFun q (.inr ())
  rw [rees, aeval_monomial, Finsupp.prod_pow, Fintype.prod_sum_type, ← prod_pow_eq_pow_sum, ← mul_assoc]
  exact Ideal.mul_mem_left _ _ (Ideal.prod_mem_prod fun j _ => Ideal.pow_mem_pow (Ideal.subset_span (by simp)) _)

theorem eventually_generators [X.Projective] (J : Ideal X.A) [hJ : X.Homog J] : ∀ᶠ m : ℕ in atTop, ∀ w, (∀ a, m ≤ e.degree w a) → ∃ (r : ℕ) (y : Fin r → X.A),
    (∀ j, y j ∈ X.deg w ∧ y j ∈ J) ∧ ∀ (t : ℕ) g, 0 ≤ e.degree g → ∀ f ∈ X.deg (g + t • w), f ∈ J ^ t → f ∈ Ideal.span (.range y) ^ t := by
  obtain ⟨S, sub, span⟩ := (Submodule.fg_span_iff_fg_span_finset_subset {f | f ∈ J ∧ ∃ g, f ∈ X.deg g}).1 (IsNoetherian.noetherian (R := X.A) _)
  choose mem d hd using fun f : S => sub f.2
  refine (eventually_all.2 fun f => eventually_all.2 fun a => tendsto_natCast_atTop_atTop.eventually_ge_atTop (e.degree (d f) a)).mono fun m big w l => ?_
  obtain ⟨Y, sub, span'⟩ := (Submodule.fg_span_iff_fg_span_finset_subset {f | f ∈ X.deg w ∧ f ∈ J}).1 (IsNoetherian.noetherian (R := X.A) _)
  obtain ⟨r, y, -, range⟩ := Y.finite_toSet.fin_param
  refine ⟨r, y, fun j => sub (range.le ⟨j, rfl⟩), fun t g pos f deg pow => ?_⟩
  rw [range, Ideal.span, ← span', ← X.O.proj_of_mem deg]
  refine (Ideal.mul_le_inf (I := .span (X.deg g)) ?_).2
  clear deg
  induction t generalizing g f with
  | zero => simpa using Ideal.subset_span (X.O.proj_mem g f)
  | succ t ih =>
    obtain ⟨c, hc, rfl⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum (J ^ t) ((↑) : S → X.A) f).1
      (Ideal.mul_mono_right (X.O.le_of_homog fun g f a b => by simpa using span.le (Submodule.subset_span ⟨b, g, a⟩)) pow)
    rw [Finsupp.sum, map_sum]
    refine sum_mem fun s _ => ?_
    have pos' : 0 ≤ e.degree (w - d s) := fun a => by simpa using (big s a).trans (l a)
    rw [X.O.proj_smul_right (hd s), show g + (t + 1) • w - d s = g + (w - d s) + t • w by module, pow_succ', ← mul_assoc]
    refine Submodule.mul_induction_on (ih _ (map_add e.degree .. ▸ add_nonneg pos pos') _ (hc s)) (fun a p b q => ?_) fun _ _ a b => by rw [add_smul]; exact add_mem a b
    rw [smul_eq_mul, mul_right_comm a]
    refine Ideal.mul_mem_mul (Submodule.mem_comap (f := LinearMap.mulRight X.A s.1) |>.1 (Ideal.span_le.2 (fun a m => ?_) p)) q
    obtain ⟨p, hp, rfl⟩ := mem_deg.1 m
    rw [map_add] at hp
    refine Submodule.mul_induction_on (homog_add pos pos' hp) (fun a p b q => ?_) fun _ _ a b => by rw [map_add]; exact add_mem a b
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulRight_apply, map_mul, mul_assoc]
    exact Ideal.mul_mem_mul (Ideal.subset_span (mem_deg.2 ⟨a, p, rfl⟩)) (Ideal.subset_span ⟨X.mul_mem (mem_deg.2 ⟨b, q, rfl⟩) (hd s), J.mul_mem_left _ (mem s)⟩)

variable (u) in
def InPower (J : Ideal X.A) (g : I → X.G) (t : I → ℕ) (f : I → X.A) : Prop := Digits u f ∧ ∀ i, f i ∈ X.deg (g i) ∧ f i ∈ J ^ t i

include base

theorem eventually_rees (J : Ideal X.A) [X.Homog J] : ∀ᶠ m : ℕ in atTop, ∀ w, (∀ a, m ≤ e.degree w a) → ∃ (r : ℕ) (y : Fin r → X.A), (∀ j, y j ∈ X.deg w ∧ y j ∈ J) ∧
    ∀ {I : Type} {u t : I → ℕ} {g : I → X.G}, ShortDeg u g → Short u t → (∀ i, 0 ≤ e.degree (g i - t i • w)) →
      InPower u J g t = Comes u (blocks (Fin r) X) (rees y) fun i => both (g i - t i • w) (t i) :=
  (eventually_generators J).mono fun _ h w l => have ⟨r, y, mem, gen⟩ := h w l; ⟨r, y, mem, fun hg ht pos => funext fun f => propext
    ⟨fun h => comes_rees (mem · |>.1) (hg.sub (.smul ht w)) ht h.1 (by simp [h.2]) fun i => gen _ _ (pos i) _ (by simp [h.2]) (h.2 i).2,
    fun ⟨p, h, q⟩ => ⟨(h.map _).congr (q · |>.2), fun i => (q i).2 ▸ (rees_mem (mem · |>.1) (q i).1).imp (by simp)
      (Ideal.pow_right_mono (Ideal.span_le.2 (Set.range_subset_iff.2 (mem · |>.2))) _ ·)⟩⟩⟩

theorem exists_koszul_power [LinearOrder σ] (J : Ideal X.A) [X.Homog J] {s : σ → X.Form} (h : X.NoZero s) (pos : ∀ j, 0 ≤ Standard.degree (s j).deg) :
    ∃ m : ℕ, ∀ (I : Type) (u t : I → ℕ) (g : I → X.G) (n : σ → I → ℕ) (c : I → Finset σ → X.A),
      let P (c : I → Finset σ → X.A) := ∀ T, Digits u (c · T) ∧ ∀ i, c i T ∈ X.deg (g i + ∑ j ∈ T, n j i • (s j).deg) ∧ c i T ∈ J ^ t i
      ShortDeg u g → Short u t → (∀ i a, m * (t i + 1) ≤ Standard.degree (g i) a) → (∀ j, Short u (n j)) → P c →
      (∀ i, Koszul.d (fun j => (s j).val ^ n j i) (c i) = 0) → ∃ b, P b ∧ ∀ i, Koszul.d (fun j => (s j).val ^ n j i) (b i) = c i := by
  have := base.principal
  obtain ⟨m, H⟩ := (eventually_rees J).exists
  obtain ⟨r, y, -, iff⟩ := H (e.degree.symm m) (by simp)
  choose p mem eq using fun j => mem_deg.1 (s j).mem
  obtain ⟨m', H⟩ := (eventually_comes (rees y).toRingHom (univ.map .inl) (fun j => left_mem (mem j)) (fun j => Sum.rec (pos j) fun _ => le_rfl) (by
    refine le_trans ?_ ((Ideal.map_mono (f := rename (R := k) Sum.inl) (rad h eq)).trans ((Ideal.map_radical_le _).trans (Ideal.radical_mono ?_)))
    · rw [← Ideal.mapHom_apply, map_prod, prod_map]
      exact (prod_congr rfl fun a _ => .trans (congrArg _ (by ext; simp)) (Ideal.map_span ..).symm).le
    · rw [Ideal.map_sup, Ideal.map_span, Ideal.map_span, ← Set.range_comp']
      refine sup_le_sup_left (Ideal.span_mono ?_) _
      rintro _ ⟨q, ⟨⟨g, m⟩, z⟩, rfl⟩
      exact ⟨⟨_, left_mem (g := e.degree.symm g) (by simpa using m)⟩, by simpa⟩)).exists
  refine ⟨m + m', fun I u t g n c hg ht big short hc z => ?_⟩
  have low (i a) : m' ≤ e.degree (g i - t i • e.degree.symm m) a := by have := big i a; simp at this ⊢; nlinarith
  have key (T : Finset σ) : InPower u J (fun i => g i + ∑ j ∈ T, n j i • (s j).deg) t =
      Comes u (blocks _ X) (rees y) fun i => both (g i - t i • e.degree.symm m) (t i) + ∑ j ∈ T, n j i • both (s j).deg 0 := by
    rw [iff (hg.add (by simpa [sum_fn] using sum_induction (s := T) _ (ShortDeg u) (fun _ _ => .add) (.const 0) fun j _ => ShortDeg.smul (short j) (s j).deg)) ht fun i => by
      rw [add_sub_right_comm, map_add, map_sum]; exact add_nonneg (fun a => le_trans (by simp) (low i a)) (sum_nonneg fun j _ => map_nsmul e.degree .. ▸ nsmul_nonneg (pos j) _)]
    congr; ext i (a | a) <;> simp [both]; ring
  obtain ⟨x, p, q⟩ := H I u n (fun i => both (g i - t i • e.degree.symm m) (t i)) c short (fun i => forall_mem_map.2 fun a _ => low i a)
    (fun T => congrFun (key T) _ |>.mp (hc T)) (by simpa [eq])
  exact ⟨x, fun T => congrFun (key T) _ |>.mpr (p T), by simpa [eq] using q⟩

theorem eventually_blowUp (J : Ideal X.A) [X.Homog J] : ∀ᶠ m : ℕ in atTop, ∀ w, (∀ a, m ≤ e.degree w a) → ∃ (r t₀ : ℕ) (y : Fin r → X.A), (∀ j, y j ∈ X.deg w ∧ y j ∈ J) ∧
    ∀ (I : Type) (u t n : I → ℕ) (g : I → X.G) (c : I → Finset (Fin r) → X.A),
      let P (c : I → Finset (Fin r) → X.A) := ∀ T, InPower u J (fun i => g i + (t i + #T * n i) • w) (fun i => t i + #T * n i) (c · T)
      ShortDeg u g → Short u t → Short u n → (∀ i, t₀ ≤ t i ∧ 0 ≤ e.degree (g i)) → P c → (∀ i, Koszul.d (y · ^ n i) (c i) = 0) →
        ∃ b, P b ∧ ∀ i, Koszul.d (y · ^ n i) (b i) = c i := by
  have := base.principal
  refine (eventually_rees J).mono fun m H w l => ?_
  obtain ⟨r, y, mem, iff⟩ := H w l
  obtain ⟨t₀, H⟩ := (eventually_comes (b := blocks (Fin r) X) (s := fun j => .X (.inr j)) (d := fun _ : Fin r => Pi.single (.inr ()) 1) (rees y).toRingHom {.inr ()}
    (fun j => isWeightedHomogeneous_X k _ (Sum.inr j)) (by simp)
    (le_trans (le_sup_of_le_left (by rw [prod_singleton]; exact Ideal.span_mono (by simp [Set.subset_def]))) Ideal.le_radical)).exists
  refine ⟨r, t₀, y, mem, fun I u t n g c hg ht hn big hc z => ?_⟩
  have key (T : Finset (Fin r)) : InPower u J (fun i => g i + (t i + #T * n i) • w) (fun i => t i + #T * n i) =
      Comes u (blocks _ X) (rees y) fun i => both (g i) (t i) + ∑ _j ∈ T, n i • Pi.single (.inr ()) 1 := by
    rw [iff (hg.add (.smul (ht.add (hn.mul _)) w)) (ht.add (hn.mul _)) (by simp [big])]
    congr; ext i (a | a) <;> simp [both]
  obtain ⟨x, p, q⟩ := H I u (fun _ => n) (fun i => both (g i) (t i)) c (fun _ => hn) (by simp [both, big]) (fun T => congrFun (key T) _ |>.mp (hc T)) (by simpa [rees])
  exact ⟨x, fun T => congrFun (key T) _ |>.mpr (p T), by simpa [rees] using q⟩

end Arakelov.Digit
