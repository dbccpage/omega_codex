import Gln.GaussianModel.Cohomology.GenericFibre.RationalFunctionField.Substitution

noncomputable section
namespace GaussianCohomology.Extend
open GaussianFoundations.Laurent Set Function TensorProduct Module

variable {k K R R' : Type} [Field k] [Field K] [Algebra k K] [OpField R] [OpField R']

theorem dense_of_generates {I : Type} {x : I → R'} (gen : Generates x) (i : R →ₒ R') (S : Subring R') [IsInvariantSubring GaussianFoundations.Laurent.Sym S]
    (m : ∀ a, x a ∈ S) (c : ∀ r, i r ∈ S) (reg : ∀ x ∈ S, ∀ ε > 0, ∃ y ∈ S, y * x * y = y ∧ ‖x - x * y * x‖ < ε)
    (sw : ∀ g : GaussianFoundations.Laurent.Sym, ∀ x ∈ S, ∃ C : Set R, C.Countable ∧ ∀ θ, (∀ r ∈ C, θ * r = g • r * θ) → i θ * x = g • x * i θ) : Dense (S : Set R') := by
  have ap {a b : S} (h : a ⫫ b) : a.1 ⫫ b.1 := ((h.of (y := a.1) fun _ => congrArg Subtype.val).symm.of fun _ => congrArg Subtype.val).symm
  let P : PreField S := {
    rank x := ‖x.1‖
    one := norm_one
    add_le a b := norm_add_le a.1 b.1
    mul_le_left a b := rank_mul_le_left a.1 b.1
    mul_le_right a b := rank_mul_le_right a.1 b.1
    add a b c d := rank_add congr($a.1) congr($b.1) congr($c.1) congr($d.1)
    regular x ε p := let ⟨y, m, e, l⟩ := reg x x.2 ε p; ⟨⟨y, m⟩, Subtype.ext e, l⟩
    lies x := (OpField.lies x.1).of fun _ e => Subtype.ext e
    commute h := Subtype.ext (ap h).commute
    tensor _ _ h := (ap h).rank_mul
    exists_fraction := let ⟨x, h⟩ := OpField.exists_fraction (R := R); ⟨⟨i x, c x⟩, by simpa using h⟩
    swaps g T x n f := by
      choose C cnt e using fun n => sw g _ (x n).2
      have := (countable_iUnion cnt).to_subtype
      obtain ⟨θ, u, l, q⟩ := exists_swap_of_countable g (fun r : ⋃ n, C n => r.1) n f
      exact ⟨⟨i θ, c θ⟩, u.map (i.toRingHom.codRestrict S c), (i.lies_iff.2 l).of fun _ e => Subtype.ext e,
        fun n => Subtype.ext (e n θ fun r m => q ⟨r, mem_iUnion_of_mem n m⟩)⟩ }
  obtain ⟨φ, e⟩ := OpHom.exists_extension P.denseRange_of P.of_smul S.subtype (fun _ _ => rfl) fun x => (P.rank_of x).symm
  intro y
  obtain ⟨z, rfl⟩ : y ∈ range φ := Generates.mem_range gen (.id _) φ (fun a => ⟨_, e ⟨_, m a⟩⟩) y
  exact P.denseRange_of.induction_on z (isClosed_closure.preimage φ.continuous) fun a => subset_closure (e a ▸ a.2)

theorem exists_near_inverse (q : R') : ∃ y, IsUnit y ∧ ‖1 - y * q‖ = 1 - ‖q‖ :=
  (exists_unit_regular q).imp fun y ⟨u, e⟩ => ⟨u, by rw [rank_one_sub (by rw [mul_assoc, ← mul_assoc q, e]), rank_quasi_mul e]⟩

variable [Algebra k R] [Algebra k R'] [Algebra K R'] [IsScalarTower k K R'] {i : R →ₒ[k] R'} {x y : R'} {ε : ℝ} {ι : Type}

variable (K i) in
def IsFrac (x : R') : Prop := ∀ ρ < 1, ∃ q p, ρ < ‖ev K i q‖ ∧ ev K i q * x = ev K i p

theorem IsFrac.of_eq {q p} (u : IsUnit (ev K i q)) (e : ev K i q * x = ev K i p) : IsFrac K i x := fun _ l => ⟨q, p, by rwa [isUnit_iff_rank.1 u], e⟩
theorem isFrac_ev (p) : IsFrac K i (ev K i p) := .of_eq (q := 1) (p := p) (by simp) (by simp)
theorem isFrac_const (r) : IsFrac K i (i r) := by simpa using isFrac_ev (i := i) (r ⊗ₜ (1 : K))

theorem IsFrac.swap (h : IsFrac K i x) (g : GaussianFoundations.Laurent.Sym) :
    ∃ C : Set R, C.Countable ∧ ∀ θ, (∀ r ∈ C, θ * r = g • r * θ) → i θ * x = g • x * i θ := by
  have poly p : ∃ C : Set R, C.Countable ∧ ∀ θ, (∀ r ∈ C, θ * r = g • r * θ) → i θ * ev K i p = g • ev K i p * i θ := by
    induction p using TensorProduct.inductionOn with
    | tmul r v =>
      refine ⟨{r}, by simp, fun θ e => ?_⟩
      rw [ev_tmul, mul_smul_comm, ← map_mul, e r rfl]; simp [Algebra.smul_def, RamanujanBound.smul_algebraMap, mul_assoc]
    | add x y a b =>
      obtain ⟨C, c, a⟩ := a; obtain ⟨D, d, b⟩ := b
      exact ⟨C ∪ D, c.union d, fun θ e => by simp [mul_add, add_mul, a θ fun r m => e r (.inl m), b θ fun r m => e r (.inr m)]⟩
  choose C c e using poly
  choose q p l f using fun ρ : {ρ : ℚ // (ρ : ℝ) < 1} => h _ ρ.2
  refine ⟨⋃ n, C (q n) ∪ C (p n), countable_iUnion fun _ => (c _).union (c _), fun θ s => by_contra fun z => ?_⟩
  obtain ⟨ρ, a, b⟩ := exists_rat_btwn (sub_lt_self 1 (norm_sub_pos_iff.2 z))
  have := rank_sylvester (g • ev K i (q ⟨ρ, b⟩)) (i θ * x - g • x * i θ)
  rw [mul_sub, ← mul_assoc, ← mul_assoc, ← e _ θ fun r m => s r (mem_iUnion_of_mem _ (.inl m)), ← smul_mul', mul_assoc, f,
    e _ θ fun r m => s r (mem_iUnion_of_mem _ (.inr m)), sub_self, norm_zero, rank_smul] at this
  linarith [l ⟨ρ, b⟩]

section
variable (h : Indep k i.toOpHom (range (algebraMap K R')))
include h

theorem IsFrac.mul (a : IsFrac K i x) (b : IsFrac K i y) : IsFrac K i (x * y) := fun ρ l => by
  obtain ⟨q, p, l, e⟩ := a ρ l
  obtain ⟨q₁, p₁, l₁, e₁⟩ := b (1 + ρ - ‖ev K i q‖) (by linarith)
  obtain ⟨q', p', e', l'⟩ := exists_ore h p q₁ l₁
  refine ⟨q' * q, p' * p₁, by rw [map_mul]; linarith [rank_sylvester (ev K i q') (ev K i q)], ?_⟩
  simpa only [map_mul, ← e, ← e₁, mul_assoc] using congrArg (ev K i · * y) e'

theorem IsFrac.common {x : ι → R'} (f : ∀ a, IsFrac K i (x a)) (s : Finset ι) {ρ : ℝ} (l : ρ < 1) :
    ∃ q, ρ < ‖ev K i q‖ ∧ ∀ a ∈ s, ∃ p, ev K i q * x a = ev K i p := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨1, by simpa⟩
  | cons a s _ ih =>
    obtain ⟨q, l, e⟩ := ih
    obtain ⟨q', p, l', e'⟩ := (isFrac_ev q).mul h (f a) (1 + ρ - ‖ev K i q‖) (by linarith)
    exact ⟨q' * q, by rw [map_mul]; linarith [rank_sylvester (ev K i q') (ev K i q)], (Finset.forall_mem_cons ..).2
      ⟨⟨p, by rwa [map_mul, mul_assoc]⟩, fun b m => let ⟨p, e⟩ := e b m; ⟨q' * p, by simp [mul_assoc, e]⟩⟩⟩

def fractions : Subring R' where
  carrier := {x | IsFrac K i x}
  zero_mem' := by simpa using isFrac_const (K := K) (i := i) 0
  one_mem' := by simpa using isFrac_const (K := K) (i := i) 1
  mul_mem' := IsFrac.mul h
  neg_mem' a := by simpa using (isFrac_const (-1)).mul h a
  add_mem' {x y} a b ρ l := by
    obtain ⟨q, l, e⟩ := IsFrac.common h (x := ![x, y]) (Fin.forall_fin_two.2 ⟨a, b⟩) .univ l
    choose p e using fun a => e a (Finset.mem_univ a)
    exact ⟨q, p 0 + p 1, l, by simp [← e, mul_add]⟩

theorem IsFrac.regular (f : IsFrac K i x) (pos : 0 < ε) : ∃ y ∈ fractions h, y * x * y = y ∧ ‖x - x * y * x‖ < ε := by
  obtain ⟨q, p, l, e⟩ := f (1 - ε) (by linarith)
  obtain ⟨q', r, ⟨v, lead⟩, lt⟩ := exists_lead_gt h (ρ := ‖x‖ - ε) (p := p) (by rw [← e]; linarith [rank_sylvester (ev K i q) x])
  obtain ⟨b, reg⟩ := OpField.regular r
  have idem : r * b * (r * b) = r * b := by rw [← mul_assoc, reg]
  let w := (r * b) ⊗ₜ 1 * (q' * p) * (b * (r * b)) ⊗ₜ 1 + (1 - r * b) ⊗ₜ[k] v
  have u : IsUnit (ev K i w) := isUnit_iff_rank.2 ((GaussianFoundations.Laurent.rank_le_one _).antisymm (by
    have := lead (r * b) (b * (r * b)) (1 - r * b)
    rw [reg, ← mul_assoc r b, idem] at this
    simpa [w] using this))
  have inv : IsFrac K i u.unit⁻¹.1 := .of_eq (p := 1) u (by simp)
  have E : i (r * b) * i (r * b) = i (r * b) := by rw [← map_mul, idem]
  let A := i (r * b) * ev K i (q' * q)
  let B := i (b * (r * b)) * u.unit⁻¹.1
  have key : A * x * B = i (r * b) := by
    simp only [A, B, ← mul_assoc _ _ u.unit⁻¹.1, Units.mul_inv_eq_iff_eq_mul, u.unit_spec]
    simp only [w, map_add, map_mul (ev K i), ev_tmul, one_smul, ← e, mul_add, mul_smul_comm, map_sub, map_one, mul_sub, mul_one, ← mul_assoc (i (r * b)), E]
    simp [mul_assoc]
  have outer : B * A * x * (B * A) = B * A := by
    rw [show B * A * x * (B * A) = B * (A * x * B * A) by simp only [mul_assoc], key, ← mul_assoc (i (r * b)), E]
  refine ⟨B * A, ((isFrac_const _).mul h inv).mul h ((isFrac_const _).mul h (isFrac_ev _)), outer, ?_⟩
  rw [← one_sub_mul, rank_one_sub_mul (by rw [mul_assoc x, ← mul_assoc _ x, outer]) rfl]
  have := rank_mul_le_mid A (x * (B * A)) (x * B)
  rw [show A * (x * (B * A)) * (x * B) = A * x * B * (A * x * B) by simp only [mul_assoc], key, E, i.rank_map, rank_mul_quasi reg] at this
  linarith

theorem exists_kill_all (p : ι → R ⊗[k] K) (s : Finset ι) (l : ∑ a ∈ s, ‖ev K i (p a)‖ < ε) :
    ∃ y q, IsUnit y ∧ (∀ a ∈ s, q * p a = 0) ∧ ‖1 - y * ev K i q‖ < ε := by
  suffices ∃ q, (∀ a ∈ s, q * p a = 0) ∧ 1 - ‖ev K i q‖ < ε from
    let ⟨q, z, l⟩ := this; let ⟨y, u, e⟩ := exists_near_inverse (ev K i q); ⟨y, q, u, z, e.trans_lt l⟩
  induction s using Finset.cons_induction generalizing ε with
  | empty => exact ⟨1, by simpa using l⟩
  | cons a s _ ih =>
    rw [Finset.sum_cons, ← lt_sub_iff_add_lt'] at l
    obtain ⟨q, z, l⟩ := ih l
    obtain ⟨q', z', l'⟩ := exists_kill h (q * p a) (sub_pos.2 l)
    refine ⟨q' * q, by simp +contextual [mul_assoc, z, z'], ?_⟩
    rw [map_mul] at l' ⊢
    linarith [rank_sylvester (ev K i q') (ev K i q), rank_mul_le_right (ev K i q) (ev K i (p a))]

variable {N M : Type} [AddCommGroup N] [Module R N] [FinDim R N] [AddCommGroup M] [Module R' M] (V : Submodule k K) [Module.Finite k V]

theorem finrank_mul_realDim_line_le (f : N →ₛₗ[i.alg.toRingHom] M) (m : M) (l : ∀ v ∈ V, algebraMap K R' v • m ∈ range f) :
    finrank k V * rdim R' (R' ∙ m) ≤ rdim R N := by
  let _ := Module.compHom M i.alg.toRingHom
  let f' : N →ₗ[R] M := ⟨f.toAddHom, f.map_smulₛₗ⟩
  let g : R ⊗[k] K →ₗ[R] M := ⟨⟨fun p => ev K i p • m, by simp [add_smul]⟩, fun r p => by
    change ev K i (r • p) • m = i r • ev K i p • m
    rw [smul_smul]; congr 1
    induction p using TensorProduct.inductionOn <;> simp_all [smul_tmul', mul_add]⟩
  have a := realModuleDim_inf_ker_add_map_eq (V.baseChange R) g
  have b := realDim_le_of_rank h (V := V) (W := _ ⊓ g.ker) (ρ := 1 - rdim R' (R' ∙ m)) inf_le_left fun q z => by
    have a := realDim_ker_add_lrank (LinearMap.toSpanSingleton R' M m)
    have b := realDim_le_of_injective _ (Submodule.inclusion_injective ((Submodule.span_singleton_le_iff_mem (ev K i q) (LinearMap.toSpanSingleton R' M m).ker).2 z.2))
    rw [linearMapRealRank, ← LinearMap.span_singleton_eq_range, realDim_self] at a
    rw [realDim_span_singleton] at b; linarith
  have c : (V.baseChange R).map g ≤ f'.range := by
    rw [Submodule.map_le_iff_le_comap, Submodule.baseChange_eq_span, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    exact (l v hv).imp fun _ e => e.trans (by simp [g, Algebra.algebraMap_eq_smul_one])
  have d : rdim R ((V.baseChange R).map g) ≤ rdim R N := ENNReal.toReal_mono FinDim.ne_top ((RamanujanBound.moduleLength_mono c).trans (RamanujanBound.moduleLength_range_le f'))
  rw [realDim_baseChange] at a; linarith

theorem finrank_mul_realDim_span_le (f : N →ₛₗ[i.alg.toRingHom] M) (s : Finset M) (l : ∀ m ∈ s, ∀ v ∈ V, algebraMap K R' v • m ∈ range f) :
    finrank k V * rdim R' (Submodule.span R' (s : Set M)) ≤ rdim R N := by
  induction s using Finset.cons_induction generalizing N with
  | empty => rw [Finset.coe_empty, Submodule.span_empty]; simp
  | cons m s n ih =>
    let A := Submodule.span R' (s : Set M)
    rw [Finset.forall_mem_cons] at l
    have a := ih (f.domRestrict (A.comap f)) fun m hm v hv =>
      let ⟨x, e⟩ := l.2 m hm v hv; ⟨⟨x, show f x ∈ A from e ▸ (A.smul_mem _ (Submodule.subset_span hm))⟩, e⟩
    have b := finrank_mul_realDim_line_le h V ((A.comap f).mapQ A f le_rfl) (A.mkQ m) fun v hv => let ⟨x, e⟩ := l.1 v hv; ⟨Submodule.mkQ _ x, congrArg A.mkQ e⟩
    have c := realModuleDim_inf_ker_add_map_eq (.span R' (s.cons m n : Set M)) A.mkQ
    rw [← c, Finset.coe_cons, Submodule.span_insert, Submodule.ker_mkQ, inf_eq_right.2 le_sup_right, Submodule.map_sup, A.mkQ_map_self, sup_bot_eq,
      Submodule.map_span, image_singleton, realModuleDim_eq_add_quotient (A.comap f)]
    linarith

end

theorem exists_near_ev (h : IsRational K i) [Finite ι] (x : ι → R') (pos : 0 < ε) : ∃ y, IsUnit y ∧ ∀ a, ∃ p, ‖x a - y * ev K i p‖ < ε := by
  have : IsInvariantSubring GaussianFoundations.Laurent.Sym (fractions h.indep) := ⟨fun g x f ρ l => by
    obtain ⟨q, p, l, e⟩ := f ρ l
    choose c hc using exists_copy (R := R) k K g
    exact ⟨c q, c p, by simpa [← hc], by simp [← hc, ← e]⟩⟩
  have d := dense_of_generates h.generates_ev i.toOpHom (fractions h.indep) isFrac_ev isFrac_const (fun _ f _ => IsFrac.regular h.indep f) fun g _ f => IsFrac.swap f g
  choose z m near using fun a => d.exists_dist_lt (x a) (half_pos pos)
  have := Fintype.ofFinite ι
  obtain ⟨q, l, e⟩ := IsFrac.common h.indep m .univ (sub_lt_self 1 (half_pos pos))
  obtain ⟨y, u, r⟩ := exists_near_inverse (ev K i q)
  refine ⟨y, u, fun a => (e a (Finset.mem_univ a)).imp fun p e => ?_⟩
  grw [← e, show x a - y * (ev K i q * z a) = x a - z a + (1 - y * ev K i q) * z a by noncomm_ring, norm_add_le, rank_mul_le_left, r, ← dist_eq_norm]
  linarith [near a]

end GaussianCohomology.Extend
