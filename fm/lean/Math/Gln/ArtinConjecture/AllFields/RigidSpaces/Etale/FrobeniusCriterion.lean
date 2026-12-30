import Gln.ArtinConjecture.AllFields.RigidSpaces.Etale.FrobeniusGenerators
import Gln.ArtinConjecture.AllFields.RigidSpaces.Etale.UniqueLifting
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Ultrapowers.FaithfulFlatness
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
namespace ArtinAllFields.RelPerf
open Function IsLocalRing ArtinSoluble

variable {p : ℕ} [hp : Fact p.Prime] {ι A B E : Type} [Fintype ι] [CommRing A] [CommRing B] [CommRing E] {s : ι → A} {f : A →+* B}

variable (p s) in
def rel : Submodule A (ι → A) where
  carrier := {c | ∃ d, ∑ i, c i ^ p * s i = p * d}
  zero_mem' := ⟨0, by simp [hp.out.ne_zero]⟩
  add_mem' := by
    rintro c c' ⟨d, h⟩ ⟨d', h'⟩
    obtain ⟨r, e⟩ := sum_add_pow p s c c' 1
    exact ⟨d + d' + r, by simpa [h, h', mul_add] using e⟩
  smul_mem' := by
    rintro x c ⟨d, h⟩
    exact ⟨x ^ p * d, by simp only [Pi.smul_apply, smul_eq_mul, mul_pow, mul_assoc, ← Finset.mul_sum, h]; ring⟩

variable (p s f) in
def relMap : Submodule B (ι → B) := .span B ((fun c : ι → A => f ∘ c) '' rel p s)

variable (p f) in
def Tors : Prop := ∀ b : B, p * b = 0 → b ∈ Ideal.span (f '' {a : A | p * a = 0})

omit hp in
theorem Tors.of_reg (h : (p : B) ∈ nonZeroDivisors B) : Tors p f := fun b e => by
  rw [(mul_left_mem_nonZeroDivisors_eq_zero_iff h).1 e]; exact zero_mem _

omit hp in
theorem Tors.of_flat [Algebra A B] [Module.Flat A B] : Tors p (algebraMap A B) := fun b e => by
  obtain ⟨k, a, y, h1, h2⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (f := fun _ : Unit => (p : A)) (x := fun _ => b)
    (by simpa [Algebra.smul_def] using e)
  rw [show b = _ from h1 ()]
  refine sum_mem fun j _ => ?_
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨_, by simpa using h2 j, rfl⟩)

theorem exists_section (hs : Gens p s) (gen : Gens p (f ∘ s)) (hr : rel p (f ∘ s) ≤ relMap p s f) (tor : Tors p f) (q : E →+* B)
    (hq : IsSmall p q) (a : A →+* E) (e : ∀ x, q (a x) = f x) : ∃ σ : B →+* E, (∀ x, σ (f x) = a x) ∧ ∀ b, q (σ b) = b := by
  have h1 (v) (hv : v ∈ relMap p s f) : ∃ c ∈ rel p (a ∘ s), ∀ i, v i = q (c i) := by
    induction hv using Submodule.span_induction with
    | mem v h => obtain ⟨c, ⟨d, h⟩, rfl⟩ := h; exact ⟨a ∘ c, ⟨a d, by simpa using congrArg a h⟩, by simp [e]⟩
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add _ _ _ _ h h' => obtain ⟨c, m, h⟩ := h; obtain ⟨c', m', h'⟩ := h'; exact ⟨_, add_mem m m', by simp [h, h']⟩
    | smul b _ _ h => obtain ⟨c, m, h⟩ := h; obtain ⟨b, rfl⟩ := hq.surj b; exact ⟨_, Submodule.smul_mem _ b m, by simp [h]⟩
  have h2 (b) (hb : b ∈ Ideal.span (f '' {a : A | p * a = 0})) : ∃ x : E, p * x = 0 ∧ b = q x := by
    induction hb using Submodule.span_induction with
    | mem v h => obtain ⟨c, h, rfl⟩ := h; exact ⟨a c, by simpa using congrArg a h.out, by simp [e]⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ h h' => obtain ⟨c, m, h⟩ := h; obtain ⟨c', m', h'⟩ := h'; exact ⟨c + c', by simp [mul_add, m, m', h, h']⟩
    | smul b _ _ h => obtain ⟨c, m, h⟩ := h; obtain ⟨b, rfl⟩ := hq.surj b; exact ⟨b * c, by linear_combination b * m, by simp [h]⟩
  have bij : Bijective (q.comp (hs.subring a).subtype) := by
    refine ⟨(injective_iff_map_eq_zero _).2 ?_, fun b => ?_⟩
    · rintro ⟨x, c, d, hx⟩ (z : q x = 0)
      refine Subtype.ext (?_ : x = 0)
      obtain ⟨c', ⟨d', hd⟩, hc⟩ := h1 (fun i => q (c i)) (hr ⟨-q d, by simpa [hx, eq_neg_iff_add_eq_zero, e] using z⟩)
      simp only [fun i => hq.pow_eq (hc i), hd, ← mul_add] at hx
      obtain ⟨y, hy, ey⟩ := h2 _ (tor (q (d' + d)) (by simpa [hx] using z))
      rw [hx, hq.mul_eq ey, hy]
    · obtain ⟨c, d, rfl⟩ := gen b
      obtain ⟨c, rfl⟩ := hq.surj.comp_left c
      obtain ⟨d, rfl⟩ := hq.surj d
      exact ⟨⟨_, c, d, rfl⟩, show q (_ + _) = _ by simp [e]⟩
  let Q := RingEquiv.ofBijective _ bij
  exact ⟨(hs.subring a).subtype.comp Q.symm.toRingHom,
    fun x => by rw [← e]; exact congrArg Subtype.val (Q.symm_apply_apply ⟨a x, (hs x).map a⟩), Q.apply_symm_apply⟩

theorem criterion (hs : Gens p s) (gen : Gens p (f ∘ s)) (hr : rel p (f ∘ s) ≤ relMap p s f) (tor : Tors p f) : PEtale p f := by
  refine of_small fun R S _ _ π h a b e => existsUnique_of_exists_of_unique ?_ fun x y hx hy =>
    Unram.ext (f := f) (fun S h0 h1 h2 b => (gen b).mem (fun _ => h0 _) h1 h2) h x y (hx.1.trans hy.1.symm) (hx.2.trans hy.2.symm)
  let E := (π.comp (.fst R B)).eqLocus (b.comp (.snd R B))
  have z (x : E) (hx : x.1.2 = 0) : π x.1.1 = 0 := Eq.trans x.2 (by simp [hx])
  obtain ⟨σ, h1, h2⟩ := exists_section hs gen hr tor ((RingHom.snd R B).comp E.subtype)
    ⟨fun y => let ⟨r, hr⟩ := h.surj (b y); ⟨⟨(r, y), hr⟩, rfl⟩,
      fun x y hx hy => Subtype.ext (Prod.ext (h.mul _ _ (z x hx) (z y hy)) (mul_eq_zero_of_left hx _)),
      fun x hx => Subtype.ext (Prod.ext (h.p_mul _ (z x hx)) (mul_eq_zero_of_right _ hx))⟩
    ((a.prod f).codRestrict E fun x => (RingHom.congr_fun e x).symm) fun _ => rfl
  exact ⟨(RingHom.fst R B).comp (E.subtype.comp σ), RingHom.ext fun x => congrArg (·.1.1) (h1 x),
    RingHom.ext fun y => Eq.trans (σ y).2 (congrArg b (h2 y))⟩

theorem of_basis (hs : Gens p s) (reg : (p : B) ∈ nonZeroDivisors B)
    (inj : ∀ c : ι → B, (p : B) ∣ ∑ i, c i ^ p * f (s i) → ∀ i, (p : B) ∣ c i)
    (surj : ∀ b, ∃ c : ι → B, (p : B) ∣ b - ∑ i, c i ^ p * f (s i)) : PEtale p f := by
  classical
  refine criterion hs (fun b => ?_) (fun c hc => ?_) (.of_reg reg)
  · obtain ⟨c, d, e⟩ := surj b
    exact ⟨c, d, by simp [← e]⟩
  · choose d e using inj c hc
    rw [show c = ∑ i, d i • (f ∘ fun j => if j = i then (p : A) else 0) by ext j; simp [e, apply_ite f, mul_comm]]
    refine sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩)
    exact Finset.dvd_sum (a := (p : A)) fun j _ => (dvd_pow (by dsimp only; split_ifs <;> simp) hp.out.ne_zero).mul_right _

variable (p ι) in
theorem gens_monomial [DecidableEq ι] : Gens p fun e : ι → Fin p => ∏ i, (.X i : MvPolynomial ι ℤ) ^ (e i).1 := fun P => by
  induction P using MvPolynomial.induction_on' with
  | add _ _ a b => exact a.add b
  | monomial n a =>
    obtain ⟨b, d, h⟩ := (Perf.int (p := p)).surj a
    refine ⟨fun e => if e = fun i => ⟨n i % p, Nat.mod_lt _ hp.out.pos⟩ then .C b * ∏ i, .X i ^ (n i / p) else 0, .monomial n d, ?_⟩
    simp [hp.out.ne_zero, mul_pow, ← Finset.prod_pow, mul_assoc, ← Finset.prod_mul_distrib, ← pow_mul, ← pow_add, Nat.div_add_mod',
      MvPolynomial.monomial_eq, sub_eq_iff_eq_add'.1 h, add_mul]

theorem mem_of_approx [IsNoetherianRing B] (J : Ideal B) [IsAdicComplete J B] {M : Submodule B (ι → B)} {v : ι → B}
    (h : ∀ n : ℕ, ∃ w ∈ M, ∀ i, v i - w i ∈ J ^ n) : v ∈ M := by
  classical
  refine (Submodule.Quotient.mk_eq_zero M).1 <|
    (J.iInf_pow_smul_eq_bot_of_le_jacobson (M := _ ⧸ M) (IsAdicComplete.le_jacobson_bot J)).le ((Submodule.mem_iInf _).2 fun n => ?_)
  obtain ⟨w, hw, h⟩ := h n
  rw [show Submodule.Quotient.mk v = M.mkQ (v - w) from (Submodule.Quotient.eq M).2 (by simpa), LinearMap.pi_apply_eq_sum_univ]
  exact sum_mem fun i _ => Submodule.smul_mem_smul (h i) trivial

variable [IsNoetherianRing A]

theorem Gens.approx (hs : Gens p s) (I : Ideal A) (n : ℕ) :
    ∃ N : ℕ, ∀ (c : ι → A) (d : A), ∃ r ∈ rel p s, ∑ i, c i ^ p * s i - p * d ∈ I ^ N → ∀ i, c i - r i ∈ I ^ n := by
  obtain ⟨N, hN⟩ := exists_pow_le_frobeniusPower p (IsNoetherian.noetherian (I ^ n))
  have key : ∀ a ∈ fpow p (I ^ n), ∀ c : ι → A, ∃ (r : ι → A) (d : A),
      ∑ i, r i ^ p * s i = ∑ i, c i ^ p * s i + a + p * d ∧ ∀ i, c i - r i ∈ I ^ n := by
    refine frobeniusPower_induction (fun c => ⟨c, 0, by simp⟩) (fun a b ha hb c => ?_) fun y x hx c => ?_
    · obtain ⟨r, d, h1, h2⟩ := ha c
      obtain ⟨r', d', h3, h4⟩ := hb r
      exact ⟨r', d + d', by linear_combination h1 + h3, fun i => by simpa using add_mem (h2 i) (h4 i)⟩
    · obtain ⟨c', d, rfl⟩ := hs y
      obtain ⟨r, e⟩ := sum_add_pow p s c c' x
      exact ⟨fun i => c i + x * c' i, x * r - x ^ p * d, by rw [e]; ring, fun i => by simpa using Ideal.mul_mem_right _ _ hx⟩
  refine ⟨n * N, fun c d => ?_⟩
  by_cases h : ∑ i, c i ^ p * s i - p * d ∈ I ^ (n * N)
  · obtain ⟨r, d', h1, h2⟩ := key _ (neg_mem (hN (pow_mul I n N ▸ h))) c
    exact ⟨r, ⟨d + d', by linear_combination h1⟩, fun _ => h2⟩
  · exact ⟨0, zero_mem _, fun h' => (h h').elim⟩

theorem pi_mem_relMap {I : Type} (g : (I → A) →+* B) (r : I → ι → A) (h : ∀ m, r m ∈ rel p s) :
    (fun i => g (r · i)) ∈ relMap p s (g.comp (Pi.constRingHom I A)) := by
  obtain ⟨n, t, ht⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (rel p s))
  choose c e using fun m => (Submodule.mem_span_range_iff_exists_fun A).1 (ht.ge (h m))
  have (i : ι) : (r · i) = ∑ k, (c · k) * Pi.constRingHom I A (t k i) := by ext m; simp [← e]
  rw [show (fun i => g (r · i)) = ∑ k, g (c · k) • (g.comp (Pi.constRingHom I A) ∘ t k) by ext i; rw [this]; simp]
  exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ht.le (Submodule.subset_span ⟨k, rfl⟩), rfl⟩)

variable [FFinite p A]

theorem etale_pi (I : Type) : PEtale p (Pi.constRingHom I A) := by
  obtain ⟨_, s, hs⟩ := exists_gens p A
  refine criterion hs (hs.pi I) (fun c ⟨d, e⟩ => ?_) fun b hb => ?_
  · have := pi_mem_relMap (p := p) (s := s) (.id (I → A)) (fun m i => c i m) fun m => ⟨d m, by simpa using congrFun e m⟩
    rwa [RingHom.id_comp] at this
  · obtain ⟨n, t, ht⟩ := Submodule.fg_iff_exists_fin_generating_family.1
      (IsNoetherian.noetherian (LinearMap.ker (LinearMap.mulLeft A (p : A))))
    choose c e using fun m => (Submodule.mem_span_range_iff_exists_fun A (x := b m)).1 (ht.ge (congrFun hb m))
    rw [show b = ∑ k, (c · k) * Pi.constRingHom I A (t k) by ext m; simp [← e]]
    exact sum_mem fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, ht.le (Submodule.subset_span ⟨k, rfl⟩), rfl⟩)

theorem etale_of_completion [IsNoetherianRing B] (I : Ideal A) (J : Ideal B) [IsAdicComplete J B] (tor : Tors p f)
    (dense : ∀ (n : ℕ) b, ∃ a, b - f a ∈ J ^ n) (mem : ∀ (n : ℕ) a, f a ∈ J ^ n ↔ a ∈ I ^ n) : PEtale p f := by
  obtain ⟨_, s, hs⟩ := exists_gens p A
  choose u hu using dense
  refine criterion hs (gens_of_dense J (IsNoetherian.noetherian J) fun n b => ⟨_, (hs _).map f, hu n b⟩)
    (fun c ⟨d, e⟩ => mem_of_approx J fun n => ?_) tor
  obtain ⟨N, H⟩ := hs.approx I n
  obtain ⟨r, hr, h⟩ := H (fun i => u (n + N) (c i)) (u (n + N) d)
  specialize h (Ideal.pow_le_pow_right (N.le_add_left n) ((mem _ _).1 (by
    rw [map_sub, ← Ideal.Quotient.eq]
    simpa [fun b => (Ideal.Quotient.eq.2 (hu (n + N) b)).symm] using congrArg (Ideal.Quotient.mk (J ^ (n + N))) e)))
  exact ⟨_, Submodule.subset_span ⟨r, hr, rfl⟩, fun i => by
    simpa using add_mem (Ideal.pow_le_pow_right (n.le_add_right N) (hu _ (c i))) ((mem _ _).2 (h i))⟩

theorem etale_adicCompletion (I : Ideal A) : PEtale p (algebraMap A (AdicCompletion I A)) := by
  have fg : I.FG := IsNoetherian.noetherian I
  have : IsAdicComplete (I.map (algebraMap A (AdicCompletion I A))) (AdicCompletion I A) := by
    rw [IsAdicComplete.map_algebraMap_iff]; exact AdicCompletion.isAdicComplete fg
  exact etale_of_completion I _ .of_flat (CA.completion_approx fg) (CA.completion_algebraMap_mem fg)

theorem etale_ultraRing [IsLocalRing A] : PEtale p (algebraMap A (UltraRing A)) := by
  obtain ⟨_, s, hs⟩ := exists_gens p A
  refine criterion hs ((hs.pi ℕ).map _ UltraRing.mk_surjective) ?_ .of_flat
  rintro c ⟨d, e⟩
  refine mem_of_approx (maximalIdeal _) fun n => ?_
  obtain ⟨c, rfl⟩ := UltraRing.mk_surjective.comp_left c
  obtain ⟨d, rfl⟩ := UltraRing.mk_surjective d
  obtain ⟨N, H⟩ := hs.approx (maximalIdeal A) n
  choose r hr h using fun m => H (c · m) (d m)
  have : UltraRing.mk (∑ i, c i ^ p * (fun _ : ℕ => s i) - (p : ℕ → A) * d) = 0 := by simpa [sub_eq_zero, UltraRing.algebraMap_eq] using e
  refine ⟨_, pi_mem_relMap UltraRing.mk r hr, fun i => ?_⟩
  simp only [comp_apply, ← map_sub, UltraRing.mk_mem_pow]
  exact (UltraRing.mk_eq_zero.1 this N).mono fun m hm => h m (by simpa using hm) i

end ArtinAllFields.RelPerf
