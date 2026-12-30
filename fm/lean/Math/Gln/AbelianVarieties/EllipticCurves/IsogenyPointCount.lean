import Gln.AbelianVarieties.EllipticCurves.GaussLemma

namespace Map
open WeierstrassCurve Function Polynomial Filter
open scoped Classical

lemma card_ker_comp {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] {f : A →+ B}
    (hf : Surjective f) (g : B →+ C) :
    Nat.card (g.comp f).ker = Nat.card f.ker * Nat.card g.ker := by
  rw [← AddMonoidHom.comap_ker, ← AddSubgroup.relIndex_bot_left, ← AddSubgroup.relIndex_mul_relIndex
    _ _ _ bot_le (f.ker_le_comap g.ker), AddSubgroup.relIndex_bot_left, AddSubgroup.relIndex_ker,
    AddSubgroup.map_comap_eq_self_of_surjective hf]

theorem card_ker_eq {M M' : Type*} [AddCommGroup M] [AddCommGroup M'] {φ : M →+ M'}
    (hφ : Surjective φ) [Finite φ.ker] {f : M →+ M} {f' : M' →+ M'} (h : φ.comp f = f'.comp φ)
    (hf : Surjective f) : Nat.card f.ker = Nat.card f'.ker :=
  mul_left_cancel₀ (Nat.card_pos (α := φ.ker)).ne' (by
    rw [← card_ker_comp hφ, ← h, card_ker_comp hf, mul_comm])

lemma eq_top_of_cofinite {A : Type*} [AddCommGroup A] [Infinite A] {H : AddSubgroup A}
    (h : ∀ᶠ a in cofinite, a ∈ H) : H = ⊤ := by
  refine top_unique fun a _ => ?_
  obtain ⟨b, h₁, h₂⟩ := (h.and ((add_right_injective a).tendsto_cofinite.eventually h)).exists
  simpa using H.sub_mem h₂ h₁

lemma tendsto_cofinite_of_ker {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    [Finite f.ker] : Tendsto f cofinite cofinite := by
  refine Tendsto.cofinite_of_finite_preimage_singleton fun b => ?_
  obtain h | ⟨a, rfl : f a = b⟩ := (f ⁻¹' {b}).eq_empty_or_nonempty
  · exact h ▸ Set.finite_empty
  · exact .of_equiv _ (f.fiberEquivKer a).symm

section AlgClosed
variable {F : Type*} [Field F] [IsAlgClosed F]

lemma eventually_exists_eval_div (n d : F[X]) {S : Set F} (hS : ∀ᶠ x in cofinite, x ∈ S)
    (hd : ∀ x ∈ S, d.eval x ≠ 0) (h : ((fun x => n.eval x / d.eval x) '' S).Infinite) :
    ∀ᶠ a in cofinite, ∃ x ∈ S, n.eval x / d.eval x = a := by
  obtain ⟨n', d', hn, hd', hu⟩ := extract_gcd n d
  have hc := (gcd_isUnit_iff ..).1 hu
  generalize gcd n d = g at hn hd'
  have e x (hx : x ∈ S) : n.eval x / d.eval x = n'.eval x / d'.eval x := by
    have := hd x hx
    rw [hd', eval_mul] at this
    rw [hn, hd', eval_mul, eval_mul, mul_div_mul_left _ _ (left_ne_zero_of_mul this)]
  have hdeg : {a | (n' - C a * d').degree = 0}.Subsingleton := fun a ha b hb => by
    by_contra hab
    have ha := eq_C_of_degree_eq_zero ha
    have hb := eq_C_of_degree_eq_zero hb
    generalize (n' - C a * d').coeff 0 = α at ha
    generalize (n' - C b * d').coeff 0 = β at hb
    refine h ((Set.finite_singleton (b + β * (b - a) / (α - β))).subset ?_)
    rintro _ ⟨x, hx, rfl⟩
    have h₁ := congrArg (Polynomial.eval x) ha
    have h₂ := congrArg (Polynomial.eval x) hb
    have h₃ : d'.eval x ≠ 0 := fun h => hd x hx (by rw [hd']; simp [h])
    simp only [eval_sub, eval_mul, eval_C] at h₁ h₂
    simp only [e x hx, Set.mem_singleton_iff]
    grind
  filter_upwards [hdeg.finite.compl_mem_cofinite,
    (hS.image fun x => n'.eval x / d'.eval x).compl_mem_cofinite] with a ha hb
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ ha
  have h₃ : d'.eval x ≠ 0 := fun h => by
    have := hc.map (evalRingHom x)
    simp only [IsRoot.def, eval_sub, eval_mul, h, mul_zero, sub_zero] at hx
    simp [h, hx] at this
  have h₄ : n'.eval x / d'.eval x = a := by
    simpa [div_eq_iff h₃, sub_eq_zero] using hx
  have hxS : x ∈ S := not_not.1 fun h => hb ⟨x, h, h₄⟩
  exact ⟨x, hxS, (e x hxS).trans h₄⟩

variable (W : WeierstrassCurve F)

lemma eventually_exists_xCoord_eq : ∀ᶠ x in cofinite, ∃ P : W.toAffine.Point, P ≠ 0 ∧ xc P = x := by
  have h0 : (X ^ 4 - C W.b₄ * X ^ 2 - C (2 * W.b₆) * X - C W.b₈ : F[X]) ≠ 0 :=
    Monic.ne_zero (by monicity!)
  filter_upwards [eventually_cofinite_not_isRoot h0] with x hx
  obtain ⟨y, hy⟩ := exists_equation W x
  refine ⟨.some x y ((W.toAffine.nonsingular_iff' x y).2 ⟨hy, ?_⟩), nofun, rfl⟩
  simp only [IsRoot.def, eval_sub, eval_pow, eval_mul, eval_X, eval_C, b₄, b₆, b₈,
    Affine.equation_iff] at hx hy
  grind

instance instInfinitePointToAffine : Infinite W.toAffine.Point :=
  have : Infinite F := inferInstance
  Set.infinite_univ_iff.1 <| .of_image xc <|
    (Set.infinite_of_finite_compl (eventually_exists_xCoord_eq W)).mono fun _ h =>
      h.imp fun _ h => ⟨trivial, h.2⟩

end AlgClosed

variable {K : Type*} [Field K] {W W' : WeierstrassCurve K}

variable (W) in
def ratFun : Subalgebra K (Pt W (AlgebraicClosure K) → AlgebraicClosure K) where
  carrier := {g | ∃ p q : MvPolynomial (Fin 2) K, ∀ᶠ P in cofinite,
    MvPolynomial.aeval ![xc P, yc P] q ≠ 0 ∧
      g P = MvPolynomial.aeval ![xc P, yc P] p / MvPolynomial.aeval ![xc P, yc P] q}
  mul_mem' := fun ⟨p, q, h⟩ ⟨p', q', h'⟩ => ⟨p * p', q * q', (h.and h').mono fun P h => by
    simp [h, div_mul_div_comm]⟩
  add_mem' := fun ⟨p, q, h⟩ ⟨p', q', h'⟩ => ⟨p * q' + q * p', q * q', (h.and h').mono fun P h => by
    simp [h, div_add_div]⟩
  algebraMap_mem' r := ⟨.C r, 1, .of_forall fun P => by simp⟩

lemma IsIsogeny.mem_ratFun {φ} (h : IsIsogeny W W' φ) :
    xc ∘ φ ∈ ratFun W ∧ yc ∘ φ ∈ ratFun W ∧ ∀ᶠ P in cofinite, φ P ≠ 0 :=
  have ⟨p, q, p', q', h⟩ := h
  ⟨⟨p, q, h.mono fun _ h => ⟨h.1, h.2.2.2.1⟩⟩, ⟨p', q', h.mono fun _ h => ⟨h.2.1, h.2.2.2.2⟩⟩,
    h.mono fun _ h => h.2.2.1⟩

lemma exists_norm (p : MvPolynomial (Fin 2) K) : ∃ n : (AlgebraicClosure K)[X],
    ∀ P : Pt W (AlgebraicClosure K), P ≠ 0 → MvPolynomial.aeval ![xc P, yc P] p *
      MvPolynomial.aeval ![xc (-P), yc (-P)] p = n.eval (xc P) := by
  obtain ⟨A, B, h⟩ := exists_basis (L := AlgebraicClosure K) W p
  refine ⟨(A ^ 2 - A * B * (C W.a₁ * X + C W.a₃) -
    B ^ 2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)).map (algebraMap K _), fun P h0 => ?_⟩
  have := equation h0
  rw [h P h0, h _ (neg_ne_zero.2 h0), yCoord_neg h0, eval_map_algebraMap]
  simp at this ⊢
  linear_combination -aeval (xc P) B ^ 2 * this

variable {φ : Pt W (AlgebraicClosure K) →+ Pt W' (AlgebraicClosure K)} (hφ : IsIsogeny W W' φ)
include hφ

lemma IsIsogeny.finite_ker : Finite φ.ker :=
  have ⟨_, _, _, _, h⟩ := hφ
  Set.Finite.subset h fun _ hP h => h.2.2.1 hP

omit hφ in
theorem surjective_of_xCoord_mem_ratFun (hx : xc ∘ φ ∈ ratFun W) (h₀ : ∀ᶠ P in cofinite, φ P ≠ 0) :
    Surjective φ := by
  have : Finite φ.ker := Set.Finite.subset h₀ fun _ hP h => h hP
  obtain ⟨p, q, h⟩ := hx
  obtain ⟨d, hd⟩ := exists_norm (W := W) q
  obtain ⟨n, hn⟩ := exists_norm (W := W) p
  obtain ⟨m, hm⟩ := exists_norm (W := W) (p + q)
  have h' := (h.and (neg_injective.tendsto_cofinite.eventually h)).and (eventually_cofinite_ne 0)
  obtain ⟨t, ht, r, hr⟩ : ∃ t : _ → AlgebraicClosure K, Injective t ∧
      ∃ r : (AlgebraicClosure K)[X], ∀ᶠ P in cofinite,
        d.eval (xc P) ≠ 0 ∧ r.eval (xc P) / d.eval (xc P) = t (xc (φ P)) := by
    by_cases h2 : (2 : AlgebraicClosure K) = 0
    · refine ⟨(· ^ 2), fun a b h => by grind, n, h'.mono fun P ⟨⟨h₁, h₂⟩, h0⟩ => ?_⟩
      rw [← hd P h0, ← hn P h0]
      simp only [comp_apply, map_neg, xCoord_neg₆ (φ P)] at h₁ h₂
      exact ⟨mul_ne_zero h₁.1 h₂.1, by rw [mul_div_mul_comm, ← h₁.2, ← h₂.2, ← sq]⟩
    · refine ⟨(2 * ·), mul_right_injective₀ h2, m - n - d, h'.mono fun P ⟨⟨h₁, h₂⟩, h0⟩ => ?_⟩
      rw [eval_sub, eval_sub, ← hd P h0, ← hn P h0, ← hm P h0]
      simp only [comp_apply, map_neg, xCoord_neg₆ (φ P)] at h₁ h₂
      rw [map_add, map_add, (div_eq_iff h₁.1).1 h₁.2.symm, (div_eq_iff h₂.1).1 h₂.2.symm]
      exact ⟨mul_ne_zero h₁.1 h₂.1, (div_eq_iff (mul_ne_zero h₁.1 h₂.1)).2 (by ring)⟩
  have hlim := ht.tendsto_cofinite.comp ((tendsto_xCoord_cofinite _).comp (tendsto_cofinite_of_ker φ))
  have hS : ∀ᶠ x in cofinite, ∃ P, xc P = x ∧ φ P ≠ 0 ∧
      d.eval (xc P) ≠ 0 ∧ r.eval (xc P) / d.eval (xc P) = t (xc (φ P)) := by
    filter_upwards [eventually_exists_xCoord_eq (W.baseChange (AlgebraicClosure K)),
      ((h₀.and hr).image xc).compl_mem_cofinite] with x ⟨P, _, hP⟩ hx
    exact ⟨P, hP, not_not.1 fun h => hx ⟨P, h, hP⟩⟩
  have hS' := eventually_exists_eval_div r d hS (fun _ ⟨_, e, h⟩ => e ▸ h.2.1) fun hf => by
    obtain ⟨P, h₁, h₂, h₃⟩ := (((tendsto_xCoord_cofinite _).eventually hS).and
      ((hlim.eventually hf.compl_mem_cofinite).and hr)).exists
    exact h₂ ⟨_, h₁, h₃.2⟩
  refine AddMonoidHom.range_eq_top.1 (eq_top_of_cofinite ?_)
  filter_upwards [(ht.tendsto_cofinite.comp (tendsto_xCoord_cofinite _)).eventually hS',
    eventually_cofinite_ne 0] with Q ⟨_, ⟨P, rfl, h0, _, h₁⟩, h₂⟩ hQ
  obtain h | h := eq_or_eq_neg hQ h0 (ht (h₂.symm.trans h₁))
  exacts [⟨P, h.symm⟩, ⟨-P, (map_neg φ P).trans h.symm⟩]

theorem IsIsogeny.surjective : Surjective φ :=
  surjective_of_xCoord_mem_ratFun hφ.mem_ratFun.1 hφ.mem_ratFun.2.2

lemma IsIsogeny.map_ptMap (σ : AlgebraicClosure K →ₐ[K] AlgebraicClosure K) (P) :
    φ (ptMap W σ P) = ptMap W' σ (φ P) := by
  obtain ⟨p, q, p', q', h⟩ := hφ
  refine (AddSubgroup.eq_top_iff' _).1 (eq_top_of_cofinite
    (H := (φ.comp (ptMap W σ)).eqLocus ((ptMap W' σ).comp φ)) ?_) P
  have e P (p : MvPolynomial (Fin 2) K) : MvPolynomial.aeval ![xc (ptMap W σ P), yc (ptMap W σ P)] p
      = σ (MvPolynomial.aeval ![xc P, yc P] p) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr! with i
    fin_cases i <;> simp
  filter_upwards [h, (ptMap_injective σ).tendsto_cofinite.eventually h] with P h₁ h₂
  exact pt_ext h₂.2.2.1 ((map_ne_zero_iff _ (ptMap_injective σ)).2 h₁.2.2.1)
    (h₂.2.2.2.1.trans (by simp [e, h₁.2.2.2.1, -xCoord_ptMap, -yCoord_ptMap, xCoord_ptMap σ (φ P)]))
    (h₂.2.2.2.2.trans (by simp [e, h₁.2.2.2.2, -xCoord_ptMap, -yCoord_ptMap, yCoord_ptMap σ (φ P)]))

omit hφ in
lemma exists_ptEquiv {γ : VariableChange K} (h : γ • W = W') :
    ∃ e : Pt W' (AlgebraicClosure K) ≃+ Pt W (AlgebraicClosure K), ∀ P ≠ 0,
      xc (e P) = (γ.u ^ 2 : K) • xc P + algebraMap K _ γ.r ∧
        yc (e P) = (γ.u ^ 3 : K) • yc P + (γ.u ^ 2 * γ.s : K) • xc P + algebraMap K _ γ.t := by
  have := exists_pointEquiv (W.map (algebraMap K (AlgebraicClosure K))) (γ.map (algebraMap K _))
  rw [map_variableChange, h] at this
  simpa [Algebra.smul_def] using! this

lemma IsIsogeny.smul (γ γ' : VariableChange K) : ∃ ψ, IsIsogeny (γ • W) (γ' • W') ψ := by
  obtain ⟨e, he⟩ := exists_ptEquiv (rfl : γ • W = _)
  obtain ⟨e', he'⟩ := exists_ptEquiv (inv_smul_smul γ' W')
  generalize γ'⁻¹ = δ at he'
  obtain ⟨p₁, q₁, p₂, q₂, h⟩ := hφ
  let s : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K := MvPolynomial.aeval
    ![(γ.u ^ 2 : K) • .X 0 + .C γ.r, (γ.u ^ 3 : K) • .X 1 + (γ.u ^ 2 * γ.s : K) • .X 0 + .C γ.t]
  have hs P (P0 : P ≠ 0) p : MvPolynomial.aeval ![xc P, yc P] (s p) =
      MvPolynomial.aeval ![xc (e P), yc (e P)] p := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr! with i
    fin_cases i <;> simp [he P P0]
  refine ⟨e'.toAddMonoidHom.comp (φ.comp e), s ((δ.u ^ 2 : K) • p₁ + δ.r • q₁), s q₁,
    s ((δ.u ^ 3 : K) • p₂ * q₁ + (δ.u ^ 2 * δ.s : K) • p₁ * q₂ + δ.t • q₁ * q₂), s (q₁ * q₂), ?_⟩
  filter_upwards [e.injective.tendsto_cofinite.eventually h, eventually_cofinite_ne 0]
    with P ⟨h₁, h₂, h₀, hx, hy⟩ P0
  simp [hs P P0, he' _ h₀, Algebra.smul_def, h₀, h₁, h₂, hx, hy]
  constructor <;> field_simp

section Finite
variable [Fintype K]
omit hφ

variable (W) in
noncomputable abbrev frob := ptMap W (FiniteField.frobeniusAlgHom K (AlgebraicClosure K))

lemma pow_card_eq_iff {x : AlgebraicClosure K} :
    x ^ Fintype.card K = x ↔ x ∈ (algebraMap K _).range := by
  refine ⟨fun h => Splits.mem_range_of_isRoot (f := X ^ Fintype.card K - X) ?_
    (FiniteField.X_pow_card_sub_X_ne_zero K Fintype.one_lt_card) (by simp [h]), ?_⟩
  · rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X,
      FiniteField.X_pow_card_sub_X_natDegree_eq K Fintype.one_lt_card]
    rfl
  · rintro ⟨x, rfl⟩
    rw [← map_pow, FiniteField.pow_card]

lemma surjective_frob_sub : Surjective (frob W - AddMonoidHom.id _ : Pt W _ →+ _) := by
  have h : ∀ᶠ P in cofinite, xc (frob W P) ≠ xc P :=
    ((tendsto_xCoord_cofinite _).eventually (Set.finite_range (algebraMap K _)).compl_mem_cofinite).mono
      fun P h e => h (pow_card_eq_iff.1 ((xCoord_ptMap ..).symm.trans e))
  have h₀ := h.mono fun P h e => h (congrArg xc (sub_eq_zero.1 e))
  let d : MvPolynomial (Fin 2) K := .X 0 ^ Fintype.card K - .X 0
  let n : MvPolynomial (Fin 2) K := .X 1 ^ Fintype.card K + .X 1 + .C W.a₁ * .X 0 + .C W.a₃
  refine surjective_of_xCoord_mem_ratFun ⟨n ^ 2 + .C W.a₁ * n * d - (.C W.a₂ + d + 2 * .X 0) * d ^ 2, d ^ 2,
    (h.and h₀).mono fun P ⟨h, h₀⟩ => ?_⟩ h₀
  have P0 : P ≠ 0 := fun e => h₀ (by simp [e])
  obtain ⟨l, m, h₁, h₂, -, h₃, -⟩ := chord ((map_ne_zero_iff _ (ptMap_injective _)).2 P0)
    (neg_ne_zero.2 P0) (neg_ne_zero.2 h₀) (by abel)
  simp [d, n, yCoord_neg P0, map_ofNat, -neg_sub] at h h₁ h₂ h₃ ⊢
  grind

lemma card_ker_frob_sub :
    Nat.card (frob W - AddMonoidHom.id _).ker = Nat.card W.toAffine.Point := by
  have : (frob W - AddMonoidHom.id _).ker = (incl _ W).range := by
    ext P
    simp only [AddMonoidHom.mem_ker, AddMonoidHom.sub_apply, AddMonoidHom.id_apply, sub_eq_zero]
    refine ⟨fun h => mem_range_ptMap _ (pow_card_eq_iff.1 ?_) (pow_card_eq_iff.1 ?_), ?_⟩
    · simpa using congrArg xc h
    · simpa using congrArg yc h
    · rintro ⟨Q, rfl⟩
      exact (ptMap_ptMap ..).trans (congrArg (ptMap W · Q) (Subsingleton.elim _ _))
  exact this ▸ Nat.card_congr (AddMonoidHom.ofInjective (ptMap_injective _)).toEquiv.symm

end Finite

theorem IsIsogeny.card_eq [Finite K] : Nat.card W.toAffine.Point = Nat.card W'.toAffine.Point := by
  cases nonempty_fintype K
  have := hφ.finite_ker
  rw [← card_ker_frob_sub, ← card_ker_frob_sub]
  exact card_ker_eq hφ.surjective (by ext; simp [hφ.map_ptMap]) surjective_frob_sub

end Map
