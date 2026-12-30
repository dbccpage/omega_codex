import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Forms.Basic

set_option autoImplicit false

open scoped MatrixGroups ModularForm DirectSum
open UpperHalfPlane hiding I σ
open Polynomial
open ModularForm (E₄ E₆ discriminant)

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Seeds.Symmetry

section Invariants

variable {G S T : Type*} [Group G] [CommRing S] [CommRing T] [IsDomain T]

structure IsLocallyFiniteAction (σ : G → S →+* S) : Prop where
  one : ∀ x, σ 1 x = x
  mul : ∀ g h x, σ (g * h) x = σ h (σ g x)
  finite : ∀ x, (Set.range fun g => σ g x).Finite

omit [Group G] in
theorem finite_orbit_add (σ : G → S →+* S) (x y : S) (hx : (Set.range fun g => σ g x).Finite)
    (hy : (Set.range fun g => σ g y).Finite) : (Set.range fun g => σ g (x + y)).Finite :=
  (hx.image2 (· + ·) hy).subset <| Set.range_subset_iff.mpr fun g =>
    ⟨_, ⟨g, rfl⟩, _, ⟨g, rfl⟩, (map_add _ _ _).symm⟩

variable {σ : G → S →+* S} {φ ψ : S →+* T}

omit [Group G] [IsDomain T] in
theorem map_eq_of_invariant (h : ∀ x, (∀ g, σ g x = x) → φ x = ψ x) (P : S[X])
    (hP : ∀ g, P.map (σ g) = P) : P.map φ = P.map ψ := by
  ext n
  simpa using h (P.coeff n) fun g => by rw [← coeff_map, hP]

namespace IsLocallyFiniteAction

theorem exists_eq (hσ : IsLocallyFiniteAction σ) (h : ∀ x, (∀ g, σ g x = x) → φ x = ψ x) (x : S) :
    ∃ g, φ x = ψ (σ g x) := by
  have hmem g y (hy : y ∈ (hσ.finite x).toFinset) : σ g y ∈ (hσ.finite x).toFinset := by
    rw [Set.Finite.mem_toFinset] at *
    obtain ⟨g', rfl⟩ := hy
    exact ⟨_, hσ.mul _ _ _⟩
  have hP := map_eq_of_invariant h (∏ y ∈ (hσ.finite x).toFinset, (X - C y)) fun g => by
    rw [Polynomial.map_prod]
    refine Finset.prod_nbij' (σ g) (σ g⁻¹) (hmem _) (hmem _) ?_ ?_ ?_ <;> simp [← hσ.mul, hσ.one]
  have h0 := congrArg (fun P => P.eval (φ x) = 0) hP
  simp only [Polynomial.map_prod, eval_prod, Finset.prod_eq_zero_iff, Polynomial.map_sub, map_X, map_C,
    eval_sub, eval_X, eval_C, sub_eq_zero, Set.Finite.mem_toFinset, Set.exists_range_iff] at h0
  exact h0.mp ⟨1, by rw [hσ.one]⟩

theorem polynomial (hσ : IsLocallyFiniteAction σ) : IsLocallyFiniteAction fun g => mapRingHom (σ g) where
  one P := by ext; simp [hσ.one]
  mul g h P := by ext; simp [hσ.mul]
  finite P := P.induction_on' (finite_orbit_add _) fun n x =>
    ((hσ.finite x).image (monomial n)).subset <|
      Set.range_subset_iff.mpr fun g => ⟨_, ⟨g, rfl⟩, by simp⟩

theorem exists_forall_eq (hσ : IsLocallyFiniteAction σ) (h : ∀ x, (∀ g, σ g x = x) → φ x = ψ x)
    {ι : Type*} [Finite ι] (x : ι → S) : ∃ g, ∀ i, φ (x i) = ψ (σ g (x i)) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  obtain ⟨g, hg⟩ := hσ.polynomial.exists_eq (φ := mapRingHom φ) (ψ := mapRingHom ψ)
    (map_eq_of_invariant h) (∑ i, monomial (e i) (x i))
  exact ⟨g, fun i => by simpa [coeff_monomial, he.eq_iff] using congrArg (coeff · (e i)) hg⟩

end IsLocallyFiniteAction

end Invariants

variable {R : Subring ℂ} {k k' : ℤ} {f g : ℍ → ℂ} {c : ℂ}

variable (R) in
def forms (k : ℤ) : AddSubgroup (ℍ → ℂ) where
  carrier := {f | IsFormOver R k f}
  zero_mem' := IsFormOver.zero
  add_mem' := IsFormOver.add
  neg_mem' := IsFormOver.neg

instance instGradedMonoidIntForallUpperHalfPlaneComplexAddSubgroupForms : SetLike.GradedMonoid (forms R) where
  one_mem := IsFormOver.one
  mul_mem _ _ _ _ := IsFormOver.mul

def slashForm (γ : SL(2, ℤ)) (k : ℤ) : forms R k →+ forms R k :=
  .mk' (fun f => ⟨f.1 ∣[k] γ, IsFormOver.slash f.2 γ⟩) fun _ _ =>
    Subtype.ext (SlashAction.add_slash _ _ _ _)

def slashRingHom (γ : SL(2, ℤ)) : (⨁ k, forms R k) →+* ⨁ k, forms R k :=
  DirectSum.toSemiring (fun k => (DirectSum.of (fun k => forms R k) k).comp (slashForm γ k))
    (congrArg (DirectSum.of (fun k => forms R k) 0) (Subtype.ext (ModularForm.is_invariant_one γ)))
    fun f g => by
      simp only [AddMonoidHom.comp_apply, DirectSum.of_mul_of]
      exact congrArg _ (Subtype.ext (ModularForm.mul_slash_SL2 _ _ _ _ _))

theorem slashRingHom_of (γ : SL(2, ℤ)) (f : forms R k) :
    slashRingHom γ (.of _ k f) = .of (fun k => forms R k) k (slashForm γ k f) :=
  DirectSum.toSemiring_of _ _ _ _ _

theorem slashRingHom_apply (γ : SL(2, ℤ)) (x : ⨁ k, forms R k) (k : ℤ) :
    (slashRingHom γ x k).1 = (x k).1 ∣[k] γ := by
  have : slashRingHom γ x = DirectSum.map (slashForm γ) x := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of k f => rw [slashRingHom_of, DirectSum.map_of]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  rw [this]; rfl

theorem isLocallyFiniteAction_slashRingHom : IsLocallyFiniteAction (slashRingHom (R := R)) where
  one x := by ext k : 2; rw [slashRingHom_apply, SlashAction.slash_one]
  mul g h x := by ext k : 2; simp only [slashRingHom_apply, SlashAction.slash_mul]
  finite x := by
    refine x.induction_on (by simp) (fun k f => ?_) (finite_orbit_add _)
    exact (((IsFormOver.finite f.2).preimage Subtype.val_injective.injOn).image
      (DirectSum.of (fun k => forms R k) k)).subset <|
        Set.range_subset_iff.mpr fun γ => ⟨slashForm γ k f, ⟨γ, rfl⟩, (slashRingHom_of γ f).symm⟩

theorem levelOne_induction (hF : FormFacts R) {p : (ℍ → ℂ) → Prop}
    (monomial : ∀ a b : ℕ, 4 * (a : ℤ) + 6 * b = k → p (⇑E₄ ^ a * ⇑E₆ ^ b)) (zero : p 0)
    (add : ∀ f g, IsFormOver R k f → IsFormOver R k g → p f → p g → p (f + g))
    (smul : ∀ c ∈ R, ∀ f, IsFormOver R k f → p f → p (c • f))
    (hf : IsFormOver R k f) (h : ∀ γ : SL(2, ℤ), f ∣[k] γ = f) : p f := by
  refine And.right (Submodule.span_induction (p := fun f _ => IsFormOver R k f ∧ p f) ?_ ⟨.zero, zero⟩
    (fun f g _ _ hf hg => ⟨hf.1.add hg.1, add f g hf.1 hg.1 hf.2 hg.2⟩)
    (fun (c : R) f _ hf => ⟨hf.1.smul c.2, smul c c.2 f hf.1 hf.2⟩) (hF.levelOne k f hf h))
  rintro _ ⟨a, b, rfl, rfl⟩
  exact ⟨(hF.four.pow a).mul (hF.six.pow b), monomial a b rfl⟩

theorem isFormOver_discriminant (hF : FormFacts R) (h6 : (6 : ℂ)⁻¹ ∈ R) :
    IsFormOver R 12 discriminant := by
  rw [show discriminant = (27 * 6⁻¹ ^ 6 : ℂ) • (⇑E₄ ^ 3 - ⇑E₆ ^ 2) by
    ext τ; simp [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]; ring]
  exact ((hF.four.pow 3).sub (hF.six.pow 2)).smul (mul_mem (ofNat_mem R 27) (pow_mem h6 6))

theorem slash_toReal_apply (k : ℤ) (f : ℍ → ℂ) (χ : SL(2, ℚ)) (τ : ℍ) :
    (f ∣[k] toReal χ) τ = f (toReal χ • τ) * denom (toReal χ) τ ^ (-k) := by
  simp [ModularForm.slash_apply, UpperHalfPlane.σ]

variable {T K : Type*} [CommRing T] [Field K] {ι : ℂ →+* T} {φ ψ : ℤ → (ℍ → ℂ) → T}

variable (R) in
structure IsFormHom (ι : ℂ →+* T) (φ : ℤ → (ℍ → ℂ) → T) : Prop where
  const : ∀ {c}, c ∈ R → φ 0 (fun _ => c) = ι c
  add : ∀ {k f g}, IsFormOver R k f → IsFormOver R k g → φ k (f + g) = φ k f + φ k g
  mul : ∀ {k k' f g}, IsFormOver R k f → IsFormOver R k' g → φ (k + k') (f * g) = φ k f * φ k' g

theorem isFormHom_eval (ι : ℂ →+* T) (τ : ℍ) : IsFormHom R ι fun _ f => ι (f τ) :=
  ⟨fun _ => rfl, fun _ _ => map_add _ _ _, fun _ _ => map_mul _ _ _⟩

namespace IsFormHom

theorem zero (h : IsFormHom R ι φ) : φ k 0 = 0 := by simpa using h.add (k := k) .zero .zero

theorem one (h : IsFormHom R ι φ) : φ 0 1 = 1 := (h.const R.one_mem).trans ι.map_one

theorem smul (h : IsFormHom R ι φ) (hc : c ∈ R) (hf : IsFormOver R k f) :
    φ k (c • f) = ι c * φ k f := by
  rw [← h.const hc, ← h.mul (.const hc) hf, zero_add]; rfl

theorem pow (h : IsFormHom R ι φ) (hf : IsFormOver R k f) (n : ℕ) : φ (k * n) (f ^ n) = φ k f ^ n := by
  induction n with
  | zero => simpa using h.one
  | succ n ih => rw [Nat.cast_succ, mul_add_one, pow_succ, h.mul (hf.pow n) hf, ih, pow_succ]

theorem monomial (h : IsFormHom R ι φ) (hF : FormFacts R) {a b : ℕ} (hk : 4 * (a : ℤ) + 6 * b = k) :
    φ k (⇑E₄ ^ a * ⇑E₆ ^ b) = φ 4 E₄ ^ a * φ 6 E₆ ^ b := by
  rw [← hk, h.mul (hF.four.pow a) (hF.six.pow b), h.pow hF.four, h.pow hF.six]

theorem cube_eq (h : IsFormHom R ι φ) (hF : FormFacts R) (h6 : (6 : ℂ)⁻¹ ∈ R) :
    φ 4 E₄ ^ 3 = φ 6 E₆ ^ 2 + 1728 * φ 12 discriminant := by
  have hΔ := isFormOver_discriminant hF h6
  rw [← h.pow hF.four, ← h.pow hF.six, ← map_ofNat ι 1728, ← h.smul (ofNat_mem R 1728) hΔ]
  refine Eq.trans (congrArg (φ 12) ?_) (h.add (k := 12) (hF.six.pow 2) (hΔ.smul (ofNat_mem R 1728)))
  ext τ; simp [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]; ring

theorem scale {ι : ℂ →+* K} {φ : ℤ → (ℍ → ℂ) → K} (h : IsFormHom R ι φ) {d : K} (hd : d ≠ 0) :
    IsFormHom R ι fun k f => d ^ (-k) * φ k f where
  const hc := by simpa using h.const hc
  add hf hg := by rw [h.add hf hg, mul_add]
  mul hf hg := by rw [h.mul hf hg, neg_add, zpow_add₀ hd]; ring

theorem hecke (h : IsFormHom R ι φ) {χ : SL(2, ℚ)}
    (hχ : ∀ {k f}, IsFormOver R k f → IsFormOver R k (f ∣[k] toReal χ)) :
    IsFormHom R ι fun k f => φ k (f ∣[k] toReal χ) where
  const hc := by rw [← h.const hc]; congr 1; ext τ; simp [slash_toReal_apply]
  add hf hg := by rw [SlashAction.add_slash, h.add (hχ hf) (hχ hg)]
  mul hf hg := by rw [← h.mul (hχ hf) (hχ hg)]; simp [ModularForm.mul_slash]

def toRingHom (h : IsFormHom R ι φ) : (⨁ k, forms R k) →+* T :=
  DirectSum.toSemiring (fun k => .mk' (fun f => φ k f.1) fun f g => h.add f.2 g.2) h.one
    fun f g => h.mul f.2 g.2

theorem toRingHom_of (h : IsFormHom R ι φ) (f : forms R k) : h.toRingHom (.of _ k f) = φ k f.1 :=
  DirectSum.toSemiring_of _ _ _ _ _

theorem exists_slash_eq [IsDomain T] (hφ : IsFormHom R ι φ) (hψ : IsFormHom R ι ψ) (hF : FormFacts R)
    (h4 : φ 4 E₄ = ψ 4 E₄) (h6 : φ 6 E₆ = ψ 6 E₆) {α : Type*} [Finite α] {k : α → ℤ} {f : α → ℍ → ℂ}
    (hf : ∀ a, IsFormOver R (k a) (f a)) :
    ∃ γ : SL(2, ℤ), ∀ a, φ (k a) (f a) = ψ (k a) (f a ∣[k a] γ) := by
  classical
  refine (isLocallyFiniteAction_slashRingHom.exists_forall_eq (φ := hφ.toRingHom) (ψ := hψ.toRingHom)
    (fun x hx => ?_) fun a => .of _ (k a) ⟨f a, hf a⟩).imp fun γ h a => ?_
  · rw [← DirectSum.sum_support_of x, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [toRingHom_of, toRingHom_of]
    exact levelOne_induction hF (p := fun f => φ k f = ψ k f)
      (fun a b hk => by rw [hφ.monomial hF hk, hψ.monomial hF hk, h4, h6]) (hφ.zero.trans hψ.zero.symm)
      (fun f g hf hg h h' => by rw [hφ.add hf hg, hψ.add hf hg, h, h'])
      (fun c hc f hf h => by rw [hφ.smul hc hf, hψ.smul hc hf, h]) (x k).2
      fun γ => by rw [← slashRingHom_apply, hx]
  · have := h a
    rwa [slashRingHom_of, toRingHom_of, toRingHom_of] at this

end IsFormHom

theorem exists_polynomial (hF : FormFacts R) (h6 : (6 : ℂ)⁻¹ ∈ R) (ι : ℂ →+* T) (hk : 4 ∣ k)
    (hf : IsFormOver R k f) (h : ∀ γ : SL(2, ℤ), f ∣[k] γ = f) :
    ∃ P : T[X], ∀ φ, IsFormHom R ι φ → φ 12 discriminant = 1 → φ k f = P.eval (φ 4 E₄) := by
  refine levelOne_induction hF (p := fun f => ∃ P : T[X], ∀ φ, IsFormHom R ι φ →
    φ 12 discriminant = 1 → φ k f = P.eval (φ 4 E₄)) (fun a b hab => ?_) ?_ ?_ ?_ hf h
  · obtain ⟨b, rfl⟩ : 2 ∣ b := by omega
    exact ⟨X ^ a * (X ^ 3 - C 1728) ^ b, fun φ hφ hΔ => by
      rw [hφ.monomial hF hab]; simp [hφ.cube_eq hF h6, hΔ, pow_mul]⟩
  · exact ⟨0, fun φ hφ _ => by rw [hφ.zero, eval_zero]⟩
  · rintro f g hf hg ⟨P, hP⟩ ⟨Q, hQ⟩
    exact ⟨P + Q, fun φ hφ hΔ => by rw [hφ.add hf hg, hP φ hφ hΔ, hQ φ hφ hΔ, eval_add]⟩
  · rintro c hc f hf ⟨P, hP⟩
    exact ⟨C (ι c) * P, fun φ hφ hΔ => by rw [hφ.smul hc hf, hP φ hφ hΔ, eval_C_mul]⟩

theorem finite_pow_eq {n : ℕ} (hn : 0 < n) (a : K) : {x : K | x ^ n = a}.Finite :=
  (nthRoots n a).finite_toSet.subset fun _ => (mem_nthRoots hn).mpr

theorem finite_zeros [IsAlgClosed K] (hF : FormFacts R) (h6 : (6 : ℂ)⁻¹ ∈ R) (ι : ℂ →+* K)
    (hf : IsFormOver R k f) (h : ∀ γ : SL(2, ℤ), f ∣[k] γ = f) (h0 : f ≠ 0) :
    ∃ Z : Set (K × K), Z.Finite ∧
      ∀ φ, IsFormHom R ι φ → φ 12 discriminant = 1 → φ k f = 0 → (φ 4 E₄, φ 6 E₆) ∈ Z := by
  have h2 := hf.mul hf
  obtain ⟨P, hP⟩ := exists_polynomial hF h6 ι (by omega) (h2.mul h2)
    fun γ => by simp only [ModularForm.mul_slash_SL2, h]
  have hroot φ (hφ : IsFormHom R ι φ) (hΔ : φ 12 discriminant = 1) :
      P.IsRoot (φ 4 E₄) ↔ φ k f = 0 := by
    rw [IsRoot, ← hP φ hφ hΔ, hφ.mul h2 h2, hφ.mul hf hf, mul_self_eq_zero, mul_self_eq_zero]
  have hP0 : P ≠ 0 := by
    rintro rfl
    refine h0 (funext fun τ => ?_)
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (ι (discriminant τ)) (n := 12) (by norm_num)
    have hd0 : d ≠ 0 := by
      rintro rfl
      exact ModularForm.discriminant_ne_zero τ (by simpa using hd.symm)
    have := (hroot _ ((isFormHom_eval ι τ).scale hd0) (by simp [← hd, zpow_ofNat, hd0])).mp (by simp)
    simpa [zpow_ne_zero k hd0] using this
  refine ⟨_, (finite_setOfPred_isRoot hP0).biUnion fun x _ =>
    (finite_pow_eq two_pos (x ^ 3 - 1728)).image (Prod.mk x), fun φ hφ hΔ hz => ?_⟩
  exact Set.mem_biUnion ((hroot φ hφ hΔ).mpr hz) ⟨_, by simp [hφ.cube_eq hF h6, hΔ], rfl⟩

end MainClauses.AnabelianReciprocity.ProP.Seeds.Symmetry
