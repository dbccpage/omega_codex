import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.Parameters

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
open Submodule TensorProduct

variable {k C E E' B B' P L : Type} [Field k] [Field C] [Algebra k C] [Field E] [Algebra k E] [Field E'] [Algebra k E']
  [Field L] [Algebra k L] [Group P] [MulSemiringAction P E] [MulSemiringAction P E']

structure IsEquivariantGraph (P : Type) {A A' : Type} [CommRing A] [Algebra k A] [CommRing A'] [Algebra k A']
    [SMul P A] [SMul P A'] (G : Subalgebra k (A × A')) : Prop where
  eq_zero {y} : (0, y) ∈ G → y = 0
  smul_mem (γ : P) {x} : x ∈ G → γ • x ∈ G

theorem IsEquivariantGraph.unique {P A A' : Type} [CommRing A] [Algebra k A] [CommRing A'] [Algebra k A'] [SMul P A]
    [SMul P A'] {G : Subalgebra k (A × A')} (h : IsEquivariantGraph P G) {x y z} (hy : (x, y) ∈ G) (hz : (x, z) ∈ G) :
    y = z :=
  sub_eq_zero.1 (h.1 (by simpa using sub_mem hy hz))

theorem IsEquivariantGraph.exists_algHom {G : Subalgebra k (E × E')} (h : IsEquivariantGraph P G) {t : E} {t' : E'}
    [ht : IsParameter k t] (ht' : Transcendental k t') (mem : (t, t') ∈ G) (φ : L →ₐ[k] E)
    (hφ : ∀ x, φ x ∈ IntermediateField.adjoin k (Prod.fst '' (G : Set (E × E')))) :
    ∃ θ : L →ₐ[k] E', ∀ (γ : P) x y, γ • φ x = φ y → γ • θ x = θ y := by
  have poly (a : Algebra.adjoin k {t}) : ∃ y, (a.1, y) ∈ G ∧ (y = 0 → a = 0) := by
    obtain ⟨f, hf⟩ := Algebra.adjoin_eq_exists_aeval k t a
    refine ⟨f.aeval t', ?_, fun e => Subtype.ext (by simp [← hf, transcendental_iff.1 ht' f e])⟩
    simpa [← hf, Polynomial.aeval_prod_apply] using
      Algebra.adjoin_singleton_le mem (Polynomial.aeval_mem_adjoin_singleton k (p := f) _)
  have ne {d} (hd : d ∈ G) (d0 : d.1 ≠ 0) : d.2 ≠ 0 := fun e => by
    obtain ⟨x, adjoin, a, a0, ha⟩ := (IntermediateField.isAlgebraic_adjoin_iff.1
      (ht.isAlgebraic.1 d.1)).exists_nonzero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero d0)
    obtain ⟨x, hx, rfl⟩ := Algebra.adjoin_singleton_le (S := ⟨(G.map (.fst k E E')).toSubsemiring,
      fun a => ⟨_, (poly a).choose_spec.1, rfl⟩⟩) ⟨d, hd, rfl⟩ adjoin
    obtain ⟨y, hy, zero⟩ := poly a
    exact a0 (zero (h.unique hy (by convert mul_mem hd hx using 1; exact Prod.ext ha.symm (by simp [e]))))
  let G' : Subalgebra k (E × E') :=
    { carrier := {x | ∃ d ∈ G, d.1 ≠ 0 ∧ d * x ∈ G}
      algebraMap_mem' c := ⟨1, one_mem _, one_ne_zero, mul_mem (one_mem _) (G.algebraMap_mem c)⟩
      mul_mem' := fun ⟨d, a, b, c⟩ ⟨d', a', b', c'⟩ =>
        ⟨_, mul_mem a a', mul_ne_zero b b', by rw [mul_mul_mul_comm]; exact mul_mem c c'⟩
      add_mem' := fun ⟨d, a, b, c⟩ ⟨d', a', b', c'⟩ =>
        ⟨_, mul_mem a a', mul_ne_zero b b', by convert add_mem (mul_mem a' c) (mul_mem a c') using 1; ring⟩ }
  have h' : IsEquivariantGraph P G' :=
    ⟨fun ⟨d, a, b, c⟩ => (mul_eq_zero.1 (h.1 (by simpa [Prod.mul_def] using c))).resolve_left (ne a b),
      fun γ _ ⟨d, a, b, c⟩ => ⟨_, h.2 γ a, (smul_ne_zero_iff_ne γ).2 b, by simpa using h.2 γ c⟩⟩
  have (x : L) : ∃ y, (φ x, y) ∈ G' := by
    obtain ⟨_, h₁, _, h₂, e⟩ := IntermediateField.mem_adjoin_iff_div.1 (hφ x)
    obtain ⟨a, ha, rfl⟩ := (Algebra.adjoin_eq (G.map (.fst k E E'))).le h₁
    obtain ⟨d, hd, rfl⟩ := (Algebra.adjoin_eq (G.map (.fst k E E'))).le h₂
    by_cases d0 : d.1 = 0
    · exact ⟨0, by simp [e, d0, Prod.mk_zero_zero]⟩
    · exact ⟨a.2 / d.2, d, hd, d0, by simpa [e, Prod.mul_def, mul_div_cancel₀, d0, ne hd d0] using ha⟩
  choose θ hθ using this
  have eq {x z} (hz : z ∈ G') (e : φ x = z.1) : θ x = z.2 := h'.unique (hθ x) (e ▸ hz)
  exact ⟨{ toFun := θ
           map_one' := eq (one_mem _) (map_one φ)
           map_zero' := eq (zero_mem _) (map_zero φ)
           map_mul' x y := eq (mul_mem (hθ x) (hθ y)) (map_mul φ x y)
           map_add' x y := eq (add_mem (hθ x) (hθ y)) (map_add φ x y)
           commutes' c := eq (G'.algebraMap_mem c) (φ.commutes c) }, fun γ x y e => (eq (h'.2 γ (hθ x)) e.symm).symm⟩

theorem nonempty_point [IsAlgClosed k] (A : Type) [CommRing A] [Nontrivial A] [Algebra k A] [Algebra.FiniteType k A] :
    Nonempty (A →ₐ[k] k) := by
  obtain ⟨I, _⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field I
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ I)
  exact ⟨IsAlgClosed.lift.comp (Ideal.Quotient.mkₐ k I)⟩

variable [IsAlgClosed k] [CommRing B'] [Algebra C B'] [Algebra k B'] [IsScalarTower k C B'] [MulSemiringAction P B']
  [SMulCommClass P C B'] [SMulCommClass P k E'] {j' : E' →ₐ[k] B'} (conj' : ∀ (γ : P) y, j' (γ • y) = γ • j' y)
  (disjoint : ∀ {ι : Type} {x : ι → E'}, LinearIndependent k x → LinearIndependent C (j' ∘ x))
include conj' disjoint

theorem exists_specialization {ι : Type} [Finite ι] {b : ι → B'} (hb : ∀ i, b i ∈ span C (Set.range j')) {i₀ i₁ : ι}
    (independent : LinearIndependent C ![b i₀, b i₁]) : ∃ (G : Subalgebra k (B' × E')) (y : ι → E'),
      IsEquivariantGraph P G ∧ (∀ i, (b i, y i) ∈ G) ∧ y i₀ ≠ 0 ∧ ∀ c : k, y i₁ ≠ c • y i₀ := by
  classical
  obtain ⟨κ, e⟩ := Module.Free.exists_basis k E'
  let f := Finsupp.linearCombination C (j' ∘ e)
  have repr y : f ((e.repr y).mapRange (algebraMap k C) (map_zero _)) = j' y := by
    conv_rhs => rw [← e.linearCombination_repr y]
    simp [f, Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index, map_finsuppSum, -Module.Basis.linearCombination_repr]
  choose c hc using fun i => (span_le (p := f.range)).2 (Set.range_subset_iff.2 fun y => ⟨_, repr y⟩) (hb i)
  obtain ⟨ρ, hρ⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (disjoint e.linearIndependent))
  replace hρ x : ρ (f x) = x := LinearMap.congr_fun hρ x
  obtain ⟨l, hl⟩ := (Finsupp.ne_iff (f := c i₀) (g := 0)).1 fun h => independent.ne_zero 0 (by simp [← hc, h])
  obtain ⟨m, hm⟩ := (Finsupp.ne_iff (f := -c i₁ l • c i₀ + c i₀ l • c i₁) (g := 0)).1 fun h =>
    hl (LinearIndependent.pair_iff.1 independent (-c i₁ l) _ (by simpa [hc] using congrArg f h)).2
  let A := Algebra.adjoin k (insert (-c i₁ l * c i₀ m + c i₀ l * c i₁ m)⁻¹ (⋃ i, Set.range (c i)))
  have : Algebra.FiniteType k A := .adjoin_of_finite ((Set.finite_iUnion fun i => (c i).finite_range).insert _)
  obtain ⟨s⟩ := nonempty_point (k := k) A
  let a i l : A := ⟨c i l, Algebra.subset_adjoin (.inr (Set.mem_iUnion.2 ⟨i, l, rfl⟩))⟩
  have minor := (IsUnit.of_mul_eq_one (a := -a i₁ l * a i₀ m + a i₀ l * a i₁ m) ⟨_, Algebra.subset_adjoin (.inl rfl)⟩
    (Subtype.ext (mul_inv_cancel₀ hm))).map s |>.ne_zero
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : A ⊗[k] E' →ₐ[k] B' × E', ∀ a y, Φ (a ⊗ₜ y) = (a.1 • j' y, s a • y) :=
    ⟨Algebra.TensorProduct.productMap (((IsScalarTower.toAlgHom k C B').comp A.val).prod ((Algebra.ofId k E').comp s))
      (j'.prod (.id k E')), by simp [Algebra.smul_def]⟩
  have coeff {x} (hx : x ∈ Φ.range) (l) (a : A) (ha : ρ x.1 l = a) : e.repr x.2 l = s a := by
    obtain ⟨z, rfl⟩ := Φ.mem_range.1 hx
    obtain ⟨S, rfl⟩ := exists_finset z
    obtain rfl : a = ∑ z ∈ S, e.repr z.2 l • z.1 := Subtype.ext <| by
      simp [← ha, hΦ, Prod.fst_sum, ← repr, hρ]
      simp [Algebra.smul_def, mul_comm]
    simp [hΦ, Prod.snd_sum, mul_comm]
  have (i : ι) : ∃ y, (b i, y) ∈ Φ.range := by
    refine ⟨_, Φ.mem_range.2 ⟨∑ l ∈ (c i).support, a i l ⊗ₜ e l, Prod.ext ?_ rfl⟩⟩
    simp only [map_sum, hΦ, Prod.fst_sum]
    exact hc i
  choose y hy using this
  simp only [map_add, map_mul, map_neg, ← fun i l => coeff (hy i) l (a i l) (by simp [← hc, hρ, a])] at minor
  refine ⟨Φ.range, y, ⟨fun h => e.ext_elem fun l => by simpa using coeff h l 0 (by simp), fun γ x hx => ?_⟩, hy,
    fun h => by simp [h] at minor, fun c h => minor (by simp [h]; ring)⟩
  obtain ⟨z, rfl⟩ := Φ.mem_range.1 hx
  obtain ⟨S, rfl⟩ := exists_finset z
  exact ⟨∑ z ∈ S, z.1 ⊗ₜ (γ • z.2), by simp [hΦ, Finset.smul_sum, conj', smul_comm γ (_ : C), smul_comm γ (_ : k)]⟩

variable [CommRing B] [Algebra C B] [Algebra k B] [IsScalarTower k C B] [MulSemiringAction P B] [SMulCommClass P C B]
  {j : E →ₐ[k] B} (conj : ∀ (γ : P) y, j (γ • y) = γ • j y)
include conj

omit conj' disjoint [IsAlgClosed k] [SMulCommClass P k E'] in
theorem IsEquivariantGraph.exists_dehomogenization {S : Subalgebra k (B' × E')} (hS : IsEquivariantGraph P S)
    {Γ : Submodule C (B × B')} (stable : ∀ γ : P, ∀ x ∈ Γ, γ • x ∈ Γ) (relations : ∀ (m : ℕ) y, (0, y) ∈ Γ ^ m → y = 0)
    {b₀ : B'} {y₀ : E'} (unit : (1, b₀) ∈ Γ) (hy : (b₀, y₀) ∈ S) (y0 : y₀ ≠ 0) (inv : ∀ γ : P, γ • y₀ = y₀) :
    ∃ G : Subalgebra k (E × E'), IsEquivariantGraph P G ∧ ∀ x b y, (j x, b) ∈ Γ → (b, y) ∈ S → (x, y / y₀) ∈ G := by
  let Q (m : ℕ) (x : E × E') := ∃ b, (j x.1, b) ∈ Γ ^ m ∧ (b, x.2 * y₀ ^ m) ∈ S
  have mul {m n x z} : Q m x → Q n z → Q (m + n) (x * z) := fun ⟨b, h₁, h₂⟩ ⟨b', h₃, h₄⟩ =>
    ⟨b * b', by simpa [pow_add] using mul_mem_mul h₁ h₃, by simpa [pow_add, mul_mul_mul_comm] using mul_mem h₂ h₄⟩
  have raise {m x} (n) (h : Q m x) : Q (m + n) x := mul_one x ▸ mul h
    ⟨b₀ ^ n, by simpa using Γ.pow_mem_pow unit n, by simpa using pow_mem hy n⟩
  let G : Subalgebra k (E × E') :=
    { carrier := {x | ∃ m, Q m x}
      algebraMap_mem' c := ⟨0, algebraMap k B' c, mem_one.2 ⟨algebraMap k C c, by simp [← IsScalarTower.algebraMap_apply]⟩,
        by simpa using S.algebraMap_mem c⟩
      mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, mul h h'⟩
      add_mem' := fun ⟨m, h⟩ ⟨n, h'⟩ => by
        obtain ⟨b, h₁, h₂⟩ := raise n h
        obtain ⟨b', h₃, h₄⟩ := add_comm n m ▸ raise m h'
        exact ⟨m + n, b + b', by simpa using add_mem h₁ h₃, by simpa [add_mul] using add_mem h₂ h₄⟩ }
  have stable (γ : P) {m : ℕ} {x} (hx : x ∈ Γ ^ m) : γ • x ∈ Γ ^ m := by
    induction hx using Submodule.pow_induction_on_left' with
    | algebraMap c => exact mem_one.2 ⟨c, by simp⟩
    | add _ _ _ _ _ h h' => simpa using add_mem h h'
    | mem_mul x hx _ _ _ h => simpa [_root_.pow_succ'] using mul_mem_mul (stable γ x hx) h
  have hG : IsEquivariantGraph P G := ⟨fun ⟨m, b, h₁, h₂⟩ => by
      obtain rfl := relations m b (by simpa using h₁)
      simpa [y0] using hS.1 h₂,
    fun γ x ⟨m, b, h₁, h₂⟩ => ⟨m, γ • b, by simpa [conj] using stable γ h₁, by simpa [inv] using hS.2 γ h₂⟩⟩
  exact ⟨G, hG, fun x b y h h' => ⟨1, b, by simpa using h, by simpa [y0] using h'⟩⟩

theorem exists_algHom_of_relations {Γ : Submodule C (B × B')} (stable : ∀ γ : P, ∀ x ∈ Γ, γ • x ∈ Γ)
    (relations : ∀ (m : ℕ) y, (0, y) ∈ Γ ^ m → y = 0) (injective : ∀ x, (x, 0) ∈ Γ → x = 0) {t : E} [IsParameter k t]
    (independent : LinearIndependent C ![1, j t]) {s : Set E} (hs : s.Finite) (one : 1 ∈ s) (ht : t ∈ s)
    (total : ∀ x ∈ s, ∃ b ∈ span C (Set.range j'), (j x, b) ∈ Γ) (φ : L →ₐ[k] E)
    (hφ : ∀ x, φ x ∈ IntermediateField.adjoin k s) : ∃ θ : L →ₐ[k] E', ∀ (γ : P) x y, γ • φ x = φ y → γ • θ x = θ y := by
  have := hs.to_subtype
  choose b hb mem using fun x : s => total x x.2
  have unit : (1, b ⟨1, one⟩) ∈ Γ := by simpa using mem ⟨1, one⟩
  obtain ⟨S, y, hS, hy, y0, ratio⟩ := exists_specialization conj' disjoint hb (i₀ := ⟨1, one⟩) (i₁ := ⟨t, ht⟩) <|
    LinearIndependent.pair_iff.2 fun c d h => LinearIndependent.pair_iff.1 independent c d <| injective _ <| by
      simpa only [Prod.smul_mk, Prod.mk_add_mk, h] using Γ.add_mem (Γ.smul_mem c unit) (Γ.smul_mem d (mem ⟨t, ht⟩))
  have inv (γ : P) : γ • y ⟨1, one⟩ = y ⟨1, one⟩ := by
    refine hS.unique (x := γ • b ⟨1, one⟩) (hS.2 γ (hy ⟨1, one⟩)) ?_
    rw [sub_eq_zero.1 (relations 1 (γ • b ⟨1, one⟩ - b ⟨1, one⟩) (by simpa using sub_mem (stable γ _ unit) unit))]
    exact hy _
  obtain ⟨G, hG, gen⟩ := hS.exists_dehomogenization conj stable relations unit (hy _) y0 inv
  replace gen (x : s) := gen _ _ _ (mem x) (hy x)
  exact hG.exists_algHom (t := t) (t' := y ⟨t, ht⟩ / y ⟨1, one⟩) (transcendental_iff_notMem_range.2 fun ⟨c, hc⟩ =>
    ratio c (by rw [Algebra.smul_def, hc, div_mul_cancel₀ (y ⟨t, ht⟩) y0])) (gen ⟨t, ht⟩) φ
    fun x => SetLike.le_def.1 (IntermediateField.adjoin.mono k s (Prod.fst '' (G : Set (E × E')))
      fun x hx => ⟨_, gen ⟨x, hx⟩, rfl⟩) (hφ x)

end MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
