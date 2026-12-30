import Gln.GaussianModel.AllRanks.AmbientModel.ResidueFields.BoundedMatrices
import Gln.GaussianModel.MaassForms.AdicConstants.LargeMatrices.AllNumberFields
import Gln.GaussianModel.MaassForms.AdicConstants.Completion.FiniteExtension
import Gln.GaussianModel.MaassForms.AdicConstants.Completion.Embedding

noncomputable section
namespace Grand.Residue.Port
open Filter GaussianFoundations.Galois Maass Matrix Maass.Adic Adic.Scalars Module
open GaussianFoundations hiding Admissible SizeLe
open GaussianFoundations.Motives (Qbar)
open scoped Kronecker IntermediateField

variable [OnePrime] {σ : Scale} {ι : σ → Type} {k : Lin} [Tensor k]

theorem ordinary_pure {a : ∀ i, Matrix (ι i) (ι i) ℚ_[ℓ]} (h : Bounded a) (c : PadicAlgebraicClosure₂) : Finitary fun i => c • (a i).map (algebraMap ℚ_[ℓ] PadicAlgebraicClosure₂) :=
  ⟨h.smul_map c, (Coef.eventually_mem c).exists.imp fun 𝕜 m => .of_forall fun _ _ _ => mul_mem m (𝕜.algebraMap_mem _)⟩

@[elab_as_elim] theorem ordinary_induction {P : ∀ a : ∀ i, Matrix (ι i) (ι i) PadicAlgebraicClosure₂, Finitary a → Prop}
    (pure : ∀ (c : PadicAlgebraicClosure₂) (a : ∀ i, Matrix (ι i) (ι i) ℚ_[ℓ]) (h : Bounded a), P _ (ordinary_pure h c))
    (add : ∀ a b c h h' h'', (∀ᶠ i in σ.𝒰, c i = a i + b i) → P a h → P b h' → P c h'') {a} (h : Finitary a) : P a h := by
  let b := Basis.ofVectorSpace ℚ_[ℓ] PadicAlgebraicClosure₂
  obtain ⟨s, e⟩ := exists_sum h b
  have zero : P 0 .zero := add _ _ _ _ _ _ (by simp) (pure 0 _ .zero) (pure 0 _ .zero)
  obtain ⟨_, p⟩ := Finset.sum_induction (s := s) _ (fun a => ∃ h, P a h) (fun _ _ ⟨h, p⟩ ⟨h', q⟩ => ⟨h.add h', add _ _ _ _ _ _ (by simp) p q⟩) ⟨_, zero⟩
    fun j _ => ⟨_, pure (b j) _ (bounded_coord h (b.coord j))⟩
  exact add _ _ _ _ _ _ (by simpa using e) p zero

theorem exists_extend (𝒜 : Adic σ ℚ_[ℓ] k) (e : PadicAlgebraicClosure₂ →+* Scalars k) (lies : ∀ c, e (algebraMap ℚ_[ℓ] PadicAlgebraicClosure₂ c) = 𝒜.scalars bounded_scalar c) :
    ∃ _ : AdicAction σ k, ∀ {ι : σ → Type} (R : Chart ι) (c : PadicAlgebraicClosure₂) {a}, Bounded a →
      (ordMap k R fun i => c • (a i).map (algebraMap ℚ_[ℓ] PadicAlgebraicClosure₂)) = val (e c) * 𝒜.act (R.kernel a) := by
  obtain ⟨J, ⟨b⟩⟩ : ∃ J : Type, Nonempty (Basis J ℚ_[ℓ] PadicAlgebraicClosure₂) := ⟨_, ⟨.ofVectorSpace ..⟩⟩
  obtain ⟨T, eq⟩ : ∃ T : (∀ i, σ.BasisConfiguration i → σ.BasisConfiguration i → PadicAlgebraicClosure₂) → k.Map Unit Unit, ∀ {ι : σ → Type} (R : Chart ι) a,
      T (R.kernel a) = ∑ᶠ j, val (e (b j)) * 𝒜.act (R.kernel fun i => (a i).map (b.coord j)) :=
    ⟨fun a => ∑ᶠ j, val (e (b j)) * 𝒜.act fun i x y => b.coord j (a i x y), fun R a => by simp only [R.kernel_map a (fun _ => b.coord _) fun _ => map_zero _]⟩
  have congr {ι : σ → Type} (R : Chart ι) {a a'} (h : Finitary a) (h' : Finitary a') (l : ∀ᶠ i in σ.𝒰, a i = a' i) : T (R.kernel a) = T (R.kernel a') := by
    simp only [eq, fun j => 𝒜.act_congr R (bounded_coord h (b.coord j)) (bounded_coord h' (b.coord j)) (l.mono fun _ l => by rw [l])]
  have add {ι : σ → Type} (R : Chart ι) {a a' c} (h : Finitary a) (h' : Finitary a') (l : ∀ᶠ i in σ.𝒰, c i = a i + a' i) :
      T (R.kernel c) = T (R.kernel a) + T (R.kernel a') := by
    have fin {a} (h : Finitary a) : (Function.support fun j => val (e (b j)) * 𝒜.act (R.kernel fun i => (a i).map (b.coord j))).Finite := by
      obtain ⟨s, m⟩ := exists_support h b
      refine s.finite_toSet.subset (Function.support_subset_iff'.2 fun j n => mul_eq_zero_of_right _ (𝒜.act_null R (NullMatrix.zero.congr (m.mono fun i m => ?_))))
      ext u v; exact (Finsupp.notMem_support_iff.1 fun k => n (m u v k)).symm
    rw [← congr R (h.add h') ((h.add h').congr (l.mono fun _ => .symm)) (l.mono fun _ => .symm), eq, eq, eq, ← finsum_add_distrib (fin h) (fin h')]
    simp only [Matrix.map_add _ (map_add _), 𝒜.act_add R (bounded_coord h _) (bounded_coord h' _), mul_add]
  have pure {ι : σ → Type} (R : Chart ι) (c : PadicAlgebraicClosure₂) {a} (h : Bounded a) :
      T (R.kernel fun i => c • (a i).map (algebraMap ℚ_[ℓ] PadicAlgebraicClosure₂)) = val (e c) * 𝒜.act (R.kernel a) := by
    have (j) (i : σ) : (c • (a i).map (algebraMap ℚ_[ℓ] PadicAlgebraicClosure₂)).map (b.coord j) = b.repr c j • a i := by
      ext u v; change b.coord j (c * algebraMap _ _ (a i u v)) = _; rw [mul_comm, ← Algebra.smul_def]; simp [mul_comm]
    have t (j) : val (e (b j)) * 𝒜.act (R.kernel fun i => b.repr c j • a i) = val (e (b.repr c j • b j)) * 𝒜.act (R.kernel a) := by
      rw [𝒜.act_scalar_smul R (bounded_scalar _) h, Algebra.smul_def, mul_comm _ (b j), map_mul, map_mul, lies]; rfl
    simp only [eq, this, t]
    rw [finsum_eq_sum_of_support_subset (s := (b.repr c).support) _ (Function.support_subset_iff'.2 (by simp +contextual)), ← Finset.sum_mul, ← map_sum, ← map_sum]
    exact congr(val (e $(b.linearCombination_repr c)) * _)
  refine ⟨⟨⟨T, ?_, congr, fun R _ _ h h' => add R h h' (by simp), fun R _ _ h h' => ?_, fun R R' d _ _ h h' => ?_, fun R g _ h => ?_⟩, fun R _ h n => ?_⟩,
    fun R c a h => (ite_eq_left (ordinary_pure h c)).trans (pure R c h)⟩
  · simpa [𝒜.act_unit] using pure (.unit σ) 1 Bounded.one
  · refine ordinary_induction (fun c a h => ordinary_induction (fun c' a' h' => ?_) (fun _ _ _ p p' _ l x y => ?_) h') (fun _ _ _ p p' _ l x y => ?_) h
    rotate_left
    · rw [pure R c h, pure R c' h', (commute _ _).symm.mul_mul_mul_comm, ← map_mul, ← map_mul, ← 𝒜.act_mul R h h', ← pure R _ (h.mul h')]
      simp only [Matrix.map_mul, smul_mul_smul_comm]
    · rw [add R p p' l, mul_add, ← x, ← y]; exact add R ((ordinary_pure h c).mul p) ((ordinary_pure h c).mul p') (l.mono fun _ l => by rw [l, mul_add])
    · rw [add R p p' l, add_mul, ← x, ← y]; exact add R (p.mul h') (p'.mul h') (l.mono fun _ l => by rw [l, add_mul])
  · refine ordinary_induction (fun c a h => ordinary_induction (fun c' a' h' => ?_) (fun _ _ _ p p' _ l x y => ?_) h') (fun _ _ _ p p' _ l x y => ?_) h
    rotate_left
    · rw [pure R c h, pure R' c' h', (commute _ _).symm.mul_mul_mul_comm, ← map_mul, ← map_mul, ← 𝒜.act_tens R R' d h h', ← pure _ _ (h.kronecker h')]
      congr 2; ext; simp; ring
    · rw [add R' p p' l, mul_add, ← x, ← y]
      exact add _ ((ordinary_pure h c).kronecker p) ((ordinary_pure h c).kronecker p') (l.mono fun _ l => by rw [l, kronecker_add])
    · rw [add R p p' l, add_mul, ← x, ← y]; exact add _ (p.kronecker h') (p'.kronecker h') (l.mono fun _ l => by rw [l, add_kronecker])
  · rw [Hom.map_graph]; congr 1
    refine ordinary_induction (fun c a h => ?_) (fun _ _ _ p p' _ l x y => by simp only [add _ p p' l, Hom.onMap_add, x, y]) h
    rw [pure _ c h, pure _ c h, Hom.onMap_mul]
    congr 1 <;> apply Lin.Map.graph_injective <;> rw [← Hom.map_graph]
    exacts [(on_iff Set.countable_empty).1 (on_val _) g (by simp), 𝒜.perm_act R g h]
  · simp only [eq, fun j => 𝒜.act_null R (null_coord h (b.coord j) n), mul_zero, finsum_zero]

variable {τ : Scale} {𝒱 : Ultrafilter ℕ} {L K : Lin} [World L] [Tensor K] (W : AllFields τ L)

omit [OnePrime] in
theorem exists_numbers : ∃ s : Qbar →+* Scalars L, ∀ {F : Type} [Field F] [NumberField F] (j : F →+* Qbar) x, s (j x) = (W.wide j).scalars Admissible.const x := by
  have (c : Qbar) : NumberField ℚ⟮c⟯ := have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ) c); {}
  obtain ⟨s, e⟩ : ∃ s : Qbar → Scalars L, ∀ {F : Type} [Field F] [NumberField F] (j : F →+* Qbar) x, s (j x) = (W.wide j).scalars Admissible.const x := by
    refine ⟨fun c => (W.wide (algebraMap ℚ⟮c⟯ Qbar)).scalars Admissible.const (IntermediateField.AdjoinSimple.gen ℚ c), fun {F} _ _ j x => Subtype.ext ?_⟩
    obtain ⟨f, e⟩ : ∃ f : ℚ⟮j x⟯ →+* F, j.comp f = algebraMap _ _ :=
      ⟨j.rangeRestrictFieldEquiv.symm.toRingHom.comp ((algebraMap ℚ⟮j x⟯ Qbar).codRestrict j.fieldRange fun y =>
        (IntermediateField.adjoin_simple_le_iff (K := j.toRatAlgHom.fieldRange)).2 ⟨x, rfl⟩ y.2), by ext; simp; rfl⟩
    have g : f (IntermediateField.AdjoinSimple.gen ℚ (j x)) = x := j.injective (RingHom.congr_fun e _)
    beta_reduce; rw [← e]
    exact (W.extends_wide j f _ (Admissible.const _)).symm.trans (congrArg (fun x => val ((W.wide j).scalars Admissible.const x)) g)
  refine ⟨.mk' ⟨⟨s, by simpa using e (Rat.castHom _) 1⟩, fun a b => ?_⟩ fun a b => ?_, e⟩ <;>
    obtain ⟨F, _, _, j, x, h⟩ := exists_field ![a, b] <;> obtain rfl : j (x 0) = a := h 0 <;> obtain rfl : j (x 1) = b := h 1
  · exact (congrArg s (j.map_mul ..).symm).trans (by simp only [e]; exact map_mul ..)
  · exact (congrArg s (j.map_add ..).symm).trans (by simp only [MonoidHom.coe_mk, OneHom.coe_mk, e]; exact map_add ..)

theorem hasSize_const {F : Type} [Field F] [NumberField F] (j : F →+* Qbar) (x : F) : HasSize W.rat (spot ℓ) (val ((W.wide j).scalars Admissible.const x)) 0 :=
  ⟨(W.wide j).bdl_graph _ (Admissible.const x), 0, rfl, by simpa using! (W.wide j).deg_graph (.unit τ) (Admissible.const x) (SizeLe.const x)⟩

variable {W} {hat : Point (FieldUltrapower 𝒱 L) K} (deep : IsDeep W.rat (spot ℓ) hat)
include deep

theorem exists_scalars : ∃ s : Qbar →+* Scalars K, ∀ {F : Type} [Field F] [NumberField F] (j : F →+* Qbar) x,
    Reduces hat (fun _ => val ((W.wide j).scalars Admissible.const x)) (val (s (j x))) := by
  obtain ⟨s, e⟩ := Port.exists_numbers W
  have (c : Qbar) : ∃ g, Reduces hat (fun _ => val (s c)) g := by
    obtain ⟨F, _, _, j, x, h⟩ := exists_field fun _ : Unit => c
    rw [← h (), e]; exact deep.bounded (.of_forall fun _ => hasSize_const ..)
  choose g r using this
  refine ⟨Scalars.lift (.mk' ⟨⟨g, (r 1).unique (Reduces.one.congr (by simp))⟩, fun a b => (r _).unique (((r a).mul (r b)).congr (by simp))⟩
    fun a b => (r _).unique (((r a).add (r b)).congr (by simp))) fun c => ?_, fun j x => e j x ▸ r _⟩
  change On ∅ (g c).graph
  rw [← r c, ← ultralimit_graph]; exact hat.on (on_ultralimit (.of_forall fun _ => on_val _))

theorem exists_deep (free : (𝒱 : Filter ℕ) ≤ atTop) : ∃ (_ : AdicAction (τ.outer 𝒱) K) (num : Qbar →+* PadicAlgebraicClosure₂),
    ∀ {F : Type} [Field F] [NumberField F] (j : F →+* Qbar) {ι : τ.outer 𝒱 → Type} (R : Chart ι) (a : ∀ i, Matrix (ι i) (ι i) F),
      (∀ m, Adic.Admissible fun i => a (m, i)) → (Adic.Bounded fun i => (a i).map (num.comp j)) →
        hat (ulim 𝒱 fun m => ((W.wide j).act ((R.slice m).kernel fun i => a (m, i))).graph) = (ordMap K R fun i => (a i).map (num.comp j)).graph := by
  obtain ⟨𝒜, rational⟩ := exists_padic deep free
  obtain ⟨s, const⟩ := exists_scalars deep
  let _ := (𝒜.scalars bounded_scalar).toAlgebra
  obtain ⟨e, num, selects⟩ := exists_embedding s
  obtain ⟨A, pure⟩ := Port.exists_extend 𝒜 e.toRingHom e.commutes
  refine ⟨A, num, fun {F} _ _ j ι R a l h => ?_⟩
  obtain ⟨𝕜, m⟩ : ∃ 𝕜 : Coef, ∀ x, num (j x) ∈ 𝕜 := by
    let b := Module.finBasis ℚ F
    refine (Coef.exists_subset (Set.finite_range fun t => num (j (b t)))).imp fun 𝕜 m x => ?_
    rw [← b.sum_repr x]; simp only [map_sum, Rat.smul_def, map_mul, map_ratCast]
    exact sum_mem fun t _ => mul_mem (SubfieldClass.ratCast_mem ..) (m ⟨t, rfl⟩)
  have eq {ι : τ.outer 𝒱 → Type} (R : Chart ι) {a : ∀ i, Matrix (ι i) (ι i) 𝕜.field} (h : Bounded a) :
      (adic K 𝕜).act (R.kernel a) = ordMap K R fun i => (a i).map (algebraMap 𝕜.field PadicAlgebraicClosure₂) :=
    .symm <| (ite_eq_left (.of_bounded h)).trans (congrArg _ (R.kernel_map a (fun _ => algebraMap 𝕜.field PadicAlgebraicClosure₂) fun _ => map_zero _))
  let f := (num.comp j).codRestrict 𝕜.field m
  have := reduces_of_rational (ℓ := ℓ) (f := f) (𝓜 := (W.wide j).toMatrices) (hat := hat) (𝓑 := adic K 𝕜) free (fun R c a l h => ?_) R l h
  · rw [eq R (a := fun i => (a i).map f) h] at this
    rw [ultralimit_graph]; exact this
  rw [eq R (h.smul_map _)]
  refine (pure R (num (j c)) h).symm ▸ (?_ : Reduces hat _ (val (e (num (j c))) * _))
  rw [selects]
  refine ((const j c).mul (rational R l h)).congr fun m => ?_
  rw [levels, ← W.extends_rat j (algebraMap ℚ F) _ (l m)]; exact ((W.wide j).act_scalar_smul _ (Admissible.const c) ((l m).map _)).symm

end Grand.Residue.Port
