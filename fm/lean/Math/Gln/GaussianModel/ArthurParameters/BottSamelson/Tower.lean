import Gln.GaussianModel.ArthurParameters.BottSamelson.SL2Sequences

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Word
open Matrix RamanujanBound
open scoped MatrixGroups TensorProduct
variable {k R S P : Type} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] [AddCommGroup P]

def Agree (c : ℕ → Gal R → Gal R → R) (d : ℕ) (m m' : Gal R) : Prop := ∀ j < d, m j 1 0 = m' j 1 0 ∧ m j 0 0 = m' j 0 0 + c j m m' * m' j 1 0

def degrees (slope : ℕ → (ℕ → ℤ) × P) (j : ℕ) : Fin 2 → (ℕ → ℤ) × P := ![(Pi.single j 1, 0), (Pi.single j 1, 0) + slope j]

variable (k P) in
structure Tower where
  slope : ℕ → (ℕ → ℤ) × P
  slope_eq_zero {j i} : j ≤ i → (slope j).1 i = 0
  coef {R : Type} [CommRing R] [Algebra k R] : ℕ → Gal R → Gal R → R
  map_coef {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (φ : R →ₐ[k] S) (j) (m m' : Gal R) :
    φ (coef j m m') = coef j (m.map (φ : R →+* S)) (m'.map φ)
  coef_eq_zero {R : Type} [CommRing R] [Algebra k R] {j} {m m' : Gal R} : (∀ i < j, m i = m' i) → coef j m m' = 0
  cocycle {R : Type} [CommRing R] [Algebra k R] {j} {m m' m'' : Gal R} :
    Agree coef j m m' → Agree coef j m' m'' → coef j m m'' = coef j m m' + coef j m' m''
  coef_scale {R : Type} [CommRing R] [Algebra k R] (χ j) (m m' : Gal R) :
    coef j (scale (degrees slope) χ m) (scale (degrees slope) χ m') = χ (-slope j) * coef j m m'

variable (P) in
def plain (d : ℕ) : (ℕ → ℤ) × P →+ Fin d → ℤ := .mk' (fun g j => g.1 j) fun _ _ => rfl

def pad (d : ℕ) : (Fin d → ℤ) →+ Fin (d + 1) → ℤ := .mk' (Fin.snoc · 0) fun _ _ => funext (Fin.lastCases (by simp) (by simp))

theorem pad_injective (d) : Function.Injective (pad d) := fun a b e => by simpa [pad] using e

theorem pad_exact (d) : Function.Exact (pad d) (Pi.evalAddMonoidHom _ (Fin.last d)) := fun g =>
  ⟨fun e : g _ = 0 => ⟨Fin.init g, by simp [pad, ← e]⟩, by rintro ⟨g, rfl⟩; simp [pad]⟩

namespace Tower
variable (T : Tower k P) (d : ℕ) {m m' m'' : Gal R}

abbrev γ := degrees T.slope

def Same (m m' : Gal R) : Prop := Agree T.coef d m m'

namespace Same
variable {T d}
theorem mono (h : T.Same d m m') {j} (l : j ≤ d) : T.Same j m m' := fun i p => h i (p.trans_le l)
theorem of_eq (h : ∀ i < d, m i = m' i) : T.Same d m m' := fun j l => by simp [h j l, T.coef_eq_zero fun i p => h i (p.trans l)]

theorem trans (p : T.Same d m m') (q : T.Same d m' m'') : T.Same d m m'' := fun j l => by
  rw [T.cocycle (p.mono l.le) (q.mono l.le)]; simp only [p j l, q j l, true_and]; ring

theorem symm (p : T.Same d m m') : T.Same d m' m := fun j => by
  induction j using Nat.strong_induction_on with | _ j ih
  intro l
  have := T.cocycle (p.mono l.le) fun i q => ih i q (q.trans l)
  rw [T.coef_eq_zero fun _ _ => rfl] at this
  simp only [p j l, true_and]; linear_combination m' j 1 0 * this

theorem map (p : T.Same d m m') (φ : R →ₐ[k] S) : T.Same d (m.map (φ : R →+* S)) (m'.map φ) := fun j l => by simp [p j l, T.map_coef]

theorem scale (p : T.Same d m m') (χ) : T.Same d (scale T.γ χ m) (scale T.γ χ m') := fun j l => by
  have : χ (T.γ j 0) = χ (-T.slope j) * χ (T.γ j 1) := by simp [← χ.map_add_eq_mul, degrees]
  simp only [scale_apply, p j l, T.coef_scale, true_and, this]; ring
end Same

def invariants : Subalgebra k (StepCoordinateRing k) where
  carrier := {f | ∀ (R : Type) [CommRing R] [Algebra k R] (m m' : Gal R), T.Same d m m' → value m f = value m' f}
  mul_mem' p q R _ _ _ _ h := by simp [p R _ _ h, q R _ _ h]
  add_mem' p q R _ _ _ _ h := by simp [p R _ _ h, q R _ _ h]
  algebraMap_mem' := by simp

structure Model extends Frame k T.γ where
  le : A ≤ T.invariants d
  relevant : irr.map A.val = ⊤
  same {R : Type} [CommRing R] [Algebra k R] {m m' : Gal R} : (∀ f : A, value m f.1 = value m' f.1) → T.Same d m m'
  lift {R : Type} [CommRing R] [Algebra k R] (φ : A →ₐ[k] R) : irr.map φ = ⊤ → ∃ m, ∀ f : A, value m f.1 = φ f
  projective : (toFrame.variety (plain P d)).Projective

attribute [instance] Model.projective

def Splits (a b : StepCoordinateRing k) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra k R] (m m' : Gal R), T.Same d m m' → value m' b = value m b + value m a * T.coef d m m'

namespace Model
variable {T d} (M : T.Model d) {s : M.A}

theorem eq_top (m : Gal R) {J : Ideal R} (h : ∀ s ∈ M.irr, value m s.1 ∈ J.radical) : J = ⊤ := by
  have : M.irr.map M.A.val ≤ J.radical.comap (value m) := Ideal.map_le_iff_le_comap.2 h
  simpa [M.relevant, Ideal.comap_eq_top_iff, Ideal.radical_eq_top] using this

theorem ext (m : Gal R) {a b : R} (h : ∀ s ∈ M.irr, ∃ n : ℕ, value m s.1 ^ n * a = value m s.1 ^ n * b) : a = b := by
  have := M.eq_top m (J := (LinearMap.mulRight R (a - b)).ker) fun s p => (h s p).imp (by simp +contextual [mul_sub])
  simpa [sub_eq_zero] using this.ge (Submodule.mem_top (x := 1))

theorem exists_section (h : s ∈ M.irr) : ∃ (m : Gal (Localization.Away s)) (φ : Localization.Away s →ₐ[k] Localization.Away s.1),
    (∀ f : M.A, φ (algebraMap _ _ f) = algebraMap _ _ f.1) ∧
      T.Same d (m.map (φ : _ →+* Localization.Away s.1)) ((univ k).map (IsScalarTower.toAlgHom k (StepCoordinateRing k) (Localization.Away s.1))) := by
  obtain ⟨m, e⟩ := M.lift (IsScalarTower.toAlgHom k _ (Localization.Away s))
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ h) (IsLocalization.Away.algebraMap_isUnit s))
  let φ : Localization.Away s →ₐ[k] Localization.Away s.1 := IsLocalization.Away.liftAlgHom s
    (f := (IsScalarTower.toAlgHom k (StepCoordinateRing k) _).comp M.A.val) (IsLocalization.Away.algebraMap_isUnit s.1)
  have c (f : M.A) : φ (algebraMap _ _ f) = algebraMap _ _ f.1 := by simp [φ]
  exact ⟨m, φ, c, M.same fun f => by rw [← map_value, ← map_value, e, value_univ]; exact c f⟩

theorem exists_pow_mul (h : s ∈ M.irr) {f} (inv : f ∈ T.invariants d) : ∃ n : ℕ, s.1 ^ n * f ∈ M.A := by
  obtain ⟨m, φ, c, same⟩ := M.exists_section h
  obtain ⟨n, a, e⟩ := IsLocalization.Away.surj s (value m f)
  replace e := congr(φ $e)
  rw [map_mul, map_pow, c, c, map_value, inv _ _ _ same, ← map_value, value_univ, IsScalarTower.toAlgHom_apply, ← map_pow, ← map_mul] at e
  obtain ⟨j, e⟩ := IsLocalization.Away.exists_of_eq s.1 e
  exact ⟨j + n, by convert (s ^ j * a).2 using 1; push_cast [← e]; ring⟩

theorem exists_pair (M : T.Model d) : ∃ (U : Type) (_ : CommRing U) (_ : Algebra k U) (u u' : Gal U), T.Same d u u' ∧
    ∀ (R : Type) [CommRing R] [Algebra k R] (m m' : Gal R), T.Same d m m' → ∃ φ : U →ₐ[k] R, u.map φ = m ∧ u'.map φ = m' := by
  let J : Ideal (StepCoordinateRing k ⊗[k] StepCoordinateRing k) := .span (.range fun f : M.A => f.1 ⊗ₜ 1 - 1 ⊗ₜ f.1)
  let l : StepCoordinateRing k →ₐ[k] _ := (Ideal.Quotient.mkₐ k J).comp Algebra.TensorProduct.includeLeft
  let r : StepCoordinateRing k →ₐ[k] _ := (Ideal.Quotient.mkₐ k J).comp Algebra.TensorProduct.includeRight
  refine ⟨_ ⧸ J, inferInstance, inferInstance, (univ k).map l, (univ k).map r, M.same fun f => ?_, fun R _ _ m m' h => ?_⟩
  · simp only [← map_value, value_univ]; exact Ideal.Quotient.eq.2 (Ideal.subset_span ⟨f, rfl⟩)
  have : J ≤ RingHom.ker (Algebra.TensorProduct.productMap (value m) (value m')) := Ideal.span_le.2 (Set.range_subset_iff.2 fun f => by simp [M.le f.2 R _ _ h])
  exact ⟨Ideal.Quotient.liftₐ J _ this, by ext; simp [l], by ext; simp [r]⟩

theorem exists_splits (h : s ∈ M.irr) : ∃ (n : ℕ) (b : StepCoordinateRing k), T.Splits d (s.1 ^ n) b := by
  obtain ⟨σ, φ, c, same⟩ := M.exists_section h
  set u := (univ k).map (IsScalarTower.toAlgHom k (StepCoordinateRing k) (Localization.Away s.1) : StepCoordinateRing k →+* Localization.Away s.1)
  obtain ⟨n, b, e⟩ := IsLocalization.Away.surj s.1 (T.coef d (σ.map φ) u)
  have key (R : Type) [CommRing R] [Algebra k R] (m m' : Gal R) (p : T.Same d m m') (q : IsUnit (value m s.1)) :
      value m' b = value m b + value m s.1 ^ n * T.coef d m m' := by
    have ext (m : Gal R) (q : IsUnit (value m s.1)) : ∃ ψ : Localization.Away s.1 →ₐ[k] R, (∀ f : StepCoordinateRing k, ψ (algebraMap _ _ f) = value m f) ∧ u.map ψ = m :=
      ⟨IsLocalization.Away.liftAlgHom s.1 q, by simp, by ext; simp [u]⟩
    obtain ⟨⟨ψ, v, w⟩, ψ', v', w'⟩ := And.intro (ext m q) (ext m' (M.le s.2 R _ _ p ▸ q))
    have : ψ'.comp φ = ψ.comp φ := IsLocalization.algHom_ext (.powers s) (AlgHom.ext fun f => by simp [Algebra.algHom, c, v, v', M.le f.2 R _ _ p])
    have eq : (σ.map (φ : _ →+* Localization.Away s.1)).map (ψ' : _ →+* R) = (σ.map (φ : _ →+* Localization.Away s.1)).map ψ := by ext; exact congr($this _)
    rw [← v b, ← v' b, ← e]
    simp only [map_mul, map_pow, T.map_coef, v, v', w, w', eq, ← M.le s.2 R _ _ p, T.cocycle (w ▸ same.map ψ) p]; ring
  obtain ⟨U, _, _, u, u', p, all⟩ := M.exists_pair
  let ψ := IsScalarTower.toAlgHom k U (Localization.Away (value u s.1))
  have := key _ _ _ (p.map ψ) (map_value ψ u s ▸ IsLocalization.Away.algebraMap_isUnit _)
  simp only [← map_value, ← T.map_coef, ← map_pow ψ, ← map_mul ψ, ← map_add ψ] at this
  obtain ⟨j, e⟩ := IsLocalization.Away.exists_of_eq (value u s.1) this
  refine ⟨j + n, s.1 ^ j * b, fun R _ _ m m' p => ?_⟩
  obtain ⟨ψ, v, v'⟩ := all R m m' p
  have := congr(ψ $e)
  simp only [map_mul, map_add, map_pow, map_value, T.map_coef, v, v', ← M.le s.2 R _ _ p] at this ⊢
  rw [this]; ring

theorem exists_form_splits (h : s ∈ M.irr) (hom : s.1 ∈ homogeneous k T.γ) :
    ∃ (n : ℕ) (g : _), s.1 ^ n ∈ forms k T.γ g ∧ ∃ b ∈ forms k T.γ (g - T.slope d), T.Splits d (s.1 ^ n) b := by
  obtain ⟨n, b, split⟩ := M.exists_splits h
  obtain ⟨g, mem⟩ := pow_mem hom n
  obtain ⟨b', p, e⟩ := exists_part T.γ b (g - T.slope d)
  refine ⟨n, g, mem, b', p, fun R _ _ m m' same => ?_⟩
  let φ := IsScalarTower.toAlgHom k R (AddMonoidAlgebra R ((ℕ → ℤ) × P))
  rw [← e, ← e, split _ (orbit _ m) (orbit _ m') ((same.map φ).scale _), value_orbit mem,
    show T.coef d (orbit T.γ m) (orbit T.γ m') = _ from (T.coef_scale _ d _ _).trans congr(_ * $(T.map_coef φ d m m')).symm]
  simp [φ, genericChar, AddMonoidAlgebra.single_mul_single, sub_eq_add_neg]

theorem splits_lift {J : Type} [Fintype J] {a : J → M.A} {b : J → StepCoordinateRing k} (split : ∀ i, T.Splits d (a i) (b i)) {r : J → StepCoordinateRing k}
    (one : ∑ i, r i * a i = 1) {A : Subalgebra k (StepCoordinateRing k)} (le : M.A ≤ A) {y : A} (hy : y.1 = univ k d 1 0) {u : J → A}
    (hu : ∀ i, (u i).1 = a i * univ k d 0 0 + b i * univ k d 1 0) (φ : A →ₐ[k] R) (top : M.irr.map (φ.comp (Subalgebra.inclusion le)) = ⊤)
    (rel : ∀ I : Ideal R, φ y ∈ I → (∀ i, φ (u i) ∈ I) → I = ⊤) :
    ∃ m, (∀ f : M.A, value m f.1 = φ (Subalgebra.inclusion le f)) ∧ value m y.1 = φ y ∧ ∀ i, value m (u i).1 = φ (u i) := by
  obtain ⟨m, e⟩ := M.lift _ top
  simp only [AlgHom.comp_apply] at e
  have comm (i j) : value m (a j).1 * (φ (u i) - value m (b i) * φ y) = value m (a i).1 * (φ (u j) - value m (b j) * φ y) := M.ext m fun s h => by
    obtain ⟨n, p⟩ := M.exists_pow_mul h (f := a j * b i - a i * b j) fun R _ _ m m' p => by
      simp only [map_sub, map_mul, split _ R _ _ p, ← M.le (a _).2 R _ _ p]; ring
    have := congrArg φ (show Subalgebra.inclusion le s ^ n * (Subalgebra.inclusion le (a j) * u i - Subalgebra.inclusion le (a i) * u j) =
      Subalgebra.inclusion le ⟨_, p⟩ * y from Subtype.ext (by simp [hu, hy]; ring))
    simp only [map_mul, map_sub, map_pow, ← e] at this
    exact ⟨n, by linear_combination this⟩
  obtain ⟨x, hx⟩ : ∃ x, ∀ i, φ (u i) = value m (a i).1 * x + value m (b i) * φ y := by
    refine ⟨∑ j, value m (r j) * (φ (u j) - value m (b j) * φ y), fun i => ?_⟩
    simp only [Finset.mul_sum, mul_left_comm _ (value m (r _)), ← comm i]
    simp [← mul_assoc, ← Finset.sum_mul, show ∑ j, value m (r j) * value m (a j).1 = 1 by simpa using congr(value m $one)]
  obtain ⟨p, q, det⟩ := Ideal.mem_span_pair.1 ((rel (.span {x, φ y}) (Ideal.subset_span (by simp)) fun i => Ideal.mem_span_pair.2 ⟨_, _, (hx i).symm⟩).ge
    (Submodule.mem_top (x := 1)))
  let m' := Function.update m d ⟨!![x, -q; φ y, p], by rw [det_fin_two_of]; linear_combination det⟩
  have eq (i) (l : i < d) : m i = m' i := by simp [m', l.ne]
  have same := Same.of_eq (T := T) eq
  refine ⟨m', fun f => (M.le f.2 R _ _ same).symm.trans (e f), by simp [hy, m'], fun i => ?_⟩
  simp only [hu, hx, map_add, map_mul, split i R _ _ same, ← M.le (a i).2 R _ _ same, T.coef_eq_zero eq]; simp [m']

theorem forms_succ {f} (inv : f ∈ T.invariants d) {g} (h : f ∈ forms k (fun j a => plain P d (T.γ j a)) g) :
    f ∈ forms k (fun j a => plain P (d + 1) (T.γ j a)) (Fin.snoc g 0) := fun R _ _ χ m => by
  let e : (Fin d → ℤ) →+ Fin (d + 1) → ℤ := .mk' (Fin.snoc · 0) fun _ _ => funext (Fin.lastCases (by simp) (by simp))
  refine (inv R _ _ (.of_eq fun j l => ?_)).trans (forms_comp e h R χ m)
  have (a : _) : e (plain P d (T.γ j a)) = plain P (d + 1) (T.γ j a) :=
    funext (Fin.lastCases (by fin_cases a <;> simp [e, plain, degrees, l.ne', T.slope_eq_zero l.le]) (by simp [e, plain]))
  simp only [scale, this]

theorem exists_succ : ∃ N : T.Model (d + 1), M.A ≤ N.A := by
  obtain ⟨⟨G, finG, homG, gen⟩, J, fin, hom, span⟩ := And.intro M.gens M.irr_gens
  have := fin.fintype
  choose n g ha b hb split using fun s : J => M.exists_form_splits (span.le (Ideal.subset_span s.2)) (hom s s.2)
  obtain ⟨r, one⟩ : ∃ r : J → StepCoordinateRing k, ∑ s, r s * s.1.1 ^ n s = 1 := Ideal.mem_span_range_iff_exists_fun.1 <| (Ideal.eq_top_iff_one _).1 <|
    Ideal.radical_eq_top.1 <| top_unique <| M.relevant.ge.trans <| Ideal.map_le_iff_le_comap.2 <| span.ge.trans <|
      Ideal.span_le.2 fun s m => ⟨_, Ideal.subset_span ⟨⟨s, m⟩, rfl⟩⟩
  let t (i : Option J) : StepCoordinateRing k := i.elim (univ k d 1 0) fun s => s.1.1 ^ n s * univ k d 0 0 + b s * univ k d 1 0
  have ht (s : J) : t s ∈ forms k T.γ (g s + T.γ d 0) := add_mem (SetLike.mul_mem_graded (ha s) (entry_mem _ d 0))
    (by convert SetLike.mul_mem_graded (hb s) (entry_mem _ d 1) using 2; simp [degrees])
  have homt : ∀ i, t i ∈ homogeneous k T.γ := Option.forall.2 ⟨⟨_, entry_mem _ d 1⟩, fun s => ⟨_, ht s⟩⟩
  let A := Algebra.adjoin k (G ∪ .range t)
  have le : M.A ≤ A := gen ▸ Algebra.adjoin_mono Set.subset_union_left
  let u (i) : A := ⟨t i, Algebra.subset_adjoin (.inr ⟨i, rfl⟩)⟩
  let F : Frame k T.γ := ⟨A, M.irr.map (Subalgebra.inclusion le) * .span (.range u),
    ⟨_, finG.union (Set.finite_range t), Set.union_subset homG (Set.range_subset_iff.2 homt), rfl⟩,
    _, (fin.image (Subalgebra.inclusion le)).mul (Set.finite_range u), by rintro _ ⟨_, ⟨s, m, rfl⟩, _, ⟨i, rfl⟩, rfl⟩; exact (homogeneous k _).mul_mem (hom s m) (homt i),
    by rw [← Ideal.span_mul_span, ← Ideal.map_span, span]⟩
  refine ⟨⟨F, Algebra.adjoin_le ?_, ?_, fun {R} _ _ m m' h => ?_, fun {R} _ _ φ top => ?_, ?_⟩, le⟩
  · rintro f (m | ⟨_ | s, rfl⟩) R _ _ x y h
    · exact M.le (gen.le (Algebra.subset_adjoin m)) R _ _ (h.mono d.le_succ)
    · simp [t, h d]
    · simp [t, h d, split s R _ _ (h.mono d.le_succ), M.le s.1.2 R _ _ (h.mono d.le_succ)]; ring
  · have m (i) : t i ∈ (Ideal.span (.range u)).map A.val := Ideal.mem_map_of_mem A.val (x := u i) (Ideal.subset_span ⟨i, rfl⟩)
    have x : univ k d 0 0 ∈ (Ideal.span (.range u)).map A.val := by
      rw [← Ideal.unit_mul_mem_iff_mem _ (show IsUnit (∑ s, r s * s.1.1 ^ n s) by simp [one]), Finset.sum_mul]
      exact sum_mem fun s _ => mul_assoc (r s) _ _ ▸ Ideal.mul_mem_left _ _ ((add_mem_cancel_right (Ideal.mul_mem_left _ (b s) (m none))).1 (m s))
    rw [Ideal.map_mul, Ideal.map_mapₐ, show M.irr.map (A.val.comp (Subalgebra.inclusion le)) = ⊤ from M.relevant, Ideal.top_mul, Ideal.eq_top_iff_one,
      ← SL2.det_eq (univ k d)]
    exact sub_mem (Ideal.mul_mem_right _ _ x) (Ideal.mul_mem_left _ _ (m none))
  · have p := M.same fun f => h (Subalgebra.inclusion le f)
    have y : m d 1 0 = m' d 1 0 := by simpa [u, t] using h (u none)
    refine Nat.forall_lt_succ_right.2 ⟨p, y, ?_⟩
    rw [← sub_eq_zero, ← (show IsUnit (value m (∑ s, r s * s.1.1 ^ n s)) by simp [one]).mul_right_eq_zero, map_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun s _ => ?_
    have := h (u s)
    simp [u, t, split s R _ _ p, ← M.le s.1.2 R _ _ p, y] at this ⊢
    linear_combination value m (r s) * this
  · rw [Ideal.map_mul, Ideal.map_mapₐ, ← Ideal.one_eq_top, mul_eq_one, Ideal.one_eq_top] at top
    obtain ⟨m, p, y, q⟩ := M.splits_lift (a := fun s : J => s.1 ^ n s) split one le (y := u none) rfl (u := fun s => u s) (fun _ => rfl) φ top.1
      fun I p q => top_unique (top.2.ge.trans (Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 (Set.range_subset_iff.2 (Option.forall.2 ⟨p, q⟩)))))
    refine ⟨m, AlgHom.congr_fun (AlgHom.adjoin_ext (φ₁ := (value m).comp A.val) ?_)⟩
    rintro f (h | ⟨_ | s, rfl⟩)
    exacts [p ⟨f, gen.le (Algebra.subset_adjoin h)⟩, y, q s]
  let f : Variety.Map (F.variety (plain P (d + 1))) (M.variety (plain P d)) :=
    ⟨(Subalgebra.inclusion le).toRingHom, pad d,
      fun {_ a} h => forms_succ (M.le a.2) h, Ideal.mul_le_inf.trans (inf_le_left.trans Ideal.le_radical)⟩
  have : f.Linear := ⟨fun _ => rfl⟩
  have (i : _) : ∃ g : Fin (d + 1) → ℤ, u i ∈ F.deg (plain P (d + 1)) g ∧ g (.last d) = 1 := by
    obtain _ | s := i
    · exact ⟨_, forms_comp _ (entry_mem T.γ d 1), by simp [plain, degrees, T.slope_eq_zero]⟩
    by_cases z : t s = 0
    · exact ⟨1, Set.mem_of_eq_of_mem (Subtype.ext z) (zero_mem (F.deg _ _)), rfl⟩
    refine ⟨_, forms_comp _ (ht s), by_contra fun ne => z ?_⟩
    let e := (Pi.evalAddMonoidHom _ (Fin.last d)).comp (plain P (d + 1))
    let φ := IsScalarTower.toAlgHom k (StepCoordinateRing k) (AddMonoidAlgebra (StepCoordinateRing k) ℤ)
    have eq (j) (l : j < d) : (univ k).map φ j = orbit (fun j a => e (T.γ j a)) (univ k) j := by
      apply SL2.ext <;> simp [orbit, scale, e, plain, degrees, l.ne', T.slope_eq_zero l.le, φ]
    have : value (orbit (fun j a => e (T.γ j a)) (univ k)) (t s) = genericChar _ ℤ 1 * φ (t s) := by
      simp only [t, Option.elim, map_add, map_mul, map_pow, split s _ _ _ (.of_eq eq), ← M.le s.1.2 _ _ _ (.of_eq eq), T.coef_eq_zero eq, ← map_value, value_univ]
      simp [orbit, e, plain, degrees, T.slope_eq_zero, φ, -AddMonoidAlgebra.coe_algebraMap]; ring
    rw [value_orbit (forms_comp e (ht s))] at this
    simpa [φ, genericChar, AddMonoidAlgebra.single_mul_single, show e (g s + T.γ d 0) ≠ 1 from ne, -map_add,
      -LaurentPolynomial.single_eq_C_mul_T] using congr(($this).coeff 1).symm
  choose deg mem last using this
  have : AddGroup.FG (Fin (d + 1) → ℤ) := Module.Finite.iff_addGroup_fg.1 inferInstance
  refine Variety.Map.RelProj.projective (f := f) (w := Pi.evalAddMonoidHom _ (Fin.last d)) (t := fun i => ⟨deg i, u i, mem i⟩)
    ⟨pad_injective d, pad_exact d, fun c => ⟨fun _ => c, rfl⟩, last, .of_surjective _ fun ⟨a, m⟩ => ?_, rfl⟩
  change _ ∈ (MvPolynomial.eval₂Hom f.ring u).range
  induction m using Algebra.adjoin_induction with
  | mem a m => obtain m | ⟨i, rfl⟩ := m; exacts [⟨.C ⟨a, gen.le (Algebra.subset_adjoin m)⟩, MvPolynomial.eval₂_C ..⟩, ⟨.X i, MvPolynomial.eval₂_X ..⟩]
  | algebraMap c => exact ⟨.C (algebraMap k _ c), MvPolynomial.eval₂_C ..⟩
  | add _ _ _ _ p q => exact add_mem p q
  | mul _ _ _ _ p q => exact mul_mem p q

end Model
end Tower
end ArthurParameters.Word
