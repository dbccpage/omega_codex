import Gln.AutomorphicForms.GeneralLinear.BridgeGalois.InfinitesimalCharacterComparison

open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion Filter Topology RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.InfinitesimalCharacterComparison
open GeneralLinearForms.RamanujanBridge GeneralLinearForms.AdelicTransferComparison GeneralLinearForms.RamanujanBridge.AdelicTransport

variable {E T C 𝕜 : Type} [Field E] [NumberField E] [CommRing T] [CommRing C] [TopologicalSpace T] [TopologicalSpace C] [RCLike 𝕜]

def sing (w : InfinitePlace E) (e : w.Completion ≃+* 𝕜) : 𝕜 →ₙ+* Ad E where
  toFun x := (Pi.single (M := fun w : InfinitePlace E => w.Completion) w (e.symm x), 0)
  map_zero' := Prod.ext (by simp; rfl) rfl
  map_add' x y := Prod.ext (by rw [map_add]; exact Pi.single_add ..) (add_zero _).symm
  map_mul' x y := Prod.ext (by rw [map_mul]; exact Pi.single_mul ..) (mul_zero _).symm

theorem norm_real (f : ℝ →+* ℂ) (h : Continuous f) (x : ℝ) : ‖f x‖ = ‖x‖ := by
  rw [Complex.ringHom_eq_ofReal_of_continuous h]; exact Complex.norm_real x
theorem norm_complex (f : ℂ →+* ℂ) (h : Continuous f) (x : ℂ) : ‖f x‖ = ‖x‖ := by
  rcases Complex.ringHom_eq_id_or_conj_of_continuous h with rfl | rfl <;> simp
theorem norm_ext (w : InfinitePlace E) (x : w.Completion) : ‖extensionEmbedding w x‖ = ‖x‖ := (isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _) x
theorem ext_alg (w : InfinitePlace E) (x : E) : extensionEmbedding w (algebraMap E _ x) = w.embedding x := extensionEmbedding_coe w ((WithAbs.equiv w.1).symm x)
theorem not_both {K : Type} [Field K] (e : K ≃+* ℝ) (e' : K ≃+* ℂ) : False := by
  have : e (e'.symm Complex.I) * e (e'.symm Complex.I) = -1 := by rw [← map_mul, ← map_mul]; simp
  nlinarith [mul_self_nonneg (e (e'.symm Complex.I))]

theorem factor (hN : ∀ f : 𝕜 →+* ℂ, Continuous f → ∀ x, ‖f x‖ = ‖x‖) (ι : 𝕜 →ₙ+* Ad E) (τ : E →+* ℂ) (t : E → 𝕜) (ht : ∀ x, ‖t x‖ = ‖τ x‖) (c : Continuous ι)
    (ne : ι 1 ≠ 0) (inf : eps E * ι 1 = ι 1) (map : ∀ x, ι (t x) = ι 1 * algebraMap E _ x) :
    ∃ e : (mk τ).Completion ≃+* 𝕜, Continuous e ∧ (∀ x, e (algebraMap E _ x) = t x) ∧ ∀ z, ι z = sing _ e z := by
  have o (z : 𝕜) : ι z = ι 1 * ι z := by rw [← map_mul, one_mul]
  have s : (ι 1).2 = 0 := (congrArg Prod.snd inf).symm.trans (zero_mul _)
  have a (w : InfinitePlace E) (h : (ι 1).1 w ≠ 0) : ∃ f : 𝕜 →+* w.Completion, (∀ z, (ι z).1 w = f z) ∧ (∀ z, ‖f z‖ = ‖z‖) ∧ (∀ x, f (t x) = algebraMap E _ x) ∧ w = mk τ := by
    have h1 : (ι 1).1 w = 1 := mul_left_cancel₀ h ((congrArg (·.1 w) (o 1)).symm.trans (mul_one _).symm)
    let f : 𝕜 →+* w.Completion := RingHom.mk' ⟨⟨fun z => (ι z).1 w, h1⟩, fun x y => congrArg (·.1 w) (map_mul ι x y)⟩ fun x y => congrArg (·.1 w) (map_add ι x y)
    have p (z : 𝕜) : ‖f z‖ = ‖z‖ := (norm_ext w _).symm.trans (hN ((extensionEmbedding w).comp f)
      ((isometry_extensionEmbedding w).continuous.comp ((continuous_apply w).comp (continuous_fst.comp c))) z)
    have q (x : E) : f (t x) = algebraMap E _ x := (congrArg (·.1 w) (map x)).trans ((congrArg (· * _) h1).trans (one_mul _))
    refine ⟨f, fun _ => rfl, p, q, DFunLike.ext _ _ fun x => ?_⟩
    rw [InfinitePlace.apply, ← ht, ← p, q, ← norm_ext, ext_alg, norm_embedding_eq]
  obtain ⟨w, h⟩ : ∃ w, (ι 1).1 w ≠ 0 := by_contra fun h => ne (Prod.ext (funext fun w => by_contra fun k => h ⟨w, k⟩) s)
  obtain ⟨f, f1, f2, f3, rfl⟩ := a w h
  have i : Isometry f := AddMonoidHomClass.isometry_of_norm f f2
  have u : Function.Surjective f := fun y => induction_on _ (p := fun y => y ∈ Set.range f) y i.isClosedEmbedding.isClosed_range fun x => ⟨_, f3 (WithAbs.equiv _ x)⟩
  let e := RingEquiv.ofBijective f ⟨f.injective, u⟩
  refine ⟨e.symm, (AddMonoidHomClass.isometry_of_norm e.symm fun x => (f2 _).symm.trans (congrArg _ (e.apply_symm_apply x))).continuous,
    fun x => e.symm_apply_eq.2 (f3 x).symm, fun z => Prod.ext (funext fun w => ?_) ?_⟩
  · rcases eq_or_ne w (mk τ) with rfl | k
    · exact (f1 z).trans (Pi.single_eq_same (M := fun w : InfinitePlace E => w.Completion) _ _).symm
    · have : (ι 1).1 w = 0 := by_contra fun h => let ⟨_, p⟩ := a w h; k p.2.2.2
      exact ((congrArg (·.1 w) (o z)).trans ((congrArg (· * _) this).trans (zero_mul _))).trans (Pi.single_eq_of_ne (M := fun w : InfinitePlace E => w.Completion) k _).symm
  · exact (congrArg Prod.snd (o z)).trans ((congrArg (· * _) s).trans (zero_mul _))

theorem real_e {τ : E →+* ℂ} (e : (mk τ).Completion ≃+* ℝ) : Continuous e.symm ∧ ∀ x, (e (algebraMap E _ x) : ℂ) = τ x := by
  have h : (mk τ).IsReal := not_isComplex_iff_isReal.1 fun h => not_both e (ringEquivComplexOfIsComplex h)
  obtain rfl : e = ringEquivRealOfIsReal h := RingEquiv.ext ((ringEquivRealOfIsReal h).symm.surjective.forall.2 fun x =>
    (DFunLike.congr_fun (Subsingleton.elim ((ringEquivRealOfIsReal h).symm.trans e).toRingHom (RingHom.id ℝ)) x).trans (RingEquiv.apply_symm_apply _ x).symm)
  refine ⟨(isometryEquivRealOfIsReal h).symm.continuous, fun x => (extensionEmbeddingOfIsReal_apply h _).trans ?_⟩
  rw [ext_alg, embedding_mk_eq_of_isReal (isReal_mk_iff.1 h)]

theorem complex_e {w : InfinitePlace E} (e : w.Completion ≃+* ℂ) (c : Continuous e) : Continuous e.symm := by
  have h : w.IsComplex := not_isReal_iff_isComplex.1 fun h => not_both (ringEquivRealOfIsReal h) e
  refine (AddMonoidHomClass.isometry_of_norm e.symm fun x => (norm_ext w _).symm.trans ?_).continuous
  refine (norm_complex ((ringEquivComplexOfIsComplex h).symm.trans e).toRingHom (c.comp (isometryEquivComplexOfIsComplex h).symm.continuous) _).symm.trans (congrArg _ ?_)
  exact (congrArg e ((ringEquivComplexOfIsComplex h).symm_apply_apply _)).trans (e.apply_symm_apply x)

theorem inf_card {n : ℕ} {τ : E →+* ℂ} {φ : G E n → ℂ} {l : Multiset ℂ} (h : RamanujanSelberg.HasInfinitesimalCharacter τ φ l) : l.card = n := by
  rcases (mk τ).isReal_or_isComplex with r | r
  · exact (h.1 (ringEquivRealOfIsReal r)).1
  rcases embedding_mk_eq τ with e | e
  · exact (h.2 (ringEquivComplexOfIsComplex r) (isometry_extensionEmbedding _).continuous fun x => (ext_alg _ x).trans (by rw [e])).1
  · exact (h.2 ((ringEquivComplexOfIsComplex r).trans starRingAut) (continuous_star.comp (isometry_extensionEmbedding _).continuous)
      fun x => (congrArg star (ext_alg _ x)).trans (by rw [e]; exact star_star _)).1

variable {ι : E → T} {ε : T} {Φ : T ≃+* Ad E} {Ψ : C ≃+* ℂ} {i : C} {τ : E → C}
variable (Φ Ψ) in
def kap (w : InfinitePlace E) (e : w.Completion ≃+* 𝕜) (z : C) : T := Φ.symm (sing w e ((Ψ z).re + (Ψ z).im * RCLike.I))

theorem isInfinite (H : Frame ι ε Φ) (k : Iso Ψ) {w : InfinitePlace E} {e : w.Completion ≃+* 𝕜} (c : Continuous e.symm)
    (m : ∀ x, ((Ψ (τ x)).re + (Ψ (τ x)).im * RCLike.I : 𝕜) = e (algebraMap E _ x)) {h : C}
    (kind : (h = 1 ∧ kap Φ Ψ w e i = 0 ∧ ∀ x, IsReal (τ x)) ∨ (h + h = 1 ∧ kap Φ Ψ w e i * kap Φ Ψ w e i = -kap Φ Ψ w e 1)) : IsInfinite ι ε i τ h (kap Φ Ψ w e) := by
  have o : Φ (kap Φ Ψ w e 1) = (Pi.single (M := fun w : InfinitePlace E => w.Completion) w 1, 0) := by
    rw [← map_one e.symm]
    exact (Φ.apply_symm_apply _).trans (congrArg (sing w e) (by simp))
  refine ⟨H.iso.2.comp (Continuous.comp (g := sing w e) (((continuous_single w).comp c).prodMk continuous_const) ?_), fun x y => ?_, fun x y r => ?_, fun q => ?_,
    Φ.injective ((map_mul Φ _ _).trans ?_), fun x => Φ.injective (Eq.trans ?_ (map_mul Φ _ _).symm), kind⟩
  · have := k.1
    fun_prop
  · refine Eq.trans (congrArg Φ.symm (Eq.trans (congrArg (sing w e) ?_) (map_add (sing w e) _ _))) (map_add Φ.symm _ _)
    simp; ring
  · obtain ⟨r, rfl⟩ := (isReal_iff k).1 r
    refine Eq.trans (congrArg Φ.symm (Eq.trans (congrArg (sing w e) ?_) (map_mul (sing w e) _ _))) (map_mul Φ.symm _ _)
    simp; ring
  · exact one_ne_zero ((Pi.single_eq_same (M := fun w : InfinitePlace E => w.Completion) w 1).symm.trans
      (congrArg (·.1 w) (o.symm.trans ((congrArg Φ q).trans (map_zero Φ)))))
  · rw [H.eps, o]
    exact Prod.ext (one_mul _) (zero_mul _)
  · rw [o, H.map, kap, Φ.apply_symm_apply, m]
    refine Prod.ext (Eq.trans (congrArg (Pi.single (M := fun w : InfinitePlace E => w.Completion) w) ((e.symm_apply_apply _).trans (one_mul _).symm)) ?_) (zero_mul _).symm
    exact Pi.single_mul_left (α := fun w : InfinitePlace E => w.Completion) (f := fun w => algebraMap E _ x) 1

theorem inf_iff (H : Frame ι ε Φ) (k : Iso Ψ) (hi : Ψ i = Complex.I) {t : E →+* ℂ} (ht : ∀ x, Ψ (τ x) = t x) {n : ℕ} (φ : Mat n T → C) (l : Fin n → C) :
    Inf ι ε i τ φ l ↔ RamanujanSelberg.HasInfinitesimalCharacter t (down Ψ Φ φ) (ms Ψ l) := by
  have hk {𝕜 : Type} [RCLike 𝕜] (e : (mk t).Completion ≃+* 𝕜) (a b : ℝ) : Φ (kap Φ Ψ _ e (Ψ.symm (a + b * Complex.I))) = sing _ e (a + b * RCLike.I) := by simp [kap]
  constructor
  · refine fun h => ⟨fun e => ?_, fun e c m => ?_⟩
    · obtain ⟨c, m⟩ := real_e e
      refine (infAt_iff k hi (by simp) (hk e) φ l).1 (h 1 _ (isInfinite H k c (fun x => ?_) (.inl ⟨rfl, by simp [kap, hi], fun x => ?_⟩)))
      · rw [ht, ← m]; simp
      · exact (isReal_iff k).2 ⟨_, Ψ.eq_symm_apply.2 ((ht x).trans (m x).symm)⟩
    · refine (infAt_iff k hi (by simp) (hk e) φ l).1 (h (Ψ.symm 2⁻¹) _ (isInfinite H k (complex_e e c) (fun x => ?_) (.inr ⟨?_, ?_⟩)))
      · rw [ht, m]; exact Complex.re_add_im _
      · rw [← map_add, ← map_one Ψ.symm]; norm_num
      · simp [kap, hi, ← map_mul]
  · intro h η κ p
    obtain rfl : i = Ψ.symm Complex.I := Ψ.eq_symm_apply.2 hi
    obtain rfl : τ = fun x => Ψ.symm (t x) := funext fun x => Ψ.eq_symm_apply.2 (ht x)
    let K : ℂ →+ Ad E := .mk' (fun z => Φ (κ (Ψ.symm z))) fun x y => by rw [map_add, ← map_add Φ]; exact congrArg Φ (p.add _ _)
    have c : Continuous K := H.iso.1.comp (p.cont.comp k.2)
    have m (r : ℝ) (y : ℂ) : K (r * y) = K r * K y :=
      (congrArg Φ ((congrArg κ (map_mul Ψ.symm _ _)).trans (p.mul _ _ ((isReal_iff k).2 ⟨r, rfl⟩)))).trans (map_mul Φ _ _)
    have o : K 1 = Φ (κ 1) := congrArg (fun x => Φ (κ x)) (map_one Ψ.symm)
    have ne : K 1 ≠ 0 := fun q => p.ne (Φ.injective ((o.symm.trans q).trans (map_zero Φ).symm))
    have inf : eps E * K 1 = K 1 := by rw [o, ← H.eps, ← map_mul]; exact congrArg Φ p.inf
    have map (x : E) : K (t x) = K 1 * algebraMap E _ x := by rw [o, ← H.map, ← map_mul]; exact congrArg Φ (p.map x)
    rcases p.kind with ⟨rfl, q, r⟩ | ⟨q, r⟩
    · choose s hs using fun x => (isReal_iff k).1 (r x)
      have hs' (x : E) : t x = s x := Ψ.symm.injective (hs x)
      have q' : K Complex.I = 0 := (congrArg Φ q).trans (map_zero Φ)
      obtain ⟨e, -, -, u⟩ := factor norm_real ⟨⟨fun r : ℝ => K r, fun x y => by rw [Complex.ofReal_mul, m]⟩, map_zero K, fun x y => (congrArg K (Complex.ofReal_add x y)).trans (map_add K _ _)⟩
        t s (fun x => by rw [hs', Complex.norm_real]) (c.comp Complex.continuous_ofReal) ne inf fun x => (congrArg K (hs' x).symm).trans (map x)
      refine (infAt_iff k hi (by simp) (fun a b => Eq.trans ?_ (u _)) φ l).2 (h.1 e)
      show K _ = K _
      rw [map_add, m, q']; simp
    · have r' : K Complex.I * K Complex.I = -K 1 := by rw [o, ← map_neg]; exact (map_mul Φ _ _).symm.trans (congrArg Φ r)
      have m1 (y : ℂ) : K (Complex.I * y) = K Complex.I * K y := by
        have a : Complex.I * y = y.re * Complex.I - y.im * 1 := by rw [Complex.ext_iff]; simp
        conv_rhs => rw [← Complex.re_add_im y]
        rw [a, map_sub, map_add, m, m, m]
        linear_combination -K y.im * r'
      have m2 (x y : ℂ) : K (x * y) = K x * K y := by
        rw [← Complex.re_add_im x, add_mul, mul_assoc, map_add, map_add, m, m, m, m1]; ring
      obtain ⟨e, e1, e2, u⟩ := factor norm_complex ⟨⟨K, m2⟩, map_zero K, map_add K⟩ t t (fun _ => rfl) c ne inf map
      have q' : Ψ η + Ψ η = 1 := (map_add Ψ _ _).symm.trans ((congrArg Ψ q).trans (map_one Ψ))
      refine (infAt_iff k hi ?_ (fun a b => u _) φ l).2 (h.2 e e1 e2)
      rw [Complex.finrank_real_complex]
      push_cast
      linear_combination 2⁻¹ * q'

end GeneralLinearForms.InfinitesimalCharacterComparison
