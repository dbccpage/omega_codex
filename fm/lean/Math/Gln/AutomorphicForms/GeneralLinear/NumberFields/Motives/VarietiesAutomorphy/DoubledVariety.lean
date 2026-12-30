import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.SpreadingOut
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.SmoothUnion
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.GaloisDescent

open MvPolynomial GaussianCohomology.Weil GaussianVarieties NumberField Matrix
open scoped Kronecker Classical

noncomputable section
namespace GeneralLinearForms.Link.VarietiesAutomorphy
variable {κ ι σ R A B : Type} [CommRing R] [CommRing A] [CommRing B]

def gens (w : (κ × Bool) × ι → A) (ψ : κ → R →+* A) (S : Set (MvPolynomial ι R)) : Set A :=
  {g | ∃ t t' i j, t ≠ t' ∧ g = w (t, i) * w (t', j)} ∪ {g | ∃ t i, ∃ f ∈ S, g = w (t, i) * eval₂ (ψ t.1) (fun j => w (t, j)) f}

section
variable {w : (κ × Bool) × ι → A} {ψ : κ → R →+* A} {S : Set (MvPolynomial ι R)}

theorem image_gens (F : A →+* B) {w' ψ'} (h : ∀ x, F (w x) = w' x) (k : ∀ τ a, F (ψ τ a) = ψ' τ a) : F '' gens w ψ S = gens w' ψ' S := by
  obtain rfl : (fun τ => F.comp (ψ τ)) = ψ' := funext fun τ => RingHom.ext (k τ)
  obtain rfl := funext h
  have e (t : κ × Bool) (i f) : F (w (t, i) * eval₂ (ψ t.1) (fun j => w (t, j)) f) = F (w (t, i)) * eval₂ (F.comp (ψ t.1)) (fun j => F (w (t, j))) f := by
    rw [map_mul, eval₂_comp_left]; rfl
  refine Set.Subset.antisymm (Set.forall_mem_image.2 ?_) ?_
  · rintro _ (⟨t, t', i, j, n, rfl⟩ | ⟨t, i, f, m, rfl⟩)
    exacts [.inl ⟨t, t', i, j, n, map_mul ..⟩, .inr ⟨t, i, f, m, e ..⟩]
  · rintro _ (⟨t, t', i, j, n, rfl⟩ | ⟨t, i, f, m, rfl⟩)
    exacts [⟨_, .inl ⟨t, t', i, j, n, rfl⟩, map_mul ..⟩, ⟨_, .inr ⟨t, i, f, m, rfl⟩, e ..⟩]

theorem gens_mono {S'} (h : S' ⊆ S) : gens w ψ S' ⊆ gens w ψ S := Set.union_subset_union_right _ fun _ ⟨t, i, f, m, e⟩ => ⟨t, i, f, h m, e⟩

theorem gens_comp {π : κ → κ} (h : π.Injective) : gens (fun x => w ((π x.1.1, x.1.2), x.2)) (fun τ => ψ (π τ)) S ⊆ gens w ψ S := by
  rintro _ (⟨t, t', i, j, n, rfl⟩ | ⟨t, i, f, m, rfl⟩)
  exacts [.inl ⟨_, _, i, j, fun e => n (Prod.ext (h (Prod.mk.inj e).1) (Prod.mk.inj e).2), rfl⟩, .inr ⟨(π t.1, t.2), i, f, m, rfl⟩]

theorem finite_gens [Finite κ] [Finite ι] (h : S.Finite) : (gens w ψ S).Finite :=
  .union ((Set.finite_range fun x : _ × _ => w x.1 * w x.2).subset fun _ ⟨t, t', i, j, _, e⟩ => ⟨((t, i), t', j), e.symm⟩) <|
    ((Set.finite_univ.prod h).image fun x => w x.1 * eval₂ (ψ x.1.1.1) (fun j => w (x.1.1, j)) x.2).subset fun _ ⟨t, i, f, m, e⟩ => ⟨((t, i), f), ⟨trivial, m⟩, e.symm⟩

theorem gens_zero [IsDomain A] (n : w ≠ 0) : (∀ g ∈ gens w ψ S, g = 0) ↔ ∃ t, (∀ t' ≠ t, ∀ i, w (t', i) = 0) ∧ ∀ f ∈ S, eval₂ (ψ t.1) (fun i => w (t, i)) f = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨⟨t, i⟩, n : w _ ≠ 0⟩ := Function.ne_iff.1 n
    exact ⟨t, fun t' k j => by simpa [n] using h _ (.inl ⟨t, t', i, j, k.symm, rfl⟩), fun f m => by simpa [n] using h _ (.inr ⟨t, i, f, m, rfl⟩)⟩
  rintro ⟨u, a, b⟩ _ (⟨t, t', i, j, n, rfl⟩ | ⟨t, i, f, m, rfl⟩) <;> by_cases h : t = u
  exacts [by rw [a t' (h ▸ n.symm), mul_zero], by rw [a _ h, zero_mul], by rw [h, b f m, mul_zero], by rw [a _ h, zero_mul]]

end

variable [Fintype σ] {α : Type}

def form (W : Matrix α σ A) (x : α) : MvPolynomial σ A := ∑ a, W x a • X a

theorem map_form (h : A →+* B) (W : Matrix α σ A) (x) : MvPolynomial.map h (form W x) = form (W.map h) x := by simp [form, smul_eq_C_mul]

theorem subst_form (g : Matrix σ σ A) (W : Matrix α σ A) (x) : Count.subst g (form W x) = form (W * g) x := by
  simp only [form, Count.subst, map_sum, map_smul, aeval_X, Finset.smul_sum, smul_smul, mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

theorem eval_form (h : A →+* B) (z : σ → B) (W : Matrix α σ A) (x) : eval₂Hom h z (form W x) = (W.map h *ᵥ z) x := by simp [form, smul_eq_C_mul, mulVec, dotProduct]

variable {K : Type} [Field K] [NumberField K] [Fintype ι]

abbrev consts (σ : Type) (τ : K →+* Qbar) : 𝓞 K →+* MvPolynomial σ Qbar := C.comp (τ.comp (algebraMap _ K))

theorem Model.of {S : Set (MvPolynomial ι (𝓞 K))} {P : Factor} {W : Matrix (Slot K × ι) P.Var Qbar} {D : Matrix P.Var (Slot K × ι) Qbar} (left : W * D = 1) (right : D * W = 1)
    (conj : ∀ (σ : Qbar ≃+* Qbar) τ ε i a, σ (W ((τ, ε), i) a) = W ((σ.toRingHom.comp τ, ε), i) a)
    (le : gens (form W) (consts _) S ⊆ Ideal.span (MvPolynomial.map (Int.castRingHom Qbar) '' P.eqs))
    (ge : ∀ (f : P.eqs) a, ∃ n, X a ^ n * MvPolynomial.map (Int.castRingHom Qbar) f.1 ∈ Ideal.span (gens (form W) (consts _) S)) : Model S P W D := by
  refine ⟨left, right, conj, ?_⟩
  obtain ⟨S₀, sub, eq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).1 (IsNoetherian.noetherian (Ideal.span S))
  choose n ge using ge
  have := P.finite.to_subtype
  obtain ⟨s₁, h₁⟩ := spread_int (finite_gens S₀.finite_toSet) ((gens_mono sub).trans le)
  obtain ⟨s₂, h₂⟩ := spread_finite (Set.finite_range fun x : P.eqs × P.Var => X x.2 ^ n x.1 x.2 * MvPolynomial.map (Int.castRingHom Qbar) x.1.1) (Set.range_subset_iff.2 fun x => ge x.1 x.2)
  let b := RingOfIntegers.basis K
  refine ⟨s₁ ∪ s₂ ∪ .image (fun x : _ × _ => W x.1 x.2) .univ ∪ .image (fun x : _ × _ => D x.1 x.2) .univ ∪ .image (fun x : (K →+* Qbar) × _ => x.1 (b x.2)) .univ,
    fun E _ O r φ ⟨h, hr⟩ hs hφ z z0 => ?_⟩
  simp only [Finset.mem_union, or_imp, forall_and, Finset.forall_mem_image, Finset.mem_univ, forall_const, Prod.forall] at hs
  obtain ⟨⟨⟨⟨m₁, m₂⟩, mW⟩, mD⟩, mb⟩ := hs
  let W₀ : Matrix (Slot K × ι) P.Var O := fun x a => ⟨W x a, mW ..⟩
  let D₀ : Matrix P.Var (Slot K × ι) O := fun a x => ⟨D a x, mD ..⟩
  have mφ (τ : K →+* Qbar) (a) : τ.comp (algebraMap (𝓞 K) K) a ∈ O := by
    rw [← b.sum_repr a, map_sum]
    exact sum_mem fun k _ => by rw [map_zsmul]; exact zsmul_mem (mb ..) _
  let T (S : Set (MvPolynomial ι (𝓞 K))) := gens (form W₀) (fun τ => C.comp (RingHom.codRestrict _ O (mφ τ))) S
  have up (S) : MvPolynomial.map O.subtype '' T S = gens (form W) (consts _) S := image_gens _ (map_form _ _) fun _ _ => map_C ..
  have wr : W₀.map h = W.map r := Matrix.ext fun _ _ => hr _
  have down (S) : eval₂Hom h z '' T S = gens (W.map r *ᵥ z) φ S := image_gens _ (wr ▸ eval_form _ _ _) fun τ a => (eval₂Hom_C ..).trans ((hr _).trans (hφ τ a).symm)
  have w0 : W.map r *ᵥ z ≠ 0 := fun k => z0 <| by
    have : D₀ * W₀ = 1 := Matrix.map_injective O.subtype_injective (Matrix.map_mul.trans (right.trans (Matrix.map_one _ rfl rfl).symm))
    have e := congr(D₀.map h *ᵥ $k)
    rwa [← wr, mulVec_mulVec, ← Matrix.map_mul, this, Matrix.map_one _ h.map_zero h.map_one, one_mulVec, mulVec_zero] at e
  refine ⟨fun k => ((gens_zero (ψ := φ) (S := S₀) w0).1 ?_).imp fun t k => ⟨k.1, fun f m => ?_⟩, fun k f m => ?_⟩
  · rw [← down]
    refine Set.forall_mem_image.2 fun g m => (eval₂_eq_eval_map ..).trans ((Ideal.span_le (I := RingHom.ker (eval z))).2 ?_ (h₁ O m₁ E h g (up _ ▸ ⟨g, m, rfl⟩)))
    exact Set.forall_mem_image.2 fun f m => (eval₂_eq_eval_map ..).symm.trans (k f m)
  · exact (Ideal.span_le (I := RingHom.ker (eval₂Hom _ _))).2 k.2 (eq.le (Ideal.subset_span m))
  obtain ⟨a, n0 : z a ≠ 0⟩ := Function.ne_iff.1 z0
  have := (Ideal.span_le (I := RingHom.ker (eval₂Hom h z))).2 (fun g m => (gens_zero w0).2 k _ (down _ ▸ ⟨g, m, rfl⟩))
    (h₂ O m₂ _ (up S) (X a ^ n ⟨f, m⟩ a * MvPolynomial.map (Int.castRingHom O) f) ⟨(⟨f, m⟩, a), by
      simp only [_root_.map_mul, _root_.map_pow, map_X, MvPolynomial.map_map, RingHom.ext_int (O.subtype.comp _) (Int.castRingHom Qbar)]⟩)
  rw [RingHom.mem_ker, _root_.map_mul, _root_.map_pow, eval₂Hom_X', eval₂Hom_map_hom, RingHom.ext_int (h.comp _) (algebraMap ℤ E)] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ n0)

variable (K) in
theorem exists_conjugates : ∃ (β : (K →+* Qbar) → K), IsUnit (Matrix.of fun (τ : K →+* Qbar) k => τ (β k)) := by
  let β := (Module.finBasis ℚ K).reindex (Fintype.equivFinOfCardEq (Embeddings.card K Qbar)).symm
  refine ⟨β, linearIndependent_rows_iff_isUnit.1 (Fintype.linearIndependent_iff.2 fun c h => ?_)⟩
  refine Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom K Qbar).comp (fun τ : K →+* Qbar => (τ : K →* Qbar)) RingHom.coe_monoidHom_injective) c (funext fun x => ?_)
  have : ∑ τ, c τ • τ.toRatAlgHom.toLinearMap = 0 := β.ext fun k => by simpa using congrFun h k
  simpa using LinearMap.congr_fun this x

theorem s_model : St_model := fun K _ _ d c S s => by
  obtain ⟨c', ⟨e⟩⟩ : ∃ c', Nonempty (Slot K × Fin (d + c + 1) ≃ Fin (d + c' + 1)) := by
    have := Fintype.card_le_of_surjective (Prod.snd : Slot K × Fin (d + c + 1) → _) Prod.snd_surjective
    refine ⟨Fintype.card (Slot K × Fin (d + c + 1)) - (d + 1), ⟨Fintype.equivFinOfCardEq ?_⟩⟩
    rw [Fintype.card_fin] at this
    omega
  obtain ⟨β, u, hu⟩ := exists_conjugates K
  let W₁ : Matrix (Slot K × Fin (d + c + 1)) (Fin (d + c' + 1)) Qbar := (u.1 ⊗ₖ 1 ⊗ₖ 1).submatrix id e.symm
  let D₁ : Matrix (Fin (d + c' + 1)) (Slot K × Fin (d + c + 1)) Qbar := (u⁻¹.1 ⊗ₖ 1 ⊗ₖ 1).submatrix e.symm id
  have l₁ : W₁ * D₁ = 1 := by simp [W₁, D₁, ← mul_kronecker_mul, -coe_units_inv]
  have r₁ : D₁ * W₁ = 1 := by rw [← submatrix_mul _ _ _ _ _ Function.bijective_id]; simp [← mul_kronecker_mul, -coe_units_inv]
  have cj (σ : Qbar ≃+* Qbar) (τ ε i a) : σ (W₁ ((τ, ε), i) a) = W₁ ((σ.toRingHom.comp τ, ε), i) a := by simp [W₁, hu, one_apply, apply_ite σ]
  have un : union e (MvPolynomial.map (algebraMap (𝓞 K) K) '' S) = gens (fun x => X (e x)) (consts _) S := by
    have (t : Slot K) (f) : rename (fun j => e (t, j)) (MvPolynomial.map t.1 (MvPolynomial.map (algebraMap (𝓞 K) K) f)) = eval₂ (consts _ t.1) (fun j => X (e (t, j))) f := by
      induction f using MvPolynomial.induction_on <;> simp [*]
    simp only [union, gens, Set.exists_mem_image, this]
  have sm := Count.smooth_subst (s_union K d c c' e _ s) (g := W₁.submatrix e.symm id) (h := D₁.submatrix id e.symm) (by simp [r₁])
  rw [un, show ⇑(Count.subst (W₁.submatrix e.symm id)) '' _ = gens (form W₁) (consts _) S from
    image_gens (Count.subst _).toRingHom (fun x => by simp [Count.subst, form]) fun _ _ => by simp] at sm
  obtain ⟨Q, sQ, eQ⟩ := s_desc _ _ _ sm fun σ f m => gens_comp (π := σ.toRingHom.comp) (fun _ _ h => (RingHom.cancel_left σ.injective).1 h) <|
    (image_gens (MvPolynomial.map σ.toRingHom) (fun x => (map_form ..).trans (Finset.sum_congr rfl fun a _ => congrArg (· • _) (cj ..))) fun _ _ => map_C ..).le ⟨f, m, rfl⟩
  obtain ⟨E, g, z, fin, sm, reg, eq⟩ := Count.exists_factor sQ
  obtain ⟨v, hv⟩ : IsUnit (g.map ((↑) : ℤ → Qbar)) := by simpa [isUnit_iff_isUnit_det, ← Int.cast_det]
  have key : Ideal.span (gens (form (W₁ * v.1)) (consts _) S) = (Ideal.span (Count.subst (g.map (↑)) '' Q)).map (MvPolynomial.map (algebraMap ℚ Qbar)) := by
    rw [← image_gens (Count.subst v.1).toRingHom (ψ := consts _) (subst_form _ _) fun _ _ => by simp, ← Ideal.map_span, ← eQ, Ideal.map_span, Ideal.map_span, hv]
    refine congrArg _ (Set.image_comm fun f => ?_)
    induction f using MvPolynomial.induction_on <;> simp_all [Count.subst, Algebra.smul_def]
  refine ⟨⟨d, c', E, fin, sm, reg⟩, W₁ * v.1, v⁻¹.1 * D₁, rfl, .of ?_ ?_ (fun σ τ ε i a => ?_) ?_ fun f a => ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc v.1, v.mul_inv, Matrix.one_mul, l₁]
    congr!
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc D₁, r₁, Matrix.one_mul, v.inv_mul]
  · simp only [hv, mul_apply, map_sum, _root_.map_mul, cj, map_apply, map_intCast]
  · rw [← Ideal.span_le, key, ← map_image_int (algebraMap ℚ Qbar), ← Ideal.map_span _ (_ '' E)]
    exact Ideal.map_mono ((Count.le_sat _).trans eq.ge)
  · refine (eq.le (Ideal.subset_span ⟨f, f.2, rfl⟩) a).exists.imp fun n m => key.ge ?_
    simpa only [_root_.map_mul, _root_.map_pow, map_X, MvPolynomial.map_map, RingHom.ext_int ((algebraMap ℚ Qbar).comp _) (Int.castRingHom Qbar)]
      using Ideal.mem_map_of_mem (MvPolynomial.map (algebraMap ℚ Qbar)) m

end GeneralLinearForms.Link.VarietiesAutomorphy
