import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.PositionSections.Basic
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.PositionSections.DualNumbers
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.Crystalline
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Galois
open scoped Matrix TensorProduct
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.LocalAtP.Kinds
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk ArtinSoluble.L.Blk.Sen
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {C R S ν n n' : Type}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
  [NormedCommRing S] [NormedAlgebra (PadicAlgCl p) S] [NormOneClass S] [IsUltrametricDist S] [CompleteSpace S]
  [Fintype ν] [DecidableEq ν] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
variable [HasQuad K] {t : Bool} (G : Germ K C t) {γ : Kˣ →ₜ* Cˣ}

theorem const_zero {x : Per p C} {a : weil K → C} (h : ∀ w, dd 1 w x = algebraMap C _ (a w)) (w) : a w = 0 := by
  obtain ⟨Φ, pos, -⟩ := exists_isFrob K
  obtain ⟨c, rfl⟩ : ∃ c, x = algebraMap C _ c := ⟨_, congrFun (GalAux.const_of_compact (r := 1) (ρ := ofChar (1 : Kˣ →ₜ* Cˣ)) (x := fun _ => x)
    (fun _ => by ext; simp) pos (isCompact_singleton (x := GalAux.pr fun _ => x)) fun k => by
      rw [Set.mem_singleton_iff, ← sub_eq_zero, ← map_sub, ← cob_apply, ← GalAux.pr_cst_eq_zero fun _ => a (Φ ^ k)]
      exact congrArg _ (funext fun _ => (cob_char ..).trans (h _))) ()⟩
  exact (Per.isClosedEmbedding_algebraMap (p := p)).injective (by rw [← h]; simp [characterCoboundary_apply])

theorem exists_smul_eq_smul_of_dd (hp : p ≠ 2) {z z' x} {a a' : Kˣ → C} (ne : z ≠ 0)
    (h : ∀ w, dd γ w z = 0 ∧ dd γ w z' = 0 ∧ a (recip w) • z - a' (recip w) • z' = dd γ w x) : ∃ c c' : C, c ≠ 0 ∧ c • a = c' • a' := by
  have := char0 p C
  obtain ⟨F⟩ := nonempty_frame K hp
  obtain ⟨k, e⟩ := exists_mono hp (fun w => (h w).1) ne
  have W (σ) : wt γ σ = -k σ := by rw [e, wt_inv, wt_xz, Int.cast_natCast]
  obtain ⟨c, rfl⟩ := h0_eq (k := k) F hp (by simp [W]) fun w => (h w).1
  obtain ⟨c', rfl⟩ := h0_eq (k := k) F hp (by simp [W]) fun w => (h w).2.1
  have d (w) : dd γ w x = lk C F k * algebraMap C _ (c * a (recip w) - c' * a' (recip w)) := by
    rw [← (h w).2.2]; simp only [Algebra.smul_def, map_sub, map_mul]; ring
  obtain ⟨x, rfl⟩ := ellMonomial_dvd_of_dvd_coboundary F hp (fun σ i l => .of_ne_zero (by simpa [W, neg_add_eq_zero] using l.ne')) fun w => ⟨_, d w⟩
  have E := eigen_ellMonomial C F k hp
  simp only [E.characterCoboundary_eigen_mul, e, inv_mul_cancel] at d
  exact ⟨c, c', left_ne_zero_of_smul ne, funext (recip_surjective.forall.2 fun w => sub_eq_zero.1 (const_zero (fun w => E.2.injective (d w)) w))⟩

open MaxNormDualNumber

variable (p C) in
theorem isHom_algebraMap_maxNormDualNumber : IsHom p (algebraMap C (MaxNormDualNumber C)) := IsLin.isHom MaxNormDualNumber.tower (continuous_algebraMap _ _)

def pair (x y : Per p C) : Per p (MaxNormDualNumber C) := Per.map (isHom_algebraMap_maxNormDualNumber p C) x + ε C • Per.map (isHom_algebraMap_maxNormDualNumber p C) y

theorem pair_bij : (∀ z : Per p (MaxNormDualNumber C), ∃ x y, pair x y = z) ∧ ∀ {x y x' y' : Per p C}, pair x y = pair x' y' → x = x' ∧ y = y' := by
  obtain ⟨e, h, -⟩ := exists_perEquiv (isHom_algebraMap_maxNormDualNumber p C)
  have k (x y) : pair x y = e (1 ⊗ₜ x + ε C ⊗ₜ y) := by
    rw [pair, ← h, ← h, ← map_smul, ← map_add, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  simp only [k, e.surjective.forall, e.injective.eq_iff]
  refine ⟨fun z => ?_, fun h => ⟨?_, ?_⟩⟩
  · refine CompatibilityTheory.TensorProduct.induction_on z ⟨0, 0, by simp⟩ (fun a x => ⟨re a • x, im a • x, ?_⟩) ?_
    · rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul, ← MaxNormDualNumber.eq]
    · rintro _ _ ⟨x, y, rfl⟩ ⟨x', y', rfl⟩
      exact ⟨x + x', y + y', by simp only [TensorProduct.tmul_add]; abel⟩
  · simpa using congrArg (fun z => TensorProduct.lid C _ ((re (C := C)).toLinearMap.rTensor (Per p C) z)) h
  · simpa using congrArg (fun z => TensorProduct.lid C _ ((im (C := C)).rTensor (Per p C) z)) h

theorem ε_pair (x y : Per p C) : ε C • pair x y = pair 0 x := by simp [pair, smul_smul]

def tan : G.R →+* MaxNormDualNumber C := q.comp G.jet.toRingHom

theorem tan_apply (r) : tan G r = algebraMap C _ (G.centre r) + algebraMap C _ ((G.jet r).coeff 1) * ε C := rfl

theorem hom_tan : IsHom p (tan G) := IsLin.isHom (fun a => by
  rw [IsScalarTower.algebraMap_apply (PadicAlgCl p) C G.R, ← MaxNormDualNumber.tower a, tan_apply, AlgHomClass.commutes, AlgHom.commutes]; simp)
  (((continuous_algebraMap C _).comp G.centre.continuous).add (((continuous_algebraMap C _).comp (G.cont 1)).mul continuous_const))

theorem ε_tan (y) : ε C • Per.map (hom_tan G) y = pair 0 (dn G G.centre y) := by
  have R : IsHom p (re (C := C)).toRingHom := IsLin.isHom (fun _ => rfl) continuous_re
  have mm {A : Type} [NormedCommRing A] [Algebra (Unr p) A] [Coef p A] {f : A →+* MaxNormDualNumber C} {g} (h : IsHom p f) (k : IsHom p g)
      (e : ∀ a, re (f a) = g a) (x) : Per.map R (Per.map h x) = Per.map k x := by
    obtain rfl : re.toRingHom.comp f = g := RingHom.ext e
    exact Per.map_map ..
  obtain ⟨a, b, e⟩ := pair_bij.1 (Per.map (hom_tan G) y)
  rw [dn, ← mm (hom_tan G) _ (by simp [tan_apply]), ← e, ε_pair]
  exact congrArg _ (by rw [pair, map_add, mm (isHom_algebraMap_maxNormDualNumber p C) .id re.commutes]; simp)

theorem twistedCoboundary_pair {δ} (s : Spec (tan G) (cst G γ * G.χ) δ) {x y} {v : weil K → Per p C} (h : ∀ w, dd δ w (pair x y) = pair 0 (v w)) (w) :
    dd γ w x = 0 ∧ v w = G.dir (recip w) • x + dd γ w y := by
  have : dd δ w (pair x y) = pair (dd γ w x) (G.dir (recip w) • (dd γ w x + x) + dd γ w y) := by
    have e : (δ (recip w) : MaxNormDualNumber C) = algebraMap C _ (γ (recip w)) * (1 + algebraMap C _ (G.dir (recip w)) * ε C) := by
      rw [← s.eq, BlockBundleRank.mul_val, map_mul]; simp [tan_apply, Germ.dir]
    simp only [pair, characterCoboundary_apply, e, map_add, map_sub, Per.map_smul, Per.map_act, smul_add w.1, smul_comm w.1 (ε C)]
    generalize w.1 • Per.map (isHom_algebraMap_maxNormDualNumber p C) x = a, w.1 • Per.map (isHom_algebraMap_maxNormDualNumber p C) y = b
    linear_combination (norm := module) (algebraMap C (MaxNormDualNumber C) (γ (recip w)) * algebraMap C (MaxNormDualNumber C) (G.dir (recip w)) * ε_sq (C := C)) • b
  obtain ⟨a, b⟩ := pair_bij.2 (this.symm.trans (h w))
  exact ⟨a, by rw [← b, a, zero_add]⟩

theorem map_κ_eq_zero {ρ : ContinuousWeilRep K R n} (M : Model ρ) {f : R →+* S} {ρ'} (h : Over f ρ ρ') (a : S) (u) :
    a • h.map (M.κ (.refl ρ) u) = 0 ↔ ∃ y, M.d₀.map f *ᵥ y = a • (f ∘ u.1) := by
  have : f ∘ u.1 ∈ LinearMap.ker (M.d₁.map f).mulVecLin :=
    funext fun i => (f.map_mulVec M.d₁ u.1 i).symm.trans ((congrArg f (congrFun u.2 i)).trans f.map_zero)
  rw [M.map_κ (.refl ρ) h h rfl u ⟨f ∘ u.1, this⟩ fun _ => rfl, ← map_smul, M.κ_eq_zero]; rfl

variable {G}

theorem lead_model {W : ContinuousWeilRep K C n} {ρ} (e : G.rep W = ρ) (M : Model ρ) {o y v} (l : G.Lead W o y v) :
    ∃ (a b : Z1 ρ) (u u' : _), a.1 = y ∧ G.ev G.centre b.1 = v ∧ M.κ (.refl ρ) u = Coh.mk ρ a ∧ M.κ (.refl ρ) u' = Coh.mk ρ b ∧
      ∀ k, ∃ s, G.jet (u.1 k) = PowerSeries.X ^ o * s ∧ s.constantCoeff = G.centre (u'.1 k) := by
  subst e
  revert y v
  apply lead_ind
  · rintro r ⟨s, e⟩ y m
    obtain ⟨u, h⟩ := M.surj (.refl _) (Coh.mk _ ⟨y, m⟩)
    have : (G.jet r).coeff o = s.constantCoeff := by simp [e, PowerSeries.coeff_X_pow_mul']
    refine ⟨r • ⟨y, m⟩, algebraMap C G.R s.constantCoeff • ⟨y, m⟩, r • u, algebraMap C G.R s.constantCoeff • u, rfl,
      by ext; simp [ev_apply, this], by rw [map_smul, map_smul, h], by rw [map_smul, map_smul, h], fun k => ⟨s * G.jet (u.1 k), ?_, ?_⟩⟩
    · simp [e, mul_assoc]
    · change _ = G.centre (_ * _); rw [map_mul, map_mul, AlgHomClass.commutes]; rfl
  · exact ⟨0, 0, 0, 0, rfl, by ext; simp [ev_apply], by rw [map_zero, map_zero], by rw [map_zero, map_zero], fun _ => ⟨0, by simp⟩⟩
  · intro _ _ _ _ h k
    obtain ⟨a, b, u, v, h₁, h₂, h₃, h₄, h⟩ := h
    obtain ⟨a', b', u', v', k₁, k₂, k₃, k₄, k⟩ := k
    choose s h using h
    choose s' k using k
    exact ⟨a + a', b + b', u + u', v + v', by simp [h₁, k₁], by ext; simp [ev_apply, ← h₂, ← k₂], by rw [map_add, map_add, h₃, k₃],
      by rw [map_add, map_add, h₄, k₄], fun i => ⟨s i + s' i, by simp [h, k, mul_add]⟩⟩

theorem bockstein (hp : p ≠ 2) (d : G.dir ≠ 0) {o y v} (l : G.Lead (ofChar γ) o y v) (h : ∀ f ∈ G.far, cls (G.fib (ofChar γ) f) (G.ev f y) = 0) :
    ∃ z x, ∀ w, dd γ w z = 0 ∧ v w () = G.dir (recip w) • z + dd γ w x := by
  obtain ⟨M⟩ := nonempty_model hp (ofChar (cst G γ * G.χ))
  obtain ⟨a, b, u, u', rfl : _ = y, rfl : _ = v, ha, hb, k⟩ := lead_model (rep_char G γ) M l
  choose s e e' using k
  obtain ⟨α, β, one, rel⟩ := exists_rel_curve (fun f : G.far => f.1.toRingHom) (fun r h => G.dense r fun f m => h ⟨f, m⟩) G.jet.toRingHom M.d₀ u.1
    (fun f => by
      have O := over_fib G f.1 (ofChar γ)
      rw [rep_char] at O
      simpa only [one_smul] using (map_κ_eq_zero M O 1 u).1 (by rw [one_smul, ha, ← cls_eq a.2, Over.map_cls _ a.2]; exact h f f.2)) e
  obtain ⟨δ, T⟩ : ∃ δ, Spec (tan G) (cst G γ * G.χ) δ := ⟨_, (hom_tan G).spec _⟩
  have H (x : LinearMap.ker (cob (ofChar δ))) : ε C • x = 0 := by
    obtain ⟨z, y, e⟩ := pair_bij.1 (x.1 ())
    have := twistedCoboundary_pair G T (x := z) (y := y) (v := fun _ => 0) fun w => by rw [e, ← cob_char x.1 w (), x.2]; simp [pair]
    obtain rfl : z = 0 := by
      by_contra ne
      obtain ⟨c, c', n, e⟩ := exists_smul_eq_smul_of_dd (z' := 0) (x := -y) (a := G.dir) (a' := 0) hp ne fun w =>
        ⟨(this w).1, map_zero _, by rw [smul_zero, sub_zero, map_neg]; exact eq_neg_of_add_eq_zero_left (this w).2.symm⟩
      simp [n, d] at e
    exact Subtype.ext (funext fun _ => show ε C • x.1 () = 0 by rw [← e, ε_pair]; simp [pair])
  obtain ⟨E⟩ := M.h0 T.over
  obtain ⟨y, hy⟩ := MaxNormDualNumber.exists_eq (a := q α) (b := q ∘ β) (u := q ∘ s) (M.d₀.map (tan G))
    (fun b h => congrArg Subtype.val (E.map_eq_zero_iff.1 ((E.map_smul (ε C) ⟨b, h⟩).trans (H _))))
    (one.imp (fun h => by simp [h]) (.imp fun i h => by simp [h])) (funext fun k => by simpa [Matrix.mulVec, dotProduct, tan] using congrArg q (rel k))
  have : ε C • T.over.map (M.κ (.refl _) u') = 0 := by
    rw [map_κ_eq_zero]
    exact ⟨y, hy.trans (funext fun k => (ε_q _).trans (.trans (by rw [e']; rfl) (ε_q (G.jet (u'.1 k))).symm))⟩
  rw [hb, ← cls_eq b.2, Over.map_cls _ b.2, ← cls_smul _ (T.over.mem b.2), cls_zero_iff (Submodule.smul_mem _ _ (T.over.mem b.2))] at this
  obtain ⟨x, h⟩ := this
  obtain ⟨z, x, rfl⟩ := pair_bij.1 x
  exact ⟨z, x, twistedCoboundary_pair G T fun w => (h w).trans (ε_tan G _)⟩

end ArtinAllFields.EF.LocalAtP.Kinds
