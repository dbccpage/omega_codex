import Gln.ArtinConjecture.AllFields.Lifts.WordAlgebra.HenselBaseChange
noncomputable section
attribute [-simp] smul_eq_zero smul_eq_zero_iff_left smul_eq_zero_iff_right IsRegular.smul_eq_zero_iff_right IsRegular.smul_right_inj
set_option synthInstance.maxHeartbeats 60000
namespace ArtinAllFields.GaloisLifts.WordAlgebraLifts
open CategoryTheory IsLocalRing ArtinSoluble ArtinSoluble.CA Polynomial
variable {B R R' α α' β : Type} [CommRing B] [CommRing R] [CommRing R'] {g : B →+* R} {g' : R →+* R'}

theorem mon_ind {P : FreeAlgebra B α → Prop} (of : ∀ (c : B) w, P (c • mon B w)) (add : ∀ f f', P f → P f' → P (f + f')) (f) : P f := by
  have : f ∈ Submodule.span B (.range (mon B)) := by
    have : f ∈ (Algebra.adjoin B (.range (FreeAlgebra.ι B))).toSubmodule := by simp
    rwa [Algebra.adjoin_eq_span, ← FreeMonoid.mrange_lift] at this
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 this
  exact Finset.sum_induction _ P add (by simpa using of 0 1) fun _ _ => of _ _
@[simp] theorem chg_ι (a : α) : chg g (.ι B a) = .ι R a := let _ := g.toAlgebra; FreeAlgebra.lift_ι_apply ..
@[simp] theorem chg_mon (w : FreeMonoid α) : chg g (mon B w) = mon R w :=
  DFunLike.congr_fun (FreeMonoid.hom_eq (f := (chg g).toMonoidHom.comp (mon B)) (g := mon R) chg_ι) w
@[simp] theorem chg_smul (c : B) (f : FreeAlgebra B α) : chg g (c • f) = g c • chg g f :=
  let _ := g.toAlgebra; (map_smul (FreeAlgebra.lift B (FreeAlgebra.ι R (X := α))) c f).trans (algebraMap_smul R c _).symm
@[simp] theorem chg_chg (f : FreeAlgebra B α) : chg g' (chg g f) = chg (g'.comp g) f := by
  induction f using mon_ind <;> simp [*]
@[simp] theorem form_mon (u : FreeMonoid α → R) (w) : form g u (mon B w) = u w := by
  let _ := g.toAlgebra
  rw [show mon B w = FreeAlgebra.basisFreeMonoid B α w by simp [mon, FreeAlgebra.basisFreeMonoid, FreeAlgebra.equivMonoidAlgebraFreeMonoid]]
  exact Module.Basis.constr_basis _ ℕ u w
@[simp] theorem form_chg (u : FreeMonoid α → R') (f) : form g' u (chg g f) = form (g'.comp g) u f := by
  induction f using mon_ind <;> simp [*]

section
variable {𝔼 𝔼' : Type} [Ring 𝔼] [Algebra B 𝔼] [Ring 𝔼'] [Algebra R 𝔼'] {z ε ε' : 𝔼}

theorem IsCorner.isFit [IsLocalRing B] (h : IsCorner z ε) : IsFit B z ε := ⟨h.idem, h.right.trans h.left.symm, h.inv, 1, by simp [mul_sub, h.right]⟩
theorem IsFit.map [IsLocalRing B] [IsLocalRing R] (h : IsFit B z ε) (g : B →+* R) [IsLocalHom g] (t : 𝔼 →+* 𝔼')
    (ht : ∀ (c : B) a, t (c • a) = g c • t a) : IsFit R (t z) (t ε) := by
  obtain ⟨i, c, ⟨u, a, b⟩, n, s⟩ := h
  refine ⟨by rw [← map_mul, i], c.map t, ⟨t u, by simp only [← map_mul, a, b, and_self]⟩, n, ?_⟩
  rw [← t.map_one, ← map_sub, ← map_mul, ← map_pow]
  exact Submodule.smul_induction_on s (fun r h a _ => ht r a ▸ Submodule.smul_mem_smul (map_nonunit g r h) trivial) fun _ _ a b => by
    rw [map_add]; exact add_mem a b

variable [IsCNL B] [Module.Finite B 𝔼]

theorem small_iff : Small B z ↔ ∃ (q : B[X]) (n : ℕ), aeval z q = 0 ∧ q.map (residue B) = X ^ n := by
  refine ⟨fun ⟨n, h⟩ => ?_, fun ⟨q, n, e, h⟩ => ⟨n, ?_⟩⟩
  · obtain ⟨q, k, e, h⟩ := HenselBaseChange.exists_poly h
    replace h : q.map (residue B) = X ^ k := h
    exact ⟨q.comp (X ^ n), n * k, by simpa [aeval_comp], by simp [Polynomial.map_comp, h, pow_mul]⟩
  · rw [show z ^ n = aeval z (X ^ n - q) by simp [e], aeval_eq_sum_range]
    exact sum_mem fun i _ => Submodule.smul_mem_smul (HenselBaseChange.coeff_mem h i) trivial
variable (B z) in
theorem exists_fitting_polynomial : ∃ q : B[X], X ∣ q ∧ IsFit B z (aeval z q) := by
  let C := Algebra.adjoin B {z}
  have : Module.Finite B C := .of_injective C.val.toLinearMap Subtype.val_injective
  let t : C := ⟨z, Algebra.subset_adjoin rfl⟩
  obtain ⟨u, i, s⟩ := HenselBaseChange.hensel B t
  obtain ⟨q, e⟩ := Algebra.adjoin_mem_exists_aeval B z u.2
  refine ⟨X * q, dvd_mul_right _ _, ?_⟩
  rw [map_mul, aeval_X, e]
  exact IsFit.map ⟨i, .all _ _, ⟨u, rfl, mul_comm _ _⟩, s⟩ (.id B) C.val.toRingHom fun _ _ => rfl
theorem IsFit.natural {z' a} (h : IsFit B z ε) (h' : IsFit B z' ε') (e : z * a = a * z') : ε * a = a * ε' := by
  obtain ⟨u, -, hu⟩ := h.inv
  obtain ⟨u', hu', -⟩ := h'.inv
  have c {b b'} (k : Commute z b) (k' : Commute z' b') : b * a * b' * z' = z * (b * a * b') :=
    (SemiconjBy.mul_left k.symm (show SemiconjBy a z' z from e.symm)).mul_left k'.symm
  have k := (Commute.one_right z).sub_right h.comm
  have e1 : ε * a * (1 - ε') = 0 := HenselBaseChange.vanish (a := u) (.inr h'.small) (by
    rw [← mul_assoc _ z', mul_assoc u, c h.comm ((Commute.one_right z').sub_right h'.comm)]
    simp only [← mul_assoc, hu, h.idem]; rw [mul_assoc, (IsIdempotentElem.one_sub h'.idem).eq])
  have e2 : (1 - ε) * a * ε' = 0 := HenselBaseChange.vanish (b := u') (.inl h.small) (by
    rw [k.eq, mul_assoc _ z, ← c k h'.comm]
    simp only [mul_assoc, hu', h'.idem]; rw [← mul_assoc, (IsIdempotentElem.one_sub h.idem).eq])
  linear_combination (norm := noncomm_ring) e1 - e2
theorem IsFit.unique (h : IsFit B z ε) (h' : IsFit B z ε') : ε = ε' := by simpa using h.natural h' (a := 1) (by simp)
end

namespace Mod
variable {M : Mod B α β} {M' : Mod R α β} {M'' : Mod R' α β} {j : ℤ} {ε ε' a b : M.E} {I I' : Ideal B} {r r' : B}

theorem Finite.finite_E [IsNoetherianRing B] (h : M.Finite) : Module.Finite B M.E := by
  obtain ⟨_, b, h⟩ := h
  refine .of_injective (LinearMap.pi fun i : Finset.Icc (-b) b => LinearMap.proj (R := B) (φ := fun i => Module.End B (M.H i)) i.1) fun f g e => funext fun i => ?_
  rcases lt_or_ge b |i| with l | l
  · exact LinearMap.ext fun _ => (h i l).elim _ _
  · exact congrFun e ⟨i, Finset.mem_Icc.2 (abs_le.1 l)⟩
theorem Finite.finite_quot [IsNoetherianRing B] (h : M.Finite) : Module.Finite B (FreeAlgebra B α ⧸ M.ker) :=
  have := h.finite_E; .equiv M.act.toLinearMap.quotKerEquivRange.symm

theorem Line.idem (h : M.Line j ε I) : ε * ε = ε := by
  obtain ⟨o, ξ, e, s, -⟩ := h
  ext i v
  rcases eq_or_ne i j with rfl | n
  · obtain ⟨r, h⟩ := s v; simp [h, e]
  · simp [o i n]
theorem Line.smul_eq_zero (h : M.Line j ε I) : r • ε = 0 ↔ r ∈ I := by
  obtain ⟨o, ξ, e, s, a⟩ := h
  refine .trans ⟨fun h => by simpa [e] using congr($h j ξ), fun z => ?_⟩ (a r)
  ext i v
  rcases eq_or_ne i j with rfl | n
  · obtain ⟨c, h⟩ := s v; simp [h, smul_comm r c, z]
  · simp [o i n]
theorem Line.exists_val (h : M.Line j ε I) (f : M.E) : ∃ r : B, Val ε f r := by
  obtain ⟨o, ξ, -, s, -⟩ := h
  refine (s (f j ξ)).imp fun r e => funext fun i => LinearMap.ext fun v => ?_
  rcases eq_or_ne i j with rfl | n
  · obtain ⟨c, h⟩ := s v; simp [h, smul_comm r c, e]
  · simp [o i n]
theorem Line.val_iff (h : M.Line j ε I) (v : Val ε a r) : Val ε a r' ↔ r - r' ∈ I := by
  rw [← h.smul_eq_zero, sub_smul, sub_eq_zero, Val, v]
theorem Line.conj (h : M.Line j ε I) (v : Val ε (b * a) (1 : B)) : M.Line j (a * ε * b) I := by
  obtain ⟨o, ξ, e, s, an⟩ := h
  have k : ε j (b j (a j ξ)) = ξ := by simpa [e] using LinearMap.congr_fun (congrFun v j) ξ
  exact ⟨fun i n => by simp [o i n], a j ξ, by simp [k], fun v => (s (b j v)).imp fun r e => by simp [e], fun r =>
    .trans ⟨fun h => by simpa [k] using congr(ε j (b j $h)), fun h => by rw [← map_smul, h, map_zero]⟩ (an r)⟩
theorem Line.eq [IsLocalRing B] (h : M.Line j ε I) (h' : M.Line j ε' I') (ne : I ≠ ⊤) (v : Val ε (b * ε' * a) r) (u : IsUnit r) : I = I' := by
  obtain ⟨ξ, e, s, an⟩ := h.top
  obtain ⟨ξ', -, s', an'⟩ := h'.top
  obtain ⟨c, hc⟩ := s' (a j ξ)
  obtain ⟨d, hd⟩ := s (b j ξ')
  have : c * d - r ∈ I := (an _).1 (by simpa [e, hc, hd, sub_smul, sub_eq_zero, mul_smul] using LinearMap.congr_fun (congrFun v j) ξ)
  obtain ⟨uc, ud⟩ := IsUnit.mul_iff.1 <| of_not_not fun n : c * d ∈ maximalIdeal B => (Submodule.sub_mem_iff_right _ n).1 (le_maximalIdeal ne this) u
  ext t
  refine ⟨fun h => (I'.mul_unit_mem_iff_mem uc).1 ((an' _).1 ?_), fun h => (I.mul_unit_mem_iff_mem ud).1 ((an _).1 ?_)⟩
  · simpa [hc, mul_smul] using congr(ε' j (a j $((an t).2 h)))
  · simpa [hd, mul_smul] using congr(ε j (b j $((an' t).2 h)))
theorem Line.sandwich (h : M.Line j ε I) (c : IsCorner b ε) (v : Val ε a r) (u : IsUnit r) : IsCorner (b * a * b) ε := by
  obtain ⟨u, rfl⟩ := u
  obtain ⟨i, l, r, t, e, e'⟩ := c
  have k : b * a * b = (u : B) • (b * b) := by
    have := congr(b * $v * b)
    simp only [mul_smul_comm, smul_mul_assoc, ← mul_assoc, r] at this
    rwa [mul_assoc _ ε, l] at this
  refine ⟨i, by simp only [← mul_assoc, l], by simp only [mul_assoc, r], (↑u⁻¹ : B) • (t * t), ?_, ?_⟩
  · rw [k, smul_mul_smul_comm, Commute.mul_mul_mul_comm (e.trans e'.symm), e, i, u.mul_inv, one_smul]
  · rw [k, smul_mul_smul_comm, Commute.mul_mul_mul_comm (e'.trans e.symm), e', i, u.inv_mul, one_smul]

@[simp] theorem act_ι (l) : M.act (.ι B l) = M.Z l := FreeAlgebra.lift_ι_apply ..
@[simp] theorem Ext.hom_Z (X : M.Ext M' g) (l) : X.hom (M.Z l) = M'.Z l := funext (X.choose_spec.1 l)
theorem Ext.spec (X : M.Ext M' g) (i) : ∃ η : M.H i →ₛₗ[g] M'.H i, IsExt η ∧ ∀ a v, X.hom a i (η v) = η (a i v) :=
  let _ := g.toAlgebra
  ⟨IsExt.of g (X.choose i), .mk, fun a v => congrArg (fun x => X.choose i ((a i).baseChange R x)) ((X.choose i).symm_apply_apply (1 ⊗ₜ v))⟩
theorem ext_iff : M.Ext M' g ↔
    ∀ i, ∃ η : M.H i →ₛₗ[g] M'.H i, IsExt η ∧ (∀ l v, M'.Z l i (η v) = η (M.Z l i v)) ∧ ∀ t v, M'.T t i (η v) = η (M.T t i v) := by
  let _ := g.toAlgebra
  refine ⟨fun X i => (X.spec i).imp fun η h => ⟨h.1, fun l => X.hom_Z l ▸ h.2 _, fun t => X.choose_spec.2 t i ▸ h.2 (M.T t)⟩, fun h => ?_⟩
  choose η h z t using h
  choose e he using id h
  have k (i) {a : Module.End B (M.H i)} {b : Module.End R (M'.H i)} (c : ∀ v, b (η i v) = η i (a v)) : (e i).conj (a.baseChange R) = b :=
    LinearMap.ext ((h i).ind (fun r v => by rw [map_smul, map_smul, c]; simp [← he]) fun _ _ a b => by simp only [map_add, a, b])
  exact ⟨e, fun l i => k i (z i l), fun l i => k i (t i l)⟩
variable (M g) in
theorem ext_map : M.Ext (M.map g) g := ⟨fun _ => .refl _ _, fun _ _ => rfl, fun _ _ => rfl⟩
variable (M) in
theorem Ext.refl : M.Ext M (.id B) := ext_iff.2 fun i => ⟨.id, ⟨TensorProduct.lid B (M.H i), one_smul B⟩, fun _ _ => rfl, fun _ _ => rfl⟩
theorem Ext.trans (X : M.Ext M' g) (X' : M'.Ext M'' g') : M.Ext M'' (g'.comp g) := ext_iff.2 fun i => by
  obtain ⟨η, h, z, t⟩ := ext_iff.1 X i
  obtain ⟨η', h', z', t'⟩ := ext_iff.1 X' i
  exact (h.trans h').imp fun θ k => ⟨k.1, by simp [k.2, z, t, z', t']⟩
theorem Ext.cancel (X : M.Ext M' g) (X' : M.Ext M'' (g'.comp g)) : M'.Ext M'' g' := ext_iff.2 fun i => by
  obtain ⟨η, h, z, t⟩ := ext_iff.1 X i
  obtain ⟨η', h', z', t'⟩ := ext_iff.1 X' i
  refine (h.cancel h').imp fun θ k => ⟨k.1, fun _ => ?_, fun _ => ?_⟩ <;> exact h.ind (by simp [k.2, z, t, z', t']) (by simp +contextual)
theorem Ext.finite (X : M.Ext M' g) (h : M.Finite) : M'.Finite := by
  let _ := g.toAlgebra
  obtain ⟨e, -⟩ := X
  obtain ⟨_, b, h⟩ := h
  exact ⟨fun i => .equiv (e i), b, fun i l => have := h i l; (e i).surjective.subsingleton⟩
@[simp] theorem Ext.hom_smul (X : M.Ext M' g) (c : B) (a : M.E) : X.hom (c • a) = g c • X.hom a := funext fun i =>
  let ⟨_, h, e⟩ := X.spec i; LinearMap.ext (h.ind (by simp [e]) fun _ _ a b => by simp only [map_add, a, b])
@[simp] theorem Ext.hom_act (X : M.Ext M' g) (f) : X.hom (M.act f) = M'.act (chg g f) := by
  induction f <;> simp [*, Algebra.algebraMap_eq_smul_one]
@[simp] theorem Ext.hom_T (X : M.Ext M' g) (t) : X.hom (M.T t) = M'.T t := funext (X.choose_spec.2 t)
theorem Ext.val (X : M.Ext M' g) (v : Val ε a r) : Val (X.hom ε) (X.hom a) (g r) := by simpa [Val] using congrArg X.hom v
theorem Ext.line (X : M.Ext M' g) (h : M.Line j ε I) : M'.Line j (X.hom ε) (I.map g) := by
  obtain ⟨o, ξ, e, s, an⟩ := h
  refine ⟨fun i n => let ⟨_, h, e⟩ := X.spec i; LinearMap.ext (h.ind (by simp [e, o i n]) (by simp +contextual)), ?_⟩
  obtain ⟨η, h, c⟩ := X.spec j
  choose s hs using s
  refine ⟨η ξ, by rw [c, e], h.ind (fun r v => ⟨r * g (s v), by simp [c, hs, mul_smul]⟩) fun _ _ ⟨r, a⟩ ⟨r', b⟩ => ⟨r + r', by simp [a, b, add_smul]⟩,
    fun r => ⟨fun z => ?_, fun m => ?_⟩⟩
  · have k (v) (r : B) (e : ε j v = r • ξ) : Ideal.Quotient.mk (I.map g) (g (s v)) = Ideal.Quotient.mk _ (g r) := by
      rw [Ideal.Quotient.eq, ← map_sub]; exact Ideal.mem_map_of_mem _ ((an _).1 (by rw [sub_smul, ← hs, e, sub_self]))
    obtain ⟨F, hF⟩ := h.lift (U := R ⧸ I.map g) ⟨⟨fun v => Ideal.Quotient.mk _ (g (s v)), fun v w => by
      simpa using k (v + w) (s v + s w) (by rw [map_add, hs, hs, add_smul])⟩, fun r v => by
      simpa [Algebra.smul_def] using k (r • v) (r * s v) (by rw [map_smul, hs, mul_smul])⟩
    simpa [hF, k ξ 1 (by simp [e]), Algebra.smul_def, Ideal.Quotient.eq_zero_iff_mem] using congrArg F z
  · exact (Ideal.map_le_iff_le_comap (f := g) (I := I) (K := Ideal.torsionOf R _ (η ξ))).2 (fun r m => show g r • η ξ = 0 by rw [← η.map_smulₛₗ, (an r).2 m, map_zero]) m
theorem Ext.ker [IsNoetherianRing B] (X : M.Ext M' g) (h : M.Finite) (fl : g.Flat) : M'.ker = .span R (chg g '' M.ker) := by
  classical
  refine le_antisymm (fun F (z : M'.act F = 0) => ?_) (Submodule.span_le.2 <| Set.forall_mem_image.2 fun f (z : M.act f = 0) =>
    show M'.act _ = 0 by rw [← X.hom_act, z, map_zero])
  let ev {B : Type} [CommRing B] (M : Mod B α β) (t : Σ i, M.H i) : FreeAlgebra B α →ₗ[B] M.H t.1 := ⟨⟨(M.act · t.1 t.2), by simp⟩, by simp⟩
  have key (s : Finset (Σ i, M.H i)) : F ∈ Submodule.span R (chg g '' ↑(s.inf fun t => (ev M t).ker)) := by
    induction s using Finset.induction with
    | empty =>
      clear z
      induction F using mon_ind with
      | of c w => exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨mon B w, by simp, chg_mon w⟩)
      | add _ _ a b => exact add_mem a b
    | insert t s _ ih =>
      obtain ⟨η, h, c⟩ := X.spec t.1
      rw [Finset.inf_insert]
      exact h.ker fl ⟨⟨chg g, map_add _⟩, chg_smul⟩ (ev M t) (ev M' ⟨t.1, η t.2⟩) (fun f => by simp [ev, ← c]) ih (by simp [ev, z])
  obtain ⟨fin, b, h⟩ := h
  choose s hs using fun i => (fin i).fg_top
  refine Submodule.span_mono (Set.image_mono fun f m => ?_) (key ((Finset.Icc (-b) b).sigma s))
  change M.act f = 0
  funext i
  rcases lt_or_ge b |i| with l | l
  · exact LinearMap.ext fun _ => (h i l).elim _ _
  · exact LinearMap.ext_on (hs i) fun v k => Submodule.mem_finsetInf.1 m ⟨i, v⟩ (Finset.mem_sigma.2 ⟨Finset.mem_Icc.2 (abs_le.1 l), k⟩)
theorem Ext.form [IsNoetherianRing B] (X : M.Ext M' g) (h : M.Finite) (fl : g.Flat) {u : FreeMonoid α → R'}
    (k : ∀ f, M.act f = 0 → form (g'.comp g) u f = 0) (f) : M'.act f = 0 → form g' u f = 0 :=
  fun z => (Submodule.span_le (p := (WordAlgebraLifts.form g' u).ker)).2 (Set.forall_mem_image.2 fun f z => (form_chg u f).trans (k f z)) ((X.ker h fl).le z)

theorem Ext.injective [IsLocalRing B] [IsLocalRing R] [IsLocalHom g] (X : M.Ext M' g) (fl : g.Flat) : Function.Injective X.hom :=
  fun a b e => funext fun i => LinearMap.ext fun v => let ⟨_, h, c⟩ := X.spec i; h.injective fl (by rw [← c, ← c, e])
theorem Ext.line_down [IsLocalRing B] [IsLocalRing R] [IsLocalHom g] (X : M.Ext M' g) (fl : g.Flat) {J} (h : M'.Line j (X.hom ε) J) :
    ∃ I, M.Line j ε I ∧ I.map g = J := by
  suffices ∃ I, M.Line j ε I from this.imp fun I l => ⟨l, Ideal.ext fun _ => (X.line l).smul_eq_zero.symm.trans h.smul_eq_zero⟩
  obtain ⟨o, ξ', e, s, -⟩ := h
  obtain ⟨η, h, c⟩ := X.spec j
  obtain ⟨ξ, u, k⟩ : ∃ (ξ : _) (u : Rˣ), η ξ = (u : R) • ξ' := by
    by_contra! n
    have : ∀ w, ∃ r ∈ maximalIdeal R, X.hom ε j w = r • ξ' := h.ind (fun r v => by
      obtain ⟨t, e⟩ := s (η v)
      exact ⟨r * t, Ideal.mul_mem_left _ _ fun u : IsUnit t => n _ u.unit ((c _ _).symm.trans e), by simp [e, mul_smul]⟩)
      fun _ _ ⟨r, m, a⟩ ⟨r', m', b⟩ => ⟨r + r', add_mem m m', by simp [a, b, add_smul]⟩
    obtain ⟨r, m, k⟩ := this ξ'
    exact n 0 (isUnit_one_sub_self_of_mem_nonunits r m).unit (by simp [sub_smul, ← k, e])
  refine ⟨Ideal.torsionOf B _ ξ, fun i n => LinearMap.ext fun v => let ⟨_, h, c⟩ := X.spec i; h.injective fl (by simp [← c, o i n]), ξ,
    h.injective fl (by simp [← c, k, e]), fun v => ?_, fun _ => .rfl⟩
  obtain ⟨t, e⟩ := s (η v)
  exact (Submodule.mem_span_singleton.1 (h.mem_span fl (r := t * ↑u⁻¹) (v := ε j v) (ξ := ξ) (by simp [← c, e, k, smul_smul]))).imp fun _ => Eq.symm
end Mod

variable {y : (ℕ → B) →+* R} {s : (ℕ → R) →+* R'} {K K' : Submodule B (FreeAlgebra B α)} {f f' : ℕ → FreeAlgebra B α} {F F' : FreeAlgebra R α}
  {M : Mod B α β} {M' : Mod R α β} {M'' : Mod R' α β}

variable (y f) in
theorem exists_lim (h : Module.Finite B (FreeAlgebra B α ⧸ K)) : ∃ F, Lim y K f F := by
  obtain ⟨f', F, l, e⟩ := HenselBaseChange.seq_ind B (P := fun a => ∃ f F, Lim y K f F ∧ ∀ m, a m = K.mkQ (f m))
    (fun c => K.mkQ_surjective.forall.2 fun b => ⟨_, _, .term c b, fun _ => rfl⟩)
    (fun _ _ ⟨_, _, a, e⟩ ⟨_, _, b, e'⟩ => ⟨_, _, a.add b, by simp [e, e']⟩) (K.mkQ ∘ f)
  exact ⟨F, by simpa using l.add (.null (f := f - f') fun m => (Submodule.Quotient.eq K).1 (e m))⟩
theorem Lim.const (b) : Lim y K (fun _ => b) (chg (cst y) b) := by simpa using Lim.term (y := y) (K := K) 1 b
theorem Lim.mono (h : Lim y K f F) (le : K ≤ K') : Lim y K' f F := by
  induction h with
  | term c b => exact .term c b
  | null h => exact .null fun m => le (h m)
  | add _ _ a b => exact a.add b
theorem Lim.smul (h : Lim y K f F) (c : ℕ → B) : Lim y K (fun m => c m • f m) (y c • F) := by
  induction h with
  | term d b => simpa [mul_smul] using Lim.term (y := y) (K := K) (c * d) b
  | null h => rw [smul_zero]; exact .null fun m => K.smul_mem _ (h m)
  | add _ _ a b => simpa using! a.add b
theorem Lim.mul (h : Lim y K f F) (h' : Lim y K f' F') (two : ∀ k ∈ K, ∀ a b, a * k * b ∈ K) : Lim y K (f * f') (F * F') := by
  induction h with
  | term c b => induction h' with
    | term d b' =>
      simp only [Pi.mul_def, smul_mul_smul_comm, ← map_mul]; exact .term _ _
    | null h => rw [mul_zero]; exact .null fun m => by simpa using two _ (h m) (c m • b) 1
    | add _ _ a b => simpa only [mul_add] using a.add b
  | null h => rw [zero_mul]; exact .null fun m => by simpa using two _ (h m) 1 (f' m)
  | add _ _ a b => simpa only [add_mul] using a.add b
theorem Lim.map (h : Lim y K f F) {K' : Submodule B (FreeAlgebra B α')} (d : FreeAlgebra B α →ₗ[B] FreeAlgebra B α')
    (d' : FreeAlgebra R α →ₗ[R] FreeAlgebra R α') (e : ∀ b, d' (chg (cst y) b) = chg (cst y) (d b)) (le : ∀ k ∈ K, d k ∈ K') :
    Lim y K' (d ∘ f) (d' F) := by
  induction h with
  | term c b => simpa [Function.comp_def, e] using Lim.term (y := y) (K := K') c (d b)
  | null h => rw [map_zero]; exact .null fun m => le _ (h m)
  | add _ _ a b => simpa [Function.comp_def] using! a.add b
theorem Lim.comp (h : Lim y K f F) (g' : R →+* R') : Lim (g'.comp y) K f (chg g' F) := by
  induction h with
  | term c b => rw [chg_smul, chg_chg]; exact .term c b
  | null h => rw [map_zero]; exact .null h
  | add _ _ a b => rw [map_add]; exact a.add b
theorem Lim.keep (h : Lim y K f F) (s : (ℕ → R) →+* R') : Lim (andThen y s) K (keep f) (chg (cst s) F) := by
  induction h with
  | term c b =>
    rw [chg_smul, chg_chg, show cst s (y c) = andThen y s (WordAlgebraLifts.keep c) from
      congrArg s (funext fun n => congrArg y (funext fun m => show c m = c (Nat.pair n m).unpair.2 by simp))]
    exact .term (WordAlgebraLifts.keep c) b
  | null h => rw [map_zero]; exact .null fun _ => h _
  | add _ _ a b => rw [map_add]; exact a.add b
theorem Lim.unique [IsNoetherianRing B] (X : M.Ext M' (cst y)) (h : Lim y M.ker f F) (h' : Lim y M.ker f F') : M'.act F = M'.act F' := by
  have nf {f F} (h : Lim y M.ker f F) : ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℕ → B) (v : ι → M.E),
      (∀ m, ∑ i, c i m • v i = M.act (f m)) ∧ M'.act F = ∑ i, y (c i) • X.hom (v i) := by
    induction h with
    | term c b => exact ⟨Unit, inferInstance, fun _ => c, fun _ => M.act b, by simp⟩
    | null h => exact ⟨Empty, inferInstance, 0, 0, fun m => (h m).symm, by simp⟩
    | add _ _ a b =>
      obtain ⟨ι, _, c, v, a, e⟩ := a
      obtain ⟨ι', _, c', v', b, e'⟩ := b
      exact ⟨ι ⊕ ι', inferInstance, Sum.elim c c', Sum.elim v v', by simp [a, b, e, e']⟩
  obtain ⟨ι, _, c, v, a, e⟩ := nf (h.add (h'.smul (-1)))
  simpa [add_neg_eq_zero] using e.trans (HenselBaseChange.rel (y := y) ⟨⟨X.hom, map_add _⟩, X.hom_smul⟩ (v := v) (c := c) (by simpa using a))

theorem Mod.Ext.exists_limHom [IsNoetherianRing B] (X : M.Ext M' (cst y)) (fin : M.Finite) : ∃ L : (ℕ → M.E) →+* M'.E,
    (∀ (c : ℕ → B) v, L (fun m => c m • v) = y c • X.hom v) ∧ ∀ f F, Lim y M.ker f F → L (fun m => M.act (f m)) = M'.act F := by
  have := fin.finite_E
  refine (HenselBaseChange.exists_limHom X.hom X.hom_smul).imp fun L hL => ⟨hL, fun f F h => ?_⟩
  induction h with
  | term c b => simp only [map_smul, hL, X.hom_act]
  | null h => rw [map_zero]; exact (congrArg L (funext h)).trans L.map_zero
  | add _ _ a b => simp only [Pi.add_apply, map_add, ← a, ← b]; exact L.map_add _ _

theorem Lim.move [IsNoetherianRing B] [IsCNL R] (fin : M.Finite) (X : M.Ext M' (cst y)) (X' : M'.Ext M'' (cst s)) (hs : Near s)
    (h : Lim y M.ker f F) {ε} (fit : IsFit R (M'.act F) ε) {G} (h' : Lim (andThen y s) M.ker (sharp f) G) : IsCorner (M''.act G) (X'.hom ε) := by
  obtain ⟨L, hL, lim⟩ := X.exists_limHom fin
  obtain ⟨L', hL', -⟩ := X'.exists_limHom (X.finite fin)
  have := (X.finite fin).finite_E
  have fub {f G} (h : Lim (andThen y s) M.ker f G) : M''.act G = L' fun n => L fun m => M.act (f (Nat.pair n m)) := by
    induction h with
    | term c b => simp only [map_smul, hL, hL', X.hom_act, X'.hom_act, chg_chg]; rfl
    | @null f h =>
      replace h : ∀ m, M.act (f m) = 0 := h
      simp only [h, ← Pi.zero_def, map_zero]
    | add _ _ a b => rw [map_add, a, b, ← map_add]; simp only [Pi.add_def, ← map_add]
  rw [fub h']
  refine (congrArg (fun a => IsCorner (L' a) _) (funext fun n => ?_)).mp (HenselBaseChange.corner hL' hs fit)
  rw [← lim f F h, ← map_pow]
  exact congrArg L (funext fun m => by simp [sharp])

theorem Near.moved [IsLocalRing B] [IsLocalRing R] [IsLocalHom (cst y)] (hs : Near s) : Moved (andThen y s) := by
  intro A _ x Y h
  have k : Perf ((residue R).comp (y.comp (x.compLeft ℕ))) (OperatorCalculus.pi fun _ : ℕ => Y) := .lift (OperatorCalculus.Lift.exists_const ℕ Y).choose (h.map (ResidueField.map (cst y)))
  have m := (OperatorCalculus.isMove_ultra (y.comp (x.compLeft ℕ))).map (Ideal.Quotient.lift (UltraRing.null R) s hs)
  exact Perf.andThen (y := y.comp (x.compLeft ℕ)) (s := s) fun i => (k i).imp fun r k =>
    OperatorCalculus.RieszCalculus.of_eq (m.rankAt (z := 1) (n := 0) k).1 (by simp only [OperatorCalculus.pows, one_pow]; rfl)
theorem Moved.andThen [IsLocalRing B] (h : Moved y) (s : (ℕ → R) →+* R') : Moved (andThen y s) :=
  fun x Y k => Perf.andThen (y := y.comp (x.compLeft ℕ)) (s := s) (.lift (OperatorCalculus.Lift.exists_const ℕ _).choose ((h x Y k).map (cst s)))
theorem Moved.comp [IsLocalRing B] (h : Moved y) (g' : R →+* R') : Moved (g'.comp y) := fun x Y k => (h x Y k).map g'

end ArtinAllFields.GaloisLifts.WordAlgebraLifts
