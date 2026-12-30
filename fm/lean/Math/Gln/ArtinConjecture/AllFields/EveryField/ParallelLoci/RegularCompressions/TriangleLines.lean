import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.RegularCompressions.EigenlineSplitting
import Gln.ArtinConjecture.AllFields.RigidSpaces.RieszProjector.MinimalComplexes
namespace ArtinAllFields.EF.ParallelLoci.RegularCompressions
open CategoryTheory Polynomial IsLocalRing HomologicalComplex
open ArtinAllFields.OperatorCalculus (tens RankAt Htpy)
open _root_.ArtinAllFields.OperatorCalculus.OperatorSummand
open RankInduction₂ (Vec)
open RankInduction₂.InductionComplexes (Tri)
variable {A R k : Type} {Ω : Type*} [CommRing A] [CommRing R] [Field k] {Y : ArtinAllFields.OperatorCalculus.Cx A} {j : ℤ} {u : A} {U : Ω} {s : Finset Ω}

theorem proj_H {c : Vec Y j} {e h x y} (pr : c.IsProj e) (v : Cls Y c.v h) (k : Cls Y y x) : H e j x = c.ℓ y • h := by
  obtain ⟨a, b, eq⟩ := pr.eq
  simpa using ((k.map e).sub (cls_d Y j (a.hom y))).unique (v.smul (c.ℓ y)) (by simp [eq, k.d])

theorem form_eq (c : Vec Y j) {x y y'} (k : Cls Y y x) (k' : Cls Y y' x) : c.ℓ y = c.ℓ y' := by
  obtain ⟨b, e⟩ := Cls.exists_d (sub_self x ▸ k.sub k') (sub_add_cancel j 1)
  rw [← sub_eq_zero, ← map_sub, ← e]; exact LinearMap.congr_fun c.cocyc b

section
variable {Y₁ Y₂ Y₃ : ArtinAllFields.OperatorCalculus.Cx k} {a : Ω → (Y₁ ⟶ Y₁)} {b : Ω → (Y₂ ⟶ Y₂)} {d : Ω → (Y₃ ⟶ Y₃)}

theorem tri_lift (t : Tri a b d) (z : ∀ i, homologyMap (d U) i = 0) (s) (e : Ω → k) : ∃ f : Y₁ ⟶ Y₂, (∀ T i y, H f i (H (a T) i y) = H (b T) i (H f i y)) ∧
    ∀ i x, ∃ y, H (∑ T ∈ s, e T • b T) i (H (b U) i x) = H f i (H (∑ T ∈ s, e T • a T) i y) := by
  obtain ⟨f, g, cm, ex⟩ := t
  have ht {Z Z' : ArtinAllFields.OperatorCalculus.Cx k} {f : Z ⟶ Z'} {a b} (h : Htpy (a ≫ f) (f ≫ b)) (i y) : H f i (H a i y) = H b i (H f i y) := by
    rw [← H_comp, ← H_comp, H, h.some.homologyMap_eq, H]
  have su {Z : ArtinAllFields.OperatorCalculus.Cx k} (a : Ω → (Z ⟶ Z)) (i y) : H (∑ T ∈ s, a T) i y = ∑ T ∈ s, H (a T) i y :=
    map_sum (AddMonoidHom.mk' (fun f : Z ⟶ Z => H f i y) fun _ _ => by simp [H]) a s
  refine ⟨f, fun T => ht (cm T).1, fun i x => ?_⟩
  obtain ⟨-, -, ex, -⟩ := ex i
  obtain ⟨y, (h : H f i y = _)⟩ := (ex (H (b U) i x)).1 ((ht (cm U).2 i x).trans (by simp [H, z]))
  exact ⟨y, by simp only [su, map_sum, H_smul, map_smul, ht (cm _).1, h]⟩

theorem vec_left (t : Tri a b d) (z : ∀ i, homologyMap (d U) i = 0) {e : Ω →₀ k} {val : Ω → k}
    (h : ∃ c : Vec Y₂ j, c.IsProj (Finsupp.linearCombination k b e) ∧ ∀ T, c.val (b T) = val T) (ne : val U ≠ 0) : ∃ c : Vec Y₁ j, ∀ T, c.val (a T) = val T := by
  obtain ⟨c, pr, va⟩ := h
  obtain ⟨f, cm, li⟩ := tri_lift t z e.support e
  obtain ⟨h, v⟩ := cls_of_d c.cyc
  obtain ⟨y, eq⟩ := li j h
  obtain ⟨y, rfl⟩ := ((LinearMap.range (H f j)).smul_mem_iff ((va U).trans_ne ne)).1 ⟨_, eq.symm.trans (proj_H pr v (v.map (b U)))⟩
  obtain ⟨w, m⟩ := exists_cls y
  exact ⟨⟨w, _, m.d _, RankInduction₂.InductionComplexes.cocyc c f, (form_eq c (m.map f) v).trans c.one⟩, fun T => (form_eq c (cm T j y ▸ (m.map (a T)).map f) (v.map (b T))).trans (va T)⟩

theorem cuts_right {x : A →+* k} {b} (t : Tri (B := (tens x).cx.obj Y) a b d) (z : ∀ i, homologyMap (d U) i = 0) {e : Ω → k} {c : Vec Y₁ j} (pr : c.IsProj (∑ T ∈ s, e T • a T))
    (pf : Sh.Perf u Y) (hu : IsUnit u) {w : End Y} (hw : (tens x).cx.map w = b U ≫ ∑ T ∈ s, e T • b T) : ArtinAllFields.OperatorCalculus.Cuts x w j := by
  obtain ⟨f, -, li⟩ := tri_lift t z s e
  obtain ⟨r, fin⟩ := of_perf pf hu
  have rz : ArtinAllFields.OperatorCalculus.Riesz x w := ArtinAllFields.OperatorCalculus.riesz_of_rank fun i => ⟨0, _, (fin _ i).of_ker (by simp) fun _ u => u.map x⟩
  have le (i h) (m : ∀ y, H (∑ T ∈ s, e T • a T) i y ∈ k ∙ h) : ∃ n : ℕ, RankAt x (w ^ n : End Y) i (Module.finrank k (k ∙ h)) := by
    obtain ⟨r, ⟨n, rk⟩, c, inj⟩ := exists_classes rz (tens x) i
    have := LinearMap.finrank_range_of_inj (f := CoefficientHomologyMap (tens x) i w ∘ₗ c) ((injective_iff_map_eq_zero _).2 fun y h => inj 1 y (by rwa [pow_one]))
    rw [Module.finrank_fin_fun] at this
    refine ⟨n, rk.mono (this.ge.trans ((Submodule.finrank_mono ?_).trans (Submodule.finrank_map_le (H f i) _)))⟩
    rintro _ ⟨y, rfl⟩
    obtain ⟨y', e⟩ := li i (c y)
    exact ⟨_, m y', by rw [← e, ← H_comp, ← hw]; rfl⟩
  obtain ⟨h, v⟩ := cls_of_d c.cyc
  exact ⟨rz, fun i l => (le i 0 fun y => by simp [H, ArtinAllFields.OperatorCalculus.Mod.homologyMap_null (pr.above i l)]).imp fun _ h => h.mono (by simp),
    (le j h fun y => (exists_cls y).elim fun _ m => Submodule.mem_span_singleton.2 ⟨_, (proj_H pr v m).symm⟩).imp fun _ r =>
      r.mono (by simpa using finrank_span_le_card (R := k) {h})⟩
end

theorem exists_lin (Y : ArtinAllFields.OperatorCalculus.Cx A) (ψ : A →+* R) : ∃ F : End Y →ₛₗ[ψ] ((tens ψ).cx.obj Y ⟶ (tens ψ).cx.obj Y), ∀ f : End Y, (tens ψ).cx.map f = F f :=
  ⟨⟨⟨(tens ψ).cx.map, fun _ _ => (tens ψ).cx.map_add⟩, (tens ψ).coeffComplex_map_smul⟩, fun _ => rfl⟩

theorem exists_comp [Ring Ω] [IsLocalRing A] [IsLocalRing R] {φ : A →+* R} (inj : Function.Injective φ) (nil : ∀ a, residue R (φ a) = 0 → IsNilpotent a)
    {op : Ω → (Y ⟶ Y)} (hom : ∃ ρ : Ω →+* End Y, ⇑ρ = op) (pf : Sh.Perf u Y) (hu : IsUnit u) (P : Subring Ω)
    {Y₁ Y₂ Y₃ : ArtinAllFields.OperatorCalculus.Cx (ResidueField A)} {a : Ω → (Y₁ ⟶ Y₁)} {b : Ω → (Y₂ ⟶ Y₂)} {d : Ω → (Y₃ ⟶ Y₃)} (t : Tri a b d)
    (i₂ : ∃ e : (tens (residue A)).cx.obj Y ≅ Y₂, Sh.Carries e.hom (fun T => (tens (residue A)).cx.map (op T)) b) (z : ∀ i, homologyMap (d U) i = 0) (mU : U ∈ P) {e} {θ : Ω → _}
    (line : ∃ c : Vec Y₁ j, c.IsProj (Finsupp.linearCombination (ResidueField A) a e) ∧ ∀ T, c.val (a T) = θ T) (me : ∀ T ∈ e.support, T ∈ P) (ne : θ U ≠ 0)
    {Y' : ArtinAllFields.OperatorCalculus.Cx R} {op' : Ω → (Y' ⟶ Y')} (i' : ∃ e : (tens φ).cx.obj Y ≅ Y', Sh.Carries e.hom (fun T => (tens φ).cx.map (op T)) op') {val : Ω → R}
    (has : ∃ c : Vec Y' j, ∀ T, c.val (op' T) = val T) (mul : ∀ x ∈ P, ∀ y ∈ P, residue R (val (x * y)) = residue R (val x) * residue R (val y))
    (reg : ∀ T ∈ P, ∃ a, residue A a = θ T ∧ residue R (val T) = residue R (φ a)) :
    ∃ (e : Ω →₀ A) (val' : Ω → A), (∃ c : Vec Y j, c.IsProj (Finsupp.linearCombination A op e) ∧ ∀ T, c.val (op T) = val' T) ∧ (∀ T ∈ e.support, T ∈ P) ∧
      (∀ T ∈ P, residue R (φ (val' T)) = residue R (val T)) ∧
      ∀ T T' r, (∀ x ∈ P, ∀ y ∈ P, val (x * T * y) = φ r * val (x * T' * y)) → val' T = r * val' T' := by
  obtain ⟨ρ, rfl⟩ := hom
  obtain ⟨c, va⟩ : ∃ c : Vec ((tens φ).cx.obj Y) j, ∀ T, c.val ((tens φ).cx.map (ρ T)) = val T := by
    obtain ⟨⟨i, k⟩, c, v⟩ := And.intro i' has
    exact (RankInduction₂.InductionComplexes.vec_iso c i.symm).imp fun _ h T => (h _ _ (CommSq.mk (k T)).vert_inv.w).1.trans (v T)
  obtain ⟨L, hL⟩ : ∃ L : End Y →ₛₗ[φ] R, ∀ f : End Y, c.val ((tens φ).cx.map f) = L f :=
    let ⟨F, h⟩ := exists_lin Y φ; ⟨(RankInduction₂.ThetaCoefficients.matrixCoeffLinearMap c).comp F, fun f => congrArg c.val (h f)⟩
  replace va (T) : L (ρ T) = val T := (hL _).symm.trans (va T)
  have l1 : L 1 = 1 := (hL 1).symm.trans ((congrArg c.val ((tens φ).cx.map_id Y)).trans c.one)
  let B := Algebra.adjoin A ((P.map ρ).toSubmonoid : Set (End Y))
  have sp {x} (m : x ∈ B) : x ∈ Submodule.span A (ρ '' P) := by
    have := (Algebra.adjoin_eq_span A ((P.map ρ).toSubmonoid : Set (End Y))).le m
    rwa [Submonoid.closure_eq] at this
  have ad {T} (m : T ∈ P) : ρ T ∈ B := Algebra.subset_adjoin ⟨T, m, rfl⟩
  have ml {x y} (a : x ∈ B) (b : y ∈ B) : residue R (L (x * y)) = residue R (L x) * residue R (L y) := by
    refine Submodule.span_induction₂ (p := fun x y _ _ => residue R (L (x * y)) = residue R (L x) * residue R (L y))
      (by rintro _ _ ⟨x, a, rfl⟩ ⟨y, b, rfl⟩; rw [← ρ.map_mul, va, va, va, mul x a y b]) ?_ ?_ ?_ ?_ ?_ ?_ (sp a) (sp b) <;>
      simp +contextual only [zero_mul, mul_zero, map_zero, add_mul, mul_add, map_add, smul_mul_assoc, mul_smul_comm, map_smulₛₗ, smul_eq_mul, RingHom.map_mul, mul_assoc, mul_left_comm, implies_true]
  choose! τ τ₀ τ₁ using reg
  choose σ hσ using residue_surjective (R := A)
  obtain ⟨c₀, pr₀, v₀⟩ := line
  obtain ⟨w, l, mw, cu, ul, lw⟩ : ∃ w l, w ∈ B ∧ ArtinAllFields.OperatorCalculus.Cuts (residue A) w j ∧ IsUnit l ∧ residue R (L w) = residue R (φ l) := by
    have m : ∑ T ∈ e.support, σ (e T) • ρ T ∈ B := sum_mem fun T m => B.smul_mem (ad (me T m)) _
    obtain ⟨⟨i, k⟩, F, hF⟩ := And.intro i₂ (exists_lin Y (residue A))
    refine ⟨_, (∑ T ∈ e.support, σ (e T) * τ T) * τ U, B.mul_mem m (ad mU), cuts_right (s := e.support) (e := e) (t.congr .refl (RankInduction₂.InductionComplexes.Eqv.iso i k).symm .refl) z pr₀ pf hu ?_, ?_, ?_⟩
    · exact (Functor.map_comp _ _ _).trans (congrArg _ ((hF _).trans (by simp only [map_sum, map_smulₛₗ, hσ, hF])))
    · have : RankInduction₂.ThetaCoefficients.matrixCoeffLinearMap c₀ (∑ T ∈ e.support, e T • a T) = _ := RankInduction₂.InductionComplexes.proj_pair pr₀ c₀.cyc c₀.cocyc
      simp only [map_sum, map_smul, RankInduction₂.ThetaCoefficients.matrixCoeffLinearMap_apply, v₀, c₀.one, mul_one, smul_eq_mul] at this
      rwa [← residue_ne_zero_iff_isUnit, map_mul, map_sum, τ₀ U mU, Finset.sum_congr rfl fun T m => by rw [map_mul, hσ, τ₀ T (me T m)], this, one_mul]
    · rw [ml m (ad mU)]
      simp only [map_sum, map_smulₛₗ, smul_eq_mul, RingHom.map_mul, va, τ₁ U mU]
      exact congrArg (· * _) (Finset.sum_congr rfl fun T m => by rw [τ₁ T (me T m)])
  have mQ (Q : A[X]) : aeval w Q ∈ B := Algebra.adjoin_le (Set.singleton_subset_iff.2 mw) (aeval_mem_adjoin_singleton A w)
  have pw (Q : A[X]) : residue R (L (aeval w Q)) = residue R (φ (Q.eval l)) := by
    induction Q using Polynomial.induction_on with
    | C a => rw [aeval_C, Algebra.algebraMap_eq_smul_one, map_smulₛₗ, l1, eval_C, smul_eq_mul, mul_one]
    | add _ _ a b => simp only [map_add, eval_add, a, b]
    | monomial n a i => rw [pow_succ, ← mul_assoc, map_mul, aeval_X, ml (mQ _) mw, i, lw, eval_mul_X, map_mul, map_mul]
  obtain ⟨Q, c', un, pr⟩ := exists_vec c inj nil pf hu cu ul fun Q => by rw [hL, pw]
  have ne := (pw Q).trans_ne ((un.map φ).map _).ne_zero
  have m := mQ Q
  generalize aeval w Q = ε at ne m pr
  obtain ⟨κ, out⟩ : ∃ κ, ∀ f : End Y, L (ε * f * ε) = κ * φ (c'.val f) := by
    obtain ⟨c'', k⟩ := RankInduction₂.InductionComplexes.vec_tens c' φ
    refine ⟨c''.ℓ c.v * c.ℓ c''.v, fun f => ?_⟩
    rw [← (k f).1, ← RankInduction₂.ThetaCoefficients.val_outer ((k _).2 pr), ← Functor.map_comp, ← Functor.map_comp]
    exact (hL _).symm
  have hκ : residue R κ = residue R (L ε) * residue R (L ε) := by
    have := out 1
    rw [mul_one, show c'.val (1 : End Y) = 1 from c'.one, φ.map_one, mul_one] at this
    rw [← this, ml m m]
  have nκ := hκ.trans_ne (mul_ne_zero ne ne)
  obtain ⟨e', su, he⟩ := (Finsupp.mem_span_image_iff_linearCombination A).1 (sp m)
  refine ⟨e', fun T => c'.val (ρ T), ⟨c', by rw [← he] at pr; exact pr, fun _ => rfl⟩, su, fun T k => mul_left_cancel₀ nκ ?_, fun T T' r h =>
    inj (((residue_ne_zero_iff_isUnit _).1 nκ).mul_left_cancel ?_)⟩
  · rw [← map_mul, ← out, ml (B.mul_mem m (ad k)) m, ml m (ad k), va, hκ]; ring
  · rw [map_mul, mul_left_comm, ← out, ← out, ← he]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun y b => Finset.sum_congr rfl fun x a => ?_
    simp only [smul_mul_assoc, mul_smul_comm, map_smulₛₗ, ← ρ.map_mul, va, h x (su a) y (su b), smul_eq_mul]; ring

end ArtinAllFields.EF.ParallelLoci.RegularCompressions
