import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Projectors.PolynomialAction
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.ThetaCoefficients.MatrixCoefficients
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Slope.Eigenvalues
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.CriticalPoints₂.CriticalSupport
open CategoryTheory Polynomial Function TensorProduct
open HomologicalComplex hiding X eval
open ArtinAllFields.OperatorCalculus (tens)
variable {A R L κ : Type} [CommRing A] [CommRing R] [Field L] {t : κ → A} {r : A}

section
variable {E E' : Type} [Ring E] [Algebra A E] [Ring E'] [Algebra R E'] {T : κ → E} {W : E}
variable (T t) in
inductive Val : E → A → Prop
  | gen (k) : Val (T k) (t k)
  | const (r : A) : Val (algebraMap A E r) r
  | add {W W' : E} {r r' : A} : Val W r → Val W' r' → Val (W + W') (r + r')
  | mul {W W' : E} {r r' : A} : Val W r → Val W' r' → Val (W * W') (r * r')

theorem Val.aeval (h : Val t T W r) (Q : A[X]) : Val t T (aeval W Q) (Q.eval r) := by
  induction Q using Polynomial.induction_on with
  | C a => simpa using .const a
  | add _ _ a b => simpa using a.add b
  | monomial n a k => simpa [pow_succ, mul_assoc] using k.mul h

theorem Val.lift {f : A →+* R} (su : Surjective f) (ρ : E →+* E') (sc : ∀ a, ρ (algebraMap _ _ a) = algebraMap _ _ (f a)) {W' r'}
    (h : Val (f ∘ t) (ρ ∘ T) W' r') : ∃ W r, Val t T W r ∧ ρ W = W' ∧ f r = r' := by
  induction h with
  | gen k => exact ⟨_, _, .gen k, rfl, rfl⟩
  | const r => obtain ⟨r, rfl⟩ := su r; exact ⟨_, _, .const r, sc r, rfl⟩
  | add _ _ a b => obtain ⟨⟨_, _, a, rfl, rfl⟩, _, _, b, rfl, rfl⟩ := a, b; exact ⟨_, _, a.add b, by simp⟩
  | mul _ _ a b => obtain ⟨⟨_, _, a, rfl, rfl⟩, _, _, b, rfl, rfl⟩ := a, b; exact ⟨_, _, a.mul b, by simp⟩
end

variable {Y Y' : ArtinAllFields.OperatorCalculus.Cx A} {T : κ → (Y ⟶ Y)} {T' : κ → (Y' ⟶ Y')} {j : ℤ}

theorem null_iff (W : Y ⟶ Y) : homologyMap W j = 0 ↔ ∀ x, (Y.d j (j + 1)).hom x = 0 → ∃ y, (Y.d (j - 1) j).hom y = (W.f j).hom x := by
  have inj : Injective (Y.iCycles j).hom := (ModuleCat.mono_iff_injective _).1 inferInstance
  have a : (Y.iCycles j).hom.range = (Y.d j (j + 1)).hom.ker :=
    (ShortComplex.exact_of_f_is_kernel (.mk _ _ (Y.iCycles_d j (j + 1))) (Y.cyclesIsKernel j _ (by simp))).moduleCat_range_eq_ker
  have b : (Y.toCycles (j - 1) j).hom.range = (Y.homologyπ j).hom.ker :=
    (ShortComplex.exact_of_g_is_cokernel (.mk _ _ (Y.toCycles_comp_homologyπ (j - 1) j)) (Y.homologyIsCokernel _ j (by simp))).moduleCat_range_eq_ker
  have k (z) : (cyclesMap W j ≫ Y.homologyπ j).hom z = 0 ↔ ∃ y, (Y.d (j - 1) j).hom y = (Y.iCycles j ≫ W.f j).hom z := by
    rw [← cyclesMap_i, ← Y.toCycles_i]
    exact (SetLike.ext_iff.1 b _).symm.trans (exists_congr fun _ => inj.eq_iff.symm)
  rw [← cancel_epi (Y.homologyπ j), homologyπ_naturality, Limits.comp_zero]
  exact ⟨fun h x c => by obtain ⟨z, rfl⟩ := a.ge c; exact (k z).1 congr($(h).hom z), fun h => ModuleCat.hom_ext (LinearMap.ext fun z => (k z).2 (h _ (a.le ⟨z, rfl⟩)))⟩

structure Ann (T : κ → (Y ⟶ Y)) (t : κ → A) (j : ℤ) (r : A) : Prop where out : ∃ W : Y ⟶ Y, Val (E := End Y) t T W r ∧ homologyMap W j = 0

theorem Val.rel {W} (h : Val (E := End Y) t T W r) (T' : κ → (Y' ⟶ Y')) : ∃ W' : Y' ⟶ Y', Val (E := End Y') t T' W' r ∧
    (∀ f, Sh.Carries f T T' → W ≫ f = f ≫ W') ∧ ∀ f, Sh.Carries f T' T → W' ≫ f = f ≫ W := by
  have c {Y Y' : ArtinAllFields.OperatorCalculus.Cx A} (f : Y ⟶ Y') (r : A) : (r • 𝟙 Y) ≫ f = f ≫ (r • 𝟙 Y') := by simp
  have a {Y Y' : ArtinAllFields.OperatorCalculus.Cx A} {f : Y ⟶ Y'} {a b a' b'} (h : a ≫ f = f ≫ a') (k : b ≫ f = f ≫ b') : (a + b) ≫ f = f ≫ (a' + b') ∧ (b ≫ a) ≫ f = f ≫ b' ≫ a' := by
    simp [h, k, reassoc_of% k]
  induction h with
  | gen k => exact ⟨_, .gen k, fun _ h => h k, fun _ h => h k⟩
  | const r => exact ⟨_, .const r, fun f _ => c f r, fun f _ => c f r⟩
  | add _ _ x y => obtain ⟨⟨_, v, x, x'⟩, _, w, y, y'⟩ := x, y; exact ⟨_, v.add w, fun f h => (a (x f h) (y f h)).1, fun f h => (a (x' f h) (y' f h)).1⟩
  | mul _ _ x y => obtain ⟨⟨_, v, x, x'⟩, _, w, y, y'⟩ := x, y; exact ⟨_, v.mul w, fun f h => (a (x f h) (y f h)).2, fun f h => (a (x' f h) (y' f h)).2⟩

theorem ann_isog {u} {f : Y ⟶ Y'} (i : Sh.Isog u f) (c : Sh.Carries f T T') : (Ann T t j r → Ann T' t j (u * r)) ∧ (Ann T' t j r → Ann T t j (u * r)) := by
  obtain ⟨g, ⟨a⟩, ⟨b⟩⟩ := i
  constructor <;> rintro ⟨W, v, z⟩
  · obtain ⟨W', v', e, -⟩ := v.rel T'
    refine ⟨(u • 𝟙 _) ≫ W', mul_comm r u ▸ v'.mul (.const u), ?_⟩
    rw [← (b.compRight W').homologyMap_eq, Category.assoc, ← e f c]; simp [homologyMap_comp, z]
  · obtain ⟨W', v', -, e⟩ := v.rel T
    refine ⟨W' ≫ (u • 𝟙 _), (Val.const u).mul v', ?_⟩
    rw [← (a.compLeft W').homologyMap_eq, ← Category.assoc, e f c]; simp [homologyMap_comp, z]

theorem ann_iso (e : Y ≅ Y') (c : Sh.Carries e.hom T T') : Ann T t j r ↔ Ann T' t j r := by
  simpa only [one_mul, iff_def] using ann_isog (t := t) (j := j) (r := r) (u := 1) ⟨e.inv, ⟨.ofEq (by simp)⟩, ⟨.ofEq (by simp)⟩⟩ c

theorem Ann.eq_zero {G : Type*} [Ring G] {op : G → (Y ⟶ Y)} {a : κ → G} (h : Ann (fun k => op (a k)) t j r) (hom : ∃ ρ : G →+* End Y, ⇑ρ = op) (c : RankInduction₂.Vec Y j)
    (e : ∀ k g, c.val (op (g * a k)) = t k * c.val (op g)) : r = 0 := by
  obtain ⟨ρ, rfl⟩ := hom
  obtain ⟨W, v, z⟩ := h
  have key {E : Type} [Ring E] [Algebra A E] (ρ : G →+* E) (l : E →ₗ[A] A) (e : ∀ k g, l (ρ (g * a k)) = t k * l (ρ g)) {W r} (v : Val t (fun k => ρ (a k)) W r) :
      W ∈ Algebra.adjoin A (.range ρ) ∧ ∀ Z ∈ Algebra.adjoin A (.range ρ), l (Z * W) = r * l Z := by
    induction v with
    | gen k =>
      refine ⟨Algebra.subset_adjoin ⟨_, rfl⟩, (Algebra.adjoin_toSubmodule_le A (t := (l ∘ₗ .mulRight A (ρ (a k))).eqLocus (t k • l))).2 fun Z m => ?_⟩
      obtain ⟨g, rfl⟩ := (Submonoid.closure_eq (MonoidHom.mrange ρ)).le m
      simpa using e k g
    | const r => exact ⟨algebraMap_mem _ _, fun Z _ => by simp [Algebra.algebraMap_eq_smul_one]⟩
    | add _ _ x y => exact ⟨add_mem x.1 y.1, fun Z m => by simp [mul_add, add_mul, x.2 Z m, y.2 Z m]⟩
    | mul _ _ x y => exact ⟨mul_mem x.1 y.1, fun Z m => by rw [← mul_assoc, y.2 _ (mul_mem m x.1), x.2 Z m]; ring⟩
  have k : c.ℓ ((W.f j).hom c.v) = r * c.ℓ c.v := (key ρ (RankInduction₂.ThetaCoefficients.matrixCoeffLinearMap c) e v).2 1 (one_mem _)
  obtain ⟨y, h⟩ := (null_iff W).1 z c.v c.cyc
  rw [c.one, mul_one, ← h] at k
  exact k.symm.trans (LinearMap.congr_fun c.cocyc y)

theorem eigen_or {Y : ArtinAllFields.OperatorCalculus.Cx L} {u n} (be : Sh.Betti u Y n) (hu : u ≠ 0) {T : κ → (Y ⟶ Y)} (c : Sh.HomotopyMultiplicities.Comm T) (t : κ → L) (j) :
    (∃ v : Y.homology j, v ≠ 0 ∧ ∀ k, (homologyMap (T k) j).hom v = t k • v) ∨ ∃ r ≠ 0, Ann T t j r := by
  have := (Sh.HomotopyMultiplicities.finite_homology be hu j).1
  let U (k) : Module.End L (Y.homology j) := (homologyMap (T k) j).hom
  have c (a b) : Commute (U a) (U b) := congrArg ModuleCat.Hom.hom (c.map (homologyFunctor _ _ j) b a)
  refine (ne_or_eq (Module.finrank L (Sh.HomotopyMultiplicities.eig U t)) 0).imp (fun h => An.SmallSlope.exists_eigen c (Sh.WeightEigenvalues.occ_of_finrank_iInf_maxGenEigenspace_ne_zero c h)) fun z => ?_
  let π := FreeAlgebra.lift L fun k => End.of (T k)
  have v (w) : Val t (fun k => End.of (T k)) (π w) (FreeAlgebra.lift L t w) := by
    induction w using FreeAlgebra.induction with
    | grade0 r => rw [AlgHom.commutes, AlgHom.commutes]; exact .const r
    | grade1 k => rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]; exact .gen k
    | mul _ _ a b => rw [map_mul, map_mul]; exact a.mul b
    | add _ _ a b => rw [map_add, map_add]; exact a.add b
  obtain ⟨w, m, le⟩ := Sh.HomotopyMultiplicities.exists_ker_le (t := t) ((Sh.OperatorProjectors.hAlg j Y).comp π).toRingHom (n := fun k => .ι L k - t k • 1) (fun k => by
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_smul, map_one, AlgHom.comp_apply, FreeAlgebra.lift_ι_apply]; rfl) c 1
  have w0 : FreeAlgebra.lift L t w = 0 := (Ideal.span_le (I := RingHom.ker (FreeAlgebra.lift L t))).2 (Set.range_subset_iff.2 (by simp)) m
  refine ⟨_, ?_, _, (v w).aeval (minpoly L (Sh.OperatorProjectors.hAlg j Y (π w))), ModuleCat.hom_ext ((aeval_algHom_apply (Sh.OperatorProjectors.hAlg j Y) _ _).symm.trans (minpoly.aeval ..))⟩
  rw [w0, ← coeff_zero_eq_eval_zero]
  exact LinearMap.minpoly_coeff_zero_of_injective (LinearMap.ker_eq_bot.1 (le_bot_iff.1 (le.trans (Submodule.finrank_eq_zero.1 z).le)))

theorem exists_parts {u n} (h : Sh.Betti u Y n) (i j : ℤ) (e : j - 1 = i) : ∃ (k : ℕ) (a : Y.X j →ₗ[A] Y.X i) (s : Y.X j →ₗ[A] Fin (n j) → A) (t : (Fin (n j) → A) →ₗ[A] Y.X j),
    ∀ (R : Type) [CommRing R] [Algebra A R] x, (Y.d j (j + 1)).hom.baseChange R x = 0 →
      t.baseChange R (s.baseChange R x) = u ^ k • x - (Y.d i j).hom.baseChange R (a.baseChange R x) := by
  subst e
  obtain ⟨k, c, hc, a, b, s, t, e⟩ := h j
  rw [show RingHom.ker (RingHom.id A) = ⊥ from rfl, Submodule.bot_smul, Submodule.mem_bot, sub_eq_zero] at e
  obtain ⟨i, hi : i * c = 1⟩ := hc.exists_left_inv
  refine ⟨k, i • a.hom, s.hom, i • t.hom, fun R _ _ x z => ?_⟩
  simpa [LinearMap.baseChange_comp, z, smul_sub, smul_smul i, hi] using congr(i • $(e).hom.baseChange R x).symm

theorem exists_poly [Algebra A L] (su : Surjective (algebraMap A L)) {u n} (be : Sh.Betti u Y n) (hu : algebraMap A L u ≠ 0) (W : Y ⟶ Y)
    (z : ∀ x, (Y.d j (j + 1)).hom.baseChange L x = 0 → ∃ y, (Y.d (j - 1) j).hom.baseChange L y = (W.f j).hom.baseChange L x) (hr : algebraMap A L r ≠ 0) :
    ∃ Q : A[X], algebraMap A L (Q.eval r) ≠ 0 ∧ ∀ (R : Type) [CommRing R] [Algebra A R] x, (Y.d j (j + 1)).hom.baseChange R x = 0 →
      ∃ y, (Y.d (j - 1) j).hom.baseChange R y = ((aeval (End.of W) Q).f j).hom.baseChange R x := by
  obtain ⟨c, s, t, q, hc, cy, ret⟩ : ∃ (c : A) (s : Y.X j →ₗ[A] Fin (n j) → A) (t : (Fin (n j) → A) →ₗ[A] Y.X j) (q : (Fin (n j) → A) →ₗ[A] Fin (n (j + 1)) → A),
      algebraMap A L c ≠ 0 ∧ (∀ x, q.baseChange L x = 0 → (Y.d j (j + 1)).hom.baseChange L (t.baseChange L x) = 0) ∧
      ∀ (R : Type) [CommRing R] [Algebra A R] x, (Y.d j (j + 1)).hom.baseChange R x = 0 → q.baseChange R (s.baseChange R x) = 0 ∧
        ∃ y, t.baseChange R (s.baseChange R x) = c • x - (Y.d (j - 1) j).hom.baseChange R y := by
    obtain ⟨k, a, s, t, h⟩ := exists_parts be _ j rfl
    obtain ⟨k', a', s', t', h'⟩ := exists_parts be j (j + 1) (by simp)
    refine ⟨u ^ k' * u ^ k, s, u ^ k' • t - a' ∘ₗ (Y.d _ _).hom ∘ₗ t, s' ∘ₗ (Y.d _ _).hom ∘ₗ t, by simp [hu], fun x z => ?_, fun R _ _ x z => ⟨?_, u ^ k' • a.baseChange R x, ?_⟩⟩
    · simp only [LinearMap.baseChange_comp, LinearMap.comp_apply] at z
      simpa [LinearMap.baseChange_comp, z] using (h' L _ (RankInduction₂.ThetaCoefficients.dd j _ _ (t.baseChange L x))).symm
    all_goals simp [LinearMap.baseChange_comp, h R x z, z, RankInduction₂.ThetaCoefficients.dd, smul_sub, mul_smul]
  obtain ⟨α, β, e0⟩ := RankInduction₂.ThetaCoefficients.exists_zero su (s ∘ₗ (W.f j).hom ∘ₗ t) (s ∘ₗ (Y.d (j - 1) j).hom) q fun x h => (z _ (cy x h)).imp fun y h => by simp [LinearMap.baseChange_comp, h]
  generalize he : s ∘ₗ (W.f j).hom ∘ₗ t - _ - _ = e at e0
  refine ⟨c • (LinearMap.charpoly e).comp (c • X), ?_, fun R _ _ x z => ?_⟩
  · rw [eval_smul, eval_comp, smul_eq_mul, map_mul, ← eval₂_hom, ← Polynomial.eval_map, ← LinearMap.charpoly_baseChange, e0, LinearMap.charpoly_zero]; simp [hc, hr]
  have cyc (Z : Y ⟶ Y) (y) : (Y.d j (j + 1)).hom.baseChange R ((Z.f j).hom.baseChange R x + (Y.d (j - 1) j).hom.baseChange R y) = 0 := by simp [RankInduction₂.ThetaCoefficients.d_comm, RankInduction₂.ThetaCoefficients.dd, z]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : End Y →ₐ[A] Module.End A (Y.X j), ∀ Z : End Y, (Z.f j).hom = ρ Z :=
    ⟨⟨⟨⟨⟨fun Z => (Z.f j).hom, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩, fun _ => rfl⟩, fun _ => rfl⟩
  replace ret (Q : A[X]) (y) := ret R _ (hρ _ ▸ cyc (aeval (c • End.of W) Q) y)
  have hW : ρ (.of W) = (W.f j).hom := (hρ _).symm
  generalize End.of W = W' at *
  have key (Q : A[X]) : ∃ y, (aeval e Q).baseChange R (s.baseChange R x) = s.baseChange R ((ρ (aeval (c • W') Q)).baseChange R x + (Y.d (j - 1) j).hom.baseChange R y) := by
    induction Q using Polynomial.induction_on with
    | C a => exact ⟨0, by simp [Algebra.algebraMap_eq_smul_one, -CategoryTheory.End.one_def]⟩
    | add _ _ a b => obtain ⟨⟨y, a⟩, y', b⟩ := a, b; exact ⟨y + y', by simp [a, b]; abel⟩
    | monomial m a h =>
      rw [pow_succ', mul_left_comm]
      generalize Polynomial.C a * X ^ m = Q at *
      obtain ⟨y, h⟩ := h
      obtain ⟨q0, y', k⟩ := ret Q y
      refine ⟨(W.f _).hom.baseChange R (c • y - y') - α.baseChange R ((aeval e Q).baseChange R (s.baseChange R x)), ?_⟩
      simp only [map_mul, aeval_X, LinearMap.baseChange_mul, Module.End.mul_apply]
      rw [← h] at q0 k
      generalize (aeval e Q).baseChange R (s.baseChange R x) = v at *
      simp [← he, LinearMap.baseChange_comp, q0, k, hW, RankInduction₂.ThetaCoefficients.d_comm]; abel
  obtain ⟨y, h⟩ := key (LinearMap.charpoly e)
  obtain ⟨-, y', k⟩ := ret (LinearMap.charpoly e) y
  rw [← h, LinearMap.aeval_self_charpoly, LinearMap.baseChange_zero, LinearMap.zero_apply, map_zero, eq_comm, sub_eq_zero] at k
  exact ⟨y' - c • y, by simp [hρ, aeval_comp, ← k]⟩

theorem exists_eqn {g : A →+* L} (su : Surjective g) {u n} (be : Sh.Betti u Y n) (hu : g u ≠ 0) {r} (ne : r ≠ 0) (h : Ann (fun k => (tens g).cx.map (T k)) (g ∘ t) j r) :
    ∃ c, g c ≠ 0 ∧ ∀ {R : Type} [CommRing R] (f : A →+* R), Ann (fun k => (tens f).cx.map (T k)) (f ∘ t) j (f c) := by
  let ρ {R : Type} [CommRing R] (f : A →+* R) : End Y →+* End ((tens f).cx.obj Y) := .mk' ((tens f).cx.mapEnd Y) fun _ _ => (tens f).cx.map_add
  have sc {R : Type} [CommRing R] (f : A →+* R) (a) : ρ f (algebraMap _ _ a) = algebraMap _ _ (f a) :=
    ((tens f).coeffComplex_map_smul a (𝟙 Y)).trans (congrArg _ ((tens f).cx.map_id Y))
  obtain ⟨_, v', z⟩ := h
  obtain ⟨W, r, v, rfl, rfl⟩ := Val.lift (E := End Y) (T := T) su (ρ g) (sc g) v'
  obtain ⟨Q, ne, h⟩ := letI := g.toAlgebra; exists_poly (j := j) su be hu W ((null_iff _).1 z) ne
  refine ⟨_, ne, fun {R} _ f => ⟨ρ f (aeval W Q), ?_, (null_iff _).2 (@h R _ f.toAlgebra)⟩⟩
  have v := v.aeval Q
  generalize aeval W Q = Z, Q.eval r = c at v
  induction v with
  | gen k => exact .gen k
  | const r => rw [sc]; exact .const _
  | add _ _ a b => rw [map_add, map_add]; exact a.add b
  | mul _ _ a b => rw [map_mul, map_mul]; exact a.mul b

end ArtinAllFields.EF.LocalAtP.CriticalPoints₂.CriticalSupport
