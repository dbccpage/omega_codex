import Gln.ArtinConjecture.AllFields.RigidSpaces.Summand
import Gln.ArtinConjecture.AllFields.RigidSpaces.CohenMacaulay
noncomputable section
namespace ArtinAllFields.Top.ResolutionSupport
open CategoryTheory OperatorCalculus IsLocalRing ArtinSoluble.CA RingTheory.Sequence
variable {A B R : Type} [CommRing A] [CommRing B] [CommRing R] {P P' : Cx B} {i j : ℤ}

def IsNullHomotopicInDegree₂ (f : P ⟶ P') (i : ℤ) : Prop := ∃ (a : P.X i →ₗ[B] P'.X (i - 1)) (b : P.X (i + 1) →ₗ[B] P'.X i),
  ∀ y, (f.f i).hom y = (P'.d _ _).hom (a y) + b ((P.d _ _).hom y)

theorem null_iff_rankAt_zero {f : P ⟶ P'} : IsNullHomotopicInDegree₂ f i ↔ RankAt (.id B) f i 0 := by
  constructor
  · rintro ⟨a, b, h⟩
    refine ⟨1, by simp, ModuleCat.ofHom a, ModuleCat.ofHom b, 0, 0, ?_⟩
    convert Submodule.zero_mem _
    ext y; simp [h]
  · intro h
    obtain ⟨a, b, e⟩ := Mod.null_one (fun b => ⟨b, rfl⟩) h
    rw [Mod.Sm, (RingHom.injective_iff_ker_eq_bot _).1 fun _ _ e => e, Submodule.bot_smul, Submodule.mem_bot, sub_sub, sub_eq_zero] at e
    exact ⟨a.hom, b.hom, fun y => congr($(e).hom y)⟩

theorem exists_lift {M N Q : ModuleCat.{0} B} [Module.Free B M] (f : M →ₗ[B] Q) (d : N →ₗ[B] Q) (h : ∀ y, ∃ u, d u = f y) :
    ∃ a : M →ₗ[B] N, ∀ y, d (a y) = f y :=
  (Module.projective_lifting_property d.rangeRestrict (f.codRestrict _ h) d.surjective_rangeRestrict).imp fun _ e y => 
    congrArg Subtype.val (LinearMap.congr_fun e y)

theorem null_of_exactAt_of_le [∀ i, Module.Free B (P.X i)] (ex : ∀ i ≠ j, P.ExactAt i) (f : P ⟶ P)
    (h : ∀ y, ∃ u, (P.d (j - 1) j).hom u = (f.f j).hom y) (le : i ≤ j) : IsNullHomotopicInDegree₂ f i := by
  obtain ⟨n, e⟩ := Int.le.dest le
  induction n generalizing i with
  | zero =>
    obtain rfl : i = j := by simpa using e
    obtain ⟨a, e⟩ := exists_lift _ _ h
    exact ⟨a, 0, by simp [e]⟩
  | succ n ih =>
    have k := ih (i := i + 1) (by omega) (by omega)
    rw [IsNullHomotopicInDegree₂, add_sub_cancel_right] at k
    obtain ⟨a, b, k⟩ := k
    obtain ⟨c, hc⟩ := exists_lift ((f.f i).hom - a ∘ₗ (P.d _ _).hom) (P.d (i - 1) i).hom fun y =>
      (ShortComplex.moduleCat_exact_iff _).1 ((P.exactAt_iff' (i - 1) i (i + 1) (by simp) (by simp)).1 (ex i (by omega))) _ (by
        change (P.d i (i + 1)).hom ((f.f i).hom y - a ((P.d _ _).hom y)) = 0
        have : (P.d (i + 1) (i + 1 + 1)).hom ((P.d i (i + 1)).hom y) = 0 := congr($(P.d_comp_d i (i + 1) (i + 1 + 1)).hom y)
        have c : (P.d i (i + 1)).hom ((f.f i).hom y) = (f.f _).hom ((P.d _ _).hom y) := congr($(f.comm i (i + 1)).hom y)
        rw [map_sub, c, k, this]; simp)
    exact ⟨c, a, by simp [hc]⟩

variable (P) in
def HasCls (I J : Ideal B) (i : ℤ) : Prop := ∃ y : P.X i, Mod.Sm J ((P.d i (i + 1)).hom y) ∧
  ∀ (h : B) u, Mod.Sm J (h • y - (P.d (i - 1) i).hom u) → h ∈ I

theorem sm_sup_span_singleton_iff {M : Type} [AddCommGroup M] [Module B M] {J : Ideal B} {x : B} {y : M} :
    Mod.Sm (J ⊔ .span {x}) y ↔ ∃ v, Mod.Sm J (y - x • v) := by
  rw [Mod.Sm, Submodule.sup_smul, Submodule.ideal_span_singleton_smul, Submodule.mem_sup]
  constructor
  · rintro ⟨a, h, _, ⟨v, -, rfl⟩, rfl⟩; exact ⟨v, by simpa⟩
  · rintro ⟨v, h⟩; exact ⟨_, h, _, ⟨v, trivial, rfl⟩, by simp⟩

theorem HasCls.list [∀ i, Module.Free B (P.X i)] {I : Ideal B} (h : HasCls P I ⊥ j) (nl : ∀ x ∈ I, ∀ i ≤ j, IsNullHomotopicInDegree₂ (x • 𝟙 P) i)
    {l : List B} (m : ∀ x ∈ l, x ∈ I) (reg : IsWeaklyRegular B l) : HasCls P I (.ofList l) (j - l.length) := by
  induction l using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton l x ih =>
    have k := ih (fun a h => m a (by simp [h])) ((isWeaklyRegular_append_iff _ _ _).1 reg).1
    have n := nl x (m x (by simp)) (j - l.length) (by omega)
    rw [Ideal.ofList_append, Ideal.ofList_singleton, show j - (l ++ [x]).length = j - l.length - 1 by simp [sub_sub]]
    generalize j - l.length = i at k n
    obtain ⟨y, dy, an⟩ := k
    obtain ⟨a, b, e⟩ := n
    have e : (P.d _ i).hom (a y) = x • y - b ((P.d _ _).hom y) := eq_sub_of_add_eq (e y).symm
    have rg : IsWeaklyRegular (P.X i) (l ++ [x]) := ((TensorProduct.rid B _).isWeaklyRegular_congr _).1 reg.isWeaklyRegular_lTensor
    have rg := (isWeaklyRegular_singleton_iff _ _).1 ((isWeaklyRegular_append_iff _ _ _).1 rg).2
    refine ⟨a y, ?_, fun c u hu => ?_⟩
    · rw [sub_add_cancel, e]; exact sm_sup_span_singleton_iff.2 ⟨y, by simpa using dy.map b⟩
    · obtain ⟨v, hv⟩ := sm_sup_span_singleton_iff.1 hu
      refine an c v (mem_of_isSMulRegular_quotient_of_smul_mem rg ?_)
      have dd : (P.d (i - 1) i).hom ((P.d _ _).hom u) = 0 := congr($(P.d_comp_d (i - 1 - 1) (i - 1) i).hom u)
      convert add_mem (hv.map (P.d _ i).hom) (Submodule.smul_mem _ c (dy.map b)) using 1
      simp only [map_sub, map_smul, e, dd]; module

theorem HasCls.det_mem [Module.Free B (P.X i)] [Module.Finite B (P.X i)] {I J : Ideal B} (h : HasCls P I J i)
    (a : P.X i →ₗ[B] P.X (i - 1)) (b : P.X (i + 1) →ₗ[B] P.X i) : LinearMap.det ((P.d _ _).hom ∘ₗ a + b ∘ₗ (P.d _ _).hom) ∈ I := by
  obtain ⟨y, dy, an⟩ := h
  set D := (P.d _ _).hom ∘ₗ a + b ∘ₗ (P.d _ _).hom
  let N : Submodule B (P.X i) := LinearMap.range (P.d (i - 1) i).hom ⊔ J • ⊤
  have k (y) (dy : Mod.Sm J ((P.d i (i + 1)).hom y)) : D y ∈ N := Submodule.add_mem_sup ⟨_, rfl⟩ (dy.map b)
  have st : N ≤ N.comap D := sup_le (by
    rintro _ ⟨u, rfl⟩
    have dd : (P.d i (i + 1)).hom ((P.d _ _).hom u) = 0 := congr($(P.d_comp_d (i - 1) i (i + 1)).hom u)
    exact k _ (dd ▸ zero_mem _)) fun y h => k _ (Mod.Sm.map h _)
  have m := Polynomial.aeval_apply_smul_mem_of_le_comap (k y dy) D.charpoly.divX D st
  have e := D.aeval_self_charpoly
  rw [← D.charpoly.divX_mul_X_add, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at e
  have : D.charpoly.coeff 0 • y ∈ N := (N.add_mem_iff_right m).1 (by convert N.zero_mem; exact congr($e y))
  obtain ⟨_, ⟨u, rfl⟩, w, hw, e⟩ := Submodule.mem_sup.1 this
  rw [LinearMap.det_eq_sign_charpoly_coeff]
  exact I.mul_mem_left _ (an _ u (by simpa [← e]))

theorem descend [IsDomain R] (g : B →+* R) {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq β] (D : Matrix β α B)
    (D' : Matrix γ β B) {r : R} (hr : r ≠ 0) (a : Matrix α β R) (b : Matrix β γ R) (e : D.map g * a + b * D'.map g = r • 1) :
    ∃ (a : Matrix α β B) (b : Matrix β γ B), g (D * a + b * D').det ≠ 0 := by
  have := RingHom.ker_isPrime g
  obtain ⟨K, _, _, _⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra (B ⧸ RingHom.ker g) K), IsFractionRing (B ⧸ RingHom.ker g) K :=
    ⟨FractionRing (B ⧸ RingHom.ker g), inferInstance, inferInstance, inferInstance⟩
  let q := algebraMap R (FractionRing R)
  let k := (algebraMap _ K).comp (Ideal.Quotient.mk (RingHom.ker g))
  have inj : Function.Injective (q.comp g.kerLift) := (IsFractionRing.injective R _).comp g.kerLift_injective
  let _ := (IsFractionRing.lift (K := K) inj).toAlgebra
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one K ((map_ne_zero_iff q (IsFractionRing.injective R _)).2 hr)
  have lin (b x) : l (q (g b) * x) = k b * l x := by
    rw [← smul_eq_mul (k b), ← map_smul]
    exact congrArg (fun t => l (t * x)) (IsFractionRing.lift_algebraMap inj (Ideal.Quotient.mk _ b)).symm
  have den {α β : Type} [Finite α] [Finite β] (a : Matrix α β K) : ∃ (h : B) (a' : Matrix α β B), k h ≠ 0 ∧ a'.map k = k h • a := by
    obtain ⟨⟨h, m⟩, H⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (B ⧸ RingHom.ker g)) fun x : α × β => a x.1 x.2
    obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective h
    choose c hc using H
    refine ⟨h, .of fun i j => (c (i, j)).out, IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors m, ?_⟩
    ext i j; simpa [k, Algebra.smul_def] using hc (i, j)
  have z (x) (h : g x = 0) : k x = 0 := by rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 h, map_zero]
  clear_value k
  have e' : D.map k * a.map (l ∘ q) + b.map (l ∘ q) * D'.map k = 1 := by
    ext i j
    simpa [Matrix.mul_apply, mul_comm _ (q (g _)), mul_comm _ (k _), lin, Matrix.one_apply, apply_ite q, apply_ite l, hl]
      using congr(l (q ($e i j)))
  obtain ⟨s, a', hs, ha⟩ := den (a.map (l ∘ q))
  obtain ⟨t, b', ht, hb⟩ := den (b.map (l ∘ q))
  refine ⟨t • a', s • b', fun h => ?_⟩
  have h := z _ h
  rw [RingHom.map_det, map_add] at h
  simp only [RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_smul' k _ _ (map_mul k), ha, hb, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, mul_comm (k t), ← smul_add, e'] at h
  simp [hs, ht] at h

theorem HasCls.eq_zero [IsDomain R] [∀ i, Module.Free B (P.X i)] [∀ i, Module.Finite B (P.X i)] {I J : Ideal B} (h : HasCls P I J i)
    {g : B →+* R} (le : I ≤ RingHom.ker g) {r : R} (nl : IsNullHomotopicInDegree₂ (r • 𝟙 ((tens g).cx.obj P)) i) : r = 0 := by
  classical
  by_contra hr
  let _ := g.toAlgebra
  obtain ⟨a, b, e⟩ : ∃ a b, (P.d (i - 1) i).hom.baseChange R ∘ₗ a + b ∘ₗ (P.d i (i + 1)).hom.baseChange R = r • LinearMap.id := by
    obtain ⟨a, b, e⟩ := nl
    exact ⟨a, b, LinearMap.ext fun y => (e y).symm⟩
  let β (i) := Module.Free.chooseBasis B (P.X i)
  have e := congrArg (LinearMap.toMatrix (Algebra.TensorProduct.basis R (β i)) (Algebra.TensorProduct.basis R (β i))) e
  rw [map_add, LinearMap.toMatrix_comp _ (Algebra.TensorProduct.basis R (β (i - 1))),
    LinearMap.toMatrix_comp _ (Algebra.TensorProduct.basis R (β (i + 1))), LinearMap.toMatrix_baseChange, LinearMap.toMatrix_baseChange,
    map_smul, LinearMap.toMatrix_id] at e
  obtain ⟨a, b, ne⟩ := descend g _ _ hr _ _ e
  have := le (h.det_mem (Matrix.toLin (β _) (β _) a) (Matrix.toLin (β _) (β _) b))
  rw [← LinearMap.det_toMatrix (β i), map_add, LinearMap.toMatrix_comp _ (β (i - 1)), LinearMap.toMatrix_comp _ (β (i + 1)),
    LinearMap.toMatrix_toLin, LinearMap.toMatrix_toLin] at this
  exact ne this

theorem coeff_complex_map_smul {φ : B →+* R} (C : Coeff φ) (a : B) (f : P ⟶ P') : C.cx.map (a • f) = φ a • C.cx.map f := by
  ext1 i; exact C.smul a _

theorem null_map {φ : B →+* R} (C : Coeff φ) {f : P ⟶ P'} (h : RankAt (.id _) f i 0) : RankAt (.id _) (C.cx.map f) i 0 :=
  C.rankAt (h.of_ker (by simp) fun _ u => u.map φ)

variable (P i) in
def nulls : Submodule B (P ⟶ P) where
  carrier := {f | RankAt (.id B) f i 0}
  zero_mem' := null_iff_rankAt_zero.1 ⟨0, 0, by simp⟩
  add_mem' a b := RankAt.add a b
  smul_mem' c _ a := RankAt.smul a c

theorem exists_functional_complex_map_eq_smul [IsCNL B] [IsCM B] [IsCNL R] [IsDomain R] {y : A →+* B} {Y : Cx A} {z : End Y} {I v} (one : OneModule y z j)
    (df : Defines y (maximalIdeal B) z j I v) {c : ℕ} (ht : c ≤ I.height) {g : B →+* R} [IsLocalHom g] (le : I ≤ RingHom.ker g)
    {Z : Type} [CommRing Z] {δ : A →+* Z} (C : Coeff δ) {φ : Z →+* R} (eq : φ.comp δ = g.comp y) :
    ∃ (M : ModuleCat.{0} R) (Φ : (C.cx.obj Y ⟶ C.cx.obj Y) →ₛₗ[φ] M) (e : M), (∀ r : R, r • e = 0 → r = 0) ∧
      (∀ F, RankAt (.id _) F (j - c) 0 → Φ F = 0) ∧ ∀ f : Y ⟶ Y, Φ (C.cx.map f) = g (v f) • e := by
  have rz := one.cuts.riesz
  obtain ⟨m, min⟩ := exists_summand rz
  obtain ⟨ε, t⟩ := df.top m min
  obtain ⟨m', -⟩ := exists_summand (x := φ) (z := (C.lift Y).map z) ((C.lift Y).riesz (by
    rw [RingHom.comp_assoc, eq]; exact rz.map (ResidueField.map g)))
  obtain ⟨k, hk⟩ := m.baseChange (C.lift Y) eq (by rw [maximalIdeal_comap]; exact rz) m'
  have nl (f : m.P ⟶ m.P) (h : ∀ y, ε ((f.f j).hom y) = 0) (i) (le : i ≤ j) := null_of_exactAt_of_le (one.exact m) f (fun y => (t.exact _).1 (h y)) le
  obtain ⟨l, hl, reg, rfl⟩ := IsCM.exists_regular I ht
  have cl : HasCls m.P I ⊥ j := by
    obtain ⟨y, hy⟩ := t.surj 1
    have := t.above (j + 1) (by omega)
    refine ⟨y, by rw [Subsingleton.elim ((m.P.d j (j + 1)).hom y) 0]; exact zero_mem _, fun h u e => ?_⟩
    rw [Mod.Sm, Submodule.bot_smul, Submodule.mem_bot, sub_eq_zero] at e
    have := (t.exact _).2 ⟨u, e.symm⟩
    rwa [map_smul, hy, Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem] at this
  have cl := cl.list (fun x hx => nl _ fun y => by simp [Algebra.smul_def, Ideal.Quotient.eq_zero_iff_mem.2 hx]) hl reg
  let N := nulls ((tens g).cx.obj m.P) (j - l.length)
  let Φ : (C.cx.obj Y ⟶ C.cx.obj Y) →ₛₗ[φ] ((tens g).cx.obj m.P ⟶ (tens g).cx.obj m.P) :=
    { toFun F := k.hom ≫ (m'.ι ≫ (hat φ).cx.map F ≫ m'.π) ≫ k.inv
      map_add' _ _ := by simp only [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]
      map_smul' _ _ := by simp only [coeff_complex_map_smul, Linear.smul_comp, Linear.comp_smul] }
  refine ⟨.of R (_ ⧸ N), N.mkQ.comp Φ, N.mkQ (𝟙 _), fun r h => cl.eq_zero le (null_iff_rankAt_zero.2 ((Submodule.Quotient.mk_eq_zero N).1 h)),
    fun F h => (Submodule.Quotient.mk_eq_zero N).2 (((((null_map (hat φ) h).postcomp _).precomp _).postcomp _).precomp _), fun f => ?_⟩
  have a := null_map (tens g) (null_iff_rankAt_zero.1 (nl (m.act f - v f • 𝟙 _) (fun y => by simp [t.val f]) (j - l.length) (by omega)))
  rw [Functor.map_sub, coeff_complex_map_smul, CategoryTheory.Functor.map_id] at a
  have b : Htpy (Φ (C.cx.map f)) ((tens g).cx.map (m.act f)) := by
    obtain ⟨h⟩ := hk f
    rw [C.lift_map (Y := Y) f] at h
    exact ⟨(h.symm.compRight k.inv).trans (k.homotopyHomInvId.compLeftId ((tens g).cx.map (m.act f)))⟩
  exact ((Submodule.Quotient.eq N).2 (b.null _ _)).trans ((Submodule.Quotient.eq N).2 a)
end ArtinAllFields.Top.ResolutionSupport
