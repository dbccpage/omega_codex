import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockCut.Vanishing
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.GradedMapCalculus
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.PolynomialRealisedMatrices
open CategoryTheory ArtinAllFields.CyclicPatchedModules ArtinAllFields.EF.BlockStep₂

section Chain
variable {A : Type} [CommRing A] {𝔟 : Ideal A}

theorem null_of_mem_ideal_smul {X Y : Cx A} {n : ℤ} {f : Mat X Y}
    (h : ∀ i j, i + n = j → f i j ∈ 𝔟 • (⊤ : Submodule A (X.X i →ₗ[A] Y.X j))) : Null 𝔟 n f :=
  fun i j e => ⟨0, 0, by simpa using h i j e⟩

variable {X Y : Cx A} {n : ℤ} {φ : Mat X Y}

theorem app_comp_apply (x y : X ⟶ X) (i : ℤ) (v : X.X i) : app (x ≫ y) i v = app y i (app x i v) := rfl

theorem inter_scal {a : End X} {b : End Y} {c c' : A} (h : ArtinAllFields.CyclicPatchedModules.Inter 𝔟 n φ (c • a) (c' • b)) (hc : c - 1 ∈ 𝔟)
    (hc' : c' - 1 ∈ 𝔟) : ArtinAllFields.CyclicPatchedModules.Inter 𝔟 n φ a b := by
  have e : φ ∘[0] mat a - mat b ∘[n] φ = (φ ∘[0] mat (c • a) - mat (c' • b) ∘[n] φ) -
      ((c - 1) • (φ ∘[0] mat a) - (c' - 1) • (mat b ∘[n] φ)) := by
    rw [mat_smul, mat_smul, comp_smul, smul_comp]; module
  show Null _ _ _
  rw [e]
  refine Null.sub h (null_of_mem_ideal_smul fun i j _ => ?_)
  simp only [Pi.sub_apply, Pi.smul_apply]
  exact sub_mem (Submodule.smul_mem_smul hc trivial) (Submodule.smul_mem_smul hc' trivial)

theorem inter_zero_zero : ArtinAllFields.CyclicPatchedModules.Inter 𝔟 n φ (0 : End X) (0 : End Y) := by
  show Null _ _ _
  have e : φ ∘[0] mat (0 : X ⟶ X) - mat (0 : Y ⟶ Y) ∘[n] φ = 0 := by simp
  exact e ▸ Null.zero

theorem inter_sum_sum {τ : Type*} (s : Finset τ) {a : τ → End X} {b : τ → End Y}
    (h : ∀ x ∈ s, ArtinAllFields.CyclicPatchedModules.Inter 𝔟 n φ (a x) (b x)) : ArtinAllFields.CyclicPatchedModules.Inter 𝔟 n φ (∑ x ∈ s, a x) (∑ x ∈ s, b x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (inter_zero_zero : ArtinAllFields.CyclicPatchedModules.Inter 𝔟 n φ (0 : End X) (0 : End Y))
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self x s)).add (ih fun y hy => h y (Finset.mem_insert_of_mem hy))

theorem inter_smul_prod {ι : Type} {a : ι → End X} {b : ι → End Y} (ca cb : A) : ∀ w : List ι,
    (∀ ν ∈ w, ArtinAllFields.CyclicPatchedModules.Inter 𝔟 n φ (ca • a ν) (cb • b ν)) →
    ArtinAllFields.CyclicPatchedModules.Inter 𝔟 n φ (ca ^ w.length • (w.map a).prod) (cb ^ w.length • (w.map b).prod)
  | [], _ => by simpa using (ArtinAllFields.CyclicPatchedModules.Inter.one : ArtinAllFields.CyclicPatchedModules.Inter 𝔟 n φ (𝟙 X) (𝟙 Y))
  | ν :: w, h => by
    have h1 := (inter_smul_prod ca cb w (fun x hx => h x (List.mem_cons_of_mem _ hx))).mul (h ν List.mem_cons_self)
    convert h1 using 1 <;>
    · ext i v
      change app _ i v = app _ i v
      simp only [List.map_cons, List.prod_cons, List.length_cons, app_mul, app_smul, app_comp_apply, map_smul, smul_smul, pow_succ, mul_comm]

theorem inter_wordPolyEval {ι k : Type} [Field k] {f : k → A} {a : ι → End X} {b : ι → End Y} {d : ℕ} {ca cb : A}
    (ha : ca ^ d - 1 ∈ 𝔟) (hb : cb ^ d - 1 ∈ 𝔟) {P : List ι →₀ k}
    (h : ∀ w ∈ P.support, d ∣ w.length ∧ ∀ ν ∈ w, ArtinAllFields.CyclicPatchedModules.Inter 𝔟 n φ (ca • a ν) (cb • b ν)) :
    ArtinAllFields.CyclicPatchedModules.Inter 𝔟 n φ (evalWords f a P : End X) (evalWords f b P : End Y) :=
  inter_sum_sum _ fun w hw =>
    (inter_scal (inter_smul_prod ca cb w (h w hw).2) (pow_sub_one ha (h w hw).1) (pow_sub_one hb (h w hw).1)).smul _

end Chain

section Lift
variable {A : Type} [CommRing A] {𝔟 : Ideal A}

theorem lift_null {E B W X : Cx A} {incl : B ⟶ W} {proj : W ⟶ X} (sp : IsSplit incl proj) {n : ℤ} {h : Mat E W}
    (hch : IsChainMapMod 𝔟 n h) (hn : Null 𝔟 n (mat proj ∘[n] h)) :
    ∃ bm : ∀ i : ℤ, E.X i →ₗ[A] B.X (i + n), ∀ i, ∀ x ∈ cyc E 𝔟 i,
      bm i x ∈ cyc B 𝔟 (i + n) ∧ (incl.f (i + n)).hom (bm i x) - h i (i + n) x ∈ boundary₂ W 𝔟 (i + n) := by
  choose R Sx hR hS hRS using sp.2
  have hr : ∀ j (y : B.X j), (R j).hom ((incl.f j).hom y) = y := fun j y => by
    simpa using ConcreteCategory.congr_hom (hR j) y
  have hp : ∀ j (y : X.X j), (proj.f j).hom ((Sx j).hom y) = y := fun j y => by
    simpa using ConcreteCategory.congr_hom (hS j) y
  have hrs : ∀ j (y : W.X j), (incl.f j).hom ((R j).hom y) = y - (Sx j).hom ((proj.f j).hom y) := fun j y => by
    have := ConcreteCategory.congr_hom (hRS j) y
    simp only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.comp_apply, ModuleCat.hom_id,
      LinearMap.id_apply] at this
    exact eq_sub_of_add_eq this
  choose a b hab using fun i => hn i (i + n) rfl
  let h' : ∀ i, E.X i →ₗ[A] W.X (i + n) := fun i =>
    h i (i + n) - dif W (i + n - 1) (i + n) ∘ₗ (Sx (i + n - 1)).hom ∘ₗ a i - (Sx (i + n)).hom ∘ₗ b i ∘ₗ dif E i (i + 1)
  refine ⟨fun i => (R (i + n)).hom ∘ₗ h' i, fun i x hx => ?_⟩
  have hdx : dif E i (i + 1) x ∈ 𝔟 • (⊤ : Submodule A (E.X (i + 1))) := hx
  have hpx : (proj.f (i + n)).hom (h' i x) ∈ 𝔟 • (⊤ : Submodule A (X.X (i + n))) := by
    have h1 := small_apply (hab i) x
    rw [mat_comp_at h proj (rfl : i + n = i + n)] at h1
    convert h1 using 1
    simp only [h', LinearMap.sub_apply, LinearMap.comp_apply, map_sub, ArtinAllFields.CyclicPatchedModules.hom_dif, hp]
  refine ⟨?_, ?_⟩
  · show dif B (i + n) (i + n + 1) ((R (i + n)).hom (h' i x)) ∈ 𝔟 • (⊤ : Submodule A (B.X (i + n + 1)))
    rw [← hr (i + n + 1) (dif B (i + n) (i + n + 1) _), ← ArtinAllFieldsProofs.PolynomialRealisedMatrices.hom_dif incl, hrs]
    refine small_map (R (i + n + 1)).hom ?_
    rw [map_sub]
    refine sub_mem ?_ (small_map (dif W (i + n) (i + n + 1)) (small_map (Sx (i + n)).hom hpx))
    have hc := small_apply (hch.entry i (i + 1) (i + n) (i + n + 1)) x
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at hc
    have hdh : dif W (i + n) (i + n + 1) (h i (i + n) x) ∈ 𝔟 • (⊤ : Submodule A (W.X (i + n + 1))) := by
      rw [← unit_smul_mem_iff _ n.negOnePow]
      exact (Submodule.sub_mem_iff_right _ (small_map _ hdx)).1 hc
    simp only [h', LinearMap.sub_apply, LinearMap.comp_apply, map_sub, dif_dif, sub_zero]
    exact sub_mem hdh (small_map _ (small_map _ (small_map _ hdx)))
  · simp only [LinearMap.comp_apply]
    rw [hrs]
    have e : h' i x - (Sx (i + n)).hom ((proj.f (i + n)).hom (h' i x)) - h i (i + n) x =
        -dif W (i + n - 1) (i + n) ((Sx (i + n - 1)).hom (a i x)) -
          ((Sx (i + n)).hom (b i (dif E i (i + 1) x)) + (Sx (i + n)).hom ((proj.f (i + n)).hom (h' i x))) := by
      simp only [h', LinearMap.sub_apply, LinearMap.comp_apply]
      abel
    rw [e]
    refine sub_mem (neg_mem (differential_mem_boundaries (by omega) _)) (mem_boundaries_of_mem_ideal_smul (add_mem (small_map _ (small_map _ hdx)) (small_map _ hpx)))

end Lift

section FaithfulNullHomotopy
variable {p : ℕ} {ι₀ ι k O A : Type} [Field k] [CommRing O] [Algebra k O] [CommRing A]

theorem faith_null (t : Table p ι₀ ι k O) {π : A →+* O} {𝔟 : Ideal A} {E : Cx A} {opE : ι → End E}
    (faith : ∀ P, evalWords π t.v P = 0 → Null 𝔟 0 (mat (evalWords id opE P : End E)))
    {M : Matrix (Fin t.h) (Fin t.h) O} {x y : End E} (hx : IsPolynomiallyRealised π t.v opE M x) (hy : IsPolynomiallyRealised π t.v opE M y) :
    Null 𝔟 0 (mat (x - y)) := by
  obtain ⟨P, hP, rfl⟩ := hx
  obtain ⟨Q, hQ, rfl⟩ := hy
  have h1 := wordPolyEval_add π t.v opE (P - Q) Q
  rw [sub_add_cancel] at h1
  have h0 : evalWords π t.v (P - Q) = 0 := by rw [← add_eq_right, ← h1.1, hP, hQ]
  have h2 := faith _ h0
  rwa [h1.2, add_sub_cancel_right]

end FaithfulNullHomotopy

variable {p r : ℕ} {ι₀ ι k O A : Type} [Field k] [CommRing O] [Algebra k O] [CommRing A]

theorem vanish_chain (t : Table p ι₀ ι k O) {π : A →+* O} {ϖ : A} {f : k → A} {Y : BoundarySequence A} {Φ : Maps r Y} {g : ℤ}
    {dZ : Fin (r + 1) → (Y.E ⟶ Y.E)} {op : ι → Y.SequenceOperator} {polar : Set ι} {b : ℤ → ℕ} {φ : Finset (Fin r) → Mat Y.B Y.E} {u : A}
    (odd : 2 < p) (su : Function.Surjective π) (ker : RingHom.ker π = .span {ϖ}) (sec : ∀ c, π (f c) = algebraMap k O c)
    (laws : Φ.Laws p (.span {ϖ}) g (op t.Z).E dZ op t.own polar b φ) (po : ↑t.ℓ.support ⊆ polar) (hu : π u * evalLetters id t.θ t.ℓ ^ (p - 1) = 1)
    (faith : ∀ P, evalWords π t.v P = 0 → Null (.span {ϖ}) 0 (mat (evalWords id (fun ν => (op ν).E) P : End Y.E)))
    {s : A} (hZ : t.θ t.Z = π s) :
    ∃ k : ℕ, ∃ bm : ∀ i : ℤ, Y.E.X i →ₗ[A] Y.B.X (i + (-g - r)), ∀ i, ∀ x ∈ cyc Y.E (.span {ϖ}) i,
      bm i x ∈ cyc Y.B (.span {ϖ}) (i + (-g - r)) ∧
      (Y.incl.f (i + (-g - r))).hom (bm i x) - s ^ k • Φ.m i (i + (-g - r)) (app (evalWords f (fun ν => (op (t.lift ν)).E) t.e₀) i x)
        ∈ boundary₂ Y.W (.span {ϖ}) (i + (-g - r)) := by
  set 𝔟 : Ideal A := .span {ϖ} with h𝔟
  let opE : ι → End Y.E := fun ν => (op ν).E
  let opX : ι → End Y.X := fun ν => (op ν).X
  let e0E := evalWords f (opE ∘ t.lift) t.e₀
  let e0X := evalWords f (opX ∘ t.lift) t.e₀
  have hone : ∀ n : ℕ, (1 : A) ^ n - 1 ∈ 𝔟 := fun n => by simp
  have hsupportWords : ∀ w ∈ t.e₀.support, p - 1 ∣ w.length ∧ ∀ ν ∈ w, t.lift ν ∈ t.own := fun w hw =>
    ⟨(t.idem₀.even w hw).1, fun ν hν => (t.le ((t.idem₀.even w hw).2 ν hν)).2⟩
  have e0I : ArtinAllFields.CyclicPatchedModules.Inter 𝔟 (-g - r) Φ.i₀ e0E e0X :=
    inter_wordPolyEval (d := p - 1) (laws.root true) (hone _) fun w hw => ⟨(hsupportWords w hw).1, fun ν hν => by
      rw [one_smul]; exact laws.op_i₀ _ ((hsupportWords w hw).2 ν hν)⟩
  let M₀ := evalWords id (t.v ∘ t.lift) t.e₀
  have r0 : IsPolynomiallyRealised π t.v opE M₀ e0E := IsPolynomiallyRealised.evalWordPoly_realised sec t.lift t.e₀
  have rZ : IsPolynomiallyRealised π t.v opE (t.v t.Z) (opE t.Z) := IsPolynomiallyRealised.gen _
  obtain ⟨m, a, b, ζ, hab, hba, hζ, htri⟩ := t.idem₀.tri
  have hv : ∀ ν, (t.v ∘ t.lift) ν = (t.v₀ ν).map (algebraMap k O) := fun ν => (t.const ν).1
  have hθ : ∀ ν, (t.θ ∘ t.lift) ν = algebraMap k O (t.θ₀ ν) := fun ν => (t.const ν).2
  set a' := a.map (algebraMap k O)
  set b' := b.map (algebraMap k O)
  have hab' : a' * b' = M₀ := by rw [← Matrix.map_mul, hab]; exact (wordPolyEval_map_algebraMap hv _).symm
  have hba' : b' * a' = 1 := by rw [← Matrix.map_mul, hba]; exact Matrix.map_one _ (map_zero _) (map_one _)
  set U := b' * t.v t.Z * a'
  have key := tensorSpan_key hv hθ htri (mem_wordSpanOfDegree_one_of_mem_own t ζ t.𝒯₀ subset_rfl _ t.Z.2)
  have hdet : U.det = algebraMap k O (∏ i, ζ i) * π s ^ m := by
    rw [Matrix.det_of_isUpperTriangular (fun i j hij => by
      have := key i j (le_of_lt hij)
      rwa [if_neg (ne_of_lt hij : j ≠ i)] at this)]
    simp only [U]
    rw [Finset.prod_congr rfl fun i _ => (by simpa using key i i le_rfl), map_prod, ← hZ, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hζ0 : (∏ i, ζ i) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _ h0
    have h1 : ζ i ^ (p - 1) = 1 := congrFun hζ i
    rw [h0, zero_pow (by omega)] at h1
    exact zero_ne_one h1
  obtain ⟨q, hq⟩ := cayleyHamilton_mul_aeval_eq_det U
  obtain ⟨w, rw⟩ := corner_poly su hba' (x := e0E) (by rw [hab']; exact r0) (M := t.v t.Z) (y := e0E * opE t.Z * e0E)
    (by rw [hab']; exact (r0.mul rZ).mul r0) q
  have hmat : (algebraMap k O (∏ i, ζ i) * π s ^ m) • M₀ = M₀ * t.v t.Z * M₀ * (a' * Polynomial.aeval U q * b') := by
    rw [← hab', ← hdet]
    calc U.det • (a' * b') = a' * (U.det • (1 : Matrix (Fin m) (Fin m) O)) * b' := by
          rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      _ = a' * (U * Polynomial.aeval U q) * b' := by rw [hq]
      _ = a' * b' * t.v t.Z * (a' * b') * (a' * Polynomial.aeval U q * b') := by
          simp only [U, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc b' a', hba', Matrix.one_mul]
  have rl : IsPolynomiallyRealised π t.v opE ((algebraMap k O (∏ i, ζ i) * π s ^ m) • M₀) ((f (∏ i, ζ i) * s ^ m) • e0E) := by
    have h1 := IsPolynomiallyRealised.smul (f (∏ i, ζ i) * s ^ m) r0
    rwa [map_mul, map_pow, sec] at h1
  rw [hmat] at rl
  have rr : IsPolynomiallyRealised π t.v opE (M₀ * t.v t.Z * M₀ * (a' * Polynomial.aeval U q * b')) (e0E * opE t.Z * e0E * w) :=
    ((r0.mul rZ).mul r0).mul rw
  have N1 : Null 𝔟 0 (mat ((f (∏ i, ζ i) * s ^ m) • e0E - e0E * opE t.Z * e0E * w)) := faith_null t faith rl rr
  have N2 : Null 𝔟 (-g - r) (Φ.i₀ ∘[0] mat (e0E * opE t.Z * e0E * w)) := by
    have hZ0 : Null 𝔟 (-g - r) (Φ.i₀ ∘[0] mat (opE t.Z * (e0E * w))) := by
      have h1 := laws.i₀_Z.comp (isCh_zero_mat (𝔟 := 𝔟) (e0E * w)) (by omega : (0 : ℤ) + (-g - r) = -g - r)
      rwa [comp_assoc _ _ _ (by omega : (0 : ℤ) + 0 = 0), ← mat_comp] at h1
    have hE : Null 𝔟 (-g - r) ((Φ.i₀ ∘[0] mat e0E - mat e0X ∘[-g - r] Φ.i₀) ∘[0] mat (opE t.Z * (e0E * w))) :=
      Null.comp e0I (isCh_zero_mat _) (by omega)
    have hX : Null 𝔟 (-g - r) (mat e0X ∘[-g - r] (Φ.i₀ ∘[0] mat (opE t.Z * (e0E * w)))) :=
      (isCh_zero_mat e0X).comp_null hZ0 (by omega)
    have e : Φ.i₀ ∘[0] mat (e0E * opE t.Z * e0E * w) =
        (Φ.i₀ ∘[0] mat e0E - mat e0X ∘[-g - r] Φ.i₀) ∘[0] mat (opE t.Z * (e0E * w)) +
          mat e0X ∘[-g - r] (Φ.i₀ ∘[0] mat (opE t.Z * (e0E * w))) := by
      rw [sub_comp, comp_assoc _ _ _ (by omega : (0 : ℤ) + (-g - r) = -g - r),
        comp_assoc _ _ _ (by omega : (0 : ℤ) + 0 = 0), ← mat_comp, sub_add_cancel]
      all_goals (simp only [mul_assoc]; rfl)
    rw [e]
    exact hE.add hX
  have N3 : Null 𝔟 (-g - r) (Φ.i₀ ∘[0] mat ((f (∏ i, ζ i) * s ^ m) • e0E)) := by
    have h1 := (laws.iZero_isChainMap.comp_null N1 (by omega : (0 : ℤ) + (-g - r) = -g - r)).add N2
    rwa [mat_sub, comp_sub, sub_add_cancel] at h1
  have N4 : Null 𝔟 (-g - r) (mat Y.proj ∘[-g - r] (Φ.m ∘[0] mat ((f (∏ i, ζ i) * s ^ m) • e0E))) := by
    have h1 := (laws.proj_m.comp (isCh_zero_mat ((f (∏ i, ζ i) * s ^ m) • e0E)) (by omega : (0 : ℤ) + (-g - r) = -g - r)).add N3
    rwa [sub_comp, sub_add_cancel, comp_assoc _ _ _ (by omega : (0 : ℤ) + (-g - r) = -g - r)] at h1
  have hinv : f (∏ i, ζ i)⁻¹ * f (∏ i, ζ i) - 1 ∈ 𝔟 := by
    have h0 : f (∏ i, ζ i)⁻¹ * f (∏ i, ζ i) - 1 ∈ RingHom.ker π := by
      rw [RingHom.mem_ker, map_sub, map_mul, sec, sec, ← map_mul, inv_mul_cancel₀ hζ0, map_one, map_one, sub_self]
    rw [ker] at h0
    exact h0
  have N5 : Null 𝔟 (-g - r) (mat Y.proj ∘[-g - r] (Φ.m ∘[0] mat (s ^ m • e0E))) := by
    rw [mat_smul, comp_smul, comp_smul] at N4 ⊢
    have e : s ^ m • (mat Y.proj ∘[-g - r] (Φ.m ∘[0] mat e0E)) =
        f (∏ i, ζ i)⁻¹ • ((f (∏ i, ζ i) * s ^ m) • (mat Y.proj ∘[-g - r] (Φ.m ∘[0] mat e0E))) -
          ((f (∏ i, ζ i)⁻¹ * f (∏ i, ζ i) - 1) * s ^ m) • (mat Y.proj ∘[-g - r] (Φ.m ∘[0] mat e0E)) := by
      module
    rw [e]
    refine (N4.smul _).sub (null_of_mem_ideal_smul fun i j _ => ?_)
    simp only [Pi.smul_apply]
    exact Submodule.smul_mem_smul (Ideal.mul_mem_right _ _ hinv) trivial
  obtain ⟨bm, hbm⟩ := lift_null laws.split (laws.m_isChainMap.comp (isCh_zero_mat (s ^ m • e0E)) (by omega)) N5
  refine ⟨m, bm, fun i x hx => ?_⟩
  obtain ⟨h1, h2⟩ := hbm i x hx
  refine ⟨h1, ?_⟩
  have e2 : (Φ.m ∘[0] mat (s ^ m • e0E)) i (i + (-g - r)) x = s ^ m • Φ.m i (i + (-g - r)) (app e0E i x) := by
    rw [comp_mat_at]
    exact map_smul (Φ.m i (i + (-g - r))) (s ^ m) (app e0E i x)
  rw [e2] at h2
  exact h2

end ArtinAllFieldsProofs.PolynomialRealisedMatrices
