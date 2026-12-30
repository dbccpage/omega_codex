import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part02

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.T
open unitInterval

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def CurvePathClass (f : I → X) (h : Continuous f) : PathGroupoidUniversalGroup X := discretePathClass (⟨⟨f, h⟩, rfl, rfl⟩ : Path (f 0) (f 1))

theorem discretePathClass_congr {x y x' y' : X} (p : Path x y) (q : Path x' y') (h : ∀ s, p s = q s) :
    discretePathClass p = discretePathClass q := by
  have hx : x = x' := by rw [← p.source, h, q.source]
  have hy : y = y' := by rw [← p.target, h, q.target]
  subst hx hy
  exact congrArg discretePathClass (Path.ext (funext h))

theorem discretePathClass_refl_eq_one (x : X) : discretePathClass (Path.refl x) = 1 := by
  have h := ucls_path_trans (Path.refl x) (Path.refl x)
  rw [Path.refl_trans_refl] at h
  exact (mul_eq_left.1 h.symm)

theorem discretePathMap_pathClass (f : C(X, Y)) {x y : X} (p : Path x y) :
    umap f (discretePathClass p) = discretePathClass (p.map f.continuous) := by
  rw [umap, PathGroupoidUniversalGroup.lift_apply_ucls]

theorem discretePathClasses_inv_mem {x y : X} {g : PathGroupoidUniversalGroup X} (h : g ∈ DiscretePathClasses x y) : g⁻¹ ∈ DiscretePathClasses y x := by
  obtain ⟨p, rfl⟩ := h
  refine ⟨p.symm, ?_⟩
  rw [eq_inv_iff_mul_eq_one, ← ucls_path_trans, ucls_eq_of_homotopic (Path.Homotopic.trans_symm p), discretePathClass_refl_eq_one]

theorem discretePathClasses_mul_mem {x y z : X} {g k : PathGroupoidUniversalGroup X} (hk : k ∈ DiscretePathClasses y z) (h : g ∈ DiscretePathClasses x y) :
    k * g ∈ DiscretePathClasses x z := by
  obtain ⟨p, rfl⟩ := h
  obtain ⟨q, rfl⟩ := hk
  exact ⟨p.trans q, ucls_path_trans p q⟩

theorem curvePathClass_mem {f : I → X} (h : Continuous f) {x y : X} (hx : f 0 = x) (hy : f 1 = y) :
    CurvePathClass f h ∈ DiscretePathClasses x y := by
  subst hx hy; exact ⟨_, rfl⟩

theorem discretePathClass_eq_one_of_const {x y : X} (p : Path x y) (c : X) (h : ∀ s, p s = c) : discretePathClass p = 1 :=
  (discretePathClass_congr p (Path.refl c) h).trans (discretePathClass_refl_eq_one c)

theorem discretePathClass_square_comm (homotopy_holds : HomotopyStatement) (F : I × I → X) (hF : Continuous F)
    {a1 a2 b1 b2 c1 c2 d1 d2 : X} (p : Path a1 a2) (q : Path b1 b2) (r : Path c1 c2)
    (k : Path d1 d2) (hp : ∀ t, p t = F (1, t)) (hq : ∀ t, q t = F (t, 0))
    (hr : ∀ t, r t = F (t, 1)) (hk : ∀ t, k t = F (0, t)) :
    discretePathClass p * discretePathClass q = discretePathClass r * discretePathClass k := by
  let f : C(I, X) := ⟨fun t => F (0, t), by fun_prop⟩
  let g : C(I, X) := ⟨fun t => F (1, t), by fun_prop⟩
  let G : f.Homotopy g := ⟨⟨F, hF⟩, fun _ => rfl, fun _ => rfl⟩
  have h := (homotopy_holds I X f g G 0 1).1 (discretePathClass ⟨ContinuousMap.id I, rfl, rfl⟩) ⟨_, rfl⟩
  rw [discretePathMap_pathClass, discretePathMap_pathClass] at h
  rw [discretePathClass_congr q (G.evalAt 0) hq, discretePathClass_congr r (G.evalAt 1) hr]
  refine Eq.trans ?_ (h.trans ?_)
  · exact congrArg (· * _) (discretePathClass_congr _ _ hp)
  · exact congrArg (_ * ·) (discretePathClass_congr _ _ fun t => (hk t).symm)

theorem LFibD_key (homotopy_holds : HomotopyStatement) (Θ : C(Y × X, X)) (R : X) (hR : ∀ b, Θ (b, R) = R)
    {b b' : Y} (β : Path b b') {x x' : X} (c : Path x x') {e : PathGroupoidUniversalGroup X} (he : e ∈ DiscretePathClasses R x) :
    discretePathClass ((β.prod c).map Θ.continuous) * umap (Θ.curry b) e = umap (Θ.curry b') (discretePathClass c * e) := by
  obtain ⟨e, rfl⟩ := he
  have h1 := discretePathClass_square_comm homotopy_holds (fun w => Θ (β w.2, c (w.1 * w.2))) (by fun_prop)
    ((β.prod c).map Θ.continuous) (Path.refl (Θ (b, x))) (c.map (Θ.curry b').continuous)
    ((β.prod (Path.refl x)).map Θ.continuous) (by simp) (by simp) 
    (fun t => by simp only [mul_one, Path.target]; rfl) (by simp)
  have h2 := discretePathClass_square_comm homotopy_holds (fun w => Θ (β w.2, e w.1)) (by fun_prop)
    ((β.prod (Path.refl x)).map Θ.continuous) (e.map (Θ.curry b).continuous)
    (e.map (Θ.curry b').continuous) (Path.refl R) (by simp) 
    (fun t => by simp only [Path.source]; rfl) (fun t => by simp only [Path.target]; rfl) (by simp [hR])
  rw [discretePathClass_refl_eq_one, mul_one] at h1 h2
  rw [map_mul, discretePathMap_pathClass, discretePathMap_pathClass, discretePathMap_pathClass, h1, mul_assoc, h2]

theorem discretePathClass_eq_of_trivialization (homotopy_holds : HomotopyStatement) (Θ : C(Y × X, X)) (R : X) (hR : ∀ b, Θ (b, R) = R)
    {b0 b1 b2 b3 : Y} (h0 : ∀ x, Θ (b0, x) = x) (β0 : Path b0 b1) (β1 : Path b2 b3)
    (σ0 : Path b0 b2) (σ1 : Path b1 b3) {u v : X} (p q : Path u v) (e : Path R u)
    (F : I × I → X) (hF : Continuous F) (hq : ∀ t, Θ (β1 t, q t) = F (1, t))
    (hu : ∀ t, Θ (σ0 t, u) = F (t, 0)) (hv : ∀ t, Θ (σ1 t, v) = F (t, 1))
    (hp : ∀ t, Θ (β0 t, p t) = F (0, t)) : discretePathClass p = discretePathClass q := by
  have h := discretePathClass_square_comm homotopy_holds F hF ((β1.prod q).map Θ.continuous)
    ((σ0.prod (Path.refl u)).map Θ.continuous) ((σ1.prod (Path.refl v)).map Θ.continuous)
    ((β0.prod p).map Θ.continuous) hq hu hv hp
  have he : discretePathClass e ∈ DiscretePathClasses R u := ⟨e, rfl⟩
  have hpe : discretePathClass p * discretePathClass e ∈ DiscretePathClasses R v := discretePathClasses_mul_mem ⟨p, rfl⟩ he
  have hqe : discretePathClass q * discretePathClass e ∈ DiscretePathClasses R v := discretePathClasses_mul_mem ⟨q, rfl⟩ he
  have h' := congrArg (· * umap (Θ.curry b0) (discretePathClass e)) h
  simp only [mul_assoc] at h'
  rw [LFibD_key homotopy_holds Θ R hR _ _ he, LFibD_key homotopy_holds Θ R hR _ _ he, discretePathClass_refl_eq_one, one_mul,
    LFibD_key homotopy_holds Θ R hR _ _ he, LFibD_key homotopy_holds Θ R hR _ _ hpe, discretePathClass_refl_eq_one, one_mul] at h'
  have hl := discretePathClasses_mul_mem (discretePathClasses_inv_mem hqe) hpe
  have k := LFibD_key homotopy_holds Θ R hR (β0.trans σ1) (Path.refl R) hl
  rw [discretePathClass_eq_one_of_const _ R (fun s => hR _), discretePathClass_refl_eq_one, one_mul, one_mul, map_mul (umap (Θ.curry b3)),
    map_inv, h', inv_mul_cancel] at k
  obtain ⟨l, hl⟩ := hl
  rw [← hl, discretePathMap_pathClass, discretePathClass_congr _ l (fun s => h0 _), hl, inv_mul_eq_one] at k
  exact (mul_right_cancel k).symm

end PadicSections.GrothendieckTeichmullerTheory.T
