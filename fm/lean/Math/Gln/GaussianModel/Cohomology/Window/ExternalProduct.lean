import Gln.GaussianModel.Cohomology.Window.RepresentationClasses
import Gln.GaussianModel.Cohomology.Classes.Product.ExternalProduct
import Gln.GaussianModel.Cohomology.Classes.Product.ExternalProductCriterion

noncomputable section
namespace GaussianCohomology
open RamanujanBound RamanujanBound.Variety Function TensorProduct
variable {k : Type} [Field k] {X Y : Variety k} {B B' R S N : Type} [Ring B] [Algebra k B] [Ring B'] [Algebra k B'] [Ring R] [Algebra k R] [Ring S] [Algebra k S] [Ring N] [Algebra k N]

theorem IsInduced.of_span [RegularRing S] {φ : S →+* N} {M L M' L' : Type} [AddCommGroup M] [Module S M] [AddCommGroup L] [Module S L] [AddCommGroup M'] [Module N M']
    [AddCommGroup L'] [Module N L'] {j : M →ₛₗ[φ] M'} {l : L →ₛₗ[φ] L'} (h : IsInduced l) (f : M →ₗ[S] L) (f' : M' →ₗ[N] L') (i : Injective f) (w : ∀ x, f' (j x) = l (f x))
    (s : ∀ A : Submodule N M', (∀ x, j x ∈ A) → ∀ y, y ∈ A) : IsInduced j :=
  ⟨.of_comp (f := f') ((isInduced_of φ M).injective (f' := f' ∘ₗ Induced.lift j) h (by simpa using w) i), s (Induced.lift j).range fun x => ⟨_, Induced.lift_of j x⟩⟩

namespace FormMatrixWithCoefficients
variable (u : FormMatrixWithCoefficients X B) (u' : FormMatrixWithCoefficients Y B')

set_option maxHeartbeats 400000 in
theorem like_map [X.Projective] [RegularRing S] {φ : S →ₐ[k] N} {V : WindowAlgebraModule k S B} {V' : WindowAlgebraModule k N B} {j : V →ₛₗ[(φ : S →+* N)] V'} (i : IsInduced j)
    (h : ∀ b v, j (V.act b v) = V'.act b (j v)) : ((u.rep V).map φ).Like (u.rep V') := by
  let f : V →ₗ[k] V' := ⟨j, fun c v => by simpa using j.map_smulₛₗ (algebraMap k S c) v⟩
  let F : u.rep V →ₗ[X.A] u.rep V' := (along X _ f).restrict (by rintro _ ⟨x, rfl⟩; exact ⟨_, (u.along_lin (f := f) h x).symm⟩)
  have e (i v) : F (u.elt V i v) = u.elt V' i (j v) := Subtype.ext (u.along_gen (f := f) h i v)
  refine Rep.like_map_of_ray φ (g := 0) ⟨F, fun hx => deg_induction hx (by rw [map_zero]; exact zero_mem _) (fun _ _ a b => by rw [map_add]; exact add_mem a b)
    fun i a ha v => by rw [map_smul, e]; exact u.smul_element_mem_deg V' ha _⟩ (fun r x => induction x (by simp only [map_zero]) (fun _ _ a b => by simp only [map_add, a, b])
    fun i a v => by simp only [map_smul]; rw [act_element_eq_element_smul, e, e, act_element_eq_element_smul, map_smulₛₗ]; rfl) X.ample_pol fun n => ?_
  generalize 0 + n • X.pol = g
  have β : Bases X := Classical.arbitrary _
  have pi (ι : Type) [Finite ι] : IsInduced (φ := (φ : S →+* N)) (M := ι → V) ⟨⟨fun v i => j (v i), fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩ := .pi (fun _ => i) fun _ _ => rfl
  have mat (v t) : j (V.mat (u.part β g) v t) = V'.mat (u.part β g) (fun i => j (v i)) t := by simp only [WindowAlgebraModule.mat_apply, map_sum, h]
  generalize hJ : Rep.semiPart φ (u.rep V) (u.rep V') _ _ g = J
  have q (v) : J (u.partEquiv β V g ⟨_, v, rfl⟩) = u.partEquiv β V' g ⟨_, fun i => j (v i), rfl⟩ := Rep.Part.ext <| Subtype.ext <| funext fun t => by
    rw [← hJ, val_partEquiv]
    refine (congrArg (f.baseChange X.A) (val_partEquiv ..)).trans ((β.baseChange_element ..).trans ?_)
    exact congrArg (β.elt _) (funext fun _ => mat ..)
  refine (pi _).of_span (Submodule.subtype _ ∘ₗ (u.partEquiv β V g).symm.toLinearMap) (Submodule.subtype _ ∘ₗ (u.partEquiv β V' g).symm.toLinearMap)
    (Subtype.val_injective.comp (LinearEquiv.injective _)) ((u.partEquiv β V g).surjective.forall.2 ?_) fun A m => (u.partEquiv β V' g).surjective.forall.2 ?_ <;> rintro ⟨_, v, rfl⟩
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, q, LinearEquiv.symm_apply_apply]; exact (funext (mat v)).symm
  · let A' := A.comap ((u.partEquiv β V' g).toLinearMap ∘ₗ (V'.mat (u.part β g)).rangeRestrict)
    exact (pi _).induction (p := (· ∈ A')) v (fun s x => A'.smul_mem s (show u.partEquiv β V' g ⟨_, fun i => j (x i), rfl⟩ ∈ A from q x ▸ m _)) fun _ _ => add_mem

theorem like_map_ideal [X.Projective] [RegularRing S] (φ : S →ₐ[k] N) {ρ : B →ₐ[k] S} {t : S} (h h') :
    ((u.rep (.ideal ρ t h)).map φ).Like (u.rep (.ideal (φ.comp ρ) (φ t) h')) := by
  refine u.like_map (j := (φ : S →+* N).toSemilinearMap.restrict fun v hv => ?_) ((IsInduced.self _).of_span (S ∙ t).subtype (N ∙ φ t).subtype Subtype.val_injective (fun _ => rfl) fun A m y => ?_)
    fun b v => Subtype.ext (map_mul φ v.1 (ρ b))
  · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hv
    exact Submodule.mem_span_singleton.2 ⟨φ r, (map_mul φ r t).symm⟩
  · obtain ⟨r, q⟩ := Submodule.mem_span_singleton.1 y.2
    convert A.smul_mem r (m ⟨t, Submodule.mem_span_singleton_self t⟩); exact Subtype.ext q.symm

open Window in
theorem exists_box (P : Pairing k R S N) {V : WindowAlgebraModule k R B} {V' : WindowAlgebraModule k S B'} {U : WindowAlgebraModule k N (B ⊗[k] B')} (b : V →ₗ[k] V' →ₗ[k] U) (l : ∀ r v w, b (r • v) w = P.left r • b v w)
    (r : ∀ r v w, b v (r • w) = P.right r • b v w) (act : ∀ x y v w, U.act (x ⊗ₜ y) (b v w) = b (V.act x v) (V'.act y w)) (s : ∀ z, ∃ (n : N) (v w : _), n • b v w = z) :
    ∃ f : P.box (u.rep V) (u'.rep V') ⟶ (u.prod u').rep U, Surjective f.hom := by
  let H := (u.prod u').rep U
  let μ (x : u.rep V) (y : u'.rep V') (j : u.tgt × u'.tgt) : (X.A ⊗[k] Y.A) ⊗[k] U := map₂ (TensorProduct.mk k X.A Y.A) b (x.1 j.1) (y.1 j.2)
  have gen (i i') (a : X.A) (a' : Y.A) (v w) : (outer a a' • (u.prod u').elt U (i, i') (b v w)).1 = μ (a • u.elt V i v) (a' • u'.elt V' i' w) := funext fun j => by
    refine (gen_prod ..).trans (show _ = map₂ _ b (a • u.gen V i v j.1) (a' • u'.gen V' i' w j.2) from ?_)
    simpa [gen_apply, Finset.smul_sum, smul_tmul', act] using Finset.sum_comm
  have addl (x x' y) : μ (x + x') y = μ x y + μ x' y := funext fun _ => LinearMap.map_add₂ ..
  have addr (x y y') : μ x (y + y') = μ x y + μ x y' := funext fun _ => LinearMap.map_add ..
  have ind {T : Type} [AddCommGroup T] (f : u.rep V → u'.rep V' → T) (A : AddSubgroup T) (al : ∀ x x' y, f (x + x') y = f x y + f x' y) (ar : ∀ x y y', f x (y + y') = f x y + f x y')
      (h : ∀ i i' (a : X.A) (a' : Y.A) v w, f (a • u.elt V i v) (a' • u'.elt V' i' w) ∈ A) (x y) : f x y ∈ A :=
    induction (P := (· ∈ A.comap (.mk' (f · y) (al · · y)))) x (zero_mem _) (fun _ _ => add_mem) fun i a v =>
      induction (P := (· ∈ A.comap (.mk' (f _) (ar _)))) y (zero_mem _) (fun _ _ => add_mem) fun _ _ _ => h ..
  let c (x y) : H := ⟨μ x y, ind μ ((u.prod u').lin U).range.toAddSubgroup addl addr (fun _ _ _ _ _ _ => gen .. ▸ Subtype.prop _) x y⟩
  have cl (x x' y) : c (x + x') y = c x y + c x' y := Subtype.ext (addl ..)
  have cr (x y y') : c x (y + y') = c x y + c x y' := Subtype.ext (addr ..)
  have cg (i i') (a : X.A) (a' : Y.A) (v w) : c (a • u.elt V i v) (a' • u'.elt V' i' w) = outer a a' • (u.prod u').elt U (i, i') (b v w) := Subtype.ext (gen ..).symm
  clear_value c
  have eq (p : u.rep V →ₗ[X.A] u.rep V) (q : u'.rep V' →ₗ[Y.A] u'.rep V') (o : H →ₗ[(X.prod Y).A] H)
      (h : ∀ i i' (a : X.A) (a' : Y.A) v w, c (a • p (u.elt V i v)) (a' • q (u'.elt V' i' w)) = outer a a' • o ((u.prod u').elt U (i, i') (b v w))) (x y) : c (p x) (q y) = o (c x y) :=
    sub_eq_zero.1 <| ind (fun x y => c (p x) (q y) - o (c x y)) ⊥ (fun _ _ _ => by simp only [map_add, cl]; abel) (fun _ _ _ => by simp only [map_add, cr]; abel)
      (fun _ _ _ _ _ _ => sub_eq_zero.2 (by rw [cg, map_smul, map_smul, map_smul, h])) x y
  obtain ⟨β, B⟩ := P.exists_boxes (u.rep V) (u'.rep V')
  let _ : Module R (u.rep V) := .compHom _ (u.rep V).act.toRingHom
  let _ : Module S (u'.rep V') := .compHom _ (u'.rep V').act.toRingHom
  let _ : Module N H := .compHom _ H.act.toRingHom
  have bil : Bilinear (P.left : R →+* N) (P.right : S →+* N) c := ⟨cl, cr,
    fun x => eq ((u.rep V).act x) .id (H.act _) fun _ _ _ _ _ _ => by rw [act_element_eq_element_smul, act_element_eq_element_smul, LinearMap.id_apply, cg, l]; rfl,
    fun x => eq .id ((u'.rep V').act x) (H.act _) fun _ _ _ _ _ _ => by rw [act_element_eq_element_smul, act_element_eq_element_smul, LinearMap.id_apply, cg, r]; rfl⟩
  obtain ⟨g, val, smul, mem⟩ := B.exists_over (H := H) (.id _) (.id N) c bil
    (fun a => eq (.lsmul _ _ a) .id (.lsmul _ _ (outer a 1)) fun _ _ _ _ _ _ => by simp only [LinearMap.lsmul_apply, LinearMap.id_apply, smul_smul, cg, outer_mul, mul_one])
    (fun a => eq .id (.lsmul _ _ a) (.lsmul _ _ (outer 1 a)) fun _ _ _ _ _ _ => by simp only [LinearMap.lsmul_apply, LinearMap.id_apply, smul_smul, cg, outer_mul, mul_one])
    fun hx hy => deg_induction hx (by rw [bil.zero_left]; exact zero_mem _) (fun _ _ a b => by rw [cl]; exact add_mem a b) fun i a ha v =>
      deg_induction hy (by rw [bil.zero_right]; exact zero_mem _) (fun _ _ a b => by rw [cr]; exact add_mem a b) fun i' a' ha' w => by
        rw [cg]; exact smul_element_mem_deg _ _ (outer_mem ha ha') _
  let f : P.box (u.rep V) (u'.rep V') ⟶ H := ⟨⟨⟨g, smul⟩, mem _ _⟩, g.map_smul⟩
  refine ⟨f, fun z => induction (P := (· ∈ f.hom.range)) z (zero_mem _) (fun _ _ => add_mem) fun i a z => Submodule.smul_mem _ a ?_⟩
  obtain ⟨n, v, w, rfl⟩ := s z
  rw [← act_element_eq_element_smul]
  exact Rep.act_range f n _ ⟨_, (val ..).trans ((cg i.1 i.2 1 1 v w).trans (one_smul (X.prod Y).A _))⟩

end FormMatrixWithCoefficients

def Pairing.rep (P : Pairing k R S N) (ρ : B →ₐ[k] R) (ρ' : B' →ₐ[k] S) : B ⊗[k] B' →ₐ[k] N := (P.comap ρ ρ').both

@[simp] theorem Pairing.rep_tmul (P : Pairing k R S N) (ρ : B →ₐ[k] R) (ρ' : B' →ₐ[k] S) (b b') : P.rep ρ ρ' (b ⊗ₜ b') = P.left (ρ b) * P.right (ρ' b') := rfl

theorem Pairing.mul_mul (P : Pairing k R S N) (a b c d) : P.left a * P.right b * (P.left c * P.right d) = P.left (a * c) * P.right (b * d) := by
  rw [(P.commute c b).symm.mul_mul_mul_comm, map_mul, map_mul]

namespace Window
open Kronecker
variable [Norm R] [Neumann R] [Norm S] [Neumann S] [Norm N] [Neumann N] {W : Window X B} {W' : Window Y B'} {ρ : B →ₐ[k] R} {t : R} {ρ' : B' →ₐ[k] S} {t' : S}

theorem Regular.mul_right (h : W.Regular ρ t) (P : Pairing k R S N) (e : S) : W.Regular (P.left.comp ρ) (P.left t * P.right e) := by
  refine regular_iff.2 ⟨fun b => ((h.1 b).map P.left).mul_left (P.commute ..).symm, ?_⟩
  rw [P.norm_mul, ← mul_assoc, ← (regular_iff.1 h).2, mul_assoc, show ‖e‖ = _ from (mrank_unique (.of fun _ _ : Unit => e)).symm, ← P.mrank_kronecker,
    ← mrank_submatrix _ (.prodPUnit _) (.prodPUnit _)]
  congr 2; ext; simp [(P.commute _ e).symm.right_comm]

variable [X.Projective] [Y.Projective]

theorem Regular.cl_map (h : W.Regular ρ t) (φ : R →ₐ[k] N) : W.cl (φ.comp ρ) (φ t) = ClassSpace.map φ (W.cl ρ t) := by
  rw [cl_def _ h.1, cl_def _ ((regular_map φ).2 h).1, clMod, clMod, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul, ClassSpace.map_twist, ClassSpace.map_cl _ ((W.isKernel j).isSheaf h.2), (FormMatrixWithCoefficients.like_map_ideal ..).cl]

theorem Regular.box (h : W.Regular ρ t) (h' : W'.Regular ρ' t') (P : Pairing k R S N) :
    (W.prod W').Regular (P.rep ρ ρ') (P.left t * P.right t') ∧ (W.prod W').cl (P.rep ρ ρ') (P.left t * P.right t') = ClassSpace.box P (W.cl ρ t) (W'.cl ρ' t') := by
  have reg : (W.prod W').Regular (P.rep ρ ρ') (P.left t * P.right t') :=
    regular_prod.2 ⟨by convert h.mul_right P t'; ext; simp, by rw [(P.commute ..).eq]; convert h'.mul_right P.symm t <;> first | rfl | (ext; simp)⟩
  have key {u : FormMatrixWithCoefficients X B} {u' : FormMatrixWithCoefficients Y B'} (a : u.IsKernel W.test) (a' : u'.IsKernel W'.test) :
      ((u.prod u').rep (.ideal _ _ reg.1)).cl = ClassSpace.box P (u.rep (.ideal ρ t h.1)).cl (u'.rep (.ideal ρ' t' h'.1)).cl := by
    obtain ⟨f, s⟩ := u.exists_box u' P (V := .ideal ρ t h.1) (V' := .ideal ρ' t' h'.1) (U := .ideal _ _ reg.1) (.mk₂ k (fun v w => ⟨P.left v.1 * P.right w.1,
        let ⟨r, p⟩ := Submodule.mem_span_singleton.1 v.2; let ⟨s, q⟩ := Submodule.mem_span_singleton.1 w.2
        Submodule.mem_span_singleton.2 ⟨P.left r * P.right s, p ▸ q ▸ P.mul_mul ..⟩⟩) (by simp [add_mul]) (by simp) (by simp [mul_add]) (by simp))
      (by simp [mul_assoc]) (by simp [(P.commute _ _).left_comm]) (fun _ _ _ _ => Subtype.ext (P.mul_mul ..)) fun z => (Submodule.mem_span_singleton.1 z.2).imp fun _ q =>
        ⟨⟨t, Submodule.mem_span_singleton_self t⟩, ⟨t', Submodule.mem_span_singleton_self t'⟩, Subtype.ext q⟩
    rw [ClassSpace.box_cl P (a.isSheaf h.2) (a'.isSheaf h'.2)]
    suffices ∀ g, Injective (f.part g) from (Rep.like_of_ray (g := 0) f (ample_pol _) fun _ => ⟨this _, Rep.part_surjective s _⟩).cl.symm
    intro ⟨g, g'⟩
    obtain ⟨_, B⟩ := P.exists_boxes (u.rep (.ideal ρ t h.1)) (u'.rep (.ideal ρ' t' h'.1))
    have := (B.part g g').finite; have := (B.part g g').projective
    have β : Bases X := Classical.arbitrary _
    have β' : Bases Y := Classical.arbitrary _
    rw [injective_iff_linearMapRealRank, linearMapRealRank_of_surjective (Rep.part_surjective s _), (B.part g g').realModuleDim_eq_mul, ← realModuleDim_congr (u.partEquiv β _ g), ← realModuleDim_congr (u'.partEquiv β' _ g'),
      ← realModuleDim_congr ((u.prod u').partEquiv (β.prod β') _ _), ← linearMapRealRank, ← linearMapRealRank, ← linearMapRealRank, WindowAlgebraModule.linearMapRealRank_ideal, WindowAlgebraModule.linearMapRealRank_ideal, WindowAlgebraModule.linearMapRealRank_ideal, ← P.mrank_kronecker,
      ← mrank_submatrix _ (FormMatrixWithCoefficients.split ..) (FormMatrixWithCoefficients.split ..), FormMatrixWithCoefficients.part_prod]
    exact (congrArg mrank (Matrix.ext fun _ _ => P.mul_mul ..)).ge
  refine ⟨reg, ?_⟩
  rw [cl_def _ h.1, cl_def _ h'.1, cl_def _ reg.1, clMod, clMod, clMod, map_sum (ClassSpace.box P), _root_.sum_apply]
  refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun i _ => .trans (Finset.sum_congr rfl fun j _ => ?_) (map_sum ..).symm)
  dsimp only
  rw [key (W.isKernel i) (W'.isKernel j), ClassSpace.twist_box, map_zsmul, map_zsmul, mul_comm, mul_smul]; rfl

end Window
end GaussianCohomology
