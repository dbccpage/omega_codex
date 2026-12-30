import Gln.GaussianModel.Cohomology.Window.Product
import Gln.GaussianModel.Cohomology.Classes.Pushforward

noncomputable section
namespace GaussianCohomology
open RamanujanBound RamanujanBound.Variety Function TensorProduct Filter CategoryTheory
variable {k : Type} [Field k] {X Y Z : Variety k} {B B' S : Type} [Ring B] [Algebra k B] [Ring B'] [Algebra k B'] [Ring S] [Algebra k S]

namespace Window.Slice
variable {p : Map Z Y} [p.Linear] {g : Z.G} {N : Y.Rep S} {M : Z.Rep S}

theorem like (h : Slice p g N M) {L : Z.Rep S} (u : M.twist g ⟶ L) {a y : Y.G} (ha : Y.Ample a) (b : ∀ n : ℕ, Bijective (u.part (p.deg (y + n • a)))) : N.Like (L.push p) := by
  obtain ⟨f, act, bij⟩ := h
  let F := p.pushLift L.toMod N.toMod (u.hom.comp f) fun y n h => u.mod.map_mem ((bij y).mapsTo h)
  have e (n) : p.fromPush _ (F n) = u (f n) := p.fromPush_pushLift ..
  have comm (r n) : F (N.act r n) = (L.push p).act r (F n) := congr($(p.push_ext (u := N.op r ≫ F) (v := F ≫ (L.push p).op r) fun n =>
    (e _).trans (.trans ((congrArg u (act r n)).trans ((u.comm r _).trans (congrArg _ (e n).symm))) (L.fromPush_act p r _).symm)).hom n)
  refine Rep.like_of_ray (g := y) ⟨F, comm⟩ ha fun n => ((L.pushPart p _).bijective.of_comp_iff' _).1 ?_
  have := bij (y + n • a)
  convert (b n).comp (f := fun x : N.Part (y + n • a) => ⟨f x.1, this.mapsTo x.2⟩) ⟨fun x y q => Rep.Part.ext (this.injOn x.2 y.2 (congrArg Rep.Part.val q)),
    fun x => let ⟨n, h, e⟩ := this.surjOn x.2; ⟨⟨n, h⟩, Rep.Part.ext e⟩⟩ using 1
  exact funext fun x => Rep.Part.ext (e x.1)

variable [Y.Projective] [Z.Projective] [Norm S] [Neumann S]

theorem cl (h : Slice p g N M) (s : M.IsSheaf) {a y : Y.G} (ha : Y.Polarises a) (G : ∀ n : ℕ, M.Good (p.deg (y + n • a) + g)) : N.cl = ClassSpace.push p (ClassSpace.twist g M.cl) := by
  rw [ClassSpace.twist_cl, ClassSpace.push_cl p (g := y) (s.twist g) ha fun n => (s.twist g).fine (Mod.good_twist.2 (by simpa using G n)).higher]
  exact (h.like (M.twist g).toH ha.ample fun n => Rep.bijective_toCohomology_part (Mod.good_twist.2 (G n))).cl

theorem cl_equiv (h : Slice p 0 N M) (s : M.IsSheaf) (q : Map Y Z) (e : q.comp p = .id Z) : N.cl = ClassSpace.push p M.cl := by
  rw [← ClassSpace.twist_zero M.cl, ClassSpace.twist_cl, ClassSpace.push_cl_of_le p ((Ideal.map_mono q.irr_le).trans ((Ideal.map_radical_le _).trans ?_)) (s.twist 0)]
  · exact (h.like (y := 0) (𝟙 _) Y.ample_pol fun _ => bijective_id).cl
  · rw [Ideal.map_map, show p.ring.comp q.ring = .id _ from congr(($e).ring), Ideal.map_id]

end Window.Slice

variable [X.Projective] [Y.Projective] [Z.Projective] [Norm S] [Neumann S] {V V₁ V₂ V₃ : WindowAlgebraModule k S B}

instance (priority := 80) projective_pi_finite {S ι : Type} [Ring S] [Finite ι] (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module S (M i)] [∀ i, Module.Projective S (M i)] :
    Module.Projective S (∀ i, M i) := have := Fintype.ofFinite ι; .of_equiv (DirectSum.linearEquivFunOnFintype S ι M)

namespace FormMatrixWithCoefficients
variable {u : FormMatrixWithCoefficients X B} {d : Test B} {β : Bases X} {g : X.G}

instance [Module.Finite S V] : Module.Finite S ((u.rep V).Part g) := .equiv (u.partEquiv (Classical.arbitrary _) V g)

variable [Module.Finite S V] [Module.Projective S V]

instance : Module.Projective S ((u.rep V).Part g) := .of_equiv (u.partEquiv (Classical.arbitrary _) V g)

theorem Fine.fine (f : u.Fine d β g) (r : d.Regular V) : (u.rep V).Fine g := .of_good (f.good r) inferInstance inferInstance

omit [X.Projective] in
theorem IsKernel.ray (h : u.IsKernel d) : ∃ β h g, X.Polarises h ∧ X.Generated h ∧ ∀ n : ℕ, u.Fine d β (g + n • h) :=
  let ⟨β, h, a, b, f⟩ := h; let ⟨_, f⟩ := (eventually_ray (P := u.Fine d β) (f 0)).exists; ⟨β, h, _, a, b, f⟩

theorem IsKernel.isSheaf (h : u.IsKernel d) (r : d.Regular V) : (u.rep V).IsSheaf := let ⟨_, h, g, a, _, f⟩ := h.ray; ⟨h, g, a.ample, fun n => (f n).fine r⟩

theorem IsKernel.bounded (h : u.IsKernel d) : ∃ h g, X.Ample h ∧ ∃ C ≥ (0 : ℝ), ∀ (S : Type) [Ring S] [Algebra k S] [Norm S] [Neumann S] (V : WindowAlgebraModule k S B) [Module.Finite S V]
    [Module.Projective S V], d.Regular V → (u.rep V).RegularFrom h g ∧ (u.rep V).size ≤ C * rdim S V := by
  obtain ⟨β, h, g, a, -, f⟩ := h.ray
  obtain ⟨n, C, pos, b⟩ := (Rep.eventually_size_le a.ample g).exists
  refine ⟨h, g, a.ample, C * Fintype.card (Σ i, β.idx (g + n • h + u.ds i)), by positivity, fun S _ _ _ _ V _ _ r => ⟨fun n => (f n).fine r, ?_⟩⟩
  grw [b S _ fun n => (f n).fine r, Rep.dimH_of_good ((f n).good r), ← realModuleDim_congr (u.partEquiv β V _), mul_assoc]
  exact mul_le_mul_of_nonneg_left ((linearMapRealRank_le_src _).trans (by simp)) pos

end FormMatrixWithCoefficients

namespace Window
variable {W : Window X B}

theorem clMod_congr {U V : WindowAlgebraModule k S B} {f} (h : U.IsHom V f) (b : Bijective f) : W.clMod U = W.clMod V := by
  have inv (u : FormMatrixWithCoefficients X B) {U V : WindowAlgebraModule k S B} {f g} (h : U.IsHom V f) (h' : V.IsHom U g) (e : ∀ v, g (f v) = v) (x) : u.repMap h' (u.repMap h x) = x :=
    FormMatrixWithCoefficients.induction x (by simp only [map_zero]) (fun _ _ a b => by simp only [map_add, a, b]) fun i a v => by
      simp only [map_smul]; rw [FormMatrixWithCoefficients.repMap_element, FormMatrixWithCoefficients.repMap_element, e]
  let e := LinearEquiv.ofBijective f b
  have s := WindowAlgebraModule.IsHom.symm (e := e) h
  exact Finset.sum_congr rfl fun j _ => by
    rw [(Rep.like_of_bijective ((W.kernel j).repMap h) (bijective_iff_has_inverse.2 ⟨_, inv _ h s e.symm_apply_apply, inv _ s h e.apply_symm_apply⟩)).cl]

theorem clMod_add [Module.Finite S V₂] [Module.Projective S V₂] [Module.Finite S V₁] {f g} (s : V₁.Short V₂ V₃ f g)
    (h₁ : W.test.Regular V₁) (h₂ : W.test.Regular V₂) : W.clMod V₂ = W.clMod V₁ + W.clMod V₃ := by
  have := projective_of_injective f s.inj
  have := Module.Finite.of_surjective g s.surj
  have := Module.Projective.of_equiv (s.exact.linearEquivOfSurjective s.surj)
  simp only [clMod, ← Finset.sum_add_distrib, ← smul_add, ← map_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨β, h, g, a, -, f⟩ := (W.isKernel j).ray
  rw [(Rep.Short.of_ray _ _ a.ample fun n => FormMatrixWithCoefficients.short_part (f n).resolved.flat.pure s h₁ h₂).cl ((W.isKernel j).isSheaf h₁) ((W.isKernel j).isSheaf (s.regular₃ h₁ h₂))]

theorem clMod_zero [Subsingleton V] : W.clMod V = 0 := by
  have r : W.test.Regular V := fun _ _ => ⟨0, Subsingleton.elim ..⟩
  simpa using clMod_add (V₃ := V) (f := 0) (g := 0) ⟨by simp [WindowAlgebraModule.IsHom], by simp [WindowAlgebraModule.IsHom], injective_of_subsingleton _,
    by simp [Function.Exact, eq_iff_true_of_subsingleton], surjective_to_subsingleton _⟩ r r

theorem clMod_pi {ι : Type} [Fintype ι] {V : ι → WindowAlgebraModule k S B} [f : ∀ i, Module.Finite S (V i)] [p : ∀ i, Module.Projective S (V i)] (r : ∀ i, W.test.Regular (V i)) :
    W.clMod (.pi V) = ∑ i, W.clMod (V i) := by
  revert V
  refine Fintype.induction_empty_option (P := fun ι _ => ∀ {V : ι → WindowAlgebraModule k S B} [∀ i, Module.Finite S (V i)] [∀ i, Module.Projective S (V i)],
    (∀ i, W.test.Regular (V i)) → W.clMod (.pi V) = ∑ i, W.clMod (V i)) (fun α β _ e ih V _ _ r => ?_) (fun _ => clMod_zero) (fun α _ ih V _ _ r => ?_) ι
  · let := Fintype.ofEquiv β e.symm
    rw [← e.sum_comp, ← ih fun i => r (e i)]
    exact clMod_congr (f := (LinearEquiv.piCongrLeft' S (V ·) e.symm).toLinearMap) (fun _ _ => rfl) (LinearEquiv.bijective _)
  · classical
    rw [Fintype.sum_option, ← ih fun i => r (some i)]
    exact clMod_add (f := .single S (V ·) none) (g := .pi fun i => .proj (some i)) ⟨fun b v => by ext (_ | _) <;> simp, fun _ _ => rfl, Pi.single_injective (M := (V ·)) none,
      fun v => ⟨fun z => ⟨v none, by ext (_ | i); exacts [by simp, (Pi.single_eq_of_ne (M := (V ·)) (Option.some_ne_none i) (v none)).trans (congrFun z i).symm]⟩, by rintro ⟨w, rfl⟩; ext; simp; rfl⟩,
      fun v => ⟨fun i => i.rec 0 v, rfl⟩⟩ (r _) (.pi r)

variable (W) in
theorem exists_norm_clMod_le : ∃ C ≥ (0 : ℝ), ∀ (S : Type) [Ring S] [Algebra k S] [Norm S] [Neumann S] (V : WindowAlgebraModule k S B) [Module.Finite S V] [Module.Projective S V],
    W.test.Regular V → ‖W.clMod V‖ ≤ C * rdim S V := by
  choose h g a C pC b using fun j => (W.isKernel j).bounded
  choose D pD n using fun j => ClassSpace.exists_norm_cl_le (a j) (g j)
  choose E pE t using fun j => ClassSpace.exists_norm_twist_le (W.twist j)
  refine ⟨∑ j, ‖W.weight j‖ * (E j * (D j * C j)), Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (mul_nonneg (pE j) (mul_nonneg (pD j) (pC j))), fun S _ _ _ _ V _ _ r => ?_⟩
  simp only [Finset.sum_mul, mul_assoc]
  refine norm_sum_le_of_le _ fun j _ => ?_
  have := pD j; have := pE j
  grw [norm_zsmul_le, t, n j S _ (b j S V r).1, (b j S V r).2]

theorem clMod_equiv {W : Window Y B'} {W' : Window Z B} [Module.Finite S V] [Module.Projective S V] (r : W'.test.Regular V) (φ : B' →ₐ[k] B) (p : Map Z Y) [p.Linear]
    (q : Map Y Z) (qp : q.comp p = .id Z) (e : W.terms ≃ W'.terms) (weight : ∀ j, W'.weight (e j) = W.weight j) (twist : ∀ j, W'.twist (e j) = p.deg (W.twist j))
    (s : ∀ j, Slice p 0 ((W.kernel j).rep (V.comap φ)) ((W'.kernel (e j)).rep V)) : W.clMod (V.comap φ) = ClassSpace.push p (W'.clMod V) := by
  rw [clMod, clMod, map_sum, ← e.sum_comp]
  exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul, weight, twist, ClassSpace.push_twist, (s j).cl_equiv ((W'.isKernel _).isSheaf r) q qp]

end Window
end GaussianCohomology
