import Gln.GaussianModel.Cohomology.Classes.GradedModules

noncomputable section
namespace RamanujanBound.Variety
open CategoryTheory Function TensorProduct

variable {k : Type} [CommRing k] {X : Variety k} (M : X.Mod) {N : X.Mod} (Λ : Type) [Ring Λ] [Algebra k Λ]
  (V : Type) [AddCommGroup V] [Module k V] [Module Λ V] [IsScalarTower k Λ V]
  {W : Type} [AddCommGroup W] [Module k W] [Module Λ W] [IsScalarTower k Λ W] {g : X.G}

namespace Mod

def timesDeg (g : X.G) : Submodule k (M ⊗[k] V) := ((M.deg g).subtype.rTensor V).range

variable {M V} in
theorem tmul_mem_times {m : M} (hm : m ∈ M.deg g) (v : V) : m ⊗ₜ v ∈ M.timesDeg V g := ⟨⟨m, hm⟩ ⊗ₜ v, rfl⟩

variable {M V} in
@[elab_as_elim] theorem times_induction {P : M ⊗[k] V → Prop} {x : M ⊗[k] V} (hx : x ∈ M.timesDeg V g)
    (tmul : ∀ m ∈ M.deg g, ∀ v, P (m ⊗ₜ v)) (add : ∀ x y, P x → P y → P (x + y)) : P x := by
  obtain ⟨x, rfl⟩ := hx
  exact x.inductionOn (fun m v => tmul m m.2 v) fun _ _ a b => by rw [map_add]; exact add _ _ a b

theorem isInternal_times : DirectSum.IsInternal (M.timesDeg V) := by
  refine isInternal_of_proj (Submodule.eq_top_iff'.2 fun x => ?_)
    fun g => ⟨((M.proj g).rTensor V).toAddMonoidHom, fun h x hx => ?_⟩
  · refine x.inductionOn (fun m v => ?_) fun _ _ => add_mem
    exact M.induction (fun g m hm => Submodule.mem_iSup_of_mem g (tmul_mem_times hm v)) (by simp +contextual [add_tmul, add_mem]) m
  · exact times_induction hx (fun m hm v => by simp [M.proj_eq_ite hm, ite_tmul]) fun _ _ a b => by rw [map_add, a, b, ite_add_zero]

abbrev copies : X.Mod where
  carrier := M ⊗[k] V
  deg := M.timesDeg V
  internal := M.isInternal_times V
  smul_mem ha hx := times_induction hx (fun _ hm => tmul_mem_times (M.smul_mem ha hm)) fun _ _ a b => by rw [smul_add]; exact add_mem a b

variable {M V} in
@[simps] def copiesMap (u : M ⟶ N) (f : V →ₗ[k] W) : M.copies V ⟶ N.copies W := ⟨AlgebraTensorModule.map u.hom f, fun hx =>
  times_induction hx (fun _ hm v => tmul_mem_times (u.map_mem hm) (f v)) fun _ _ a b => by rw [map_add]; exact add_mem a b⟩

def actTimes : Λ →ₐ[k] Module.End X.A (M ⊗[k] V) := Rep.actOf (M := M.copies V) (fun r => AlgebraTensorModule.map .id (Algebra.lsmul k k V r))
  (fun _ _ x => x.inductionOn (by simp [tmul_add]) fun _ _ a b => by rw [LinearMap.map_add, a, b]; simp only [LinearMap.map_add]; abel)
  (fun _ _ x => x.inductionOn (by simp) fun _ _ a b => by simp only [LinearMap.map_add, a, b])
  fun _ x => x.inductionOn (by simp) fun _ _ a b => by simp only [LinearMap.map_add, a, b, smul_add]

@[simp] theorem actTimes_tmul (r : Λ) (m : M) (v : V) : M.actTimes Λ V r (m ⊗ₜ v) = m ⊗ₜ (r • v) := rfl

abbrev times : X.Rep Λ := ⟨M.copies V, M.actTimes Λ V, fun r => (copiesMap (𝟙 M) (Algebra.lsmul k k V r)).map_mem⟩

variable {M Λ V} in
abbrev timesMap (u : M ⟶ N) (f : V →ₗ[Λ] W) : M.times Λ V ⟶ N.times Λ W :=
  ⟨copiesMap u (f.restrictScalars k), fun _ x => x.inductionOn (by simp) fun _ _ a b => by simp only [map_add, a, b]⟩

def toTimesPart (g : X.G) : V ⊗[k] M.deg g →ₗ[Λ] (M.times Λ V).Part g where
  toFun x := ⟨(M.deg g).subtype.rTensor V (TensorProduct.comm k _ _ x), _, rfl⟩
  map_add' _ _ := by ext; simp
  map_smul' r x := Rep.Part.ext <| by
    simp only [RingHom.id_apply, Rep.Part.val_smul]
    exact x.inductionOn (fun _ _ => rfl) fun _ _ a b => by simp only [smul_add, map_add, a, b]

def timesPart (g : X.G) : V ⊗[k] M.deg g ≃ₗ[Λ] (M.times Λ V).Part g := .ofBijective (M.toTimesPart Λ V g) <| by
  refine ⟨fun x y e => (TensorProduct.comm k _ _).injective ?_, ?_⟩
  · refine LinearMap.injective_of_comp_eq_id _ (((M.proj g).codRestrict _ (M.proj_mem g)).rTensor V) ?_ congr(($e).val)
    ext m v; simp [LinearMap.codRestrict, M.proj_of_mem m.2]
  · rintro ⟨_, x, rfl⟩
    obtain ⟨x, rfl⟩ := (TensorProduct.comm k _ _).surjective x
    exact ⟨x, rfl⟩

@[simp] theorem timesPart_tmul (v : V) (m : M.deg g) : (M.timesPart Λ V g (v ⊗ₜ m)).val = m.1 ⊗ₜ v := rfl

end Mod

variable (X) in
abbrev freeOn (g : X.G) : X.Rep Λ := (X.O.times Λ V).twist g

variable {Λ V} in
def Rep.fromFree (E : X.Rep Λ) (f : V →ₗ[Λ] E.Part g) : X.freeOn Λ V (-g) ⟶ E :=
  ⟨⟨LinearMap.liftBaseChange X.A (⟨⟨fun v => (f v).val, by simp⟩, by simp⟩ : V →ₗ[k] E), fun hx =>
    Mod.times_induction (M := X.O) hx (fun _ ha v => E.smul_mem' ha (f v).mem) fun _ _ a b => by rw [map_add]; exact add_mem a b⟩,
    fun r x => x.inductionOn (fun a v => by rw [Mod.actTimes_tmul X.O]; simp) fun _ _ a b => by simp only [map_add, a, b]⟩

variable {Λ V} in
@[simp] theorem Rep.fromFree_tmul (E : X.Rep Λ) (f : V →ₗ[Λ] E.Part g) (a : X.A) (v : V) : E.fromFree f (a ⊗ₜ v) = a • (f v).val := rfl

end RamanujanBound.Variety
