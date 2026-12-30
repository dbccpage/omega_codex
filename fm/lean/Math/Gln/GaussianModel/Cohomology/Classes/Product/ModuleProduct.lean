import Gln.GaussianModel.Cohomology.Classes.GradedModules

noncomputable section
namespace RamanujanBound.Variety.Rep
open CategoryTheory Function TensorProduct

variable {k : Type} [CommRing k] {X Y : Variety k} {Λ Λ' : Type} [Ring Λ] [Algebra k Λ] [Ring Λ'] [Algebra k Λ']
  (E : X.Rep Λ) (F : X.Rep Λ') {E' : X.Rep Λ} {F' : X.Rep Λ'}

def actRight : Λ' →ₐ[k] Module.End X.A (E ⊗[X.A] F) := ((Module.End.lTensorAlgHom X.A F E).restrictScalars k).comp F.act

def actOuter : Λ ⊗[k] Λ' →ₐ[k] Module.End X.A (E ⊗[X.A] F) :=
  Algebra.TensorProduct.lift (E.tensor F.toMod).act (E.actRight F) fun _ _ => ext' fun _ _ => rfl

@[simp] theorem actOuter_tmul (r : Λ) (s : Λ') : E.actOuter F (r ⊗ₜ s) = TensorProduct.map (E.act r) (F.act s) := ext' fun _ _ => rfl

theorem actOuter_mem (r : Λ ⊗[k] Λ') {g : X.G} {m : E ⊗[X.A] F} (h : m ∈ (E.toMod.tensor F.toMod).deg g) :
    E.actOuter F r m ∈ (E.toMod.tensor F.toMod).deg g :=
  r.inductionOn (fun r s => by rw [actOuter_tmul]; exact (Mod.tensorMap (E.op r) (F.op s)).map_mem h) fun _ _ a b => by rw [map_add]; exact add_mem a b

abbrev outer : X.Rep (Λ ⊗[k] Λ') := ⟨E.toMod.tensor F.toMod, E.actOuter F, fun r _ _ => E.actOuter_mem F r⟩

variable {E F}

theorem outer_comm {N : Type} [Ring N] [Algebra k N] (φ : Λ ⊗[k] Λ' →ₐ[k] N) (G : X.Rep N) (u : E ⊗[X.A] F →ₗ[X.A] G)
    (h : ∀ r s m n, u (E.act r m ⊗ₜ F.act s n) = G.act (φ (r ⊗ₜ s)) (u (m ⊗ₜ n))) (r m) : u (E.actOuter F r m) = G.act (φ r) (u m) :=
  r.inductionOn (fun r s => m.inductionOn (h r s) fun _ _ a b => by simp only [map_add, a, b])
    fun _ _ a b => by simp only [map_add, LinearMap.add_apply, a, b]

abbrev outerMap (u : E ⟶ E') (v : F ⟶ F') : E.outer F ⟶ E'.outer F' :=
  ⟨Mod.tensorMap u.mod v.mod, outer_comm (.id ..) (E'.outer F') _ fun r s m n => congrArg₂ (tmul X.A) (u.comm r m) (v.comm s n)⟩

end RamanujanBound.Variety.Rep
