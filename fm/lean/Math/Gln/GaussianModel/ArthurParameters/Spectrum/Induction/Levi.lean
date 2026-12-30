import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters
open Matrix
variable {ι ι' n : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype n] [DecidableEq n] {C : Cartan ι} {C' : Cartan ι'}

structure Cartan.Embedding (C' : Cartan ι') (C : Cartan ι) where
  toFun : ι' → ι
  injective : toFun.Injective
  map_A (i j) : C.A (toFun i) (toFun j) = C'.A i j

instance : CoeFun (C'.Embedding C) fun _ => ι' → ι := ⟨Cartan.Embedding.toFun⟩

variable (C) in
def Cartan.restrict (p : ι → Prop) [DecidablePred p] : Cartan {i // p i} where
  A := C.A.submatrix (↑) (↑)
  finite.diag i := C.finite.diag i
  finite.offDiag_nonpos i j ne := C.finite.offDiag_nonpos i j (Subtype.val_injective.ne ne)
  finite.zero_comm i j := C.finite.zero_comm i j
  finite.exists_posDef := by
    obtain ⟨d, pos, h⟩ := C.finite.exists_posDef
    refine ⟨(d ·), (pos ·), ?_⟩
    convert h.submatrix (Subtype.val_injective (p := p))
    ext
    simp

variable (C) in
def Cartan.inclusion (p : ι → Prop) [DecidablePred p] : (C.restrict p).Embedding C := ⟨(↑), Subtype.val_injective, fun _ _ => rfl⟩

def Chevalley.levi (G : Chevalley C n) (σ : C'.Embedding C) : Chevalley C' n where
  wt a := G.wt a ∘ σ
  span_wt := eq_top_iff.2 fun μ _ => by
    obtain ⟨μ, rfl⟩ := σ.injective.surjective_comp_right μ
    exact G.mem_of_wt ((Submodule.span ℤ _).comap (LinearMap.funLeft ℤ ℤ σ)).toAddSubgroup (fun a => Submodule.subset_span (by exact ⟨a, rfl⟩)) μ
  e i := G.e (σ i)
  f i := G.f (σ i)
  wt_e i a b ne := by ext; simp [G.wt_e _ a b ne, σ.map_A]
  wt_f i a b ne := by ext; simp [G.wt_f _ a b ne, σ.map_A]
  lie i j := by simp [G.lie, σ.injective.eq_iff]
  dvd_e _ := G.dvd_e _
  dvd_f _ := G.dvd_f _
  exists_form := G.exists_form.imp fun _ h => ⟨h.1, fun _ => h.2 _⟩

end ArthurParameters
