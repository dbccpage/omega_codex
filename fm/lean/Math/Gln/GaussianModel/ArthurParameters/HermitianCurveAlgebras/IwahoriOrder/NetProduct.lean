import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.IwahoriOrder.FilteredRing

namespace ArthurParameters.Spectator

open Function Module
open scoped TensorProduct

noncomputable section

variable {k S N C A B B' G ι : Type} [Field k] [CommRing S] [Algebra k S] [CommRing N] [Algebra k N] [CommRing C] [Algebra k C] [CommRing A] [Algebra k A]
  [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] {j b m n : ℕ}

variable (B) in
def extend (f : S →ₐ[k] N) : S ⊗[k] B →ₐ[k] N ⊗[k] B := Algebra.TensorProduct.map f (.id k B)

@[simp] theorem extend_tmul (f : S →ₐ[k] N) (x) (y : B) : extend B f (x ⊗ₜ y) = f x ⊗ₜ y := rfl

theorem sum_tmul_inj {e : Fin n → B} (h : LinearIndependent k e) {x y : Fin n → S} (E : ∑ i, x i ⊗ₜ[k] e i = ∑ i, y i ⊗ₜ e i) (i) : x i = y i := by
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend ((Basis.span h).coord i)
  have this (j) : φ (e j) = if j = i then 1 else 0 := by
    have := congr($hφ (Basis.span h j))
    rw [Basis.coord_apply, Basis.repr_self] at this
    simpa [Finsupp.single_apply] using this
  simpa [this] using congr(TensorProduct.rid k S (φ.lTensor S $E))

namespace Filt

def tensor (F : Filt k S) (H : Filt k B) : Filt k (S ⊗[k] B) where
  F j := .map₂ (TensorProduct.mk k _ _) (F j) (H j)
  one j := Submodule.apply_mem_map₂ _ (F.one j) (H.one j)
  mul {i j _ g} hf hg := (Submodule.map₂_le (r := .comap (.mulRight k g) (.map₂ (TensorProduct.mk k _ _) (F (i + j)) (H (i + j))))).2 (fun a ha b hb =>
    (Submodule.map₂_le (r := .comap (.mulLeft k (a ⊗ₜ b)) (.map₂ (TensorProduct.mk k _ _) (F (i + j)) (H (i + j))))).2 (fun c hc d hd => by
      simpa using Submodule.apply_mem_map₂ (TensorProduct.mk k _ _) (F.mul ha hc) (H.mul hb hd)) hg) hf

variable {F : Filt k S} {F' : Filt k N} {H : Filt k B}

theorem tmul_mem {x y} (a : x ∈ F j) (b : y ∈ H j) : x ⊗ₜ y ∈ F.tensor H j := Submodule.apply_mem_map₂ _ a b

theorem tensor_mono {F' : Filt k S} (h : F j ≤ F' j) : F.tensor H j ≤ F'.tensor H j := Submodule.map₂_le_map₂_left h

theorem map_tensor (f : S →ₐ[k] N) : (F.tensor H).map (extend B f) = (F.map f).tensor H := by
  simp only [map, tensor, Submodule.map_map₂, Submodule.map₂_map_left]
  rfl

theorem extend_mem {f : S →ₐ[k] N} (h : ∀ x ∈ F j, f x ∈ F' j) {x} (m : x ∈ F.tensor H j) : extend B f x ∈ F'.tensor H j :=
  (Submodule.map₂_le (r := (F'.tensor H j).comap (extend B f).toLinearMap)).2 (fun a ha _ => tmul_mem (h a ha)) m

variable [∀ j, Module.Finite k (H j)]

variable (H j) in
theorem exists_basis : ∃ (n : ℕ) (e : Fin n → B), LinearIndependent k e ∧ (∀ i, e i ∈ H j) ∧
    ∀ {S : Type} [CommRing S] [Algebra k S] {F : Filt k S} {x}, x ∈ F.tensor H j → ∃ f : Fin n → S, (∀ i, f i ∈ F j) ∧ x = ∑ i, f i ⊗ₜ e i := by
  let e := finBasis k (H j)
  refine ⟨_, (e ·), e.linearIndependent.map' _ (H j).ker_subtype, fun i => (e i).2, fun {S _ _ F x} h => ?_⟩
  obtain ⟨y, rfl⟩ := (TensorProduct.range_mapIncl (F j) (H j)).ge h
  obtain ⟨f, rfl⟩ := TensorProduct.eq_repr_basis_right e y
  exact ⟨(f ·), fun i => (f i).2, by simp [Finsupp.sum_fintype]⟩

omit [∀ j, Module.Finite k (H j)] in
theorem finrank_tensor : finrank k (F.tensor H j) = finrank k (F j) * finrank k (H j) := by
  rw [← finrank_tensorProduct (S := k), ← LinearMap.finrank_range_of_inj (Flat.tensorProduct_mapIncl_injective_of_left (F j) (H j)), TensorProduct.range_mapIncl]
  rfl

theorem _root_.ArthurParameters.Spectator.Dim.tensor (h : Dim (F j) n) : Dim (F.tensor H j) (n * finrank k (H j)) :=
  ⟨.of_fg (.map₂ _ (Module.Finite.iff_fg.1 h.1) (Module.Finite.iff_fg.1 inferInstance)), finrank_tensor.trans_le (Nat.mul_le_mul_right _ h.2)⟩

end Filt

open Filt in
def Net.tensor {F : Filt k S} {π : S →ₐ[k] N} {φ : C →ₐ[k] N} (X : Net F π φ G ι A b) (H : Filt k B) [∀ j, Module.Finite k (H j)] (ψ : B →ₐ[k] B')
    (inj : ∀ y ∈ H b, ψ y = 0 → y = 0) : Net (F.tensor H) (extend B π) (extend B φ) G ι (A ⊗[k] B') b where
  U := .of k (X.U ⊗[k] B)
  E := .of k (X.E ⊗[k] B)
  T := .of k (X.T ⊗[k] B)
  J := .of k (X.J ⊗[k] B')
  FU := X.FU.tensor H
  FE := X.FE.tensor H
  σ := X.σ
  res g := extend B (X.res g)
  α i := extend B (X.α i)
  β i := extend B (X.β i)
  res_mem g _ _ := extend_mem fun _ => X.res_mem g
  edge_mem i _ _ h := ⟨extend_mem (fun _ m => (X.edge_mem i m).1) h, extend_mem (fun _ m => (X.edge_mem i m).2) h⟩
  edge i g f := by induction f using TensorProduct.inductionOn <;> simp_all [X.edge]
  inj f h z := by
    obtain ⟨n, e, free, -, span⟩ := H.exists_basis b
    obtain ⟨f, m, rfl⟩ := span h
    have this (i) := X.inj _ (m i) fun g => sum_tmul_inj (x := (X.res g <| f ·)) (y := 0) free (by simpa using z g) i
    simp [this]
  surj j l x h E := by
    obtain ⟨n, e, free, mem, span⟩ := H.exists_basis j
    choose y m hy using fun g => span (h g)
    choose f a b using fun i => X.surj j l (y · i) (m · i) fun a g =>
      sum_tmul_inj (x := (X.α a <| y (X.σ a g) ·)) (y := (X.β a <| y g ·)) free (by simpa [hy] using E a g) i
    exact ⟨∑ i, f i ⊗ₜ e i, sum_mem fun i _ => tmul_mem (a i) (mem i), by simp [b, hy]⟩
  cut := extend B X.cut
  jet g := extend B (X.jet g)
  jet_eq g f := by induction f using TensorProduct.inductionOn <;> simp_all [X.jet_eq]
  toJ := Algebra.TensorProduct.map X.toJ ψ
  detects f h z := by
    obtain ⟨n, e, free, mem, span⟩ := H.exists_basis b
    obtain ⟨f, m, rfl⟩ := span h
    have free := free.map (f := ψ.toLinearMap) (Submodule.disjoint_def.2 fun y m => inj y (Submodule.span_le.2 (Set.range_subset_iff.2 mem) m))
    have this (i) := X.detects _ (m i) fun g => sum_tmul_inj (x := (X.toJ <| X.jet g <| π <| f ·)) (y := 0) free (by simpa using z g) i
    simp [this]
  toA g := Algebra.TensorProduct.map (X.toA g) ψ
  ofA := extend B' X.ofA
  ofA_toA g f := by induction f using TensorProduct.inductionOn <;> simp_all [X.ofA_toA]

end

end ArthurParameters.Spectator
