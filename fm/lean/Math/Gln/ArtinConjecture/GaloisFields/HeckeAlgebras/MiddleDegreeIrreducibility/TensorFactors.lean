import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Free
import Gln.ArtinConjecture.GaloisFields.Statements.Occurrence.LocalExistence
set_option autoImplicit false
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.TensorFactorIrreducibility

variable {ι : Type} [Fintype ι] {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

def updateFactorLinear (i : ι) : Module.End ℂ (V i) →ₗ[ℂ] Module.End ℂ (⨂[ℂ] j, V j) where
  toFun T := PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i T)
  map_add' u v := PiTensorProduct.map_update_add _ i u v
  map_smul' a u := PiTensorProduct.map_update_smul _ i a u

def upd (i : ι) : Module.End ℂ (V i) →ₐ[ℂ] Module.End ℂ (⨂[ℂ] j, V j) :=
  AlgHom.ofLinearMap (updateFactorLinear i)
    (by
      show PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i (1 : Module.End ℂ (V i))) = 1
      rw [Module.End.one_eq_id, Function.update_eq_self_iff.2 rfl, PiTensorProduct.map_id]
      rfl)
    (fun u v => by
      show PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i (u * v)) = _
      show _ = PiTensorProduct.map _ ∘ₗ PiTensorProduct.map _
      rw [← PiTensorProduct.map_comp]
      refine congrArg _ (funext fun j => ?_)
      by_cases h : j = i
      · subst h; simp [Module.End.mul_eq_comp]
      · simp [h])

omit [Fintype ι] in
theorem factorEnd_eq_map_update (i : ι) (T : Module.End ℂ (V i)) :
    upd i T = PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i T) := rfl

def factorSupport (y : ⨂[ℂ] j, V j) (i : ι) : Submodule ℂ (V i) :=
  ⨅ (q : Module.End ℂ (V i)) (_ : upd i q y = 0), LinearMap.ker q

omit [Fintype ι] in
theorem factorEnd_eq_zero_of_factorSupport_le [∀ j, FiniteDimensional ℂ (V j)] (y : ⨂[ℂ] j, V j) (i : ι) (r : Module.End ℂ (V i))
    (hr : factorSupport y i ≤ LinearMap.ker r) : upd i r y = 0 := by
  let A : Submodule ℂ (Module.End ℂ (V i)) := LinearMap.ker ((LinearMap.applyₗ y).comp (upd i).toLinearMap)
  have memA : ∀ q, q ∈ A ↔ upd i q y = 0 := fun q => Iff.rfl
  let b := Module.finBasis ℂ A
  let Q : V i →ₗ[ℂ] (Fin (Module.finrank ℂ A) → V i) := LinearMap.pi fun a => (b a).1
  have hQ : LinearMap.ker Q ≤ LinearMap.ker r := by
    refine le_trans (fun x hx => ?_) hr
    simp only [factorSupport, Submodule.mem_iInf, LinearMap.mem_ker]
    intro q hq
    have hx' : ∀ a, (b a).1 x = 0 := fun a => congrFun (LinearMap.mem_ker.1 hx) a
    have e : (∑ a, b.repr ⟨q, hq⟩ a • (b a).1) = q := by
      have := congrArg A.subtype (b.sum_repr ⟨q, hq⟩)
      rw [map_sum] at this
      simp only [map_smul, Submodule.subtype_apply] at this
      exact this
    rw [← e, LinearMap.sum_apply]
    simp [hx']
  obtain ⟨R, hR⟩ : ∃ R : (Fin (Module.finrank ℂ A) → V i) →ₗ[ℂ] V i, R ∘ₗ Q = r := by
    let g : LinearMap.range Q →ₗ[ℂ] V i :=
      ((LinearMap.ker Q).liftQ r hQ) ∘ₗ Q.quotKerEquivRange.symm.toLinearMap
    obtain ⟨R, hR⟩ := g.exists_extend
    refine ⟨R, LinearMap.ext fun x => ?_⟩
    have h1 : Q.quotKerEquivRange.symm ⟨Q x, LinearMap.mem_range_self Q x⟩ = Submodule.Quotient.mk x :=
      LinearMap.quotKerEquivRange_symm_apply_image Q x _
    have h2 := LinearMap.congr_fun hR ⟨Q x, LinearMap.mem_range_self Q x⟩
    simp only [g, LinearMap.comp_apply, LinearEquiv.coe_coe] at h2
    rw [h1] at h2
    simpa using h2
  have hsum : r = ∑ a, (R ∘ₗ LinearMap.single ℂ (fun _ => V i) a : Module.End ℂ (V i)) * (b a).1 := by
    refine LinearMap.ext fun x => ?_
    rw [← hR, LinearMap.comp_apply, LinearMap.sum_apply]
    conv_lhs => rw [← Finset.univ_sum_single (Q x), map_sum]
    rfl
  rw [hsum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [map_mul, Module.End.mul_apply, (memA _).1 (b a).2, map_zero]

def incl (L : ∀ i, Submodule ℂ (V i)) : (⨂[ℂ] i, L i) →ₗ[ℂ] ⨂[ℂ] i, V i :=
  PiTensorProduct.map fun i => (L i).subtype

theorem mem_range_incl [∀ j, FiniteDimensional ℂ (V j)] (L : ∀ i, Submodule ℂ (V i)) (y : ⨂[ℂ] j, V j)
    (h : ∀ i, factorSupport y i ≤ L i) : y ∈ LinearMap.range (incl L) := by
  choose g hg using fun i => (L i).subtype.exists_leftInverse_of_injective (L i).ker_subtype
  let p : ∀ i, Module.End ℂ (V i) := fun i => (L i).subtype ∘ₗ g i
  have hp : ∀ i, upd i (p i) y = y := fun i => by
    have h0 : upd i (1 - p i) y = 0 := factorEnd_eq_zero_of_factorSupport_le y i _ fun x hx => by
      have : g i x = ⟨x, h i hx⟩ := LinearMap.congr_fun (hg i) ⟨x, h i hx⟩
      simp [p, this]
    rw [map_sub, map_one, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at h0
    exact h0.symm
  have hs : ∀ s : Finset ι, PiTensorProduct.map (fun i => if i ∈ s then p i else LinearMap.id) y = y := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [PiTensorProduct.map_id]
    | insert a s ha ih =>
      have e : (fun i => if i ∈ insert a s then p i else LinearMap.id) =
          fun i => (Function.update (fun j => (LinearMap.id : V j →ₗ[ℂ] V j)) a (p a) i) ∘ₗ
            (if i ∈ s then p i else LinearMap.id) := by
        funext i
        by_cases hi : i = a
        · subst hi; simp [ha]
        · simp [hi]
      rw [e, PiTensorProduct.map_comp, LinearMap.comp_apply, ih]
      exact hp a
  have := hs Finset.univ
  simp only [Finset.mem_univ, if_true, p] at this
  rw [PiTensorProduct.map_comp] at this
  exact ⟨_, this⟩

omit [Fintype ι] in
theorem factorEnd_apply_tprod (i : ι) (T : Module.End ℂ (V i)) (x : ∀ j, V j) :
    upd i T (PiTensorProduct.tprod ℂ x) = PiTensorProduct.tprod ℂ (Function.update x i (T (x i))) := by
  rw [factorEnd_eq_map_update, PiTensorProduct.map_tprod]
  refine congrArg _ (funext fun j => ?_)
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem factorEnd_incl (L : ∀ i, Submodule ℂ (V i)) (i : ι) (T : Module.End ℂ (V i)) (S : Module.End ℂ (L i))
    (h : ∀ x : L i, (S x : V i) = T x) (z : ⨂[ℂ] j, L j) : upd i T (incl L z) = incl L (upd i S z) := by
  refine LinearMap.congr_fun (f := upd i T ∘ₗ incl L) (g := incl L ∘ₗ upd i S) ?_ z
  ext x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, incl, PiTensorProduct.map_tprod, factorEnd_apply_tprod]
  refine congrArg _ (funext fun j => ?_)
  by_cases hj : j = i
  · subst hj; simp [h]
  · simp [hj]

set_option maxHeartbeats 800000 in
theorem eq_range_incl [∀ j, FiniteDimensional ℂ (V j)] (hB : ArtinGalois.CuspidalOccurrence.BurnsideSubalgebraEqTop) (L : ∀ i, Submodule ℂ (V i))
    (Y : Submodule ℂ (⨂[ℂ] j, V j)) (hY : Y ≤ LinearMap.range (incl L)) (h0 : Y ≠ ⊥)
    (hirr : ∀ i, Module.finrank ℂ (L i) ≤ 1 ∨ ∀ W : Submodule ℂ (V i),
      (∀ T : Module.End ℂ (V i), (∀ y ∈ Y, upd i T y ∈ Y) → ∀ v ∈ W, T v ∈ W) → W = ⊥ ∨ W = ⊤) :
    Y = LinearMap.range (incl L) := by
  choose g hg using fun i => (L i).subtype.exists_leftInverse_of_injective (L i).ker_subtype
  have hg' : ∀ i (x : L i), g i x = x := fun i x => LinearMap.congr_fun (hg i) x
  let Z := Y.comap (incl L)
  have hst : ∀ (i : ι) (S : Module.End ℂ (L i)), ∀ z ∈ Z, upd i S z ∈ Z := by
    intro i S z hz
    rcases hirr i with h1 | h2
    · obtain ⟨c, rfl⟩ : ∃ c : ℂ, S = c • (1 : Module.End ℂ (L i)) := by
        obtain ⟨v, hv⟩ := finrank_le_one_iff.1 h1
        obtain ⟨c, hc⟩ := hv (S v)
        refine ⟨c, LinearMap.ext fun w => ?_⟩
        obtain ⟨a, rfl⟩ := hv w
        simp [map_smul, ← hc, smul_comm a c]
      rw [map_smul, map_one]
      exact Z.smul_mem c hz
    · let A : Subalgebra ℂ (Module.End ℂ (V i)) :=
        { carrier := {T | ∀ y ∈ Y, upd i T y ∈ Y}
          mul_mem' := fun {a b} ha hb y hy => by rw [map_mul]; exact ha _ (hb y hy)
          add_mem' := fun {a b} ha hb y hy => by rw [map_add]; exact Y.add_mem (ha y hy) (hb y hy)
          algebraMap_mem' := fun a y hy => by
            have e : upd i (algebraMap ℂ (Module.End ℂ (V i)) a) y = a • y := by
              rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, LinearMap.smul_apply, Module.End.one_apply]
            rw [e]
            exact Y.smul_mem a hy }
      have hA : A = ⊤ := hB (V i) A fun W hW => h2 W fun T hT v hv => hW T hT v hv
      have hT : (L i).subtype ∘ₗ S ∘ₗ g i ∈ A := hA ▸ Algebra.mem_top
      refine Submodule.mem_comap.2 ?_
      have hx : ∀ x : L i, (S x : V i) = ((L i).subtype ∘ₗ S ∘ₗ g i) x := fun x => by simp [hg']
      have e := factorEnd_incl L i ((L i).subtype ∘ₗ S ∘ₗ g i) S hx z
      have h3 := hT _ (Submodule.mem_comap.1 hz)
      rw [e] at h3
      exact h3
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨z, rfl⟩ := hY hy
  have hz0 : z ≠ 0 := fun e => hy0 (by rw [e, map_zero])
  let b := fun i => Module.finBasis ℂ (L i)
  let bt := Basis.piTensorProduct b
  have hall : ∀ (f : ∀ i, Module.End ℂ (L i)) (s : Finset ι) (z : ⨂[ℂ] j, L j), z ∈ Z →
      PiTensorProduct.map (fun i => if i ∈ s then f i else LinearMap.id) z ∈ Z := by
    intro f s
    induction s using Finset.induction_on with
    | empty => intro z hz; simpa [PiTensorProduct.map_id] using hz
    | insert a s ha ih =>
      intro z hz
      have e : (fun i => if i ∈ insert a s then f i else LinearMap.id) =
          fun i => (Function.update (fun j => (LinearMap.id : L j →ₗ[ℂ] L j)) a (f a) i) ∘ₗ
            (if i ∈ s then f i else LinearMap.id) := by
        funext i
        by_cases hi : i = a
        · subst hi; simp [ha]
        · simp [hi]
      rw [e, PiTensorProduct.map_comp, LinearMap.comp_apply]
      exact hst a (f a) _ (ih z hz)
  obtain ⟨k, hk⟩ : ∃ k, bt.repr z k ≠ 0 := by
    by_contra hne
    push Not at hne
    exact hz0 (bt.repr.injective (by ext k; simp [hne k]))
  have htop : Z = ⊤ := by
    rw [eq_top_iff, ← bt.span_eq, Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    let f : ∀ i, Module.End ℂ (L i) := fun i => (LinearMap.toSpanSingleton ℂ _ (b i (m i))) ∘ₗ (b i).coord (k i)
    have e : PiTensorProduct.map f z = bt.repr z k • bt m := by
      refine LinearMap.congr_fun (f := PiTensorProduct.map f) (g := (LinearMap.toSpanSingleton ℂ _ (bt m)) ∘ₗ bt.coord k) ?_ z
      refine bt.ext fun q => ?_
      simp only [bt, f, LinearMap.comp_apply, Basis.piTensorProduct_apply, PiTensorProduct.map_tprod,
        LinearMap.toSpanSingleton_apply, Module.Basis.coord_apply, Basis.piTensorProduct_repr_tprod_apply]
      exact MultilinearMap.map_smul_univ _ (fun i => (b i).repr (b i (q i)) (k i)) fun i => b i (m i)
    have hm : PiTensorProduct.map f z ∈ Z := by
      have := hall f Finset.univ z hy
      simpa using this
    rw [e] at hm
    have := Z.smul_mem (bt.repr z k)⁻¹ hm
    rwa [smul_smul, inv_mul_cancel₀ hk, one_smul] at this
  refine le_antisymm hY ?_
  rintro _ ⟨x, rfl⟩
  exact (htop ▸ Submodule.mem_top : x ∈ Z)

end ArtinGaloisProofs.TensorFactorIrreducibility
