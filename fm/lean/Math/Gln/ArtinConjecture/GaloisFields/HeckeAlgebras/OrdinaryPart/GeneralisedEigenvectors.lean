import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OrdinaryPart.JacquetOperators
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f42
open ArtinGalois.ParahoricJacquetModule ArtinGalois.CyclicBaseChangeInputs

section lin
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem genEigenvector_iff_mem_maxGenEigenspace (T : Module.End ℂ V) (c : ℂ) (v : V) : GEv (⇑T) c v ↔ v ∈ T.maxGenEigenspace c := by
  rw [Module.End.mem_maxGenEigenspace]
  refine exists_congr fun k => ?_
  rw [Module.End.pow_apply]
  rfl

theorem iter_mem {f : V → V} {E : Submodule ℂ V} (hE : ∀ v ∈ E, f v ∈ E) (c : ℂ) (k : ℕ) {v : V} (hv : v ∈ E) :
    (fun u => f u - c • u)^[k] v ∈ E := by
  induction k with
  | zero => exact hv
  | succ k ih => rw [Function.iterate_succ', Function.comp_apply]; exact sub_mem (hE _ ih) (E.smul_mem c ih)

theorem genEigenvector_congr {f g : V → V} {E : Submodule ℂ V} (hfg : ∀ v ∈ E, f v = g v) (hg : ∀ v ∈ E, g v ∈ E) (c : ℂ)
    {v : V} (hv : v ∈ E) : GEv f c v ↔ GEv g c v := by
  have e : ∀ k, (fun u => f u - c • u)^[k] v = (fun u => g u - c • u)^[k] v := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ', Function.iterate_succ', Function.comp_apply, Function.comp_apply, ih,
        hfg _ (iter_mem hg c k hv)]
  exact exists_congr fun k => by rw [e]

theorem genEigenvector_map_iff (φ : V →ₗ[ℂ] W) {f : V → V} {g : W →ₗ[ℂ] W} {E : Submodule ℂ V} (hi : Set.InjOn φ E)
    (hf : ∀ v ∈ E, f v ∈ E) {κ : ℂ} (hκ : κ ≠ 0) (hm : ∀ v ∈ E, φ (f v) = κ • g (φ v)) (c : ℂ) {v : V} (hv : v ∈ E) :
    GEv f (κ * c) v ↔ GEv (⇑g) c (φ v) := by
  have e : ∀ k, φ ((fun u => f u - (κ * c) • u)^[k] v) = κ ^ k • (fun u => g u - c • u)^[k] (φ v) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ', Function.iterate_succ', Function.comp_apply, Function.comp_apply, map_sub, map_smul,
        hm _ (iter_mem hf _ k hv), ih, map_smul, smul_smul, smul_smul, smul_sub, smul_smul, pow_succ']
      congr 2
      ring
  refine exists_congr fun k => ⟨fun h => ?_, fun h => ?_⟩
  · have := e k
    rw [h, map_zero, eq_comm, smul_eq_zero] at this
    exact this.resolve_left (pow_ne_zero _ hκ)
  · refine hi (iter_mem hf _ k hv) E.zero_mem ?_
    rw [e k, h, smul_zero, map_zero]

theorem joint_le {ι : Type} [FiniteDimensional ℂ V] (f : ι → Module.End ℂ V) (hc : ∀ i j, Commute (f i) (f j))
    (i0 : ι) (α : ℂ) (X : Submodule ℂ V)
    (h : ∀ e : ι → ℂ, e i0 = α → ∀ y, (∀ i, y ∈ (f i).maxGenEigenspace (e i)) → y ∈ X) :
    (f i0).maxGenEigenspace α ≤ X := by
  have hm : ∀ i, ∀ y ∈ (f i0).maxGenEigenspace α, f i y ∈ (f i0).maxGenEigenspace α := by
    intro i y hy
    rw [Module.End.mem_maxGenEigenspace] at hy ⊢
    obtain ⟨k, hk⟩ := hy
    have hcm : Commute ((f i0 - α • (1 : Module.End ℂ V)) ^ k) (f i) :=
      ((hc i0 i).sub_left ((Commute.one_left (f i)).smul_left α)).pow_left k
    exact ⟨k, by rw [← Module.End.mul_apply, hcm.eq, Module.End.mul_apply, hk, map_zero]⟩
  let g : ι → Module.End ℂ ((f i0).maxGenEigenspace α) := fun i => (f i).restrict (hm i)
  have hT := Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute g
    (fun i j _ => LinearMap.ext fun y => Subtype.ext (LinearMap.congr_fun (hc i j).eq y.1))
    (fun i => Module.End.iSup_maxGenEigenspace_eq_top (g i))
  have : (⊤ : Submodule ℂ ((f i0).maxGenEigenspace α)) ≤ X.comap (Submodule.subtype _) := by
    rw [← hT]
    refine iSup_le fun e y hy => ?_
    simp only [Submodule.mem_iInf] at hy
    show (y : V) ∈ X
    have hyi : ∀ i, (y : V) ∈ (f i).maxGenEigenspace (e i) := by
      intro i
      rw [← genEigenvector_iff_mem_maxGenEigenspace]
      exact (genEigenvector_map_iff (Submodule.subtype _) (f := ⇑(g i)) (g := f i) (E := ⊤) (Set.injOn_of_injective Subtype.val_injective)
        (fun _ _ => trivial) one_ne_zero (fun v _ => (one_smul ℂ _).symm) (e i) (Submodule.mem_top (x := y))).1
          (by rw [one_mul, genEigenvector_iff_mem_maxGenEigenspace]; exact hy i)
    by_cases he : e i0 = α
    · exact h e he y hyi
    · have : (y : V) = 0 := Submodule.disjoint_def.1 (Module.End.disjoint_genEigenspace (f i0) he ⊤ ⊤) _ (hyi i0) y.2
      rw [this]; exact zero_mem _
  exact fun y hy => this (x := ⟨y, hy⟩) trivial
end lin

section roots
open Polynomial
theorem exists_esymm (m : ℕ) (e : ℕ → ℂ) :
    ∃ A : Fin m → ℂ, ∀ j, 1 ≤ j → j ≤ m → (Finset.univ.val.map A).esymm j = e j := by
  set R : ℂ[X] := ∑ j : Fin m, C ((-1) ^ (m - j.val) * e (m - j.val)) * X ^ j.val with hR
  have hd : R.degree < (m : WithBot ℕ) := degree_sum_fin_lt _
  set P : ℂ[X] := X ^ m + R with hP
  have hM : P.Monic := monic_X_pow_add hd
  have hdeg : P.natDegree = m := by
    apply natDegree_eq_of_degree_eq_some
    rw [hP, degree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
  have hcard : P.roots.card = P.natDegree :=
    (Polynomial.splits_iff_card_roots).1 (IsAlgClosed.splits P)
  have hl : P.roots.toList.length = m := by rw [Multiset.length_toList, hcard, hdeg]
  refine ⟨fun k => P.roots.toList.get (k.cast hl.symm), fun j h1 h2 => ?_⟩
  have hA : (Finset.univ.val.map fun k : Fin m => P.roots.toList.get (k.cast hl.symm)) = P.roots := by
    rw [Fin.univ_val_map]
    conv_rhs => rw [← Multiset.coe_toList P.roots]
    refine congrArg _ (List.ext_getElem (by simp [hl]) fun i h h' => by simp)
  rw [hA]
  have := Polynomial.coeff_eq_esymm_roots_of_card hcard (k := m - j) (by omega)
  rw [hM.leadingCoeff, one_mul, hdeg, show m - (m - j) = j by omega, hP, coeff_add, coeff_X_pow, if_neg (by omega),
    zero_add, hR, finset_sum_coeff, Finset.sum_eq_single (⟨m - j, by omega⟩ : Fin m)] at this
  · simp only [coeff_C_mul, coeff_X_pow, if_true, mul_one, show m - (m - j) = j by omega] at this
    exact (mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) this).symm
  · intro b _ hb
    rw [coeff_C_mul, coeff_X_pow, if_neg (fun h => hb (Fin.ext h.symm)), mul_zero]
  · simp

theorem esymm_card {m : ℕ} (A : Fin m → ℂ) : (Finset.univ.val.map A).esymm m = ∏ k, A k := by
  rw [Finset.esymm_map_val]
  rw [show Finset.powersetCard m (Finset.univ : Finset (Fin m)) = {Finset.univ} by
    convert Finset.powersetCard_self (Finset.univ : Finset (Fin m)) using 2
    simp]
  simp
end roots

section chr
variable {x : LocalCorrespondence.LF} {ϖ : x.Kˣ}
def ord (z : x.K) : ℤ := -WithZero.log (Valued.v z)

theorem ord_mul {z w : x.K} (hz : z ≠ 0) (hw : w ≠ 0) : ord (z * w) = ord z + ord w := by
  rw [ord, ord, ord, map_mul, WithZero.log_mul ((map_ne_zero _).2 hz) ((map_ne_zero _).2 hw)]; ring

theorem ord_unit {z : x.K} (hz : Valued.v z = 1) : ord z = 0 := by rw [ord, hz]; simp

theorem ord_pi (hu : RamanujanSelberg.Unif x.v ϖ) : ord (ϖ : x.K) = 1 := by
  rw [ord, show Valued.v (ϖ : x.K) = WithZero.exp (-1) from hu, WithZero.log_exp]; rfl

def unramifiedTwistCharacter₂ (χ₀ : x.K →*₀ ℂ) {α : ℂ} (hα : α ≠ 0) : x.K →*₀ ℂ where
  toFun z := if z = 0 then 0 else χ₀ z * α ^ ord z
  map_zero' := if_pos rfl
  map_one' := by rw [if_neg one_ne_zero, map_one, ord_unit (map_one _), zpow_zero, one_mul]
  map_mul' z w := by
    by_cases hz : z = 0
    · simp [hz]
    by_cases hw : w = 0
    · simp [hw]
    rw [if_neg (mul_ne_zero hz hw), if_neg hz, if_neg hw, map_mul, ord_mul hz hw, zpow_add₀ hα]; ring

theorem chOf_apply_of_valuation_eq_one (χ₀ : x.K →*₀ ℂ) {α : ℂ} (hα : α ≠ 0) {z : x.K} (hz : Valued.v z = 1) : unramifiedTwistCharacter₂ χ₀ hα z = χ₀ z := by
  show (if z = 0 then 0 else _) = _
  rw [if_neg (fun h => by simp [h] at hz), ord_unit hz, zpow_zero, mul_one]

theorem chOf_apply_uniformizer (χ₀ : x.K →*₀ ℂ) {α : ℂ} (hα : α ≠ 0) (hu : RamanujanSelberg.Unif x.v ϖ) (h1 : χ₀ (ϖ : x.K) = 1) :
    unramifiedTwistCharacter₂ χ₀ hα (ϖ : x.K) = α := by
  show (if (ϖ : x.K) = 0 then 0 else _) = _
  rw [if_neg ϖ.ne_zero, h1, ord_pi hu, zpow_one, one_mul]

theorem triv_of_one {z : x.K} (hz : z ≠ 0) : (1 : x.K →*₀ ℂ) z = 1 := MonoidWithZeroHom.one_apply_of_ne_zero hz
end chr
end ArtinGaloisProofs.f42
