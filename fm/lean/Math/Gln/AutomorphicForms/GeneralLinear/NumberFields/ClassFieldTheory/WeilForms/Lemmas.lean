import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.Steps

open NumberField Filter RamanujanSelberg Topology
open GaussianFoundations.Motives (Qbar GalQ)

noncomputable section
namespace GeneralLinearForms.WeilForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted
variable {K N E : Type} [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N] [Field E] [NumberField E]

instance : T2Space (IC E) := GaussianFoundations.Ideles.instFacts.1

theorem exists_gal (i j : E →+* Qbar) : ∃ σ : GalQ, ∀ x, σ (i x) = j x := by
  let := i.toAlgebra
  have : IsScalarTower ℚ E Qbar := .of_algebraMap_eq' (Subsingleton.elim ..)
  let f := j.toRatAlgHom.liftNormal Qbar
  exact ⟨.ofBijective f (Algebra.IsAlgebraic.algHom_bijective f), fun x => j.toRatAlgHom.liftNormal_commutes Qbar x⟩

namespace Pre
variable {F : Pre} {i : E →+* Qbar} {w w' u : F.W}

@[simp] theorem act_apply (x : E) : F.act w i x = F.gal w (i x) := rfl
theorem act_mul : F.act (w * w') i = F.act w (F.act w' i) := RingHom.ext fun x => by simp
@[simp] theorem act_one : F.act 1 i = i := RingHom.ext fun x => by simp
theorem act_comp (f : K →+* E) : F.act w (i.comp f) = (F.act w i).comp f := rfl
theorem mem_H : w ∈ F.H i ↔ ∀ x, F.gal w (i x) = i x := by simp [H, Subgroup.mem_iInf]
theorem mem_H_iff : w ∈ F.H i ↔ F.act w i = i := mem_H.trans (RingHom.ext_iff (f := F.act w i)).symm
theorem act_eq_iff : F.act w i = F.act w' i ↔ w⁻¹ * w' ∈ F.H i := by
  rw [mem_H, RingHom.ext_iff]
  exact forall_congr' fun x => by rw [← (F.gal w).injective.eq_iff (b := i x), eq_comm]; simp
theorem H_le (f : K →+* E) : F.H i ≤ F.H (i.comp f) := fun _ h => mem_H.2 fun x => mem_H.1 h (f x)
theorem mem_H_rat (i : ℚ →+* Qbar) (w : F.W) : w ∈ F.H i := mem_H_iff.2 (Subsingleton.elim ..)
theorem conj_mem_H (y : F.W) : y * w * y⁻¹ ∈ F.H (F.act y i) ↔ w ∈ F.H i := by simp [mem_H]
theorem isOpen_H : IsOpen (F.H i : Set F.W) := by
  have : FiniteDimensional ℚ i.toRatAlgHom.fieldRange := (AlgEquiv.ofInjectiveField i.toRatAlgHom).toLinearEquiv.finiteDimensional
  convert i.toRatAlgHom.fieldRange.fixingSubgroup_isOpen.preimage F.gal.continuous
  ext w
  simp [mem_H, IntermediateField.mem_fixingSubgroup_iff]
theorem isClosed_H : IsClosed (F.H i : Set F.W) := Subgroup.isClosed_of_isOpen _ isOpen_H
theorem isLocallyConstant_act : IsLocallyConstant fun w : F.W => F.act w i := (IsLocallyConstant.iff_eventually_eq _).2 fun w => by
  have : ∀ᶠ y in 𝓝 w, w⁻¹ * y ∈ F.H i := (isOpen_H.preimage (continuous_const_mul w⁻¹)).mem_nhds (by simp)
  exact this.mono fun y h => (act_eq_iff.2 h).symm
theorem exists_act (h : Function.Surjective F.gal) (i j : E →+* Qbar) : ∃ w, F.act w i = j :=
  have ⟨σ, e⟩ := exists_gal i j
  have ⟨w, e'⟩ := h σ
  ⟨w, RingHom.ext fun x => by rw [act_apply, e', e]⟩

section
variable {i : N →+* Qbar} {σ τ : Gal(N/K)}
theorem over_iff : F.Over i w σ ↔ F.act w i = i.comp σ := ⟨fun h => RingHom.ext fun x => (h x).symm, fun h x => (RingHom.congr_fun h x).symm⟩
theorem Over.mem (h : F.Over i w σ) : w ∈ F.H (i.comp (algebraMap K N)) := mem_H.2 fun x => by rw [RingHom.comp_apply, ← h, AlgEquiv.commutes]
theorem Over.unique (h : F.Over i w σ) (h' : F.Over i w τ) : σ = τ := AlgEquiv.ext fun x => i.injective ((h x).trans (h' x).symm)
theorem Over.mul (h : F.Over i w σ) (h' : F.Over i w' τ) : F.Over i (w * w') (σ * τ) := fun x => by simp [h _, h' x]
theorem Over.inv (h : F.Over i w σ) : F.Over i w⁻¹ σ⁻¹ := fun x => (F.gal w).injective (by rw [← h _]; simp)
theorem over_one : F.Over i w (1 : Gal(N/K)) ↔ w ∈ F.H i := by simp [Over, mem_H, eq_comm]
theorem Over.pow (h : F.Over i w σ) (n : ℕ) : F.Over i (w ^ n) (σ ^ n) := by
  induction n with
  | zero => simpa using over_one.2 (one_mem _)
  | succ n a => simpa only [pow_succ] using a.mul h
theorem exists_aut [IsGalois K N] {j : N →+* Qbar} (h : j.comp (algebraMap K N) = i.comp (algebraMap K N)) : ∃ σ : Gal(N/K), j = i.comp σ := by
  let := i.toAlgebra
  let := (i.comp (algebraMap K N)).toAlgebra
  have : IsScalarTower K N Qbar := .of_algebraMap_eq' rfl
  let f : N →ₐ[K] Qbar := ⟨j, RingHom.congr_fun h⟩
  exact ⟨f.restrictNormal' N, RingHom.ext fun x => (f.restrictNormal_commutes N x).symm⟩
theorem exists_over [IsGalois K N] (h : w ∈ F.H (i.comp (algebraMap K N))) : ∃ σ : Gal(N/K), F.Over i w σ := (exists_aut (j := F.act w i) (mem_H_iff.1 h :)).imp fun _ => over_iff.2
theorem over_onto (h : Function.Surjective F.gal) (σ : Gal(N/K)) : ∃ w, F.Over i w σ := (exists_act h i _).imp fun _ => over_iff.2

variable {D : Datum K N} {X : Type} [TopologicalSpace X]
theorem continuous_weilFormLGroup_iff {f : X → F.WeilFormLGroup D i} : Continuous f ↔ (Continuous fun x => (f x).1.1.left) ∧ Continuous fun x => (f x).1.2 := continuous_induced_rng.trans continuous_prodMk
theorem LW_ext_left {G G' : F.WeilFormLGroup D i} (a : G.1.1.left = G'.1.1.left) (b : G.1.2 = G'.1.2) : G = G' :=
  Subtype.ext (Prod.ext (SemidirectProduct.ext a (Over.unique G.2 (b ▸ G'.2))) b)
end

variable (F i) in
def J : Subgroup F.W := (⁅F.H i, F.H i⁆ : Subgroup F.W).topologicalClosure
theorem J_le (f : K →+* E) : F.J i ≤ F.J (i.comp f) := Subgroup.topologicalClosure_mono (Subgroup.commutator_mono (H_le f) (H_le f))

namespace Ab
variable (A : F.Ab i)
include A
def hom : F.H i →ₜ* IC E := ⟨MonoidHom.mk' (fun w => F.a i w) fun w w' => A.mul _ w.2 _ w'.2, A.proper.continuous⟩
@[simp] theorem hom_apply (w : F.H i) : A.hom w = F.a i w := rfl
theorem one : F.a i 1 = 1 := map_one A.hom
theorem inv (h : w ∈ F.H i) : F.a i w⁻¹ = (F.a i w)⁻¹ := map_inv A.hom ⟨w, h⟩
theorem pow (h : w ∈ F.H i) (n : ℕ) : F.a i (w ^ n) = F.a i w ^ n := map_pow A.hom ⟨w, h⟩ n
theorem mem_J : w ∈ F.J i ↔ F.Kills i w := (A.ker w).symm
theorem eq_iff (h : w ∈ F.H i) (h' : w' ∈ F.H i) : F.a i w = F.a i w' ↔ w⁻¹ * w' ∈ F.J i := by
  rw [A.mem_J, Kills, and_iff_right (mul_mem (inv_mem h) h'), A.mul _ (inv_mem h) _ h', A.inv h, inv_mul_eq_one]
theorem isCompact {s : Set (IC E)} (h : IsCompact s) : IsCompact {w | w ∈ F.H i ∧ F.a i w ∈ s} := by
  convert (A.proper.isCompact_preimage h).image continuous_subtype_val
  ext w
  simp [and_comm]
theorem isCompact_J : IsCompact (F.J i : Set F.W) := by
  convert A.isCompact (isCompact_singleton (x := 1))
  exact Set.ext fun w => A.mem_J
end Ab

theorem Basic.kills (B : F.Basic) (f : K →+* E) (h : F.Kills i w) : F.Kills (i.comp f) w := (B.2 _ _).mem_J.1 (J_le f ((B.2 _ _).mem_J.2 h))
theorem Basic.kills_conj (B : F.Basic) (y : F.W) (h : F.Kills i w) : F.Kills (F.act y i) (y * w * y⁻¹) := ⟨(conj_mem_H y).2 h.1, ((B.2 _ _).conj y w h.1).trans h.2⟩
end Pre

theorem Tied.mem {M : Model} {F : Pre} {θ : M.Z →ₜ* F.W} (T : Tied M F θ) {z : M.Z} : θ z ∈ F.H (M.ε E) ↔ z ∈ M.H E := by rw [Pre.mem_H, M.mem, T.gal]

end GeneralLinearForms.WeilForms
