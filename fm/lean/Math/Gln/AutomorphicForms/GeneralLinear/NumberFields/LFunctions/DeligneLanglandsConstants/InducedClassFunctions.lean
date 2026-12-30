import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.DeligneLanglandsConstants.Steps

open MulAction Automorphic
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Deligne.InducedClassFunctions
variable {Γ : Type} [Group Γ] {H : Subgroup Γ}

def extendByZeroSubgroup₂ (φ : H → ℂ) (g : Γ) : ℂ := if h : g ∈ H then φ ⟨g, h⟩ else 0
theorem ind_apply (φ : H → ℂ) (g : Γ) : ind φ g = ∑ᶠ c : Γ ⧸ H, extendByZeroSubgroup₂ φ (c.out⁻¹ * g * c.out) := rfl
theorem extendByZeroSubgroup_conj {φ : H → ℂ} (hφ : IsClass φ) (h : H) (g : Γ) : extendByZeroSubgroup₂ φ (h.1⁻¹ * g * h) = extendByZeroSubgroup₂ φ g := by
  unfold extendByZeroSubgroup₂
  by_cases c : g ∈ H
  · rw [dite_eq_left c, dite_eq_left (mul_mem (mul_mem (inv_mem h.2) c) h.2), ← hφ ⟨g, c⟩ h⁻¹, inv_inv]; rfl
  · rw [dite_eq_right c, dite_eq_right (by simpa [H.mul_mem_cancel_right h.2, H.mul_mem_cancel_left (inv_mem h.2)])]
theorem ind_eq {φ : H → ℂ} (hφ : IsClass φ) {ι : Type} (r : ι → Γ) (hr : Function.Bijective fun i => (r i : Γ ⧸ H)) (g : Γ) :
    ind φ g = ∑ᶠ i, extendByZeroSubgroup₂ φ ((r i)⁻¹ * g * r i) := by
  rw [ind_apply, ← finsum_comp _ hr]
  refine finsum_congr fun i => ?_
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul H (r i)
  rw [e, ← extendByZeroSubgroup_conj hφ h ((r i)⁻¹ * g * r i)]
  simp only [mul_inv_rev, mul_assoc]

theorem ind_add [H.FiniteIndex] (φ φ' : H → ℂ) : ind (φ + φ') = ind φ + ind φ' := funext fun g => by
  simp only [ind_apply, Pi.add_apply]
  rw [← finsum_add_distrib (Set.toFinite _) (Set.toFinite _)]
  exact finsum_congr fun c => by unfold extendByZeroSubgroup₂; split_ifs <;> simp
def indHom (H : Subgroup Γ) [H.FiniteIndex] : (H → ℂ) →+ (Γ → ℂ) := .mk' ind ind_add
theorem ind_mul (φ : H → ℂ) {F : Γ → ℂ} (hF : IsClass F) : ind (fun h : H => φ h * F h) = ind φ * F := funext fun g => by
  simp only [ind_apply, Pi.mul_apply, finsum_mul]
  refine finsum_congr fun c => ?_
  unfold extendByZeroSubgroup₂
  split_ifs
  · rw [← hF g c.out⁻¹, inv_inv]
  · simp
theorem ind_tower [H.FiniteIndex] {J : Subgroup Γ} [J.FiniteIndex] {φ : J → ℂ} (le : J ≤ H) (hφ : IsClass φ) :
    ind (ind fun w : J.subgroupOf H => φ ⟨w.1.1, w.2⟩) = ind φ := funext fun g => by
  rw [ind_eq hφ (fun x : (Γ ⧸ H) × (H ⧸ J.subgroupOf H) => x.1.out * x.2.out) ⟨?_, fun y => ?_⟩, finsum_curry _ (Set.toFinite _), ind_apply]
  · refine finsum_congr fun c => ?_
    rw [extendByZeroSubgroup₂]
    split_ifs with h
    · exact finsum_congr fun d => show extendByZeroSubgroup₂ φ (d.out.1⁻¹ * (c.out⁻¹ * g * c.out) * d.out) = _ by simp only [mul_inv_rev, mul_assoc]
    · refine (finsum_eq_zero_of_forall_eq_zero fun d => dite_eq_right fun m => h ?_).symm
      simpa [mul_assoc] using mul_mem (mul_mem d.out.2 (le m)) (inv_mem d.out.2)
  · rintro ⟨c, d⟩ ⟨c', d'⟩ e
    have m := QuotientGroup.eq.1 e
    obtain rfl : c = c' := by
      rw [← c.out_eq, ← c'.out_eq]
      exact QuotientGroup.eq.2 (by simpa [mul_assoc] using mul_mem (mul_mem d.out.2 (le m)) (inv_mem d'.out.2))
    rw [← d.out_eq, ← d'.out_eq]
    exact congrArg _ (QuotientGroup.eq.2 (by simpa [mul_assoc, Subgroup.mem_subgroupOf] using m))
  · obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul H y
    obtain ⟨j, e'⟩ := QuotientGroup.mk_out_eq_mul (J.subgroupOf H) h⁻¹
    exact ⟨(y, (h⁻¹ : H)), QuotientGroup.eq.2 (by simpa [e, e'] using Subgroup.mem_subgroupOf.1 j.2)⟩
theorem ind_inflate {Γ' : Type} [Group Γ'] {s : Γ' →* Γ} {φ : H → ℂ} (hs : Function.Surjective s) (hφ : IsClass φ) :
    ind (fun w : H.comap s => φ ⟨s w, w.2⟩) = ind φ ∘ s := funext fun g => by
  rw [Function.comp, ind_eq hφ (fun c : Γ' ⧸ H.comap s => s c.out) ⟨fun c c' e => ?_, fun y => ?_⟩]
  · exact finsum_congr fun c => by rw [← map_inv, ← map_mul, ← map_mul]; rfl
  · rw [← c.out_eq, ← c'.out_eq]
    exact QuotientGroup.eq.2 (by simpa using QuotientGroup.eq.1 e)
  · obtain ⟨y, rfl⟩ := (QuotientGroup.mk_surjective.comp hs) y
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul (H.comap s) y
    exact ⟨y, QuotientGroup.eq.2 (by simpa [e] using Subgroup.mem_comap.1 h.2)⟩

variable {X : Type} [MulAction Γ X]
theorem ind_orbit (x : X) {φ : X → Γ → ℂ} (hφ : ∀ h y u, u • y = y → φ (h • y) (h * u * h⁻¹) = φ y u) (g : Γ) :
    ind (fun h : stabilizer Γ x => φ x h) g = ∑ᶠ y ∈ orbit Γ x ∩ fixedBy X g, φ y g := by
  rw [finsum_mem_def, ← Set.indicator_indicator, ← finsum_mem_def, ← finsum_subtype_eq_finsum_cond, ind_apply]
  refine finsum_eq_of_bijective (orbitEquivQuotientStabilizer Γ x).symm (Equiv.bijective _) fun c => ?_
  have e : ((orbitEquivQuotientStabilizer Γ x).symm c : X) = c.out • x := by nth_rw 1 [← c.out_eq]; rfl
  have m : c.out • x ∈ fixedBy X g ↔ c.out⁻¹ * g * c.out ∈ stabilizer Γ x := by rw [mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff, mem_fixedBy]
  simp only [e, extendByZeroSubgroup₂, Set.indicator_apply, m]
  split_ifs with h
  · simpa [mul_assoc] using (hφ c.out x _ h).symm
  · rfl
theorem fixed_mem [Fintype X] [DecidableEq X] {φ : X → Γ → ℂ} (hφ : ∀ h y u, u • y = y → φ (h • y) (h * u * h⁻¹) = φ y u) {S : AddSubgroup (Γ → ℂ)}
    (h : ∀ x, ind (fun h : stabilizer Γ x => φ x h) ∈ S) : (fun g => ∑ x with g • x = x, φ x g) ∈ S := by
  convert sum_mem fun (o : orbitRel.Quotient Γ X) (_ : o ∈ Finset.univ) => h o.out with g
  rw [Finset.sum_apply, ← Finset.sum_fiberwise (g := Quotient.mk (orbitRel Γ X))]
  refine Finset.sum_congr rfl fun o _ => ((ind_orbit _ hφ g).trans (finsum_mem_eq_sum_of_inter_support_eq _ ?_)).symm
  congr 1
  ext y
  simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred, Set.mem_inter_iff, mem_fixedBy]
  rw [← orbitRel_apply, ← Quotient.eq (r := orbitRel Γ X), Quotient.out_eq, and_comm]

def perm (X : Type) [MulAction Γ X] [Fintype X] [DecidableEq X] : Γ →* Matrix X X ℂ where
  toFun g := .of fun a b => if g • b = a then 1 else 0
  map_one' := by ext; simp [Matrix.one_apply, eq_comm]
  map_mul' g h := by ext; simp [Matrix.mul_apply, mul_smul]
theorem trace_perm [Fintype (Γ ⧸ H)] (g : Γ) : (perm (Γ ⧸ H) g).trace = ind (1 : H → ℂ) g := by
  rw [ind_apply, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun c _ => if_congr ?_ rfl rfl
  rw [← Quotient.mk_smul_out, eq_comm, mul_assoc, ← QuotientGroup.eq, QuotientGroup.out_eq']; rfl
theorem isChar_ind [H.FiniteIndex] [TopologicalSpace Γ] [IsTopologicalGroup Γ] (o : IsOpen (H : Set Γ)) : IsChar H.index (ind (1 : H → ℂ)) := by
  have := Fintype.ofFinite (Γ ⧸ H)
  have := QuotientGroup.discreteTopology o
  refine (isChar_trace (perm (Γ ⧸ H)) (continuous_matrix fun a b => ?_) fun g => Matrix.mem_unitaryGroup_iff.2 ?_).of_eq Fintype.card_eq_nat_card trace_perm
  · exact (continuous_of_discreteTopology (f := fun c => if c = a then (1 : ℂ) else 0)).comp (continuous_id.smul continuous_const)
  · rw [show star (perm (Γ ⧸ H) g) = perm (Γ ⧸ H) g⁻¹ by ext; simp [perm, eq_inv_smul_iff, eq_comm, apply_ite], ← map_mul, mul_inv_cancel, map_one]

end InducedClassFunctions
open InducedClassFunctions

theorem s_induce (Γ : Type) [Group Γ] (H : Subgroup Γ) [H.FiniteIndex] : St_induce Γ H :=
  ⟨ind_add, fun φ _ => ind_mul φ, fun _ _ _ => ind_tower, fun _ _ _ _ => ind_inflate, isChar_ind, fun _ _ x _ g e h => e ▸ ind_orbit x h g⟩

end GeneralLinearForms.Deligne
