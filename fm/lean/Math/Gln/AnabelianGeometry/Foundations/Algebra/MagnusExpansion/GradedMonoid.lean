import Gln.AnabelianGeometry.Foundations.Algebra.MagnusExpansion.LengthDerivation
noncomputable section
open Classical PadicSections.G.FunctionFieldLanglands.GroupRingUnramifiedFrobenius MonoidAlgebra PadicSections.G.LengthDerivation
namespace PadicSections.G.GradedMonoid₂
variable {O : Type} [CommRing O] {M ι : Type} [Monoid M] {len : M → ℕ} {X : ι → M}
variable (len X) in
def Gd : Prop := (∀ a b, len (a * b) = len a + len b) ∧ (∀ i, len (X i) = 1) ∧ ∀ w, w = 1 ∨ ∃ i v, w = X i * v
def Sk (k : ℕ) : Set ℕ := {j | k ≤ j ∧ (k = 0 → j = 0)}
theorem Gd.one (h : Gd len X) : len 1 = 0 := by have := h.1 1 1; rw [one_mul] at this; omega
theorem Gd.ind (h : Gd len X) {P : M → Prop} (h1 : P 1) (h2 : ∀ i v, P v → P (X i * v)) (w : M) : P w := by
  induction hn : len w using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    obtain rfl | ⟨i, v, rfl⟩ := h.2.2 w
    · exact h1
    · exact h2 i v (ih _ (by rw [← hn, h.1, h.2.1]; omega) v rfl)
theorem Gd.pos (h : Gd len X) {w : M} (hw : 1 ≤ len w) : ∃ i v, w = X i * v ∧ len w = len v + 1 := by
  obtain rfl | ⟨i, v, rfl⟩ := h.2.2 w
  · rw [h.one] at hw; omega
  · exact ⟨i, v, rfl, by rw [h.1, h.2.1, add_comm]⟩
theorem Gd.zero (h : Gd len X) {w : M} (hw : len w = 0) : w = 1 := by
  obtain rfl | ⟨i, v, rfl⟩ := h.2.2 w
  · rfl
  · rw [h.1, h.2.1] at hw; omega
theorem Gd.pow (h : Gd len X) (k : ℕ) : F O len (Sk 1) ^ k = F O len (Sk k) := by
  rcases k with _ | k
  · rw [pow_zero]
    refine le_antisymm (Submodule.one_le.2 (mem_F (w := 1) ⟨by omega, fun _ => h.one⟩)) (F_le fun w hw => ?_)
    rw [h.zero (hw.2 rfl)]; exact Submodule.one_le.1 le_rfl
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ih]
    refine le_antisymm (F_mul h.1 fun a ha b hb => ⟨by have := ha.1; have := hb.1; omega, by omega⟩) (F_le fun w hw => ?_)
    have := hw.1
    obtain ⟨i, v, rfl, hv⟩ := h.pos (w := w) (by omega)
    have := Submodule.mul_mem_mul (mem_F (O := O) (len := len) (S := Sk 1) (w := X i) ⟨(h.2.1 i).ge, by omega⟩)
      (mem_F (O := O) (len := len) (S := Sk (k + 1)) (w := v) ⟨by omega, by omega⟩)
    rwa [single_mul_single, mul_one] at this
theorem Gd.fin [Finite ι] (h : Gd len X) (k : ℕ) : {w | len w ∈ Set.Iio k}.Finite := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine ((Set.Finite.image2 (fun i v => X i * v) Set.finite_univ ih).insert 1).subset fun w hw => ?_
    obtain rfl | ⟨i, v, rfl⟩ := h.2.2 w
    · simp
    · refine Or.inr ⟨i, trivial, v, ?_, rfl⟩
      simp only [Set.mem_ofPred_eq, Set.mem_Iio, h.1, h.2.1] at *; omega
theorem Gd.rot (h : Gd len X) (k : ℕ) (C : Submodule O (MonoidAlgebra O M))
    (hC : ∀ i v, len v = k → single (X i * v) 1 - single (v * X i) 1 ∈ C) (hF : F O len (Sk (k + 2)) ≤ C)
    {z : MonoidAlgebra O M} (hz : z ∈ F O len (Sk (k + 1))) : z - pj O z ∈ C := by
  have h1 : ∀ a b, len (a * b) ∈ ({k + 1} : Set ℕ) → single (a * b) (1 : O) - single (b * a) 1 ∈ C := by
    intro a
    induction a using h.ind with
    | h1 => simp
    | h2 i v ih =>
      intro b hb
      simp only [Set.mem_singleton_iff, h.1, h.2.1] at hb
      have := add_mem (hC i (v * b) (by rw [h.1]; omega)) (ih (b * X i) (by simp only [Set.mem_singleton_iff, h.1, h.2.1]; omega))
      simpa [mul_assoc] using this
  refine F_le (C := C.comap (LinearMap.id - pj O)) (fun w hw => ?_) hz
  rw [Submodule.mem_comap, LinearMap.sub_apply, classProjection_single, LinearMap.id_apply]
  obtain e | e := hw.1.eq_or_lt
  · exact (gen_ind h.1 _ C h1 (rep_gen w)).2 e.symm
  · exact hF (sub_mem (mem_F ⟨e, by omega⟩) (mem_F ⟨by rwa [len_rep h.1], by omega⟩))
variable {Γ T : Type} [Group Γ] [Ring T] [Algebra O T]
theorem tg [IsDomain O] [Finite ι] (h : Gd len X) {n : ℕ} (hn : 2 ≤ n) (π : MonoidAlgebra O M →ₐ[O] T) (hs : Function.Surjective π)
    (hk : LinearMap.ker π.toLinearMap = F O len (Sk n)) (m : Γ →* Tˣ) (x : ι → Γ) (hx : ∀ i, (m (x i) : T) = 1 + π (single (X i) 1))
    (h1 : AugmentationPower O m 1 = (F O len (Sk 1)).map π.toLinearMap) (h2 : Function.Surjective (mp O m))
    (h3 : ∀ u, mp O m u = 0 ↔ u ∈ AugmentationPower O (MonoidAlgebra.of O Γ).toHomUnits n) : IsTruncatedGroupRing O m n := by
  have hI : ∀ k, AugmentationPower O m k = (F O len (Sk k)).map π.toLinearMap := fun k => by
    rw [← h.pow, Submodule.map_pow, ← h1, AugmentationPower, AugmentationPower, pow_one]
  have hC : CommutatorSubmodule O T = (CommutatorSubmodule O (MonoidAlgebra O M)).map π.toLinearMap := by
    refine le_antisymm ?_ (by rintro _ ⟨z, hz, rfl⟩; exact AugmentationDecomposition.Cm_map π hz)
    rw [CommutatorSubmodule, Submodule.span_le]
    rintro _ ⟨a, b, rfl⟩
    obtain ⟨a, rfl⟩ := hs a
    obtain ⟨b, rfl⟩ := hs b
    exact ⟨_, Submodule.subset_span ⟨a, b, rfl⟩, by simp⟩
  have e1 : ∀ k z, π z ∈ AugmentationPower O m k ↔ z ∈ F O len (Sk k ∪ Sk n) := fun k z => by
    rw [F_union, ← hk, ← Submodule.comap_map_eq, hI]; rfl
  have e2 : ∀ k z, π z ∈ AugmentationPower O m k ⊔ CommutatorSubmodule O T ↔ z ∈ F O len (Sk k ∪ Sk n) ⊔ CommutatorSubmodule O _ := fun k z => by
    rw [F_union, ← hk, sup_right_comm, ← Submodule.comap_map_eq, hI, hC, Submodule.map_sup]; rfl
  refine ⟨hn, ⟨?_⟩, h2, h3, fun k a z ha hz => ?_, fun k a z ha hz => ?_, fun k z hz => ?_, ?_⟩
  · have : (F O len (Set.Iio n)).map π.toLinearMap = ⊤ := by
      rw [eq_top_iff]
      intro z _
      obtain ⟨z, rfl⟩ := hs z
      have : z ∈ F O len (Set.Iio n ∪ Sk n) := F_mono (fun j _ => (lt_or_ge j n).imp id fun e => ⟨e, by omega⟩) (F_univ z)
      rwa [F_union, ← hk, ← Submodule.comap_map_eq] at this
    rw [← this, F, supported_eq_span_single]
    exact (Submodule.fg_span ((h.fin n).image _)).map _
  · obtain ⟨z, rfl⟩ := hs z
    rw [← map_smul, e2] at hz
    exact (e2 _ _).2 (sup_sat h.1 ha hz)
  · obtain ⟨z, rfl⟩ := hs z
    rw [← map_smul, e1] at hz
    exact (e1 _ _).2 (F_sat ha hz)
  · obtain ⟨hz1, hz2⟩ := hz
    rw [hI] at hz1
    obtain ⟨z, hz, rfl⟩ := hz1
    have h4 := (e1 _ _).2 ((sup_iff h.1).1 ((e2 _ _).1 hz2))
    have h5 := h.rot k ((AugmentationPower O m (k + 2) ⊔ Submodule.span O {z | ∃ g, ∃ y ∈ AugmentationPower O m k, z = m g * y - y * m g}).comap π.toLinearMap)
      (fun i v hv => Submodule.mem_sup_right (Submodule.subset_span ⟨x i, π (single v 1),
        (e1 _ _).2 (mem_F (Or.inl ⟨hv.ge, by omega⟩)), by
          rw [hx, add_mul, mul_add, ← map_mul, ← map_mul, single_mul_single, single_mul_single]; simp⟩))
      (fun y hy => Submodule.mem_sup_left ((e1 _ _).2 (F_mono Set.subset_union_left hy))) hz
    simpa using add_mem (Submodule.mem_comap.1 h5) (Submodule.mem_sup_left h4)
  · have hD : LinearMap.ker π.toLinearMap ≤ LinearMap.ker (π.toLinearMap ∘ₗ LengthDerivation₂ O len) := by
      rw [LinearMap.ker_comp, hk]
      exact F_le fun w hw => by rw [Submodule.mem_comap, dl_single_eq_len_smul]; exact Submodule.smul_mem _ _ (mem_F hw)
    let D := (Submodule.liftQ _ _ hD) ∘ₗ (π.toLinearMap.quotKerEquivOfSurjective hs).symm.toLinearMap
    have hd : ∀ z, D (π z) = π (LengthDerivation₂ O len z) := fun z => by
      have : (π.toLinearMap.quotKerEquivOfSurjective hs).symm (π z) = Submodule.Quotient.mk z := by
        rw [LinearEquiv.symm_apply_eq]; rfl
      simp only [D, LinearMap.comp_apply, LinearEquiv.coe_coe, this]; rfl
    refine ⟨D, fun a b => ?_, fun k z hz => ?_⟩
    · obtain ⟨a, rfl⟩ := hs a
      obtain ⟨b, rfl⟩ := hs b
      rw [← map_mul, hd, hd, hd, lengthDerivation_mul h.1, map_add, map_mul, map_mul]
    · rw [hI] at hz ⊢
      obtain ⟨z, hz, rfl⟩ := hz
      refine ⟨LengthDerivation₂ O len z - (k : O) • z, ?_, by simp [hd]⟩
      change (LengthDerivation₂ O len - (k : O) • LinearMap.id : _ →ₗ[O] _) z ∈ F O len (Sk (k + 1))
      refine Submodule.mem_comap.1 <| F_le (C := (F O len (Sk (k + 1))).comap (LengthDerivation₂ O len - (k : O) • LinearMap.id)) (fun w hw => ?_) hz
      rw [Submodule.mem_comap, LinearMap.sub_apply, dl_single_eq_len_smul, LinearMap.smul_apply, LinearMap.id_apply, ← sub_smul]
      obtain e | e := hw.1.eq_or_lt
      · rw [← show (k : O) = len w from congrArg _ e, sub_self, zero_smul]; exact zero_mem _
      · exact Submodule.smul_mem _ _ (mem_F ⟨e, by omega⟩)
end PadicSections.G.GradedMonoid₂
