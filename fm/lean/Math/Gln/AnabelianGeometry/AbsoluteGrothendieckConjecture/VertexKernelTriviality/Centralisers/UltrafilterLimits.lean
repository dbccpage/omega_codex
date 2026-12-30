import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.Centralisers.AutomorphismGroups

namespace AbsoluteGrothendieck.LeglessGraphSystems.OperatorCentralisers
open AbsoluteGrothendieck.VertexKernelTriviality
noncomputable section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

omit [TopologicalSpace F] [IsTopologicalGroup F] in
theorem mulAut_mul_conj (ψ : MulAut F) (b : F) : ψ * MulAut.conj b = MulAut.conj (ψ b) * ψ := by
  ext x
  simp

def conjMulZpowSubgroup (φ : MulAut F) (B : Subgroup F) (kB : PreservesSubgroup φ B) : Subgroup (MulAut F) where
  carrier := {ψ : MulAut F | ∃ b ∈ B, ∃ i : ℤ, ψ = MulAut.conj b * φ ^ i}
  one_mem' := ⟨1, B.one_mem, 0, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨b, hb, i, rfl⟩ ⟨b', hb', i', rfl⟩
    refine ⟨b * (φ ^ i) b', B.mul_mem hb (((autPreservingSubgroup B).zpow_mem kB i b').2 hb'), i + i', ?_⟩
    rw [map_mul, zpow_add, mul_assoc, ← mul_assoc (φ ^ i), mulAut_mul_conj]
    simp only [mul_assoc]
  inv_mem' := by
    rintro _ ⟨b, hb, i, rfl⟩
    refine ⟨(φ ^ (-i)) b⁻¹, ((autPreservingSubgroup B).zpow_mem kB (-i) _).2 (B.inv_mem hb), -i, ?_⟩
    rw [← mulAut_mul_conj, mul_inv_rev, zpow_neg, map_inv]

theorem exists_conj_mul_zpow_pow_eq (φ : MulAut F) (B : Subgroup F) (kB : PreservesSubgroup φ B) (b : F) (hb : b ∈ B) (i : ℤ) (n : ℕ) :
    ∃ β ∈ B, (MulAut.conj b * φ ^ i) ^ n = MulAut.conj β * (φ ^ n) ^ i := by
  induction n with
  | zero => exact ⟨1, B.one_mem, by simp⟩
  | succ n ih =>
    obtain ⟨β, hβ, h⟩ := ih
    refine ⟨b * (φ ^ i) β, B.mul_mem hb (((autPreservingSubgroup B).zpow_mem kB i β).2 hβ), ?_⟩
    have h1 : (φ ^ (n + 1)) ^ i = φ ^ i * (φ ^ n) ^ i := by
      rw [pow_succ', Commute.mul_zpow ((Commute.refl φ).pow_right n)]
    rw [pow_succ', h, h1, map_mul, mul_assoc, ← mul_assoc (φ ^ i), mulAut_mul_conj]
    simp only [mul_assoc]

theorem conj_mul_pow_apply_mul_inv_mem (U : Subgroup F) [U.Normal] (τ : MulAut F) (hτ : τ ∈ autTrivialOnCosets U) (β : F) (n : ℕ) (f : F) :
    ((MulAut.conj β * τ) ^ n) f * (β ^ n * f * (β ^ n)⁻¹)⁻¹ ∈ U := by
  let q := QuotientGroup.mk' U
  have h1 : ∀ g : F, q (τ g) = q g := fun g => by
    have : q (τ g * g⁻¹) = 1 := (QuotientGroup.eq_one_iff _).2 (hτ g)
    rwa [map_mul, map_inv, mul_inv_eq_one] at this
  have h2 : q (((MulAut.conj β * τ) ^ n) f) = q (β ^ n * f * (β ^ n)⁻¹) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', MulAut.mul_apply, MulAut.mul_apply, MulAut.conj_apply, map_mul, map_mul, h1, ih,
        ← map_mul, ← map_mul]
      congr 1
      group
  refine (QuotientGroup.eq_one_iff _).1 (show q _ = 1 from ?_)
  rw [map_mul, map_inv, h2, mul_inv_cancel]

theorem exists_aut_subgroup_prime_pow_inner_mod [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {p : ℕ} [Fact p.Prime] (φ : MulAut F)
    {B A : OpenSubgroup F} (hφ : IsTopologicallyUnipotentAut p φ) (kB : PreservesSubgroup φ B) (kA : PreservesSubgroup φ A) (hAB : Nle A B) (hp : HasPrimePowerIndex p A B) :
    ∃ Φ : Subgroup (MulAut F), φ ∈ Φ ∧ (∀ b ∈ B, MulAut.conj b ∈ Φ) ∧ (∀ ψ ∈ Φ, Continuous ψ ∧ PreservesSubgroup ψ A) ∧
      ∀ ψ ∈ Φ, ∀ M : OpenSubgroup F, M ≤ A → ∃ j : ℕ, ∃ y ∈ A, ∀ f ∈ A, (ψ ^ p ^ j) f * (y * f * y⁻¹)⁻¹ ∈ M := by
  refine ⟨conjMulZpowSubgroup φ B kB, ⟨1, B.toSubgroup.one_mem, 1, by simp⟩, fun b hb => ⟨b, hb, 0, by simp⟩, ?_, ?_⟩
  · rintro _ ⟨b, hb, i, rfl⟩
    refine ⟨(continuousMulAutSubgroup F).mul_mem (show Continuous fun x : F => b * x * b⁻¹ by fun_prop) ((continuousMulAutSubgroup F).zpow_mem hφ.1 i),
      (autPreservingSubgroup (A : Subgroup F)).mul_mem (fun f => (Subgroup.mem_normalizer_iff.1 (hAB.2 hb) f).symm)
        ((autPreservingSubgroup (A : Subgroup F)).zpow_mem kA i)⟩
  · rintro _ ⟨b, hb, i, rfl⟩ M _
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one M.isOpen M.toSubgroup.one_mem
    obtain ⟨j, hj⟩ := hφ.2 U.toOpenSubgroup
    obtain ⟨β, hβ, h⟩ := exists_conj_mul_zpow_pow_eq φ B kB b hb i (p ^ j)
    obtain ⟨a, ha⟩ := (Pp_iff_forall_pow_mem hAB.2).1 hp β hβ
    have := U.isNormal'
    refine ⟨j + a, β ^ p ^ a, ha, fun f _ => hU ?_⟩
    rw [pow_add, pow_mul, h]
    exact conj_mul_pow_apply_mul_inv_mem U.toSubgroup _ ((autTrivialOnCosets U.toSubgroup).zpow_mem hj i) β _ f

theorem exists_eventually_sup_open_eq [CompactSpace F] {J : Type} (𝒰 : Ultrafilter J) (C : J → Subgroup F) (M : OpenSubgroup F) :
    ∃ D : Subgroup F, ∀ᶠ j in (𝒰 : Filter J), C j ⊔ (M : Subgroup F) = D := by
  have : Finite (F ⧸ (M : Subgroup F)) := Subgroup.quotient_finite_of_isOpen _ M.isOpen
  let t : J → Set (F ⧸ (M : Subgroup F)) := fun j =>
    (QuotientGroup.mk : F → F ⧸ (M : Subgroup F)) '' ((C j ⊔ (M : Subgroup F) : Subgroup F) : Set F)
  obtain ⟨T, hT⟩ := (𝒰.map t).eq_pure_of_finite
  have h1 : ∀ᶠ j in (𝒰 : Filter J), t j = T := by
    have : {T} ∈ 𝒰.map t := by rw [hT]; exact Ultrafilter.mem_pure.2 rfl
    exact this
  have h2 : ∀ j j' : J, t j = t j' → C j ⊔ (M : Subgroup F) ≤ C j' ⊔ (M : Subgroup F) := fun j j' h x hx => by
    have : (x : F ⧸ (M : Subgroup F)) ∈ t j' := h ▸ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := this
    have := Subgroup.mul_mem _ hy (Subgroup.mem_sup_right (S := C j') (QuotientGroup.eq.1 hxy))
    simpa using this
  obtain ⟨j0, hj0⟩ := h1.exists
  exact ⟨_, h1.mono fun j hj => le_antisymm (h2 j j0 (hj.trans hj0.symm)) (h2 j0 j (hj0.trans hj.symm))⟩

end
end AbsoluteGrothendieck.LeglessGraphSystems.OperatorCentralisers
