import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.SurfaceForm.CommutatorProductForms

namespace AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.MM
noncomputable section

variable (p : ℕ) [Fact p.Prime]

section Grp
variable {F : Type} [Group F] [TopologicalSpace F]

theorem h2_dual_pair {V : Subgroup F} {g : ℕ} {a b : Fin g → V} (hS : SurfSys p V g a b) :
    ∃ l0 m0 : F → ℤ_[p], IsHom p V l0 ∧ IsHom p V m0 ∧ om p a b l0 m0 = 1 := by
  classical
  have hg : 0 < g := by have := hS.1; omega
  let i0 : Fin g := ⟨0, hg⟩
  obtain ⟨l0, hl0, hl0e⟩ := exists_isHom_of_isAbelianPPowerBasis p (gen_of_surf p hS)
    (Sum.elim (fun i => if i = i0 then (1 : ℤ_[p]) else 0) (fun _ => 0))
  obtain ⟨m0, hm0, hm0e⟩ := exists_isHom_of_isAbelianPPowerBasis p (gen_of_surf p hS)
    (Sum.elim (fun _ => 0) (fun i => if i = i0 then (1 : ℤ_[p]) else 0))
  refine ⟨l0, m0, hl0, hm0, ?_⟩
  have h1 : ∀ i, l0 (a i) = if i = i0 then 1 else 0 := fun i => by simpa using hl0e (.inl i)
  have h2 : ∀ i, l0 (b i) = 0 := fun i => by simpa using hl0e (.inr i)
  have h3 : ∀ i, m0 (a i) = 0 := fun i => by simpa using hm0e (.inl i)
  have h4 : ∀ i, m0 (b i) = if i = i0 then 1 else 0 := fun i => by simpa using hm0e (.inr i)
  simp only [om, h1, h2, h3, h4]
  simp

theorem surfaceForm_proportional_toZModPow {V : Subgroup F} {g g' : ℕ} {a b : Fin g → V} {a' b' : Fin g' → V}
    (hS : SurfSys p V g a b)
    (hrel : (List.ofFn fun i => a' i * b' i * (a' i)⁻¹ * (b' i)⁻¹).prod = 1)
    {l0 m0 l l' : F → ℤ_[p]} (hl0 : IsHom p V l0) (hm0 : IsHom p V m0)
    (h1 : om p a b l0 m0 = 1) (hl : IsHom p V l) (hl' : IsHom p V l') (k : ℕ) :
    PadicInt.toZModPow k (om p a' b' l l') =
      PadicInt.toZModPow k (om p a' b' l0 m0 * om p a b l l') := by
  set c := om p a b l l' with hc
  set n : F → ℤ_[p] := fun x => -c * l0 x with harderNarasimhan_def
  have hn : IsHom p V n := ⟨continuousOn_const.mul hl0.1, fun x hx y hy => by
    simp only [n, hl0.2 x hx y hy]; ring⟩
  have hom_n : ∀ {G : ℕ} (a b : Fin G → V), om p a b n m0 = -c * om p a b l0 m0 :=
    fun a b => surfaceForm_smul_left p a b (-c) l0 m0
  have hrel0 : (List.ofFn fun i => h2_tau p k l n l' m0 (a i) * h2_tau p k l n l' m0 (b i) *
      (h2_tau p k l n l' m0 (a i))⁻¹ * (h2_tau p k l n l' m0 (b i))⁻¹).prod = 1 := by
    rw [h2_prod_tau, hom_n, h1]
    ext <;> simp [hc]
  obtain ⟨t, ⟨htl, hta, htb⟩, -⟩ := hS.2.2 (h2_Hs p k) (h2_Hs_pgroup p k)
    (fun i => h2_tau p k l n l' m0 (a i)) (fun i => h2_tau p k l n l' m0 (b i)) hrel0
  have cU1 := h2_coord p hS t htl (h2_U1 p k) hl (fun i => by rw [hta]; rfl)
    (fun i => by rw [htb]; rfl)
  have cU2 := h2_coord p hS t htl (h2_U2 p k) hn (fun i => by rw [hta]; rfl)
    (fun i => by rw [htb]; rfl)
  have cV1 := h2_coord p hS t htl (h2_V1 p k) hl' (fun i => by rw [hta]; rfl)
    (fun i => by rw [htb]; rfl)
  have cV2 := h2_coord p hS t htl (h2_V2 p k) hm0 (fun i => by rw [hta]; rfl)
    (fun i => by rw [htb]; rfl)
  have hu1 : ∀ x : V, (t x).u1 = PadicInt.toZModPow k (l x) :=
    fun x => Multiplicative.ofAdd.injective (cU1 x)
  have hu2 : ∀ x : V, (t x).u2 = PadicInt.toZModPow k (n x) :=
    fun x => Multiplicative.ofAdd.injective (cU2 x)
  have hv1 : ∀ x : V, (t x).v1 = PadicInt.toZModPow k (l' x) :=
    fun x => Multiplicative.ofAdd.injective (cV1 x)
  have hv2 : ∀ x : V, (t x).v2 = PadicInt.toZModPow k (m0 x) :=
    fun x => Multiplicative.ofAdd.injective (cV2 x)
  have hcomm : ∀ x y : V, t x * t y * (t x)⁻¹ * (t y)⁻¹ =
      h2_tau p k l n l' m0 x * h2_tau p k l n l' m0 y * (h2_tau p k l n l' m0 x)⁻¹ *
        (h2_tau p k l n l' m0 y)⁻¹ := by
    intro x y
    rw [h2_Hs_comm, h2_Hs_comm, hu1, hu1, hu2, hu2, hv1, hv1, hv2, hv2]
    rfl
  have ht' := congrArg t hrel
  rw [map_one, map_list_prod, List.map_ofFn] at ht'
  simp only [Function.comp_def, map_mul, map_inv, hcomm] at ht'
  rw [h2_prod_tau] at ht'
  have hz : PadicInt.toZModPow k (om p a' b' l l' + om p a' b' n m0) = 0 :=
    congrArg h2_Hs.z ht'
  rw [hom_n] at hz
  have e : om p a' b' l l' = om p a' b' l0 m0 * c + (om p a' b' l l' + -c * om p a' b' l0 m0) := by
    ring
  rw [e, map_add, hz, add_zero]

end Grp

theorem surfaceForm_proportional : AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.LemmaA_Cut p := by
  intro F _ _ _ _ _ _ V g g' a b a' b' hS hrel
  obtain ⟨l0, m0, hl0, hm0, h1⟩ := h2_dual_pair p hS
  refine ⟨om p a' b' l0 m0, fun l l' hl hl' => ?_⟩
  exact PadicInt.ext_of_toZModPow.mp fun k => surfaceForm_proportional_toZModPow p hS hrel hl0 hm0 h1 hl hl' k

end
end AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2
