import Gln.ArtinConjecture.GaloisFields.Families.HidaTowers.PowerSubgroups
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.TowerImageFiniteness
open ArtinSoluble ArtinSoluble.Z ArtinGalois.Z
open scoped TensorProduct

section lim
variable {p : ℕ} [Fact p.Prime] {B : ArtinSoluble.Z.Base p} {star : Bool} {Mx : Set QPlace} {G : ArtinGalois.Z.Geo B star Mx}
  {𝒯 : ArtinGalois.ZZ.Tower G} {W' W : Type} [CommGroup W'] [TopologicalSpace W'] [IsFiniteZpModule p W']
  [CommGroup W] [TopologicalSpace W]
  (e : ∀ j, Iwasawa G.O W' →+* (𝒯.D j).R)
  (hker : ∀ j, RingHom.ker (e j) = Iwasawa.augIdeal G.O {g : W' | ∃ h : W', g = h ^ p ^ j})
  (htr : ∀ j a, 𝒯.tr j (e (j + 1) a) = e j a)

theorem powerSubgroup_succ_le (j : ℕ) : powO (p := p) (W' := W') (j + 1) ≤ powO j := by
  rintro g ⟨k, rfl⟩
  exact ⟨k ^ p, by simp only [powMonoidHom_apply, ← pow_mul, ← pow_succ']⟩

include hker htr in
theorem lim_mem (z : Iwasawa (WittSubring p) W') :
    (fun j => lvl e j (Iwasawa.proj (powO (p := p) (W' := W') j) z)) ∈ 𝒯.Lim := by
  simp only [ArtinGalois.ZZ.Tower.Lim, Subring.mem_iInf, RingHom.mem_eqLocus]
  intro j
  change Algebra.TensorProduct.map (AlgHom.id G.O (WittExtendedSubring G.O)) (𝒯.tr j) (lvl e (j + 1) (Iwasawa.proj _ z)) =
    lvl e j (Iwasawa.proj _ z)
  rw [← Iwasawa.transition_proj (powerSubgroup_succ_le j) z]
  induction Iwasawa.proj (powO (p := p) (W' := W') (j + 1)) z using Iwasawa.Level.induction with
  | single g w =>
    rw [lvl_single e hker, Iwasawa.transition_single, lvl_single e hker, Algebra.TensorProduct.map_tmul]
    simp [htr]
  | add x y hx hy => simp only [map_add, hx, hy]

variable (ν : W' →ₜ* W) (Bc : Subring ℂ_[p]) (hB : WittExtendedSubring G.O ≤ Bc)

include hker htr in
theorem phi_eq (Φ : 𝒯.Lim →+* Iwasawa Bc W)
    (hΦ : ∀ (U : OpenSubgroup W) (j : ℕ), (∀ g : W', ν (g ^ p ^ j) ∈ U) →
      ∃ T : WittExtendedSubring G.O ⊗[G.O] (𝒯.D j).R →+* Iwasawa.Level Bc U,
        (∀ (o : WittExtendedSubring G.O) (g : W'), T (o ⊗ₜ e j (Iwasawa.of G.O g)) =
          algebraMap Bc (Iwasawa.Level Bc U) ⟨o, hB o.2⟩ * MonoidAlgebra.single ((ν g : W) : W ⧸ U.toSubgroup) 1) ∧
        ∀ a : 𝒯.Lim, Iwasawa.proj U (Φ a) = T (a.1 j))
    (z : Iwasawa (WittSubring p) W') :
    Φ ⟨_, lim_mem e hker htr z⟩ =
      Iwasawa.mapCoeff W (Subring.inclusion ((Wr_le_OW (G := G)).trans hB)) (Iwasawa.push (WittSubring p) ν z) := by
  refine Iwasawa.ext fun U => ?_
  obtain ⟨j, hj⟩ := IsFiniteZpModule.exists_pow_mem (p := p) (U.comap ν.toMonoidHom ν.continuous)
  obtain ⟨T, hT1, hT2⟩ := hΦ U j fun g => hj g
  have hPU : ∀ g ∈ powO (p := p) (W' := W') j, ν g ∈ U := by
    rintro g ⟨k, rfl⟩; exact hj k
  rw [hT2, Iwasawa.proj_mapCoeff, Iwasawa.proj_push ν (powO j) U hPU]
  change T (lvl e j (Iwasawa.proj _ z)) = _
  induction Iwasawa.proj (powO (p := p) (W' := W') j) z using Iwasawa.Level.induction with
  | single g w =>
    rw [lvl_single e hker, hT1, Iwasawa.levelMap_single, MonoidAlgebra.mapRingHom_single]
    simp only [MonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply,
      MonoidAlgebra.single_mul_single, one_mul, mul_one]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

end lim
end ArtinGaloisProofs.TowerImageFiniteness
