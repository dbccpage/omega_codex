import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.Roots
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.InnerAutomorphisms

open Function Module Topology Filter
open GaussianFoundations.Lie (IsLie Exp Ad dmap Log)

noncomputable section
namespace GeneralLinearForms.Unique
namespace ToriP
open RootsP

theorem mem_range {C G : Cpt} [IsLie C] [IsLie G] (f : C →* G) (c : Continuous f) (i : Injective f) {X : CompactLieAlgebra G} (h : ∀ t : ℝ, Exp (t • X) ∈ Set.range f) :
    ∃ W, dmap f c W = X := by
  choose u e using h
  have s : Tendsto (fun t : ℝ => t • X) (𝓝 0) (𝓝 0) := (continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℝ X)
  have a : Tendsto u (𝓝 0) (𝓝 1) := (c.isClosedEmbedding i).isEmbedding.tendsto_nhds_iff.2 (by
    rw [map_one, show f ∘ u = _ from funext e]; exact GaussianFoundations.Lie.tendsto_Exp.comp s)
  have b : Tendsto (fun t => dmap f c (Log (u t))) (𝓝 0) (𝓝 0) :=
    ((dmap f c).toLinearMap.continuous_of_finiteDimensional.tendsto' 0 0 (map_zero _)).comp (GaussianFoundations.Lie.tendsto_Log.comp a)
  have k : ∀ᶠ t : ℝ in 𝓝 0, dmap f c (Log (u t)) = t • X := by
    filter_upwards [s.eventually GaussianFoundations.Lie.Log_Exp, a.eventually GaussianFoundations.Lie.Exp_Log, b.eventually GaussianFoundations.Lie.Log_Exp] with t p q w
    rw [← w, GaussianFoundations.Lie.Exp_differential, q, e, p]
  obtain ⟨t, p, n⟩ := ((k.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {0}ᶜ))).exists
  exact ⟨t⁻¹ • Log (u t), by rw [map_smul, p, inv_smul_smul₀ n]⟩

theorem half (h5 : St_pair) (h6 : St_classes) (h18 : St_mono) (G G' : Cpt) [IsLie G] [IsLie G'] (R : G → G' → Prop) (m : Match R) {r : ℕ} (j : RealCoordinateSpace₂ r →ₗ[ℝ] CompactLieAlgebra G)
    (t : Torus j) (b : ∀ A : Submodule ℝ (CompactLieAlgebra G'), IsAbelianSubspace A → finrank ℝ A ≤ r) :
    ∃ (j' : RealCoordinateSpace₂ r →ₗ[ℝ] CompactLieAlgebra G') (H : RealCoordinateSpace₂ r), Reg j H ∧ Reg j' H ∧ ∀ Z, R (Exp (j Z)) (Exp (j' Z)) := by
  obtain ⟨Z₀, z⟩ := InnerP.exists_gen h18 t.lie
  obtain ⟨x', x⟩ := m.1.total (Exp (j Z₀))
  let S := (Subgroup.zpowers (Exp (j Z₀), x')).topologicalClosure
  let C := (G.prod G').sub S (Subgroup.isClosed_topologicalClosure _)
  have : IsLie C := IsLie.subgroup S
  have : CompactSpace S := C.cpt
  have s (u : C) : R u.1.1 u.1.2 := by
    have : u.1 ∈ closure (Set.range fun n : ℤ => (Exp (j Z₀), x') ^ n) := u.2
    rw [closure_range_zpow_eq_pow] at this
    exact closure_minimal (by rintro _ ⟨n, rfl⟩; exact m.1.pow _ _ n x) (h6 G G' R m).closed this
  have o (u : C) : u.1.1 = 1 ↔ u.1.2 = 1 := (h5 G G' R m).1.2.2.2.2 _ _ (s u)
  let p : C →* G := (MonoidHom.fst _ _).comp S.subtype
  let q : C →* G' := (MonoidHom.snd _ _).comp S.subtype
  have pc : Continuous p := continuous_fst.comp continuous_subtype_val
  have qc : Continuous q := continuous_snd.comp continuous_subtype_val
  have pi : Injective p := (injective_iff_map_eq_one p).2 fun u e => Subtype.ext (Prod.ext e ((o u).1 e))
  have qi : Injective q := (injective_iff_map_eq_one q).2 fun u e => Subtype.ext (Prod.ext ((o u).2 e) e)
  have di := GaussianFoundations.Lie.differential_injective p pc pi
  obtain ⟨g, e⟩ := (dmap p pc).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 di)
  have k (Z) : dmap p pc (g (j Z)) = j Z := by
    obtain ⟨W, w⟩ := mem_range p pc pi (X := j Z) fun t => by
      rw [← map_smul]
      refine closure_minimal ?_ (isCompact_range pc).isClosed (z _)
      rintro _ ⟨n, rfl⟩
      exact ⟨⟨_, S.pow_mem (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)) n⟩, rfl⟩
    rw [← w]; exact congrArg _ (LinearMap.congr_fun e W)
  let j' := (dmap q qc).toLinearMap ∘ₗ g ∘ₗ j
  have v (Z) : j' Z = dmap q qc (g (j Z)) := rfl
  have t' : Torus j' := torus j' (fun Z Z' h => t.1 (by rw [← k, show g (j Z) = g (j Z') from GaussianFoundations.Lie.differential_injective q qc qi h, k])) (fun Z Z' => by
    have : ⁅g (j Z), g (j Z')⁆ = 0 := di (by rw [LieHom.map_lie, k, k, t.lie, map_zero])
    rw [v, v, ← LieHom.map_lie, this, map_zero]) b
  obtain ⟨H, h⟩ := exists_off ((finite j).union (finite j')) fun c n => n.elim (·.1) (·.1)
  refine ⟨j', H, ⟨t, fun c n => h c (.inl n)⟩, ⟨t', fun c n => h c (.inr n)⟩, fun Z => ?_⟩
  rw [v]; nth_rw 1 [← k]
  rw [GaussianFoundations.Lie.Exp_differential, GaussianFoundations.Lie.Exp_differential]; exact s _
end ToriP

open RootsP ToriP in
theorem s_tori (h5 : St_pair) (h6 : St_classes) (h18 : St_mono) : St_tori := fun G G' _ _ R m => by
  obtain ⟨r, j, i, a, b⟩ := exists_max G
  obtain ⟨r', j', i', a', b'⟩ := exists_max G'
  rcases le_total r' r with l | l
  · obtain ⟨k, H, h⟩ := half h5 h6 h18 G G' R m j (torus j i a b) fun A n => (b' A n).trans l
    exact ⟨r, j, k, H, h⟩
  · obtain ⟨k, H, h⟩ := half h5 h6 h18 G' G (flip R) ⟨m.2, m.1⟩ j' (torus j' i' a' b') fun A n => (b A n).trans l
    exact ⟨r', k, j', H, h.2.1, h.1, h.2.2⟩

end GeneralLinearForms.Unique
