import Gln.AnabelianGeometry.Foundations.Algebra.GroupRingLogarithm.VanishingOnGroup
import Gln.AnabelianGeometry.Foundations.Algebra.GroupRingLogarithm.FrobeniusOnFiltration
noncomputable section
open Classical
namespace PadicSections.G.GroupRingLogarithmPart02
open PadicSections.G.FunctionFieldLanglands.GroupRingUnramifiedFrobenius PadicSections.G.IteratedDifferences PadicSections.G.FiniteDifferences PadicSections.G.AugmentationDecomposition PadicSections.G.IntegralLogarithm PadicSections.G.AugmentationPowerNakayama PadicSections.G.VanishingOnGroup
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [Algebra ℤ_[l] O] {si : O ≃+* O} {Γ T : Type} [Group Γ] [Ring T] [Algebra O T] {m : Γ →* Tˣ} {n : ℕ} {σ : T →+ T}
  {γ : T → T ⧸ CommutatorSubmodule O T}
theorem first (hU : IsUnramifiedWithFrobenius l O si) (hT : IsTruncatedGroupRing O m n) (hσ : IsSemilinearPowerMap m si 1 σ) (hγ : Gam O si l m γ) {x : T} (hx : x ∈ AugmentationPower O m 1) :
    γ (1 + x) - (CommutatorSubmodule O T).mkQ (x - σ x) ∈ (AugmentationPower O m 2).map (CommutatorSubmodule O T).mkQ := by
  obtain ⟨Φ, hΦ⟩ := exists_semilinearPowerMap hT si l
  have h1 : Φ x - (l : O) • σ x ∈ AugmentationPower O m 2 ⊔ CommutatorSubmodule O T :=
    ik_induction (m := m) (O := O) 1 ((AugmentationPower O m 2 ⊔ CommutatorSubmodule O T).toAddSubgroup.comap (Φ - (DistribSMul.toAddMonoidHom T (l : O)).comp σ)) (fun c L hL => by
      change Φ _ - (l : O) • σ _ ∈ AugmentationPower O m 2 ⊔ CommutatorSubmodule O T
      rw [hΦ.prod, hσ.prod, smul_comm, ← smul_sub, Nat.cast_smul_eq_nsmul]; apply Submodule.smul_mem
      match L, hL with
      | [g], _ => simpa [w, D] using main (O := O) m g [] l) x hx
  apply sat hT (natCast_ne_zero_of_unramified hU)
  convert sub_mem (g_lead hU hT hΦ hγ le_rfl hx) (mem_map.2 h1) using 1
  simp only [map_sub, map_smul]; module
theorem fix (hσ : IsSemilinearPowerMap m si 1 σ) (c : O) (g : Γ) : σ (c • ((m g : T) - 1)) = si c • ((m g : T) - 1) := by
  simpa [D] using hσ.prod c [g]
end PadicSections.G.GroupRingLogarithmPart02
namespace PadicSections.G
open PadicSections.G.FunctionFieldLanglands.GroupRingUnramifiedFrobenius PadicSections.G.IteratedDifferences PadicSections.G.IntegralLogarithm PadicSections.G.AugmentationPowerNakayama PadicSections.G.VanishingOnGroup PadicSections.G.FrobeniusOnFiltration PadicSections.G.GroupRingLogarithmPart02
theorem g2_holds₂ : PadicSections.G.FunctionFieldLanglands.GroupRingUnramifiedFrobenius.G2 := by
  intro l _ O _ _ si hU Γ T _ _ _ m n hT γ hγ
  obtain ⟨Φ, hΦ⟩ := exists_semilinearPowerMap hT si l
  obtain ⟨σ, hσ⟩ := exists_semilinearPowerMap hT si 1
  have := hU.1
  refine ⟨fun a u hu => ?_, fun k hk => ?_⟩
  · have ha : (a.sum fun g c => c • ((m g : T) - 1)) ∈ AugmentationPower O m 1 := sum_mem fun g _ => Submodule.smul_mem _ _ (gen O m g)
    have h1 : u - 1 ∈ AugmentationPower O m 1 := by simpa using add_mem (succ_le 0 hu) ha
    have h2 := first hU hT hσ hγ h1
    have h3 : (a.sum fun g c => (c - si c) • ((m g : T) - 1)) = (a.sum fun g c => c • ((m g : T) - 1)) - σ (a.sum fun g c => c • ((m g : T) - 1)) := by
      simp only [Finsupp.sum, map_sum, fix hσ, sub_smul, Finset.sum_sub_distrib]
    rw [add_sub_cancel] at h2
    convert add_mem h2 (Submodule.mem_map_of_mem (sub_mem hu (hσ.mem (by omega) hu))) using 1
    rw [h3]
    generalize (a.sum fun g c => c • ((m g : T) - 1)) = y
    simp only [map_sub]; abel
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  refine ⟨fun y hy => ?_, fun c x hx ⟨z, hz⟩ => ?_⟩
  · obtain ⟨x, hx, e⟩ := onto hU hT hΦ hy
    refine ⟨x, hx, sat hT (natCast_ne_zero_of_unramified hU) ?_⟩
    convert add_mem (g_lead hU hT hΦ hγ (by omega) hx) (mem_map.2 e) using 1
    simp only [map_sub, map_smul]; module
  · have h1 : (CommutatorSubmodule O T).mkQ ((l : O) • x - Φ x) - (l : O) ^ (c + 1) • z ∈ (AugmentationPower O m (k + 3)).map (CommutatorSubmodule O T).mkQ := by
      convert sub_mem (Submodule.smul_mem _ (l : O) hz) (g_lead hU hT hΦ hγ (by omega) hx) using 1
      module
    obtain ⟨z, hz', rfl⟩ : z ∈ (AugmentationPower O m (k + 2)).map (CommutatorSubmodule O T).mkQ := sat hT (pow_ne_zero (c + 1) (natCast_ne_zero_of_unramified hU)) (by
      have := sub_mem (Submodule.mem_map_of_mem (sub_mem (Submodule.smul_mem _ (l : O) hx) (hΦ.mem (by omega) hx))) (Submodule.map_mono (succ_le (k + 1)) h1)
      rwa [sub_sub_cancel] at this)
    rw [← map_smul, ← map_sub, mem_map] at h1
    obtain ⟨x', hx', e⟩ := onto hU hT hΦ hz'
    refine ⟨x', hx', inj hU hT hΦ (sub_mem hx (Submodule.smul_mem _ _ hx')) ?_⟩
    convert sub_mem h1 (Submodule.smul_mem _ ((l : O) ^ c) e) using 1
    rw [map_sub, hΦ.smul hT, map_pow, map_natCast]; module
end PadicSections.G
