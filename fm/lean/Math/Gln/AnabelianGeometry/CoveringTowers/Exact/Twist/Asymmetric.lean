import Gln.AnabelianGeometry.CoveringTowers.Exact.Statement
import Gln.AnabelianGeometry.CoveringTowers.Lefschetz.Homology
import Gln.AnabelianGeometry.CoveringTowers.Profinite.Level

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Extension.Surjection

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}

theorem isAsymmetric_iff_of_ker_le {Δ Δ' : Type} [Group Δ] [TopologicalSpace Δ] [Group Δ']
    [TopologicalSpace Δ'] {X : Extension Δ G} {Y : Extension Δ' G} (f : Y.Surjection X)
    (hf : f.hom.toMonoidHom.ker ≤ derived Y.kernel 2) : Y.IsAsymmetric ρ ↔ X.IsAsymmetric ρ := by
  have hderived (N : Subgroup X.group) :
      derived X.kernel 1 ≤ N ↔ derived Y.kernel 1 ≤ N.comap f.hom.toMonoidHom := by
    rw [← f.map_derived_kernel, Subgroup.map_le_iff_le_comap]
  have hindex (N : Subgroup X.group) :
      (N.comap f.hom.toMonoidHom).relIndex Y.kernel = N.relIndex X.kernel := by
    rw [Subgroup.relIndex_comap, f.map_kernel]
  have htrace (N : Subgroup X.group) [N.Normal] (hN : IsOpenIn N X.kernel)
      (hd : derived X.kernel 1 ≤ N) (e : Y.group) :
      homologyTrace p (N.comap f.hom.toMonoidHom) e = homologyTrace p N (f.hom e) :=
    homologyTrace_comap f.hom f.surjective (hN.isClosed X.isClosed_kernel)
      (hf.trans (derived_mono ((hderived N).1 hd) 1)) e
  have hmap : (derived (ρ.hom.comp Y.proj).toMonoidHom.ker 1).map f.hom.toMonoidHom =
      derived (ρ.hom.comp X.proj).toMonoidHom.ker 1 := by
    have : (ρ.hom.comp Y.proj).toMonoidHom.ker =
        (ρ.hom.comp X.proj).toMonoidHom.ker.comap f.hom.toMonoidHom := by
      ext y
      change ρ.hom (Y.proj y) = 1 ↔ ρ.hom (X.proj (f.hom y)) = 1
      rw [f.proj_hom]
    rw [map_derived, this, Subgroup.map_comap_eq_self_of_surjective f.surjective]
  refine forall₂_congr fun m _ => ⟨?_, ?_⟩
  · rintro ⟨M, j, hn, hM, hd, hj, x, hx, n, hn', h⟩
    obtain ⟨N, _, hN, rfl⟩ : ∃ N : Subgroup X.group, N.Normal ∧ IsOpenIn N X.kernel ∧
        N.comap f.hom.toMonoidHom = M :=
      ⟨_, hn.map _ f.surjective, f.isOpenIn_map hM, Subgroup.comap_map_eq_self
        (hf.trans ((derived_antitone Y.isClosed_kernel one_le_two).trans hd))⟩
    rw [← hderived] at hd
    rw [hindex] at hj h
    refine ⟨N, j, ‹_›, hN, hd, hj, f.hom x, f.apply_mem_kernel.2 hx, f.hom n,
      hmap.le ⟨n, hn', rfl⟩, ?_⟩
    simpa only [htrace N hN hd, map_mul, map_pow] using h
  · rintro ⟨N, j, _, hN, hd, hj, x, hx, n, hn', h⟩
    obtain ⟨x, rfl⟩ := f.surjective x
    obtain ⟨n, hn, rfl⟩ := hmap.ge hn'
    refine ⟨N.comap f.hom.toMonoidHom, j, inferInstance, f.isOpenIn_comap hN, (hderived N).1 hd,
      by rwa [hindex], x, f.apply_mem_kernel.1 hx, n, hn, ?_⟩
    simp only [hindex, htrace N hN hd, map_mul, map_pow]
    exact h

theorem isAsymmetric_iff {Φ : Extension (SurfaceGroup p g) G} {X : Level p g k G} (f : Φ.Surjection X)
    (hk : 2 ≤ k) : Φ.IsAsymmetric ρ ↔ X.IsAsymmetric ρ :=
  f.isAsymmetric_iff_of_ker_le
    (f.ker_eq_derived_of_surface.le.trans (derived_antitone Φ.isClosed_kernel hk))

end MainClauses.AnabelianReciprocity.Tower.Extension.Surjection
