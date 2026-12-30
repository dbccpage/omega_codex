import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Places.GaloisInertia
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.Combined
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.MarkedLineExtension

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles

theorem exists_extension_cyclotomic_action_on_cusps (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (sp : IsSubPadic p K)
    {n : ℕ} (hn : 3 ≤ n) {P : Type} [Group P] [TopologicalSpace P] [Pf P] (S : ProPSurfaceGroup p 0 n P) :
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : Pf E) (j : P →ₜ* E) (π : E →ₜ* (Ω ≃ₐ[K] Ω)),
      Function.Injective j ∧ Function.Surjective π ∧ (∀ e, π e = 1 ↔ ∃ q, j q = e) ∧
      ∀ e i, ∃ q, e * j (S.c i (ofAdd 1)) * e⁻¹ = j (q * S.c i (ofAdd (cy p K Ω (π e) : ℤ_[p])) * q⁻¹) := by
  have := isProfiniteGroup_galoisGroup K Ω
  let x : Fin n → P := fun i => S.c i (ofAdd 1)
  have hx : ProPGrothendieck.IsProPPuncturedSphereGroup p x := by
    refine ⟨hn, by simpa [rel] using S.one, fun D _ _ hD ξ r => (existsUnique_congr fun t => and_congr_right' ⟨fun u => funext u.2.2, fun u =>
      ⟨fun i => i.elim0, fun i => i.elim0, congrFun u⟩⟩).1 (S.univ D hD Fin.elim0 Fin.elim0 ξ (by simpa [rel] using r))⟩
  obtain ⟨ζ, ⟨T⟩⟩ := MarkedLine.ty_holds₂ p P n x hx S.pro K Ω sp (fun i => ((i : ℕ) : K)) (fun i j h => Fin.ext (Nat.cast_injective h))
  obtain ⟨A, hA⟩ := MarkedLine.markedLineOuterActionExists_holds p P n x hx S.pro K Ω ζ _ T
  obtain ⟨E, _, _, _, _, _, j, π, j1, j2, p1, p2, hk, hT⟩ := MarkedLine.exists_group_extension_of_markedLine_action T
  have hz := (MarkedLine.markedLine_G1 p P n x hx S.pro).1
  have td : TotallyDisconnectedSpace E := by
    rw [totallyDisconnectedSpace_iff_connectedComponent_one]
    have h1 : connectedComponent (1 : E) ⊆ Set.range j := fun e he => by
      have := p1.image_connectedComponent_subset 1 ⟨e, he, rfl⟩
      rw [connectedComponent_eq_singleton, map_one] at this
      exact hk.le this
    have h2 : IsTotallyDisconnected (Set.range j) := (j1.isClosedEmbedding j2).isEmbedding.isTotallyDisconnected_range.2 inferInstance
    exact (h2 _ h1 isPreconnected_connectedComponent).eq_singleton_of_mem mem_connectedComponent
  have hcj : ∀ e q, ∃ r, j r = e * j q * e⁻¹ := fun e q => hk.le (π.normal_ker.conj_mem _ (hk.ge ⟨q, rfl⟩) e)
  refine ⟨E, _, _, {}, ⟨j, j1⟩, ⟨π, p1⟩, j2, p2, fun e => ⟨fun h => hk.le h, fun h => hk.ge h⟩, fun e i => ?_⟩
  choose d hd using hcj e
  obtain ⟨e', h1, h2⟩ := (hA _ _).1 ((hT (π e) d).1 ⟨e, rfl, hd⟩)
  obtain ⟨-, u, hu⟩ := A.st e'
  have h3 := (hz (x i) _).unique (hu i) ⟨(S.c i).toMonoidHom, (S.c i).continuous_toFun, rfl, rfl⟩
  rw [h1, h2] at h3
  refine ⟨u i, ?_⟩
  change e * j (x i) * e⁻¹ = j (u i * (S.c i).toMonoidHom (ofAdd (ck p (π e))) * (u i)⁻¹)
  rw [← h3, ← hd]
  congr 1
  group
end ProPGrothendieck.CuspidalExtension
