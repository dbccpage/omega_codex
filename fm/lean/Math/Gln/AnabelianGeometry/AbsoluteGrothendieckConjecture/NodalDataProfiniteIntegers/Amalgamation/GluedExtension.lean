import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Amalgamation.FundamentalGroupAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.GluedExtension.FundamentalGroupAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.GluedExtension.ExtensionFromAction

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups.VertexGaloisAction Filter Topology
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Cmp Over IsEdgeExtension am_cont am_tube am_cmp_map am_over_map am_H am_K am_φ am_s am_b am_d edgeTargetConjugator edgeOriginConjugator am_cmp am_over_mul am_over_ker am_ext am_desc)
noncomputable section

variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {k n : ℕ} {S : NodalGraphShape k n}
  {B : Fin (S.r + 1) → Type} [∀ v : Fin (S.r + 1), Group (B v)] {pr : ∀ v : Fin (S.r + 1), B v →* Γ}
  {y : ∀ v : Fin (S.r + 1), S.Fa v → (pr v).ker} {Q : ∀ e : Fin k, Subgroup (B (S.vt e) × B (S.vo e))}
  {F : Type} [Group F] {i : ∀ v : Fin (S.r + 1), (pr v).ker →* F} {t : Fin k → F}
variable {H : Type} [Group H] (A : am_H pr Q H)
variable [∀ v : Fin (S.r + 1), TopologicalSpace (B v)]
  [∀ v : Fin (S.r + 1), IsTopologicalGroup (B v)] [∀ v : Fin (S.r + 1), CompactSpace (B v)]
  [∀ v : Fin (S.r + 1), T2Space (B v)]
  [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
variable [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]

theorem exists_glued_extension (hpr : ∀ v, Continuous (pr v) ∧ Function.Surjective (pr v)) (hU : IsProfiniteFundamentalGroup y i t)
    (hV : ProfiniteUniversalProperty y i t) (hK : am_K Q i t) (hy : ∀ e, ((y _ (S.ft e) : B _), (y _ (S.fo e) : B _)⁻¹) ∈ Q e)
    (hQ : ∀ e, ∀ η ∈ Q e, pr _ η.1 = pr _ η.2)
    (hβ : ∀ v, Continuous (A.β v)) (hη : ∀ e, Continuous (A.η e)) (hs : ∀ v, Function.Surjective (A.β v)) :
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* Γ) (i' : ∀ v : Fin (S.r + 1), (pr v).ker →* π.ker)
      (t' : Fin k → π.ker) (J : ∀ v : Fin (S.r + 1), B v →* E), Glued pr y Q π i' t' J := by
  obtain ⟨ρ, q, c1, c2, q0, ho, hq, k1, k2⟩ := exists_action_on_fundamental_group A (fun v => (hpr v).1) hU hV hK hy hβ hη
  have hσe : (A.σ : H → Γ) = pr 0 ∘ A.β 0 := funext fun h => (A.hβ 0 h).symm
  have hσ : Continuous A.σ := hσe ▸ (hpr 0).1.comp (hβ 0)
  have hσs : Function.Surjective A.σ := hσe ▸ (hpr 0).2.comp (hs 0)
  have o1 : ∀ h v d, ρ h (i v d) = q h v * i v (MulAut.conjNormal (A.β v h) d) * (q h v)⁻¹ := fun h => (ho h).1
  have o2 : ∀ h e, ρ h (t e) = q h _ * am_s A i t h e * (q h _)⁻¹ := fun h => (ho h).2
  obtain ⟨E, _, _, _, _, _, _, π, j, l, a1, a2, a3, a4, a5, a6, a7, a8⟩ :=
    am_ext ρ A.σ ((i 0).comp (am_b A 0)) c1 hσ hσs
      ((hU.1 0).comp (((hβ 0).comp continuous_subtype_val).subtype_mk _)) k1 fun g h => by
        rw [MonoidHom.comp_apply, MonoidHom.comp_apply, o1, q0, one_mul, inv_one, mul_one]
        exact congrArg (i 0) (Subtype.ext ((map_mul _ _ _).trans (congrArg₂ _ (map_mul (A.β 0) _ _) (map_inv (A.β 0) _))))
  let w : F →* E := π.ker.subtype.comp j
  have hw : Continuous w := continuous_subtype_val.comp a3
  have b8 : ∀ h f, l h * w f = w (ρ h f) * l h := a8
  let u : Fin (S.r + 1) → H →* E := fun v => MonoidHom.mk' (fun h => w (q h v)⁻¹ * l h) fun g h => by
    rw [hq, mul_assoc, ← mul_assoc (l g), b8, map_mul l, mul_inv_rev, map_mul, map_inv (ρ g)]
    group
  have hu : ∀ v h, u v h = w (q h v)⁻¹ * l h := fun _ _ => rfl
  have hu0 : ∀ v (h : A.σ.ker), u v h = w (i v (am_b A v h)) := fun v h => by
    have : l h = w (i 0 (am_b A 0 h)) := a7 h
    rw [hu, k2, this, ← map_mul]
    congr 1
    group
  have hJ := fun v => am_desc (A.β v) (hβ v) (hs v) (u v) ((hw.comp (c2 v).inv).mul a5) fun h hh => by
    have h0 : h ∈ A.σ.ker := by rw [MonoidHom.mem_ker, ← A.hβ v, hh, map_one]
    rw [hu0 v ⟨h, h0⟩, show am_b A v ⟨h, h0⟩ = 1 from Subtype.ext hh, map_one, map_one]
  choose J J1 J2 using hJ
  have J3 : ∀ v (d : (pr v).ker), J v d = w (i v d) := fun v d => by
    obtain ⟨h, hh⟩ := hs v d
    have h0 : h ∈ A.σ.ker := by rw [MonoidHom.mem_ker, ← A.hβ v, hh]; exact d.2
    rw [← hh, J2, hu0 v ⟨h, h0⟩, show am_b A v ⟨h, h0⟩ = d from Subtype.ext hh]
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, π,
    fun v => j.comp (i v), fun e => j (t e), J, a1, a2, isProfiniteFundamentalGroup_comp_bijective j a3 a4 hU,
    fun v => ⟨J1 v, fun γ => ?_, J3 v⟩, fun e η hη' => ?_⟩
  · obtain ⟨h, rfl⟩ := hs v γ
    have : π (w (q h v)⁻¹) = 1 := (j _).2
    rw [J2, hu, map_mul, this, one_mul, a6, A.hβ]
  · obtain ⟨h, hh⟩ := hσs (pr _ η.1)
    let d1 := am_d _ η.1 (A.η e h).1 (hh.symm.trans (A.h1 e h).symm)
    let d2 := am_d _ η.2 (A.η e h).2 ((hQ e η hη').symm.trans (hh.symm.trans (A.h2 e h).symm))
    have e3 := hK e d1 d2 ((Q e).mul_mem hη' ((Q e).inv_mem (A.hQ e h)))
    have e1 : η.1 = ((d1 * (edgeTargetConjugator A h e)⁻¹ : (pr _).ker) : B _) * A.β _ h := by
      simp [d1, edgeTargetConjugator, am_d, mul_assoc]
    have e2 : η.2 = ((d2 * (edgeOriginConjugator A h e)⁻¹ : (pr _).ker) : B _) * A.β _ h := by
      simp [d2, edgeOriginConjugator, am_d, mul_assoc]
    have e4 : l h = w (ρ h (t e)) * l h * (w (t e))⁻¹ := by rw [← b8, mul_inv_cancel_right]
    change w (t e) * _ * (w (t e))⁻¹ = _
    rw [e1, e2, map_mul, map_mul, J2, J2, J3, J3, hu, hu, map_mul (i _), map_mul (i _), ← e3]
    conv_rhs => rw [e4, o2, am_s]
    simp only [map_mul, map_inv]
    group

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
