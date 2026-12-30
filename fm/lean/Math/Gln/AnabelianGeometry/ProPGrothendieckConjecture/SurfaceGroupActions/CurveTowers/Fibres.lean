import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Levels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.GeometricQuotientTowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Embedding

noncomputable section
namespace ProPGrothendieck.TowerLevels₃
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck.L0 (Qb)
theorem exists_tower_placeStabilizers_eq (f0 : F0) {p : ℕ} [Fact p.Prime] {P : Set ℕ} {Q k κ : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] [Field k] [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ]
    {𝓘 : Set (Set Q)} {R : (κ ≃ₐ[k] κ) → _} (hp : p ≠ 2) (hP : p ∈ P) (ι : Nonempty (κ →+* Qb p)) (h : SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p P 𝓘 R) : (CompactSpace Q ∧ TotallyDisconnectedSpace Q) ∧
    ∃ (k₀ : Type) (_ : Field k₀) (_ : CharZero k₀) (_ : IsAlgClosed k₀) (T : BranchedGaloisCover k₀ Q), Nonempty (k₀ →+* Qb p) ∧ TowerHasGroupType p P T ∧ 𝓘 = PlaceStabilizers k₀ T.af := by
  obtain ⟨Ω, _, _, _, M, C, θ, h, m, -⟩ := h
  have : CharZero k := (algebraMap k κ).charZero
  have : CharZero (algebraicClosure k Ω) := charZero_of_injective_algebraMap (algebraMap k _).injective
  have : IsAlgClosed (algebraicClosure k Ω) := IsAlgClosure.isAlgClosed k
  have i : Nonempty (algebraicClosure k Ω →+* Qb p) := ⟨ι.some.comp (IsAlgClosed.lift (R := k) (M := κ) (S := algebraicClosure k Ω)).toRingHom⟩
  obtain ⟨a, ⟨T, e, r⟩, -⟩ := ProSigmaSurfaceGroups.res_main k Ω M C m.1 P Q h m.2.1 m.2.2.1 m.2.2.2.1.ge
  exact ⟨⟨a.1, a.2.1⟩, _, _, _, _, T, i, (f0 p P k Ω Q M C h hp hP i m.1 m.2.1 m.2.2.1 m.2.2.2.1.ge T e r).1 𝓘 m⟩
theorem km_of_f0_la_bi_fn : F0 → LA → LevelsBind → TowerFixedField₂ → LevelsCore := by
  intro f0 la bi fn p _ k Q _ _ _ _ _ _ _ _ _ hp hk F E _ _ _ _ _ _ _ _ j π κ sp ex P 𝓘 K κ₀ _ _ _ _ _ I A hP sK law ce kp fi sj
  have L := la p k Q hp hk F E j π κ sp ex P 𝓘 K κ₀ I A hP sK law ce kp fi
  obtain ⟨k₀, -, h⟩ := fi
  have : IsAlgClosed κ₀ := IsAlgClosure.isAlgClosed K
  obtain ⟨-, k₁, _, _, _, T₀, i, ty, rfl⟩ := exists_tower_placeStabilizers_eq f0 hp hP (emb p κ₀ K sK).1 h
  obtain ⟨T, Φ, a, b, c, d⟩ := bi p k Q hp hk F E j π κ sp ex P k₁ T₀ i ty kp L
  exact b ▸ fn p k Q hp hk F E j π κ sp ex sj P T Φ a c d
theorem fm_of_f0_b1_km : F0 → B1 → LevelsCore → SurfaceActionLimitTower.HyperbolicOneFibreCriterion := by
  intro f0 b1 km p _ P K Ω Q E _ _ _ _ _ _ F D _ _ _ _ _ _ _ _ 𝓘 j π V k hp hP cv cj ij cπ sπ hk ur kp hV fk cm
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : T2Space Q := .of_injective_continuous ij cj
  have := cv.2.2.2.1
  have sK : IsSubPadic p K := ⟨K, _, _, IntermediateField.fg_of_noetherian ⊤, ⟨RingHom.id K⟩⟩
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  obtain ⟨⟨_, _⟩, -⟩ := exists_tower_placeStabilizers_eq f0 hp hP (emb p _ K sK).1 cm
  obtain ⟨sF, law⟩ := b1 p K Ω F D V cv hV
  have : j.range.Normal := hk ▸ inferInstance
  let φ := MonoidHom.ofInjective ij
  let κ : E →* MulAut Q := (MulAut.congr φ.symm).toMonoidHom.comp MulAut.conjNormal
  have hκ : ∀ e q, j (κ e q) = e * j q * e⁻¹ := fun e q => congrArg Subtype.val (φ.apply_symm_apply (MulAut.conjNormal e (φ q)))
  refine km p Ω Q hp (emb p Ω F sF).1 F E j π κ sF ⟨cj, ij, cπ, by rw [MonoidHom.range_eq_top.2 sπ]; exact isOpen_univ, hk, hκ⟩ P 𝓘 K _ _ _ hP sK law ?_ (fun e x hx => ?_) ⟨k, fk, ?_⟩ sπ
  · rintro s ⟨U, a, b⟩ -
    obtain ⟨e, c, d⟩ := ur U a s b
    exact ⟨e, c, MulEquiv.ext fun q => ij (by rw [hκ, d, mul_inv_cancel_right]; rfl)⟩
  · obtain ⟨y, a, b⟩ := kp e x hx
    exact ij (b.trans (hκ e x).symm) ▸ a
  · obtain ⟨Ω', _, _, _, M, C, θ, h, m, r⟩ := cm
    exact ⟨Ω', _, _, inferInstance, M, C, θ, h, m, fun s σ c a ⟨e, b, d⟩ => r s σ c a ⟨e, b.1, b.2, d ▸ hκ e⟩⟩
end ProPGrothendieck.TowerLevels₃
