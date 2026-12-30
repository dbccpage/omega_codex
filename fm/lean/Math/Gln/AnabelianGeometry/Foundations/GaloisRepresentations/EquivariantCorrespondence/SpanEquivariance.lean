import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.DivisionSequences
noncomputable section
open Classical Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Ac OnK PicardTorsionBasis Fx)
set_option maxHeartbeats 800000 in
theorem levelDifferenceSpanStatement_holds (hTM : ArtinSchreierPicard.TM) (hD2 : D2) (hK1 : K1) : LevelDifferenceSpanStatement := by
  intro l _ Ω κ F F' _ _ _ _ _ _ b e ε M M' k τ τ' T T' φ φ' θ N ζ ζ' L s' g hRs hVp hIn
  have hIc := L.ok.2.2.2.1
  have hNl := L.ok.1.2.1
  have hSrM := L.ok.1.2.2.2.1
  refine Exists.elim L.ok.2.2.1.2.2.2.2.2.2 fun m hm => Exists.elim hm fun q hq => ?_
  have hl1 := hq.2.1
  let Z := epsilon fun M0 : Matrix (Fin T.w) (Fin T.w) ℚ_[l] => ∀ v, Pic.push ζ' (T.b v) = T.b (M0 *ᵥ v)
  have hmq : ∀ v, mq T (Pic.push ζ') v = Z *ᵥ v := fun v => Matrix.toLin'_apply _ _
  have hZl := push_matrix_pow_eq_one hTM T ζ' hl1
  have hVp' : Vp T φ θ = LinearMap.range (Matrix.toLin' Z - 1) := hVp
  have hsurj := exists_sub_one_mulVec_eq_of_mem_range Z hZl _ hVp'
  have hkey : ∀ (u : Fin T.w → ℚ_[l]) (z : L.S.Z), L.X.PicardSequenceMapsTo (fun n : ℕ => T.b (((l : ℚ_[l]) ^ n)⁻¹ • u)) z →
      ∃ h : (Z - 1) *ᵥ u ∈ Vp T φ θ, s' z - z = L.io ⟨(Z - 1) *ᵥ u, h⟩ := by
    intro u z hu
    have hd : (Z - 1) *ᵥ u ∈ Vp T φ θ := by
      rw [hVp']; exact ⟨u, by rw [LinearMap.sub_apply, Matrix.toLin'_apply, Module.End.one_apply, Matrix.sub_mulVec, Matrix.one_mulVec]⟩
    refine ⟨hd, ?_⟩
    have h1 := hIn _ z hu
    rw [comp_division_sequence hTM T (Pic.push ζ') u] at h1
    have h2 := In_sub₂ L.X h1 hu
    have h3 := hIc ⟨_, hd⟩
    apply system_representative_unique L.X h2
    convert h3 using 1
    funext n
    simp only [Pi.sub_apply]
    rw [← map_sub, ← smul_sub, hmq, Matrix.sub_mulVec, Matrix.one_mulVec]
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · rw [Submodule.span_le]
    rintro x ⟨z, hz0, rfl⟩
    refine Exists.elim (exists_torsionBasis_of_level_zero hD2 L.X T z hz0) fun u hu => ?_
    refine Exists.elim (hkey u z hu) fun h he => ?_
    exact SetLike.mem_coe.2 (LinearMap.mem_range.2 ⟨⟨(Z - 1) *ᵥ u, h⟩, Eq.symm he⟩)
  · rintro _ ⟨x, rfl⟩
    refine Exists.elim (hsurj x.1 x.2) fun y hy' => Exists.elim (exists_pow_smul_norm_le_one₂ y) fun c hc => ?_
    have hy := hy'.1
    have hyx := hy'.2
    have hl0 : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
    have hcy : ((l : ℚ_[l]) ^ c) • y ∈ Vp T φ θ := (Vp T φ θ).smul_mem _ hy
    have hz0 : L.S.at (L.io ⟨_, hcy⟩) 0 = 0 := by
      refine Exists.elim (hIc ⟨_, hcy⟩ 0) fun h0 e0 => Eq.trans e0 ?_
      have hb : T.b (((l : ℚ_[l]) ^ 0)⁻¹ • ((l : ℚ_[l]) ^ c • y)) = 0 := by
        rw [pow_zero, inv_one, one_smul]; exact (T.ker _).2 hc
      have : (⟨T.b (((l : ℚ_[l]) ^ 0)⁻¹ • ((l : ℚ_[l]) ^ c • y)), h0⟩ : M.SameDiscClasses) = 0 := Subtype.ext hb
      rw [this, map_zero]
    refine Exists.elim (hkey (((l : ℚ_[l]) ^ c) • y) (L.io ⟨_, hcy⟩) (hIc ⟨_, hcy⟩)) fun h he => ?_
    have hx : L.io x = ((l : ℚ_[l]) ^ c)⁻¹ • (s' (L.io ⟨_, hcy⟩) - L.io ⟨_, hcy⟩) := by
      refine Eq.trans ?_ (congrArg (fun w : L.S.Z => ((l : ℚ_[l]) ^ c)⁻¹ • w) (Eq.symm he))
      refine Eq.trans (LinearMap.congr_arg (f := L.io) ?_) (LinearMap.map_smul L.io ((l : ℚ_[l]) ^ c)⁻¹ ⟨_, h⟩)
      apply Subtype.ext
      show x.1 = ((l : ℚ_[l]) ^ c)⁻¹ • ((Z - 1) *ᵥ ((l : ℚ_[l]) ^ c • y))
      rw [Matrix.mulVec_smul, hyx, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hl0), one_smul]
    exact SetLike.mem_coe.1 (Set.mem_of_eq_of_mem hx (SetLike.mem_coe.2 (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hz0, rfl⟩))))
  · intro σ hσ v
    have hσk : IsIsometryFixingField k σ := ⟨hσ.1, fun c hc => hσ.2 c (hNl.1 hc)⟩
    have hK := (hK1 l L.f L.r L.k1 L.rh L.R Ω κ F L.B L.P b e ε L.E L.Y M τ L.S L.X hSrM).1 σ _ _ hσ (hIc v)
    rw [comp_division_sequence hTM T (Pic.push (τ σ)) v.1] at hK
    have hg := (hRs v).2 σ hσk
    apply system_representative_unique L.X hK
    have h5 := hIc (g (some σ) v)
    rw [hg] at h5
    exact h5
end PadicSections.G.LocalCurveModels
