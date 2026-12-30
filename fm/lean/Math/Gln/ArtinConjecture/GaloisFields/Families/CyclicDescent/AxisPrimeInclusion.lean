import Gln.ArtinConjecture.GaloisFields.Families.CyclicDescent.PowerInIdeal
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.rk_l5
open ArtinGalois.ReciprocityTheoremAssembly

variable [ArtinGalois.Fam.CanP]

def PLe : Prop := ∀ (B : ArtinGalois.Fam.Base) (Δ : FamilySystemData B) (D₀ : ArtinGalois.Fam.Datum B) (𝓦 : FamilySystem B.p) (hW : IsPadicFamilySystem Δ D₀ 𝓦) i k,
  (𝓦.ax i k).P ≤ (hW.a i k).PP.comap (hW.l₀ i k).eT.toRingHom

theorem ple : PLe := by
  intro B Δ D₀ 𝓦 hW i k x hx
  obtain ⟨hd, eI, -, hax, -⟩ := hW.ax i k
  rw [Ideal.mem_comap]
  show (hW.a i k).α ((hW.l₀ i k).eT x) ∈ (Ideal.span {(B.p : ArtinGalois.Fam.F0.AxisIwasawaAlgebra (hW.A i) (hW.c k))}).radical
  rw [← hax]
  have hred : MvPowerSeries.map (residue (𝓦.cf k).O) ((𝓦.ax i k).ax x) = 0 := by
    have := hx
    rw [AxOn.P, RingHom.mem_ker, AxOn.red, RingHom.comp_apply] at this
    exact this
  have hp0 : ((B.p : ℕ) : (𝓦.cf k).O) ≠ 0 := by exact_mod_cast (Fact.out : B.p.Prime).ne_zero
  obtain ⟨N, hN⟩ := pow_mem_span _ hred _ hp0
  refine ⟨N, ?_⟩
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp hN
  rw [← map_pow, ← hg, map_mul, map_natCast MvPowerSeries.C, map_natCast]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

set_option maxHeartbeats 800000 in
theorem et (hJ : CycJoin) (hPP : PLe) : EtaleHypothesis := by
  unfold EtaleHypothesis AllR
  intro hF hS hE hC hB B Δ hR D₀ 𝓦 hW henl i' i h n C τ hP k Q _ hQ hQP
  have hExt : Ext (𝓦.D i) (𝓦.D i') := hE B Δ (hW.D i) (hW.D i') (hW.A i) (hW.A i') (𝓦.D i) (𝓦.D i')
    (hW.gr i) (hW.gr i') (hW.L h).hF (hW.fits i) (hW.fits i')
  obtain ⟨Y, hYL, -, hYs⟩ := hJ hF B Δ (hW.D i) (hW.D i') (hW.A i) (hW.A i') (hW.L h) (𝓦.D i) (𝓦.D i') n C τ
    (hW.gr i) (hW.gr i') (hW.fits i) (hW.fits i') hExt (hW.nn i i' (hW.L h)) hP.1 hP.2.1 hP.2.2.2
  set l' := hW.l₀ i' k
  set l := hW.l₀ i k
  set t0 : (hW.𝓕 i' k).TT →+* (hW.𝓕 i k).TT :=
    ((l.eT.toRingHom.comp (𝓦.bc h k).b).comp l'.eT.symm.toRingHom) with ht0
  have hBC : ArtinGalois.Fam.IsFamilyBaseChangeMap (hW.𝓕 i' k) (hW.𝓕 i k) Y.L t0 := by rw [hYL]; exact hW.bc h k
  set Q' : Ideal (hW.𝓕 i' k).TT := Q.comap l'.eT.symm.toRingHom with hQ'
  have hdiag : ∀ s₀, 𝓦.sm h k s₀ = 0 ↔ (hW.L h).sm (hW.c k) (hW.e i' k s₀) = 0 := by
    intro s₀
    rw [← hW.sm h k s₀]
    constructor
    · intro hs; rw [hs, map_zero]
    · intro hs; exact (hW.e i k).injective (by rw [hs, map_zero])
  have hmem : ∀ s₀, algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra (hW.D i') (hW.c k)) (hW.𝓕 i' k).TT (hW.e i' k s₀) =
      l'.eT (algebraMap _ _ s₀) := fun s₀ => (l'.alg s₀).symm
  have hle : (Y.diag (hW.c k)).map (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra (hW.D i') (hW.c k)) (hW.𝓕 i' k).TT) ≤ Q' := by
    rw [Ideal.map_le_iff_le_comap]
    intro s hs
    obtain ⟨s₀, rfl⟩ := (hW.e i' k).surjective s
    have hs' : (hW.L h).sm (hW.c k) (hW.e i' k s₀) = 0 := by
      have := hs; rw [ArtinGalois.Fam.Cyc.diag, RingHom.mem_ker, hYL] at this; exact this
    have h0 : s₀ ∈ Q.comap (algebraMap _ _) := by rw [hQ, RingHom.mem_ker]; exact (hdiag s₀).2 hs'
    rw [Ideal.mem_comap, hmem, hQ', Ideal.mem_comap]
    simpa using h0
  have hCp : Y.IsBaseChangedComponent (hW.𝓕 i' k) Q' := by
    refine ⟨⟨inferInstance, hle⟩, ?_⟩
    rintro q ⟨hq, hIq⟩ hqQ
    let q₀ := q.comap l'.eT.toRingHom
    have hq₀Q : q₀ ≤ Q := by
      intro x hx
      have := hqQ hx
      rw [hQ', Ideal.mem_comap] at this
      simpa using this
    have hcq : q₀.comap (algebraMap (WeightAlgebra (𝓦.cf k) (𝓦.m i')) _) = Q.comap (algebraMap _ _) := by
      refine le_antisymm (Ideal.comap_mono hq₀Q) ?_
      intro s₀ hs₀
      rw [hQ, RingHom.mem_ker] at hs₀
      have hd : hW.e i' k s₀ ∈ Y.diag (hW.c k) := by
        rw [ArtinGalois.Fam.Cyc.diag, RingHom.mem_ker, hYL]; exact (hdiag s₀).1 hs₀
      have := hIq (Ideal.mem_map_of_mem _ hd)
      rw [hmem] at this
      exact this
    have heq := eq_of_comap (𝓦.Y i' k) q₀ Q hq₀Q hcq
    intro x hx
    have hx' : l'.eT.symm x ∈ q₀ := by rw [heq]; exact hx
    have hx'' : l'.eT.toRingHom (l'.eT.symm x) ∈ q := hx'
    simpa using hx''
  have hPle : Q' ≤ (hW.a i k).PP.comap t0 := by
    intro x hx
    have h1 : l'.eT.symm x ∈ Q := hx
    have h2 := hPP B Δ D₀ 𝓦 hW i k (hQP h1)
    exact h2
  have hmain := hF.fixedComponentFirstClause B (hW.D i) (hW.D i') (hW.c k) (hW.A i) (hW.A i') (B.p ^ n) Y (hW.𝔊 i k) (hW.φ i)
    (hW.𝓕 i k) (hW.a i k) (hW.𝔊 i' k) (hW.φ i') (hW.𝓕 i' k) t0 (hW.seed i (hW.c k) (hW.big k))
    (hW.seed i' (hW.c k) (hW.big k)) ⟨_, (hW.gr i').2.2⟩ hBC hYs Q' hCp hPle
  exact etale_tr (hW.e i' k) l'.eT l'.alg Q hmain.2

end ArtinGaloisProofs.rk_l5
