import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.Orthogonality.FormOfElement

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Module Filter Topology ProPGrothendieck.SO.C ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.HyperbolicCurves (lg)
open ProPGrothendieck.SO.F (HasGeneralizedWeight lm)
open Subgroup (zpowers)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p}
structure TowerLevelData₂ (I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]) (U H : Subgroup Y.Q) (t s u : MulAut Y.Q) (L : ℂ_[p]) (k : ℕ) (Rp : Set Y.Q) (G : Subgroup (MulAut Y.Q)) : Prop where
  pa : IsDualityPairingFamily I
  o : IsOpen (U : Set Y.Q)
  HU : H ≤ U
  ad : AdK p G
  tG : t ∈ G
  sG : s ∈ G
  pt : IsFrattiniTrivial p t
  ps : IsFrattiniTrivial p s
  ht : HasMultiplier₂ t 1
  hs : ∃ v, HasMultiplier₂ s v ∧ lm p (zC p v) = (k + 2) * L
  L0 : L ≠ 0
  k0 : k ≠ 0
  bk : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → (lg t)^[k + 1] l = 0 ∧ HasGeneralizedWeight s L ((lg t)^[k] l) ∧ ((∀ y, IsRootDifference (zpowers t) U y → (lg t)^[k] l y = 0) → (lg t)^[k] l = 0) ∧ ((lg t)^[k] l = 0 → ∃ l', IsZeroExtendedHom U l' ∧ lg t l = lg t (lg t l'))
  fr : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → lg t (lg s l) - lg s (lg t l) = L • lg t l ∧ ∀ y, IsRootDifference (zpowers t) U y → lg t l = 0 → lg s l y = L * l y
  hu : HasMultiplier₂ u 1
  cu : Continuous ⇑u⁻¹
  eu : IsOpenInvariant u U
  lu : ∃ Nu, IsUnipotentLogarithm U u Nu
  nu : ∃ n : ℕ, n ≠ 0 ∧ ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → lg u l = (n : ℂ_[p]) • lg t l
  uH : ∀ y ∈ H, u y ∈ H ∧ u⁻¹ y ∈ H
  SubgroupLeWeightZero : H ≤ ImageRootWeightZeroSubgroup t s U
  RH : Rp ⊆ H
  rs : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → lg t l = 0 → (∀ r ∈ Rp, l r = 0) → ∀ z, IsRootDifference (zpowers t) U z → l z = 0
variable {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]} {U H : Subgroup Y.Q} {t s u : MulAut Y.Q} {L : ℂ_[p]} {k : ℕ} {Rp : Set Y.Q} {G : Subgroup (MulAut Y.Q)}
def restrictedBilinForm (W : (Y.Q → ℂ_[p]) →ₗ[ℂ_[p]] (Y.Q → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) (U : Subgroup Y.Q) : laF U →ₗ[ℂ_[p]] laF U →ₗ[ℂ_[p]] ℂ_[p] := W.compl₁₂ (laF U).subtype (laF U).subtype
def formsOfElements (pa : IsDualityPairingFamily I) (o : IsOpen (U : Set Y.Q)) (T : Set Y.Q) : Set (laF U) := {x | ∃ z : U, (z : Y.Q) ∈ T ∧ x = laV pa o z}
variable {W : (Y.Q → ℂ_[p]) →ₗ[ℂ_[p]] (Y.Q → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (sk : ∀ f g, W f g = -W g f) (ev : ∀ l, IsZeroExtendedHom U l → ∀ z, W l (zC p ∘ I U z) = l z)
  (ct : ∀ (f g : ℕ → Y.Q → ℂ_[p]) f' g', (∀ y, Tendsto (f · y) atTop (𝓝 (f' y))) → (∀ y, Tendsto (g · y) atTop (𝓝 (g' y))) → Tendsto (fun j => W (f j) (g j)) atTop (𝓝 (W f' g')))
include ev in
theorem restrictedBilinForm_laV (pa : IsDualityPairingFamily I) (o : IsOpen (U : Set Y.Q)) (x : laF U) (z : U) : restrictedBilinForm W U x (laV pa o z) = x.1 z := ev _ (mem_laF_iff_Ho.1 x.2) z
variable (S : TowerLevelData₂ I U H t s u L k Rp G)
include sk ev ct S in
theorem towerOrthogonality_D : SymplecticSkewOperator (restrictedBilinForm W U) (laE (natural_operator_log S.ad S.tG) S.o) (laE (natural_operator_log S.ad S.sG) S.o) L k (formsOfElements S.pa S.o {z | IsRootDifference (zpowers t) U z}) where
  sk x y := sk _ _
  nd x h := Subtype.ext (funext fun z => by
    by_cases hz : z ∈ U
    · exact (restrictedBilinForm_laV ev S.pa S.o x ⟨z, hz⟩).symm.trans (h _)
    · exact (mem_laF_iff_Ho.1 x.2).2.1 z hz)
  nN x y := eq_neg_of_add_eq_zero_left (bilinForm_log_add_log_eq_zero S.pa S.o ev ct S.ad S.tG S.pt S.ht (mem_laF_iff_Ho.1 x.2) (mem_laF_iff_Ho.1 y.2))
  nB x y := by
    obtain ⟨v, hv, e⟩ := S.hs
    rw [← e]
    exact form_lg_add_form_lg_eq_lm_mul S.pa S.o ev ct S.ad S.sG S.ps hv (mem_laF_iff_Ho.1 x.2) (mem_laF_iff_Ho.1 y.2)
  L0 := S.L0
  k0 := S.k0
  h1 := LinearMap.ext fun l => Subtype.ext ((laE_pow_apply_coe _ _ _ l).trans (S.bk _ (mem_laF_iff_Ho.1 l.2)).1)
  h2 l := by
    obtain ⟨m, h⟩ := (S.bk _ (mem_laF_iff_Ho.1 l.2)).2.1
    exact ⟨m, Subtype.ext (by rw [laE_sub_smul_pow_apply_coe, laE_pow_apply_coe]; exact h)⟩
  h3 l h := Subtype.ext (by
    rw [laE_pow_apply_coe]
    exact (S.bk _ (mem_laF_iff_Ho.1 l.2)).2.2.1 fun y hy => by
      have := h _ ⟨⟨y, mem_of_Rd hy⟩, hy, rfl⟩
      rwa [restrictedBilinForm_laV ev, laE_pow_apply_coe] at this)
  h4 l h := by
    obtain ⟨l', hl', e⟩ := (S.bk _ (mem_laF_iff_Ho.1 l.2)).2.2.2 (by rw [← laE_pow_apply_coe (natural_operator_log S.ad S.tG) S.o]; exact congrArg Subtype.val h)
    exact ⟨⟨l', mem_laF_iff_Ho.2 hl'⟩, Subtype.ext e⟩
  h5 x := Subtype.ext (S.fr _ (mem_laF_iff_Ho.1 x.2)).1
  h6 l h r hr := by
    obtain ⟨z, hz, rfl⟩ := hr
    rw [restrictedBilinForm_laV ev, restrictedBilinForm_laV ev]
    exact (S.fr _ (mem_laF_iff_Ho.1 l.2)).2 z hz (congrArg Subtype.val h)
include S in
theorem eq_zero_of_mem_range_pow_of_orbitDifferences {f x : laF U} (e : f = ((formPullback₂ S.cu S.eu.inv - 1) ^ k) x) (h : ∀ r ∈ Rp, f.1 r = 0) : f = 0 := by
  obtain ⟨Nu, Lu⟩ := S.lu
  obtain ⟨n, n0, hn⟩ := S.nu
  obtain ⟨⟨g, eg⟩, -, -⟩ := unipotent_logarithm_comparison (natural_operator_log S.ad S.tG) S.o S.hu.1 S.cu S.eu Lu n0 hn k
  rw [eg, End.mul_apply] at e
  have b := S.bk _ (mem_laF_iff_Ho.1 (g x).2)
  have e' : f.1 = (lg t)^[k] (g x).1 := by rw [e, laE_pow_apply_coe]
  refine Subtype.ext (e'.trans (b.2.2.1 fun y hy => ?_))
  rw [← e']
  exact S.rs _ (mem_laF_iff_Ho.1 f.2) (by rw [e']; exact (Function.iterate_succ_apply' (lg t) k _).symm.trans b.1) h y hy
end ProPGrothendieck.SO.A.B
