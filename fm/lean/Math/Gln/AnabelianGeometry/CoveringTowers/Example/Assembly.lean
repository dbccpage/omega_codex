import Gln.AnabelianGeometry.CoveringTowers.Example.LineSteps
import Gln.AnabelianGeometry.CoveringTowers.Example.Representation
import Gln.AnabelianGeometry.CoveringTowers.Example.Statement
import Gln.AnabelianGeometry.CoveringTowers.Forms.Layers.Quotient
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.CuspForms

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Example

open Function Tower.Profinite Tower.Forms.Layers

variable {K : Type} [Field K] [NumberField K] {p g n : ℕ} [Fact p.Prime]

variable (K) in
theorem exists_hasVanishingCycles (monodromy : MonodromyStep) (cover : HyperellipticStep)
    (formula : PicardLefschetzStep) (hp : p ≠ 2) (hg : 1 ≤ g) :
    ∃ (Y : AnabelianReciprocityLaw.Extension K) (M : Y.Model K), M.C.cusps = ∅ ∧ HasVanishingCycles p (2 * g) Y.Δ := by
  obtain ⟨U, hU, formula⟩ := formula p g hp hg
  obtain ⟨S, μ, hS, hμ, monodromy⟩ := monodromy K (2 * g) (by omega) U hU
  obtain ⟨Y, M, N, q, hM, hq, acts⟩ := cover K g S μ hg hS hμ
  obtain ⟨h, H, formula⟩ := formula Y.Δ N q hq
  refine ⟨Y, M, hM, h, H, fun i => ?_⟩
  obtain ⟨P, hP, a, ha, formula⟩ := formula i
  obtain ⟨σ, e, β, hβ, near⟩ := monodromy P hP
  obtain ⟨y, hy⟩ := acts σ e β hβ
  refine ⟨y, a, ha, hq.surjective.forall.2 fun x => ?_⟩
  obtain ⟨x', hx, formula⟩ := formula β near x
  rwa [← hy x x' hx]

theorem HasVanishingCycles.exists_quotient {Y : AnabelianReciprocityLaw.Extension K} (H : HasVanishingCycles p n Y.Δ)
    (type : Y.HasType g 0) : ∃ Φ : GaloisAction K p g, Φ.IsQuotient Y ∧ HasVanishingCycles p n Φ.kernel := by
  obtain ⟨h, H, cycles⟩ := H
  obtain ⟨Φ, f, hf, hπ, hker⟩ := Forms.Layers.exists_quotient p type
  obtain ⟨d, hd, hdf⟩ := exists_kernel_surjection (π := Y.proj) (π' := Φ.proj.toMonoidHom) f hf hπ
  have residual : proPResidual p Y.Δ ≤ h.toMonoidHom.ker.map Y.Δ.subtype :=
    proPResidual_le ((isClosed_singleton.preimage h.continuous).isCompact.image continuous_subtype_val).isClosed
      fun x hx => ⟨1, ⟨x, hx⟩ ^ p ^ 1, (h.map_pow _ _).trans (Multiplicative.ext (funext fun _ => by simp)), rfl⟩
  have hle : d.toMonoidHom.ker ≤ h.toMonoidHom.ker := fun x hx =>
    (Subgroup.mem_map_iff_mem Y.Δ.subtype_injective).1 <|
      residual (hker.le ((hdf x).symm.trans (congrArg Subtype.val hx)))
  refine ⟨Φ, ⟨f, hf, hπ⟩, descend d hd h hle, ⟨H.surjective.forall.2 fun x => ⟨d x, descend_apply ..⟩,
    fun u => hd.forall.2 fun x hx => H.universal (u.comp d) x (by rwa [descend_apply] at hx)⟩, fun i => ?_⟩
  obtain ⟨e, a, ha, he⟩ := cycles i
  refine ⟨f e, a, ha, hd.forall.2 fun x => ?_⟩
  have : MulAut.conjNormal (f e) (d x) = d (MulAut.conjNormal e x) := Subtype.ext <| by
    rw [hdf, MulAut.conjNormal_apply, MulAut.conjNormal_apply, hdf, map_mul, map_mul, map_inv]
  rw [this, descend_apply, descend_apply, he]

theorem fullCurveTheorem_of (monodromy : MonodromyStep) (cover : HyperellipticStep)
    (formula : PicardLefschetzStep) (full : FullImageStep)
    (riemann : ∀ (K : Type) [Field K] [NumberField K] (Y : AnabelianReciprocityLaw.Extension K) (M : Y.Model K),
      M.C.cusps = ∅ → Y.IsCurve ∧ ∃ g, Y.HasType g 0) : FullCurveTheorem := fun K _ _ p g _ hg hp => by
  obtain ⟨Y, M, hM, H⟩ := exists_hasVanishingCycles K (p := p) (g := g) monodromy cover formula
    (by omega) (by omega)
  obtain ⟨curve, g', type⟩ := riemann K Y M hM
  obtain ⟨Φ, hΦ, H⟩ := H.exists_quotient type
  obtain rfl : g = g' := by have := H.eq_two_mul; omega
  obtain ⟨ρ, hρ⟩ := H.exists_liesOver full hg hp
  exact ⟨Y, Φ, ρ, type, curve, hΦ, hρ⟩

theorem towerExistenceTheorem_of (full : FullCurveTheorem) (multiplier : MultiplierTheorem)
    (tower : CurveTheorem) : TowerExistenceTheorem := fun K _ _ p g _ hg hp => by
  obtain ⟨Y, Φ, ρ, type, curve, hΦ, hρ⟩ := full K p g hg (by omega)
  have cyclotomic := multiplier K p g Y Φ ρ hg type curve hΦ hρ
  exact ⟨AnabelianReciprocityLaw.Galois.nonempty_ringEquiv_complex p, ρ, cyclotomic, fun ι =>
    ((tower K p g Y hg hp type curve).2 Φ ι ρ hΦ cyclotomic hρ).imp fun _ => And.left⟩

end MainClauses.AnabelianReciprocity.Tower.Example
