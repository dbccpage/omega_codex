import Gln.AnabelianGeometry.CoveringTowers.Exact.AsymmetricCurves.Statement
import Gln.AnabelianGeometry.CoveringTowers.Exact.AsymmetricCurves.TrigonalStatements
import Gln.AnabelianGeometry.CoveringTowers.Exact.Twist.Asymmetric
import Gln.AnabelianGeometry.CoveringTowers.Example.Assembly

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Curve

open Function Tower.Example Tower.Profinite Tower.Forms.Layers

theorem HasJohnsonElement.quotient {K : Type} [Field K] [NumberField K] {p g : ℕ} [Fact p.Prime]
    {Y : AnabelianReciprocityLaw.Extension K} {Φ : GaloisAction K p g} (H : HasJohnsonElement p Y.Δ) (type : Y.HasType g 0)
    (hΦ : Φ.IsQuotient Y) : HasJohnsonElement p Φ.kernel := by
  obtain ⟨e, he, u, x, hu, hx⟩ := H
  obtain ⟨f, hf, hπ⟩ := hΦ
  obtain ⟨d, hd, hdf⟩ := exists_kernel_surjection (π := Y.proj) (π' := Φ.proj.toMonoidHom) f hf hπ
  have conj (x) : MulAut.conjNormal (f e) (d x) = d (MulAut.conjNormal e x) := Subtype.ext <| by
    rw [hdf, MulAut.conjNormal_apply, MulAut.conjNormal_apply, hdf, map_mul, map_mul, map_inv]
  have residual : proPResidual p Y.Δ ≤ u.ker.map Y.Δ.subtype :=
    proPResidual_le ((u.ker.isClosed_of_isOpen hu).isCompact.image continuous_subtype_val).isClosed fun y hy =>
      (FiniteHeisenberg.isPGroup (u ⟨y, hy⟩)).imp fun n hn => ⟨⟨y, hy⟩ ^ p ^ n, (u.map_pow _ _).trans hn, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Φ.kernel →* FiniteHeisenberg p, ∀ y, v (d y) = u y :=
    ⟨d.toMonoidHom.liftOfSurjective hd ⟨u, fun y hy => (Subgroup.mem_map_iff_mem Y.Δ.subtype_injective).1 <|
      residual (ker_le_proPResidual type f hf hπ ((hdf y).symm.trans (congrArg Subtype.val hy)))⟩,
      d.toMonoidHom.liftOfRightInverse_comp_apply _ _ _⟩
  refine ⟨f e, fun s => hd.forall.2 fun y => conj y ▸ he (s.comp d) y, v, d x, ?_, by rwa [conj, hv, hv]⟩
  rw [← (isQuotientMap_of_surjective d hd).isOpen_preimage]
  exact (Set.ext fun y => congr($(hv y) = 1).to_iff.symm : u.ker = d ⁻¹' v.ker) ▸ hu

theorem asymmetricCurveTheorem_of (monodromy : MonodromyStep) (cover : CoverWithoutAutomorphismsHasModel) (trigonal : TrigonalVanishingCyclesAndJohnsonElement)
    (full : FullImageStep) (johnson : AsymmetricOfJohnsonElement) (multiplier : MultiplierTheorem)
    (riemann : ∀ (K : Type) [Field K] [NumberField K] (Y : AnabelianReciprocityLaw.Extension K) (M : Y.Model K),
      M.C.cusps = ∅ → Y.IsCurve ∧ ∃ g, Y.HasType g 0) : AsymmetricCurveTheorem := fun K _ _ p g _ hg hp => by
  obtain ⟨N, hN, rigid, U, hU, trigonal⟩ := trigonal p g hg
  obtain ⟨S, μ, -, hμ, monodromy⟩ := monodromy K (2 * g + 1) (by omega) U hU
  obtain ⟨L, _, _, _, Y, M, q, hM, hq, acts⟩ := cover K _ S μ N hμ hN rigid
  obtain ⟨cycles, element⟩ := trigonal Y.E Y.Δ q hq fun P hP =>
    let ⟨σ, e, β, hβ, near⟩ := monodromy P hP
    ⟨β, near, acts σ e β hβ⟩
  obtain ⟨curve, g', type⟩ := riemann L Y M hM
  obtain ⟨Φ, hΦ, cycles⟩ := cycles.exists_quotient type
  obtain rfl : g = g' := by have := cycles.eq_two_mul; omega
  obtain ⟨ρ, hρ⟩ := cycles.exists_liesOver full (by omega) (by omega)
  exact ⟨L, _, ‹_›, ‹_›, Y, Φ, ρ, multiplier L p g Y Φ ρ (by omega) type curve hΦ hρ, type, curve, hΦ, hρ,
    johnson p g _ ρ Φ hg hp hρ (element.quotient type hΦ)⟩

theorem asymmetricTowerTheorem_of_asymmetricCurveTheorem (asymmetric : AsymmetricCurveTheorem) (tower : CurveTheorem) :
    AsymmetricTowerTheorem := fun K _ _ p g _ hg hp => by
  obtain ⟨L, _, _, _, Y, Φ, ρ, cyclotomic, type, curve, hΦ, hρ, h⟩ := asymmetric K p g hg hp
  refine ⟨AnabelianReciprocityLaw.Galois.nonempty_ringEquiv_complex p, L, _, ‹_›, ‹_›, ρ, cyclotomic, fun ι => ?_⟩
  obtain ⟨T, -, ⟨c⟩⟩ := (tower L p g Y (by omega) hp type curve).2 Φ ι ρ hΦ cyclotomic hρ
  exact ⟨T, ((c.toLevel 1).isAsymmetric_iff le_rfl).1 h⟩

end MainClauses.AnabelianReciprocity.Tower.Exact.Curve
