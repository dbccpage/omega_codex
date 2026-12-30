import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFieldBase.Restriction

namespace AbsoluteGrothendieck.W71.GaussFieldBase

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0

noncomputable section

variable {p : ℕ} [Fact p.Prime] {g : ℕ} (G : GaussField₂ p g) (K : IntermediateField (completedMaxUnramified p) ℂ_[p])
  [FiniteDimensional (completedMaxUnramified p) K] (hU : IsOpen (AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.inertiaFixingSubgroup K : Set (padicInertiaSubgroup p)))
  (res : isometricAutFixing (gaussArithmeticForm G (AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.inertiaFixingSubgroup K) hU).H →* (gaussArithmeticForm G (AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.inertiaFixingSubgroup K) hU).U)
  (hR : GaussFieldAbelConverse.IsRes (gaussArithmeticForm G (AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.inertiaFixingSubgroup K) hU) res)

include hR

theorem exists_isometricAut_extending_algEquiv (L : IntermediateField (gaussFieldBaseDef1 G K) G.CC)
    (hL : FiniteDimensional (gaussFieldBaseDef1 G K) L) (e : L ≃ₐ[gaussFieldBaseDef1 G K] L) :
    ∃ σ : isometricAutFixing (gaussArithmeticForm G (AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.inertiaFixingSubgroup K) hU).H, ∀ y : L, σ.1 (y : G.CC) = (e y : G.CC) := by
  classical
  have hinj : Function.Injective G.io := gaussFieldBase_lemma6 G
  let f' := gaussFieldBaseDef2 G K
  have hf' : ∀ x : K, ((f' x : gaussFieldBaseDef1 G K) : G.CC) = G.io (x : ℂ_[p]) :=
    fun _ => rfl
  let L0 : IntermediateField K ℂ_[p] :=
    Subfield.toIntermediateField (L.toSubfield.comap G.io) (fun x => by
      change G.io (x : ℂ_[p]) ∈ L
      rw [← hf' x]
      exact L.algebraMap_mem (f' x))
  have hL0 : ∀ y : ℂ_[p], y ∈ L0 ↔ G.io y ∈ L := fun _ => Iff.rfl
  let gf : L0 →+* L :=
    { toFun := fun y => ⟨G.io y, (hL0 _).1 y.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) }
  have hgf : ∀ y : L0, ((gf y : L) : G.CC) = G.io (y : ℂ_[p]) := fun _ => rfl
  have hbij : Function.Bijective gf := by
    refine ⟨fun a b h => Subtype.ext (hinj (by rw [← hgf, ← hgf, h])), fun y => ?_⟩
    have halg : IsAlgebraic (gaussFieldBaseDef1 G K) (y : G.CC) :=
      IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic y)
    obtain ⟨x, hx⟩ := gaussFieldBase_lemma5 G K _ halg
    exact ⟨⟨x, (hL0 x).2 (hx ▸ y.2)⟩, Subtype.ext hx⟩
  let g : L0 ≃+* L := RingEquiv.ofBijective gf hbij
  have hg : ∀ y : L0, ((g y : L) : G.CC) = G.io (y : ℂ_[p]) := fun _ => rfl
  have hgalg : ∀ x : K, g (algebraMap K L0 x) =
      algebraMap (gaussFieldBaseDef1 G K) L (f' x) := fun x => Subtype.ext rfl
  have hcomp : (algebraMap K L0).comp (f'.symm : gaussFieldBaseDef1 G K →+* K) =
      (g.symm : L →+* L0).comp (algebraMap (gaussFieldBaseDef1 G K) L) := by
    refine RingHom.ext fun x => ?_
    change algebraMap K L0 (f'.symm x) = g.symm (algebraMap _ L x)
    rw [RingEquiv.eq_symm_apply, hgalg, RingEquiv.apply_symm_apply]
  have hfin : FiniteDimensional K L0 := Module.Finite.of_equiv_equiv f'.symm g.symm hcomp
  let e0 : L0 ≃ₐ[K] L0 :=
    AlgEquiv.ofRingEquiv (f := g.trans (e.toRingEquiv.trans g.symm)) (fun x => by
      change g.symm (e (g (algebraMap K L0 x))) = algebraMap K L0 x
      rw [RingEquiv.symm_apply_eq, hgalg]
      exact e.commutes (f' x))
  obtain ⟨τ, hτK, hτ⟩ := AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.exists_inertia_inducing_algEquiv K L0 hfin e0
  obtain ⟨σ, hσ⟩ := exists_restriction_eq_of_mem G _ hU res hR τ ((AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.mem_fixH K τ).2 hτK)
  refine ⟨σ, fun y => ?_⟩
  obtain ⟨y0, rfl⟩ := g.surjective y
  have h5 : g (e0 y0) = e (g y0) := by
    simp only [e0, AlgEquiv.ofRingEquiv_apply, RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv,
      RingEquiv.apply_symm_apply]
  have h3 : σ.1 ((g y0 : L) : G.CC) = ((e (g y0) : L) : G.CC) := by
    have h2 : σ.1 (G.io (y0 : ℂ_[p])) = G.io (((res σ : padicInertiaSubgroup p)) • (y0 : ℂ_[p])) := hR σ _
    rw [hσ, hτ y0] at h2
    rw [← h5, hg, hg]
    exact h2
  exact h3

theorem mem_of_isAlgebraic_of_fixed_isometricAut (x : G.CC) (hfix : ∀ σ : isometricAutFixing (gaussArithmeticForm G (AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.inertiaFixingSubgroup K) hU).H, σ.1 x = x)
    (hal : IsAlgebraic (gaussFieldBaseDef1 G K) x) : x ∈ gaussFieldBaseDef1 G K := by
  obtain ⟨x0, rfl⟩ := gaussFieldBase_lemma5 G K x hal
  obtain ⟨q, hq0, hq⟩ := hal
  let e := gaussFieldBaseDef2 G K
  have hx0 : IsAlgebraic K x0 := by
    refine ⟨q.map (e.symm : gaussFieldBaseDef1 G K →+* K),
      (Polynomial.map_ne_zero_iff e.symm.injective).2 hq0, ?_⟩
    apply gaussFieldBase_lemma6 G
    rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map]
    rw [Polynomial.aeval_def] at hq
    have : (G.io.comp (algebraMap K ℂ_[p])).comp
        (e.symm : gaussFieldBaseDef1 G K →+* K) = algebraMap (gaussFieldBaseDef1 G K) G.CC := by
      ext k
      change G.io ((e.symm k : K) : ℂ_[p]) = (k : G.CC)
      exact congrArg Subtype.val (RingEquiv.apply_symm_apply (gaussFieldBaseDef2 G K) k)
    rw [this]
    exact hq
  by_contra hn
  have hn0 : x0 ∉ K := fun h => hn (gaussFieldBase_lemma7 G K x0 h)
  obtain ⟨τ, hτK, hτx⟩ := AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.exists_inertia_fixing_smul_ne K x0 hx0 hn0
  obtain ⟨σ, hσ⟩ := exists_restriction_eq_of_mem G _ hU res hR τ ((AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.mem_fixH K τ).2 hτK)
  have h1 := hfix σ
  have h2 : σ.1 (G.io x0) = G.io (((res σ : padicInertiaSubgroup p)) • x0) := hR σ _
  rw [h2, hσ] at h1
  exact hτx (gaussFieldBase_lemma6 G h1)

end

end AbsoluteGrothendieck.W71.GaussFieldBase
