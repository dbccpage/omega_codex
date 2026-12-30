import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.ValuationExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.PointsAgree
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.NormalisesCuspGroup

namespace AbsoluteGrothendieck.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X}

theorem mem_WW_zero_of_div_dx_mem {k M : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field M] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M] (g : M)
    (h : ∀ (b : Place k M) (t : M), IsUnif b t → g / dx k M t ∈ b.1) : g ∈ FunctionFieldAdelesRiemannRoch.WW (0 : FunctionFieldAdelesRiemannRoch.Dv k M) := by
  by_cases hz : g = 0
  · exact Or.inl hz
  refine Or.inr fun b => ?_
  obtain ⟨t, ht⟩ := exists_isUnif_thm b
  have hdx := dx_ne_zero_of_uniformiser b ht
  have o1 := ((FunctionFieldAdelesRiemannRoch.w63_Ord k M).1 b t g ht hz).2
  have o2 := ((FunctionFieldAdelesRiemannRoch.w63_Ord k M).1 b t _ ht (div_ne_zero hz hdx)).1
  have h1 := (b.1.valuation_le_one_iff _).mpr (h b t ht)
  rw [o2, ← o1] at h1
  exact (zpow_le_one_iff_right_of_lt_one₀ ((Valuation.pos_iff _).mpr ht.1) ht.2.1).mp h1

theorem mem_WW_zero_of_om (h : In p) (T : Pre A) (hnb : ∀ (O : Place (Qb p) T.KK) (d : X.F), T.MapsPlaceTo₃ d O O → d = 1)
    {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) [FiniteDimensional (RatFunc (Qb p)) (T.M V)] {w : X.F → ℂ_[p]}
    (hw : w ∈ WeightOneHomomorphisms A V) {g : T.M V} (hg : T.IsFormOfHomomorphism V w g) : g ∈ FunctionFieldAdelesRiemannRoch.WW (0 : FunctionFieldAdelesRiemannRoch.Dv (Qb p) (T.M V)) := by
  refine mem_WW_zero_of_div_dx_mem g fun b t ht => ?_
  obtain ⟨O, hO⟩ := valuationRingExtends_holds _ _ (algebraMap (T.M V) T.KK) b.1
  let O' : Place (Qb p) T.KK := ⟨O, fun c => by
    have := b.2.1 c
    rw [← hO] at this
    exact this, fun h1 => b.2.2 (by rw [← hO, h1]; rfl)⟩
  obtain ⟨ν, hν, -⟩ := ((h.gal X A T.toPre0 V hV).2.2.2.2.2.1 O').2
  have h1 : ν = 1 := hnb O' ν ((hν.1 ν).mp (self_cyc ν)).2
  refine (value_at_generator_eq_zero_iff_regular₂ h.gal h.om T hV hw hg (O := O') hO hν ht).2.1.mp ?_
  have h2 := hw.2.1 1 V.one_mem 1 V.one_mem
  rw [mul_one] at h2
  rw [h1]
  exact left_eq_add.mp h2

theorem exists_finset_algebraic_containing_image {n : ℕ} (G : GaussField₂ p n) {k M : Type} [Field k] [Field M] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
    (φ : M →+* G.CC) (hk : ∀ c : k, φ (algebraMap k M c) ∈ G.C')
    (hx : isAlgebraicOverSubfield G.FF (φ (algebraMap (RatFunc k) M RatFunc.X))) :
    ∃ S : Finset G.CC, finsetAlgebraicOver G.FF S ∧ ∀ L : Subfield G.CC, G.C' ≤ L → (∀ s ∈ S, s ∈ L) → ∀ a, φ a ∈ L := by
  classical
  have hC : G.C' ≤ G.FF := fun c hc => by
    change c ∈ (G.FF : Set G.CC)
    rw [G.FF_eq]
    exact subset_closure (Subfield.subset_closure (Or.inl hc))
  have hrat : ∀ L : Subfield G.CC, G.C' ≤ L → φ (algebraMap (RatFunc k) M RatFunc.X) ∈ L →
      ∀ r : RatFunc k, φ (algebraMap (RatFunc k) M r) ∈ L := fun L h1 h2 r => by
    have hp : ∀ q : Polynomial k, φ (algebraMap (RatFunc k) M (algebraMap (Polynomial k) (RatFunc k) q)) ∈ L := by
      intro q
      induction q using Polynomial.induction_on' with
      | add a b ha hb => rw [map_add, map_add, map_add]; exact add_mem ha hb
      | monomial m c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
          RatFunc.algebraMap_X, RatFunc.algebraMap_C]
        refine mul_mem ?_ (pow_mem h2 m)
        rw [← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
        exact h1 (hk c)
    rw [← r.num_div_denom, map_div₀, map_div₀]
    exact div_mem (hp _) (hp _)
  let A0 : Subfield G.CC := (algebraicClosure G.FF G.CC).toSubfield
  have hA : ∀ s, s ∈ A0 ↔ isAlgebraicOverSubfield G.FF s := fun s => by
    change s ∈ algebraicClosure G.FF G.CC ↔ _
    rw [mem_algebraicClosure_iff]
    constructor
    · rintro ⟨q, h0, h1⟩
      refine ⟨q.map G.FF.subtype, by simpa using h0, fun n => by simp, ?_⟩
      rw [Polynomial.eval_map]
      exact h1
    · rintro ⟨q, h0, h1, h2⟩
      obtain ⟨q', rfl⟩ := (Polynomial.mem_lifts (f := G.FF.subtype) q).mp
        ((Polynomial.lifts_iff_coeff_lifts _).mpr fun n => ⟨⟨_, h1 n⟩, rfl⟩)
      exact ⟨q', fun h3 => h0 (by rw [h3, Polynomial.map_zero]), by rwa [Polynomial.eval_map] at h2⟩
  have hall : ∀ a, φ a ∈ A0 := fun a => by
    have h1 := hrat A0 (fun c hc => (algebraicClosure G.FF G.CC).algebraMap_mem ⟨c, hC hc⟩) ((hA _).mpr hx)
    let ψ : RatFunc k →+* algebraicClosure G.FF G.CC :=
      (φ.comp (algebraMap (RatFunc k) M)).codRestrict (algebraicClosure G.FF G.CC) h1
    obtain ⟨q, q1, q2⟩ := Algebra.IsIntegral.isIntegral (R := RatFunc k) a
    have h2 : IsIntegral (algebraicClosure G.FF G.CC) (φ a) := ⟨q.map ψ, q1.map ψ, by
      rw [Polynomial.eval₂_map]
      have := congrArg φ q2
      rw [Polynomial.hom_eval₂, map_zero] at this
      exact this⟩
    exact mem_algebraicClosure_iff'.mpr (isIntegral_trans (A := algebraicClosure G.FF G.CC) _ h2)
  let b := Module.finBasis (RatFunc k) M
  refine ⟨insert (φ (algebraMap (RatFunc k) M RatFunc.X)) (Finset.univ.image fun i => φ (b i)), fun s hs => ?_,
    fun L h1 h2 a => ?_⟩
  · rcases Finset.mem_insert.mp hs with rfl | hs
    · exact hx
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hs
      exact (hA _).mp (hall _)
  · rw [← b.sum_repr a, map_sum]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def, map_mul]
    exact mul_mem (hrat L h1 (h2 _ (Finset.mem_insert_self _ _)) _)
      (h2 _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))))

end
end AbsoluteGrothendieck.TowerFormsPoints.KY
