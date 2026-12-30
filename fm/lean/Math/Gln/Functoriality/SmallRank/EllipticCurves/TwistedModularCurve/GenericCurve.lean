import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.PolynomialSpecialisation
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.NodalReduction
open Polynomial Matrix EllipticTateModule
open scoped Classical
noncomputable section
namespace MoretBaillyTheory.TwistedCurvePlaneModel
variable {F Fb : Type} [Field F] [Field Fb] [Algebra F Fb] (W : WeierstrassCurve F[X])

lemma isRingHomFixingCurve_generic (σ : Fb ≃ₐ[F] Fb) (g : AlgClosureRatFunc Fb ≃+* AlgClosureRatFunc Fb)
    (hg : ∀ q, g (algebraMap Fb[X] (AlgClosureRatFunc Fb) q) = algebraMap Fb[X] (AlgClosureRatFunc Fb) (q.map (σ : Fb →+* Fb))) :
    Ok (gen Fb W) g := by
  refine ⟨g, rfl, ?_⟩
  rw [gen, WeierstrassCurve.map_map]
  congr 1
  refine RingHom.ext fun q => ?_
  change _ = g (algebraMap Fb[X] (AlgClosureRatFunc Fb) (q.map (algebraMap F Fb)))
  rw [hg, Polynomial.map_map, show (σ : Fb →+* Fb).comp (algebraMap F Fb) = algebraMap F Fb from
    RingHom.ext σ.commutes]
  rfl

lemma ok_gen_of_geo {h : AlgClosureRatFunc Fb ≃+* AlgClosureRatFunc Fb} (hh : Geo h) : Ok (gen Fb W) h := by
  refine ⟨h, rfl, ?_⟩
  rw [gen, WeierstrassCurve.map_map]
  congr 1
  exact RingHom.ext fun q => (hh _).symm

lemma ok_spc_of_fixed (σ : Fb ≃ₐ[F] Fb) {a : Fb} (ha : σ a = a) : Ok (spc Fb W a) σ := by
  refine ⟨σ, rfl, ?_⟩
  rw [spc, WeierstrassCurve.map_map]
  congr 1
  refine Polynomial.ringHom_ext (fun x => ?_) ?_
  · simp
  · simp [ha]

variable {l : Fin 2 → ℕ} [∀ i, NeZero (l i)]
def up (c : TorsionCoordIndex l → Fb) (μ : TorsionCoordIndex l) : AlgClosureRatFunc Fb := algebraMap Fb[X] (AlgClosureRatFunc Fb) (C (c μ))

lemma yy_up_mem_valuationRing (ti : T.UnitOrderTorsionIntegral) [CharZero Fb] (hΔ : (gen Fb W).Δ ≠ 0) (c : TorsionCoordIndex l → Fb) {a : Fb} (p : PlaceOverPoint₂ a)
    (α : Tp (gen Fb W) l) : TorsionCoordCombination (up c) α ∈ p.O := by
  refine (pi_sum p c (co α) fun μ => ?_).1
  have := ti (AlgClosureRatFunc Fb) _ p.O.valuation (gen Fb W) (α.1 μ.1.1 μ.2) (l μ.1.1) hΔ
    ⟨vle p (p.pol _).1, vle p (p.pol _).1, vle p (p.pol _).1, vle p (p.pol _).1, vle p (p.pol _).1⟩
    (valuation_natCast_eq_one₄ p (NeZero.ne _)) (tors _ _)
  rw [co]
  split_ifs
  · exact (p.O.valuation_le_one_iff _).1 this.1
  · exact (p.O.valuation_le_one_iff _).1 this.2

lemma exists_R (hpm : T.PointMapAdditive) (torsionBasisReduction_of : T.TorsionBasisReduction) [CharZero F] [IsAlgClosed Fb] (hl : ∀ i, (l i).Prime) {a : Fb}
    (p : PlaceOverPoint₂ a) (ha : (spc Fb W a).Δ ≠ 0) :
    ∃ (r : Pt (gen Fb W) →+ Pt (spc Fb W a)) (R : Tp (gen Fb W) l → Tp (spc Fb W a) l), Function.Bijective R ∧
      (∀ α i m, (R α).1 i m = r (α.1 i m)) ∧ (∀ c α, p.π (TorsionCoordCombination (up c) α) = TorsionCoordCombination c (R α)) ∧
      ∀ (g : AlgClosureRatFunc Fb → AlgClosureRatFunc Fb) (σ : Fb → Fb), Ok (gen Fb W) g → Ok (spc Fb W a) σ →
        (∀ z ∈ p.O, p.π (g z) = σ (p.π z)) → ∀ (n : ℕ) P, n ≠ 0 → n • P = 0 →
        r (pm _ _ g P) = pm _ _ σ (r P) := by
  obtain ⟨-, r, h1, h2⟩ := torsionBasisReduction_of.2 F Fb W a p ha
  refine ⟨r, fun α => ⟨fun i => r.comp (α.1 i), fun i => (h2 _ (hl i)).1 _ (α.2 i)⟩, ⟨?_, ?_⟩,
    fun _ _ _ => rfl, ?_, ?_⟩
  · intro α α' h
    apply Subtype.ext
    funext i
    have e : r.comp (α.1 i) = r.comp (α'.1 i) := congrFun (congrArg Subtype.val h) i
    exact ((h2 _ (hl i)).2 _ ((h2 _ (hl i)).1 _ (α'.2 i))).unique ⟨α.2 i, e⟩ ⟨α'.2 i, rfl⟩
  · intro β
    choose α hα using fun i => ((h2 _ (hl i)).2 _ (β.2 i)).exists
    exact ⟨⟨α, fun i => (hα i).1⟩, Subtype.ext (funext fun i => (hα i).2)⟩
  · intro c α
    have hh := fun μ : TorsionCoordIndex l => h1 (l μ.1.1) (α.1 μ.1.1 μ.2) (NeZero.ne _) (tors _ _)
    refine (pi_sum p c (co α) fun μ => ?_).2.trans (Finset.sum_congr rfl fun μ _ => ?_)
    · rw [co]
      split_ifs
      · exact (hh μ).1
      · exact (hh μ).2.1
    · congr 1
      simp only [co]
      split_ifs
      · exact (hh μ).2.2.1.symm
      · exact (hh μ).2.2.2.1.symm
  · intro g σ hg hσ hπ n P hn hP
    obtain ⟨φ, hi, hφ⟩ := exists_injective_addMonoidHom_of_ok hpm hg
    obtain ⟨ψ, hj, hψ⟩ := exists_injective_addMonoidHom_of_ok hpm hσ
    rw [← (hφ _).1, ← (hψ _).1]
    have k1 := h1 n P hn hP
    have k2 := h1 n (φ P) hn (by rw [← map_nsmul, hP, map_zero])
    apply pt_ext
    · rw [map_eq_zero_iff _ hj]
      constructor
      · intro h
        rw [(map_eq_zero_iff _ hi).1 (k2.2.2.2.2 h), map_zero]
      · intro h
        rw [k1.2.2.2.2 h, map_zero, map_zero]
    · rw [k2.2.2.1, (hφ _).2.1, hπ _ k1.1, (hψ _).2.1, k1.2.2.1]
    · rw [k2.2.2.2.1, (hφ _).2.2, hπ _ k1.2.1, (hψ _).2.2, k1.2.2.2.1]

lemma yy_up_eq_apply_of_geo (hpm : T.PointMapAdditive) (c : TorsionCoordIndex l → Fb) {h : AlgClosureRatFunc Fb ≃+* AlgClosureRatFunc Fb} (hh : Geo h) {α α' : Tp (gen Fb W) l}
    (ht : ∀ i m, α'.1 i m = pm _ _ h (α.1 i m)) : TorsionCoordCombination (up c) α' = h (TorsionCoordCombination (up c) α) := by
  refine yy_eq_apply_of_tw hpm (G := Unit) (fun _ => 1) 1 (ok_gen_of_geo W hh) (fun μ => ?_) (fun i m => ?_)
  · rw [map_one]
    exact (hh _).symm
  · rw [← ht]
    simp

lemma exists_geometric_torsionCoordCombination_eq (hpm : T.PointMapAdditive) (mon : T.GeometricMonodromyStatement) [CharZero F] [IsAlgClosure F Fb]
    {ρ : ∀ i, (Fb ≃ₐ[F] Fb) →* GL (Fin 2) (ZMod (l i))} (hL : Lev F Fb l ρ) (h1 : ¬ IsSquare (-1 : F)) (hW : Fam W)
    (c : TorsionCoordIndex l → Fb) (i j : Fin 2) (hij : l i ≠ l j) (hk : ∀ k, k = i ∨ k = j) {α α' : Tp (gen Fb W) l}
    (u : Matrix (Fin 2) (Fin 2) (ZMod (l i))) (hu : u.det = 1) (e1 : ∀ m, α'.1 i m = α.1 i (u *ᵥ m))
    (e2 : α'.1 j = α.1 j) : ∃ h, Geo h ∧ TorsionCoordCombination (up c) α' = h (TorsionCoordCombination (up c) α) := by
  obtain ⟨h, hh, k1, k2⟩ := mon F Fb W h1 hW (l i) (l j) (hL.prime i) (hL.prime j) (hL.odd i) (hL.odd j) hij
    (α.1 i) (α.2 i) u hu
  refine ⟨h, hh, yy_up_eq_apply_of_geo W hpm c hh fun k m => ?_⟩
  rcases hk k with rfl | rfl
  · have := k1 m
    rw [one_mulVec, one_mulVec] at this
    rw [e1, this]
  · rw [e2, k2 _ (tors _ _)]

lemma conj (hpm : T.PointMapAdditive) (mon : T.GeometricMonodromyStatement) [CharZero F] [IsAlgClosure F Fb]
    {ρ : ∀ i, (Fb ≃ₐ[F] Fb) →* GL (Fin 2) (ZMod (l i))} (hL : Lev F Fb l ρ) (h1 : ¬ IsSquare (-1 : F)) (hW : Fam W)
    (c : TorsionCoordIndex l → Fb) {α α' : Tp (gen Fb W) l} (u : ∀ i, Matrix (Fin 2) (Fin 2) (ZMod (l i)))
    (hu : ∀ i, (u i).det = 1) (e : ∀ i m, α'.1 i m = α.1 i (u i *ᵥ m)) :
    ∃ h, Geo h ∧ TorsionCoordCombination (up c) α' = h (TorsionCoordCombination (up c) α) := by
  let γ : Tp (gen Fb W) l := ⟨fun j => if j = 0 then α'.1 j else α.1 j, fun j => by
    beta_reduce
    split_ifs
    · exact α'.2 j
    · exact α.2 j⟩
  have g0 : γ.1 0 = α'.1 0 := by simp [γ]
  have g1 : γ.1 1 = α.1 1 := by simp [γ]
  obtain ⟨h, hh, k⟩ := exists_geometric_torsionCoordCombination_eq W hpm mon hL h1 hW c 0 1 hL.ne (by decide) (α := α) (α' := γ) (u 0) (hu 0)
    (fun m => by rw [g0, e]) g1
  obtain ⟨h', hh', k'⟩ := exists_geometric_torsionCoordCombination_eq W hpm mon hL h1 hW c 1 0 hL.ne.symm (by decide) (α := γ) (α' := α') (u 1) (hu 1)
    (fun m => by rw [g1, e]) g0.symm
  exact ⟨h.trans h', fun q => by rw [RingEquiv.trans_apply, hh, hh'], by rw [k', k]; rfl⟩
end MoretBaillyTheory.TwistedCurvePlaneModel
