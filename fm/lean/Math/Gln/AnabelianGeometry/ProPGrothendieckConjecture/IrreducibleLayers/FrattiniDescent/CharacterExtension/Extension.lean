import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.TraceDeterminantStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.CharacterExtension.SemilinearActionLattice
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.FoxCalculus
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.UniversalCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.StableSubspaces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SymplecticForm.Row
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.IntegralSeries

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck.SecondMomentDistributions Matrix MvPowerSeries MvPowerSeries.WithPiTopology
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] {O : Subgroup Q} {h : ℕ} {x : Fin h ⊕ Fin h → O} {χ : O →* SurfacePowerSeriesRing p h}
theorem t2_ext (pp : ProP p Q) (u : IsUniversalSurfaceCharacter x χ) {R : Type} [Monoid R] [TopologicalSpace R] [T2Space R] {ψ ψ' : O →* R} (c : Continuous ψ) (c' : Continuous ψ') (e : ∀ i, ψ (x i) = ψ' (x i)) : ψ = ψ' :=
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen u.1).isCompact
  MonoidHom.ext (SurfaceGroupOuterActions.M.mk_ind (proP_of_isOpen_subgroup₅ pp u.1) u.2.1 (ψ.eqLocusM ψ') (isClosed_eq c c') (Sum.elim_comp_inl_inr x ▸ e))
variable (p) in
def rootsOfUnityCoeHom : rootsOfUnity p ℂ_[p] →* ℂ_[p] := (Units.coeHom _).comp (Subgroup.subtype _)
theorem t2_core (ud : CompleteDVRSeriesStatement) [O.Normal] [Fintype (rootsOfUnity p ℂ_[p])] (pp : ProP p Q) (u : IsUniversalSurfaceCharacter x χ) (f1 : ∀ y, ∃ α, IsSurfaceFoxVector x χ y α ∧ ∑ i, α i * X i = χ y - 1)
    (f2 : ∀ (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (ev : SurfacePowerSeriesRing p h →+* R), Continuous ev → ∀ w, mu (ev ∘ X) w = 0 ↔ ∃ c ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), c ∘ x = w)
    {N : Type} [Monoid N] (κ : N →* MulAut O) (hN : ∀ k, Continuous (κ k) ∧ ∀ y, χ (κ k y) = χ y) (nm : ∀ (q : Q) k', ∃ k, κ k * MulAut.conjNormal q = MulAut.conjNormal q * κ k')
    (k : Fin ((2 * h - 2) ^ 2) → N) (t : Matrix _ _ (SurfacePowerSeriesRing p h)) (g1 : ∀ i j, ∃ J δ, IsSurfaceCohomologyMatrix x χ (κ (k i * k j)) J (t i j) δ) (g2 : t.det ≠ 0) (ζ : O →* rootsOfUnity p ℂ_[p]) (cζ : Continuous ((rootsOfUnityCoeHom p).comp ζ))
    (fζ : ∀ (q : Q) y, ζ (MulAut.conjNormal q y) = ζ y) (tr : ∀ k, ∃ J t δ, IsSurfaceCohomologyMatrix x χ (κ k) J t δ ∧ ∀ f : _ → SurfacePowerSeriesRing p h, (∀ e e' : SurfacePowerSeriesRing p h →+* ℂ_[p], Continuous e → Continuous e' →
      (∀ i, e' (1 + X i) = rootsOfUnityCoeHom p (ζ (x i)) * e (1 + X i)) → e' t = ∑ ω, rootsOfUnityCoeHom p ω * e (f ω)) → ∀ d, ∑ ω, rootsOfUnityCoeHom p ω * zC p (coeff d (f ω)) = zC p (coeff d t)) :
    ∃ c : Q →* ℂ_[p], ∀ q, c q ^ p = 1 ∧ ∀ y : O, c y = rootsOfUnityCoeHom p (ζ y) := by
  obtain ⟨A, _, _, _, _, _, _, i, e, j, n, ei, ej, rt⟩ := t2_ring p
  replace ej : ∀ ω, e (j ω) = rootsOfUnityCoeHom p ω := ej
  have im := AddMonoidHomClass.isometry_of_norm e fun a => (n a).1
  have ci : Continuous i := im.isEmbedding.continuous_iff.2 (continuous_padicInt_to_padicComplex₂.congr fun a => (ei a).symm)
  have h2 := u.2.1.1
  have c1 := kl_one f1 constantCoeff constantCoeff_X
  have := ud A (Fin h ⊕ Fin h)
  have : IsDomain (MvPowerSeries (Fin h ⊕ Fin h) A) := NoZeroDivisors.to_isDomain _
  let K := FractionRing (MvPowerSeries (Fin h ⊕ Fin h) A)
  have inj := IsFractionRing.injective (MvPowerSeries (Fin h ⊕ Fin h) A) K
  let ι : SurfacePowerSeriesRing p h →+* (MvPowerSeries (Fin h ⊕ Fin h) A) := MvPowerSeries.map i
  have cι : Continuous ι := continuous_pi fun d => ci.comp (continuous_apply d)
  let ψ := ι.toMonoidHom.comp χ
  have cψ : Continuous ψ := cι.comp u.2.2.1
  have kψ : ∀ v, constantCoeff (ψ v) = 1 := fun v => (congrArg i (c1 v)).trans (map_one i)
  have xψ : ∀ l, ψ (x l) = 1 + X l := fun l => by simp [ψ, ι, u.2.2.2]
  let J : _ →* (MvPowerSeries (Fin h ⊕ Fin h) A) := (C : A →+* (MvPowerSeries (Fin h ⊕ Fin h) A)).toMonoidHom.comp j
  have cJ : Continuous (J.comp ζ) := continuous_C.comp (im.isEmbedding.continuous_iff.2 (cζ.congr fun y => (ej _).symm))
  obtain ⟨φ, cφ, -, xφ⟩ := t2_ev (fun a => (n a).2) i ci (fun l => J (ζ (x l)) * (1 + X l) - 1) fun l => by
    simp only [J, ← (n _).1]
    simpa [ej] using SurfaceActionWeightCriterion.norm_sub_one_lt_one_of_pow_prime_pow (m := 1) (z := rootsOfUnityCoeHom p (ζ (x l))) (by rw [pow_one]; exact (mem_rootsOfUnity' _ _).1 (ζ (x l)).2)
  have yφ : ∀ l, φ (1 + X l) = J (ζ (x l)) * ι (1 + X l) := fun l => by simp [xφ, ι]
  have eφ : φ.toMonoidHom.comp χ = J.comp ζ * ψ := t2_ext pp u (cφ.comp u.2.2.1) (cJ.mul cψ) fun l => (congrArg φ (u.2.2.2 l)).trans ((yφ l).trans (congrArg (_ * ι ·) (u.2.2.2 l).symm))
  have cg : ∀ q : Q, Continuous (MulAut.conjNormal q : MulAut O) := fun q => (show Continuous fun y : O => q * y * q⁻¹ by fun_prop).subtype_mk _
  choose σ cσ σC σX using fun q : Q => t2_ev (fun a => (n a).2) (.id A) continuous_id (fun l => ψ (MulAut.conjNormal q (x l)) - 1) fun l => by simp [kψ]
  have sψ : ∀ q y, σ q (ψ y) = ψ (MulAut.conjNormal q y) := fun q => DFunLike.congr_fun (t2_ext pp u (ψ := (σ q).toMonoidHom.comp ψ) (ψ' := ψ.comp (MulAut.conjNormal q : MulAut O).toMonoidHom)
    ((cσ q).comp cψ) (cψ.comp (cg q)) fun l => by simp [xψ, σX])
  have s1 : ∀ q q' a, σ (q * q') a = σ q (σ q' a) := fun q q' => DFunLike.congr_fun (mvPowerSeries_continuous_ringHom_ext₂ (e' := (σ q).comp (σ q')) (cσ _) ((cσ q).comp (cσ q')) (by simp [σC]) fun l => by simp [σX, sψ])
  have gy : ∀ y v : O, MulAut.conjNormal (y : Q) v = y * v * y⁻¹ := fun _ _ => rfl
  have s2 : ∀ (y : O) a, σ y a = a := fun y => DFunLike.congr_fun (mvPowerSeries_continuous_ringHom_ext₂ (e' := .id _) (cσ _) continuous_id (σC y) fun l => by
    rw [σX, gy, map_mul, map_mul, mul_right_comm, ← map_mul ψ y, mul_inv_cancel, map_one, one_mul, xψ, add_sub_cancel_left]; rfl)
  have s3 : ∀ q a, constantCoeff (σ q a) = constantCoeff a := fun q => DFunLike.congr_fun (mvPowerSeries_continuous_ringHom_ext₂ (e := constantCoeff.comp (σ q)) ((continuous_constantCoeff _).comp (cσ q)) (continuous_constantCoeff _)
    (by simp [σC]) fun l => by simp [σX, kψ])
  have si : ∀ q, Function.Injective ((algebraMap (MvPowerSeries (Fin h ⊕ Fin h) A) K).comp (σ q)) := fun q => inj.comp (Function.LeftInverse.injective (g := σ q⁻¹) fun a => (s1 _ _ a).symm.trans (by rw [inv_mul_cancel]; exact s2 1 a))
  have eτ := fun q => IsFractionRing.lift_algebraMap (K := K) (si q)
  let o : Fin h ⊕ Fin h := .inl ⟨0, by omega⟩
  have rp := fun ev ce ψ e => t2_rep (K := K) u (fun y => (f1 y).imp fun _ k => k.1) κ hN cg gy cσ eτ s1 s2 (ev := ev) ce (ψ := ψ) e (e ▸ f2 (MvPowerSeries (Fin h ⊕ Fin h) A) ev ce)
  obtain ⟨ρ, B, a1, a2, a3, a4⟩ := rp ι cι ψ rfl ⟨o, fun z => by simpa [ι] using congrArg (coeff (.single o 1)) z⟩ fun q y => by simp [sψ]
  obtain ⟨ρ', B', b1, b2, b3, b4⟩ := rp φ cφ _ eφ ⟨o, fun z => ((Group.isUnit (ζ (x o))).map j).ne_zero (by simpa [xφ, J, mul_add, coeff_C, coeff_one] using congrArg (coeff (.single o 1)) z)⟩ fun q y => by
    simp only [MonoidHom.mul_apply, MonoidHom.comp_apply, map_mul, sψ, fζ]
    simp [J, σC]
  obtain ⟨c, c2, c3⟩ := t2_alg (by omega) eτ ρ ρ' (span_eq_top_of_trace_gram_det_ne_zero ρ k (by
      rw [show (of fun i j => _) = ((algebraMap (MvPowerSeries (Fin h ⊕ Fin h) A) K).comp ι).mapMatrix t from Matrix.ext fun i i' => by
        obtain ⟨J, δ, e⟩ := g1 i i'
        exact (congrArg trace (map_mul ρ _ _).symm).trans (a1 _ _ _ _ e), ← RingHom.map_det]
      refine (map_ne_zero_iff _ inj).2 fun z => g2 (MvPowerSeries.ext fun d => norm_eq_zero.1 ?_)
      rw [← SenTheoryCharts.norm_zC₂, ← ei, show i _ = 0 from congrArg (coeff d) z, map_zero, norm_zero])) (fun k => by
      obtain ⟨_, t, _, m, H⟩ := tr k
      obtain ⟨f, hf⟩ := t2_dec (ζ ∘ x) t
      rw [a1 _ _ _ _ m, b1 _ _ _ _ m, hf (MvPowerSeries (Fin h ⊕ Fin h) A) ι φ J cι cφ yφ]
      refine congrArg _ (MvPowerSeries.ext fun d => im.injective ?_)
      simpa [J, ι, ei, ej] using (H f (hf _ · · _) d).symm) a4 b4 fun q k' => (nm q⁻¹ k').imp fun k e => ⟨a2 _ _ _ (DFunLike.congr_fun e), b2 _ _ _ (DFunLike.congr_fun e)⟩
  have c4 : ∀ y : O, constantCoeff (c y) = j (ζ y) := fun y => by
    have := congrArg constantCoeff (inj ((c3 y _ _ (a3 y) (b3 y)).trans (map_mul _ _ _).symm))
    simp only [MonoidHom.mul_apply, map_mul, kψ, mul_one] at this
    rw [← one_mul (j _), this, mul_assoc, show constantCoeff (J.comp ζ y⁻¹) = j (ζ y⁻¹) from constantCoeff_C _, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one, mul_one]
  let d : Q →* A := ⟨⟨fun q => constantCoeff (c q), by simpa using c4 1⟩, fun q q' => by simp only [c2, map_mul, s3, mul_comm]⟩
  obtain ⟨l, ix⟩ := exists_index_openSubgroup_eq_pow_of_proP Fact.out pp ⟨O, u.1⟩
  refine ⟨e.toMonoidHom.comp d, fun q => ⟨(map_pow e _ _).symm.trans ((congrArg e (rt _ (l + 1) ?_)).trans (map_one e)), fun y => (congrArg e (c4 y)).trans (ej _)⟩⟩
  rw [pow_succ, pow_mul, ← map_pow, show d _ = _ from c4 ⟨_, ix ▸ O.pow_index_mem q⟩, ← map_pow, ← map_one j]
  exact congrArg j (Subtype.ext (ζ _).2)
end ProPGrothendieck.IR
