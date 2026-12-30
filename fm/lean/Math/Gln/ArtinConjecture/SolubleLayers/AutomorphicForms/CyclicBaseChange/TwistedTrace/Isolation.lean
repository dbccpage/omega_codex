import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CyclicBaseChange.EllipticNorms
import Gln.Functoriality.SmallRank.Assembly.SimpleTraceFormula.BaseChangeIdentity
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanExtensions.CentralCharacter
noncomputable section
open MeasureTheory Filter Matrix NumberField Topology
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes)
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison
open scoped Classical
namespace ArtinSoluble.X.CyclicBaseChange₂.Tr
variable {k k' : IntermediateField ℚ (AlgebraicClosure ℚ)} [NumberField k] [NumberField k'] {d n : ℕ} {s σ η} {C : AutomorphicRepresentationsGL.CycExt k k' d s σ η} {hn : 0 < n}
  {τ : Cusp k (Fin n)} {T : Cusp k' (Fin n)}

theorem eventually_placeBelow (h : k ≤ k') {Q : Pl k → Prop} (q : ∀ᶠ u in cofinite, Q u) : ∀ᶠ w in cofinite, Q (AutomorphicTensorProduct.und h w) := by_contra fun c =>
  let ⟨_, a, b⟩ := BaseChangeLocalConclusion.wit h c (eventually_cofinite.1 q).toFinset
  b ((Set.Finite.mem_toFinset _).2 a)

theorem up_eq (hd : d.Prime) (tc : IsTotallyComplex k) (h : Marked C hn τ T) {P : Cusp k' (Fin n)} (un : P.Unitary)
    (iso : letI := (AutomorphicRepresentationsGL.incl C.le).toAlgebra; ∀ᶠ u in cofinite, ∀ w (ι : Fv k u ≃+* Fv k' w), IsExt ι.toRingHom → IsIsomorphicRep (τ.loc u) (pb (P.loc w) ι)) : P = T := by
  letI := (AutomorphicRepresentationsGL.incl C.le).toAlgebra
  obtain ⟨_, fr, ⟨σ', -, oσ⟩, hext, hsp, hq, -⟩ := SimpleTraceFormula.eta k k' d s σ η C hd tc
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by have := hd.pos; omega⟩
  obtain ⟨-, -, -, -, lf5, lf6⟩ := local_field_facts_hold k k' σ' m n hd fr oσ hn
  obtain ⟨v, -⟩ := h.ssc
  have key : ∀ᶠ u in cofinite, AutomorphicTensorProduct.SplitIn C.le u → ∀ w, AutomorphicTensorProduct.und C.le w = u → BaseChangeLocalConclusion.IsSatakeBaseChangeAt C.le τ P w := by
    filter_upwards [iso, (BaseChangeAndInduction.Main.glob k n τ v hn).2.2.2.2.2.2.2.2.2.2.2.2] with u i sph sp w hw
    obtain ⟨b⟩ := lf6 {u} ∅ (fun x hx => Finset.mem_singleton.1 hx ▸ (hsp u).1 sp) (by simp)
    obtain ⟨ι, hι⟩ := (hext u w).2 hw
    have hu := Finset.mem_singleton_self u
    obtain ⟨j, rfl, -⟩ := b.wT_all ⟨u, hu⟩ w ι hι
    obtain ⟨e1, e2, e3⟩ := b.ιT_ext ⟨u, hu⟩ j
    exact BaseChangeLocalConclusion.eqL_T' ⟨hext, hq, lf5⟩ BaseChangeAndInduction.Main.glob BaseChangeAndInduction.Main.exponentBounds_holds hn τ P h.down hw (b.ιT ⟨u, hu⟩ j) ⟨e2, e3.symm⟩ sph (i _ _ e1)
  refine LocalDegreesAndTwists.cuspForm_isobaric_injective (h := hn) (h' := hn) (Multiset.singleton_inj.1 (SolubleTowers.splitC CyclicBaseChange.Top.inn k k' _ s σ η C hd _ _ ?_))
  filter_upwards [eventually_placeBelow C.le key, h.bc] with w a b sp
  rw [b]
  simp only [AutomorphicTensorProduct.satI, Multiset.singleton_bind]
  exact a sp w rfl

theorem down_eq (hd : d.Prime) (tc : IsTotallyComplex k) (h : Marked C hn τ T) {τ' : Cusp k (Fin n)} (un : τ'.Unitary)
    (iso : ∀ᶠ u in cofinite, AutomorphicTensorProduct.SplitIn C.le u → IsIsomorphicRep (τ.loc u) (τ'.loc u)) {v : Pl k} {w : Pl k'} {e : SimpleTraceFormula.LocalCyclicExtension v w d} (o : Over C e) :
    (∀ u, AutomorphicTensorProduct.SplitIn C.le u → IsIsomorphicRep (τ.loc u) (τ'.loc u)) ∧
      ∀ f : GLv (Fin n) v → ℂ, IsLocallyConstantCompactSupport₂ f → (∀ g, f g ≠ 0 → IsNorm e g.val.det) → trR (mv n v) (τ'.loc v) f = trR (mv n v) (τ.loc v) f := by
  obtain ⟨B, -, bc, -⟩ := (CyclicBaseChange.C.arthurClozel_totallyComplex _ _ _ _ _ _ C hd IsTotallyComplex.complexEmbedding_not_isReal).2.1 (AutomorphicTensorProduct.cf τ' hn) un
  obtain rfl : {AutomorphicTensorProduct.cf T hn} = B := SolubleTowers.splitC CyclicBaseChange.Top.inn k k' _ s σ η C hd _ _ (by
    filter_upwards [eventually_placeBelow C.le iso, h.bc, bc] with w i a b sp
    rw [a, b]
    simp only [AutomorphicTensorProduct.satI, Multiset.singleton_bind]
    exact congrArg _ (LocalDegreesAndTwists.sat_iso (i sp)))
  obtain ⟨j, hj⟩ := SimpleTraceFormula.fib BaseChangeAndInduction.Main.poleX BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ BaseChangeAndInduction.Main.glob k k' d s σ η C hd n τ τ' hn h.down un (by
    filter_upwards [h.bc, bc] with w a b
    have := a.symm.trans b
    simp only [AutomorphicTensorProduct.satI, Multiset.singleton_bind] at this
    exact this)
  obtain ⟨-, -, -, -, hsp, -, -, -, hη, -⟩ := SimpleTraceFormula.eta k k' d s σ η C hd tc
  refine ⟨fun u sp => BaseChangeLocalConclusion.loc_twist η j (fun x => hη u x ((hsp u).1 sp)) hj, fun f hf nf => ?_⟩
  let c : GLv (Fin n) v →* ℂˣ := (η.loc v).comp GeneralLinearGroup.det ^ j
  have hc (g) : c g = η.χ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v (GeneralLinearGroup.det g)) ^ j := congrArg (· ^ j) (η.loc_apply v _)
  have L : τ'.IsLoc v (AutomorphicRepresentationsGL.twC (τ.loc v) c) := AutomorphicRepresentationsGL.Loc.isLoc_mul (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_spec τ v) hj c
    (((η.loc_cont v).comp GeneralLinearGroup.continuous_det).pow j) (fun g => pow_ne_zero _ (Units.ne_zero _))
    (fun g x => by rw [AutomorphicRepresentationsGL.Loc.adelicDet_mul₂, map_mul, AutomorphicRepresentationsGL.Loc.adelicDet_finiteEmbedding, hc]; simp [mul_pow]) (.refl ℂ _) fun _ _ => rfl
  obtain ⟨E, hE⟩ := (LocalCoefficients.locF_holds k n τ' v).2.2.1 _ L
  rw [((operatorDatum _ (mv n v) lGrp_GLv).2 _ (BaseChangeAndInduction.Main.glob k n τ' v hn).1.1).2.2.2.2.1 (AutomorphicRepresentationsGL.twC (τ.loc v) c)
    ⟨E.symm, fun g y => E.injective (by simp [hE])⟩ f hf]
  refine congrArg (fun Q : Module.End ℂ (τ.loc v).Y → Prop => finiteRankTrace₃ (Classical.epsilon Q))
    (show IsOp (mv n v) (AutomorphicRepresentationsGL.twC (τ.loc v) c) f = IsOp (mv n v) (τ.loc v) f from funext fun A => propext ?_)
  refine forall₂_congr fun (l : (τ.loc v).Y →ₗ[ℂ] ℂ) (y : (τ.loc v).Y) => Eq.congr_right (congrArg _ (funext fun g => ?_))
  change f g * l ((c g : ℂ) • (τ.loc v).π g y) = _
  by_cases z : f g = 0
  · simp [z]
  · rw [hc, (isNorm_iff C hd tc o (GeneralLinearGroup.det g)).1 (nf g z)]; simp

end ArtinSoluble.X.CyclicBaseChange₂.Tr
