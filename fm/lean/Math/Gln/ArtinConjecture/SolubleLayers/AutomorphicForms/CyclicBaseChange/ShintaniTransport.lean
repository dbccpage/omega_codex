import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CyclicBaseChange.Defs
import Gln.Functoriality.SmallRank.Assembly.EndTheorems.ImplicationsPart03
noncomputable section
open MeasureTheory Filter Matrix NumberField Topology
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ opR trR)
open scoped SimpleTraceFormula SimpleTraceFormula.SpectralComparison
namespace ArtinSoluble.X.CyclicBaseChange₂
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] {u : Pl F} {w : Pl L} {d n : ℕ} (e : SimpleTraceFormula.LocalCyclicExtension u w d)
  {F' L' : Type} [Field F'] [NumberField F'] [Field L'] [NumberField L'] {u' : Pl F'} {w' : Pl L'} (e' : SimpleTraceFormula.LocalCyclicExtension u' w' d)

structure Same where
  a : Fv F u ≃+* Fv F' u'
  b : Fv L w ≃+* Fv L' w'
  ha : IsHomeomorph a
  hb : IsHomeomorph b
  ι : ∀ x, b (e.ι x) = e'.ι (a x)
  s : ∀ x, b (e.s x) = e'.s (b x)

namespace Move
open SimpleTraceFormula (TwistedOrbitalIntegral₂ IsTwoSidedHaarMeasure LG ElementCentralizer)
open SimpleTraceFormula.SpectralComparison (mv pb)
variable {a : Fv F u ≃+* Fv F' u'} (ha : IsHomeomorph a)

def iso (n : ℕ) : GLv (Fin n) u ≃ₜ* GLv (Fin n) u' where
  toFun := GeneralLinearGroup.map a.toRingHom
  invFun := GeneralLinearGroup.map a.symm.toRingHom
  left_inv _ := Units.ext (Matrix.ext fun _ _ => a.symm_apply_apply _)
  right_inv _ := Units.ext (Matrix.ext fun _ _ => a.apply_symm_apply _)
  map_mul' := map_mul _
  continuous_toFun := AutomorphicRepresentationsGL.glmap_cont ha.continuous
  continuous_invFun := AutomorphicRepresentationsGL.glmap_cont (a.toEquiv.continuous_symm_iff.2 ha.isOpenMap)

def ratio (n : ℕ) : NNReal := ((mv n u).map (iso ha n)).haarScalarFactor (mv n u')
theorem map_mv : (mv n u).map (iso ha n) = ratio ha n • mv n u' := Measure.isMulLeftInvariant_eq_smul _ _

def push (f : GLv (Fin n) u → ℂ) (g : GLv (Fin n) u') : ℂ := ratio ha n • f ((iso ha n).symm g)

theorem locallyConstantCompactSupport_push {f : GLv (Fin n) u → ℂ} (h : IsLocallyConstantCompactSupport₂ f) : IsLocallyConstantCompactSupport₂ (push ha f) :=
  ⟨(h.1.comp_continuous (iso ha n).symm.continuous).comp (ratio ha n • ·),
    (h.2.comp_homeomorph (iso ha n).symm.toHomeomorph).comp_left (g := (ratio ha n • ·)) (smul_zero _)⟩

theorem op_push (ρ : Rp (GLv (Fin n) u')) (f) : opR (mv n u') ρ (push ha f) = opR (mv n u) (pb ρ a) f := by
  refine congrArg Classical.epsilon (funext fun A => propext (forall₂_congr fun l y => Eq.congr_right ?_))
  simp only [push, smul_mul_assoc]
  simp only [NNReal.smul_def]
  rw [integral_smul, ← NNReal.smul_def, ← integral_smul_nnreal_measure, ← map_mv,
    MeasurableEmbedding.integral_map (f := iso ha n) (iso ha n).toHomeomorph.measurableEmbedding]
  simp only [ContinuousMulEquiv.symm_apply_apply]
  rfl

theorem orbitalIntegral_push {T T' : Type} [Group T] [TopologicalSpace T] [MeasurableSpace T] [LG T] [Group T'] [TopologicalSpace T'] [MeasurableSpace T'] [LG T']
    (s : T ≃ₜ* T') (ab : ∀ x y : T', x * y = y * x) (ν : Measure T') [ν.IsHaarMeasure] {i : T →* GLv (Fin n) u} {i' : T' →* GLv (Fin n) u'}
    (hi : IsClosedEmbedding i') (hs : ∀ t, iso ha n (i t) = i' (s t)) {θ : GLv (Fin n) u → GLv (Fin n) u} (θ' : GLv (Fin n) u' →* GLv (Fin n) u')
    (c : Continuous θ') (hθ : ∀ x, iso ha n (θ x) = θ' (iso ha n x)) (δ) (fix : ∀ t, θ' (i' t) = i' t) (cm : ∀ t, iso ha n δ * i' t = i' t * iso ha n δ)
    {φ} (hφ : IsLocallyConstantCompactSupport₂ φ) : TwistedOrbitalIntegral₂ i' ν (mv n u') θ' (iso ha n δ) (push ha φ) = TwistedOrbitalIntegral₂ i (ν.map s.symm) (mv n u) θ δ φ := by
  have := IsTwoSidedHaarMeasure.of_comm' ν ab
  have := IsTwoSidedHaarMeasure.of_comm' (ν.map s.symm) fun x y => s.injective (by rw [map_mul, map_mul, ab])
  have := SimpleTraceFormula.Soft.isTwoSidedHaarMeasure_localGL u' ((mv n u).map (iso ha n))
  have ci : IsClosedEmbedding (iso ha n ∘ i) := (funext hs : iso ha n ∘ i = i' ∘ s) ▸ hi.comp s.toHomeomorph.isClosedEmbedding
  have k := (SimpleTraceFormula.GeometricComparison.transport SimpleTraceFormula.qt ν (mv n u) ((mv n u).map (iso ha n)) i ((iso ha n).toHomeomorph.isClosedEmbedding.of_comp_iff.1 ci) i' hi (iso ha n) s rfl hs
    (fun x => φ ((iso ha n).symm ((θ' x)⁻¹ * iso ha n δ * x)))
    (hφ.1.continuous.comp ((iso ha n).symm.continuous.comp ((c.inv.mul continuous_const).mul continuous_id))).measurable
    fun t x => congrArg (fun y => φ ((iso ha n).symm y)) (by rw [map_mul, fix, mul_assoc, ← mul_assoc (iso ha n δ), cm]; group)).2
  simp only [← hθ, ← map_inv (iso ha n), ← map_mul (iso ha n), ContinuousMulEquiv.symm_apply_apply] at k
  rw [TwistedOrbitalIntegral₂, TwistedOrbitalIntegral₂, k, map_mv, SimpleTraceFormula.qm, SimpleTraceFormula.qm, ENNReal.smul_def, withDensity_smul_measure, integral_smul_measure, ← integral_smul]
  rfl

def cz {G G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G'] (A : G ≃ₜ* G') (γ : G) : ElementCentralizer γ ≃ₜ* ElementCentralizer (A γ) :=
  { A.toHomeomorph.subtype (p := (· ∈ ElementCentralizer γ)) (q := (· ∈ ElementCentralizer (A γ))) fun x => by
      change _ ↔ A x ∈ _
      simp only [Subgroup.mem_centralizer_singleton_iff, ← map_mul, A.injective.eq_iff] with
    map_mul' := fun x y => Subtype.ext (map_mul A x.1 y.1) }

theorem isClosedEmbedding_centralizer_subtype (γ : GLv (Fin n) u) : IsClosedEmbedding (ElementCentralizer γ).subtype := (Set.isClosed_centralizer {γ}).isClosedEmbedding_subtypeVal
theorem lg_centralizer (γ : GLv (Fin n) u) : LG (ElementCentralizer γ) :=
  have := (isClosedEmbedding_centralizer_subtype γ).locallyCompactSpace
  have := (isClosedEmbedding_centralizer_subtype γ).isEmbedding.secondCountableTopology
  have : BorelSpace (ElementCentralizer γ) := Subtype.borelSpace (ElementCentralizer γ : Set (GLv (Fin n) u))
  {}
end Move

namespace Same
open Move
variable {e e'} (m : Same e e')

theorem iso_j (g) : iso m.hb n (e.j n g) = e'.j n (iso m.ha n g) := Units.ext (Matrix.ext fun _ _ => m.ι _)
theorem iso_θ (g) : iso m.hb n (e.θ n g) = e'.θ n (iso m.hb n g) := Units.ext (Matrix.ext fun _ _ => m.s _)
theorem iso_nrm (δ) : iso m.hb n (SimpleTraceFormula.nrm (e.θ n) d δ) = SimpleTraceFormula.nrm (e'.θ n) d (iso m.hb n δ) := by
  rw [SimpleTraceFormula.nrm, map_list_prod, List.map_reverse, List.map_ofFn]
  exact congrArg (fun f => (List.ofFn f).reverse.prod) (funext fun k : Fin d => Function.Semiconj.iterate_right (m.iso_θ (n := n)) k δ)

theorem map_isNorm {x} : IsNorm e x → IsNorm e' (m.a x) := fun ⟨y, h⟩ => ⟨m.b y, by
  rw [← m.ι, ← h, map_prod]
  refine congrArg _ (funext fun i => ?_)
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ', pow_succ']; exact (congrArg e'.s ih).trans (m.s _).symm⟩

theorem push_matches (hn : 0 < n) (hd : 0 < d) {φ : GLv (Fin n) w → ℂ} {f} (h : Matches e φ f) : Matches e' (push m.hb φ) (push m.ha f) := by
  refine ⟨locallyConstantCompactSupport_push _ h.up, locallyConstantCompactSupport_push _ h.down, (iso m.ha n).surjective.forall.2 fun γ s => ?_⟩
  obtain ⟨om, ex⟩ := h.om γ ((Polynomial.separable_map m.a.toRingHom).1 (by rw [← charpoly_map]; exact s))
  have k (δ) : (Commute (iso m.hb n δ) (e'.j n (iso m.ha n γ)) ∧ SimpleTraceFormula.nrm (e'.θ n) d (iso m.hb n δ) = e'.j n (iso m.ha n γ)) ↔
      Commute δ (e.j n γ) ∧ SimpleTraceFormula.nrm (e.θ n) d δ = e.j n γ := by
    rw [← m.iso_j, ← m.iso_nrm, (iso m.hb n).injective.eq_iff, commute_map_iff (iso m.hb n).injective]
  refine ⟨(iso m.hb n).surjective.forall.2 fun δ c N ν _ => ?_, fun ⟨g, z⟩ => ?_⟩
  · have := lg_centralizer γ
    have := lg_centralizer (iso m.ha n γ)
    obtain ⟨j, tp⟩ := SimpleTraceFormula.localTwistedProperness_holds F' L' u' w' d e' n (SimpleTraceFormula.SpectralComparison.mv n u') (SimpleTraceFormula.SpectralComparison.mv n w') hn hd inferInstance inferInstance
    have ab (x y : SimpleTraceFormula.ElementCentralizer (iso m.ha n γ)) : x * y = y * x := Subtype.ext (SimpleTraceFormula.SupercuspidalOrbitalVanishing.elementCentralizer_comm_local hn s _ x.2 _ y.2)
    rw [orbitalIntegral_push m.hb (cz (iso m.ha n) γ) ab ν (i := (e.j n).comp (SimpleTraceFormula.ElementCentralizer γ).subtype) (i' := (e'.j n).comp (SimpleTraceFormula.ElementCentralizer _).subtype) (j.comp (isClosedEmbedding_centralizer_subtype _)) (fun t => m.iso_j t.1) (e'.θ n)
      (AutomorphicRepresentationsGL.glmap_cont (AddMonoidHomClass.isometry_of_norm e'.s e'.ns).continuous) m.iso_θ δ
      (fun t => Units.ext (Matrix.ext fun _ _ => (e'.fix _).2 ⟨_, rfl⟩)) (fun t => (tp _ s _ c N).2.1 _ t.2) h.up,
      om δ ((k δ).1 ⟨c, N⟩).1 ((k δ).1 ⟨c, N⟩).2 _ inferInstance]
    exact congrArg _ (orbitalIntegral_push m.ha (cz (iso m.ha n) γ) ab ν (i := (SimpleTraceFormula.ElementCentralizer γ).subtype) (isClosedEmbedding_centralizer_subtype _) (fun _ => rfl) (θ := id) (.id _) continuous_id (fun _ => rfl) γ
      (fun _ => rfl) (fun t => t.2 _ rfl) h.down).symm
  · refine (ex ⟨(iso m.ha n).symm g, fun o => z ?_⟩).elim fun δ c => ⟨_, (k δ).2 c⟩
    rw [push, map_mul, map_mul, map_inv, ContinuousMulEquiv.symm_apply_apply, o, smul_zero]
end Same

open Move in
variable {e e'} in
theorem Same.shintaniIdentity_transport (m : Same e e') (hn : 0 < n) (hd : 0 < d) {π : Rp (GLv (Fin n) u')} {P : Rp (GLv (Fin n) w')} (g : π.Good) (G : P.Good) (h : ShintaniIdentity e' π P) :
    ShintaniIdentity e (SimpleTraceFormula.SpectralComparison.pb π m.a) (SimpleTraceFormula.SpectralComparison.pb P m.b) := by
  obtain ⟨Λ, T, h⟩ := h
  refine ⟨fun φ => Λ (push m.hb φ), ⟨fun φ ψ p q => ?_, fun c φ p => ?_, fun φ p z => ?_, fun φ x p => ?_⟩, fun φ f M N => ?_⟩
  · exact (congrArg Λ (funext fun _ => smul_add _ _ _)).trans (T.add _ _ (locallyConstantCompactSupport_push m.hb p) (locallyConstantCompactSupport_push m.hb q))
  · exact (congrArg Λ (funext fun _ => smul_comm _ c _)).trans (T.smul c _ (locallyConstantCompactSupport_push m.hb p))
  · exact T.zero _ (locallyConstantCompactSupport_push _ p) ((op_push _ _ _).trans z)
  · refine (congrArg Λ (funext fun y => ?_)).trans (T.inv _ (iso m.hb n x) (locallyConstantCompactSupport_push m.hb p))
    simp only [push, ← m.iso_θ, map_mul, map_inv, ContinuousMulEquiv.symm_apply_apply]
  · refine (h _ _ (m.push_matches hn hd M) ((iso m.ha n).surjective.forall.2 fun x z => ?_)).trans (congrArg SimpleTraceFormula.finiteRankTrace₃ (op_push m.ha π f))
    have k := m.map_isNorm (N x fun o => z (by rw [push, ContinuousMulEquiv.symm_apply_apply, o, smul_zero]))
    rwa [RingEquiv.map_det] at k

end ArtinSoluble.X.CyclicBaseChange₂
