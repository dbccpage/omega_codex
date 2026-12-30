import Gln.GaussianModel.ArthurParameters.Spectrum.Reductive.CoverHecke
import Gln.GaussianModel.ArthurParameters.Spectrum.Reductive.FibreIntegral

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Split
open Matrix NumberField IsDedekindDomain MeasureTheory _root_.ArthurParameters.Spectrum
open GaussianFoundations.Ideles renaming ev → evAt
open scoped AdeleRing ENNReal
variable {ι κ n m E : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Field E] [NumberField E] {C : Cartan ι} {D : Datum C κ} (G : Split D n) (F : Chevalley C m) (v : HeightOneSpectrum (𝓞 E))

instance : BorelSpace (G.Space E) := ⟨rfl⟩

def orbitMap : (G.cover F).Space E → G.Space E := Quotient.map' (G.proj F) fun x y h => by
  rw [QuotientGroup.leftRel_apply] at h ⊢
  rw [← map_inv, ← map_mul]
  exact G.proj_mem F _ h

theorem orbitMap_smul (s : (G.cover F).points 𝔸[E]) (ω : (G.cover F).Space E) : G.orbitMap F (s • ω) = G.proj F s • G.orbitMap F ω :=
  QuotientGroup.induction_on ω fun x => congrArg QuotientGroup.mk (map_mul (G.proj F) s x)

theorem continuous_proj : Continuous (G.proj F (R := 𝔸[E])) := by
  have : Continuous fun x => (G.proj F (R := 𝔸[E]) x).1.1 := (Units.continuous_val.comp continuous_subtype_val).matrix_submatrix Sum.inl Sum.inl
  exact continuous_induced_rng.2 (Units.continuous_iff.2 ⟨this, this.comp continuous_inv⟩)

theorem continuous_tor : Continuous (G.tor (R := 𝔸[E])) := by
  have (a : n) : Continuous fun z : κ → 𝔸[E]ˣ => ∏ k, z k ^ G.wt a k := by fun_prop
  exact continuous_induced_rng.2 (Units.continuous_iff.2 ⟨(continuous_pi fun a => Units.continuous_val.comp (this a)).matrix_diagonal,
    (continuous_pi fun a => Units.continuous_coe_inv.comp (this a)).matrix_diagonal⟩)

theorem measurable_orbitMap : Measurable (G.orbitMap F (E := E)) := Continuous.measurable ((G.continuous_proj F).quotient_map' _)

theorem place_proj (x) : G.proj F ((G.cover F).place v x) = G.place v (G.proj F x) :=
  Subtype.ext (Units.ext (Matrix.ext fun a b => by simp [place, proj_apply, Chevalley.coe_place, Arithmetic.matrixAt_apply]))

def unitsAt : Subgroup 𝔸[E]ˣ := ((v.adicCompletionIntegers E).toSubmonoid.comap (evAt v : 𝔸[E] →+* _)).units

set_option maxHeartbeats 800000 in
theorem exists_commute (t : κ → unitsAt v) : ∃ k ∈ G.integral v, ∃ a : G.points 𝔸[E],
    G.tor (R := 𝔸[E]) (t ·) = G.place v k * a ∧ ∀ x, Commute a (G.place v x) := by
  let z (k : κ) : (v.adicCompletionIntegers E)ˣ := .mkOfMulEqOne ⟨_, (t k).2.1⟩ ⟨_, (t k).2.2⟩ (Subtype.ext (map_mul_eq_one (evAt v) (t k).1.mul_inv))
  let k := G.tor fun k => Units.map (evAt v).toMonoidHom (t k).1
  have mem : k ∈ G.integral v := ⟨_, (G.tor z).2, (G.map_torus _ _).trans (congrArg G.torus (funext fun _ => Units.ext rfl))⟩
  refine ⟨k, mem, (G.place v k)⁻¹ * G.tor (R := 𝔸[E]) (t ·), by rw [mul_inv_cancel_left], fun x => Subtype.ext ?_⟩
  have e : GeneralLinearGroup.map (evAt v) (G.torus (R := 𝔸[E]) (t ·)) = k.1 := G.map_torus _ _
  change (matrixAt v k.1)⁻¹ * G.torus _ * matrixAt v x.1 = matrixAt v x.1 * ((matrixAt v k.1)⁻¹ * G.torus _)
  refine Arithmetic.ext_adeles (by simp) fun w => ?_
  obtain rfl | ne := eq_or_ne w v
  exacts [by simp [e], by simp [ne]]

theorem exists_orbit (x : G.Space E) : ∃ (t : κ → unitsAt v) (ω : (G.cover F).Space E), G.tor (R := 𝔸[E]) (t ·) • G.orbitMap F ω = x := by
  have split (z : 𝔸[E]ˣ) : ∃ γ : Eˣ, z⁻¹ * Units.map (algebraMap E 𝔸[E]) γ ∈ unitsAt v := by
    obtain ⟨γ, e⟩ := v.valuation_surjective E (Valued.v (evAt v z.1))
    have z0 : evAt v z.1 ≠ 0 := (z.isUnit.map _).ne_zero
    have : Valued.v (evAt v (algebraMap E 𝔸[E] γ)) = Valued.v (evAt v z.1) := (v.valuedAdicCompletion_eq_valuation' γ).trans e
    have mem {u : 𝔸[E]ˣ} (h : Valued.v (evAt v u.1) = 1) : u ∈ unitsAt v := ⟨h.le, show Valued.v (evAt v u⁻¹.1) ≤ 1 by simp [h]⟩
    exact ⟨.mk0 γ (by rintro rfl; simp [eq_comm (a := (0 : WithZero _)), z0] at e), mem <| by
      simp only [Units.val_mul, map_mul, map_units_inv, map_inv₀, Units.coe_map, Units.val_mk0, MonoidHom.coe_coe, this]
      exact inv_mul_cancel₀ (by simpa)⟩
  choose γ mem using split
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨z, s, e⟩ := G.exists_factors F x⁻¹
  obtain ⟨r, f⟩ := G.exists_conj F (z⁻¹ * fun k => Units.map (algebraMap E 𝔸[E]) (γ (z k))) s⁻¹
  refine ⟨fun k => ⟨_, mem (z k)⟩, r, (congrArg QuotientGroup.mk f.symm).trans ?_⟩
  rw [map_mul, ← mul_assoc, map_inv, map_inv, ← _root_.mul_inv_rev, e, inv_inv]
  exact QuotientGroup.mk_mul_of_mem _ ⟨_, (G.tor fun k => γ (z k)).2, G.map_torus _ _⟩

set_option maxHeartbeats 800000 in
theorem exists_fibre (μ : Measure (G.Space E)) [SigmaFinite μ] [SMulInvariantMeasure (G.points 𝔸[E]) _ μ] {f f' : G.Space E → ℝ≥0∞}
    (p : Measurable f) (q : Measurable f') (lt : ∫⁻ x, f x ∂μ < ∫⁻ x, f' x ∂μ) :
    ∃ k ∈ G.integral v, ∃ a, (∀ x, Commute a (G.place v x)) ∧
      ∫⁻ ω, f (G.place v k • a • G.orbitMap F ω) ∂(G.cover F).measure E < ∫⁻ ω, f' (G.place v k • a • G.orbitMap F ω) ∂(G.cover F).measure E := by
  contrapose! lt
  let _ : MeasurableSpace (G.points 𝔸[E]) := borel _
  have : BorelSpace (G.points 𝔸[E]) := ⟨rfl⟩
  let _ : MeasurableSpace (κ → unitsAt v) := borel _
  have : BorelSpace (κ → unitsAt v) := ⟨rfl⟩
  have closed := (Valued.isClosed_valuationSubring (v.adicCompletion E)).preimage (GaussianFoundations.Ideles.continuous_ev v)
  have : LocallyCompactSpace (unitsAt v) :=
    ((closed.preimage Units.continuous_val).inter (closed.preimage Units.continuous_coe_inv)).locallyCompactSpace
  have units (M : Type) [Monoid M] [TopologicalSpace M] [SecondCountableTopology M] : SecondCountableTopology Mˣ :=
    have := (MulOpposite.opHomeomorph (M := M)).symm.secondCountableTopology
    Units.isEmbedding_embedProduct.secondCountableTopology
  have : SecondCountableTopology (Matrix n n 𝔸[E]) := inferInstanceAs (SecondCountableTopology (n → n → 𝔸[E]))
  have : SecondCountableTopology (unitsAt v) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology (G.points 𝔸[E]) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  refine lintegral_le_of_fibres (φ := G.proj F (R := 𝔸[E])) (τ := G.tor.comp ((unitsAt v).subtype.compLeft κ)) .haar .haar ((G.cover F).measure E) μ
    (G.continuous_proj F).measurable (G.continuous_tor.comp (continuous_pi fun k => continuous_subtype_val.comp (continuous_apply k))).measurable
    (G.measurable_orbitMap F) (G.orbitMap_smul F) (fun s _ => G.exists_conj F _ s) (G.exists_orbit F v) q p fun t => ?_
  obtain ⟨k, hk, a, e, comm⟩ := G.exists_commute v t
  simpa only [smul_smul, ← e] using! lt k hk a comm

end ArthurParameters.Split
