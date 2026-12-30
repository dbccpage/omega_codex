import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CyclicBaseChange.OrbitalIntegralTransport
noncomputable section
open MeasureTheory Filter Matrix NumberField Topology
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ opR trR)
open scoped SimpleTraceFormula SimpleTraceFormula.SpectralComparison
namespace ArtinSoluble.X.CyclicBaseChange₂
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] {u : Pl F} {w : Pl L} {d n : ℕ} (e : SimpleTraceFormula.LocalCyclicExtension u w d)

set_option maxHeartbeats 800000 in
theorem exists_matches (hn : 0 < n) (hd : 0 < d) {γ : GLv (Fin n) u} (ell : SimpleTraceFormula.Ell γ) {δ} (c : Commute δ (e.j n γ)) (h : SimpleTraceFormula.nrm (e.θ n) d δ = e.j n γ)
    {U} (hU : U ∈ 𝓝 γ) : ∃ V φ, IsOpen V ∧ IsCompact V ∧ γ ∈ V ∧ V ⊆ U ∧ Matches e φ (V.indicator 1) := by
  have sep : SimpleTraceFormula.Sep γ := (SimpleTraceFormula.conjugationProperFinitePlace_holds F u n hn).2.2.1 γ ell
  have sj := SimpleTraceFormula.Desc.sep_j e sep
  have ej := SimpleTraceFormula.Desc.isClosedEmbedding_baseChangeGL (n := n) e hd
  have cj := ej.continuous
  have cθ := SimpleTraceFormula.Desc.θ_cont (n := n) e
  have cN := SimpleTraceFormula.Desc.nrm_cont cθ d
  have tw x y : SimpleTraceFormula.nrm (e.θ n) d ((e.θ n x)⁻¹ * y * x) = x⁻¹ * SimpleTraceFormula.nrm (e.θ n) d y * x := by rw [SimpleTraceFormula.Desc.nrm_tw, SimpleTraceFormula.Desc.θ_d]
  have cδ {t} (k : Commute t γ) : Commute δ (e.j n t) := OrbitalIntegralTransport.comm hn sj c (k.map _)
  have ct {t} (k : Commute t γ) : Commute t (γ * t ^ d) := k.mul_right (.self_pow ..)
  have Nt {t} (k : Commute t γ) : SimpleTraceFormula.nrm (e.θ n) d (δ * e.j n t) = e.j n (γ * t ^ d) := by
    rw [OrbitalIntegralTransport.nrm_mul (SimpleTraceFormula.Desc.θ_j e t) (cδ k), h, ← map_pow, ← map_mul, (k.pow_left d).eq]
  obtain ⟨A, oA, cA, mA, sub⟩ := OrbitalIntegralTransport.exists_co hU
  obtain ⟨B, oB, cB, mB, -⟩ := OrbitalIntegralTransport.exists_co (γ := δ) univ_mem
  have one : ∀ᶠ t in 𝓝 1, Commute t γ → (∀ x, x⁻¹ * (γ * t ^ d) * x ∈ A ↔ x⁻¹ * γ * x ∈ A) ∧
      ∀ x, (e.θ n x)⁻¹ * (δ * e.j n t) * x ∈ B ↔ (e.θ n x)⁻¹ * δ * x ∈ B := by
    have a (m : ℕ) := (Continuous.tendsto' (f := fun t => (γ * t ^ m, t ^ d)) (by fun_prop) 1 (γ, 1) (by simp)).eventually (OrbitalIntegralTransport.stable hn sep cA cA oA)
    have b (m : ℕ) := (Continuous.tendsto' (f := fun t => (e.j n (γ * t ^ m), e.j n t)) ((cj.comp (by fun_prop)).prodMk cj) 1 (e.j n γ, 1) (by simp)).eventually
      (OrbitalIntegralTransport.stable hn sj (cB.image cN) cB oB)
    filter_upwards [a 0, a d, b 0, b d] with t a0 a1 b0 b1 k
    simp only [pow_zero, mul_one] at a0 b0
    have s {G : Type} [Group G] (y δ t x : G) : y * δ * x * (x⁻¹ * t * x) = y * (δ * t) * x := by group
    exact ⟨fun x => ⟨fun m => (a1 ((ct k).pow_left d) x m _).1 (by rwa [s]), fun m => by rwa [← s, a0 (k.pow_left d) x m]⟩,
      fun x => ⟨fun m => (b1 ((ct k).map _) x ⟨_, m, by rw [tw, Nt k]⟩ _).1 (by rwa [s]), fun m => by rwa [← s, b0 (k.map _) x ⟨_, m, by rw [tw, h]⟩]⟩⟩
  obtain ⟨Ω, oΩ, mΩ, iΩ, hΩ⟩ := OrbitalIntegralTransport.exists_ball e hn hd ell one
  obtain ⟨V, oV, cV, hV⟩ : ∃ V, IsOpen V ∧ IsCompact V ∧ ∀ g, g ∈ V ↔ g ∈ A ∧ e.j n g ∈ Ω :=
    ⟨_, oA.inter (oΩ.preimage cj).2, cA.inter_right (oΩ.preimage cj).1, fun _ => .rfl⟩
  obtain ⟨W, oW, cW, hW⟩ : ∃ W, IsOpen W ∧ IsCompact W ∧ ∀ g, g ∈ W ↔ g ∈ B ∧ SimpleTraceFormula.nrm (e.θ n) d g ∈ Ω :=
    ⟨_, oB.inter (oΩ.preimage cN).2, cB.inter_right (oΩ.preimage cN).1, fun _ => .rfl⟩
  have jΩ x y : e.j n (x⁻¹ * y * x) ∈ Ω ↔ e.j n y ∈ Ω := by rw [map_mul, map_mul, map_inv, iΩ]
  have cz {g : GLv (Fin n) u} (t : SimpleTraceFormula.ElementCentralizer g) : Commute t.1 g := Subgroup.mem_centralizer_singleton_iff.1 t.2
  have i (g : GLv (Fin n) u) : IsClosedEmbedding (SimpleTraceFormula.ElementCentralizer g).subtype := (SimpleTraceFormula.Desc.isClosed_elementCentralizer g).isClosedEmbedding_subtypeVal
  have i' g : IsClosedEmbedding ((e.j n).comp (SimpleTraceFormula.ElementCentralizer g).subtype) := ej.comp (i g)
  have f (t : SimpleTraceFormula.ElementCentralizer γ) x : (t.1 * x)⁻¹ * γ * (t.1 * x) = x⁻¹ * γ * x := by rw [mul_assoc, ← (cz t).left_comm]; group
  have f' (t : SimpleTraceFormula.ElementCentralizer γ) x : (e.θ n (e.j n t * x))⁻¹ * δ * (e.j n t * x) = (e.θ n x)⁻¹ * δ * x := by
    rw [mul_assoc, (cδ (cz t)).left_comm, map_mul, SimpleTraceFormula.Desc.θ_j]; group
  have := OrbitalIntegralTransport.lg_centralizer₃ γ
  obtain ⟨ν, _⟩ : ∃ ν : Measure (SimpleTraceFormula.ElementCentralizer γ), SimpleTraceFormula.IsTwoSidedHaarMeasure ν := ⟨.haar, OrbitalIntegralTransport.unimodular_of_comm₂ (fun a b => Subtype.ext (OrbitalIntegralTransport.comm hn sep (cz a) (cz b))) _⟩
  have ne := OrbitalIntegralTransport.orbitalIntegral_indicator_ne_zero ν (SimpleTraceFormula.SpectralComparison.mv n w) (i' γ) cθ f' oW cW (SimpleTraceFormula.Desc.twistedConjugation_proper e hn hd sep c h) (by
    rw [map_one, inv_one, one_mul, mul_one, hW, h]; exact ⟨mB, mΩ⟩)
  obtain ⟨a, ha⟩ := ne.isUnit.dvd (a := SimpleTraceFormula.TwistedOrbitalIntegral₂ (SimpleTraceFormula.ElementCentralizer γ).subtype ν (SimpleTraceFormula.SpectralComparison.mv n u) id γ (V.indicator 1))
  refine ⟨V, fun y => a * W.indicator 1 y, oV, cV, (hV _).2 ⟨mA, mΩ⟩, fun g m => sub ((hV g).1 m).1,
    ⟨(OrbitalIntegralTransport.locallyConstantCompact_indicator₃ cW oW).1.comp (a * ·), (OrbitalIntegralTransport.locallyConstantCompact_indicator₃ cW oW).2.comp_left (mul_zero a)⟩, OrbitalIntegralTransport.locallyConstantCompact_indicator₃ cV oV, fun g sg => ?_⟩
  by_cases m : e.j n g ∈ Ω
  swap
  · have z x : V.indicator (1 : GLv (Fin n) u → ℂ) (x⁻¹ * g * x) = 0 := Set.indicator_of_notMem (by rw [hV, jΩ]; exact fun h => m h.2) _
    refine ⟨fun y _ k _ _ => ?_, fun ⟨x, n⟩ => (n (z x)).elim⟩
    have z' x : W.indicator (1 : GLv (Fin n) w → ℂ) ((e.θ n x)⁻¹ * y * x) = 0 := Set.indicator_of_notMem (by rw [hW, tw, k, iΩ]; exact fun h => m h.2) _
    simp only [SimpleTraceFormula.TwistedOrbitalIntegral₂, id, z, z', mul_zero, integral_zero]
  obtain ⟨t, b, st, k, rfl⟩ := hΩ g m
  rw [jΩ] at m
  have kg : Commute (γ * t ^ d) γ := .mul_left (.refl _) (k.pow_left d)
  have jc y : e.j n (b⁻¹ * y * b) = (e.j n b)⁻¹ * e.j n y * e.j n b := by rw [map_mul, map_mul, map_inv]
  have c₂ : Commute ((e.θ n (e.j n b))⁻¹ * (δ * e.j n t) * e.j n b) (e.j n (b⁻¹ * (γ * t ^ d) * b)) := by
    simpa only [jc, SimpleTraceFormula.Desc.θ_j, inv_inv] using ((cδ kg).mul_left ((ct k).map (e.j n))).conj (e.j n b)⁻¹
  have h₂ := tw (e.j n b) (δ * e.j n t)
  rw [Nt k, ← jc] at h₂
  refine ⟨fun y cy hy ν' _ => ?_, fun _ => ⟨_, c₂, h₂⟩⟩
  obtain ⟨l, cl, el⟩ := SimpleTraceFormula.Desc.hilbert90_twisted_conj_of_norm_eq e hn hd sg c₂ h₂ cy hy
  obtain ⟨E, hE⟩ := OrbitalIntegralTransport.exists_equiv hn sep sg kg
  have := OrbitalIntegralTransport.lg_centralizer₃ (b⁻¹ * (γ * t ^ d) * b)
  have := OrbitalIntegralTransport.unimodular_of_comm₂ (fun a b => Subtype.ext (OrbitalIntegralTransport.comm hn sg (cz a) (cz b))) ν'
  obtain ⟨r, hr⟩ : ∃ r : NNReal, ν'.map E = r • ν := ⟨_, Measure.isMulLeftInvariant_eq_smul (ν'.map E) ν⟩
  have down := OrbitalIntegralTransport.orbitalIntegral_transport (δ' := b⁻¹ * (γ * t ^ d) * b) ν (SimpleTraceFormula.SpectralComparison.mv n u) (i γ) continuous_id f oV (i _) (map_continuous E).measurable hr b hE fun x => by
    rw [id, id, show x⁻¹ * (b⁻¹ * (γ * t ^ d) * b) * x = (b * x)⁻¹ * (γ * t ^ d) * (b * x) by group]
    simp only [hV, jΩ, (st k).1, m, mΩ]
  have up := OrbitalIntegralTransport.orbitalIntegral_transport (δ' := y) ν (SimpleTraceFormula.SpectralComparison.mv n w) (i' γ) cθ f' oW (i' _) (map_continuous E).measurable hr (e.j n b * l) (fun s => by
    simp only [MonoidHom.comp_apply, Subgroup.subtype_apply]
    rw [(OrbitalIntegralTransport.comm hn (SimpleTraceFormula.Desc.sep_j e sg) cl ((cz s).map (e.j n))).right_comm, ← map_mul, hE, map_mul, mul_assoc]) fun x => by
    rw [show (e.θ n x)⁻¹ * y * x = (e.θ n (e.j n b * l * x))⁻¹ * (δ * e.j n t) * (e.j n b * l * x) by rw [el, map_mul, map_mul]; group]
    simp only [hW, tw, iΩ, (st k).2, Nt k, h, m, mΩ]
  rw [up] at ne
  rw [down, up] at ha
  refine (integral_const_mul a _).trans (mul_right_cancel₀ (right_ne_zero_of_mul ne) ?_)
  rw [one_mul, ha, SimpleTraceFormula.TwistedOrbitalIntegral₂]; ring

end ArtinSoluble.X.CyclicBaseChange₂
