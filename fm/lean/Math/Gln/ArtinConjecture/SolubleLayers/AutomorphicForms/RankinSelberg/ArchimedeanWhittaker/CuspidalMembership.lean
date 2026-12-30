import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.FlathDecomposition.LocalFixedSpaces
open NumberField Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace RamanujanSelberg.CuspFormDictionary
open SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath UnitaryTraceComparison.CuspidalHeckePairing RamanujanSelberg.CuspFormSpectralPairing
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {e : G K n ≃ₜ* GK K n} {φ : GK K n → ℂ} {π π' : Cusp K (Fin n)}

theorem eq_of_eventually_satake_eq (n0 : 0 < n) (h : ∀ᶠ v in cofinite, satR π v = satR π' v) : π = π' := by
  obtain ⟨e, k⟩ := RankinSelbergTheory.Main.isobaric_strong_multiplicity_one K 1 1 (fun _ => n) (fun _ => n) (fun _ => π) (fun _ => π') (fun _ => n0) (fun _ => n0) rfl (by
    filter_upwards [h, (LocalHarmonicAnalysis.flathAll K n π).unr, (LocalHarmonicAnalysis.flathAll K n π').unr] with v e a b
    obtain ⟨-, l, s, t⟩ := satakeLocalComponentProperties_holds K n π v
    obtain ⟨-, l', s', t'⟩ := satakeLocalComponentProperties_holds K n π' v
    obtain ⟨α, p⟩ := s.1 (a _ l)
    obtain ⟨α', p'⟩ := s'.1 (b _ l')
    exact ⟨fun _ => α, fun _ => α', fun _ => p, fun _ => p', by simp only [← t α p, ← t' α' p', e]⟩)
  obtain ⟨_, u⟩ := k 0
  exact LocalHarmonicAnalysis.multiplicityOne₄ K n _ _ u

theorem link_of (he : IsAdelicModelComparison e) (n0 : 0 < n) (cb : Cb φ) {μ D} (pr : PairsWithCuspidal φ π μ D) (h : ∃ ψ ∈ π.fin, ipK μ D φ ψ ≠ 0) : Link (fun g => φ (e g)) π := by
  obtain ⟨B, hS, hB⟩ := spec2 K n φ π μ D n0 cb pr
  replace h : ∃ ψ ∈ π.fin, B φ ψ ≠ 0 := by obtain ⟨ψ, m, h⟩ := h; exact ⟨ψ, m, (hB ψ m.1).trans_ne h⟩
  refine ⟨fun v => ?_, fun τ l hI => ?_⟩
  · simpa only [Ann, map_mul, (isoB K n e he).2.1, funext_iff, e.surjective.forall, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rt, Pi.zero_apply]
      using finV K n φ π B v hS h
  obtain ⟨𝕜, _, j, hj, hi⟩ := FunctionRepresentationPassage.exists_infA_iff_infAt π (jAll K n π) τ
  exact (pairedInfCharTransfer_holds capCalc weak smFam smT K n φ π B 𝕜 j l (π.inf τ) hS h hj ((hi _ _).1 ((infE isoB K n e φ τ l he).1 hI))
    fun ψ hψ => (hi _ _).1 (fin_inf K n π ψ hψ τ)).symm

theorem mem_of_orth {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D N}
    (hD : IsFundamentalDomain Γ D μ) (hΓ : ∀ C : Set H, IsCompact C → (C ∩ Γ).Finite) (hf : μ D < ⊤) (hs : Smoother Γ N μ D) {A} (hA : A ∈ SymplecticTransfer.C2 Γ N μ D)
    {σ₀} (c : ClosedInv Γ N μ D σ₀) (h : ∀ σ, CuspRep Γ N μ D σ → ∀ φ ∈ σ, ∫ g in D, A g * conj (φ g) ∂μ ≠ 0 → σ = σ₀) : A ∈ σ₀ := by
  have hσ := cuspidalL2Space_closed_invariant (𝒩 := N) hD
  have ci := fwd_ci hσ hD c.2.1
  have : CompleteSpace (LocalHarmonicAnalysis.fwd hσ σ₀) := ci.1.completeSpace_coe
  obtain ⟨u, hu, v, hv, e⟩ := (LocalHarmonicAnalysis.fwd hσ σ₀).exists_add_mem_mem_orthogonal (EisensteinContinuation.N.jH hσ ⟨A, hA⟩)
  obtain rfl | v0 := eq_or_ne v 0
  · have : back hσ (LocalHarmonicAnalysis.fwd hσ σ₀) = σ₀ := by apply back_fwd <;> first | assumption | exact c.1
    exact this.le ⟨⟨A, hA⟩, Submodule.mem_comap.2 (by rwa [e, add_zero]), rfl⟩
  obtain ⟨V, le, hV, hc⟩ := exists_cusp hσ hD hΓ hf hs ((lTwoClosureRep hσ hD).cyc_ci v) ((Submodule.ne_bot_iff _).2 ⟨v, (lTwoClosureRep hσ hD).mem_cyc v, v0⟩)
  have no (h : V ≤ Vᗮ) := hV.2.1 (eq_bot_iff.2 ((le_inf le_rfl h).trans V.inf_orthogonal_eq_bot.le))
  have or := le.trans (UnitaryContinuousRep.cyc_le ci.orth hv)
  refine (no (le.trans (UnitaryContinuousRep.cyc_le hV.1.orth ((Vᗮ.add_mem_iff_right (Submodule.IsOrtho.symm or hu)).1 ?_)))).elim
  rw [← e, ← fwd_back hσ hD hΓ hV.1, LocalHarmonicAnalysis.fwd, Submodule.orthogonal_closure, Submodule.mem_orthogonal]
  rintro _ ⟨φ, hφ, rfl⟩
  rw [EisensteinContinuation.N.inner_hilbertEmbedding, ← not_not.1 (mt (h _ hc φ hφ) fun e => no (by rwa [← e, fwd_back hσ hD hΓ hV.1] at or))]
  exact integral_congr_ae ((EisensteinContinuation.N.jH_ae_eq_restrict hσ φ).mono fun y hy => by simp only [hy])

theorem mem_of_sat (he : IsAdelicModelComparison e) (n0 : 0 < n) (c : IsCuspForm fun g => φ (e g)) (h : ∀ᶠ v in cofinite, Sat v (fun g => φ (e g)) (satR π v)) : φ ∈ π.1 := by
  have cb := isoC isoB K n e φ he c
  have key {π' μ D} (pr : PairsWithCuspidal φ π' μ D) (ne) : π' = π := eq_of_eventually_satake_eq n0 (h.mono fun v s => ((linkedFormLocalComparison_holds hkL satakeLocalComponentProperties_holds K n _ π' v (link_of he n0 cb pr ne)).1 _ s).2)
  obtain ⟨π', μ, D, pr, ne⟩ := cuspFormPairsWithCuspidal_holds K n φ n0 cb
  obtain rfl := key pr ne
  obtain ⟨hμ, hD, cr, s, s0, c1, c2⟩ := pr
  obtain ⟨hf, sm⟩ := reductionTheoryStatement_numberField K n μ D hμ hD
  have := WhittakerFunctionals.right_of_lattice μ hD hf
  have : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using hf⟩
  have ct : Continuous (res1 φ) := cb.cont.comp continuous_subtype_val
  have cL : MemLp (res1 φ) 2 (μ.restrict D) := cb.bdd.elim fun C hC => .of_bound ct.aestronglyMeasurable C (.of_forall fun g => hC g.1)
  have cA : res1 φ ∈ SymplecticTransfer.C2 (Γ1 K (Fin n)) (𝒩 K (Fin n)) μ D := ⟨ct, fun γ ⟨γ', e⟩ g => (congrArg (fun x => φ (x * g.1)) e.symm).trans (cb.inv _ _), cL, cb.cusp⟩
  obtain ⟨ψ, m, eq⟩ := mem_of_orth hD Γ1_fin hf sm cA cr.1 fun σ hσ ψ₀ m₀ ne => by
    have cen := centralExponent_map_twistedExtension (K := K) n0 s σ
    have hσ' : CuspRep (Γ1 K (Fin n)) (𝒩 K (Fin n)) μ D ((σ.map (CuspFormSpectralPairing.upS s)).map res1) := (map_restrict_map_twistedExtension s σ).symm ▸ hσ
    rw [← key (π' := ⟨σ.map (CuspFormSpectralPairing.upS s), ⟨s, cen⟩, μ, D, hμ, hD, hσ'⟩) ⟨hμ, hD, hσ', s, s0, cen, c2⟩
      (GT.Spa.fin_ne (K := K) ⟨σ.map (CuspFormSpectralPairing.upS s), ⟨s, cen⟩, μ, D, hμ, hD, hσ'⟩ cen hμ hD hσ' cL (ψ₀ := CuspFormSpectralPairing.upS s ψ₀) ⟨_, m₀, rfl⟩ (by rw [restrict_twistedExtension]; exact ne))]
    exact (map_restrict_map_twistedExtension s σ).symm
  rwa [show φ = ψ from funext fun g => by rw [c2.eq (Submodule.mem_span_singleton_self φ), c1.eq m]; exact congrArg _ (congrFun eq _).symm]

theorem mem_of_link (he : IsAdelicModelComparison e) (n0 : 0 < n) (c : IsCuspForm fun g => φ (e g)) (s : ArtinGalois.Aut.Sph fun g => φ (e g)) (l : Link (fun g => φ (e g)) π) : φ ∈ π.1 :=
  mem_of_sat he n0 c (s.mono fun v ⟨a, s⟩ => ((linkedFormLocalComparison_holds hkL satakeLocalComponentProperties_holds K n _ π v l).1 a s).2 ▸ s)

end RamanujanSelberg.CuspFormDictionary
