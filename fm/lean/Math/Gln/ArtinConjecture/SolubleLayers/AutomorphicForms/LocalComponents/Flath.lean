import Gln.ArtinConjecture.GaloisFields.Families.Statements.LevelSets
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.SatakeParameters
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.LocalComponents.FlathIsotypic
noncomputable section
namespace ArtinSoluble.X.D9
open NumberField Filter RamanujanSelberg RamanujanSelberg.FiniteVectorLocalAveraging
open AutomorphicRepresentationsGL (Cusp finitePlaceEmbeddingGL)
open SymplecticTransfer (rt IntegralGLSubgroup)
namespace FlathDecomposition
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {φ : GK K n → ℂ} {π : Cusp K (Fin n)} {e : G K n ≃ₜ* GK K n}

theorem exists_fixed {B} (hS : PeterssonProductProperties φ π B) {ψ} (m : ψ ∈ π.fin) (ne : B φ ψ ≠ 0) :
    ∃ χ ∈ π.fin, χ ≠ 0 ∧ ∀ v, ∀ k ∈ IntegralGLSubgroup v (Fin n), tv v k φ = φ → tv v k χ = χ := by
  obtain ⟨D⟩ := LocalHarmonicAnalysis.NumberFieldFlath.dat π
  obtain ⟨J, Jo, hJ⟩ := GT.Bd.lev D LocalHarmonicAnalysis.NumberFieldFlath.tp (φ := ⟨ψ, m.1⟩) m
  let t (u : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) : GK K n → ℂ := rt (MonoidHom.inr _ _ u) ψ
  have lc : IsLocallyConstant t := (IsLocallyConstant.iff_exists_open _).2 fun a =>
    ⟨_, Jo.preimage (continuous_const_mul a⁻¹), by simp, fun b hb => funext fun g => by
      have := hJ (a⁻¹ * b) hb (g * (1, a))
      rwa [mul_assoc, Prod.mk_mul_mk 1 1 a, mul_one, mul_inv_cancel_left] at this⟩
  have : CompactSpace (AutomorphicRepresentationsGL.Loc.Kf K (Fin n)) := isCompact_iff_compactSpace.1 AutomorphicRepresentationsGL.Loc.Kf_compact
  have fin := (lc.comp_continuous (X := AutomorphicRepresentationsGL.Loc.Kf K (Fin n)) continuous_subtype_val).range_finite.sep fun f => f ∈ π.fin ∧ B φ f = B φ ψ
  generalize hO : {f ∈ Set.range _ | f ∈ π.fin ∧ B φ f = B φ ψ} = O at fin
  replace hO := Set.ext_iff.1 hO
  have := fin.fintype
  have : Nonempty O := ⟨ψ, (hO _).1 ⟨⟨1, funext fun g => congrArg ψ (mul_one g)⟩, m, rfl⟩⟩
  have mem (f : O) := (hO _).2 f.2
  refine ⟨∑ f : O, f.1, KFiniteVectors.HarishChandraIrreducibility.mem_FS.1 (sum_mem fun f _ => KFiniteVectors.HarishChandraIrreducibility.mem_FS.2 (mem f).2.1), fun h => ?_, fun v k hk h => ?_⟩
  · have := congrArg (B φ) h
    simp only [map_sum, fun f => (mem f).2.2, Finset.sum_const, map_zero, nsmul_eq_mul] at this
    exact mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) ne this
  have st (f : O) : tv v k f.1 ∈ O := by
    obtain ⟨⟨u, hu⟩, a, b⟩ := mem f
    refine (hO _).1 ⟨⟨⟨_, (LocalHarmonicAnalysis.NumberFieldFlath.mem_KA'.1 (LocalHarmonicAnalysis.NumberFieldFlath.jF_mem_KA_of_integral hk)).2⟩ * u, ?_⟩, tv_mem_fin v k a, ?_⟩
    · rw [← hu]; funext g
      change ψ (g * MonoidHom.inr _ _ ((finitePlaceEmbeddingGL v k).2 * u.1)) = _
      rw [map_mul, ← mul_assoc]; rfl
    · rw [← b, ← hS.inv (finitePlaceEmbeddingGL v k) φ (Submodule.mem_sup_left (Submodule.subset_span ⟨finitePlaceEmbeddingGL v k, h⟩)) _ a.1, ← localRightTranslate_apply, h]; rfl
  rw [map_sum]
  exact Fintype.sum_bijective (fun f : O => (⟨_, st f⟩ : O)) (Finite.injective_iff_bijective.1 fun f g c =>
    Subtype.ext (((tv v).apply_bijective k).1 (congrArg Subtype.val c))) _ _ fun _ => rfl

theorem tv_apply_e (he : IsAdelicModelComparison e) (f : GK K n → ℂ) (v k g) : tv v k f (e g) = f (e (g * finitePlaceEmbedding v k)) := by
  rw [map_mul, (isoB K n e he).2.1]; rfl

theorem down_fixed (hn : 0 < n) (he : IsAdelicModelComparison e) {ψ : G K n → ℂ} (h : IsCuspForm ψ) : ∃ π : Cusp K (Fin n), π.Unitary ∧ Link ψ π ∧
    ∃ χ ∈ π.fin, χ ≠ 0 ∧ ∀ v, ∀ k ∈ KO v n, (∀ g, ψ (g * finitePlaceEmbedding v k) = ψ g) → tv v k χ = χ := by
  obtain ⟨φ, rfl⟩ : ∃ φ : GK K n → ℂ, (fun g => φ (e g)) = ψ := ⟨ψ ∘ e.symm, by simp⟩
  have cb := isoC isoB K n e φ he h
  obtain ⟨π, μ, D, pr, ψ, m, ne⟩ := cuspFormPairsWithCuspidal_holds K n φ hn cb
  obtain ⟨B, hS, hB⟩ := spec2 K n φ π μ D hn cb pr
  rw [← hB ψ m.1] at ne
  obtain ⟨χ, a, b, c⟩ := exists_fixed hS m ne
  have fix (v k) : (∀ g, φ (e (g * finitePlaceEmbedding v k)) = φ (e g)) ↔ tv v k φ = φ := by
    rw [funext_iff, e.surjective.forall]; simp only [tv_apply_e he]
  refine ⟨π, pr.2.2.2.imp fun _ s => ⟨s.1, s.2.1⟩, ⟨fun v hv => ?_, fun τ l hI => ?_⟩, χ, a, b,
    fun v k hk f => c v k ((hkL K n v).1 ▸ hk) ((fix v k).1 f)⟩
  · simp only [fix] at hv
    obtain ⟨y, hy, hA⟩ := finV K n φ π B v hS ⟨ψ, m, ne⟩ hv
    refine ⟨y, hy, fun ι _ c g h => hA ι c g (funext (e.surjective.forall.2 fun x => ?_))⟩
    simpa only [Finset.sum_apply, Pi.smul_apply, ← localRightTranslate_apply, tv_apply_e he, smul_eq_mul, Pi.zero_apply] using h x
  · obtain ⟨𝕜, _, j, hj, hi⟩ := FunctionRepresentationPassage.exists_infA_iff_infAt π (jAll K n π) τ
    exact (pairedInfCharTransfer_holds capCalc weak smFam smT K n φ π B 𝕜 j l (π.inf τ) hS ⟨ψ, m, ne⟩ hj ((hi _ _).1 ((infE isoB K n e φ τ l he).1 hI))
      fun ψ m => (hi _ _).1 (fin_inf K n π ψ m τ)).symm

theorem mem_formSpace_of_kFinite (hn : 0 < n) (he : IsAdelicModelComparison e) {ψ : G K n → ℂ} (hs : ArtinGalois.Aut.Sph ψ) (hU : π.Unitary) (hL : Link ψ π) (m : φ ∈ π.fin) :
    (fun g => φ (e g)) ∈ ArtinGalois.Aut.SatakeSpan ψ := by
  obtain rfl | h0 := eq_or_ne φ 0
  · exact (ArtinGalois.Aut.SatakeSpan ψ).zero_mem
  refine Submodule.subset_span ⟨hs, isoD isoB sanDom K n e φ he (bdd K n π hn hU φ m h0), (ev_fix π m).mono fun v f a ha => ?_⟩
  obtain ⟨s, rfl⟩ := (linkedFormLocalComparison_holds hkL satakeLocalComponentProperties_holds K n ψ π v hL).1 a ha
  obtain ⟨α, hα⟩ := (satakeLocalComponentProperties_holds K n π v).2.2.1.1 s
  rw [(satakeLocalComponentProperties_holds K n π v).2.2.2 α hα]
  refine ⟨by simp, fun k hk g => (tv_apply_e he φ v k g).symm.trans (congrFun (f k ((hkL K n v).1 ▸ hk)) _), fun ϖ hϖ i hi g => ?_⟩
  simp only [hecke, map_mul, (isoB K n e he).2.1]
  exact upH hkL satakeLocalComponentProperties_holds K n π v α hα φ m f ϖ hϖ i hi (e g)

end FlathDecomposition
open FlathDecomposition

theorem existsSphericalCuspVector_of (cen : ArtinGalois.Fam.NonzeroMembersCuspidalSameSpace) : ArtinGalois.Fam.ExistsSphericalCuspVector := fun K _ n φ hn hφ => by
  obtain ⟨π, hU, hL⟩ : ∃ π : Cusp K (Fin n), π.Unitary ∧ Link φ π := down K ⟨n, hn, φ, hφ.1⟩
  obtain ⟨⟨m, _, ψ, hψ⟩, (rfl : m = n), s, -⟩ := up K ⟨⟨n, π⟩, hn, hU⟩
  have sat (w a) (h : (π.loc w).Sph ∧ satR π w = a) : Sat w ψ a := h.2 ▸ s w h.1
  have mem : ψ ∈ ArtinGalois.Aut.SatakeSpan φ := Submodule.subset_span ⟨hφ.2, hψ, .of_forall fun w a h => sat w a ((linkedFormLocalComparison_holds hkL satakeLocalComponentProperties_holds K m φ π w hL).1 a h)⟩
  have cu (ψ a b) := (cen K m φ hn hφ ψ a b).1
  exact ⟨ψ, mem, cu ψ mem hψ.ne, fun w a h => sat w a (ArtinGaloisProofs.StrongMultiplicityOneSatake₂.sat_fwd hn hφ cu π hL w a h)⟩

theorem sphericalVectorOfLocalParameters_holds : ArtinGalois.Fam.SphericalVectorOfLocalParameters := fun cen _ _ => existsSphericalCuspVector_of cen

theorem isotypicOfSameSpace_holds : ArtinGalois.Fam.F8B_lev.IsotypicOfSameSpace := fun cen K _ n φ ψ w σ hn hφ hσ mem ψ0 => by
  obtain ⟨hψ, sp⟩ := cen K n φ hn hφ ψ mem ψ0
  obtain ⟨e, he⟩ := exists_adelicModelComparison K n
  obtain ⟨π, hU, hL, χ, m, χ0, fix⟩ := down_fixed hn he hψ.1
  have back : φ ∈ ArtinGalois.Aut.SatakeSpan ψ := sp ▸ Submodule.subset_span ⟨hφ.2, hφ.1, .of_forall fun _ _ => id⟩
  obtain ⟨E, hE⟩ : ∃ E : σ.V ≃ₗ[ℂ] (π.loc w).Y, ∀ g y, E (σ.π g y) = (π.loc w).π g (E y) := by
    obtain ⟨T, a, b, c⟩ := hσ.2
    exact RegularReciprocity.WeilDeligneComparison₂.loc_link down satakeLocalComponentProperties_holds hkL linkedFormLocalComparison_holds strongMultiplicityOneSatake_holds hn hψ.2 ⟨T, a, b, fun y y0 =>
      ⟨(c y y0).1, ((c y y0).2.and (ArtinGaloisProofs.StrongMultiplicityOneSatake₂.sat_span back)).mono fun _ h a s => h.1 a (h.2 a s)⟩⟩ π hL
  obtain ⟨_, irr⟩ := (satakeLocalComponentProperties_holds K n π w).1.2
  obtain ⟨U, -, -, hχ⟩ := fin_lev π w m
  obtain ⟨⟨j, inj, eqv, range⟩, y, y0, hy⟩ := isotypic (π.loc w).π (tv w) irr (x := χ)
    (Submodule.span_mono (by rintro _ ⟨j, y, a, -, b⟩; exact ⟨j, y, a.2, b⟩) hχ) χ0
  refine ⟨fun S hS f => ⟨LinearMap.funLeft ℂ ℂ e ∘ₗ j ∘ₗ E.toLinearMap,
    (LinearMap.funLeft_injective_of_surjective ℂ ℂ e e.surjective).comp (inj.comp E.injective), fun h y g => ?_,
    fun y => ⟨?_, fun v hv k hk g => ?_⟩⟩, fun S hS f => ⟨E.symm y, by simpa, fun k hk => E.injective ?_⟩⟩
  · change j (E _) (e g) = j (E y) _
    rw [hE, eqv, tv_apply_e he]
  · exact sp ▸ mem_formSpace_of_kFinite hn he hψ.2 hU hL (KFiniteVectors.HarishChandraIrreducibility.mem_FS.1 (range _ (fun g => KFiniteVectors.HarishChandraIrreducibility.mem_FS.2 (tv_mem_fin w g m)) (E y)))
  · have : tv v k (j (E y)) = j (E y) := range (LinearMap.eqLocus (tv v k) LinearMap.id)
      (fun g => (localRightTranslate_comm_of_ne hv k g χ).trans (congrArg _ (fix v k (hS v hk) (f v hv k hk)))) (E y)
    exact (tv_apply_e he (j (E y)) v k g).symm.trans (congrFun this (e g))
  · rw [hE, E.apply_symm_apply, hy k (fix w k (hS hk) (f k hk))]

end ArtinSoluble.X.D9
