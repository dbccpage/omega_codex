import Gln.Functoriality.SmallRank.AutomorphicForms.WhittakerFunctions.Factorisation
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
open NumberField MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace RankinSelbergTheory.WhittakerModels.XArch
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath AutomorphicRepresentationsGL
open Finsupp (linearCombination)

theorem coeff_of_rel {H Y ι : Type} [Group H] [AddCommGroup Y] [Module ℂ Y] (ρ : Representation ℂ H Y)
    (irr : ∀ V : Submodule ℂ Y, (∀ g, ∀ y ∈ V, ρ g y ∈ V) → V = ⊥ ∨ V = ⊤) (N : H → Prop) (χ : H → ℂ) (L : Y →ₗ[ℂ] ℂ)
    (hL : ∀ u, N u → ∀ y, L (ρ u y) = χ u * L y) (uniq : ∀ L' : Y →ₗ[ℂ] ℂ, (∀ u, N u → ∀ y, L' (ρ u y) = χ u * L' y) → ∃ c : ℂ, L' = c • L)
    (y : ι → Y) (s : Finset ι) (F : H → ℂ) (hF : ∀ u, N u → ∀ g, F (u * g) = χ u * F g)
    (rel : ∀ c, (∀ a ∈ s, linearCombination ℂ (ρ · (y a)) c = 0) → linearCombination ℂ F c = 0) : ∃ z, ∀ g, F g = L (ρ g z) := by
  induction s using Finset.induction generalizing F with
  | empty => exact ⟨0, fun g => by simpa using rel (.single g 1)⟩
  | insert a s _ ih =>
    simp only [Finset.forall_mem_insert] at rel
    suffices ∃ t : ℂ, ∀ c, (∀ a ∈ s, linearCombination ℂ (ρ · (y a)) c = 0) → linearCombination ℂ F c = t * L (linearCombination ℂ (ρ · (y a)) c) by
      obtain ⟨t, h⟩ := this
      obtain ⟨z, e⟩ := ih (fun g => F g - t * L (ρ g (y a))) (fun u m g => by simp [hF u m, hL u m]; ring) fun c m => by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum, mul_sub, sub_eq_zero, Finset.mul_sum, mul_left_comm] using h c m
      exact ⟨z + t • y a, by simp [← e]⟩
    obtain ⟨V, hV⟩ : ∃ V : Submodule ℂ (H →₀ ℂ), ∀ c, (∀ a ∈ s, linearCombination ℂ (ρ · (y a)) c = 0) ↔ c ∈ V :=
      ⟨⨅ a ∈ s, (linearCombination ℂ (ρ · (y a))).ker, by simp⟩
    have tr (z : Y) (g : H) (c : H →₀ ℂ) : linearCombination ℂ (ρ · z) (c.mapDomain (g * ·)) = ρ g (linearCombination ℂ (ρ · z) c) := by
      simp [Finsupp.apply_linearCombination, Function.comp_def]
    have st (g : H) {c} (m : c ∈ V) : c.mapDomain (g * ·) ∈ V := (hV _).1 fun a h => by rw [tr, (hV _).2 m a h, map_zero]
    replace tr := tr (y a)
    simp only [hV] at rel ⊢
    generalize linearCombination ℂ (ρ · (y a)) = T at *
    obtain e | e := irr (V.map T) (by rintro g _ ⟨c, m, rfl⟩; exact ⟨_, st g m, tr g c⟩)
    · exact ⟨0, fun c m => by simpa using rel c ⟨e.le ⟨c, m, rfl⟩, m⟩⟩
    obtain ⟨L', h⟩ : linearCombination ℂ F ∘ₗ V.subtype ∈ (T ∘ₗ V.subtype).dualMap.range := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]; exact fun c h => rel c ⟨h, c.2⟩
    replace h {c} (m : c ∈ V) : L' (T c) = linearCombination ℂ F c := LinearMap.congr_fun h ⟨c, m⟩
    obtain ⟨t, rfl⟩ := uniq L' fun u hu z => by
      obtain ⟨c, m, rfl⟩ := e.ge (Submodule.mem_top (x := z))
      rw [← tr, h m, h (st u m), Finsupp.linearCombination_mapDomain]
      simp [Finsupp.linearCombination_apply, hF u hu, Finsupp.mul_sum, mul_left_comm]
    exact ⟨t, fun c m => (h m).symm⟩

theorem exists_rel {H G1 G2 Y : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H] [Group G1] [TopologicalSpace G1] [Group G2]
    [TopologicalSpace G2] [IsTopologicalGroup G2] {j1 : G1 →* H} {j2 : G2 →* H} {f : Gen2 j1 j2} {E : UnitaryContinuousRep H} {E1 ip} (P : FlathSmoothTensorDecomposition f E E1 ip)
    [AddCommGroup Y] [Module ℂ Y] (ρ : Representation ℂ G2 Y) (sm : Smooth ρ) (irr : Irred ρ) (T : Y →ₗ[ℂ] E.E) (ne : T ≠ 0)
    (eqv : ∀ h y, T (ρ h y) = E.ρ (j2 h) (T y)) {x} (hx : ∀ᶠ h in 𝓝 1, E.ρ (j2 h) x = x) :
    ∃ (m : ℕ) (y : Fin m → Y), ∀ c, (∀ a, linearCombination ℂ (ρ · (y a)) c = 0) → linearCombination ℂ (fun g => E.ρ (j2 g) x) c = 0 := by
  obtain ⟨e, he⟩ := P.iso Y ρ sm irr T ne eqv
  obtain ⟨x, rfl⟩ : ∃ y : LocalHarmonicAnalysis.OpenFixedVectors E j2, y.1 = x := ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨m, u, κ, -, hκ, -, sum⟩ := P.span {x}
  refine ⟨m, fun a => e.symm (κ a x), fun c h => (Finsupp.apply_linearCombination ℂ (LocalHarmonicAnalysis.OpenFixedVectors E j2).subtype (SmoothVectorRep E j2 · x) c).symm.trans
    ((sum _ (Submodule.sum_smul_mem _ _ fun g _ => Submodule.subset_span ⟨g, x, by simp, rfl⟩)).symm.trans (Finset.sum_eq_zero fun a _ => ?_))⟩
  have : κ a (∑ g ∈ c.support, c g • SmoothVectorRep E j2 g x) = 0 := by
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, he, hκ, e.apply_symm_apply, map_zero] using congrArg e (h a)
  exact congrArg (·.1 (u a)) this

set_option maxHeartbeats 800000 in
theorem mem_whittakerModel_of_equivariant {K : Type} [Field K] [NumberField K] {n : ℕ} {π : Cusp K (Fin n)} (hn : 0 < n) (hu : π.Unitary) {v : Pl K}
    {ψ : AddChar (AdelicSymplecticBasics.Fv K v) Circle} (cψ : Continuous ψ) (ne : ψ ≠ 1) {φ} (m : φ ∈ π.1) (sm : ∀ᶠ k in 𝓝 1, rt (finitePlaceEmbeddingGL v k) φ = φ)
    (l : π.1 →ₗ[ℂ] ℂ) {F : AutomorphicComparison.GLv (Fin n) v → ℂ} (e : ∀ g, F g = l ⟨_, π.rinv (finitePlaceEmbeddingGL v g) _ m⟩)
    (hF : ∀ u, UniT u → ∀ g, F (u * g) = ψ (supA u.val) * F g) : F ∈ Wh (π.loc v) ψ := by
  obtain ⟨⟨good, T, T0, Tm, Te⟩, -⟩ := loc_spec π v
  obtain ⟨L, hL, uniq⟩ : ∃ L, MirabolicRankinSelberg.IsWhittakerFunctionalGL (π.loc v).π ψ L ∧ ∀ L', MirabolicRankinSelberg.IsWhittakerFunctionalGL (π.loc v).π ψ L' → ∃ c : ℂ, L' = c • L := by
    by_cases! h : ∀ L, MirabolicRankinSelberg.IsWhittakerFunctionalGL (π.loc v).π ψ L → L = 0
    · exact ⟨0, by simp [MirabolicRankinSelberg.IsWhittakerFunctionalGL], fun L k => ⟨0, by simp [h L k]⟩⟩
    · obtain ⟨L, a, b⟩ := h; exact ⟨L, a, fun _ k => MirabolicRankinSelberg.whittaker_functional_unique cψ ne good.1 good.2 a k b⟩
  obtain ⟨E, i, W, M⟩ : ∃ (E : URep (G K n)) (i : π.1 →ₗ[ℂ] E.E) (W : _), Md true .haar E i W := let ⟨_, _, _, M⟩ := exists_archimedeanWhittakerModel hn hu true .haar; ⟨_, _, _, M⟩
  obtain ⟨μ, _, ca⟩ := M.compactApproximateIdentity₂
  obtain ⟨⟨E1, hE⟩, k⟩ := unitaryFlathProperty_holds _ _ _ _ (isLocalProductRight_finitePlace v) E μ ca
  obtain ⟨ip, P⟩ := k E1 (GlobalFlathSymplectic.hom_ne_bot_of_multiplicitySpace_ne_bot hE)
  obtain ⟨r, y, rel⟩ := exists_rel P (π.loc v).π good.1 good.2 (i ∘ₗ T.codRestrict _ Tm)
    (fun z => T0 (LinearMap.ext fun y => congrArg Subtype.val (M.inj ((LinearMap.congr_fun z y).trans i.map_zero.symm))))
    (fun h y => (congrArg i (Subtype.ext (Te h y))).trans (M.eqv (finitePlaceEmbeddingGL v h) ⟨_, Tm y⟩)) (x := i ⟨φ, m⟩)
    (sm.mono fun k h => (M.eqv _ _).symm.trans (congrArg i (Subtype.ext h)))
  obtain ⟨rp, hr⟩ := M.rp
  refine ⟨L, hL, (coeff_of_rel _ good.2.2 _ _ L hL uniq y .univ F hF fun c h => ?_).imp fun _ => funext⟩
  rw [show F = (l ∘ₗ rp) ∘ fun g => E.ρ (finitePlaceEmbeddingGL v g) (i ⟨φ, m⟩) by ext g; simp only [Function.comp, LinearMap.comp_apply, ← M.eqv, hr, e], ← Finsupp.apply_linearCombination]
  exact (congrArg _ (rel c fun a => h a (Finset.mem_univ a))).trans (map_zero _)

end RankinSelbergTheory.WhittakerModels.XArch
