import Gln.Functoriality.SmallRank.Statements.CuspForms.Defs
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
import Gln.Functoriality.SmallRank.RealGroups.Capelli.Transport
import Gln.Functoriality.SmallRank.AutomorphicForms.ArthurClozel.InfinitesimalCharacters
section
open NumberField Matrix Complex
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg.CapelliAlongHomomorphism
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.Loc
open SymplecticTransfer (rt)
section
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {H : Type} [Group H]
theorem core {j : GLFin n 𝕜 →* H} (V : Submodule ℂ (H → ℂ)) {M P : Submodule ℂ (GLFin n 𝕜 → ℂ)} (hM : IsIrreducibleAdmissibleLieKModule M) (hP : IsGK P)
    (hm : Maps (MonoidHom.id _) P M) {T} (hT : IsGKModuleMap j M V T) {φ : H → ℂ} (hφ : φ ∈ M.map T) :
    ∃ T', IsGKModuleMap j P V T' ∧ φ ∈ P.map T' := by
  obtain ⟨S, hS, f₁, hf₁, hne⟩ := hm
  have hd : ∀ f ∈ P, ∀ X, lieDerivativeAlong (MonoidHom.id _) X (S f) = S (lieDerivativeAlong (MonoidHom.id _) X f) :=
    fun f hf X => funext fun g => ((hS f hf).2.2 X g).deriv
  have hQ : IsGK (P.map S) := by
    rintro _ ⟨f, hf, rfl⟩
    have h := hM.1 (S f) (hS f hf).1
    exact ⟨h.1, h.2.1, fun k hk => ⟨rt k f, (hP f hf).2.2.1 k hk, (hS f hf).2.1 k hk⟩,
      fun X => ⟨_, (hP f hf).2.2.2 X, (hd f hf X).symm⟩⟩
  have hQM : P.map S ≤ M := Submodule.map_le_iff_le_comap.2 fun f hf => (hS f hf).1
  obtain ⟨y, hy, rfl⟩ := hφ
  rcases hM.2.2.1 _ hQM hQ with h | h
  · exact absurd ((Submodule.mem_bot ℂ).1 (h ▸ Submodule.mem_map_of_mem hf₁)) hne
  obtain ⟨f₂, hf₂, rfl⟩ := h.symm ▸ hy
  refine ⟨T ∘ₗ S, fun f hf => ⟨(hT _ (hS f hf).1).1, fun k hk => ?_, fun X g => ?_⟩, f₂, hf₂, rfl⟩
  · rw [LinearMap.comp_apply, (hS f hf).2.1 k hk]
    exact (hT _ (hS f hf).1).2.1 k hk
  · have h2 := (hT _ (hS f hf).1).2.2 X g
    rw [hd f hf X] at h2
    exact h2
end
section
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem ex_ne (π : Cusp K (Fin n)) {S : Set (GK K n → ℂ)} (h : π.fin ⊆ Submodule.span ℂ S) : ∃ φ ∈ S, φ ≠ 0 := by
  obtain ⟨ψ, hψ, h0⟩ := (LocalHarmonicAnalysis.flathAll K n π).ne
  by_contra hc
  refine h0 ((Submodule.mem_bot ℂ).1 (Submodule.span_le.2 ?_ (h hψ)))
  exact fun φ hφ => (Submodule.mem_bot ℂ).2 (by_contra fun z => hc ⟨φ, hφ, z⟩)
end
theorem stdS : KFiniteSpannedByStandardModules := by
  intro K _ _ n π
  refine ⟨fun w => ?_, fun w => ?_⟩
  · obtain ⟨M, m0, m1, m2⟩ := LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanFlathFactors.flR π w
    obtain ⟨φ0, ⟨β, a, ε, hc, ha, -, hm⟩, -⟩ := LocalHarmonicAnalysis.Lr.G.twR LocalHarmonicAnalysis.langlandsUnitaryReal₂ m0
    have gk : IsGK (realStandardModule β a ε) := realStandardModule_eq_span β a ε ▸ isLieKModule_span_standard
    have hpar : π.parR w = Finset.univ.val.map a := by
      obtain ⟨φ, ⟨T, hT, -, hφ⟩, h0⟩ := ex_ne π m2
      obtain ⟨T', hT', f, hf, rfl⟩ := core π.1 m1 gk hm hT hφ
      exact ((LocalHarmonicAnalysis.parR_iff π w _).1 ⟨β, a, ε, hc, ha, rfl, T', hT', f, hf, h0⟩).symm
    refine m2.trans (Submodule.span_mono ?_)
    rintro φ ⟨T, hT, -, hφ⟩
    obtain ⟨T', hT', hφ'⟩ := core π.1 m1 gk hm hT hφ
    exact ⟨β, a, ε, T', hc, hpar, gk, hT', hφ'⟩
  · obtain ⟨M, m0, m1, m2⟩ := LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanFlathFactors.flC π w
    obtain ⟨φ0, ⟨a, ha, -, hm⟩, -⟩ := LocalHarmonicAnalysis.Lr.G.twC LocalHarmonicAnalysis.langlandsUnitaryComplex₂ m0
    have gk : IsGK (Submodule.span ℂ (principalSeriesKFinite fun i => chC (a i).1 (a i).2)) := isGK_span_prin
    have hpar : π.parC w = Finset.univ.val.map a := by
      obtain ⟨φ, ⟨T, hT, -, hφ⟩, h0⟩ := ex_ne π m2
      obtain ⟨T', hT', f, hf, rfl⟩ := core π.1 m1 gk hm hT hφ
      exact ((LocalHarmonicAnalysis.parC_jC_iff_eq π w _).1 ⟨a, ha, rfl, T', hT', f, hf, h0⟩).symm
    refine m2.trans (Submodule.span_mono ?_)
    rintro φ ⟨T, hT, -, hφ⟩
    obtain ⟨T', hT', hφ'⟩ := core π.1 m1 gk hm hT hφ
    exact ⟨a, T', hpar, gk, hT', hφ'⟩
section conj
variable {n : ℕ} {H : Type} [Group H]
theorem cc (g : GLFin n ℂ) : cj n (cj n g) = g := conjGL_conjGL₃ g
theorem cKU {k : GLFin n ℂ} (h : k ∈ UnitaryMaximalCompact ℂ (Fin n)) : cj n k ∈ UnitaryMaximalCompact ℂ (Fin n) := conjGL_mem_unitaryMaximalCompact h
theorem cEx (X : SquareMatrix₇ n ℂ) : ∃ Y, ∀ t, cj n (matrixExpGL X t) = matrixExpGL Y t := exists_conjGL_expG_eq X
def L (n : ℕ) : (GLFin n ℂ → ℂ) →ₗ[ℂ] (GLFin n ℂ → ℂ) := LinearMap.funLeft ℂ ℂ (cj n)
theorem L_apply (f : GLFin n ℂ → ℂ) (g) : L n f g = f (cj n g) := rfl
theorem LL (f : GLFin n ℂ → ℂ) : L n (L n f) = f := funext fun g => by simp only [L_apply, cc]
theorem lie_L (f : GLFin n ℂ → ℂ) {X Y} (hY : ∀ t, cj n (matrixExpGL X t) = matrixExpGL Y t) :
    lieDerivativeAlong (MonoidHom.id _) X (L n f) = L n (lieDerivativeAlong (MonoidHom.id _) Y f) := funext fun g => by
  show deriv (fun t : ℝ => f (cj n (g * matrixExpGL X t))) 0 = deriv (fun t : ℝ => f (cj n g * matrixExpGL Y t)) 0
  simp only [map_mul, hY]
theorem rt_L_eq_L_rt_cj (f : GLFin n ℂ → ℂ) (k) : rt k (L n f) = L n (rt (cj n k) f) := funext fun g => by
  simp only [rt, L_apply, map_mul]
theorem isGK_map_L {M : Submodule ℂ (GLFin n ℂ → ℂ)} (hM : IsGK M) : IsGK (M.map (L n)) := by
  rintro _ ⟨f, hf, rfl⟩
  have h := hM f hf
  refine ⟨smoothG_comp h.1 fun a b => ⟨fun x => RCLike.conjCLE (x a b), by fun_prop, fun _ => rfl⟩,
    finiteUnder_semilinear_map h.2.1 (L n) fun k hk => ⟨_, cKU hk, 1, by rw [one_smul, rt_L_eq_L_rt_cj]⟩,
    fun k hk => ⟨_, h.2.2.1 _ (cKU hk), (rt_L_eq_L_rt_cj f k).symm⟩, fun X => ?_⟩
  obtain ⟨Y, hY⟩ := cEx X
  exact ⟨_, h.2.2.2 Y, (lie_L f hY).symm⟩
theorem map_L {j : GLFin n ℂ →* H} {V : Submodule ℂ (H → ℂ)} {M : Submodule ℂ (GLFin n ℂ → ℂ)} {T} (hT : IsGKModuleMap j M V T) :
    IsGKModuleMap (j.comp (cj n)) (M.map (L n)) V (T ∘ₗ L n) := by
  rintro _ ⟨f, hf, rfl⟩
  have e (f') : (T ∘ₗ L n) (L n f') = T f' := by rw [LinearMap.comp_apply, LL]
  refine ⟨by rw [e]; exact (hT f hf).1, fun k hk => ?_, fun X g => ?_⟩
  · rw [e, rt_L_eq_L_rt_cj, e]
    exact (hT f hf).2.1 _ (cKU hk)
  · obtain ⟨Y, hY⟩ := cEx X
    rw [lie_L f hY, e, e]
    simp only [MonoidHom.comp_apply, hY]
    exact (hT f hf).2.2 Y g
end conj
theorem continuous_conjGL (n : ℕ) : Continuous (cj n) :=
  Continuous.units_map _ (continuous_id.matrix_map (continuous_star (R := ℂ)))
theorem jAll : ArchimedeanEmbeddingConditions := by
  intro K _ _ n π
  have F := LocalHarmonicAnalysis.flathAll K n π
  refine ⟨fun w => ⟨LocalHarmonicAnalysis.NumberFieldFlath.continuous_realPlaceEmbedding₂ w, ?_⟩, fun w => ⟨⟨LocalHarmonicAnalysis.NumberFieldFlath.continuous_complexPlaceEmbedding w, ?_⟩, (LocalHarmonicAnalysis.NumberFieldFlath.continuous_complexPlaceEmbedding w).comp (continuous_conjGL n), ?_⟩⟩
  · obtain ⟨M, m1, m2⟩ := F.re w
    exact m2.trans (Submodule.span_mono fun φ ⟨T, a, b, c⟩ => ⟨M, T, m1.1, a, b, c⟩)
  · obtain ⟨M, m1, m2⟩ := F.co w
    exact m2.trans (Submodule.span_mono fun φ ⟨T, a, b, c⟩ => ⟨M, T, m1.1, a, b, c⟩)
  · obtain ⟨M, m1, m2⟩ := F.co w
    refine m2.trans (Submodule.span_mono ?_)
    rintro φ ⟨T, a, b, y, hy, rfl⟩
    refine ⟨M.map (L n), T ∘ₗ L n, isGK_map_L m1.1, map_L a, ?_, L n y, ⟨y, hy, rfl⟩, ?_⟩
    · rintro _ ⟨f, hf, rfl⟩
      rw [LinearMap.comp_apply, LL]
      exact b f hf
    · rw [LinearMap.comp_apply, LL]
end RamanujanSelberg.CapelliAlongHomomorphism
end
end
section
open NumberField Matrix Complex
open scoped ContDiff
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg.CapelliAlongHomomorphism
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open SymplecticTransfer (rt)
section
variable {n : ℕ} {H : Type} [Group H]
theorem smoothAt_comp_conjGL {j : GLFin n ℂ →* H} {φ : H → ℂ} (h : SmoothAt j φ) : SmoothAt (j.comp (cj n)) φ := fun g => by
  obtain ⟨Φ, a, b⟩ := h g
  refine ⟨fun x => Φ fun p q => RCLike.conjCLE (x p q), a.comp (contDiffOn_pi.2 fun p => contDiffOn_pi.2 fun q => by fun_prop) ?_,
    fun x => b (cj n x)⟩
  intro x hx
  have e := RingHom.map_det (starRingEnd ℂ) (Matrix.of x)
  have h0 : starRingEnd ℂ (Matrix.of x).det ≠ 0 := (map_ne_zero _).2 hx
  rw [e] at h0
  exact h0
theorem exR (β : SymplecticTransfer.Blocks n) (a : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (ε : Fin β.r → ℕ) (a0 : ∀ i, Fintype.card (β.B i) = (a i).1.dim) :
    ∃ (e : Fin n → ℕ) (u : Fin n → ℂ), realInducingCharacter β a ε = (fun i => chR (e i) (u i)) ∧
      Finset.univ.val.map u = pz (restrictRealParameterToComplex (Finset.univ.val.map a)) := by
  have hs : ∀ i, ∃ e : ℕ, realInducingCharacter β a ε i = chR e ((fun x : ℤ × ℂ => x.2 + (x.1 : ℂ) / 2) (ArchimedeanBaseChange.WW β a (fun _ => true) i)) := fun i => by
    rcases hh : a (β.blk i) with ⟨c | c, x⟩
    · exact ⟨c.1.toNat, by simp [realInducingCharacter, ArchimedeanBaseChange.WW, hh]⟩
    · by_cases hb : ∃ b, i < b ∧ β.blk b = β.blk i
      · exact ⟨(c.1 : ℕ) + 1 + ε (β.blk i), by simp [realInducingCharacter, ArchimedeanBaseChange.WW, hh, hb]⟩
      · refine ⟨ε (β.blk i), ?_⟩
        simp only [realInducingCharacter, ArchimedeanBaseChange.WW, hh, if_neg hb]
        simp [hb, sub_eq_add_neg, neg_div]
  choose e h using hs
  refine ⟨e, _, funext h, ?_⟩
  rw [← ArchimedeanBaseChange.map_WW_eq_resRC (fun _ => true) a0, pz, Multiset.map_map]
  rfl
theorem prod_map (u : Fin n → ℂ) (z : ℂ) : ((Finset.univ.val.map u).map (z + ·)).prod = ∏ a, (z + u a) := by
  rw [Multiset.map_map]; rfl
theorem holomorphicExponents_map (a : Fin n → ℤ × ℂ) : pz (Finset.univ.val.map a) = Finset.univ.val.map fun i => (a i).2 + ((a i).1 : ℂ) / 2 := by
  rw [pz, Multiset.map_map]; rfl
theorem antiholomorphicExponents_map (a : Fin n → ℤ × ℂ) : antiholomorphicExponents (Finset.univ.val.map a) = Finset.univ.val.map fun i => (a i).2 - ((a i).1 : ℂ) / 2 := by
  rw [antiholomorphicExponents, Multiset.map_map]; rfl
theorem card_map' (u : Fin n → ℂ) : (Finset.univ.val.map u).card = n := by simp
end
section
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem fin_of {𝕜 : Type} [RCLike 𝕜] (C : CapCalc) (j : GLFin n 𝕜 →* GK K n) (l : Multiset ℂ) (π : Cusp K (Fin n))
    {S : Set (GK K n → ℂ)} (s : π.fin ⊆ Submodule.span ℂ S) (hc : ∀ φ ∈ S, l.card = n) (hg : ∀ φ ∈ S, Good j l φ) :
    ∀ ψ ∈ π.fin, InfAt j ψ l := fun ψ hψ => by
  obtain ⟨φ, hφ, -⟩ := ex_ne π s
  exact ⟨hc φ hφ, clo C hg ψ (s hψ)⟩
theorem id_ex {𝕜 : Type} [RCLike 𝕜] (X : SquareMatrix₇ n 𝕜) : ∃ Y, ∀ t, (MonoidHom.id (GLFin n 𝕜)) (matrixExpGL X t) = matrixExpGL Y t := ⟨X, fun _ => rfl⟩
end
theorem kFiniteVectorInfChar_holds : KFiniteVectorInfChar₂ := by
  intro hA C hP hS hSm K _ _ n π ψ hψ τ
  have hp := hP hA C n
  obtain ⟨sR, sC⟩ := hS K n π
  have cR (w) : ∀ ψ ∈ π.fin, InfAt (jR w) ψ (pz (restrictRealParameterToComplex (π.parR w))) := by
    refine fin_of C _ _ π (sR w) ?_ ?_
    · rintro _ ⟨β, a, ε, T, d, hpar, -⟩
      obtain ⟨e, u, -, hu⟩ := exR β a ε d
      rw [hpar, ← hu]; exact card_map' u
    · rintro _ ⟨β, a, ε, T, d, hpar, gk, hT, f, hf, rfl⟩
      obtain ⟨e, u, ht, hu⟩ := exR β a ε d
      have := gen (c := .id _) C id_ex gk hT (by
          rw [MonoidHom.comp_id]; exact hSm K n π ℝ (jR w) _ T (LocalHarmonicAnalysis.NumberFieldFlath.continuous_realPlaceEmbedding₂ w) gk hT)
        (l := pz (restrictRealParameterToComplex (π.parR w))) (fun f hf z g => by
          rw [hpar, ← hu, prod_map]
          exact hp.1 e u f (ht ▸ hf.1) z g) f hf
      rwa [MonoidHom.comp_id] at this
  have cC (w) : ∀ ψ ∈ π.fin, InfAt (jC w) ψ (pz (π.parC w)) := by
    refine fin_of C _ _ π (sC w) ?_ ?_
    · rintro _ ⟨a, T, hpar, -⟩
      rw [hpar, holomorphicExponents_map]; exact card_map' _
    · rintro _ ⟨a, T, hpar, gk, hT, f, hf, rfl⟩
      have := gen (c := .id _) C id_ex gk hT (by
          rw [MonoidHom.comp_id]; exact hSm K n π ℂ (jC w) _ T (LocalHarmonicAnalysis.NumberFieldFlath.continuous_complexPlaceEmbedding w) gk hT)
        (l := pz (π.parC w)) (fun f hf z g => by
          rw [hpar, holomorphicExponents_map, prod_map]
          exact (hp.2 (fun i => (a i).1) (fun i => (a i).2) f hf z g).1) f hf
      rwa [MonoidHom.comp_id] at this
  have cQ (w) : ∀ ψ ∈ π.fin, InfAt ((jC w).comp (cj n)) ψ (antiholomorphicExponents (π.parC w)) := by
    refine fin_of C _ _ π (sC w) ?_ ?_
    · rintro _ ⟨a, T, hpar, -⟩
      rw [hpar, antiholomorphicExponents_map]; exact card_map' _
    · rintro _ ⟨a, T, hpar, gk, hT, f, hf, rfl⟩
      exact gen (c := cj n) C cEx gk hT (fun f hf => smoothAt_comp_conjGL (hSm K n π ℂ (jC w) _ T (LocalHarmonicAnalysis.NumberFieldFlath.continuous_complexPlaceEmbedding w) gk hT f hf))
        (l := antiholomorphicExponents (π.parC w)) (fun f hf z g => by
          rw [hpar, antiholomorphicExponents_map, prod_map]
          exact (hp.2 (fun i => (a i).1) (fun i => (a i).2) f hf z g).2) f hf
  by_cases h : (InfinitePlace.mk τ).IsReal
  · simp only [HasInfCharProductModel, Cusp.inf, dif_pos h]
    exact cR _ ψ hψ
  · by_cases e : τ = (InfinitePlace.mk τ).embedding
    · simp only [HasInfCharProductModel, Cusp.inf, dif_neg h, if_pos e]
      exact cC _ ψ hψ
    · simp only [HasInfCharProductModel, Cusp.inf, dif_neg h, if_neg e]
      exact cQ _ ψ hψ
end RamanujanSelberg.CapelliAlongHomomorphism
end
end
section
namespace RamanujanSelberg
theorem stdS : KFiniteSpannedByStandardModules := CapelliAlongHomomorphism.stdS
theorem jAll : ArchimedeanEmbeddingConditions := CapelliAlongHomomorphism.jAll
theorem kFiniteVectorInfChar : KFiniteVectorInfChar₂ := CapelliAlongHomomorphism.kFiniteVectorInfChar_holds
end RamanujanSelberg
end
