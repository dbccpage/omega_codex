import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.PowerSumsAndVanishing
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.Theorems
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineComparison.Main

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical TensorProduct

noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
attribute [local instance] MvPolynomial.gradedAlgebra
namespace FermatCohomologyPairing
variable {l : ℕ} [Fact l.Prime] {m M : ℕ} [NeZero m]

theorem over_ex (k : Fld) [FiniteDimensional ℚ k] (P : Ideal Zb) (hP : P.IsMaximal) :
    ∃ (w : HeightOneSpectrum (𝓞 k)) (v : UnitarySimilitudeShimura.Over k w), v.P = P := by
  haveI : NumberField k := { to_finiteDimensional := inferInstance }
  haveI : (P.under (𝓞 k)).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
  exact ⟨⟨P.under (𝓞 k), inferInstance, Ring.ne_bot_of_isMaximal_of_not_isField inferInstance
    (RingOfIntegers.not_isField k)⟩, ⟨P, hP, rfl⟩, rfl⟩

theorem toQ_fix {k : Fld} (w : HeightOneSpectrum (𝓞 k)) {g : G} (hg : g ∈ Gal k) :
    (g : Qb →+* Qb).comp (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) = UnitarySimilitudeShimura.LocalizedIntegers.toQ w := by
  ext x
  exact hg ⟨_, (UnitarySimilitudeShimura.LocalizedIntegers.toK w x).2⟩

theorem alg_fix {k : Fld} {g : G} (hg : g ∈ Gal k) :
    (g : Qb →+* Qb).comp (algebraMap k Qb) = algebraMap k Qb := by
  ext x
  exact hg x

theorem m_unit {k : Fld} {w : HeightOneSpectrum (𝓞 k)} (v : UnitarySimilitudeShimura.Over k w) (hm : (m : Zb) ∉ v.P) :
    IsUnit (m : UnitarySimilitudeShimura.LocalizedIntegers w) := by
  have h : ((m : ℕ) : 𝓞 k) ∈ w.asIdeal.primeCompl := fun e => hm (by
    rw [v.ov] at e
    simpa using e)
  simpa using IsLocalization.map_units (M := w.asIdeal.primeCompl) (UnitarySimilitudeShimura.LocalizedIntegers w) ⟨_, h⟩

theorem subquotient_of_intertwining_equiv₂ {V H : Type} [AddCommGroup V] [Module ℚ_[l] V] [AddCommGroup H] [Module ℚ_[l] H]
    (T : V ≃ₗ[ℚ_[l]] H) (Hs : Subgroup G) (ρ : G → Module.End ℚ_[l] V) (σ : G → Module.End ℚ_[l] H)
    (hint : ∀ g ∈ Hs, ∀ x, σ g (T x) = T (ρ g x)) {n : ℕ} (r : Rep n (Ql l)) :
    UnitarySimilitudeShimura.SubQ Hs ρ r → UnitarySimilitudeShimura.SubQ Hs σ r := by
  rintro ⟨A, π, hs, h⟩
  let L : (Ql l ⊗[ℚ_[l]] V) ≃ₗ[Ql l] (Ql l ⊗[ℚ_[l]] H) := LinearEquiv.baseChange ℚ_[l] (Ql l) V H T
  have hL : ∀ g ∈ Hs, ∀ x, (σ g).baseChange (Ql l) (L x) = L ((ρ g).baseChange (Ql l) x) := by
    intro g hg x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [L, LinearEquiv.baseChange, hint g hg]
    | add x y hx hy => simp only [map_add, hx, hy]
  refine ⟨A.map L.toLinearMap, π ∘ₗ (L.submoduleMap A).symm.toLinearMap, ?_, fun g hg x => ?_⟩
  · simpa using hs
  · obtain ⟨y, hy⟩ := (L.submoduleMap A).surjective x
    subst hy
    obtain ⟨h1, h2⟩ := h g hg y
    have e : (σ g).baseChange (Ql l) ((L.submoduleMap A y : A.map L.toLinearMap) : _) =
        L ((ρ g).baseChange (Ql l) y) := hL g hg _
    have mem : (σ g).baseChange (Ql l) ((L.submoduleMap A y : A.map L.toLinearMap) : _) ∈ A.map L.toLinearMap := by
      rw [e]; exact ⟨_, h1, rfl⟩
    refine ⟨mem, ?_⟩
    have e2 : (⟨_, mem⟩ : A.map L.toLinearMap) = L.submoduleMap A ⟨_, h1⟩ := Subtype.ext e
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, e2, h2]

variable (D : FermatVarietyData₂ m M)

namespace FermatVarietyData₂
theorem smoothProper_fermatVariety (hM : 1 ≤ M) : UnitarySimilitudeShimura.SP (M - 1) D.fQ :=
  smoothProper_fermat_of_isUnit (Nat.pos_of_ne_zero (NeZero.ne m)) hM (by simpa using (NeZero.ne m)) D.hQ

theorem f_cont (hM : 1 ≤ M) (k : Fld) [FiniteDimensional ℚ k] (i : ℕ) (x : ((EtaleCohomologyTheory.W l)).H D.FermatGeometricFibre i)
    (u : Module.Dual ℚ_[l] (((EtaleCohomologyTheory.W l)).H D.FermatGeometricFibre i)) :
    ContinuousOn (fun g => u (D.galoisActionOnCohomology ((EtaleCohomologyTheory.W l)) (EtaleCohomologyTheory.weilCoh l) i g x)) (Gal k) := by
  obtain ⟨t⟩ := tw_ne D (algebraMap k Qb)
  have sp : UnitarySimilitudeShimura.SP (M - 1) t.fA := smoothProper_fermat_of_isUnit (Nat.pos_of_ne_zero (NeZero.ne m)) hM
    (by simpa using (NeZero.ne m)) t.hA
  have := (EtaleCohomologyTheory.weilCoh l).cont k t.fA (M - 1) i sp (t.Tq _ (EtaleCohomologyTheory.weilCoh l) i x)
    (u ∘ₗ (t.Tq _ (EtaleCohomologyTheory.weilCoh l) i).symm.toLinearMap)
  refine this.congr fun g hg => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [FermatModel.gal_pullbackAlongTau_comm _ _ t i g (alg_fix hg), LinearEquiv.symm_apply_apply]

theorem f_unr (hM : 1 ≤ M) (P : Ideal Zb) (k : Fld) [FiniteDimensional ℚ k] (hP : P.IsMaximal) (hl : (l : Zb) ∉ P)
    (hm : (m : Zb) ∉ P) (i : ℕ) (g : G) (hg : g ∈ Ine P ⊓ Gal k) : D.galoisActionOnCohomology ((EtaleCohomologyTheory.W l)) (EtaleCohomologyTheory.weilCoh l) i g = 1 := by
  obtain ⟨w, v, rfl⟩ := over_ex k P hP
  obtain ⟨t⟩ := tw_ne D (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)
  have sp : UnitarySimilitudeShimura.SP (M - 1) t.fA := smoothProper_fermat_of_isUnit (Nat.pos_of_ne_zero (NeZero.ne m)) hM (m_unit v hm) t.hA
  have := (EtaleCohomologyTheory.weilCoh l).unr k w v t.fA (M - 1) i sp hl g hg
  ext x
  apply (t.Tq _ (EtaleCohomologyTheory.weilCoh l) i).injective
  rw [← FermatModel.gal_pullbackAlongTau_comm _ _ t i g (toQ_fix w hg.2), this]
  rfl

theorem f_cris (hM : 1 ≤ M) (P : Ideal Zb) (k : Fld) [FiniteDimensional ℚ k] (hP : P.IsMaximal) (hl : (l : Zb) ∈ P)
    (hm : (m : Zb) ∉ P) (r : Rep 1 (Ol l)) (hr : IsRep (loc k P) r)
    (hs : UnitarySimilitudeShimura.SubQ (loc k P) (fun g => D.galoisActionOnCohomology ((EtaleCohomologyTheory.W l)) (EtaleCohomologyTheory.weilCoh l) (M - 1) g) (gen r)) :
    TameTaylorWilesSystems.Box 1 (M - 1) k P r := by
  obtain ⟨w, v, rfl⟩ := over_ex k P hP
  obtain ⟨t⟩ := tw_ne D (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)
  have sp : UnitarySimilitudeShimura.SP (M - 1) t.fA := smoothProper_fermat_of_isUnit (Nat.pos_of_ne_zero (NeZero.ne m)) hM (m_unit v hm) t.hA
  have hC : ((EtaleCohomologyTheory.W l)).Cris := PerfectRingCohomology.cris' l _ (EtaleCohomologyTheory.weilCoh l) (EtaleCohomologyTheory.etIn l)
  have := hC k w v t.fA (M - 1) (M - 1) 1 r sp hl hr (subquotient_of_intertwining_equiv₂ (t.Tq _ (EtaleCohomologyTheory.weilCoh l) (M - 1)) _ _ _
    (fun g hg x => FermatModel.gal_pullbackAlongTau_comm _ _ t _ g (toQ_fix w (Subgroup.mem_inf.1 hg).2) x) _ hs)
  refine ⟨this.1, this.2.choose, this.2.choose_spec.1, fun j _ a ha => ?_⟩
  exact this.2.choose_spec.2 j a ha

theorem f_b (hM : 1 ≤ M) : ∃ b : ((EtaleCohomologyTheory.W l)).H D.FermatGeometricFibre (M - 1) →ₗ[ℚ_[l]] ((EtaleCohomologyTheory.W l)).H D.FermatGeometricFibre (M - 1) →ₗ[ℚ_[l]] ℚ_[l],
    (∀ x, (∀ y, b x y = 0) → x = 0) ∧
    (∀ ξ x y, b (D.rho ((EtaleCohomologyTheory.W l)) (EtaleCohomologyTheory.weilCoh l) (M - 1) ξ x) (D.rho ((EtaleCohomologyTheory.W l)) (EtaleCohomologyTheory.weilCoh l) (M - 1) ξ y) = b x y) ∧
    ∀ (g : G) x y, eps l g ^ (M - 1) * algebraMap ℚ_[l] (Ql l)
      (b (D.galoisActionOnCohomology ((EtaleCohomologyTheory.W l)) (EtaleCohomologyTheory.weilCoh l) (M - 1) g x) (D.galoisActionOnCohomology ((EtaleCohomologyTheory.W l)) (EtaleCohomologyTheory.weilCoh l) (M - 1) g y)) =
      algebraMap ℚ_[l] (Ql l) (b x y) := by
  have h2 : (M - 1) + (M - 1) = 2 * (M - 1) := by omega
  obtain ⟨b, b1, b2⟩ := EtaleCohomologyTheory.exists_pairing_pull_equivariant (l := l) (D.smoothProper_fermatVariety hM) h2
  have sq : ∀ (g : G), IsPullback (D.gm g) D.fQ D.fQ (UnitarySimilitudeShimura.spectrumMap₂ (g : Qb →+* Qb)) := fun g => by
    have : IsIso (UnitarySimilitudeShimura.spectrumMap₂ (g : Qb →+* Qb)) := by
      refine ⟨UnitarySimilitudeShimura.spectrumMap₂ ((g⁻¹ : G) : Qb →+* Qb), ?_, ?_⟩ <;>
      · simp only [UnitarySimilitudeShimura.spectrumMap₂, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        have e1 : ((g : Qb →+* Qb)).comp ((g⁻¹ : G) : Qb →+* Qb) = RingHom.id Qb := by ext x; simp
        have e2 : (((g⁻¹ : G) : Qb →+* Qb)).comp (g : Qb →+* Qb) = RingHom.id Qb := by ext x; simp
        simp [e1, e2]
    exact IsPullback.of_horiz_isIso ⟨D.gm_over g⟩
  refine ⟨b, b1, fun ξ x y => ?_, fun g x y => b2 g (D.gm g) (sq g) x y⟩
  have s1 : IsPullback (D.h ξ) D.fQ D.fQ (UnitarySimilitudeShimura.spectrumMap₂ ((1 : G) : Qb →+* Qb)) := by
    have e : UnitarySimilitudeShimura.spectrumMap₂ ((1 : G) : Qb →+* Qb) = 𝟙 _ := by
      have : ((1 : G) : Qb →+* Qb) = RingHom.id Qb := RingHom.ext fun _ => rfl
      rw [this]; simp [UnitarySimilitudeShimura.spectrumMap₂]
    rw [e]
    exact IsPullback.of_horiz_isIso ⟨by rw [h_over, Category.comp_id]⟩
  have := b2 1 (D.h ξ) s1 x y
  have e1 : eps l (1 : G) = 1 := by
    have e0 : AlgEquiv.toRingEquiv (1 : G) = 1 := rfl
    simp [eps, e0]
  rw [e1, one_pow, one_mul] at this
  exact (algebraMap ℚ_[l] (Ql l)).injective this
end FermatVarietyData₂
end FermatCohomologyPairing
end DworkFamily.DworkGeometryAllRanks
