import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.Defs
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.Defs
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.NoetherianSpectrum
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG
def CMe {k : Type} [Field k] [NumberField k] (D : Dat k) (j : D.I) (m : ℕ) {T : Type} [CommRing T] (s : 𝓞 k →+* T)
    (X : AbS T D.g) : Prop :=
  ∃ (β : End X) (d : X.Lie), β * β - ((m : ℤ) * D.t₀) • β + ((m : ℤ) ^ 2 * D.m₀) • (1 : End X) = 0 ∧
    Lie.IsDifferentialOf d d (End.h β) (((m : T) * s (D.τ j (D.a : D.O))) • LinearMap.id)
def CMPointInEveryComponent {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} (S : Sh i s₀)
    {K : Type} [Field K] (s : R →+* K) : Prop :=
  ∀ (Z : SmallScheme₄) (h : Z ⟶ Sp K) (a : Z ⟶ S.X), IsPullback a h S.f (spm s) → ∀ U : Set Z, IsClopen U → U.Nonempty →
    ∃ (z : Sp K ⟶ Z) (o : NaiveModuliObject₃ i K) (j : D.I) (m : ℕ), z ≫ h = 𝟙 _ ∧ z (closedPoint K) ∈ U ∧ z ≫ a ≫ S.c = S.pt s o ∧
      0 < m ∧ CMe D j m (s.comp s₀) o.X
def CMPointsFromHeckeOrbitDensity : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (R : Type) [CommRing R] [IsDedekindDomain R]
  (s₀ : 𝓞 k →+* R) (S : Sh i s₀) (s : R →+* ℂ) (p : InfiniteLevelPoint₃ D (s.comp s₀)) (j : D.I) (m : ℕ), Function.Injective s →
  Function.Injective s₀ → i.Ok s₀ → 0 < m → CMe D j m (s.comp s₀) p.X →
  (∀ (S' : Sh i (s.comp s₀)) (U : Set S'.X), IsClopen U → U.Nonempty →
    ∃ (δ : D.G) (p' : InfiniteLevelPoint₃ D (s.comp s₀)) (o : NaiveModuliObject₃ i ℂ) (y : Sp ℂ ⟶ S'.X), Rel δ p p' ∧ IsImageAtLevel₃ i p' o ∧
      y ≫ S'.f = 𝟙 _ ∧ y ≫ S'.c = S'.pt (RingHom.id ℂ) o ∧ y (closedPoint ℂ) ∈ U) → CMPointInEveryComponent S s
def CMDown : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (R : Type) [CommRing R] [IsNoetherianRing R]
  (s₀ : 𝓞 k →+* R) (S : Sh i s₀) (K K' : Type) [Field K] [IsAlgClosed K] [Field K'] (ψ : R →+* K) (σ : K →+* K'),
  CMPointInEveryComponent S (σ.comp ψ) → CMPointInEveryComponent S ψ
def CMSpread : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (R : Type) [CommRing R]
  [Algebra.FiniteType ℤ R] (s₀ : 𝓞 k →+* R) (S : Sh i s₀) (K : Type) [Field K] (ψ : R →+* K) (x : Sp K ⟶ S.X) (o : NaiveModuliObject₃ i K)
  (j : D.I) (m : ℕ), x ≫ S.c = S.pt ψ o → CMe D j m (ψ.comp s₀) o.X →
  ∃ (B : Type) (_ : CommRing B) (_ : Algebra.FiniteType ℤ B) (χ : B →+* K) (s : R →+* B) (y : Sp B ⟶ S.X),
    χ.comp s = ψ ∧ spm χ ≫ y = x ∧ y ≫ S.f = spm s ∧
    ∀ (κ : Type) [Field κ] (ρ : B →+* κ) (v : NaiveModuliObject₃ i κ), spm ρ ≫ y ≫ S.c = S.pt (ρ.comp s) v →
      CMe D j m ((ρ.comp s).comp s₀) v.X
def CMPointOrdinaryAtSplitPrimes₂ : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitarySimilitudeSetting F) (L : SplitPlaceIdempotents₂ c.D.O c.D.I) (κ : Type) [Field κ]
  [IsAlgClosed κ] (s : 𝓞 c.k →+* κ) (X : AbelianSchemeWithAction₂ c.D.O κ c.D.g) (j : c.D.I) (m : ℕ), OvL L s → IsUnit (s c.D.dis) →
  KottwitzCondition₃ c.D s X.X X.i → 0 < m → ¬ L.l ∣ m → ¬ (L.l : ℤ) ∣ c.D.t₀ ^ 2 - 4 * c.D.m₀ → CMe c.D j m s X.X →
  Nat.card {x : X.X.P κ // L.l • x = 0} = L.l ^ c.D.g
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence.OrdinaryCMPointLift
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG

theorem differential_sub_smul_one {R : Type} [CommRing R] {g : ℕ} {X : AbS R g} (d : X.Lie) (β : End X) (μ : R) (z : ℤ)
    (h : Lie.IsDifferentialOf d d (End.h β) (μ • LinearMap.id)) :
    Lie.IsDifferentialOf d d (End.h (β - z • (1 : End X))) ((μ - z) • LinearMap.id) := by
  have hD := _root_.UnitaryShimuraModels.lieD_holds
  have e := _root_.UnitaryShimuraModels.Adm.eq_Dv_of_isD d hD β _ h
  have := _root_.UnitaryShimuraModels.Adm.isD_Dv d hD (β - z • (1 : End X))
  rw [map_sub, map_zsmul, map_one, ← e] at this
  convert this using 1
  ext v
  simp [sub_smul, Int.cast_smul_eq_zsmul]

theorem ord_core {k : Type} [Field k] [NumberField k] (D : Dat k) (L : SplitPlaceIdempotents₂ D.O D.I) {κ : Type} [Field κ]
    [IsAlgClosed κ] (s : 𝓞 k →+* κ) (X : AbelianSchemeWithAction₂ D.O κ D.g) (j : D.I) (m : ℕ) (oc : OrdinaryCMPoints₃) (hL : OvL L s)
    (hneg : D.t₀ ^ 2 < 4 * D.m₀) (hRk : L.HasHeightFourDimensionTwo X) (hc : Fintype.card D.I * 2 = D.g) (hm : 0 < m)
    (hlm : ¬ L.l ∣ m) (hdisc : ¬ (L.l : ℤ) ∣ D.t₀ ^ 2 - 4 * D.m₀) (h : CMe D j m s X.X) :
    ∀ w, L.IsOrdinaryAt₂ w X := by
  obtain ⟨β, d, hβ, hd⟩ := h
  have mz : ∀ {x : κ}, x ∈ maximalIdeal κ → x = 0 := fun hx => by
    rwa [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot] at hx
  have l0 : (L.l : κ) = 0 := mz hL.1
  have : CharP κ L.l := (CharP.charP_iff_prime_eq_zero L.prime).2 l0
  obtain ⟨n₀, b', hb⟩ := L.split j (D.a : D.O)
  let ρ : D.O →+* κ := s.comp (D.τ j)
  have h1 : ρ (L.e j) = 1 := by
    have := mz (hL.2.2 j j)
    rw [if_pos rfl, sub_eq_zero] at this
    exact this
  have hn : ρ (D.a : D.O) = n₀ := by
    have := congrArg ρ hb
    simpa [h1, l0] using this
  have htr := congrArg ρ D.a_tr
  have hnm := congrArg ρ D.a_mul_star
  rw [map_add, hn, map_intCast] at htr
  rw [map_mul, hn, map_intCast] at hnm
  have hst : ρ (star (D.a : D.O)) = D.t₀ - n₀ := by rw [← htr]; ring
  rw [hst] at hnm
  have hq : (L.l : ℤ) ∣ n₀ ^ 2 - D.t₀ * n₀ + D.m₀ := by
    rw [← CharP.intCast_eq_zero_iff κ L.l]
    push_cast
    rw [← hnm]; ring
  have hpr : Prime (L.l : ℤ) := Nat.prime_iff_prime_int.1 L.prime
  have hA : ¬ (L.l : ℤ) ∣ (m : ℤ) * (2 * n₀ - D.t₀) := fun hd' => by
    rcases hpr.dvd_or_dvd hd' with h' | h'
    · exact hlm (Int.natCast_dvd_natCast.1 h')
    · refine hdisc ?_
      have e : D.t₀ ^ 2 - 4 * D.m₀ = (2 * n₀ - D.t₀) * (2 * n₀ - D.t₀) - 4 * (n₀ ^ 2 - D.t₀ * n₀ + D.m₀) := by ring
      rw [e]
      exact dvd_sub (h'.mul_left _) (hq.mul_left _)
  have hlie := differential_sub_smul_one d β _ ((m : ℤ) * (D.t₀ - n₀)) hd
  have hμ : (m : κ) * s (D.τ j (D.a : D.O)) - (((m : ℤ) * (D.t₀ - n₀) : ℤ) : κ) =
      (((m : ℤ) * (2 * n₀ - D.t₀) : ℤ) : κ) := by
    have : s (D.τ j (D.a : D.O)) = n₀ := hn
    rw [this]; push_cast; ring
  rw [hμ] at hlie
  refine (oc D.O D.I L D.g κ l0 X hRk hc).2.2 (β - ((m : ℤ) * (D.t₀ - n₀)) • (1 : End X.X))
    ((m : ℤ) * (2 * n₀ - D.t₀)) ((m : ℤ) ^ 2 * (n₀ ^ 2 - D.t₀ * n₀ + D.m₀)) d _ ?_ ?_ (hq.mul_left _) ?_ hlie
  · rw [← hβ]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub]
    module
  · have : (0 : ℤ) < (m : ℤ) ^ 2 := by positivity
    nlinarith [mul_pos this (sub_pos.2 hneg)]
  · rwa [Ne, CharP.intCast_eq_zero_iff κ L.l]

theorem disc_neg {F : Type} [Field F] [NumberField F] [IsCMField F] (c : UnitarySimilitudeSetting F) :
    c.D.t₀ ^ 2 < 4 * c.D.m₀ := by
  obtain ⟨φ⟩ : Nonempty (F →+* ℂ) := ⟨(IsAlgClosed.lift : F →ₐ[ℚ] ℂ).toRingHom⟩
  let ψ : c.D.O →+* ℂ := φ.comp ((algebraMap (𝓞 F) F).comp c.eO.toRingHom)
  have hs : ψ (star (c.D.a : c.D.O)) = (starRingEnd ℂ) (ψ (c.D.a : c.D.O)) := by
    change φ ((c.eO (star (c.D.a : c.D.O)) : 𝓞 F) : F) = _
    rw [c.orderEquiv_star]; exact IsCMField.complexEmbedding_complexConj F φ _
  have htr := congrArg ψ c.D.a_tr
  have hnm := congrArg ψ c.D.a_mul_star
  rw [map_add, hs, map_intCast, Complex.add_conj] at htr
  rw [map_mul, hs, map_intCast, Complex.mul_conj, Complex.normSq_apply] at hnm
  have h1 : (2 * (ψ (c.D.a : c.D.O)).re : ℝ) = c.D.t₀ := by exact_mod_cast htr
  have h2 : (ψ (c.D.a : c.D.O)).re * (ψ (c.D.a : c.D.O)).re + (ψ (c.D.a : c.D.O)).im * (ψ (c.D.a : c.D.O)).im
      = c.D.m₀ := by exact_mod_cast hnm
  have h3 : (c.D.t₀ : ℝ) ^ 2 ≤ 4 * c.D.m₀ := by
    rw [← h1, ← h2]; nlinarith [mul_self_nonneg (ψ (c.D.a : c.D.O)).im]
  have h4 : c.D.t₀ ^ 2 ≤ 4 * c.D.m₀ := by exact_mod_cast h3
  refine lt_of_le_of_ne h4 fun h5 => ?_
  obtain ⟨b, hb⟩ := c.D.odd
  rw [hb] at h5
  have h6 : (2 * b + 1) ^ 2 = 4 * (b * b + b) + 1 := by ring
  omega

end MiddleDegreeVanishing.HeckeCorrespondence.OrdinaryCMPointLift
end
end
