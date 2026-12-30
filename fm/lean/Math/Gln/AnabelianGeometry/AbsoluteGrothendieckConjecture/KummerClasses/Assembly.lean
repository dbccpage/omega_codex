import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.Statement02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.IntermediateStatements
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.KummerClassAssembly
open NumberField IsDedekindDomain AbsoluteGrothendieck.ConfigurationProductFibres

theorem as_half (hB1 : B1_Cut) (hRoot : RootStatement₂) {k K : Type} [Field k] [NumberField k] [Field K]
    {e W : ℕ} (Φ : Fin e → (k →+* K)) (hW : 0 < W)
    (hΦ : ∀ ε : (𝓞 k)ˣ, (∏ s, Φ s ((ε : 𝓞 k) : k)) ^ W = 1) (x : Hat k) (hx : Val x) :
    ∃ c : Kˣ, ∀ M : ℕ+, ∃ z : Kˣ,
      ∏ s, Units.map (Φ s).toMonoidHom (x.1 M) = c * z ^ (M : ℕ) := by
  obtain ⟨x0, h0⟩ := hB1 k x hx
  let X : Hat K := ⟨fun M => ∏ s, Units.map (Φ s).toMonoidHom (x.1 M), fun M N h => by
    obtain ⟨z, hz⟩ := x.2 M N h
    refine ⟨∏ s, Units.map (Φ s).toMonoidHom z, ?_⟩
    simp only [hz, map_mul, map_pow, Finset.prod_mul_distrib, Finset.prod_pow]⟩
  obtain ⟨c, -, hc⟩ := hRoot K X W ((∏ s, Units.map (Φ s).toMonoidHom x0) ^ W) hW (fun M => by
    obtain ⟨ε, z, hz⟩ := h0 M
    refine ⟨(∏ s, Units.map (Φ s).toMonoidHom z) ^ W, ?_⟩
    have h1 : (∏ s, Units.map (Φ s).toMonoidHom
        (Units.map (algebraMap (𝓞 k) k).toMonoidHom ε)) ^ W = 1 := by
      apply Units.ext
      have := hΦ ε
      simpa using this
    change (∏ s, Units.map (Φ s).toMonoidHom (x.1 M)) ^ W = _
    rw [hz]
    simp only [map_mul, map_pow, Finset.prod_mul_distrib, Finset.prod_pow, mul_pow]
    rw [h1, mul_one, ← pow_mul, ← pow_mul, mul_comm W])
  exact ⟨c, hc⟩

theorem as_zero {k : Type} [Field k] [NumberField k] {P : Set (HeightOneSpectrum (𝓞 k))}
    (hP : P.Infinite) (w : k) (h : ∀ v ∈ P, v.valuation k w < 1) : w = 0 := by
  by_contra hw
  refine hP ((HeightOneSpectrum.Support.finite (𝓞 k) w⁻¹).subset fun v hv => ?_)
  change 1 < v.valuation k w⁻¹
  rw [map_inv₀]
  exact (one_lt_inv₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hw))).2 (h v hv)

theorem exists_isImageOfUnit (hA : ConfigurationProductFiniteFibres) (h0 : ThinSetClosureProperties) (hT : TH_Cut) (hB1 : B1_Cut) (hHN : UnitEmbeddingProductTorsion)
    (hRoot : RootStatement₂) (hDesc : DescentStep₂) (hRM : DegreeOnePrimeBelowResidue) (hRP : ClassProductResidue) (hF : FiniteFibreResidues)
    (hN : KummerClassOffThinSet) {k : Type} [Field k] [NumberField k] {e m : ℕ}
    (d : Fin (m + 2) → Fin (m + 2) → Hat k) (P : Set (HeightOneSpectrum (𝓞 k)))
    (hE : IsDegreeOrHalfDegree k e) (hBig : Big e (m + 3)) (hV : ∀ i j, i < j → Val (d i j))
    (hP : NumberField.Set.HasDirichletDensity P 1)
    (hloc : ∀ v ∈ P, ∃ a : Fin (m + 2) → 𝓞 k, a 0 = 0 ∧ a 1 = 1 ∧
      ∀ i j, i < j → Res (d i j) v (a j - a i)) (i0 j0 : Fin (m + 2)) (hij : i0 < j0) :
    ∃ y : kˣ, IsImageOfUnit (d i0 j0) y := by
  classical
  obtain ⟨he, K0, _, _, Φ, W, hW, hΦ⟩ := hHN k e hE
  have hc : ∀ i j : Fin (m + 2), ∃ c : K0ˣ, i < j → ∀ M : ℕ+, ∃ z : K0ˣ,
      ∏ s, Units.map (Φ s).toMonoidHom ((d i j).1 M) = c * z ^ (M : ℕ) := by
    intro i j
    by_cases h : i < j
    · obtain ⟨c, hc⟩ := as_half hB1 hRoot Φ hW hΦ (d i j) (hV i j h)
      exact ⟨c, fun _ => hc⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose c hc using hc
  let s0 : Fin e := ⟨0, he⟩
  obtain ⟨K, _, _, φ, t, y, S, hS, exists_place_above₆⟩ := hF K0 e m c s0 i0 j0 hij
    (hA (AlgebraicClosure K0) e m (fun i j => algebraMap K0 _ (c i j)) hBig)
  obtain ⟨hthin, -⟩ := hT k P hP
  obtain ⟨ν, ζ, -, hν⟩ := hN K ((d i0 j0).map (Units.map (φ.comp (Φ s0)).toMonoidHom)) t y _
    (h0.2.1 _ _ (h0.1 S hS) hthin) (fun R hR hRS => by
      have hv := fun s => hRM k K (φ.comp (Φ s)) R hR
      choose v _ hvn _ hvr using hv
      have hvP : ∀ s, v s ∈ P := fun s => by
        by_contra h
        exact hRS (Or.inr ⟨v s, h, hvn s⟩)
      choose a ha0 ha1 ha using fun s => hloc (v s) (hvP s)
      obtain ⟨ν, hν⟩ := exists_place_above₆ R (fun h => hRS (Or.inl h))
        (fun s i => RingOfIntegers.mapRingHom (φ.comp (Φ s)) (a s i))
        (fun s => ⟨by simp only [ha0, map_zero], by simp only [ha1, map_one]⟩)
        (fun i j h => by
          have := hRP K e (fun s => (d i j).map (Units.map (φ.comp (Φ s)).toMonoidHom))
            (fun s => RingOfIntegers.mapRingHom (φ.comp (Φ s)) (a s j - a s i))
            (Units.map φ.toMonoidHom (c i j)) R (fun s => hvr s _ _ (ha s i j h)) (fun M => by
              obtain ⟨z, hz⟩ := hc i j h M
              refine ⟨Units.map φ.toMonoidHom z, ?_⟩
              rw [← map_pow, ← map_mul, ← hz, map_prod]
              rfl)
          have e1 : ((Units.map φ.toMonoidHom (c i j) : Kˣ) : K) = φ (c i j) := rfl
          rw [e1] at this
          simpa only [map_sub] using this)
      refine ⟨ν, _, hvr s0 _ _ (ha s0 i0 j0 hij), ?_⟩
      simpa only [map_sub] using hν)
  exact hDesc k K _ _ _ hν

theorem as_B (hA : ConfigurationProductFiniteFibres) (h0 : ThinSetClosureProperties) (hT : TH_Cut) (hB1 : B1_Cut) (hHN : UnitEmbeddingProductTorsion)
    (hRoot : RootStatement₂) (hDesc : DescentStep₂) (hRM : DegreeOnePrimeBelowResidue) (hRP : ClassProductResidue) (hF : FiniteFibreResidues)
    (hN : KummerClassOffThinSet) : ConfigurationKummerClassTheorem := by
  classical
  intro k _ _ e m d P hE hBig _ hV hP hloc
  have hy : ∀ i j : Fin (m + 2), ∃ y : kˣ, i < j → IsImageOfUnit (d i j) y := by
    intro i j
    by_cases h : i < j
    · obtain ⟨y, hy⟩ := exists_isImageOfUnit hA h0 hT hB1 hHN hRoot hDesc hRM hRP hF hN d P hE hBig hV hP hloc i j h
      exact ⟨y, fun _ => hy⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose y hy using hy
  have hinf := (hT k P hP).2
  let x : Fin (m + 2) → k := fun j => if j = 0 then 0 else y 0 j
  have key : ∀ v ∈ P, ∃ a : Fin (m + 2) → 𝓞 k, a 1 = 1 ∧
      (∀ i j, i < j → v.valuation k ((y i j : k) - ((a j : k) - a i)) < 1) ∧
      ∀ j, v.valuation k (x j - a j) < 1 := by
    intro v hv
    obtain ⟨a, ha0, ha1, ha⟩ := hloc v hv
    have h1 : ∀ i j, i < j → v.valuation k ((y i j : k) - ((a j : k) - a i)) < 1 := by
      intro i j h
      have := hRP k 1 (fun _ => d i j) (fun _ => a j - a i) (y i j) v (fun _ => ha i j h)
        (fun M => by simpa using hy i j h M)
      simpa using this
    refine ⟨a, ha1, h1, fun j => ?_⟩
    by_cases hj : j = 0
    · simp [x, hj, ha0]
    · have := h1 0 j (Fin.pos_iff_ne_zero.2 hj)
      simpa [x, hj, ha0] using this
  refine ⟨x, by simp [x], ?_, fun i j h => ⟨y i j, ?_, hy i j h⟩⟩
  · rw [← sub_eq_zero]
    refine as_zero hinf _ fun v hv => ?_
    obtain ⟨a, ha1, -, h2⟩ := key v hv
    simpa [ha1] using h2 1
  · rw [← sub_eq_zero]
    refine as_zero hinf _ fun v hv => ?_
    obtain ⟨a, -, h1, h2⟩ := key v hv
    have : (y i j : k) - (x j - x i) =
        ((y i j : k) - ((a j : k) - a i)) - (x j - a j) + (x i - a i) := by ring
    rw [this]
    exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (h1 i j h) (h2 j)) (h2 i)
end AbsoluteGrothendieck.DegreeOnePrimeRigidity.KummerClassAssembly
