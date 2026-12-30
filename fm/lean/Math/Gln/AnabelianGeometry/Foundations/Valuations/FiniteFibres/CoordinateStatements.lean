import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FiniteFibres.Statements

noncomputable section

namespace PadicSections
namespace G

def HasPositiveFrobeniusDegreeOver (p : ℕ) {C : Type} [Field C] (h : HE.GK C) (u : ValuationSubring (HE.Cl C)) :
    Prop :=
  (∀ x, h x ∈ u ↔ x ∈ u) ∧ ∃ d m : ℕ, 1 ≤ d ∧ 1 ≤ m ∧
    ∀ x ∈ u, u.valuation ((h ^ d) x - x ^ (p ^ m)) < 1

def IsMoebiusCoordinate (p : ℕ) [Fact p.Prime] (z₀ : HE.Cl (RatFunc (ZMod p))) : Prop :=
  ∃ a b c d : HE.Cl (RatFunc (ZMod p)), a ∈ HE.kSet (K := RatFunc (ZMod p)) p ∧
    b ∈ HE.kSet (K := RatFunc (ZMod p)) p ∧ c ∈ HE.kSet (K := RatFunc (ZMod p)) p ∧
    d ∈ HE.kSet (K := RatFunc (ZMod p)) p ∧ a * d ≠ b * c ∧
    z₀ = (a * HE.ratFuncVariableInClosure (F := ZMod p) + b) / (c * HE.ratFuncVariableInClosure (F := ZMod p) + d)

def MoebiusCoordinateSeparatesPoints : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (w₀ w₁ : ValuationSubring (HE.kz (F := ZMod p) p)),
    w₀ ≠ ⊤ → w₁ ≠ ⊤ → w₀ ≠ w₁ → ∃ z₀, IsMoebiusCoordinate p z₀ ∧
    (∀ W : ValuationSubring (HE.Cl (RatFunc (ZMod p))),
      W.comap (HE.kz (F := ZMod p) p).val.toRingHom = w₀ → W.valuation z₀ < 1) ∧
    (∀ W : ValuationSubring (HE.Cl (RatFunc (ZMod p))),
      W.comap (HE.kz (F := ZMod p) p).val.toRingHom = w₁ → 1 < W.valuation z₀)

def FiniteExtensionEmbedsInClosure : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Finite F] [CharP F p] (C : Type) [Field C]
    [Algebra (RatFunc F) C], FiniteDimensional (RatFunc F) C →
  ∀ z₀ : HE.Cl (RatFunc (ZMod p)), IsMoebiusCoordinate p z₀ →
  ∃ H : Subgroup (HE.GK (RatFunc (ZMod p))), IsOpen (H : Set (HE.GK (RatFunc (ZMod p)))) ∧
  ∃ κ : H →* HE.GK C, Continuous κ ∧
  ∃ φ : HE.Cl C ≃+* HE.Cl (RatFunc (ZMod p)),
    φ (algebraMap (RatFunc F) (HE.Cl C) RatFunc.X) = z₀ ∧
    ∀ (g : H) (x : HE.Cl C), φ (κ g x) = (g : HE.GK (RatFunc (ZMod p))) (φ x)

def InertiaAndPositiveDegreeTransport : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] (φ : HE.Cl C ≃+* HE.Cl (RatFunc (ZMod p)))
    (g' : HE.GK C) (g : HE.GK (RatFunc (ZMod p))), (∀ x, φ (g' x) = g (φ x)) →
    ∀ W : ValuationSubring (HE.Cl (RatFunc (ZMod p))),
      (HE.InertAt g W → HE.InertAt g' (W.comap (φ : HE.Cl C →+* HE.Cl (RatFunc (ZMod p))))) ∧
      (HasPositiveFrobeniusDegree p g W →
        HasPositiveFrobeniusDegreeOver p g' (W.comap (φ : HE.Cl C →+* HE.Cl (RatFunc (ZMod p)))))

def PositiveDegreePowerIsFrobeniusPower : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Finite F] [CharP F p] (C : Type) [Field C]
    [Algebra (RatFunc F) C], FiniteDimensional (RatFunc F) C →
  ∀ u : ValuationSubring (HE.Cl C), u ≠ ⊤ → ∀ g : HE.GK C, HasPositiveFrobeniusDegreeOver p g u →
    ∃ Fr : HE.GK C, HE.FrobAt Fr u ∧ ∃ j k : ℕ, 1 ≤ j ∧ 1 ≤ k ∧
      ∃ i : HE.GK C, HE.InertAt i u ∧ g ^ k = Fr ^ j * i

theorem comap_valuation_lt_one_iff₁₂ {A B : Type} [Field A] [Field B] (f : A →+* B) (W : ValuationSubring B)
    (x : A) : (W.comap f).valuation x < 1 ↔ W.valuation (f x) < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_comap, map_inv₀, map_eq_zero]

theorem one_lt_valuation_iff_inv_lt_one {K : Type} [Field K] (U : ValuationSubring K) (x : K) :
    1 < U.valuation x ↔ x ≠ 0 ∧ U.valuation x⁻¹ < 1 := by
  rw [map_inv₀]
  constructor
  · intro h
    have hx : x ≠ 0 := by rintro rfl; simp at h
    exact ⟨hx, inv_lt_one_of_one_lt₀ h⟩
  · rintro ⟨hx, h⟩
    have : 0 < U.valuation x := by
      rw [zero_lt_iff]; exact (map_ne_zero _).2 hx
    exact (inv_lt_one₀ this).1 h

theorem one_lt_comap_valuation_iff {A B : Type} [Field A] [Field B] (f : A →+* B) (W : ValuationSubring B)
    (x : A) : 1 < (W.comap f).valuation x ↔ 1 < W.valuation (f x) := by
  rw [one_lt_valuation_iff_inv_lt_one, one_lt_valuation_iff_inv_lt_one, comap_valuation_lt_one_iff₁₂, map_inv₀, ne_eq, ne_eq, map_eq_zero]

theorem comap_ringEquiv_ne_top {A B : Type} [Field A] [Field B] (φ : A ≃+* B) (W : ValuationSubring B)
    (hW : W ≠ ⊤) : W.comap (φ : A →+* B) ≠ ⊤ := by
  intro hc
  apply hW
  ext y
  simp only [ValuationSubring.mem_top, iff_true]
  have : φ.symm y ∈ W.comap (φ : A →+* B) := hc ▸ ValuationSubring.mem_top _
  simpa [ValuationSubring.mem_comap] using this

theorem comap_act_valuation_lt_one_iff {K C : Type} [Field K] [Field C] (φ : HE.Cl C ≃+* HE.Cl K) (τ : HE.GK K)
    (W : ValuationSubring (HE.Cl K)) (a : HE.Cl C) (hfix : τ.symm (φ a) = φ a) :
    ((HE.act τ W).comap (φ : HE.Cl C →+* HE.Cl K)).valuation a < 1 ↔ W.valuation (φ a) < 1 := by
  rw [comap_valuation_lt_one_iff₁₂, HE.act, comap_valuation_lt_one_iff₁₂]
  exact iff_of_eq (congrArg (fun y => W.valuation y < 1) hfix)

theorem one_lt_comap_act_valuation_iff {K C : Type} [Field K] [Field C] (φ : HE.Cl C ≃+* HE.Cl K) (τ : HE.GK K)
    (W : ValuationSubring (HE.Cl K)) (a : HE.Cl C) (hfix : τ.symm (φ a) = φ a) :
    1 < ((HE.act τ W).comap (φ : HE.Cl C →+* HE.Cl K)).valuation a ↔ 1 < W.valuation (φ a) := by
  rw [one_lt_comap_valuation_iff, HE.act, one_lt_comap_valuation_iff]
  exact iff_of_eq (congrArg (fun y => 1 < W.valuation y) hfix)

theorem positive_degree_transport_of_comap_ne_top (hFr : PositiveDegreePowerIsFrobeniusPower) (hTr : InertiaAndPositiveDegreeTransport) (p : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [Finite F] [CharP F p] (C : Type) [Field C] [Algebra (RatFunc F) C]
    (hCfd : FiniteDimensional (RatFunc F) C) {E : Type} [Field E]
    (V : HE.GK C →* Matrix.GeneralLinearGroup (Fin 2) E)
    (hV1 : ∀ w : ValuationSubring (HE.Cl C), w ≠ ⊤ → ∀ g, HE.InertAt g w → V g = 1)
    (H : Subgroup (HE.GK (RatFunc (ZMod p)))) (κ : H →* HE.GK C)
    (φ : HE.Cl C ≃+* HE.Cl (RatFunc (ZMod p)))
    (hφ : ∀ (g : H) (x : HE.Cl C), φ (κ g x) = (g : HE.GK (RatFunc (ZMod p))) (φ x))
    (U : ValuationSubring (HE.Cl (RatFunc (ZMod p))))
    (hU : U.comap (φ : HE.Cl C →+* HE.Cl (RatFunc (ZMod p))) ≠ ⊤) (h : H) (hpos : HasPositiveFrobeniusDegree p h U) :
    ∃ Fr : HE.GK C, HE.FrobAt Fr (U.comap (φ : HE.Cl C →+* HE.Cl (RatFunc (ZMod p)))) ∧
      ∃ j k : ℕ, 1 ≤ j ∧ 1 ≤ k ∧ V (κ h) ^ k = V Fr ^ j := by
  obtain ⟨Fr, hFrA, j, k, hj, hk, i, hi, hpw⟩ :=
    hFr p F C hCfd _ hU (κ h) ((hTr p C φ (κ h) h (hφ h) U).2 hpos)
  refine ⟨Fr, hFrA, j, k, hj, hk, ?_⟩
  rw [← map_pow, hpw, map_mul, map_pow, hV1 _ hU i hi, mul_one]

theorem symm_apply_map_algebraMap_ratFunc_eq (p : ℕ) [Fact p.Prime] (F : Type) [Field F] (C : Type) [Field C]
    [Algebra (RatFunc F) C] (H : Subgroup (HE.GK (RatFunc (ZMod p)))) (κ : H →* HE.GK C)
    (φ : HE.Cl C ≃+* HE.Cl (RatFunc (ZMod p)))
    (hφ : ∀ (g : H) (x : HE.Cl C), φ (κ g x) = (g : HE.GK (RatFunc (ZMod p))) (φ x)) (τ : H) (a : RatFunc F) :
    (τ : HE.GK (RatFunc (ZMod p))).symm (φ (algebraMap (RatFunc F) (HE.Cl C) a)) =
      φ (algebraMap (RatFunc F) (HE.Cl C) a) := by
  have := hφ τ (algebraMap (RatFunc F) (HE.Cl C) a)
  rw [IsScalarTower.algebraMap_apply (RatFunc F) C (HE.Cl C), AlgEquiv.commutes] at this
  rw [AlgEquiv.symm_apply_eq, IsScalarTower.algebraMap_apply (RatFunc F) C (HE.Cl C)]
  exact this

theorem act_ne_top₃ {K : Type} [Field K] (τ : HE.GK K) (W : ValuationSubring (HE.Cl K))
    (hW : W ≠ ⊤) : HE.act τ W ≠ ⊤ := by
  intro hc
  apply hW
  ext y
  simp only [ValuationSubring.mem_top, iff_true]
  have : τ y ∈ HE.act τ W := hc ▸ ValuationSubring.mem_top _
  simpa [HE.act, ValuationSubring.mem_comap] using this

theorem comap_top_ne {K : Type} [Field K] (W : ValuationSubring (HE.Cl K))
    {L : IntermediateField K (HE.Cl K)} (w : ValuationSubring L)
    (hw : w ≠ ⊤) (h : W.comap L.val.toRingHom = w) : W ≠ ⊤ := by
  rintro rfl
  apply hw
  rw [← h]
  ext y
  simp [ValuationSubring.mem_comap]


theorem twoPointSeparatingRepresentation_of_transport (hPt : MoebiusCoordinateSeparatesPoints) (hEmb : FiniteExtensionEmbedsInClosure) (hTr : InertiaAndPositiveDegreeTransport)
    (hFr : PositiveDegreePowerIsFrobeniusPower) (hPow : TraceSqDivDetIntegralIffOfPowEq) : TwoPointSeparatingRepresentation := by
  intro hHH _ _ p l _ _ hlp PP hPP w₀ w₁ h0 h1 h01
  obtain ⟨z₀, hmob, hz0, hz1⟩ := hPt p w₀ w₁ h0 h1 h01
  obtain ⟨F, _, _, _, C, _, _, hCfd, -, E, _, _, _, _, _, ι, V, hVu, hVl, hV⟩ :=
    hHH l p (Fact.out) hlp PP hPP
  obtain ⟨H, hHo, κ, hκ, φ, hφt, hφ⟩ := hEmb p F C hCfd z₀ hmob
  have hfix : ∀ τ : H, (τ : HE.GK (RatFunc (ZMod p))).symm (φ (algebraMap (RatFunc F) (HE.Cl C) RatFunc.X)) =
      φ (algebraMap (RatFunc F) (HE.Cl C) RatFunc.X) :=
    fun τ => symm_apply_map_algebraMap_ratFunc_eq p F C H κ φ hφ τ RatFunc.X
  have hU : ∀ (W : ValuationSubring (HE.Cl (RatFunc (ZMod p)))), W ≠ ⊤ → ∀ τ : H,
      (HE.act (τ : HE.GK (RatFunc (ZMod p))) W).comap (φ : HE.Cl C →+* HE.Cl (RatFunc (ZMod p))) ≠ ⊤ :=
    fun W hW τ => comap_ringEquiv_ne_top φ _ (act_ne_top₃ _ W hW)
  have c1 : ∀ i j, Continuous fun g : H => ((V.comp κ) g : Matrix (Fin 2) (Fin 2) E) i j :=
    fun i j => (hVu.1 i j).comp hκ
  have c2 : ∀ (g : H) (W : ValuationSubring (HE.Cl (RatFunc (ZMod p)))), W ≠ ⊤ →
      HE.InertAt (g : HE.GK (RatFunc (ZMod p))) W → V.comp κ g = 1 :=
    fun g W hW hin => hVu.2 _ (comap_ringEquiv_ne_top φ W hW) _ ((hTr p C φ (κ g) g (hφ g) W).1 hin)
  have c4 : ∀ W : ValuationSubring (HE.Cl (RatFunc (ZMod p))),
      W.comap (HE.kz (F := ZMod p) p).val.toRingHom = w₀ → ∀ τ h : H,
      HasPositiveFrobeniusDegree p h (HE.act (τ : HE.GK (RatFunc (ZMod p))) W) → HE.IsAlgebraicIntegralAt ι PP (TraceSqDivDet (V.comp κ h)) := by
    intro W hW τ h hpos
    have hWt := comap_top_ne W w₀ h0 hW
    obtain ⟨Fr, hFrA, j, k, hj, hk, heq⟩ :=
      positive_degree_transport_of_comap_ne_top hFr hTr p F C hCfd V hVu.2 H κ φ hφ _ (hU W hWt τ) h hpos
    have hlt := (comap_act_valuation_lt_one_iff φ _ W _ (hfix τ)).2 (hφt ▸ hz0 W hW)
    exact (hPow E ι PP (V (κ h)) (V Fr) k j hk hj heq).2 ((hV _ (hU W hWt τ) Fr hFrA).1 hlt)
  have c5 : ∀ W : ValuationSubring (HE.Cl (RatFunc (ZMod p))),
      W.comap (HE.kz (F := ZMod p) p).val.toRingHom = w₁ → ∀ τ h : H,
      HasPositiveFrobeniusDegree p h (HE.act (τ : HE.GK (RatFunc (ZMod p))) W) → ¬ HE.IsAlgebraicIntegralAt ι PP (TraceSqDivDet (V.comp κ h)) := by
    intro W hW τ h hpos hI
    have hWt := comap_top_ne W w₁ h1 hW
    obtain ⟨Fr, hFrA, j, k, hj, hk, heq⟩ :=
      positive_degree_transport_of_comap_ne_top hFr hTr p F C hCfd V hVu.2 H κ φ hφ _ (hU W hWt τ) h hpos
    have hgt := (one_lt_comap_act_valuation_iff φ _ W _ (hfix τ)).2 (hφt ▸ hz1 W hW)
    exact (hV _ (hU W hWt τ) Fr hFrA).2 hgt ((hPow E ι PP (V (κ h)) (V Fr) k j hk hj heq).1 hI)
  exact ⟨H, hHo, E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ι,
    V.comp κ, c1, c2, fun g i j => hVl _ i j, c4, c5⟩

end G
end PadicSections
