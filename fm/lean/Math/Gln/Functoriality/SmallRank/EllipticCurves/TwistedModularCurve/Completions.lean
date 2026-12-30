import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.NodalReduction
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.TorsionFields
section
open Matrix EllipticTateModule CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical Pointwise
noncomputable section
namespace MoretBaillyTheory
structure LF (F : Fld) : Type 1 where
  k : Type
  [nf : NontriviallyNormedField k]
  [pr : ProperSpace k]
  [al : Algebra F k]
  Ω : Type
  [fo : Field Ω]
  [ao : Algebra k Ω]
  j : Qb →+* Ω
  cm : ∀ a : F, j (a : Qb) = algebraMap k Ω (algebraMap F k a)
attribute [instance] LF.nf LF.pr LF.al LF.fo LF.ao
def LF.Rat {F : Fld} (x : LF F) (z : Qb) : Prop := x.j z ∈ Set.range (algebraMap x.k x.Ω)
def SEq (A : WeierstrassCurve Qb) {l : ℕ} (β : (Fin 2 → ZMod l) →+ Pt A) (H : Set G) (r : Rep 2 (ZMod l)) : Prop :=
  ∃ g : Matrix (Fin 2) (Fin 2) (ZMod l), g.det = 1 ∧ ∀ σ ∈ H, Eqv A β g σ (r σ).val
namespace T
def LocalCompletionsExist : Prop := ∀ F : Fld, TR F → ∀ S : Finset (Ideal Zb), (∀ P ∈ S, P.IsMaximal) →
  (∀ P ∈ S, ∀ P' ∈ S, Same F P P' → P = P') →
  ∃ (R : Type) (_ : Finite R) (_ : Nonempty R) (x : S ⊕ R → LF F) (c : R → G),
    DenseRange (fun (a : F) v => algebraMap F (x v).k a) ∧
    (∀ P : S, (∀ z, (x (.inl P)).Rat z ↔ ∀ g ∈ AutomorphyLiftingStatement.loc F P.1, g z = z) ∧ ∀ O, IsValuationRingOf O P.1 → ∀ z p,
      (x (.inl P)).j z = algebraMap _ _ (p : (x (.inl P)).k) → (O.valuation z < 1 ↔ ‖p‖ < 1)) ∧
    (∀ r, IsComplexConjugation₄ (c r) ∧ c r ∈ Gal F ∧ ∀ z, c r z = z → (x (.inr r)).Rat z) ∧
    ∀ N : Fld, FiniteDimensional ℚ N → GalOver F N → (∀ r, ∀ z ∈ N, (x (.inr r)).Rat z) → TR N
def AuxiliaryCurveOverNumberFields : Prop := ∀ (l l' : ℕ) (F : Fld) (E : WeierstrassCurve Qb) (r : Rep 2 (ZMod l)) (r' : Rep 2 (ZMod l'))
  (β : (Fin 2 → ZMod l) →+ Pt E) (β' : (Fin 2 → ZMod l') →+ Pt E) (S : Finset (Ideal Zb))
  (A : Ideal Zb → WeierstrassCurve Qb), l.Prime → l'.Prime → l ≠ 2 → l' ≠ 2 → l ≠ l' → TR F → IsEllipticCurveOver F E → E.a₁ = 0 →
  E.a₃ = 0 → IsOpenKernelHom (Gal F) r → IsOpenKernelHom (Gal F) r' → IsTorsionBasis₂ E l β → IsTorsionBasis₂ E l' β' →
  (∀ g ∈ Gal F, ∀ M, Eqv E β 1 g M → M.det = (r g).val.det) →
  (∀ g ∈ Gal F, ∀ M, Eqv E β' 1 g M → M.det = (r' g).val.det) →
  (∀ c ∈ Gal F, IsComplexConjugation₄ c → SEq E β {c} r ∧ SEq E β' {c} r') → (∀ P ∈ S, ∀ P' ∈ S, Same F P P' → P = P') →
  (∀ P ∈ S, P.IsMaximal ∧ IsEllipticCurveOver F (A P) ∧ (A P).a₁ = 0 ∧ (A P).a₃ = 0 ∧ (∃ a, GoodAt F (A P) P a) ∧
    ((A P = E ∧ SEq E β (AutomorphyLiftingStatement.loc F P) r ∧ SEq E β' (AutomorphyLiftingStatement.loc F P) r') ∨
      ((∀ γ, IsTorsionBasis₂ (A P) l γ → SEq (A P) γ (AutomorphyLiftingStatement.loc F P) r) ∧ ∀ γ, IsTorsionBasis₂ (A P) l' γ → SEq (A P) γ (AutomorphyLiftingStatement.loc F P) r'))) →
  ∃ (F' : Fld) (A' : WeierstrassCurve Qb), GalOver F F' ∧ TR F' ∧ IsEllipticCurveOver F' A' ∧
    (∀ P ∈ S, ∀ g ∈ Gal F, AutomorphyLiftingStatement.loc F (g • P) ≤ Gal F' ∧ ∃ a, GoodAt F' A' (g • P) a) ∧
    (∃ α, IsTorsionBasis₂ A' l α ∧ ∀ σ ∈ Gal F', Eqv A' α 1 σ (r σ).val) ∧
    ∃ α, IsTorsionBasis₂ A' l' α ∧ ∀ σ ∈ Gal F', Eqv A' α 1 σ (r' σ).val
end T
end MoretBaillyTheory
end
end
section
open Matrix EllipticTateModule CharactersWithLocalConditions AutomorphyLiftingStatement WeierstrassCurve IsLocalRing
open scoped Classical Pointwise
noncomputable section
namespace MoretBaillyTheory.AbsoluteGaloisTransfer

theorem rd (O : ValuationSubring Qb) : IsResidueEmbedding O.valuation (rs O) := by
  refine ⟨?_, fun x y a b => ?_, fun x y a b => ?_, fun x a => ?_⟩ <;>
    try simp only [O.valuation_le_one_iff] at *
  · rw [rs, dif_pos O.one_mem]; exact map_one _
  · rw [rs, rs, rs, dif_pos a, dif_pos b, dif_pos (O.add_mem _ _ a b), ← map_add]; rfl
  · rw [rs, rs, rs, dif_pos a, dif_pos b, dif_pos (O.mul_mem _ _ a b), ← map_mul]; rfl
  · rw [rs, dif_pos a, residue_eq_zero_iff, O.valuation_lt_one_iff]

theorem val_lt {K : Type} [Field K] (O : ValuationSubring K) (x : K) :
    O.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ O := by
  rw [← O.valuation_le_one_iff, map_inv₀]
  by_cases h : x = 0
  · simp [h]
  · have h' : O.valuation x ≠ 0 := (Valuation.ne_zero_iff _).2 h
    rw [not_le, one_lt_inv₀ (zero_lt_iff.2 h')]
    simp [h]

theorem cm_le {K : Type} [Field K] (O : ValuationSubring K) (τ : K ≃+* K) (x : K) :
    (O.comap (τ : K →+* K)).valuation x ≤ 1 ↔ O.valuation (τ x) ≤ 1 := by
  rw [ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff,
    ValuationSubring.mem_comap]
  rfl

theorem cm_lt {K : Type} [Field K] (O : ValuationSubring K) (τ : K ≃+* K) (x : K) :
    (O.comap (τ : K →+* K)).valuation x < 1 ↔ O.valuation (τ x) < 1 := by
  rw [val_lt, val_lt, ValuationSubring.mem_comap]
  simp

theorem mem_Gal {k : Fld} {g : G} : g ∈ Gal k ↔ ∀ x ∈ k, g x = x := by
  constructor
  · intro h x hx
    exact h ⟨x, hx⟩
  · intro h x
    exact h x x.2

def RestrictScalarsRat₃ {F : Fld} (σ : Qb ≃ₐ[F] Qb) : G := σ.restrictScalars ℚ

theorem restrictScalarsAut_apply {F : Fld} (σ : Qb ≃ₐ[F] Qb) (x : Qb) : RestrictScalarsRat₃ σ x = σ x := rfl

theorem coe_restrictScalarsAut {F : Fld} (σ : Qb ≃ₐ[F] Qb) : (⇑(RestrictScalarsRat₃ σ) : Qb → Qb) = ⇑σ := rfl

theorem restrictScalarsRat_mem_gal {F : Fld} (σ : Qb ≃ₐ[F] Qb) : RestrictScalarsRat₃ σ ∈ Gal F :=
  mem_Gal.2 fun x hx => σ.commutes (⟨x, hx⟩ : F)

theorem restrictScalarsRat_mul {F : Fld} (σ τ : Qb ≃ₐ[F] Qb) : RestrictScalarsRat₃ (σ * τ) = RestrictScalarsRat₃ σ * RestrictScalarsRat₃ τ := rfl

theorem restrictScalarsAut_one {F : Fld} : RestrictScalarsRat₃ (1 : Qb ≃ₐ[F] Qb) = 1 := rfl

def lft {F : Fld} (g : G) (hg : g ∈ Gal F) : Qb ≃ₐ[F] Qb :=
  { g.toRingEquiv with commutes' := fun a => mem_Gal.1 hg a a.2 }

theorem restrictScalarsAut_lft {F : Fld} (g : G) (hg : g ∈ Gal F) : RestrictScalarsRat₃ (lft g hg) = g := by
  ext x; rfl

theorem liftAlgEquiv_apply₂ {F : Fld} (g : G) (hg : g ∈ Gal F) (x : Qb) : lft g hg x = g x := rfl

theorem exists_desc {F : Fld} {W : WeierstrassCurve Qb} (h : IsEllipticCurveOver F W) :
    ∃ W₀ : WeierstrassCurve F, W₀.map (algebraMap F Qb) = W := by
  refine ⟨⟨⟨_, h.a₁⟩, ⟨_, h.a₂⟩, ⟨_, h.a₃⟩, ⟨_, h.a₄⟩, ⟨_, h.a₆⟩⟩, ?_⟩
  ext <;> rfl

theorem exists_vc {F : Fld} (C : VariableChange Qb)
    (h : (C.u : Qb) ∈ F ∧ C.r ∈ F ∧ C.s ∈ F ∧ C.t ∈ F) :
    ∃ C₀ : VariableChange F, C₀.map (algebraMap F Qb) = C := by
  have hu : (⟨C.u, h.1⟩ : F) ≠ 0 := fun e => C.u.ne_zero (congrArg Subtype.val e)
  refine ⟨⟨Units.mk0 _ hu, ⟨_, h.2.1⟩, ⟨_, h.2.2.1⟩, ⟨_, h.2.2.2⟩⟩, ?_⟩
  ext <;> rfl

theorem le_close {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
    {x y : K} (h : v (x - y) < 1) (hy : v y ≤ 1) : v x ≤ 1 := by
  have : x = (x - y) + y := by ring
  rw [this]
  exact (v.map_add _ _).trans (max_le h.le hy)

theorem eq_close {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
    {x y : K} (h : v (x - y) < 1) (hy : v y = 1) : v x = 1 := by
  have : x = (x - y) + y := by ring
  rw [this, Valuation.map_add_eq_of_lt_right v (by rw [hy]; exact h), hy]

theorem int_close {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
    {W W₂ : WeierstrassCurve K} (h : IsIntegralUnitDiscriminant v W) (h₁ : v (W₂.a₁ - W.a₁) < 1) (h₂ : v (W₂.a₂ - W.a₂) < 1)
    (h₃ : v (W₂.a₃ - W.a₃) < 1) (h₄ : v (W₂.a₄ - W.a₄) < 1) (h₆ : v (W₂.a₆ - W.a₆) < 1)
    (hΔ : v (W₂.Δ - W.Δ) < 1) : IsIntegralUnitDiscriminant v W₂ :=
  ⟨le_close v h₁ h.a₁, le_close v h₂ h.a₂, le_close v h₃ h.a₃, le_close v h₄ h.a₄, le_close v h₆ h.a₆,
    eq_close v hΔ h.Δ⟩

section U
variable {F : Type} [Field F] (k : Type) [NontriviallyNormedField k] [Algebra F k]

def Ufn (C₀ : VariableChange F) (p : k × k × k) : WeierstrassCurve k :=
  (C₀.map (algebraMap F k)) • (⟨0, p.1, 0, p.2.1, p.2.2⟩ : WeierstrassCurve k)

def Uset (C₀ : VariableChange F) (B₀ : WeierstrassCurve F) : Set (k × k × k) :=
  {p | ‖(Ufn k C₀ p).a₁ - algebraMap F k B₀.a₁‖ < 1 ∧ ‖(Ufn k C₀ p).a₂ - algebraMap F k B₀.a₂‖ < 1 ∧
    ‖(Ufn k C₀ p).a₃ - algebraMap F k B₀.a₃‖ < 1 ∧ ‖(Ufn k C₀ p).a₄ - algebraMap F k B₀.a₄‖ < 1 ∧
    ‖(Ufn k C₀ p).a₆ - algebraMap F k B₀.a₆‖ < 1 ∧ ‖(Ufn k C₀ p).Δ - algebraMap F k B₀.Δ‖ < 1}

theorem Uset_open (C₀ : VariableChange F) (B₀ : WeierstrassCurve F) : IsOpen (Uset k C₀ B₀) := by
  have c1 : Continuous fun p : k × k × k => (Ufn k C₀ p).a₁ := by
    simp only [Ufn, variableChange_a₁]; fun_prop
  have c2 : Continuous fun p : k × k × k => (Ufn k C₀ p).a₂ := by
    simp only [Ufn, variableChange_a₂]; fun_prop
  have c3 : Continuous fun p : k × k × k => (Ufn k C₀ p).a₃ := by
    simp only [Ufn, variableChange_a₃]; fun_prop
  have c4 : Continuous fun p : k × k × k => (Ufn k C₀ p).a₄ := by
    simp only [Ufn, variableChange_a₄]; fun_prop
  have c6 : Continuous fun p : k × k × k => (Ufn k C₀ p).a₆ := by
    simp only [Ufn, variableChange_a₆]; fun_prop
  have cΔ : Continuous fun p : k × k × k => (Ufn k C₀ p).Δ := by
    simp only [Ufn, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]; fun_prop
  have o : ∀ (f : k × k × k → k) (c : k), Continuous f → IsOpen {p | ‖f p - c‖ < 1} := fun f c hf =>
    isOpen_lt (hf.sub continuous_const).norm continuous_const
  exact (o _ _ c1).and ((o _ _ c2).and ((o _ _ c3).and ((o _ _ c4).and ((o _ _ c6).and (o _ _ cΔ)))))

theorem mem_Uset (C₀ : VariableChange F) (A₀ : WeierstrassCurve F) (h1 : A₀.a₁ = 0) (h3 : A₀.a₃ = 0) :
    (algebraMap F k A₀.a₂, algebraMap F k A₀.a₄, algebraMap F k A₀.a₆) ∈ Uset k C₀ (C₀ • A₀) := by
  have e : Ufn k C₀ (algebraMap F k A₀.a₂, algebraMap F k A₀.a₄, algebraMap F k A₀.a₆) =
      (C₀ • A₀).map (algebraMap F k) := by
    rw [← map_variableChange, Ufn]
    congr 1
    ext <;> simp [h1, h3]
  simp only [Uset, Set.mem_ofPred_eq, e, map_Δ]
  simp
end U

theorem close {F : Fld} (x : LF F) (O : ValuationSubring Qb)
    (hloc : ∀ z (p : x.k), x.j z = algebraMap _ _ p → (O.valuation z < 1 ↔ ‖p‖ < 1))
    (C₀ : VariableChange F) (A₀ : WeierstrassCurve F) (A₂ : WeierstrassCurve Qb) (h1 : A₂.a₁ = 0)
    (h3 : A₂.a₃ = 0) (p : x.k × x.k × x.k) (hp : p ∈ Uset x.k C₀ (C₀ • A₀))
    (e2 : x.j A₂.a₂ = algebraMap _ _ p.1) (e4 : x.j A₂.a₄ = algebraMap _ _ p.2.1)
    (e6 : x.j A₂.a₆ = algebraMap _ _ p.2.2)
    (hi : IsIntegralUnitDiscriminant O.valuation ((C₀.map (algebraMap F Qb)) • A₀.map (algebraMap F Qb))) :
    IsIntegralUnitDiscriminant O.valuation ((C₀.map (algebraMap F Qb)) • A₂) := by
  have hj : ((C₀.map (algebraMap F Qb)) • A₂).map x.j = (Ufn x.k C₀ p).map (algebraMap x.k x.Ω) := by
    have hc : x.j.comp (algebraMap F Qb) = (algebraMap x.k x.Ω).comp (algebraMap F x.k) :=
      RingHom.ext x.cm
    rw [← map_variableChange, Ufn, ← map_variableChange, VariableChange.map_map,
      VariableChange.map_map, hc]
    congr 1
    ext <;> simp [h1, h3, e2, e4, e6]
  rw [map_variableChange] at hi
  have key : ∀ (w : Qb) (u : x.k) (b : F), x.j w = algebraMap _ _ u → ‖u - algebraMap F x.k b‖ < 1 →
      O.valuation (w - algebraMap F Qb b) < 1 := fun w u b hw h =>
    (hloc _ (u - algebraMap F x.k b) (by rw [map_sub, map_sub, hw]; congr 1; exact x.cm b)).2 h
  obtain ⟨p1, p2, p3, p4, p6, pΔ⟩ := hp
  refine int_close _ hi (key _ _ _ (congrArg (·.a₁) hj) p1) (key _ _ _ (congrArg (·.a₂) hj) p2)
    (key _ _ _ (congrArg (·.a₃) hj) p3) (key _ _ _ (congrArg (·.a₄) hj) p4)
    (key _ _ _ (congrArg (·.a₆) hj) p6) ?_
  rw [map_Δ]
  refine key _ _ _ ?_ pΔ
  have := congrArg (·.Δ) hj
  simpa only [map_Δ] using this

end MoretBaillyTheory.AbsoluteGaloisTransfer
end
end
section
open Matrix EllipticTateModule CharactersWithLocalConditions AutomorphyLiftingStatement WeierstrassCurve IsLocalRing
open scoped Classical Pointwise
noncomputable section
namespace MoretBaillyTheory.AbsoluteGaloisTransfer

theorem isAlgClosure_algebraicNumbers (F : Fld) : IsAlgClosure F Qb := by
  have : IsAlgClosure ℚ Qb := AlgebraicClosure.instIsAlgClosure ℚ
  have : Algebra.IsAlgebraic ℚ Qb := IsAlgClosure.isAlgebraic
  exact ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩

def ti (g : G) : Qb ≃+* Qb := (g⁻¹ : G).toRingEquiv

theorem centre_comap_smul {O : ValuationSubring Qb} {P : Ideal Zb} (hO : IsValuationRingOf O P) (g : G) :
    IsValuationRingOf (O.comap (ti g : Qb →+* Qb)) (g • P) := by
  intro x
  have e : ti g (x : Qb) = ((g⁻¹ • x : Zb) : Qb) := rfl
  refine ⟨?_, ?_⟩
  · rw [ValuationSubring.mem_comap]
    exact (hO (g⁻¹ • x)).1
  · rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, cm_lt, e]
    exact (hO (g⁻¹ • x)).2

theorem good_of {F' : Fld} {P : Ideal Zb} {O : ValuationSubring Qb} (hO : IsValuationRingOf O P) (g : G)
    (C : VariableChange Qb) (A' : WeierstrassCurve Qb)
    (hC : (C.u : Qb) ∈ F' ∧ C.r ∈ F' ∧ C.s ∈ F' ∧ C.t ∈ F')
    (hfix : C.map (ti g : Qb →+* Qb) = C)
    (hint : IsIntegralUnitDiscriminant O.valuation (C • A'.map (ti g : Qb →+* Qb))) :
    ∃ a, GoodAt F' A' (g • P) a := by
  have hw : (C • A').map (ti g : Qb →+* Qb) = C • A'.map (ti g : Qb →+* Qb) := by
    rw [← map_variableChange, hfix]
  rw [← hw] at hint
  have hi : IsIntegralUnitDiscriminant (O.comap (ti g : Qb →+* Qb)).valuation (C • A') := by
    refine ⟨(cm_le O _ _).2 hint.a₁, (cm_le O _ _).2 hint.a₂, (cm_le O _ _).2 hint.a₃,
      (cm_le O _ _).2 hint.a₄, (cm_le O _ _).2 hint.a₆, ?_⟩
    have hΔ := hint.Δ
    rw [map_Δ] at hΔ
    refine le_antisymm ((cm_le O (ti g) _).2 hΔ.le) (not_lt.1 fun h => ?_)
    have := (cm_lt O (ti g) _).1 h
    change O.valuation ((ti g : Qb →+* Qb) (C • A').Δ) < 1 at this
    rw [hΔ] at this
    exact lt_irrefl _ this
  exact ⟨_, O.comap (ti g : Qb →+* Qb), C, _, centre_comap_smul hO g, hC, ⟨rd _, hi, rfl⟩, rfl⟩

theorem loc_conj {F F' : Fld} {P : Ideal Zb} (hN : GalOver F F') (hl : AutomorphyLiftingStatement.loc F P ≤ Gal F') {g : G}
    (hg : g ∈ Gal F) : AutomorphyLiftingStatement.loc F (g • P) ≤ Gal F' := by
  intro h hh
  have hd : g⁻¹ * h * g ∈ AutomorphyLiftingStatement.loc F P := by
    refine ⟨?_, (Gal F).mul_mem ((Gal F).mul_mem ((Gal F).inv_mem hg) hh.2) hg⟩
    have e : h • g • P = g • P := hh.1
    change (g⁻¹ * h * g) • P = P
    rw [mul_smul, mul_smul, e, inv_smul_smul]
  have := hN.2 g hg _ (hl hd)
  have e : g * (g⁻¹ * h * g) * g⁻¹ = h := by group
  rwa [e] at this

theorem galOver_of_normal {F : Fld} (N : IntermediateField F Qb) (hN : Normal F N) :
    GalOver F (N.restrictScalars ℚ) := by
  haveI := isAlgClosure_algebraicNumbers F
  refine ⟨fun x hx => N.algebraMap_mem (⟨x, hx⟩ : F), fun g hg h hh => mem_Gal.2 fun x hx => ?_⟩
  have hm : g⁻¹ x ∈ N := by
    have := (IntermediateField.normal_iff_forall_map_le'.1 hN) (lft g⁻¹ ((Gal F).inv_mem hg))
    exact this ⟨x, hx, rfl⟩
  have e : h (g⁻¹ x) = g⁻¹ x := mem_Gal.1 hh _ hm
  change g (h (g⁻¹ x)) = x
  rw [e]
  exact g.apply_symm_apply x

theorem fd_of {F : Fld} (hF : FiniteDimensional ℚ F) (N : IntermediateField F Qb)
    (hN : FiniteDimensional F N) : FiniteDimensional ℚ (N.restrictScalars ℚ) :=
  FiniteDimensional.trans ℚ F N

theorem exists_open {F : Fld} (hF : FiniteDimensional ℚ F) (N₀ N₁ : Fld)
    (h₀ : FiniteDimensional ℚ N₀) (h₁ : FiniteDimensional ℚ N₁) :
    ∃ N : IntermediateField F Qb, FiniteDimensional F N ∧
      ∀ σ ∈ N.fixingSubgroup, RestrictScalarsRat₃ σ ∈ Gal N₀ ∧ RestrictScalarsRat₃ σ ∈ Gal N₁ := by
  have hle : F ≤ F ⊔ (N₀ ⊔ N₁) := le_sup_left
  have hfd : FiniteDimensional ℚ (F ⊔ (N₀ ⊔ N₁) : Fld) := inferInstance
  refine ⟨IntermediateField.extendScalars hle, ?_, fun σ hσ => ⟨?_, ?_⟩⟩
  · have : FiniteDimensional ℚ (IntermediateField.extendScalars hle) := hfd
    exact Module.Finite.of_restrictScalars_finite ℚ F _
  · exact mem_Gal.2 fun x hx => hσ ⟨x, (le_sup_right : _ ≤ F ⊔ (N₀ ⊔ N₁)) ((le_sup_left : _ ≤ N₀ ⊔ N₁) hx)⟩
  · exact mem_Gal.2 fun x hx => hσ ⟨x, (le_sup_right : _ ≤ F ⊔ (N₀ ⊔ N₁)) ((le_sup_right : _ ≤ N₀ ⊔ N₁) hx)⟩

def mkHom {F : Fld} {M : Type} [Group M] (r : G → M) (h : IsHom (Gal F) r) : (Qb ≃ₐ[F] Qb) →* M where
  toFun σ := r (RestrictScalarsRat₃ σ)
  map_one' := by
    have := h 1 (Gal F).one_mem 1 (Gal F).one_mem
    rw [mul_one] at this
    exact left_eq_mul.1 this
  map_mul' σ τ := h _ (restrictScalarsRat_mem_gal σ) _ (restrictScalarsRat_mem_gal τ)

theorem not_sq {F : Fld} {c : G} (hc : IsComplexConjugation₄ c) (hcF : c ∈ Gal F) : ¬ IsSquare (-1 : F) := by
  rintro ⟨a, ha⟩
  obtain ⟨φ, hφ⟩ := hc
  have e1 : c (a : Qb) = a := mem_Gal.1 hcF _ a.2
  have e2 := hφ (a : Qb)
  rw [e1] at e2
  obtain ⟨t, ht⟩ := Complex.conj_eq_iff_real.1 e2.symm
  have e3 : (a : Qb) * a = -1 := by exact_mod_cast congrArg (Subtype.val) ha.symm
  have e4 := congrArg φ e3
  rw [map_mul, ht, map_neg, map_one] at e4
  have e5 : t * t = -1 := by exact_mod_cast e4
  nlinarith [mul_self_nonneg t]

end MoretBaillyTheory.AbsoluteGaloisTransfer
end
end
section
open Matrix EllipticTateModule CharactersWithLocalConditions AutomorphyLiftingStatement WeierstrassCurve
open scoped Classical Pointwise
noncomputable section
namespace MoretBaillyTheory.AbsoluteGaloisTransfer

theorem core (yn : AuxiliaryCurveExistsWithLocalCurves) (locf : T.LocalCompletionsExist) (l₂ : Fin 2 → ℕ) (F : Fld) (E₀ : WeierstrassCurve F)
    (r : ∀ i, Rep 2 (ZMod (l₂ i))) (β : ∀ i, (Fin 2 → ZMod (l₂ i)) →+ Pt (E₀.map (algebraMap F Qb)))
    (S : Finset (Ideal Zb)) (A₀ : S → WeierstrassCurve F)
    (hpr : ∀ i, (l₂ i).Prime) (h2 : ∀ i, l₂ i ≠ 2) (hne : l₂ 0 ≠ l₂ 1) (hTR : TR F)
    (e1 : E₀.a₁ = 0) (e3 : E₀.a₃ = 0) (eΔ : E₀.Δ ≠ 0) (hFz : ∀ i, EllipticTateModule.IsOpenKernelHom (Gal F) (r i))
    (hB : ∀ i, IsTorsionBasis₂ _ _ (β i))
    (hdet : ∀ i, ∀ g ∈ Gal F, ∀ M, Eqv _ (β i) 1 g M → M.det = (r i g).val.det)
    (hc : ∀ i, ∀ c ∈ Gal F, IsComplexConjugation₄ c → SEq _ (β i) {c} (r i))
    (hS : ∀ P ∈ S, ∀ P' ∈ S, Same F P P' → P = P') (hmax : ∀ P ∈ S, P.IsMaximal)
    (hA : ∀ P : S, (A₀ P).a₁ = 0 ∧ (A₀ P).a₃ = 0 ∧ (A₀ P).Δ ≠ 0)
    (hgood : ∀ P : S, ∃ a, GoodAt F ((A₀ P).map (algebraMap F Qb)) P a)
    (halt : ∀ P : S, (A₀ P = E₀ ∧ ∀ i, SEq _ (β i) (AutomorphyLiftingStatement.loc F P) (r i)) ∨
      (∀ i γ, IsTorsionBasis₂ ((A₀ P).map (algebraMap F Qb)) (l₂ i) γ → SEq _ γ (AutomorphyLiftingStatement.loc F P) (r i))) :
    ∃ (F' : Fld) (A' : WeierstrassCurve Qb), GalOver F F' ∧ TR F' ∧ IsEllipticCurveOver F' A' ∧
      (∀ P ∈ S, ∀ g ∈ Gal F, AutomorphyLiftingStatement.loc F (g • P) ≤ Gal F' ∧ ∃ a, GoodAt F' A' (g • P) a) ∧
      ∀ i, ∃ α, IsTorsionBasis₂ A' (l₂ i) α ∧ ∀ σ ∈ Gal F', Eqv A' α 1 σ (r i σ).val := by
  have := isAlgClosure_algebraicNumbers F
  obtain ⟨R, iR, nR, x, c, hdense, hP, hR, hTRN⟩ := locf F hTR S hmax hS
  have hsq : ¬ IsSquare (-1 : F) := not_sq (hR nR.some).1 (hR nR.some).2.1
  have hloc0 : ∀ P : S, ∃ (O : ValuationSubring Qb) (C₀ : VariableChange F), IsValuationRingOf O P ∧
      IsIntegralUnitDiscriminant O.valuation ((C₀.map (algebraMap F Qb)) • (A₀ P).map (algebraMap F Qb)) := by
    intro P
    obtain ⟨a, O, C, W', hO, hC, hG, -⟩ := hgood P
    obtain ⟨C₀, rfl⟩ := exists_vc C hC
    exact ⟨O, C₀, hO, hG.int⟩
  choose O C₀ hCtr hInt using hloc0
  let ρ : ∀ i, (Qb ≃ₐ[F] Qb) →* GL (Fin 2) (ZMod (l₂ i)) := fun i => mkHom (r i) (hFz i).1
  have hρ : ∀ i σ, ρ i σ = r i (RestrictScalarsRat₃ σ) := fun i σ => rfl
  have hLev : Lev F Qb l₂ ρ := by
    refine ⟨hpr, h2, hne, ?_⟩
    obtain ⟨N₀, f₀, k₀⟩ := (hFz 0).2
    obtain ⟨N₁, f₁, k₁⟩ := (hFz 1).2
    obtain ⟨N, hN, hσ⟩ := exists_open hTR.1 N₀ N₁ f₀ f₁
    refine ⟨N, hN, fun σ hs i => ?_⟩
    rw [hρ]
    fin_cases i
    · exact k₀ _ ⟨restrictScalarsRat_mem_gal σ, (hσ σ hs).1⟩
    · exact k₁ _ ⟨restrictScalarsRat_mem_gal σ, (hσ σ hs).2⟩
  let D : S ⊕ R → Set (Qb ≃ₐ[F] Qb) :=
    Sum.elim (fun P => {σ | RestrictScalarsRat₃ σ ∈ AutomorphyLiftingStatement.loc F P.1}) (fun q => {σ | RestrictScalarsRat₃ σ = c q})
  let E₁ : S ⊕ R → WeierstrassCurve F := Sum.elim A₀ (fun _ => E₀)
  let S₀ : Set (S ⊕ R) :=
    {v | Sum.elim (fun P => A₀ P = E₀ ∧ ∀ i, SEq _ (β i) (AutomorphyLiftingStatement.loc F P) (r i)) (fun _ => True) v}
  let U : ∀ v : S ⊕ R, Set ((x v).k × (x v).k × (x v).k) := fun v =>
    Sum.rec (motive := fun v => Set ((x v).k × (x v).k × (x v).k))
      (fun P => Uset (x (.inl P)).k (C₀ P) (C₀ P • A₀ P)) (fun _ => Set.univ) v
  have hcm : ∀ v (a : F), (x v).j (algebraMap F Qb a) =
      algebraMap (x v).k (x v).Ω (algebraMap F (x v).k a) := fun v a => (x v).cm a
  have hrat : ∀ v z, (∀ σ ∈ D v, σ z = z) → (x v).j z ∈ Set.range (algebraMap (x v).k (x v).Ω) := by
    rintro (P | q) z hz
    · exact ((hP P).1 z).2 fun g hg => by
        have := hz (lft g hg.2) (by show RestrictScalarsRat₃ (lft g hg.2) ∈ AutomorphyLiftingStatement.loc F P.1; rw [restrictScalarsAut_lft]; exact hg)
        exact this
    · exact (hR q).2.2 z (hz (lft (c q) (hR q).2.1) (restrictScalarsAut_lft _ _))
  have hE₁ : ∀ v, (E₁ v).a₁ = 0 ∧ (E₁ v).a₃ = 0 ∧ (E₁ v).Δ ≠ 0 := by
    rintro (P | q)
    · exact hA P
    · exact ⟨e1, e3, eΔ⟩
  have hdet' : ∀ i (σ : Qb ≃ₐ[F] Qb) M, Eqv _ (β i) 1 σ M → M.det = (ρ i σ).val.det :=
    fun i σ M h => hdet i (RestrictScalarsRat₃ σ) (restrictScalarsRat_mem_gal σ) M h
  have hS₀ : ∀ v ∈ S₀, ∀ i, ∃ g, g.det = 1 ∧ ∀ σ ∈ D v, Eqv _ (β i) g σ (ρ i σ).val := by
    rintro (P | q) hv i
    · obtain ⟨g, hg, h⟩ := hv.2 i
      exact ⟨g, hg, fun σ hσ => h (RestrictScalarsRat₃ σ) hσ⟩
    · obtain ⟨g, hg, h⟩ := hc i (c q) (hR q).2.1 (hR q).1
      refine ⟨g, hg, fun σ hσ => ?_⟩
      have e : RestrictScalarsRat₃ σ = c q := hσ
      have := h (c q) rfl
      rw [← e] at this
      exact this
  have hS₀' : ∀ v ∉ S₀, ∀ i (β₁ : (Fin 2 → ZMod (l₂ i)) →+ Pt ((E₁ v).map (algebraMap F Qb))),
      IsTorsionBasis₂ _ _ β₁ → ∃ g, g.det = 1 ∧ ∀ σ ∈ D v, Eqv _ β₁ g σ (ρ i σ).val := by
    rintro (P | q) hv i β₁ hβ
    · obtain ⟨g, hg, h⟩ := (halt P).resolve_left hv i β₁ hβ
      exact ⟨g, hg, fun σ hσ => h (RestrictScalarsRat₃ σ) hσ⟩
    · exact absurd trivial hv
  have hUo : ∀ v, IsOpen (U v) := by
    rintro (P | q)
    · exact Uset_open _ _ _
    · exact isOpen_univ
  have hU₁ : ∀ v ∈ S₀, (algebraMap F (x v).k E₀.a₂, algebraMap F (x v).k E₀.a₄,
      algebraMap F (x v).k E₀.a₆) ∈ U v := by
    rintro (P | q) hv
    · have e : A₀ P = E₀ := hv.1
      show _ ∈ Uset _ _ _
      rw [← e]
      exact mem_Uset _ _ _ (hA P).1 (hA P).2.1
    · exact Set.mem_univ _
  have hU₂ : ∀ v ∉ S₀, (algebraMap F (x v).k (E₁ v).a₂, algebraMap F (x v).k (E₁ v).a₄,
      algebraMap F (x v).k (E₁ v).a₆) ∈ U v := by
    rintro (P | q) hv
    · exact mem_Uset _ _ _ (hA P).1 (hA P).2.1
    · exact Set.mem_univ _
  obtain ⟨N, A', hfd, hnorm, hratN, a1, a3, hΔ, m2, m4, m6, hα, hU⟩ :=
    yn F Qb (S ⊕ R) (fun v => (x v).k) (fun v => (x v).Ω) (fun v => (x v).j) D hsq hdense hcm hrat
      E₀ E₁ e1 e3 eΔ hE₁ l₂ ρ hLev β hB hdet' S₀ hS₀ hS₀' U hUo hU₁ hU₂
  have hF'fd : FiniteDimensional ℚ (N.restrictScalars ℚ) := fd_of hTR.1 N hfd
  have hGO : GalOver F (N.restrictScalars ℚ) := galOver_of_normal N hnorm
  have hTR' : TR (N.restrictScalars ℚ) := hTRN _ hF'fd hGO fun q z hz => hratN (.inr q) z hz
  have hl : ∀ P : S, AutomorphyLiftingStatement.loc F P ≤ Gal (N.restrictScalars ℚ) := fun P g hg =>
    mem_Gal.2 fun z hz => ((hP P).1 z).1 (hratN (.inl P) z hz) g hg
  refine ⟨N.restrictScalars ℚ, A', hGO, hTR', ⟨hF'fd, by rw [a1]; exact zero_mem _, m2,
    by rw [a3]; exact zero_mem _, m4, m6, hΔ⟩, ?_, ?_⟩
  · intro P hPS g hg
    refine ⟨loc_conj hGO (hl ⟨P, hPS⟩) hg, ?_⟩
    obtain ⟨p, hpU, e2, e4, e6⟩ := hU (.inl ⟨P, hPS⟩) (lft g⁻¹ ((Gal F).inv_mem hg))
    have hfixF : ∀ a : F, ti g (algebraMap F Qb a) = algebraMap F Qb a := fun a =>
      mem_Gal.1 ((Gal F).inv_mem hg) _ a.2
    refine good_of (hCtr ⟨P, hPS⟩) g ((C₀ ⟨P, hPS⟩).map (algebraMap F Qb)) A'
      ⟨N.algebraMap_mem _, N.algebraMap_mem _, N.algebraMap_mem _, N.algebraMap_mem _⟩ ?_ ?_
    · rw [VariableChange.map_map]
      congr 1
      exact RingHom.ext hfixF
    · exact close (x (.inl ⟨P, hPS⟩)) (O ⟨P, hPS⟩) ((hP ⟨P, hPS⟩).2 _ (hCtr ⟨P, hPS⟩)) (C₀ ⟨P, hPS⟩)
        (A₀ ⟨P, hPS⟩) (A'.map (ti g : Qb →+* Qb)) (by simp [a1]) (by simp [a3]) p hpU e2 e4 e6
        (hInt ⟨P, hPS⟩)
  · intro i
    obtain ⟨α, hαB, h⟩ := hα i
    refine ⟨α, hαB, fun σ hσ => ?_⟩
    have hσF : σ ∈ Gal F := mem_Gal.2 fun z hz => mem_Gal.1 hσ z (hGO.1 hz)
    have := h (lft σ hσF) (fun z => mem_Gal.1 hσ z z.2)
    have e : ρ i (lft σ hσF) = r i σ := congrArg (r i) (restrictScalarsAut_lft σ hσF)
    rw [e] at this
    exact this

end MoretBaillyTheory.AbsoluteGaloisTransfer
end
end
section
open Matrix EllipticTateModule CharactersWithLocalConditions AutomorphyLiftingStatement WeierstrassCurve
open scoped Classical Pointwise
noncomputable section
namespace MoretBaillyTheory.AbsoluteGaloisTransfer

def pr {T : ℕ → Type} {a b : ℕ} (u : T a) (w : T b) : ∀ i : Fin 2, T (![a, b] i) :=
  Fin.cons (α := fun i => T (![a, b] i)) u
    (Fin.cons (α := fun j : Fin 1 => T (![a, b] j.succ)) w finZeroElim)

theorem forall_fin_two_of {Q : Fin 2 → Prop} (h0 : Q 0) (h1 : Q 1) : ∀ i, Q i := by
  intro i
  fin_cases i
  · exact h0
  · exact h1

theorem coef {F : Fld} (W₀ : WeierstrassCurve F) (h1 : (W₀.map (algebraMap F Qb)).a₁ = 0)
    (h3 : (W₀.map (algebraMap F Qb)).a₃ = 0) (hΔ : (W₀.map (algebraMap F Qb)).Δ ≠ 0) :
    W₀.a₁ = 0 ∧ W₀.a₃ = 0 ∧ W₀.Δ ≠ 0 := by
  refine ⟨(map_eq_zero_iff _ (algebraMap F Qb).injective).1 h1,
    (map_eq_zero_iff _ (algebraMap F Qb).injective).1 h3, fun h => hΔ ?_⟩
  rw [map_Δ, h, map_zero]

theorem map_inj {F : Fld} {W₀ W₁ : WeierstrassCurve F}
    (h : W₀.map (algebraMap F Qb) = W₁.map (algebraMap F Qb)) : W₀ = W₁ := by
  have i := (algebraMap F Qb).injective
  apply WeierstrassCurve.ext
  · exact i (congrArg (·.a₁) h)
  · exact i (congrArg (·.a₂) h)
  · exact i (congrArg (·.a₃) h)
  · exact i (congrArg (·.a₄) h)
  · exact i (congrArg (·.a₆) h)

end MoretBaillyTheory.AbsoluteGaloisTransfer

namespace MoretBaillyTheory

theorem twistedCurvePoint_of (yn : MoretBaillyTheory.AuxiliaryCurveExistsWithLocalCurves) (locf : MoretBaillyTheory.T.LocalCompletionsExist) : MoretBaillyTheory.T.AuxiliaryCurveOverNumberFields := by
  intro l l' F E r r' β β' S A hl hl' h2 h2' hne hTR hE a1 a3 hFz hFz' hB hB' hdet hdet' hc hS hAll
  obtain ⟨E₀, rfl⟩ := AbsoluteGaloisTransfer.exists_desc hE
  have hA0 : ∀ P : S, ∃ W₀ : WeierstrassCurve F, W₀.map (algebraMap F Qb) = A P := fun P =>
    AbsoluteGaloisTransfer.exists_desc (hAll P P.2).2.1
  choose A₀ hA₀ using hA0
  have hA : ∀ P : S, (A₀ P).a₁ = 0 ∧ (A₀ P).a₃ = 0 ∧ (A₀ P).Δ ≠ 0 := by
    intro P
    obtain ⟨-, ho, b1, b3, -⟩ := hAll P P.2
    exact AbsoluteGaloisTransfer.coef _ (by rw [hA₀]; exact b1) (by rw [hA₀]; exact b3) (by rw [hA₀]; exact ho.ne)
  have hgood : ∀ P : S, ∃ a, GoodAt F ((A₀ P).map (algebraMap F Qb)) P a := by
    intro P
    rw [hA₀]
    exact (hAll P P.2).2.2.2.2.1
  have hE0 := AbsoluteGaloisTransfer.coef E₀ a1 a3 hE.ne
  obtain ⟨F', A', k1, k2, k3, k4, k5⟩ := AbsoluteGaloisTransfer.core yn locf ![l, l'] F E₀
    (AbsoluteGaloisTransfer.pr (T := fun n => Rep 2 (ZMod n)) r r')
    (AbsoluteGaloisTransfer.pr (T := fun n => (Fin 2 → ZMod n) →+ Pt (E₀.map (algebraMap F Qb))) β β') S A₀
    (AbsoluteGaloisTransfer.forall_fin_two_of hl hl') (AbsoluteGaloisTransfer.forall_fin_two_of h2 h2') hne hTR hE0.1 hE0.2.1 hE0.2.2 (AbsoluteGaloisTransfer.forall_fin_two_of hFz hFz')
    (AbsoluteGaloisTransfer.forall_fin_two_of hB hB') (AbsoluteGaloisTransfer.forall_fin_two_of hdet hdet')
    (AbsoluteGaloisTransfer.forall_fin_two_of (fun c h1 h2 => (hc c h1 h2).1) (fun c h1 h2 => (hc c h1 h2).2)) hS
    (fun P hP => (hAll P hP).1) hA hgood (by
      intro P
      rcases (hAll P P.2).2.2.2.2.2 with ⟨e, h0, h1⟩ | ⟨h0, h1⟩
      · left
        exact ⟨AbsoluteGaloisTransfer.map_inj ((hA₀ P).trans e), AbsoluteGaloisTransfer.forall_fin_two_of h0 h1⟩
      · right
        apply AbsoluteGaloisTransfer.forall_fin_two_of
        · rw [hA₀]; exact h0
        · rw [hA₀]; exact h1)
  exact ⟨F', A', k1, k2, k3, k4, k5 0, k5 1⟩

end MoretBaillyTheory

end
end
section
open Matrix EllipticTateModule CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical Pointwise
noncomputable section
namespace MoretBaillyTheory.WeierstrassNormalFormTorsion

section grp
variable {l : ℕ} [Fact l.Prime] {A : Type} [AddCommGroup A]

lemma val_toZModPow_one (x : ℤ_[l]) :
    (((PadicInt.toZModPow 1 x).val : ℕ) : ZMod l) = PadicInt.toZMod x := by
  have : NeZero (l ^ 1) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  have h : PadicInt.toZModPow 1 (x - (((PadicInt.toZModPow 1 x).val : ℕ) : ℤ_[l])) = 0 := by
    rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  have h2 : x - (((PadicInt.toZModPow 1 x).val : ℕ) : ℤ_[l]) ∈ Ideal.span {(l : ℤ_[l]) ^ 1} := by
    rw [← PadicInt.ker_toZModPow]; exact h
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 h2
  have h3 : PadicInt.toZMod (x - (((PadicInt.toZModPow 1 x).val : ℕ) : ℤ_[l])) = 0 := by
    rw [hy]; simp
  rw [map_sub, map_natCast, sub_eq_zero] at h3
  exact h3.symm

lemma nsmul_of_cast {u : A} (hu : l • u = 0) {n m : ℕ} (h : (n : ZMod l) = m) : n • u = m • u := by
  have h1 := (ZMod.natCast_eq_natCast_iff' n m l).1 h
  rw [← Nat.div_add_mod n l, ← Nat.div_add_mod m l, h1, add_nsmul, add_nsmul, mul_comm l, mul_comm l,
    mul_nsmul, mul_nsmul, smul_comm l (n / l) u, smul_comm l (m / l) u, hu]
  simp

lemma zsmul_of_cast {u : A} (hu : l • u = 0) (c : ℤ) : c • u = ((c : ZMod l).val) • u := by
  have h1 : (((c : ZMod l).val : ℤ) : ZMod l) = (c : ZMod l) := by simp
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1
  have h2 : c = ((c : ZMod l).val : ℤ) + (l : ℤ) * k := by omega
  have h3 : ((l : ℤ) * k) • u = 0 := by
    rw [mul_comm, mul_zsmul, natCast_zsmul, hu, smul_zero]
  conv_lhs => rw [h2]
  rw [add_zsmul, h3, add_zero, natCast_zsmul]

lemma exists_injective_torsion_addHom_of_basis {e : ℕ → Fin 2 → A} (h : Bas l e) : ∃ β : (Fin 2 → ZMod l) →+ A,
    (∀ m, β m = ∑ i, (m i).val • e 1 i) ∧ Function.Injective β ∧
      ∀ P : A, l • P = 0 → P ∈ Set.range β := by
  have hl : ∀ i, l • e 1 i = 0 := fun i => by rw [h.succ 0 i, h.zero]
  let β : (Fin 2 → ZMod l) →+ A := AddMonoidHom.mk' (fun m => ∑ i, (m i).val • e 1 i) (by
    intro a b
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_nsmul]
    exact nsmul_of_cast (hl i) (by simp))
  refine ⟨β, fun _ => rfl, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro m hm
    have hm' : ∑ i, (m i).val • e 1 i = 0 := hm
    have h1 : ∑ i, (((m i).val : ℕ) : ℤ) • e 1 i = 0 := by
      rw [← hm']; exact Finset.sum_congr rfl fun i _ => natCast_zsmul _ _
    funext i
    have h2 := h.free 1 _ h1 i
    rw [pow_one] at h2
    have h3 : (((m i).val : ℤ) : ZMod l) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h2
    rw [Int.cast_natCast, ZMod.natCast_zmod_val] at h3
    exact h3
  · intro P hP
    obtain ⟨c, hc⟩ := h.span 1 P (by rwa [pow_one])
    refine ⟨fun i => (c i : ZMod l), ?_⟩
    rw [hc]
    show ∑ i, ((c i : ZMod l)).val • e 1 i = ∑ i, c i • e 1 i
    exact Finset.sum_congr rfl fun i _ => (zsmul_of_cast (hl i) (c i)).symm

lemma basis_map_toZMod_mulVec {e : ℕ → Fin 2 → A} (h : Bas l e) {β : (Fin 2 → ZMod l) →+ A}
    (hβ : ∀ m, β m = ∑ i, (m i).val • e 1 i) (f : A →+ A) {M : Matrix (Fin 2) (Fin 2) ℤ_[l]}
    (hM : Mx l e f M) (m : Fin 2 → ZMod l) :
    β ((M.map PadicInt.toZMod) *ᵥ m) = f (β m) := by
  have hl : ∀ i, l • e 1 i = 0 := fun i => by rw [h.succ 0 i, h.zero]
  have key : ∀ j, f (e 1 j) = β (fun i => PadicInt.toZMod (M i j)) := fun j => by
    rw [hM 1 j, hβ]
    refine Finset.sum_congr rfl fun i _ => nsmul_of_cast (hl i) ?_
    show _ = (((PadicInt.toZMod (M i j)).val : ℕ) : ZMod l)
    rw [val_toZModPow_one, ZMod.natCast_zmod_val]
  have h1 : (M.map PadicInt.toZMod) *ᵥ m = ∑ j, (m j).val • (fun i => PadicInt.toZMod (M i j)) := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, Matrix.map_apply,
      Fin.sum_univ_two]
    simp only [nsmul_eq_mul, ZMod.natCast_zmod_val]
    ring
  rw [h1, map_sum, hβ m, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_nsmul, map_nsmul, key]
end grp

section mat
variable {K : Type} [Field K]

lemma mat_ext {p : ℕ} {M M' : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : ∀ m, M *ᵥ m = M' *ᵥ m) :
    M = M' := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa using this

lemma eqv_unique {W : WeierstrassCurve K} {p : ℕ} {β : (Fin 2 → ZMod p) →+ Pt W}
    (hi : Function.Injective β) {σ : K → K} {M M' : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : Eqv W β 1 σ M) (h' : Eqv W β 1 σ M') : M = M' := by
  refine mat_ext fun m => hi ?_
  have h1 := h m
  have h2 := h' m
  rw [Matrix.one_mulVec] at h1 h2
  rw [h1, h2, Matrix.one_mulVec]

lemma eqv_conj {W : WeierstrassCurve K} {p : ℕ} {β : (Fin 2 → ZMod p) →+ Pt W} {σ : K → K}
    {M R g : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : Eqv W β 1 σ M) (hg : M * g = g * R) :
    Eqv W β g σ R := by
  intro m
  have h1 := h (g *ᵥ m)
  rw [Matrix.one_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, hg, ← Matrix.mulVec_mulVec] at h1
  exact h1

lemma inv_diag {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (A : Matrix (Fin 2) (Fin 2) (ZMod p))
    (h1 : A * A = 1) (h2 : A.det = -1) :
    ∃ X : Matrix (Fin 2) (Fin 2) (ZMod p), X.det = 1 ∧ A * X = X * !![1, 0; 0, -1] := by
  have two : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 this)
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, A = !![a, b; c, d] :=
    ⟨_, _, _, _, Matrix.eta_fin_two A⟩
  rw [Matrix.det_fin_two_of] at h2
  rw [Matrix.mul_fin_two, Matrix.one_fin_two] at h1
  have e1 : a * a + b * c = 1 := by simpa using congrFun (congrFun h1 0) 0
  have e2 : a * b + b * d = 0 := by simpa using congrFun (congrFun h1 0) 1
  have e3 : c * a + d * c = 0 := by simpa using congrFun (congrFun h1 1) 0
  have e4 : c * b + d * d = 1 := by simpa using congrFun (congrFun h1 1) 1
  have t0 : a + d = 0 := by
    by_contra ht
    have ha : a = 0 := by
      have : a * (a + d) = 0 := by linear_combination e1 + h2
      exact (mul_eq_zero.1 this).resolve_right ht
    have hd : d = 0 := by
      have : d * (a + d) = 0 := by linear_combination e4 + h2
      exact (mul_eq_zero.1 this).resolve_right ht
    exact ht (by rw [ha, hd, add_zero])
  obtain rfl : d = -a := by linear_combination t0
  by_cases hc : c = 0
  · subst hc
    have hsq : (a - 1) * (a + 1) = 0 := by linear_combination e1
    rcases mul_eq_zero.1 hsq with ha | ha
    · obtain rfl : a = 1 := by linear_combination ha
      refine ⟨!![1, -b / 2; 0, 1], by simp [Matrix.det_fin_two_of], ?_⟩
      rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring
    · obtain rfl : a = -1 := by linear_combination ha
      refine ⟨!![b / 2, -1; 1, 0], by simp [Matrix.det_fin_two_of], ?_⟩
      rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring
  · refine ⟨!![(a + 1) / (2 * c), a - 1; 1 / 2, c], ?_, ?_⟩
    · rw [Matrix.det_fin_two_of]; field_simp; ring
    · rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
      have hb : b * c = 1 - a * a := by linear_combination e1
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> first | linear_combination | linear_combination hb

lemma inv_conj {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {A B : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hA : A * A = 1) (hA' : A.det = -1) (hB : B * B = 1) (hB' : B.det = -1) :
    ∃ g : Matrix (Fin 2) (Fin 2) (ZMod p), g.det = 1 ∧ A * g = g * B := by
  obtain ⟨X, hX, hX'⟩ := inv_diag hp A hA hA'
  obtain ⟨Y, hY, hY'⟩ := inv_diag hp B hB hB'
  have u : IsUnit Y.det := by rw [hY]; exact isUnit_one
  refine ⟨X * Y⁻¹, by rw [Matrix.det_mul, Matrix.det_nonsing_inv, hX, hY]; simp, ?_⟩
  have h1 : !![(1 : ZMod p), 0; 0, -1] * Y⁻¹ = Y⁻¹ * B := by
    have : Y⁻¹ * (B * Y) * Y⁻¹ = Y⁻¹ * (Y * !![(1 : ZMod p), 0; 0, -1]) * Y⁻¹ := by rw [hY']
    rw [← Matrix.mul_assoc Y⁻¹ Y, Matrix.nonsing_inv_mul _ u, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv _ u, Matrix.mul_one] at this
    exact this.symm
  rw [← Matrix.mul_assoc, hX', Matrix.mul_assoc, h1, Matrix.mul_assoc]
end mat
end MoretBaillyTheory.WeierstrassNormalFormTorsion
end
end
section
open Matrix EllipticTateModule CharactersWithLocalConditions AutomorphyLiftingStatement WeierstrassCurve
open scoped Classical Pointwise
noncomputable section
namespace MoretBaillyTheory.WeierstrassNormalFormTorsion

lemma apply_eq_self_of_mem_gal₂ {F : Fld} {g : G} (hg : g ∈ Gal F) {x : Qb} (hx : x ∈ F) : g x = x :=
  (IntermediateField.mem_fixingSubgroup_iff F g).1 hg x hx

def InF (F : Fld) (C : VariableChange Qb) : Prop := (C.u : Qb) ∈ F ∧ C.r ∈ F ∧ C.s ∈ F ∧ C.t ∈ F

lemma InF.inv_mem {F : Fld} {C : VariableChange Qb} (h : InF F C) : ((C.u⁻¹ : Qbˣ) : Qb) ∈ F := by
  rw [Units.val_inv_eq_inv_val]; exact InvMemClass.inv_mem h.1

lemma InF.mul {F : Fld} {C C' : VariableChange Qb} (h : InF F C) (h' : InF F C') : InF F (C * C') := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨h1', h2', h3', h4'⟩ := h'
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [VariableChange.mul_def, Units.val_mul] <;>
    apply_rules [add_mem, mul_mem, pow_mem]

lemma InF.inv {F : Fld} {C : VariableChange Qb} (h : InF F C) : InF F C⁻¹ := by
  have hi := h.inv_mem
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨hi, ?_, ?_, ?_⟩ <;> simp only [VariableChange.inv_def] <;>
    apply_rules [add_mem, mul_mem, pow_mem, neg_mem, sub_mem]

lemma definedOver_variableChange_smul {F : Fld} {W : WeierstrassCurve Qb} {C : VariableChange Qb} (h : IsEllipticCurveOver F W) (hC : InF F C) :
    IsEllipticCurveOver F (C • W) := by
  have hi := hC.inv_mem
  obtain ⟨h1, h2, h3, h4⟩ := hC
  have n2 : (2 : Qb) ∈ F := ofNat_mem F 2
  have n3 : (3 : Qb) ∈ F := ofNat_mem F 3
  refine ⟨h.fd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [variableChange_a₁]; apply_rules [add_mem, mul_mem, pow_mem, neg_mem, sub_mem, h.a₁]
  · rw [variableChange_a₂]; apply_rules [add_mem, mul_mem, pow_mem, neg_mem, sub_mem, h.a₁, h.a₂]
  · rw [variableChange_a₃]; apply_rules [add_mem, mul_mem, pow_mem, neg_mem, sub_mem, h.a₁, h.a₃]
  · rw [variableChange_a₄]
    apply_rules [add_mem, mul_mem, pow_mem, neg_mem, sub_mem, h.a₁, h.a₂, h.a₃, h.a₄]
  · rw [variableChange_a₆]
    apply_rules [add_mem, mul_mem, pow_mem, neg_mem, sub_mem, h.a₁, h.a₂, h.a₃, h.a₄, h.a₆]
  · rw [variableChange_Δ]; exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) h.ne

def nfC (W : WeierstrassCurve Qb) : VariableChange Qb := ⟨1, 0, -W.a₁ / 2, -W.a₃ / 2⟩
def nf (W : WeierstrassCurve Qb) : WeierstrassCurve Qb := nfC W • W

lemma nf_a₁ (W : WeierstrassCurve Qb) : (nf W).a₁ = 0 := by
  simp only [nf, variableChange_a₁, nfC, inv_one, Units.val_one, one_mul]; ring

lemma nf_a₃ (W : WeierstrassCurve Qb) : (nf W).a₃ = 0 := by
  simp only [nf, variableChange_a₃, nfC, inv_one, Units.val_one, one_pow, one_mul, zero_mul, add_zero]; ring

lemma normalFormChange_definedOver {F : Fld} {W : WeierstrassCurve Qb} (h : IsEllipticCurveOver F W) : InF F (nfC W) :=
  ⟨one_mem F, zero_mem F, div_mem (neg_mem h.a₁) (ofNat_mem F 2), div_mem (neg_mem h.a₃) (ofNat_mem F 2)⟩

lemma definedOver_normalForm {F : Fld} {W : WeierstrassCurve Qb} (h : IsEllipticCurveOver F W) : IsEllipticCurveOver F (nf W) := definedOver_variableChange_smul h (normalFormChange_definedOver h)

lemma map_fix {F : Fld} {g : G} (hg : g ∈ Gal F) {W : WeierstrassCurve Qb} (h : IsEllipticCurveOver F W) :
    W.map (g : Qb →+* Qb) = W := by
  rcases W with ⟨a1, a2, a3, a4, a6⟩
  simp only [WeierstrassCurve.map, WeierstrassCurve.mk.injEq]
  exact ⟨apply_eq_self_of_mem_gal₂ hg h.a₁, apply_eq_self_of_mem_gal₂ hg h.a₂, apply_eq_self_of_mem_gal₂ hg h.a₃, apply_eq_self_of_mem_gal₂ hg h.a₄, apply_eq_self_of_mem_gal₂ hg h.a₆⟩

lemma variableChange_map_eq_of_mem_gal {F : Fld} {g : G} (hg : g ∈ Gal F) {C : VariableChange Qb} (h : InF F C) :
    C.map (g : Qb →+* Qb) = C := by
  rcases C with ⟨u, r, s, t⟩
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [VariableChange.map, VariableChange.mk.injEq]
  exact ⟨Units.ext (by simpa using apply_eq_self_of_mem_gal₂ hg h1), apply_eq_self_of_mem_gal₂ hg h2, apply_eq_self_of_mem_gal₂ hg h3, apply_eq_self_of_mem_gal₂ hg h4⟩

lemma nf_e (hpm : T.PointMapAdditive) {F : Fld} {W : WeierstrassCurve Qb} (h : IsEllipticCurveOver F W) :
    ∃ e : Pt (nf W) ≃+ Pt W, ∀ g ∈ Gal F, ∀ P, e (pm (nf W) (nf W) g P) = pm W W g (e P) := by
  obtain ⟨-, h2⟩ := hpm Qb Qb W
  obtain ⟨e, -, he⟩ := h2 (nfC W) (nf W) rfl
  exact ⟨e, fun g hg P => he (g : Qb →+* Qb) (map_fix hg h) (variableChange_map_eq_of_mem_gal hg (normalFormChange_definedOver h)) P⟩

lemma goodAt_nf {F : Fld} {W : WeierstrassCurve Qb} (h : IsEllipticCurveOver F W) {P : Ideal Zb} {a : ℤ}
    (hg : GoodAt F W P a) : GoodAt F (nf W) P a := by
  obtain ⟨O, C₀, W', hO, hC, hG, ha⟩ := hg
  refine ⟨O, C₀ * (nfC W)⁻¹, W', hO, InF.mul hC (InF.inv (normalFormChange_definedOver h)), ?_, ha⟩
  rw [nf, smul_smul, inv_mul_cancel_right]; exact hG

lemma isTorsionBasis_comp_addEquiv_symm {W₁ W : WeierstrassCurve Qb} (e : Pt W₁ ≃+ Pt W) {p : ℕ} {β : (Fin 2 → ZMod p) →+ Pt W}
    (h : IsTorsionBasis₂ W p β) : IsTorsionBasis₂ W₁ p (e.symm.toAddMonoidHom.comp β) := by
  refine ⟨e.symm.injective.comp h.1, fun P hP => ?_⟩
  obtain ⟨m, hm⟩ := h.2 (e P) (by rw [← map_nsmul, hP, map_zero])
  exact ⟨m, by simp [hm]⟩

lemma eqv_e {W₁ W : WeierstrassCurve Qb} (e : Pt W₁ ≃+ Pt W) {σ : Qb → Qb}
    (he : ∀ P, e (pm W₁ W₁ σ P) = pm W W σ (e P)) {p : ℕ} {β : (Fin 2 → ZMod p) →+ Pt W}
    {g M : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : Eqv W β g σ M) :
    Eqv W₁ (e.symm.toAddMonoidHom.comp β) g σ M := by
  intro m
  apply e.injective
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]
  rw [he, AddEquiv.apply_symm_apply]
  exact h m
end MoretBaillyTheory.WeierstrassNormalFormTorsion
end
end
section
open Matrix EllipticTateModule CharactersWithLocalConditions AutomorphyLiftingStatement WeierstrassCurve
open scoped Classical Pointwise
noncomputable section
namespace MoretBaillyTheory.WeierstrassNormalFormTorsion

lemma um_ez_eq_neg_one_of_cc (p : ℕ) [Fact p.Prime] {c : G} (hc : IsComplexConjugation₄ c) : um p (ez p c) = -1 := by
  obtain ⟨φ, hφ⟩ := hc
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (p ^ 1)
  have hs := cyclotomicCharacter.spec p (L := Qb) (n := 1) c.toRingEquiv ζ hζ.pow_eq_one
  set k := ((cyclotomicCharacter Qb p c.toRingEquiv).val.toZModPow 1).val with hk
  have hp0 : p ^ 1 ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hn : ‖φ ζ‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hζ.pow_eq_one, map_one]) hp0
  have h1 : φ (ζ ^ (k + 1)) = 1 := by
    rw [pow_succ, map_mul, ← hs]
    have : φ (c ζ) = star (φ ζ) := hφ ζ
    rw [show c.toRingEquiv ζ = c ζ from rfl, this, Complex.star_def, Complex.conj_mul', hn]
    simp
  have h2 : ζ ^ (k + 1) = 1 := φ.injective (by rw [h1, map_one])
  have h3 := (hζ.pow_eq_one_iff_dvd _).1 h2
  rw [pow_one] at h3
  have h4 : ((k + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h3
  apply Units.ext
  show PadicInt.toZMod (cyclotomicCharacter Qb p c.toRingEquiv).val = -1
  rw [← val_toZModPow_one, ← hk]
  push_cast at h4
  linear_combination h4

lemma cc_sq {c : G} (hc : IsComplexConjugation₄ c) : c * c = 1 := by
  obtain ⟨φ, hφ⟩ := hc
  ext z
  apply φ.injective
  rw [AlgEquiv.mul_apply, hφ, hφ, star_star, AlgEquiv.one_apply]

lemma hom_one {M : Type} [Group M] {H : Subgroup G} {r : G → M} (h : IsHom H r) : r 1 = 1 := by
  have := h 1 H.one_mem 1 H.one_mem
  rw [mul_one] at this
  exact (mul_eq_left.1 this.symm)

lemma det_reduction_eq_toZMod_det {l : ℕ} [Fact l.Prime] (ρ : Rep 2 ℤ_[l]) (g : G) :
    (md ρ g).val.det = PadicInt.toZMod (ρ g).val.det := (RingHom.map_det _ _).symm

lemma tate_basis {l : ℕ} [Fact l.Prime] {k : Fld} {W : WeierstrassCurve Qb} {e : ℕ → Fin 2 → Pt W}
    {ρ : Rep 2 ℤ_[l]} (hT : Tate k W e ρ)
    (hadd : ∀ g ∈ Gal k, ∀ P Q, act W g (P + Q) = act W g P + act W g Q) :
    ∃ β, IsTorsionBasis₂ W l β ∧ ∀ g ∈ Gal k, Eqv W β 1 g (md ρ g).val := by
  obtain ⟨β, hβ, hi, hr⟩ := exists_injective_torsion_addHom_of_basis hT.1
  refine ⟨β, ⟨hi, hr⟩, fun g hg m => ?_⟩
  rw [Matrix.one_mulVec, Matrix.one_mulVec]
  exact basis_map_toZMod_mulVec hT.1 hβ (AddMonoidHom.mk' (act W g) (hadd g hg)) (hT.2 g hg) m

lemma seq_of_iso {l : ℕ} [Fact l.Prime] {W : WeierstrassCurve Qb} {β₀ γ : (Fin 2 → ZMod l) →+ Pt W}
    {H : Subgroup G} {ρ₀ r : Rep 2 (ZMod l)} (h0 : ∀ σ ∈ H, Eqv W β₀ 1 σ (ρ₀ σ).val)
    (Y : GL (Fin 2) (ZMod l)) (hY : ∀ m, γ m = β₀ (Y.val *ᵥ m)) (hiso : Iso H ρ₀ r) (descentField1 : Cen H r) :
    SEq W γ H r := by
  obtain ⟨X, hX⟩ := hiso
  obtain ⟨Z, hZ, hZc⟩ := descentField1 (Matrix.GeneralLinearGroup.det (X * Y))
  refine ⟨(Y⁻¹ * X⁻¹ * Z).val, ?_, fun σ hσ m => ?_⟩
  · have hz : Matrix.GeneralLinearGroup.det Z = Matrix.GeneralLinearGroup.det (X * Y) :=
      Units.ext (by rw [Matrix.GeneralLinearGroup.val_det_apply]; exact hZ)
    have : Matrix.GeneralLinearGroup.det (Y⁻¹ * X⁻¹ * Z) = 1 := by
      rw [map_mul, map_mul, hz, map_inv, map_inv, map_mul]; group
    have := congrArg Units.val this
    rwa [Matrix.GeneralLinearGroup.val_det_apply] at this
  · have hc : (ρ₀ σ).val * (X⁻¹ * Z).val = (X⁻¹ * Z).val * (r σ).val := by
      rw [← Units.val_mul, ← Units.val_mul]
      congr 1
      rw [mul_assoc X⁻¹, hZc σ hσ, hX σ hσ]; group
    have hE := eqv_conj (h0 σ hσ) hc
    have key : ∀ v, Y.val *ᵥ ((Y⁻¹ * X⁻¹ * Z).val *ᵥ v) = (X⁻¹ * Z).val *ᵥ v := fun v => by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul]; congr 2; group
    rw [hY, hY, key, key]
    exact hE m
end MoretBaillyTheory.WeierstrassNormalFormTorsion
end
end
section
open Matrix EllipticTateModule CharactersWithLocalConditions AutomorphyLiftingStatement WeierstrassCurve
open scoped Classical Pointwise
noncomputable section
namespace MoretBaillyTheory.WeierstrassNormalFormTorsion

lemma md_eq_one_of_dvd_sub_one₂ {l : ℕ} [Fact l.Prime] (ρ : Rep 2 ℤ_[l]) (g : G)
    (h : ∀ i j, (l : ℤ_[l]) ^ 1 ∣ ((ρ g).val - 1) i j) : md ρ g = 1 := by
  apply Units.ext
  ext i j
  obtain ⟨y, hy⟩ := h i j
  have h1 : (ρ g).val i j = (1 : Matrix (Fin 2) (Fin 2) ℤ_[l]) i j + (l : ℤ_[l]) ^ 1 * y := by
    rw [← hy, Matrix.sub_apply]; ring
  show PadicInt.toZMod ((ρ g).val i j) = (1 : Matrix (Fin 2) (Fin 2) (ZMod l)) i j
  rw [h1, map_add, map_mul, map_pow, map_natCast, ZMod.natCast_self]
  simp only [Matrix.one_apply]
  split_ifs <;> simp

lemma loc_seq (hpm : T.PointMapAdditive) (existenceProperty : T.TateModuleExistence) (torsionBasisReduction_of : T.TorsionBasisReduction) {l : ℕ} [Fact l.Prime] {F : Fld}
    {A : WeierstrassCurve Qb} (hA : IsEllipticCurveOver F A) {H : Subgroup G} (hH : H ≤ Gal F) {r : Rep 2 (ZMod l)}
    (hiso : TorIso F H A r) (descentField1 : Cen H r) : ∀ γ, IsTorsionBasis₂ (nf A) l γ → SEq (nf A) γ H r := by
  intro γ hγ
  obtain ⟨h1, -, -, -, h5⟩ := existenceProperty F A hA
  obtain ⟨⟨e, ρ, hT⟩, -⟩ := h5 l
  obtain ⟨β, hβ, hβE⟩ := tate_basis hT h1
  obtain ⟨ε, hε⟩ := nf_e hpm hA
  have hβ₀ : IsTorsionBasis₂ (nf A) l (ε.symm.toAddMonoidHom.comp β) := isTorsionBasis_comp_addEquiv_symm ε hβ
  obtain ⟨Y, hY⟩ := ((torsionBasisReduction_of.1 Qb (nf A) l Fact.out (definedOver_normalForm hA).ne).2.2 _ hβ₀).1 γ hγ
  exact seq_of_iso (fun σ hσ => eqv_e ε (hε σ (hH hσ)) (hβE σ (hH hσ))) Y hY (hiso e ρ hT) descentField1

lemma torIso_of (torsionBasisReduction_of : T.TorsionBasisReduction) {l : ℕ} [Fact l.Prime] {F : Fld} {A : WeierstrassCurve Qb} (hA : IsEllipticCurveOver F A)
    (hadd : ∀ g ∈ Gal F, ∀ P Q, act A g (P + Q) = act A g P + act A g Q) {r : Rep 2 (ZMod l)}
    (h : ∃ α, IsTorsionBasis₂ A l α ∧ ∀ σ ∈ Gal F, Eqv A α 1 σ (r σ).val) : TorIso F (Gal F) A r := by
  intro e ρ hT
  obtain ⟨β, hβ, hβE⟩ := tate_basis hT hadd
  obtain ⟨α, hα, hαE⟩ := h
  obtain ⟨Y, hY⟩ := ((torsionBasisReduction_of.1 Qb A l Fact.out hA.ne).2.2 α hα).1 β hβ
  refine ⟨Y, fun σ hσ => ?_⟩
  have h2 : Eqv A α 1 σ (Y * md ρ σ * Y⁻¹).val := by
    intro m
    have h3 := hβE σ hσ ((Y⁻¹).val *ᵥ m)
    rw [Matrix.one_mulVec, Matrix.one_mulVec, hY, hY] at h3
    rw [Matrix.one_mulVec, Matrix.one_mulVec, Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, h3, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mulVec]
  exact Units.ext (eqv_unique hα.1 (hαE σ hσ) h2)

lemma cc_seq {l : ℕ} [Fact l.Prime] (hl : l ≠ 2) {F : Fld} {W : WeierstrassCurve Qb}
    {β : (Fin 2 → ZMod l) →+ Pt W} {ρ : Rep 2 ℤ_[l]} (hρ : IsHom (Gal F) ρ) {r : Rep 2 (ZMod l)}
    (hr : IsHom (Gal F) r) (hdet : ∀ g ∈ Gal F, (r g).val.det = um l (ez l g)) {c : G} (hcF : c ∈ Gal F)
    (hc : IsComplexConjugation₄ c) (hE : Eqv W β 1 c (md ρ c).val) (hρc : (ρ c).val.det = ez l c) : SEq W β {c} r := by
  have hm : IsHom (Gal F) (md ρ) := fun a ha b hb => by simp [md, hρ a ha b hb]
  have hA : (md ρ c).val * (md ρ c).val = 1 := by
    rw [← Units.val_mul, ← hm c hcF c hcF, cc_sq hc, hom_one hm, Units.val_one]
  have hB : (r c).val * (r c).val = 1 := by
    rw [← Units.val_mul, ← hr c hcF c hcF, cc_sq hc, hom_one hr, Units.val_one]
  have hu := congrArg Units.val (um_ez_eq_neg_one_of_cc l hc)
  have hA' : (md ρ c).val.det = -1 := by
    rw [det_reduction_eq_toZMod_det, hρc]; exact hu
  have hB' : (r c).val.det = -1 := by rw [hdet c hcF]; exact hu
  obtain ⟨g, hg, hAg⟩ := inv_conj hl hA hA' hB hB'
  refine ⟨g, hg, fun σ hσ => ?_⟩
  rw [Set.mem_singleton_iff] at hσ
  subst hσ
  exact eqv_conj hE hAg

lemma reps (F : Fld) (S : Finset (Ideal Zb)) : ∃ S' ⊆ S, (∀ P ∈ S', ∀ P' ∈ S', Same F P P' → P = P') ∧
    ∀ P ∈ S, ∃ g ∈ Gal F, ∃ P' ∈ S', P = g • P' := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, subset_refl _, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨S', hS', hp, hc⟩ := ih
    by_cases hx : ∃ g ∈ Gal F, ∃ P' ∈ S', a = g • P'
    · refine ⟨S', hS'.trans (Finset.subset_insert _ _), hp, fun P hP => ?_⟩
      rcases Finset.mem_insert.1 hP with rfl | hP
      · exact hx
      · exact hc P hP
    · refine ⟨insert a S', Finset.insert_subset_insert _ hS', ?_, ?_⟩
      · intro P hP P' hP' hs
        rcases Finset.mem_insert.1 hP with h1 | h1 <;> rcases Finset.mem_insert.1 hP' with h2 | h2
        · exact h1.trans h2.symm
        · obtain ⟨g, hg, h⟩ := hs
          exact (hx ⟨g⁻¹, (Gal F).inv_mem hg, P', h2, by rw [h, inv_smul_smul, h1]⟩).elim
        · obtain ⟨g, hg, h⟩ := hs
          exact (hx ⟨g, hg, P, h1, by rw [← h2, h]⟩).elim
        · exact hp P h1 P' h2 hs
      · intro P hP
        rcases Finset.mem_insert.1 hP with rfl | hP
        · exact ⟨1, (Gal F).one_mem, P, Finset.mem_insert_self _ _, (one_smul _ _).symm⟩
        · obtain ⟨g, hg, P', hP', h⟩ := hc P hP
          exact ⟨g, hg, P', Finset.mem_insert_of_mem hP', h⟩
end MoretBaillyTheory.WeierstrassNormalFormTorsion
end
end
section
open Matrix EllipticTateModule CharactersWithLocalConditions AutomorphyLiftingStatement WeierstrassCurve MoretBaillyTheory.WeierstrassNormalFormTorsion
open scoped Classical Pointwise
noncomputable section
namespace MoretBaillyTheory.WeierstrassNormalFormTorsion

lemma triv_seq (hpm : T.PointMapAdditive) (existenceProperty : T.TateModuleExistence) {l : ℕ} [Fact l.Prime] {F : Fld} {A : WeierstrassCurve Qb}
    (hA : IsEllipticCurveOver F A) {H : Subgroup G} (hH : H ≤ Gal F) (hHt : H ≤ Gal (tf F A l)) {r : Rep 2 (ZMod l)}
    (hr : ∀ σ ∈ H, r σ = 1) : ∀ γ, IsTorsionBasis₂ (nf A) l γ → SEq (nf A) γ H r := by
  intro γ _
  refine ⟨1, Matrix.det_one, fun σ hσ m => ?_⟩
  rw [hr σ hσ, Units.val_one, Matrix.one_mulVec, Matrix.one_mulVec]
  obtain ⟨εA, hεA⟩ := nf_e hpm hA
  obtain ⟨-, -, -, htf, -⟩ := existenceProperty F A hA
  have hfix := ((htf l (Fact.out : l.Prime).ne_zero).2.2 σ).1 (hHt hσ)
  have hm : l • m = 0 := by ext i; simp [nsmul_eq_mul]
  have htors : l • εA (γ m) = 0 := by rw [← map_nsmul, ← map_nsmul, hm, map_zero, map_zero]
  apply εA.injective
  rw [hεA σ (hH hσ)]
  exact (hfix.2 _ htors).symm
end MoretBaillyTheory.WeierstrassNormalFormTorsion

namespace MoretBaillyTheory

theorem twistedModularCurvePoint_of (pm : EllipticTateModule.T.PointMapAdditive) (n1 : EllipticTateModule.T.N1) (existenceProperty : EllipticTateModule.T.TateModuleExistence) (tdet : EllipticTateModule.T.TateDeterminantCyclotomic) (torsionBasisReduction_of : MoretBaillyTheory.T.TorsionBasisReduction)
    (yq : MoretBaillyTheory.T.AuxiliaryCurveOverNumberFields) : EllipticTateModule.T.TwistedModularCurvePoint := by
  intro l l' _ _ F W e ρ r S A hF hW hl hl' hll hT hrz hrdet hS
  have hl2 : l ≠ 2 := by omega
  have hl'2 : l' ≠ 2 := by omega
  obtain ⟨hadd, -, -, htf, htl⟩ := existenceProperty F W hW
  obtain ⟨hρhom, -, hρtf, -⟩ := (htl l).2 e ρ hT
  obtain ⟨β₁, hβ₁, hβ₁E⟩ := tate_basis hT hadd
  obtain ⟨ε, hε⟩ := nf_e pm hW
  have hβ := isTorsionBasis_comp_addEquiv_symm ε hβ₁
  have hβE : ∀ g ∈ Gal F, Eqv (nf W) (ε.symm.toAddMonoidHom.comp β₁) 1 g (md ρ g).val :=
    fun g hg => eqv_e ε (hε g hg) (hβ₁E g hg)
  obtain ⟨⟨e', ρ', hT'⟩, hT'2⟩ := htl l'
  obtain ⟨hρ'hom, -, -, -⟩ := hT'2 e' ρ' hT'
  obtain ⟨β₁', hβ₁', hβ₁'E⟩ := tate_basis hT' hadd
  have hβ' := isTorsionBasis_comp_addEquiv_symm ε hβ₁'
  have hβ'E : ∀ g ∈ Gal F, Eqv (nf W) (ε.symm.toAddMonoidHom.comp β₁') 1 g (md ρ' g).val :=
    fun g hg => eqv_e ε (hε g hg) (hβ₁'E g hg)
  have hmd1 : ∀ g ∈ Gal F, g ∈ Gal (tf F W l) → md ρ g = 1 := fun g hg hg' =>
    md_eq_one_of_dvd_sub_one₂ ρ g ((hρtf 1 g hg).1 (by rw [pow_one]; exact hg'))
  have hmdz : IsOpenKernelHom (Gal F) (md ρ) := ⟨fun a ha b hb => by simp [md, hρhom a ha b hb], tf F W l,
    (htf l (Fact.out : l.Prime).ne_zero).1, fun g hg => hmd1 g hg.1 hg.2⟩
  obtain ⟨S', hS'S, hS'p, hS'c⟩ := reps F S
  obtain ⟨F', A', hGal, hTR, hOv, hloc', hα, hα'⟩ := yq l l' F (nf W) (md ρ) r
    (ε.symm.toAddMonoidHom.comp β₁) (ε.symm.toAddMonoidHom.comp β₁') S' (fun P => nf (A P))
    Fact.out Fact.out hl2 hl'2 hll hF (definedOver_normalForm hW) (nf_a₁ W) (nf_a₃ W) hmdz hrz hβ hβ'
    (fun g hg M hM => by rw [eqv_unique hβ.1 hM (hβE g hg)])
    (fun g hg M hM => by
      rw [eqv_unique hβ'.1 hM (hβ'E g hg), det_reduction_eq_toZMod_det, tdet l' F W e' ρ' hW hT' g hg, hrdet g hg]; rfl)
    (fun c hc hcc => ⟨⟨1, Matrix.det_one, fun σ hσ => by
        rw [Set.mem_singleton_iff] at hσ; subst hσ; exact hβE _ hc⟩,
      cc_seq hl'2 hρ'hom hrz.1 hrdet hc hcc (hβ'E c hc) (tdet l' F W e' ρ' hW hT' c hc)⟩)
    hS'p
    (fun P hP => by
      obtain ⟨hmax, hAo, hgood, hor, hiso, descentField1⟩ := hS P (hS'S hP)
      have hH : AutomorphyLiftingStatement.loc F P ≤ Gal F := inf_le_right
      obtain ⟨a, ha⟩ := hgood
      refine ⟨hmax, definedOver_normalForm hAo, nf_a₁ _, nf_a₃ _, ⟨a, goodAt_nf hAo ha⟩, ?_⟩
      rcases hor with hAW | hloc
      · left
        refine ⟨by simp only [hAW], ⟨1, Matrix.det_one, fun σ hσ => hβE σ (hH hσ)⟩, ?_⟩
        rw [hAW] at hiso
        exact loc_seq pm existenceProperty torsionBasisReduction_of hW hH hiso descentField1 _ hβ'
      · right
        exact ⟨triv_seq pm existenceProperty hAo hH (fun σ hσ => (hloc hσ).2)
            (fun σ hσ => hmd1 σ (hH hσ) (hloc hσ).1),
          loc_seq pm existenceProperty torsionBasisReduction_of hAo hH hiso descentField1⟩)
  have haddF' := (existenceProperty F' A' hOv).1
  refine ⟨F', A', hGal.1, hTR, hOv, fun P hP g hg => ?_, torIso_of torsionBasisReduction_of hOv haddF' hα,
    torIso_of torsionBasisReduction_of hOv haddF' hα'⟩
  obtain ⟨g₀, hg₀, P', hP', rfl⟩ := hS'c P hP
  rw [smul_smul]
  exact hloc' P' hP' (g * g₀) ((Gal F).mul_mem hg hg₀)

end MoretBaillyTheory

end
end
