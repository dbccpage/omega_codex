import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Statement

namespace AbsoluteGrothendieck.LocalLinesDensityOne
open NumberField IsDedekindDomain AbsoluteGrothendieck.DegreeOnePrimeRigidity AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1
open scoped IntermediateField
noncomputable section

section Ln
variable (K : Type) [Field K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
def AtI (O : ValuationSubring Ω) : Prop := (∀ c : K, algebraMap K Ω c ∈ O) ∧ algebraMap (RatFunc K) Ω RatFunc.X ∉ O
def Reg (g : Ω) : Prop :=
  (∀ (O : ValuationSubring Ω) (a : Ω), IsPlaceOverPoint K O a → g * (algebraMap (RatFunc K) Ω RatFunc.X - a) ∈ O.nonunits) ∧
  ∀ O : ValuationSubring Ω, AtI K O → g * algebraMap (RatFunc K) Ω RatFunc.X ∈ O.nonunits
end Ln

section Gl
variable {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (pr : E →* AbsGaloisGroup₂ k)
  (ε : ℕ+ → Kb k) {m : ℕ} (x : Fin (m + 3) → E)
def KilledByCharacters (N : Subgroup E) (M : ℕ+) : Prop := ∀ l : E → ZMod M, IsCharacterModOn pr.ker M l → ∀ u ∈ N, l u = 0
def Tri (M : ℕ+) (l : E → ZMod M) : Prop := IsCharacterModOn pr.ker M l ∧ (∀ c : Fin (m + 3), 3 ≤ c.val → l (x c) = 0) ∧
  ∑ c : Fin (m + 3), (l (x c)).val = 2 * (M : ℕ)
def Uab (M : ℕ+) : Subgroup E where
  carrier := {f | f ∈ pr.ker ∧ ∀ l : E → ZMod M, IsCharacterModOn pr.ker M l → l f = 0}
  one_mem' := ⟨pr.ker.one_mem, fun l hl => by
    have h := hl.2 1 pr.ker.one_mem 1 pr.ker.one_mem
    rw [one_mul] at h
    exact left_eq_add.1 h⟩
  mul_mem' := fun {a b} ha hb => ⟨pr.ker.mul_mem ha.1 hb.1, fun l hl => by
    rw [hl.2 a ha.1 b hb.1, ha.2 l hl, hb.2 l hl, add_zero]⟩
  inv_mem' := fun {a} ha => ⟨pr.ker.inv_mem ha.1, fun l hl => by
    have h1 := hl.2 1 pr.ker.one_mem 1 pr.ker.one_mem
    rw [one_mul] at h1
    have h := hl.2 a ha.1 a⁻¹ (pr.ker.inv_mem ha.1)
    rw [mul_inv_cancel, left_eq_add.1 h1, ha.2 l hl, zero_add] at h
    exact h.symm⟩

section
variable (K : Type) [Field K] [Algebra k K] (y : Fin (m + 2) → K) {Ω : Type} [Field Ω] [Algebra K Ω]
  [Algebra (RatFunc K) Ω] (ι : Kb k →+* Ω) (N : Subgroup E) [N.Normal] (π : (Ω ≃ₐ[RatFunc K] Ω) →* E ⧸ N)
def Onto (O : ValuationSubring Ω) (f z : E) : Prop := f ∈ pr.ker ∧
  ∀ e : E, (∃ γ : Ω ≃ₐ[RatFunc K] Ω, Ine K O γ ∧ π γ = ((f * e * f⁻¹ : E) : E ⧸ N)) ↔ e ∈ ClosedCyclicSubgroup₂ z ⊔ N
def L0d : Prop :=
  (∀ c : k, ι (algebraMap k (Kb k) c) = algebraMap K Ω (algebraMap k K c)) ∧ Continuous π ∧
  (∀ (γ : Ω ≃ₐ[RatFunc K] Ω) (e : E), π γ = (e : E ⧸ N) → ∀ z : Kb k, ι (pr e z) = γ (ι z)) ∧
  (∀ (O : ValuationSubring Ω) (a : Ω), IsPlaceOverPoint K O a → (∀ c : Fin (m + 2), a ≠ algebraMap K Ω (y c)) →
    ∀ γ : Ω ≃ₐ[RatFunc K] Ω, Ine K O γ → π γ = 1) ∧
  (∀ c : Fin (m + 2), ∃ (O : ValuationSubring Ω) (f : E), IsPlaceOverPoint K O (algebraMap K Ω (y c)) ∧
    Onto pr K N π O f (x c.castSucc)) ∧
  ∃ (O : ValuationSubring Ω) (f : E), AtI K O ∧ Onto pr K N π O f (x (Fin.last (m + 2)))
def Frm (M : ℕ+) : Prop := ∀ l : E → ZMod M, Tri pr x M l → ∃ g : Ω, g ≠ 0 ∧ Reg K g ∧
  ∀ γ ∈ Geo K Ω, ∀ e : E, π γ = (e : E ⧸ N) → ι (ε M) ^ (l e).val * γ g = g
end

variable (p : ℕ) [Fact p.Prime] (ι : Kb k →+* Qb p)
def Gam : Subgroup (E × padicAbsGaloisGroup p) where
  carrier := {g | ∀ z : Kb k, ι (pr g.1 z) = g.2 (ι z)}
  one_mem' := fun z => by simp
  mul_mem' := fun {a b} ha hb z => by
    have h1 := ha (pr b.1 z)
    have h2 := hb z
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, AlgEquiv.mul_apply]
    rw [h1, h2]
  inv_mem' := fun {a} ha z => by
    have h1 := ha ((pr a.1)⁻¹ z)
    have h2 : pr a.1 ((pr a.1)⁻¹ z) = z := (pr a.1).apply_symm_apply z
    rw [h2] at h1
    simp only [Prod.fst_inv, Prod.snd_inv, map_inv]
    rw [h1]
    exact (a.2.symm_apply_apply _).symm
def prG : Gam pr p ι →* padicAbsGaloisGroup p := (MonoidHom.snd E (padicAbsGaloisGroup p)).comp (Gam pr p ι).subtype

section
variable (N : Subgroup E) {KK : Type} [Field KK] [Algebra (Qb p) KK] (ac : Gam pr p ι →* RingAut KK) (t : KK)
  (y : Fin (m + 2) → ℚ_[p])
def St (g : Gam pr p ι) (O : ValuationSubring KK) : Prop := ∀ z : KK, z ∈ O ↔ ac g z ∈ O
def ContainsConstants (O : ValuationSubring KK) : Prop := ∀ s : Qb p, algebraMap (Qb p) KK s ∈ O
def IsKernelPlaceStabiliser (O : ValuationSubring KK) (f z : E) : Prop := f ∈ pr.ker ∧ ∀ (g : Gam pr p ι) (e : E),
  (g : E × padicAbsGaloisGroup p).2 = 1 → (g : E × padicAbsGaloisGroup p).1 = f * e * f⁻¹ → (St pr p ι ac g O ↔ e ∈ ClosedCyclicSubgroup₂ z ⊔ N)
structure IsGaloisFieldOverLine : Prop where
  semi : ∀ (g : Gam pr p ι) (s : Qb p),
    ac g (algebraMap (Qb p) KK s) = algebraMap (Qb p) KK ((g : E × padicAbsGaloisGroup p).2 s)
  act_fixes_t : ∀ g : Gam pr p ι, ac g t = t
  tr : Transcendental (Qb p) t
  alg : ∀ z : KK, IsAlgebraic (Qb p)⟮t⟯ z
  fix : ∀ z : KK, (∀ g : Gam pr p ι, (g : E × padicAbsGaloisGroup p).2 = 1 → ac g z = z) → z ∈ (Qb p)⟮t⟯
  ker : ∀ g : Gam pr p ι, (g : E × padicAbsGaloisGroup p).2 = 1 → (ac g = 1 ↔ (g : E × padicAbsGaloisGroup p).1 ∈ N)
  cont : ∀ z : KK, IsOpen {g : Gam pr p ι | ac g z = z}
  inj : Function.Injective y
  unr : ∀ (O : ValuationSubring KK) (a : Qb p), ContainsConstants p O → t - algebraMap (Qb p) KK a ∈ O.nonunits →
    (∀ c : Fin (m + 2), a ≠ algebraMap ℚ_[p] (Qb p) (y c)) → ∀ g : Gam pr p ι, (g : E × padicAbsGaloisGroup p).2 = 1 →
    St pr p ι ac g O → (g : E × padicAbsGaloisGroup p).1 ∈ N
  cusp : ∀ c : Fin (m + 2), ∃ (O : ValuationSubring KK) (f : E), ContainsConstants p O ∧
    t - algebraMap (Qb p) KK (algebraMap ℚ_[p] (Qb p) (y c)) ∈ O.nonunits ∧ IsKernelPlaceStabiliser pr p ι N ac O f (x c.castSucc)
  cuspI : ∃ (O : ValuationSubring KK) (f : E), ContainsConstants p O ∧ t ∉ O ∧ IsKernelPlaceStabiliser pr p ι N ac O f (x (Fin.last (m + 2)))
def HasRegularEigenforms (M : ℕ+) : Prop := ∀ l : E → ZMod M, Tri pr x M l → ∃ g0 : KK, g0 ≠ 0 ∧
  (∀ (O : ValuationSubring KK) (a : Qb p), ContainsConstants p O → t - algebraMap (Qb p) KK a ∈ O.nonunits →
    g0 * (t - algebraMap (Qb p) KK a) ∈ O.nonunits) ∧
  (∀ O : ValuationSubring KK, ContainsConstants p O → t ∉ O → g0 * t ∈ O.nonunits) ∧
  ∀ g : Gam pr p ι, (g : E × padicAbsGaloisGroup p).2 = 1 →
    algebraMap (Qb p) KK (ι (ε M)) ^ (l (g : E × padicAbsGaloisGroup p).1).val * ac g g0 = g0
end

variable (M : ℕ+) {F1 : Type} [Group F1] [TopologicalSpace F1] (q : Uab pr M →* F1) {G1 : Subgroup (padicAbsGaloisGroup p)}
  (ρ1 : G1 →* MulAut F1) (s : G1 →* E) {n' : ℕ} (y1 : Fin n' → F1) (cb : Fin n' → Fin (m + 3)) (tb : Fin n' → E)
structure Cov : Prop where
  cont : Continuous q
  onto : Function.Surjective q
  ker : ∀ u : Uab pr M, q u = 1 ↔ ∀ V : Subgroup (Uab pr M), V.Normal → IsOpen (V : Set (Uab pr M)) →
    (∃ a : ℕ, V.index = p ^ a) → u ∈ V
  opn : IsOpen (G1 : Set (padicAbsGaloisGroup p))
  sc : Continuous s
  so : ∀ τ : G1, (s τ, (τ : padicAbsGaloisGroup p)) ∈ Gam pr p ι
  act : ∀ (τ : G1) (u u' : Uab pr M), (u' : E) = s τ * u * (s τ)⁻¹ → q u' = ρ1 τ (q u)
  mem : ∀ b : Fin n', tb b ∈ pr.ker
  cuspCondition₂ : ∀ (b : Fin n') (u : Uab pr M), (u : E) = tb b * x (cb b) ^ (M : ℕ) * (tb b)⁻¹ → q u = y1 b
  existsUniqueIndex : ∀ (c : Fin (m + 3)), ∀ f ∈ pr.ker, ∃! b : Fin n', cb b = c ∧
    ∃ u ∈ Uab pr M, ∃ z ∈ ClosedCyclicSubgroup₂ (x c), f = u * tb b * z
def CoverQuotientKernel : Subgroup E := q.ker.map (Uab pr M).subtype
def Kap (κ : Gam pr p ι →* MulAut F1) : Prop := ∀ (g : Gam pr p ι) (u u' : Uab pr M),
  (u' : E) = (g : E × padicAbsGaloisGroup p).1 * u * (g : E × padicAbsGaloisGroup p).1⁻¹ → q u' = κ g (q u)
def CharactersOccurInWeightOne : Prop := ∀ l : E → ZMod M, Tri pr x M l → ∃ w : F1 → ℂ_[p], w ≠ 0 ∧ Continuous w ∧
  (∀ v v' : F1, w (v * v') = w v + w v') ∧
  (∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ τ : G1, (τ : padicAbsGaloisGroup p) ∈ U → ∀ v : F1,
    w (ρ1 τ v) = chi p τ * (τ : padicAbsGaloisGroup p) • w v) ∧
  (∀ b : Fin n', w (y1 b) = 0) ∧ ∀ f ∈ pr.ker, ∀ u u' : Uab pr M, (u' : E) = f * u * f⁻¹ →
    w (q u') = algebraMap (Qb p) ℂ_[p] (ι (ε M)) ^ (l f).val * w (q u)
end Gl

section Top
variable {k : Type} [Field k] [NumberField k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) {m : ℕ} (x : Fin (m + 3) → E)
def IsLocalAbelianCoverAtPlace (v : HeightOneSpectrum (𝓞 k)) (p : ℕ) [Fact p.Prime] [Algebra k ℚ_[p]] : Prop :=
  p ≠ 2 ∧ Imm v ℚ_[p] Padic.mulValuation ∧ Ideal.absNorm v.asIdeal = p ∧
  ∃ (M : ℕ+) (ι : Kb k →+* Qb p) (F1 : Type) (_ : Group F1) (_ : TopologicalSpace F1) (_ : IsTopologicalGroup F1)
    (_ : CompactSpace F1) (_ : T2Space F1) (_ : TotallyDisconnectedSpace F1) (q : Uab pr M →* F1)
    (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (ρ1 : G1 →* MulAut F1) (ρ : H0 →* MulAut F1)
    (s : G1 →* E) (g n' : ℕ) (α β : Fin g → F1) (y1 : Fin n' → F1) (cb : Fin n' → Fin (m + 3)) (tb : Fin n' → E)
    (c0 : Fin n'), (M : ℕ) + 1 = p ∧
    (∀ c : k, ι (algebraMap k (Kb k) c) = algebraMap ℚ_[p] (Qb p) (algebraMap k ℚ_[p] c)) ∧
    Cov pr x p ι M q ρ1 s y1 cb tb ∧ 2 * g + n' ≤ (Uab pr M).relIndex pr.ker * (m + 1) + 2 ∧
    MarkedGaloisHypotheses p H0 F1 ρ α β y1 ∧ OnlyWeightsZeroOne p ρ ∧ Ext p ρ1 ρ y1 ∧ HasHodgeTateHomology ρ1 ∧ AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p ρ (y1 c0) ∧ NoStableNoncuspidalProcyclic p ρ1 y1 ∧
    CharactersOccurInWeightOne pr ε x p ι M q ρ1 y1
end Top

end
end AbsoluteGrothendieck.LocalLinesDensityOne
