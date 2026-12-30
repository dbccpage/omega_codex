import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.StepStatements

open NumberField Filter RamanujanSelberg Matrix
open QuaternionForms (WeilGroup)
open SemidirectProduct (inl inr)
open Function (minimalPeriod)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Twisted
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local

structure LGroupWreathRules (Γ : Type) [Group Γ] {ι : Type} (X : ι → Type) [∀ i, MulAction Γ (X i)] (n : ι → ℕ) : Prop where
  pow : ∀ (G : CompactLGroup Γ X n) i (x : X i) (k : ℕ), G.right • x = x → (G ^ k).left i x = G.left i x ^ k
  move : ∀ (G : CompactLGroup Γ X n) i (x : X i) (k : ℕ), G.right ^ k • x = x → cycleEntryTrace G i (G.right • x) k = cycleEntryTrace G i x k
  flat : ∀ (G : CompactLGroup Γ X n) (k : ℕ), (∀ i (x : X i), G.left i (G.right • x) = G.left i x) → (G ^ k).left = G.left ^ k
  conj : ∀ G G' : CompactLGroup Γ X n, G.right = G'.right → (∀ i (x : X i) (k : ℕ), G.right ^ k • x = x → cycleEntryTrace G i x k = cycleEntryTrace G' i x k) → IsConj G G'
def WreathRulesAndCycleRepresentatives : Prop := (∀ (Γ : Type) [Group Γ] (ι : Type) (X : ι → Type) [∀ i, Fintype (X i)] [∀ i, MulAction Γ (X i)] n, LGroupWreathRules Γ X n) ∧
  ∀ (Γ X : Type) [Group Γ] [Fintype X] [MulAction Γ X] (σ : Γ), (∃ T : Finset X, Reps (σ • ·) Set.univ T) ∧ ∀ T : Finset X, Reps (σ • ·) Set.univ T →
    ∀ (M : Type) [CommMonoid M] (F : X → M), (∀ x, F (σ • x) = F x) → ∏ x, F x = ∏ y ∈ T, F y ^ minimalPeriod (σ • ·) y

def Ten : Prop := ∀ (Γ X : Type) [Group Γ] [Fintype X] [MulAction Γ X] (n : ℕ), ∃ r : CompactLGroup Γ (fun _ : Unit => X) (fun _ => n) →* UnitaryMatrixGroup₂ (n ^ Fintype.card X),
  IsContinuousOnDual r ∧ (∀ σ : Γ, (∀ x : X, σ • x = x) → r (inr σ) = 1) ∧
  ∀ (G : CompactLGroup Γ (fun _ : Unit => X) fun _ => n) (T : Finset X), Reps (G.right • ·) Set.univ T → (r G).val.trace = ∏ y ∈ T, cycleEntryTrace G () y (minimalPeriod (G.right • ·) y)
def TensorRepresentationOfWreath : Prop := WreathRulesAndCycleRepresentatives → Ten

def St_dec : Prop := ∀ (K N : Type) [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N] (p : Nat.Primes) (t : N →+* PadicAlgCl p) (Q : Pl N), PlaceOf t Q →
  PlaceOf (t.comp (algebraMap K N)) (Q.under (𝓞 K)) ∧ placeAbsNorm₂ (Q.under (𝓞 K)) = (p : ℕ) ^ primeDegreeK (Q.under (𝓞 K)) ∧
  ∀ (σ : Gal(N/K)) (k : ℕ), IsFr Q ((p : ℕ) ^ k) σ ↔ ∃ g : LG p, WeilGroup.deg g.1 = k ∧ ActsAs₂ t g σ

def Always (P : ∀ {K N : Type} [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N], Datum K N → Prop) : Prop :=
  ∀ (K N : Type) [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N] [IsGalois K N] (D : Datum K N), P D

structure AsaiModelHypotheses (M : Model) : Prop where
  rules : M.Rules
  named : M.PlacesHaveEmbeddings
  well : M.Well
  good : M.Good
  base : M.Base
  isRec : IsRec M.fam
  sph : ∀ (K : Type) [Field K] [NumberField K], Spherical K M.fam

def Global (R : Family) : Prop := Always fun D => ∀ (m : ℕ) (r : D.L →* UnitaryMatrixGroup₂ m), IsContinuousOnDual r → ∃ γ, IsWeaklyAutomorphic γ ∧ (∀ Y, Has Y γ → Y.rank = m) ∧ D.Exact R r γ
def St_par : Prop := WreathRulesAndCycleRepresentatives → ∀ M, AsaiModelHypotheses M → Global M.fam

def Bridge (R : Family) : Prop := Always fun {K N} _ _ _ _ _ D => ∀ (p : Nat.Primes) (t : N →+* PadicAlgCl p) Q a (j : ℕ) (g : LG p) (G : D.L), PlaceOf t Q → D.Good Q a →
  WeilGroup.deg g.1 = primeDegreeK (Q.under (𝓞 K)) * j → ActsAs₂ t g G.right → (D.Value R t g G ↔ D.Cls Q a j G)
def St_cls : Prop := WreathRulesAndCycleRepresentatives → St_dec → ∀ M, AsaiModelHypotheses M → Global M.fam → Bridge M.fam ∧ Always fun D => D.Classes
def St_sat : Prop := St_dec → ∀ M, AsaiModelHypotheses M → Bridge M.fam → Always fun D => ∀ (m : ℕ) (r : D.L →* UnitaryMatrixGroup₂ m) γ, IsWeaklyAutomorphic γ → D.Exact M.fam r γ → ∃ Y, Has Y γ ∧ D.SatLift r Y
def St_fac : Prop := St_dec → ∀ M, AsaiModelHypotheses M → Bridge M.fam → Always fun D => ∀ (m : ℕ) (r : D.L →* UnitaryMatrixGroup₂ m) γ, IsWeaklyAutomorphic γ → D.Exact M.fam r γ → D.Factor r γ
def St_inf : Prop := Frame4 → ∀ M, AsaiModelHypotheses M → Always fun D => D.Classes → ∀ (m : ℕ) (r : D.L →* UnitaryMatrixGroup₂ m) Y γ, IsContinuousOnDual r → Has Y γ → D.SatLift r Y → D.Infty r γ

def St_cyc : Prop := ∀ (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E],
  ∃ (N : Type) (_ : Field N) (_ : NumberField N) (_ : Algebra K N) (_ : IsGalois K N), Nat.card (E →ₐ[K] N) = Module.finrank K E ∧
    (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (t : K →+* Ω), ∃ u : N →+* Ω, u.comp (algebraMap K N) = t ∧
      ∀ t' : E →+* Ω, t'.comp (algebraMap K E) = t ↔ ∃ x : E →ₐ[K] N, u.comp x.toRingHom = t') ∧
    ∀ Q : Pl N, (∀ w : Pl E, w.under (𝓞 K) = Q.under (𝓞 K) → w.asIdeal.ramificationIdx (𝓞 K) = 1) →
      (∀ w : Pl E, w.under (𝓞 K) = Q.under (𝓞 K) → Nat.card {x : E →ₐ[K] N // below x.toRingHom Q = w} = w.asIdeal.inertiaDeg (𝓞 K)) ∧
      ∀ x : E →ₐ[K] N, (below x.toRingHom Q).under (𝓞 K) = Q.under (𝓞 K) ∧ ∀ (σ : Gal(N/K)) (j : ℕ), IsFr Q (placeAbsNorm₂ (Q.under (𝓞 K)) ^ j) σ →
        below (σ.toAlgHom.comp x).toRingHom Q = below x.toRingHom Q ∧ (σ.toAlgHom.comp x = x ↔ (below x.toRingHom Q).asIdeal.inertiaDeg (𝓞 K) ∣ j)
def TensorInductionOfFunctorial : Prop := WreathRulesAndCycleRepresentatives → Ten → St_cyc → ∀ R : Family, Functorial R → TensorInduction R
def St_asai : Prop := Ten → (∀ (k : Type) [Field k] [NumberField k], Main.Unramified k) → ∀ R : Family, Functorial R → AsaiLiftsExist R

theorem glue (l1 : WreathRulesAndCycleRepresentatives) (l2 : TensorRepresentationOfWreath) (l3 : St_dec) (l4 : St_par) (l5 : St_cls) (l6 : St_sat) (l7 : St_fac) (l8 : St_inf) (l9 : St_cyc) (l10 : TensorInductionOfFunctorial)
    (l11 : St_asai) (F : Frame4) (M : Model) (h : AsaiModelHypotheses M) : EndTwisted :=
  have gl := l4 l1 M h
  have ⟨br, cl⟩ := l5 l1 l3 M h gl
  have fu : Functorial M.fam := fun K N _ _ _ _ _ _ D => ⟨cl K N D, fun m r c =>
    have ⟨γ, wa, rk, e⟩ := gl K N D m r c
    have ⟨Y, hY, s⟩ := l6 l3 M h br K N D m r γ wa e
    ⟨Y, γ, hY, rk Y hY, s, l7 l3 M h br K N D m r γ wa e, l8 F M h K N D (cl K N D) m r Y γ c hY s, e⟩⟩
  ⟨M.fam, h.isRec, fu, l10 l1 (l2 l1) l9 _ fu, l11 (l2 l1) (fun k _ _ g => ((M.ev k).1 g).2.2.2.1) _ fu⟩

end GeneralLinearForms.Twisted
