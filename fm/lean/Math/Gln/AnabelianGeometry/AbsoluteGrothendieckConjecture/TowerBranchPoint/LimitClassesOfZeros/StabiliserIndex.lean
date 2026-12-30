import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitClassesOfZeros.AutomorphismPairs
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.W82.Ls
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY Filter Topology
set_option autoImplicit false
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def latticeScalingPower (p : ℕ) [Fact p.Prime] {n : ℕ} (N : Fin n → ℕ) (l : Fin n) : Qb p := (p : Qb p) ^ N l

theorem latticeScalingPower_ne_zero {n : ℕ} (N : Fin n → ℕ) (l : Fin n) : (latticeScalingPower p N l : Qb p) ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

theorem smul_algebraMap_latticeScalingPower (σ : padicAbsGaloisGroup p) {n : ℕ} (N : Fin n → ℕ) (l : Fin n) :
    σ • algebraMap (Qb p) ℂ_[p] (latticeScalingPower p N l) = algebraMap (Qb p) ℂ_[p] (latticeScalingPower p N l) := by
  change MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ _ = _
  unfold latticeScalingPower
  rw [map_pow, map_natCast, map_pow, map_natCast]

variable {X : Ctx p} {A : Arith X}

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_ne_agree_on_generators (T : Pre A) {V : Subgroup X.F} {n : ℕ} (G : GaussField₂ p n)
    [FiniteDimensional (RatFunc (Qb p)) (T.M V)] (hc : TowerFormsPoints.OrbitCountBound (Qb p) (T.M V)) (g : Fin n → T.M V) (hne : g ≠ 0)
    (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p)) (hB : Gens T.toPre0 V B U)
    (hgB : ∀ l, (g l : T.KK) ∈ B) :
    ∃ d : ℕ, ∀ (N : Fin n → ℕ) (io : T.KK →+* G.CC), IsEmbeddingOverAlgClosure₃ T.toPre0 G io →
      ∑ l, G.θ l * io (algebraMap (Qb p) T.KK (latticeScalingPower p N l) * g l) = 0 →
      ∀ (σ : Fin (d + 1) → RingAut G.CC) (u : Fin (d + 1) → padicInertiaSubgroup p), (∀ i, u i ∈ U ∧ G.IsIsometricAutomorphismOver (σ i) (u i)) →
        ∃ i j, i ≠ j ∧ ∀ b ∈ B, σ i (io b) = σ j (io b) := by
  classical
  letI := gaussFieldAlgebraOverPadicAlgCl G
  obtain ⟨m, f, hf, hsp⟩ : ∃ (m : ℕ) (f : Fin m → T.M V), LinearIndependent (Qb p) f ∧
      Submodule.span (Qb p) (Set.range f) = Submodule.span (Qb p) (Set.range g) := by
    haveI : FiniteDimensional (Qb p) (Submodule.span (Qb p) (Set.range g)) :=
      FiniteDimensional.span_of_finite _ (Set.finite_range g)
    let b := Module.finBasis (Qb p) (Submodule.span (Qb p) (Set.range g))
    refine ⟨_, (Submodule.subtype _) ∘ b, b.linearIndependent.map' _ (Submodule.ker_subtype _), ?_⟩
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · refine (hne (funext fun l => ?_)).elim
      have : g l ∈ Submodule.span (Qb p) (Set.range f) := hsp ▸ Submodule.subset_span ⟨l, rfl⟩
      simpa using this
    · exact h
  refine ⟨(FunctionFieldAdelesRiemannRoch.sysDeg (Qb p) f).toNat, fun N io hio h0 σ u hσ => ?_⟩
  obtain ⟨hfin, hcard, -⟩ := hc G.CC n m (fun l => latticeScalingPower p N l • g l) G.θ f (algebraicIndependent_theta_over_algClosure G) hf hm (by
    rw [hsp]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨l, rfl⟩
      have : g l = (latticeScalingPower p N l : Qb p)⁻¹ • latticeScalingPower p N l • g l := by rw [smul_smul, inv_mul_cancel₀ (latticeScalingPower_ne_zero N l), one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    · rintro _ ⟨l, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩))
  choose e he1 he2 he3 using fun i => hB.2.2.2 (u i) (hσ i).1
  have hinv : ∀ i, ∀ b ∈ B, T.act (e i)⁻¹ b = b := fun i b hb => by
    conv_lhs => rw [← he3 i b hb]
    rw [← RingAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  have hK : ∀ i s, σ i (io (T.act (e i)⁻¹ (algebraMap (Qb p) T.KK s))) = G.io (algebraMap (Qb p) ℂ_[p] s) := fun i s => by
    rw [T.semi, hio, (hσ i).2.2.1]
    congr 1
    refine (padicAbsGalois_smul_coe _ _).trans ?_
    have : ((((e i)⁻¹ : T.E) : ArithSemidirectProduct₂ A).right : padicAbsGaloisGroup p) = (u i : padicAbsGaloisGroup p)⁻¹ := by rw [← he2]; simp
    rw [this]
    exact congrArg (algebraMap (Qb p) ℂ_[p]) ((u i : padicAbsGaloisGroup p).apply_symm_apply s)
  let φ : Fin ((FunctionFieldAdelesRiemannRoch.sysDeg (Qb p) f).toNat + 1) → (T.M V →ₐ[Qb p] G.CC) := fun i =>
    { ((σ i).toRingHom.comp (io.comp (T.act (e i)⁻¹ : T.KK ≃+* T.KK).toRingHom)).comp (algebraMap (T.M V) T.KK) with
      commutes' := hK i }
  have hφ : ∀ i a, φ i a = σ i (io (T.act (e i)⁻¹ a)) := fun i a => rfl
  have hmem : ∀ i, φ i ∈ HyperplanePointSet (Qb p) (fun l => latticeScalingPower p N l • g l) G.θ := fun i => by
    change ∑ l, G.θ l * φ i (latticeScalingPower p N l • g l) = 0
    rw [← map_zero (σ i), ← h0, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, hφ, hinv i _ (hgB l), map_mul, map_mul, map_mul, (hσ i).2.2.2, hio,
      (hσ i).2.2.1]
    congr 2
    exact congrArg G.io (smul_algebraMap_latticeScalingPower (u i : padicAbsGaloisGroup p) N l).symm
  obtain ⟨i, j, hij, h⟩ : ∃ i j, i ≠ j ∧ φ i = φ j := by
    by_contra hcon
    push Not at hcon
    have hinj : Function.Injective φ := fun i j h => by_contra fun h' => hcon i j h' h
    have := Set.ncard_le_ncard (s := Set.range φ) (by rintro _ ⟨i, rfl⟩; exact hmem i) hfin
    rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin] at this
    omega
  refine ⟨i, j, hij, fun b hb => ?_⟩
  have := congrArg (fun ψ => ψ ⟨b, hB.2.1 b hb⟩) h
  simp only [hφ] at this
  rwa [hinv i b hb, hinv j b hb] at this


theorem relIndex_eventualStabilizer_ne_zero (h : In p) (T : Pre A) {M : Mod X} {z : Pt M} {g : Fin (M.d + 1) → T.KK} {B : Finset T.KK}
    {U : Subgroup (padicInertiaSubgroup p)} (hD : Dat T.toPre0 z g B U) (𝒰 : Ultrafilter ℕ) (e : ℕ → Fin (M.d + 1) → ℕ)
    (io : ℕ → (T.KK →+* z.G.CC)) (hio : ∀ᶠ N in (𝒰 : Filter ℕ), IsEmbeddingOverAlgClosure₃ T.toPre0 z.G (io N) ∧
      ∑ j, z.G.θ j * io N ((p : T.KK) ^ e N j * g j) = 0) :
    (eventualStabilizer z.G 𝒰 (fun N => io N) B).relIndex (automorphismPairs z.G U) ≠ 0 := by
  obtain ⟨-, -, hne, hB, -, hgB⟩ := hD
  haveI := (h.h.gal X A T.toPre0 M.V M.ex.1).1
  obtain ⟨d, hd⟩ := exists_ne_agree_on_generators T z.G (h.ff (T.M M.V)).2.1 (fun j => ⟨g j, hB.2.1 _ (hgB j)⟩)
    (fun h0 => hne (funext fun j => congrArg Subtype.val (congrFun h0 j))) B U hB hgB
  refine relIndex_ne_zero_of_pigeonhole _ _ d fun γ hγ => ?_
  have h1 : ∀ᶠ N in (𝒰 : Filter ℕ), ∃ ij ∈ (Set.univ : Set (Fin (d + 1) × Fin (d + 1))),
      ij.1 ≠ ij.2 ∧ ∀ b ∈ B, (γ ij.1).1 (io N b) = (γ ij.2).1 (io N b) := hio.mono fun N a => by
    obtain ⟨i, j, h⟩ := hd (e N) (io N) a.1 (by simpa only [latticeScalingPower, map_pow, map_natCast] using a.2)
      (fun i => (γ i).1) (fun i => (γ i).2) hγ
    exact ⟨(i, j), trivial, h⟩
  obtain ⟨⟨i, j⟩, -, hij⟩ := (Ultrafilter.eventually_exists_mem_iff Set.finite_univ).mp h1
  refine ⟨i, j, hij.exists.choose_spec.1, hij.mono fun N a b hb => ?_⟩
  change (γ j).1.symm ((γ i).1 _) = _
  rw [RingEquiv.symm_apply_eq]
  exact a.2 b hb

end
end AbsoluteGrothendieck.W82.Ls
