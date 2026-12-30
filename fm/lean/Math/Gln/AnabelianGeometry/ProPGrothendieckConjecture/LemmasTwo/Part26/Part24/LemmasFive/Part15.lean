import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.LemmasFive.Part14

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Module IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G
open AbsoluteGrothendieck.L0 (Qb)
theorem v2_lt {F : Type} [Field F] {v : AbsoluteValue F ℝ} (na : IsNonarchimedean v) {a b c : F} (h : v (a - b - c) < 1) (hb : v b < 1) (hc : v c < 1) : v a < 1 := by
  have e : v a = v ((a - b - c) + (b + c)) := congrArg v (by ring)
  rw [e]; exact lt_of_le_of_lt (na _ _) (max_lt h (lt_of_le_of_lt (na _ _) (max_lt hb hc)))
variable {p : ℕ} [Fact p.Prime] (X : Fr p)
theorem finite_homClassModule (om : ClassesAndPairing) (V : OpenSubgroup X.P) : Module.Finite ℤ_[p] (HomClassModule (P := V.toSubgroup) p) := by
  have : CompactSpace V.toSubgroup := isCompact_iff_compactSpace.1 V.isClosed.isCompact
  obtain ⟨a, b, sf⟩ := X.sq.2 V p Fact.out
  obtain ⟨h, -⟩ := om p V.toSubgroup _ a b X.odd sf
  let Φ : HomClassModule (P := V.toSubgroup) p →ₗ[ℤ_[p]] (_ → ℤ_[p]) × (_ → ℤ_[p]) := LinearMap.prod ((LinearMap.funLeft ℤ_[p] ℤ_[p] a).comp (Submodule.subtype _)) ((LinearMap.funLeft ℤ_[p] ℤ_[p] b).comp (Submodule.subtype _))
  have ij : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun E hE => Subtype.ext ((h 0 0).unique ⟨E.2, congrArg Prod.fst hE, congrArg Prod.snd hE⟩ ⟨Submodule.zero_mem _, rfl, rfl⟩)
  exact Module.Finite.of_injective Φ ij
variable {ζ : Qb p} (V : OpenNormalSubgroup X.P) (hζ : IsPrimitiveRoot ζ p) (hV : ¬ p ∣ V.toSubgroup.index) {k : Type} [Field k] {ρ : Qb p → k} (hρ : CurvesPositiveChar.IsConstantResidueMap ρ)
include hζ hV hρ
theorem v2_s3 (ml : FormsModP) {E : V.toSubgroup → ℤ_[p]} (hE : E ∈ HomClassModule p) {ξ₁ : X.T.KK} (h₁ : IsFormOfClassModP X ζ V.toSubgroup E ξ₁) (s₁ : X.v ξ₁ < 1) {ξ₂ : X.T.KK} (h₂ : IsFormOfClassModP X ζ V.toSubgroup E ξ₂) : X.v ξ₂ < 1 := by
  have m := fun E hE => ml p X ζ V hζ hV k ρ hρ V.toSubgroup le_rfl E hE
  obtain ⟨ξ0, h0⟩ := (m 0 (Submodule.zero_mem _)).1
  exact v2_lt X.gd.1 (((m E hE).2 ξ₂ h₂).2.2.2.1 E ξ₁ ξ0 h₁ (by rwa [sub_self])) s₁ (((m 0 (Submodule.zero_mem _)).2 ξ0 h0).2.2.1 fun d _ => dvd_zero _)
theorem v2_s2 (ml : FormsModP) : ∃ S : Submodule ℤ_[p] (V.toSubgroup → ℤ_[p]), ∀ E, E ∈ S ↔ E ∈ HomClassModule p ∧ ∀ ξ, IsFormOfClassModP X ζ V.toSubgroup E ξ → X.v ξ < 1 := by
  have m := fun E hE => ml p X ζ V hζ hV k ρ hρ V.toSubgroup le_rfl E hE
  let C : Set (V.toSubgroup → ℤ_[p]) := {E | E ∈ HomClassModule p ∧ ∀ ξ, IsFormOfClassModP X ζ V.toSubgroup E ξ → X.v ξ < 1}
  have h0 : (0 : V.toSubgroup → ℤ_[p]) ∈ C := ⟨Submodule.zero_mem _, fun ξ h => ((m 0 (Submodule.zero_mem _)).2 ξ h).2.2.1 fun d _ => dvd_zero _⟩
  have ha : ∀ {E E'}, E ∈ C → E' ∈ C → E + E' ∈ C := fun {E E'} a b => ⟨Submodule.add_mem _ a.1 b.1, fun ξs hs => by
    obtain ⟨ξ, h⟩ := (m E a.1).1
    obtain ⟨ξ', h'⟩ := (m E' b.1).1
    exact v2_lt X.gd.1 (((m _ (Submodule.add_mem _ a.1 b.1)).2 ξs hs).2.2.2.1 E' ξ' ξ h' (by rwa [add_sub_cancel_right])) (b.2 ξ' h') (a.2 ξ h)⟩
  have hn : ∀ {E}, E ∈ C → ∀ n : ℕ, (n : ℤ_[p]) • E ∈ C := fun {E} a n => by
    induction n with
    | zero => simpa using h0
    | succ n ih => rw [Nat.cast_succ, add_smul, one_smul]; exact ha ih a
  have hp : ∀ F ∈ HomClassModule p, (p : ℤ_[p]) • F ∈ C := fun F hF => ⟨Submodule.smul_mem _ _ hF, fun ξ h => ((m _ (Submodule.smul_mem _ _ hF)).2 ξ h).2.2.1 fun d _ => Dvd.intro (F d) rfl⟩
  refine ⟨⟨⟨⟨C, ha⟩, h0⟩, fun c E a => ?_⟩, fun _ => Iff.rfl⟩
  obtain ⟨c', hc'⟩ : (p : ℤ_[p]) ∣ c - c.appr 1 := by
    have := PadicInt.appr_spec 1 c
    rwa [pow_one, Ideal.mem_span_singleton] at this
  show c • E ∈ C
  rw [show c = (c.appr 1 : ℤ_[p]) + p * c' by rw [← hc']; ring, add_smul, mul_smul]
  exact ha (hn a _) (hp _ (Submodule.smul_mem _ _ a.1))
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
