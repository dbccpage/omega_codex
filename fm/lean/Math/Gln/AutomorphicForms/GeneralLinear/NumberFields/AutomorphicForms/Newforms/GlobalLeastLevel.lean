import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.Basic

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Polynomial

noncomputable section
namespace GeneralLinearForms.Newforms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂
open GeneralLinearForms.GodementJacquet (Mx TsF ex0 muM)
open GeneralLinearForms.LocalZetaFunction (LocalMatrixIntegral restrictToDetValuation TA ConjTransposeFourierTransform IsSimpleVector HasLevelAlong HasScalarZetaCoefficients Rep aJ Au)
open GeneralLinearForms.LocalLevelBound (IsFixedByLastRowCongruence Row IR)
open GeneralLinearForms.SpinorDefinitions (kv od TranslatedInnerProduct)
namespace GLeast
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ} {F : CuspEigenformOfRank k m}

theorem ae {φ} (h : F.V φ) : ∀ᶠ v in cofinite, Fix v 0 φ := by
  rcases h with rfl | ⟨_, s, -⟩
  · exact .of_forall fun _ _ _ _ _ _ _ => rfl
  exact s.mono fun v ⟨a, _, h⟩ _ _ κ hκ _ => h.2.1 κ hκ

theorem comm {u v : Pl k} (h : u ≠ v) (x y) : (finitePlaceEmbedding u x * finitePlaceEmbedding v y : G k (m + 1)) = finitePlaceEmbedding v y * finitePlaceEmbedding u x := by
  have C := adelicAnalysis_aux_three_holds k (m + 1)
  refine C.ext _ _ (by simp [(C.jF _ _).1]) fun w => ?_
  by_cases e : w = u
  · simp [(C.jF v y).2.2 w (e ▸ h)]
  · simp [(C.jF u x).2.2 w e]

def part (U : Submodule ℂ (G k (m + 1) → ℂ)) (𝔫 : Pl k →₀ ℕ) (T : Set (Pl k)) : Submodule ℂ (G k (m + 1) → ℂ) where
  carrier := {φ | φ ∈ U ∧ ∀ u ∈ T, Fix u (𝔫 u) φ}
  zero_mem' := ⟨zero_mem _, fun _ _ _ _ _ _ _ _ => rfl⟩
  add_mem' h h' := ⟨add_mem h.1 h'.1, fun u hu ϖ a κ x y g => congrArg₂ (· + ·) (h.2 u hu ϖ a κ x y g) (h'.2 u hu ϖ a κ x y g)⟩
  smul_mem' c _ h := ⟨U.smul_mem c h.1, fun u hu ϖ a κ x y g => congrArg (c • ·) (h.2 u hu ϖ a κ x y g)⟩

theorem part_stable {v U} (h : F.Stable v U) (𝔫) {T} (hv : v ∉ T) : F.Stable v (part U 𝔫 T) := fun φ hφ => ⟨(h φ hφ.1).1, fun x => ⟨(h φ hφ.1).2 x,
  fun u hu ϖ a κ b c g => by rw [R, R, mul_assoc, comm (u := u) (v := v) (fun e => hv (e ▸ hu)), ← mul_assoc, hφ.2 u hu ϖ a κ b c]⟩⟩

end GLeast
open GLeast

theorem s_gFin (least : St_least) : St_gFin := fun k _ _ _ m F L => by
  obtain ⟨φ, h0, h⟩ := Base.ne F
  have l := fun v => least k m F v (L v)
  have : ∀ᶠ v in cofinite, (L v).a.toNat = 0 := (ae h).mono fun v x => by
    have := ((l v).2 _ (Base.stable F v) ((Submodule.ne_bot_iff _).2 ⟨φ, h, h0⟩) 0).1 ⟨φ, h, h0, x⟩
    omega
  exact ⟨.ofSupportFinite _ this, fun v => Int.toNat_of_nonneg (l v).1⟩

theorem s_gLeast (least : St_least) : St_gLeast := fun k _ _ _ m F L 𝔠 h𝔠 U hU U0 𝔫 => by
  have l := fun v => (least k m F v (L v)).2
  simp only [← h𝔠, Nat.cast_le] at l
  refine ⟨fun ⟨φ, h, h0, x⟩ v => (l v U (hU v) U0 _).1 ⟨φ, h, h0, x v⟩, fun le => ?_⟩
  have key : ∀ S : Finset (Pl k), part U 𝔫 Sᶜ ≠ ⊥ → part U 𝔫 (∅ : Finset (Pl k))ᶜ ≠ ⊥ := fun S => by
    refine S.induction_on id fun v S _ ih x => ih ?_
    obtain ⟨φ, h, h0, y⟩ := (l v _ (part_stable (hU v) 𝔫 (by simp)) x _).2 (le v)
    refine (Submodule.ne_bot_iff _).2 ⟨φ, ⟨h.1, fun u hu => ?_⟩, h0⟩
    by_cases e : u = v
    · exact e ▸ y
    · exact h.2 u (by simpa [e] using hu)
  obtain ⟨φ, h, h0⟩ := (Submodule.ne_bot_iff _).1 U0
  rcases isEmpty_or_nonempty (Pl k) with _ | ⟨⟨v⟩⟩
  · exact ⟨φ, h, h0, fun v => isEmptyElim v⟩
  have fin := eventually_cofinite.1 (ae (hU v φ h).1)
  obtain ⟨ψ, x, x0⟩ := (Submodule.ne_bot_iff _).1 (key fin.toFinset ((Submodule.ne_bot_iff _).2 ⟨φ, ⟨h, fun u hu =>
    (s_base k m F u (L u)).fix_mono 0 _ φ (Nat.zero_le _) (by simpa using hu)⟩, h0⟩))
  exact ⟨ψ, x.1, x0, fun u => x.2 u (by simp)⟩

end GeneralLinearForms.Newforms
