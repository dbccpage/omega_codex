import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.FixedRepresentatives

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open PP Classical
structure IxF (b : Base) : Type 1 where
  ι : ℕ → ℕ → Type
  [fin : ∀ k j, Fintype (ι k j)]
  [dec : ∀ k j, DecidableEq (ι k j)]
  [ne : ∀ k j, Nonempty (ι k j)]
  small : ∃ C : ℝ, ∀ᶠ j in (b.U : Filter ℕ), ∀ k, Real.log (card (ι k j)) ≤ C * b.H₀ j
attribute [instance] IxF.fin IxF.dec IxF.ne
variable {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)]
abbrev IxF.at (κ : IxF b) (k : ℕ → ℕ) : ExponentialSizeIndexSets b := { ι := fun j => κ.ι (k j) j, small := κ.small.imp fun _ h => h.mono fun _ a => a _ }
theorem slow_lim' (f : ℕ → ℕ → ℝ) (h : ∀ k, Tendsto (f k) b.U (𝓝 0)) : ∀ᶠ k in Slow b, Tendsto (fun j => f (k j) j) b.U (𝓝 0) :=
  (slow_lim (C := fun _ _ => Unit) (fun k j _ => f k j) fun k _ => h k).mono fun _ a => a fun _ => ()
namespace UltrafilterModuleSystem
variable (S : UltrafilterModuleSystem b R G) {ι ι' : ExponentialSizeIndexSets b}
theorem sat_aux {κ ν ν' : ExponentialSizeIndexSets b} {A A' : Mat R κ κ} {B : Mat R κ (ι.mul ν)} {B' : Mat R κ (ι'.mul ν')} {d ρ} (f : IsConstantOnFibres d ρ) (a : S.AsymptoticMatrixCondition A) (a' : S.AsymptoticMatrixCondition A')
    (c : S.AsymptoticMatrixCondition B) (c' : S.AsymptoticMatrixCondition B') {y : S.X ι} {y' : S.X ι'} {s : ℚ → ∀ j, S.T ι j} {s' : ℚ → ∀ j, S.T ι' j}
    (h : ∀ q : ℚ, (S.U ι).cls (s q) = y.step q) (h' : ∀ q : ℚ, (S.U ι').cls (s' q) = y'.step q)
    (X Y : ℚ → ∀ j, (S.M j).Sub (κ.ι j)) (eX : ∀ q j, X q j = (gradedTranslateSubmodule (S.a j) (d j) (ρ j) ((Sub.pi fun _ => S.e (s q j)).map (B j))).map (A j))
    (eY : ∀ q j, Y q j = ((Sub.pi fun _ => S.e (s' q j)).map (B' j)).map (A' j)) :
    S.op A (S.gr d ρ (S.op B (S.cp 1 y))) = S.op A' (S.op B' (S.cp 1 y')) ↔
      ∀ q, κ.Lil (fun j => lg (X q j ⊔ Y q j) - lg (Y q j)) ∧ κ.Lil fun j => lg (Y q j ⊔ X q j) - lg (X q j) := by
  refine (⟨fun e _ => by rw [e], fil_rat⟩ : _ ↔ ∀ q : ℚ, Fil.step _ q = Fil.step _ q).trans (forall_congr' fun q => ?_)
  rw [S.op_step a _ (S.gr_step d ρ _ (S.op_step c _ (S.step_copies_eq_class 1 y (h q)).symm).symm).symm,
    S.op_step a' _ (S.op_step c' _ (S.step_copies_eq_class 1 y' (h' q)).symm).symm, le_antisymm_iff, S.cls_le_iff, S.cls_le_iff]
  simp only [S.e_mp, S.e_gr _ _ _ (f _), S.embed_copies_one_eq_pi, eX, eY]
theorem sat₂ (κ ν ν' : IxF b) (A A' : ∀ k j, Matrix (κ.ι k j) (κ.ι k j) (R j)) (B : ∀ k j, Matrix (κ.ι k j) (ι.ι j × ν.ι k j) (R j))
    (B' : ∀ k j, Matrix (κ.ι k j) (ι'.ι j × ν'.ι k j) (R j)) (d : ∀ k j, κ.ι k j → ℕ) (ρ : ∀ k j, κ.ι k j → G j) (y : S.X ι) (y' : S.X ι')
    (P : (ℕ → ℕ) → Prop) (f : ∀ k j a a', d k j a = d k j a' → ρ k j a = ρ k j a')
    (e : ∀ k, P k ↔ S.AsymptoticMatrixCondition (ι := κ.at k) (κ := κ.at k) (fun j => A _ j) ∧ S.AsymptoticMatrixCondition (ι := κ.at k) (κ := κ.at k) (fun j => A' _ j) ∧
      S.AsymptoticMatrixCondition (ι := ι.mul (ν.at k)) (κ := κ.at k) (fun j => B _ j) ∧ S.AsymptoticMatrixCondition (ι := ι'.mul (ν'.at k)) (κ := κ.at k) (fun j => B' _ j) ∧
      S.op (ι := κ.at k) (κ := κ.at k) (fun j => A _ j) (S.gr (fun j => d _ j) (fun j => ρ _ j)
        (S.op (ι := ι.mul (ν.at k)) (fun j => B _ j) (S.cp 1 y))) =
      S.op (ι := κ.at k) (fun j => A' _ j) (S.op (ι := ι'.mul (ν'.at k)) (fun j => B' _ j) (S.cp 1 y')))
    (h : ∀ k, P fun _ => k) : ∀ᶠ k in Slow b, P k := by
  choose s hs using fun q : ℚ => (S.U ι).surj (y.step q)
  choose s' hs' using fun q : ℚ => (S.U ι').surj (y'.step q)
  obtain ⟨X, eX⟩ : ∃ X : ∀ k (q : ℚ) j, (S.M j).Sub (κ.ι k j), ∀ k q j,
    X k q j = (gradedTranslateSubmodule (S.a j) (d k j) (ρ k j) ((Sub.pi fun _ => S.e (s q j)).map (B k j))).map (A k j) := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨Y, eY⟩ : ∃ Y : ∀ k (q : ℚ) j, (S.M j).Sub (κ.ι k j), ∀ k q j,
    Y k q j = ((Sub.pi fun _ => S.e (s' q j)).map (B' k j)).map (A' k j) := ⟨_, fun _ _ _ => rfl⟩
  have x := fun (k : ℕ → ℕ) a a' c c' => S.sat_aux (κ := κ.at k) (ν := ν.at k) (ν' := ν'.at k) (A := fun j => A _ j) (A' := fun j => A' _ j)
    (B := fun j => B _ j) (B' := fun j => B' _ j) (fun j => f (k j) j) a a' c c' hs hs' (fun q j => X (k j) q j) (fun q j => Y (k j) q j)
    (fun _ _ => eX _ _ _) fun _ _ => eY _ _ _
  replace h := fun k => (e _).1 (h k)
  have z := fun k => (x _ (h k).1 (h k).2.1 (h k).2.2.1 (h k).2.2.2.1).1 (h k).2.2.2.2
  obtain ⟨n, hn⟩ := exists_surjective_nat ℚ
  filter_upwards [slow_lim' _ fun k => (h k).1, slow_lim' _ fun k => (h k).2.1, slow_lim' _ fun k => (h k).2.2.1,
    slow_lim' _ fun k => (h k).2.2.2.1, slow_all fun i => (slow_lim' _ fun k => (z k (n i)).1).and (slow_lim' _ fun k => (z k (n i)).2)]
    with k a a' c c' w
  exact (e k).2 ⟨a, a', c, c', (x k a a' c c').2 (hn.forall.2 w)⟩
end UltrafilterModuleSystem

end JetModuleSystems
