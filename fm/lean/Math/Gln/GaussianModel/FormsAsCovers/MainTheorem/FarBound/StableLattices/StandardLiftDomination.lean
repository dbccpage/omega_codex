import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.StableLattices.ReferenceModules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.StandardLiftDomination

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Far.Wild
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Filter Topology Words Words.Lat Orders Boxes
open Lift.Worlds (Part Family rule ruleOf projections)
open scoped NNReal

variable {K Φ Pl G Arr B β : Type} [OpField K] [OpField Φ] [Consts K Φ] [Serves K Φ] {𝒩 : Set Φ} {c C : ℝ≥0}

variable {Γ Ω S : Type} [AddCommGroup Γ] [DecidableEq Γ] [Module ℝ Γ] [Ring Ω] [SetLike S Ω] [AddSubgroupClass S Ω] {𝒜 : Γ → S} [GradedRing 𝒜] {d : ℕ} [NeZero d]
  {𝔸 : RamanujanBound.Axes 𝒜 d} {A : FormsAsCovers.Language.Rich 𝔸} [Fintype B] [DecidableEq B] (Λ : ℕ → Degrees K Φ) (ring : Subring Φ) (arrow : ℕ → ℕ → Lift.Sym A → Φ)

variable {Λ ring arrow} {𝓢 : Surface K Φ Pl} {r : ℕ} {D₀ : 𝓢.Excess} {ρ : ℕ → Reference 𝓢 r D₀} {π : Fin 3 ↪ B} {arrow₀ : ℕ → ℕ → Lift.Sym A → Φ} {T : ℕ → Part A}
  [RamanujanBound.IsHard (lin K)] (P : ℕ → RuleTriple A π) (N : ℕ → B → Part A) {t : ℕ → ℕ} (tame : ∀ j, (Λ j).IsTame ring) (pos : 0 < c) {𝒞 : Set (Lift.Chart A)}
  (charts : ∀ n k, ((P n).far k).comap (Lift.Worlds.used 𝒞) = (P n).far k) (same : ∀ n j a, arrow n j (Lift.Worlds.used 𝒞 a) = arrow₀ n j (Lift.Worlds.used 𝒞 a))
  (mem : ∀ n j a, arrow n j a = arrow₀ n j a ∧ arrow n j a ∈ ring ∨ (∃ c, arrow n j a ∈ (Λ j).sec c) ∧ Lies ∅ (arrow n j a)) (zero : ∀ n, (T n).t = 0)
  (simple : ∀ R ∈ ({fun n _ => (T n).family, (P · |>.far), (P · |>.both), fun n k => ((P n).null k).family} : Set (ℕ → B → Lengths A)),
    AreSimple c C Λ 𝒩 ring arrow fun n => rule (R n) (projections (B := B)))
  (round : AreRound 𝒩 Λ ring arrow (T · |>.D)) (mean : ∀ n k V Z, 2 * (T n).family.c V Z ≤ ((P n).null k).family.c V Z + (N n k).family.c V Z)
include tame pos charts same mem zero simple round mean

theorem areDominated [Algebra ℚ Φ] {J I E : Type} {Q} {X : ℕ → Cone.Stage 𝓢 r D₀} (le : ∀ j c, (Λ j).sec c ⊆ (X j).ρ.cross.degrees.sec ((t j + 1) * c))
    (kills : ∀ j, (X j).ρ.cross.Kills r D₀ 𝒩) (faint : ∀ n j ⦃β : Type⦄ ⦃l : Filter β⦄ ⦃W⦄, Tendsto W l (X j).pieces → ∀ k, ∀ R ∈ ({(P n).null k, N n k} : Set _),
      IsFaintLength l (fun a => (W a).restrict (le j)) (arrow n j) (T n).family R.family)
    (cases : ∀ n j a, arrow₀ n j a = arrow₀ n n a ∧ arrow₀ n j a ∈ ring ∨ (∃ c, arrow₀ n j a ∈ (X j).ρ.cross.degrees.sec c) ∧ Lies ∅ (arrow₀ n j a)) (count b)
    {low : ∀ n, Words.Letters (Lift.Sym A) I E (X n).ρ.cross.degrees Q} {o} (eq : ∀ n, (low n).ring = ring ∧ (low n).arrow = arrow₀ n n ∧ (low n).letter (.inl o) = 1) :
    Cone.AreDominated J c count b (some ∘ π) low (fun n => rule (P n).far projections) o := by
  intro α 𝒰 n W μ _ 𝒲 late μ0 size limit
  obtain ⟨Z, first⟩ : ∃ Z : ∀ j, α → Lat (X j).ρ.cross.degrees, ∀ a, Z (n a) a = W a := ⟨fun j a => Function.update (fun j => (X j).ρ.lat 0) (n a) (W a) j, fun _ => Function.update_self ..⟩
  have pick (n j : ℕ) : ∃ F : Words.Letters (Lift.Sym A) I E (X j).ρ.cross.degrees Q, (F.ring = ring ∧ F.arrow = arrow₀ n j ∧ F.letter (.inl o) = 1) ∧ (n = j → F ≍ low n) := by
    obtain rfl | ne := eq_or_ne n j
    · exact ⟨_, eq n, fun _ => .rfl⟩
    exact ⟨(low n).chart ((eq n).1.trans (eq j).1.symm ▸ (low j).isRing.tame) (arrow := arrow₀ n j) (by rw [(eq n).1, (eq n).2.1]; exact cases n j), ⟨(eq n).1, rfl, (eq n).2.2⟩, ne.elim⟩
  choose F each second using pick
  refine dominates (J := J) P N tame pos charts same mem zero simple round mean le (W := fun i => Z i.2) (l := fun i => (X i.2).pieces.comap (Z i.2)) (𝒰 := 𝒰.map fun a => ((n a, n a), a))
    (fun i => ((X i.2).exists_deep (kills _)).imp fun _ => tendsto_comap.mono_right) (fun i => faint i.1 i.2 tendsto_comap) count b F o each
    (fun s m => late (p := fun n _ => n ∈ s) (Eventually.mono m fun _ m => .of_forall fun _ => m))
    (fun p k => (late (p := fun n V => ∀ a, Z n a = V → p (n, n) a) (.of_forall fun n => eventually_comap.1 (k (n, n)))).mono fun a k => k a (first a)) μ0
    (eventually_map.2 (size.mono fun a m => (first a).symm.subst (motive := fun Z => Z.base.space.len ∈ _) m)) ?_
  rw [Ultrafilter.coe_map, Filter.map_map]
  exact (congrArg (fun g => Case.IsLimit c count b (some ∘ π) (.map g 𝒰.toFilter) 𝒲) (funext fun a =>
    congrArg₂ (Case.ofLat J · (rule (P (n a)).far projections)) (second (n a) _ rfl).eq (first a))).mpr limit

end FormsAsCovers.Summit.Far.Wild
