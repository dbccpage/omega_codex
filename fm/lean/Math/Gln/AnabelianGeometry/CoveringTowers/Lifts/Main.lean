import Gln.AnabelianGeometry.CoveringTowers.Lifts.Coarsen
import Gln.AnabelianGeometry.CoveringTowers.Lifts.Descent
import Gln.AnabelianGeometry.CoveringTowers.Lifts.Limit
import Gln.AnabelianGeometry.CoveringTowers.Lifts.Relator
import Gln.AnabelianGeometry.CoveringTowers.Lifts.Similar

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {X : Level p g k G}

theorem groupStep (h : Standing ρ X) : GroupStep X := by
  intro S
  obtain ⟨N₀, hN₀⟩ := Lifts.exists_surface_hom h S
  obtain ⟨n, hn⟩ := N₀.exists_frattini_le
  let N (i : ℕ) := Cover.frattini X (n + i)
  have hN (i) : (N (i + 1)).subgroup ≤ (N i).subgroup := Cover.frattini_antitone (Nat.le_succ _)
  have cofinal (U : Cover X) : ∃ i, (N i).subgroup ≤ U.subgroup :=
    U.exists_frattini_le.imp fun i => (Cover.frattini_antitone (Nat.le_add_left i n)).trans
  choose Y s hs using fun i => Lifts.exists_faithful_stage S (N i)
  have hφ (i) := hN₀ (N i) ((Cover.frattini_antitone (Nat.le_add_right n i)).trans hn) _ (s i) (hs i)
  have step (i) : ∃ f : Y (i + 1) →ₜ* Y i, Function.Surjective f ∧
      ∀ y (e : X.group), (s (i + 1)).proj y = e → (s i).proj (f y) = e := by
    obtain ⟨φ, hφ⟩ := hφ (i + 1)
    obtain ⟨s', hs'⟩ := (s (i + 1)).exists_coarsening h (hN i) (Cover.derived_frattini_le _)
      (fun _ => Cover.pow_mem_frattini_succ) φ hφ
    obtain ⟨f, hf, comm, -⟩ := s'.exists_hom (s i) (hs i)
    exact ⟨f, hf, fun y e hy => (comm y).trans (hs' y e hy)⟩
  choose f hf comm using step
  obtain ⟨L, hL⟩ := Lifts.exists_lift h.depth N hN cofinal Y (fun i => (s i).proj)
    (fun i => (s i).proj_surjective) f hf comm hφ fun i => (s i).ker_eq h (hs i)
  obtain ⟨S', hS'⟩ := L.exists_isAlexander h.genus h.depth
  refine ⟨L, S', hS', fun U => ?_⟩
  obtain ⟨i, hi⟩ := cofinal U
  obtain ⟨r, hr, hcomm⟩ := hL i
  exact ((s i).similarAt hS' r hr hcomm).of_le h hi

end MainClauses.AnabelianReciprocity.Tower
