import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.DenseFunctions
noncomputable section
open Matrix NumberField Filter Topology
open ArtinSoluble.C.Rec (Disc)
namespace ArtinSoluble.Z.K.ResidueDiscCover
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {n n' : Type} [Fintype n] [Fintype n']
  {𝔾 : Grp k p} {Y : CoverType 𝔾 X.ι X.Φ X.conn} {ev : AuxiliaryCoverData 𝔾}

variable (Y) in
theorem frac_eq_zero {g} (hg : g ∈ (𝔾.ProductDisc n).hol) {Ψ} (h1 : IsLocallyConstant Ψ) (h2 : HasCompactSupport Ψ) (e : Fin (dim k n) → ℕ)
    (h : ∀ a, Ψ a ≠ 0 → (fun x => g (pts X Y a + x)) =O[𝔾.nhd n] fun x => ‖(logs X Y · x)‖ ^ (∑ i, (e i + 1) + 1)) :
    (𝔾.ProductDisc n).frac (fun i => logs X Y i ^ (e i + 1)) (pts X Y) Ψ g 1 = 0 := by
  classical
  have m : Ψ ∈ Frame.locallyConstantCompactSupport p (TowerGerms.Tor X n) := ⟨h1, h2⟩
  have A := (TowerGerms.frame n Y).fr_eq (g := g) e m hg
  have B := (TowerGerms.frame n Y).of_balls ((TowerGerms.frame n Y).fr e g) m fun a z =>
    (TowerGerms.frame n Y).null (g := g) (a := a) e hg ((TowerGerms.frame n Y).flat (h a z))
  exact (A.symm.trans B :)

theorem IsUnif.onto (h : IsUnif X Y ev) {f} (hf : f ∈ (𝔾.ProductDisc n).int) : (𝔾.ProductDisc n).Approx
    {g | ∃ L, tors L = X.M n ∧ ∃ (c : Chart X.ι L) (G : _), 0 ∈ c.tube ∧ c.IsFn G ∧ g = ev n (X.padicAvatar₂ G)} f := fun ρ lt ε ε0 => by
  classical
  obtain ⟨_, ⟨l, G, rfl⟩, b⟩ := TowerGerms.onto h hf ρ lt ε ε0
  obtain ⟨c, z, d⟩ := ResidueDiscFormalGroup.At.ex G.2
  exact ⟨_, ⟨_, l.level.tors, c, _, z, d.isFn, l.e_eq h.1 G⟩, b⟩

theorem IsUnif.isSys (h : IsUnif X Y ev) {Z a} (hZ : X.IsFin Z) (ha : X.IsParam Z a) {y} (hy : y ∈ Z ∩ zeroAt X.conn) :
    (𝔾.ProductDisc n).IsSys fun i => ev n fun x => a i (y + x) := by
  classical
  have H := TowerGerms.param_germ hZ ha hy
  exact TowerGerms.sys h (fun i => ⟨_, (H.1 i).1⟩) (fun i => (H.1 i).2) H.2

end ArtinSoluble.Z.K.ResidueDiscCover
