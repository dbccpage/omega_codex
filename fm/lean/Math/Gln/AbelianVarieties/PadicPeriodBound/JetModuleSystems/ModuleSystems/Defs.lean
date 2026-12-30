import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.ConeLatticeStatements
import Gln.AbcConjecture.Foundations.HadamardValuedLattices.FiltrationAction

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)

section
variable {R G ι : Type} [CommRing R] [Group G] [Fintype ι] {M : FiniteLengthSystem.{0} R}
open Classical in
def pjR (R : Type) [CommRing R] (E : ι → Prop) : Matrix ι ι R := fun a b => if a = b ∧ E a then 1 else 0
def pcR (d : ι → ℕ) (c : ℕ) (S : M.Sub ι) : M.Sub ι := (S ⊓ PP.Sub.comap (pjR R (d · < c)) ⊥).map (pjR R (d · = c))
def gradedTranslateSubmodule (a : FiniteLengthSystem.Act G M) (d : ι → ℕ) (ρ : ι → G) (S : M.Sub ι) : M.Sub ι := ⨆ x, (a.hom (ρ x)).app ι (pcR d (d x) S)
end
variable {b : Base}
abbrev Rg (G : ℕ → Type) (ι : ExponentialSizeIndexSets b) := ∀ j, ι.ι j → G j
def IsConstantOnFibres {G : ℕ → Type} {ι : ExponentialSizeIndexSets b} (d : ∀ j, ι.ι j → ℕ) (ρ : Rg G ι) : Prop := ∀ j a a', d j a = d j a' → ρ j a = ρ j a'

structure UltrafilterModuleSystem (b : Base) (R G : ℕ → Type) [∀ j, CommRing (R j)] [∀ j, Group (G j)] where
  M : ∀ j, FiniteLengthSystem.{0} (R j)
  mass : ∀ j, (M j).mass = 1
  a : ∀ j, FiniteLengthSystem.Act (G j) (M j)
  rk : ∀ {j} {ι κ : Type} [Fintype ι] [Fintype κ], Matrix κ ι (R j) → ℝ
  rk_eq : ∀ {j} {ι κ : Type} [Fintype ι] [Fintype κ] (θ : Matrix κ ι (R j)), rk θ = lg ((⊤ : (M j).Sub ι).map θ : (M j).Sub κ)
  T : ExponentialSizeIndexSets b → ℕ → Type
  [rkT : ∀ ι j, RkLat (T ι j)]
  e : ∀ {ι j}, T ι j ≃o (M j).Sub (ι.ι j)
  val_e : ∀ {ι j} (x : T ι j), val x = (card (ι.ι j) : ℝ)⁻¹ * lg (e x)
  mp : ∀ {ι κ : ExponentialSizeIndexSets b} {j}, Matrix (κ.ι j) (ι.ι j) (R j) → T ι j →o T κ j
  e_mp : ∀ {ι κ : ExponentialSizeIndexSets b} {j} (θ : Matrix (κ.ι j) (ι.ι j) (R j)) x, e (mp θ x) = (e x).map θ
  rnV : ∀ ι j, G j → LengthPreservingMonotoneMap (T ι j) (T ι j)
  e_rn : ∀ {ι j} g x, e ((rnV ι j g).f x) = ((a j).hom g).app _ (e x)
  piV : ∀ (ι ν : ExponentialSizeIndexSets b) j, LengthPreservingMonotoneMap (FamT (weightAux (ν.ι j)) (ν.ι j) (T ι j)) (T (ι.mul ν) j)
  e_pi : ∀ {ι ν j} x, e ((piV ι ν j).f x) = PP.Sub.pi fun q => e (x q)
  cpV : ∀ (ι ν : ExponentialSizeIndexSets b) j, (ν.ι j → G j) → LengthPreservingMonotoneMap (T ι j) (T (ι.mul ν) j)
  cp_eq : ∀ {ι ν j} ρ x, (cpV ι ν j ρ).f x = (piV ι ν j).f fun q => (rnV ι j (ρ q)).f x
  grV : ∀ (ι : ExponentialSizeIndexSets b) j, (ι.ι j → ℕ) → (ι.ι j → G j) → LengthPreservingMonotoneMap (T ι j) (T ι j)
  e_gr : ∀ {ι j} d ρ x, (∀ a a', d a = d a' → ρ a = ρ a') → e ((grV ι j d ρ).f x) = gradedTranslateSubmodule (a j) d ρ (e x)
  N : ExponentialSizeIndexSets b → Type
  [rkN : ∀ ι, RkLat (N ι)]
  U : ∀ ι, RkLat.IsUltra b.U (T ι) (N ι)
  opV : ∀ {ι κ : ExponentialSizeIndexSets b} (θ : Mat R κ ι), (ι.Lil fun j => card (ι.ι j) + card (κ.ι j) - 2 * rk (θ j)) → LengthPreservingMonotoneMap (N ι) (N κ)
  op_cls : ∀ {ι κ} (θ : Mat R κ ι) h x, (opV θ h).f ((U ι).cls x) = (U κ).cls fun j => mp (θ j) (x j)
attribute [instance] UltrafilterModuleSystem.rkT UltrafilterModuleSystem.rkN
abbrev RenamingMatrixPairSets (R G : ℕ → Type) (κ ι : ExponentialSizeIndexSets b) := ∀ j, Set (G j × Matrix (κ.ι j) (ι.ι j) (R j))
def most (ν : ExponentialSizeIndexSets b) : Filter (∀ j, ν.ι j) := .countableGenerate {s | ∃ f : ∀ j, ν.ι j → ℝ, (∀ j q, 0 ≤ f j q) ∧
  (∀ᶠ j in (b.U : Filter ℕ), ∑ q, f j q ≤ card (ν.ι j)) ∧ s = {q | ∃ C, ∀ᶠ j in (b.U : Filter ℕ), f j (q j) ≤ C}}
variable {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] {ι κ ν ν' : ExponentialSizeIndexSets b}
namespace RenamingMatrixPairSets
def sp (𝒱 : RenamingMatrixPairSets R G κ ι) : RenamingMatrixPairSets R G κ ι := fun j => {p | p.2 ∈ Submodule.span (R j) {θ | (p.1, θ) ∈ 𝒱 j}}
def tn (𝒱 : RenamingMatrixPairSets R G κ ι) (ρ : Rg G ν) (ρ' : Rg G ν') : RenamingMatrixPairSets R G (κ.mul ν') (ι.mul ν) := fun j =>
  {p | p.1 = 1 ∧ ∀ q' q, ((ρ' j q')⁻¹ * ρ j q, Matrix.of fun a' a => p.2 (a', q') (a, q)) ∈ 𝒱.sp j}
def of (𝒜 : ∀ j, Set (Matrix (κ.ι j) (ι.ι j) (R j))) : RenamingMatrixPairSets R G κ ι := fun j => {p | p.1 = 1 ∧ p.2 ∈ 𝒜 j}
end RenamingMatrixPairSets
namespace UltrafilterModuleSystem
variable (S : UltrafilterModuleSystem b R G)
abbrev X (ι : ExponentialSizeIndexSets b) := Fil (S.N ι)
def AsymptoticMatrixCondition (θ : Mat R κ ι) : Prop := ι.Lil fun j => card (ι.ι j) + card (κ.ι j) - 2 * S.rk (θ j)
def AreNearMatrices (θ θ' : Mat R κ ι) : Prop := ι.Lil fun j => S.rk (θ j - θ' j)
open Classical in
def op (θ : Mat R κ ι) (x : S.X ι) : S.X κ := if h : S.AsymptoticMatrixCondition θ then (S.opV θ h).fil x else 0
def ren (g : ∀ j, G j) : S.X ι → S.X ι := (um (S.U ι) (S.U ι) fun j => S.rnV ι j (g j)).fil
def cp (ρ : Rg G ν) : S.X ι → S.X (ι.mul ν) := (um (S.U ι) (S.U _) fun j => S.cpV ι ν j (ρ j)).fil
def gr (d : ∀ j, ι.ι j → ℕ) (ρ : Rg G ι) : S.X ι → S.X ι := (um (S.U ι) (S.U ι) fun j => S.grV ι j (d j) (ρ j)).fil
def hull (𝒱 : RenamingMatrixPairSets R G κ ι) (x : ∀ j, S.T ι j) (j : ℕ) : S.T κ j := ⨆ p ∈ 𝒱 j, S.mp p.2 ((S.rnV ι j p.1).f (x j))
def Into (𝒱 : RenamingMatrixPairSets R G κ ι) (x : S.X ι) (y : S.X κ) : Prop := ∀ c' c : ℝ, c' < c →
  ∃ u, x.step c ≤ (S.U ι).cls u ∧ (S.U κ).cls (S.hull 𝒱 u) ≤ y.step c'
def IsDirectSumOfPieces (x : S.X (ι.mul ν)) (y : (∀ j, ν.ι j) → S.X ι) : Prop := ∃ z : ∀ j, ν.ι j → Fil (S.T ι j),
  Fil.UniformlySquareIntegrable b.U (fun j => (S.piV ι ν j).fil (FamT.toFil _ (z j))) ∧ (S.U _).lim (fun j => (S.piV ι ν j).fil (FamT.toFil _ (z j))) = x ∧
    ∀ᶠ q in most ν, Fil.UniformlySquareIntegrable b.U (fun j => z j (q j)) ∧ (S.U ι).lim (fun j => z j (q j)) = y q
end UltrafilterModuleSystem

structure Dg {R' G' : ℕ → Type} [∀ j, CommRing (R' j)] [∀ j, Group (G' j)] (S : UltrafilterModuleSystem b R G) (S' : UltrafilterModuleSystem b R' G')
    {O H : ℕ → Type} [∀ j, CommRing (O j)] [∀ j, Group (H j)] (f : ∀ j, O j →+* R j) (f' : ∀ j, O j →+* R' j)
    (π : ∀ j, H j →* G j) (π' : ∀ j, H j →* G' j) where
  r : ∀ j (ι : Type) [Fintype ι], (S.M j).Sub ι →o (S'.M j).Sub ι
  preserves_length : ∀ j ι [Fintype ι] x, lg (r j ι x) = lg x
  r_map : ∀ j {ι κ : Type} [Fintype ι] [Fintype κ] (θ : Matrix κ ι (O j)) x, (r j ι x).map (θ.map (f' j)) ≤ r j κ (x.map (θ.map (f j)))
  r_act : ∀ j ι [Fintype ι] h x, r j ι (((S.a j).hom (π j h)).app ι x) = ((S'.a j).hom (π' j h)).app ι (r j ι x)
  v : ∀ ι j, LengthPreservingMonotoneMap (S.T ι j) (S'.T ι j)
  e_v : ∀ {ι j} x, S'.e ((v ι j).f x) = r j _ (S.e x)
def Dg.red {R' G' : ℕ → Type} [∀ j, CommRing (R' j)] [∀ j, Group (G' j)] {S : UltrafilterModuleSystem b R G} {S' : UltrafilterModuleSystem b R' G'}
    {O H : ℕ → Type} [∀ j, CommRing (O j)] [∀ j, Group (H j)] {f : ∀ j, O j →+* R j} {f' : ∀ j, O j →+* R' j}
    {π : ∀ j, H j →* G j} {π' : ∀ j, H j →* G' j} (D : Dg S S' f f' π π') : S.X ι → S'.X ι := (um (S.U ι) (S'.U ι) (D.v ι)).fil

structure StableSubobjectModule {F k : Type} [Field F] [Field k] (W : LeveledPartitionPartyModel F) (ρ : FieldMatrixRepresentation F k) where
  M : FiniteLengthSystem.{0} k
  mass : M.mass = 1
  a : FiniteLengthSystem.Act (GG Name) M
  ε : ∀ (ι : Type) [Fintype ι], BoundedLatticeHom (M.Sub ι) (W.M.Sub (ι × ρ.B))
  length_eq_card_mul_length : ∀ ι [Fintype ι] x, lg (ε ι x) = card ρ.B * lg x
  range : ∀ ι [Fintype ι], Set.range (ε ι) = {S | ρ.Stb S}
  ε_map : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (θ : Matrix κ ι k) x, ε κ (x.map θ) = (ε ι x).map (ρ.m θ)
  ε_comap : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (θ : Matrix κ ι k) x, ε ι (x.comap θ) = (ε κ x).comap (ρ.m θ)
  ε_act : ∀ ι [Fintype ι] g x, ε ι ((a.hom g).app ι x) = rn g (ε ι x)
  up : BoundedLatticeHom (W.M.Sub Unit) (M.Sub Unit)
  ε_up : ∀ x, ε Unit (up x) = x.pow _
  rank : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (θ : Matrix κ ι k), (θ.rank : ℝ) = lg ((⊤ : M.Sub ι).map θ : M.Sub κ)
section
variable {F k : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (k j)] {W : ∀ j, LeveledPartitionPartyModel (F j)} {rp : ∀ j, FieldMatrixRepresentation (F j) (k j)}
structure LevelwiseModuleStructure (L : StableSubobjectLattices W rp b) where
  mo : ∀ j, StableSubobjectModule (W j) (rp j)
  e : ∀ {ι j}, L.T ι j ≃o (mo j).M.Sub (ι.ι j)
  ε_e : ∀ {ι j} (x : L.T ι j), (mo j).ε _ (e x) = L.e x
  val_e : ∀ {ι j} (x : L.T ι j), val x = (card (ι.ι j) : ℝ)⁻¹ * lg (e x)
  e_mp : ∀ {ι κ : ExponentialSizeIndexSets b} {j} (θ : Matrix (κ.ι j) (ι.ι j) (k j)) x, e (L.mp θ x) = (e x).map θ
  e_rn : ∀ {ι j} g x, e ((L.rnV ι j g).f x) = ((mo j).a.hom g).app _ (e x)
  e_pi : ∀ {ι ν j} x, e ((L.piV ι ν j).f x) = PP.Sub.pi fun q => e (x q)
  e_gr : ∀ {ι j} d ρ x, (∀ a a', d a = d a' → ρ a = ρ a') → e ((L.grV ι j d ρ).f x) = gradedTranslateSubmodule (mo j).a d ρ (e x)
abbrev LevelwiseModuleStructure.ms {L : StableSubobjectLattices W rp b} (m : LevelwiseModuleStructure L) : UltrafilterModuleSystem b k fun _ => GG Name :=
  { M := fun j => (m.mo j).M, mass := fun j => (m.mo j).mass, a := fun j => (m.mo j).a, rk := fun θ => θ.rank
    rk_eq := fun θ => (m.mo _).rank θ, T := L.T, e := m.e, val_e := m.val_e, mp := L.mp, e_mp := m.e_mp, rnV := L.rnV, e_rn := m.e_rn
    piV := L.piV, e_pi := m.e_pi, cpV := L.cpV, cp_eq := L.cp_eq, grV := L.grV, e_gr := m.e_gr, N := L.N, U := L.U
    opV := L.opV, op_cls := L.op_cls }
variable {L : StableSubobjectLattices W rp b} (m : LevelwiseModuleStructure L)
theorem LevelwiseModuleStructure.qi (θ : Mat k κ ι) : m.ms.AsymptoticMatrixCondition θ = PeriodBoundConeSystems.IsQuasiIsomorphism₂ θ := rfl
theorem LevelwiseModuleStructure.nr (θ θ' : Mat k κ ι) : m.ms.AreNearMatrices θ θ' = PeriodBoundConeSystems.IsNearMatrix θ θ' := rfl
theorem LevelwiseModuleStructure.op (θ : Mat k κ ι) : m.ms.op θ = L.op θ := rfl
theorem LevelwiseModuleStructure.moduleSystem_limitGroupAction (g) : m.ms.ren (ι := ι) g = L.renameGlobal g := rfl
theorem LevelwiseModuleStructure.cp (ρ : RenamingFamily ν) : m.ms.cp (ι := ι) ρ = L.cp ρ := rfl
theorem LevelwiseModuleStructure.gr (d) (ρ : RenamingFamily ι) : m.ms.gr d ρ = L.gr d ρ := rfl
end

end JetModuleSystems
