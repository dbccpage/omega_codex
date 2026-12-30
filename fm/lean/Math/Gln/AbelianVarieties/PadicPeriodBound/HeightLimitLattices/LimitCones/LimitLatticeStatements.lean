import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.TorsionCongruence.LimitConeStatements
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.ValuedLattices.FiniteFamilies
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.ValuedLattices.MeetPreservingMaps
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.NumberFieldCharts.Charts

open Filter Topology Matrix Fintype
noncomputable section
namespace HeightLimitLattices
open AbcFoundations FiniteLengthSystem Tower Tower.Sight

def mvS {A : Arith} (g : GG Name) (S : A.M.Sub Unit) : A.M.Sub Unit := (A.act.hom g).app Unit S
def ioG {A : Arith} {G : Type} [Group G] [Fintype G] (π : G →* GG Name) (S : A.M.Sub Unit) : A.M.Sub G :=
  HarderNarasimhan.directSumSub fun g => mvS (π g) S

structure CrossLaws {A : Arith} (dg : Degree A) {G : Type} [Group G] [Fintype G] (π : G →* GG Name) : Prop where
  hom : ∃ f : BoundedLatticeHom (A.M.Sub Unit) (A.M.Sub G), ∀ S, f S = ioG π S
  lg : ∀ S : A.M.Sub Unit, lg (ioG π S) = card G * lg S
  word : ∀ S : A.M.Sub Unit, A.Word S → A.Word (ioG π S)
  deg : ∀ U ∈ A.steps, -(card G : ℝ) ≤ dg.deg (ioG π U)
  prm : ∀ (k : G) (S : A.M.Sub Unit), (ioG π S).map (rightTranslationMatrix₂ ℚ k) = ioG π (mvS (π k) S)
  tame : ∀ k : G, CBdOn 0 (HeightLimitLattices.rightTranslationMatrix₂ ℂ k) 0 ∧ ∀ [DecidableEq G], HeightLimitLattices.rightTranslationMatrix₂ ℂ k⁻¹ * HeightLimitLattices.rightTranslationMatrix₂ ℂ k = 1
  cast : ∀ k : G, (HeightLimitLattices.rightTranslationMatrix₂ ℚ k).map (fun q => (q : ℂ)) = HeightLimitLattices.rightTranslationMatrix₂ ℂ k
  rows : ∀ {P : Type} [Fintype P] (b : P → Matrix G G ℂ), ∃ (m : ℕ) (b' : Matrix (Fin m) (G × (P × Bool)) ℝ),
    m ≤ 2 * ∑ p, (b p).rank ∧ ∀ (t : P → Matrix G G ℂ) (h : ℝ), (∀ p, CBdOn h (t p) (b p)) →
      ∀ v, b' *ᵥ v = 0 → euc _ (realMatrixOfComplexFamily t *ᵥ v) ≤ Real.exp (2 * h) * euc _ v

structure LatW {A : Arith} (dg : Degree A) (T : Tower) where
  Tj : ℕ → Type
  [rk : ∀ j, RkLat (Tj j)]
  e : ∀ j, BoundedLatticeHom (Tj j) (A.M.Sub (T.G j × B (T.L j)))
  val_e : ∀ j x, val x = (card (T.G j × B (T.L j)) : ℝ)⁻¹ * lg (e j x)
  range_e : ∀ j, Set.range (e j) = {S | Stable S}
  dense : ∀ j, ValLat.cl {x | A.Word (e j x)} = Set.univ
  N : Type
  [rkN : RkLat N]
  U : RkLat.IsUltra T.U Tj N
  io : ∀ j, A.M.Sub Unit →o Tj j
  embed_inclusion : ∀ j S, e j (io j S) = ext (T.L j) (ioG (T.π j) S)
  io_val : ∀ j S, val (io j S) = val S
  io_top : ∀ j, io j ⊤ = ⊤
  op : T.Mat → N ≃o N
  op_val : ∀ θ x, val (op θ x) = val x
  op_cls : ∀ θ, Tower.Inv θ → ∀ x y : ∀ j, Tj j,
    (∀ᶠ j in (T.U : Filter ℕ), e j (y j) = (e j (x j)).map (ratM (θ j))) → op θ (U.cls x) = U.cls y
  K : Sublattice N
  mem_K : ∀ z, z ∈ K ↔ ∃ (x : ∀ j, Tj j) (C : ℝ), U.cls x = z ∧ ∀ᶠ j in (T.U : Filter ℕ), A.Word (e j (x j)) ∧
    HeightForForm dg (e j (x j)) (EmbeddingNormSqForm (T.L j) (T.G j)) ≤ C * (T.H j * card (T.G j × B (T.L j)))
  io_mem : ∀ S : ℕ → A.M.Sub Unit, (∀ᶠ j in (T.U : Filter ℕ), S j ∈ A.steps) → U.cls (fun j => io j (S j)) ∈ K
  op_mem : ∀ θ q₁ q₂, Tower.Inv θ → Tower.Inv q₂ → Tower.Int q₁ → Tower.Int q₂ →
    (∀ᶠ j in (T.U : Filter ℕ), q₂ j * θ j = q₁ j) → ∀ x ∈ K, op θ x ∈ K
attribute [instance] LatW.rk LatW.rkN

namespace Tower.Sight
variable {T : Tower} (S : T.Sight)
theorem card_pos (j) : (0 : ℝ) < card (S.P j) := by
  have h := S.s.w_ge j
  rw [S.w_eq, card_prod, card_prod] at h
  rcases Nat.eq_zero_or_pos (card (S.P j)) with e | e
  · rw [e] at h; norm_num at h
  · exact_mod_cast e
def amb : S.s.Amb := { k := fun j => T.G j × (S.P j × Bool), bdd := ⟨1, .of_forall fun j => by rw [S.w_eq, one_mul]⟩ }
def wt (j : ℕ) : {c : ℝ // 0 < c} := ⟨(card (S.P j) : ℝ)⁻¹, inv_pos.2 (S.card_pos j)⟩
abbrev PlaceFamilyLattice (A : Arith) (j : ℕ) := FamT (S.wt j) (S.P j) (A.M.Sub Unit)
end Tower.Sight

structure LatV {A : Arith} {dg : Degree A} {T : Tower} (W : LatW dg T) (S : T.Sight) where
  Λ : Lim dg S.amb
  mass_one : mass Λ.W = 1
  red : W.N →o Λ.W
  red_val : ∀ x, val (red x) = val x
  red_top : red ⊤ = ⊤
  red_cls : ∀ x : ∀ j, W.Tj j, (∀ᶠ j in (T.U : Filter ℕ), A.Word (W.e j (x j))) →
    Scale.Adm (k := S.amb) (fun j => redL (S.σ j) (W.e j (x j))) ∧
    red (W.U.cls x) = Λ.cls fun j => redL (S.σ j) (W.e j (x j))
  red_inf : S.s.NormalizedTendsto (fun j => T.H j * card (T.G j × B (T.L j))) 0 →
    ∀ x ∈ W.K, ∀ y ∈ W.K, red (x ⊓ y) = red x ⊓ red y
  act : S.Mat → Λ.W ≃o Λ.W
  act_val : ∀ t x, val (act t x) = val x
  act_eq : ∀ t, Tame t → Scale.Tame (k := S.amb) (k' := S.amb) (fun j => realMatrixOfComplexFamily (t j)) ∧
    ∀ x, act t x = Λ.map Λ (fun j => realMatrixOfComplexFamily (t j)) x
  act_mul : ∀ t t' t'', Tame t → Tame t' → (∀ᶠ j in (T.U : Filter ℕ), ∀ p, t'' j p = t j p * t' j p) →
    ∀ y, act t'' y = act t (act t' y)
  off_red : ∀ t θ, Tame t → Tower.Inv θ → Off t (fun j p => (θ j).map (S.σ j p)) →
    ∀ x, act t (red x) = red (W.op θ x)

structure LatF {A : Arith} {dg : Degree A} {T : Tower} {W : LatW dg T} {S : T.Sight} (V : LatV W S) where
  N : Type
  [rkN : RkLat N]
  U : RkLat.IsUltra T.U (S.PlaceFamilyLattice A) N
  red : N →o V.Λ.W
  red_val : ∀ x, val (red x) = val x
  red_top : red ⊤ = ⊤
  K : Sublattice N
  step_mem : ∀ x : ∀ j, S.PlaceFamilyLattice A j, (∀ᶠ j in (T.U : Filter ℕ), ∀ p, x j p ∈ A.steps) → U.cls x ∈ K
  red_inf : ∀ x ∈ K, ∀ y ∈ K, red (x ⊓ y) = red x ⊓ red y
  const : ∀ x : ℕ → A.M.Sub Unit, (∀ᶠ j in (T.U : Filter ℕ), A.Word (x j)) →
    red (U.cls fun j _ => x j) = V.red (W.U.cls fun j => W.io j (x j))
  off : ∀ t (N : ℕ → Type) [∀ j, Fintype (N j)] (k : ∀ j, S.P j → N j → T.G j) (c : ∀ j, S.P j → N j → ℂ),
    Tame t → Off t (fun j p => ∑ n, c j p n • rightTranslationMatrix₂ ℂ (k j p n)) → ∀ x z : ∀ j, S.PlaceFamilyLattice A j,
    (∀ j p n, mvS (T.π j (k j p n)) (x j p) ≤ z j p) → V.act t (red (U.cls x)) ≤ red (U.cls z)
  prm : ∀ (k : ∀ j, S.P j → T.G j) (x : ∀ j, S.PlaceFamilyLattice A j),
    V.act (fun j p => rightTranslationMatrix₂ ℂ (k j p)) (red (U.cls x)) = red (U.cls fun j p => mvS (T.π j (k j p)) (x j p))
attribute [instance] LatF.rkN

def LimitLatticeCrossStatement : Prop := ∀ {A : Arith} (dg : Degree A) {G : Type} [Group G] [Fintype G] (π : G →* GG Name),
  CrossLaws dg π

end HeightLimitLattices
