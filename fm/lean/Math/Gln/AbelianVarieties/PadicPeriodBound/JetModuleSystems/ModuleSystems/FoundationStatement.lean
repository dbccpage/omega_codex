import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.PolynomialValues.Statement
import Gln.AbelianVarieties.PadicPeriodBound.JetGap.Gap.ModelSteps
import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.ConesExist

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)

variable {b : Base}
section
variable {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] (S : UltrafilterModuleSystem b R G)
def Pur {k : Type} [CommRing k] {M : FiniteLengthSystem.{0} k} (U : M.Sub Unit) : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (θ : Matrix κ ι k),
  (U.pow ι).map θ = (⊤ : M.Sub ι).map θ ⊓ U.pow κ
def UltrafilterModuleSystem.familyStabilizer₂ (c : ∀ j, ℕ → (S.M j).Sub Unit) (j : ℕ) : Subgroup (G j) where
  carrier := {g | ∀ i, ((S.a j).hom g).app Unit (c j i) = c j i}
  one_mem' _ := (S.a j).one _ _
  mul_mem' h h' i := by rw [(S.a j).mul, h' i, h i]
  inv_mem' {g} h i := by rw [← h i, ← (S.a j).mul, inv_mul_cancel, (S.a j).one, h i]
structure GrW (c : ∀ j, ℕ → (S.M j).Sub Unit) (n : ℕ → ℕ) where
  S' : UltrafilterModuleSystem b R fun j => S.familyStabilizer₂ c j
  D : Dg S S' (fun _ => RingHom.id _) (fun _ => RingHom.id _) (fun j => (S.familyStabilizer₂ c j).subtype) fun _ => MonoidHom.id _
  rk : ∀ j {ι κ : Type} [Fintype ι] [Fintype κ] (θ : Matrix κ ι (R j)), S'.rk θ = S.rk θ
  jt : ∀ j ι [Fintype ι] x y, lg (D.r j ι x ⊔ D.r j ι y) = PeriodBoundGradedLattices.jt (L := (S.M j).Sub ι) (fun i => (c j i).pow ι) (n j) x y
end
def LayerGroundStatement : Prop := ForAllModuleSystems fun S => ∀ c n, (∀ j, PeriodBoundGradedLattices.Chn (c j) (n j) ∧ ∀ i, Pur (c j i)) → Nonempty (GrW S c n)
section
variable {F k : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (k j)] {W : ∀ j, LeveledPartitionPartyModel (F j)} {rp : ∀ j, FieldMatrixRepresentation (F j) (k j)} {L : StableSubobjectLattices W rp b} (m : LevelwiseModuleStructure L)
def LevelwiseModuleStructure.chn (c : Chain) (j i : ℕ) : (m.ms.M j).Sub Unit := (m.mo j).up (PeriodBoundGradedLattices.chn ((W j).F (c.x j)) (c.n j) i)
structure LevelwiseModuleStructure.Laws : Prop where
  gr : ∀ c : Chain, ∃ g : GrW m.ms (m.chn c) fun j => 2 * c.n j, ∀ ι (x y : L.X ι), dist (g.D.red x) (g.D.red y) = dist ((L.ChainGrading c ι).f x) ((L.ChainGrading c ι).f y)
  stb : ∀ (c : Chain) j g, (W j).mv g ((W j).F (c.x j)) = (W j).F (c.x j) → g ∈ m.ms.familyStabilizer₂ (m.chn c) j
  pc : ∀ (ι ν : ExponentialSizeIndexSets b) z, Tight W (ι := ι.mul ν) z → m.ms.IsDirectSumOfPieces (ι := ι) (ν := ν) (L.par z) fun q => L.par fun j a => z j (a, q j)
  into : ∀ (ι κ : ExponentialSizeIndexSets b) (z z' : ∀ j, (W j).M.F) (Wd : ℕ → Set (GG Name)), Tight W (ι := ι) (fun j _ => z j) → Tight W (ι := κ) (fun j _ => z' j) →
    (∀ (c ε : ℝ), 0 < ε → ∀ᶠ j in (b.U : Filter ℕ), ValLat.rel (⨆ w ∈ Wd j, rn w ((z j).step c) : (W j).M.Sub Unit) ((z' j).step (c - ε)) ≤ ε) →
    m.ms.Into (ι := ι) (κ := κ) (fun j => {p | p.1 ∈ Wd j}) (L.par fun j _ => z j) (L.par fun j _ => z' j)
end
def LimitLawsStatement : Prop := ∀ {b : Base} {F k : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (k j)] {W : ∀ j, LeveledPartitionPartyModel (F j)} {rp : ∀ j, FieldMatrixRepresentation (F j) (k j)}
  {L : StableSubobjectLattices W rp b} (m : LevelwiseModuleStructure L), m.Laws

variable {A : Arith} {F : Fld} {dg : Degree A} {W : BoundedHeightWordSystem dg b F}
abbrev DgL (m : LevelwiseModuleStructure W.L) {O : ℕ → Type} [∀ j, CommRing (O j)] (S' : UltrafilterModuleSystem b O fun _ => GG Name) (ρ : ∀ j, 𝓞 (F.L j) →+* O j) :=
  Dg m.ms S' (fun j => algebraMap (𝓞 (F.L j)) (F.L j)) ρ (fun _ => MonoidHom.id _) fun _ => MonoidHom.id _
structure PrimeReductionLattices (m : LevelwiseModuleStructure W.L) where
  rp : ∀ j (v : Plc (F.L j)), FieldMatrixRepresentation (Kbar v.p) v.k
  Z : ∀ v : Win F, StableSubobjectLattices (fun j => A.res (v j).p) (fun j => rp j (v j)) b
  mZ : ∀ v, LevelwiseModuleStructure (Z v)
  D : ∀ v, DgL m (mZ v).ms fun j => (v j).ρ
  up : ∀ v j U, (D v).r j Unit ((m.mo j).up U) = ((mZ v).mo j).up (A.red (v j).p U)
  hZ : ∀ v, (Z v).Laws
  hD : ∀ v, (D v).Laws
  red_par : ∀ v ι z, Tight (fun _ => A.toLeveledPartitionPartyModel) (ι := ι) z → (D v).red (W.S.par z) = (Z v).par fun j a => A.reduceFiltration (v j).p (z j a)
  red_iso : ∀ H ι, Bud b H → ∀ x ∈ W.K H ι, ∀ y ∈ W.K H ι, ∀ᶠ v in Most b F H, dist ((D v).red x) ((D v).red y) = dist x y
  red_gr : ∀ H ι d (ρ : RenamingFamily ι), Bud b H → Fib d ρ → ∀ x ∈ W.K H ι, ∀ᶠ v in Most b F H, (D v).red (W.S.gr d ρ x) = (Z v).gr d ρ ((D v).red x)
  red_Gr : ∀ H ι (c : Chain), Bud b H → (∀ j, c.n j * b.H₀ j ≤ H j) → ∀ x ∈ W.K H ι, ∀ y ∈ W.K H ι, ∀ᶠ v in Most b F H,
    dist (((Z v).ChainGrading c ι).f ((D v).red x)) (((Z v).ChainGrading c ι).f ((D v).red y)) = dist ((W.S.Gr c ι).f x) ((W.S.Gr c ι).f y)
abbrev PrimeReductionLattices.win {m : LevelwiseModuleStructure W.L} (r : PrimeReductionLattices m) : W.Win where
  Z v := (r.Z v).sys (r.hZ v)
  red v := (r.D v).red
  red_lip v ι := ⟨((r.hD v).lip ι).1, fun x => (((r.hD v).lip ι).2.1 x).1, ((r.hD v).lip ι).2.2⟩
  reduce_rename₂ v := (r.hD v).ren
  red_cp v := (r.hD v).cp
  red_par := r.red_par
  red_int v ι κ θ h := ((r.hD v).op ι κ θ h).2
  red_iso := r.red_iso
  red_gr := r.red_gr
  red_Gr := r.red_Gr
structure PrimePowerQuotientRing (v : Win F) (d : ℕ → ℕ) : Type 1 where
  O : ℕ → Type
  [ring : ∀ j, CommRing (O j)]
  ρ : ∀ j, 𝓞 (F.L j) →+* O j
  surj : ∀ j, Function.Surjective (ρ j)
  ker : ∀ j a, ρ j a = 0 ↔ a ∈ (v j).I ^ d j
  pos : ∀ j, 0 < d j
attribute [instance] PrimePowerQuotientRing.ring
structure PrimePowerWindowSystems (m : LevelwiseModuleStructure W.L) where
  S : ∀ {v d} (o : PrimePowerQuotientRing (F := F) v d), UltrafilterModuleSystem b o.O fun _ => GG Name
  D : ∀ {v d} (o : PrimePowerQuotientRing v d), DgL m (S o) o.ρ
  rk : ∀ {v d} (o : PrimePowerQuotientRing v d) j {ι κ : Type} [Fintype ι] [Fintype κ] (θ : Matrix κ ι (o.O j)),
    (S o).rk θ = Real.log (Nat.card (LinearMap.range θ.mulVecLin)) / Real.log (Nat.card (o.O j))
  g : ∀ {v d} (o : PrimePowerQuotientRing v d) (c : Chain), GrW (S o) (fun j i => (D o).r j Unit (m.chn c j i)) fun j => 2 * c.n j
  red_iso : ∀ H d ι, Bud b H → ∀ x ∈ W.K H ι, ∀ y ∈ W.K H ι, ∀ᶠ v in Most b F fun j => H j / (d j : ℕ), ∀ o : PrimePowerQuotientRing v d,
    dist ((D o).red x) ((D o).red y) = dist x y
  red_gr : ∀ H d ι e (ρ : RenamingFamily ι), Bud b H → Fib e ρ → ∀ x ∈ W.K H ι, ∀ᶠ v in Most b F fun j => H j / (d j : ℕ), ∀ o : PrimePowerQuotientRing v d,
    (D o).red (W.S.gr e ρ x) = (S o).gr e ρ ((D o).red x)
  red_Gr : ∀ H d ι (c : Chain), Bud b H → (∀ j, c.n j * b.H₀ j ≤ H j) → ∀ x ∈ W.K H ι, ∀ y ∈ W.K H ι,
    ∀ᶠ v in Most b F fun j => H j / (d j : ℕ), ∀ o : PrimePowerQuotientRing v d,
      dist ((g o c).D.red ((D o).red x)) ((g o c).D.red ((D o).red y)) = dist ((W.S.Gr c ι).f x) ((W.S.Gr c ι).f y)
  qi : ∀ H d ι κ (θ : Mat (fun j => 𝓞 (F.L j)) κ ι) (C : ℝ), Bud b H → IsQuasiIsomorphism₂ (k := F.L) (fun j => up (θ j)) →
    (∀ᶠ j in (b.U : Filter ℕ), HasEntriesOfHouseLe (C * H j) (θ j)) → ∀ᶠ v in Most b F fun j => H j / (d j : ℕ), ∀ o : PrimePowerQuotientRing v d, (S o).AsymptoticMatrixCondition fun j => (θ j).map (o.ρ j)
def LimitsOfWordsOn (W : BoundedHeightWordSystem dg b F) (I : ℕ → Finset Name) (ι : ExponentialSizeIndexSets b) : Set (W.L.X ι) := {x | ∀ c, ∃ u, (W.L.U ι).cls u = x.step c ∧
  ∀ᶠ j in (b.U : Filter ℕ), PeriodBoundJetGap.Gap.WOn (I j) (W.L.e (u j))}
structure KX (W : BoundedHeightWordSystem dg b F) : Prop where
  low : ∀ H ι (z : ∀ j, ι.ι j → A.M.F) (C : ℝ), Bud b H → Tight (fun _ => A.toLeveledPartitionPartyModel) z →
    (∀ᶠ j in (b.U : Filter ℕ), ∀ a c, A.Word ((z j a).step c) ∧ -dg.deg ((z j a).step c) ≤ C * H j) → W.S.par z ∈ W.K H ι
  cn : ∀ I ι, IsClosedUnderAddSmul (LimitsOfWordsOn W I ι) ∧ IsClosed (LimitsOfWordsOn W I ι)
  mono : ∀ I I' ι, (∀ᶠ j in (b.U : Filter ℕ), I j ⊆ I' j) → LimitsOfWordsOn W I ι ⊆ LimitsOfWordsOn W I' ι
  par : ∀ I ι (z : ∀ j, ι.ι j → A.M.F), Tight (fun _ => A.toLeveledPartitionPartyModel) z →
    (∀ᶠ j in (b.U : Filter ℕ), ∀ a c, PeriodBoundJetGap.Gap.WOn (I j) ((z j a).step c)) → W.S.par z ∈ LimitsOfWordsOn W I ι
  op : ∀ I ι κ (θ : Mat F.L κ ι) x, IsQuasiIsomorphism₂ θ → (W.S.op θ x ∈ LimitsOfWordsOn W I κ ↔ x ∈ LimitsOfWordsOn W I ι)
  ren : ∀ (I I' : ℕ → Finset Name) ι ν d (ρ : RenamingFamily ι) (s : RenamingFamily ν) (E : ℕ → Set (GG Name)), Fib d ρ →
    (∀ᶠ j in (b.U : Filter ℕ), (∀ g ∈ E j, ∀ x : LeveledPartitionParty Name, x.IsOn (I j) → (x.move g.1).IsOn (I' j)) ∧ (∀ a, ρ j a ∈ E j) ∧ ∀ q, s j q ∈ E j) →
    ∀ x ∈ LimitsOfWordsOn W I ι, W.S.gr d ρ x ∈ LimitsOfWordsOn W I' ι ∧ W.S.cp s x ∈ LimitsOfWordsOn W I' (ι.mul ν)
  of_cp : ∀ I ι ν x, W.S.cp (ν := ν) 1 x ∈ LimitsOfWordsOn W I _ → x ∈ LimitsOfWordsOn W I ι
  prod : ∀ (I I' : ℕ → Finset Name) ι d (z : ∀ j, ι.ι j → A.M.F), Tight (fun _ => A.toLeveledPartitionPartyModel) z →
    (∀ᶠ j in (b.U : Filter ℕ), Disjoint (I j) (I' j) ∧ (∀ a a', d j a = d j a' → z j a = z j a') ∧
      ∀ a, (z j a).mean = 0 ∧ ∀ c, PeriodBoundJetGap.Gap.WOn (I' j) ((z j a).step c)) → ∀ x ∈ LimitsOfWordsOn W I ι, ip (W.S.gr d 1 x) (W.S.par z) = 0

open Sight
variable {W₀ : BoundedHeightWordSystem dg b Rat} {S : Sight b F} {ι κ : ExponentialSizeIndexSets b}
def Blk (d' : ∀ j, κ.ι j → ℕ) (d : ∀ j, ι.ι j → ℕ) (t : S.Mat κ ι) : Prop :=
  Tame t ∧ Sight.Bd t ∧ ∀ᶠ j in (b.U : Filter ℕ), ∀ p a' a, t j p a' a ≠ 0 → d' j a' = d j a
structure ActionCopyLaws (m : LevelwiseModuleStructure W.L) (V : LV W W₀ S) (c : V.LawsB) : Prop where
  alg : ∀ {ι κ} (𝒱 : RenamingMatrixPairSets F.L (fun _ => GG Name) κ ι) x y (g : ℕ → GG Name) (t t' : S.Mat κ ι), m.ms.Into 𝒱 x y → y.mean ≤ x.mean → Tame t → Off t t' →
    (∀ᶠ j in (b.U : Filter ℕ), ∀ p, t' j p ∈ Submodule.span ℂ {s | ∃ θ, (g j, θ) ∈ 𝒱 j ∧ s = θ.map (S.σ j p)}) → V.act t (V.renameLocal g (V.red x)) = V.red y
  red_smul : ∀ {ι} (a : ℝ≥0) (x : W.S.X ι), V.red (a • x) = a • V.red x
  act_one : ∀ {ι} (y : V.Y ι), V.act (fun _ _ => 1) y = y
  act_surj : ∀ {ι κ} (t : S.Mat κ ι), Tame t → Function.Surjective (V.act t)
  ren_mul : ∀ {ι} g g' (y : V.Y ι), V.renameLocal (g * g') y = V.renameLocal g (V.renameLocal g' y) ∧ V.renameLocal 1 y = y
  rename_action_comm : ∀ {ι κ} g (t : S.Mat κ ι) y, Tame t → V.renameLocal g (V.act t y) = V.act t (V.renameLocal g y)
  cp_iso : ∀ ι ν (ρ : RenamingFamily ν), Iso (c.cp (ι := ι) ρ)
  rename_copies_rename₂ : ∀ {ι ν} (ρ : RenamingFamily ν) g g' (y : V.Y ι), V.renameLocal g (c.cp ρ (V.renameLocal g' y)) = c.cp (fun j q => g j * ρ j q * g' j) y
  copies_operator_compat : ∀ {ι ν ν'} (ρ : RenamingFamily ν) (ρ' : RenamingFamily ν') (t : S.Mat ν' ν) (x : W.S.X ι) {κ} (s : S.Mat κ ι), Tame t → Tame s →
    (∀ᶠ j in (b.U : Filter ℕ), ∀ p q' q, t j p q' q ≠ 0 → ρ' j q' = ρ j q) → V.act (ι := κ.mul ν) (κ := κ.mul ν')
      (fun j p => (1 : Matrix (κ.ι j) _ ℂ) ⊗ₖ t j p) (c.cp ρ (V.act s (V.red x))) = c.cp ρ' (V.act s (V.red x))
  pc : ∀ {ι ι' κ ν : ExponentialSizeIndexSets b} (t : ∀ j, S.P j → ν.ι j → Matrix (κ.ι j) (ι.ι j) ℂ) (t' : ∀ j, S.P j → ν.ι j → Matrix (κ.ι j) (ι'.ι j) ℂ)
    (s : S.Mat (κ.mul ν) (ι.mul ν)) (s' : S.Mat (κ.mul ν) (ι'.mul ν)) x x' y y', (∀ j p, s j p = blockDiagonal (t j p) ∧ s' j p = blockDiagonal (t' j p)) →
    Tame s → Sight.Bd s → Tame s' → Sight.Bd s' →
    (∀ᶠ q in most ν, Tame (S := S) (fun j p => t j p (q j)) ∧ Tame (S := S) fun j p => t' j p (q j)) → m.ms.IsDirectSumOfPieces x y → m.ms.IsDirectSumOfPieces x' y' → (V.act s (V.red x) = V.act s' (V.red x') ↔ ∀ᶠ q in most ν,
      V.act (fun j p => t j p (q j)) (V.red (y q)) = V.act (fun j p => t' j p (q j)) (V.red (y' q)))
  tw : ∀ {ι ι' κ} d d' e (t : S.Mat κ ι) (t' : S.Mat κ ι') (s : ℕ → ℕ → GG Name) x x', Blk e d t → Blk e d' t' →
    dist (V.act t (V.red (W.S.gr d (fun j a => s j (d j a)) x))) (V.act t' (V.red (W.S.gr d' (fun j a => s j (d' j a)) x'))) =
      dist (V.act t (V.red (W.S.gr d 1 x))) (V.act t' (V.red (W.S.gr d' 1 x')))
  grade : ∀ {ι κ : ExponentialSizeIndexSets b} (d : ∀ j, ι.ι j → ℕ) (d' : ∀ j, κ.ι j → ℕ) (t t₀ : S.Mat κ ι), Tame t → Tame t₀ → Sight.Bd t →
    (∀ᶠ j in (b.U : Filter ℕ), ∀ p, Tri (d' j) (d j) (t j p) (t₀ j p)) → ∀ x ∈ W.K S.et ι, ∀ y ∈ W.K S.et κ,
    dist (V.act t₀ (V.red (W.S.gr d 1 x))) (V.red (W.S.gr d' 1 y)) ≤ dist (V.act t (V.red x)) (V.red y)
  Gr : ∀ {ι κ} (c : Chain) (t : S.Mat κ ι), Tame t → (∀ j, (c.n j + b.H₀ j) * (b.H₀ j + Real.log (S.r j)) ≤ S.et j) →
    ∀ x ∈ W.K S.et ι, ∀ x' ∈ W.K S.et ι, ∀ y ∈ W.K S.et κ, ∀ y' ∈ W.K S.et κ, V.act t (V.red x) = V.red y → V.act t (V.red x') = V.red y' →
    dist ((W.S.Gr c κ).f y) ((W.S.Gr c κ).f y') = dist ((W.S.Gr c ι).f x) ((W.S.Gr c ι).f x')
def Few (S : Sight b F) (d : ∀ j, ι.ι j → ℕ) : Prop := ∃ K : ℕ → ℕ, ∀ᶠ j in (b.U : Filter ℕ), (∀ a, d j a < K j) ∧
  K j * (b.H₀ j ^ 2 + Real.log (S.r j)) ≤ S.et j
structure Cut (V : LV W W₀ S) (c : V.LawsB) where
  Y : ExponentialSizeIndexSets b → Type 1
  [met : ∀ ι, MetricSpace (Y ι)]
  [had : ∀ ι, Hadamard (Y ι)]
  [cone : ∀ ι, HCone (Y ι)]
  gr : ∀ {ι : ExponentialSizeIndexSets b}, (∀ j, ι.ι j → ℕ) → V.Y ι → Y ι
  act : ∀ {ι κ}, S.Mat κ ι → Y ι → Y κ
  ren : ∀ {ι}, (ℕ → GG Name) → Y ι → Y ι
  act_iso : ∀ {ι κ} (t : S.Mat κ ι), Tame t → Iso (act t)
  act_mul : ∀ {ι κ μ} (t' : S.Mat μ κ) (t : S.Mat κ ι), Tame t' → Tame t → ∀ y, act (fun j p => t' j p * t j p) y = act t' (act t y)
  act_off : ∀ {ι κ} (t t' : S.Mat κ ι), Tame t → Off t t' → act t' = act t
  act_one : ∀ {ι} (y : Y ι), act (fun _ _ => 1) y = y
  rename_iso : ∀ ι g, Iso (ren (ι := ι) g)
  ren_mul : ∀ {ι} g g' (y : Y ι), ren (g * g') y = ren g (ren g' y) ∧ ren 1 y = y
  rename_action_comm : ∀ {ι κ} g (t : S.Mat κ ι) y, Tame t → ren g (act t y) = act t (ren g y)
  zero : ∀ ι, Few S (ι := ι) 0 → Iso (gr (ι := ι) 0)
  lip : ∀ {ι} d, Few S (ι := ι) d → LipschitzWith 1 (gr d) ∧ (∀ y, nrm (gr d y) = nrm y) ∧ ∀ (a : ℝ≥0) y, gr d (a • y) = a • gr d y
  grading_rename_compat : ∀ {ι} d g (y : V.Y ι), Few S d → gr d (V.renameLocal g y) = ren g (gr d y)
  gr_act : ∀ {ι κ} d d' (t t₀ : S.Mat κ ι) y, Few S d → Few S d' → Tame t → Sight.Bd t → Tame t₀ →
    (∀ᶠ j in (b.U : Filter ℕ), ∀ p, Tri (d' j) (d j) (t j p) (t₀ j p)) → gr d' (V.act t y) = act t₀ (gr d y)
  gr_red : ∀ {ι} d (x : W.S.X ι), Few S d → W.S.gr d 1 x = x → gr d (V.red x) = gr 0 (V.red x)
  grading_copies_compat : ∀ {ι ν} d (ρ : RenamingFamily ν) (y y' : V.Y ι), Few S d → dist (gr (ι := ι.mul ν) (fun j a => d j a.1) (c.cp ρ y))
    (gr (ι := ι.mul ν) (fun j a => d j a.1) (c.cp ρ y')) = dist (gr d y) (gr d y')
  tw : ∀ {ι ι' κ} d d' e f f' (t : S.Mat κ ι) (t' : S.Mat κ ι') (u u' : S.Mat κ κ) (s : ℕ → ℕ → GG Name) x x', Blk e d t → Blk e d' t' →
    Blk e e u → Blk e e u' → Few S f → Few S f' → dist (act u (gr f (V.act t (V.red (W.S.gr d (fun j a => s j (d j a)) x)))))
        (act u' (gr f' (V.act t' (V.red (W.S.gr d' (fun j a => s j (d' j a)) x'))))) =
      dist (act u (gr f (V.act t (V.red (W.S.gr d 1 x))))) (act u' (gr f' (V.act t' (V.red (W.S.gr d' 1 x')))))
attribute [instance] Cut.met Cut.had Cut.cone
structure Chart (S : Sight b F) (κ ι : ExponentialSizeIndexSets b) where
  y : Mat F.L ι ι
  d : ∀ j, ι.ι j → ℕ
  e : ∀ j, κ.ι j → ℕ
  a : S.Mat κ ι
  B : ∀ j, S.P j → Polynomial ℂ
  h : ℕ → ℝ
  ok : ∀ᶠ j in (b.U : Filter ℕ), IsNilpotent (y j) ∧ (∀ i' i, y j i' i ≠ 0 → d j i' = d j i) ∧ b.H₀ j ^ 2 + Real.log (S.r j) ≤ h j ∧ ∀ p,
    (∀ i' i, a j p i' i ≠ 0 → e j i' = d j i) ∧ (B j p).eval 0 ≠ 0 ∧ Up 0 0 (a j p) ∧ Up 0 (h j) (Polynomial.aeval ((y j).map (S.σ j p)) (B j p)) ∧
      Up 0 (h j - S.r j) (a j p * Polynomial.aeval ((y j).map (S.σ j p)) (B j p))
  small : κ.Lil fun j => h j * card (ι.ι j) / S.r j
  tor : ∀ ε > 0, ∀ᶠ j in (b.U : Filter ℕ), ∀ p, -Real.log ‖(B j p).eval 0‖ * card (ι.ι j) ≤ (1 + ε) * S.r j * card (κ.ι j)
def Chart.alg (χ : Chart S κ ι) (j : ℕ) : Subalgebra (F.L j) (Matrix (ι.ι j) (ι.ι j) (F.L j)) :=
  Algebra.adjoin _ (insert (χ.y j) (Set.range fun c : ℕ → F.L j => diagonal (c ∘ χ.d j)))
structure EvaluationRelation (m : LevelwiseModuleStructure W.L) (V : LV W W₀ S) where
  R : ∀ {ι κ}, Chart S κ ι → W.S.X ι → V.Y κ → Prop
  intro : ∀ {ι₀ ι κ} (χ : Chart S κ ι) (φ : Mat F.L ι ι₀) (t : S.Mat κ ι₀) u U, m.ms.Into (RenamingMatrixPairSets.of fun j => {t | ∃ s ∈ χ.alg j, t = s * φ j}) u U → U.mean ≤ u.mean →
    Tame t → Sight.Bd (S := S) (fun j p => (φ j).map (S.σ j p)) → Off t (fun j p => χ.a j p * (φ j).map (S.σ j p)) → R χ U (V.act t (V.red u))
  lip : ∀ {ι κ} (χ : Chart S κ ι) U U' y y', R χ U y → R χ U' y' → dist y y' ≤ dist U U'
  op : ∀ {ι κ ι' κ'} (χ : Chart S κ ι) (χ' : Chart S κ' ι') (θ : Mat F.L ι' ι) (t : S.Mat κ' κ) (C : ℝ) U y, IsQuasiIsomorphism₂ θ → Tame t → Sight.Bd t →
    Sight.Bd (S := S) (fun j p => (θ j).map (S.σ j p)) → (∀ᶠ j in (b.U : Filter ℕ), (∀ s' ∈ χ'.alg j, ∃ s ∈ χ.alg j, s' * θ j = θ j * s) ∧
      ∀ p, Up 0 (C * S.et j - S.r j) (χ'.a j p * (θ j).map (S.σ j p) - t j p * χ.a j p)) → R χ U y → R χ' (W.S.op θ U) (V.act t y)
  ren : ∀ {ι κ} (χ : Chart S κ ι) g U y, R χ U y → R χ (W.S.ren g U) (V.renameLocal g y)
  tw : ∀ {ι₀ ι κ} (χ : Chart S κ ι) d (t : S.Mat κ ι₀) (s : ℕ → ℕ → GG Name) x U, Blk χ.e d t → R χ U (V.act t (V.red (W.S.gr d 1 x))) →
    R χ (W.S.gr χ.d (fun j a => s j (χ.d j a)) U) (V.act t (V.red (W.S.gr d (fun j a => s j (d j a)) x)))

structure ModuleSystemFoundation (A : Arith) (b : Base) (F : Fld) where
  dg : Degree A
  K : BoundedHeightWordSystem dg b F
  hK : K.Laws
  kx : KX K
  m : LevelwiseModuleStructure K.L
  r : PrimeReductionLattices m
  w : PrimePowerWindowSystems m
  K₀ : BoundedHeightWordSystem dg b Rat
  hK₀ : K₀.Laws
  w₀ : K₀.Win
  V : ∀ S, LV K K₀ S
  a : ∀ S, (V S).LawsA
  c : ∀ S, (V S).LawsB
  sx : ∀ S, ActionCopyLaws m (V S) (c S)
  cut : ∀ S, Cut (V S) (c S)
  ev : ∀ S, EvaluationRelation m (V S)
abbrev ModuleSystemFoundation.toGlobalLocalConeSystem (g : ModuleSystemFoundation A b F) : GlobalLocalConeSystem A b F := g.K.globalLocalSystemOfLaws g.hK g.r.win
abbrev ModuleSystemFoundation.lk (g : ModuleSystemFoundation A b F) (S : Sight b F) := (g.V S).look (g.a S) (g.c S) g.hK g.r.win g.hK₀ g.w₀
def FoundationStatement : Prop := ∀ (A : Arith) (dg : Degree A) (b : Base) (F : Fld), SmallF b F → ∃ g : ModuleSystemFoundation A b F, g.dg = dg
def AllK (p : ∀ {A : Arith} {dg : Degree A} {b : Base} {F : Fld} (W : BoundedHeightWordSystem dg b F), LevelwiseModuleStructure W.L → Prop) : Prop :=
  ∀ (A : Arith) (dg : Degree A) (b : Base) (F : Fld) (W : BoundedHeightWordSystem dg b F) (m : LevelwiseModuleStructure W.L), W.Laws → p W m
def AllV (p : ∀ {A : Arith} {dg : Degree A} {b : Base} {F : Fld} {W : BoundedHeightWordSystem dg b F} {W₀ : BoundedHeightWordSystem dg b Rat} {S : Sight b F},
    LevelwiseModuleStructure W.L → ∀ V : LV W W₀ S, V.LawsB → Prop) : Prop :=
  AllK fun {_ dg b _} W m => ∀ (W₀ : BoundedHeightWordSystem dg b Rat) S (V : LV W W₀ S) (c : V.LawsB), W₀.Laws → V.LawsA →
    (∀ ι ν (ρ : RenamingFamily ν), c.cp ρ = (GB.cpY V ρ ι).fil) → p m V c
def FirstFoundationStatement : Prop := AllK fun W _ => KX W
def SecondFoundationStatement : Prop := AllK fun _ m => Nonempty (PrimeReductionLattices m)
def ThirdFoundationStatement : Prop := AllK fun _ m => Nonempty (PrimePowerWindowSystems m)
def FourthFoundationStatement : Prop := AllV fun m V c => ActionCopyLaws m V c
def TruncationStatement : Prop := AllV fun _ V c => Nonempty (Cut V c)
def EvStmt : Prop := AllV fun m V _ => Nonempty (EvaluationRelation m V)
theorem foundationStatement_of_component_statements (hL : LevelwiseModuleStatement) (hK : FirstFoundationStatement) (hR : SecondFoundationStatement) (hW : ThirdFoundationStatement) (hS : FourthFoundationStatement) (hC : TruncationStatement) (hE : EvStmt) : FoundationStatement := by
  intro A dg b F s
  obtain ⟨K, h⟩ := kGoal @sysGoal @blkGoal @cutGoal dg b F s
  obtain ⟨K₀, h₀⟩ := kGoal @sysGoal @blkGoal @cutGoal dg b PeriodBoundConeSystems.Rat (smallField_rat b)
  obtain ⟨w₀⟩ := cones_at_primes @sysGoal @cutGoal K₀ h₀
  obtain ⟨m⟩ := hL K.L
  choose V a using cones_at_places K K₀ h h₀
  have c₀ := fun S => (graded_cones_at_places @blkGoal @cutGoal h h₀ (V S) (a S)).some
  let c : ∀ S, (V S).LawsB := fun S =>
    { c₀ S with
      cp := fun ρ => (GB.cpY (V S) ρ _).fil
      copy_lipschitz := fun _ _ _ => LengthPreservingMonotoneMap.lip _
      cp_red := fun _ _ ρ => GB.copy_reduction_comm _ ρ
      copy_family := fun _ _ ρ _ => GB.copy_family _ ρ h₀
      cp_act := fun _ _ _ ρ => GB.copy_tame_action_comm _ ρ }
  exact ⟨⟨dg, K, h, hK _ _ _ _ K m h, m, (hR _ _ _ _ K m h).some, (hW _ _ _ _ K m h).some, K₀, h₀, w₀, V, a, c,
    fun S => hS _ _ _ _ K m h K₀ S _ _ h₀ (a S) fun _ _ _ => rfl, fun S => (hC _ _ _ _ K m h K₀ S _ _ h₀ (a S) fun _ _ _ => rfl).some,
    fun S => (hE _ _ _ _ K m h K₀ S _ (c S) h₀ (a S) fun _ _ _ => rfl).some⟩, rfl⟩

end JetModuleSystems
