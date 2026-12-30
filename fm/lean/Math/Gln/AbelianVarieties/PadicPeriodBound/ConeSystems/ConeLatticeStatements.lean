import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.ConeSystemStatements
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.FamilySystems

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)

structure FieldMatrixRepresentation (F k : Type) [Field F] [Field k] : Type 1 where
  B : Type
  [fin : Fintype B]
  [dec : DecidableEq B]
  [ne : Nonempty B]
  r : k →+* Matrix B B F
attribute [instance] FieldMatrixRepresentation.fin FieldMatrixRepresentation.dec FieldMatrixRepresentation.ne
section
variable {F k ι κ ν B : Type} [Field F] [Field k] [Fintype ι] [Fintype κ] [Fintype ν] [Fintype B] {W : LeveledPartitionPartyModel F}
def FieldMatrixRepresentation.m (ρ : FieldMatrixRepresentation F k) (θ : Matrix κ ι k) : Matrix (κ × ρ.B) (ι × ρ.B) F := fun p q => ρ.r (θ p.1 q.1) p.2 q.2
open Classical in
def FieldMatrixRepresentation.Stb (ρ : FieldMatrixRepresentation F k) (S : W.M.Sub (ι × ρ.B)) : Prop := ∀ α : k, S.map (ρ.m (diagonal fun _ : ι => α)) ≤ S
abbrev rn (g : GG Name) (S : W.M.Sub ι) : W.M.Sub ι := (W.act.hom g).app ι S
open Classical in
def pj (F : Type) [Field F] (E : ι → Prop) : Matrix ι ι F := fun a b => if a = b ∧ E a then 1 else 0
def pc (d : ι → ℕ) (c : ℕ) (S : W.M.Sub ι) : W.M.Sub ι := (S ⊓ PP.Sub.comap (pj F (d · < c)) ⊥).map (pj F (d · = c))
def grS (d : ι → ℕ) (ρ : ι → GG Name) (S : W.M.Sub ι) : W.M.Sub ι := ⨆ a, rn (ρ a) (pc d (d a) S)
def piS (S : ν → W.M.Sub (ι × B)) : W.M.Sub ((ι × ν) × B) :=
  (PP.Sub.pi S).comap (sel F fun x : (ι × B) × ν => ((x.1.1, x.2), x.1.2))
end
open Classical in
abbrev FieldMatrixRepresentation.nf (L : Type) [Field L] [NumberField L] : FieldMatrixRepresentation ℚ L := { B := HeightLimitLattices.B L, r := (Algebra.leftMulMatrix (integralBasis L)).toRingHom }
theorem FieldMatrixRepresentation.nf_m {L ι κ : Type} [Field L] [NumberField L] (θ : Matrix κ ι L) : (FieldMatrixRepresentation.nf L).m θ = ratM θ := by
  ext p q; exact Algebra.leftMulMatrix_eq_repr_mul _ _ _ _

section
variable {F k : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (k j)] (W : ∀ j, LeveledPartitionPartyModel (F j)) (rp : ∀ j, FieldMatrixRepresentation (F j) (k j))
structure StableSubobjectLattices (b : Base) where
  T : ExponentialSizeIndexSets b → ℕ → Type
  [rk : ∀ ι j, RkLat (T ι j)]
  e : ∀ {ι j}, BoundedLatticeHom (T ι j) ((W j).M.Sub (ι.ι j × (rp j).B))
  val_e : ∀ {ι j} (x : T ι j), val x = (card (ι.ι j × (rp j).B) : ℝ)⁻¹ * lg (e x)
  range_e : ∀ ι j, Set.range (e (ι := ι) (j := j)) = {S | (rp j).Stb S}
  mp : ∀ {ι κ : ExponentialSizeIndexSets b} {j}, Matrix (κ.ι j) (ι.ι j) (k j) → T ι j →o T κ j
  e_mp : ∀ {ι κ : ExponentialSizeIndexSets b} {j} (θ : Matrix (κ.ι j) (ι.ι j) (k j)) x, e (mp θ x) = (e x).map ((rp j).m θ)
  rnV : ∀ ι j, GG Name → LengthPreservingMonotoneMap (T ι j) (T ι j)
  e_rn : ∀ {ι j} g x, e ((rnV ι j g).f x) = rn g (e x)
  piV : ∀ (ι ν : ExponentialSizeIndexSets b) j, LengthPreservingMonotoneMap (FamT (weightAux (ν.ι j)) (ν.ι j) (T ι j)) (T (ι.mul ν) j)
  e_pi : ∀ {ι ν j} x, e ((piV ι ν j).f x) = piS fun q => e (x q)
  cpV : ∀ (ι ν : ExponentialSizeIndexSets b) j, (ν.ι j → GG Name) → LengthPreservingMonotoneMap (T ι j) (T (ι.mul ν) j)
  cp_eq : ∀ {ι ν j} ρ x, (cpV ι ν j ρ).f x = (piV ι ν j).f fun q => (rnV ι j (ρ q)).f x
  dsV : ∀ (ι : ExponentialSizeIndexSets b) j, LengthPreservingMonotoneMap (FamT (weightAux (ι.ι j)) (ι.ι j) ((W j).M.Sub Unit)) (T ι j)
  e_directSum : ∀ {ι j} x, e ((dsV ι j).f x) = HarderNarasimhan.directSumSub fun p => x p.1
  grV : ∀ (ι : ExponentialSizeIndexSets b) j, (ι.ι j → ℕ) → (ι.ι j → GG Name) → LengthPreservingMonotoneMap (T ι j) (T ι j)
  e_gr : ∀ {ι j} d ρ x, (∀ a a', d a = d a' → ρ a = ρ a') →
    e ((grV ι j d ρ).f x) = grS (fun p => d p.1) (fun p => ρ p.1) (e x)
  N : ExponentialSizeIndexSets b → Type
  [rkN : ∀ ι, RkLat (N ι)]
  U : ∀ ι, RkLat.IsUltra b.U (T ι) (N ι)
  opV : ∀ {ι κ} (θ : Mat k κ ι), IsQuasiIsomorphism₂ θ → LengthPreservingMonotoneMap (N ι) (N κ)
  op_cls : ∀ {ι κ} (θ : Mat k κ ι) h x, (opV θ h).f ((U ι).cls x) = (U κ).cls fun j => mp (θ j) (x j)
  G : Chain → ExponentialSizeIndexSets b → Type
  [rkG : ∀ c ι, RkLat (G c ι)]
  g : ∀ c ι, LengthPreservingMonotoneMap (N ι) (G c ι)
  tendsto_pair_law : ∀ c ι x y, Tendsto (fun j => PeriodBoundGradedLattices.jt (fun i => (dsV ι j).f fun _ => PeriodBoundGradedLattices.chn ((W j).F (c.x j)) (c.n j) i) (2 * c.n j)
    (x j) (y j)) b.U (𝓝 (val ((g c ι).f ((U ι).cls x) ⊔ (g c ι).f ((U ι).cls y))))
  tendsto_gradedDistance : ∀ c ι x y, Fil.UniformlySquareIntegrable b.U x → Fil.UniformlySquareIntegrable b.U y → Tendsto (fun j => PeriodBoundGradedLattices.dG (fun i => (dsV ι j).f fun _ =>
    PeriodBoundGradedLattices.chn ((W j).F (c.x j)) (c.n j) i) (2 * c.n j) (x j) (y j)) b.U (𝓝 (dist ((g c ι).fil ((U ι).lim x)) ((g c ι).fil ((U ι).lim y))))
attribute [instance] StableSubobjectLattices.rk StableSubobjectLattices.rkN StableSubobjectLattices.rkG
namespace StableSubobjectLattices
variable {W rp} {b : Base} (L : StableSubobjectLattices W rp b)
abbrev X (ι : ExponentialSizeIndexSets b) := Fil (L.N ι)
open Classical in
def op {ι κ : ExponentialSizeIndexSets b} (θ : Mat k κ ι) (x : L.X ι) : L.X κ := if h : IsQuasiIsomorphism₂ θ then (L.opV θ h).fil x else 0
def renameGlobal {ι : ExponentialSizeIndexSets b} (g : ℕ → GG Name) : L.X ι → L.X ι := (um (L.U ι) (L.U ι) fun j => L.rnV ι j (g j)).fil
def cp {ι ν : ExponentialSizeIndexSets b} (ρ : RenamingFamily ν) : L.X ι → L.X (ι.mul ν) := (um (L.U ι) (L.U _) fun j => L.cpV ι ν j (ρ j)).fil
def par {ι : ExponentialSizeIndexSets b} (z : ∀ j, ι.ι j → (W j).M.F) : L.X ι := (L.U ι).lim fun j => (L.dsV ι j).fil (FamT.toFil _ (z j))
def gr {ι : ExponentialSizeIndexSets b} (d : ∀ j, ι.ι j → ℕ) (ρ : RenamingFamily ι) : L.X ι → L.X ι := (um (L.U ι) (L.U ι) fun j => L.grV ι j (d j) (ρ j)).fil
abbrev ChainGrading (c : Chain) (ι : ExponentialSizeIndexSets b) : Sho (L.X ι) :=
  { Y := Fil (L.G c ι), f := (L.g c ι).fil, lip := LengthPreservingMonotoneMap.lip _, nrm := fun x => (Fil.inner_le_mapVal _ _ _ x x).2, smul := LengthPreservingMonotoneMap.smul _ }
structure Laws : Prop where
  partition_uniformIntegrable : ∀ {ι} z, Tight W (ι := ι) z → Fil.UniformlySquareIntegrable b.U fun j => (L.dsV ι j).fil (FamT.toFil _ (z j))
  op_iso : ∀ {ι κ} (θ : Mat k κ ι), IsQuasiIsomorphism₂ θ → Iso (L.op θ)
  op_one : ∀ {ι} (x : L.X ι), L.op (fun _ => 1) x = x
  op_mul : ∀ {ι κ μ} (θ' : Mat k μ κ) (θ : Mat k κ ι), IsQuasiIsomorphism₂ θ' → IsQuasiIsomorphism₂ θ → ∀ x, L.op (fun j => θ' j * θ j) x = L.op θ' (L.op θ x)
  op_nr : ∀ {ι κ} (θ θ' : Mat k κ ι), IsQuasiIsomorphism₂ θ → IsNearMatrix θ θ' → L.op θ' = L.op θ
  op_smul : ∀ {ι κ} (c : ∀ j, k j) (θ : Mat k κ ι), IsQuasiIsomorphism₂ θ → (∀ᶠ j in (b.U : Filter ℕ), c j ≠ 0) → L.op (fun j => c j • θ j) = L.op θ
  rename_iso : ∀ {ι} g, Iso (L.renameGlobal (ι := ι) g)
  rename_one₂ : ∀ {ι} g, (∀ᶠ j in (b.U : Filter ℕ), g j = 1) → ∀ x : L.X ι, L.renameGlobal g x = x
  ren_mul : ∀ {ι} g g' (x : L.X ι), L.renameGlobal (g * g') x = L.renameGlobal g (L.renameGlobal g' x)
  rename_operator_comm : ∀ {ι κ} g (θ : Mat k κ ι), IsQuasiIsomorphism₂ θ → ∀ x, L.renameGlobal g (L.op θ x) = L.op θ (L.renameGlobal g x)
  cp_iso : ∀ {ι ν} (ρ : RenamingFamily ν), Iso (L.cp (ι := ι) ρ)
  rename_copies_rename₂ : ∀ {ι ν} (ρ : RenamingFamily ν) g g' (x : L.X ι), L.renameGlobal g (L.cp ρ (L.renameGlobal g' x)) = L.cp (fun j q => g j * ρ j q * g' j) x
  copies_operator_compat : ∀ {ι κ ν ν'} (ρ : RenamingFamily ν) (ρ' : RenamingFamily ν') (θ : Mat k κ ι) (c : Mat k ν' ν), IsQuasiIsomorphism₂ θ → IsQuasiIsomorphism₂ c →
    (∀ᶠ j in (b.U : Filter ℕ), ∀ q' q, c j q' q ≠ 0 → ρ' j q' = ρ j q) →
    ∀ x, L.op (ι := ι.mul ν) (κ := κ.mul ν') (fun j => θ j ⊗ₖ c j) (L.cp ρ x) = L.cp ρ' (L.op θ x)
  cp_cp : ∀ {ι ν ν'} (ρ : RenamingFamily ν) (ρ' : RenamingFamily ν') (x : L.X ι),
    L.op (ι := (ι.mul ν).mul ν') (κ := ι.mul (ν.mul ν')) (fun _ => mx _ fun a => (a.1.1, a.1.2, a.2)) (L.cp ρ' (L.cp ρ x)) =
      L.cp (ν := ν.mul ν') (fun j q => ρ' j q.2 * ρ j q.1) x
  cp_le : ∀ {ι ν} (ρ ρ' : RenamingFamily ν) (x x' : L.X ι) c,
    (∀ q : ∀ j, ν.ι j, dist (L.renameGlobal (fun j => ρ j (q j)) x) (L.renameGlobal (fun j => ρ' j (q j)) x') ≤ c) → dist (L.cp ρ x) (L.cp ρ' x') ≤ c
  par_dist : ∀ {ι} z z', Tight W (ι := ι) z → Tight W z' →
    Tendsto (fun j => (∑ a, dist (z j a) (z' j a) ^ 2) / card (ι.ι j)) b.U (𝓝 (dist (L.par z) (L.par z') ^ 2))
  par_box : ∀ {ι} z z', Tight W (ι := ι) z → Tight W z' → L.par (fun j a => z j a ⊞₂ z' j a) = L.par z ⊞₂ L.par z'
  par_smul : ∀ {ι} (c : ℝ≥0) z, Tight W (ι := ι) z → L.par (fun j a => c • z j a) = c • L.par z
  partition_rename : ∀ {ι} g z, Tight W (ι := ι) z → L.renameGlobal g (L.par z) = L.par fun j a => (W j).mv (g j) (z j a)
  partition_copy : ∀ {ι ν} (ρ : RenamingFamily ν) z, Tight W (ι := ι) z → L.cp ρ (L.par z) = L.par (ι := ι.mul ν) fun j a => (W j).mv (ρ j a.2) (z j a.1)
  par_op : ∀ {ι κ} (θ : Mat k κ ι) z z', IsQuasiIsomorphism₂ θ → Tight W z → Tight W z' →
    (∀ᶠ j in (b.U : Filter ℕ), ∀ a' a, θ j a' a ≠ 0 → z' j a' = z j a) → L.op θ (L.par z) = L.par z'
  par_near : ∀ {ι} (t t' : Mat (fun _ => ℤ) ι ι) z z' x, Tight W z → Tight W z' →
    (∀ᶠ j in (b.U : Filter ℕ), IsUnit (intCastMatrix₂ (k j) (t j)) ∧ IsUnit (intCastMatrix₂ (k j) (t' j))) →
    (∀ ε > 0, ∀ᶠ j in (b.U : Filter ℕ), ∀ c : ℝ,
      ValLat.d1 ((HarderNarasimhan.directSumSub fun a => (z j a).step c).comap (intCastMatrix₂ (F j) (t j)) : (W j).M.Sub (ι.ι j))
        ((HarderNarasimhan.directSumSub fun a => (z' j a).step c).comap (intCastMatrix₂ (F j) (t' j))) ≤ ε * card (ι.ι j)) →
    L.op (fun j => intCastMatrix₂ (k j) (t j)) x = L.par z → L.op (fun j => intCastMatrix₂ (k j) (t' j)) x = L.par z'
  gr_lip : ∀ {ι} d (ρ : RenamingFamily ι), Fib d ρ → LipschitzWith 1 (L.gr d ρ) ∧ ∀ x, nrm (L.gr d ρ x) = nrm x
  grading_rename_compat : ∀ {ι} d (ρ : RenamingFamily ι) g g' x, Fib d ρ → L.renameGlobal g (L.gr d ρ (L.renameGlobal g' x)) = L.gr d (fun j a => g j * ρ j a * g' j) x
  gr_congr : ∀ {ι} d d' (ρ ρ' : RenamingFamily ι), (∀ᶠ j in (b.U : Filter ℕ), d j = d' j ∧ ρ j = ρ' j) → Fib d ρ → Fib d' ρ' → L.gr d ρ = L.gr d' ρ'
  gr_op : ∀ {ι κ} d d' (ρ : RenamingFamily ι) (ρ' : RenamingFamily κ) (θ θ₀ : Mat k κ ι), Fib d ρ → Fib d' ρ' → IsQuasiIsomorphism₂ θ → IsQuasiIsomorphism₂ θ₀ →
    (∀ᶠ j in (b.U : Filter ℕ), Tri (d' j) (d j) (θ j) (θ₀ j) ∧ ∀ a' a, θ₀ j a' a ≠ 0 → ρ' j a' = ρ j a) →
    ∀ x, L.gr d' ρ' (L.op θ x) = L.op θ₀ (L.gr d ρ x)
  gr_gr : ∀ {ι} d d' (ρ ρ' : RenamingFamily ι), Fib d ρ → Fib d' ρ' → (∀ j a a', d j a = d j a' → d' j a = d' j a') →
    ∀ x, L.gr d' ρ' (L.gr d ρ x) = L.gr d (ρ' * ρ) x
  grading_copies_compat : ∀ {ι ν} d (d' : ∀ j, (ι.mul ν).ι j → ℕ) (ρ : RenamingFamily ι) (ρ' : RenamingFamily (ι.mul ν)) (s s' : RenamingFamily ν), Fib d ρ → Fib d' ρ' →
    (∀ j q a a', d' j (a, q) ≤ d' j (a', q) ↔ d j a ≤ d j a') → (∀ j a q, ρ' j (a, q) * s j q = s' j q * ρ j a) →
    ∀ x, L.gr d' ρ' (L.cp s x) = L.cp s' (L.gr d ρ x)
  gr_zero : ∀ {ι} (x : L.X ι), L.gr 0 1 x = x
  gr_par : ∀ {ι} d (ρ : RenamingFamily ι) z, Fib d ρ → Tight W z → L.gr d ρ (L.par z) = L.par fun j a => (W j).mv (ρ j a) (z j a)
  Graded_rename₃ : ∀ c ι g, (∀ᶠ j in (b.U : Filter ℕ), (W j).mv (g j) ((W j).F (c.x j)) = (W j).F (c.x j)) →
    ∀ x y, dist ((L.ChainGrading c ι).f (L.renameGlobal g x)) ((L.ChainGrading c ι).f (L.renameGlobal g y)) = dist ((L.ChainGrading c ι).f x) ((L.ChainGrading c ι).f y)
  Gr_par : ∀ c ι (z z' : ∀ j, (W j).M.F), Tight W (ι := ι) (fun j _ => z j) → Tight W (ι := ι) (fun j _ => z' j) →
    Tendsto (fun j => PeriodBoundGradedLattices.dG (PeriodBoundGradedLattices.chn ((W j).F (c.x j)) (c.n j)) (2 * c.n j) (z j) (z' j)) b.U
      (𝓝 (dist ((L.ChainGrading c ι).f (L.par fun j _ => z j)) ((L.ChainGrading c ι).f (L.par fun j _ => z' j))))
abbrev sys (h : L.Laws) : Sys W b k where
  X := L.X
  op := L.op
  ren := L.renameGlobal
  cp := L.cp
  par := L.par
  gr := L.gr
  Gr := L.ChainGrading
  op_iso := h.op_iso
  op_one := h.op_one
  op_mul := h.op_mul
  op_nr := h.op_nr
  op_smul := h.op_smul
  rename_iso := h.rename_iso
  rename_one₂ := h.rename_one₂
  ren_mul := h.ren_mul
  rename_operator_comm := h.rename_operator_comm
  cp_iso := h.cp_iso
  rename_copies_rename₂ := h.rename_copies_rename₂
  copies_operator_compat := h.copies_operator_compat
  cp_cp := h.cp_cp
  cp_le := h.cp_le
  par_dist := h.par_dist
  par_box := h.par_box
  par_smul := h.par_smul
  partition_rename := h.partition_rename
  partition_copy := h.partition_copy
  par_op := h.par_op
  par_near := h.par_near
  gr_lip := h.gr_lip
  grading_rename_compat := h.grading_rename_compat
  gr_congr := h.gr_congr
  gr_op := h.gr_op
  gr_gr := h.gr_gr
  grading_copies_compat := h.grading_copies_compat
  gr_zero := h.gr_zero
  gr_par := h.gr_par
  Graded_rename₃ := h.Graded_rename₃
  Gr_par := h.Gr_par
end StableSubobjectLattices
end
def SysGoal : Prop := ∀ {F k : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (k j)] (W : ∀ j, LeveledPartitionPartyModel (F j)) (rp : ∀ j, FieldMatrixRepresentation (F j) (k j))
  (b : Base), ∃ L : StableSubobjectLattices W rp b, L.Laws

variable {A : Arith} {b : Base} {F : Fld}
structure BoundedHeightWordSystem (dg : Degree A) (b : Base) (F : Fld) where
  small : SmallF b F
  L : StableSubobjectLattices (fun _ => A.toLeveledPartitionPartyModel) (fun j => FieldMatrixRepresentation.nf (F.L j)) b
  h : L.Laws
  dense : ∀ ι j, ValLat.cl {x : L.T ι j | A.Word (L.e x)} = Set.univ
  g : (ℕ → ℝ) → ∀ ι, Grad b.U (L.T ι)
  low : ∀ H ι C j x, x ∈ (g H ι).Low C j ↔ A.Word (L.e x) ∧
    HeightForForm dg (L.e x) (EmbeddingNormSqForm (F.L j) (ι.ι j)) ≤ C * (max (H j) (b.H₀ j ^ 2) * card (ι.ι j × B (F.L j)))
namespace BoundedHeightWordSystem
variable {dg : Degree A} (W : BoundedHeightWordSystem dg b F)
abbrev S := W.L.sys W.h
abbrev K (H : ℕ → ℝ) (ι : ExponentialSizeIndexSets b) : Set (W.L.X ι) := St ((W.g H ι).K (W.L.U ι))
def Lw (H : ℕ → ℝ) {ι κ : ExponentialSizeIndexSets b} {P : ℕ → Type} (f : ∀ j, P j → W.L.T ι j → W.L.T κ j) : Prop :=
  ∀ C, ∃ C', ∀ᶠ j in (b.U : Filter ℕ), ∀ p, ∀ x ∈ (W.g H ι).Low C j, f j p x ∈ (W.g H κ).Low C' j
structure Laws : Prop where
  low_rename : ∀ H ι, W.Lw H fun j g => (W.L.rnV ι j g).f
  low_copy₂ : ∀ H ι ν, W.Lw H fun j ρ => (W.L.cpV ι ν j ρ).f
  low_fibre₂ : ∀ H ι d (ρ : RenamingFamily ι), Fib d ρ → W.Lw H fun j (_ : Unit) => (W.L.grV ι j (d j) (ρ j)).f
  low_map₂ : ∀ H ι κ (θ : Mat (fun j => 𝓞 (F.L j)) κ ι) (C : ℝ), Bud b H → IsQuasiIsomorphism₂ (k := F.L) (fun j => up (θ j)) →
    (∀ᶠ j in (b.U : Filter ℕ), HasEntriesOfHouseLe (C * H j) (θ j)) → W.Lw H fun j (_ : Unit) => W.L.mp (up (θ j))
  low_directSum₂ : ∀ H ι, ∃ C, ∀ᶠ j in (b.U : Filter ℕ), ∀ x, (∀ a, x a ∈ A.steps) → (W.L.dsV ι j).f x ∈ (W.g H ι).Low C j
  mono : ∀ H H' ι (C : ℝ), Bud b H → Bud b H' → (∀ᶠ j in (b.U : Filter ℕ), H j ≤ C * H' j) → W.K H ι ⊆ W.K H' ι
  par_mem : ∀ H ι z, Bud b H → Par b z → W.S.par z ∈ W.K H ι
  rename_mem₂ : ∀ H ι g, ∀ x ∈ W.K H ι, W.S.ren g x ∈ W.K H ι
  cp_mem : ∀ H ι ν (ρ : RenamingFamily ν), Bud b H → ∀ x ∈ W.K H ι, W.S.cp ρ x ∈ W.K H (ι.mul ν)
  gr_mem : ∀ H ι d (ρ : RenamingFamily ι), Bud b H → Fib d ρ → ∀ x ∈ W.K H ι, W.S.gr d ρ x ∈ W.K H ι
  int_mem : ∀ H ι κ (θ : Mat (fun j => 𝓞 (F.L j)) κ ι) (C : ℝ), Bud b H → IsQuasiIsomorphism₂ (k := F.L) (fun j => up (θ j)) →
    (∀ᶠ j in (b.U : Filter ℕ), HasEntriesOfHouseLe (C * H j) (θ j)) → ∀ x, W.S.op (fun j => up (θ j)) x ∈ W.K H κ ↔ x ∈ W.K H ι
  op_mem : ∀ H ι κ (c : IntegralTripleSystem F κ ι) θ, Bud b H → c.HasBoundedTripleSizeCost H → c.Sol (fun _ => algebraMap _ _) θ → IsQuasiIsomorphism₂ θ → ∀ x ∈ W.K H ι, W.S.op θ x ∈ W.K H κ
structure Win where
  Z : ∀ v : PeriodBoundConeSystems.Win F, Sys (fun j => A.res (v j).p) b fun j => (v j).k
  red : ∀ v {ι}, W.S.X ι → (Z v).X ι
  red_lip : ∀ v ι, LipschitzWith 1 (red v (ι := ι)) ∧ (∀ x : W.S.X ι, nrm (red v x) = nrm x) ∧
    ∀ (c : ℝ≥0) (x : W.S.X ι), red v (c • x) = c • red v x
  reduce_rename₂ : ∀ v ι g (x : W.S.X ι), red v (W.S.ren g x) = (Z v).ren g (red v x)
  red_cp : ∀ v ι ν (ρ : RenamingFamily ν) (x : W.S.X ι), red v (W.S.cp ρ x) = (Z v).cp ρ (red v x)
  red_par : ∀ v ι z, Tight (fun _ => A.toLeveledPartitionPartyModel) (ι := ι) z → red v (W.S.par z) = (Z v).par fun j a => A.reduceFiltration (v j).p (z j a)
  red_int : ∀ v ι κ (θ : Mat (fun j => 𝓞 (F.L j)) κ ι), IsQuasiIsomorphism₂ (k := fun j => (v j).k) (fun j => (θ j).map (v j).ρ) →
    ∀ x, red v (W.S.op (fun j => up (θ j)) x) = (Z v).op (fun j => (θ j).map (v j).ρ) (red v x)
  red_iso : ∀ H ι, Bud b H → ∀ x ∈ W.K H ι, ∀ y ∈ W.K H ι, ∀ᶠ v in Most b F H, dist (red v x) (red v y) = dist x y
  red_gr : ∀ H ι d (ρ : RenamingFamily ι), Bud b H → Fib d ρ → ∀ x ∈ W.K H ι, ∀ᶠ v in Most b F H, red v (W.S.gr d ρ x) = (Z v).gr d ρ (red v x)
  red_Gr : ∀ H ι (c : Chain), Bud b H → (∀ j, c.n j * b.H₀ j ≤ H j) → ∀ x ∈ W.K H ι, ∀ y ∈ W.K H ι, ∀ᶠ v in Most b F H,
    dist (((Z v).Gr c ι).f (red v x)) (((Z v).Gr c ι).f (red v y)) = dist ((W.S.Gr c ι).f x) ((W.S.Gr c ι).f y)
abbrev globalLocalSystemOfLaws (h : W.Laws) (w : W.Win) : GlobalLocalConeSystem A b F where
  S := W.S
  K := W.K
  closed _ _ := St_closed
  cn _ _ _ := Grad.cn _ _
  mono := h.mono
  par_mem := h.par_mem
  rename_mem₂ := h.rename_mem₂
  cp_mem := h.cp_mem
  gr_mem := h.gr_mem
  int_mem := h.int_mem
  op_mem := h.op_mem
  Z := w.Z
  red := w.red
  red_lip := w.red_lip
  reduce_rename₂ := w.reduce_rename₂
  red_cp := w.red_cp
  red_par := w.red_par
  red_int := w.red_int
  red_iso := w.red_iso
  red_gr := w.red_gr
  red_Gr := w.red_Gr
end BoundedHeightWordSystem
def BlkGoal : Prop := ∀ {A : Arith} (dg : Degree A), ∃ C : ℝ, 0 ≤ C ∧
  (∀ {ι ν : Type} [Fintype ι] [Fintype ν] (S : ν → A.M.Sub ι) (Q : Form ι) (Q' : Form (ι × ν)), (∀ q, A.Word (S q)) → Q.PosDef →
    (∀ x, Q' x = ∑ q, Q fun i => x (i, q)) → |HeightForForm dg (PP.Sub.pi S : A.M.Sub (ι × ν)) Q' - ∑ q, HeightForForm dg (S q) Q| ≤ C * mu (card (ι × ν))) ∧
  ∀ {ι : Type} [Fintype ι] (d : ι → ℕ) (ρ : ι → GG Name) (S : A.M.Sub ι) (Q : Form ι), A.Word S → Q.PosDef →
    (∀ a a', d a = d a' → ρ a = ρ a') → (∀ c x, Q x = Q (PeriodBoundGradedLattices.Gr.pv (d · = c) x) + Q (PeriodBoundGradedLattices.Gr.pv (d · ≠ c) x)) →
    |HeightForForm dg (grS (W := A.toLeveledPartitionPartyModel) d ρ S) Q - HeightForForm dg (grS (W := A.toLeveledPartitionPartyModel) d 1 S) Q| ≤ C * mu (card ι)
def CutGoal : Prop := ∀ {A : Arith} {ι : Type} [Fintype ι] (d : ι → ℕ), ∃ d' : ι → ℕ, (∀ a, d' a < card ι) ∧
  (∀ a a', d' a ≤ d' a' ↔ d a ≤ d a') ∧ ∀ (X : Type) [Fintype X] (S : A.M.Sub (ι × X)),
    grS (W := A.toLeveledPartitionPartyModel) (fun p => d p.1) 1 S = PeriodBoundGradedLattices.Gr.cuts (PeriodBoundGradedLattices.Gr.ev d' X) (Nat.log 2 (card ι) + 1) S
def KGoal : Prop := ∀ {A : Arith} (dg : Degree A) (b : Base) (F : Fld), SmallF b F → ∃ W : BoundedHeightWordSystem dg b F, W.Laws
def WinGoal : Prop := ∀ {A : Arith} {dg : Degree A} {b : Base} {F : Fld} (W : BoundedHeightWordSystem dg b F), W.Laws → Nonempty W.Win

instance Sight.neG (S : Sight b F) (j) : Nonempty (S.P j) := card_pos_iff.1 (by
  have := S.all j; have := Module.finrank_pos (R := ℚ) (M := F.L j); omega)
def Sight.Fit (S : Sight b F) : Prop := ∀ ι : ExponentialSizeIndexSets b,
  Tendsto (fun j => (S.et j + Real.log (2 * card (ι.ι j × S.P j × Bool) + 2)) / S.r j) b.U (𝓝 0)
theorem Sight.one_le_placeWeight (S : Sight b F) (j) : 1 ≤ S.et j := (one_le_pow₀ (b.ge j)).trans (S.bud j)
abbrev Sight.sc {S : Sight b F} (h : S.Fit) (ι : ExponentialSizeIndexSets b) : Scale :=
  { U := b.U, le := b.le, r := S.r, et := S.et, w := fun j => card (ι.ι j × S.P j × Bool), r_ge := fun j => (S.one_le_placeWeight j).trans (S.le j)
    et_ge := S.one_le_placeWeight, w_ge := fun _ => Nat.one_le_cast.2 card_pos, small := h ι }
abbrev Sight.amb {S : Sight b F} (h : S.Fit) (ι : ExponentialSizeIndexSets b) : (Sight.sc h ι).Amb :=
  { k := fun j => ι.ι j × S.P j × Bool, bdd := ⟨1, .of_forall fun _ => (one_mul _).ge⟩ }
def un0 {ι : Type} [Fintype ι] (S : A.M.Sub (ι × B ℚ)) : A.M.Sub ι := S.map (mx ℚ Prod.fst)
open Sight in
structure LV {dg : Degree A} (W : BoundedHeightWordSystem dg b F) (W₀ : BoundedHeightWordSystem dg b Rat) (S : Sight b F) where
  fit : S.Fit
  Λ : ∀ ι, Lim dg (amb fit ι)
  rd : ∀ ι, LengthPreservingMonotoneMap (W.L.N ι) (Λ ι).W
  reduction_class₂ : ∀ ι (x : ∀ j, W.L.T ι j), (∀ᶠ j in (b.U : Filter ℕ), A.Word (W.L.e (x j))) →
    Scale.Adm (k := amb fit ι) (fun j => redL (S.σ j) (W.L.e (x j))) ∧
    (rd ι).f ((W.L.U ι).cls x) = (Λ ι).cls fun j => redL (S.σ j) (W.L.e (x j))
  NF : ExponentialSizeIndexSets b → Type
  [rkF : ∀ ι, RkLat (NF ι)]
  UF : ∀ ι, RkLat.IsUltra b.U (MeanLengthFamily S.P (W₀.L.T ι)) (NF ι)
  fr : ∀ ι, LengthPreservingMonotoneMap (NF ι) (Λ ι).W
  fr_cls : ∀ ι (x : ∀ j, MeanLengthFamily S.P (W₀.L.T ι) j), (∀ᶠ j in (b.U : Filter ℕ), ∀ p, A.Word (W₀.L.e (x j p))) →
    Scale.Adm (k := amb fit ι) (fun j => Obj.plain (fam fun p => un0 (W₀.L.e (x j p)))) ∧
    (fr ι).f ((UF ι).cls x) = (Λ ι).cls fun j => Obj.plain (fam fun p => un0 (W₀.L.e (x j p)))
  φ : ∀ ι, FamSys (∀ j, S.P j) (W₀.K S.et ι) (Fil (Λ ι).W)
  in_iff : ∀ ι y, (φ ι).In y ↔ (∃ x, Rep (W₀.L.U ι) x y) ∧ (∀ p, y p ∈ W₀.K S.et ι) ∧
    famL (W₀.L.U ι) (UF ι) y ∈ St (((W₀.g S.et ι).fam S.P).K (UF ι))
  fam_eq : ∀ ι y, (φ ι).fam y = (fr ι).fil (famL (W₀.L.U ι) (UF ι) y)
  ac : ∀ {ι κ} (t : S.Mat κ ι), Tame t → LengthPreservingMonotoneMap (Λ ι).W (Λ κ).W
  ac_ex : ∀ {ι κ} (t : S.Mat κ ι), Tame t → ∃ t', Bd t' ∧ Off t t'
  ac_cls : ∀ {ι κ} (t t' : S.Mat κ ι) h, Bd t' → Off t t' → ∀ X, Scale.Adm (k := amb fit ι) X →
    Scale.Adm (k := amb fit κ) (fun j => (X j).map (realMatrixOfComplexFamily (t' j))) ∧
    (ac t h).f ((Λ ι).cls X) = (Λ κ).cls fun j => (X j).map (realMatrixOfComplexFamily (t' j))
  rv : ∀ ι, (ℕ → GG Name) → LengthPreservingMonotoneMap (Λ ι).W (Λ ι).W
  renameMap_class : ∀ ι g X, Scale.Adm (k := amb fit ι) X → (rv ι g).f ((Λ ι).cls X) = (Λ ι).cls fun j => (X j).ren (g j)
attribute [instance] LV.rkF
namespace LV
open Sight
variable {dg : Degree A} {W : BoundedHeightWordSystem dg b F} {W₀ : BoundedHeightWordSystem dg b Rat} {S : Sight b F} (V : LV W W₀ S)
abbrev Y (ι : ExponentialSizeIndexSets b) := Fil (V.Λ ι).W
def red {ι : ExponentialSizeIndexSets b} : W.L.X ι → V.Y ι := (V.rd ι).fil
open Classical in
def act {ι κ : ExponentialSizeIndexSets b} (t : S.Mat κ ι) (y : V.Y ι) : V.Y κ := if h : Tame t then (V.ac t h).fil y else 0
def renameLocal {ι : ExponentialSizeIndexSets b} (g : ℕ → GG Name) : V.Y ι → V.Y ι := (V.rv ι g).fil
structure LawsA : Prop where
  red_lip : ∀ ι, LipschitzWith 1 (V.red (ι := ι)) ∧ ∀ x : W.S.X ι, nrm (V.red x) = nrm x
  red_iso : ∀ ι, IsoOn (W.K S.et ι) V.red
  act_iso : ∀ {ι κ} (t : S.Mat κ ι), Tame t → Iso (V.act t)
  act_mul : ∀ {ι κ μ} (t' : S.Mat μ κ) (t : S.Mat κ ι), Tame t' → Tame t → ∀ y, V.act (fun j p => t' j p * t j p) y = V.act t' (V.act t y)
  act_off : ∀ {ι κ} (t t' : S.Mat κ ι), Tame t → Off t t' → V.act t' = V.act t
  act_red : ∀ {ι κ} (θ : PeriodBoundConeSystems.Mat F.L κ ι), Tame (S := S) (fun j p => (θ j).map (S.σ j p)) →
    ∀ x, V.act (fun j p => (θ j).map (S.σ j p)) (V.red x) = V.red (W.S.op θ x)
  red_par : ∀ ι z, Par b z → V.red (W.S.par (ι := ι) z) = (V.φ ι).fam fun _ => W₀.S.par z
  in_par : ∀ ι (z : ∀ j, S.P j × ι.ι j → A.M.F), Par b z → (V.φ ι).In fun p => W₀.S.par fun j a => z j (p j, a)
  mem_rename₃ : ∀ ι (g : ∀ j, S.P j → GG Name) y, (V.φ ι).In y → (V.φ ι).In fun p => W₀.S.ren (fun j => g j (p j)) (y p)
  rename_iso : ∀ ι g, Iso (V.renameLocal (ι := ι) g)
  rename_reduction_comm : ∀ ι g (x : W.S.X ι), V.renameLocal g (V.red x) = V.red (W.S.ren g x)
  rename_family : ∀ ι g y, (V.φ ι).In y → V.renameLocal g ((V.φ ι).fam y) = (V.φ ι).fam fun p => W₀.S.ren g (y p)
  act_fam : ∀ ι κ (t : PeriodBoundConeSystems.Mat (fun _ => ℤ) κ ι) y, Tame (S := S) (fun j _ => intCastMatrix₂ ℂ (t j)) → Bd (S := S) (fun j _ => intCastMatrix₂ ℂ (t j)) →
    (V.φ ι).In y → (V.φ κ).In (fun p => W₀.S.op (fun j => intCastMatrix₂ ℚ (t j)) (y p)) ∧
      V.act (fun j _ => intCastMatrix₂ ℂ (t j)) ((V.φ ι).fam y) = (V.φ κ).fam fun p => W₀.S.op (fun j => intCastMatrix₂ ℚ (t j)) (y p)
  band : ∀ ι κ (t : S.Mat κ ι) (z : ℕ → A.M.F) Wd (ρ : ∀ j, S.P j → ι.ι j → GG Name) (ρ' : ∀ j, S.P j → κ.ι j → GG Name),
    Tame t → Par b (P := fun _ => Unit) (fun j _ => z j) → WordsMoveStepsByLittleO b z Wd →
    (∀ᶠ j in (b.U : Filter ℕ), ∀ p a' a, t j p a' a ≠ 0 → (ρ' j p a')⁻¹ * ρ j p a ∈ Wd j) →
    V.act t ((V.φ ι).fam fun p => W₀.S.par fun j a => A.mv (ρ j (p j) a) (z j)) =
      (V.φ κ).fam fun p => W₀.S.par fun j a => A.mv (ρ' j (p j) a) (z j)
structure LawsB where
  cp : ∀ {ι ν}, RenamingFamily ν → V.Y ι → V.Y (ι.mul ν)
  copy_lipschitz : ∀ ι ν (ρ : RenamingFamily ν), LipschitzWith 1 (cp (ι := ι) ρ)
  cp_red : ∀ ι ν (ρ : RenamingFamily ν) (x : W.S.X ι), cp ρ (V.red x) = V.red (W.S.cp ρ x)
  copy_family : ∀ ι ν (ρ : RenamingFamily ν) y, (V.φ ι).In y → (V.φ _).In (fun p => W₀.S.cp ρ (y p)) ∧ cp ρ ((V.φ ι).fam y) = (V.φ _).fam fun p => W₀.S.cp ρ (y p)
  cp_act : ∀ ι κ ν (ρ : RenamingFamily ν) (t : S.Mat κ ι), Tame t → ∀ y, cp ρ (V.act t y) =
    V.act (ι := ι.mul ν) (κ := κ.mul ν) (fun j p => t j p ⊗ₖ (1 : Matrix (ν.ι j) (ν.ι j) ℂ)) (cp ρ y)
  grade : ∀ ι d (t t₀ : S.Mat ι ι) y, Tame t → Tame t₀ → Bd t → (∀ᶠ j in (b.U : Filter ℕ), ∀ p, Tri (d j) (d j) (t j p) (t₀ j p)) →
    (V.φ ι).In y → (∀ p, W₀.S.gr d 1 (y p) = y p) → ∀ x ∈ W.K S.et ι,
    dist (V.act t₀ (V.red (W.S.gr d 1 x))) ((V.φ ι).fam y) ≤ dist (V.act t (V.red x)) ((V.φ ι).fam y)
  twist : ∀ ι d (ρ : RenamingFamily ι) y, Fib d ρ → (V.φ ι).In y → (V.φ ι).In (fun p => W₀.S.gr d ρ (y p)) ∧ ∀ x,
    dist (V.red (W.S.gr d ρ x)) ((V.φ ι).fam fun p => W₀.S.gr d ρ (y p)) =
      dist (V.red (W.S.gr d 1 x)) ((V.φ ι).fam fun p => W₀.S.gr d 1 (y p))
  Gr_eq : ∀ ι (c : Chain) (z : ∀ j, S.P j → A.M.F) (z' : ℕ → A.M.F), Par b z → Par b (P := fun _ => Unit) (fun j _ => z' j) →
    (∀ j, (c.n j + b.H₀ j) * (b.H₀ j + Real.log (S.r j)) ≤ S.et j) → ∀ x ∈ W.K S.et ι,
    V.red x = (V.φ ι).fam (fun p => W₀.S.par fun j _ => z j (p j)) →
    (∀ p : ∀ j, S.P j, (W₀.S.Gr c ι).f (W₀.S.par fun j _ => z j (p j)) = (W₀.S.Gr c ι).f (W₀.S.par fun j _ => z' j)) →
    (W.S.Gr c ι).f x = (W.S.Gr c ι).f (W.S.par fun j _ => z' j)
def look (a : V.LawsA) (c : V.LawsB) (h w h₀ w₀) : Look (W.globalLocalSystemOfLaws h w) (W₀.globalLocalSystemOfLaws h₀ w₀) S where
  Y := V.Y
  red := V.red
  act := V.act
  φ := V.φ
  ren := V.renameLocal
  red_lip := a.red_lip
  red_iso := a.red_iso
  act_iso := a.act_iso
  act_mul := a.act_mul
  act_off := a.act_off
  act_red := a.act_red
  red_par := a.red_par
  in_par := a.in_par
  mem_rename₃ := a.mem_rename₃
  rename_iso := a.rename_iso
  rename_reduction_comm := a.rename_reduction_comm
  rename_family := a.rename_family
  act_fam := a.act_fam
  band := a.band
  cp := c.cp
  copy_lipschitz := c.copy_lipschitz
  cp_red := c.cp_red
  copy_family := c.copy_family
  cp_act := c.cp_act
  grade := c.grade
  twist := c.twist
  Gr_eq := c.Gr_eq
end LV
def LookA : Prop := ∀ {A : Arith} {dg : Degree A} {b : Base} {F : Fld} (W : BoundedHeightWordSystem dg b F) (W₀ : BoundedHeightWordSystem dg b Rat), W.Laws → W₀.Laws →
  ∀ S, ∃ V : LV W W₀ S, V.LawsA
def LookB : Prop := ∀ {A : Arith} {dg : Degree A} {b : Base} {F : Fld} {W : BoundedHeightWordSystem dg b F} {W₀ : BoundedHeightWordSystem dg b Rat}, W.Laws → W₀.Laws →
  ∀ {S} (V : LV W W₀ S), V.LawsA → Nonempty V.LawsB

theorem ground_of (hK : KGoal) (hW : WinGoal) (hA : LookA) (hB : LookB) (hQ : ∀ b, SmallF b Rat) : GroundStatement := by
  intro A dg b F s
  obtain ⟨W, h⟩ := hK dg b F s
  obtain ⟨W₀, h₀⟩ := hK dg b Rat (hQ b)
  obtain ⟨w⟩ := hW W h
  obtain ⟨w₀⟩ := hW W₀ h₀
  refine ⟨W.globalLocalSystemOfLaws h w, W₀.globalLocalSystemOfLaws h₀ w₀, fun S => ?_⟩
  obtain ⟨V, a⟩ := hA W W₀ h h₀ S
  obtain ⟨c⟩ := hB h h₀ V a
  exact ⟨V.look a c h w h₀ w₀⟩

end PeriodBoundConeSystems
