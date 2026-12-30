import Gln.AbelianVarieties.PadicPeriodBound.GradedLattices.ReductionWithMultiplicity
import Gln.AbelianVarieties.PadicPeriodBound.GradedLattices.Grading
import Gln.AbelianVarieties.PadicPeriodBound.GradedLattices.CuspedLatticeOperators

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundJetGap
open AbcFoundations HCone HeightLimitLattices PeriodBoundGradedLattices
open HeightLimitLattices.Gr FiniteLengthSystem

structure Res (L : Type) [Field L] (n : ℕ) : Type 1 where
  O : Type
  [ring : CommRing O]
  ρ : 𝓞 L →+* O
  surj : Function.Surjective ρ
  ker : ∀ a, ρ a = 0 ↔ (n : 𝓞 L) ∣ a
attribute [instance] Res.ring
structure Fld : Type 1 where
  L : ℕ → Type
  [fld : ∀ j, Field (L j)]
  [nf : ∀ j, NumberField (L j)]
attribute [instance] Fld.fld Fld.nf
structure Mu (R : Reg) (F : Fld) : Type 1 where
  μ : ℕ → Type
  [grp : ∀ j, Group (μ j)]
  [fin : ∀ j, Fintype (μ j)]
  [dec : ∀ j, DecidableEq (μ j)]
  deg : ∀ j, μ j → ℕ
  deg_lt : ∀ j q, deg j q < card (μ j)
  H : ℕ → ℝ
  H₁ : ℕ → ℝ
  ge : ∀ j, R.H₀ j ≤ H₁ j
  le : ∀ j, H₁ j ≤ H j
  sq : ∀ j, H₁ j ^ 2 ≤ H j
  small : ∃ C : ℝ, ∀ᶠ j in (R.U : Filter ℕ), Small (F.L j) (C * H₁ j) ∧
    Real.log (2 * card ((R.G j × (R.σ j × μ j)) × B (F.L j)) + 2) ≤ C * H₁ j
  Pm : ℕ → Finset Nat.Primes
  Pm_ne : ∀ j, (Pm j).Nonempty
  many : Tendsto (fun j => H₁ j / (Pm j).card) R.U (𝓝 0)
attribute [instance] Mu.grp Mu.fin Mu.dec
abbrev Mu.ext {R : Reg} {F : Fld} (a : Mu R F) : Ext R := { a with L := F.L }
abbrev Mu.T {R : Reg} {F : Fld} (a : Mu R F) : Tower := a.ext.reg.tower

section
variable {G σ μ μ₁ ν O : Type} [CommRing O]
abbrev En (G O : Type) [CommRing O] := AddMonoid.End (G → O)
def lin [Fintype G] (θ : Matrix G G O) : En G O := θ.mulVecLin.toAddMonoidHom
open Classical in
def cp (e : μ ≃ μ₁ × ν) (θ : Matrix (G × σ × μ₁) (G × σ × μ₁) O) : Matrix (G × σ × μ) (G × σ × μ) O := fun x y =>
  if (e x.2.2).2 = (e y.2.2).2 then θ (x.1, x.2.1, (e x.2.2).1) (y.1, y.2.1, (e y.2.2).1) else 0
def scal (G σ : Type) (c : En μ O) : En (G × σ × μ) O where
  toFun v x := c (fun m => v (x.1, x.2.1, m)) x.2.2
  map_zero' := funext fun x => congrFun (map_zero c) x.2.2
  map_add' v v' := funext fun x => congrFun (map_add c (fun m => v (x.1, x.2.1, m)) fun m => v' (x.1, x.2.1, m)) x.2.2
def TriQ (d : G → ℕ) (f f₀ : En G O) : Prop := ∀ (b : ℕ) (v : G → O), (∀ a, d a ≠ b → v a = 0) →
  ∀ a, (d a < b → f v a = 0) ∧ f₀ v a = if d a = b then f v a else 0
def jetGapDef4 (s : AddSubgroup (G → O)) : ℝ := Real.log (Nat.card s) / Real.log (Nat.card (G → O))
def Nu (q k : ℕ) (f : En G O) : Prop := ∃ g : En G O, g * f = ((q ^ k : ℕ) : En G O)
def Along (e : μ ≃ μ₁ × ν) (d : μ → ℕ) (d₁ : μ₁ → ℕ) : Prop := ∀ x y, (e x).2 = (e y).2 → (d x ≤ d y ↔ d₁ (e x).1 ≤ d₁ (e y).1)
end

variable {A : Arith} {R : Reg} {F : Fld}
structure Win (a a₁ : Mu R F) : Type 1 where
  q : ℕ → Nat.Primes
  d : ℕ → ℕ
  d_pos : ∀ j, 0 < d j
  r : ∀ j, Res (F.L j) ((q j).1 ^ d j)
  ν : ℕ → Type
  [fin : ∀ j, Fintype (ν j)]
  e : ∀ j, a.μ j ≃ a₁.μ j × ν j
  along : ∀ j, Along (e j) (a.deg j) (a₁.deg j)
  low : Tendsto (fun j => (a₁.H j + a.H₁ j ^ 2) / (d j * Real.log (q j).1)) R.U (𝓝 0)
attribute [instance] Win.fin
abbrev Mu.MatO (a : Mu R F) := ∀ j, Matrix (a.T.G j) (a.T.G j) (𝓞 (F.L j))
def Mu.Clr (a : Mu R F) (θ₀ : a.MatO) (θ : a.T.Mat) : Prop :=
  ∀ᶠ j in (R.U : Filter ℕ), ∃ c : F.L j, (θ₀ j).map (algebraMap _ _) = c • θ j
namespace Win
variable {a a₁ : Mu R F} (w : Win a a₁)
abbrev Op := ∀ j, En (a.T.G j) (w.r j).O
def li (θ₀ : a.MatO) : w.Op := fun j => lin ((θ₀ j).map (w.r j).ρ)
def li₁ (θ₀ : a₁.MatO) : w.Op := fun j => lin (cp (w.e j) ((θ₀ j).map (w.r j).ρ))
variable {w}
def Tame (f : w.Op) : Prop := Tendsto (fun j => jetGapDef4 (AddMonoidHom.ker (f j))) R.U (𝓝 0)
def Off (f f' : w.Op) : Prop := Tendsto (fun j => jetGapDef4 (AddMonoidHom.range (f j - f' j : En _ _))) R.U (𝓝 0)
structure TameLaws (w : Win a a₁) : Prop where
  mul : ∀ f f' : w.Op, Tame f → Tame f' → Tame (f * f')
  of_mul : ∀ f f' : w.Op, Tame (f * f') → Tame f ∧ Tame f'
  off : ∀ f f' : w.Op, Tame f → Off f f' → Tame f'
  nu : ∀ (f : w.Op) (k : ℕ → ℕ), Tendsto (fun j => (k j : ℝ) / w.d j) R.U (𝓝 0) →
    (∀ᶠ j in (R.U : Filter ℕ), Nu (w.q j).1 (k j) (f j)) → Tame f
  det : ∀ θ₀ : a₁.MatO, Tower.Inv (T := a₁.T) (fun j => (θ₀ j).map (algebraMap _ _)) →
    Tower.Int (T := a₁.T) (fun j => (θ₀ j).map (algebraMap _ _)) → Tame (w.li₁ θ₀)
end Win
def JetGapDef3 : Prop := ∀ {R : Reg} {F : Fld} {a a₁ : Mu R F} (w : Win a a₁), w.TameLaws

open Win in
structure QLook {a a₁ : Mu R F} {P : Src R} {n : ℕ → ℕ} (up : Upper A a.ext P n) (up₁ : Upper A a₁.ext P n) (w : Win a a₁)
    (v : up.W.X) where
  Y : Type
  [met : MetricSpace Y]
  [had : Hadamard Y]
  [cone : HCone Y]
  red : up.W.X → Y
  red_lip : LipschitzWith 1 red
  red_nrm : ∀ x, nrm (red x) = nrm x
  red_smul : ∀ (c : ℝ≥0) x, red (c • x) = c • red x
  red₁ : up₁.W.X → Y
  red₁_lip : LipschitzWith 1 red₁
  red₁_nrm : ∀ x, nrm (red₁ x) = nrm x
  red₁_iso : IsoOn up₁.W.K red₁
  io : ∀ y ∈ P.K, red₁ (up₁.io y) = red (up.io y)
  act : w.Op → Y → Y
  act_iso : ∀ f, Tame f → Iso (act f)
  act_mul : ∀ f f', Tame f → Tame f' → ∀ y, act (f * f') y = act f (act f' y)
  act_off : ∀ f f', Tame f → Off f f' → act f' = act f
  off_red : ∀ θ₀ θ, Tower.Inv θ → a.Clr θ₀ θ → Tame (w.li θ₀) → ∀ x, act (w.li θ₀) (red x) = red (up.W.op θ x)
  off_red₁ : ∀ θ₀ θ, Tower.Inv θ → a₁.Clr θ₀ θ → Tame (w.li₁ θ₀) → ∀ x, act (w.li₁ θ₀) (red₁ x) = red₁ (up₁.W.op θ x)
  scal : ∀ c : ∀ j, En (a.μ j) (w.r j).O, Tame (w := w) (fun j => scal _ _ (c j)) → ∀ y ∈ P.K,
    act (fun j => scal _ _ (c j)) (red (up.io y)) = red (up.io y)
  grade : ∀ f f₀, Tame f → Tame f₀ → (∀ᶠ j in (R.U : Filter ℕ), TriQ (fun x => a.deg j x.2.2) (f j) (f₀ j)) →
    ∀ x ∈ up₁.W.K, act f (red₁ x) = red v → act f₀ (red₁ (up₁.gr x)) = red (up.gr v)
attribute [instance] QLook.met QLook.had QLook.cone

open Reg in
structure WLaws {X : Ext R} {P : Src R} {n : ℕ → ℕ} (up : Upper A X P n) : Prop where
  mul : ∀ θ θ' θ'' : X.reg.tower.Mat, Tower.Inv θ → Tower.Inv θ' → (∀ᶠ j in (R.U : Filter ℕ), θ'' j = θ j * θ' j) →
    ∀ x, up.W.op θ'' x = up.W.op θ (up.W.op θ' x)
  span : ∀ (n : ℕ) (k : ∀ j, (Fin n → ℤ) → R.G j) (t : ∀ j, (Fin n → ℤ) → Matrix (R.σ j) (R.σ j) ℤ) (ϱ ϱ' : ℕ → ℕ)
    (c : ∀ j, (Fin n → ℤ) → Matrix (X.μ j) (X.μ j) (X.L j)) (θ : X.reg.tower.Mat), ∀ y ∈ P.K,
    (∀ j a b, k j (a + b) = k j a * k j b ∧ t j (a + b) = t j a * t j b ∧ t j 0 = 1) →
    Tendsto (fun j => ((ϱ j : ℝ) + 1) / (ϱ' j + 1)) R.U (𝓝 0) →
    IsInvertibleOfBoundedSize (P := fun j => {a : Fin n → ℤ // ∀ i, |a i| ≤ ϱ' j}) (fun j a => t j a) →
    (∀ a : ℕ → Fin n → ℤ, (∀ j i, |a j i| ≤ ϱ' j) → P.mv (fun j => k j (a j)) (fun j => t j (a j)) y = y) → Tower.Inv θ →
    (∀ᶠ j in (R.U : Filter ℕ), θ j = ∑ a ∈ Finset.Icc (fun _ => -(ϱ j : ℤ)) (fun _ => ϱ j), kr (X.L j) (k j a) (intCastMatrix₂ (X.L j) (t j a) ⊗ₖ c j a)) →
    up.W.op θ (up.io y) = up.io y
def Heavy (U : Filter ℕ) (H : ℕ → ℝ) (Q : ℕ → Finset Nat.Primes) (dp : ℕ → Nat.Primes → ℕ) : Prop :=
  (∀ j, (Q j).Nonempty ∧ ∀ q ∈ Q j, 0 < dp j q) ∧ Tendsto (fun j => H j / ∑ q ∈ Q j, dp j q * Real.log q.1) U (𝓝 0)
def Duo (A : Arith) (P : Src R) (n : ℕ → ℕ) : Prop := ∀ (F : Fld) (a : Mu R F), ∃ up : Upper A a.ext P n, WLaws up ∧
  ∀ v ∈ up.W.K, ∀ Q dp, Heavy R.U a.H Q dp → ∃ q : ℕ → Nat.Primes, (∀ j, q j ∈ Q j) ∧ ∀ a₁ : Mu R F, ∃ up₁ : Upper A a₁.ext P n,
    ∀ w : Win a a₁, w.q = q → (∀ j, w.d j = dp j (q j)) → Nonempty (QLook up up₁ w v)
open Setup in
def ArenaT : Prop := ∀ A : Arith, Degree A → Slow fun S => ∀ (s ρ : ℕ) (D : Rd S s) (Λ : Long D ρ),
  ∃ (Pl : Plain S) (d : _), ∀ y ∈ Pl.K, ∀ h : ℕ → S.IntegralAffineSequences, (∀ w, h w ∈ S.BoundedTranslationShearSubgroup ∧ Pl.m (dg (h w)) (h w) y = y) →
    ∃ nb : ℕ → ℕ, Tendsto nb S.U atTop ∧ Duo A (Pre.src ⟨Pl, d, Λ.St, Λ.n, y, h, nb⟩) Λ.n

structure Wn (A : Arith) (q : Nat.Primes) (d : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] : Type 1 where
  T : Type
  [rk : RkLat T]
  red : LengthPreservingMonotoneMap (Tm A.toLeveledPartitionPartyModel ι) T
  mp : Matrix ι ι ℤ → T →o T
  ker : Matrix ι ι ℤ → T
  le_ker : ∀ t x, x ≤ ker t ↔ mp t x = ⊥
  mp_sup : ∀ t x y, mp t (x ⊔ y) = mp t x ⊔ mp t y
  mp_one : ∀ x, mp 1 x = x
  mp_mul : ∀ s t x, mp (s * t) x = mp s (mp t x)
  mp_add : ∀ s t x, mp (s + t) x ≤ mp s x ⊔ mp t x
  mp_smul : ∀ (c : ℤ) t x, mp (c • t) x ≤ mp t x
  mp_pow : ∀ t x, mp ((q.1 ^ d : ℤ) • t) x = ⊥
  rank : ∀ t x, val (mp t x) + val (x ⊓ ker t) = val x
  top : ∀ t, val (mp t ⊤) = jetGapDef4 (AddMonoidHom.range (lin (intCastMatrix₂ (ZMod (q.1 ^ d)) t)))
  red_map : ∀ t (S : A.M.Sub ι), mp t (red.f fun _ => S) ≤ red.f (fun _ => Arith.img t S) ∧ (A.tauAtE q t S ≠ ⊤ →
    val (red.f fun _ => Arith.img t S) ≤ val (mp t (red.f fun _ => S)) + A.tauAt q t S / (d * card ι))
  red_sup : ∀ S S' : A.M.Sub ι, A.tauAtE q (fromCols (1 : Matrix ι ι ℤ) 1) (Arith.subDirectSum S S') ≠ ⊤ →
    val (red.f fun _ => S ⊔ S') ≤ val (red.f (fun _ => S) ⊔ red.f fun _ => S') + A.supDef q S S' / (d * card ι)
attribute [instance] Wn.rk
def WnStmt : Prop := ∀ (A : Arith) (q : Nat.Primes) (d : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι], 0 < d →
  Nonempty (Wn A q d ι)

variable {dg : Degree A}
def IsGr {a : Mu R F} (W : LatW dg a.T) (gr : LengthPreservingMonotoneMap W.N W.N) : Prop := ∀ x y : ∀ j, W.Tj j, (∀ j, W.e j (y j) =
  PeriodBoundGradedLattices.Gr.cuts (PeriodBoundGradedLattices.Gr.ev (fun x : a.T.G j => a.deg j x.2.2) _) (Nat.log 2 (card (a.T.G j)) + 1) (W.e j (x j))) →
  gr.f (W.U.cls x) = W.U.cls y
def cpS {G σ μ μ₁ ν β : Type} [Fintype G] [Fintype σ] [Fintype μ] [Fintype μ₁] [Fintype ν] [Fintype β] (e : μ ≃ μ₁ × ν)
    (S : A.M.Sub ((G × σ × μ₁) × β)) : A.M.Sub ((G × σ × μ) × β) :=
  Arith.perm (⟨fun x => ((x.1.1.1, x.1.1.2.1, e.symm (x.1.1.2.2, x.2)), x.1.2),
    fun y => (((y.1.1, y.1.2.1, (e y.1.2.2).1), y.2), (e y.1.2.2).2), fun x => by simp, fun y => by simp⟩ :
      ((G × σ × μ₁) × β) × ν ≃ (G × σ × μ) × β) (PP.Sub.pi fun _ : ν => S)
instance instNonemptyB (L : Type) [Field L] [NumberField L] : Nonempty (B L) := (RingOfIntegers.basis L).index_nonempty
def Mx {L G : Type} [Field L] [NumberField L] [Fintype G] [DecidableEq G] {n : ℕ} (r : Res L n) (f : En G r.O)
    (t : Matrix (G × B L) (G × B L) ℤ) : Prop := ∀ g b g', f (Pi.single g (r.ρ (RingOfIntegers.basis L b))) g' =
  ∑ b', (t (g', b') (g, b) : r.O) * r.ρ (RingOfIntegers.basis L b')
open Classical Win in
structure LatQ {a a₁ : Mu R F} (W : LatW dg a.T) (W₁ : LatW dg a₁.T) (w : Win a a₁) : Type 1 where
  wn : ∀ j, Wn A (w.q j) (w.d j) (a.T.G j × B (F.L j))
  N : Type
  [rk : RkLat N]
  U : RkLat.IsUltra R.U (fun j => (wn j).T) N
  red : LengthPreservingMonotoneMap W.N N
  red_cls : ∀ x, red.f (W.U.cls x) = U.cls fun j => (wn j).red.f fun _ => W.e j (x j)
  red₁ : LengthPreservingMonotoneMap W₁.N N
  red₁_cls : ∀ x, red₁.f (W₁.U.cls x) = U.cls fun j => (wn j).red.f fun _ => cpS (w.e j) (W₁.e j (x j))
  red₁_inf : ∀ x ∈ W₁.K, ∀ y ∈ W₁.K, red₁.f (x ⊓ y) = red₁.f x ⊓ red₁.f y
  act : w.Op → LengthPreservingMonotoneMap N N
  act_inf : ∀ f, (act f).Inf
  mx : ∀ (f : w.Op) j, ∃ t, Mx (w.r j) (f j) t
  act_cls : ∀ f (t : ∀ j, Matrix (a.T.G j × B (F.L j)) (a.T.G j × B (F.L j)) ℤ), Tame f → (∀ᶠ j in (R.U : Filter ℕ), Mx (w.r j) (f j) (t j)) → ∀ x,
    (act f).f (U.cls x) = U.cls fun j => (wn j).mp (t j) (x j)
  act_mul : ∀ f f', Tame f → Tame f' → ∀ y, (act (f * f')).f y = (act f).f ((act f').f y)
  act_off : ∀ f f', Tame f → Off f f' → act f' = act f
  off_red : ∀ θ₀ θ, Tower.Inv θ → a.Clr θ₀ θ → Tame (w.li θ₀) → ∀ x, (act (w.li θ₀)).f (red.f x) = red.f (W.op θ x)
  off_red₁ : ∀ θ₀ θ, Tower.Inv θ → a₁.Clr θ₀ θ → Tame (w.li₁ θ₀) → ∀ x, (act (w.li₁ θ₀)).f (red₁.f x) = red₁.f (W₁.op θ x)
  scal : ∀ (c : ∀ j, En (a.μ j) (w.r j).O) (z : ∀ j, T0 A R j) (x : ∀ j, W.Tj j), Tame (w := w) (fun j => scal _ _ (c j)) →
    (∀ j, W.e j (x j) = ext (F.L j) (Ov.kap (R.π j) (a.μ j) (z j))) →
    (act fun j => scal _ _ (c j)).f (red.f (W.U.cls x)) = red.f (W.U.cls x)
attribute [instance] LatQ.rk
def JetGapDef2Lattice : Prop := ∀ {A : Arith} {dg : Degree A} {R : Reg} {F : Fld} {a a₁ : Mu R F} (W : LatW dg a.T) (W₁ : LatW dg a₁.T)
  (w : Win a a₁), Nonempty (LatQ W W₁ w)
open Win in
def GradeQ : Prop := ∀ {A : Arith} {dg : Degree A} {R : Reg} {F : Fld} {a : Mu R F} (W : LatW dg a.T) (gr : LengthPreservingMonotoneMap W.N W.N), IsGr W gr →
  ∀ v ∈ WF.St W.K, ∀ Q dp, Heavy R.U a.H Q dp → ∃ q : ℕ → Nat.Primes, (∀ j, q j ∈ Q j) ∧ ∀ (a₁ : Mu R F) (W₁ : LatW dg a₁.T)
    (gr₁ : LengthPreservingMonotoneMap W₁.N W₁.N) (w : Win a a₁) (V : LatQ W W₁ w), IsGr W₁ gr₁ → w.q = q → (∀ j, w.d j = dp j (q j)) →
    ∀ f f₀, Tame f → Tame f₀ → (∀ᶠ j in (R.U : Filter ℕ), TriQ (fun x => a.deg j x.2.2) (f j) (f₀ j)) → ∀ x ∈ WF.St W₁.K,
      (V.act f).fil (V.red₁.fil x) = V.red.fil v → (V.act f₀).fil (V.red₁.fil (gr₁.fil x)) = V.red.fil (gr.fil v)

end PeriodBoundJetGap
