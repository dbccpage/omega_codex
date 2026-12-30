import Gln.GaussianModel.AllRanks.AmbientModel.OrdinaryMatrices
import Gln.GaussianModel.AllRanks.AmbientModel.LucasCongruence
import Gln.GaussianModel.MaassForms.RichFields.UltraproductSubfields

noncomputable section
namespace Grand
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms.Planes Filter
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L : Lin} [World L] {p : Nat.Primes}

instance instFactPrimeValNat_gaussianModel (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

variable (τ p) in
abbrev deepScale : Scale := τ.stretch (hyperfilter ℕ) fun m => ⟨p ^ m, pow_pos p.2.pos m⟩

@[simps sites] def _root_.Maass.Chart.atLevel {𝒱 e} {ι : τ.stretch 𝒱 e → Type} (C : Chart ι) (m : ℕ) : Chart fun i : τ => ι (m, i) :=
  ⟨C.sites, fun i => C.Copy (m, i), fun i => C.emb (m, i), C.inj⟩

namespace Residue
variable (τ) (num : Qbar →+* PadicAlgCl p)

def Moderate (x : deepScale τ p → Qbar) : Prop :=
  ∃ (n : ℕ) (C : ℝ), ∀ᶠ i in (deepScale τ p).𝒰, x i ∈ Motives.Fields.layer n ∧ ‖num (x i)‖ ≤ Real.exp (C * τ.N i.2)

def Null (x : deepScale τ p → Qbar) : Prop := Moderate τ num x ∧ ∀ C : ℝ, ∀ᶠ i in (deepScale τ p).𝒰, ‖num (x i)‖ ≤ Real.exp (C * τ.N i.2)

end Residue

structure Residue (W : AllFields τ L) (p : Nat.Primes) where
  k : Lin
  [tensor : Tensor k]
  [complete : Complete k]
  [rich : IsRich k]
  point : Point (FieldUltrapower (hyperfilter ℕ) L) k
  point_le {ι : Type} [Finite ι] {X Y : ℕ → L.Sub ι} :
    (∀ θ > (0 : ℝ), Tendsto (fun m => exc (red (θ • W.splitting.div p) (X m)) (red _ (Y m))) atTop (nhds 0)) → point (ulim _ X) ≤ point (ulim _ Y)
  emb : SitedFieldEmbedding L k
  point_udiag {ι : Type} [Finite ι] (X : L.Sub ι) : point (udiag _ L X) = emb X
  num : Qbar →+* PadicAlgCl p
  ordinary : Ordinary (Residue.Moderate τ num) k
  act_null {ι : deepScale τ p → Type} (C : Chart ι) {a} : Entries (Residue.Null τ num) a → ordinary.act (C.kernel a) = 0
  graph_act {ι : deepScale τ p → Type} (C : Chart ι) {a} : Entries (Residue.Moderate τ num) a → Entries Adm a →
    (ordinary.act (C.kernel a)).graph = point (ulim _ fun m => (W.ordinary.act ((C.atLevel m).kernel fun i => a (m, i))).graph)

attribute [instance] Residue.tensor Residue.complete Residue.rich

def Residue.lim {W : AllFields τ L} (𝕜 : Residue W p) {ι : Type} [Finite ι] (X : ℕ → L.Sub ι) : 𝕜.k.Sub ι := 𝕜.point (ulim _ X)

end Grand
