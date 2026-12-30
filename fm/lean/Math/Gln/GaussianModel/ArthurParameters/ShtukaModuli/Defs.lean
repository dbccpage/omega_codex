import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Algebraization.Defs
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.BallPoints
import Gln.GaussianModel.Ramanujan.Variety.Constructions
import Gln.GaussianModel.Ramanujan.Laminations.SmallCoverings

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier
open Matrix Cartan Word Chevalley Ground
open scoped MatrixGroups LaurentSeries PowerSeries
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground}
  [CommRing R] [Algebra 𝔊.k R] [IsReduced R] [CommRing S] [Algebra 𝔊.k S] [IsReduced S] {w : List C.Node} {𝔖 : Setup G 𝔊 w}
open RamanujanBound Variety

namespace IsSection
variable {e e' : Fin w.length → ℤ} {f f' : Value 𝔖}

theorem const (c : 𝔊.k) : IsSection (𝔖 := 𝔖) 0 fun _ _ _ _ _ => algebraMap _ _ c := ⟨by simp, by simp, by simp⟩

theorem zero : IsSection (𝔖 := 𝔖) e fun _ _ _ _ _ => 0 := ⟨by simp, by simp [q_pos.ne'], by simp⟩

theorem add (p : IsSection e f) (q : IsSection e f') : IsSection e fun _ _ _ _ x => f x + f' x where
  map a _ _ h l := by rw [p.map a h l, q.map a h l, map_add]
  iso i h := by rw [← frob_apply, ← frob_apply, map_add, map_add]; simp only [frob_apply, p.iso i h, q.iso i h, mul_add]
  congr a b _ _ _ c d e f g h i := by simp only [map_add, p.congr a b c d e f g h i, q.congr a b c d e f g h i]

theorem mul (p : IsSection e f) (q : IsSection e' f') : IsSection (e + e') fun _ _ _ _ x => f x * f' x where
  map a _ _ h l := by rw [p.map a h l, q.map a h l, map_mul]
  iso i h := by simp only [mul_pow, p.iso i h, q.iso i h, Pi.add_apply, _root_.zpow_add, Finset.prod_mul_distrib, Units.val_mul]; ring
  congr a b _ _ _ c d e f g h i := by simp only [map_mul, p.congr a b c d e f g h i, q.congr a b c d e f g h i]

theorem pow (p : IsSection e f) (k : ℕ) : IsSection (k • e) fun _ _ _ _ x => f x ^ k := by
  induction k with
  | zero => simpa using const (𝔖 := 𝔖) 1
  | succ k ih => simpa only [succ_nsmul, pow_succ] using ih.mul p

variable (p : IsSection e f) (x : Path R 𝔖) (a : R →ₐ[𝔊.k] S)
include p

theorem path_map : f (x.map a).family = a (f x.family) := p.map a rfl bot_le

theorem constantCoeff : (f x.deform).constantCoeff = f x.family := by
  have : origin.comp (IsScalarTower.toAlgHom 𝔊.k R (MvPowerSeries (Fin w.length) R)) = .id _ _ := by ext; simp [MvPowerSeries.algebraMap_apply]
  refine (p.map origin (x := x.deform) (y := x.family) (Shtuka.ext ?_ (funext fun j => ?_) ?_) fun _ h => by exact h).symm <;> simp [Path.deform, Shtuka.map, Gal.map, this]
  ext; simp [this]

theorem deform_map : f (x.map a).deform = (f x.deform).map (a : R →+* S) := by
  have : (MvPowerSeries.mapAlgHom a).comp (IsScalarTower.toAlgHom 𝔊.k R (MvPowerSeries (Fin w.length) R)) = (IsScalarTower.toAlgHom ..).comp a := by
    ext1; simp [MvPowerSeries.algebraMap_apply, MvPowerSeries.mapAlgHom_apply]
  refine p.map (MvPowerSeries.mapAlgHom a) (Shtuka.ext ?_ (funext fun j => (map_mul ..).trans (congrArg₂ _ ?_ ?_)) ?_) fun _ (h : _ = 0) => ?_
  · simp [Path.deform, Shtuka.map, this]
  · ext; simp [this]
  · unfold Path.coordinate; split <;> simp [MvPowerSeries.mapAlgHom_apply]
  · simp [Path.deform, Shtuka.map, this]
  · simp [Path.deform, MvPowerSeries.mapAlgHom_apply, h]

end IsSection

variable (𝔖) in
structure Embedding where
  τ : Type
  [fintype : Fintype τ]
  [dec : DecidableEq τ]
  sys : τ → System 𝔖
  embeds : Embeds sys

namespace Embedding
attribute [instance] fintype dec
variable (E : Embedding 𝔖)

abbrev P : Variety 𝔊.k := spaces 𝔊.k (Sigma.fst : (Σ s, (E.sys s).σ) → E.τ)

def weight : E.P.G →+ Fin w.length → ℤ := (Fintype.linearCombination ℤ fun s => (E.sys s).weight).toAddMonoidHom

@[simp] theorem weight_single (s) : E.weight (Pi.single s 1 : E.τ → ℤ) = (E.sys s).weight :=
  (Fintype.linearCombination_apply_single ..).trans (one_smul ..)

@[simps] def form (s : E.τ) (i : (E.sys s).σ) : E.P.Form :=
  ⟨(Pi.single s 1 : E.τ → ℤ), MvPolynomial.X ⟨s, i⟩, MvPolynomial.isWeightedHomogeneous_X 𝔊.k (fun s : Σ s, (E.sys s).σ => (Pi.single s.1 1 : E.τ → ℤ)) ⟨s, i⟩⟩

def eval (x : Family R 𝔖) : E.P.A →ₐ[𝔊.k] R := MvPolynomial.aeval fun s : Σ s, (E.sys s).σ => (E.sys s.1).val s.2 x

@[simp] theorem eval_X (x : Family R 𝔖) (s : Σ s, (E.sys s).σ) : E.eval x (MvPolynomial.X s) = (E.sys s.1).val s.2 x := MvPolynomial.aeval_X ..

theorem isSection (s : E.P.Form) : IsSection (E.weight s.deg) fun _ _ _ _ x => E.eval x s.val := by
  obtain ⟨g, a, h⟩ := s
  refine MvPolynomial.IsWeightedHomogeneous.induction_on (motive := fun a _ => IsSection (E.weight g) fun _ _ _ _ x => E.eval x a)
    (by simpa using IsSection.zero) (fun _ _ _ _ p q => by simpa using p.add q) ?_ h
  clear h
  rintro d c rfl
  induction d using Finsupp.induction with
  | zero => convert IsSection.const (𝔖 := 𝔖) c; exacts [by simp, AlgHom.commutes ..]
  | single_add s k d _ _ ih =>
    simpa only [map_add, Finsupp.weight_single, map_nsmul, weight_single, MvPolynomial.monomial_single_add, map_mul, map_pow, eval_X]
      using (((E.sys s.1).isSection s.2).pow k).mul ih

theorem eval_map (a : R →ₐ[𝔊.k] S) {x : Family R 𝔖} {y : Family S 𝔖} (h : ∀ e f, IsSection e f → f y = a (f x)) (f) : E.eval y f = a (E.eval x f) :=
  congr($(MvPolynomial.algHom_ext (f := E.eval y) (g := a.comp (E.eval x)) fun s =>
    (E.eval_X y s).trans ((h _ _ ((E.sys s.1).isSection s.2)).trans (congrArg a (E.eval_X x s).symm))) f)

@[simp] theorem constantCoeff_eval (x : Path R 𝔖) (f) : (E.eval x.deform f).constantCoeff = E.eval x.family f :=
  (E.eval_map origin (x := x.deform) (y := x.family) (fun _ _ p => (p.constantCoeff x).symm) f).symm

@[simps] def germ (z : Path 𝔊.k 𝔖) : Germ E.P w.length where
  eval := E.eval z.deform
  relevant := by
    choose i h using fun s => (E.sys s).free z
    exact ⟨∏ s, MvPolynomial.X ⟨s, i s⟩, Ideal.prod_mem_prod fun s _ => Ideal.subset_span ⟨⟨s, i s⟩, rfl, rfl⟩, by
      rw [constantCoeff_eval]; simpa [Finset.prod_eq_zero_iff] using h⟩
  immersion v h := E.embeds.immersion z v fun s => by
    obtain ⟨i, ne⟩ := (E.sys s).free z
    refine ⟨(∑ j, v j * ((E.sys s).val i z.deform).coeff (.single j 1)) / (E.sys s).val i z.family, fun l => ?_⟩
    have := h ⟨_, _, sub_mem (Submodule.smul_mem _ ((E.sys s).val i z.family) (E.form s l).mem) (Submodule.smul_mem _ ((E.sys s).val l z.family) (E.form s i).mem)⟩
      (by rw [constantCoeff_eval]; simp [mul_comm])
    simp [mul_sub, mul_left_comm (v _), ← Finset.mul_sum] at this
    field_simp; linear_combination this

structure Moduli extends Germs.Model E.germ where
  cover : X.Covering 𝔖.Γ
  cover_I : cover.I = I
  [small : cover.Small]
  sheet : Path 𝔊.k 𝔖 → 𝔖.Γ
  pt_eq {y z : Path 𝔊.k 𝔖} : (germ y).pt = (germ z).pt ↔ ∃ δ ∈ 𝔖.Γ, y.Moves δ z
  sheet_eq {δ : 𝔖.Γ} {y z : Path 𝔊.k 𝔖} : y.Moves δ z → sheet z = δ * sheet y
  piece (b : Ball 𝔖) : ∃ T : cover.Piece, ∀ z, ((germ z).pt, sheet z) ∈ T.pts ↔ ∃ (m : _) (h : Over G 𝔊 b.u w m), (b.path h).Moves 1 z

attribute [instance] Moduli.small

end Embedding

variable (𝔊 w) in
def meet (i j : Fin w.length) : ℤ := if i = j then 𝔊.q + 1 else (if i < j then 𝔊.q else 1 : ℤ) * (w[i].aff.root.wt ⬝ᵥ w[j].aff.root.co)

end ArthurParameters.Carrier
