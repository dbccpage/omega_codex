import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.FlatConfigurations
import Gln.ArtinConjecture.GaloisFields.LFunctions.NestedIntegrals.ProductIntegrability
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Nest
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ExpansionCollapseAssembly ArtinGalois.GroupPermutationAssembly ArtinGalois.NestingAssembly
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (M : Set B.Form)

abbrev KindTuple (B : Base) := Σ m : ℕ, (Fin m → Kind B)

def bm {m : ℕ} (κ : Fin m → Kind B) : Measure (Fin m → ℝ) := Measure.pi fun a => volume.restrict (rng W c i (κ a))
def w1 {m : ℕ} (κ : Fin m → Kind B) (t : Fin m → ℝ) : ℂ :=
  (∏ a, ∏ b, if a < b then pfG W 0 (pt W i M (κ a) (t a)) (pt W i M (κ b) (t b)) else 1) *
    (∏ a, wt W c i (pt W i M (κ a) (t a)))
def l1 {m : ℕ} (κ : Fin m → Kind B) (t : Fin m → ℝ) : List (Ptc B) :=
  (List.ofFn fun a => pt W i M (κ a) (t a)).flatMap kindPointMembers
def cm (m : ℕ) : ℂ := ((m.factorial : ℂ) * (2 * Real.pi) ^ m)⁻¹
def LL (P : Finset (Kind B)) : Finset (KindTuple B) :=
  (Finset.range (c.R + 1)).sigma fun m => Fintype.piFinset fun _ : Fin m => P
def nuQ (P : Finset (Kind B)) (Φ : List (Ptc B) → ℂ) : ℂ :=
  ∑ d ∈ LL c P, cm d.1 * ∫ t, w1 W c i M d.2 t * Φ (l1 W i M d.2 t) ∂bm W c i d.2

def vv (θ : ℝ) : ℂ := ((4 * W.ι i : ℝ) : ℂ) + θ * I
def ga (e₂ : ℝ) (θ : ℝ) : ℂ :=
  ((W.T i ^ e₂ : ℝ) : ℂ) ^ (((4 * W.ι i : ℝ) : ℂ) + θ * I) * kk (((4 * W.ι i : ℝ) : ℂ) + θ * I)
def productBoxMeasure {k : ℕ} (d : Fin k → KindTuple B) : Measure ((j : Fin k) → Fin (d j).1 → ℝ) := Measure.pi fun j => bm W c i (d j).2
def wD {k : ℕ} (d : Fin k → KindTuple B) (t : (j : Fin k) → Fin (d j).1 → ℝ) : ℂ := ∏ j, w1 W c i M (d j).2 (t j)
def gsD {k : ℕ} (θ : Fin k → ℝ) (d : Fin k → KindTuple B) (t : (j : Fin k) → Fin (d j).1 → ℝ) : List (Grp B) :=
  List.ofFn fun j => (vv W i (θ j), l1 W i M (d j).2 (t j))
def cD {k : ℕ} (d : Fin k → KindTuple B) : ℂ := ∏ j, cm (d j).1
def gD (e₂ : ℝ) {k : ℕ} (θ : Fin k → ℝ) : ℂ := ∏ j, ga W i e₂ (θ j)
def DD (e₂ : ℝ) (P : Finset (Kind B)) (k : ℕ) (Ψ : List (Grp B) → ℂ) : ℂ :=
  ∑ d ∈ Fintype.piFinset (fun _ : Fin k => LL c P), cD d * (((2 * Real.pi : ℂ) ^ k)⁻¹ *
    ∫ θ : Fin k → ℝ, gD W i e₂ θ * ∫ t, wD W c i M d t * Ψ (gsD W i M θ d t) ∂productBoxMeasure W c i d)

theorem box_int {m : ℕ} (s : Fin m → Set ℝ) (f : (Fin m → ℝ) → ℂ) :
    ∫ t in Set.univ.pi s, f t = ∫ t, f t ∂(Measure.pi fun a => volume.restrict (s a)) := by
  rw [volume_pi, Measure.restrict_pi_pi]

theorem listRank_members (ξ : KindPoint B) : rkL (kindPointMembers ξ) = kindRank ξ.1 := by
  rcases ξ with ⟨κ | ⟨π, π', z⟩, s⟩ <;> simp [rkL, kindPointMembers, kindRank]

theorem listRank_append (l l' : List (Ptc B)) : rkL (l ++ l') = rkL l + rkL l' := by simp [rkL]

theorem listRank_flatMap_members₂ (L : List (KindPoint B)) : rkL (L.flatMap kindPointMembers) = (L.map fun ξ => kindRank ξ.1).sum := by
  induction L with
  | nil => simp [rkL]
  | cons ξ L ih => simp [List.flatMap_cons, listRank_append, listRank_members, ih]

theorem rk_l1 {m : ℕ} (κ : Fin m → Kind B) (t : Fin m → ℝ) : rkL (l1 W i M κ t) = ∑ a, kindRank (κ a) := by
  rw [l1, listRank_flatMap_members₂, List.map_ofFn, List.sum_ofFn]; rfl

theorem groupRank_cons (g : Grp B) (gs : List (Grp B)) : rkG (g :: gs) = rkL g.2 + rkG gs := by simp [rkG]

theorem aux_zero (e₂ : ℝ) : ∀ k : ℕ, aux' W c i e₂ M k (fun _ => 0) = 0
  | 0 => rfl
  | k + 1 => by simp [aux', aux_zero e₂ k, nu']

end ArtinGaloisProofs.A6Nest
