import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.SectionsAndCoordinates
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.HolomorphicFunctions
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Polydiscs.Polynomials
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.PuncturedDisc₂
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Loc.Model 𝔈 K} (Λ : Legs F)

abbrev Pts : Type := {y : Λ.B1.X // y ≠ 0}

def IsAnn (U : Set (Pts Λ)) : Prop := ∃ a > 0, ∃ b < 1, ∀ y ∈ U, Λ.B1.D.rad y.1 ∈ Set.Icc a b

def fracs : Submonoid (Pts Λ → ℂ_[p]) where
  carrier := {g | ∃ f ∈ Λ.B1.D.hol, ∃ n : ℕ, ∀ y : Pts Λ, g y = f y / Λ.B1.D.T y 0 1 ^ n}
  one_mem' := ⟨1, one_mem _, 0, by simp⟩
  mul_mem' := fun ⟨f, a, n, b⟩ ⟨g, c, m, d⟩ => ⟨_, mul_mem a c, n + m, fun y => by simp only [Pi.mul_apply, b, d]; ring⟩

theorem rad_eq (y) : Λ.B1.D.rad y = ‖Λ.B1.D.T y 0 1‖ := by
  rw [← pi_norm_const (ι := Fin 1)]; exact congrArg norm (funext fun i : Fin 1 => by rw [Subsingleton.elim i 0])

variable {Λ} in
theorem IsAnn.bdd {U} (h : IsAnn Λ U) : UnifLim.Bdd (fracs Λ) U := fun g ⟨f, hf, n, e⟩ => by
  obtain ⟨a, a0, b, b1, h⟩ := h
  obtain ⟨B, B0, hB⟩ := Ser.approx_bound (Disc.mem_holIn.1 hf) b1
  refine ⟨B / a ^ n, fun y hy => ?_⟩
  rw [e, norm_div, norm_pow, ← rad_eq]
  gcongr
  exacts [hB _ (h y hy).2, (h y hy).1]

def toward (z : Λ.B1.X) : Filter (Pts Λ) := comap (fun y => Λ.B1.D.rad (y.1 - z)) (𝓝 0)

variable (R : Type) {S : Type} [NormedCommRing R] [NormedAlgebra ℂ_[p] R] [NormedCommRing S] [NormedAlgebra ℂ_[p] S]

def fnAlg : Subalgebra R (Pts Λ → R) where
  carrier := {f | ∀ U, IsAnn Λ U → UnifLim (fracs Λ) U f}
  add_mem' a b U h := (a U h).add (b U h)
  mul_mem' a b U h := (a U h).mul h.bdd (b U h)
  algebraMap_mem' r _ _ := .const r

def Fn : Type := fnAlg Λ R

namespace Fn
instance instCommRing : CommRing (Fn Λ R) := inferInstanceAs (CommRing (fnAlg Λ R))
instance instAlgebra : Algebra R (Fn Λ R) := inferInstanceAs (Algebra R (fnAlg Λ R))
variable {Λ R}

def ev (y : Pts Λ) : Fn Λ R →ₐ[R] R := (Pi.evalAlgHom R _ y).comp (fnAlg Λ R).val
@[ext] theorem ext {f g : Fn Λ R} (h : ∀ y, ev y f = ev y g) : f = g := Subtype.ext (funext h)
theorem lim (f : Fn Λ R) {U} (h : IsAnn Λ U) : UnifLim (fracs Λ) U (ev · f) := f.2 U h
def mk (f : Pts Λ → R) (h : ∀ U, IsAnn Λ U → UnifLim (fracs Λ) U f) : Fn Λ R := ⟨f, h⟩
@[simp] theorem ev_mk (f : Pts Λ → R) (h y) : ev y (mk f h) = f y := rfl

instance instTopologicalSpace : TopologicalSpace (Fn Λ R) := .induced (fun f => UniformOnFun.ofFun {U | IsAnn Λ U} (ev · f)) inferInstance

theorem tendsto_iff {α : Type} {l : Filter α} {f : α → Fn Λ R} {g} :
    Tendsto f l (𝓝 g) ↔ ∀ U, IsAnn Λ U → ∀ ε > 0, ∀ᶠ i in l, ∀ y ∈ U, ‖ev y (f i) - ev y g‖ < ε := by
  rw [nhds_induced, tendsto_comap_iff, UniformOnFun.tendsto_iff_tendstoUniformlyOn]
  simp only [Metric.tendstoUniformlyOn_iff, dist_eq_norm']
  rfl

variable (R) in
def ofHol {f} (h : f ∈ Λ.B1.D.hol) : Fn Λ R := mk (fun y => algebraMap ℂ_[p] R (f y)) fun _ _ =>
  (UnifLim.of_mem (M := fracs Λ) (m := fun y => f y) ⟨f, h, 0, by simp⟩).map (algebraMapCLM ℂ_[p] R)
@[simp] theorem ev_ofHol {f} (h : f ∈ Λ.B1.D.hol) (y) : ev y (ofHol R h) = algebraMap ℂ_[p] R (f y) := rfl

variable (Λ R) in
def ell (σ : Emb p K) : Fn Λ R := ofHol R (f := Λ.l σ) (Disc.mem_hol (Λ.B1.q_mem _))
@[simp] theorem ev_ell (σ y) : ev y (ell Λ R σ) = algebraMap ℂ_[p] R (Λ.l σ y) := rfl

variable (φ : R →A[ℂ_[p]] S)

def map : Fn Λ R →+* Fn Λ S where
  toFun f := mk (fun y => φ (ev y f)) fun _ h => (f.lim h).map ⟨φ.1.toLinearMap, φ.2⟩
  map_zero' := ext fun _ => map_zero φ
  map_one' := ext fun _ => map_one φ
  map_add' _ _ := ext fun _ => map_add φ _ _
  map_mul' _ _ := ext fun _ => map_mul φ _ _
@[simp] theorem ev_map (f : Fn Λ R) (y) : ev y (map φ f) = φ (ev y f) := rfl
@[simp] theorem map_const_smul (r : R) (f : Fn Λ R) : map φ (r • f) = φ r • map φ f := by ext; simp

@[fun_prop] theorem continuous_map : Continuous (map (Λ := Λ) φ) := continuous_iff_continuousAt.2 fun g => tendsto_iff.2 fun U h ε e0 => by
  obtain ⟨d, d0, k⟩ := Metric.uniformContinuous_iff.1 φ.uniformContinuous ε e0
  simp only [dist_eq_norm] at k
  exact (tendsto_iff.1 tendsto_id U h d d0).mono fun f h y hy => k (h y hy)

end Fn
end ArtinSoluble.L.BerkovichSpaces.PuncturedDisc₂
