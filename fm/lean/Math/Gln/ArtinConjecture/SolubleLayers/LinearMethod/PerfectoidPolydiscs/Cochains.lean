import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.BerkovichSpectrum
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.SoftComplexes
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DifferentialForms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.AlexanderSpanier
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S]

namespace Pt
variable (x : Pt p R)
def near : Filter (R → ℂ_[p]) :=
  ⨅ f : MvPolynomial R ℂ_[p], Filter.comap (fun u => ‖MvPolynomial.eval u f‖) (𝓝 (x (MvPolynomial.aeval id f)))

def IsAnalyticNear (F : (R → ℂ_[p]) → ℂ_[p]) : Prop := ∃ N ∈ x.near, ∀ ε > 0, ∃ P Q : MvPolynomial R ℂ_[p], ∀ u ∈ N,
  1 ≤ ‖MvPolynomial.eval u Q‖ ∧ ‖F u - MvPolynomial.eval u P / MvPolynomial.eval u Q‖ ≤ ε

theorem isAnalytic_zero : x.IsAnalyticNear 0 := ⟨_, univ_mem, fun ε h => ⟨0, 1, by simp [h.le]⟩⟩
variable {x} in
theorem IsAnalyticNear.neg {F} (h : x.IsAnalyticNear F) : x.IsAnalyticNear (-F) := by
  obtain ⟨N, hN, h⟩ := h
  refine ⟨N, hN, fun ε hε => ?_⟩
  obtain ⟨P, Q, h⟩ := h ε hε
  refine ⟨-P, Q, fun u hu => ⟨(h u hu).1, ?_⟩⟩
  rw [map_neg, Pi.neg_apply, neg_div, neg_sub_neg, norm_sub_rev]; exact (h u hu).2
variable {x} in
theorem IsAnalyticNear.add {F G} (h : x.IsAnalyticNear F) (k : x.IsAnalyticNear G) : x.IsAnalyticNear (F + G) := by
  obtain ⟨N, hN, h⟩ := h
  obtain ⟨N', hN', k⟩ := k
  refine ⟨_, inter_mem hN hN', fun ε hε => ?_⟩
  obtain ⟨P, Q, h⟩ := h ε hε
  obtain ⟨P', Q', k⟩ := k ε hε
  refine ⟨P * Q' + Q * P', Q * Q', fun u hu => ?_⟩
  obtain ⟨a, b⟩ := h u hu.1
  obtain ⟨a', b'⟩ := k u hu.2
  simp only [map_add, map_mul, norm_mul, Pi.add_apply]
  rw [← div_add_div _ _ (norm_pos_iff.1 (one_pos.trans_le a)) (norm_pos_iff.1 (one_pos.trans_le a')), add_sub_add_comm]
  exact ⟨one_le_mul_of_one_le_of_one_le a a', (IsUltrametricDist.norm_add_le_max _ _).trans (max_le b b')⟩

def analyticForms : AddSubgroup (Form ℂ_[p] R) where
  carrier := {ω | ∀ l, x.IsAnalyticNear (Form.coeff l ω)}
  zero_mem' l := by rw [map_zero]; exact x.isAnalytic_zero
  neg_mem' h l := by rw [map_neg]; exact (h l).neg
  add_mem' h k l := by rw [map_add]; exact (h l).add (k l)

def nullForms : AddSubgroup (Form ℂ_[p] R) where
  carrier := {ω | ∀ l, ∀ᶠ u in x.near, Form.coeff l ω u = 0}
  zero_mem' l := by simp
  neg_mem' h l := by simpa using h l
  add_mem' h k l := by filter_upwards [h l, k l] with u a b; simp [a, b]

def smallForms (r : ℝ) : AddSubgroup (Form ℂ_[p] R) where
  carrier := {ω | ∃ c < 1, ∀ᶠ u in x.near, ‖Form.body ω u‖ ≤ c * r}
  zero_mem' := ⟨0, by simp⟩
  neg_mem' h := by simpa using h
  add_mem' := fun {a b} ⟨c, hc, h⟩ ⟨c', hc', k⟩ => by
    have : ∀ᶠ u in x.near, ‖Form.body (a + b) u‖ ≤ max (c * r) (c' * r) := by
      filter_upwards [h, k] with u h k
      rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max h k)
    rcases max_choice (c * r) (c' * r) with e | e <;> rw [e] at this
    exacts [⟨c, hc, this⟩, ⟨c', hc', this⟩]
end Pt

theorem Form.rename_sign {𝕜 I J : Type} [NontriviallyNormedField 𝕜] (f : I → J) (ω : Form 𝕜 I) :
    Form.rename f (Form.sign ω) = Form.sign (Form.rename f ω) := by
  have : (ExteriorAlgebra.map (Finsupp.lmapDomain 𝕜 𝕜 f)).comp CliffordAlgebra.involute =
      CliffordAlgebra.involute.comp (ExteriorAlgebra.map (Finsupp.lmapDomain 𝕜 𝕜 f)) := by ext; simp
  simp only [Form.rename, Form.sign, AlgHom.comp_apply, AlgEquiv.coe_algHom, AlgEquiv.apply_symm_apply]
  congr 1
  induction Form.tensor ω using TensorProduct.induction_on with
  | zero => simp
  | add a b h k => simp only [map_add, h, k]
  | tmul a b => exact congrArg (TensorProduct.tmul 𝕜 (CylinderFunction.rename f a)) (AlgHom.congr_fun this b)

variable (p R) in
abbrev AlexanderSpanierDeRhamCochain : Type := AlexanderSpanierCochain₃ (Pt p R) (Form.sign : Form ℂ_[p] R →ₐ[ℂ_[p]] _)

namespace AlexanderSpanierDeRhamCochain
def D : AlexanderSpanierDeRhamCochain p R →ₗ[ℂ_[p]] AlexanderSpanierDeRhamCochain p R := AlexanderSpanierCochain₃.δ + AlexanderSpanierCochain₃.vert Form.d

def map (f : R →ₐ[ℂ_[p]] S) : AlexanderSpanierDeRhamCochain p R →ₐ[ℂ_[p]] AlexanderSpanierDeRhamCochain p S :=
  .ofLinearMap (AlexanderSpanierCochain₃.pull (Pt.comap f) (Form.rename f).toLinearMap) (by ext x l; cases l <;> simp [AlexanderSpanierCochain₃.pull]) fun φ ψ => by
    have (n : ℕ) (ω : Form ℂ_[p] R) : Form.rename f (Form.sign^[n] ω) = Form.sign^[n] (Form.rename f ω) :=
      Function.Semiconj.iterate_right (Form.rename_sign f) n ω
    ext x l
    simp only [AlexanderSpanierCochain₃.pull, LinearMap.coe_mk, AddHom.coe_mk, AlexanderSpanierCochain₃.val_mk, AlgHom.toLinearMap_apply]
    induction l generalizing x φ with
    | nil => simp
    | cons y l ih => simp [AlexanderSpanierCochain₃.val_mul_cons, this, ih, AlexanderSpanierCochain₃.cone, Form.rename_sign]
@[simp] theorem val_map (f : R →ₐ[ℂ_[p]] S) (φ : AlexanderSpanierDeRhamCochain p R) (x l) :
    (map f φ).val x l = Form.rename f (φ.val (x.comap f) (l.map (Pt.comap f))) := rfl

def ofHom : (Pt p R → Form ℂ_[p] R) →ₐ[ℂ_[p]] AlexanderSpanierDeRhamCochain p R :=
  .ofLinearMap ⟨⟨AlexanderSpanierCochain₃.of, fun _ _ => by ext x l; cases l <;> simp⟩, fun _ _ => by ext x l; cases l <;> simp⟩ rfl
    fun _ _ => by ext x l; cases l <;> simp [AlexanderSpanierCochain₃.val_mul_cons]
def form : Form ℂ_[p] R →ₐ[ℂ_[p]] AlexanderSpanierDeRhamCochain p R := ofHom.comp (Pi.constAlgHom ℂ_[p] _ _)
def fn : CylinderFunction ℂ_[p] R →ₐ[ℂ_[p]] AlexanderSpanierDeRhamCochain p R := form.comp Form.fn
def step : (Pt p R → ℂ_[p]) →ₐ[ℂ_[p]] AlexanderSpanierDeRhamCochain p R := ofHom.comp ((Algebra.ofId ℂ_[p] _).compLeft _)
def ind (A : Set (Pt p R)) : AlexanderSpanierDeRhamCochain p R := step (A.indicator 1)
def var (a : R) : AlexanderSpanierDeRhamCochain p R := fn (CylinderFunction.X a)
def inv (ε : ℝ) (a : R) : AlexanderSpanierDeRhamCochain p R := fn (CylinderFunction.inv ε a)
def poly {ι : Type} (a : ι → R) : MvPolynomial ι ℂ_[p] →ₐ[ℂ_[p]] AlexanderSpanierDeRhamCochain p R := fn.comp (MvPolynomial.aeval fun i => CylinderFunction.X (a i))
def dlog (ε : ℝ) (a : R) : AlexanderSpanierDeRhamCochain p R := inv ε a * D (var a)
def radialCocycle (r : ℝ) (a : R) : AlexanderSpanierDeRhamCochain p R := D (ind {x | x a ≤ r})
def top (r : ℝ) (a : R) : AlexanderSpanierDeRhamCochain p R := radialCocycle r a * dlog (r / 2) a
def prod {ι : Type} [Fintype ι] (φ : ι → AlexanderSpanierDeRhamCochain p R) : AlexanderSpanierDeRhamCochain p R := (Finset.univ.toList.map φ).prod
end AlexanderSpanierDeRhamCochain

def deRhamComplex : Cx (Pt p R) (AlexanderSpanierDeRhamCochain p R) where
  d := AlexanderSpanierDeRhamCochain.D.toAddMonoidHom
  deg k := (AlexanderSpanierCochain₃.deg Form.deg k).toAddSubgroup
  reg x := AlexanderSpanierCochain₃.loc x x.analyticForms
  null x := AlexanderSpanierCochain₃.loc x x.nullForms
  cut A := AddMonoidHom.mulLeft (AlexanderSpanierDeRhamCochain.ind A)

def weighted (r : Pt p R → ℝ) : Cx (Pt p R) (AlexanderSpanierDeRhamCochain p R) := { deRhamComplex with null x := AlexanderSpanierCochain₃.loc x (x.analyticForms ⊓ x.smallForms (r x)) }

abbrev small (r : ℝ) : Cx (Pt p R) (AlexanderSpanierDeRhamCochain p R) := weighted fun _ => r

open C.Rec
variable {ι X : Type} [Fintype ι] (D : Disc p ι X)

def AlexanderSpanierDeRhamCochain.symbol (r : ι → ℝ) (u : ι → R) : AlexanderSpanierDeRhamCochain p R := AlexanderSpanierDeRhamCochain.prod fun i => AlexanderSpanierDeRhamCochain.inv (r i / 2) (u i) * AlexanderSpanierDeRhamCochain.radialCocycle (r i) (u i)

def AlexanderSpanierDeRhamCochain.pole (a : Pole p ι) : AlexanderSpanierDeRhamCochain p (Hol D) := AlexanderSpanierDeRhamCochain.symbol (fun _ => 1 / 2) fun i => Hol.coord D i (a.e i)

def HasPolar (r : ℝ) (ω : AlexanderSpanierDeRhamCochain p (Hol D)) (α : M p ι) : Prop := ∃ s : Finset (Pole p ι), (∀ a ∉ s, ‖α a‖ < r) ∧
  (small r).Exact (spec D) (Fintype.card ι) (ω - ∑ a ∈ s, α a • AlexanderSpanierDeRhamCochain.pole D a)

def polar (ω : AlexanderSpanierDeRhamCochain p (Hol D)) : M p ι := Classical.epsilon fun α => ∀ r > 0, HasPolar D r ω α

structure IsTube {κ V : Type} (Z : Set (Pt p R)) (z : κ → R) (v : V → Pt p R) (Ψ : V → ℂ_[p]) (f : Pt p R → ℂ_[p]) : Prop where
  finite : (Set.range f).Finite
  eq : ∀ k, f (v k) = Ψ k
  supp : ∃ K ⊆ Z, IsCompact K ∧ ∀ x ∈ Z \ K, f =ᶠ[𝓝 x] 0
  const : ∀ x ∈ Z, (∀ i, x (z i) = 0) → ∀ᶠ y in 𝓝 x, f y = f x

def AlexanderSpanierDeRhamCochain.tube {κ V : Type} (Z : Set (Pt p R)) (z : κ → R) (v : V → Pt p R) (Ψ : V → ℂ_[p]) : AlexanderSpanierDeRhamCochain p R :=
  AlexanderSpanierDeRhamCochain.step (Classical.epsilon (IsTube Z z v Ψ))
end ArtinSoluble.L.BerkovichSpaces
