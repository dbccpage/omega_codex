import Gln.Reciprocity.LocalLanglands.Compatibility.Interface
import Gln.AutomorphicForms.GeneralLinear.BridgeLanglandsGroup.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.SelfDualConverse.ComplexFunctions
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.SelfDualConverse.EulerProducts
import Gln.AutomorphicForms.GeneralLinear.BridgeGalois.Equivalence
import Gln.Reciprocity.AllWeights.GaloisRepresentations.ElementaryDefinition.OfGaloisRepresentation
import Gln.Reciprocity.AllWeights.GaloisRepresentations.ElementaryDefinition.AlgebraicClosure

open NumberField Filter Topology Matrix
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.CompletedLFunctionComparison
open GeneralLinearForms.RamanujanBridge GeneralLinearForms.AdelicTransferComparison GeneralLinearForms.QuarticTwistFamilies
open ReciprocityAllWeights.RankinSelbergTransfers (Integral Whole integral_whole)
open LocalLanglandsTheory (Qb GQ)

instance ofGroup (Z : Type) [Group Z] : Grp Z := {}
instance spC : Sp ℂ := ⟨Real.pi, Complex.Gamma⟩
def pr : Primes ≃ Nat.Primes := ⟨fun p => ⟨p.1, prime_iff.1 p.2⟩, fun p => ⟨p.1, prime_iff.2 p.2⟩, fun _ => rfl, fun _ => rfl⟩
def lm {X Y : Type} (f : X → Y) (a : FiniteList X) : Multiset Y := Finset.univ.val.map fun k => f (a.z k)
theorem lm_ex {X Y : Type} {f : X → Y} {p : X → Prop} (h : ∀ y, ∃ x, p x ∧ f x = y) (b : Multiset Y) : ∃ a, (∀ k, p (a.z k)) ∧ lm f a = b := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep b
  choose g g1 g2 using h
  exact ⟨⟨_, fun k => g (l.get k)⟩, fun _ => g1 _, by simp [lm, g2]⟩
theorem lm_surj {X Y : Type} {f : X → Y} (h : f.Surjective) : (lm f).Surjective := fun b =>
  (lm_ex (p := fun _ => True) (fun y => (h y).imp fun _ e => ⟨trivial, e⟩) b).imp fun _ e => e.2
theorem lm_all {X Y : Type} {f : X → Y} {a : FiniteList X} {p : Y → Prop} : (∀ y ∈ lm f a, p y) ↔ ∀ k, p (f (a.z k)) := by simp [lm]
theorem lm_sum {X Y : Type} (f : X → Y) (a : FiniteList X) (g : Y → ℂ) : ((lm f a).map g).sum = ∑ k, g (f (a.z k)) := by rw [lm, Multiset.map_map]; rfl
theorem lm_prod {X Y : Type} (f : X → Y) (a : FiniteList X) (g : Y → ℂ) : ((lm f a).map g).prod = ∏ k, g (f (a.z k)) := by rw [lm, Multiset.map_map]; rfl

variable {C Ω : Type} [CommRing C] [CommRing Ω] (Ψ : C ≃+* ℂ) (Θ : Ω ≃+* Qb) {n : ℕ}
def mm (g : Mat n C) : LocalLanglandsTheory.Mat n := Ψ.mapMatrix (of g)
theorem mm_injective : (mm Ψ : Mat n C → _).Injective := Ψ.mapMatrix.injective
theorem mm_surjective : (mm Ψ : Mat n C → _).Surjective := Ψ.mapMatrix.surjective
theorem matrixMap_mul (g h : Mat n C) : mm Ψ (mul g h) = mm Ψ g * mm Ψ h := (congrArg Ψ.mapMatrix (mul_eq (of g) (of h))).trans (map_mul _ _ _)
theorem matrixMap_one : mm Ψ (diagonalMatrix fun _ => 1 : Mat n C) = 1 := map_one Ψ.mapMatrix
theorem map_finiteSum (f : Fin n → C) : Ψ (sm f) = ∑ k, Ψ (f k) := by rw [sm, sum_ofFn, map_sum]
theorem map_tr (g : Mat n C) : Ψ (tr g) = (mm Ψ g).trace := map_finiteSum Ψ _
theorem map_det (g : Mat n C) : Ψ (QuarticTwistFamilies.det n g) = (mm Ψ g).det := (congrArg Ψ (ReciprocityAllWeights.RankinSelbergTransfers.det_eq n (of g))).trans (Ψ.map_det _)
def IsImageOfIdeal (P : Ω → Prop) (𝔓 : Ideal (𝓞 Qb)) : Prop := ∀ x, P x ↔ ∃ y ∈ 𝔓, (y : Qb) = Θ x
variable {Θ}
theorem all_int {p : Ω → Prop} : (∀ x, Integral Whole x → p x) ↔ ∀ y : 𝓞 Qb, p (Θ.symm y) :=
  ⟨fun h y => h _ (ReciprocityAllWeights.RankinSelbergTransfers.Integral.whole y.2 Θ.symm.toRingHom), fun h x k => 
    Θ.symm_apply_apply x ▸ h ⟨Θ x, map_isIntegral_int Θ.toRingHom ((integral_whole x).1 k)⟩⟩
theorem IsImageOfIdeal.mem {P : Ω → Prop} {𝔓 : Ideal (𝓞 Qb)} (h : IsImageOfIdeal Θ P 𝔓) {x : Ω} {y : 𝓞 Qb} (e : Θ x = y) : P x ↔ y ∈ 𝔓 :=
  (h x).trans ⟨fun ⟨_, a, b⟩ => (Subtype.ext (b.trans e) : _ = y) ▸ a, fun a => ⟨y, a, e.symm⟩⟩
theorem deg_iff {P : Ω → Prop} {𝔓 : Ideal (𝓞 Qb)} (h : IsImageOfIdeal Θ P 𝔓) {f : Ω → Ω} {σ : GQ} (e : ∀ a, Θ (f a) = σ (Θ a)) (q : ℕ) (m : ℤ) :
    Deg P q f m ↔ LocalLanglandsTheory.Deg 𝔓 q σ m := by
  refine exists₂_congr fun a b => and_congr (by rw [Int.subNatNat_eq_coe]) ((all_int (Θ := Θ)).trans (forall_congr' fun y => h.mem ?_))
  rw [pow_eq, pow_eq, map_add, map_neg, map_pow, map_pow, e, Θ.apply_symm_apply, ← sub_eq_add_neg]
  rfl
theorem ex_list {p : (Ω → Prop) → Prop} : (∃ A : FiniteList Ω, p fun x => ∃ k, x = A.z k) ↔ ∃ A : Finset Qb, p fun x => Θ x ∈ A := by
  constructor
  · rintro ⟨A, h⟩
    exact ⟨Finset.univ.image fun k => Θ (A.z k), by simpa [eq_comm] using h⟩
  · rintro ⟨A, h⟩
    refine ⟨⟨_, fun k => Θ.symm (A.equivFin.symm k)⟩, (congrArg p (funext fun x => propext ?_)).mpr h⟩
    exact ⟨fun ⟨k, e⟩ => by simp [e], fun e => ⟨A.equivFin ⟨_, e⟩, by simp⟩⟩
theorem ex_fix {Z : Type} {f : Z → Ω → Ω} {σ : Z → GQ} (e : ∀ g a, Θ (f g a) = σ g (Θ a)) {p q : Z → Prop} :
    (∃ A : FiniteList Ω, ∀ g, p g → (∀ k, f g (A.z k) = A.z k) → q g) ↔ ∃ A : Finset Qb, ∀ g, p g → (∀ a ∈ A, σ g a = a) → q g := by
  have := ex_list (Θ := Θ) (p := fun S => ∀ g, p g → (∀ x, S x → f g x = x) → q g)
  simp only [forall_exists_index, forall_eq_apply_imp_iff] at this
  simp only [this, Θ.surjective.forall, ← e, Θ.injective.eq_iff]

variable [TopologicalSpace C] [Fn C] {Ψ}
theorem isInducing_mm₂ (k : Iso Ψ) : IsInducing (mm Ψ : Mat n C → _) :=
  (Homeomorph.mk Ψ.mapMatrix.toEquiv (continuous_id.matrix_map k.1) (continuous_id.matrix_map k.2)).isInducing
theorem mm_adj_eq_conjTranspose (k : Dic Ψ) (g : Mat n C) : mm Ψ (adj g) = (mm Ψ g)ᴴ := Matrix.ext fun _ _ => k.cj _
theorem map_half (k : Dic Ψ) (s : C) : Ψ (half s) = Ψ s / 2 := by
  rw [half, map_mul, k.inv, nat_eq, map_natCast]; rfl
theorem unitary_det_one_iff_mem_specialUnitaryGroup (k : Dic Ψ) (c : Mat 2 C) : (mul (adj c) c = diagonalMatrix (fun _ => 1) ∧ QuarticTwistFamilies.det 2 c = 1) ↔ mm Ψ c ∈ specialUnitaryGroup (Fin 2) ℂ := by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff', ← (mm_injective Ψ).eq_iff, matrixMap_mul, mm_adj_eq_conjTranspose k, matrixMap_one, ← Ψ.injective.eq_iff, map_det, map_one]; rfl
def su (k : Dic Ψ) : SU2 C ≃ₜ LocalLanglandsTheory.SU2 :=
  (Homeomorph.mk Ψ.mapMatrix.toEquiv (continuous_id.matrix_map k.iso.1) (continuous_id.matrix_map k.iso.2)).subtype (unitary_det_one_iff_mem_specialUnitaryGroup k)
theorem specialUnitary_val (k : Dic Ψ) (c : SU2 C) : (su k c).val = mm Ψ c.1 := rfl
def st (k : Iso Ψ) : Star C ≃ₜ ℂˣ := ((Homeomorph.mk Ψ.toEquiv k.1 k.2).subtype fun _ => Ψ.map_ne_zero_iff.symm).trans unitsHomeomorphNeZero.symm
theorem st_val (k : Iso Ψ) (u : Star C) : (st k u : ℂ) = Ψ u.1 := congrArg Subtype.val (unitsHomeomorphNeZero.apply_symm_apply ⟨Ψ u.1, Ψ.map_ne_zero_iff.2 u.2⟩)
variable (Ψ) in
def em (E : Type) [CommRing E] : Emb C E ≃ (E →+* ℂ) where
  toFun τ := Ψ.toRingHom.comp (RingHom.mk' ⟨⟨τ.1, τ.2.1⟩, τ.2.3⟩ τ.2.2)
  invFun t := ⟨Ψ.symm.toRingHom.comp t, map_one _, map_add _, map_mul _⟩
  left_inv _ := Subtype.ext (funext fun _ => Ψ.symm_apply_apply _)
  right_inv _ := RingHom.ext fun _ => Ψ.apply_symm_apply _

variable (Θ) in
structure Match (k : Dic Ψ) (D : LocalLanglandsTheory.Datum) (N : Datum C Ω D.Z) : Prop where
  gal : ∀ g a, Θ (N.gal g a) = D.gal g (Θ a)
  P : ∀ p, IsImageOfIdeal Θ (N.P p) (D.P (pr p))
  w : ∀ p g, N.w p (N.gal g) = D.w (pr p) (D.gal g)
  s : ∀ p c, N.s p c = D.s (pr p) (su k c)
  e : ∀ a, Ψ (N.e.1 a) = D.e (Θ a)
  ι : ∀ u, N.ι u = D.ι (st k.iso u)
  j : N.j = D.j

variable [Sp C] (Ψ) in
structure Dic' : Prop extends Dic Ψ where
  exp : ∀ x, Ψ (Fn.exp x) = Complex.exp (Ψ x)
  pi : Ψ Sp.pi = Real.pi
  Γ : ∀ x, Ψ (Sp.Γ x) = Complex.Gamma (Ψ x)

end GeneralLinearForms.CompletedLFunctionComparison
