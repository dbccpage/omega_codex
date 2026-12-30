import Gln.GaussianModel.Cohomology.Variety.Smooth
import Gln.GaussianModel.Ramanujan.Variety.Smooth.RegularAlong
import Gln.GaussianModel.Ramanujan.Variety.Smooth.Cotangent
import Gln.GaussianModel.Ramanujan.Variety.Smooth.VectorBundle

noncomputable section
namespace RamanujanBound.Variety
open TensorProduct

section
variable {k : Type} [CommRing k] (X : Variety k)

structure VectorField where
  deg : X.G
  val : Derivation k X.A X.A
  mem {g : X.G} {a : X.A} : a ∈ X.deg g → val a ∈ X.deg (g + deg)

variable {X}

def Form.Transversal (f : X.Form) : Prop := ∀ x : X.Point, f.val ∈ x.ideal → ∃ D : X.VectorField, D.val f.val ∉ x.ideal

variable (K : Type) [CommRing K] [Algebra k K]

def extendDerivation {A : Type} [CommRing A] [Algebra k A] (D : Derivation k A A) : Derivation K (K ⊗[k] A) (K ⊗[k] A) :=
  .mk' (D.toLinearMap.baseChange K) fun x y => by
    induction x using TensorProduct.inductionOn with
    | add _ _ a b => simp only [add_mul, map_add, a, b, smul_eq_mul]; ring
    | tmul c a =>
      induction y using TensorProduct.inductionOn with
      | add _ _ a b => simp only [mul_add, map_add, a, b, smul_eq_mul]; ring
      | tmul d b => simp [tmul_add, mul_comm]

def VectorField.extend (D : X.VectorField) : (X.extend K).VectorField where
  deg := D.deg
  val := extendDerivation K D.val
  mem {g _} m := (Submodule.span_le (p := ((X.deg (g + D.deg : X.G)).baseChange K).comap (D.val.toLinearMap.baseChange K))).2
    (by rintro _ ⟨a, h, rfl⟩; exact Submodule.tmul_mem_baseChange_of_mem 1 (D.mem h)) ((Submodule.baseChange_eq_span ..).le m)

@[simp] theorem VectorField.extend_val (D : X.VectorField) (a : X.A) :
    (D.extend K).val ((X.extendMap K).ring a) = (X.extendMap K).ring (D.val a) := rfl

theorem Form.Transversal.extend {f : X.Form} (h : f.Transversal) : ((X.extendMap K).form f).Transversal := fun _ m =>
  have ⟨D, n⟩ := h _ (((X.extendMap K).mem_pt f.mem).2 m)
  ⟨D.extend K, ((X.extendMap K).mem_pt (D.mem f.mem)).not.1 n⟩

theorem Point.exists_vectorFields [X.Projective] [h : X.IsSmooth] (x : X.Point) {M : Type} [AddCommGroup M] [Module X.A M] [Module k M]
    [IsScalarTower k X.A M] (δ : Derivation k X.A M) :
    ∃ s : X.Form, s.val ∉ x.ideal ∧ ∃ (n : ℕ) (D : Fin n → X.VectorField) (m : Fin n → M), ∀ a, s.val • δ a = ∑ i, (D i).val a • m i := by
  have : Module.Finite X.A X.differentials := inferInstanceAs (Module.Finite X.A Ω[X.A⁄k])
  obtain ⟨s, n, ⟨F⟩⟩ := h.out.flatOn_differentials.exists_frame (X.mem_zeros.2 (bot_le (a := x.ideal)))
  refine ⟨s, n, _, fun i => ⟨_, (F.coord i).compDer (KaehlerDifferential.D k X.A), fun m => F.coord_mem i _ _ (X.D_mem m)⟩,
    fun i => δ.liftKaehlerDifferential (F.vec i), fun a => ?_⟩
  simpa using congrArg δ.liftKaehlerDifferential (F.sum_coord (KaehlerDifferential.D k X.A a)).symm

end

namespace Form.Transversal

variable {k : Type} [Field k] {X : Variety k} [X.Projective] [X.IsSmooth] {f : X.Form} (h : f.Transversal) {d : ℕ}
include h

theorem isSmooth : (X.cut (.span {f.val})).IsSmooth := by
  refine ⟨Ideal.map_bot (f := (X.cutMap (.span {f.val})).ring) ▸ SmoothAlong.cut f (fun x _ => X.isSmooth_iff.1 ‹_› x) fun x _ m => ?_⟩
  obtain ⟨D, n⟩ := h x m
  exact ⟨(Algebra.linearMap X.A _).compDer D.val, Ideal.algebraMap_residueField_eq_zero.not.2 n⟩

omit [X.Projective] [X.IsSmooth] in
theorem ne_zero (x : X.Point) : algebraMap X.A x.Ring f.val ≠ 0 := fun z => by
  obtain ⟨⟨b, n⟩, e⟩ := (IsLocalization.map_eq_zero_iff x.ideal.primeCompl _ _).1 z
  have m : f.val ∈ x.ideal := (x.isPrime.mem_or_mem_of_mul_eq_zero e).resolve_left n
  obtain ⟨D, r⟩ := h x m
  have := congrArg D.val e
  simp only [Derivation.leibniz, map_zero, smul_eq_mul] at this
  exact x.isPrime.mul_notMem n r ((Ideal.add_mem_iff_left _ (x.ideal.mul_mem_right _ m)).1 (this ▸ zero_mem _))

theorem injOn : X.InjOn .univ (LinearMap.lsmul X.A X.A f.val) := injOn_iff.2 fun x _ a e => by
  have := (IsSmooth.out (X := X)).regular.isDomain (X.mem_zeros.2 bot_le) (le_refl x)
  obtain ⟨b, e⟩ := (IsLocalization.map_eq_zero_iff x.ideal.primeCompl x.Ring a).1 <| by
    simpa [h.ne_zero x] using congrArg (algebraMap X.A x.Ring) e
  exact ⟨b, b.2, e⟩

theorem regularSeq : X.RegularSeq X.A [f.val] := regularSeq_singleton.2 h.injOn

theorem notMem {x : X.Point} (m : IsMin x) : f.val ∉ x.ideal := fun e => by
  have := (IsSmooth.out (X := X)).regular.isDomain (X.mem_zeros.2 bot_le) (le_refl x)
  have := RingHom.ker_isPrime (algebraMap X.A x.Ring)
  have l : RingHom.ker (algebraMap X.A x.Ring) ≤ x.ideal := fun a z =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff x.Ring x.ideal a).1 (Set.mem_of_eq_of_mem (RingHom.mem_ker.1 z) (Ideal.zero_mem _))
  exact h.ne_zero x (core_le (I := RingHom.ker _) (m (b := .of _ fun i => x.relevant (i.trans l)) (core_le.trans l) e))

theorem pureDim (p : X.PureDim (d + 1)) : (X.cut (.span {f.val})).PureDim d := .of_exists fun y => by
  obtain ⟨x, l, m⟩ := ((X.cutMap _).pt y).exists_isMin_le
  obtain ⟨z, a, b, c, e⟩ := Point.krull_one f l ((X.range_pt_cut _).le ⟨y, rfl⟩ (Ideal.mem_span_singleton_self _))
  have := Point.dim_lt (a.lt_of_ne fun e => h.notMem m (e ▸ c))
  obtain ⟨z, rfl⟩ := (X.range_pt_cut (.span {f.val})).ge (X.mem_zeros.2 ((Ideal.span_singleton_le_iff_mem _).2 c))
  rw [p x m, dim_pt_cut] at this e
  exact ⟨z, (X.pt_cut_le _).1 b, by omega⟩

theorem notMem_of_pureDim (p : X.PureDim 0) (x : X.Point) : f.val ∉ x.ideal :=
  have ⟨y, l, m⟩ := x.exists_isMin_le
  Point.eq_of_dim_le l (by simp [p y m]) ▸ h.notMem m

theorem pureDim_pred (p : X.PureDim d) : (X.cut (.span {f.val})).PureDim (d - 1) := by
  cases d with
  | succ d => exact h.pureDim p
  | zero => exact fun y => (h.notMem_of_pureDim p _ ((X.range_pt_cut _).le ⟨y, rfl⟩ (Ideal.mem_span_singleton_self _))).elim

end Form.Transversal
end RamanujanBound.Variety
