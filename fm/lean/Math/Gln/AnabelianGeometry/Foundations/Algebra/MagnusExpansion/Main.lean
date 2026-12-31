import Gln.AnabelianGeometry.Foundations.Algebra.MagnusExpansion.TruncatedGroupRing
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Algebra.GroupRingUnits.Evaluation
noncomputable section
open Classical PadicSections.G.FunctionFieldLanglands.GroupRingUnramifiedFrobenius MonoidAlgebra PadicSections.G.LengthDerivation PadicSections.G.GradedMonoid₂ PadicSections.G.TruncatedGroupRing PadicSections.G.Evaluation₅
namespace PadicSections.G.MagnusExpansionMain
variable (r : Fin 2 → ℕ)
def FreeMonoidProductGenerator (p : Σ i, Fin (r i)) : ∀ i, FreeMonoid (Fin (r i)) := Pi.mulSingle p.1 (FreeMonoid.of p.2)
def ln (w : ∀ i, FreeMonoid (Fin (r i))) : ℕ := ∑ i, (w i).length
theorem gd : Gd (ln r) (FreeMonoidProductGenerator r) := by
  refine ⟨fun a b => by simp [ln, Finset.sum_add_distrib, -Fin.sum_univ_two], fun p => ?_, fun w => ?_⟩
  · rw [ln, Finset.sum_eq_single p.1 (fun j _ hj => by simp [FreeMonoidProductGenerator, Pi.mulSingle_eq_of_ne hj]) (by simp)]; simp [FreeMonoidProductGenerator]
  · by_cases hw : w = 1
    · exact Or.inl hw
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hw
    have : ∀ v : FreeMonoid (Fin (r i)), v ≠ 1 → ∃ a t, v = FreeMonoid.of a * t := fun v => by
      induction v using FreeMonoid.inductionOn' with
      | one => simp
      | of_mul a t _ => exact fun _ => ⟨a, t, rfl⟩
    obtain ⟨a, t, e⟩ := this _ hi
    refine Or.inr ⟨⟨i, a⟩, Function.update w i t, funext fun j => ?_⟩
    by_cases hj : j = i
    · subst hj; simp [FreeMonoidProductGenerator, e]
    · simp [FreeMonoidProductGenerator, Pi.mulSingle_eq_of_ne hj, Function.update_of_ne hj]
theorem exM {B : Type} [Monoid B] (y : (Σ i, Fin (r i)) → B) (hy : ∀ p q, p.1 ≠ q.1 → Commute (y p) (y q)) :
    ∃ φ : (∀ i, FreeMonoid (Fin (r i))) →* B, ∀ p, φ (FreeMonoidProductGenerator r p) = y p := by
  refine ⟨MonoidHom.noncommPiCoprod (fun i => FreeMonoid.lift fun a => y ⟨i, a⟩) fun i j hij a b => ?_, fun p =>
    (MonoidHom.noncommPiCoprod_mulSingle _ _ _).trans (by simp)⟩
  induction a using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul a t ih =>
    rw [map_mul]
    refine Commute.mul_left ?_ ih
    clear ih
    induction b using FreeMonoid.inductionOn' with
    | one => simp
    | of_mul b s ih => rw [map_mul]; exact Commute.mul_right (by simpa using hy ⟨i, a⟩ ⟨j, b⟩ hij) ih
theorem exG {B : Type} [Group B] (y : (Σ i, Fin (r i)) → B) (hy : ∀ p q, p.1 ≠ q.1 → Commute (y p) (y q)) :
    ∃ φ : (∀ i, FreeGroup (Fin (r i))) →* B, ∀ p : Σ i, Fin (r i), φ (xg r p.1 p.2) = y p := by
  refine ⟨MonoidHom.noncommPiCoprod (fun i => FreeGroup.lift fun a => y ⟨i, a⟩) fun i j hij a b => ?_, fun p =>
    (MonoidHom.noncommPiCoprod_mulSingle _ _ _).trans (by simp)⟩
  induction a using CompatibilityTheory.FreeGroup.induction_on with
  | C1 => simp
  | inv_of a ih => rw [map_inv]; exact ih.inv_left
  | mul a t i1 i2 => rw [map_mul]; exact i1.mul_left i2
  | of a =>
    induction b using CompatibilityTheory.FreeGroup.induction_on with
    | C1 => simp
    | inv_of a ih => rw [map_inv]; exact ih.inv_right
    | mul a t i1 i2 => rw [map_mul]; exact i1.mul_right i2
    | of b => simpa using hy ⟨i, a⟩ ⟨j, b⟩ hij
end PadicSections.G.MagnusExpansionMain
namespace PadicSections.G
open PadicSections.G.MagnusExpansionMain
theorem mg_holds₃ : PadicSections.G.FunctionFieldLanglands.GroupRingUnramifiedFrobenius.MagnusExpansionExists := by
  intro l _ O _ _ si hU r n hn
  have := hU.1
  have h := gd r
  let I : Ideal (MonoidAlgebra O (∀ i, FreeMonoid (Fin (r i)))) :=
    { carrier := F O (ln r) (Sk n)
      zero_mem' := zero_mem _
      add_mem' := add_mem
      smul_mem' := fun a b hb => F_mul (S := Set.univ) (S' := Sk n) (U := Sk n) h.1 (fun a _ b hb => ⟨by have := hb.1; omega, by omega⟩) (Submodule.mul_mem_mul (F_univ a) hb) }
  have : I.IsTwoSided := ⟨fun b ha => F_mul (S := Sk n) (S' := Set.univ) (U := Sk n) h.1 (fun a ha b _ => ⟨by have := ha.1; omega, by omega⟩) (Submodule.mul_mem_mul ha (F_univ b))⟩
  let π := Ideal.Quotient.mkₐ O I
  have hk : ∀ z, π z = 0 ↔ z ∈ F O (ln r) (Sk n) := fun z => Ideal.Quotient.eq_zero_iff_mem
  have hu : ∀ p, IsUnit (1 + π (single (FreeMonoidProductGenerator r p) 1)) := fun p => IsNilpotent.isUnit_one_add ⟨n, by
    rw [← map_pow, hk, ← h.pow]; exact Submodule.pow_mem_pow _ (mem_F (S := Sk 1) ⟨(h.2.1 p).ge, by omega⟩) n⟩
  obtain ⟨m, hm⟩ := exG r (fun p => (hu p).unit) fun p q hpq => Commute.units_val_iff.1 (by
    have : Commute (π (single (FreeMonoidProductGenerator r p) 1)) (π (single (FreeMonoidProductGenerator r q) 1)) :=
      (single_commute_single (Pi.mulSingle_commute hpq _ _) (Commute.refl _)).map π
    exact (Commute.one_left _).add_left ((Commute.one_right _).add_right this))
  obtain ⟨φ, hφ⟩ := exM r (fun p => single (xg r p.1 p.2) (1 : O) - 1) fun p q hpq => by
    have : Commute (single (xg r p.1 p.2) (1 : O)) (single (xg r q.1 q.2) 1) :=
      single_commute_single (Pi.mulSingle_commute hpq _ _) (Commute.refl _)
    exact (this.sub_right (Commute.one_right _)).sub_left (Commute.one_left _)
  exact ⟨_, inferInstance, inferInstance, m, tg2 h hn π (Ideal.Quotient.mkₐ_surjective O I) (Submodule.ext hk) m _
    (fun p => by rw [hm]; rfl) closure_range_xg_eq_top φ hφ⟩
end PadicSections.G
