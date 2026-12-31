import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.TorsionPoints.EndomorphismFixedPoints
import Mathlib.GroupTheory.Sylow

namespace AbsoluteGrothendieck.PicTorsionPairing
variable {A : Type} [AddCommGroup A]

def cgC (A : Type) [AddCommGroup A] (l i : ℕ) : AddSubgroup A :=
  chT A l ⊓ (nsmulAddMonoidHom (l ^ i) : A →+ A).range

theorem cg_rec (l i : ℕ) : Nat.card (chT A (l ^ (i + 1))) = Nat.card (cgC A l i) * Nat.card (chT A (l ^ i)) := by
  have e : chT A (l ^ (i + 1)) = (chT A l).comap (nsmulAddMonoidHom (l ^ i) : A →+ A) := by
    ext x
    rw [mem_nsmul_torsion_iff, pow_succ', mul_smul]
    rfl
  rw [e, cg_comap]
  rfl

theorem cg_anti (l i t : ℕ) : cgC A l (i + t) ≤ cgC A l i := by
  rintro _ ⟨h, y, rfl⟩
  exact ⟨h, l ^ t • y, by simp [pow_add, mul_smul]⟩

theorem rank_of_fixed_point_growth : Grp_Cut := by
  intro A _ l d j₀ φ hφ hl hj hF hT hle hd
  have : Fact l.Prime := ⟨hl⟩
  have hT1 : Finite (chT A l) := hT
  have hC : ∀ i : ℕ, Finite (cgC A l i) := fun i =>
    Finite.of_injective _ (AddSubgroup.inclusion_injective (inf_le_left : cgC A l i ≤ chT A l))
  have hpos : ∀ i : ℕ, 0 < Nat.card (chT A (l ^ i)) := fun i => by
    induction i with
    | zero => rw [← ncard_nsmul_eq_zero_eq_card_torsion]; simp
    | succ i ih => rw [cg_rec]; exact Nat.mul_pos Nat.card_pos ih
  have hfin : ∀ i : ℕ, Finite (chT A (l ^ i)) := fun i => Nat.finite_of_card_ne_zero (hpos i).ne'
  have hinj : Function.Injective (φ ^ j₀ : AddMonoid.End A) := by
    rw [AddMonoid.End.coe_pow]; exact hφ.iterate j₀
  obtain ⟨j, j1, j2⟩ := cg_per hinj (l ^ 2)
  rw [← pow_mul] at j2
  let U : ℕ → AddSubgroup A := fun r => AddMonoidHom.eqLocus (φ ^ r : AddMonoid.End A) (AddMonoidHom.id A)
  have hU : ∀ r : ℕ, 1 ≤ r → Finite (U r) := hF
  have h0 := hU (j₀ * j) (Nat.mul_pos hj j1)
  have key : ∀ i : ℕ, l ^ (d * i) ≤ Nat.card (U (j₀ * j)) * Nat.card (chT A (l ^ i)) := fun i => by
    have h1 := hU (j₀ * j * l ^ i) (Nat.mul_pos (Nat.mul_pos hj j1) (pow_pos hl.pos i))
    obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime (G := Multiplicative (U (j₀ * j * l ^ i))) l (hd j i j1)
    have h2 := cg_comap (nsmulAddMonoidHom (l ^ i) : A →+ A) (U (j₀ * j))
    have h3 : Finite (U (j₀ * j) ⊓ (nsmulAddMonoidHom (l ^ i) : A →+ A).range : AddSubgroup A) :=
      Finite.of_injective _ (AddSubgroup.inclusion_injective inf_le_left)
    have h4 : Finite ((U (j₀ * j)).comap (nsmulAddMonoidHom (l ^ i) : A →+ A)) :=
      Nat.finite_of_card_ne_zero (by rw [h2]; exact (Nat.mul_pos Nat.card_pos (hpos i)).ne')
    let m : K → (U (j₀ * j)).comap (nsmulAddMonoidHom (l ^ i) : A →+ A) := fun x => ⟨(Multiplicative.toAdd x.1).1, by
      have h5 : l ^ (d * i) • ((Multiplicative.toAdd x.1).1 : A) = 0 := by
        have h6 := pow_card_eq_one' (x := x)
        rw [hK] at h6
        exact congrArg (fun y : K => ((Multiplicative.toAdd y.1).1 : A)) h6
      have h7 : (φ ^ (j₀ * j * l ^ i)) (Multiplicative.toAdd x.1).1 = (Multiplicative.toAdd x.1).1 :=
        (Multiplicative.toAdd x.1).2
      rw [pow_mul] at h7
      exact cg_iter j2 i _ h5 h7⟩
    have hm : Function.Injective m := fun a b h =>
      Subtype.ext (Multiplicative.toAdd.injective (Subtype.ext (congrArg (fun y => (y.1 : A)) h)))
    rw [← hK]
    refine (Nat.card_le_card_of_injective m hm).trans ?_
    rw [h2]
    exact Nat.mul_le_mul_right _ (AddSubgroup.card_le_of_le inf_le_left)
  have hc : ∀ i : ℕ, l ^ d ≤ Nat.card (cgC A l i) := fun i => by
    by_contra h
    obtain ⟨M, hM⟩ : ∃ M : ℕ, l ^ d = M + 1 := ⟨l ^ d - 1, by omega⟩
    have h1 : ∀ t : ℕ, Nat.card (chT A (l ^ (i + t))) ≤ Nat.card (chT A (l ^ i)) * M ^ t := fun t => by
      induction t with
      | zero => simp
      | succ t ih =>
        have h2 : Nat.card (cgC A l (i + t)) ≤ M := (AddSubgroup.card_le_of_le (cg_anti l i t)).trans (by omega)
        rw [← add_assoc, cg_rec, pow_succ, ← mul_assoc, mul_comm]
        exact Nat.mul_le_mul ih h2
    refine cg_grow M (Nat.card (U (j₀ * j)) * Nat.card (chT A (l ^ i))) fun t => ?_
    rw [← hM, ← pow_mul, mul_assoc]
    exact ((Nat.pow_le_pow_right hl.pos (Nat.mul_le_mul_left d (Nat.le_add_left t i))).trans (key (i + t))).trans
      (Nat.mul_le_mul_left _ (h1 t))
  have he : ∀ i : ℕ, cgC A l i = chT A l := fun i =>
    AddSubgroup.eq_of_le_of_card_ge inf_le_left (hle.trans (hc i))
  refine ⟨le_antisymm hle ((hc 0).trans (by rw [he]; rfl)), fun m => ?_⟩
  induction m with
  | zero => intro x hx; exact ⟨0, by simpa using hx.symm⟩
  | succ m ih =>
    intro x hx
    rw [pow_succ', mul_smul] at hx
    obtain ⟨-, y, hy⟩ : l ^ m • x ∈ cgC A l (m + 1) := (he (m + 1)).ge (mem_nsmul_torsion_iff.2 hx)
    obtain ⟨z, hz⟩ := ih (x - l • y) (by rw [smul_sub, ← mul_smul, ← pow_succ, sub_eq_zero]; exact hy.symm)
    exact ⟨z + y, by rw [smul_add, hz, sub_add_cancel]⟩

end AbsoluteGrothendieck.PicTorsionPairing
