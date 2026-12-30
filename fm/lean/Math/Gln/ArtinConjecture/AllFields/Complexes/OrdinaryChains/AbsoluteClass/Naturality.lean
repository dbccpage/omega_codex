import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.ConvolutionFunctions
import Gln.ArtinConjecture.AllFields.Chains.PullbackLemmas
noncomputable section
open scoped Classical
open Matrix Function
namespace ArtinAllFields.Cx.Ab
open Ch Lc
variable {p N : ℕ} {K R W W' : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W]
  [AddCommGroup W'] [Module R W'] {X : Side p K} {S : Set (Pl K)} {U₁ U₂ : Subgroup (GA K N)} {Φ : Mat K N N → R} {c : Ker N N K R} {la : (Af K)ˣ → R}
  {π : Submodule R (GA K N → W)} {b : GA K N → W}

theorem left_mem (g : GA K N) : b ∈ coef S U₂ π → (fun a => b (g * a)) ∈ coef S U₂ π := fun ⟨a, u, s, C, k, o⟩ =>
  ⟨fun x => by simpa only [mul_assoc] using a (g * x), fun v m x => by simpa only [mul_assoc] using u v m (g * x),
    (((IsTopologicalGroup.continuous_conj g).tendsto' 1 1 (by simp)).eventually s).mono fun x e a => by simpa [mul_assoc] using e (g * a),
    _, (Homeomorph.mulLeft (part Sᶜ g)).isCompact_preimage.2 k, fun a n => o _ (by rwa [map_mul])⟩

variable [Fact p.Prime] [Algebra ℤ_[p] R] (h : X.IsZetaDatum S U₁ U₂ Φ c la)
include h

theorem zker_mul_part_eq_finsum (hb : b ∈ coef S U₂ π) (a g y) :
    X.zetaKernel S U₂ Φ la b (a * part S g, y) = ∑ᶠ x : GA K N ⧸ U₂.map (part Sᶜ), Cv.term X S Φ la a y x.out • b (x.out * part S g) := by
  let E : Equiv.Perm (GA K N ⧸ U₂.map (part Sᶜ)) := Quotient.congr (.mulRight (part S g)) fun x x' => by
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]
    exact exists_congr fun u => by
      simp only [Equiv.coe_mulRight, eq_inv_mul_iff_mul_eq, Cv.off_comm (Cv.part_off u), mul_left_inj]
  rw [Cv.zetaKernel_eq_finsum]
  refine (finsum_eq_of_bijective E E.bijective fun x => ?_).symm
  obtain ⟨⟨_, u, hu, rfl⟩, k⟩ := QuotientGroup.mk_out_eq_mul (U₂.map (part Sᶜ)) (x.out * part S g)
  rw [show E x = QuotientGroup.mk (x.out * part S g) from congrArg E x.out_eq.symm, k,
    Cv.term_inv X h.lev h.cls.unram h.lv₂ (by simpa using h.inv 1 (one_mem _)) _ _ u hu, hb.2.1 u hu]
  refine congrArg (· • _) (if_congr ?_ ?_ rfl)
  · simp only [Units.val_mul, ← mul_assoc, ← smul_mul_assoc, Units.mul_left_inj]
  simp only [Side.orientationGenerator, map_mul, mul_pow, mul_div_mul_right_eq_div, _root_.mul_inv_rev, ← map_inv]
  congr 2
  exact mat_ext fun v => by by_cases m : v ∈ S <;> simp [map_idem_smul, map_part, m, -coe_units_inv, -map_inv]

theorem slice_nat {φ : (GA K N → W) → W'} (lin : LinOn (coef S U₂ π) (locOp S φ)) (hb : b ∈ coef S U₂ π) (n : (SubspaceFlagVertex K N → Set (GA K N)) → ℤ) (a y) :
    locOp S φ (fun a => n (X.zetaLattice S U₁ · (a, y)) • X.zetaKernel S U₂ Φ la b (a, y)) a = n (X.zetaLattice S U₁ · (a, y)) • X.zetaKernel S U₂ Φ la (locOp S φ b) (a, y) := by
  have l j g : X.zetaLattice S U₁ j (a * part S g, y) = X.zetaLattice S U₁ j (a, y) := by simp [Side.zetaLattice, part_part]
  obtain ⟨C, c, o⟩ := hb.2.2.2
  obtain ⟨T, hT⟩ := (Cv.fin_cosets (S := S) h.lv₂ c (idem S • (y * a.val))).exists_finset
  have su x g (n : Cv.term X S Φ la a y (Quotient.out x) ≠ 0) (n' : b (x.out * part S g) ≠ 0) :=
    (hT x).2 ⟨by_contra fun k => n (if_neg k), by_contra fun k => n' (o _ (by simpa [part_part] using k))⟩
  have m (x : GA K N) := Submodule.smul_mem _ (Cv.term X S Φ la a y x) (left_mem x hb)
  trans locOp S φ (n (X.zetaLattice S U₁ · (a, y)) • ∑ x ∈ T, Cv.term X S Φ la a y x.out • fun g => b (x.out * g)) 1
  · refine congrArg φ (funext fun g => ?_)
    simp only [l, zker_mul_part_eq_finsum h hb, Pi.smul_apply, Finset.sum_apply, one_mul]
    exact congrArg _ (finsum_eq_sum_of_support_subset _ fun x n => su x g (left_ne_zero_of_smul n) (right_ne_zero_of_smul n))
  rw [Pl.lin_zsmul lin _ (sum_mem fun _ _ => m _), Pl.lin_sum lin fun _ _ => m _, Cv.zetaKernel_eq_finsum, finsum_eq_sum_of_support_subset (s := T)]
  · simp only [lin.smul _ _ (left_mem _ hb)]; simp [locOp]
  exact fun x n => by_contra fun k => right_ne_zero_of_smul n
    ((congrArg φ (funext fun g => not_not.1 (mt (su x g (left_ne_zero_of_smul n)) k))).trans (congrFun lin.zero 1))

end ArtinAllFields.Cx.Ab
