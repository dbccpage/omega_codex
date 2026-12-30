import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.UniversalProperty

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.RootsOfUnityAffineGroup₂

open AbsoluteGrothendieck.FreeProPHodgeTateWeights Topology Filter

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def rootsOfUnityAffineGroup (n : ℕ) : Type := ℂ_[p] × rootsOfUnity (p ^ n) ℂ_[p]

variable {p} {n : ℕ}

abbrev rootOfUnityVal (u : rootsOfUnity (p ^ n) ℂ_[p]) : ℂ_[p] := ((u : ℂ_[p]ˣ) : ℂ_[p])

theorem rootOfUnityVal_mul (u v : rootsOfUnity (p ^ n) ℂ_[p]) :
    rootOfUnityVal (u * v) = rootOfUnityVal u * rootOfUnityVal v := rfl

theorem rootOfUnityVal_one : rootOfUnityVal (1 : rootsOfUnity (p ^ n) ℂ_[p]) = 1 := rfl

theorem rootOfUnityVal_inv_mul (u : rootsOfUnity (p ^ n) ℂ_[p]) :
    rootOfUnityVal u⁻¹ * rootOfUnityVal u = 1 :=
  Units.inv_mul (u : ℂ_[p]ˣ)

instance : Mul (rootsOfUnityAffineGroup p n) :=
  ⟨fun x y => ((x.1 + rootOfUnityVal x.2 * y.1, x.2 * y.2) : ℂ_[p] × rootsOfUnity (p ^ n) ℂ_[p])⟩

instance : One (rootsOfUnityAffineGroup p n) := ⟨((0, 1) : ℂ_[p] × rootsOfUnity (p ^ n) ℂ_[p])⟩

instance : Inv (rootsOfUnityAffineGroup p n) :=
  ⟨fun x => ((-(rootOfUnityVal x.2⁻¹ * x.1), x.2⁻¹) : ℂ_[p] × rootsOfUnity (p ^ n) ℂ_[p])⟩

theorem rootsOfUnityAffineGroup_mul_fst (x y : rootsOfUnityAffineGroup p n) : (x * y).1 = x.1 + rootOfUnityVal x.2 * y.1 := rfl
theorem rootsOfUnityAffineGroup_mul_snd (x y : rootsOfUnityAffineGroup p n) : (x * y).2 = x.2 * y.2 := rfl
theorem rootsOfUnityAffineGroup_one_fst : (1 : rootsOfUnityAffineGroup p n).1 = 0 := rfl
theorem rootsOfUnityAffineGroup_one_snd : (1 : rootsOfUnityAffineGroup p n).2 = 1 := rfl
theorem rootsOfUnityAffineGroup_inv_fst (x : rootsOfUnityAffineGroup p n) : x⁻¹.1 = -(rootOfUnityVal x.2⁻¹ * x.1) := rfl
theorem rootsOfUnityAffineGroup_inv_snd (x : rootsOfUnityAffineGroup p n) : x⁻¹.2 = x.2⁻¹ := rfl

theorem rootsOfUnityAffineGroup_ext {x y : rootsOfUnityAffineGroup p n} (h1 : x.1 = y.1) (h2 : x.2 = y.2) : x = y :=
  Prod.ext h1 h2

instance : Group (rootsOfUnityAffineGroup p n) := Group.ofLeftAxioms
  (fun x y z => rootsOfUnityAffineGroup_ext (by
      simp only [rootsOfUnityAffineGroup_mul_fst, rootsOfUnityAffineGroup_mul_snd, rootOfUnityVal_mul]; ring)
    (mul_assoc x.2 y.2 z.2))
  (fun x => rootsOfUnityAffineGroup_ext (by simp only [rootsOfUnityAffineGroup_mul_fst, rootsOfUnityAffineGroup_one_fst, rootsOfUnityAffineGroup_one_snd, rootOfUnityVal_one]; ring)
    (one_mul x.2))
  (fun x => rootsOfUnityAffineGroup_ext (by
      simp only [rootsOfUnityAffineGroup_mul_fst, rootsOfUnityAffineGroup_inv_fst, rootsOfUnityAffineGroup_inv_snd, rootsOfUnityAffineGroup_one_fst]
      linear_combination (-x.1) * rootOfUnityVal_inv_mul x.2 + x.1 * rootOfUnityVal_inv_mul x.2)
    (inv_mul_cancel x.2))

instance : TopologicalSpace (rootsOfUnityAffineGroup p n) :=
  inferInstanceAs (TopologicalSpace (ℂ_[p] × rootsOfUnity (p ^ n) ℂ_[p]))

instance : T2Space (rootsOfUnityAffineGroup p n) :=
  inferInstanceAs (T2Space (ℂ_[p] × rootsOfUnity (p ^ n) ℂ_[p]))

instance : TotallyDisconnectedSpace (rootsOfUnityAffineGroup p n) :=
  inferInstanceAs (TotallyDisconnectedSpace (ℂ_[p] × rootsOfUnity (p ^ n) ℂ_[p]))

theorem continuous_rootOfUnityVal :
    Continuous (fun u : rootsOfUnity (p ^ n) ℂ_[p] => rootOfUnityVal u) :=
  continuous_of_discreteTopology

instance : ContinuousMul (rootsOfUnityAffineGroup p n) := ⟨by
  have hm : Continuous (fun q : rootsOfUnity (p ^ n) ℂ_[p] × rootsOfUnity (p ^ n) ℂ_[p] =>
      q.1 * q.2) := continuous_of_discreteTopology
  exact (Continuous.fst (continuous_fst (X := rootsOfUnityAffineGroup p n) (Y := rootsOfUnityAffineGroup p n))).add
    ((continuous_rootOfUnityVal.comp (Continuous.snd continuous_fst)).mul
      (Continuous.fst continuous_snd)) |>.prodMk
    (hm.comp ((Continuous.snd continuous_fst).prodMk (Continuous.snd continuous_snd)))⟩

instance : ContinuousInv (rootsOfUnityAffineGroup p n) := ⟨by
  have hi : Continuous (fun u : rootsOfUnity (p ^ n) ℂ_[p] => u⁻¹) :=
    continuous_of_discreteTopology
  exact ((continuous_rootOfUnityVal.comp (hi.comp (Continuous.snd (continuous_id (X := rootsOfUnityAffineGroup p n))))).mul
    (Continuous.fst continuous_id)).neg.prodMk (hi.comp (Continuous.snd continuous_id))⟩

instance : IsTopologicalGroup (rootsOfUnityAffineGroup p n) := {}

theorem rootsOfUnityAffineGroup_pow_snd (x : rootsOfUnityAffineGroup p n) (m : ℕ) : (x ^ m).2 = x.2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ, rootsOfUnityAffineGroup_mul_snd, ih, pow_succ]

theorem rootsOfUnityAffineGroup_pow_fst_of_snd_eq_one (y : rootsOfUnityAffineGroup p n) (hy : y.2 = 1) (m : ℕ) :
    (y ^ m).1 = (m : ℂ_[p]) * y.1 := by
  induction m with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul]; rfl
  | succ m ih =>
    rw [pow_succ, rootsOfUnityAffineGroup_mul_fst, ih, rootsOfUnityAffineGroup_pow_snd, hy, one_pow, rootOfUnityVal_one]
    push_cast; ring

theorem padicComplex_norm_prime_lt_one₅ : ‖(p : ℂ_[p])‖ < 1 := by
  have h := PadicComplex.norm_extends' (p := p) (p : ℚ_[p])
  simp at h
  rw [h]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.RootsOfUnityAffineGroup₂
