import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LevelData.CellAction

open Matrix Fintype
noncomputable section
namespace HeightLimitLattices.Stg
open AbcFoundations HCone

variable {n m J N₀ : ℕ} [NeZero N₀] {Mb : CommutatorLevel m → ℕ}
def top (b : Bool) (Z : Idx n m → ZMod N₀) (w : Fin m → Fin n) : ZMod N₀ := Z ⟨(b, Fin.last m), w⟩
abbrev Low (n m : ℕ) := Σ q : Bool × Fin m, CommutatorLevelWord n m (q.1, q.2.castSucc)
def low (hM : ∀ p, Mb p ∣ N₀) (Z : Idx n m → ZMod N₀) (ρ : Low n m) : Fin (N₀ / Mb (ρ.1.1, ρ.1.2.castSucc)) :=
  hi (hM _) (Z ⟨(ρ.1.1, ρ.1.2.castSucc), ρ.2⟩)
theorem idx_cases {p : Idx n m → Prop} (h₁ : ∀ w, p ⟨(true, Fin.last m), w⟩) (h₂ : ∀ w, p ⟨(false, Fin.last m), w⟩)
    (h₃ : ∀ ρ : Low n m, p ⟨(ρ.1.1, ρ.1.2.castSucc), ρ.2⟩) (ρ) : p ρ := by
  obtain ⟨⟨b, i⟩, w⟩ := ρ
  induction i using Fin.lastCases with
  | last => cases b; exacts [h₂ w, h₁ w]
  | cast i => exact h₃ ⟨(b, i), w⟩
theorem unif_top (hM : ∀ p, Mb p ∣ N₀) :
    Unif fun ω : CellActionSpace Mb n J N₀ => (top true ω.1, top false ω.1, low hM ω.1) := by
  have bij : Function.Bijective fun Z : Idx n m → ZMod N₀ => ((top true Z, top false Z, low hM Z),
      fun ρ : Low n m => lo (hM (ρ.1.1, ρ.1.2.castSucc)) (Z ⟨(ρ.1.1, ρ.1.2.castSucc), ρ.2⟩)) := by
    refine ⟨fun Z Z' e => funext (idx_cases ?_ ?_ fun ρ => ?_), fun ⟨⟨E, Y, h⟩, l⟩ => ?_⟩
    · exact congrFun (congrArg (·.1.1) e)
    · exact congrFun (congrArg (·.1.2.1) e)
    · exact eq_of_hi_lo (congrArg (fun p => (p.1.2.2 ρ : ℕ)) e) (congrArg (fun p => (p.2 ρ : ℕ)) e)
    · refine ⟨fun ρ => Fin.lastCases (motive := fun i => (Fin i → Fin n) → ZMod N₀) (cond ρ.1.1 E Y)
        (fun i w => (digits (hM (ρ.1.1, i.castSucc))).symm (h ⟨(ρ.1.1, i), w⟩, l ⟨(ρ.1.1, i), w⟩)) ρ.1.2 ρ.2, ?_⟩
      refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_ <;> funext ρ
      · simp only [top, Fin.lastCases_last]; rfl
      · simp only [top, Fin.lastCases_last]; rfl
      · simp only [low, Fin.lastCases_castSucc]
        exact congrArg Prod.fst ((digits _).apply_symm_apply _)
      · simp only [Fin.lastCases_castSucc]
        exact congrArg Prod.snd ((digits _).apply_symm_apply _)
  exact (unif_fst.comp_bij bij).fst
theorem cl_iff (hM : ∀ p, Mb p ∣ N₀) (Z Z' : Idx n m → ZMod N₀) : cl Mb Z = cl Mb Z' ↔
    (cell (fun _ => Mb (true, Fin.last m)) (top true Z), cell (fun _ => Mb (false, Fin.last m)) (top false Z), low hM Z) =
    (cell (fun _ => Mb (true, Fin.last m)) (top true Z'), cell (fun _ => Mb (false, Fin.last m)) (top false Z'),
      low hM Z') := by
  refine ⟨fun e => Prod.ext ?_ (Prod.ext ?_ ?_), fun e => funext (idx_cases ?_ ?_ fun ρ => ?_)⟩
  · exact funext fun w => congrFun e ⟨(true, Fin.last m), w⟩
  · exact funext fun w => congrFun e ⟨(false, Fin.last m), w⟩
  · exact funext fun ρ => Fin.ext (congrFun e ⟨(ρ.1.1, ρ.1.2.castSucc), ρ.2⟩)
  · exact congrFun (congrArg (·.1) e)
  · exact congrFun (congrArg (·.2.1) e)
  · exact congrArg (fun p => (p.2.2 ρ : ℕ)) e

def yy (Ψ : (Fin m → Fin n) → ZMod N₀) (Z : Idx n m → ZMod N₀) : ZMod N₀ := ∑ ρ, Ψ ρ * top false Z ρ
def ee (e Ψ : (Fin m → Fin n) → ZMod N₀) (Z : Idx n m → ZMod N₀) (ρ : Fin m → Fin n) : ZMod N₀ :=
  top true Z ρ - e ρ * yy Ψ Z
theorem ς_inv (hM : ∀ p, Mb p ∣ N₀) (e Ψ : (Fin m → Fin n) → ZMod N₀) (Z : Idx n m → ZMod N₀) :
    top true (((ςU e Ψ)⁻¹).1 *ᵥ Z) = ee e Ψ Z ∧ top false (((ςU e Ψ)⁻¹).1 *ᵥ Z) = top false Z ∧
      low hM (((ςU e Ψ)⁻¹).1 *ᵥ Z) = low hM Z := by
  have h := sh_inv_mulVec (W := CommutatorLevelWord n m) top_ne (vecMulVec e Ψ) Z
  refine ⟨funext fun w => (congrFun h _).trans ?_, funext fun w => (congrFun h _).trans ?_,
    funext fun ρ => congrArg (hi _) ((congrFun h _).trans ?_)⟩
  · refine congrArg (fun t : ZMod N₀ => top true Z w - t) ((inc_mulVec_same (W := CommutatorLevelWord n m) (true, Fin.last m) _ w).trans ?_)
    change ∑ ρ : Fin m → Fin n, e w * Ψ ρ * top false Z ρ = _
    simp only [yy, Finset.mul_sum, mul_assoc]
  · exact sub_eq_self.2 (inc_mulVec_ne (W := CommutatorLevelWord n m) top_ne _ w)
  · exact sub_eq_self.2 (inc_mulVec_ne (W := CommutatorLevelWord n m)
      (fun t => (Fin.castSucc_lt_last _).ne (congrArg Prod.snd t)) _ ρ.2)
omit [NeZero N₀] in
theorem top_Θ (g : (Matrix (Fin n) (Fin n) (ZMod N₀))ˣ) (b : Bool) (Z : Idx n m → ZMod N₀) :
    top b ((ΘU m g).1 *ᵥ Z) = tens m g.1 *ᵥ top b Z :=
  funext fun w => bd_mulVec (W := CommutatorLevelWord n m) (fun p => tens p.2 g.1) Z (b, Fin.last m) w
def piF (e Ψ : (Fin m → Fin n) → ZMod N₀) (M M' : ℕ) (Z : Idx n m → ZMod N₀) : ((Fin m → Fin n) → ℕ) × ℕ :=
  (fun ρ => res M (ee e Ψ Z ρ), res M' (yy Ψ Z))
theorem piF_Θ (g : (Matrix (Fin n) (Fin n) (ZMod N₀))ˣ) {e e' Ψ : (Fin m → Fin n) → ZMod N₀} {u : (ZMod N₀)ˣ}
    (h : Ψ ᵥ* tens m g.1 = fun w => u.1 * Ψ w) (h' : tens m g.1 *ᵥ e' = fun w => u.1 * e w) {M M' : ℕ} (hM : M ∣ N₀)
    (hM' : M' ∣ N₀) (Z Z' : Idx n m → ZMod N₀) : piF e Ψ M M' ((ΘU m g).1 *ᵥ Z) = piF e Ψ M M' ((ΘU m g).1 *ᵥ Z') ↔
      piF e' Ψ M M' Z = piF e' Ψ M M' Z' := by
  have hy (Z : Idx n m → ZMod N₀) : yy Ψ ((ΘU m g).1 *ᵥ Z) = u.1 * yy Ψ Z := by
    change Ψ ⬝ᵥ top false _ = _
    rw [top_Θ, dotProduct_mulVec, h]
    simp only [dotProduct, yy, Finset.mul_sum, mul_assoc]
  have he (Z : Idx n m → ZMod N₀) : ee e Ψ ((ΘU m g).1 *ᵥ Z) = tens m g.1 *ᵥ ee e' Ψ Z := by
    have : ee e' Ψ Z = top true Z - yy Ψ Z • e' := by ext; simp [ee, mul_comm]
    rw [this, mulVec_sub, mulVec_smul, h']
    ext ρ
    simp only [ee, hy, top_Θ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hT : tens m (g⁻¹).1 * tens m g.1 = 1 := by rw [← tens_mul, Units.inv_mul, tens_one]
  simp only [piF, Prod.mk.injEq, hy, he, res_unit hM', res_mulVec_iff hM hT]

theorem boxSum_congr {X : Type} [MetricSpace X] [Hadamard X] [HCone X] {x y : ℕ → X} {k : ℕ} (h : ∀ i < k, x i = y i) :
    boxSum x k = boxSum y k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [boxSum, boxSum, h k k.lt_succ_self, ih fun i hi => h i (hi.trans k.lt_succ_self)]

variable {A : Arith} (Ps : PartitionPartySystem A (CellActionSpace Mb n J N₀))
theorem last_eq (hM : ∀ p, Mb p ∣ N₀) (g : (Matrix (Fin n) (Fin n) (ZMod N₀))ˣ) {e e' Ψ : (Fin m → Fin n) → ZMod N₀}
    {u : (ZMod N₀)ˣ} (h : Ψ ᵥ* tens m g.1 = fun w => u.1 * Ψ w) (h' : tens m g.1 *ᵥ e' = fun w => u.1 * e w)
    {M M' : ℕ → ℕ} {I : ℕ} (hd : ∀ i < I, M i ∣ N₀ ∧ M' i ∣ N₀) :
    dist (A.mv (Ps.π (affinePermOnPairs (ev Mb N₀) (lin (ΘU m g)))) (Ps.F (cK Mb n J N₀)) ⊞₂
        boxSum (fun i => Ps.F (Setoid.ker fun ω => piF e Ψ (M i) (M' i) ω.1)) I)
      (A.mv (Ps.π (affinePermOnPairs (ev Mb N₀) (lin (ςU e Ψ) * lin (ΘU m g)))) (Ps.F (cK Mb n J N₀)) ⊞₂
        boxSum (fun i => Ps.F (Setoid.ker fun ω => piF e Ψ (M i) (M' i) ω.1)) I) =
    dist (Ps.F (Setoid.ker fun ω => (cell (fun _ => Mb (true, Fin.last m)) (top true ω.1),
          cell (fun _ => Mb (false, Fin.last m)) (top false ω.1), low hM ω.1)) ⊞₂
        boxSum (fun i => Ps.F (Setoid.ker fun ω => piF e' Ψ (M i) (M' i) ω.1)) I)
      (Ps.F (Setoid.ker fun ω => (cell (fun _ => Mb (true, Fin.last m)) (ee e' Ψ ω.1),
          cell (fun _ => Mb (false, Fin.last m)) (top false ω.1), low hM ω.1)) ⊞₂
        boxSum (fun i => Ps.F (Setoid.ker fun ω => piF e' Ψ (M i) (M' i) ω.1)) I) := by
  have e₁ : boxSum (fun i => Ps.F (Setoid.ker fun ω => piF e Ψ (M i) (M' i) ω.1)) I =
      A.mv (Ps.π (affinePermOnPairs (ev Mb N₀) (lin (ΘU m g))))
        (boxSum (fun i => Ps.F (Setoid.ker fun ω => piF e' Ψ (M i) (M' i) ω.1)) I) := by
    rw [mv_boxSum]
    refine boxSum_congr fun i hi => ?_
    rw [Ps.mv, comap_lin]
    refine congrArg Ps.F (ker_eq_ker fun x y => ?_)
    rw [← piF_Θ g h h' (hd i hi).1 (hd i hi).2, mulVec_mulVec, mulVec_mulVec, Units.mul_inv, one_mulVec, one_mulVec]
  rw [e₁, ← lin_mul, ← Θ_ς g h h', lin_mul, map_mul, map_mul, A.mv_mul, ← A.mv_box, ← A.mv_box,
    (A.isometry_mv _).dist_eq, Ps.mv, comap_lin]
  congr 3
  · exact ker_eq_ker fun x y => cl_iff hM _ _
  · refine ker_eq_ker fun x y => ?_
    rw [cl_iff hM]
    simp only [ς_inv hM]
end HeightLimitLattices.Stg
