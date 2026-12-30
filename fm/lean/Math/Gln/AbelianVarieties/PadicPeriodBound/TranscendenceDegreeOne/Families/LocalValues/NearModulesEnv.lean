import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CoverFamilies.TriangularValues
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.JetsAtReading
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.GradingProjection
import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.PadicPoints.QuotientCardinality

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems JetModuleSystems.Vl JetModuleSystems.UltrafilterModuleSystem PP Classical
open MumfordTateTateForms.N (mx Tri)
open MumfordTateTateForms.LU (PadicSubfieldElementCondition)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {b : Base} {A : Arith} {dg : Degree A} {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] {W : BoundedHeightWordSystem dg b (cF K)}
  {io : K →+* ℂ_[p]} {r : ℕ → ℕ} {m : LevelwiseModuleStructure W.L} {o : Pw io r} {j : ℕ} {k : IntermediateField ℚ_[p] ℂ_[p]} {x y : ℂ_[p]}
  {ι κ σ ν μ S : Type} [Fintype ι] [Fintype κ] [Fintype σ] [Fintype ν] [Fintype μ] [DecidableEq ι] [DecidableEq κ] [DecidableEq σ] [DecidableEq ν] [DecidableEq μ] [CommRing S]
theorem mem_admissible_iff : x ∈ PadicFieldIntegerSubring k ↔ PadicSubfieldElementCondition k x := ⟨fun h => Subring.closure_induction (fun _ h => h) ⟨zero_mem _, by simp⟩ ⟨one_mem _, by simp⟩
  (fun _ _ _ _ a c => ⟨add_mem a.1 c.1, (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a.2 c.2)⟩) (fun _ _ a => ⟨neg_mem a.1, by simpa using a.2⟩)
  (fun _ _ _ _ a c => ⟨mul_mem a.1 c.1, by rw [norm_mul]; exact mul_le_one₀ a.2 (norm_nonneg _) c.2⟩) h, fun h => Subring.subset_closure h⟩
namespace Pw
variable (o j) in
def rd (x : ℂ_[p]) : o.O j := if h : x ∈ PadicFieldIntegerSubring (o.k j) then o.π j ⟨x, h⟩ else 0
theorem placeReduction_eq_projection (h : x ∈ PadicFieldIntegerSubring (o.k j)) : o.rd j x = o.π j ⟨x, h⟩ := dif_pos h
theorem placeReduction_mul (h : x ∈ PadicFieldIntegerSubring (o.k j)) (h' : y ∈ PadicFieldIntegerSubring (o.k j)) : o.rd j (x * y) = o.rd j x * o.rd j y := by rw [placeReduction_eq_projection h, placeReduction_eq_projection h', placeReduction_eq_projection (mul_mem h h'), ← map_mul]; rfl
theorem placeReduction_add (h : x ∈ PadicFieldIntegerSubring (o.k j)) (h' : y ∈ PadicFieldIntegerSubring (o.k j)) : o.rd j (x + y) = o.rd j x + o.rd j y := by rw [placeReduction_eq_projection h, placeReduction_eq_projection h', placeReduction_eq_projection (add_mem h h'), ← map_add]; rfl
@[simp] theorem residue_intCast₂ (a : ℤ) : o.rd j a = a := (placeReduction_eq_projection (intCast_mem _ a)).trans (map_intCast (o.π j) a)
@[simp] theorem placeReduction_zero : o.rd j 0 = 0 := by simpa using residue_intCast₂ (o := o) (j := j) 0
@[simp] theorem placeReduction_one : o.rd j 1 = 1 := by simpa using residue_intCast₂ (o := o) (j := j) 1
theorem placeReduction_prime_pow (n : ℕ) : o.rd j ((p : ℂ_[p]) ^ n) = (p : o.O j) ^ n := by simpa using residue_intCast₂ (o := o) (j := j) (p ^ n)
theorem placeReduction_sum {I : Type} {s : Finset I} {f : I → ℂ_[p]} (h : ∀ i, f i ∈ PadicFieldIntegerSubring (o.k j)) : o.rd j (∑ i ∈ s, f i) = ∑ i ∈ s, o.rd j (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s n ih => rw [Finset.sum_cons, Finset.sum_cons, placeReduction_add (h a) (sum_mem fun i _ => h i), ih]
theorem residue_eq_of_norm_sub_le (h : x ∈ PadicFieldIntegerSubring (o.k j)) (h' : y ∈ o.k j) (l : ‖y - x‖ ≤ ((p : ℝ) ^ r j)⁻¹) : y ∈ PadicFieldIntegerSubring (o.k j) ∧ o.rd j y = o.rd j x := by
  have a : y - x ∈ PadicFieldIntegerSubring (o.k j) := mem_admissible_iff.2 ⟨sub_mem h' (mem_admissible_iff.1 h).1, l.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)))⟩
  have e : y = x + (y - x) := by ring
  exact ⟨e ▸ add_mem h a, by rw [e, placeReduction_add h a, placeReduction_eq_projection a, (o.ker j _).2 l, add_zero]⟩
theorem redV : MumfordTateTateForms.LU.Red (o.k j) (r j) _ (o.π j) := ⟨(o.fin j).1, (o.fin j).2.1, fun _ => mem_admissible_iff, o.surj j, o.ker j⟩
variable (o j) in
def PadicMatrixCondition (t : Matrix κ ι ℂ_[p]) : Prop := ∀ y x, t y x ∈ PadicFieldIntegerSubring (o.k j)
theorem PadicMatrixCondition.mul {s : Matrix μ κ ℂ_[p]} {t : Matrix κ ι ℂ_[p]} (h : o.PadicMatrixCondition j s) (h' : o.PadicMatrixCondition j t) : o.PadicMatrixCondition j (s * t) ∧ (s * t).map (o.rd j) = s.map (o.rd j) * t.map (o.rd j) :=
  ⟨fun _ _ => sum_mem fun _ _ => mul_mem (h _ _) (h' _ _), Matrix.ext fun _ _ => (placeReduction_sum fun _ => mul_mem (h _ _) (h' _ _)).trans
    (Finset.sum_congr rfl fun _ _ => placeReduction_mul (h _ _) (h' _ _))⟩
end Pw
variable (w : FixedPlaceWindow m o) {oK : K →+* S}
theorem FixedPlaceWindow.rk_pow (n : ℕ) : card ι * (1 - n / r j : ℝ) ≤ w.S.rk ((p : o.O j) ^ n • (1 : Matrix ι ι (o.O j))) := (MumfordTateTateForms.LU.le_log_card_range_pow_smul_div_log_card o.redV ι).trans_eq (w.rk j _).symm
theorem FixedPlaceWindow.rk_left {n : ℕ} {t : Matrix κ ι (o.O j)} {s : Matrix ι κ (o.O j)} (h : s * t = (p : o.O j) ^ n • 1) : card ι * (1 - n / r j : ℝ) ≤ w.S.rk t :=
  (w.rk_pow n).trans (h ▸ (w.S.rk_mul t s).2.1)
variable (o j oK ν) in
structure Apx : Type 1 where
  L : Type
  [fld : Field L]
  [alg : Algebra K L]
  B : Type
  [fin : Fintype B]
  ω : Module.Basis B K L
  s : L →+* ℂ_[p]
  s_eq : ∀ x, s (algebraMap K L x) = io x
  mem : ∀ a, s (ω a) ∈ PadicFieldIntegerSubring (o.k j)
  χ : S →+* Matrix ν ν L
  lin : ∀ x, χ (oK x) = algebraMap K L x • 1
attribute [instance] Apx.fld Apx.alg Apx.fin
namespace Apx
variable (α : Apx o j ν oK)
def Near (χ : S →+* Matrix ν ν ℂ_[p]) (f : S) : Prop := ∀ y x, (∀ a, io (α.ω.repr (α.χ f y x) a) ∈ PadicFieldIntegerSubring (o.k j)) ∧ o.rd j (α.s (α.χ f y x)) = o.rd j (χ f y x)
abbrev lm : α.L →+* Matrix α.B α.B K := (Algebra.leftMulMatrix α.ω).toRingHom
def ml : FiniteRankModule oK (ν × α.B) := ⟨(blockMatrixHom α.lm ν).comp α.χ, fun x => by
  change via α.lm (α.χ _) = _
  rw [α.lin, via_smul, show α.lm (algebraMap _ _ x) = _ from (Algebra.leftMulMatrix α.ω).commutes x, Algebra.algebraMap_eq_smul_one, kronecker_smul, one_kronecker_one]⟩
variable (F : FamilyByValues ι (m.ms.M j) oK)
def U : (m.ms.M j).Sub ((ι × ν) × α.B) := (F.Φ α.ml).map (mx K fun a => ((a.1, a.2.1), a.2.2))
def lam (ι : Type) : Matrix ι (ι × α.B) (o.O j) := fun i y => if i = y.1 then o.π j ⟨_, α.mem y.2⟩ else 0
def val : (w.S.M j).Sub (ι × ν) := (w.D.r j _ (α.U F)).map (α.lam _)
theorem s_sum (x : α.L) : α.s x = ∑ a, α.s (α.ω a) * io (α.ω.repr x a) := by
  conv_lhs => rw [← α.ω.sum_repr x]
  simp only [map_sum, Algebra.smul_def, map_mul, α.s_eq, mul_comm]
variable {F}
theorem length_value_le_rank_mul_card {f : ℝ} (h : F.Rk f) : lg (α.val w F) ≤ f * card ν := by
  have a := w.plc j α.L (ι × ν) α.B (Algebra.leftMulMatrix α.ω) α.s (fun a => ⟨_, α.mem a⟩) (α.U F) (Module.finrank_eq_card_basis α.ω).symm α.s_eq
    (fun x => funext fun c => by
      rw [Pi.smul_apply, smul_eq_mul, ← map_mul, α.s_sum (x * _)]; simp [vecMul, dotProduct, Algebra.leftMulMatrix_eq_repr_mul])
    fun x => by
      refine le_trans (le_of_eq ?_) (Sub.map_mono _ (F.hom α.ml α.ml (via α.lm (x • (1 : Matrix ν ν _))) fun f => ?_))
      · rw [U, Sub.map_map, Sub.map_map, via_smul]; congr 1
        ext ⟨⟨i, y⟩, c⟩ ⟨i', y', c'⟩
        rw [mul_functionMatrix]; simp [Matrix.mul_apply, mx, one_apply, sum_prod_type, ite_and]
      · change _ * via α.lm (α.χ f) = via α.lm (α.χ f) * _
        rw [← via_mul, ← via_mul]; simp
  have c : (0 : ℝ) < card α.B := Nat.cast_pos.2 (card_pos_iff.2 α.ω.index_nonempty)
  refine le_of_mul_le_mul_left (a.trans ((length_map_le₆ _ _).trans ((h _ _).trans_eq ?_))) c
  rw [card_prod]; push_cast; ring
theorem base {χ : S →+* Matrix ν ν ℂ_[p]} {θ : Matrix ι σ S} {x} (h : F.Has θ x) (n : ∀ i s, α.Near χ (θ i s)) :
    (cpS ν (w.D.r j _ x)).map ((via χ θ).map (o.rd j)) ≤ α.val w F := pi_map_le fun q => by
  let G : Matrix ((ι × ν) × α.B) σ ((PadicFieldIntegerSubring (o.k j)).comap io) := fun y s => ⟨_, (n y.1.1 s y.1.2 q).1 y.2⟩
  have e : (Matrix.of fun a' a => ((via χ θ).map (o.rd j)) a' (a, q)) = α.lam _ * G.map (o.ρ j) := by
    ext y s
    have := (n y.1 s y.2 q)
    rw [of_apply, map_apply, via, ← this.2, α.s_sum, Pw.placeReduction_sum fun a => mul_mem (α.mem a) (this.1 a)]
    simp only [Matrix.mul_apply, lam, sum_prod_type (α₂ := α.B), ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact Finset.sum_congr rfl fun a _ => by rw [Pw.placeReduction_mul (α.mem a) (this.1 a), Pw.placeReduction_eq_projection (α.mem a), Pw.placeReduction_eq_projection (this.1 a), map_apply, o.ρ_eq]
  rw [e, ← Sub.map_map]
  refine Sub.map_mono _ ((w.D.r_map j G x).trans ((w.D.r j _).monotone (le_trans (le_of_eq ?_) (Sub.map_mono _ ((le_pi_map (S := fun _ => x) _ ()).trans
    ((map_copies_le_valueSubmodule (.of fun y (_ : Unit) => if y.1 = q then α.ω.repr 1 y.2 else 0)).trans (h _ α.ml)))))))
  rw [Sub.map_map]; congr 1
  ext ⟨⟨i, y⟩, c⟩ s
  have := congrFun (Algebra.leftMulMatrix_mulVec_repr α.ω (α.χ (θ i s) y q) 1) c
  rw [Matrix.mul_apply, Finset.sum_eq_single (i, y, c) (fun z _ n => by rw [mx, if_neg (fun e => n (by cases e; rfl)), zero_mul]) (by simp), mx, if_pos rfl, one_mul,
    of_apply, evalOnModule_mul_kronecker_apply]
  simpa [G, Matrix.mul_apply, sum_prod_type, ml, blockMatrixHom, via, mulVec, dotProduct] using this.symm
end Apx
variable {χ : S →+* Matrix ν ν ℂ_[p]} {F F' : FamilyByValues ι (m.ms.M j) oK} {P P' : (w.S.M j).Sub (ι × ν)}
variable (o j oK χ) in
def Alq : Prop := ∀ T : Set S, T.Finite → (∀ f ∈ T, o.PadicMatrixCondition j (χ f)) → ∃ α : Apx o j ν oK, ∀ f ∈ T, α.Near χ f
variable (χ F P) in
def LiesInNearModuleValues : Prop := ∃ T : Set S, T.Finite ∧ (∀ f ∈ T, o.PadicMatrixCondition j (χ f)) ∧ ∀ α : Apx o j ν oK, (∀ f ∈ T, α.Near χ f) → P ≤ α.val w F
variable {w}
theorem LiesInNearModuleValues.lg (h : LiesInNearModuleValues w χ F P) (a : Alq o j oK χ) {f} (l : F.Rk f) : lg P ≤ f * card ν :=
  let ⟨U, c, d, e⟩ := h; let ⟨α, n⟩ := a U c d; (sub_length_mono (e α n)).trans (α.length_value_le_rank_mul_card w l)
theorem LiesInNearModuleValues.two (h : LiesInNearModuleValues w χ F P) (h' : LiesInNearModuleValues w χ F' P') : LiesInNearModuleValues w χ (F.two F') (P ⊔ P') :=
  let ⟨U, c, d, e⟩ := h; let ⟨T', c', d', e'⟩ := h'
  ⟨U ∪ T', c.union c', fun f a => a.elim (d f) (d' f), fun α n => sup_le
    ((e α fun f a => n f (.inl a)).trans (Sub.map_mono _ ((w.D.r j _).monotone (Sub.map_mono _ le_sup_left))))
    ((e' α fun f a => n f (.inr a)).trans (Sub.map_mono _ ((w.D.r j _).monotone (Sub.map_mono _ le_sup_right))))⟩
theorem LiesInNearModuleValues.le (h : LiesInNearModuleValues w χ F P) (l : P' ≤ P) : LiesInNearModuleValues w χ F P' := let ⟨U, c, d, e⟩ := h; ⟨U, c, d, fun α n => l.trans (e α n)⟩
variable (w χ) in
abbrev ReducedImageSubmodule (θ : Matrix ι σ S) (x : (m.ms.M j).Sub σ) : (w.S.M j).Sub (ι × ν) := (cpS ν (w.D.r j _ x)).map ((via χ θ).map (o.rd j))
theorem nearModule_condition_of_has {θ : Matrix ι σ S} {x} (h : F.Has θ x) (i : o.PadicMatrixCondition j (via χ θ)) : LiesInNearModuleValues w χ F (ReducedImageSubmodule w χ θ x) :=
  ⟨_, Set.finite_range fun y : ι × σ => θ y.1 y.2, by rintro _ ⟨y, rfl⟩ a c; exact i (_, a) (_, c), fun α n => α.base w h fun i s => n _ ⟨(i, s), rfl⟩⟩
theorem LiesInNearModuleValues.rn (h : LiesInNearModuleValues w χ F P) (g) : LiesInNearModuleValues w χ (F.rn (m.ms.a j) g) (rnR (w.S.a j) g P) := let ⟨U, c, d, e⟩ := h
  ⟨U, c, d, fun α n => (Hom.mono _ (e α n)).trans_eq (by
    have := w.D.r_act j _ g (α.U F)
    rw [Apx.U, Hom.app_map] at this
    rw [Apx.val, Hom.app_map]; exact congrArg _ this.symm)⟩
theorem LiesInNearModuleValues.int (h : LiesInNearModuleValues w χ F P) (t : Matrix κ ι ℤ) : LiesInNearModuleValues w χ (F.map ((t.map (↑)).map oK)) (P.map (t.map (↑) ⊗ₖ (1 : Matrix ν ν (o.O j)))) := let ⟨U, c, d, e⟩ := h
  ⟨U, c, d, fun α n => (Sub.map_mono _ (e α n)).trans (by
    let G : Matrix ((κ × ν) × α.B) ((ι × ν) × α.B) ((PadicFieldIntegerSubring (o.k j)).comap io) := fun y x => if y.1.2 = x.1.2 ∧ y.2 = x.2 then t y.1.1 x.1.1 else 0
    have : t.map (↑) ⊗ₖ (1 : Matrix ν ν (o.O j)) * α.lam _ = α.lam _ * G.map (o.ρ j) := by
      ext ⟨i, y⟩ ⟨⟨i', y'⟩, c⟩
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (i', y') (fun z _ n => by rw [Apx.lam, if_neg n, mul_zero]) (by simp),
        Finset.sum_eq_single ((i, y), c) (fun z _ n => by
          by_cases l : (i, y) = z.1
          · rw [map_apply, show G z _ = 0 from if_neg fun k => n (Prod.ext l.symm k.2), map_zero, mul_zero]
          · rw [Apx.lam, if_neg l, zero_mul]) (by simp), Apx.lam, Apx.lam, if_pos rfl, if_pos rfl, mul_comm]
      congr 1
      by_cases n : y = y'
      · rw [map_apply, show G _ _ = _ from if_pos ⟨n, rfl⟩, map_intCast]; simp [n]
      · rw [map_apply, show G _ _ = _ from if_neg fun k => n k.1, map_zero]; simp [n]
    rw [Apx.val, Sub.map_map, this, ← Sub.map_map]
    refine Sub.map_mono _ ((w.D.r_map j G _).trans ((w.D.r j _).monotone (le_of_eq ?_)))
    change _ = ((F.Φ _).map (atS _ _) : FiniteLengthSystem.Sub _ _).map _
    rw [Apx.U, Sub.map_map, Sub.map_map, evalOnModule_map_const_eq_kronecker_one]; congr 1
    ext ⟨⟨i, y⟩, c⟩ ⟨i', y', c'⟩
    rw [mul_functionMatrix]; simp [Matrix.mul_apply, mx, one_apply, sum_prod_type, ite_and, G, apply_ite Subtype.val])⟩
theorem FamilyByValues.Has.smul {θ : Matrix ι σ S} {x} (h : F.Has θ x) (f : S) : F.Has (f • θ) x := fun _ _ _ ψ => by
  refine le_trans (le_of_eq ?_) ((Sub.map_mono _ (h _ ψ)).trans (F.self f))
  rw [ValueSubmodule, Sub.map_map, ← evalOnModule_diagonal_eq_kronecker, ← evalOnModule_mul, ← smul_eq_diagonal_mul]

end TranscendenceDegreeOne.E
