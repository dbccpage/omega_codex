import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.NodesLiftCharts
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.SubstitutionMatrices
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.Nodes.PiecesOnBlocks
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.Nodes.BinomialMatrices

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.NodeJetData
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems JetModuleSystems Classical JetModuleSystems.S Rc MumfordTateTateForms.AW Vl
open MvPolynomial hiding funext funext_iff map
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (mx)
open JetTheory (NameSampleSpace Ren coord iv nm variableMap₂ Loc Indep CoordinateRestriction₂)
open MumfordTateTateForms.AS (hd)
set_option linter.unusedSectionVars false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld} {V σ : Type} [Fintype V] [Fintype σ]
  {c : Rc A 𝕂 k ℛ 𝒞} {v : Win c.F} {j : ℕ}
section
variable {R V : Type} [CommRing R] [Fintype V] [DecidableEq V] {𝔪 : Ideal R} {y : V → R} (h : ∀ u, y u ∈ 𝔪)
include h
theorem binomialCoeff_mem_pow (α β : V → ℕ) : bc y α β ∈ 𝔪 ^ (∑ u, β u - ∑ u, α u) := by
  refine Ideal.pow_le_pow_right (tsub_le_iff_right.2 ?_) (Finset.prod_pow_eq_pow_sum _ (fun u => β u - α u) 𝔪 ▸
    Ideal.prod_mem_prod fun u _ => Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (h u) _))
  rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun _ _ => le_tsub_add
theorem tay_box {w : ℕ} (z : V → R) (g : MvPolynomial V ℤ) (α : V →₀ ℕ) :
    ∑ β : V → Fin w, bc y α (β ·) * aeval z (hd (mon β) g) - aeval (y + z) (hd α g) ∈ 𝔪 ^ (w - ∑ u, α u) := by
  have s : ∀ β, (auxiliaryTransform y (monomial β 1)).coeff α = bc y α β := fun β => by rw [shift_eq_map_eval, coeff_map, ev_sh]
  have e := DFunLike.congr_fun (show (auxiliaryTransform y).toRingHom.comp (eval₂Hom (C.comp (algebraMap ℤ R)) fun i => C (z i) + X i) =
    eval₂Hom (C.comp (algebraMap ℤ R)) fun i => C ((y + z) i) + X i from ringHom_ext (by simp) fun i => by simp [auxiliaryTransform]; ring) g
  have := box_sum (e := fun _ => w) ((𝔪 ^ (w - ∑ u, α u)).mkQ ∘ₗ lcoeff R α ∘ₗ (auxiliaryTransform y).toLinearMap) (eval₂Hom (C.comp (algebraMap ℤ R)) (fun i => C (z i) + X i) g)
    fun β _ => or_iff_not_imp_left.2 fun n => (Submodule.Quotient.mk_eq_zero _).2 ((s β).symm.subst (motive := (· ∈ _)) (Ideal.pow_le_pow_right (by
      obtain ⟨u, l⟩ := not_forall.1 n
      exact Nat.sub_le_sub_right ((not_lt.1 l).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ u))) _) (binomialCoeff_mem_pow h α β)))
  simp only [aeval_def, eval_hasseDeriv_eq_coeff_taylor, ← e]
  refine (Submodule.Quotient.eq _).1 (Eq.trans ?_ this)
  rw [← Submodule.mkQ_apply, map_sum]
  exact Finset.sum_congr rfl fun β _ => by rw [mul_comm, ← smul_eq_mul, map_smul]; exact congrArg (_ • (𝔪 ^ (w - ∑ u, α u)).mkQ ·) (s (mon β)).symm
end
section
variable {R : Type} [CommRing R] {d : ℕ → AddSubgroup R}
def degreeSubgroup (τ K : Type) [CommRing K] (i : ℕ) : AddSubgroup (MvPolynomial τ K) := (restrictTotalDegree τ K i).toAddSubgroup
theorem mem_totalDegreeSubgroup_iff {τ K : Type} [CommRing K] {i} {P : MvPolynomial τ K} : P ∈ degreeSubgroup τ K i ↔ P.totalDegree ≤ i := mem_restrictTotalDegree _ _ _
theorem totalDegreeSubgroup_filtration {τ K : Type} [CommRing K] : MumfordTateTateForms.AW.Fil (degreeSubgroup τ K) := ⟨fun _ _ h _ a => mem_totalDegreeSubgroup_iff.2 ((mem_totalDegreeSubgroup_iff.1 a).trans h), mem_totalDegreeSubgroup_iff.2 (by simp),
  fun _ _ _ a _ b => mem_totalDegreeSubgroup_iff.2 ((totalDegree_mul _ _).trans (add_le_add (mem_totalDegreeSubgroup_iff.1 a) (mem_totalDegreeSubgroup_iff.1 b)))⟩
theorem fil_aeval (f : MumfordTateTateForms.AW.Fil d) {τ : Type} (g : MvPolynomial τ ℤ) {u : τ → R} (h : ∀ i, u i ∈ d 1) : aeval u g ∈ d g.totalDegree := by
  rw [aeval_def, eval₂_eq]
  refine sum_mem fun m hm => f.1 ?_ (f.2.2 0 _ _ (by simpa using zsmul_mem f.2.1 (g.coeff m)) _ (f.prod m.support (a := fun i => m i * 1) fun i _ => f.pow (h i) _))
  rw [zero_add, ← Finset.sum_mul, mul_one]
  exact le_totalDegree hm
theorem aeval_hasseDeriv_mem_filtration (f : MumfordTateTateForms.AW.Fil d) {τ : Type} (g : MvPolynomial τ ℤ) {y : τ → R} (h : ∀ i, y i ∈ d 1) (α) : aeval y (hd α g) ∈ d g.totalDegree := by
  have := fil_aeval (isFiltration_coeffFiltrationSubgroup τ f) g (u := fun i => C (y i) + X i) (fun i => add_mem (monomial_mem_coeffFiltrationSubgroup (h i) 0) (monomial_mem_coeffFiltrationSubgroup (f.1 zero_le_one f.2.1) _)) α
  rw [aeval_def, eval_hasseDeriv_eq_coeff_taylor]
  exact this
theorem tauM_unit {h : c.LevelAffineMap j (Wt v j R)} (u : IsUnit h) : IsUnit (tauM v j h) :=
  .of_mul_eq_one (tauM v j ↑u.unit⁻¹) (by rw [← tauM_mul, u.val_inv_mul, tauM_one])
theorem tauM_fil {h : c.LevelAffineMap j (Wt v j R)} (δ : ℕ) (f : MumfordTateTateForms.AW.Fil d)
    (a : ∀ y, (∀ z, FD _ (2 * k) d δ (h.a y z)) ∧ ∀ z, FD _ (2 * k) d δ (h.b y z)) (e e') : tauM v j h e e' ∈ d (δ * c.wt (fun j => (v j).p.1) j) :=
  f.1 (Nat.mul_le_mul_left _ e'.wt_le) (tau_fil _ _ d δ f (fun y z => by
    rw [E.big, kronecker_apply, one_apply]; split_ifs; exacts [by simpa using (a _).1 _, fun i _ => by simp]) (fun _ => (a _).2 _) _ _)
variable {S : Type} [CommRing S] (ρ : ∀ j, TaylorIndex₂ k V σ → c.LevelRowIndex j)
def tB (σ : Type) (y : V → R) : Matrix (TaylorIndex₂ k V σ) (TaylorIndex₂ k V σ) R := fun x z => if x.1 = z.1 then bn _ y x.2 z.2 else 0
def tr (j : ℕ) (ξ : c.Co j) (u : TaylorIndex₂ k V σ → R) : c.LevelAffineMap j R := ⟨1, ∑ x, single (ρ j x) ξ (u x)⟩
theorem binomialTransform_mul (y y' : V → R) : tB (k := k) σ y * tB σ y' = tB σ (y + y') := by
  ext x z
  simp only [tB, mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  split_ifs; exacts [binomialMatrix_mul _ _ _ _ _, rfl]
theorem binomialTransform_zero : tB (k := k) σ (0 : V → R) = 1 := by
  ext x z
  by_cases e : x = z
  · subst e; simp [tB, binomialMatrix_self]
  · rw [one_apply_ne e, tB]; split_ifs with h; exacts [binomialMatrix_zero_of_ne fun r => e (Prod.ext h r), rfl]
theorem taylorShift_eq (y : V → R) : tT ρ j y = ae (ρ j) ⟨tB σ y, 0⟩ := Aff.ext (Matrix.ext fun a b => by
  rw [ae_a]
  simp only [tT, Aff.lin, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.add_apply, Matrix.sum_apply]
  refine congrArg _ (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_)
  by_cases e : x = z
  · subst e; simp [tB, binomialMatrix_self]
  · by_cases h : x.1 = z.1 <;> simp [e, h, tB, bn, single, eq_comm]) (Matrix.mul_zero _).symm
theorem tr_eq (ξ) (u : _ → R) : tr ρ j ξ u = ae (ρ j) ⟨1, .of fun x s => if ξ = s then u x else 0⟩ := Aff.ext (by simp [ae, tr]) (Matrix.ext fun y s => by
  rw [ae_b]; simp [tr, Matrix.sum_apply, single, ite_and, eq_comm])
theorem taylorShift_map (f : R →+* S) (y) : Aff.map f (tT ρ j y) = tT ρ j fun u => f (y u) := by
  rw [taylorShift_eq, taylorShift_eq, ae_map]
  exact congrArg _ (Aff.ext (Matrix.ext fun x z => (apply_ite f _ _ _).trans (by simp [tB, bn])) (Matrix.map_zero _ f.map_zero))
theorem tr_map (f : R →+* S) (ξ u) : Aff.map f (tr ρ j ξ u) = tr ρ j ξ fun x => f (u x) := by
  rw [tr_eq, tr_eq, ae_map]
  exact congrArg _ (Aff.ext (Matrix.map_one _ f.map_zero f.map_one) (Matrix.ext fun x z => (apply_ite f _ _ _).trans (by simp)))
theorem tr_unit (ξ) (u : _ → R) : IsUnit (tr ρ j ξ u) := (Aff.tr _).isUnit
theorem taylorShift_mem_filtration (f : MumfordTateTateForms.AW.Fil d) {y : V → R} (h : ∀ u, y u ∈ d 1) (x) : (∀ z, (tT ρ j y).a x z ∈ d (card V * (2 * k))) ∧ ∀ s, (tT ρ j y).b x s ∈ d (card V * (2 * k)) :=
  taylorShift_eq ρ y ▸ ae_mem _ (f.1 (Nat.zero_le _) f.2.1) (fun α β => by
    dsimp only [tB]; split_ifs
    · simpa only [pow_one, Finset.sum_const, Finset.card_univ, smul_eq_mul, bn] using f.prod Finset.univ (a := fun _ => 2 * k) fun u _ =>
        f.1 (by have := (β.2 u).2; omega) (f.nat (f.pow (h u) (β.2 u - α.2 u)) ((β.2 u : ℕ).choose (α.2 u)) 1)
    · exact zero_mem _) (fun _ _ => zero_mem _) x
theorem tr_fil {d : AddSubgroup R} (o : 1 ∈ d) {ξ u} (h : ∀ x, u x ∈ d) (x) : (∀ z, (tr ρ j ξ u).a x z ∈ d) ∧ ∀ s, (tr ρ j ξ u).b x s ∈ d :=
  tr_eq ρ ξ u ▸ ae_mem _ o (one_mem' o) (fun _ _ => by dsimp only [of_apply]; split_ifs; exacts [h _, zero_mem _]) x
variable {ρ} (i : (ρ j).Injective)
include i
theorem tT_mul (y y' : V → R) : tT ρ j y * tT ρ j y' = tT ρ j (y + y') := by
  rw [taylorShift_eq, taylorShift_eq, taylorShift_eq, ← ae_mul i]
  exact congrArg _ (Aff.ext (binomialTransform_mul _ _) (by simp))
theorem taylorShift_neg_mul (y : V → R) : tT ρ j (-y) * tT ρ j y = 1 ∧ tT ρ j y * tT ρ j (-y) = 1 := by
  rw [tT_mul i, tT_mul i, neg_add_cancel, add_neg_cancel, taylorShift_eq, binomialTransform_zero, and_self]; exact ae_one _
theorem tT_unit (y : V → R) : IsUnit (tT ρ j y) := ⟨⟨_, _, (taylorShift_neg_mul i y).2, (taylorShift_neg_mul i y).1⟩, rfl⟩
theorem taylorShift_row (y : V → R) (x) : (tT ρ j y).a (ρ j x) = ∑ β, bn _ y x.2 β • Pi.single (ρ j (x.1, β)) 1 := funext fun z => by
  have : ∀ b, (if z = ρ j b then (tB σ y - 1) x b else 0) = (if z = ρ j b then tB σ y x b else 0) - if x = b then if z = ρ j b then 1 else 0 else 0 := fun b => by
    rw [Matrix.sub_apply, one_apply]; split_ifs <;> simp
  rw [taylorShift_eq, ae_a]
  simp only [i.eq_iff, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, this, Finset.sum_sub_distrib]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x.1 (fun _ _ n => by simp [tB, n.symm]) (by simp)]
  simp [tB, one_apply, Pi.single_apply, eq_comm]
theorem tr_row (ξ) (u : _ → R) (x s) : (tr ρ j ξ u).b (ρ j x) s = if ξ = s then u x else 0 := by simp [tr_eq, ae_b, i.eq_iff]
theorem taylorShift_mul_translation (y : V → R) (ξ u u' w) (e : ∀ x, ∑ β, bn _ y x.2 β * w (x.1, β) = u x + u' x) : tT ρ j y * tr ρ j ξ w = tr ρ j ξ u' * tr ρ j ξ u * tT ρ j y := by
  simp only [taylorShift_eq, tr_eq, ← ae_mul i]
  refine congrArg _ (Aff.ext (by simp) (Matrix.ext fun x s => ?_))
  simp only [Aff.mul_b, Matrix.mul_zero, Matrix.one_mul, add_zero, zero_add]
  rw [Matrix.add_apply, mul_apply, Fintype.sum_prod_type]
  by_cases h : ξ = s <;> simp [h, tB, ← e]
end
variable (v) (q : BoxSides c.b V)
abbrev JetRowAuxType (j : ℕ) := MvPolynomial V (v j).k
abbrev JetRowLevelType (j : ℕ) := (Vl.J (v j).k (q.e j)).toRingHom
abbrev oJ : c.CommutativeCoefficients₂ (c.pl v).K := { ν := q.ix, 𝔞 := fun j => MvPolynomial V (v j).k ⧸ RingHom.ker (JetRowLevelType v q j), r := fun j => RingHom.kerLift _ }
abbrev WittJetRing (j : ℕ) := Wt v j ((oJ v q).𝔞 j)
abbrev JetRowMapType := ∀ j, c.LevelAffineMap j (WittJetRing v q j)
def εJ (j : ℕ) (i : Fin (card V)) : (oJ v q).𝔞 j := Ideal.Quotient.mk _ (X ((equivFin _).symm i))
abbrev NJ (j : ℕ) : Ideal (WittJetRing v q j) := Ideal.span (Set.range fun i => WittVector.teichmuller _ (εJ v q j i))
abbrev JetFiltrationIdeal (j i : ℕ) : Ideal (WittJetRing v q j) := VI _ _ i ⊔ NJ v q j
def φJ (j : ℕ) (s : V → ℕ) : Wt v j (MvPolynomial V (v j).k) →+* WittJetRing v q j := WittVector.map ((Ideal.Quotient.mk _).comp (auxiliaryTransform fun u => (s u : (v j).k)).toRingHom)
abbrev iJ (g : ∀ j, c.LevelAffineMap j ℤ) : JetRowMapType v q := fun j => Aff.map (Int.castRingHom _) (g j)
def ηJ (j : ℕ) (s : V → ℕ) (u : V) : WittJetRing v q j := (s u : ℕ) - φJ v q j s (WittPointCoordinate v j u)
variable {v q}
abbrev mJ (h : JetRowMapType v q) := (oJ v q).on (M := WindowMonomialIndex v) fun j => tauM v j (h j)
abbrev act (h : JetRowMapType v q) := (c.pl v).S.op (mJ h)
theorem jetIdeal_one_pow_le (i) : JetFiltrationIdeal v q j 1 ^ i ≤ JetFiltrationIdeal v q j i := by
  have p : ((v j).p.1 : (oJ v q).𝔞 j) = 0 := by
    rw [← map_natCast (((Ideal.Quotient.mk _).comp MvPolynomial.C).comp (v j).ρ), RingHom.comp_apply, show (v j).ρ _ = 0 from Ideal.Quotient.eq_zero_iff_mem.2 (v j).mem, map_zero]
  induction i with
  | zero => exact le_top.trans (verschiebungIdeal_zero.ge.trans le_sup_left)
  | succ i h => exact (pow_succ _ _).trans_le ((Ideal.mul_mono_left h).trans (sup_aux (verschiebungIdeal_mul_le p i 1)))
theorem act_unit {h : JetRowMapType v q} (u : ∀ᶠ j in c.UU, IsUnit (h j)) : IsQuasiIsomorphism₂ (mJ h) := .unit (u.mono fun _ u => isUnit_blockSubst _ (tauM_unit u))
theorem act_mul {h h' g : JetRowMapType v q} (p : IsQuasiIsomorphism₂ (mJ h)) (p' : IsQuasiIsomorphism₂ (mJ h')) (e : ∀ᶠ j in c.UU, h j * h' j = g j) : IsQuasiIsomorphism₂ (mJ g) ∧ ∀ y, act h' (act h y) = act g y :=
  have n := IsNearMatrix.of_eq (θ := fun j => mJ h' j * mJ h j) (θ' := mJ g) (e.mono fun j e => (blockSubst_mul _ _ _).symm.trans (by rw [← tauM_mul, e]))
  ⟨(p'.mul p).nr n, fun y => (Sys.op_mul _ _ _ p' p y).symm.trans (congrFun (Sys.op_nr _ _ _ (p'.mul p) n) y).symm⟩
theorem act_swap {h h' g g' : JetRowMapType v q} (r : IsQuasiIsomorphism₂ (mJ h)) (r' : IsQuasiIsomorphism₂ (mJ h')) (p : IsQuasiIsomorphism₂ (mJ g)) (p' : IsQuasiIsomorphism₂ (mJ g')) (e : ∀ᶠ j in c.UU, h j * h' j = g j * g' j) (y) :
    act h' (act h y) = act g' (act g y) := ((act_mul r r' e).2 y).trans ((act_mul p p' (.of_forall fun _ => rfl)).2 y).symm
theorem ηJ_mem (s u) : ηJ v q j s u ∈ JetFiltrationIdeal v q j 1 := by
  rw [← add_sub_cancel_right (ηJ v q j s u) (WittVector.teichmuller _ (εJ v q j (equivFin _ u)))]
  refine sub_mem (Ideal.mem_sup_left (mem_verschiebungIdeal_iff.2 fun i l => ?_)) (Ideal.mem_sup_right (Ideal.subset_span ⟨_, rfl⟩))
  rw [Nat.lt_one_iff.1 l, ← WittVector.constantCoeff_apply, ηJ, map_add, map_sub, map_natCast]
  simp only [WittVector.constantCoeff_apply, φJ, WittPointCoordinate, WittVector.map_coeff, WittVector.teichmuller_coeff_zero, εJ, Equiv.symm_apply_apply]
  change _ - Ideal.Quotient.mk _ (auxiliaryTransform _ (X u)) + _ = 0
  rw [auxiliaryTransform, aeval_X, map_add, map_natCast, map_natCast]; ring
variable {ρ : ∀ j, σ → c.LevelRowIndex j} {f : ℕ → σ → NameSampleSpace → ℤ} {d : σ → ℕ} (R : RegQ v σ ρ f) (l : ∀ α, d α ≤ 2 * k)
abbrev cz (q : BoxSides c.b V) (y : (c.pl v).S.X (WindowMonomialIndex v)) := (c.pl v).S.cp (ν := q.ix) 1 y
include R l
theorem act_int (g : ∀ j, c.LevelAffineMap j ℤ) (u : ∀ᶠ j in c.UU, IsUnit (g j)) (a : c.Adm fun j α ω => ∑ s, (g j).b (ρ j α) s * c.ξ j s ω) : IsQuasiIsomorphism₂ (mJ (iJ v q g)) ∧
    act (iJ v q g) (cz q (nz v d (c.sg ρ) f)) = cz q (nz v d (fun j α => (g j).a (ρ j α)) fun j α ω => f j α ω + ∑ s, (g j).b (ρ j α) s * c.ξ j s ω) := by
  have t : ∀ j (S : Type) [CommRing S], tauM (R := S) v j (Aff.map (Int.castRingHom _) (g j)) = (tauM v j (Aff.map (Int.castRingHom _) (g j))).map (Int.castRingHom S) :=
    fun j S _ => (congrArg _ (Aff.ext (Matrix.ext fun _ _ => by simp [Aff.map]) (Matrix.ext fun _ _ => by simp [Aff.map]))).trans (tauM_map _ _ _ _).symm
  refine ⟨act_unit (u.mono fun _ u => u.map _), ?_⟩
  rw [← R.int d g l (u.mono fun j u z => (Nat.prime_iff_prime_int.1 (v j).p.2).not_unit (isUnit_of_dvd_unit z
    ((isUnit_iff_isUnit_det _).1 (.of_mul_eq_one _ (congrArg Aff.a u.mul_val_inv))))) a, cz, cz, copy_operator_comm _ (.unit (u.mono fun _ u => tauM_unit (u.map _)))]
  exact congrArg ((c.pl v).S.op · _) (funext fun j => (congrArg (thr _) (t j _)).trans ((blockSubst_intCast_eq_kronecker _ _).trans (by rw [← t])))
variable (w : ∀ᶠ j in c.UU, ∀ u, q.e j u = qK v j)
include w
theorem act_eq_self_of_allowed {h : JetRowMapType v q} (p : IsQuasiIsomorphism₂ (mJ h)) (a : ∀ᶠ j in c.UU, Alw v (NJ v q j) d (ρ j) (f j) (h j)) :
    act h (cz q (nz v d (c.sg ρ) f)) = cz q (nz v d (c.sg ρ) f) := R.ws d _ _ (εJ v q) h l p (.and (w.mono fun j w i => by
  rw [εJ, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker]
  ext y z
  by_contra e
  have := (le_of_coeff e).2
  rw [X_pow_eq_monomial, coeff_monomial] at this
  have := DFunLike.congr_fun (of_not_not fun r => this (if_neg r)) ((equivFin _).symm i)
  have u := (y ((equivFin _).symm i)).2.trans_le ((w _).trans_le (Nat.le_mul_of_pos_left _ i.pos))
  rw [Finsupp.single_eq_same, Finsupp.tsub_apply, mon_apply] at this
  exact (u.trans_le (this.trans_le (Nat.sub_le _ _))).false) a)
theorem act_sum {B : Type} [Fintype B] (o : B → ℕ) (a : ∀ j, B → Matrix _ _ (WittJetRing v q j)) (b : ∀ j, B → Matrix _ _ (WittJetRing v q j)) {h : JetRowMapType v q}
    (e : ∀ j, h j = ⟨1 + ∑ i, a j i, ∑ i, b j i⟩) (z : ∀ᶠ j in c.UU, ∀ i, (∀ i', o i' ≤ o i → a j i * a j i' = 0 ∧ a j i * b j i' = 0) ∧
      Alw v (NJ v q j) d (ρ j) (f j) ⟨1 + a j i, b j i⟩) : IsQuasiIsomorphism₂ (mJ h) ∧ act h (cz q (nz v d (c.sg ρ) f)) = cz q (nz v d (c.sg ρ) f) := by
  obtain rfl := funext e
  generalize (Finset.univ : Finset B) = s
  induction s using Finset.induction_on_min_value o with
  | empty =>
    have p := act_unit (h := fun j => ⟨1 + ∑ i ∈ ∅, a j i, ∑ i ∈ ∅, b j i⟩) (.of_forall fun j => aff_unit (by simp))
    exact ⟨p, act_eq_self_of_allowed R l w p (.of_forall fun j => .inl fun α => ⟨funext fun _ => (congrFun₂ (add_zero (1 : Matrix _ _ _)) _ _).trans one_eq_pi_single, rfl⟩)⟩
  | insert i s m t ih =>
    have p := act_unit (h := fun j => ⟨1 + a j i, b j i⟩) (z.mono fun j z => aff_unit (.of_mul_eq_one (1 - a j i) (by simp [mul_sub, add_mul, ((z i).1 i le_rfl).1])))
    have := act_mul ih.1 p (g := fun j => ⟨1 + ∑ i ∈ insert i s, a j i, ∑ i ∈ insert i s, b j i⟩) (z.mono fun j z => by
      have p : (∑ γ ∈ s, a j γ) * a j i = 0 := (Matrix.sum_mul _ _ _).trans (Finset.sum_eq_zero fun γ e => ((z γ).1 i (t γ e)).1)
      have p' : (∑ γ ∈ s, a j γ) * b j i = 0 := (Matrix.sum_mul _ _ _).trans (Finset.sum_eq_zero fun γ e => ((z γ).1 i (t γ e)).2)
      refine Aff.ext ?_ ?_
      · simp only [Aff.mul_a, Finset.sum_insert m, mul_add, add_mul, mul_one, one_mul, p]; abel
      · simp only [Aff.mul_b, Finset.sum_insert m, Matrix.add_mul, Matrix.one_mul, p', add_zero])
    exact ⟨this.1, (this.2 _).symm.trans ((congrArg _ ih.2).trans (act_eq_self_of_allowed R l w p (z.mono fun _ z => (z i).2)))⟩

end TranscendenceDegreeOne.E.NodeJetData
