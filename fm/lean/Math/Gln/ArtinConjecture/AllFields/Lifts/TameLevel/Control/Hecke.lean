import Gln.ArtinConjecture.AllFields.Lifts.TameLevel.Control.ContractingElements
import Gln.ArtinConjecture.AllFields.Lifts.TameLevel.TorusAction.TorusOperators
import Gln.ArtinConjecture.AllFields.Lifts.Classicality.Control.Main
noncomputable section
open CategoryTheory NumberField Filter Topology ArtinAllFieldsProofs.P3_11
open scoped Classical Pointwise
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
namespace ArtinAllFields.GaloisLifts.TameLevel.TameControl
open Top Top.InductionDescent₂ Classicality₂ Classicality₂.ClassicalControl
open MonoidAlgebra MulAction TensorProduct
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {O V : Type} [CommRing O] [AddCommGroup V] [Module O V] {p N b : ℕ} [Fact p.Prime] {v : Pl K} {S : Finset (Pl K)}

variable (p K N) in
abbrev Var : Type := {v : Pl K // ¬ Wild p v} × Fin N

def el (S : Finset (Pl K)) (v : Pl K) (i : Fin N) : GL (Fin N) (Fv K v) := if v ∈ S then Loc.diag (tail v i) else UnitaryTraceFormula.tk v N (i + 1)
def ixs (S : Finset (Pl K)) (v : Pl K) (i : Fin N) : Finset (Fin N) := if v ∈ S then .Ici i else {i}
def subst (S : Finset (Pl K)) : MvPolynomial (Var K p N) O →ₐ[O] MvPolynomial (Pl K × Fin N) O := MvPolynomial.bind₁ fun x => ∏ j ∈ ixs S x.1.1 x.2, .X (x.1.1, j)

theorem fin_lev (x : _ ⧸ lev' p N b S v) : (orbit (lev' p N b S v) x).Finite := finite_of_open (isLev'.1 v).1 (isLev'.1 v).2 x

variable (b S) in
def gen (x : Var K p N) : MonoidAlgebra ℂ (GLa K N) := ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL x.1.1) (lev' p N b S x.1.1) (el S x.1.1 x.2)

theorem sum_mem_hecke {J : ∀ w : Pl K, Subgroup (GL (Fin N) (Fv K w))} {U} (e : J v = U) {I : Type} {s : Finset I} {r : I → GL (Fin N) (Fv K v)} {d}
    (H : ∀ {M : Type} [AddCommGroup M] (F : _ → M), (∀ x, ∀ k ∈ U, F (x * k) = F x) → hs U d F = ∑ x ∈ s, F (r x)) :
    ∑ x ∈ s, single (localToAdelicGL v (r x)) 1 ∈ (ArithmeticGroupCohomology.Level.triv O (ArithmeticGroupCohomology.prodGL J)).hecke := mem_hecke fun k m => by
  subst e
  have kv : localComponentGL v k ∈ J v := Subgroup.mem_iInf.1 m v
  let F (x) := (ArithmeticGroupCohomology.Level.triv O (ArithmeticGroupCohomology.prodGL J)).ideal.mkQ (single (localToAdelicGL v x) 1)
  have hF (x k) (h : k ∈ J v) : F (x * k) = F x := by simp only [F, map_mul, cos _ (loc_mem h)]
  rw [Finset.mul_sum, map_sum, map_sum]
  refine Eq.trans ?_ (H F hF)
  rw [← hs_left hF _ kv, H _ fun x k h => by rw [← mul_assoc, hF _ k h]]
  refine Finset.sum_congr rfl fun x _ => Eq.trans ?_ (cos _ (mul_mem m (inv_mem (loc_mem kv))))
  rw [← comm_loc (y := k * _) (by simp [cmp_loc]), (localToAdelicGL v).map_mul, mul_assoc, inv_mul_cancel_left, single_mul_single, one_mul]

theorem sum_lev {M : Type} [AddCommGroup M] (x : _ ⧸ lev' p N b S v) (f : _ → M) : ∑ᶠ y ∈ orbit (lev' p N b S v) x, f y = ∑ y ∈ (fin_lev x).toFinset, f y :=
  finsum_mem_eq_finite_toFinset_sum ..

theorem cos_lev (x k) (h : k ∈ lev' p N b S v) : (ArithmeticGroupCohomology.Level.triv ℂ (Lev' p N b S)).ideal.mkQ (single (localToAdelicGL v (x * k)) 1) =
    (ArithmeticGroupCohomology.Level.triv ℂ (Lev' p N b S)).ideal.mkQ (single (localToAdelicGL v x) 1) := by rw [(localToAdelicGL v).map_mul]; exact cos _ (loc_mem h)

variable (p N b S) in
theorem exists_act (mk : ArithmeticGroupCohomology.ActMk) : ∃ a : (ArithmeticGroupCohomology.Level.triv ℂ (Lev' p N b S)).Act (MvPolynomial (Var K p N) ℂ), ∀ x, a.op (.X x) = gen b S x := by
  refine ((mk ℂ (GLa K N) _ _).1 (gen b S) (fun x => ?_) fun ⟨⟨v, t⟩, i⟩ ⟨⟨w, _⟩, j⟩ => ?_).imp fun _ => And.right
  · rw [gen, ArithmeticGroupCohomology.dbl, sum_lev]; exact sum_mem_hecke (J := lev' p N b S) rfl fun _ _ => sum_lev ..
  simp only [gen, ArithmeticGroupCohomology.dbl, sum_lev, Finset.sum_mul_sum, single_mul_single, mul_one]
  obtain rfl | ne := eq_or_ne w v; swap
  · rw [Finset.sum_comm]; simp only [comm_loc (cmp_loc_ne ne _), sub_self, zero_mem]
  have comm {M : Type} [AddCommGroup M] (F : _ → M) {J} (e : J = lev' p N b S w) : (∀ x, ∀ k ∈ J, F (x * k) = F x) →
      hs J (el S w i) (fun x => hs J (el S w j) fun y => F (x * y)) = hs J (el S w j) fun x => hs J (el S w i) fun y => F (x * y) := by
    unfold el; split_ifs with m
    · rw [e, lev_tame m t]; exact (pos_low (anti_tail w i)).comm (pos_low (anti_tail w j)) (by rw [← map_mul, mul_comm, map_mul])
    · rw [e, lev_off' m]; exact (hs_comm · _ _)
  rw [← Submodule.Quotient.eq]
  simpa only [← Submodule.mkQ_apply, map_sum, hs, sum_lev, (localToAdelicGL w).map_mul] using comm (fun x => (ArithmeticGroupCohomology.Level.triv ℂ (Lev' p N b S)).ideal.mkQ (single (localToAdelicGL w x) 1)) rfl cos_lev

variable {c : Chr K N O} {ι : O →+* ℂ} {a : (ArithmeticGroupCohomology.Level.triv ℂ (Lev' p N b c.S)).Act (MvPolynomial (Var K p N) ℂ)}
  {σ : Representation O (Lev' p N b c.S) V} {τ : GLa K N} {ell : V →ₗ[O] O}

theorem act_prod {M : Type} [AddCommGroup M] [Module O M] (f : c.ind M) (m : v ∈ c.S) (s : Finset (Fin N)) (g) :
    (torusHeckeAction (∏ j ∈ s, .X (v, j)) f).1 g = f.1 (g * localToAdelicGL v (Loc.diag (∏ j ∈ s, Pi.mulSingle j (heckeUniformizer v)))⁻¹) := by
  induction s using Finset.cons_induction generalizing g with
  | empty => rw [Finset.prod_empty, ← MvPolynomial.C_1, torusHeckeAction_C]; simp
  | cons i s _ ih => rw [Finset.prod_cons, torusHeckeAction_mul, torusHeckeAction_X, if_pos m, torusT, ih, Finset.prod_cons, mul_assoc, ← map_mul, ← mul_inv_rev, ← map_mul, mul_comm (s.prod _)]

variable (ι a σ τ ell) in
structure Rep' (T : MvPolynomial (Var K p N) O) (x : MonoidAlgebra O (GLa K N)) : Prop where
  off : ∀ h ∈ x.coeff.support, ∀ w, Wild p w → localComponentGL w h = 1
  mem : x ∈ (ArithmeticGroupCohomology.Level.triv O (Off' p N b c.S (Wild p))).hecke
  eq : ∀ (M : Type) [AddCommGroup M] [Module O M] (l) (f : c.ind M), ∀ F ∈ SchwartzLifting.A M _ σ, f.1 = SchwartzLifting.e (Up N (· ∈ c.S)) (Lev' p N b c.S) τ l ell F →
    (torusHeckeAction (subst c.S T) f).1 = SchwartzLifting.e (Up N (· ∈ c.S)) (Lev' p N b c.S) τ l ell (ArithmeticGroupCohomology.transl (V ⊗[O] M) x F)
  dual : a.op (T.map ι) - tr ι x ∈ (ArithmeticGroupCohomology.Level.triv ℂ (Lev' p N b c.S)).ideal

variable (σ τ) in
structure Setup : Prop where
  le : ∀ w, Wild p w → w ∈ c.S
  opn : IsOpen (Lev' p N b c.S : Set (GLa K N))
  triv : ∀ j : Lev' p N b c.S, (∀ w, Wild p w → localComponentGL w j.1 = 1) → σ j = 1
  diag : ∀ w ∈ c.S, localComponentGL w τ ∈ Loc.diag.range
  off : ∀ w ∉ c.S, localComponentGL w τ = 1

theorem mem_of_loc {J : ∀ w : Pl K, Subgroup (GL (Fin N) (Fv K w))} {n x y} (m : n ∈ ArithmeticGroupCohomology.prodGL J) : localToAdelicGL v x * n * localToAdelicGL v y ∈ ArithmeticGroupCohomology.prodGL J ↔ x * localComponentGL v n * y ∈ J v :=
  ⟨fun h => by simpa [cmp_loc] using Subgroup.mem_iInf.1 h v, fun h => Subgroup.mem_iInf.2 fun w => by
    obtain rfl | ne := eq_or_ne w v
    exacts [by simpa [cmp_loc] using h, by simpa [cmp_loc_ne ne] using Subgroup.mem_iInf.1 m w]⟩

theorem globalise {J U : ∀ w : Pl K, Subgroup (GL (Fin N) (Fv K w))} {U' s} (e : U v = U') {I : Type} {r : I → _} (c : IsContracting₂ (J v) U' s) (R : Reps (J v) (J v ⊓ U') s r) :
    IsContracting₂ (ArithmeticGroupCohomology.prodGL J) (ArithmeticGroupCohomology.prodGL U) (localToAdelicGL v s) ∧ Reps (ArithmeticGroupCohomology.prodGL J) (ArithmeticGroupCohomology.prodGL J ⊓ ArithmeticGroupCohomology.prodGL U) (localToAdelicGL v s) fun i => localToAdelicGL v (r i) := by
  subst e
  have loc {J} {n : GLa K N} (m : n ∈ ArithmeticGroupCohomology.prodGL J) : localComponentGL v n ∈ J v := Subgroup.mem_iInf.1 m v
  refine ⟨⟨fun n => ⟨fun m => ?_, fun m => ?_⟩, fun n m u => ?_⟩, fun i => ⟨loc_mem (R.1 i).1, loc_mem (R.1 i).2⟩, fun n m => ?_⟩
  · simpa [mul_assoc] using (mem_of_loc (x := s⁻¹) (y := s) m).2 (by simpa only [one_mul, mul_assoc] using c.quo (one_mem _) (loc m))
  · rw [← map_inv, mem_of_loc m, c.1]; exact loc m
  · rw [← map_inv, mem_of_loc m]; exact c.2 _ (loc m) (loc u)
  · simpa only [← map_mul, ← map_inv, ← mul_assoc, mem_of_loc m.1] using R.2 _ ⟨loc m.1, loc m.2⟩

namespace Setup
variable (H : Setup σ τ)
include H

theorem keep {x : MonoidAlgebra O (GLa K N)} (off : ∀ h ∈ x.coeff.support, ∀ w, Wild p w → localComponentGL w h = 1) (mem : x ∈ (ArithmeticGroupCohomology.Level.triv O (Off' p N b c.S (Wild p))).hecke)
    (M : Type) [AddCommGroup M] [Module O M] (F) (h : F ∈ SchwartzLifting.A M _ σ) : ArithmeticGroupCohomology.transl (V ⊗[O] M) x F ∈ SchwartzLifting.A M _ σ :=
  ArtinAllFieldsLemmas.HeckeInducedModuleConv.main p _ (Fact.out : p.Prime).ne_zero _ _ _ (mem_tameLevel_iff_isJ H.le) isJt' σ (fun j m => H.triv j fun w => (mem_split.1 m w).1) _ off mem h

theorem const (r : O) : Rep' ι a σ τ ell (.C r) (algebraMap _ _ r) :=
  ⟨fun h m w _ => by rw [Finset.mem_singleton.1 (Finsupp.support_single_subset m), map_one], algebraMap_mem _ r, fun M _ _ l f F m e => by
    rw [subst, MvPolynomial.bind₁_C_right, torusHeckeAction_C, AlgHom.commutes, Module.algebraMap_end_apply, ArtinAllFieldsLemmas.SchwartzHomologyAnnihilation.e_smul _ _ _ closed_Up H.opn _ m, ← e]; rfl,
    by simpa [tr_single] using a.alg (ι r)⟩

theorem add {s t x y} (h : Rep' ι a σ τ ell s x) (k : Rep' ι a σ τ ell t y) : Rep' ι a σ τ ell (s + t) (x + y) := by
  refine ⟨fun g m => (Finset.mem_union.1 (Finsupp.support_add m)).elim (h.1 g) (k.1 g), add_mem h.2 k.2, fun M _ _ l f F m e => ?_, ?_⟩
  · rw [map_add, map_add, torusHeckeAction_add, LinearMap.add_apply, ArtinAllFieldsLemmas.SchwartzHomologyAnnihilation.e_add _ _ _ closed_Up H.opn (H.keep h.1 h.2 M F m) (H.keep k.1 k.2 M F m),
      ← h.3 M l f F m e, ← k.3 M l f F m e]; rfl
  have := add_mem (a.add (s.map ι) (t.map ι)) (add_mem h.4 k.4)
  rwa [sub_add_sub_comm _ (tr ι x), sub_add_sub_cancel, ← map_add, ← map_add] at this

theorem mul {s t x y} (h : Rep' ι a σ τ ell s x) (k : Rep' ι a σ τ ell t y) : Rep' ι a σ τ ell (s * t) (x * y) := by
  refine ⟨fun g m w hw => ?_, mul_mem h.2 k.2, fun M _ _ l f F m e => by
    rw [map_mul, map_mul, torusHeckeAction_mul, Module.End.mul_apply]; exact h.3 M l _ _ (H.keep k.1 k.2 M F m) (k.3 M l f F m e), ?_⟩
  · obtain ⟨u, hu, z, hz, rfl⟩ := Finset.mem_mul.1 (support_coeff_mul_subset x y m)
    rw [map_mul, h.1 u hu w hw, k.1 z hz w hw, one_mul]
  have := add_mem (a.mul (t.map ι) (s.map ι)) (add_mem (a.mem (s.map ι) _ k.4) (Ideal.mul_mem_left _ (tr ι y) h.4))
  rwa [sub_mul, mul_sub, sub_add_sub_cancel, sub_add_sub_cancel, ← tr_mul, ← map_mul, mul_comm t] at this

theorem slice (tm : ¬ Wild p v) {M : Type} [AddCommGroup M] [Module O M] {F} (h : F ∈ SchwartzLifting.A M _ σ) (g x k) (m : k ∈ lev' p N b c.S v) :
    F (g * localToAdelicGL v (x * k)) = F (g * localToAdelicGL v x) := by
  obtain ⟨j, e⟩ : ∃ j : Lev' p N b c.S, j.1 = localToAdelicGL v k := ⟨⟨_, loc_mem m⟩, rfl⟩
  rw [map_mul, ← mul_assoc, ← e, h.2, ArtinAllFieldsLemmas.HeckeInducedModuleConv.act_fix _ _ (H.triv _ fun w h => by simp [e, cmp_loc_ne (show w ≠ v from fun e => tm (e ▸ h))])]

theorem shift (tm : ¬ Wild p v) (m : v ∈ c.S) {M : Type} [AddCommGroup M] [Module O M] {F} (h : F ∈ SchwartzLifting.A M _ σ)
    (fix : ∀ n : Lev' p N b c.S, n.1 ∈ Up N (· ∈ c.S) → ell ∘ₗ σ n = ell) (l i g) :
    SchwartzLifting.e (Up N (· ∈ c.S)) (Lev' p N b c.S) τ l ell (fun g => hs (lev' p N b c.S v) (Loc.diag (tail v i))⁻¹ fun x => F (g * localToAdelicGL v x)) g =
      SchwartzLifting.e (Up N (· ∈ c.S)) (Lev' p N b c.S) τ l ell F (g * localToAdelicGL v (Loc.diag (tail v i))⁻¹) := by
  have P : Pos (lev' p N b c.S v) upU (Loc.diag (tail v i))⁻¹ := by rw [lev_tame m tm]; exact pos_up (anti_tail v i)
  have com : Commute τ (localToAdelicGL v (Loc.diag (tail v i))⁻¹) := gl_ext fun w => by
    obtain rfl | ne := eq_or_ne w v
    · obtain ⟨d, e⟩ := H.diag w m
      rw [map_mul, map_mul, cmp_loc, ← e, ← map_inv, ← map_mul, mul_comm, map_mul]
    · simp [cmp_loc_ne ne]
  generalize (Loc.diag (tail v i))⁻¹ = d at *
  obtain ⟨I, _, r, R, e⟩ := P.exists_reps
  obtain ⟨C, R⟩ : IsContracting₂ (Lev' p N b c.S) (Up N (· ∈ c.S)) _ ∧ Reps (Lev' p N b c.S) (Lev' p N b c.S ⊓ Up N (· ∈ c.S)) _ _ := globalise (by exact if_pos m) P.1 R
  have := R.integral C (F := fun x => SchwartzLifting.ellTensorId ell (F (g * τ ^ l * x))) (fun x k j u => by
    rw [← mul_assoc, h.2 _ ⟨k, j⟩, ArtinAllFieldsLemmas.ProjectionSchwartzTorsion.ellTensorId_tensorCoeffAction _ _ _ 1 ((fix _ (inv_mem u)).trans (one_smul ..).symm), one_smul])
    (by simpa only [← mul_assoc] using ArtinAllFieldsLemmas.ProjectionSchwartzTorsion.finite_terms (ell := ell) closed_Up H.opn h (g * τ ^ l * localToAdelicGL v d))
  simp only [fun g => e (fun x => F (g * localToAdelicGL v x)) (H.slice tm h g)]
  simpa only [SchwartzLifting.e, map_sum, (localToAdelicGL v).map_mul, mul_assoc, (com.pow_left l).left_comm] using this

variable (sph : ∀ x, a.op (.X x) = gen b c.S x) (fix : ∀ n : Lev' p N b c.S, n.1 ∈ Up N (· ∈ c.S) → ell ∘ₗ σ n = ell)
include sph fix

theorem stands_X (tm : ¬ Wild p v) (i) : ∃ x, Rep' ι a σ τ ell (.X (⟨v, tm⟩, i)) x := by
  have ex := symm_reps (U := lev' p N b c.S v) (d := if v ∈ c.S then (Loc.diag (tail v i))⁻¹ else dg v i) (d' := el c.S v i) (it (F := Fv K v) (N := N)) (invTranspose_invTranspose₁₁ (v := v) (N := N))
    (by by_cases m : v ∈ c.S; exacts [by rw [lev_tame m tm]; exact it_mem_big, by rw [lev_off' m]; exact invTranspose_mem_maxCompact]) fin_lev (by split_ifs <;> simp only [dg, map_inv, it_diag_eq_inv])
    (by unfold el; split_ifs with m; exacts [by simp [it_diag_eq_inv], (lev_off' m).ge (inv_it_dg_mul_tk_mem_maxCompact i)])
  generalize Set.Finite.toFinset _ = s at ex
  obtain ⟨r, R⟩ := ex
  have supp {h} (m : h ∈ (∑ x ∈ s, single (localToAdelicGL v (r x)) (1 : O)).coeff.support) : ∃ y, h = localToAdelicGL v y := by
    rw [coeff_sum] at m
    obtain ⟨x, -, m⟩ := Finsupp.mem_support_finsetSum _ m
    exact ⟨_, Finset.mem_singleton.1 (Finsupp.support_single_subset m)⟩
  have tl {M : Type} [AddCommGroup M] [Module O M] (F) : ArithmeticGroupCohomology.transl M (∑ x ∈ s, single (localToAdelicGL v (r x)) (1 : O)) F = fun g => ∑ x ∈ s, F (g * localToAdelicGL v (r x)) := by
    ext; simp [ArithmeticGroupCohomology.transl]
  refine ⟨∑ x ∈ s, single (localToAdelicGL v (r x)) 1, fun h m w hw => ?_, sum_mem_hecke (by exact if_neg tm) fun F h => (R F h).1, fun M _ _ l f F h e => funext fun g => ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := supp m
    exact cmp_loc_ne (fun e : w = v => tm (e ▸ hw)) _
  · rw [subst, MvPolynomial.bind₁_X_right, ixs]
    dsimp only
    split_ifs at R ⊢ with m
    · rw [act_prod f m, e, ← tail, ← H.shift tm m h fix, tl]
      simp only [fun g => (R (fun x => F (g * localToAdelicGL v x)) (H.slice tm h g)).1]
    rw [ArtinAllFieldsLemmas.HeckeInducedModuleConv.e_comm closed_Up H.opn σ τ l ell _ (fun h k => by
      obtain ⟨y, rfl⟩ := supp k
      exact ⟨comm_loc (H.off v m) y, fun n k => comm_loc ((mem_split.1 k v).2 m) y⟩) h,
      ← e, tl, Finset.prod_singleton, torusHeckeAction_X, if_neg m, hecke_eq_hs, ← lev_off' (p := p) (b := b) m]
    exact (R _ fun x k h => slice_inv f.2 m g x k ((lev_off' m).le h)).1
  rw [MvPolynomial.map_X, ← Submodule.Quotient.eq, sph]
  simpa only [gen, ArithmeticGroupCohomology.dbl, hs, sum_lev, ← Submodule.mkQ_apply, map_sum, tr_single, map_one, map_inv] using
    (R (fun x => (ArithmeticGroupCohomology.Level.triv ℂ (Lev' p N b c.S)).ideal.mkQ (single (localToAdelicGL v x) 1)) cos_lev).2

variable (ι) in
theorem exists_stands : ∃ op : MvPolynomial (Var K p N) O →ₗ[O] MonoidAlgebra O (GLa K N), ∀ T, Rep' ι a σ τ ell T (op T) := by
  have ex (T) : ∃ x, Rep' ι a σ τ ell T x := by
    induction T using MvPolynomial.induction_on with
    | C r => exact ⟨_, H.const r⟩
    | add s t h k => exact ⟨_, H.add h.choose_spec k.choose_spec⟩
    | mul_X s x h => exact ⟨_, H.mul h.choose_spec (H.stands_X sph fix x.1.2 x.2).choose_spec⟩
  choose x hx using ex
  have e := MvPolynomial.basisMonomials (Var K p N) O
  refine ⟨e.constr O fun d => x (e d), fun T => ?_⟩
  induction e.mem_span T using Submodule.span_induction with
  | mem _ m => obtain ⟨d, rfl⟩ := m; rw [e.constr_basis]; exact hx _
  | zero => simpa only [map_zero] using H.const (a := a) (ι := ι) (ell := ell) 0
  | add _ _ _ _ h k => rw [map_add]; exact H.add h k
  | smul r _ _ h => rw [map_smul, Algebra.smul_def, Algebra.smul_def]; exact H.mul (H.const r) h

end ArtinAllFields.GaloisLifts.TameLevel.TameControl.Setup
