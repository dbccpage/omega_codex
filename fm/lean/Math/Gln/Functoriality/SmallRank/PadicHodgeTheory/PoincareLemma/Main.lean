import Gln.Functoriality.SmallRank.PadicHodgeTheory.PoincareLemma.CoproductBases
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PoincareLemma.ChartLifts
import Gln.Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.TotalComplexes
import Mathlib
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PoincareLemma.Thickenings
import Gln.Functoriality.SmallRank.PadicHodgeTheory.ToricTower.RootSystems
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PoincareLemma.AmaxThickening
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PoincareLemma.ChangeOfCategory
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.WittQuotients
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.ExtDimensionShifting
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PoincareLemma.AmaxFlat
import Gln.Functoriality.SmallRank.PadicHodgeTheory.ToricTower.Main
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.AdicCompletion
import Gln.Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.Statement
import Gln.Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.KoszulComplexes
import Gln.Functoriality.SmallRank.Schemes.TopForms.EtaleCharts
section

open CategoryTheory Ideal PadicHodge Function
set_option linter.unusedSectionVars false

namespace PerfectRingCohomology.CrystallinePoincareLemma
noncomputable section
section
variable {Q : Type} [CommRing Q] {d : ℕ}
def up1 (j : Fin d) (v : Fin d → ℕ) : Fin d → ℕ := update v j (v j + 1)
theorem incrementIndex_injective (j : Fin d) : Function.Injective (up1 j) := fun v v' h => funext fun i => by
  have := congrFun h i
  by_cases e : i = j
  · subst e; simpa [up1] using this
  · simpa [up1, e] using this
theorem incrementIndex_comm (i j : Fin d) (v) : up1 i (up1 j v) = up1 j (up1 i v) := by
  by_cases e : i = j
  · rw [e]
  · funext k
    by_cases a : k = i <;> by_cases b : k = j <;> simp_all [up1, update_apply]
theorem incrementIndex_update {j : Fin d} {v : Fin d → ℕ} (h : v j ≠ 0) : up1 j (update v j (v j - 1)) = v := by
  rw [up1, update_idem, update_self, Nat.sub_add_cancel (Nat.pos_of_ne_zero h), update_eq_self]
def sh (j : Fin d) : ((Fin d → ℕ) →₀ Q) →ₗ[Q] ((Fin d → ℕ) →₀ Q) := Finsupp.lcomapDomain _ (incrementIndex_injective j)
theorem sh_apply (j : Fin d) (x : (Fin d → ℕ) →₀ Q) (v) : sh j x v = x (up1 j v) := rfl
theorem sh_single (j : Fin d) (v) (b : Q) :
    sh j (Finsupp.single (up1 j v) b) = Finsupp.single v b := by
  ext u; rw [sh_apply, Finsupp.single_apply_left (incrementIndex_injective j)]
theorem sh_single0 (j : Fin d) (v) (h : v j = 0) (b : Q) : sh j (Finsupp.single v b) = 0 := by
  ext u
  rw [sh_apply, Finsupp.single_eq_of_ne fun e => by simpa [up1, h] using congrFun e j]; rfl
theorem sh_comm (i j : Fin d) (x : (Fin d → ℕ) →₀ Q) : sh i (sh j x) = sh j (sh i x) := by
  ext u; simp only [sh_apply, incrementIndex_comm i j]
theorem sh_ker (x : (Fin d → ℕ) →₀ Q) (h : ∀ j, sh j x = 0) : x = Finsupp.single 0 (x 0) := by
  ext v
  by_cases e : v = 0
  · rw [e, Finsupp.single_eq_same]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 e
    rw [Finsupp.single_eq_of_ne e, ← incrementIndex_update hj, ← sh_apply, h]; rfl
theorem sh_onto (k : Fin d) (x : (Fin d → ℕ) →₀ Q) (h : ∀ i < k, sh i x = 0) :
    ∃ y, (∀ i < k, sh i y = 0) ∧ sh k y = x := by
  refine ⟨x.mapDomain (up1 k), fun i hi => ?_, ?_⟩
  · ext v
    rw [sh_apply]
    by_cases e : v k = 0
    · exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨u, hu⟩ => by
        simpa [up1, e, hi.ne'] using congrFun hu k
    · rw [← incrementIndex_update e, incrementIndex_comm, Finsupp.mapDomain_apply_of_injective (incrementIndex_injective k), ← sh_apply, h i hi]; rfl
  · ext v; rw [sh_apply, Finsupp.mapDomain_apply_of_injective (incrementIndex_injective k)]
end
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {d : ℕ}
variable {W : Type} [CommRing W] {ν : R₀ →+* W ⧸ span {(p : W)}} {R : Type} [CommRing R] [Algebra R₀ R]
variable {T : Fin d → R}
theorem wB_update_sub_eq_sum_antidiagonal {B : Th p W} (r l : Fin d → B.B) (i : Fin d) (s : B.B) (hs : s ∈ B.J)
    (hw : r i - l i ∈ B.J) (v : Fin d → ℕ) : wB r (update l i (l i - s)) v =
      ∑ a ∈ Finset.HasAntidiagonal.antidiagonal (v i), dp s a.2 * wB r l (update v i a.1) := by
  have k : ∀ u, wB r l (update v i u) = dp (r i - l i) u * ∏ j ∈ Finset.univ.erase i,
      dp (r j - l j) (v j) := fun u => by
    rw [wB, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), update_self]
    exact congrArg _ (Finset.prod_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)])
  rw [wB, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), update_self,
    show r i - (l i - s) = (r i - l i) + s by ring, (dpAll W B).add _ hw _ hs, Finset.sum_mul,
    Finset.prod_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]]
  exact Finset.sum_congr rfl fun a _ => by rw [k]; ring
def ShiftsFamily {N : Type} [AddCommGroup N] (δ : N →+ N) (j : Fin d) (e : (Fin d → ℕ) → N) : Prop :=
  (∀ v, δ (e (up1 j v)) = e v) ∧ ∀ v, v j = 0 → δ (e v) = 0
theorem ShiftsFamily.tr {N : Type} [CommRing N] {δ : N →+ N} {j : Fin d} {e e' : (Fin d → ℕ) → N}
    (h : ShiftsFamily δ j e) (i : Fin d) (c : ℕ → N) (hc : ∀ k x, δ (c k * x) = c k * δ x)
    (h' : ∀ v, e' v = ∑ a ∈ Finset.HasAntidiagonal.antidiagonal (v i), c a.2 * e (update v i a.1)) :
    ShiftsFamily δ j e' := by
  by_cases ij : i = j
  · subst ij
    refine ⟨fun v => ?_, fun v hv => ?_⟩
    · rw [h', h', up1, update_self, Finset.Nat.sum_antidiagonal_succ, map_add, hc, h.2 _ (by simp),
        mul_zero, zero_add, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hc, ← h.1 (update v i a.1)]; simp [up1]
    · rw [h', hv]; simp [hc, h.2]
  · refine ⟨fun v => ?_, fun v hv => ?_⟩
    · rw [h', h', up1, update_of_ne ij, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hc, ← h.1 (update v i a.1), up1, update_of_ne (Ne.symm ij), update_comm ij]
    · rw [h', map_sum]
      exact Finset.sum_eq_zero fun a _ => by
        rw [hc, h.2 _ (by rw [update_of_ne (Ne.symm ij), hv]), mul_zero]
namespace Cop
variable {L : Lift ν T} (K : Cop L)
theorem shiftsFamily_of_isCoordinateLift {c : ThR ν R} {n : ℕ} {δ : (K.B c).Q n →+ (K.B c).Q n} {j : Fin d}
    (lin : ∀ b x, δ ((K.l c).Q n b * x) = (K.l c).Q n b * δ x) {t t'} (h : IsCoordinateLift T c t) (h' : IsCoordinateLift T c t')
    (H : ShiftsFamily δ j fun v => (K.B c).pr n (K.w c t v)) : ShiftsFamily δ j fun v => (K.B c).pr n (K.w c t' v) := by
  classical
  have key : ∀ S : Finset (Fin d), ShiftsFamily δ j fun v => (K.B c).pr n (K.w c (S.piecewise t' t) v) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using H
    | insert i S hi ih =>
      have hS : IsCoordinateLift T c (S.piecewise t' t) := fun k => by
        by_cases e : k ∈ S
        · rw [Finset.piecewise_eq_of_mem _ _ _ e]; exact h' k
        · rw [Finset.piecewise_eq_of_notMem _ _ _ e]; exact h k
      refine ih.tr i (fun k => (K.l c).Q n (c.1.pr n (dp (S.piecewise t' t i - t' i) k)))
        (fun k => lin _) fun v => ?_
      have := wB_update_sub_eq_sum_antidiagonal (fun j => K.r c (L.t j)) (fun j => (K.l c).f (S.piecewise t' t j)) i
        ((K.l c).f (S.piecewise t' t i - t' i)) ((K.l c).hJ (hS.sub h' i)) (K.w_mem hS i) v
      refine Eq.trans (congrArg (fun l => (K.B c).pr n (wB _ l v)) (funext fun k => ?_))
        ((congrArg ((K.B c).pr n) this).trans ?_)
      · rw [Finset.piecewise_insert, map_sub, sub_sub_cancel]
        exact apply_update (fun _ => (K.l c).f) _ i _ k
      · rw [map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_mul, ← (dpAll W c.1).map (K.B c) (K.l c).f _ (hS.sub h' i)]; rfl
  simpa using key Finset.univ
theorem der : Nonempty K.Der := by
  choose t ht using fun (c : ThR ν R) j => Ideal.Quotient.mk_surjective (c.2.1 (T j))
  have ht : ∀ c, IsCoordinateLift T c (t c) := ht
  let δ : ∀ n (_ : Fin d) c, (K.B c).Q n →+ (K.B c).Q n := fun n j c =>
    (K.bE (ht c) n).toAddMonoidHom.comp ((sh j).toAddMonoidHom.comp (K.bE (ht c) n).symm.toAddMonoidHom)
  have e : ∀ n j c x, δ n j c (K.bE (ht c) n x) = K.bE (ht c) n (sh j x) := fun n j c x =>
    congrArg (fun y => K.bE (ht c) n (sh j y)) ((K.bE (ht c) n).symm_apply_apply x)
  have z : ∀ n j c x, δ n j c (K.bE (ht c) n x) = 0 ↔ sh j x = 0 := fun n j c x => by
    rw [e, map_eq_zero_iff _ (K.bE (ht c) n).injective]
  have lin : ∀ n j c b x, δ n j c ((K.l c).Q n b * x) = (K.l c).Q n b * δ n j c x := fun n j c b x => by
    obtain ⟨x, rfl⟩ := (K.bE (ht c) n).surjective x
    rw [← bE_smul_eq_mul, e, e, map_smul, bE_smul_eq_mul]
  have w1 : ∀ n c v, (K.B c).pr n (K.w c (t c) v) = K.bE (ht c) n (Finsupp.single v 1) := fun n c v => by
    rw [bE_single_eq_mul_pr, map_one, one_mul]
  have l0 : ∀ n c b, K.bE (ht c) n (Finsupp.single 0 b) = (K.l c).Q n b := fun n c b => by
    rw [bE_single_eq_mul_pr, show K.w c (t c) 0 = 1 from Finset.prod_eq_one (s := Finset.univ) fun j _ =>
      (dpAll W (K.B c)).zero (K.w_mem (ht c) j), map_one, mul_one]
  have sf : ∀ n j c, ShiftsFamily (δ n j c) j fun v => (K.B c).pr n (K.w c (t c) v) := fun n j c =>
    ⟨fun v => by beta_reduce; rw [w1, w1, e, sh_single],
      fun v h => by beta_reduce; rw [w1, e, sh_single0 _ _ h, map_zero]⟩
  refine ⟨⟨δ, lin, fun n j c c' u x => ?_, fun n i j c x => ?_, fun n c b b' h => ?_, fun n c x => ?_,
    fun n c k x h => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := (K.bE (ht c) n).surjective x
    have H := K.shiftsFamily_of_isCoordinateLift (lin n j c') (ht c') ((ht c).map u) (sf n j c')
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y a b => simp only [map_add, a, b]
    | single v b =>
      rw [bE_single_eq_mul_pr, lin, map_mul ((K.k.L.map u).1.Q n), map_mul ((K.k.L.map u).1.Q n), l_Q, lin, Th.pdThickening_map_proj, K.w_map dpAll u (ht c)]
      congr 1
      by_cases hv : v j = 0
      · exact (H.2 v hv).trans ((congrArg _ ((sf n j c).2 v hv)).trans (map_zero _)).symm
      · rw [← incrementIndex_update hv]
        exact (H.1 _).trans ((congrArg _ ((sf n j c).1 _)).trans
          (congrArg ((K.B c').pr n) (K.w_map dpAll u (ht c) _))).symm
  · obtain ⟨x, rfl⟩ := (K.bE (ht c) n).surjective x
    rw [e, e, e, e, sh_comm]
  · rw [← l0, ← l0] at h
    exact Finsupp.single_injective _ ((K.bE (ht c) n).injective h)
  · obtain ⟨x, rfl⟩ := (K.bE (ht c) n).surjective x
    simp only [z]
    refine ⟨fun h => ⟨x 0, by rw [← l0, ← sh_ker x h]⟩, fun ⟨b, hb⟩ j => ?_⟩
    rw [← l0] at hb
    rw [← (K.bE (ht c) n).injective hb, sh_single0 _ _ rfl]
  · obtain ⟨x, rfl⟩ := (K.bE (ht c) n).surjective x
    obtain ⟨y, h1, h2⟩ := sh_onto k x fun i hi => (z n i c x).1 (h i hi)
    exact ⟨K.bE (ht c) n y, fun i hi => (z n i c y).2 (h1 i hi), by rw [e, h2]⟩
end Cop
end
end PerfectRingCohomology.CrystallinePoincareLemma
end
section

open CategoryTheory CategoryTheory.Abelian Function
open scoped TensorProduct

namespace PerfectRingCohomology.CrystallinePoincareLemma
noncomputable section
variable {C C' : Type 1} [Category.{0} C] [Category.{0} C'] {Λ Λ' : Type} [CommRing Λ] [CommRing Λ']
section
variable {σ : Λ →+* Λ'} (G : C' ⥤ C) {P : Fab C} {P' : Fab C'} (e : P' ⟶ G ⋙ P)
  {F₁ F₂ F₃ : C ⥤ ModuleCat.{0} Λ} {F₁' F₂' F₃' : C' ⥤ ModuleCat.{0} Λ'}
  {f : F₁ ⟶ F₂} {g : F₂ ⟶ F₃} {f' : F₁' ⟶ F₂'} {g' : F₂' ⟶ F₃'}
  {a₁ : (ab Λ).obj (G ⋙ F₁) ⟶ (ab Λ').obj F₁'} {a₂ : (ab Λ).obj (G ⋙ F₂) ⟶ (ab Λ').obj F₂'}
  {a₃ : (ab Λ).obj (G ⋙ F₃) ⟶ (ab Λ').obj F₃'}
theorem cmp_map (h₁ : Semi σ a₁) (h₂ : Semi σ a₂)
    (c : a₁ ≫ (ab Λ').map f' = (ab Λ).map (G.whiskerLeft f) ≫ a₂) {q : ℕ} (x : FunctorExtGroup P F₁ q) :
    cmp G e a₂ h₂ q (FunctorExtGroup.map f x) = FunctorExtGroup.map f' (cmp G e a₁ h₁ q x) := by
  change FunctorExtGroup.semilinearMap₂ a₂ h₂ (FunctorExtGroup.pb e (FunctorExtGroup.res G (FunctorExtGroup.map f x))) = FunctorExtGroup.map f' (FunctorExtGroup.semilinearMap₂ a₁ h₁ (FunctorExtGroup.pb e (FunctorExtGroup.res G x)))
  rw [FunctorExtGroup.res_map, ← FunctorExtGroup.map_pre]
  generalize FunctorExtGroup.pb e (FunctorExtGroup.res G x) = y
  exact (post_post (P := P') y _ _).trans ((congrArg (fun u => Ext.comp (X := P') y (Ext.mk₀ u)
    (add_zero q)) c.symm).trans (post_post (P := P') y _ _).symm)
theorem cmp_δ (h : FunctorShortExact f g) (h' : FunctorShortExact f' g') (h₁ : Semi σ a₁) (h₃ : Semi σ a₃)
    (c₁ : a₁ ≫ (ab Λ').map f' = (ab Λ).map (G.whiskerLeft f) ≫ a₂)
    (c₂ : a₂ ≫ (ab Λ').map g' = (ab Λ).map (G.whiskerLeft g) ≫ a₃) {q : ℕ} (x : FunctorExtGroup P F₃ q) :
    cmp G e a₁ h₁ (q + 1) (FunctorExtGroup.δ h P q x) = FunctorExtGroup.δ h' P' q (cmp G e a₃ h₃ q x) := by
  change FunctorExtGroup.semilinearMap₂ a₁ h₁ (FunctorExtGroup.pb e (FunctorExtGroup.res G (FunctorExtGroup.δ h P q x))) =
    FunctorExtGroup.δ h' P' q (FunctorExtGroup.semilinearMap₂ a₃ h₃ (FunctorExtGroup.pb e (FunctorExtGroup.res G x)))
  rw [FunctorExtGroup.res_δ, ← FunctorExtGroup.δ_pre]
  exact FunctorShortExact.nat (h.wh G) h' a₁ a₂ a₃ c₁ c₂ _
end
section
variable [Algebra Λ Λ'] [Module.Flat Λ Λ'] (G : C' ⥤ C) {P : Fab C} {P' : Fab C'} (e : P' ⟶ G ⋙ P)
  {F₁ F₂ F₃ : C ⥤ ModuleCat.{0} Λ} {F₁' F₂' F₃' : C' ⥤ ModuleCat.{0} Λ'}
  {f : F₁ ⟶ F₂} {g : F₂ ⟶ F₃} {f' : F₁' ⟶ F₂'} {g' : F₂' ⟶ F₃'}
  {a₁ : (ab Λ).obj (G ⋙ F₁) ⟶ (ab Λ').obj F₁'} {a₂ : (ab Λ).obj (G ⋙ F₂) ⟶ (ab Λ').obj F₂'}
  {a₃ : (ab Λ).obj (G ⋙ F₃) ⟶ (ab Λ').obj F₃'}
abbrev lT {A B : Type*} [AddCommGroup A] [Module Λ A] [AddCommGroup B] [Module Λ B] (u : A →ₗ[Λ] B) :
    Λ' ⊗[Λ] A →ₗ[Λ'] Λ' ⊗[Λ] B := TensorProduct.AlgebraTensorModule.lTensor Λ' Λ' u
theorem baseChangeMap_exact {A B D : Type*} [AddCommGroup A] [Module Λ A] [AddCommGroup B] [Module Λ B]
    [AddCommGroup D] [Module Λ D] {u : A →ₗ[Λ] B} {v : B →ₗ[Λ] D} (h : Exact u v) :
    Exact (lT (Λ' := Λ') u) (lT (Λ' := Λ') v) := Module.Flat.lTensor_exact Λ' h
theorem baseChangeMap_injective {A B : Type*} [AddCommGroup A] [Module Λ A] [AddCommGroup B] [Module Λ B]
    {u : A →ₗ[Λ] B} (h : Injective u) : Injective (lT (Λ' := Λ') u) :=
  Module.Flat.lTensor_preserves_injective_linearMap _ h
theorem cmp_step (h : FunctorShortExact f g) (h' : FunctorShortExact f' g') (h₁ : Semi (algebraMap Λ Λ') a₁)
    (h₂ : Semi (algebraMap Λ Λ') a₂) (h₃ : Semi (algebraMap Λ Λ') a₃)
    (c₁ : a₁ ≫ (ab Λ').map f' = (ab Λ).map (G.whiskerLeft f) ≫ a₂)
    (c₂ : a₂ ≫ (ab Λ').map g' = (ab Λ).map (G.whiskerLeft g) ≫ a₃) (c : Λ') (q₀ : ℕ)
    (i₂ : ∀ q ≤ q₀, IsoUp c (semilinearExtend (cmp G e a₂ h₂ q))) (i₃ : ∀ q ≤ q₀, IsoUp c (semilinearExtend (cmp G e a₃ h₃ q))) :
    ∀ q ≤ q₀, IsoUp (c ^ 3) (semilinearExtend (cmp G e a₁ h₁ q)) := by
  have sf : ∀ q x, semilinearExtend (cmp G e a₂ h₂ q) (lT (FunctorExtGroup.map f) x) = FunctorExtGroup.map f' (semilinearExtend (cmp G e a₁ h₁ q) x) :=
    fun q => semilinearExtend_comm (cmp_map G e h₁ h₂ c₁)
  have sg : ∀ q x, semilinearExtend (cmp G e a₃ h₃ q) (lT (FunctorExtGroup.map g) x) = FunctorExtGroup.map g' (semilinearExtend (cmp G e a₂ h₂ q) x) :=
    fun q => semilinearExtend_comm (cmp_map G e h₂ h₃ c₂)
  have sd : ∀ q x, semilinearExtend (cmp G e a₁ h₁ (q + 1)) (lT (FunctorExtGroup.δ h P q) x) =
      FunctorExtGroup.δ h' P' q (semilinearExtend (cmp G e a₃ h₃ q) x) := fun q => semilinearExtend_comm (cmp_δ G e h h' h₁ h₃ c₁ c₂)
  have c3 : c * c * c = c ^ 3 := by ring
  intro q hq
  cases q with
  | zero =>
    have i2 := i₂ 0 hq
    have i3 := i₃ 0 hq
    refine ⟨fun y hy => ?_, fun z => ?_⟩
    · have := i2.1 (lT (FunctorExtGroup.map f) y) (by rw [sf, hy, map_zero])
      rw [← map_smul] at this
      have := baseChangeMap_injective (Λ' := Λ') (FunctorExtGroup.inj₀ h P) (this.trans (map_zero _).symm)
      rw [pow_succ, pow_two, mul_smul, mul_smul, this, smul_zero, smul_zero]
    · obtain ⟨y, hy⟩ := i2.2 (FunctorExtGroup.map f' z)
      have e₀ : c • lT (FunctorExtGroup.map g) y = 0 := i3.1 _ (by
        rw [sg, hy, map_smul, (FunctorExtGroup.ex₂ h' P' 0).apply_apply_eq_zero, smul_zero])
      rw [← map_smul] at e₀
      obtain ⟨w, hw⟩ := (baseChangeMap_exact (Λ' := Λ') (FunctorExtGroup.ex₂ h P 0) _).1 e₀
      have : semilinearExtend (cmp G e a₁ h₁ 0) w = (c * c) • z := FunctorExtGroup.inj₀ h' P' (by
        rw [← sf, hw, map_smul, hy, map_smul, mul_smul])
      exact ⟨c • w, by rw [map_smul, this, smul_smul]; congr 1; ring⟩
  | succ q =>
    have a2 := i₂ q (by omega)
    have a3 := i₃ q (by omega)
    have b2 := i₂ (q + 1) hq
    have b3 := i₃ (q + 1) hq
    refine ⟨fun y hy => ?_, fun z => ?_⟩
    · rw [← c3]
      exact four_inj (baseChangeMap_exact (FunctorExtGroup.ex₃ h P q)) (baseChangeMap_exact (FunctorExtGroup.ex₁ h P q)) (FunctorExtGroup.ex₃ h' P' q)
        (semilinearExtend_comm (cmp_map G e h₂ h₃ c₂)) (sd q) (sf (q + 1)) a2.2 a3.1 b2.1 y hy
    · rw [← c3]
      exact four_surj (baseChangeMap_exact (FunctorExtGroup.ex₂ h P (q + 1))) (FunctorExtGroup.ex₁ h' P' q) (FunctorExtGroup.ex₂ h' P' (q + 1))
        (sd q) (sf (q + 1)) (sg (q + 1)) a3.2 b2.2 b3.1 z
theorem FunctorExtGroup₂.map_bij {F F' : C ⥤ ModuleCat.{0} Λ} (b : F ≅ F') (P : Fab C) (q : ℕ) :
    Bijective (FunctorExtGroup.map (P := P) (q := q) b.hom) := by
  refine bijective_iff_has_inverse.2 ⟨FunctorExtGroup.map b.inv, fun x => ?_, fun x => ?_⟩
  · exact (FunctorExtGroup.mapA_comp b.hom b.inv x).symm.trans ((congrArg (FunctorExtGroup.mapA · x) b.hom_inv_id).trans (FunctorExtGroup.mapA_id x))
  · exact (FunctorExtGroup.mapA_comp b.inv b.hom x).symm.trans ((congrArg (FunctorExtGroup.mapA · x) b.inv_hom_id).trans (FunctorExtGroup.mapA_id x))
theorem cmp_iso (b : F₁ ≅ F₂) (b' : F₁' ≅ F₂') (h₁ : Semi (algebraMap Λ Λ') a₁)
    (h₂ : Semi (algebraMap Λ Λ') a₂)
    (c₁ : a₁ ≫ (ab Λ').map b'.hom = (ab Λ).map (G.whiskerLeft b.hom) ≫ a₂) (c : Λ') (q : ℕ)
    (i : IsoUp c (semilinearExtend (cmp G e a₂ h₂ q))) : IsoUp c (semilinearExtend (cmp G e a₁ h₁ q)) := by
  have s : ∀ x, semilinearExtend (cmp G e a₂ h₂ q) (lT (FunctorExtGroup.map b.hom) x) = FunctorExtGroup.map b'.hom (semilinearExtend (cmp G e a₁ h₁ q) x) :=
    semilinearExtend_comm (cmp_map G e h₁ h₂ c₁)
  have bj := FunctorExtGroup₂.map_bij b P q
  have bj' := FunctorExtGroup₂.map_bij b' P' q
  refine ⟨fun y hy => baseChangeMap_injective (Λ' := Λ') bj.1 ?_, fun z => ?_⟩
  · rw [map_smul, map_zero]; exact i.1 _ (by rw [s, hy, map_zero])
  · obtain ⟨y, hy⟩ := i.2 (FunctorExtGroup.map b'.hom z)
    obtain ⟨w, rfl⟩ := LinearMap.lTensor_surjective Λ' bj.2 y
    exact ⟨w, bj'.1 (by rw [map_smul, ← hy]; exact (s w).symm)⟩
end
end
end PerfectRingCohomology.CrystallinePoincareLemma
end
section

open CategoryTheory CategoryTheory.Abelian Function
open scoped TensorProduct

namespace PerfectRingCohomology.CrystallinePoincareLemma
noncomputable section
namespace H
variable {C C' : Type 1} [Category.{0} C] [Category.{0} C'] {Λ Λ' : Type} [CommRing Λ] [CommRing Λ']
  {d : ℕ} {F : C ⥤ ModuleCat.{0} Λ} {F' : C' ⥤ ModuleCat.{0} Λ'}
def sub (D : Fin d → (F ⟶ F)) (k : ℕ) (c : C) : Submodule Λ (F.obj c) where
  carrier := {x | ∀ i : Fin d, i.1 < k → (D i).app c x = 0}
  add_mem' ha hb i hi := by rw [map_add, ha i hi, hb i hi, add_zero]
  zero_mem' _ _ := map_zero _
  smul_mem' r _ h i hi := by rw [map_smul, h i hi, smul_zero]
def PartialKernelFunctor (D : Fin d → (F ⟶ F)) (k : ℕ) : C ⥤ ModuleCat.{0} Λ where
  obj c := ModuleCat.of Λ (sub D k c)
  map u := ModuleCat.ofHom ((F.map u).hom.restrict fun x hx i hi => by
    change (D i).app _ (F.map u x) = 0
    rw [NatTrans.naturality_apply, hx i hi, map_zero])
  map_id c := by ext x; exact congrArg (fun f => ModuleCat.Hom.hom f x.1) (F.map_id c)
  map_comp u v := by ext x; exact congrArg (fun f => ModuleCat.Hom.hom f x.1) (F.map_comp u v)
def incl (D : Fin d → (F ⟶ F)) (k : ℕ) : PartialKernelFunctor D (k + 1) ⟶ PartialKernelFunctor D k where
  app c := ModuleCat.ofHom (Submodule.inclusion fun x hx i hi => hx i (by omega))
def partialKernelZeroIncl (D : Fin d → (F ⟶ F)) : PartialKernelFunctor D 0 ⟶ F where
  app c := ModuleCat.ofHom (Submodule.subtype _)
def PartialKernelOperator (D : Fin d → (F ⟶ F)) (hc : ∀ i j c x, (D i).app c ((D j).app c x) = (D j).app c ((D i).app c x))
    (k : Fin d) : PartialKernelFunctor D k ⟶ PartialKernelFunctor D k where
  app c := ModuleCat.ofHom (((D k).app c).hom.restrict fun x hx i hi => by
    change (D i).app c ((D k).app c x) = 0
    rw [hc, hx i hi, map_zero])
  naturality _ _ u := by ext x; exact Subtype.ext (NatTrans.naturality_apply (D k) u x.1)
theorem shortExact_partialKernel (D : Fin d → (F ⟶ F)) (hc : ∀ i j c x, (D i).app c ((D j).app c x) = (D j).app c ((D i).app c x))
    (ho : ∀ c (k : Fin d) x, (∀ i < k, (D i).app c x = 0) →
      ∃ y, (∀ i < k, (D i).app c y = 0) ∧ (D k).app c y = x) (k : Fin d) :
    FunctorShortExact (incl D k) (PartialKernelOperator D hc k) where
  inj c _ _ e := Subtype.ext (congrArg (fun z : sub D k c => z.1) e)
  ex c x := by
    refine ⟨fun e => ⟨⟨x.1, fun i hi => ?_⟩, Subtype.ext rfl⟩, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · exact x.2 i h
      · rw [Fin.ext h]; exact congrArg Subtype.val e
    · rintro ⟨y, rfl⟩
      exact Subtype.ext (y.2 k (Nat.lt_succ_self _))
  surj c x := by
    obtain ⟨y, h, e⟩ := ho c k x.1 fun i hi => x.2 i hi
    exact ⟨⟨y, fun i hi => h i hi⟩, Subtype.ext e⟩
section
variable (G : C' ⥤ C) (a : (ab Λ).obj (G ⋙ F) ⟶ (ab Λ').obj F')
def aS (c : C') (x : F.obj (G.obj c)) : F'.obj c := (a.app c (ULift.up x)).down
theorem aS_add (c : C') (x y) : aS G a c (x + y) = aS G a c x + aS G a c y :=
  congrArg ULift.down (map_add (a.app c).hom (ULift.up x) (ULift.up y))
theorem aS_nat {c c' : C'} (u : c ⟶ c') (x) : aS G a c' (F.map (G.map u) x) = F'.map u (aS G a c x) :=
  congrArg ULift.down (NatTrans.naturality_apply a u (ULift.up x))
variable {D : Fin d → (F ⟶ F)} {D' : Fin d → (F' ⟶ F')}
  (hD : ∀ j, a ≫ (ab Λ').map (D' j) = (ab Λ).map (G.whiskerLeft (D j)) ≫ a)
include hD
theorem aS_D (j c x) : (D' j).app c (aS G a c x) = aS G a c ((D j).app (G.obj c) x) :=
  congrArg (fun u : (ab Λ).obj (G ⋙ F) ⟶ (ab Λ').obj F' => (u.app c (ULift.up x)).down) (hD j)
def aK (k : ℕ) : (ab Λ).obj (G ⋙ PartialKernelFunctor D k) ⟶ (ab Λ').obj (PartialKernelFunctor D' k) where
  app c := AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun x => ULift.up ⟨aS G a c x.down.1, fun i hi => by
    rw [aS_D G a hD, x.down.2 i hi]
    exact congrArg ULift.down (map_zero (a.app c).hom)⟩) fun x y =>
      congrArg ULift.up (Subtype.ext (aS_add G a c x.down.1 y.down.1)))
  naturality _ _ u := by
    ext x
    exact congrArg ULift.up (Subtype.ext (aS_nat G a u x.down.1))
theorem semi_aK_of_semi {σ : Λ →+* Λ'} (h : Semi σ a) (k : ℕ) : Semi σ (aK G a hD k) := fun r => by
  ext c x
  exact congrArg ULift.up (Subtype.ext (congrArg
    (fun u : (ab Λ).obj (G ⋙ F) ⟶ (ab Λ').obj F' => (u.app c (ULift.up x.down.1)).down) (h r)))
theorem aK_succ_comp_map_incl (k : ℕ) : aK G a hD (k + 1) ≫ (ab Λ').map (incl D' k) =
    (ab Λ).map (G.whiskerLeft (incl D k)) ≫ aK G a hD k := rfl
theorem aK_zero_comp_map_incl0 : aK G a hD 0 ≫ (ab Λ').map (partialKernelZeroIncl D') =
    (ab Λ).map (G.whiskerLeft (partialKernelZeroIncl D)) ≫ a := rfl
theorem aK_comp_map_Dk (hc hc') (k : Fin d) : aK G a hD k ≫ (ab Λ').map (PartialKernelOperator D' hc' k) =
    (ab Λ).map (G.whiskerLeft (PartialKernelOperator D hc k)) ≫ aK G a hD k := by
  ext c x
  exact congrArg ULift.up (Subtype.ext (aS_D G a hD k c x.down.1))
end
def isoOf {F₁ F₂ : C ⥤ ModuleCat.{0} Λ} (f : F₁ ⟶ F₂) (h : ∀ c, Bijective (f.app c)) : F₁ ≅ F₂ :=
  have : ∀ c, IsIso (f.app c) := fun c => (ConcreteCategory.isIso_iff_bijective _).2 (h c)
  have := NatIso.isIso_of_isIso_app f
  asIso f
def top {F₀ : C ⥤ ModuleCat.{0} Λ} {η : F₀ ⟶ F} {D : Fin d → (F ⟶ F)} (h : IsRegularKernelSequence η D) : F₀ ⟶ PartialKernelFunctor D d where
  app c := ModuleCat.ofHom ((η.app c).hom.codRestrict _ fun x i _ => (h.ker c _).2 ⟨x, rfl⟩ i)
  naturality _ _ u := by ext x; exact Subtype.ext (NatTrans.naturality_apply η u x)
theorem top_bij {F₀ : C ⥤ ModuleCat.{0} Λ} {η : F₀ ⟶ F} {D : Fin d → (F ⟶ F)} (h : IsRegularKernelSequence η D) (c) :
    Bijective ((top h).app c) := by
  refine ⟨fun x y e => h.inj c (congrArg Subtype.val e), fun y => ?_⟩
  obtain ⟨b, e⟩ := (h.ker c y.1).1 fun j => y.2 j j.2
  exact ⟨b, Subtype.ext e⟩
theorem partialKernelZeroIncl_bijective (D : Fin d → (F ⟶ F)) (c) : Bijective ((partialKernelZeroIncl D).app c) :=
  ⟨fun _ _ e => Subtype.ext e, fun y => ⟨⟨y, fun _ h => absurd h (Nat.not_lt_zero _)⟩, rfl⟩⟩
end H
open H in
theorem desc : T.Desc := by
  intro d
  refine ⟨3 ^ d, ?_⟩
  intro C C' _ _ Λ Λ' _ _ _ _ G P P' e F₀ F F₀' F' η η' D D' hp hp' a₀ a h₀ h e₀ eD c q₀ hi
  have key : ∀ k ≤ d, ∀ q ≤ q₀, IsoUp (c ^ 3 ^ k) (semilinearExtend (cmp G e (aK G a eD k) (semi_aK_of_semi G a eD h k) q)) := by
    intro k
    induction k with
    | zero =>
      intro _ q hq
      rw [pow_zero, pow_one]
      exact cmp_iso G e (isoOf _ (partialKernelZeroIncl_bijective D)) (isoOf _ (partialKernelZeroIncl_bijective D')) _ h (aK_zero_comp_map_incl0 G a eD) c q (hi q hq)
    | succ k ih =>
      intro hk
      have := ih (by omega)
      rw [pow_succ, pow_mul]
      exact cmp_step G e (shortExact_partialKernel D hp.comm hp.onto ⟨k, hk⟩) (shortExact_partialKernel D' hp'.comm hp'.onto ⟨k, hk⟩) _ _ _
        (aK_succ_comp_map_incl G a eD k) (aK_comp_map_Dk G a eD hp.comm hp'.comm ⟨k, hk⟩) _ q₀ this this
  intro q hq
  refine cmp_iso G e (isoOf _ (top_bij hp)) (isoOf _ (top_bij hp')) h₀ (semi_aK_of_semi G a eD h d) ?_ _ q (key d le_rfl q hq)
  ext x y
  exact congrArg ULift.up (Subtype.ext (congrArg
    (fun u : (ab Λ).obj (G ⋙ F₀) ⟶ (ab Λ').obj F' => (u.app x y).down) e₀))
end
end PerfectRingCohomology.CrystallinePoincareLemma
end
section

open CategoryTheory CategoryTheory.Abelian Function
open scoped TensorProduct

namespace PerfectRingCohomology.CrystallinePoincareLemma
noncomputable section
variable {C C' : Type 1} [Category.{0} C] [Category.{0} C'] {Λ Λ' : Type} [CommRing Λ] [CommRing Λ']
theorem isoUp_sq [Algebra Λ Λ'] [Module.Flat Λ Λ'] {N₁ N₂ N₁' N₂' : Type*} [AddCommGroup N₁] [Module Λ N₁]
    [AddCommGroup N₂] [Module Λ N₂] [AddCommGroup N₁'] [Module Λ' N₁'] [AddCommGroup N₂'] [Module Λ' N₂']
    {f₁ : N₁ →ₛₗ[algebraMap Λ Λ'] N₁'} {f₂ : N₂ →ₛₗ[algebraMap Λ Λ'] N₂'} {s : N₁ →ₗ[Λ] N₂}
    {s' : N₁' →ₗ[Λ'] N₂'} (bs : Bijective s) (bs' : Bijective s') (sq : ∀ x, f₂ (s x) = s' (f₁ x))
    {c : Λ'} (i : IsoUp c (semilinearExtend f₂)) : IsoUp c (semilinearExtend f₁) := by
  have e : ∀ x, semilinearExtend f₂ (lT s x) = s' (semilinearExtend f₁ x) := semilinearExtend_comm sq
  refine ⟨fun y hy => baseChangeMap_injective (Λ' := Λ') bs.1 ?_, fun z => ?_⟩
  · rw [map_smul, map_zero]; exact i.1 _ (by rw [e, hy, map_zero])
  · obtain ⟨y, hy⟩ := i.2 (s' z)
    obtain ⟨w, rfl⟩ := LinearMap.lTensor_surjective Λ' bs.2 y
    exact ⟨w, bs'.1 (by rw [map_smul, ← hy]; exact (e w).symm)⟩
section
variable {σ : Λ →+* Λ'} (G : C' ⥤ C) {hX : C ⥤ Type} {hX' : C' ⥤ Type} (u : hX' ⟶ G ⋙ hX)
  {F : C ⥤ ModuleCat.{0} Λ} {F' : C' ⥤ ModuleCat.{0} Λ'} (a : (ab Λ).obj (G ⋙ F) ⟶ (ab Λ').obj F')
  (h : Semi σ a)
theorem pt_sq : FreeAbelianFunctor.map (ptη hX') ≫ (CategoryOfElements.π hX').whiskerLeft (FreeAbelianFunctor.map u) =
    (elt G u).whiskerLeft (FreeAbelianFunctor.map (ptη hX)) := by
  refine NatTrans.ext (funext fun c => ?_)
  change (CategoryTheory.uliftFunctor.{1} ⋙ AddCommGrpCat.free).map ((ptη hX').app c) ≫
    (CategoryTheory.uliftFunctor.{1} ⋙ AddCommGrpCat.free).map (u.app c.1) =
    (CategoryTheory.uliftFunctor.{1} ⋙ AddCommGrpCat.free).map ((ptη hX).app ((elt G u).obj c))
  exact (Functor.map_comp (CategoryTheory.uliftFunctor.{1} ⋙ AddCommGrpCat.free) ((ptη hX').app c)
    (u.app c.1)).symm.trans rfl
theorem cmp_apply {P : Fab C} {P' : Fab C'} (e : P' ⟶ G ⋙ P) (q : ℕ) (x : FunctorExtGroup P F q) :
    cmp G e a h q x = FunctorExtGroup.semilinearMap₂ a h (FunctorExtGroup.pb e (FunctorExtGroup.res G x)) := rfl
theorem sl_apply {k' : hX.Elements ⥤ Type} {k : C ⥤ Type} (η : k' ⟶ CategoryOfElements.π hX ⋙ k) (q : ℕ)
    (x : FunctorExtGroup (FreeAbelianFunctor.obj k) F q) : FunctorExtGroup.sl η F q x =
      FunctorExtGroup.pb (P := CategoryOfElements.π hX ⋙ FreeAbelianFunctor.obj k) (F := CategoryOfElements.π hX ⋙ F) (FreeAbelianFunctor.map η)
        (FunctorExtGroup.res (CategoryOfElements.π hX) x) := rfl
def eZ : ZZ C' ⟶ G ⋙ ZZ C where
  app _ := 𝟙 _
theorem pt_sq' : eZ (elt G u) ≫ (elt G u).whiskerLeft (FreeAbelianFunctor.map (ptη hX)) =
    FreeAbelianFunctor.map (ptη hX') ≫ (CategoryOfElements.π hX').whiskerLeft (FreeAbelianFunctor.map u) :=
  NatTrans.ext (funext fun c => (Category.id_comp _).trans (NatTrans.congr_app (pt_sq G u) c).symm)
theorem sl_cmp (q : ℕ) (x : FunctorExtGroup (FreeAbelianFunctor.obj hX) F q) :
    cmp (P := ZZ hX.Elements) (P' := ZZ hX'.Elements) (F := CategoryOfElements.π hX ⋙ F)
      (F' := CategoryOfElements.π hX' ⋙ F') (elt G u) (eZ _)
      ((CategoryOfElements.π hX').whiskerLeft a) (h.wh _) q (FunctorExtGroup.sl (ptη hX) F q x) =
    FunctorExtGroup.sl (ptη hX') F' q (cmp G (P := FreeAbelianFunctor.obj hX) (P' := FreeAbelianFunctor.obj hX') (FreeAbelianFunctor.map u) a h q x) := by
  have r1 : FunctorExtGroup.res (CategoryOfElements.π hX') (FunctorExtGroup.res G (P := FreeAbelianFunctor.obj hX) x) =
      FunctorExtGroup.res (elt G u) (FunctorExtGroup.res (CategoryOfElements.π hX) x) :=
    (resComp _ _ _ G (CategoryOfElements.π hX') (FreeAbelianFunctor.obj hX) Λ F q x).1.symm.trans
      (resComp _ _ _ (CategoryOfElements.π hX) (elt G u) (FreeAbelianFunctor.obj hX) Λ F q x).1
  have e1 : FunctorExtGroup.pb (eZ (elt G u)) (FunctorExtGroup.res (elt G u) (FunctorExtGroup.sl (ptη hX) F q x)) =
      FunctorExtGroup.pb (FreeAbelianFunctor.map (ptη hX')) (FunctorExtGroup.pb ((CategoryOfElements.π hX').whiskerLeft (FreeAbelianFunctor.map u))
        (FunctorExtGroup.res (CategoryOfElements.π hX') (FunctorExtGroup.res G x))) := by
    refine (congrArg (FunctorExtGroup.pb (eZ (elt G u))) (FunctorExtGroup.res_pullback (elt G u) (FreeAbelianFunctor.map (ptη hX))
      (FunctorExtGroup.res (CategoryOfElements.π hX) x))).trans ?_
    refine (FunctorExtGroup.pullback_pullback₂ _ _ _).trans ?_
    refine Eq.trans ?_ (FunctorExtGroup.pullback_pullback₂ _ _ _).symm
    refine Eq.trans ?_ (congrArg (FunctorExtGroup.pb (FreeAbelianFunctor.map (ptη hX') ≫ (CategoryOfElements.π hX').whiskerLeft (FreeAbelianFunctor.map u))) r1).symm
    exact congrArg (fun v => FunctorExtGroup.pb v (FunctorExtGroup.res (elt G u) (FunctorExtGroup.res (CategoryOfElements.π hX) x))) (pt_sq' G u)
  let π' := CategoryOfElements.π hX'
  refine (cmp_apply (F := CategoryOfElements.π hX ⋙ F) (F' := π' ⋙ F') (elt G u) (π'.whiskerLeft a)
    (h.wh π') (eZ _) q _).trans ?_
  refine (congrArg (FunctorExtGroup.semilinearMap₂ (F := π' ⋙ G ⋙ F) (F' := π' ⋙ F') (π'.whiskerLeft a) (h.wh π')) e1).trans ?_
  refine (FunctorExtGroup.mapSemilinear_precomp (F := π' ⋙ G ⋙ F) (F' := π' ⋙ F') (π'.whiskerLeft a) (h.wh π') _ _ _).trans ?_
  refine Eq.trans ?_ (sl_apply (ptη hX') q _).symm
  refine congrArg (FunctorExtGroup.pb (FreeAbelianFunctor.map (ptη hX'))) ?_
  refine Eq.trans ?_ (congrArg (FunctorExtGroup.res π') (cmp_apply G a h (FreeAbelianFunctor.map u) q x)).symm
  refine Eq.trans ?_ (FunctorExtGroup.res_semilinearMap (P := FreeAbelianFunctor.obj hX') (F := G ⋙ F) π' a h
    (FunctorExtGroup.pb (P := G ⋙ FreeAbelianFunctor.obj hX) (F := G ⋙ F) (FreeAbelianFunctor.map u) (FunctorExtGroup.res G x))).symm
  refine congrArg (FunctorExtGroup.semilinearMap₂ (F := π' ⋙ G ⋙ F) (F' := π' ⋙ F') (π'.whiskerLeft a) (h.wh π')) ?_
  exact (FunctorExtGroup.res_pullback π' (FreeAbelianFunctor.map u) (FunctorExtGroup.res G x)).symm
theorem comparison_isoUp_of_elements [Algebra Λ Λ'] [Module.Flat Λ Λ'] (h : Semi (algebraMap Λ Λ') a) (q : ℕ) (c : Λ')
    (i : IsoUp c (semilinearExtend (cmp (P := ZZ hX.Elements) (P' := ZZ hX'.Elements) (F := CategoryOfElements.π hX ⋙ F)
      (F' := CategoryOfElements.π hX' ⋙ F') (elt G u) (eZ _)
      ((CategoryOfElements.π hX').whiskerLeft a) (h.wh _) q))) :
    IsoUp c (semilinearExtend (cmp G (P := FreeAbelianFunctor.obj hX) (P' := FreeAbelianFunctor.obj hX') (FreeAbelianFunctor.map u) a h q)) :=
  isoUp_sq (FunctorExtGroup.sl_bij _ ptη_isTot F q) (FunctorExtGroup.sl_bij _ ptη_isTot F' q) (sl_cmp G u a h q) i
end
end
end PerfectRingCohomology.CrystallinePoincareLemma
end
section

open CategoryTheory CategoryTheory.Abelian PadicHodge Function
open scoped TensorProduct

namespace PerfectRingCohomology.CrystallinePoincareLemma
noncomputable section
namespace H
section
variable {C : Type 1} [Category.{0} C] {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] {A : C ⥤ CommRingCat.{0}}
  {s : ∀ c, Λ →+* A.obj c} {h : ∀ {c c'} (u : c ⟶ c') a, A.map u (s c a) = s c' a}
def moduleFunctorEnd (δ : ∀ c, A.obj c →+ A.obj c) (lin : ∀ c r x, δ c (s c r * x) = s c r * δ c x)
    (nat : ∀ {c c'} (u : c ⟶ c') x, δ c' (A.map u x) = A.map u (δ c x)) : ringFunctorToModule A s h ⟶ ringFunctorToModule A s h where
  app c := ModuleCat.ofHom ({ toFun := δ c, map_add' := map_add _, map_smul' := fun r x => lin c r x } :
    Via (s c) →ₗ[Λ] Via (s c))
  naturality _ _ u := ModuleCat.hom_ext (LinearMap.ext fun x => nat u x)
def modTo {F₀ : C ⥤ ModuleCat.{0} Λ} (f : ∀ c, F₀.obj c →+ A.obj c)
    (lin : ∀ c r x, f c (r • x) = s c r * f c x)
    (nat : ∀ {c c'} (u : c ⟶ c') x, f c' (F₀.map u x) = A.map u (f c x)) : F₀ ⟶ ringFunctorToModule A s h where
  app c := ModuleCat.ofHom ({ toFun := f c, map_add' := map_add _, map_smul' := fun r x => lin c r x } :
    F₀.obj c →ₗ[Λ] Via (s c))
  naturality _ _ u := ModuleCat.hom_ext (LinearMap.ext fun x => nat u x)
def moduleFunctorSemilinearId {σ : Λ →+* Λ'} {s' : ∀ c, Λ' →+* A.obj c} {h' : ∀ {c c'} (u : c ⟶ c') a, A.map u (s' c a) = s' c' a}
    (e : ∀ c r, s c r = s' c (σ r)) (c : C) : (ringFunctorToModule A s h).obj c →ₛₗ[σ] (ringFunctorToModule A s' h').obj c where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' r x := congrArg (fun y : A.obj c => y * (show A.obj c from x)) (e c r)
end
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {D : ResidueFieldData ι} {d : ℕ} {R : Type}
  [CommRing R] [Algebra R₀ R] {T : Fin d → R} {L : Lift D.ν T} (K : Cop L) (Dr : K.Der) (n : ℕ)
theorem l_ω (c : ThR D.ν R) (r : D.W) : ((K.B c).pr n).comp (K.B c).ω r =
    (K.l c).Q n ((c.1.pr n) (c.1.ω r)) :=
  congrArg ((K.B c).pr n) (RingHom.congr_fun (K.l c).hω r).symm
theorem l_lin (j : Fin d) (c : ThR D.ν R) (r : D.W) (x : (K.B c).Q n) :
    Dr.D n j c (((K.B c).pr n).comp (K.B c).ω r * x) = ((K.B c).pr n).comp (K.B c).ω r * Dr.D n j c x := by
  rw [l_ω, Dr.lin]
def ηW : CategoryOfElements.π (ptT D.ν R) ⋙ ThickeningModPowModule p D.W n ⟶ K.F n where
  app c := (ThickeningModPowModule p D.W n).map (K.l c)
  naturality _ _ u := ((ThickeningModPowModule p D.W n).map_comp _ _).symm.trans
    ((congrArg (ThickeningModPowModule p D.W n).map (K.l_nat u).symm).trans ((ThickeningModPowModule p D.W n).map_comp _ _))
def DerivationOverBase (j : Fin d) : K.F n ⟶ K.F n :=
  moduleFunctorEnd (A := K.k.L ⋙ CategoryOfElements.π _ ⋙ ThickeningModPowFunctor p D.W n) (s := fun c => ((K.B c).pr n).comp (K.B c).ω)
    (h := fun {_ C} a x => congrArg ((K.B C).pr n) (RingHom.congr_fun (K.k.L.map a).1.hω x))
    (fun c => Dr.D n j c) (fun c r x => l_lin K Dr n j c r x) fun u x => Dr.nat n j u x
theorem pkW : IsRegularKernelSequence (ηW K n) (DerivationOverBase K Dr n) where
  inj c := Dr.inj n c
  comm i j c x := Dr.comm n i j c x
  ker c x := Dr.ker n c x
  onto c k x := Dr.onto n c k x
theorem coproductInl_mod_smul (c : TestObjectOver ι R) (r : AmaxRing p) (x : c.1.toPf.AmaxModPow n) :
    (K.l ((D.TestObjectToThickening R).obj c)).Q n (r • x) = K.s n c r * (K.l ((D.TestObjectToThickening R).obj c)).Q n x := by
  obtain ⟨y, rfl⟩ := c.1.toPf.amaxQuotientMk_surjective n x
  have e : r • c.1.toPf.mq n y = c.1.toPf.mq n (algebraMap (AmaxRing p) c.1.M r) * c.1.toPf.mq n y := by
    rw [← map_mul, ← Algebra.smul_def, map_smul]
  exact (congrArg _ e).trans (map_mul ((K.l ((D.TestObjectToThickening R).obj c)).Q n) _ _)
theorem s_nat {c c' : TestObjectOver ι R} (u : c ⟶ c') (a : AmaxRing p) :
    (D.TestObjectToThickening R ⋙ K.k.L ⋙ CategoryOfElements.π _ ⋙ ThickeningModPowFunctor p D.W n).map u (K.s n c a) = K.s n c' a :=
  congrArg ((K.B ((D.TestObjectToThickening R).obj c')).pr n) ((congrArg (fun v => Th.Hom.f v (algebraMap (AmaxRing p) c.1.M a))
      (K.l_nat ((D.TestObjectToThickening R).map u))).trans (congrArg (K.l ((D.TestObjectToThickening R).obj c')).f ((Pf.AmaxAlgHom u.1.f).commutes a)))
def ηM : CategoryOfElements.π (ptR ι R) ⋙ PerfectTestObject.pf p ⋙ AmaxModPowFunctor p n ⟶ K.AmaxCoproductModPow n :=
  modTo (A := D.TestObjectToThickening R ⋙ K.k.L ⋙ CategoryOfElements.π _ ⋙ ThickeningModPowFunctor p D.W n) (s := K.s n)
    (h := fun u a => s_nat K n u a) (fun c => ((K.l ((D.TestObjectToThickening R).obj c)).Q n).toAddMonoidHom)
    (fun c r x => coproductInl_mod_smul K n c r x) fun {c c'} u x => by
    obtain ⟨y, rfl⟩ := c.1.toPf.amaxQuotientMk_surjective n x
    exact congrArg ((K.B ((D.TestObjectToThickening R).obj c')).pr n) (congrArg (fun v => Th.Hom.f v y)
      (K.l_nat ((D.TestObjectToThickening R).map u))).symm
def DerivationOverAmax (j : Fin d) : K.AmaxCoproductModPow n ⟶ K.AmaxCoproductModPow n :=
  moduleFunctorEnd (A := D.TestObjectToThickening R ⋙ K.k.L ⋙ CategoryOfElements.π _ ⋙ ThickeningModPowFunctor p D.W n) (s := K.s n)
    (h := fun u a => s_nat K n u a) (fun c => Dr.D n j ((D.TestObjectToThickening R).obj c))
    (fun c r x => Dr.lin n j _ ((((D.TestObjectToThickening R).obj c).1.pr n) (algebraMap (AmaxRing p) c.1.M r)) x)
    fun u x => Dr.nat n j ((D.TestObjectToThickening R).map u) x
theorem pkM : IsRegularKernelSequence (ηM K n) (DerivationOverAmax K Dr n) where
  inj c := Dr.inj n _
  comm i j c x := Dr.comm n i j _ x
  ker c x := by
    refine (Dr.ker n _ x).trans ⟨fun ⟨b, e⟩ => ⟨b, e⟩, fun ⟨b, e⟩ => ⟨b, e⟩⟩
  onto c k x := Dr.onto n _ k x
def aC (c : TestObjectOver ι R) : (D.TestObjectToThickening R ⋙ K.F n).obj c →ₛₗ[algebraMap D.W (AmaxRing p)] (K.AmaxCoproductModPow n).obj c :=
  moduleFunctorSemilinearId (A := D.TestObjectToThickening R ⋙ K.k.L ⋙ CategoryOfElements.π _ ⋙ ThickeningModPowFunctor p D.W n)
    (s := fun c => ((K.B ((D.TestObjectToThickening R).obj c)).pr n).comp (K.B ((D.TestObjectToThickening R).obj c)).ω) (s' := K.s n)
    (h := fun {_ C} a x => congrArg ((K.B ((D.TestObjectToThickening R).obj C)).pr n)
      (RingHom.congr_fun (K.k.L.map ((D.TestObjectToThickening R).map a)).1.hω x))
    (h' := fun u a => s_nat K n u a)
    (fun c r => congrArg ((K.B ((D.TestObjectToThickening R).obj c)).pr n)
      (RingHom.congr_fun (K.l ((D.TestObjectToThickening R).obj c)).hω r).symm) c
def coproductModPowIdentity : (ab D.W).obj (D.TestObjectToThickening R ⋙ K.F n) ⟶ (ab (AmaxRing p)).obj (K.AmaxCoproductModPow n) :=
  semiMk (aC K n) fun _ _ => rfl
theorem semi_algebraMap_aF : Semi (algebraMap D.W (AmaxRing p)) (coproductModPowIdentity K n) := semiMk_semi (aC K n) fun _ _ => rfl
abbrev a₀ : (ab D.W).obj (D.TestObjectToThickening R ⋙ CategoryOfElements.π (ptT D.ν R) ⋙ ThickeningModPowModule p D.W n) ⟶
    (ab (AmaxRing p)).obj (CategoryOfElements.π (ptR ι R) ⋙ PerfectTestObject.pf p ⋙ AmaxModPowFunctor p n) :=
  (CategoryOfElements.π (ptR ι R)).whiskerLeft (D.a n)
theorem a₀_η : a₀ (D := D) (R := R) n ≫ (ab (AmaxRing p)).map (ηM K n) =
    (ab D.W).map ((D.TestObjectToThickening R).whiskerLeft (ηW K n)) ≫ coproductModPowIdentity K n := by
  ext c x; rfl
theorem aF_comp_map_DM (j : Fin d) : coproductModPowIdentity K n ≫ (ab (AmaxRing p)).map (DerivationOverAmax K Dr n j) =
    (ab D.W).map ((D.TestObjectToThickening R).whiskerLeft (DerivationOverBase K Dr n j)) ≫ coproductModPowIdentity K n := by
  ext c x; rfl
end H
end
end PerfectRingCohomology.CrystallinePoincareLemma
end
section

open CategoryTheory CategoryTheory.Abelian PadicHodge Function
open scoped TensorProduct

namespace PerfectRingCohomology.CrystallinePoincareLemma
noncomputable section
namespace H
section
variable {C C' : Type 1} [Category.{0} C] [Category.{0} C'] {Λ Λ' : Type} [CommRing Λ] [CommRing Λ']
  {σ : Λ →+* Λ'} (G : C' ⥤ C) {F : C ⥤ ModuleCat.{0} Λ} {F' : C' ⥤ ModuleCat.{0} Λ'}
theorem eval_constant_int_map (x : C') (z : FunctorExtGroup (G ⋙ ZZ C) (G ⋙ F) 0) :
    FunctorExtGroup.ev (h := ptF C' ⋙ uliftFunctor.{1}) x ⟨⟨⟩⟩ (FunctorExtGroup.pb (eZ G) z) =
      FunctorExtGroup.ev (h := G ⋙ ptF C ⋙ uliftFunctor.{1}) x ⟨⟨⟩⟩ z :=
  congrArg (fun v : ZZ C' ⟶ (ab Λ).obj (G ⋙ F) => (v.app x (FreeAbelianGroup.of ⟨⟨⟩⟩)).down)
    (FunctorExtGroup.functorExtGroup_hom_pullback (eZ G) z)
theorem ev_cmp (a : ∀ c, (G ⋙ F).obj c →ₛₗ[σ] F'.obj c)
    (e : ∀ {c c'} (u : c ⟶ c') x, a c' ((G ⋙ F).map u x) = F'.map u (a c x)) (x : C') (y : FunctorExtGroup (ZZ C) F 0) :
    FunctorExtGroup.ev (h := ptF C' ⋙ uliftFunctor.{1}) x ⟨⟨⟩⟩ (cmp G (eZ G) (semiMk a e) (semiMk_semi a e) 0 y) =
      a x (FunctorExtGroup.ev (h := ptF C ⋙ uliftFunctor.{1}) (G.obj x) ⟨⟨⟩⟩ y) := by
  have e1 := FunctorExtGroup.eval_mapSemilinear (h := ptF C' ⋙ uliftFunctor.{1}) (F := G ⋙ F) (F' := F') a e x ⟨⟨⟩⟩
    (FunctorExtGroup.pb (eZ G) (FunctorExtGroup.res G y))
  have e2 := eval_constant_int_map (F := F) G x (FunctorExtGroup.res G y)
  have e3 := FunctorExtGroup.ev_res (h := ptF C ⋙ uliftFunctor.{1}) (F := F) G x ⟨⟨⟩⟩ y
  exact e1.trans (congrArg (a x) (e2.trans e3))
end
theorem isoUp_pre {Λ : Type} [CommRing Λ] {N₁ N₂ N₃ : Type*} [AddCommGroup N₁] [Module Λ N₁]
    [AddCommGroup N₂] [Module Λ N₂] [AddCommGroup N₃] [Module Λ N₃] {l : N₁ →ₗ[Λ] N₂} {f : N₂ →ₗ[Λ] N₃}
    (b : Bijective l) {c : Λ} (i : IsoUp c (f ∘ₗ l)) : IsoUp c f := by
  refine ⟨fun y hy => ?_, fun z => ?_⟩
  · obtain ⟨w, rfl⟩ := b.2 y
    rw [← map_smul, i.1 w hy, map_zero]
  · obtain ⟨w, hw⟩ := i.2 z
    exact ⟨l w, hw⟩
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {D : ResidueFieldData ι} {d : ℕ} {R : Type}
  [CommRing R] [Algebra R₀ R] {T : Fin d → R} {L : Lift D.ν T} (K : Cop L) (n : ℕ)
theorem cmp_F [Module.Flat D.W (AmaxRing p)] (c : AmaxRing p) (hK : ∀ q, Kill c (FunctorExtGroup (ZZ (TestObjectOver ι R)) (K.AmaxCoproductModPow n) (q + 1)))
    (hJ : ∀ j : AmaxRing p ⊗[D.W] (ThickeningModPowModule p D.W n).obj K.D.1 →ₗ[AmaxRing p] FunctorExtGroup (ZZ (TestObjectOver ι R)) (K.AmaxCoproductModPow n) 0,
      (∀ b x, FunctorExtGroup.ev (h := ptF _ ⋙ uliftFunctor.{1}) (F := K.AmaxCoproductModPow n) x ⟨⟨⟩⟩ (j (1 ⊗ₜ b)) =
        (K.k.inr.app ((D.TestObjectToThickening R).obj x)).1.Q n b) → IsoUp c j) (q : ℕ) :
    IsoUp c (semilinearExtend (cmp (P := ZZ (ThR D.ν R)) (P' := ZZ (TestObjectOver ι R)) (F := K.F n) (F' := K.AmaxCoproductModPow n) (D.TestObjectToThickening R) (eZ _)
      (coproductModPowIdentity K n) (semi_algebraMap_aF K n) q)) := by
  obtain ⟨z, j, hj⟩ := coprAc (ThR D.ν R) K.D K.k D.W (CategoryOfElements.π _ ⋙ ThickeningModPowModule p D.W n)
  cases q with
  | zero =>
    refine isoUp_pre (l := lT j.toLinearMap) ⟨baseChangeMap_injective j.injective, LinearMap.lTensor_surjective _ j.surjective⟩
      (hJ _ fun b x => ?_)
    refine (congrArg (FunctorExtGroup.ev (h := ptF _ ⋙ uliftFunctor.{1}) (F := K.AmaxCoproductModPow n) x ⟨⟨⟩⟩) (one_smul (AmaxRing p) _)).trans ?_
    exact (ev_cmp (D.TestObjectToThickening R) (aC K n) (fun _ _ => rfl) x (j b)).trans (congrArg (aC K n x) (hj b ((D.TestObjectToThickening R).obj x)))
  | succ q =>
    have e : ∀ y : AmaxRing p ⊗[D.W] FunctorExtGroup (ZZ (ThR D.ν R)) (K.F n) (q + 1), y = 0 := fun y => by
      induction y using TensorProduct.induction_on with
      | zero => rfl
      | tmul s x => rw [z q x, TensorProduct.tmul_zero]
      | add x y a b => rw [a, b, add_zero]
    exact ⟨fun y _ => by rw [e y, smul_zero], fun w => ⟨0, by rw [map_zero, hK q w]⟩⟩
theorem wittVector_eq_zero_of_p_mul {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] (w : WittVector p k)
    (e : (p : WittVector p k) * w = 0) : w = 0 :=
  (mul_eq_zero.1 e).resolve_left (WittVector.p_nonzero p k)
end H
open H in
theorem locOf (p : ℕ) [Fact p.Prime] : T.LocOf p := by
  intro hL hC hF hO R₀ _ ι D d
  obtain ⟨c, c0, hc⟩ := hO ι D d
  obtain ⟨N, hN⟩ := desc d
  have := hF.1
  have := (hF.2 ι D).1
  refine ⟨c ^ N, pow_ne_zero _ c0, fun R _ _ T hT n q => ?_⟩
  have sν : Surjective D.ν := (WittVector.quotientPEquiv (p := p) (k := D.k)).symm.surjective.comp D.surj
  have tf : ∀ w : D.W, p * w = 0 → w = 0 := fun w e => wittVector_eq_zero_of_p_mul w e
  obtain ⟨L⟩ := hL D.ν T sν hT
  obtain ⟨K, ⟨Dr⟩⟩ := hC L sν tf
  obtain ⟨hK, hJ⟩ := hc R T hT L K n
  refine comparison_isoUp_of_elements D.G (D.up R) (D.a n) (D.a_semi n) q _ ?_
  exact hN (D.TestObjectToThickening R) (P := ZZ _) (P' := ZZ _) (eZ _) (ηW K n) (ηM K n) (DerivationOverBase K Dr n) (DerivationOverAmax K Dr n) (pkW K Dr n)
    (pkM K Dr n) (a₀ n) (coproductModPowIdentity K n) ((D.a_semi n).wh _) (semi_algebraMap_aF K n) (a₀_η K n) (aF_comp_map_DM K Dr n) c q
    (fun q _ => cmp_F K n c hK hJ q) q le_rfl
end
end PerfectRingCohomology.CrystallinePoincareLemma
end
section

open Finsupp Finset

namespace PerfectRingCohomology.CrystallinePoincareLemma.DividedPowerOperators
noncomputable section
variable {S : Type} [CommRing S]
abbrev E1 (S : Type) [CommRing S] := Module.End S (ℕ →₀ S)
abbrev e (i : ℕ) : ℕ →₀ S := single i 1
theorem sg (i : ℕ) (x : S) : single i x = x • (e i : ℕ →₀ S) := by simp [e]
theorem hext {f g : E1 S} (h : ∀ v, f (e v) = g (e v)) : f = g :=
  Finsupp.lhom_ext' fun v => LinearMap.ext_ring (h v)
def AntidiagonalSumOperator (E B : S) (C : ℕ → S) (t : S) : E1 S :=
  linearCombination S fun v => ∑ q ∈ antidiagonal v, single q.1 (E * (1 + B) ^ q.1 * C q.2 * t ^ q.2)
theorem Gf_e_eq_sum_antidiagonal (E B : S) (C : ℕ → S) (t : S) (v : ℕ) : AntidiagonalSumOperator E B C t (e v) =
    ∑ q ∈ antidiagonal v, single q.1 (E * (1 + B) ^ q.1 * C q.2 * t ^ q.2) := by
  simp [AntidiagonalSumOperator, e, linearCombination_single]
def sh : E1 S := linearCombination S fun v => e (v + 1)
def dn : E1 S := linearCombination S fun v => Nat.casesOn v 0 e
def WeightedShiftOperator : E1 S := linearCombination S fun v => ((v + 1 : ℕ) : S) • e (v + 1)
theorem sh_e (v : ℕ) : (sh : E1 S) (e v) = e (v + 1) := by simp [sh, e, linearCombination_single]
theorem dn_e0 : (dn : E1 S) (e 0) = 0 := by simp [dn, e, linearCombination_single]
theorem dn_e (v : ℕ) : (dn : E1 S) (e (v + 1)) = e v := by simp [dn, e, linearCombination_single]
theorem Wo_e_eq_smul_e_succ (v : ℕ) : (WeightedShiftOperator : E1 S) (e v) = ((v + 1 : ℕ) : S) • e (v + 1) := by
  simp [WeightedShiftOperator, e, linearCombination_single]
theorem dn_sh : (dn : E1 S) * sh = 1 := hext fun v => by
  rw [Module.End.mul_apply, sh_e, dn_e]; rfl
theorem Wo_pow_e_eq_ascFactorial_smul (m v : ℕ) : ((WeightedShiftOperator : E1 S) ^ m) (e v) = (((v + 1).ascFactorial m : ℕ) : S) • e (v + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul, Wo_e_eq_smul_e_succ, Nat.ascFactorial_succ, smul_smul]
    congr 1
    rw [Nat.cast_mul, mul_comm]; congr 2; omega
theorem dvd_asc (p : ℕ) (hp : p ≠ 0) (v : ℕ) : p ∣ (v + 1).ascFactorial p := by
  rw [Nat.ascFactorial_eq_factorial_mul_choose']
  exact (Nat.dvd_factorial (Nat.pos_of_ne_zero hp) le_rfl).mul_right _
theorem isNilpotent_Wo_of_pow_eq_zero (p n : ℕ) (hp : p ≠ 0) (h : (p : S) ^ n = 0) : IsNilpotent (WeightedShiftOperator : E1 S) := by
  let X : E1 S := linearCombination S fun v => (((v + 1).ascFactorial p / p : ℕ) : S) • e (v + p)
  have hX : (WeightedShiftOperator : E1 S) ^ p = (p : S) • X := hext fun v => by
    rw [Wo_pow_e_eq_ascFactorial_smul, LinearMap.smul_apply]
    simp only [X, e, linearCombination_single, smul_smul, one_mul]
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (dvd_asc p hp v)]
  exact ⟨p * n, by rw [pow_mul, hX, smul_pow, h, zero_smul]⟩
theorem unit_p (p n : ℕ) (h : (p : S) ^ n = 0) (X : E1 S) : IsUnit (1 + (p : S) • X) :=
  IsNilpotent.isUnit_one_add (r := (p : S) • X) ⟨n, by rw [smul_pow, h, zero_smul]⟩
theorem unit_W {A : Type} [Ring A] [Algebra S A] {W : A} (hW : IsNilpotent W) {t : S} (ht : IsUnit t) :
    IsUnit (W - t • 1) := by
  have h1 : IsUnit (-(t • 1) : A) := by
    have := (ht.neg).map (algebraMap S A)
    rwa [Algebra.algebraMap_eq_smul_one, neg_smul] at this
  rw [sub_eq_add_neg, add_comm]
  refine hW.isUnit_add_left_of_commute h1 (Commute.neg_right ?_)
  rw [← Algebra.algebraMap_eq_smul_one]
  exact (Algebra.commutes' _ _).symm
theorem unit_V (p n : ℕ) (hp : p ≠ 0) (h : (p : S) ^ n = 0) {t : S} (ht : IsUnit t) (X : E1 S) :
    IsUnit ((WeightedShiftOperator : E1 S) - t • 1 + (p : S) • X) := by
  obtain ⟨u, hu⟩ := unit_W (A := E1 S) (isNilpotent_Wo_of_pow_eq_zero (S := S) p n hp h) ht
  have : (WeightedShiftOperator : E1 S) - t • 1 + (p : S) • X = u * (1 + (p : S) • (↑u⁻¹ * X)) := by
    rw [mul_add, mul_one, mul_smul_comm, Units.mul_inv_cancel_left, hu]
  rw [this]
  exact u.isUnit.mul (unit_p p n h _)
theorem sum_dvd {M ι : Type} [AddCommGroup M] [Module S M] (β : S) (s : Finset ι) (F : ι → M)
    (h : ∀ q, ∃ w, F q = β • w) : ∃ w, ∑ q ∈ s, F q = β • w := by
  choose w hw using h
  exact ⟨∑ q ∈ s, w q, by rw [Finset.smul_sum]; exact sum_congr rfl fun q _ => hw q⟩
theorem pow_B (p : ℕ) {B : S} (hB : (p : S) ∣ B) (v : ℕ) :
    ∃ r, (1 + B) ^ (v + 1) - 1 = B * (((v + 1 : ℕ) : S) + p * r) := by
  obtain ⟨B', rfl⟩ := hB
  induction v with
  | zero => exact ⟨0, by simp⟩
  | succ v ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨B' * (v + 1) + r + p * B' * r, ?_⟩
    have : (1 + p * B') ^ (v + 1 + 1) = (1 + p * B') * ((1 + p * B') ^ (v + 1) - 1) + (1 + p * B') := by ring
    rw [this, hr]; push_cast; ring
theorem pow_C (p : ℕ) {B : S} (hB : (p : S) ∣ B) (v : ℕ) : ∃ r, (1 + B) ^ v = 1 + p * r := by
  cases v with
  | zero => exact ⟨0, by simp⟩
  | succ v =>
    obtain ⟨r, hr⟩ := pow_B p hB v
    obtain ⟨B', rfl⟩ := hB
    exact ⟨B' * (((v + 1 : ℕ) : S) + p * r), by linear_combination hr⟩
theorem G_one (p : ℕ) {B : S} (hB : (p : S) ∣ B) {C : ℕ → S} (h0 : C 0 = 1) (h1 : C 1 = -B)
    (h2 : ∀ k, (p : S) * B ∣ C (k + 2)) (t : S) (v : ℕ) :
    ∃ f, AntidiagonalSumOperator 1 B C t (e (v + 1)) - e (v + 1) =
      B • (((v + 1 : ℕ) : S) • e (v + 1) - t • e v + (p : S) • f) := by
  obtain ⟨r, hr⟩ := pow_B p hB v
  obtain ⟨r', hr'⟩ := pow_C p hB v
  have a : ∃ w, ∑ q ∈ antidiagonal v, single q.1 (1 * (1 + B) ^ q.1 * C (q.2 + 1) * t ^ (q.2 + 1)) =
      (-B * (1 + B) ^ v * t) • (e v : ℕ →₀ S) + ((p : S) * B) • w := by
    cases v with
    | zero => exact ⟨0, by simp [h1, e, smul_single, -single_mul]⟩
    | succ v =>
      obtain ⟨w, hw⟩ := sum_dvd ((p : S) * B) (antidiagonal v) (fun q =>
        single q.1 (1 * (1 + B) ^ q.1 * C (q.2 + 1 + 1) * t ^ (q.2 + 1 + 1))) fun q => by
        obtain ⟨c, hc⟩ := h2 q.2
        exact ⟨single q.1 (1 * (1 + B) ^ q.1 * c * t ^ (q.2 + 1 + 1)), by
          rw [smul_single, show q.2 + 1 + 1 = q.2 + 2 from rfl, hc, smul_eq_mul]; congr 1; ring⟩
      exact ⟨w, by
        rw [Finset.Nat.sum_antidiagonal_succ', hw, h1, sg]
        simp only [zero_add, pow_one]
        congr 2; ring⟩
  obtain ⟨w, hw⟩ := a
  refine ⟨r • e (v + 1) - (r' * t) • e v + w, ?_⟩
  rw [Gf_e_eq_sum_antidiagonal, Finset.Nat.sum_antidiagonal_succ', hw, sg, h0, pow_zero, mul_one, mul_one, one_mul, hr']
  have : (1 + B) ^ (v + 1) = 1 + B * (((v + 1 : ℕ) : S) + p * r) := by linear_combination hr
  rw [this]
  module
theorem G_two {B : S} {C : ℕ → S} (E : S) (h0 : C 0 = 1) (h2 : ∀ k, B ∣ C (k + 1)) (t : S) (v : ℕ) :
    ∃ w, AntidiagonalSumOperator E B C t (e v) = E • e v + B • w := by
  cases v with
  | zero => exact ⟨0, by simp [Gf_e_eq_sum_antidiagonal, h0, e, smul_single, -single_mul]⟩
  | succ v =>
    obtain ⟨w, hw⟩ := sum_dvd B (antidiagonal v) (fun q =>
      single q.1 (E * (1 + B) ^ q.1 * C (q.2 + 1) * t ^ (q.2 + 1))) fun q => by
      obtain ⟨c, hc⟩ := h2 q.2
      exact ⟨single q.1 (E * (1 + B) ^ q.1 * c * t ^ (q.2 + 1)), by
        rw [smul_single, hc, smul_eq_mul]; congr 1; ring⟩
    obtain ⟨r, hr⟩ : B ∣ (1 + B) ^ (v + 1) - 1 := by
      simpa using sub_dvd_pow_sub_pow (1 + B) 1 (v + 1)
    refine ⟨(E * r) • e (v + 1) + w, ?_⟩
    rw [Gf_e_eq_sum_antidiagonal, Finset.Nat.sum_antidiagonal_succ', hw, sg, h0, pow_zero, mul_one, mul_one]
    have : (1 + B) ^ (v + 1) = 1 + B * r := by linear_combination hr
    rw [this]
    module
theorem case_n (p n : ℕ) (h : (p : S) ^ n = 0) {B E : S} {C : ℕ → S} (h0 : C 0 = 1)
    (h2 : ∀ k, B ∣ C (k + 1)) (hE : (p : S) * (E - 1) ∣ B) (t : S) :
    ∃ L : E1 S, (AntidiagonalSumOperator E B C t - 1) * L = B • 1 ∧ L * (AntidiagonalSumOperator E B C t - 1) = B • 1 := by
  obtain ⟨u, hu⟩ := hE
  choose w hw using G_two E h0 h2 t
  let X : E1 S := linearCombination S fun v => u • w v
  have hX : ∀ v, X (e v) = u • w v := fun v => by simp [X, e, linearCombination_single]
  obtain ⟨U, hU⟩ := unit_p p n h X
  have e1 : AntidiagonalSumOperator E B C t - 1 = (E - 1) • (U : E1 S) := hext fun v => by
    rw [hU, LinearMap.sub_apply, hw, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smul_apply, hX, hu]
    simp only [Module.End.one_apply]
    module
  refine ⟨(p * u) • (↑U⁻¹ : E1 S), ?_, ?_⟩
  · rw [e1, smul_mul_smul_comm, U.mul_inv, hu]; congr 1; ring
  · rw [e1, smul_mul_smul_comm, U.inv_mul, hu]; congr 1; ring
theorem case_z (p n : ℕ) (hp : p ≠ 0) (h : (p : S) ^ n = 0) {B : S} (hB : (p : S) ∣ B) {C : ℕ → S}
    (h0 : C 0 = 1) (h1 : C 1 = -B) (h2 : ∀ k, (p : S) * B ∣ C (k + 2)) {t : S} (ht : IsUnit t) :
    ∃ L : E1 S, (AntidiagonalSumOperator 1 B C t - 1) * L = B • 1 ∧ L * (AntidiagonalSumOperator 1 B C t - 1) = B • (sh * dn) := by
  choose f hf using G_one p hB h0 h1 h2 t
  let X : E1 S := linearCombination S f
  have hX : ∀ v, X (e v) = f v := fun v => by simp [X, e, linearCombination_single]
  obtain ⟨V, hV⟩ := unit_V p n hp h ht X
  have e1 : AntidiagonalSumOperator 1 B C t - 1 = B • ((V : E1 S) * dn) := hext fun v => by
    cases v with
    | zero =>
      simp [Gf_e_eq_sum_antidiagonal, h0, dn_e0, e, -single_mul]
    | succ v =>
      rw [show (AntidiagonalSumOperator 1 B C t - 1) (e (v + 1)) = AntidiagonalSumOperator 1 B C t (e (v + 1)) - e (v + 1) from rfl, hf, LinearMap.smul_apply, Module.End.mul_apply, dn_e, hV]
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, Wo_e_eq_smul_e_succ, hX, Module.End.one_apply]
  refine ⟨sh * (↑V⁻¹ : E1 S), ?_, ?_⟩
  · rw [e1, smul_mul_assoc, mul_assoc, ← mul_assoc dn, dn_sh, one_mul, V.mul_inv]
  · rw [e1, mul_smul_comm, mul_assoc, ← mul_assoc _ (V : E1 S), V.inv_mul, one_mul]
end
end PerfectRingCohomology.CrystallinePoincareLemma.DividedPowerOperators
end
section

open Finsupp Finset Function

namespace PerfectRingCohomology.CrystallinePoincareLemma
namespace DividedPowerOperators
noncomputable section
variable {S A : Type} [CommRing S] {d : ℕ}
abbrev ExponentIndex (A : Type) (d : ℕ) : Type := (Fin d → A) × (Fin d → ℕ)
abbrev FreeModuleOperators (S A : Type) [CommRing S] (d : ℕ) := Module.End S (ExponentIndex A d →₀ S)
theorem end_ext_single {f g : FreeModuleOperators S A d} (h : ∀ w, f (single w 1) = g (single w 1)) : f = g :=
  Finsupp.lhom_ext' fun v => LinearMap.ext_ring (h v)
def ev (j : Fin d) (w : ExponentIndex A d) : (ℕ →₀ S) →ₗ[S] (ExponentIndex A d →₀ S) :=
  Finsupp.lmapDomain S S fun i => (w.1, update w.2 j i)
theorem ev_single (j : Fin d) (w : ExponentIndex A d) (i : ℕ) (s : S) :
    ev j w (single i s) = single (w.1, update w.2 j i) s := by simp [ev, mapDomain_single]
theorem eval_update_exponent (j : Fin d) (w : ExponentIndex A d) (i : ℕ) :
    ev (S := S) j (w.1, update w.2 j i) = ev j w := by simp [ev]
theorem ev_self (j : Fin d) (w : ExponentIndex A d) : ev j w (e (w.2 j)) = (single w 1 : ExponentIndex A d →₀ S) := by
  rw [ev_single, update_eq_self]
def SingleVariableOperator (j : Fin d) (O : A → E1 S) : FreeModuleOperators S A d :=
  linearCombination S fun w => ev j w (O (w.1 j) (e (w.2 j)))
theorem Lf_single_one_eq_ev (j : Fin d) (O : A → E1 S) (w : ExponentIndex A d) :
    SingleVariableOperator j O (single w 1) = ev j w (O (w.1 j) (e (w.2 j))) := by
  simp [SingleVariableOperator, linearCombination_single]
theorem Lf_ev_eq_ev_apply (j : Fin d) (O : A → E1 S) (w : ExponentIndex A d) (x : ℕ →₀ S) :
    SingleVariableOperator j O (ev j w x) = ev j w (O (w.1 j) x) := by
  have : SingleVariableOperator j O ∘ₗ ev j w = ev j w ∘ₗ O (w.1 j) := Finsupp.lhom_ext' fun i => LinearMap.ext_ring (by
    simp only [LinearMap.comp_apply, lsingle_apply, ev_single, Lf_single_one_eq_ev, Function.update_self, eval_update_exponent])
  exact LinearMap.congr_fun this x
theorem singleVariableOperator_mul (j : Fin d) (O O' : A → E1 S) : SingleVariableOperator j (fun α => O α * O' α) = SingleVariableOperator j O * SingleVariableOperator j O' :=
  end_ext_single fun w => by
  rw [Lf_single_one_eq_ev, Module.End.mul_apply, Module.End.mul_apply, Lf_single_one_eq_ev, Lf_ev_eq_ev_apply]
theorem singleVariableOperator_one (j : Fin d) : SingleVariableOperator j (fun _ : A => (1 : E1 S)) = 1 :=
  end_ext_single fun w => by rw [Lf_single_one_eq_ev, Module.End.one_apply, Module.End.one_apply, ev_self]
theorem Lf_sub_eq_sub (j : Fin d) (O O' : A → E1 S) : SingleVariableOperator j (fun α => O α - O' α) = SingleVariableOperator j O - SingleVariableOperator j O' :=
  end_ext_single fun w => by simp [Lf_single_one_eq_ev]
theorem Lf_smul_eq_smul (j : Fin d) (B : S) (O : A → E1 S) : SingleVariableOperator j (fun α => B • O α) = B • SingleVariableOperator j O :=
  end_ext_single fun w => by simp [Lf_single_one_eq_ev]
theorem one_j (p n : ℕ) (hp : p ≠ 0) (h : (p : S) ^ n = 0) {B : S} (hB : (p : S) ∣ B) {C : ℕ → S}
    (h0 : C 0 = 1) (h1 : C 1 = -B) (h2 : ∀ k, (p : S) * B ∣ C (k + 2)) {t : S} (ht : IsUnit t)
    (z : A → Prop) (E : A → S) (hz : ∀ α, z α → E α = 1) (hn : ∀ α, ¬ z α → (p : S) * (E α - 1) ∣ B)
    (j : Fin d) (g : FreeModuleOperators S A d) (hg : ∀ a v, g (single (a, v) 1) = ∑ i ∈ antidiagonal (v j),
      single (a, update v j i.1) (E (a j) * (1 + B) ^ i.1 * C i.2 * t ^ i.2)) :
    ∃ l : FreeModuleOperators S A d, (∀ x, g (l x) - l x = B • x) ∧ (∀ w, ∃ f, l (single w 1) = ev j w f) ∧
      ∀ x, g x = x → ∀ a v, ¬ (v j = 0 ∧ z (a j)) → B * x (a, v) = 0 := by
  classical
  have h2' : ∀ k, B ∣ C (k + 1) := fun k => by
    cases k with
    | zero => exact ⟨-1, by simp [h1]⟩
    | succ k => exact (dvd_mul_left _ _).trans (h2 k)
  have hL : ∀ α, ∃ L : E1 S, (AntidiagonalSumOperator (E α) B C t - 1) * L = B • 1 ∧
      L * (AntidiagonalSumOperator (E α) B C t - 1) = B • (if z α then sh * dn else 1) := fun α => by
    by_cases c : z α
    · rw [hz α c, if_pos c]; exact case_z p n hp h hB h0 h1 h2 ht
    · rw [if_neg c]; exact case_n p n h h0 h2' (hn α c) t
  choose L hL1 hL2 using hL
  let π : A → E1 S := fun α => if z α then sh * dn else 1
  have hg' : g = SingleVariableOperator j fun α => AntidiagonalSumOperator (E α) B C t := end_ext_single fun w => by
    obtain ⟨a, v⟩ := w
    rw [hg, Lf_single_one_eq_ev, Gf_e_eq_sum_antidiagonal, map_sum]
    exact sum_congr rfl fun i _ => (ev_single j (a, v) i.1 _).symm
  have e1 : (g - 1) * SingleVariableOperator j L = B • 1 := by
    have := congrArg (SingleVariableOperator (A := A) j) (funext hL1)
    rw [singleVariableOperator_mul j (fun α => AntidiagonalSumOperator (E α) B C t - 1) L, Lf_sub_eq_sub j _ fun _ => 1, singleVariableOperator_one, Lf_smul_eq_smul j B fun _ => 1,
      singleVariableOperator_one, ← hg'] at this
    exact this
  have e2 : SingleVariableOperator j L * (g - 1) = B • SingleVariableOperator j π := by
    have := congrArg (SingleVariableOperator (A := A) j) (funext hL2)
    rw [singleVariableOperator_mul j L (fun α => AntidiagonalSumOperator (E α) B C t - 1), Lf_sub_eq_sub j _ fun _ => 1, singleVariableOperator_one, Lf_smul_eq_smul j B π, ← hg'] at this
    exact this
  have e3 : ∀ (x : ExponentIndex A d →₀ S) a v, ¬ (v j = 0 ∧ z (a j)) → SingleVariableOperator j π x (a, v) = x (a, v) := by
    intro x a v c
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single w s =>
      obtain ⟨a', v'⟩ := w
      rw [← mul_one s, ← smul_eq_mul, ← smul_single, map_smul, Lf_single_one_eq_ev, Finsupp.smul_apply,
        Finsupp.smul_apply]
      congr 1
      by_cases c' : z (a' j)
      · simp only [π, if_pos c']
        cases hv : v' j with
        | zero =>
          rw [Module.End.mul_apply, dn_e0, map_zero, map_zero, Finsupp.zero_apply, Finsupp.single_apply,
            if_neg]
          intro q
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj q
          exact c ⟨hv, c'⟩
        | succ u =>
          rw [Module.End.mul_apply, dn_e, sh_e, ← hv]
          exact DFunLike.congr_fun (ev_self (S := S) j (a', v')) (a, v)
      · simp only [π, if_neg c']
        exact DFunLike.congr_fun (ev_self (S := S) j (a', v')) (a, v)
  refine ⟨SingleVariableOperator j L, fun x => ?_, fun w => ⟨_, Lf_single_one_eq_ev j L w⟩, fun x hx a v c => ?_⟩
  · have := LinearMap.congr_fun e1 x
    simpa using this
  · have := LinearMap.congr_fun e2 x
    have h3 : (g - 1) x = 0 := by simp [hx]
    rw [Module.End.mul_apply, h3, map_zero, LinearMap.smul_apply] at this
    have := congrArg (· (a, v)) this
    simpa [e3 x a v c] using this.symm
end
end DividedPowerOperators
open DividedPowerOperators
variable (p : ℕ) [Fact p.Prime]
theorem gam : T.Gam p := by
  intro Λ S _ _ _ d n A z ε b c t g hn ht hb hc0 hc1 hc2 hz hε hg
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  set B := algebraMap Λ S b with hBd
  let C : ℕ → S := fun k => algebraMap Λ S (c k)
  let E : Fin d → A → S := fun j α => algebraMap Λ S (ε j α)
  have hB : (p : S) ∣ B := by simpa using map_dvd (algebraMap Λ S) hb
  have h2 : ∀ k, (p : S) * B ∣ C (k + 2) := fun k => by simpa using map_dvd (algebraMap Λ S) (hc2 k)
  have key := fun j => one_j (A := A) (d := d) p n hp hn hB (C := C) (by simp [C, hc0]) (by simp [C, hc1, hBd]) h2
    (ht j) (z j) (E j) (fun α h => by simp [E, hz j α h])
    (fun α h => by simpa [E] using map_dvd (algebraMap Λ S) (hε j α h)) j (g j) (fun a v => by
      rw [hg]; refine sum_congr rfl fun i _ => ?_; simp [E, C, hBd])
  choose l hl1 hl2 hl3 using key
  have fix : ∀ i (w : ExponentIndex A d), w.2 i = 0 → z i (w.1 i) → ∀ s : S, g i (single w s) = single w s := by
    rintro i ⟨a, v⟩ h1 h2 s
    have : single (a, v) s = s • (single (a, v) 1 : ExponentIndex A d →₀ S) := by simp
    simp only at h1 h2
    have hu : update v i 0 = v := (congrArg (update v i) h1.symm).trans (update_eq_self i v)
    rw [this, map_smul, hg, h1]
    simp [hu, hz i _ h2, hc0, -single_mul]
  refine ⟨fun k x hx => ?_, fun x hx a v hv => ?_⟩
  · let x' := B • x
    have sup : ∀ w ∈ x'.support, ∀ i < k, w.2 i = 0 ∧ z i (w.1 i) := by
      intro w hw i hi
      by_contra q
      obtain ⟨a, v⟩ := w
      exact (Finsupp.mem_support_iff.1 hw) (by simpa [x'] using hl3 i x (hx i hi) a v q)
    refine ⟨l k x', fun i hi => ?_, ?_⟩
    · have e0 : ∀ w ∈ x'.support, (g i - 1) (l k (single w 1)) = 0 := by
        intro w hw
        obtain ⟨f, hf⟩ := hl2 k w
        rw [hf]
        clear hf
        have hik : i ≠ k := ne_of_lt hi
        induction f using Finsupp.induction_linear with
        | zero => simp
        | add f f' a b => rw [map_add, map_add, a, b, add_zero]
        | single u s =>
          rw [ev_single]
          have := fix i (w.1, update w.2 k u) (by simpa [update_of_ne hik] using (sup w hw i hi).1) (sup w hw i hi).2 s
          simp [this]
      have : (g i - 1) (l k x') = 0 := by
        conv_lhs => rw [← Finsupp.sum_single x']
        rw [map_finsuppSum, map_finsuppSum]
        refine Finset.sum_eq_zero fun w hw => ?_
        show (g i - 1) (l k (single w (x' w))) = 0
        rw [← mul_one (x' w), ← smul_eq_mul, ← smul_single, map_smul, map_smul, e0 w hw, smul_zero]
      exact sub_eq_zero.1 this
    · rw [hl1, pow_two, mul_smul]
  · have : ∃ j, ¬ (v j = 0 ∧ z j (a j)) := by
      by_contra q
      exact hv ⟨funext fun j => (not_not.1 (not_exists.1 q j)).1, fun j => (not_not.1 (not_exists.1 q j)).2⟩
    obtain ⟨j, hj⟩ := this
    exact hl3 j x (hx j) a v hj
end PerfectRingCohomology.CrystallinePoincareLemma
end
section

open Ideal PadicHodge
open scoped TensorProduct

namespace PerfectRingCohomology.CrystallinePoincareLemma.AmaxBasis
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {D : ResidueFieldData ι} {d : ℕ}
  {R : Type} [CommRing R] [Algebra R₀ R] {T : Fin d → R} (L : Lift D.ν T)
abbrev AmaxTensorLift (L : Lift D.ν T) : Type := AmaxRing p ⊗[D.W] L.A
abbrev Q1 (L : Lift D.ν T) : Type := AmaxTensorLift L ⧸ span {(p : AmaxTensorLift L)}
def iM : AmaxRing p →+* Q1 L := (Ideal.Quotient.mk _).comp Algebra.TensorProduct.includeLeftRingHom
def iA : L.A →+* Q1 L := (Ideal.Quotient.mk _).comp
  (Algebra.TensorProduct.includeRight : L.A →ₐ[D.W] AmaxTensorLift L).toRingHom
theorem p_Q1 : (p : Q1 L) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk _)]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (mem_span_singleton_self _)
theorem iA_algebraMap_eq_iM_omega0 (w : D.W) : iA L (algebraMap _ _ w) = iM L (D.ω₀ w) :=
  congrArg (Ideal.Quotient.mk _) (show (1 : AmaxRing p) ⊗ₜ[D.W] algebraMap D.W L.A w = D.ω₀ w ⊗ₜ[D.W] 1 by
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def,
      mul_one]; rfl)
theorem iM_dvd {y : AmaxRing p} (h : (p : AmaxRing p) ∣ y) : iM L y = 0 := by
  obtain ⟨c, rfl⟩ := h
  rw [map_mul, map_natCast, p_Q1, zero_mul]
abbrev fm (B : Pf p) (m : ℕ) : WittVector p B.T →+* WittVector p B.T :=
  WittVector.map (B.frob.toRingHom ^ m)
theorem coeff_zero_fm_eq_pow (B : Pf p) (m : ℕ) (w : WittVector p B.T) : (fm B m w).coeff 0 = w.coeff 0 ^ p ^ m := by
  rw [WittVector.map_coeff, frob_pow]
theorem xi_c0 : (xi p).coeff 0 = - pb p := by
  change WittVector.constantCoeff (xi p) = _
  rw [xi, map_sub, map_natCast, CharP.cast_eq_zero, zero_sub]; rfl
theorem alg_sub (u v : Ainf p) (h : pb p ∣ u.coeff 0 - v.coeff 0) :
    (p : AmaxRing p) ∣ algebraMap (Ainf p) (AmaxRing p) u - algebraMap _ _ v := by
  have e : (u - v).coeff 0 = u.coeff 0 - v.coeff 0 := map_sub (WittVector.constantCoeff (p := p) (R := Fl p)) u v
  have := alg_mem (Pf.O p) (u - v) (by
    refine Eq.subst (motive := fun z => z ∈ (Pf.O p).tI) e.symm (mem_span_singleton.2 h))
  exact (map_sub (algebraMap (Ainf p) (AmaxRing p)) u v) ▸ this
def liftPowerRingHom : PadicComplexIntegers₃ p →+* Q1 L := (θ p).liftOfRightInverse (Function.surjInv (ai (p := p)).surj)
  (Function.rightInverse_surjInv _) ⟨(iM L).comp ((algebraMap (Ainf p) (AmaxRing p)).comp (fm (Pf.O p) D.m)), by
    rw [(ai (p := p)).ker, span_le, Set.singleton_subset_iff]
    refine iM_dvd L (alg_mem (Pf.O p) _ ?_)
    refine Eq.subst (motive := fun z => z ∈ (Pf.O p).tI) (coeff_zero_fm_eq_pow (Pf.O p) D.m (xi p)).symm ?_
    refine pow_mem_of_mem _ ?_ _ (pow_pos (Fact.out : p.Prime).pos _)
    refine Eq.subst (motive := fun z => z ∈ (Pf.O p).tI) xi_c0.symm ?_
    exact neg_mem (mem_span_singleton_self _)⟩
theorem oQ_theta_eq_iM_algebraMap_fm (x : Ainf p) : liftPowerRingHom L (θ p x) = iM L (algebraMap _ _ (fm (Pf.O p) D.m x)) :=
  (θ p).liftOfRightInverse_comp_apply _ _ _ x
def yQ : R →+* Q1 L := (Ideal.Quotient.lift _ (iA L) (fun a h => by
  obtain ⟨c, rfl⟩ := mem_span_singleton.1 h
  rw [map_mul, map_natCast, show ((p : ℕ) : Q1 L) = 0 from p_Q1 L, zero_mul])).comp L.π
theorem yQ_eq_iA_of_pi_eq_mk (r : R) (a : L.A) (h : L.π r = Ideal.Quotient.mk _ a) : yQ L r = iA L a := by
  simp only [yQ, RingHom.comp_apply]
  rw [h]; rfl
theorem hΓ : (yQ L).comp (algebraMap R₀ R) = (liftPowerRingHom L).comp ι := RingHom.ext fun a => by
  obtain ⟨x, hx⟩ := (fl1 (p := p)).surj (ι a)
  have e : θ p (tm x) = ι a := (WittVector.fontaineTheta_teichmuller x).trans hx
  let w : WittVector p D.k := WittVector.teichmuller p (D.π a)
  have h := L.π_ν a w (D.ν_eq a _ (WittVector.teichmuller_coeff_zero p _))
  have e3 : liftPowerRingHom L (ι a) = iM L (algebraMap _ _ (fm (Pf.O p) D.m (tm x))) := by
    rw [← e]; exact oQ_theta_eq_iM_algebraMap_fm L _
  refine (yQ_eq_iA_of_pi_eq_mk L _ _ h).trans ((iA_algebraMap_eq_iM_omega0 L w).trans ?_)
  change iM L (D.ω₀ w) = liftPowerRingHom L (ι a)
  rw [e3, ← sub_eq_zero, ← map_sub]
  refine iM_dvd L ?_
  have h2 := D.hκ a x (by rw [hx, sub_self]; exact dvd_zero _)
  have e1 : (WittVector.map D.κ w).coeff 0 = D.κ (D.π a) :=
    (WittVector.map_coeff D.κ w 0).trans (congrArg D.κ (WittVector.teichmuller_coeff_zero p _))
  have e2 : (fm (Pf.O p) D.m (tm x)).coeff 0 = x ^ p ^ D.m :=
    (coeff_zero_fm_eq_pow (Pf.O p) D.m (tm x)).trans (congrArg (· ^ p ^ D.m) (WittVector.teichmuller_coeff_zero p x))
  refine alg_sub (WittVector.map D.κ w) (fm (Pf.O p) D.m (tm x)) ?_
  rw [e1, e2]
  have := (dvd_neg (a := pb p)).2 h2
  rwa [neg_sub] at this
def Γq : IntegralBaseChange ι R →+* Q1 L := IntegralBaseChange.lift (liftPowerRingHom L) (yQ L) (hΓ L)
abbrev TowerBaseChange₂ : Type := Via (Γq L) ⊗[IntegralBaseChange ι R] ToricTowerRing ι T
def gq : Q1 L →+* TowerBaseChange₂ L := (Algebra.TensorProduct.includeLeftRingHom : Via (Γq L) →+* TowerBaseChange₂ L)
def gs : ToricTowerRing ι T →+* TowerBaseChange₂ L := (Algebra.TensorProduct.includeRight : ToricTowerRing ι T →ₐ[IntegralBaseChange ι R] TowerBaseChange₂ L).toRingHom
theorem gs_algebraMap_eq_gq (r : IntegralBaseChange ι R) : gs L (algebraMap _ _ r) = gq L (Γq L r) :=
  (Algebra.TensorProduct.includeRight (R := IntegralBaseChange ι R) (A := Via (Γq L)) (B := ToricTowerRing ι T)).commutes r |>.trans
    (Algebra.TensorProduct.algebraMap_apply ..)
theorem p_G : (p : TowerBaseChange₂ L) = 0 := by
  rw [← map_natCast (gq L), p_Q1, map_zero]
def sp : QuotientModP p (ToricTowerRing ι T) →+* TowerBaseChange₂ L := Ideal.Quotient.lift _ (gs L) (fun a h => by
  obtain ⟨c, rfl⟩ := mem_span_singleton.1 h
  rw [map_mul, map_natCast, p_G, zero_mul])
theorem sp_quotient_mk_eq_gs (a : ToricTowerRing ι T) : sp L (Ideal.Quotient.mk _ a) = gs L a := rfl
variable (ι T) in
def cB : (TiltedToricTower ι T).T →+* QuotientModP p (ToricTowerRing ι T) := PerfectRingCohomology.L.cf (ToricTowerRing.o ι T) 0
def ρB : (TiltedToricTower ι T).T →+* TowerBaseChange₂ L := (sp L).comp ((cB ι T).comp ((TiltedToricTower ι T).rt D.m))
theorem ρB_app (x : (TiltedToricTower ι T).T) : ρB L x = sp L (cB ι T ((TiltedToricTower ι T).rt D.m x)) := rfl
end
end PerfectRingCohomology.CrystallinePoincareLemma.AmaxBasis
end
section

open Ideal PadicHodge
open scoped TensorProduct

namespace PerfectRingCohomology.CrystallinePoincareLemma.AmaxBasis
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {D : ResidueFieldData ι} {d : ℕ}
  {R : Type} [CommRing R] [Algebra R₀ R] {T : Fin d → R} (L : Lift D.ν T)
theorem cB_s_eq_mk_untilt (x : Fl p) : cB ι T ((TiltedToricTower ι T).s x) = Ideal.Quotient.mk _ (ToricTowerRing.o ι T x.untilt) :=
  (PerfectRingCohomology.L.tiltCoeff_structureMap 0 x).trans (congrArg (fun y : Fl p => Ideal.Quotient.mk _ (ToricTowerRing.o ι T y.untilt)) (by
    simp [rtF, Pf.rt]; rfl))
theorem cB_coeff_zero_eq_mk_of_theta_eq (w : WittVector p (TiltedToricTower ι T).T) (s : ToricTowerRing ι T) (h : TiltedToricTower.θ ι T 1 w = Ideal.Quotient.mk _ s) :
    cB ι T (w.coeff 0) = Ideal.Quotient.mk _ s := PerfectRingCohomology.L.θ_c0 0 w s h
theorem gs_o_eq_gq_oQ (o : PadicComplexIntegers₃ p) : gs L (ToricTowerRing.o ι T o) = gq L (liftPowerRingHom L o) :=
  (gs_algebraMap_eq_gq L _).trans (congrArg (gq L) (IntegralBaseChange.lift_o _ _ _ _))
theorem tower_map_apply_base (r : R) : gs L (ToricTowerRing.r ι T r) = gq L (yQ L r) :=
  (gs_algebraMap_eq_gq L _).trans (congrArg (gq L) (IntegralBaseChange.lift_r _ _ _ _))
theorem amaxModP_eq_of_coeff_zero_eq (u v : Ainf p) (h : u.coeff 0 = v.coeff 0) :
    iM L (algebraMap _ _ u) = iM L (algebraMap _ _ v) :=
  sub_eq_zero.1 (by rw [← map_sub]; exact iM_dvd L (alg_sub u v (by rw [h, sub_self]; exact dvd_zero _)))
theorem ρB_s (x : Fl p) : ρB L ((TiltedToricTower ι T).s x) = gq L (iM L (algebraMap _ _ (tm x))) := by
  have e : ρB L ((TiltedToricTower ι T).s x) = gs L (ToricTowerRing.o ι T (rtF D.m x).untilt) := by
    rw [ρB_app, ← (TiltedToricTower ι T).structureMap_tiltRoot, cB_s_eq_mk_untilt]; rfl
  have e2 : (rtF D.m x).untilt = θ p (tm (rtF D.m x)) :=
    (WittVector.fontaineTheta_teichmuller _).symm
  rw [e, gs_o_eq_gq_oQ, e2, oQ_theta_eq_iM_algebraMap_fm]
  refine congrArg (gq L) (amaxModP_eq_of_coeff_zero_eq L _ _ ?_)
  refine (coeff_zero_fm_eq_pow (Pf.O p) D.m _).trans ?_
  refine Eq.trans (congrArg (· ^ p ^ D.m) (WittVector.teichmuller_coeff_zero p (rtF D.m x))) ?_
  exact (tiltRoot_pow D.m x).trans (WittVector.teichmuller_coeff_zero p x).symm
theorem ρB_t : ρB L ((TiltedToricTower ι T).s (pb p)) = 0 := by
  rw [ρB_s]
  have : iM L (algebraMap _ _ (tm (pb p))) = 0 :=
    iM_dvd L ⟨uB (Pf.O p), (p_mul_teichmullerDivP (Pf.O p)).symm⟩
  rw [this, map_zero]
theorem ρB_pow (c : (TiltedToricTower ι T).T) : ρB L (c ^ p ^ D.m) = sp L (cB ι T c) := by
  rw [ρB_app, (TiltedToricTower ι T).iterateRoot_of_pow]
structure IsAmaxReductionMap (ρ : (TiltedToricTower ι T).M →+* TowerBaseChange₂ L) : Prop where
  dv : ∀ y, (p : (TiltedToricTower ι T).M) ∣ y → ρ y = 0
  w : ∀ w : WittVector p (TiltedToricTower ι T).T, ρ (algebraMap _ _ w) = ρB L (w.coeff 0)
  u : ρ (uB (TiltedToricTower ι T)) = gq L (iM L (uB (Pf.O p)))
theorem ex_ρ (h : FunctorDescentStability.AmaxPresentation p (TiltedToricTower ι T)) : ∃ ρ, IsAmaxReductionMap L ρ := by
  obtain ⟨ρ, a, b, c⟩ := ex_map (TiltedToricTower ι T) (p_G L) h (ρB L) (gq L (iM L (uB (Pf.O p)))) (ρB_t L)
  exact ⟨ρ, a, b, c⟩
variable {L}
theorem IsAmaxReductionMap.mo {ρ} (h : IsAmaxReductionMap L ρ) (m : AmaxRing p) : ρ (algebraMap _ _ m) = gq L (iM L m) := by
  refine RingHom.congr_fun (ext_O (p_G L) (ρ.comp (algebraMap (AmaxRing p) (TiltedToricTower ι T).M)) ((gq L).comp (iM L))
    (fun w => ?_) ?_) m
  · have e : algebraMap (AmaxRing p) (TiltedToricTower ι T).M (algebraMap _ _ w) =
        algebraMap _ (TiltedToricTower ι T).M (WittVector.map (TiltedToricTower ι T).s w) := mM_algebraMap_eq_algebraMap_map (TiltedToricTower ι T).perfectStructureMap.f (TiltedToricTower ι T).perfectStructureMap.tI w
    rw [RingHom.comp_apply, e, h.w, WittVector.map_coeff, ρB_s]
    exact congrArg (gq L) (amaxModP_eq_of_coeff_zero_eq L _ _ (WittVector.teichmuller_coeff_zero p _))
  · rw [RingHom.comp_apply, alg_u, h.u]; rfl
variable (L) in
def Phi (φ : AmaxRing p ⊗[D.W] L.A →ₐ[AmaxRing p] (TiltedToricTower ι T).M) : Prop :=
  ∀ r a w, L.π r = Ideal.Quotient.mk _ a → TiltedToricTower.θ ι T 1 w = Ideal.Quotient.mk _ (ToricTowerRing.r ι T r) →
    Ideal.Quotient.mk _ (φ (1 ⊗ₜ a)) = wittToAmaxModP (TiltedToricTower ι T) D.m w
variable {φ : AmaxRing p ⊗[D.W] L.A →ₐ[AmaxRing p] (TiltedToricTower ι T).M}
theorem Phi.dv (hφ : Phi L φ) (r a w) (h1 : L.π r = Ideal.Quotient.mk _ a)
    (h2 : TiltedToricTower.θ ι T 1 w = Ideal.Quotient.mk _ (ToricTowerRing.r ι T r)) :
    (p : (TiltedToricTower ι T).M) ∣ φ (1 ⊗ₜ a) - algebraMap _ _ (fm (TiltedToricTower ι T) D.m w) :=
  mem_span_singleton.1 (Ideal.Quotient.eq.1 (hφ r a w h1 h2))
theorem IsAmaxReductionMap.a {ρ} (h : IsAmaxReductionMap L ρ) (hC : PerfectRingCohomology.L.C ι T) (hφ : Phi L φ) (a : L.A) :
    ρ (φ (1 ⊗ₜ a)) = gq L (iA L a) := by
  obtain ⟨r, hr⟩ := L.surj (Ideal.Quotient.mk _ a)
  obtain ⟨w, hw⟩ := hC.surj 1 (Ideal.Quotient.mk _ (ToricTowerRing.r ι T r))
  have e := h.dv _ (hφ.dv r a w hr hw)
  rw [map_sub, sub_eq_zero, h.w, coeff_zero_fm_eq_pow, ρB_pow, cB_coeff_zero_eq_mk_of_theta_eq w _ hw, sp_quotient_mk_eq_gs, tower_map_apply_base, yQ_eq_iA_of_pi_eq_mk L r a hr] at e
  exact e
theorem IsAmaxReductionMap.q {ρ} (h : IsAmaxReductionMap L ρ) (hC : PerfectRingCohomology.L.C ι T) (hφ : Phi L φ) (x : AmaxRing p ⊗[D.W] L.A) :
    ρ (φ x) = gq L (Ideal.Quotient.mk _ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y a b => simp only [map_add, a, b]
  | tmul m a =>
    have e : m ⊗ₜ[D.W] a = m • ((1 : AmaxRing p) ⊗ₜ[D.W] a) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have e2 : (Ideal.Quotient.mk (span {(p : AmaxTensorLift L)}) (m ⊗ₜ[D.W] a)) = iM L m * iA L a := by
      change _ = Ideal.Quotient.mk _ (m ⊗ₜ[D.W] (1 : L.A)) * Ideal.Quotient.mk _ ((1 : AmaxRing p) ⊗ₜ[D.W] a)
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [e2, map_mul, ← h.mo, ← h.a hC hφ, ← map_mul, e, map_smul, Algebra.smul_def]
variable (ι T) in
def TeichmullerMonomialPow (m : ℕ) (a : Fin d → FractionalExponent p) : (TiltedToricTower ι T).M := algebraMap _ _ (WittVector.teichmuller p
  ((TiltedToricTower ι T).mono (TiltedToricTower.TiltedCoordinate ι T) (FractionalExponent.m a) ^ p ^ m))
theorem IsAmaxReductionMap.um {ρ} (h : IsAmaxReductionMap L ρ) (hC : PerfectRingCohomology.L.C ι T) (a : Fin d → FractionalExponent p) :
    ρ (TeichmullerMonomialPow ι T D.m a) = gs L (ToricTowerRing.X ι T (FractionalExponent.m a)) := by
  have := cB_coeff_zero_eq_mk_of_theta_eq _ _ (hC.θ_X 1 (FractionalExponent.m a))
  rw [WittVector.teichmuller_coeff_zero] at this
  rw [TeichmullerMonomialPow, h.w, WittVector.teichmuller_coeff_zero, ρB_pow, this, sp_quotient_mk_eq_gs]
theorem smul_one_tmul_eq_mul (s : Via (Γq L)) (y : ToricTowerRing ι T) :
    s • ((1 : Via (Γq L)) ⊗ₜ[IntegralBaseChange ι R] y) = gq L s * gs L y :=
  Algebra.smul_def s ((1 : Via (Γq L)) ⊗ₜ[IntegralBaseChange ι R] y)
theorem inj1 {ρ} (h : IsAmaxReductionMap L ρ) (hC : PerfectRingCohomology.L.C ι T) (hφ : Phi L φ) (x : (Fin d → FractionalExponent p) →₀ AmaxRing p ⊗[D.W] L.A)
    (hx : (p : (TiltedToricTower ι T).M) ∣ x.sum fun a s => φ s * TeichmullerMonomialPow ι T D.m a) (a) : (p : AmaxRing p ⊗[D.W] L.A) ∣ x a := by
  obtain ⟨b, hb⟩ := hC.bas
  let bG := Algebra.TensorProduct.basis (Via (Γq L)) b
  let toV : AmaxRing p ⊗[D.W] L.A →+ Via (Γq L) :=
    (Ideal.Quotient.mk (span {(p : AmaxTensorLift L)}) : AmaxTensorLift L →+* Q1 L).toAddMonoidHom
  let c : (Fin d → FractionalExponent p) →₀ Via (Γq L) := x.mapRange toV (map_zero _)
  have z := h.dv _ hx
  rw [map_finsuppSum] at z
  have e : bG.repr.symm c = 0 := by
    rw [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply,
      Finsupp.sum_mapRange_index (by simp), ← z]
    refine Finsupp.sum_congr fun i _ => ?_
    rw [map_mul, h.q hC hφ, h.um hC, Algebra.TensorProduct.basis_apply, smul_one_tmul_eq_mul, hb]
    rfl
  have c0 : c = 0 := bG.repr.symm.map_eq_zero_iff.1 e
  have := DFunLike.congr_fun c0 a
  rw [Finsupp.mapRange_apply] at this
  exact mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 this)
end
end PerfectRingCohomology.CrystallinePoincareLemma.AmaxBasis
end
section

open Ideal PadicHodge
open scoped TensorProduct

namespace PerfectRingCohomology.CrystallinePoincareLemma.AmaxBasis
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {D : ResidueFieldData ι} {d : ℕ}
  {R : Type} [CommRing R] [Algebra R₀ R] {T : Fin d → R} {L : Lift D.ν T}
variable (φ : AmaxRing p ⊗[D.W] L.A →ₐ[AmaxRing p] (TiltedToricTower ι T).M)
def TeichmullerMonomialSum (x : (Fin d → FractionalExponent p) →₀ AmaxRing p ⊗[D.W] L.A) : (TiltedToricTower ι T).M := x.sum fun a s => φ s * TeichmullerMonomialPow ι T D.m a
theorem En_map_add (x y) : TeichmullerMonomialSum φ (x + y) = TeichmullerMonomialSum φ x + TeichmullerMonomialSum φ y :=
  Finsupp.sum_add_index' (by simp) (by simp [add_mul])
theorem En_smul_eq_mul (q : AmaxRing p ⊗[D.W] L.A) (x) : TeichmullerMonomialSum φ (q • x) = φ q * TeichmullerMonomialSum φ x := by
  rw [TeichmullerMonomialSum, Finsupp.sum_smul_index' (by simp), TeichmullerMonomialSum, Finsupp.mul_sum]
  exact Finsupp.sum_congr fun _ _ => by rw [smul_eq_mul, map_mul, mul_assoc]
theorem En_single_eq_mul_Um (a) (q) : TeichmullerMonomialSum φ (Finsupp.single a q) = φ q * TeichmullerMonomialPow ι T D.m a :=
  Finsupp.sum_single_index (by simp)
theorem En_map_zero : TeichmullerMonomialSum φ (0 : (Fin d → FractionalExponent p) →₀ AmaxRing p ⊗[D.W] L.A) = 0 := Finsupp.sum_zero_index
def IsTeichmullerMonomialSum (y : (TiltedToricTower ι T).AmaxModPow 1) : Prop := ∃ x, y = (TiltedToricTower ι T).mq 1 (TeichmullerMonomialSum φ x)
variable {φ}
theorem IsTeichmullerMonomialSum.add {y z} (a : IsTeichmullerMonomialSum φ y) (b : IsTeichmullerMonomialSum φ z) : IsTeichmullerMonomialSum φ (y + z) := by
  obtain ⟨x, rfl⟩ := a
  obtain ⟨x', rfl⟩ := b
  exact ⟨x + x', by rw [En_map_add, map_add]⟩
theorem IsTeichmullerMonomialSum.mul {y} (a : IsTeichmullerMonomialSum φ y) (q) : IsTeichmullerMonomialSum φ ((TiltedToricTower ι T).mq 1 (φ q) * y) := by
  obtain ⟨x, rfl⟩ := a
  exact ⟨q • x, by rw [En_smul_eq_mul, map_mul]⟩
theorem IsTeichmullerMonomialSum.zero : IsTeichmullerMonomialSum φ 0 := ⟨0, by rw [En_map_zero, map_zero]⟩
theorem IsTeichmullerMonomialSum.sum {ι' : Type} (s : Finset ι') (f : ι' → (TiltedToricTower ι T).AmaxModPow 1) (h : ∀ i ∈ s, IsTeichmullerMonomialSum φ (f i)) :
    IsTeichmullerMonomialSum φ (∑ i ∈ s, f i) := Finset.sum_induction _ _ (fun _ _ => IsTeichmullerMonomialSum.add) IsTeichmullerMonomialSum.zero h
theorem ex_δ (hC : PerfectRingCohomology.L.C ι T) : ∃ δ : QuotientModP p (ToricTowerRing ι T) →+* (TiltedToricTower ι T).AmaxModPow 1,
    ∀ z, δ (cB ι T z) = be _ (z ^ p ^ D.m) := by
  have hs : Function.Surjective (cB ι T) := hC.surj1
  let f : (TiltedToricTower ι T).T →+* (TiltedToricTower ι T).AmaxModPow 1 := (be _).comp ((TiltedToricTower ι T).frob.toRingHom ^ D.m)
  have hf : ∀ z, f z = be _ (z ^ p ^ D.m) := fun z => by
    rw [RingHom.comp_apply, frob_pow]
  refine ⟨(cB ι T).liftOfRightInverse (Function.surjInv hs) (Function.rightInverse_surjInv hs) ⟨f, ?_⟩,
    fun z => ?_⟩
  · have : RingHom.ker (cB ι T) = (TiltedToricTower ι T).tI := hC.ker1
    rw [this]
    intro z hz
    rw [RingHom.mem_ker, hf]
    exact be_eq_zero_of_mem_tI _ (pow_mem_of_mem _ hz _ (pow_pos (Fact.out : p.Prime).pos _))
  · exact ((cB ι T).liftOfRightInverse_comp_apply _ _ _ z).trans (hf z)
theorem mq_one_tmul_one_eq_mq_algebraMap (m : AmaxRing p) : (TiltedToricTower ι T).mq 1 (φ (m ⊗ₜ 1)) = (TiltedToricTower ι T).mq 1 (algebraMap _ _ m) := by
  have e : m ⊗ₜ[D.W] (1 : L.A) = m • 1 := by
    rw [Algebra.TensorProduct.one_def, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [e, map_smul, map_one, Algebra.smul_def, mul_one]
theorem integralTensor_δ (hC : PerfectRingCohomology.L.C ι T) (hφ : Phi L φ) {δ : QuotientModP p (ToricTowerRing ι T) →+* (TiltedToricTower ι T).AmaxModPow 1}
    (hδ : ∀ z, δ (cB ι T z) = be _ (z ^ p ^ D.m)) (r : IntegralBaseChange ι R) :
    ∃ q, δ (Ideal.Quotient.mk _ (algebraMap _ _ r)) = (TiltedToricTower ι T).mq 1 (φ q) := by
  induction r using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | add x y a b =>
    obtain ⟨u, hu⟩ := a
    obtain ⟨v, hv⟩ := b
    exact ⟨u + v, by rw [map_add, map_add, map_add, hu, hv, map_add, map_add]⟩
  | tmul o y =>
    have e : o ⊗ₜ[R₀] y = IntegralBaseChange.o ι R o * IntegralBaseChange.r ι y := by
      change _ = (o ⊗ₜ[R₀] (1 : R)) * ((1 : Oι ι) ⊗ₜ[R₀] y)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    obtain ⟨x, rfl⟩ := (fl1 (p := p)).surj o
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (L.π y)
    obtain ⟨w, hw⟩ := hC.surj 1 (Ideal.Quotient.mk _ (ToricTowerRing.r ι T y))
    refine ⟨(algebraMap (Ainf p) (AmaxRing p) (tm (x ^ p ^ D.m))) ⊗ₜ a, ?_⟩
    have e2 : (algebraMap (Ainf p) (AmaxRing p) (tm (x ^ p ^ D.m))) ⊗ₜ[D.W] a =
        ((algebraMap (Ainf p) (AmaxRing p) (tm (x ^ p ^ D.m))) ⊗ₜ[D.W] (1 : L.A)) * ((1 : AmaxRing p) ⊗ₜ[D.W] a) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have h1 : δ (Ideal.Quotient.mk _ (ToricTowerRing.o ι T x.untilt)) =
        (TiltedToricTower ι T).mq 1 (φ ((algebraMap (Ainf p) (AmaxRing p) (tm (x ^ p ^ D.m))) ⊗ₜ 1)) := by
      rw [← cB_s_eq_mk_untilt, hδ, mq_one_tmul_one_eq_mq_algebraMap, be_eq_wq_teichmuller, ← map_pow]
      refine congrArg ((TiltedToricTower ι T).mq 1) ?_
      refine Eq.trans ?_ (mM_algebraMap_eq_algebraMap_map (TiltedToricTower ι T).perfectStructureMap.f (TiltedToricTower ι T).perfectStructureMap.tI _).symm
      exact congrArg _ (WittVector.map_teichmuller (p := p) (f := (TiltedToricTower ι T).s) (x ^ p ^ D.m)).symm
    have h2 : δ (Ideal.Quotient.mk _ (ToricTowerRing.r ι T y)) = (TiltedToricTower ι T).mq 1 (φ (1 ⊗ₜ a)) := by
      rw [← cB_coeff_zero_eq_mk_of_theta_eq w _ hw, hδ, ← coeff_zero_fm_eq_pow, be_coeff_zero_eq_wq]
      exact ((G.amaxModPow_mk_eq_iff _ 1 _ _).2 (by rw [pow_one]; exact hφ.dv y a w ha.symm hw)).symm
    rw [e2, map_mul, map_mul, ← h1, ← h2, ← map_mul, ← map_mul, e, map_mul]
    rfl
theorem x_δ (hC : PerfectRingCohomology.L.C ι T) {δ : QuotientModP p (ToricTowerRing ι T) →+* (TiltedToricTower ι T).AmaxModPow 1}
    (hδ : ∀ z, δ (cB ι T z) = be _ (z ^ p ^ D.m)) (a : Fin d → FractionalExponent p) :
    δ (Ideal.Quotient.mk _ (ToricTowerRing.X ι T (FractionalExponent.m a))) = (TiltedToricTower ι T).mq 1 (TeichmullerMonomialPow ι T D.m a) := by
  have := cB_coeff_zero_eq_mk_of_theta_eq _ _ (hC.θ_X 1 (FractionalExponent.m a))
  rw [WittVector.teichmuller_coeff_zero] at this
  rw [← this, hδ, be_eq_wq_teichmuller]; rfl
theorem s_Y (hC : PerfectRingCohomology.L.C ι T) (hφ : Phi L φ) {δ : QuotientModP p (ToricTowerRing ι T) →+* (TiltedToricTower ι T).AmaxModPow 1}
    (hδ : ∀ z, δ (cB ι T z) = be _ (z ^ p ^ D.m)) (s : ToricTowerRing ι T) :
    IsTeichmullerMonomialSum φ (δ (Ideal.Quotient.mk _ s)) := by
  obtain ⟨b, hb⟩ := hC.bas
  obtain ⟨f, e⟩ : ∃ f : (Fin d → FractionalExponent p) →₀ IntegralBaseChange ι R, s = f.sum fun a r => r • b a :=
    ⟨_, (b.linearCombination_repr s).symm⟩
  rw [e, Finsupp.sum, map_sum, map_sum]
  refine IsTeichmullerMonomialSum.sum _ _ fun a _ => ?_
  obtain ⟨q, hq⟩ := integralTensor_δ hC hφ hδ (f a)
  rw [Algebra.smul_def, map_mul, map_mul, hq, hb, x_δ hC hδ]
  exact ⟨Finsupp.single a q, by rw [En_single_eq_mul_Um, map_mul]⟩
theorem all_Y (hC : PerfectRingCohomology.L.C ι T) (hφ : Phi L φ) (y : (TiltedToricTower ι T).M) : IsTeichmullerMonomialSum φ ((TiltedToricTower ι T).mq 1 y) := by
  obtain ⟨δ, hδ⟩ := ex_δ (D := D) hC
  have hX : (TiltedToricTower ι T).ev1 Polynomial.X = (TiltedToricTower ι T).mq 1 (φ (uB (Pf.O p) ⊗ₜ 1)) := by
    rw [G.evalModP_eq, Pf.ev, Polynomial.aeval_X, mq_one_tmul_one_eq_mq_algebraMap, alg_u]
  have key : ∀ P, IsTeichmullerMonomialSum φ ((TiltedToricTower ι T).ev1 P) := fun P => by
    induction P using Polynomial.induction_on' with
    | add P Q a b => rw [map_add]; exact a.add b
    | monomial n w =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, ev1_C, hX, ← map_pow, ← map_pow,
        mul_comm]
      refine IsTeichmullerMonomialSum.mul ?_ _
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (cB ι T ((TiltedToricTower ι T).rt D.m (w.coeff 0)))
      have := s_Y hC hφ hδ s
      rwa [hs, hδ, (TiltedToricTower ι T).iterateRoot_pow_self, be_coeff_zero_eq_wq] at this
  obtain ⟨P, hP⟩ := G.evalModP_surjective (TiltedToricTower ι T) ((TiltedToricTower ι T).mq 1 y)
  rw [← hP]
  exact key P
theorem exists_p_dvd_sub_teichmullerMonomialSum (hC : PerfectRingCohomology.L.C ι T) (hφ : Phi L φ) (y : (TiltedToricTower ι T).M) : ∃ x, (p : (TiltedToricTower ι T).M) ∣ y - TeichmullerMonomialSum φ x := by
  obtain ⟨x, hx⟩ := all_Y hC hφ y
  exact ⟨x, by simpa using (G.amaxModPow_mk_eq_iff _ 1 _ _).1 hx⟩
theorem gen (hC : PerfectRingCohomology.L.C ι T) (hφ : Phi L φ) (n : ℕ) (y : (TiltedToricTower ι T).M) :
    ∃ x, (p : (TiltedToricTower ι T).M) ^ n ∣ y - TeichmullerMonomialSum φ x := by
  induction n generalizing y with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨x, c, hc⟩ := ih y
    obtain ⟨x', c', hc'⟩ := exists_p_dvd_sub_teichmullerMonomialSum hC hφ c
    refine ⟨x + ((p : AmaxRing p ⊗[D.W] L.A) ^ n) • x', c', ?_⟩
    rw [En_map_add, En_smul_eq_mul, map_pow, map_natCast]
    linear_combination hc + (p : (TiltedToricTower ι T).M) ^ n * hc'
theorem inj {ρ} (h : IsAmaxReductionMap L ρ) (hC : PerfectRingCohomology.L.C ι T) (hφ : Phi L φ) (n : ℕ) (x)
    (hx : (p : (TiltedToricTower ι T).M) ^ n ∣ TeichmullerMonomialSum φ x) (a) : (p : AmaxRing p ⊗[D.W] L.A) ^ n ∣ x a := by
  classical
  induction n generalizing x a with
  | zero => simp
  | succ n ih =>
    have h1 := inj1 h hC hφ x (dvd_trans (dvd_pow_self _ n.succ_ne_zero) hx)
    choose f hf using h1
    let x' : (Fin d → FractionalExponent p) →₀ AmaxRing p ⊗[D.W] L.A :=
      Finsupp.onFinset x.support (fun a => if x a = 0 then 0 else f a) (fun a h => by
        by_contra q
        exact h (if_pos (Finsupp.notMem_support_iff.1 q)))
    have e : x = (p : AmaxRing p ⊗[D.W] L.A) • x' := Finsupp.ext fun a => by
      by_cases c : x a = 0
      · simp [x', c]
      · simp [x', c, ← hf a]
    obtain ⟨c, hc⟩ := hx
    rw [e, En_smul_eq_mul, map_natCast, pow_succ'] at hc
    have h2 : TeichmullerMonomialSum φ x' = (p : (TiltedToricTower ι T).M) ^ n * c := sub_eq_zero.1 (amax_p_torsionFree _ _ (by
      rw [mul_sub, hc]; ring))
    rw [e, Finsupp.smul_apply, smul_eq_mul, pow_succ']
    exact mul_dvd_mul_left _ (ih x' ⟨c, h2⟩ a)
end
end PerfectRingCohomology.CrystallinePoincareLemma.AmaxBasis
namespace PerfectRingCohomology.CrystallinePoincareLemma
open PerfectRingCohomology.CrystallinePoincareLemma.AmaxBasis
variable (p : ℕ) [Fact p.Prime]
theorem basOf : T.BasOf p := by
  intro hAC hMax R₀ _ ι D d R _ _ T hCh L φ hφ n
  obtain ⟨hA, hC, -⟩ := hAC ι T hCh
  obtain ⟨ρ, hρ⟩ := ex_ρ L (hMax.1 _ hA.tf)
  exact ⟨AmaxBasis.gen hC hφ n, fun x hx a => AmaxBasis.inj hρ hC hφ n x hx a⟩
end PerfectRingCohomology.CrystallinePoincareLemma
end
section

open Ideal Function MvPolynomial
set_option linter.unusedSectionVars false

namespace PerfectRingCohomology.CrystallinePoincareLemma
noncomputable section
namespace EtaleLifting
theorem ex {R₀ W E R : Type} [CommRing R₀] [CommRing W] [CommRing E] [CommRing R] [Algebra R₀ R]
    {d : ℕ} (p : ℕ) (ν : R₀ →+* E) (hν : Surjective ν) (qq : W →+* E) (hq : Surjective qq)
    (hqk : RingHom.ker qq = span {(p : W)}) (T : Fin d → R)
    (hT : (aeval (R := R₀) T).toRingHom.Etale) :
    ∃ (A : Type) (_ : CommRing A) (h : MvPolynomial (Fin d) W →+* A)
      (π : R →+* A ⧸ span {(p : A)}), h.Etale ∧ Surjective π ∧
      RingHom.ker π = (RingHom.ker ν).map (algebraMap R₀ R) ∧
      (∀ j, π (T j) = Ideal.Quotient.mk _ (h (X j))) ∧
      ∀ a w, ν a = qq w → π (algebraMap _ _ a) = Ideal.Quotient.mk _ (h (C w)) := by
  let a : MvPolynomial (Fin d) R₀ →+* R := (aeval (R := R₀) T).toRingHom
  obtain ⟨ι, _, _, f, val, hs, hk, hu⟩ := et_pres a hT
  have ha : ∀ r, a (C r) = algebraMap R₀ R r := fun r => by simp [a]
  have haX : ∀ j, a (X j) = T j := fun j => by simp [a]
  let ρ : MvPolynomial (Fin d) R₀ →+* MvPolynomial (Fin d) E := MvPolynomial.map ν
  let F : ι → MvPolynomial ι (MvPolynomial (Fin d) E) := fun i => MvPolynomial.map ρ (f i)
  let mC := Ideal.Quotient.mk (span (Set.range F))
  let K := eval₂Hom a val
  have hker : RingHom.ker K ≤ RingHom.ker (mC.comp (MvPolynomial.map ρ)) := by
    rw [hk]
    refine span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    exact Ideal.Quotient.eq_zero_iff_mem.2 (subset_span ⟨i, rfl⟩)
  let π₁ : R →+* MvPolynomial ι (MvPolynomial (Fin d) E) ⧸ span (Set.range F) :=
    K.liftOfSurjective hs ⟨mC.comp (MvPolynomial.map ρ), hker⟩
  have hπ₁ : ∀ q, π₁ (K q) = mC (MvPolynomial.map ρ q) := fun q => K.liftOfRightInverse_comp_apply _ _ _ q
  have hu' : IsUnit (mC (jc F)) := by
    rw [show jc F = MvPolynomial.map ρ (jc f) from (map_jc_eq_jc_map ρ f).symm, ← hπ₁]
    exact hu.map π₁
  let κ : MvPolynomial (Fin d) W →+* MvPolynomial (Fin d) E := MvPolynomial.map qq
  have hκ : Surjective κ := MvPolynomial.map_surjective _ hq
  have hk' : RingHom.ker κ = span {(p : MvPolynomial (Fin d) W)} := by
    rw [MvPolynomial.ker_map, hqk, Ideal.map_span, Set.image_singleton]
    congr 2
  obtain ⟨A, _, h, x, e, het, h1, h2⟩ := lift_pres κ hκ p hk' F hu'
  have hKC : ∀ r, K (C (C r)) = algebraMap R₀ R r := fun r => by simp [K, ha]
  have hKX : ∀ j, K (C (X j)) = T j := fun j => by simp [K, haX]
  have hπC : ∀ r, π₁ (algebraMap R₀ R r) = mC (C (C (ν r))) := fun r => by
    rw [← hKC, hπ₁]; simp [ρ]
  have hπX : ∀ j, π₁ (T j) = mC (C (X j)) := fun j => by
    rw [← hKX, hπ₁]; simp [ρ]
  have hπs : Surjective π₁ := fun z => by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨q, rfl⟩ := MvPolynomial.map_surjective ρ (MvPolynomial.map_surjective ν hν) z
    exact ⟨K q, hπ₁ q⟩
  refine ⟨A, inferInstance, h, e.symm.toRingHom.comp π₁, het, e.symm.surjective.comp hπs, ?_,
    fun j => ?_, fun r w hw => ?_⟩
  · refine le_antisymm (fun r hr => ?_) (Ideal.map_le_iff_le_comap.2 fun x hx => ?_)
    · have h0 : π₁ r = 0 := (map_eq_zero_iff e.symm e.symm.injective).1 hr
      let I := (RingHom.ker ν).map (algebraMap R₀ R)
      let mI := Ideal.Quotient.mk I
      let θ : E →+* R ⧸ I := ν.liftOfSurjective hν ⟨mI.comp (algebraMap R₀ R), fun x hx =>
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hx)⟩
      have hθ : ∀ x, θ (ν x) = mI (algebraMap R₀ R x) := fun x =>
        ν.liftOfRightInverse_comp_apply _ _ _ x
      let ψ : MvPolynomial (Fin d) E →+* R ⧸ I := eval₂Hom θ fun j => mI (T j)
      have hψ : ψ.comp ρ = mI.comp a := MvPolynomial.ringHom_ext
        (fun x => by simp [ψ, ρ, hθ, ha]) fun j => by simp [ψ, ρ, haX]
      let Ψ₁ : MvPolynomial ι (MvPolynomial (Fin d) E) →+* R ⧸ I := eval₂Hom ψ fun i => mI (val i)
      have hΨ : Ψ₁.comp (MvPolynomial.map ρ) = mI.comp K := MvPolynomial.ringHom_ext
        (fun s => by simpa [Ψ₁, K] using RingHom.congr_fun hψ s) fun i => by simp [Ψ₁, K]
      have hz : span (Set.range F) ≤ RingHom.ker Ψ₁ := span_le.2 <| by
        rintro _ ⟨i, rfl⟩
        have h3 : Ψ₁ (MvPolynomial.map ρ (f i)) = mI (K (f i)) := RingHom.congr_fun hΨ (f i)
        have h4 : K (f i) = 0 := (hk ▸ subset_span ⟨i, rfl⟩ : f i ∈ RingHom.ker K)
        show Ψ₁ (MvPolynomial.map ρ (f i)) = 0
        rw [h3, h4, map_zero]
      let Ψ : (MvPolynomial ι (MvPolynomial (Fin d) E) ⧸ span (Set.range F)) →+* R ⧸ I :=
        Ideal.Quotient.lift _ Ψ₁ fun a ha => hz ha
      obtain ⟨q, rfl⟩ := hs r
      have h5 : mI (K q) = Ψ (π₁ (K q)) := by
        rw [hπ₁]; exact (RingHom.congr_fun hΨ q).symm
      have h6 : π₁ (K q) = 0 := h0
      rw [h6, map_zero] at h5
      exact Ideal.Quotient.eq_zero_iff_mem.1 h5
    · show e.symm (π₁ (algebraMap R₀ R x)) = 0
      have hx' : ν x = 0 := hx
      rw [hπC, hx']
      simp
  · refine e.symm_apply_eq.2 ?_
    rw [h1, hπX]
    simp [κ]
    rfl
  · refine e.symm_apply_eq.2 ?_
    rw [h1, hπC, hw]
    simp [κ]
    rfl
end EtaleLifting
theorem liftEx (p : ℕ) [Fact p.Prime] : CrystallinePoincareLemma.T.LiftEx p := by
  intro R₀ W R _ _ _ _ d ν T hν hT
  obtain ⟨A, _, h, π, het, hs, hk, ht, hw⟩ := EtaleLifting.ex p ν hν (Ideal.Quotient.mk _)
    Ideal.Quotient.mk_surjective Ideal.mk_ker T hT.2
  letI : Algebra W A := (h.comp C).toAlgebra
  have e : (aeval (R := W) fun j => h (X j)).toRingHom = h :=
    MvPolynomial.ringHom_ext (fun w => by simp; rfl) fun j => by simp
  have het' : (aeval (R := W) fun j => h (X j)).toRingHom.Etale := by rw [e]; exact het
  exact ⟨{ A := A, t := fun j => h (X j), et := het', π := π, surj := hs, ker := hk, π_t := ht
           π_ν := fun a w hh => hw a w hh }⟩
end
end PerfectRingCohomology.CrystallinePoincareLemma
end
section

namespace PerfectRingCohomology.CrystallinePoincareLemma
variable {p : ℕ} [Fact p.Prime]
theorem ob' (hM : ∀ n, GoodOnDirectSums (AmaxModPowFunctor p n)) : T.AmaxCoproductCohomology p :=
  ob (gam p) (basOf p L.ac max_facts) dpAll L.ac L.cmp' L.fntAll hM kosCont kosReg
theorem copEx : T.CopEx p := fun L h h' => (copEx0 L h h').elim fun K => ⟨K, K.der⟩
theorem loc (hM : ∀ n, GoodOnDirectSums (AmaxModPowFunctor p n)) : T.Loc p := locOf p (liftEx p) copEx free (ob' hM)
theorem crystallinePoincareLemma_of (hM : ∀ n, GoodOnDirectSums (AmaxModPowFunctor p n)) (h3 : T.Glob p) : PerfectRingCohomology.T.SmoothProperCrystallineComparison p :=
  h3 PerfectRingCohomology.T.existsChartedCover_holds rsEx_holds free (loc hM)
theorem cr : PerfectRingCohomology.T.SmoothProperCrystallineComparison p := crystallinePoincareLemma_of (good_coef E.good_modT_finsupp).2.2.2.1 glob
end PerfectRingCohomology.CrystallinePoincareLemma
end
