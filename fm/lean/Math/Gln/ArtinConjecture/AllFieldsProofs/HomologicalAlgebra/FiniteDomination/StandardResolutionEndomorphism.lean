import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.FiniteDomination.Statements

set_option autoImplicit false

noncomputable section

namespace ArtinAllFieldsLemmas.StandardResolutionEndomorphism

open CategoryTheory ArtinSoluble.L.Op.FiniteDomination ArtinSoluble.Z.K MonoidAlgebra
open scoped MonoidAlgebra

attribute [-simp] List.ofFn_succ

variable {Γ : Type}

theorem cob_ofFn {A : Type} [AddCommGroup A] :
    ∀ (m : ℕ) (f : List Γ → A) (c : Fin (m + 1) → Γ),
      cob f (List.ofFn c) = ∑ p : Fin (m + 1), (-1 : ℤ) ^ (p : ℕ) • f (List.ofFn (c ∘ p.succAbove)) := by
  intro m
  induction m with
  | zero =>
    intro f c
    simp [cob, List.ofFn_succ]
  | succ m ih =>
    intro f c
    rw [List.ofFn_succ]
    simp only [cob]
    rw [ih, Fin.sum_univ_succ (n := m + 1), sub_eq_add_neg, ← Finset.sum_neg_distrib]
    refine congrArg₂ _ (by simp [Function.comp_def]) (Finset.sum_congr rfl fun p _ => ?_)
    have h : List.ofFn (c ∘ p.succ.succAbove) = c 0 :: List.ofFn ((fun i => c i.succ) ∘ p.succAbove) := by
      rw [List.ofFn_succ]
      simp [Function.comp_def, Fin.succ_succAbove_succ]
    rw [h, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]

def inc (n : ℕ) : ℤ[Fin (n + 1) → Γ] →ₗ[ℤ] Ch Γ :=
  Finsupp.linearCombination ℤ (fun c => dl (List.ofFn c)) ∘ₗ (coeffLinearEquiv ℤ).toLinearMap

def res (n : ℕ) : Ch Γ →ₗ[ℤ] ℤ[Fin (n + 1) → Γ] :=
  ex fun s => if h : s.length = n + 1 then single (fun i => s[i.1]'(h.symm ▸ i.2)) 1 else 0

theorem inc_single (n : ℕ) (c : Fin (n + 1) → Γ) (r : ℤ) :
    inc n (single c r) = r • dl (List.ofFn c) := by
  simp [inc]

theorem lhom_ext1 {X A : Type} [AddCommGroup A] {f g : ℤ[X] →ₗ[ℤ] A}
    (h : ∀ x, f (single x 1) = g (single x 1)) : f = g :=
  MonoidAlgebra.lhom_ext' fun x => LinearMap.ext_ring (h x)

theorem res_ofFn (n : ℕ) (c : Fin (n + 1) → Γ) : res n (dl (List.ofFn c)) = single c 1 := by
  simp [res]

theorem res_inc (n : ℕ) (x : ℤ[Fin (n + 1) → Γ]) : res n (inc n x) = x :=
  LinearMap.congr_fun
    (lhom_ext1 (f := res n ∘ₗ inc n) (g := LinearMap.id) fun c => by simp [inc_single, res_ofFn]) x

theorem inc_res (n : ℕ) {z : Ch Γ} (h : z ∈ sp (fun _ => True) (n + 1)) : inc n (res n z) = z := by
  rw [res, map_ex]
  refine (ex_congr fun t ht => ?_).trans ex_id
  rw [dif_pos (h ht).2, inc_single, one_smul]
  exact congrArg dl (List.ext_getElem (by simp [(h ht).2]) (by simp))

theorem inc_d (n : ℕ) (x : ℤ[Fin (n + 1 + 1) → Γ]) :
    inc n (Rep.standardComplex.d ℤ Γ (n + 1) x) = bd (inc (n + 1) x) :=
  LinearMap.congr_fun
    (lhom_ext1 (f := inc n ∘ₗ Rep.standardComplex.d ℤ Γ (n + 1)) (g := bd ∘ₗ inc (n + 1)) fun c => by
      simp [inc_single, cob_ofFn, Rep.standardComplex.d_of]) x

variable [Group Γ]

theorem inc_act (n : ℕ) (γ : Γ) (x : ℤ[Fin (n + 1) → Γ]) :
    inc n (Representation.ofMulAction ℤ Γ (Fin (n + 1) → Γ) γ x) = mp (γ * ·) (inc n x) :=
  LinearMap.congr_fun
    (lhom_ext1 (f := inc n ∘ₗ Representation.ofMulAction ℤ Γ (Fin (n + 1) → Γ) γ)
      (g := mp (γ * ·) ∘ₗ inc n) fun c => by
      simp [inc_single, List.map_ofFn, Function.comp_def, Pi.smul_def]) x

theorem res_act (n : ℕ) (γ : Γ) (z : Ch Γ) :
    res n (mp (γ * ·) z) = Representation.ofMulAction ℤ Γ (Fin (n + 1) → Γ) γ (res n z) := by
  refine listChain_linearMap_ext (res n ∘ₗ mp (γ * ·)) (Representation.ofMulAction ℤ Γ (Fin (n + 1) → Γ) γ ∘ₗ res n)
    (fun s => ?_) z
  by_cases h : s.length = n + 1 <;> simp [res, h, Pi.smul_def]

variable {F : Ch Γ →ₗ[ℤ] Ch Γ} {L : ℕ}

def lift (hF : ArtinAllFieldsProofs.Dim.ListEndo Γ F L) (n : ℕ) :
    Rep.ofMulAction ℤ Γ (Fin (n + 1) → Γ) ⟶ Rep.ofMulAction ℤ Γ (Fin (n + 1) → Γ) :=
  Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap _ _ (res n ∘ₗ F ∘ₗ inc n) fun γ x => by
    simp [inc_act, hF.1, res_act])

variable (hF : ArtinAllFieldsProofs.Dim.ListEndo Γ F L)
include hF

theorem F_inc_mem (n : ℕ) (x : ℤ[Fin (n + 1) → Γ]) : F (inc n x) ∈ sp (fun _ => True) (n + 1) := by
  simp only [inc, LinearMap.comp_apply, Finsupp.linearCombination_apply, map_finsuppSum, map_smul]
  refine Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ ?_
  simpa using hF.2.2.2.1 (List.ofFn c)

theorem lift_apply (n : ℕ) (x : ℤ[Fin (n + 1) → Γ]) : (lift hF n).hom x = res n (F (inc n x)) := rfl

theorem lift_comm (n : ℕ) (x : ℤ[Fin (n + 1 + 1) → Γ]) :
    Rep.standardComplex.d ℤ Γ (n + 1) (res (n + 1) (F (inc (n + 1) x))) =
      res n (F (inc n (Rep.standardComplex.d ℤ Γ (n + 1) x))) := by
  rw [inc_d, ← hF.2.2.1, ← res_inc n (Rep.standardComplex.d ℤ Γ (n + 1) _), inc_d,
    inc_res (n + 1) (F_inc_mem hF (n + 1) x)]

omit hF in
theorem bd_inc_zero (x : ℤ[Fin 1 → Γ]) :
    bd (inc 0 x) = (Rep.standardComplex.ε ℤ Γ).hom x • dl ([] : List Γ) :=
  LinearMap.congr_fun
    (lhom_ext1 (f := bd ∘ₗ inc 0)
      (g := (Rep.standardComplex.ε ℤ Γ).hom.toLinearMap.smulRight (dl ([] : List Γ))) fun c => by
      simp [inc_single, cob, List.ofFn_succ, Rep.standardComplex.ε]) x

theorem lift_aug (x : ℤ[Fin 1 → Γ]) :
    (Rep.standardComplex.ε ℤ Γ).hom (res 0 (F (inc 0 x))) = (Rep.standardComplex.ε ℤ Γ).hom x := by
  have h := bd_inc_zero (res 0 (F (inc 0 x)))
  rw [inc_res 0 (F_inc_mem hF 0 x), hF.2.2.1, bd_inc_zero, map_zsmul, hF.2.1] at h
  simpa [dl] using (congrArg (fun z : Ch Γ => z []) h).symm

theorem lift_vanish (n : ℕ) (hn : L ≤ n) (x : ℤ[Fin (n + 1) → Γ]) : res n (F (inc n x)) = 0 := by
  have : F ∘ₗ inc n = 0 := lhom_ext1 fun c => by
    have := hF.2.2.2.2 (List.ofFn c) (by simp; omega)
    simp [inc_single, this]
  rw [← LinearMap.comp_apply F, this]
  simp

end ArtinAllFieldsLemmas.StandardResolutionEndomorphism

open CategoryTheory ArtinAllFieldsLemmas.StandardResolutionEndomorphism in
theorem ArtinAllFieldsProofs.Dim.listStd_holds : ArtinAllFieldsProofs.Dim.ListStd := by
  intro Γ _ F L hF
  refine ⟨{ f := fun n => lift hF n, comm' := ?_ }, ?_, ?_⟩
  · rintro i j (rfl : j + 1 = i)
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun x => ?_))
    show ((Rep.standardComplex ℤ Γ).d (j + 1) j).hom (res (j + 1) (F (inc (j + 1) x))) =
      res j (F (inc j (((Rep.standardComplex ℤ Γ).d (j + 1) j).hom x)))
    exact (Rep.standardComplex.d_apply _ _ _).trans ((lift_comm hF j x).trans
      (congrArg (fun y => res j (F (inc j y))) (Rep.standardComplex.d_apply _ _ _).symm))
  · refine HomologicalComplex.to_single_hom_ext ?_
    have h0 : (Rep.standardResolution ℤ Γ).π.f 0 = Rep.standardComplex.ε ℤ Γ :=
      ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
    rw [HomologicalComplex.comp_f, h0]
    exact Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun x => lift_aug hF x))
  · exact fun n hn => Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun x => lift_vanish hF n hn x))

end
