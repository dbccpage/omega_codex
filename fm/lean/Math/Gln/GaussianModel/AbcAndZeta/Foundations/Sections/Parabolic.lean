import Gln.GaussianModel.AbcAndZeta.Foundations.Sections.Saturated
import Gln.ForMathlib.ValuedLattice.RealFiltration.IntegerJumps

open Polynomial Filter Topology RankModule RealFiltration ValuedModule
open scoped NNReal

namespace ParabolicBundle

noncomputable def parabolicSectionsAt {A : Type} [CommRing A] {M : RankModule A} (s : OnePoint A)
    (z : M.Filtration) (a : ℝ) (e : ℕ) : M.Sub (Fin e) :=
  (Sub.box fun j : Fin e => z.step (a - j)).comap (jetMatrix s e e)

variable {K : Type} [Field K] {M : RankModule K} {e e' : ℕ}

section Point

variable {s s' : OnePoint K} {z z' : M.Filtration} {a a' : ℝ} {m : ℕ}

theorem mem_parabolicSectionsAt {x : Fin e → M.Carrier} :
    x ∈ parabolicSectionsAt s z a e ↔ ∀ j < e, moduleJet s x j ∈ (z.step (a - j)).toSubmodule :=
  Sub.mem_comap.trans (Sub.mem_box.trans Fin.forall_iff)

theorem jet_mem_of_mem_parabolicSectionsAt {x : Fin e → M.Carrier}
    (hx : x ∈ parabolicSectionsAt s z a e) (j : ℕ) :
    moduleJet s x j ∈ (z.step (a - j)).toSubmodule := by
  obtain lt | le := lt_or_ge j e
  · exact mem_parabolicSectionsAt.1 hx j lt
  · simp [moduleJet, jetRow_eq_zero le]

theorem map_evalMatrix_parabolicSectionsAt_le_step :
    (parabolicSectionsAt s z a e).map (evalMatrix s e) ≤ z.step a :=
  Sub.map_le_iff_forall_onTuples_mem.2 fun _ hx => Sub.mem_iff_toSubmodule.2 <| by
    simpa using! jet_mem_of_mem_parabolicSectionsAt hx 0

theorem parabolicSectionsAt_mono (h : ∀ j : ℕ, z.step (a - j) ≤ z'.step (a' - j)) :
    parabolicSectionsAt s z a e ≤ parabolicSectionsAt s z' a' e :=
  Sub.comap_mono _ (Sub.box_mono fun j => h j)

theorem parabolicSectionsAt_eq_top_of_step_eq_top (top : z.step a = ⊤) :
    parabolicSectionsAt s z a e = ⊤ :=
  top_unique fun _ _ => mem_parabolicSectionsAt.2 fun j _ =>
    (eq_top_mono (z.antitone_step (sub_le_self _ (by positivity))) top).ge (Sub.mem_top _)

theorem _root_.ValuedModule.Reduction.app_parabolicSectionsAt_le {O k : Type} [CommRing O]
    [Algebra O K] [CommRing k] {σ : O →+* k} {N : RankModule k} (r : M.Reduction σ N)
    (b : OnePoint O) : r.app (parabolicSectionsAt (b.map (algebraMap O K)) z a e) ≤
      parabolicSectionsAt (b.map σ) (r.mapFiltration z) a e := by
  simp only [parabolicSectionsAt, ← jetMatrix_map]
  exact (r.app_comap_le _ _).trans_eq (congrArg _ (r.app_box _))

theorem map_formMatrix_parabolicSectionsAt_le {T : K[X,Y] →ₗ[K] K[X,Y]} {f : ℕ → ℕ}
    (hT : ∀ F, IsSection e F → IsSection e' (T F))
    (order : ∀ (j : ℕ) F, X ^ f j ∣ localExpansion s' (T (localParameter s ^ j * F)))
    (steps : ∀ j : ℕ, z.step (a - j) ≤ z'.step (a' - f j)) :
    (parabolicSectionsAt s z a e).map (formMatrix T e e') ≤ parabolicSectionsAt s' z' a' e' := by
  refine Sub.map_le_iff_forall_onTuples_mem.2 fun x hx => mem_parabolicSectionsAt.2 fun i _ => ?_
  rw [moduleJet, ← Matrix.onTuples_mul, jetRow, formRows_mul_formMatrix _ hT,
    onTuples_formRows_eq_sum s]
  refine sum_mem fun j _ => ?_
  obtain lt | le := lt_or_ge i (f j)
  · simp [jetAt_frame, X_pow_dvd_iff.1 (order ..) i lt]
  have lower : z.step (a - j) ≤ z'.step (a' - i) := (steps j).trans (z'.antitone_step (by gcongr))
  exact Submodule.smul_mem _ _ (lower (jet_mem_of_mem_parabolicSectionsAt hx j))

theorem comap_localParameter_parabolicSectionsAt : (parabolicSectionsAt s z a (e + 1)).comap
    (mulMatrix (localParameter s) e (e + 1)) = parabolicSectionsAt s z (a - 1) e := by
  ext x
  simp [-Sub.mem_toSubmodule, mem_parabolicSectionsAt, moduleJet_mul_localParameter,
    Nat.forall_lt_succ_left, sub_add_eq_sub_sub_swap, -Order.lt_add_one_iff]

theorem isSaturatedAt_parabolicSectionsAt (ne : s ≠ s') :
    IsSaturatedAt (parabolicSectionsAt s z a) s' := by
  intro e
  ext x
  rw [Sub.mem_comap]
  set y := (mulMatrix (localParameter s') e (e + 1)).onTuples _ x
  let c := (localExpansion s (localParameter s')).coeff
  let S (j : ℕ) := (z.step (a - j)).toSubmodule
  have value_ne : c 0 ≠ 0 := valueAt_localParameter_eq_zero.not.2 ne
  have step (j) (below : ∀ i < j, moduleJet s x i ∈ S i) :
      moduleJet s y j ∈ S j ↔ moduleJet s x j ∈ S j := by
    have lower : ∑ i ∈ .range j, c (j - i) • moduleJet s x i ∈ S j := sum_mem fun i hi =>
      have lt := Finset.mem_range.1 hi
      Submodule.smul_mem _ _ (z.antitone_step (by gcongr) (below i lt))
    rw [moduleJet_mulMatrix (isHomogeneous_localParameter s'), Finset.sum_range_succ,
      Submodule.add_mem_iff_right _ lower, Nat.sub_self, Submodule.smul_mem_iff _ value_ne]
  refine ⟨fun hy => mem_parabolicSectionsAt.2 fun j _ => ?_,
    fun hx => mem_parabolicSectionsAt.2 fun j _ => ?_⟩
  · exact j.strong_induction_on fun j ih => (step j ih).1 (jet_mem_of_mem_parabolicSectionsAt hy j)
  · have jets := jet_mem_of_mem_parabolicSectionsAt hx
    exact (step j fun i _ => jets i).2 (jets j)

theorem map_substitutionMatrix_parabolicSectionsAt_le (φ : RationalMap K) (pos : 0 < m)
    (ramified : m ≤ φ.multiplicity s' s) :
    (parabolicSectionsAt s z a e).map (φ.substitutionMatrix e) ≤
      parabolicSectionsAt s' ((m : ℝ≥0) • z) (m * a) _ := by
  refine map_formMatrix_parabolicSectionsAt_le (f := (m * ·)) φ.isSection_bind₁
    (fun j F => ?_) (by simp [step_smul, pos.ne', ← mul_sub])
  simpa only [pow_mul, AlgHom.toLinearMap_apply, map_mul, map_pow] using!
    (pow_dvd_pow_of_dvd (φ.le_multiplicity_iff.1 ramified) j).mul_right _

end Point

variable {ι : Type} [Fintype ι] {ν : ι ↪ OnePoint K} {z : ι → M.Filtration} {r : ι → ℝ}

variable (ν z r) in
noncomputable def parabolicSections (e : ℕ) : M.Sub (Fin e) :=
  ⨅ v, parabolicSectionsAt (ν v) (z v) (r v) e

theorem mem_parabolicSections {x : Fin e → M.Carrier} : x ∈ parabolicSections ν z r e ↔
    ∀ v, ∀ j < e, moduleJet (ν v) x j ∈ ((z v).step (r v - j)).toSubmodule := by
  simp only [parabolicSections, RankModule.mem_iInf, mem_parabolicSectionsAt]

omit [Fintype ι] in
theorem isSaturatedAt_parabolicSections {s : OnePoint K} (hs : s ∉ Set.range ν) :
    IsSaturatedAt (parabolicSections ν z r) s := fun e =>
  (GaloisConnection.u_iInf fun _ _ => Sub.map_le_iff_le_comap).trans
    (iInf_congr fun v => isSaturatedAt_parabolicSectionsAt (fun eq => hs ⟨v, eq⟩) e)

end ParabolicBundle
