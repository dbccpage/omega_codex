import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.Statement

noncomputable section

open scoped commutatorElement

namespace PadicSections
namespace G
namespace NrLE

section Help
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem closedLowerCentralSeries_normal (j : ℕ) : (ClosedLowerCentralTerm G j).Normal := by
  unfold ClosedLowerCentralTerm
  have : ((⊤ : Subgroup G).lowerCentralSeries (j - 1)).Normal := Subgroup.normal_of_characteristic _
  exact Subgroup.is_normal_topologicalClosure ((⊤ : Subgroup G).lowerCentralSeries (j - 1))

theorem closedLowerCentralSeries_isClosed (j : ℕ) : IsClosed (ClosedLowerCentralTerm G j : Set G) := by
  unfold ClosedLowerCentralTerm; exact Subgroup.isClosed_topologicalClosure _

theorem closedLowerCentralSeries_antitone {i j : ℕ} (h : i ≤ j) : ClosedLowerCentralTerm G j ≤ ClosedLowerCentralTerm G i := by
  unfold ClosedLowerCentralTerm
  exact Subgroup.topologicalClosure_mono (s := (⊤ : Subgroup G).lowerCentralSeries (j - 1))
    (t := (⊤ : Subgroup G).lowerCentralSeries (i - 1))
    (Subgroup.lowerCentralSeries_antitone _ (by omega))

theorem mem_closedLowerCentralSeries_one (y : G) : y ∈ ClosedLowerCentralTerm G 1 := by
  show y ∈ ((⊤ : Subgroup G).lowerCentralSeries 0).topologicalClosure
  exact Subgroup.le_topologicalClosure _ (Subgroup.mem_top y)

theorem mul_mul_inv_mul_inv_mem_closedLowerCentralSeries_succ {j : ℕ} (hj : 1 ≤ j) {y : G} (hy : y ∈ ClosedLowerCentralTerm G j) (g : G) :
    y * g * y⁻¹ * g⁻¹ ∈ ClosedLowerCentralTerm G (j + 1) := by
  have hc : Continuous fun z : G => z * g * z⁻¹ * g⁻¹ := by fun_prop
  have hsub : ((⊤ : Subgroup G).lowerCentralSeries (j - 1) : Set G) ⊆
      (fun z : G => z * g * z⁻¹ * g⁻¹) ⁻¹' (ClosedLowerCentralTerm G (j + 1) : Set G) := by
    intro z hz
    have : ⁅z, g⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (j - 1 + 1) :=
      Subgroup.commutator_mem_commutator hz (Subgroup.mem_top g)
    have h2 : j - 1 + 1 = j + 1 - 1 := by omega
    rw [h2] at this
    show z * g * z⁻¹ * g⁻¹ ∈ ClosedLowerCentralTerm G (j + 1)
    unfold ClosedLowerCentralTerm; exact Subgroup.le_topologicalClosure _ this
  have hcl : IsClosed ((fun z : G => z * g * z⁻¹ * g⁻¹) ⁻¹' (ClosedLowerCentralTerm G (j + 1) : Set G)) :=
    (closedLowerCentralSeries_isClosed (j + 1)).preimage hc
  have := closure_minimal hsub hcl
  unfold ClosedLowerCentralTerm at hy
  rw [← Subgroup.topologicalClosure_coe] at this
  exact this hy

theorem map_mem_closedLowerCentralSeries (φ : G →* G) (hφ : Continuous φ) (j : ℕ) {y : G} (hy : y ∈ ClosedLowerCentralTerm G j) :
    φ y ∈ ClosedLowerCentralTerm G j := by
  have hL : ∀ z ∈ (⊤ : Subgroup G).lowerCentralSeries (j - 1),
      φ z ∈ (⊤ : Subgroup G).lowerCentralSeries (j - 1) := by
    intro z hz
    have h1 : φ z ∈ ((⊤ : Subgroup G).lowerCentralSeries (j - 1)).map φ := ⟨z, hz, rfl⟩
    rw [Subgroup.map_lowerCentralSeries] at h1
    exact Subgroup.lowerCentralSeries_mono (j - 1) le_top h1
  have hsub : ((⊤ : Subgroup G).lowerCentralSeries (j - 1) : Set G) ⊆ φ ⁻¹' (ClosedLowerCentralTerm G j : Set G) :=
    fun z hz => by
      show φ z ∈ ClosedLowerCentralTerm G j
      unfold ClosedLowerCentralTerm; exact Subgroup.le_topologicalClosure _ (hL z hz)
  have := closure_minimal hsub ((closedLowerCentralSeries_isClosed j).preimage hφ)
  unfold ClosedLowerCentralTerm at hy
  rw [← Subgroup.topologicalClosure_coe] at this
  exact this hy

theorem mem_of_isClosed_of_generators_mem₃ {ι : Type} {x : ι → G} (hG : Gen x) (H : Subgroup G) (hH : IsClosed (H : Set G))
    (hx : ∀ i, x i ∈ H) (g : G) : g ∈ H := by
  have h1 : Subgroup.closure (Set.range x) ≤ H := by
    rw [Subgroup.closure_le]; rintro _ ⟨i, rfl⟩; exact hx i
  have h2 := Subgroup.topologicalClosure_minimal _ h1 hH
  rw [hG] at h2
  exact h2 (Subgroup.mem_top g)

theorem mul_inv_mem_of_agree_on_generators {ι : Type} {x : ι → G} (hG : Gen x) (N : Subgroup G) [hN : N.Normal]
    (hNc : IsClosed (N : Set G)) (α β : G →* G) (hα : Continuous α) (hβ : Continuous β)
    (hx : ∀ i, α (x i) * (β (x i))⁻¹ ∈ N) (g : G) : α g * (β g)⁻¹ ∈ N := by
  let H : Subgroup G :=
    { carrier := {g | α g * (β g)⁻¹ ∈ N}
      mul_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq, map_mul, mul_inv_rev] at *
        have := N.mul_mem ha (hN.conj_mem _ hb (β a))
        convert this using 1; group
      one_mem' := by simp
      inv_mem' := by
        intro a ha
        simp only [Set.mem_ofPred_eq, map_inv, inv_inv] at *
        have := hN.conj_mem _ (N.inv_mem ha) (β a)⁻¹
        convert this using 1; group }
  have hc : IsClosed (H : Set G) := hNc.preimage (by fun_prop)
  exact mem_of_isClosed_of_generators_mem₃ hG H hc hx g

theorem continuous_toMonoidHom_continuousMulEquiv (de : G ≃ₜ* G) : Continuous (de.toMulEquiv.toMonoidHom : G →* G) :=
  de.toHomeomorph.continuous

theorem continuous_mulAut_conj_toMonoidHom₃ (a : G) : Continuous ((MulAut.conj a).toMonoidHom : G →* G) := by
  show Continuous fun g : G => a * g * a⁻¹
  fun_prop

theorem congr_conj_base_conjugator_mod_lowerCentral_succ {ι : Type} {x : ι → G} {i0 : ι} (hG : Gen x) {j : ℕ} (hj : 1 ≤ j)
    {de : G ≃ₜ* G} {f : ι → G} (h : ConjugatorsAgreeModCentralTerm x i0 j de f) (g : G) :
    de g * (f i0 * g * (f i0)⁻¹)⁻¹ ∈ ClosedLowerCentralTerm G (j + 1) := by
  haveI := closedLowerCentralSeries_normal (G := G) (j + 1)
  refine mul_inv_mem_of_agree_on_generators hG (ClosedLowerCentralTerm G (j + 1)) (closedLowerCentralSeries_isClosed _) de.toMulEquiv.toMonoidHom
    (MulAut.conj (f i0)).toMonoidHom (continuous_toMonoidHom_continuousMulEquiv de) (continuous_mulAut_conj_toMonoidHom₃ _) (fun i => ?_) g
  show de (x i) * (f i0 * x i * (f i0)⁻¹)⁻¹ ∈ ClosedLowerCentralTerm G (j + 1)
  have ha : (f i0)⁻¹ * f i ∈ ClosedLowerCentralTerm G j := by
    have := (closedLowerCentralSeries_normal (G := G) j).conj_mem _ (h.2 i) (f i0)⁻¹
    convert this using 1; group
  have hc := mul_mul_inv_mul_inv_mem_closedLowerCentralSeries_succ hj ha (x i)
  have := (closedLowerCentralSeries_normal (G := G) (j + 1)).conj_mem _ hc (f i0)
  rw [h.1 i]
  convert this using 1; group

theorem apply_mul_inv_mem_lowerCentral_succ_of_conjugators {ι : Type} {x : ι → G} {i0 : ι} (hG : Gen x) {j : ℕ} (hj : 1 ≤ j)
    {de : G ≃ₜ* G} {f : ι → G} (h : ConjugatorsAgreeModCentralTerm x i0 j de f) {y : G} (hy : y ∈ ClosedLowerCentralTerm G j) :
    de y * y⁻¹ ∈ ClosedLowerCentralTerm G (j + 1) := by
  have h1 := congr_conj_base_conjugator_mod_lowerCentral_succ hG hj h y
  have h2 := mul_mul_inv_mul_inv_mem_closedLowerCentralSeries_succ hj hy (f i0)
  have h3 := (ClosedLowerCentralTerm G (j + 1)).inv_mem h2
  have := (ClosedLowerCentralTerm G (j + 1)).mul_mem h1 h3
  convert this using 1; group

theorem commute_of_mem_zpowersClosure [T2Space G] {ι : Type} {x : ι → G} {m : ι} {z : G} (hz : z ∈ ZpowersClosure x m) :
    x m * z = z * x m := by
  have hcl : IsClosed ((Subgroup.centralizer ({x m} : Set G) : Subgroup G) : Set G) := by
    exact Set.isClosed_centralizer ({x m} : Set G)
  have hle : Subgroup.zpowers (x m) ≤ Subgroup.centralizer ({x m} : Set G) := by
    rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_iff]
    intro h hh; rw [Set.mem_singleton_iff] at hh; rw [hh]
  have := Subgroup.topologicalClosure_minimal _ hle hcl hz
  rw [Subgroup.mem_centralizer_iff] at this
  exact this (x m) rfl

theorem inv_mul_mem_centralizer_of_conj_eq {a b y : G} (e : a * y * a⁻¹ = b * y * b⁻¹) :
    a⁻¹ * b ∈ Subgroup.centralizer ({y} : Set G) := by
  rw [Subgroup.mem_centralizer_iff]
  intro h hh; rw [Set.mem_singleton_iff] at hh; subst hh
  calc h * (a⁻¹ * b) = a⁻¹ * (a * h * a⁻¹) * b := by group
    _ = a⁻¹ * (b * h * b⁻¹) * b := by rw [e]
    _ = a⁻¹ * b * h := by group


theorem conjugatorFamily_unique {ι : Type} {x : ι → G} {i0 : ι} [T2Space G] (hCe : Ce x) (hAb : AbelianizationIndependence x)
    (hne : ∃ i, i ≠ i0) {j : ℕ} (hj : 2 ≤ j) {de : G ≃ₜ* G} {f f' : ι → G}
    (h : ConjugatorsAgreeModCentralTerm x i0 j de f) (h' : ConjugatorsAgreeModCentralTerm x i0 j de f') : f = f' := by
  have hz : ∀ m, (f m)⁻¹ * f' m ∈ ZpowersClosure x m := fun m =>
    hCe m (inv_mul_mem_centralizer_of_conj_eq ((h.1 m).symm.trans (h'.1 m)))
  have h2 : ∀ m, f m * (f i0)⁻¹ ∈ ClosedLowerCentralTerm G 2 := fun m => closedLowerCentralSeries_antitone hj (h.2 m)
  have h2' : ∀ m, f' m * (f' i0)⁻¹ ∈ ClosedLowerCentralTerm G 2 := fun m => closedLowerCentralSeries_antitone hj (h'.2 m)
  have hzz : ∀ m, ((f m)⁻¹ * f' m) * ((f i0)⁻¹ * f' i0)⁻¹ ∈ ClosedLowerCentralTerm G 2 := by
    intro m
    have := (closedLowerCentralSeries_normal (G := G) 2).conj_mem _
      ((ClosedLowerCentralTerm G 2).mul_mem ((ClosedLowerCentralTerm G 2).inv_mem (h2 m)) (h2' m)) (f i0)⁻¹
    convert this using 1; group
  have hm : ∀ m, m ≠ i0 → (f m)⁻¹ * f' m = 1 := fun m hm =>
    hAb m i0 hm _ (hz m) _ ((ZpowersClosure x i0).inv_mem (hz i0)) (hzz m)
  obtain ⟨i1, hi1⟩ := hne
  have h0 : (f i0)⁻¹ * f' i0 = 1 := by
    have := hzz i1
    rw [hm i1 hi1, one_mul] at this
    have := (ClosedLowerCentralTerm G 2).inv_mem this
    rw [inv_inv] at this
    exact hAb i0 i1 (Ne.symm hi1) _ (hz i0) 1 (ZpowersClosure x i1).one_mem (by rw [mul_one]; exact this)
  funext m
  have hz1 : (f m)⁻¹ * f' m = 1 := by
    by_cases hm' : m = i0
    · rw [hm']; exact h0
    · exact hm m hm'
  exact inv_mul_eq_one.mp hz1

theorem existsConjugatorAtDepth_of_inner {ι : Type} {x : ι → G} {i0 : ι} {j : ℕ} {de : G ≃ₜ* G} {g : G}
    (hg : ∀ y, de y = g * y * g⁻¹) : ExistsConjugatorAtDepth x i0 j de :=
  ⟨fun _ => g, fun i => hg (x i), fun i => by rw [mul_inv_cancel]; exact (ClosedLowerCentralTerm G j).one_mem⟩

theorem conjugatorFamily_trans {ι : Type} {x : ι → G} {i0 : ι} {j : ℕ} {de de' : G ≃ₜ* G} {f f' : ι → G}
    (h : ConjugatorsAgreeModCentralTerm x i0 j de f) (h' : ConjugatorsAgreeModCentralTerm x i0 j de' f') :
    ConjugatorsAgreeModCentralTerm x i0 j (de'.trans de) (fun i => de (f' i) * f i) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · show de (de' (x i)) = _
    rw [h'.1 i, map_mul, map_mul, map_inv, h.1 i]; group
  · have ha := map_mem_closedLowerCentralSeries de.toMulEquiv.toMonoidHom (continuous_toMonoidHom_continuousMulEquiv de) j (h'.2 i)
    have hb := (closedLowerCentralSeries_normal (G := G) j).conj_mem _ (h.2 i) (de (f' i0))
    have := (ClosedLowerCentralTerm G j).mul_mem ha hb
    show de (f' i) * f i * (de (f' i0) * f i0)⁻¹ ∈ ClosedLowerCentralTerm G j
    convert this using 1
    show _ = de (f' i * (f' i0)⁻¹) * (de (f' i0) * (f i * (f i0)⁻¹) * (de (f' i0))⁻¹)
    rw [map_mul, map_inv]; group

theorem conjugatorFamily_symm {ι : Type} {x : ι → G} {i0 : ι} {j : ℕ} {de : G ≃ₜ* G} {f : ι → G}
    (h : ConjugatorsAgreeModCentralTerm x i0 j de f) : ConjugatorsAgreeModCentralTerm x i0 j de.symm (fun i => de.symm (f i)⁻¹) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · apply de.injective
    rw [ContinuousMulEquiv.apply_symm_apply, map_mul, map_mul, map_inv,
      ContinuousMulEquiv.apply_symm_apply, h.1 i]; group
  · have ha : ((f i0)⁻¹ * (f i * (f i0)⁻¹) * f i0)⁻¹ ∈ ClosedLowerCentralTerm G j := by
      have := (closedLowerCentralSeries_normal (G := G) j).conj_mem _ (h.2 i) (f i0)⁻¹
      rw [inv_inv] at this; exact (ClosedLowerCentralTerm G j).inv_mem this
    have := map_mem_closedLowerCentralSeries de.symm.toMulEquiv.toMonoidHom (continuous_toMonoidHom_continuousMulEquiv de.symm) j ha
    convert this using 1
    show _ = de.symm (((f i0)⁻¹ * (f i * (f i0)⁻¹) * f i0)⁻¹)
    rw [← map_inv, ← map_mul]; congr 1; group

theorem conjugatorClass_mul_mem_lowerCentral_succ {ι : Type} {x : ι → G} {i0 : ι} (hG : Gen x) {j : ℕ} (hj : 1 ≤ j)
    {de de' : G ≃ₜ* G} {f f' : ι → G} (h : ConjugatorsAgreeModCentralTerm x i0 j de f) (h' : ConjugatorsAgreeModCentralTerm x i0 j de' f') (i : ι) :
    ((f' i * (f' i0)⁻¹) * (f i * (f i0)⁻¹))⁻¹ *
      (de (f' i) * f i * (de (f' i0) * f i0)⁻¹) ∈ ClosedLowerCentralTerm G (j + 1) := by
  have hu := apply_mul_inv_mem_lowerCentral_succ_of_conjugators hG hj h (h'.2 i)
  have hv := (ClosedLowerCentralTerm G (j + 1)).inv_mem (mul_mul_inv_mul_inv_mem_closedLowerCentralSeries_succ hj (h.2 i) (de (f' i0)))
  have hw := (closedLowerCentralSeries_normal (G := G) (j + 1)).conj_mem _
    ((ClosedLowerCentralTerm G (j + 1)).mul_mem ((closedLowerCentralSeries_normal (G := G) (j + 1)).conj_mem _ hu
      (f' i * (f' i0)⁻¹)⁻¹) hv) (f i * (f i0)⁻¹)⁻¹
  have e1 : de (f' i) = de (f' i * (f' i0)⁻¹) * de (f' i0) := by
    rw [← map_mul, inv_mul_cancel_right]
  rw [e1]
  convert hw using 1
  group

theorem existsConjugatorAtDepth_two_iff {ι : Type} {x : ι → G} {i0 : ι} [T2Space G] (hCe : Ce x) {de : G ≃ₜ* G}
    {f : ι → G} (h : ConjugatorsAgreeModCentralTerm x i0 1 de f) :
    ExistsConjugatorAtDepth x i0 2 de ↔ ∃ w : G, ∀ m, ∃ y ∈ ClosedLowerCentralTerm G 2, ∃ z ∈ ZpowersClosure x m, f m = w * y * z := by
  constructor
  · rintro ⟨f', h'⟩
    refine ⟨f' i0, fun m => ⟨(f' i0)⁻¹ * f' m, ?_, ((f m)⁻¹ * f' m)⁻¹,
      (ZpowersClosure x m).inv_mem (hCe m (inv_mul_mem_centralizer_of_conj_eq ((h.1 m).symm.trans (h'.1 m)))), by group⟩⟩
    have := (closedLowerCentralSeries_normal (G := G) 2).conj_mem _ (h'.2 m) (f' i0)⁻¹
    convert this using 1; group
  · rintro ⟨w, hw⟩
    choose y hy z hz hf using hw
    refine ⟨fun m => w * y m, fun m => ?_, fun m => ?_⟩
    · rw [h.1 m, hf m]
      have hc := commute_of_mem_zpowersClosure (hz m)
      calc w * y m * z m * x m * (w * y m * z m)⁻¹
          = w * y m * (z m * x m) * (z m)⁻¹ * (w * y m)⁻¹ := by group
        _ = w * y m * (x m * z m) * (z m)⁻¹ * (w * y m)⁻¹ := by rw [hc]
        _ = w * y m * x m * (w * y m)⁻¹ := by group
    · have := (closedLowerCentralSeries_normal (G := G) 2).conj_mem _
        ((ClosedLowerCentralTerm G 2).mul_mem (hy m) ((ClosedLowerCentralTerm G 2).inv_mem (hy i0))) w
      convert this using 1; group

end Help

theorem conjugatorClassMultiplicative_holds : ConjugatorClassMultiplicative := by
  intro G _ _ _ _ ι x i0 hG hCe hAb hne
  refine ⟨fun j hj de f f' h h' => conjugatorFamily_unique hCe hAb hne hj h h',
    fun j _ de g hg => existsConjugatorAtDepth_of_inner hg,
    fun j _ de de' ⟨f, h⟩ ⟨f', h'⟩ => ⟨_, conjugatorFamily_trans h h'⟩,
    fun j _ de ⟨f, h⟩ => ⟨_, conjugatorFamily_symm h⟩,
    fun j hj de de' f f' h h' => ⟨conjugatorFamily_trans h h', fun i => conjugatorClass_mul_mem_lowerCentral_succ hG (by omega) h h' i⟩,
    fun j hj de f h => ⟨fun ⟨f', h'⟩ => ?_, fun hf => ⟨f, h.1, hf⟩⟩,
    fun de f h => existsConjugatorAtDepth_two_iff hCe h⟩
  have := conjugatorFamily_unique hCe hAb hne hj h ⟨h'.1, fun i => closedLowerCentralSeries_antitone (by omega) (h'.2 i)⟩
  subst this; exact h'.2

theorem filtrationIntersectionInner_holds : FiltrationIntersectionInner := by
  intro G _ _ _ _ ι x i0 hG hCe hAb hSep hne de hO
  obtain ⟨f, hf⟩ := hO 2 le_rfl
  have hall : ∀ i j, f i * (f i0)⁻¹ ∈ ClosedLowerCentralTerm G j := by
    intro i j
    rcases Nat.lt_or_ge j 2 with hj | hj
    · exact closedLowerCentralSeries_antitone (show j ≤ 1 by omega) (mem_closedLowerCentralSeries_one _)
    · obtain ⟨f', hf'⟩ := hO j hj
      have := conjugatorFamily_unique hCe hAb hne le_rfl hf ⟨hf'.1, fun i => closedLowerCentralSeries_antitone hj (hf'.2 i)⟩
      subst this; exact hf'.2 i
  have hfe : ∀ i, f i = f i0 := fun i => mul_inv_eq_one.mp (hSep _ (hall i))
  refine ⟨f i0, fun y => ?_⟩
  have hcl : IsClosed ((⊥ : Subgroup G) : Set G) := by
    rw [Subgroup.coe_bot]; exact isClosed_singleton
  have := mul_inv_mem_of_agree_on_generators hG (⊥ : Subgroup G) hcl de.toMulEquiv.toMonoidHom
    (MulAut.conj (f i0)).toMonoidHom (continuous_toMonoidHom_continuousMulEquiv de) (continuous_mulAut_conj_toMonoidHom₃ _) (fun i => by
      show de (x i) * (f i0 * x i * (f i0)⁻¹)⁻¹ ∈ (⊥ : Subgroup G)
      rw [hf.1 i, hfe i, mul_inv_cancel]; exact Subgroup.one_mem _) y
  rw [Subgroup.mem_bot, mul_inv_eq_one] at this
  exact this

theorem apply_mul_inv_mem_lowerCentral_succ_of_base_eq_one : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (ι : Type)
    (x : ι → G) (i0 : ι), Gen x →
    ∀ j, 1 ≤ j → ∀ (de : G ≃ₜ* G) (f : ι → G), ConjugatorsAgreeModCentralTerm x i0 j de f → f i0 = 1 →
      ∀ y : G, de y * y⁻¹ ∈ ClosedLowerCentralTerm G (j + 1) := by
  intro G _ _ _ ι x i0 hG j hj de f h h1 y
  have := congr_conj_base_conjugator_mod_lowerCentral_succ hG hj h y
  rw [h1] at this; simpa using this

end NrLE
end G
end PadicSections
