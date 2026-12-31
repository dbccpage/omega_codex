import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli
open Complex Set Filter
open scoped Topology

namespace MittagLefflerForms

private lemma planeResidue_sub {f g : ℂ → ℂ} {c : ℂ} (hf : MeromorphicAt f c) (hg : MeromorphicAt g c) :
    planeResidue (fun z => f z - g z) c = planeResidue f c - planeResidue g c := by
  have e : (fun z => f z - g z) = fun z => f z + (-1) * g z := by funext z; ring
  rw [e, planeResidue_add hf (analyticAt_const.meromorphicAt.fun_mul hg), planeResidue_const_mul hg]
  ring

private lemma order_nonneg_of_planeResidue_eq_zero {h : ℂ → ℂ} {c : ℂ} (hm : MeromorphicAt h c) {N : ℕ}
    (hN : (((-N : ℤ)) : WithTop ℤ) ≤ meromorphicOrderAt h c)
    (hr : ∀ k < N, planeResidue (fun z => (z - c) ^ k * h z) c = 0) : 0 ≤ meromorphicOrderAt h c := by
  by_contra hneg
  rw [not_le] at hneg
  obtain ⟨j, hj⟩ : ∃ j : ℤ, meromorphicOrderAt h c = j := by
    cases e : meromorphicOrderAt h c with
    | top => rw [e] at hneg; exact absurd hneg (not_lt.mpr le_top)
    | coe j => exact ⟨j, rfl⟩
  rw [hj] at hN hneg
  have h1 : -(N : ℤ) ≤ j := by exact_mod_cast hN
  have h2 : j < 0 := by exact_mod_cast hneg
  have hkN : (-j - 1).toNat < N := by omega
  have hmk : MeromorphicAt (fun z => (z - c) ^ (-j - 1).toNat) c :=
    ((analyticAt_id.sub analyticAt_const).pow _).meromorphicAt
  refine planeResidue_ne_zero_of_simple_pole (hmk.fun_mul hm) ?_ (hr _ hkN)
  rw [fun_meromorphicOrderAt_mul hmk hm, fun_meromorphicOrderAt_pow_id_sub_const, hj]
  norm_cast
  omega

private lemma exists_order_bound {S : Surf} (T : Finset S.C) (m : S.C → ℂ → ℂ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ P ∈ T, (((-N : ℤ)) : WithTop ℤ) ≤ meromorphicOrderAt (m P) (S.pt P) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, le_rfl, by simp⟩
  | insert P T _ ih =>
    obtain ⟨N, hN1, hN⟩ := ih
    obtain ⟨j, hj⟩ : ∃ j : ℕ, (((-j : ℤ)) : WithTop ℤ) ≤ meromorphicOrderAt (m P) (S.pt P) := by
      cases e : meromorphicOrderAt (m P) (S.pt P) with
      | top => exact ⟨0, le_top⟩
      | coe z => exact ⟨z.natAbs, by exact_mod_cast (by omega : -(z.natAbs : ℤ) ≤ z)⟩
    refine ⟨max N j, le_max_of_le_left hN1, fun Q hQ => ?_⟩
    rcases Finset.mem_insert.mp hQ with rfl | hQ
    · exact le_trans (by exact_mod_cast (by omega : -((max N j : ℕ) : ℤ) ≤ -(j : ℤ))) hj
    · exact le_trans (by exact_mod_cast (by omega : -((max N j : ℕ) : ℤ) ≤ -(N : ℤ))) (hN Q hQ)

open Classical in
private lemma sum_single_apply {X : Type} (T : Finset X) (N : ℕ) (P : X) :
    (∑ Q ∈ T, Finsupp.single Q (N : ℤ)) P = if P ∈ T then (N : ℤ) else 0 := by
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

private lemma degree_sum_single {X : Type} (T : Finset X) (N : ℕ) :
    (∑ Q ∈ T, Finsupp.single Q (N : ℤ)).degree = T.card * N := by
  simp [map_sum, Finsupp.degree_single]

private lemma merAt_mul {S : Surf} (Φ : S.MeromorphicFunctionField₃) {a : S.C → ℂ} (ha : S.IsMeromorphicTensor 1 a) (f : Φ.F) (P : S.C) :
    MeromorphicAt (S.rd 1 0 (fun Q => Φ.r f Q * a Q) P) (S.pt P) :=
  ((Φ.nice f).1 P).fun_mul (ha P)

variable [UptoEnoughFunctions]

private def coeff {S : Surf} (Φ : S.MeromorphicFunctionField₃) {a : S.C → ℂ} (ha : S.IsMeromorphicTensor 1 a) (T : Finset S.C) (N : ℕ) :
    Φ.F →ₗ[ℂ] (T × Fin N → ℂ) where
  toFun f i := planeResidue (fun z => (z - S.pt i.1) ^ (i.2 : ℕ) * S.rd 1 0 (fun Q => Φ.r f Q * a Q) i.1 z)
    (S.pt i.1)
  map_add' f g := by
    funext i
    have hm : ∀ f', MeromorphicAt
        (fun z => (z - S.pt i.1) ^ (i.2 : ℕ) * S.rd 1 0 (fun Q => Φ.r f' Q * a Q) i.1 z) (S.pt i.1) :=
      fun f' => ((analyticAt_id.sub analyticAt_const).pow _).meromorphicAt.fun_mul
        (merAt_mul Φ ha f' i.1)
    simp only [Pi.add_apply]
    rw [← planeResidue_add (hm f) (hm g)]
    apply planeResidue_congr
    have e : ∀ᶠ Q in 𝓝[≠] (i.1 : S.C), Φ.r (f + g) Q = (Φ.r f + Φ.r g) Q :=
      S.nhdsNE_le_cofinite _ (Φ.add f g)
    have e' := S.chartCoeff_congr_punctured (p := 1) (q := 0)
      (e.mono fun Q hQ => show Φ.r (f + g) Q * a Q = Φ.r f Q * a Q + Φ.r g Q * a Q by
        rw [hQ, Pi.add_apply, add_mul])
    filter_upwards [e'] with z hz
    rw [hz]
    simp only [Surf.rd, Surf.pull]
    ring
  map_smul' t f := by
    funext i
    have hm : MeromorphicAt
        (fun z => (z - S.pt i.1) ^ (i.2 : ℕ) * S.rd 1 0 (fun Q => Φ.r f Q * a Q) i.1 z) (S.pt i.1) :=
      ((analyticAt_id.sub analyticAt_const).pow _).meromorphicAt.fun_mul (merAt_mul Φ ha f i.1)
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← planeResidue_const_mul hm]
    apply planeResidue_congr
    have e : ∀ᶠ Q in 𝓝[≠] (i.1 : S.C), Φ.r (t • f) Q = t * Φ.r f Q :=
      S.nhdsNE_le_cofinite _ (Φ.r_smul t f)
    have e' := S.chartCoeff_congr_punctured (p := 1) (q := 0)
      (e.mono fun Q hQ => show Φ.r (t • f) Q * a Q = t * (Φ.r f Q * a Q) by rw [hQ, mul_assoc])
    filter_upwards [e'] with z hz
    rw [hz]
    simp only [Surf.rd, Surf.pull]
    ring

private theorem mittagLefflerForm {S : Surf} {g : ℕ} {a : S.C → ℂ} (h : S.SurfaceRiemannRoch g) {K : S.C →₀ ℤ}
    (ha : S.IsDiv 1 a K) : S.MLForm := by
  classical
  intro T m hm hres
  rcases T.eq_empty_or_nonempty with rfl | ⟨P₀, hP₀⟩
  · exact ⟨fun _ => 0, ⟨fun _ => Surf.IsMeromorphicTensorAt.zero, fun _ _ => Surf.HolAt.zero⟩,
      fun _ hP => absurd hP (Finset.notMem_empty _), fun _ _ => Surf.HolAt.zero⟩
  have : Nonempty S.C := ⟨P₀⟩
  obtain ⟨Φ⟩ := S.exists_functionField₂
  have hV : Φ.V.PlacesRiemannRoch g K := h Φ a K ha
  obtain ⟨N, hN1, hNm⟩ := exists_order_bound T m
  obtain ⟨D, hDP, hDdeg⟩ : ∃ D : S.C →₀ ℤ, (∀ P, D P = if P ∈ T then (N : ℤ) else 0) ∧
      D.degree = T.card * N := ⟨_, sum_single_apply T N, degree_sum_single T N⟩
  have hmem : ∀ (E : S.C →₀ ℤ) (f : Φ.F), f ∈ Φ.V.L (K + E) ↔
      ∀ P, ((-E P : ℤ) : WithTop ℤ) ≤ S.ord 1 (fun Q => Φ.r f Q * a Q) P :=
    fun E f => Φ.mem_L_iff ha EventuallyEq.rfl
  have hpow : ∀ (c : ℂ) (k : ℕ), MeromorphicAt (fun z => (z - c) ^ k) c :=
    fun c k => ((analyticAt_id.sub analyticAt_const).pow k).meromorphicAt
  have : FiniteDimensional ℂ (Φ.V.L (K + D)) := Φ.V.finite_L _
  have : FiniteDimensional ℂ (Φ.V.L K) := Φ.V.finite_L _
  let Ψ := (coeff Φ ha.1 T N).domRestrict (Φ.V.L (K + D))
  let i₀ : Fin N := ⟨0, hN1⟩
  let φ : (T × Fin N → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun v => ∑ P : T, v (P, i₀)
      map_add' := fun v w => by simp [Finset.sum_add_distrib]
      map_smul' := fun t v => by simp [Finset.mul_sum] }
  have hcard : (0 : ℤ) < T.card * N :=
    Int.mul_pos (by exact_mod_cast Finset.card_pos.mpr ⟨P₀, hP₀⟩) (by exact_mod_cast hN1)
  have hdeg : (K + D).degree = K.degree + T.card * N := by rw [map_add, hDdeg]
  have hK : K.degree = 2 * (g : ℤ) - 2 := hV.1
  have hlt : 2 * (g : ℤ) - 2 < (K + D).degree := by rw [hdeg, hK]; linarith
  have hdimL : (Module.finrank ℂ (Φ.V.L (K + D)) : ℤ) = T.card * N + g - 1 := by
    have hl : (Φ.V.l (K + D) : ℤ) = (K + D).degree + 1 - g := Places.PlacesRiemannRoch.large Φ.V hV hlt
    have e : Φ.V.l (K + D) = Module.finrank ℂ (Φ.V.L (K + D)) := rfl
    rw [← e, hl, hdeg, hK]
    ring
  have hker : Module.finrank ℂ (LinearMap.ker Ψ) ≤ g := by
    rw [← Submodule.finrank_map_subtype_eq (Φ.V.L (K + D)) (LinearMap.ker Ψ), ← hV.l_canonical]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨⟨f, hfL⟩, hf, rfl⟩
    have hc : ∀ i, coeff Φ ha.1 T N f i = 0 := fun i => congrFun (LinearMap.mem_ker.mp hf) i
    have hL := (hmem 0 f).mpr fun P => ?_
    · simpa using hL
    by_cases hP : P ∈ T
    · have hb := (hmem D f).mp hfL P
      simp only [hDP, hP, ↓reduceIte] at hb
      have h0 : (0 : WithTop ℤ) ≤ S.ord 1 (fun Q => Φ.r f Q * a Q) P :=
        order_nonneg_of_planeResidue_eq_zero (merAt_mul Φ ha.1 f P) hb (fun k hk => hc (⟨P, hP⟩, ⟨k, hk⟩))
      simpa using h0
    · simpa [hDP, hP] using (hmem D f).mp hfL P
  have hrange : LinearMap.range Ψ ≤ LinearMap.ker φ := by
    rintro _ ⟨⟨f, hfL⟩, rfl⟩
    rw [LinearMap.mem_ker]
    have hsum := S.sum_res (a := fun Q => Φ.r f Q * a Q) (fun P => merAt_mul Φ ha.1 f P) T
      (fun P hP => by simpa [hDP, hP] using (hmem D f).mp hfL P)
    rw [← Finset.sum_coe_sort T] at hsum
    refine Eq.trans ?_ hsum
    refine Finset.sum_congr rfl fun P _ => ?_
    show planeResidue (fun z => (z - S.pt P) ^ (0 : ℕ) * _) _ = planeResidue _ _
    simp only [pow_zero, one_mul]
    rfl
  have hφ : LinearMap.range φ = ⊤ := by
    apply Module.Dual.range_eq_top_of_ne_zero
    intro h0
    have := LinearMap.congr_fun h0 (fun i => if i = (⟨P₀, hP₀⟩, i₀) then 1 else 0)
    simp [φ] at this
  have hkerφ : Module.finrank ℂ (LinearMap.ker φ) + 1 = T.card * N := by
    have := LinearMap.finrank_range_add_finrank_ker φ
    rw [hφ, finrank_top, Module.finrank_self, Module.finrank_pi, Fintype.card_prod,
      Fintype.card_coe, Fintype.card_fin] at this
    omega
  have hrn := LinearMap.finrank_range_add_finrank_ker Ψ
  have heq : LinearMap.range Ψ = LinearMap.ker φ := by
    refine Submodule.eq_of_le_of_finrank_le hrange ?_
    have h1 : (Module.finrank ℂ (LinearMap.ker φ) : ℤ) + 1 = T.card * N := by exact_mod_cast hkerφ
    have h2 : (Module.finrank ℂ (LinearMap.range Ψ) : ℤ) + Module.finrank ℂ (LinearMap.ker Ψ) =
        Module.finrank ℂ (Φ.V.L (K + D)) := by exact_mod_cast hrn
    have h3 : (Module.finrank ℂ (LinearMap.ker Ψ) : ℤ) ≤ g := by exact_mod_cast hker
    have h4 : (Module.finrank ℂ (LinearMap.ker φ) : ℤ) ≤ Module.finrank ℂ (LinearMap.range Ψ) := by
      linarith
    exact_mod_cast h4
  let v : T × Fin N → ℂ := fun i => planeResidue (fun z => (z - S.pt i.1) ^ (i.2 : ℕ) * m i.1 z) (S.pt i.1)
  have hv : v ∈ LinearMap.ker φ := by
    rw [LinearMap.mem_ker]
    show ∑ P : T, planeResidue (fun z => (z - S.pt P) ^ (0 : ℕ) * m P z) (S.pt P) = 0
    simp only [pow_zero, one_mul]
    exact (Finset.sum_coe_sort T (fun P => planeResidue (m P) (S.pt P))).trans hres
  rw [← heq] at hv
  obtain ⟨⟨f, hfL⟩, hf⟩ := hv
  have hc : ∀ i, coeff Φ ha.1 T N f i = v i := fun i => congrFun hf i
  obtain ⟨b, hbn, hbe, -⟩ := Surf.IsMeromorphicTensor.exists_nice (S := S) (p := 1)
    (a := fun Q => Φ.r f Q * a Q) (fun P => merAt_mul Φ ha.1 f P)
  refine ⟨b, hbn, fun P hP => ?_, fun P hP => ?_⟩
  · have e1 : S.rd 1 0 b P =ᶠ[𝓝[≠] S.pt P] S.rd 1 0 (fun Q => Φ.r f Q * a Q) P :=
      S.chartCoeff_congr_punctured (S.nhdsNE_le_cofinite P hbe)
    rw [meromorphicOrderAt_congr (e1.sub (EventuallyEq.refl _ (m P)))]
    have hw := merAt_mul Φ ha.1 f P
    refine order_nonneg_of_planeResidue_eq_zero (hw.sub (hm P hP)) (N := N) ?_ fun k hk => ?_
    · have h1 := (hmem D f).mp hfL P
      simp only [hDP, hP, ↓reduceIte] at h1
      have h2 : ((-N : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (-m P) (S.pt P) := by
        rw [← meromorphicOrderAt_neg]; exact hNm P hP
      rw [sub_eq_add_neg]
      exact le_trans (le_min h1 h2) (meromorphicOrderAt_add hw (hm P hP).neg)
    · have e : (fun z => (z - S.pt P) ^ k * (S.rd 1 0 (fun Q => Φ.r f Q * a Q) P - m P) z) =
          fun z => (z - S.pt P) ^ k * S.rd 1 0 (fun Q => Φ.r f Q * a Q) P z -
            (z - S.pt P) ^ k * m P z := by
        funext z; simp [mul_sub]
      rw [e, planeResidue_sub ((hpow _ k).fun_mul hw) ((hpow _ k).fun_mul (hm P hP))]
      exact sub_eq_zero.mpr (hc (⟨P, hP⟩, ⟨k, hk⟩))
  · apply hbn.2 P
    rw [Surf.ord_congr (S.nhdsNE_le_cofinite P hbe)]
    simpa [hDP, hP] using (hmem D f).mp hfL P

end MittagLefflerForms

theorem mittagLefflerFormLemmas_holds : MittagLefflerFormLemmasOf :=
  ⟨@fun _ _ _ h _ ha => MittagLefflerForms.mittagLefflerForm h ha⟩

end AbcNumberFields.Torelli
