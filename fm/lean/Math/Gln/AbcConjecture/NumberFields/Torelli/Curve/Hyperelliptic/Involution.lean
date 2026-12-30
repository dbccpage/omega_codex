import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli
open Complex Set Filter
open scoped InnerProductSpace Topology

namespace SymmetricCurveInvolution

variable [UptoSym]
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {Λ : AddSubgroup W} [DiscreteTopology Λ]

private lemma eventually_eq_of_two_mem (c : Curve Λ) (hv : ∀ P, c.vel P ≠ 0) {e : W} {P : c.C}
    (hP : e - (2 : ℕ) • c.x P ∈ Λ) :
    ∀ᶠ u in 𝓝 (c.pt P), e - (2 : ℕ) • c.x (c.loc P u) ∈ Λ → u = c.pt P := by
  have h0 : ∀ᶠ y in 𝓝 (0 : W), y ∈ Λ → y = 0 := by
    have hd := (discreteTopology_subtype_iff.mp ‹DiscreteTopology Λ›) 0 Λ.zero_mem
    rw [inf_principal_eq_bot] at hd
    filter_upwards [eventually_nhdsWithin_iff.mp hd] with y hy hyΛ
    by_contra hne
    exact hy hne hyΛ
  have hg : Tendsto (fun u => (2 : ℕ) • (c.lf P u - c.x P)) (𝓝 (c.pt P)) (𝓝 0) := by
    have hc : ContinuousAt (fun u => (2 : ℕ) • (c.lf P u - c.x P)) (c.pt P) :=
      ((c.an P).continuousAt.sub continuousAt_const).const_smul (2 : ℕ)
    simpa [Curve.x] using hc.tendsto
  rcases ((c.an P).sub (analyticAt_const (v := c.x P))).eventually_eq_zero_or_eventually_ne_zero
    with hz | hz
  · exfalso
    apply hv P
    have hz' : (fun u => c.lf P u - c.x P) =ᶠ[𝓝 (c.pt P)] fun _ => (0 : W) := hz
    have hd := hz'.deriv_eq
    simpa [Curve.vel, deriv_sub_const] using hd
  filter_upwards [hg.eventually h0, c.curve_localLift_near P, eventually_nhdsWithin_iff.mp hz] with u h1 h2 h3 hu
  by_contra hne
  apply h3 hne
  have hm : (2 : ℕ) • (c.lf P u - c.x P) ∈ Λ := by
    have e1 : (2 : ℕ) • (c.lf P u - c.x P) = (2 : ℕ) • (c.lf P u - c.x (c.loc P u)) +
        ((e - (2 : ℕ) • c.x P) - (e - (2 : ℕ) • c.x (c.loc P u))) := by
      simp only [smul_sub]; abel
    rw [e1]
    exact Λ.add_mem (Λ.nsmul_mem h2.1 2) (Λ.sub_mem hP hu)
  have h4 := h1 hm
  rw [two_nsmul] at h4
  have h5 : (2 : ℂ) • (c.lf P u - c.x P) = 0 := by rw [two_smul]; exact h4
  simpa using (smul_eq_zero.mp h5).resolve_left two_ne_zero

private lemma emb_invol {c : Curve Λ} {e : W} (h : c.Emb) (he : (e - ·) '' c.image ⊆ c.image) :
    ∃ σ, c.Invol e σ := by
  set c' := c.push Λ (-ContinuousLinearMap.id ℂ W) (fun _ hl => Λ.neg_mem hl) e
  have hx : ∀ P, c'.x P = e - c.x P := fun P => by
    simp [c', Curve.x]; abel
  have hvel : ∀ P, c'.vel P = -c.vel P := fun P => by
    rw [Curve.curve_velocity_push]; simp
  have h' : c'.Emb := by
    refine ⟨fun P Q hPQ => h.1 P Q ?_, fun P => by rw [hvel]; exact neg_ne_zero.mpr (h.2 P)⟩
    have hn := Λ.neg_mem hPQ
    rw [hx, hx] at hn
    convert hn using 1; abel
  have himg : c.image = c'.image := by
    ext y
    constructor
    · intro hy
      obtain ⟨P, hP⟩ := he ⟨y, hy, rfl⟩
      have hP' : e - y - c.x P ∈ Λ := hP
      refine ⟨P, ?_⟩
      rw [hx]
      convert Λ.neg_mem hP' using 1; abel
    · rintro ⟨P, hP⟩
      have hm : e - y ∈ c.image := ⟨P, by rw [hx] at hP; convert Λ.neg_mem hP using 1; abel⟩
      simpa using he ⟨e - y, hm, rfl⟩
  obtain ⟨σ, hiso, hsum, hform, -⟩ := Curve.Emb.iso h h' himg
  have hs : ∀ P, c.x P + c.x (σ P) - e ∈ Λ := fun P => by
    have hn := Λ.neg_mem (hsum P)
    rw [hx] at hn
    convert hn using 1; abel
  have hinv : ∀ P, σ (σ P) = P := fun P =>
    h.1 _ _ (by convert Λ.sub_mem (hs (σ P)) (hs P) using 1; abel)
  have hodd : ∀ w, c.back c.toSurf σ 1 0 (c.form w) = -c.form w := by
    intro w
    have e1 : c.form w = c'.form (-w) := by
      funext P; simp [Curve.form, hvel]
    have e2 : c.form (-w) = -c.form w := by
      funext P; simp [Curve.form]
    calc c.back c.toSurf σ 1 0 (c.form w) = c.back c'.toSurf σ 1 0 (c'.form (-w)) := by
          rw [← e1]
      _ = c.form (-w) := hform (-w)
      _ = -c.form w := e2
  have hfix : ∀ Q, σ Q = Q → e - (2 : ℕ) • c.x Q ∈ Λ := fun Q hQ => by
    have hn := Λ.neg_mem (hs Q)
    rw [hQ] at hn
    convert hn using 1; rw [two_nsmul]; abel
  refine ⟨σ, hiso, hs, hinv, hodd, ?_⟩
  have hloc : ∀ P, ∃ f : ℂ → ℂ, AnalyticAt ℂ f (c.pt P) ∧
      ∀ᶠ u in 𝓝 (c.pt P), c.loc P u ∈ {P | σ P = P} ↔ f u = 0 := by
    intro P
    by_cases hP : σ P = P
    · refine ⟨fun u => u - c.pt P, analyticAt_id.sub analyticAt_const, ?_⟩
      filter_upwards [eventually_eq_of_two_mem c h.2 (hfix P hP)] with u hu
      constructor
      · intro hq
        exact sub_eq_zero.mpr (hu (hfix _ hq))
      · intro h0
        rw [sub_eq_zero.mp h0]
        show σ (c.loc P (c.pt P)) = c.loc P (c.pt P)
        rw [Surf.loc_pt]; exact hP
    · refine ⟨fun _ => 1, analyticAt_const, ?_⟩
      have ho : ∀ᶠ Q in 𝓝 P, σ Q ≠ Q := (isOpen_ne_fun σ.continuous continuous_id).mem_nhds hP
      rw [← Surf.map_loc_nhds] at ho
      filter_upwards [ho] with u hu
      simp only [one_ne_zero, iff_false]
      exact hu
  rcases Surf.finite_or_univ (S := c.toSurf) (T := {P | σ P = P}) hloc with hT | hT
  · exact hT
  · exfalso
    obtain ⟨P⟩ := (inferInstance : Nonempty c.C)
    have hid : ∀ Q, σ Q = Q := fun Q => by
      have hQ : Q ∈ {P | σ P = P} := by rw [hT]; exact mem_univ Q
      exact hQ
    have hb := congrFun (hodd (c.vel P)) P
    have hcomp : (σ ∘ c.loc P) = c.loc P := funext fun z => hid _
    simp only [Surf.back, hcomp, Surf.pull, Surf.loc_pt, Surf.jac_loc_pt, Curve.form] at hb
    simp only [zpow_one, mul_one, zpow_zero, Pi.neg_apply] at hb
    rw [Curve.form, self_eq_neg] at hb
    exact h.2 P (inner_self_eq_zero.mp hb)

private lemma invol_pencil {c : Curve Λ} {e : W} {K : Submodule ℂ W} {σ : c.C ≃ₜ c.C}
    (h : c.Invol e σ) (hc : c.Theory K) {R : c.C} (hR : σ R ≠ R) :
    ∃ X, c.Nice 0 X ∧ (∀ P, P ≠ R → P ≠ σ R →
      c.IsDiv 0 (fun Q => X Q - X P) (divisorOfMultiset {P, σ P} - divisorOfMultiset {R, σ R})) ∧
      ∀ t, ∃ P, P ≠ R ∧ P ≠ σ R ∧ X P = t := by
  classical
  have hsub : ∀ D E : c.C →₀ ℤ, c.aj (D - E) = c.aj D - c.aj E := fun D E => by
    have := c.curve_abelJacobi_add (D - E) E
    rw [sub_add_cancel] at this
    rw [this]; abel
  have hpair : ∀ P, c.aj (divisorOfMultiset {P, σ P}) = c.x P + c.x (σ P) := fun P => by
    rw [c.curve_abelJacobi_divisorOfMultiset]; simp [Curve.sum]
  have hdeg : ∀ A B : Multiset c.C, A.card = B.card → (divisorOfMultiset A - divisorOfMultiset B).degree = 0 := fun A B hAB => by
    rw [map_sub, multisetDivisor_degree, multisetDivisor_degree, hAB, sub_self]
  have hcard : ∀ P : c.C, ({P, σ P} : Multiset c.C).card = 2 := fun P => by simp
  have hRR : c.x R + c.x (σ R) - e ∈ Λ := h.sum R
  have hthree : ∃ P₀, P₀ ≠ R ∧ P₀ ≠ σ R := by
    by_contra hno
    push Not at hno
    have hfin : Finite c.C := by
      have hs : (univ : Set c.C) ⊆ {R, σ R} := fun Q _ => by
        by_cases hQ : Q = R
        · exact Or.inl hQ
        · exact Or.inr (hno Q hQ)
      exact Set.finite_univ_iff.mp ((Set.toFinite {R, σ R}).subset hs)
    have : Subsingleton c.C := PreconnectedSpace.trivial_of_discrete
    exact hR (Subsingleton.elim _ _)
  obtain ⟨P₀, h1, h2⟩ := hthree
  set B : Multiset c.C := {R, σ R} with hB
  set A : Multiset c.C := {P₀, σ P₀}
  have hAB : ∀ Q, Q ∈ A → Q ∉ B := by
    intro Q hQA hQB
    simp only [A, B, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hQA hQB
    rcases hQA with rfl | rfl <;> rcases hQB with hq | hq
    · exact h1 hq
    · exact h2 hq
    · exact h2 (by rw [← h.invol P₀, hq])
    · exact h1 (σ.injective hq)
  have hD : ∃ a, c.IsDiv 0 a (divisorOfMultiset A - divisorOfMultiset B) := by
    refine (hc.abel _ (hdeg A B (by rw [hcard, hcard]))).mpr ?_
    rw [hsub, hpair, hpair]
    convert Λ.sub_mem (h.sum P₀) hRR using 1; abel
  obtain ⟨a, ha⟩ := hD
  obtain ⟨X, hXn, hXa, -⟩ := ha.1.exists_nice
  have hX : c.IsDiv 0 X (divisorOfMultiset A - divisorOfMultiset B) := ha.congr hXa.symm
  have hordR : c.ord 0 X R = ((-1 : ℤ) : WithTop ℤ) := by
    rw [hX.2 R]
    have hRA : R ∉ A := fun hm => hAB R hm (by simp [B])
    simp [multisetDivisor_apply, Multiset.count_eq_zero.mpr hRA, B, hR.symm]
  have hnc : ¬ c.del 0 X =ᶠ[cofinite] 0 := by
    intro hd
    obtain ⟨r, hr⟩ := Surf.const_of_del hXn.1 hd
    have h3 := Surf.ord_congr (p := 0) ((Surf.nhdsNE_le_cofinite R) hr)
    have h4 := (Surf.HolAt.const (S := c.toSurf) (P := R) r).ord_nonneg
    rw [← h3, hordR] at h4
    exact absurd h4 (by decide)
  obtain ⟨E, -, -, hZ⟩ := Surf.fibres hXn hnc
  have hEB : E = B := by
    obtain ⟨Z₀, -, hZ₀, hmem, -⟩ := hZ 0
    have hdv : ∀ Q, (divisorOfMultiset Z₀ - divisorOfMultiset E) Q = (divisorOfMultiset A - divisorOfMultiset B) Q := fun Q => by
      have e1 := hZ₀.2 Q
      have e2 := hX.2 Q
      simp only [sub_zero] at e1
      rw [e1] at e2
      exact_mod_cast e2
    ext Q
    have hq := hdv Q
    simp only [Finsupp.coe_sub, Pi.sub_apply, multisetDivisor_apply] at hq
    by_cases hQE : Q ∈ E
    · have hz : Z₀.count Q = 0 := Multiset.count_eq_zero.mpr fun hm => ((hmem Q).mp hm).1 hQE
      have hpos := Multiset.count_pos.mpr hQE
      by_cases hQB : Q ∈ B
      · have ha0 : A.count Q = 0 := Multiset.count_eq_zero.mpr fun hm => hAB Q hm hQB
        omega
      · have hb0 : B.count Q = 0 := Multiset.count_eq_zero.mpr hQB
        omega
    · have he0 : E.count Q = 0 := Multiset.count_eq_zero.mpr hQE
      by_cases hQB : Q ∈ B
      · have ha0 : A.count Q = 0 := Multiset.count_eq_zero.mpr fun hm => hAB Q hm hQB
        have hpos := Multiset.count_pos.mpr hQB
        omega
      · have hb0 : B.count Q = 0 := Multiset.count_eq_zero.mpr hQB
        omega
  have hnotB : ∀ P, P ≠ R → P ≠ σ R → P ∉ B := fun P hP1 hP2 hm => by
    simp only [B, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
    rcases hm with hm | hm
    · exact hP1 hm
    · exact hP2 hm
  refine ⟨X, hXn, ?_, ?_⟩
  · intro P hP1 hP2
    obtain ⟨Z, hcZ, hZd, hmem, -⟩ := hZ (X P)
    rw [hEB] at hcZ hZd hmem
    have hPZ : P ∈ Z := (hmem P).mpr ⟨hnotB P hP1 hP2, rfl⟩
    have hc1 : (Z.erase P).card = 1 := by
      have := Multiset.card_erase_add_one hPZ
      rw [hcZ, hcard] at this
      omega
    obtain ⟨Q, hQ⟩ := Multiset.card_eq_one.mp hc1
    have hZeq : Z = {P, Q} := by
      rw [← Multiset.cons_erase hPZ, hQ, Multiset.insert_eq_cons]
    rw [hZeq] at hZd hcZ
    have hl := (hc.abel _ (hdeg _ _ (by rw [hcZ]))).mp ⟨_, hZd⟩
    rw [hsub, c.curve_abelJacobi_divisorOfMultiset, c.curve_abelJacobi_divisorOfMultiset] at hl
    have hQσ : Q = σ P := by
      refine hc.emb.1 _ _ ?_
      have hl' : c.x P + c.x Q - (c.x R + c.x (σ R)) ∈ Λ := by simpa [Curve.sum, hB] using hl
      convert Λ.add_mem (Λ.sub_mem hl' (h.sum P)) hRR using 1; abel
    rw [hQσ] at hZd
    exact hZd
  · intro t
    obtain ⟨Z, hcZ, -, hmem, -⟩ := hZ t
    rw [hEB, hcard] at hcZ
    obtain ⟨P, hP⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < Z.card)
    obtain ⟨hPB, hPt⟩ := (hmem P).mp hP
    rw [hEB] at hPB
    refine ⟨P, fun hm => hPB ?_, fun hm => hPB ?_, hPt⟩
    · simp [B, hm]
    · simp [B, hm]

end SymmetricCurveInvolution

theorem curveInvolutionLemmas_holds : CurveInvolutionLemmasOf := by
  intro _
  exact ⟨fun h he => SymmetricCurveInvolution.emb_invol h he, fun h hc _ hR => SymmetricCurveInvolution.invol_pencil h hc hR⟩

end AbcNumberFields.Torelli
