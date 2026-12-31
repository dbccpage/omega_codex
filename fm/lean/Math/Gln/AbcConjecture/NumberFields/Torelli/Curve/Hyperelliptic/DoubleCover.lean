import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli
open Complex Set Filter
open scoped Topology InnerProductSpace
open Module (finrank)
open Polynomial (eval)

namespace SymmetricCurveHyperelliptic
private lemma back_one {S : Surf} (σ : S.C ≃ₜ S.C) (b : S.C → ℂ) (P : S.C) :
    S.back S σ 1 0 b P = b (σ P) * S.jac (σ ∘ S.loc P) (S.pt P) := by
  simp [Surf.back, Surf.pull, Surf.loc_pt]

private lemma eq_of_cofinite {S : Surf} {a b : S.C → ℂ} {P : S.C} (ha : S.HolAt 0 a P)
    (hb : S.HolAt 0 b P) (e : a =ᶠ[cofinite] b) : a P = b P :=
  Surf.SurfaceContDiffAt.eq_of_frequently (ha.smoothAt.surfaceContDiffAt_of_smoothAt 0) (hb.smoothAt.surfaceContDiffAt_of_smoothAt 0)
    ((e.filter_mono (Surf.nhdsNE_le_cofinite P)).frequently.filter_mono nhdsWithin_le_nhds)

variable [UptoEven]
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ}

private lemma ord_form_pole {S : Surf} {σ : S.C ≃ₜ S.C} {R : S.C} (hR : σ R ≠ R) {g : ℕ}
    {a : S.C → ℂ} (hw : S.IsDiv 1 a (g • divisorOfMultiset {R, σ R})) {P : S.C} (hP : P = R ∨ P = σ R) :
    S.ord 1 a P = (g : ℤ) := by
  rw [hw.2 P]
  congr 1
  rw [Finsupp.smul_apply, multisetDivisor_apply]
  rcases hP with rfl | rfl
  · simp [hR.symm]
  · simp [hR]

private lemma ord_form_off {S : Surf} {σ : S.C ≃ₜ S.C} {R : S.C} {g : ℕ} {a : S.C → ℂ}
    (hw : S.IsDiv 1 a (g • divisorOfMultiset {R, σ R})) {P : S.C} (h1 : P ≠ R) (h2 : P ≠ σ R) :
    S.ord 1 a P = (0 : ℤ) := by
  rw [hw.2 P]
  congr 1
  rw [Finsupp.smul_apply, multisetDivisor_apply]
  simp [h1, h2]

private lemma exists_odd {e : W} {σ : c.C ≃ₜ c.C} (h : c.Invol e σ) {R : c.C} (hR : σ R ≠ R)
    {X : c.C → ℂ} (hX : c.Nice 0 X)
    (hd : ∀ P, P ≠ R → P ≠ σ R → c.IsDiv 0 (fun Q => X Q - X P) (divisorOfMultiset {P, σ P} - divisorOfMultiset {R, σ R}))
    {g : ℕ} {w₀ : W} (hw : c.IsDiv 1 (c.form w₀) (g • divisorOfMultiset {R, σ R})) :
    ∃ Y, c.Nice 0 Y ∧ (Y =ᶠ[cofinite] fun P => c.del 0 X P / c.form w₀ P) ∧
      (∀ P, P = R ∨ P = σ R → c.ord 0 Y P = ((-(g : ℤ) - 2 : ℤ) : WithTop ℤ)) ∧
      ∀ P, P ≠ R → P ≠ σ R → c.HolAt 0 Y P ∧ Y (σ P) = -Y P ∧
        (σ P ≠ P → c.ord 0 Y P = (0 : ℤ)) ∧ (σ P = P → c.ord 0 Y P = (1 : ℤ)) := by
  obtain ⟨hf1, hf2, hf3⟩ := h.facts hR hX hd
  have hdm : ∀ P, c.IsMeromorphicTensorAt 1 (c.del 0 X) P := fun P => (hX.1 P).del
  have hm : ∀ P, c.IsMeromorphicTensorAt 0 (fun Q => c.del 0 X Q / c.form w₀ Q) P := by
    intro P
    have := (hdm P).mul (hw.1 P).inv
    rw [show (1 : ℤ) + -1 = 0 by norm_num] at this
    simpa [div_eq_mul_inv] using this
  obtain ⟨Y, hYn, hYe, hYv⟩ := Surf.IsMeromorphicTensor.exists_nice hm
  have hord : ∀ P, c.ord 0 Y P = c.ord 1 (c.del 0 X) P + -c.ord 1 (c.form w₀) P := by
    intro P
    rw [Surf.ord_congr (Surf.nhdsNE_le_cofinite P hYe), ← Surf.ord_inv]
    have := Surf.ord_mul (hdm P) (hw.1 P).inv
    rw [show (1 : ℤ) + -1 = 0 by norm_num] at this
    simpa [div_eq_mul_inv] using this
  have hω0 : ∀ P, P ≠ R → P ≠ σ R → c.form w₀ P ≠ 0 := by
    intro P h1 h2 h0
    have := ((c.form_hol w₀ P).ord_pos_iff).mpr h0
    rw [ord_form_off hw h1 h2] at this
    simp at this
  have hσR : ∀ P, P ≠ R → P ≠ σ R → σ P ≠ R ∧ σ P ≠ σ R := by
    intro P h1 h2
    refine ⟨fun e => h2 ?_, fun e => h1 (σ.injective e)⟩
    rw [← e, h.invol]
  have hhol : ∀ P, P ≠ R → P ≠ σ R → c.HolAt 0 Y P ∧ Y P = c.del 0 X P / c.form w₀ P := by
    intro P h1 h2
    have hh : c.HolAt 0 (fun Q => c.del 0 X Q / c.form w₀ Q) P := by
      have := (hf3 P h1 h2).1.del.mul ((c.form_hol w₀ P).inv (hω0 P h1 h2))
      rw [show (1 : ℤ) + -1 = 0 by norm_num] at this
      simpa [div_eq_mul_inv] using this
    refine ⟨?_, hYv P hh⟩
    refine hYn.2 P ?_
    rw [Surf.ord_congr (Surf.nhdsNE_le_cofinite P hYe)]
    exact hh.ord_nonneg
  have hodd : (fun P => Y (σ P)) =ᶠ[cofinite] fun P => -Y P := by
    have hYe' : ∀ᶠ Q in cofinite, Y (σ Q) = c.del 0 X (σ Q) / c.form w₀ (σ Q) :=
      σ.injective.tendsto_cofinite.eventually hYe
    filter_upwards [hYe, hYe', hf2, hw.eventually_ne] with Q h1 h2 h3 h4
    have h5 := congrFun (h.odd w₀) Q
    rw [back_one] at h3 h5
    simp only [Pi.neg_apply] at h5
    rw [h1, h2, ← h3]
    have hω' : c.form w₀ (σ Q) ≠ 0 := by
      intro h0
      apply h4
      rw [← neg_eq_zero, ← h5, h0, zero_mul]
    have hJ : c.jac (σ ∘ c.loc Q) (c.pt Q) ≠ 0 := by
      intro h0
      apply h4
      rw [← neg_eq_zero, ← h5, h0, mul_zero]
    rw [show c.form w₀ Q = -(c.form w₀ (σ Q) * c.jac (σ ∘ c.loc Q) (c.pt Q)) by rw [h5]; ring]
    field_simp
  refine ⟨Y, hYn, hYe, ?_, ?_⟩
  · intro P hP
    rw [hord, (hf1 P hP).2, ord_form_pole hR hw hP]
    exact_mod_cast (by ring : (-2 : ℤ) + -(g : ℤ) = -(g : ℤ) - 2)
  · intro P h1 h2
    obtain ⟨hY1, -⟩ := hhol P h1 h2
    obtain ⟨h3, h4⟩ := hσR P h1 h2
    refine ⟨hY1, ?_, ?_, ?_⟩
    · refine eq_of_cofinite ?_ ?_ hodd
      · have := (Surf.IsIso.holAt_iff (P := P) (p := 0) h.iso (a' := Y)).mpr (hhol (σ P) h3 h4).1
        rwa [Surf.IsIso.back_zero h.iso] at this
      · simpa using hY1.const_mul (-1)
    · intro hs
      rw [hord, (hf3 P h1 h2).2.2.1 hs, ord_form_off hw h1 h2]
      norm_num
    · intro hs
      rw [hord, (hf3 P h1 h2).2.2.2.1 hs, ord_form_off hw h1 h2]
      norm_num

omit [UptoEven] in
private lemma exists_sq_dvd_of_not_separable {F : Polynomial ℂ} (hF : F ≠ 0) (hs : ¬F.Separable) :
    ∃ t H, F = (Polynomial.X - Polynomial.C t) ^ 2 * H := by
  classical
  rw [← Polynomial.nodup_roots_iff_of_splits hF (IsAlgClosed.splits F),
    Multiset.nodup_iff_count_le_one] at hs
  push Not at hs
  obtain ⟨t, ht⟩ := hs
  rw [Polynomial.count_roots] at ht
  obtain ⟨H, hH⟩ := (Polynomial.le_rootMultiplicity_iff hF).1 ht
  exact ⟨t, H, hH⟩

private lemma exists_poly {e : W} {σ : c.C ≃ₜ c.C} (h : c.Invol e σ) {R : c.C} (hR : σ R ≠ R)
    {X : c.C → ℂ} (hX : c.Nice 0 X)
    (hd : ∀ P, P ≠ R → P ≠ σ R → c.IsDiv 0 (fun Q => X Q - X P) (divisorOfMultiset {P, σ P} - divisorOfMultiset {R, σ R}))
    (hon : ∀ t, ∃ P, P ≠ R ∧ P ≠ σ R ∧ X P = t) {g : ℕ} {Y : c.C → ℂ} (hY : c.Nice 0 Y)
    (hYR : ∀ P, P = R ∨ P = σ R → c.ord 0 Y P = ((-(g : ℤ) - 2 : ℤ) : WithTop ℤ))
    (hYo : ∀ P, P ≠ R → P ≠ σ R → c.HolAt 0 Y P ∧ Y (σ P) = -Y P ∧
        (σ P ≠ P → c.ord 0 Y P = (0 : ℤ)) ∧ (σ P = P → c.ord 0 Y P = (1 : ℤ))) :
    ∃ F : Polynomial ℂ, F.Separable ∧ F.natDegree = 2 * (g + 1) + 2 ∧
      ∀ P, P ≠ R → P ≠ σ R → Y P ^ 2 = eval (X P) F := by
  classical
  have hfin : ({R, σ R} : Set c.C).Finite := Set.toFinite _
  have hoff : ∀ᶠ P in cofinite, P ≠ R ∧ P ≠ σ R := by
    filter_upwards [hfin.compl_mem_cofinite] with P hP
    simpa [not_or] using hP
  have hM : c.IsMeromorphicTensor 0 (fun Q => Y Q * Y Q) := fun P => by simpa using (hY.1 P).mul (hY.1 P)
  have hev : (fun P => Y (σ P) * Y (σ P)) =ᶠ[cofinite] fun P => Y P * Y P := by
    filter_upwards [hoff] with P hP
    rw [(hYo P hP.1 hP.2).2.1]
    ring
  have hhol : ∀ P, P ≠ R → P ≠ σ R → c.HolAt 0 (fun Q => Y Q * Y Q) P := fun P h1 h2 => by
    simpa using (hYo P h1 h2).1.mul (hYo P h1 h2).1
  obtain ⟨F, hFe, hFd⟩ := (h.even hR hX hd hM hev).2 fun P h1 h2 => (hhol P h1 h2).ord_nonneg
  have hoR : c.ord 0 (fun Q => Y Q * Y Q) R = ((-(2 * (g + 1) + 2 : ℕ) : ℤ) : WithTop ℤ) := by
    have := Surf.ord_mul (hY.1 R) (hY.1 R)
    simp only [add_zero] at this
    rw [this, hYR R (Or.inl rfl), ← WithTop.coe_add]
    congr 1
    push_cast
    ring
  have hF0 : F ≠ 0 := by
    rintro rfl
    have e2 : (fun P => eval (X P) (0 : Polynomial ℂ)) = (0 : c.C → ℂ) := by
      funext P
      simp
    rw [e2] at hFe
    have : c.ord 0 (fun Q => Y Q * Y Q) R = ⊤ :=
      Surf.ord_eq_top_iff.2 (hFe.filter_mono (Surf.nhdsNE_le_cofinite R))
    rw [hoR] at this
    exact WithTop.coe_ne_top this
  have hdeg : F.natDegree = 2 * (g + 1) + 2 := by
    have := WithTop.coe_injective ((hFd hF0).symm.trans hoR)
    omega
  have hpt : ∀ P, P ≠ R → P ≠ σ R → Y P * Y P = eval (X P) F := fun P h1 h2 =>
    eq_of_cofinite (b := fun P => eval (X P) F) (hhol P h1 h2)
      (Surf.HolAt.comp (φ := fun t => eval t F) (F.differentiable.analyticAt _)
        ((h.facts hR hX hd).2.2 P h1 h2).1) hFe
  refine ⟨F, ?_, hdeg, fun P h1 h2 => by rw [sq]; exact hpt P h1 h2⟩
  by_contra hs
  obtain ⟨t, H, hH⟩ := exists_sq_dvd_of_not_separable hF0 hs
  obtain ⟨P, h1, h2, hPt⟩ := hon t
  obtain ⟨hY1, -, hy0, hy1⟩ := hYo P h1 h2
  have hX1 := ((h.facts hR hX hd).2.2 P h1 h2).1
  have hY0 : Y P = 0 := by
    have := hpt P h1 h2
    rw [hH, hPt] at this
    simpa using this
  have hfix : σ P = P := by
    by_contra hs'
    have := hY1.ord_pos_iff.2 hY0
    rw [hy0 hs'] at this
    exact lt_irrefl _ this
  have hoP : c.ord 0 (fun Q => Y Q * Y Q) P = ((2 : ℤ) : WithTop ℤ) := by
    have := Surf.ord_mul (hY.1 P) (hY.1 P)
    simp only [add_zero] at this
    rw [this, hy1 hfix, ← WithTop.coe_add]
    rfl
  have hdP := hd P h1 h2
  have hoX : c.ord 0 (fun Q => X Q - X P) P = ((2 : ℤ) : WithTop ℤ) := by
    rw [hdP.2 P]
    congr 1
    simp [multisetDivisor_apply, hfix, h1, h2]
  have hG : (fun Q => Y Q * Y Q) =ᶠ[cofinite]
      fun Q => (X Q - X P) * (X Q - X P) * eval (X Q) H := by
    filter_upwards [hFe] with Q hQ
    rw [hQ, hH, hPt]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    ring
  have hHol : c.HolAt 0 (fun Q => eval (X Q) H) P :=
    Surf.HolAt.comp (φ := fun t => eval t H) (H.differentiable.analyticAt _) hX1
  have hmX : c.IsMeromorphicTensorAt 0 (fun Q => X Q - X P) P := hdP.1 P
  have e1 : c.ord 0 (fun Q => (X Q - X P) * (X Q - X P) * eval (X Q) H) P =
      c.ord 0 (fun Q => X Q - X P) P + c.ord 0 (fun Q => X Q - X P) P +
        c.ord 0 (fun Q => eval (X Q) H) P := by
    have a1 := Surf.ord_mul hmX hmX
    have m1 := hmX.mul hmX
    simp only [add_zero] at a1 m1
    have a2 := Surf.ord_mul m1 hHol.merAt
    simp only [add_zero] at a2
    rw [a2, a1]
  have hord := Surf.ord_congr (p := 0) (hG.filter_mono (Surf.nhdsNE_le_cofinite P))
  have hk := hHol.ord_nonneg
  rw [hoP, e1, hoX] at hord
  generalize c.ord 0 (fun Q => eval (X Q) H) P = k at hord hk
  induction k using WithTop.recTopCoe with
  | top => simp at hord
  | coe m =>
    norm_cast at hord hk
    omega

omit [UptoEven] [FiniteDimensional ℂ W] [DiscreteTopology Λ] in
private lemma poly_eq_of_eval_eq_cofinite {R R' : c.C} {X : c.C → ℂ}
    (hon : ∀ t, ∃ P, P ≠ R ∧ P ≠ R' ∧ X P = t) {p q : Polynomial ℂ}
    (e : (fun P => eval (X P) p) =ᶠ[cofinite] fun P => eval (X P) q) : p = q := by
  have hS : {P | ¬ eval (X P) p = eval (X P) q}.Finite := e
  rw [← sub_eq_zero]
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine ((hS.image X).infinite_compl).mono fun t ht => ?_
  obtain ⟨P, -, -, rfl⟩ := hon t
  have : P ∉ {P | ¬ eval (X P) p = eval (X P) q} := fun hP => ht ⟨P, hP, rfl⟩
  simp only [Set.mem_ofPred_eq, not_not] at this
  simp [Polynomial.IsRoot, this]

omit [UptoEven] [FiniteDimensional ℂ W] [DiscreteTopology Λ] in
private lemma merAt_eval_poly {X : c.C → ℂ} {P : c.C} (hX : c.IsMeromorphicTensorAt 0 X P) (p : Polynomial ℂ) :
    c.IsMeromorphicTensorAt 0 (fun Q => eval (X Q) p) P := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa using hp.add hq
  | monomial n r =>
    have h := (hX.zpow (n : ℤ)).const_mul r
    simp only [mul_zero, zpow_natCast] at h
    simpa using h

private lemma ord_eval_poly {e : W} {σ : c.C ≃ₜ c.C} (h : c.Invol e σ) {R : c.C} (hR : σ R ≠ R)
    {X : c.C → ℂ} (hX : c.Nice 0 X)
    (hd : ∀ P, P ≠ R → P ≠ σ R → c.IsDiv 0 (fun Q => X Q - X P) (divisorOfMultiset {P, σ P} - divisorOfMultiset {R, σ R}))
    (hon : ∀ t, ∃ P, P ≠ R ∧ P ≠ σ R ∧ X P = t) {p : Polynomial ℂ} (hp : p ≠ 0) :
    c.ord 0 (fun Q => eval (X Q) p) R = ((-p.natDegree : ℤ) : WithTop ℤ) ∧
      c.ord 0 (fun Q => eval (X Q) p) (σ R) = ((-p.natDegree : ℤ) : WithTop ℤ) := by
  obtain ⟨-, -, hf3⟩ := h.facts hR hX hd
  have hfin : ({R, σ R} : Set c.C).Finite := (Set.finite_singleton _).insert _
  have hev : (fun P => eval (X (σ P)) p) =ᶠ[cofinite] fun P => eval (X P) p := by
    refine hfin.subset (fun P hP => ?_)
    by_contra hn
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hn
    exact hP (by simp [(hf3 P hn.1 hn.2).2.1])
  have hmer : c.IsMeromorphicTensor 0 (fun Q => eval (X Q) p) := fun P => merAt_eval_poly (hX.1 P) p
  obtain ⟨-, h2⟩ := h.even hR hX hd hmer hev
  obtain ⟨q, hq, hqR⟩ := h2 fun P h1 h2 => (Surf.HolAt.comp (φ := fun z => eval z p)
    ((Polynomial.differentiable p).analyticAt _) (hf3 P h1 h2).1).ord_nonneg
  have hpq : p = q := poly_eq_of_eval_eq_cofinite hon hq
  subst hpq
  have hRo := hqR hp
  refine ⟨hRo, ?_⟩
  have h1 := h.iso.ord_eq (P := R) (p := 0) (a' := fun Q => eval (X Q) p)
  rw [h.iso.back_zero] at h1
  rw [← h1, ← hRo]
  exact Surf.ord_congr (hev.filter_mono (Surf.nhdsNE_le_cofinite R))

private lemma forms_iff {e : W} {K : Submodule ℂ W} {σ : c.C ≃ₜ c.C} (h : c.Invol e σ)
    (hK : c.AllForms K) {R : c.C} (hR : σ R ≠ R) {X : c.C → ℂ} (hX : c.Nice 0 X)
    (hd : ∀ P, P ≠ R → P ≠ σ R → c.IsDiv 0 (fun Q => X Q - X P) (divisorOfMultiset {P, σ P} - divisorOfMultiset {R, σ R}))
    (hon : ∀ t, ∃ P, P ≠ R ∧ P ≠ σ R ∧ X P = t) {g : ℕ} (hg : finrank ℂ K = g + 1) {w₀ : W}
    (hw : c.IsDiv 1 (c.form w₀) (g • divisorOfMultiset {R, σ R})) {Y : c.C → ℂ}
    (hYq : Y =ᶠ[cofinite] fun P => c.del 0 X P / c.form w₀ P)
    (hYo : ∀ P, P ≠ R → P ≠ σ R → c.HolAt 0 Y P ∧ Y (σ P) = -Y P ∧
        (σ P ≠ P → c.ord 0 Y P = (0 : ℤ)) ∧ (σ P = P → c.ord 0 Y P = (1 : ℤ))) (a : c.C → ℂ) :
    (∃ w ∈ K, a =ᶠ[cofinite] c.form w) ↔ ∃ p : Polynomial ℂ, p.degree < finrank ℂ K ∧
      a =ᶠ[cofinite] fun P => eval (X P) p * c.del 0 X P / Y P := by
  have hfin : ({R, σ R} : Set c.C).Finite := (Set.finite_singleton _).insert _
  have hω0 : ∀ᶠ P in cofinite, c.form w₀ P ≠ 0 := hw.eventually_ne
  have hY0 : ∀ᶠ P in cofinite, Y P ≠ 0 := by
    refine Filter.eventually_cofinite.2 ((hfin.union h.fin).subset fun P hP => ?_)
    by_contra hn
    simp only [mem_union, mem_insert_iff, mem_singleton_iff, Set.mem_ofPred_eq, not_or] at hn
    obtain ⟨hY1, -, hy0, -⟩ := hYo P hn.1.1 hn.1.2
    refine hP fun h0 => ?_
    have h1 := hY1.ord_pos_iff.mpr h0
    rw [hy0 hn.2] at h1
    simp at h1
  have hA : ∀ p : Polynomial ℂ, (fun P => eval (X P) p * c.del 0 X P / Y P) =ᶠ[cofinite]
      fun P => eval (X P) p * c.form w₀ P := by
    intro p
    filter_upwards [hYq, hY0, hω0] with P h1 h2 h3
    rw [h1] at h2 ⊢
    have hdx : c.del 0 X P ≠ 0 := fun h => h2 (by simp [h])
    field_simp
  have hcount1 : ∀ P, P = R ∨ P = σ R → (g • divisorOfMultiset {R, σ R} : c.C →₀ ℤ) P = g := by
    rintro P (rfl | rfl)
    · simp [multisetDivisor_apply, Ne.symm hR]
    · simp [multisetDivisor_apply, hR]
  have hcount0 : ∀ P, P ≠ R → P ≠ σ R → (g • divisorOfMultiset {R, σ R} : c.C →₀ ℤ) P = 0 := by
    intro P h1 h2
    simp [multisetDivisor_apply, h1, h2]
  constructor
  · rintro ⟨w, -, haw⟩
    have hmer : c.IsMeromorphicTensor 0 fun P => c.form w P * (c.form w₀ P)⁻¹ := fun P => by
      simpa using ((c.form_hol w P).merAt).mul (hw.1 P).inv
    have hev : (fun P => c.form w (σ P) * (c.form w₀ (σ P))⁻¹) =ᶠ[cofinite]
        fun P => c.form w P * (c.form w₀ P)⁻¹ := by
      filter_upwards [hω0] with P hP
      have o1 := congrFun (h.odd w) P
      have o2 := congrFun (h.odd w₀) P
      rw [back_one] at o1 o2
      simp only [Pi.neg_apply] at o1 o2
      have hs : c.form w₀ (σ P) ≠ 0 := fun hs => hP (by
        rw [hs, zero_mul] at o2
        exact neg_eq_zero.mp o2.symm)
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff hs hP]
      linear_combination (c.form w (σ P)) * o2 - (c.form w₀ (σ P)) * o1
    have hordf : ∀ P, c.ord 0 (fun P => c.form w P * (c.form w₀ P)⁻¹) P =
        c.ord 1 (c.form w) P + -(((g • divisorOfMultiset {R, σ R} : c.C →₀ ℤ) P : ℤ) : WithTop ℤ) := by
      intro P
      have h1 := Surf.ord_mul ((c.form_hol w P).merAt) (hw.1 P).inv
      rw [Surf.ord_inv, hw.2 P] at h1
      simpa using h1
    obtain ⟨-, h2⟩ := h.even hR hX hd hmer hev
    obtain ⟨p, hp, hpR⟩ := h2 fun P h1 h2 => by
      rw [hordf, hcount0 P h1 h2]
      simp [(c.form_hol w P).ord_nonneg]
    refine ⟨p, ?_, ?_⟩
    · rw [hg]
      by_cases hp0 : p = 0
      · simp [hp0]
      refine (Polynomial.natDegree_lt_iff_degree_lt hp0).mp ?_
      have h1 := hpR hp0
      rw [hordf, hcount1 R (Or.inl rfl)] at h1
      have h3 := (c.form_hol w R).ord_nonneg
      generalize c.ord 1 (c.form w) R = m at h1 h3
      induction m with
      | top =>
        rw [WithTop.top_add] at h1
        exact absurd h1.symm WithTop.coe_ne_top
      | coe k =>
        have h4 : (k : WithTop ℤ) + -((g : ℤ) : WithTop ℤ) = ((k - g : ℤ) : WithTop ℤ) := by
          rw [sub_eq_add_neg, WithTop.coe_add]
          rfl
        rw [h4] at h1
        have h5 : k - g = -(p.natDegree : ℤ) := by exact_mod_cast h1
        have h6 : 0 ≤ k := by exact_mod_cast h3
        omega
    · filter_upwards [haw, hp, hω0, hA p] with P e1 e2 e3 e4
      rw [e1, e4, ← e2]
      field_simp
  · rintro ⟨p, hp, hap⟩
    by_cases hp0 : p = 0
    · refine ⟨0, K.zero_mem, ?_⟩
      filter_upwards [hap] with P e
      simp [e, hp0, Curve.form]
    rw [hg] at hp
    have hdeg : p.natDegree ≤ g := by
      have := (Polynomial.natDegree_lt_iff_degree_lt hp0).mpr hp
      omega
    have hbm : c.IsMeromorphicTensor 1 fun P => eval (X P) p * c.form w₀ P := fun P =>
      (merAt_eval_poly (hX.1 P) p).fun_mul (c.form_hol w₀ P).merAt
    obtain ⟨b, hbn, hbe, -⟩ := hbm.exists_nice
    have hord : ∀ P, 0 ≤ c.ord 1 (fun P => eval (X P) p * c.form w₀ P) P := by
      intro P
      have h1 := Surf.ord_mul (merAt_eval_poly (hX.1 P) p) (c.form_hol w₀ P).merAt
      simp only [zero_add] at h1
      rw [h1]
      by_cases hP : P = R ∨ P = σ R
      · obtain ⟨o1, o2⟩ := ord_eval_poly h hR hX hd hon hp0
        rw [hw.2 P, hcount1 P hP]
        rcases hP with rfl | rfl
        · rw [o1]
          have : ((-(p.natDegree : ℤ) : ℤ) : WithTop ℤ) + ((g : ℤ) : WithTop ℤ) =
              ((-(p.natDegree : ℤ) + g : ℤ) : WithTop ℤ) := rfl
          rw [this]
          exact_mod_cast (by omega : (0 : ℤ) ≤ -(p.natDegree : ℤ) + g)
        · rw [o2]
          have : ((-(p.natDegree : ℤ) : ℤ) : WithTop ℤ) + ((g : ℤ) : WithTop ℤ) =
              ((-(p.natDegree : ℤ) + g : ℤ) : WithTop ℤ) := rfl
          rw [this]
          exact_mod_cast (by omega : (0 : ℤ) ≤ -(p.natDegree : ℤ) + g)
      · simp only [not_or] at hP
        obtain ⟨-, -, hf3⟩ := h.facts hR hX hd
        exact add_nonneg (Surf.HolAt.comp (φ := fun z => eval z p)
          ((Polynomial.differentiable p).analyticAt _) (hf3 P hP.1 hP.2).1).ord_nonneg
          (c.form_hol w₀ P).ord_nonneg
    have hhol : ∀ P, c.HolAt 1 b P := fun P => hbn.2 P (by
      rw [Surf.ord_congr (hbe.filter_mono (Surf.nhdsNE_le_cofinite P))]
      exact hord P)
    obtain ⟨w, hwK, hw'⟩ := hK b hhol
    refine ⟨w, hwK, ?_⟩
    filter_upwards [hap, hA p, hbe] with P e1 e2 e3
    rw [e1, e2, ← hw', e3]

omit [UptoEven] [FiniteDimensional ℂ W] [DiscreteTopology Λ] in
private lemma eventually_eval_pencil_ne_zero {R : c.C} {σ : c.C ≃ₜ c.C} {X : c.C → ℂ}
    (hd : ∀ P, P ≠ R → P ≠ σ R → c.IsDiv 0 (fun Q => X Q - X P) (divisorOfMultiset {P, σ P} - divisorOfMultiset {R, σ R}))
    {d : Polynomial ℂ} (hd0 : d ≠ 0) : ∀ᶠ P in cofinite, eval (X P) d ≠ 0 := by
  have exists_place_above₆ : ∀ t : ℂ, {Q : c.C | Q ≠ R ∧ Q ≠ σ R ∧ X Q = t}.Finite := by
    intro t
    by_cases h0 : ∃ P₀, P₀ ≠ R ∧ P₀ ≠ σ R ∧ X P₀ = t
    · obtain ⟨P₀, h1, h2, rfl⟩ := h0
      have := (hd P₀ h1 h2).eventually_ne
      rw [Filter.eventually_cofinite] at this
      refine this.subset fun Q hQ => ?_
      simp only [Set.mem_ofPred_eq, not_not]
      rw [hQ.2.2, sub_self]
    · push Not at h0
      convert Set.finite_empty
      ext Q
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun h1 h2 => h0 Q h1 h2
  rw [Filter.eventually_cofinite]
  refine ((Set.toFinite {R, σ R}).union
    (d.roots.toFinset.finite_toSet.biUnion fun t _ => exists_place_above₆ t)).subset fun P hP => ?_
  simp only [Set.mem_ofPred_eq, not_not] at hP
  by_cases h1 : P = R
  · exact Or.inl (by simp [h1])
  by_cases h2 : P = σ R
  · exact Or.inl (by simp [h2])
  refine Or.inr (Set.mem_iUnion₂.mpr ⟨X P, ?_, h1, h2, rfl⟩)
  simp [Polynomial.mem_roots hd0, hP]

private lemma field_rep {e : W} {σ : c.C ≃ₜ c.C} (h : c.Invol e σ) {R : c.C} (hR : σ R ≠ R)
    {X : c.C → ℂ} (hX : c.Nice 0 X)
    (hd : ∀ P, P ≠ R → P ≠ σ R → c.IsDiv 0 (fun Q => X Q - X P) (divisorOfMultiset {P, σ P} - divisorOfMultiset {R, σ R}))
    {Y : c.C → ℂ} (hY : c.Nice 0 Y) (hY0 : ∀ᶠ P in cofinite, Y P ≠ 0)
    (hYo : ∀ P, P ≠ R → P ≠ σ R → Y (σ P) = -Y P) (a : c.C → ℂ) (ha : c.IsMeromorphicTensor 0 a) :
    ∃ p q d : Polynomial ℂ, d ≠ 0 ∧
      a =ᶠ[cofinite] fun P => (eval (X P) p + eval (X P) q * Y P) / eval (X P) d := by
  have hmσ : c.IsMeromorphicTensor 0 fun P => a (σ P) := by
    intro P
    have := (h.iso.merAt_iff (P := P) (p := 0) (a' := a)).mpr (ha (σ P))
    rwa [h.iso.back_zero] at this
  have hinv : ∀ P, σ (σ P) = P := h.invol
  have hoff : ∀ᶠ P in cofinite, P ≠ R ∧ P ≠ σ R := by
    rw [Filter.eventually_cofinite]
    refine (Set.toFinite {R, σ R}).subset fun P hP => ?_
    simp only [Set.mem_ofPred_eq, not_and_or, not_not] at hP
    rcases hP with hP | hP <;> simp [hP]
  obtain ⟨⟨p₁, d₁, hd₁, he₁⟩, -⟩ := h.even hR hX hd (a := fun P => a P + a (σ P))
    (fun P => (ha P).add (hmσ P)) (Filter.Eventually.of_forall fun P => by
      simp only [hinv]
      ring)
  have hYi : c.IsMeromorphicTensor 0 fun P => (Y P)⁻¹ := fun P => by simpa using (hY.1 P).inv
  obtain ⟨⟨p₂, d₂, hd₂, he₂⟩, -⟩ := h.even hR hX hd (a := fun P => (a P - a (σ P)) * (Y P)⁻¹)
    (fun P => ((ha P).sub (hmσ P)).fun_mul (hYi P)) (hoff.mono fun P hP => by
      simp only [hinv, hYo P hP.1 hP.2, inv_neg]
      ring)
  refine ⟨p₁ * d₂, p₂ * d₁, Polynomial.C 2 * d₁ * d₂,
    mul_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr two_ne_zero) hd₁) hd₂, ?_⟩
  filter_upwards [he₁, he₂, hY0, eventually_eval_pencil_ne_zero hd hd₁,
    eventually_eval_pencil_ne_zero hd hd₂] with P e1 e2 y0 n1 n2
  simp only [Polynomial.eval_mul, Polynomial.eval_C]
  have k2 : a P - a (σ P) = eval (X P) p₂ / eval (X P) d₂ * Y P := by
    rw [← e2]
    field_simp
  have k : a P = ((a P + a (σ P)) + (a P - a (σ P))) / 2 := by ring
  rw [k, e1, k2]
  field_simp

private theorem hyper : Hyper := by
  intro W _ _ _ Λ _ c K e hK hm hc he
  obtain ⟨σ, hσ⟩ := Curve.Emb.invol hc.emb he
  refine ⟨σ, hσ, fun R hR => ?_⟩
  obtain ⟨g, hg⟩ : ∃ g, finrank ℂ K = g + 1 :=
    Nat.exists_eq_succ_of_ne_zero (by rwa [Ne, Submodule.finrank_eq_zero])
  obtain ⟨X, hXn, hXd, hXon⟩ := hσ.pencil hc hR
  obtain ⟨hf1, -, hf3⟩ := hσ.facts hR hXn hXd
  obtain ⟨w₀, -, hw₀⟩ := Curve.Invol.canonical hm hc hg hR hXn.1 (hf1 R (Or.inl rfl)).1
    (hf1 (σ R) (Or.inr rfl)).1 fun P h1 h2 => (hf3 P h1 h2).1.ord_nonneg
  obtain ⟨Y, hY, hYq, hYR, hYo⟩ := exists_odd hσ hR hXn hXd hw₀
  obtain ⟨F, hFs, hFd, hFe⟩ := exists_poly hσ hR hXn hXd hXon hY hYR hYo
  have hY0 : ∀ᶠ P in cofinite, Y P ≠ 0 := by
    refine Filter.eventually_cofinite.2 ((((Set.finite_singleton (σ R)).insert R).union hσ.fin).subset
      fun P hP => ?_)
    simp only [Set.mem_ofPred_eq, not_not] at hP
    by_contra hn
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      not_or] at hn
    obtain ⟨⟨h1, h2⟩, h3⟩ := hn
    obtain ⟨hY1, -, hy0, -⟩ := hYo P h1 h2
    have := hY1.ord_pos_iff.mpr hP
    rw [hy0 h3] at this
    exact lt_irrefl _ this
  refine ⟨X, Y, F, ⟨hXn.1, hY.1, ?_, ?_, hFs, by rw [hFd, hg], ?_, hXon,
    forms_iff hσ hc.forms hR hXn hXd hXon hg hw₀ hYq hYo,
    field_rep hσ hR hXn hXd hY hY0 fun P h1 h2 => (hYo P h1 h2).2.1⟩⟩
  · intro P hP
    refine ⟨(hf1 P hP).1, ?_⟩
    rw [hYR P hP, hg]
    congr 1
    push_cast
    ring
  · intro P h1 h2
    obtain ⟨hX1, hXs, hd0, hd1, -⟩ := hf3 P h1 h2
    obtain ⟨hY1, hYs, hy0, hy1⟩ := hYo P h1 h2
    refine ⟨hX1, hY1, hFe P h1 h2, hXs, hYs, ?_, ?_, ?_⟩
    · rw [← hY1.ord_pos_iff]
      by_cases hs : σ P = P
      · simp [hy1 hs, hs]
      · simp [hy0 hs, hs]
    · rw [← hX1.del.ord_pos_iff]
      by_cases hs : σ P = P
      · simp [hd1 hs, hs]
      · simp [hd0 hs, hs]
    · intro hs h0
      have h1 := Surf.ord_del hY1.merAt (hy1 hs) one_ne_zero
      have h2 := hY1.del.ord_pos_iff.mpr h0
      rw [h1] at h2
      simp at h2
  · intro P Q h1 h2 h3 h4 hPQ
    exact (hf3 P h1 h2).2.2.2.2 Q h3 h4 hPQ

end SymmetricCurveHyperelliptic

theorem hyperellipticLemmas_holds : HyperellipticLemmasOf := by
  intro
  exact ⟨SymmetricCurveHyperelliptic.hyper⟩

end AbcNumberFields.Torelli
