import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.BranchPoint.FullModulePullback
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowersToLine.FormPullback
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowersToLine.ImageDerivation

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W82.Md
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

open AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights in
theorem exists_pullback_full_module_atEveryPrime (h : InAtEveryPrime p) {X Y : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {A' : ArithAtEveryPrime Y} {U : Subgroup X.F} {c : Fin X.n}
    {t y : X.F} {π : X.F → Y.F} (hy : Cyc y = Cyc (t * X.x c * t⁻¹) ⊓ U) (hc : CapAtEveryPrime A A' U y π) :
    ∃ (Mf : ModAtEveryPrime X) (M' : ModAtEveryPrime Y) (z' : PtAtEveryPrime M'), Mf.V = U ∧ M'.V = ⊤ ∧ M'.IsFull ∧ (L0.PtAtEveryPrime.AlgAtEveryPrime z') A' ∧
      ∀ v, Mf.ab v = 0 ↔ M'.ab (π v) = 0 := by
  have hp : 2 ≤ p := by
    have h1 := (Fact.out : p.Prime).two_le
    have h2 : 2 ≤ p := X.hyp.1.1
    omega
  obtain ⟨M', hM'V, hf'⟩ := (h.h.ex.2.2.2 Y).1 ⊤ isOpen_univ
  obtain ⟨z', hz'⟩ := ((h.h.ex.2.2.2 Y).2.2 M').2.2.1 A' hf'
  obtain ⟨act, cc, up, U', hP', hF', hB', -, -⟩ := (((h.h.ex.2.2.2 Y).2.2 M').2.2.2.2 z').2
  obtain ⟨q, f, b, hV, hb, -⟩ := h.h.bas X Y A A' U c t y π hy hc M'.V (AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.CU.capPreimageSubgroupAtEveryPrime hc M'.V)
    M'.R M'.b M'.ex.1 (fun _ => Iff.rfl) M'.ex.2.1
  have hP := AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY.cap_pair_pullback_atEveryPrime hc hP'
  obtain ⟨D, U1, hF, hGal⟩ := X.good _ _ hV _ 0 b Fin.elim0
    ⟨le_rfl, hb, fun k => k.elim0, fun _ a a' => (a' a).elim⟩ _ act _ hP hP.2.1
  obtain ⟨H1, T, n1, c', hS⟩ := h.h.o1 p hp _ _ act cc up hB'.1 _ _ U1 hGal
  have hB : Bare p M'.d M'.e (M'.R + (q + 1)) act cc up U1 T := ⟨hB'.1, act.G, H1, n1, c', hGal, hS⟩
  let Mf : ModAtEveryPrime X := ⟨AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.CU.capPreimageSubgroupAtEveryPrime hc M'.V, M'.d, M'.e, M'.R + (q + 1), b, fun v => M'.ab (π v), D, T,
    hV, hb, act, cc, up, U1, hP, hF, hB⟩
  refine ⟨Mf, M', z', ?_, hM'V, hf', hz', fun v => Iff.rfl⟩
  ext v
  show v ∈ AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.CU.capPreimageSubgroupAtEveryPrime hc M'.V ↔ v ∈ U
  rw [AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.CU.mem_capPreimageSubgroup_atEveryPrime, hM'V]
  simp

end

end AbsoluteGrothendieck.CrossedProductExtension.W82.Md

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W82.Md
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem cuspKillingLatticeExists_of_in₂_atEveryPrime (h : InAtEveryPrime p) : CuspKillingLatticeExistsAtEveryPrime p := by
  intro X A c0 c t hat hI
  obtain ⟨N0, hN0, hcap⟩ := h.h.cap X A c0 c t hat hI
  refine ⟨N0, hN0, fun M z hMN hz hdie => ?_⟩
  obtain ⟨⟨y, hy⟩, hcap'⟩ := hcap M.V M.ex.1 hMN
  obtain ⟨Y, A', π, hc, -, -⟩ := hcap' y hy
  obtain ⟨Mf, M', z', hVf, hM'V, hf', hz', hab⟩ := exists_pullback_full_module_atEveryPrime h hy hc
  have hyU : y ∈ M.V := hc.2.1
  have hπy : π y = 1 := by
    have h1 := (AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY.cap_cyc_mem_ker_atEveryPrime hc M.V.one_mem (AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY.self_cyc (1 * y * 1⁻¹))).2
    simpa using h1
  have hyab : Mf.ab y = 0 := (hab y).2 (by rw [hπy]; exact module_ab_one_atEveryPrime M')
  have hK : ∀ w ∈ WeightOneHoms₄AtEveryPrime A Mf.V, w y = 0 → ∀ v ∈ Mf.V, Mf.ab v = 0 → w v = 0 := by
    intro w hw h0 v hv hv0
    rw [hVf] at hw hv
    obtain ⟨w', a1, a2⟩ := AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY.exists_WK_descend_of_vanish_atEveryPrime hc w hw h0
    obtain ⟨U2, b1, b2⟩ := hz'
    obtain ⟨c1, c2, U3, c3, c4⟩ := a1
    have hπv : π v ∈ M'.V := by rw [hM'V]; trivial
    rw [a2 v hv]
    exact (hf' ⟨π v, hπv⟩).mp ((hab v).1 hv0) _ (AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.CU.mem_Hw_one_of_mem_WK₂_atEveryPrime A' (w := w')
      ⟨c1.mono fun _ _ => trivial, fun a _ b _ => c2 a trivial b trivial, U2 ⊓ U3, b1.inter c3,
        fun u hu a ha => ⟨(b2 u hu.1 a ha).1, (c4 u hu.2 a trivial).2⟩⟩)
  have hker : ∀ v ∈ Mf.V, Mf.ab v = 0 → M.ab v = 0 := by
    intro v hv hv0
    refine AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY.eq_zero_of_forms_eq_zero₃_atEveryPrime h.h z _ fun j => ?_
    have hw : (fun v => form (z.c j) (M.ab v)) ∈ WeightOneHoms₄AtEveryPrime A Mf.V := by
      rw [hVf]; exact AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.CU.form_coord_mem_WK_atEveryPrime A M z hz j
    refine hK _ hw ?_ v hv hv0
    show form (z.c j) (M.ab y) = 0
    rw [hdie y (hy ▸ AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY.self_cyc y)]
    simp [form]
  obtain ⟨πs, hπs⟩ := exists_linearMap_of_ker_le_atEveryPrime Mf M hVf hker
  have hU : ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
      ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U → ∀ v ∈ Mf.V, Mf.ab v = 0 → Mf.ab (A.ρ1 u v) = 0 := by
    obtain ⟨U0, hU0, halg⟩ := AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY.cap_form_rho1_equivariant_atEveryPrime hc z' hz'
    refine ⟨U0, hU0, fun u hu v hv hv0 => ?_⟩
    have hv' : v ∈ AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.CU.capPreimageSubgroupAtEveryPrime hc M'.V := by
      rw [AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.CU.mem_capPreimageSubgroup_atEveryPrime, hM'V]
      exact ⟨hVf ▸ hv, trivial⟩
    rw [hab]
    rw [hab] at hv0
    refine AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY.eq_zero_of_forms_eq_zero₃_atEveryPrime h.h z' _ fun j => ?_
    have h0 : form (z'.c j) (0 : Fin M'.h → ℤ_[p]) = 0 := by simp [form]
    have h1 := AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY.galois_smul_add (u : padicAbsGaloisGroup p) 0 0
    rw [add_zero] at h1
    have h2 : (u : padicAbsGaloisGroup p) • (0 : ℂ_[p]) = 0 := left_eq_add.mp h1
    rw [(halg u hu v hv').2 j, hv0, h0, h2, mul_zero]
  obtain ⟨zf, s, hs0, -, hzf⟩ := (h.step0 X M Mf z πs hVf hπs).2 A hz hU
  have hyf : y ∈ Mf.V := by rw [hVf]; exact hyU
  exact ⟨y, Mf, zf, s, hs0, hzf, ⟨M.ex.1, hVf.le, hy, hyf, hyab⟩, hK⟩

end

end AbsoluteGrothendieck.CrossedProductExtension.W82.Md

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W82.Md
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_third_conjugate_cusp_group_atEveryPrime (h : InAtEveryPrime p) {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) (hn : 2 ≤ X.n) (c : Fin X.n) (t : X.F)
    (C' : Subgroup X.F) : ∃ t'' : X.F, Cyc (t'' * X.x c * t''⁻¹) ≠ Cyc (t * X.x c * t⁻¹) ∧
      Cyc (t'' * X.x c * t''⁻¹) ≠ C' := by
  obtain ⟨c1, hc1⟩ : ∃ c1 : Fin X.n, c1 ≠ c := by
    haveI : Nontrivial (Fin X.n) := Fin.nontrivial_iff_two_le.mpr hn
    exact exists_ne c
  have hd : ∀ s : X.F, s * X.x c * s⁻¹ ≠ 1 := fun s => AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY.conj_ne_one_of_ne_one_atEveryPrime (AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY.cuspElement_ne_one_atEveryPrime X c)
  have descentField1 := h.cen X c t _ (AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY.self_cyc _) (hd t)
  have hu : ∀ k : ℕ, 0 < k → (t * X.x c1 * t⁻¹) ^ k ∉ Cyc (t * X.x c * t⁻¹) := fun k hk hm => by
    refine AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY.pow_other_cusp_not_mem_cyc_atEveryPrime h.h A hc1 hk ?_
    have h1 := (AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY.cyc_conj_iff t).1 hm
    rwa [conj_pow, show t⁻¹ * (t * X.x c1 ^ k * t⁻¹) * t = X.x c1 ^ k by group] at h1
  have hkf : ∀ f : X.F, f ∉ Cyc (t * X.x c * t⁻¹) → Cyc ((f * t) * X.x c * (f * t)⁻¹) ≠ Cyc (t * X.x c * t⁻¹) := by
    intro f hf he
    apply hf
    apply descentField1.2.2 f
    rw [← he, show f * (t * X.x c * t⁻¹) * f⁻¹ = (f * t) * X.x c * (f * t)⁻¹ by group]
    exact AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY.self_cyc _
  set u := t * X.x c1 * t⁻¹ with hu_def
  have hu1 : u ∉ Cyc (t * X.x c * t⁻¹) := by simpa using hu 1 one_pos
  have hu2 : u * u ∉ Cyc (t * X.x c * t⁻¹) := by simpa [pow_two] using hu 2 two_pos
  by_cases h1 : Cyc ((u * t) * X.x c * (u * t)⁻¹) = C'
  · refine ⟨u * u * t, hkf _ hu2, fun h2 => hu1 ?_⟩
    have h12 : Cyc ((u * u * t) * X.x c * (u * u * t)⁻¹) = Cyc ((u * t) * X.x c * (u * t)⁻¹) := h2.trans h1.symm
    have hcen1 := h.cen X c (u * t) _ (AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY.self_cyc _) (hd (u * t))
    have hm : u ∈ Cyc ((u * t) * X.x c * (u * t)⁻¹) := by
      apply hcen1.2.2 u
      rw [← h12, show u * ((u * t) * X.x c * (u * t)⁻¹) * u⁻¹ = (u * u * t) * X.x c * (u * u * t)⁻¹ by group]
      exact AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY.self_cyc _
    rw [show (u * t) * X.x c * (u * t)⁻¹ = u * (t * X.x c * t⁻¹) * u⁻¹ by group,
      AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY.cyc_conj_iff, show u⁻¹ * u * u = u by group] at hm
    exact hm
  · exact ⟨u * t, hkf _ hu1, h1⟩

theorem exists_mem_cyc_cusp_forms_eq_atEveryPrime {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {W : Subgroup X.F} {N : ℕ} {ci : Fin N → Fin X.n}
    {ti : Fin N → X.F} {i : Fin N} {c0 : Fin X.n} {t0 yi : X.F}
    (ha : ci i = c0 ∧ ∃ v ∈ W, ∃ s ∈ Cyc (X.x c0), t0 = v * ti i * s)
    (hyi : Cyc yi = Cyc (ti i * X.x (ci i) * (ti i)⁻¹) ⊓ W) :
    ∃ y ∈ Cyc (t0 * X.x c0 * t0⁻¹) ⊓ W, ∀ w ∈ WeightOneHoms₄AtEveryPrime A W, w y = w yi := by
  obtain ⟨rfl, v, hv, s, hs, rfl⟩ := ha
  have hyiW : yi ∈ Cyc (ti i * X.x (ci i) * (ti i)⁻¹) ⊓ W := hyi ▸ AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY.self_cyc yi
  have es : s * X.x (ci i) * s⁻¹ = X.x (ci i) := by rw [AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.S8.commute_of_mem_cyc₃ hs, mul_inv_cancel_right]
  refine ⟨v * yi * v⁻¹, ⟨?_, W.mul_mem (W.mul_mem hv hyiW.2) (W.inv_mem hv)⟩,
    fun w hw => additive_on_subgroup_map_conj hw.2.1 hv hyiW.2⟩
  rw [show v * ti i * s * X.x (ci i) * (v * ti i * s)⁻¹ =
      v * (ti i * (s * X.x (ci i) * s⁻¹) * (ti i)⁻¹) * v⁻¹ by group, es]
  exact AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY.conj_mem_cyc_conj_of_mem₄ v hyiW.1

end

end AbsoluteGrothendieck.CrossedProductExtension.W82.Md

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W82.Md
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_forms_separating_cusp_groups_atEveryPrime (h : InAtEveryPrime p) (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (hn : 2 ≤ X.n) (c c' : Fin X.n) (t t' : X.F)
    (hne : Cyc (t * X.x c * t⁻¹) ≠ Cyc (t' * X.x c' * t'⁻¹)) :
    ∃ W : Subgroup X.F, IsOpen (W : Set X.F) ∧ ∃ y ∈ Cyc (t * X.x c * t⁻¹) ⊓ W,
      ∃ y' ∈ Cyc (t' * X.x c' * t'⁻¹) ⊓ W, ∃ w ∈ WeightOneHoms₄AtEveryPrime A W, ∃ w' ∈ WeightOneHoms₄AtEveryPrime A W,
        w y = 0 ∧ w y' ≠ 0 ∧ w' y ≠ 0 ∧ w' y' = 0 := by
  classical
  obtain ⟨t'', h1, h2⟩ := exists_third_conjugate_cusp_group_atEveryPrime h A hn c t (Cyc (t' * X.x c' * t'⁻¹))
  have n12 : t * X.x c * t⁻¹ ≠ t' * X.x c' * t'⁻¹ := fun he => hne (by rw [he])
  have n13 : t * X.x c * t⁻¹ ≠ t'' * X.x c * t''⁻¹ := fun he => h1 (by rw [he])
  have n23 : t' * X.x c' * t'⁻¹ ≠ t'' * X.x c * t''⁻¹ := fun he => h2 (by rw [he])
  let T : Set X.F := {g | g * (t * X.x c * t⁻¹) * g⁻¹ = t' * X.x c' * t'⁻¹} ∪
    {g | g * (t * X.x c * t⁻¹) * g⁻¹ = t'' * X.x c * t''⁻¹} ∪
    {g | g * (t' * X.x c' * t'⁻¹) * g⁻¹ = t'' * X.x c * t''⁻¹}
  have hcj : ∀ e : X.F, Continuous fun g : X.F => g * e * g⁻¹ := fun e =>
    (continuous_id.mul continuous_const).mul continuous_inv
  have hT : IsClosed T := ((isClosed_eq (hcj _) continuous_const).union
    (isClosed_eq (hcj _) continuous_const)).union (isClosed_eq (hcj _) continuous_const)
  have h1T : (1 : X.F) ∈ Tᶜ := by
    simp only [T, Set.mem_compl_iff, Set.mem_union, Set.mem_setOf_eq, one_mul, inv_one, mul_one]
    tauto
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hT.isOpen_compl h1T
  let W : Subgroup X.F := H.toOpenSubgroup.toSubgroup
  have hWo : IsOpen (W : Set X.F) := H.toOpenSubgroup.isOpen'
  have hWT : ∀ g ∈ W, g ∉ T := fun g hg => hH hg
  obtain ⟨-, N, ci, ti, huq, hmain⟩ := h.h.cuspCondition₂ X A W hWo
  obtain ⟨i, hi, -⟩ := huq c t
  obtain ⟨i', hi', -⟩ := huq c' t'
  obtain ⟨i'', hi'', -⟩ := huq c t''
  have m1 : i ≠ i' := by
    rintro rfl
    obtain ⟨g, hg, hge⟩ := sep_idx_atEveryPrime hi hi'
    exact hWT g hg (Or.inl (Or.inl hge))
  have m2 : i ≠ i'' := by
    rintro rfl
    obtain ⟨g, hg, hge⟩ := sep_idx_atEveryPrime hi hi''
    exact hWT g hg (Or.inl (Or.inr hge))
  have m3 : i' ≠ i'' := by
    rintro rfl
    obtain ⟨g, hg, hge⟩ := sep_idx_atEveryPrime hi' hi''
    exact hWT g hg (Or.inr hge)
  obtain ⟨hcyc, -, hr⟩ := hmain (fun j => (ti j * X.x (ci j) * (ti j)⁻¹) ^
    W.relIndex (Cyc (ti j * X.x (ci j) * (ti j)⁻¹))) (fun j => rfl)
  obtain ⟨-, w, hw, hwy⟩ := hr (Pi.single i' 1 - Pi.single i'' 1) (by simp [Finset.sum_sub_distrib])
  obtain ⟨-, w', hw', hwy'⟩ := hr (Pi.single i 1 - Pi.single i'' 1) (by simp [Finset.sum_sub_distrib])
  obtain ⟨y, hy, hyw⟩ := exists_mem_cyc_cusp_forms_eq_atEveryPrime (A := A) hi (hcyc i)
  obtain ⟨y', hy', hyw'⟩ := exists_mem_cyc_cusp_forms_eq_atEveryPrime (A := A) hi' (hcyc i')
  refine ⟨W, hWo, y, hy, y', hy', w, hw, w', hw', ?_, ?_, ?_, ?_⟩
  · rw [hyw w hw, hwy i]
    simp [Pi.single_apply, m1, m2]
  · rw [hyw' w hw, hwy i']
    simp [Pi.single_apply, m3]
  · rw [hyw w' hw', hwy' i]
    simp [Pi.single_apply, m2]
  · rw [hyw' w' hw', hwy' i']
    simp [Pi.single_apply, m1.symm, m3]

end

end AbsoluteGrothendieck.CrossedProductExtension.W82.Md

end
