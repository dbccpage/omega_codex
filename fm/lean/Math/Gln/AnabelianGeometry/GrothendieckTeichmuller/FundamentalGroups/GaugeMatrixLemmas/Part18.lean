import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrixLemmas.Part19

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups

namespace PadicSections.GrothendieckTeichmullerTheory.R

private theorem dk1 {K : Type} {a b : X K} {t : K → Fin 2 → ℤ} :
    IsDeckRelated a b 1 1 t ↔ a.1.1 = b.1.1 ∧ ∀ i, b.1.2 i = a.1.2 i + (2 : ℝ) • rv (t i) := by
  have e : ∀ i, (fun k => ((2 * t i k : ℤ) : ℝ)) = (2 : ℝ) • rv (t i) := fun i => by
    funext k; simp [rv]
  have g : G2 1 := fun i j => by simp
  simp only [IsDeckRelated, e, g, one_smul, rowMul_one, true_and, Pi.one_apply, Units.val_one, Int.cast_one]

private theorem w_eq (e : El) {K : Type} [Finite K] {a b c d : X K} (p : Path a b) (q : Path c d)
    (h : ∀ r, ∃ g s t, IsDeckRelated (p r) (q r) g s t) : e.w (cls p) = e.w (cls q) := by
  unfold El.w
  rw [gmap_cls_eq_cls_map, gmap_cls_eq_cls_map]
  exact cls_congr _ _ fun r => (e.cov.fib K _ _).2 (h r)

private theorem up {K : Type} {z x1 y : X K} {t : K → Fin 2 → ℤ} (h : IsDeckRelated z x1 1 1 t)
    (p : Path z y) : ∃ (y1 : X K) (p1 : Path x1 y1), ∀ a, IsDeckRelated (p a) (p1 a) 1 1 t := by
  let f : C(unitInterval, X K) :=
    ⟨fun a => ⟨((p a).1.1, fun i => (p a).1.2 i + (2 : ℝ) • rv (t i)), ok_add_two_smul_rv t (p a).2⟩, by fun_prop⟩
  have h0 : f 0 = x1 := by
    rw [dk1] at h
    refine Subtype.ext (Prod.ext ?_ (funext fun i => ?_))
    · simpa [f] using h.1
    · simpa [f] using (h.2 i).symm
  exact ⟨f 1, ⟨f, h0, rfl⟩, fun a => dk1.2 ⟨rfl, fun _ => rfl⟩⟩

private theorem key (l : BaseFacts) (e : El) {K : Type} [Finite K] (L : ℕ) {z x x1 x' : X K} {t}
    (σ : Path x' x) (hd : IsDeckRelated z x1 1 1 t) (hL : Odd L)
    (hx : ∀ i, (L : ℝ) • x.1.2 i = (2 : ℝ) • rv (t i))
    (hσ : ∀ r, (σ r).1.1 = z.1.1 ∧ (σ r).1.2 = x.1.2 + ((1 - (r : ℝ)) / L) • z.1.2)
    {y : X K} (p : Path z y) {g s} (hy : IsDeckRelated z y g s 0) (hp : ∀ a, HasFreeRayToOrigin (p a)) (u : K → Fin 2 → ℤ)
    (hu : ∀ i, x.1.2 i = ((s i : ℤ) : ℝ) • rm (x.1.2 i) g + fun k => ((2 * u i k : ℤ) : ℝ)) :
    ∃ b, (e.w (cls p), b) ∈ e.DivisionRelation L x1 x' ∧
      e.IsModuliLoopAtRest (fun a => (p a).1.1) x (e.w (cls σ) * b * (e.w (cls σ))⁻¹) := by
  have h0 : (L : ℝ) ≠ 0 := by exact_mod_cast hL.pos.ne'
  let F : C(unitInterval × unitInterval, X K) :=
    ⟨fun q => ⟨((p q.2).1.1, x.1.2 + ((1 - (q.1 : ℝ)) / L) • (p q.2).1.2),
      admissible_add_smul_of_torsion L hL x _ t (hp q.2) hx q.1⟩, by fun_prop⟩
  have hs : ∀ r, σ r = F (r, 0) := fun r => by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · simpa [F] using (hσ r).1
    · simpa [F] using (hσ r).2
  let p' : Path x' (F (0, 1)) :=
    ⟨⟨fun a => F (0, a), by fun_prop⟩, (hs 0).symm.trans σ.source, rfl⟩
  let J : Path x (F (1, 1)) :=
    ⟨⟨fun a => F (1, a), by fun_prop⟩, (hs 1).symm.trans σ.target, rfl⟩
  let σ' : Path (F (0, 1)) (F (1, 1)) := ⟨⟨fun a => F (a, 1), by fun_prop⟩, rfl, rfl⟩
  have sq := cls_mul_eq_of_square l F p' J σ σ' (fun _ => rfl) (fun _ => rfl) hs (fun _ => rfl)
  have dk : ∀ r, IsDeckRelated (σ r) (F (r, 1)) g s u := fun r => by
    refine ⟨hy.1, ?_, fun i => funext fun k => ?_⟩
    · rw [(hσ r).1]; simpa [F] using hy.2.1
    · have e1 := congrFun (hu i) k
      have e2 := congrFun (hy.2.2 i) k
      rw [(hσ r).2]
      simp only [F, ContinuousMap.coe_mk, Path.target, rm, vecMul, dotProduct, Fin.sum_univ_two,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.map_apply, Pi.zero_apply, mul_zero,
        Int.cast_zero] at e1 e2 ⊢
      linear_combination e1 + ((1 - (r : ℝ)) / L) * e2
  have hw : e.w (cls σ) = e.w (cls σ') := w_eq e _ _ fun r => ⟨_, _, _, dk r⟩
  have hW : ∀ r, e.Wm K (F (r, 1)) = e.Wm K (σ r) := fun r =>
    ((e.cov.fib K _ _).2 ⟨_, _, _, dk r⟩).symm
  obtain ⟨y1, p1, h1⟩ := up hd p
  refine ⟨e.w (cls p'), subset_closure ⟨y1, _, p1, p', fun a => ?_, by rw [hW, σ.source], ?_⟩,
    _, J, fun a => ⟨rfl, ?_⟩, by rw [hW, σ.target], ?_⟩
  · obtain ⟨a1, a2⟩ := dk1.1 (h1 a)
    refine ⟨a1.symm, funext fun i => ?_⟩
    rw [a2, ← hx i]
    change _ = (L : ℝ) • (x.1.2 i + ((1 - (0 : ℝ)) / L) • (p a).1.2 i)
    rw [smul_add, smul_smul, mul_div_cancel₀ _ h0, add_comm, sub_zero, one_smul]
  · rw [w_eq e p p1 fun r => ⟨_, _, _, h1 r⟩]
  · change x.1.2 + ((1 - (1 : ℝ)) / L) • (p a).1.2 = _
    simp
  · have := congrArg (profinitePathMap (e.Wm K)) sq
    rw [map_mul, map_mul] at this
    rw [mul_inv_eq_iff_eq_mul]
    nth_rewrite 1 [hw]
    exact this.symm

theorem gaugeMatrix_seventh_lemma (l : BaseFacts) (hRL1 : DivisionIsGraph) (hQL0 : DivisionClosedGroup) (hD0 : D0) (hD1 : D1) (hK0 : K0) (hK4 : K4) :
    T4 := by
  intro e K _ L z x x1 x' t σ hz hd hs hx hσ
  have h0 : (L : ℝ) ≠ 0 := by exact_mod_cast hs.1.pos.ne'
  have cV : IsClosed (e.DivisionRelation L x1 x') := isClosed_closure
  have cf : Continuous fun q : G (MM K) × G (MM K) => e.w (cls σ) * q.2 * (e.w (cls σ))⁻¹ := by
    fun_prop
  apply Set.Subset.antisymm
  · have cD : IsClosed (e.AuxiliaryModuliSubset z) := isClosed_closure
    have cc := (((cV.inter (cD.preimage continuous_fst)).isCompact).image cf).isClosed
    refine (closure_minimal ?_ cc).trans ?_
    · rintro q ⟨γ, y, p, hp, hW, rfl⟩
      obtain ⟨g, s, u, hk⟩ := (e.cov.fib K x y).1 hW.symm
      obtain ⟨h, hh, -⟩ := (hK0 e K).1 g s 0 hk.1
      obtain ⟨p0, hp0⟩ := (hD0 K).2.2.1 z (h z) hz ((hD0 K).2.1 _ _ g s (hh z) hz)
      have hxz : x.1.1 = z.1.1 := by simpa using (hσ 1).1
      let f : C(unitInterval, X K) := ⟨fun a => ⟨((p a).1.1, (p0 a).1.2), (p0 a).2⟩, by fun_prop⟩
      have f0 : f 0 = z := Subtype.ext (Prod.ext (by simpa [f] using hxz) (by simp [f]))
      have f1 : f 1 = h z := Subtype.ext (Prod.ext (by
        simpa [f] using smul_left_cancel g (hk.2.1.symm.trans (hxz.trans (hh z).2.1)))
        (by simp [f]))
      have hy2 : y.1.2 = x.1.2 := by simpa using (hp 1).2
      obtain ⟨b, hb, y2, p2, hp2, -, e2⟩ := key l e L σ hd hs.1 hx hσ ⟨f, f0, f1⟩ (hh z)
        (fun a => hp0 a) u (fun i => (congrFun hy2 i).symm.trans (hk.2.2 i))
      refine ⟨_, ⟨hb, subset_closure ⟨_, ⟨f, f0, f1⟩, g, s, hh z, fun a => hp0 a, rfl⟩⟩, e2.trans ?_⟩
      exact congrArg e.w (cls_congr _ _ fun a =>
        Subtype.ext (Prod.ext (hp2 a).1 ((hp2 a).2.trans (hp a).2.symm)))
    · rintro _ ⟨q, ⟨h1, h2⟩, rfl⟩
      exact ⟨q.1, h2, q.2, h1, rfl⟩
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨gr, im, -⟩ := hRL1 e K L x1 x' hs.1 hs.2.1 hs.2.2
    have cJ : IsClosed (e.ModuliLoopsAtRest x) := isClosed_closure
    have cc := (((cV.inter (cJ.preimage cf)).isCompact).image continuous_fst).isClosed
    have ha2 : a ∈ Prod.fst '' e.DivisionRelation L x1 x' := ⟨_, hb, rfl⟩
    rw [im] at ha2
    obtain ⟨Γ, hΓ, le⟩ := (hD1 e K z hz).1
    rw [(e.cov.fib K z x1).2 ⟨_, _, _, hd⟩] at le
    have hn : ∀ᶠ y in nhdsWithin a (ProfiniteFundamentalGroup (e.Wm K x1)),
        ∀ i k, (L : ProfiniteIntegerRing₂) ∣ e.om x1 i y (.inr ()) (.inl k) := by
      refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun k => ?_
      have c1 : Continuous fun A : M3 => A (.inr ()) (.inl k) := by fun_prop
      exact (c1.continuousAt.comp_continuousWithinAt ((e.omega_compatibility K x1 i).1 a ha2.1)).eventually
        ((isOpen_profinite_multiples L hs.1.pos).mem_nhds (ha2.2 i k))
    suffices h : a ∈ closure _ by
      obtain ⟨q, ⟨h1, h2⟩, rfl⟩ := cc.closure_subset h
      rw [gr q.1 b q.2 hb h1]; exact h2
    rw [eventually_nhdsWithin_iff] at hn
    refine mem_closure_iff_frequently.2
      (((mem_closure_iff_frequently.1 ha).and_eventually hn).mono ?_)
    rintro q ⟨hq, hq2⟩
    have hq3 := hq2 (le (by rw [← SetLike.mem_coe, ← hΓ]; exact subset_closure hq))
    obtain ⟨y, p, g, s, hy, hp, rfl⟩ := hq
    obtain ⟨y1, p1, h1⟩ := up hd p
    have h11 := dk1.1 (h1 1)
    rw [p.target, p1.target] at h11
    have hd' := dk1.1 hd
    have dk : IsDeckRelated x1 y1 g s fun i k => t i k - s i * (t i 0 * g.1 0 k + t i 1 * g.1 1 k) := by
      refine ⟨hy.1, by rw [← hd'.1, ← h11.1, hy.2.1], fun i => funext fun k => ?_⟩
      rw [h11.2, hd'.2, hy.2.2]
      simp only [rm, rv, vecMul, dotProduct, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.map_apply, Pi.zero_apply]
      push_cast; ring
    have dv : ∀ i k, (L : ℤ) ∣ t i k - s i * (t i 0 * g.1 0 k + t i 1 * g.1 1 k) := fun i k => by
      have := hq3 i k
      rw [w_eq e p p1 fun r => ⟨_, _, _, h1 r⟩, El.w, e.auxiliaryActionDatum K _ _ p1 _ _ _ i dk] at this
      have h2 := int_dvd_of_profinite_dvd L _ this
      have cop : IsCoprime (L : ℤ) 2 := by
        obtain ⟨m, hm⟩ := hs.1
        exact ⟨1, -m, by rw [hm]; push_cast; ring⟩
      exact cop.dvd_of_dvd_mul_left h2
    choose u hu using dv
    obtain ⟨b', hb', hJ⟩ := key l e L σ hd hs.1 hx hσ p hy hp u fun i => funext fun k => by
      have e1 := congrArg (Int.cast : ℤ → ℝ) (hu i k)
      have e2 := congrFun (hx i) k
      have e3 := congrFun (hx i) 0
      have e4 := congrFun (hx i) 1
      apply mul_left_cancel₀ h0
      simp only [rm, rv, vecMul, dotProduct, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.map_apply] at e2 e3 e4 ⊢
      push_cast at e1 ⊢
      linear_combination e2 + 2 * e1 - (((s i : ℤ) : ℝ) * ((g.1 0 k : ℤ) : ℝ)) * e3 -
        (((s i : ℤ) : ℝ) * ((g.1 1 k : ℤ) : ℝ)) * e4
    exact ⟨_, ⟨hb', subset_closure ⟨_, hJ⟩⟩, rfl⟩

end PadicSections.GrothendieckTeichmullerTheory.R
