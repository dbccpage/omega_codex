import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaloisActionLemmas.Part05
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GrothendieckTeichmuller.Part05

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
open Polynomial
namespace EquivariantTuples

theorem eq_of_rep_of_rep₂ {X J : Type} [TopologicalSpace X] {l l2 : C(X, M J)} {h : X → J → ℂ}
    (h1 : Rep l h) (h2 : Rep l2 h) : l = l2 := by
  ext x
  obtain ⟨a, ha, e⟩ := h1 x
  obtain ⟨b, hb, e'⟩ := h2 x
  rw [e, e', Subtype.ext (ha.trans hb.symm)]

theorem rep_fg_comp₂ {X I J : Type} [TopologicalSpace X] {l : C(X, M I)} {h : X → I → ℂ}
    (h1 : Rep l h) (j : J ↪ I) : Rep ((fg j).comp l) (fun x i => h x (j i)) := fun x => by
  obtain ⟨a, ha, e⟩ := h1 x
  exact ⟨forgetConfiguration j a, funext fun i => congrFun ha (j i), by rw [ContinuousMap.comp_apply, e]; rfl⟩

theorem apply_eq_mk_of_rep {X J : Type} [TopologicalSpace X] {l : C(X, M J)} {h : X → J → ℂ}
    (h1 : Rep l h) (x : X) (a : PlaneConfiguration J) (ha : a.1 = h x) : l x = mk a := by
  obtain ⟨b, hb, e⟩ := h1 x
  rw [e, Subtype.ext (hb.trans ha.symm)]

theorem mem_paths_mk_of_cv {J : Type} {h : ℝ → J → ℂ} {r : G (M J)} (H : Cv h r) (a b : PlaneConfiguration J)
    (ha : a.1 = h 0) (hb : b.1 = h 1) : r ∈ P (mk a) (mk b) := by
  obtain ⟨γ, hγ, rfl⟩ := H
  rw [← apply_eq_mk_of_rep hγ 0 a ha, ← apply_eq_mk_of_rep hγ 1 b hb]
  exact cls_mem _

theorem eq_one_of_const_curve {J : Type} {h : ℝ → J → ℂ} {r : G (M J)} (H : Cv h r) (a : PlaneConfiguration J)
    (ha : ∀ s, a.1 = h s) : r = 1 := by
  obtain ⟨γ, hγ, rfl⟩ := H
  rw [curveClass₂, cls_congr _ (Path.refl (mk a)) fun s => apply_eq_mk_of_rep hγ s a (ha s), cls_refl]

theorem cv_profinitePathMap_cls {X J : Type} [TopologicalSpace X] {l : C(X, M J)} {h : X → J → ℂ}
    (h1 : Rep l h) {y : X} (z : Path y y) (f : ℝ → J → ℂ) (hf : ∀ s : unitInterval, h (z s) = f s) :
    Cv f (profinitePathMap l (cls z)) := by
  refine ⟨l.comp z.toContinuousMap, fun s => ?_, ?_⟩
  · obtain ⟨a, ha, e⟩ := h1 (z s)
    exact ⟨a, ha.trans (hf s), e⟩
  · rw [gmap_cls_eq_cls_map]
    exact cls_congr _ _ fun s => rfl

section
variable {K I J : Type} [Field K] (ρ : K →+* ℂ) (S : I ↪ K) (i : I) {e : ℂ}

theorem injective_eval_on_punctured_disc {g : J → K[X]} {l : C(PuncturedLine (cf ρ S), M J)}
    (hl : Rep l (fun z j => (g j).eval₂ ρ z.1)) (he : e ≠ 0)
    (hn : ∀ k ≠ i, ‖e‖ < ‖ρ (S k) - ρ (S i)‖) {w : ℂ} (hw : ‖w‖ ≤ 1) (h0 : w ≠ 0) :
    Function.Injective fun j => (g j).eval₂ ρ (ρ (S i) + e * w) := by
  have hx : ρ (S i) + e * w ∉ Set.range (cf ρ S).1 := by
    rintro ⟨k, hk⟩
    have hk' : ρ (S k) - ρ (S i) = e * w := by
      change ρ (S k) = _ at hk
      rw [hk]; ring
    by_cases hki : k = i
    · rw [hki, sub_self] at hk'
      exact mul_ne_zero he h0 hk'.symm
    · have := hn k hki
      rw [hk', norm_mul] at this
      nlinarith [norm_nonneg e]
  obtain ⟨a, ha, -⟩ := hl ⟨_, hx⟩
  have := a.2
  rwa [ha] at this

theorem continuous_eval_affine (p : K[X]) : Continuous fun w : ℂ => p.eval₂ ρ (ρ (S i) + e * w) :=
  (p.continuous_eval₂ ρ).comp (by fun_prop)

theorem exists_cv_radial {g : J → K[X]} {l : C(PuncturedLine (cf ρ S), M J)}
    (hl : Rep l (fun z j => (g j).eval₂ ρ z.1)) (he : e ≠ 0)
    (hn : ∀ k ≠ i, ‖e‖ < ‖ρ (S k) - ρ (S i)‖)
    (hb : Function.Injective fun j => (g j).eval (S i)) :
    ∃ r, Cv (fun s j => (g j).eval₂ ρ (ρ (S i) + e * (1 - s))) r := by
  have hi : ∀ s : unitInterval,
      Function.Injective fun j => (g j).eval₂ ρ (ρ (S i) + e * (1 - ((s : ℝ) : ℂ))) := by
    intro s
    by_cases h0 : (1 - ((s : ℝ) : ℂ)) = 0
    · simp only [h0, mul_zero, add_zero, eval₂_at_apply]
      exact ρ.injective.comp hb
    · refine injective_eval_on_punctured_disc ρ S i hl he hn ?_ h0
      have : (1 - ((s : ℝ) : ℂ)) = ((1 - s : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [s.2.1, s.2.2]
  have hc : Continuous fun (s : unitInterval) (j : J) =>
      (g j).eval₂ ρ (ρ (S i) + e * (1 - ((s : ℝ) : ℂ))) :=
    continuous_pi fun j => (continuous_eval_affine ρ S i (g j)).comp (by fun_prop)
  exact ⟨_, mk.comp ⟨fun s => ⟨_, hi s⟩, hc.subtype_mk _⟩, fun s => ⟨⟨_, hi s⟩, rfl, rfl⟩, rfl⟩

theorem arc_of_sub_eq_X_sub_C_pow_mul {g : Option J → K[X]} {l : C(PuncturedLine (cf ρ S), M (Option J))}
    (hl : Rep l (fun z j => (g j).eval₂ ρ z.1)) (he : e ≠ 0)
    (hn : ∀ k ≠ i, ‖e‖ < ‖ρ (S k) - ρ (S i)‖)
    (hb : Function.Injective fun j => (g (some j)).eval (S i)) (u : J) (k : ℕ) (q : K[X])
    (hq : q.eval (S i) ≠ 0) (hk : g none - g (some u) = (X - C (S i)) ^ k * q) :
    Arc (fun w o => (g o).eval₂ ρ (ρ (S i) + e * w)) u k where
  cont := (continuous_pi fun o => continuous_eval_affine ρ S i (g o)).continuousOn
  inj z hz h0 := injective_eval_on_punctured_disc ρ S i hl he hn (by simpa using hz) h0
  inj0 := by
    simp only [mul_zero, add_zero, eval₂_at_apply]
    exact ρ.injective.comp hb
  ord := by
    refine ⟨fun w => e ^ k * q.eval₂ ρ (ρ (S i) + e * w),
      (continuous_const.mul (continuous_eval_affine ρ S i q)).continuousOn, ?_, fun z _ => ?_⟩
    · simp only [mul_zero, add_zero, eval₂_at_apply]
      exact mul_ne_zero (pow_ne_zero _ he) ((map_ne_zero ρ).2 hq)
    · rw [← eval₂_sub, hk, eval₂_mul, eval₂_pow, eval₂_sub, eval₂_X, eval₂_C]
      ring
end

theorem exists_eq_X_sub_C_pow_mul_of_eval_eq_zero {K : Type} [Field K] {p : K[X]} {x : K} (hp : p ≠ 0) (hx : p.eval x = 0) :
    ∃ (k : ℕ) (q : K[X]), 0 < k ∧ q.eval x ≠ 0 ∧ p = (X - C x) ^ k * q := by
  obtain ⟨q, h1, h2⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp x
  exact ⟨_, q, (rootMultiplicity_pos hp).2 hx, fun h => h2 (dvd_iff_isRoot.2 h), h1⟩

theorem Ov_mul_left {B : Fam} {I J : Type} {j : J ↪ I} {a : M I} {c : G (M I)} {c' : G (M J)}
    (h : GaugeLiesOver B j a c c') (d : G (M I)) : GaugeLiesOver B j a (d * c) (profinitePathMap (fg j) d * c') := by
  intro g hg
  have := h g hg
  simp only [tr] at this ⊢
  calc _ = profinitePathMap (fg j) (d * (c * B I g * c⁻¹) * d⁻¹) := by congr 1; group
    _ = _ := by rw [map_mul, map_mul, map_inv, this]; group

theorem apply_eq_pt_of_rep_eval {K I J : Type} [Field K] (ρ : K →+* ℂ) {S : I ↪ K} {g : J → K[X]}
    {l : C(PuncturedLine (cf ρ S), M J)} (hl : Rep l (fun z j => (g j).eval₂ ρ z.1)) {u : K}
    {y : PuncturedLine (cf ρ S)} (hy : y.1 = ρ u) {a : J ↪ K} (ha : ∀ j, a j = (g j).eval u) :
    l y = pt ρ a :=
  apply_eq_mk_of_rep hl y (cf ρ a) (funext fun j => by
    change ρ (a j) = _
    rw [hy, eval₂_at_apply, ha])

theorem exists_embedding_eq_eval_of_Rep {K I J : Type} [Field K] (ρ : K →+* ℂ) {S : I ↪ K} {g : J → K[X]}
    {l : C(PuncturedLine (cf ρ S), M J)} (hl : Rep l (fun z j => (g j).eval₂ ρ z.1)) {u : K}
    {y : PuncturedLine (cf ρ S)} (hy : y.1 = ρ u) : ∃ a : J ↪ K, ∀ j, a j = (g j).eval u := by
  obtain ⟨a, ha, -⟩ := hl y
  refine ⟨⟨fun j => (g j).eval u, fun j k h => a.2 ?_⟩, fun _ => rfl⟩
  simp only [ha, hy, eval₂_at_apply]
  exact congrArg ρ h

def gaugeMovedToCentre (B : Fam) {K I J : Type} [Field K] (ι σ : K →+* ℂ) (γ : GaugeType K) (S : I ↪ K) (i : I)
    (e : ℂ) (u : K) (c : G (PuncturedLine (cf σ S))) (b : J ↪ K) (g : J → K[X]) : Prop :=
  ∀ (a : J ↪ K), (∀ j, a j = (g j).eval u) →
  ∀ (l' : C(PuncturedLine (cf σ S), M J)), Rep l' (fun z j => (g j).eval₂ σ z.1) → ∀ r r',
    Cv (fun s j => (g j).eval₂ ι (ι (S i) + e * (1 - s))) r →
    Cv (fun s j => (g j).eval₂ σ (σ (S i) + e * (1 - s))) r' →
    mv B (profinitePathMap l' c * γ J a) r r' = γ J b

theorem gaugeMovedToCentre_C (B : Fam) {K I J : Type} [Field K] (ι σ : K →+* ℂ) (γ : GaugeType K) (S : I ↪ K)
    (i : I) (e : ℂ) (u : K) (c : G (PuncturedLine (cf σ S))) (b : J ↪ K) :
    gaugeMovedToCentre B ι σ γ S i e u c b (fun j => C (b j)) := by
  intro a ha l' hl' r r' hr hr'
  obtain rfl : a = b := by ext j; simp [ha]
  rw [eq_one_of_const_curve hr (cf ι a) fun s => by simp only [eval₂_C]; rfl,
    eq_one_of_const_curve hr' (cf σ a) fun s => by simp only [eval₂_C]; rfl,
    gmap_eq_one_of_const l' (pt σ a) fun x => apply_eq_mk_of_rep hl' x _ (by simp only [eval₂_C]; rfl)]
  simp [mv]

theorem gauge_transport_step (rp : RootsDescendAlongEmbedding) (lim : GaugeAtArcLimit) {m : ProfiniteInt₃} {B : Fam} (sys : Sys m B) {K : Type} [Field K]
    {ι σ : K →+* ℂ} {E : Fam} {γ : GaugeType K} (hγ : IsCompatibleGauge ι σ B γ) (gv : IsGaugeBetween ι B E γ)
    {I J : Type} [Finite I] [Finite J] {S : I ↪ K} {i : I} {e : ℂ} (he : e ≠ 0)
    (hn : ∀ k ≠ i, ‖e‖ < ‖ι (S k) - ι (S i)‖) (hn' : ∀ k ≠ i, ‖e‖ < ‖σ (S k) - σ (S i)‖)
    {u : K} (hu : ι u = ι (S i) + e) (hu' : σ u = σ (S i) + e)
    {y : PuncturedLine (cf ι S)} {y' : PuncturedLine (cf σ S)} (hy : y.1 = ι u) (hy' : y'.1 = σ u)
    {z : Path y y} {z' : Path y' y'}
    (hz : ∀ s : unitInterval, (z s).1 = ι (S i) + e * unitCirclePoint₂ s ∧ (z' s).1 = σ (S i) + e * unitCirclePoint₂ s)
    {c : G (PuncturedLine (cf σ S))} (hc : c ∈ ProfiniteFundamentalGroup y')
    (hE : E _ (profinitePathMap (inc _) (cls z)) = profinitePathMap (inc _) (c⁻¹ * lp (cls z') m * c))
    (b : J ↪ K) (g : Option J → K[X]) (col : Col S g) (qs : IsEquivariantTuple ι σ E S g) (v : J)
    (j : J ↪ Option J) (hj : j v = none) (hj' : ∀ k ≠ v, j k = some k)
    (hb : ∀ k, (g (some k)).eval (S i) = b k) (hb0 : (g none).eval (S i) = b v)
    (H : gaugeMovedToCentre B ι σ γ S i e u c b (fun k => g (j k))) :
    gaugeMovedToCentre B ι σ γ S i e u c b (fun k => g (some k)) := by
  intro a1 ha1 l1 hl1 r1 r1' hr1 hr1'
  obtain ⟨l, hl⟩ := (rp K ι I _ S g).1 col
  obtain ⟨l', hl'⟩ := (rp K σ I _ S g).1 col
  obtain ⟨a, ha⟩ := exists_embedding_eq_eval_of_Rep ι hl hy
  obtain rfl : a1 = Function.Embedding.some.trans a := by
    ext k; exact (ha1 k).trans (ha (some k)).symm
  obtain rfl : l1 = (fg Function.Embedding.some).comp l' := eq_of_rep_of_rep₂ hl1 (rep_fg_comp₂ hl' _)
  have hbi : Function.Injective fun k => (g (some k)).eval (S i) := by
    simp only [hb]; exact b.injective
  have hbj : Function.Injective fun k => (g (j k)).eval (S i) := by
    have : (fun k => (g (j k)).eval (S i)) = b := funext fun k => by
      by_cases h : k = v
      · rw [h, hj, hb0]
      · rw [hj' k h, hb]
    rw [this]; exact b.injective
  obtain ⟨r2, hr2⟩ := exists_cv_radial ι S i (g := fun k => g (j k)) (rep_fg_comp₂ hl j) he hn hbj
  obtain ⟨r2', hr2'⟩ := exists_cv_radial σ S i (g := fun k => g (j k)) (rep_fg_comp₂ hl' j) he hn' hbj
  rw [← H (j.trans a) (fun k => ha (j k)) _ (rep_fg_comp₂ hl' j) r2 r2' hr2 hr2']
  obtain ⟨k, q, hk, hq, hkq⟩ := exists_eq_X_sub_C_pow_mul_of_eval_eq_zero (p := g none - g (some v)) (x := S i)
    (sub_ne_zero.2 (col none (some v) (by simp)).1) (by rw [eval_sub, hb0, hb, sub_self])
  have e1 : l y = pt ι a := apply_eq_pt_of_rep_eval ι hl hy ha
  have e2 : l' y' = pt σ a := apply_eq_pt_of_rep_eval σ hl' hy' ha
  have hd : profinitePathMap l' c ∈ P (pt σ a) (pt σ a) := e2 ▸ P.map l' (mem_Pi.1 hc)
  have hm : ∀ n : J ↪ Option J, profinitePathMap ((fg n).comp l') c * γ J (n.trans a) ∈
      P (fg n (pt ι a)) (fg n (pt σ a)) := fun n => by
    rw [profinitePathMap_comp]
    exact P.mul (P.map (fg n) hd) (hγ.mem J (n.trans a))
  have ho : ∀ n : J ↪ Option J, GaugeLiesOver B n (pt ι a) (profinitePathMap l' c * γ _ a)
      (profinitePathMap ((fg n).comp l') c * γ J (n.trans a)) := fun n => by
    rw [profinitePathMap_comp]
    exact Ov_mul_left (hγ.gaugeLiesOverRestrict _ J n a) _
  have hz' : lp (cls z') m ∈ ProfiniteFundamentalGroup y' := by
    have h1 : cls z' ∈ ProfiniteFundamentalGroup y' := mem_Pi.2 (cls_mem _)
    have h2 := PadicSections.GrothendieckTeichmullerTheory.K.profinitePow_mem_of_isClosed (ProfiniteFundamentalGroup y') (Subgroup.isClosed_topologicalClosure _) h1 m
    exact mul_mem (mul_mem h2 h2) h1
  have h1 := qs l l' hl hl' u u y y y' y' hy hy hy' hy' _ (cls_mem z) _
    (mem_Pi.1 (mul_mem (mul_mem (inv_mem hc) hz') hc)) hE
  rw [gv _ a a _ (e1 ▸ P.map l (cls_mem z)), map_mul, map_mul, map_inv, PadicSections.GrothendieckTeichmullerTheory.K.lp_map] at h1
  refine lim m B sys J v k _ _ j (cf ι a) (cf σ a) (profinitePathMap l' c * γ _ a) (profinitePathMap l (cls z))
    (profinitePathMap l' (cls z')) _ _ r1 r2 r1' r2' hk (arc_of_sub_eq_X_sub_C_pow_mul ι S i hl he hn hbi v k q hq hkq)
    (arc_of_sub_eq_X_sub_C_pow_mul σ S i hl' he hn' hbi v k q hq hkq) hj hj' ?_ ?_ (P.mul hd (hγ.mem _ a))
    (cv_profinitePathMap_cls hl z _ fun s => by rw [(hz s).1]) (cv_profinitePathMap_cls hl' z' _ fun s => by rw [(hz s).2]) ?_
    (hm _) (ho _) (hm _) (ho _) hr1 hr1' hr2 hr2'
  · funext o
    change ι (a o) = _
    rw [mul_one, ← hu, eval₂_at_apply, ha]
  · funext o
    change σ (a o) = _
    rw [mul_one, ← hu', eval₂_at_apply, ha]
  · simp only [tr] at h1 ⊢
    calc _ = profinitePathMap l' c * (γ _ a * B _ (profinitePathMap l (cls z)) * (γ _ a)⁻¹) * (profinitePathMap l' c)⁻¹ := by group
      _ = _ := by rw [h1]; group

theorem fundamentalGroupAction_third_holds : FZ := by
  classical
  intro _ rp ge lim m B sys K _ ι σ E pre I J _ _ S i h ε hb adm hn y y' z z' hz c hc hE l' hl'
    r r' hr hr'
  obtain ⟨γ, hγ, gv⟩ := (ge m B sys K ι σ).2 E pre
  have : CharZero K := ι.charZero
  have hu : ∀ ρ : K →+* ℂ, ρ (S i + ε) = ρ (S i) + ε := fun ρ => by rw [map_add, map_ratCast]
  have hy : y.1 = ι (S i + ε) := by
    have := (hz 0).1
    rw [z.source] at this
    simpa [unitCirclePoint₂] using this
  have hy' : y'.1 = σ (S i + ε) := by
    have := (hz 0).2
    rw [z'.source] at this
    simpa [unitCirclePoint₂] using this
  have he : (ε : ℂ) ≠ 0 := fun h0 => y.2 ⟨i, by rw [hy, hu, h0, add_zero]; rfl⟩
  set b : J ↪ K := ⟨_, hb⟩ with hbd
  have hbv : ∀ j, (h j).eval (S i) = b j := fun _ => rfl
  have key : ∀ t : Finset J, gaugeMovedToCentre B ι σ γ S i ε (S i + ε) c b
      (fun j => if j ∈ t then h j else C (b j)) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using gaugeMovedToCentre_C B ι σ γ S i ε (S i + ε) c b
    | insert v t hv ih =>
      by_cases hc0 : h v = C (b v)
      · convert ih using 2 with j
        by_cases hj : j = v
        · simp [hj, hc0]
        · simp [hj]
      let g : Option J → K[X] := fun o =>
        o.elim (C (b v)) (fun j => if j ∈ insert v t then h j else C (b j))
      have gb : ∀ k, (g (some k)).eval (S i) = b k := fun k => by
        simp only [g, Option.elim]
        split_ifs
        · rfl
        · exact eval_C
      have g0 : (g none).eval (S i) = b v := eval_C
      have gn : ∀ k, g none ≠ g (some k) := fun k e => by
        obtain rfl : v = k := b.injective (by rw [← g0, ← gb, e])
        exact hc0 (by simpa [g] using e.symm)
      have gi : Function.Injective g := by
        rintro (_ | k) (_ | n) e
        · rfl
        · exact (gn n e).elim
        · exact (gn k e.symm).elim
        · exact congrArg some (b.injective (by rw [← gb, ← gb, e]))
      obtain ⟨col, qs⟩ := adm _ g gi (by
        rintro (_ | k)
        · exact ⟨v, Or.inr rfl⟩
        · refine ⟨k, ?_⟩
          simp only [g, Option.elim]
          split_ifs
          · exact Or.inl rfl
          · exact Or.inr rfl)
      let j : J ↪ Option J := ⟨fun k => if k = v then none else some k, fun k n e => by
        dsimp only at e
        split_ifs at e with h1 h2
        · exact h1.trans h2.symm
        · exact Option.some.inj e⟩
      have hj : j v = none := if_pos rfl
      have hj' : ∀ k ≠ v, j k = some k := fun k hk => if_neg hk
      refine gauge_transport_step rp lim sys hγ gv he (fun k hk => (hn k hk).1) (fun k hk => (hn k hk).2)
        (hu ι) (hu σ) hy hy' hz hc hE b g col qs v j hj hj' gb g0 ?_
      convert ih using 2 with k
      by_cases hk : k = v
      · rw [hk, hj, if_neg hv]; rfl
      · rw [hj' k hk]; simp [g, hk]
  have := Fintype.ofFinite J
  have H := key Finset.univ
  simp only [Finset.mem_univ, if_true] at H
  obtain ⟨a, ha⟩ := exists_embedding_eq_eval_of_Rep σ hl' hy'
  have h1 := H a ha l' hl' r r' hr hr'
  have hm : r ∈ P (pt ι a) (pt ι b) := by
    refine mem_paths_mk_of_cv hr (cf ι a) (cf ι b) (funext fun j => ?_) (funext fun j => ?_)
    · change ι (a j) = _
      rw [Complex.ofReal_zero, sub_zero, mul_one, ← hu, eval₂_at_apply, ha]
    · change ι (b j) = _
      rw [Complex.ofReal_one, sub_self, mul_zero, add_zero, eval₂_at_apply, hbv]
  rw [gv J a b r hm, ← h1, tr, mv]
  group

end EquivariantTuples
end PadicSections.GrothendieckTeichmullerTheory
