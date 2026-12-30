import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Fractions.Idempotents
noncomputable section
open Filter Topology
set_option linter.unusedSectionVars false
namespace ArtinSoluble.C.Rec.Disc
variable {p : ℕ} [Fact p.Prime] {ι κ X Y V V' : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [TopologicalSpace V] [TopologicalSpace V'] {D : Disc p ι X} {P f : ι → X → ℂ_[p]} {v : V → X}
  {Ψ Ψ' : V → ℂ_[p]} {e e' g u u' w w' : X → ℂ_[p]} {α : M p ι}

namespace ReciprocityFractions
variable (D f) in
def IsSeparableRootModulo (e : X → ℂ_[p]) : Prop := ∃ s : Finset ℂ_[p], (fun x => ∏ c ∈ s, (e x - c)) ∈ D.ideal f

theorem IsSeparableRootModulo.erase (h : IsSeparableRootModulo D f e) (he : e ∈ D.hol) (a : ℂ_[p]) :
    ∃ s : Finset ℂ_[p], a ∉ s ∧ (∏ c ∈ s, (e - fun _ => c)) * (e - fun _ => a) ∈ D.ideal f := by
  classical
  obtain ⟨s, h⟩ := h
  by_cases k : a ∈ s
  · exact ⟨s.erase a, by simp, ofEq h (by rw [s.prod_erase_mul (fun c => e - fun _ => c) k]; ext; simp)⟩
  · exact ⟨s, k, ofEq (lmul (sub_mem he (cmem a)) h) (by ext; simp [mul_comm])⟩

theorem sepa_iff_forall_isMaximal (he : e ∈ D.hol) :
    IsSeparableRootModulo D f e ↔ ∀ m : Ideal D.hol, m.IsMaximal → ∃ c, ∃ t ∉ m, t.1 * (e - fun _ => c) ∈ D.ideal f := by
  classical
  let l (c : ℂ_[p]) : D.hol := ⟨_, sub_mem he (cmem c)⟩
  refine ⟨fun h m hm => ?_, fun h => ?_⟩
  · obtain ⟨a, ha⟩ : ∃ a, ∀ c, l c ∈ m → c = a := by
      by_contra! H
      obtain ⟨a, ha, -⟩ := H 0
      obtain ⟨b, hb, ab⟩ := H a
      refine hm.ne_top (m.eq_top_of_unit_mem _ ⟨_, cmem (b - a)⁻¹⟩ (m.sub_mem ha hb) ?_)
      ext x; simp [l, sub_ne_zero.2 ab]
    obtain ⟨s, as, hs⟩ := h.erase he a
    refine ⟨a, ∏ c ∈ s, l c, fun h => ?_, by rwa [SubmonoidClass.coe_finset_prod]⟩
    obtain ⟨c, cs, hc⟩ := hm.isPrime.prod_mem_iff.1 h
    exact as (ha c hc ▸ cs)
  · let J : Ideal D.hol :=
      { carrier := {t | ∀ᶠ s : Finset ℂ_[p] in atTop, t.1 * ∏ c ∈ s, (l c).1 ∈ D.ideal f}
        zero_mem' := by simp
        add_mem' := fun a b => (a.and b).mono fun _ h => ofEq (add_mem h.1 h.2) (add_mul _ _ _)
        smul_mem' := fun c _ a => a.mono fun _ h => ofEq (lmul c.2 h) (mul_assoc _ _ _) }
    have : J = ⊤ := by
      by_contra H
      obtain ⟨m, hm, le⟩ := J.exists_le_maximal H
      obtain ⟨c, t, tm, ht⟩ := h m hm
      refine tm (le ((eventually_ge_atTop {c}).mono fun s hs => ofEq (lmul (prod_mem (t := s.erase c) fun c _ => (l c).2) ht) ?_))
      rw [← s.prod_erase_mul _ (hs (Finset.mem_singleton_self c)), mul_left_comm]
    obtain ⟨s, hs⟩ := Eventually.exists (J.eq_top_iff_one.1 this)
    exact ⟨s, ofEq hs (by ext; simp [l])⟩

theorem IsSeparableRootModulo.ops (h : IsSeparableRootModulo D f e) (h' : IsSeparableRootModulo D f e') (he : e ∈ D.hol) (he' : e' ∈ D.hol) :
    IsSeparableRootModulo D f (e + e') ∧ IsSeparableRootModulo D f (e * e') := by
  rw [sepa_iff_forall_isMaximal (add_mem he he'), sepa_iff_forall_isMaximal (mul_mem he he'), ← forall₂_and]
  intro m hm
  obtain ⟨a, s, sm, hs⟩ := (sepa_iff_forall_isMaximal he).1 h m hm
  obtain ⟨b, t, tm, ht⟩ := (sepa_iff_forall_isMaximal he').1 h' m hm
  have := hm.isPrime.mul_notMem sm tm
  exact ⟨⟨a + b, _, this, ofEq (add_mem (lmul t.2 hs) (lmul s.2 ht)) (by ext; simp; ring)⟩,
    a * b, _, this, ofEq (add_mem (lmul he' (lmul t.2 hs)) (lmul (cmem a) (lmul s.2 ht))) (by ext; simp; ring)⟩

theorem sepa_const_fun (c : ℂ_[p]) : IsSeparableRootModulo D f fun _ => c := ⟨{c}, ofEq (zero_mem _) (by ext; simp)⟩

theorem IsSeparableRootModulo.step (hs : IsSeparableRootModulo D f g) (hg : g ∈ D.hol) (h : D.IsStep f e) : D.IsStep f (g * e) :=
  ⟨mul_mem hg h.1, (hs.ops h.2 hg h.1).2, by rw [mul_comm g]; exact Supp.mul h.3 hg⟩

theorem Idem.step (h : Idem D f e) : D.IsStep f e := by
  classical
  exact ⟨h.1, ⟨{0, 1}, ofEq h.2 (by ext; simp)⟩, h.3⟩

theorem kills₂ (h : u ∈ D.ideal f ⊔ D.ideal P) (he : e ∈ D.hol) (hF : ∀ i, e * P i ∈ D.ideal f) : e * u ∈ D.ideal f := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h
  exact ofEq (add_mem (lmul he ha) (kills hb hF)) (by ring)
end ReciprocityFractions

open ReciprocityFractions (ofEq lmul cmem)

namespace IsZeros

theorem exists_cut (hv : D.IsZeros f v) {S : Set V} (hS : IsCompact S) : ∃ P h, D.IsSys P ∧ h - 1 ∈ D.ideal P ∧
    (∀ i, h * P i ∈ D.ideal f) ∧ ∀ a ∈ S, ∀ i, P i (v a) = 0 := ReciprocityFractions.cut hv hS
theorem step_add (_hv : D.IsZeros f v) (h : D.IsStep f e) (h' : D.IsStep f e') : D.IsStep f (e + e') :=
  ⟨add_mem h.1 h'.1, (ReciprocityFractions.IsSeparableRootModulo.ops h.2 h'.2 h.1 h'.1).1, ReciprocityFractions.Supp.add h.3 h'.3⟩
theorem step_mul (_hv : D.IsZeros f v) (h : D.IsStep f e) (h' : D.IsStep f e') : D.IsStep f (e * e') :=
  ReciprocityFractions.IsSeparableRootModulo.step h.2 h.1 h'

theorem exists_step (hv : D.IsZeros f v) (h : IsLocallyConstant Ψ) (hc : HasCompactSupport Ψ) :
    ∃ e, D.IsStep f e ∧ e ∘ v = Ψ := by
  classical
  have z : D.IsStep f 0 := ⟨zero_mem _, ReciprocityFractions.sepa_const_fun 0, ReciprocityFractions.supp_zero⟩
  have (c : ℂ_[p]) : ∃ e, D.IsStep f e ∧ ∀ a, e (v a) = if Ψ a = c then c else 0 := by
    by_cases c0 : c = 0
    · exact ⟨0, z, by simp [c0]⟩
    obtain ⟨e, he, h0, h1⟩ := ReciprocityFractions.exists_idem hv (h.isOpen_fiber c) (hc.of_isClosed_subset (h.isClosed_fiber c)
      fun a ha => subset_tsupport _ (ne_of_eq_of_ne ha c0))
    refine ⟨_, (ReciprocityFractions.sepa_const_fun c).step (cmem c) he.step, fun a => ?_⟩
    split_ifs with k
    · simp [h1 a k]
    · simp [h0 a k]
  choose e he ev using this
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover _ h.isOpen_fiber fun a _ => Set.mem_iUnion.2 ⟨Ψ a, rfl⟩
  refine ⟨∑ c ∈ s, e c, Finset.sum_induction _ _ (fun _ _ => hv.step_add) z fun c _ => he c, funext fun a => ?_⟩
  simp only [Function.comp, Finset.sum_apply, ev, Finset.sum_ite_eq, ite_eq_left_iff]
  exact fun k => (image_eq_zero_of_notMem_tsupport fun m => k (by simpa using hs m)).symm

theorem exists_inverse (hv : D.IsZeros f v) (h : D.IsStep f e) (hw : w ∈ D.hol) (h0 : ∀ a, e (v a) ≠ 0 → w (v a) ≠ 0) :
    ∃ g ∈ D.hol, e * (g * w - 1) ∈ D.ideal f := by
  obtain ⟨P, hP, eP⟩ := h.3
  obtain ⟨k, hk, ek, k0⟩ : ∃ k ∈ D.hol, k * e ∈ D.ideal f ∧ ∀ x, e x = 0 → k x ≠ 0 := by
    obtain ⟨s, s0, hs⟩ := ReciprocityFractions.IsSeparableRootModulo.erase h.2 h.1 0
    exact ⟨_, prod_mem (t := s) fun c _ => sub_mem h.1 (cmem c), ofEq hs (by ext; simp),
      fun x hx => by simpa [Finset.prod_eq_zero_iff, hx]⟩
  obtain ⟨a, ha, b, hb, q⟩ := Submodule.mem_sup.1 (ReciprocityFractions.weak hv hP (le_sup_left (b := D.ideal ![w, k])) fun a _ => by
    by_cases ea : e (v a) = 0
    · exact ⟨k, hk, Submodule.mem_sup_right (ReciprocityFractions.gen (F := ![w, k]) 1), k0 _ ea⟩
    · exact ⟨w, hw, Submodule.mem_sup_right (ReciprocityFractions.gen (F := ![w, k]) 0), h0 a ea⟩)
  obtain ⟨g, hg, rfl⟩ := ReciprocityFractions.combo hb
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at q
  exact ⟨_, hg 0, ofEq (neg_mem (add_mem (ReciprocityFractions.kills₂ ha h.1 eP) (lmul (hg 1) ek))) (by linear_combination e * q)⟩

theorem step_unique (hv : D.IsZeros f v) (h : D.IsStep f e) (h' : D.IsStep f e') (he : e ∘ v = e' ∘ v) :
    e - e' ∈ D.ideal f := by
  obtain ⟨g, -, k⟩ := hv.exists_inverse (hv.step_add h' ((ReciprocityFractions.sepa_const_fun (-1)).step (cmem _) h)) (zero_mem _)
    fun a => by simp [show e (v a) = e' (v a) from congrFun he a]
  exact ofEq k (by ext; simp; ring)

theorem exists_isRes (hv : D.IsZeros f v) (hP : D.IsSys P) (hg : g ∈ D.hol) (h : ∀ i, g * P i ∈ D.ideal f) :
    ∃ α, D.IsRes f g α := by
  obtain ⟨Q, k, hQ, k1, kQ, hS⟩ := hv.exists_cut (ReciprocityFractions.compact hv hP)
  obtain ⟨t, ht, q⟩ := ReciprocityFractions.invert hv hP (ReciprocityFractions.idem_cut hQ k1 kQ).1
    fun a ha => ne_zero_of_eq_one (sub_eq_zero.1 (ReciprocityFractions.vanish k1 (hS a ha)))
  choose A hA eA using fun i => ReciprocityFractions.combo (kQ i)
  exact ⟨_, hv.mem, hg, Q, k, A, hQ, hA, k1, eA,
    fun i => ofEq (sub_mem (lmul hg (lmul ht (kQ i))) (lmul (mem_hol (hQ.1 i)) (ReciprocityFractions.kills₂ q hg h))) (by ring), rfl⟩
end IsZeros

theorem ReciprocityFractions.step_res (hv : D.IsZeros f v) (h : D.IsStep f e) (hg : g ∈ D.hol) : ∃ α, D.IsRes f (e * g) α :=
  let ⟨_, hP, k⟩ := ReciprocityFractions.Supp.mul h.3 hg; hv.exists_isRes hP (mul_mem h.1 hg) k

theorem ReciprocityFractions.data (h : D.FractionHypotheses f v Ψ u w) : ∃ e, ∃ g ∈ D.hol, D.IsStep f e ∧ e ∘ v = Ψ ∧ e * (g * w - 1) ∈ D.ideal f := by
  obtain ⟨e, he, rfl⟩ := h.zeros.exists_step h.smooth h.compact
  obtain ⟨g, hg, k⟩ := h.zeros.exists_inverse he h.den h.ne
  exact ⟨e, g, hg, he, rfl, k⟩

theorem ReciprocityFractions.resEq (h : D.IsRes f g α) (k : u = g) : D.IsRes f u α := k ▸ h

theorem FractionHypotheses.isFrac (h : D.FractionHypotheses f v Ψ u w) : D.IsFrac f v Ψ u w (D.frac f v Ψ u w) := by
  obtain ⟨e, g, hg, he, ev, k⟩ := ReciprocityFractions.data h
  obtain ⟨α, hα⟩ := ReciprocityFractions.step_res h.zeros he (mul_mem hg h.num)
  exact Classical.epsilon_spec ⟨α, e, _, mul_mem hg h.num, he, ev, ofEq (lmul h.num k) (by ring), hα⟩

theorem FractionHypotheses.frac_eq (h : D.FractionHypotheses f v Ψ u w) (hα : D.IsFrac f v Ψ u w α) : D.frac f v Ψ u w = α := by
  obtain ⟨e, g, hg, he, rfl, k, r⟩ := hα
  obtain ⟨e', g', hg', he', ev, k', r'⟩ := h.isFrac
  obtain ⟨t, ht, q⟩ := h.zeros.exists_inverse he h.den h.ne
  have d := h.zeros.step_unique he he' ev.symm
  exact (r'.congr (ofEq (add_mem (sub_mem (lmul hg' d) (lmul (sub_mem hg hg') q))
    (lmul ht (sub_mem (sub_mem k k') (lmul (sub_mem (mul_mem hg' h.den) h.num) d)))) (by ring))).unique r

theorem ReciprocityFractions.res (h : D.FractionHypotheses f v Ψ u w) (hg : g ∈ D.hol) (he : D.IsStep f e) (ev : e ∘ v = Ψ)
    (k : e * (g * w - u) ∈ D.ideal f) : D.IsRes f (e * g) (D.frac f v Ψ u w) := by
  obtain ⟨α, hα⟩ := ReciprocityFractions.step_res h.zeros he hg
  rwa [h.frac_eq ⟨e, g, hg, he, ev, k, hα⟩]

theorem ReciprocityFractions.fractionHypotheses_prod {E : Disc p κ Y} {f' : κ → Y → ℂ_[p]} {v' : V' → Y} {Ψ' : V' → ℂ_[p]} {u' w' : Y → ℂ_[p]}
    (h : D.FractionHypotheses f v Ψ u w) (h' : E.FractionHypotheses f' v' Ψ' u' w') :
    (D.prod E).FractionHypotheses (Sum.elim (f · ∘ Prod.fst) (f' · ∘ Prod.snd)) (Prod.map v v') (fun a => Ψ a.1 * Ψ' a.2)
      (fun x => u x.1 * u' x.2) (fun x => w x.1 * w' x.2) :=
  ⟨h.1.prod h'.1, (h.2.comp_continuous continuous_fst).mul (h'.2.comp_continuous continuous_snd),
    .intro' (IsCompact.prod h.3 h'.3) ((isClosed_tsupport _).prod (isClosed_tsupport _)) fun _ => not_imp_comm.1 fun k =>
      ⟨subset_tsupport _ (left_ne_zero_of_mul k), subset_tsupport _ (right_ne_zero_of_mul k)⟩,
    mul_mem (isMor_fst.comp_mem h.4) (isMor_snd.comp_mem h'.4), mul_mem (isMor_fst.comp_mem h.5) (isMor_snd.comp_mem h'.5),
    fun _ k => mul_ne_zero (h.6 _ (left_ne_zero_of_mul k)) (h'.6 _ (right_ne_zero_of_mul k))⟩

namespace FractionHypotheses
theorem isFin (h : D.FractionHypotheses f v Ψ u w) : D.IsFin (D.frac f v Ψ u w) :=
  let ⟨_, _, _, _, _, _, r⟩ := h.isFrac; r.isFin

theorem frac_add (h : D.FractionHypotheses f v Ψ u w) (h' : D.FractionHypotheses f v Ψ' u w) :
    D.frac f v (Ψ + Ψ') u w = D.frac f v Ψ u w + D.frac f v Ψ' u w := by
  refine frac_eq ⟨h.1, h.2.add h'.2, h.3.add h'.3, h.4, h.5,
    fun a => mt fun k => by simp [not_imp_not.1 (h.6 a) k, not_imp_not.1 (h'.6 a) k]⟩ ?_
  obtain ⟨e, g, hg, he, rfl, k⟩ := ReciprocityFractions.data h
  obtain ⟨e', g', hg', he', rfl, k'⟩ := ReciprocityFractions.data h'
  obtain ⟨G, hG, k, k'⟩ : ∃ G ∈ D.hol, e * (G * w - u) ∈ D.ideal f ∧ e' * (G * w - u) ∈ D.ideal f :=
    have m {g} (hg : g ∈ D.hol) := mul_mem h.num (sub_mem (one_mem _) (mul_mem hg h.den))
    ⟨_, add_mem (mul_mem hg h.num) (mul_mem hg' (m hg)), ofEq (lmul (m hg') k) (by ring), ofEq (lmul (m hg) k') (by ring)⟩
  have s := h.1.step_add he he'
  refine ⟨_, G, hG, s, rfl, ofEq (add_mem k k') (by ring),
    ReciprocityFractions.resEq ((ReciprocityFractions.res h hG he rfl k).add (ReciprocityFractions.res h' hG he' rfl k') ?_) (by ring)⟩
  exact (ReciprocityFractions.step_res h.1 s hG).imp fun _ r => ReciprocityFractions.resEq r (by ring)

theorem mul_frac_of_sep (h : D.FractionHypotheses f v Ψ u w) (hg : g ∈ D.hol) (s : Finset ℂ_[p])
    (hs : (fun x => ∏ c ∈ s, (g x - c)) ∈ D.ideal f) :
    D.mul g (D.frac f v Ψ u w) = D.frac f v (fun a => g (v a) * Ψ a) u w := by
  have : IsLocallyConstant fun a => g (v a) := by
    have m a : g (v a) ∈ s := by simpa [Finset.prod_eq_zero_iff, sub_eq_zero] using ReciprocityFractions.vanish hs (h.1.zero · a)
    exact ((IsLocallyConstant.iff_continuous _).2 ((ReciprocityFractions.cont h.1 hg).subtype_mk (p := (· ∈ s)) m)).comp Subtype.val
  refine (frac_eq ⟨h.1, this.mul h.2, h.3.mul_left, h.4, h.5, fun a k => h.6 a (right_ne_zero_of_mul k)⟩ ?_).symm
  obtain ⟨e, G, hG, he, rfl, k, r⟩ := h.isFrac
  exact ⟨_, G, hG, ReciprocityFractions.IsSeparableRootModulo.step ⟨s, hs⟩ hg he, rfl, ofEq (lmul hg k) (by ring), ReciprocityFractions.resEq (r.mul hg) (by ring)⟩

theorem frac_smul (h : D.FractionHypotheses f v Ψ u w) (c : ℂ_[p]) : D.frac f v (c • Ψ) u w = c • D.frac f v Ψ u w :=
  let ⟨s, hs⟩ := ReciprocityFractions.sepa_const_fun (D := D) (f := f) c; (h.mul_frac_of_sep (cmem c) s hs).symm.trans (mul_const c _)

theorem mul_frac (h : D.FractionHypotheses f v Ψ u w) (hg : g ∈ D.hol) : D.mul g (D.frac f v Ψ u w) = D.frac f v Ψ (g * u) w := by
  obtain ⟨e, G, hG, he, ev, k, r⟩ := h.isFrac
  exact (frac_eq ⟨h.1, h.2, h.3, mul_mem hg h.4, h.5, h.6⟩
    ⟨e, _, mul_mem hg hG, he, ev, ofEq (lmul hg k) (by ring), ReciprocityFractions.resEq (r.mul hg) (by ring)⟩).symm

theorem frac_congr {A : Matrix ι ι (X → ℂ_[p])} (hA : ∀ i j, A i j ∈ D.hol) (h : D.FractionHypotheses f v Ψ u w)
    (h' : D.FractionHypotheses (A.mulVec f) v Ψ u' w') (e : u' * w - A.det * u * w' ∈ D.ideal (A.mulVec f)) :
    D.frac (A.mulVec f) v Ψ u' w' = D.frac f v Ψ u w := by
  obtain ⟨s, g, hg, hs, ev, k⟩ := ReciprocityFractions.data ⟨h'.1, h.2, h.3, h.4, h.5, h.6⟩
  have le {y} (h : y ∈ D.ideal (A.mulVec f)) := ReciprocityFractions.incl h (ReciprocityFractions.vec_mem hA)
  have G := mul_mem hg h.4
  have r := ReciprocityFractions.res h G ⟨hs.1, hs.2.imp fun _ => le, hs.3.imp fun _ h => ⟨h.1, fun i => le (h.2 i)⟩⟩ ev
    (ofEq (lmul h.4 (le k)) (by ring))
  have r' := ReciprocityFractions.res h' (mul_mem (ReciprocityFractions.det_hol hA) G) hs ev (ofEq (sub_mem (lmul h'.4 k) (lmul (mul_mem hs.1 hg) e)) (by ring))
  exact (r.eq_of_det hA (ReciprocityFractions.resEq r' (by ring)) (ReciprocityFractions.step_res h'.1 hs G)).symm

theorem pull_frac {E : Disc p ι Y} {φ : Y → X} {v' : V' → Y} {s : V' → V} (h : D.FractionHypotheses f v Ψ u w) (hφ : E.IsAdic D φ)
    (hs : φ ∘ v' = v ∘ s) (h' : E.FractionHypotheses (f · ∘ φ) v' (Ψ ∘ s) (u ∘ φ) (w ∘ φ)) :
    E.pull D φ (D.frac f v Ψ u w) = E.frac (f · ∘ φ) v' (Ψ ∘ s) (u ∘ φ) (w ∘ φ) := by
  obtain ⟨e, g, hg, ⟨he, ⟨t, ht⟩, P, hP, eP⟩, rfl, k, r⟩ := h.isFrac
  have b {y} (h : y ∈ D.ideal f) := ReciprocityFractions.back hφ.1 h (ReciprocityFractions.gen (F := (f · ∘ φ)))
  exact (h'.frac_eq ⟨e ∘ φ, _, hφ.1.comp_mem hg, ⟨hφ.1.comp_mem he, ⟨t, b ht⟩, _, hφ.isSys hP, fun i => b (eP i)⟩,
    congrArg (e ∘ ·) hs, b k, r.pull hφ⟩).symm

theorem frac_prod {E : Disc p κ Y} {f' : κ → Y → ℂ_[p]} {v' : V' → Y} {Ψ' : V' → ℂ_[p]} {u' w' : Y → ℂ_[p]}
    (h : D.FractionHypotheses f v Ψ u w) (h' : E.FractionHypotheses f' v' Ψ' u' w') :
    (D.prod E).frac (Sum.elim (f · ∘ Prod.fst) (f' · ∘ Prod.snd)) (Prod.map v v') (fun a => Ψ a.1 * Ψ' a.2)
      (fun x => u x.1 * u' x.2) (fun x => w x.1 * w' x.2) = (D.frac f v Ψ u w).tmul (E.frac f' v' Ψ' u' w') := by
  obtain ⟨e, g, hg, ⟨he, ⟨t, ht⟩, P, hP, eP⟩, rfl, k, r⟩ := h.isFrac
  obtain ⟨e', g', hg', ⟨he', ⟨t', ht'⟩, P', hP', eP'⟩, rfl, k', r'⟩ := h'.isFrac
  have G := ReciprocityFractions.gen (D := D.prod E) (F := Sum.elim (f · ∘ Prod.fst) (f' · ∘ Prod.snd))
  have a {y} (h : y ∈ D.hol) := (isMor_fst (E := E)).comp_mem h
  have a' {y} (h : y ∈ E.hol) := (isMor_snd (D := D)).comp_mem h
  have b {y} (h : y ∈ D.ideal f) := ReciprocityFractions.back (isMor_fst (E := E)) h fun i => G (.inl i)
  have b' {y} (h : y ∈ E.ideal f') := ReciprocityFractions.back (isMor_snd (D := D)) h fun i => G (.inr i)
  refine (ReciprocityFractions.fractionHypotheses_prod h h').frac_eq ⟨_, _, mul_mem (a hg) (a' hg'), ⟨mul_mem (a he) (a' he'),
    (ReciprocityFractions.IsSeparableRootModulo.ops (e := e ∘ Prod.fst) (e' := e' ∘ Prod.snd) ⟨t, b ht⟩ ⟨t', b' ht'⟩ (a he) (a' he')).2, _, hP.prod hP',
    Sum.rec (fun i => ofEq (lmul (a' he') (b (eP i))) ?_) fun i => ofEq (lmul (a he) (b' (eP' i))) ?_⟩, rfl,
    ofEq (add_mem (lmul (a' (mul_mem he' (mul_mem hg' h'.5))) (b k)) (lmul (a (mul_mem he h.4)) (b' k'))) ?_,
    ReciprocityFractions.resEq (r.prod r') ?_⟩ <;> ext <;> dsimp <;> ring

theorem tendsto_frac (h : D.FractionHypotheses f v Ψ u w) (hg : g ∈ D.hol) (h1 : ∀ a, Ψ a ≠ 0 → ‖g (v a)‖ = 1) :
    Tendsto (fun n : ℕ => D.frac f v Ψ u (w * g ^ n.factorial)) atTop (𝓝 (D.frac f v Ψ u w)) := by
  obtain ⟨e, y, hy, he, ev, k, r⟩ := h.isFrac
  obtain ⟨G, hG, G1, q⟩ : ∃ G ∈ D.hol, (∀ a, ‖G (v a)‖ = 1) ∧ e * (G * g - 1) ∈ D.ideal f := by
    subst ev
    obtain ⟨t, ht, q⟩ := h.1.exists_inverse he hg fun a ha => norm_ne_zero_iff.1 (ne_zero_of_eq_one (h1 a ha))
    have c := (h.2.isClopen_fiber 0).compl
    obtain ⟨E, hE, E0, E1⟩ := ReciprocityFractions.exists_idem h.1 c.2 (h.3.of_isClosed_subset c.1 (subset_tsupport _))
    have d := h.1.step_unique (h.1.step_mul hE.step he) he (funext fun a => by
      by_cases ha : e (v a) = 0
      · simp [ha]
      · simp [E1 a ha])
    have m := sub_mem ht (one_mem _)
    refine ⟨_, add_mem (mul_mem hE.1 m) (one_mem _), fun a => ?_, ofEq (add_mem q (lmul (mul_mem m hg) d)) (by ring)⟩
    by_cases ha : e (v a) = 0
    · simp [E0 a (not_not.2 ha)]
    · simpa [E1 a ha, h1 a ha] using
        congrArg norm (sub_eq_zero.1 ((mul_eq_zero.1 (ReciprocityFractions.vanish q (h.1.zero · a))).resolve_left ha))
  generalize D.frac f v Ψ u w = α at r ⊢
  obtain ⟨P, hP, eP⟩ := he.3
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨j, hj⟩ := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (ReciprocityFractions.p_lt (p := p))).norm.mul_const ‖α‖).eventually
    (eventually_lt_nhds (b := ε) (by simpa))).exists
  filter_upwards [ReciprocityFractions.pow_near_one h.1 hP hG G1 j] with n ⟨t, ht, d⟩
  generalize n.factorial = n at d
  have B : ReciprocityFractions.Bd D 1 _ ((p : ℂ_[p]) ^ j • t) := (ReciprocityFractions.Bd.const ((p : ℂ_[p]) ^ j)).mul_int ht
  generalize (p : ℂ_[p]) ^ j • t = s at B d
  have : D.frac f v Ψ u (w * g ^ n) = D.mul (1 + s) α := by
    refine frac_eq ⟨h.1, h.2, h.3, h.4, mul_mem h.5 (pow_mem hg n), fun a ha =>
      mul_ne_zero (h.6 a ha) (pow_ne_zero n (norm_ne_zero_iff.1 (ne_zero_of_eq_one (h1 a ha))))⟩
      ⟨e, _, mul_mem (pow_mem hG n) hy, he, ev, ofEq (add_mem k (lmul (mul_mem hy h.5)
        (lmul (sum_mem (t := .range n) fun i _ => pow_mem (mul_mem hG hg) i) q))) ?_,
      (r.mul (add_mem (one_mem _) B.1)).congr (ofEq (lmul hy (ReciprocityFractions.kills₂ d he.1 eP)) (by ring))⟩
    linear_combination -(e * y * w) * geom_sum_mul (G * g) n
  rw [this, r.isFin.add_mul (one_mem _) B.1, show D.mul 1 α = _ from mul_const 1 α, one_smul, dist_eq_norm, add_sub_cancel_left]
  exact (Disc.norm_mul_le B.1 B.all α).trans_lt hj
end FractionHypotheses

theorem IsSys.inv_eq_frac {A : Matrix ι ι (X → ℂ_[p])} (hP : D.IsSys P) (hA : ∀ i j, A i j ∈ D.hol)
    (hv : D.IsZeros (A.mulVec P) v) (h : ∀ a, (∀ i, P i (v a) = 0) → A.det (v a) ≠ 0) :
    D.inv P = D.frac (A.mulVec P) v (Set.indicator {a | ∀ i, P i (v a) = 0} 1) A.det 1 := by
  have hd := ReciprocityFractions.det_hol hA
  obtain ⟨e, e1, eP⟩ : ∃ e, e - 1 ∈ D.ideal P ∧ ∀ i, e * P i ∈ D.ideal (A.mulVec P) := by
    obtain ⟨t, ht, q⟩ := ReciprocityFractions.invert hv hP hd h
    rw [sup_eq_right.2 fun _ h => ReciprocityFractions.incl h (ReciprocityFractions.vec_mem hA)] at q
    refine ⟨_, q, fun i => ofEq (lmul ht (ReciprocityFractions.vec_mem (A := A.adjugate) (fun i j => ?_) i)) ?_⟩
    · rw [Matrix.adjugate_apply]
      exact ReciprocityFractions.det_hol fun a b => by rw [Matrix.updateRow_apply, Pi.single_apply]; split_ifs <;> simp [hA]
    · rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]; exact mul_assoc _ _ _
  have I := ReciprocityFractions.idem_cut hP e1 eP
  have : {a | ∀ i, P i (v a) = 0} = {a | e (v a) ≠ 0} := Set.ext fun a =>
    ⟨fun ha => ne_zero_of_eq_one (sub_eq_zero.1 (ReciprocityFractions.vanish e1 ha)),
      fun ha i => (mul_eq_zero.1 (ReciprocityFractions.vanish (eP i) (hv.zero · a))).resolve_left ha⟩
  rw [this]
  have ok : D.FractionHypotheses (A.mulVec P) v (Set.indicator {a | e (v a) ≠ 0} 1) A.det 1 :=
    ⟨hv, (LocallyConstant.indicator 1 (I.clopen hv)).2, .intro' (I.isCompact hv) (I.clopen hv).1
      fun _ h => Set.indicator_of_notMem h _, hd, one_mem _, fun _ _ => one_ne_zero⟩
  have r := (hP.isRes (cmem 1)).congr e1
  rw [mul_const, one_smul] at r
  exact r.eq_of_det hA (ReciprocityFractions.resEq (ReciprocityFractions.res ok hd I.step (funext fun a => by rcases I.val hv a with h | h <;> simp [h]) (by simp))
    (mul_comm _ _)) (hv.exists_isRes hP I.1 eP)

end ArtinSoluble.C.Rec.Disc
