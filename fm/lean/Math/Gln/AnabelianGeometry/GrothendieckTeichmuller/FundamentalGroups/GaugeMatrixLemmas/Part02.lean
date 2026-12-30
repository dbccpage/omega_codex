import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Part02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrix.LowerBoundPart02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrix.UpperBound
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrix.Twist
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasDelta.Part09

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups
namespace PadicSections.GrothendieckTeichmullerTheory.R
open X.D
section
variable (e : El) {K : Type} [Finite K]

def kA (x y : X K) (q : G (MM K)) : Prop := ∃ p : Path x y, (∀ a, HasFreeRayToOrigin (p a)) ∧ q = e.w (cls p)
variable {e} {x y z : X K} {q q' : G (MM K)}

theorem kA.mul (h' : kA e y z q') (h : kA e x y q) : kA e x z (q' * q) := by
  obtain ⟨p, a, rfl⟩ := h
  obtain ⟨p', a', rfl⟩ := h'
  refine ⟨p.trans p', fun t => ?_, by rw [cls_trans, El.w, El.w, El.w, map_mul]⟩
  rcases (Path.trans_range p p').le ⟨t, rfl⟩ with ⟨u, h⟩ | ⟨u, h⟩ <;> rw [← h]
  exacts [a u, a' u]

theorem kA.inv (h : kA e x y q) : kA e y x q⁻¹ := by
  obtain ⟨p, a, rfl⟩ := h
  exact ⟨p.symm, fun t => a _, by rw [cls_symm, El.w, El.w, map_inv]⟩

theorem pillowcaseMap_comp_linearDeckMap {g} (hg : G2 g) (s) : (e.Wm K).comp (linearDeckMap g s) = e.Wm K :=
  ContinuousMap.ext fun z => ((e.cov.fib K z _).2 ⟨g, s, 0, dk_zero_iff_g2_and_eq_linearDeckMap.2 ⟨hg, rfl⟩⟩).symm

theorem kA.deck {g} (hg : G2 g) (s) (h : kA e x y q) : kA e (linearDeckMap g s x) (linearDeckMap g s y) q := by
  obtain ⟨p, a, rfl⟩ := h
  exact ⟨p.map (linearDeckMap g s).continuous, fun t => allScalingsAdmissible_sign_smul_rm g s (a t), by
    rw [← gmap_cls_eq_cls_map, El.w, El.w, ← profinitePathMap_comp, pillowcaseMap_comp_linearDeckMap hg]⟩

theorem kDn : e.AuxiliaryModuliSubset x = closure {q | ∃ g s, G2 g ∧ kA e x (linearDeckMap g s x) q} := by
  refine congrArg closure (Set.ext fun q => ⟨?_, ?_⟩)
  · rintro ⟨y, p, g, s, h, a, b⟩
    obtain ⟨h', rfl⟩ := dk_zero_iff_g2_and_eq_linearDeckMap.1 h
    exact ⟨g, s, h', p, a, b⟩
  · rintro ⟨g, s, h, p, a, b⟩
    exact ⟨_, p, g, s, dk_zero_iff_g2_and_eq_linearDeckMap.2 ⟨h, rfl⟩, a, b⟩

omit [Finite K] in
theorem kH1 (x : X K) : IsDeckRelated x x 1 1 0 := ⟨one_mem_levelTwo, (one_smul _ _).symm, fun i => by
  rw [rm_one_eq_self]; ext k; simp⟩

theorem kConj (h : kA e x y q) {a} (ha : a ∈ e.AuxiliaryModuliSubset x) : q * a * q⁻¹ ∈ e.AuxiliaryModuliSubset y := by
  rw [kDn] at ha ⊢
  refine map_mem_closure (f := fun a => q * a * q⁻¹) (by fun_prop) ha ?_
  rintro a ⟨g, s, hg, t⟩
  exact ⟨g, s, hg, ((h.deck hg s).mul t).mul h.inv⟩
end

theorem gaugeMatrix_second_lemma (l : BaseFacts) (hD0 : D0) (hK0 : K0) (hJ0 : J0) : D1 := by
  intro e K _ x hx
  have ex : ∀ g s, ∃ p : Path x (linearDeckMap g s x), ∀ a, HasFreeRayToOrigin (p a) := fun g s => (hD0 K).2.2.1 _ _ hx (allScalingsAdmissible_sign_smul_rm g s hx)
  have cl : ∀ {H : Type} [TopologicalSpace H] [T2Space H] (f : G (MM K) → H), Continuous f →
      IsClosed (f '' e.AuxiliaryModuliSubset x) := fun f hf => (isClosed_closure.isCompact.image hf).isClosed
  refine ⟨⟨{ carrier := e.AuxiliaryModuliSubset x
             mul_mem' := mul_mem_dn e
             one_mem' := subset_closure ⟨x, .refl x, 1, 1, kH1 x, fun _ => hx, by rw [cls_refl, El.w, map_one]⟩
             inv_mem' := fun {a} ha => ?_ }, rfl, mem_pi_wm_of_mem_dn e K x⟩, fun g s hg => ?_, ?_, fun K' _ j => ?_,
    fun x' p hp y => ⟨kConj ⟨p, hp, rfl⟩, fun h => ?_⟩⟩
  · rw [kDn] at ha ⊢
    refine map_mem_closure continuous_inv ha ?_
    rintro a ⟨g, s, hg, t⟩
    have hi := ((hK0 e K).2.2.1 x _ g s 0 (dk_zero_iff_g2_and_eq_linearDeckMap.2 ⟨hg, rfl⟩)).1
    have := t.inv.deck hi s⁻¹
    rw [linearDeckMap_linearDeckMap, mul_inv_cancel, mul_inv_cancel, ← (dk_zero_iff_g2_and_eq_linearDeckMap.1 (kH1 x)).2] at this
    exact ⟨_, _, hi, this⟩
  · obtain ⟨p, hp⟩ := ex g s
    have d := dk_zero_iff_g2_and_eq_linearDeckMap.2 ⟨hg, (rfl : linearDeckMap g s x = _)⟩
    refine ⟨_, subset_closure ⟨_, p, g, s, d, hp, rfl⟩, fun g1 => (hJ0 e K K x _ x _ rfl rfl _ (cls_mem p)).2
      (d.2.1.trans (by rw [g1, one_smul])), fun i => (e.auxiliaryActionDatum K _ _ p g s 0 i d).trans ?_⟩
    congr 1
  · refine Set.Subset.antisymm (by rintro _ ⟨a, ha, rfl⟩; exact ProfiniteFundamentalGroup.map _ (mem_pi_wm_of_mem_dn e K x a ha)) fun b hb => ?_
    obtain ⟨a, ha, rfl⟩ := l.b.up _ _ .inl _ _ (mem_Pi.1 hb)
    have ha' : a ∈ (ProfiniteFundamentalGroup (e.Wm K x) : Set _) := mem_Pi.2 ha
    rw [(hK0 e K).2.2.2.2 x] at ha'
    have cf : Continuous (profinitePathMap (fg (.inl : Fin 3 ↪ Fin 3 ⊕ K))) := map_continuous _
    refine Set.mem_preimage.1 (closure_minimal ?_ ((cl _ cf).preimage cf) ha')
    rintro _ ⟨y, p, hy, rfl⟩
    obtain ⟨g, s, t, d⟩ := (e.cov.fib K x y).1 hy.symm
    obtain ⟨p', hp'⟩ := ex g s
    refine ⟨_, subset_closure ⟨_, p', g, s, dk_zero_iff_g2_and_eq_linearDeckMap.2 ⟨d.1, rfl⟩, hp', rfl⟩,
      (hJ0 e K K x _ x y rfl ?_ _ (cls_mem p')).1 _ (cls_mem p)⟩
    exact inv_smul_eq_iff.2 d.2.1
  · have fw : ∀ q, profinitePathMap (fg (sb j)) (e.w q) = e.w (profinitePathMap (sx j) q) := fun q => by
      rw [El.w, El.w, ← profinitePathMap_comp, ← profinitePathMap_comp, (hK0 e K).2.2.2.1 K' j]
    refine Set.Subset.antisymm ?_ (closure_minimal ?_ (cl _ (map_continuous _)))
    · rintro _ ⟨a, ha, rfl⟩
      refine map_mem_closure (f := profinitePathMap (fg (sb j))) (map_continuous _) ha ?_
      rintro _ ⟨y, p, g, s, d, hp, rfl⟩
      exact ⟨_, p.map (sx j).continuous, g, s ∘ j, ⟨d.1, d.2.1, fun i => d.2.2 (j i)⟩, fun a r hr =>
        ⟨fun i => (hp a r hr).1 (j i), fun i k n => (hp a r hr).2 _ _ (j.injective.ne n)⟩, by rw [fw, gmap_cls_eq_cls_map]⟩
    · rintro _ ⟨y, p, g, s, d, hp, rfl⟩
      obtain ⟨hg, rfl⟩ := dk_zero_iff_g2_and_eq_linearDeckMap.1 d
      obtain ⟨s, rfl⟩ : ∃ s' : K → ℤˣ, s = s' ∘ j := ⟨_, (Function.extend_comp j.injective s 1).symm⟩
      obtain ⟨p', a, b⟩ := (hD0 K).2.2.2 K' j x (linearDeckMap g s x) p hx (allScalingsAdmissible_sign_smul_rm g s hx) hp
      refine ⟨_, subset_closure ⟨_, p', g, s, dk_zero_iff_g2_and_eq_linearDeckMap.2 ⟨hg, rfl⟩, a, rfl⟩, (fw _).trans (congrArg e.w ?_)⟩
      exact (Hat.lift_of _ _).trans (congrArg Hat.of b)
  · simpa [mul_assoc] using kConj (kA.inv ⟨p, hp, rfl⟩) h

theorem kRot {K : Type} {w : K → V} (h : IsAdmissibleTuple w) (hn : ∀ i, ‖zz Complex.I (w i)‖ < 1) (θ : ℝ) :
    allScalingsAdmissible fun i => rot θ (w i) := by
  let f : V →+ V := AddMonoidHom.mk' (rot θ) fun a b => by ext k; fin_cases k <;> simp [rot] <;> ring
  refine allScalingsAdmissible_of_lin_of_norm_lt_one (lin_map_of_ker_trivial (lin_of_ok h) f fun v t => eq_zero_of_periodCoord_I_eq_zero ?_) fun i => (norm_le_norm_zz_I _).trans_lt ?_
  · have := zz_rot_eq_exp_mul θ v
    rw [show rot θ v = 0 from t] at this
    exact (mul_eq_zero.1 (this.symm.trans (by simp [zz]))).resolve_left (Complex.exp_ne_zero _)
  · rw [zz_rot_eq_exp_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]; exact hn i

theorem kOk {K : Type} {w : K → V} (h : allScalingsAdmissible w) : IsAdmissibleTuple w := by simpa using h 1 ⟨one_pos, le_rfl⟩

def smallVectorIntervalFamily {K Y : Type} [TopologicalSpace Y] (p : C(Y, X K)) (hn : ∀ a i, ‖zz Complex.I ((p a).1.2 i)‖ < 1) :
    C(Y × unitInterval, X K) :=
  ⟨fun y => ⟨((p y.1).1.1, fun i => rot ((1 : ℕ) * Real.pi * y.2) ((p y.1).1.2 i)), kOk (kRot (p y.1).2 (hn y.1) _)⟩,
    Continuous.subtype_mk (by unfold rot; fun_prop) _⟩

theorem smallVectorIntervalFamily_zero {K Y : Type} [TopologicalSpace Y] (p : C(Y, X K)) (hn) (a : Y) : smallVectorIntervalFamily p hn (a, 0) = p a :=
  Subtype.ext (Prod.ext rfl (funext fun i => by ext k; fin_cases k <;> simp [smallVectorIntervalFamily, rot]))

theorem smallVectorIntervalFamily_one {K Y : Type} [TopologicalSpace Y] (p : C(Y, X K)) (hn) (a : Y) : smallVectorIntervalFamily p hn (a, 1) = linearDeckMap 1 (-1) (p a) :=
  Subtype.ext (Prod.ext (by simp [smallVectorIntervalFamily, linearDeckMap]) (funext fun i => by
    ext k; fin_cases k <;> simp [smallVectorIntervalFamily, rot, linearDeckMap, rm_one_eq_self]))

theorem kEx (e : El) (K : Type) [Finite K] (x : X K) (hI : x.1.1 = I) (hn : ∀ i, ‖zz Complex.I (x.1.2 i)‖ < 1) :
    ∃ T, e.IsHalfTurnLoop 1 x T :=
  ⟨_, (smallVectorIntervalFamily (.const Unit x) fun _ => hn).comp ⟨fun s => ((), s), by fun_prop⟩, fun _ => ⟨hI, fun _ => rfl⟩, rfl⟩

theorem exists_halfTurn (e : El) (K : Type) [Finite K] (x : X K) (hI : x.1.1 = I)
    (hn : ∀ i, ‖x.1.2 i‖ ≤ 1 / 2) : ∃ T, e.IsHalfTurnLoop 1 x T := kEx e K x hI fun i => norm_zz_lt_one_of_norm_le_half (hn i)

theorem gaugeMatrix_third_lemma (_ : BaseFacts) (_ : D0) (hK0 : K0) : D2 := by
  intro e K _ x hI hn
  have pt : ∀ {x : X K} {γ : C(unitInterval, X K)} {s} {z : X K},
      ((γ s).1.1 = I ∧ ∀ i, (γ s).1.2 i = rot ((1 : ℕ) * Real.pi * s) (x.1.2 i)) → z.1.1 = I →
      (∀ i, z.1.2 i = rot ((1 : ℕ) * Real.pi * s) (x.1.2 i)) → z = γ s := fun h a b =>
    Subtype.ext (Prod.ext (a.trans h.1.symm) (funext fun i => (b i).trans (h.2 i).symm))
  refine ⟨existsUnique_of_exists_of_unique (kEx e K x hI hn) ?_, ?_⟩
  · rintro _ _ ⟨γ, h, rfl⟩ ⟨γ', h', rfl⟩
    rw [ContinuousMap.ext fun s => pt (h' s) (h s).1 (h s).2]
  rintro _ ⟨γ, h, rfl⟩
  have k : ∀ s, smallVectorIntervalFamily (.const Unit x) (fun _ => hn) ((), s) = γ s := fun s => pt (h s) hI fun _ => rfl
  let p : Path x (linearDeckMap 1 (-1) x) := ⟨γ, (k 0).symm.trans (smallVectorIntervalFamily_zero _ _ _), (k 1).symm.trans (smallVectorIntervalFamily_one _ _ _)⟩
  have ep : curveClass₂ γ = cls p := cls_congr _ _ fun _ => rfl
  have d := dk_zero_iff_g2_and_eq_linearDeckMap.2 ⟨one_mem_levelTwo, (rfl : linearDeckMap 1 (-1) x = _)⟩
  refine ⟨subset_closure ⟨_, p, 1, -1, d, fun a => ?_, congrArg _ ep⟩, fun i => ?_, fun K' _ j => ?_, ?_⟩
  · have := kRot x.2 hn ((1 : ℕ) * Real.pi * a)
    rwa [← funext (h a).2] at this
  · rw [ep]
    refine (e.auxiliaryActionDatum K _ _ p 1 (-1) 0 i d).trans ?_
    unfold oo
    congr 1
    · simp
    · ext k; simp
  · exact ⟨(sx j).comp γ, fun s => ⟨(h s).1, fun i => (h s).2 (j i)⟩, by
      rw [El.w, El.w, ← profinitePathMap_clc, ← profinitePathMap_comp, ← profinitePathMap_comp, (hK0 e K).2.2.2.1 K' j]⟩
  rintro x' q _ hq hI' ⟨γ', h', rfl⟩
  have := curveClass_square (smallVectorIntervalFamily q.toContinuousMap hq) γ' q.toContinuousMap ((linearDeckMap 1 (-1)).comp q.toContinuousMap) γ
    (fun s => pt (h' s) (by simpa [smallVectorIntervalFamily] using hI') fun i => by simp [smallVectorIntervalFamily]) (smallVectorIntervalFamily_zero _ _) (smallVectorIntervalFamily_one _ _)
    (fun s => pt (h s) (by simpa [smallVectorIntervalFamily] using hI) fun i => by simp [smallVectorIntervalFamily])
  have e2 := congrArg (profinitePathMap (e.Wm K)) this
  rw [map_mul, map_mul, ← profinitePathMap_clc, ← profinitePathMap_comp, pillowcaseMap_comp_linearDeckMap one_mem_levelTwo,
    show curveClass₂ q.toContinuousMap = cls q from cls_congr _ _ fun _ => rfl] at e2
  exact eq_mul_inv_of_mul_eq e2

end PadicSections.GrothendieckTeichmullerTheory.R
