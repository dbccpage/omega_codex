import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.BoundedFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.DualNumbers.FirstOrderVanishing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.SemilinearAction.RationalPart

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Filter Topology
theorem exists_bilinear_section {K X Y E W : Type} [Field K] [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y] [AddCommGroup E] [Module K E] [AddCommGroup W] [Module K W] (F : X →ₗ[K] Y →ₗ[K] W) (L : E →ₗ[K] W)
    (P : Submodule K E) {A : Submodule K X} {Z : Submodule K Y} (ex : ∀ v ∈ A, ∀ d ∈ Z, ∃ t ∈ P, L t = F v d) {a b} (ma : a ∈ A) (mb : b ∈ Z) (l : X →ₗ[K] K) (m : Y →ₗ[K] K) (f : Y →ₗ[K] E) (g : X →ₗ[K] E)
    (hf : ∀ v, ∀ d ∈ Z, f d ∈ P ∧ l v • L (f d) = l v • F a d) (hg : ∀ v ∈ A, g v ∈ P ∧ L (g v) = F v b) (m1 : m b = 1) :
    ∃ T : X →ₗ[K] Y →ₗ[K] E, ∀ v ∈ A, ∀ d ∈ Z, (T v d ∈ P ∧ L (T v d) = F v d) ∧ (l a = 1 → T a d = f d) ∧ T v b = l v • f b + g (v - l v • a) := by
  obtain ⟨r, hr⟩ := (L.domRestrict P).rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨s, hs⟩ := r.exists_extend
  have k : ∀ v ∈ A, ∀ d ∈ Z, L (s (F v d)) = F v d := fun v x d y => by
    obtain ⟨t, n, e⟩ := ex v x d y
    have := LinearMap.congr_fun hs ⟨F v d, ⟨t, n⟩, e⟩
    rw [show s (F v d) = _ from this]
    exact congrArg Subtype.val (LinearMap.congr_fun hr ⟨F v d, ⟨t, n⟩, e⟩)
  let T : X →ₗ[K] Y →ₗ[K] E := (F.compr₂ (P.subtype ∘ₗ s)).compl₁₂ (.id - l.smulRight a) (.id - m.smulRight b) + l.smulRight f + (m.smulRight (g ∘ₗ (.id - l.smulRight a))).flip
  have e : ∀ v d, T v d = (s (F (v - l v • a) (d - m d • b))).1 + l v • f d + m d • g (v - l v • a) := fun _ _ => rfl
  refine ⟨T, fun v x d y => ?_⟩
  have x' := sub_mem x (A.smul_mem (l v) ma)
  refine ⟨⟨by rw [e]; exact add_mem (add_mem (Subtype.prop _) (P.smul_mem _ (hf v d y).1)) (P.smul_mem _ (hg _ x').1), ?_⟩, fun o => by simp [e, o], by simp [e, m1, -map_sub]⟩
  rw [e, map_add, map_add, k _ x' _ (sub_mem y (Z.smul_mem _ mb)), map_smul, map_smul, (hf v d y).2, (hg _ x').2]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]
  module
theorem exists_represent_of_ker_le {K X Y : Type} [Field K] [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y] [Module.Finite K Y] (B : X →ₗ[K] Y →ₗ[K] K) (f : X →ₗ[K] K) (h : ∀ c, B c = 0 → f c = 0) : ∃ w, ∀ c, B c w = f c := by
  obtain ⟨g, e⟩ : f ∈ B.dualMap.range := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]; exact h
  obtain ⟨w, rfl⟩ := (Module.evalEquiv K Y).surjective g
  exact ⟨w, LinearMap.congr_fun e⟩
variable {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] {N : Set (V → V)} {ψ χ ω : Pt p V} {A C D : Submodule ℂ_[p] (V → ℂ_[p])}
omit [TopologicalSpace V] in
theorem mem_bc_iff_smul {c} : c ∈ TwistedCoboundaries ψ ↔ ∃ t : ℂ_[p], t • (⇑ψ - 1) = c := Submodule.mem_span_singleton
omit [TopologicalSpace V] in
theorem sub_one_mem_coboundaries₂ (ψ : Pt p V) : ⇑ψ - 1 ∈ TwistedCoboundaries ψ := Submodule.subset_span rfl
omit [TopologicalSpace V] in
theorem comp_eq_self_of_mem_bc {k : V → V} (h : ∀ y, ψ (k y) = ψ y) {c} (m : c ∈ TwistedCoboundaries ψ) : c ∘ k = c := by
  obtain ⟨t, rfl⟩ := mem_bc_iff_smul.1 m
  ext y; simp [h]
theorem exists_comp_eq_of_surjective [Module.Finite ℂ_[p] (ContinuousTwistedCocycles ψ)] (s : IsStableCocycleSubmodule N ψ A) {k} (m : k ∈ N) (h : Function.Surjective k) : ∀ c ∈ A, ∃ c' ∈ A, c' ∘ k = c := fun c n => by
  have := Submodule.finiteDimensional_of_le s.2.1
  obtain ⟨d, e⟩ := (LinearMap.injective_iff_surjective (f := (LinearMap.funLeft ℂ_[p] ℂ_[p] k).restrict (s.2.2 k m))).1 (fun _ _ e => Subtype.ext (LinearMap.funLeft_injective_of_surjective ℂ_[p] _ _ h (congrArg Subtype.val e))) ⟨c, n⟩
  exact ⟨d, d.2, congrArg Subtype.val e⟩
theorem mem_pq_iff_of_mul_eq_one (h : ∀ y, χ y * ψ y = 1) {c} : c ∈ pq ψ D ↔ c ∈ ContinuousTwistedCocycles ψ ∧ ∀ v ∈ D, ∃ b, IsCupProductPrimitive₂ χ ψ v c b := by
  refine ⟨fun m => ?_, fun m => Submodule.subset_span ⟨m.1, fun v n χ' e => ?_⟩⟩
  · induction m using Submodule.span_induction with
    | mem _ a => exact ⟨a.1, fun v n => a.2 v n χ (MonoidHom.ext h)⟩
    | zero => exact ⟨zero_mem _, fun v n => ⟨0, continuous_const, by simp⟩⟩
    | add _ _ _ _ a b =>
      refine ⟨add_mem a.1 b.1, fun v n => ?_⟩
      obtain ⟨s, s1, s2⟩ := a.2 v n
      obtain ⟨t, t1, t2⟩ := b.2 v n
      exact ⟨s + t, s1.add t1, fun x y => by simp only [Pi.add_apply, s2, t2]; ring⟩
    | smul r _ _ a =>
      refine ⟨Submodule.smul_mem _ r a.1, fun v n => ?_⟩
      obtain ⟨s, s1, s2⟩ := a.2 v n
      exact ⟨r • s, continuous_const.mul s1, fun x y => by simp only [Pi.smul_apply, smul_eq_mul, s2]; ring⟩
  · obtain rfl : χ' = χ := MonoidHom.ext fun y => mul_right_cancel₀ (right_ne_zero_of_mul_eq_one (h y)) ((DFunLike.congr_fun e y).trans (h y).symm)
    exact m.2 v n
theorem splitting_swap (hN : ∀ k ∈ N, ∀ y, ψ (k y) = ψ y ∧ χ (k y) = χ y) (sA : IsStableCocycleSubmodule N ψ A) (sC : IsStableCocycleSubmodule N χ C) (h : HasInvariantPrimitives N ψ χ A (TwistedCoboundaries χ) C D) (n : ψ ≠ 1) : HasInvariantPrimitives N χ ψ C (TwistedCoboundaries ψ) A D := by
  obtain ⟨S, h⟩ := h
  refine ⟨LinearMap.mul _ _ - S.flip, fun c mc v mv => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := h v mv c mc
  obtain ⟨v1, v2⟩ := mem_continuousTwistedCocycles_iff₂.1 (sA.2.1 mv)
  obtain ⟨c1, c2⟩ := mem_continuousTwistedCocycles_iff₂.1 (sC.2.1 mc)
  simp only [LinearMap.sub_apply, LinearMap.mul_apply', LinearMap.flip_apply, mul_comm χ ψ]
  refine ⟨⟨(c1.mul v1).sub h1, fun x y => by simp only [Pi.sub_apply, Pi.mul_apply, h2, v2, c2]; ring⟩, fun e _ => ?_, fun e => ?_, fun k m => ?_⟩
  · convert neg_mem (h4 e) using 1; rw [e]; ring
  · convert neg_mem (h3 e n) using 1; rw [e]; ring
  rw [show c ∘ k * v ∘ k - S (v ∘ k) (c ∘ k) - (c * v - S v c) ∘ k = -(S (v ∘ k) (c ∘ k) - S v c ∘ k) by ext; simp]
  refine neg_mem ⟨(h5 k m).1, ?_⟩
  split_ifs with o
  · rw [comp_eq_self_of_mem_bc (fun y => (hN k m y).1) o]
    obtain ⟨t, rfl⟩ := mem_bc_iff_smul.1 o
    have a := fun c mc => (h _ (sA.1 (sub_one_mem_coboundaries₂ ψ)) c mc).2.1 rfl n
    have b := comp_eq_self_of_mem_bc (k := k) (fun y => by simp [hN k m y]) (a c mc)
    refine (congrArg (· ∈ TwistedCoboundaries (ψ * χ)) ?_).mpr (Submodule.smul_mem _ t (sub_mem (a _ (sC.2.2 k m c mc)) (b ▸ a c mc :)))
    ext; simp; ring
  · trivial
theorem splitting_orthogonal (hN : ∀ k ∈ N, Continuous k ∧ (∀ u v, k (u * v) = k u * k v) ∧ Function.Surjective k ∧ ∀ φ : Pt p V, Continuous φ → ∀ y, φ (k y) = φ y) (cψ : Continuous ψ) (cχ : Continuous χ) (n : ω ≠ 1) (e : ∀ y, ψ y * χ y * ω y = 1)
    (fd : ∀ φ : Pt p V, Continuous φ → Module.Finite ℂ_[p] (ContinuousTwistedCocycles φ)) (pr : ∀ v ∈ ContinuousTwistedCocycles ψ, ∀ d ∈ ContinuousTwistedCocycles ω, ∃ t, IsCupProductPrimitive₂ ψ ω v d t) (cω : Continuous ω) (ob : (V → V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p])
    (o2 : ∀ a, isContinuousRightCocycle (ψ * ω) a → (∀ c ∈ ContinuousTwistedCocycles (ψ * ω), ob (cupProductCochain a c) = 0) → ∃ s, ∀ y, a y = s * ((ψ * ω) y - 1)) (o3 : ∀ (z : V → V → ℂ_[p]) (e : V → ℂ_[p]), (∀ a b, e (a * b) = e a + e b + z a b) → ob z = 0)
    (o4 : ∀ z : V → V → ℂ_[p], (Continuous fun w : V × V => z w.1 w.2) → isNormalizedTwoCocycle z → ob z = 0 → ∃ e : V → ℂ_[p], Continuous e ∧ ∀ a b, e (a * b) = e a + e b + z a b)
    (sA : IsStableCocycleSubmodule N ψ A) (sC : IsStableCocycleSubmodule N χ C) (sD : IsStableCocycleSubmodule N (ψ * χ) D) (h : HasInvariantPrimitives N ψ χ A (TwistedCoboundaries χ) C D) : HasInvariantPrimitives N ψ ω A (TwistedCoboundaries ω) (pq ω D) (pq (ψ * ω) C) := by
  obtain ⟨S, h⟩ := h
  have := fd _ cχ
  have := fd (ψ * χ) (cψ.mul cχ)
  have := fd (ψ * ω) (cψ.mul cω)
  have ju : ∀ (a c : V → ℂ_[p]) x y, cupProductCochain a c x y = a x * c y := fun _ _ _ _ => rfl
  obtain ⟨R, hR⟩ : ∃ R : (V → ℂ_[p]) →ₗ[ℂ_[p]] (V → ℂ_[p]) →ₗ[ℂ_[p]] V → ℂ_[p], ∀ v c y, R v c y = (v y * c y - S v c y) * ω y := ⟨(LinearMap.mul _ _ - S).compr₂ (LinearMap.mulRight _ ⇑ω), fun _ _ _ => rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : (V → ℂ_[p]) →ₗ[ℂ_[p]] V → ℂ_[p], ∀ c y, M c y = c y * (ψ y * ω y) := ⟨LinearMap.mulRight _ (⇑ψ * ⇑ω), fun _ _ => rfl⟩
  have M1 : ∀ c ∈ C, isContinuousRightCocycle (ψ * ω) (M c) := fun c m => ⟨((mem_continuousTwistedCocycles_iff₂.1 (sC.2.1 m)).1.mul (cψ.mul cω)).congr fun y => (hM c y).symm, fun x y => by
    simp only [hM, (mem_continuousTwistedCocycles_iff₂.1 (sC.2.1 m)).2, map_mul, MonoidHom.mul_apply]; linear_combination c y * ψ y * ω y * e x⟩
  have R1 : ∀ v ∈ A, ∀ c ∈ C, Continuous (R v c) ∧ ∀ x y, R v c (x * y) = R v c x * ω y + R v c y + M c x * (v y * ω y) := fun v a c b =>
    ⟨((((mem_continuousTwistedCocycles_iff₂.1 (sA.2.1 a)).1.mul (mem_continuousTwistedCocycles_iff₂.1 (sC.2.1 b)).1).sub (h v a c b).1.1).mul cω).congr fun y => (hR v c y).symm, fun x y => by
      simp only [hR, hM, (mem_continuousTwistedCocycles_iff₂.1 (sA.2.1 a)).2, (mem_continuousTwistedCocycles_iff₂.1 (sC.2.1 b)).2, (h v a c b).1.2, map_mul]; linear_combination (v y * c y - S v c y) * ω y * e x⟩
  let F : (V → ℂ_[p]) →ₗ[ℂ_[p]] (V → ℂ_[p]) →ₗ[ℂ_[p]] (V → V → ℂ_[p]) × (C → ℂ_[p]) := .mk₂ _ (fun v d => (cupProductCochain (v * ⇑ω) d, -fun c : C => ob (cupProductCochain (R v c) d)))
    (fun _ _ _ => by simp only [add_mul, map_add, LinearMap.add_apply, Prod.mk_add_mk, ← neg_add]; rfl) (fun _ _ _ => by simp only [smul_mul_assoc, map_smul, LinearMap.smul_apply, Prod.smul_mk, smul_neg]; rfl)
    (fun _ _ _ => by simp only [map_add, Prod.mk_add_mk, ← neg_add]; rfl) fun _ _ _ => by simp only [map_smul, Prod.smul_mk, smul_neg]; rfl
  let L : (V → ℂ_[p]) →ₗ[ℂ_[p]] (V → V → ℂ_[p]) × (C → ℂ_[p]) := ⟨⟨fun t => (fun x y => t (x * y) - t x - ψ x * ω x * t y, fun c => ob (cupProductCochain (M c) t)), fun _ _ => Prod.ext (by ext; simp; ring) (by ext; simp)⟩, fun _ _ => Prod.ext (by ext; simp; ring) (by ext; simp)⟩
  have FL : ∀ v d t, (t ∈ continuousSubmodule V ℂ_[p] ℂ_[p] ∧ L t = F v d) ↔ IsCupProductPrimitive₂ ψ ω v d t ∧ ∀ c ∈ C, ob (cupProductCochain (R v c) d + cupProductCochain (M c) t) = 0 := fun v d t =>
    (and_congr_right fun _ => Prod.ext_iff.trans (and_congr (funext_iff.trans (forall_congr' fun x => funext_iff.trans (forall_congr' fun y =>
      show t (x * y) - t x - ψ x * ω x * t y = v x * ω x * d y ↔ _ by rw [sub_sub, sub_eq_iff_eq_add']))) (funext_iff.trans (Subtype.forall.trans (forall₂_congr fun c _ => by
        rw [map_add, add_comm]; exact eq_neg_iff_add_eq_zero))))).trans and_assoc.symm
  clear_value F L
  obtain ⟨l, hl⟩ : ∃ l : (V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], (ψ = 1 → l = 0) ∧ (ψ ≠ 1 → l (⇑ψ - 1) = 1) := by
    by_cases o : ψ = 1
    · exact ⟨0, fun _ => rfl, (absurd o ·)⟩
    · exact (Module.Projective.exists_dual_eq_one _ fun z => o (DFunLike.ext' (sub_eq_zero.1 z))).imp fun l a => ⟨(absurd · o), fun _ => a⟩
  obtain ⟨m, hm⟩ : ∃ m : (V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], m (⇑ω - 1) = 1 := Module.Projective.exists_dual_eq_one _ fun z => n (DFunLike.ext' (sub_eq_zero.1 z))
  have zω : ⇑ω - 1 ∈ ContinuousTwistedCocycles ω := mem_continuousTwistedCocycles_iff₂.2 ⟨cω.sub continuous_const, fun u v => by simp; ring⟩
  obtain ⟨T, hT⟩ := exists_bilinear_section F L (continuousSubmodule V ℂ_[p] ℂ_[p]) (A := A) (Z := ContinuousTwistedCocycles ω) (fun v a d b => by
      obtain ⟨t, t1, t2⟩ := pr v (sA.2.1 a) d b
      obtain ⟨w, hw⟩ := exists_represent_of_ker_le ((cupProductCochain.compr₂ ob).compl₁₂ (M ∘ₗ C.subtype) (ContinuousTwistedCocycles (ψ * ω)).subtype) (ob ∘ₗ (cupProductCochain.flip d ∘ₗ R v + cupProductCochain.flip t ∘ₗ M) ∘ₗ C.subtype) fun c o => by
        obtain ⟨s, hs⟩ := o2 _ (M1 c c.2) fun w m => LinearMap.congr_fun o ⟨w, m⟩
        have : c.1 = -s • (⇑χ - 1) := funext fun y => by
          have := hs y
          simp only [hM, MonoidHom.mul_apply] at this
          simp only [Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul]
          linear_combination χ y * this - (c.1 y - s) * e y
        obtain ⟨r, hr⟩ := mem_bc_iff_smul.1 ((h v a _ (sC.1 (sub_one_mem_coboundaries₂ χ))).2.2.1 rfl)
        rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply, this, map_smul, map_smul, o3 _ (r • d - t) fun x y => ?_, smul_zero]
        have := congrFun hr x
        simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.one_apply, smul_eq_mul, MonoidHom.mul_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.flip_apply, ju, hR, hM, t2, (mem_continuousTwistedCocycles_iff₂.1 b).2] at this ⊢
        linear_combination (r * d y - t y) * e x - ω x * d y * this
      obtain ⟨w1, w2⟩ := mem_continuousTwistedCocycles_iff₂.1 w.2
      refine ⟨t - w.1, (FL _ _ _).2 ⟨⟨t1.sub w1, fun x y => by simp only [Pi.sub_apply, t2, w2, MonoidHom.mul_apply]; ring⟩, fun c o => ?_⟩⟩
      rw [map_sub, ← add_sub_assoc, map_sub, sub_eq_zero]
      exact (hw ⟨c, o⟩).symm) (sA.1 (sub_one_mem_coboundaries₂ ψ)) zω l m (-.id) (.mulRight _ ⇑ω) (fun v d b => ⟨(mem_continuousTwistedCocycles_iff₂.1 b).1.neg, by
      by_cases o : ψ = 1
      · simp [hl.1 o]
      refine congrArg _ ((FL _ _ _).2 ⟨⟨(mem_continuousTwistedCocycles_iff₂.1 b).1.neg, fun x y => by simp [(mem_continuousTwistedCocycles_iff₂.1 b).2]; ring⟩, fun c mc => ?_⟩).2
      obtain ⟨r, hr⟩ := mem_bc_iff_smul.1 ((h _ (sA.1 (sub_one_mem_coboundaries₂ ψ)) c mc).2.1 rfl o)
      refine o3 _ (r • d) fun x y => ?_
      have := congrFun hr x
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.one_apply, smul_eq_mul, MonoidHom.mul_apply, LinearMap.neg_apply, LinearMap.id_apply, ju, hR, hM, (mem_continuousTwistedCocycles_iff₂.1 b).2] at this ⊢
      linear_combination r * d y * e x - ω x * d y * this⟩) (fun v a => (FL _ _ _).2 ⟨⟨(mem_continuousTwistedCocycles_iff₂.1 (sA.2.1 a)).1.mul cω, fun x y => by simp [(mem_continuousTwistedCocycles_iff₂.1 (sA.2.1 a)).2]; ring⟩,
      fun c b => o3 _ (R v c) fun x y => by simp [(R1 v a c b).2, ju]; ring⟩) hm
  have T2 : ∀ v ∈ A, T v (⇑ω - 1) - v * ⇑ω ∈ TwistedCoboundaries (ψ * ω) := fun v a => mem_bc_iff_smul.2 ⟨-l v, by rw [(hT v a _ zω).2.2]; ext; simp; ring⟩
  have pD := @mem_pq_iff_of_mul_eq_one p _ V _ _ ω (ψ * χ) D e
  refine ⟨T, fun v a d b => ?_⟩
  obtain ⟨b, bD⟩ := pD.1 b
  obtain ⟨⟨t1, t2⟩, t3⟩ := (FL _ _ _).1 (hT v a d b).1
  refine ⟨⟨t1, t2⟩, fun o o' => by rw [o, (hT v a d b).2.1 (hl.2 o')]; simp, fun o => o ▸ T2 v a, fun k mk => ⟨?_, ?_⟩⟩
  swap
  · split_ifs with o
    · rw [comp_eq_self_of_mem_bc ((hN k mk).2.2.2 ω cω) o]
      obtain ⟨t, rfl⟩ := mem_bc_iff_smul.1 o
      have q := comp_eq_self_of_mem_bc ((hN k mk).2.2.2 _ (cψ.mul cω)) (T2 v a)
      refine (congrArg (· ∈ TwistedCoboundaries (ψ * ω)) ?_).mpr (Submodule.smul_mem _ t (sub_mem (T2 _ (sA.2.2 k mk v a)) (q ▸ T2 v a :)))
      ext; simp [-map_sub, (hN k mk).2.2.2 ω cω]; ring
    · trivial
  obtain ⟨k1, k2, k3, k4⟩ := hN k mk
  obtain ⟨⟨u1, u2⟩, u3⟩ := (FL _ _ _).1 (hT _ (sA.2.2 k mk v a) _ (comp_mem_continuousTwistedCocycles₂ k1 k2 (k4 ω cω) b)).1
  have zE : T (v ∘ k) (d ∘ k) - T v d ∘ k ∈ ContinuousTwistedCocycles (ψ * ω) := mem_continuousTwistedCocycles_iff₂.2 ⟨u1.sub (t1.comp k1), fun x y => by
    simp only [Pi.sub_apply, Function.comp_apply, k2, t2, u2, k4 ψ cψ, k4 ω cω, MonoidHom.mul_apply]; ring⟩
  refine (mem_pq_iff_of_mul_eq_one (χ := χ) fun y => by rw [MonoidHom.mul_apply]; linear_combination e y).2 ⟨zE, fun c mc => ?_⟩
  have M0 : ∀ c ∈ C, M c 1 = 0 := fun c mc => by simpa using (M1 c mc).2 1 1
  obtain ⟨f, f1, f2⟩ := o4 (cupProductCochain (M c) _) ((M1 c mc).1.fst'.mul (mem_continuousTwistedCocycles_iff₂.1 zE).1.snd') ⟨fun y => by rw [ju, M0 c mc, zero_mul], fun x y z => by simp only [ju, (M1 c mc).2, (mem_continuousTwistedCocycles_iff₂.1 zE).2]; ring⟩ (by
    have q := exists_comp_eq_of_surjective sC mk k3 c mc
    clear mc
    obtain ⟨c, mc, rfl⟩ := q
    obtain ⟨w, mw, ew⟩ := exists_comp_eq_of_surjective sD mk k3 _ ((h v a c mc).2.2.2 k mk).1
    obtain ⟨g, -, g2⟩ := bD w mw
    have R0 : R v c 1 = 0 := by simpa [M0 c mc] using (R1 v a c mc).2 1 1
    obtain ⟨f, -, f2⟩ := o4 _ (((R1 v a c mc).1.fst'.mul (mem_continuousTwistedCocycles_iff₂.1 b).1.snd').add ((M1 c mc).1.fst'.mul t1.snd')) ⟨fun y => by simp [ju, R0, M0 c mc], fun x y z => by
      simp only [Pi.add_apply, ju, (M1 c mc).2, (R1 v a c mc).2, (mem_continuousTwistedCocycles_iff₂.1 b).2, t2, MonoidHom.mul_apply]; ring⟩ (t3 c mc)
    rw [← u3 _ (sC.2.2 k mk c mc), ← sub_eq_zero, ← map_sub]
    refine o3 _ (g ∘ k - f ∘ k) fun x y => ?_
    have := congrFun ew x
    simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply, ju, k2, f2, g2, hR, hM, k4 ψ cψ, k4 ω cω, k4 χ cχ, MonoidHom.mul_apply] at this ⊢
    linear_combination g (k y) * e x + ω x * d (k y) * this)
  exact ⟨f, f1, fun x y => by rw [f2, ju, hM, MonoidHom.mul_apply]; linear_combination -f y * e x⟩
end ProPGrothendieck.VirtuallySolubleAction
