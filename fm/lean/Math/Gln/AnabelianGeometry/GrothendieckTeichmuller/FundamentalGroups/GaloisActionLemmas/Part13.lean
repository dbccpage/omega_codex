import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaloisActionLemmas.Part05
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaloisActionLemmas.Part07

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
open Polynomial
namespace EquivariantTuples

theorem Cv_gmap_cls_of_Rep {X J : Type} [TopologicalSpace X] {l : C(X, M J)} {h : X → J → ℂ}
    (h1 : Rep l h) {x y : X} (z : Path x y) (f : ℝ → J → ℂ)
    (hf : ∀ s : unitInterval, h (z s) = f s) : Cv f (profinitePathMap l (cls z)) := by
  refine ⟨l.comp z.toContinuousMap, fun s => ?_, ?_⟩
  · obtain ⟨a, ha, e⟩ := h1 (z s)
    exact ⟨a, ha.trans (hf s), e⟩
  · rw [gmap_cls_eq_cls_map]
    exact cls_congr _ _ fun s => rfl

variable {K : Type} [Field K] {I I0 J : Type}

theorem ne_add_mul_of_norm_lt (ρ : K →+* ℂ) (S : I ↪ K) (i : I) {e : ℂ}
    (hn : ∀ k ≠ i, ‖e‖ < ‖ρ (S k) - ρ (S i)‖) {w : ℂ} (hw : ‖w‖ ≤ 1) (k : I) (hki : k ≠ i) :
    ρ (S k) ≠ ρ (S i) + e * w := by
  intro hk
  have hk' : ρ (S k) - ρ (S i) = e * w := by rw [hk]; ring
  have := hn k hki
  rw [hk', norm_mul] at this
  nlinarith [norm_nonneg e]

theorem norm_circle_param (s : ℝ) : ‖unitCirclePoint₂ s‖ = 1 := by
  have : unitCirclePoint₂ s = Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I) := by
    rw [unitCirclePoint₂]; congr 1; push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem exists_isCuspLoop_and_radial_path (ρ : K →+* ℂ) (S : I ↪ K) (j : I0 ↪ I) (i : I) (hi : i ∉ Set.range j) {e : ℂ}
    (he : e ≠ 0) (hn : ∀ k ≠ i, ‖e‖ < ‖ρ (S k) - ρ (S i)‖)
    (x : PuncturedLine (cf ρ (j.trans S))) (hx : x.1 = ρ (S i)) :
    ∃ (y : PuncturedLine (cf ρ S)) (z : Path y y) (r : Path (puncturedLineInclusion ρ S j y) x), y.1 = ρ (S i) + e ∧
      (∀ s : unitInterval, (z s).1 = ρ (S i) + e * unitCirclePoint₂ s) ∧ IsCuspLoop _ i y (cls z) ∧
      ∀ s : unitInterval, (r s).1 = ρ (S i) + e * (1 - ((s : ℝ) : ℂ)) := by
  have h1 : ∀ s : ℝ, ρ (S i) + e * unitCirclePoint₂ s ∉ Set.range (cf ρ S).1 := by
    rintro s ⟨k, hk⟩
    change ρ (S k) = _ at hk
    by_cases hki : k = i
    · rw [hki, left_eq_add] at hk
      exact mul_ne_zero he (Complex.exp_ne_zero _) hk
    · exact ne_add_mul_of_norm_lt ρ S i hn (norm_circle_param s).le k hki hk
  have h2 : ∀ s : unitInterval,
      ρ (S i) + e * (1 - ((s : ℝ) : ℂ)) ∉ Set.range (cf ρ (j.trans S)).1 := by
    rintro s ⟨k, hk⟩
    change ρ (S (j k)) = _ at hk
    refine ne_add_mul_of_norm_lt ρ S i hn ?_ (j k) (fun h => hi ⟨k, h⟩) hk
    have : (1 - ((s : ℝ) : ℂ)) = ((1 - s : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [s.2.1, s.2.2]
  have c0 : unitCirclePoint₂ 0 = 1 := by simp [unitCirclePoint₂]
  have c1 : unitCirclePoint₂ 1 = 1 := by simp [unitCirclePoint₂]
  have hc : Continuous fun s : unitInterval => ρ (S i) + e * unitCirclePoint₂ s := by
    unfold unitCirclePoint₂; fun_prop
  have hc2 : Continuous fun s : unitInterval => ρ (S i) + e * (1 - ((s : ℝ) : ℂ)) := by
    fun_prop
  let y : PuncturedLine (cf ρ S) := ⟨_, h1 0⟩
  have hy : y.1 = ρ (S i) + e := by
    show ρ (S i) + e * unitCirclePoint₂ 0 = _
    rw [c0, mul_one]
  let z : Path y y := ⟨⟨fun s => ⟨_, h1 s⟩, hc.subtype_mk _⟩, rfl, Subtype.ext (by
    show ρ (S i) + e * unitCirclePoint₂ 1 = ρ (S i) + e * unitCirclePoint₂ 0
    rw [c0, c1])⟩
  let r : Path (puncturedLineInclusion ρ S j y) x := ⟨⟨fun s => ⟨_, h2 s⟩, hc2.subtype_mk _⟩,
    Subtype.ext (by
      show ρ (S i) + e * (1 - ((0 : ℝ) : ℂ)) = y.1
      rw [hy]; simp),
    Subtype.ext (by
      show ρ (S i) + e * (1 - ((1 : ℝ) : ℂ)) = x.1
      rw [hx]; simp)⟩
  refine ⟨y, z, r, hy, fun s => rfl, ⟨y, z, fun k hk => ?_, fun s => ?_, 1, P.one y, by simp⟩,
    fun s => rfl⟩
  · show ‖y.1 - ρ (S i)‖ < ‖ρ (S k) - ρ (S i)‖
    rw [hy, add_sub_cancel_left]
    exact hn k hk
  · show ρ (S i) + e * unitCirclePoint₂ s = ρ (S i) + unitCirclePoint₂ s * (y.1 - ρ (S i))
    rw [hy]; ring

theorem exists_rat_norm_lt_norm_sub [Finite I] (ι σ : K →+* ℂ) (S : I ↪ K) (i : I) : ∃ ε : ℚ, (ε : ℂ) ≠ 0 ∧
    ∀ k ≠ i, ‖(ε : ℂ)‖ < ‖ι (S k) - ι (S i)‖ ∧ ‖(ε : ℂ)‖ < ‖σ (S k) - σ (S i)‖ := by
  have hp : ∀ (ρ : K →+* ℂ) (k : {k // k ≠ i}), 0 < ‖ρ (S k) - ρ (S i)‖ := fun ρ k =>
    norm_pos_iff.2 (sub_ne_zero.2 fun h => k.2 (S.injective (ρ.injective h)))
  obtain ⟨d, hd, h⟩ := Pi.exists_forall_pos_add_lt (ι := {k // k ≠ i}) (x := fun _ => (0 : ℝ))
    (y := fun k => min ‖ι (S k) - ι (S i)‖ ‖σ (S k) - σ (S i)‖)
    (fun k => lt_min (hp ι k) (hp σ k))
  obtain ⟨q, q0, qd⟩ := exists_rat_btwn hd
  have hq : ‖(q : ℂ)‖ = q := by rw [Complex.norm_ratCast, abs_of_pos q0]
  refine ⟨q, norm_pos_iff.1 (hq ▸ q0), fun k hk => ?_⟩
  have := h ⟨k, hk⟩
  rw [zero_add, lt_min_iff] at this
  rw [hq]
  exact ⟨qd.trans this.1, qd.trans this.2⟩

theorem col_of_X_or_C (S : I ↪ K) {g : J → K[X]} (hg : Function.Injective g)
    (H : ∀ k, g k = X ∨ ∃ i, g k = C (S i)) : Col S g := by
  intro a b hab
  have hne : g a ≠ g b := hg.ne hab
  refine ⟨hne, ?_⟩
  rcases H a with ha | ⟨i, ha⟩ <;> rcases H b with hb | ⟨k, hb⟩
  · exact (hne (ha.trans hb.symm)).elim
  · rw [ha, hb]
    exact ⟨Splits.X_sub_C _, fun r hr => ⟨k, by
      simp only [IsRoot, eval_sub, eval_X, eval_C] at hr; exact (sub_eq_zero.1 hr).symm⟩⟩
  · rw [ha, hb, ← neg_sub]
    exact ⟨(Splits.X_sub_C _).neg, fun r hr => ⟨i, by
      simp only [IsRoot, eval_sub, eval_X, eval_C, eval_neg, neg_eq_zero] at hr
      exact (sub_eq_zero.1 hr).symm⟩⟩
  · rw [ha, hb] at hne ⊢
    rw [← C_sub]
    refine ⟨Splits.C _, fun r hr => (hne ?_).elim⟩
    simp only [IsRoot, eval_C] at hr
    rw [sub_eq_zero.1 hr]

theorem rep_inc_tautological (ρ : K →+* ℂ) (S : I ↪ K) : Rep (inc (cf ρ S))
    (fun z o => (Option.elim o X fun k => C (S k) : K[X]).eval₂ ρ z.1) := fun z =>
  ⟨lineToConf _ z, funext fun o => by
    cases o
    · exact (eval₂_X ρ z.1).symm
    · exact (eval₂_C ρ z.1).symm, rfl⟩

theorem eval_injective_of_rep {ρ : K →+* ℂ} {S : I ↪ K} {h : J → K[X]} {l : C(PuncturedLine (cf ρ S), M J)}
    (hl : Rep l (fun z j => (h j).eval₂ ρ z.1)) (x : PuncturedLine (cf ρ S)) {u : K} (hx : x.1 = ρ u) :
    Function.Injective fun j => (h j).eval u := by
  obtain ⟨a, ha, -⟩ := hl x
  intro j k hjk
  apply a.2
  rw [ha]
  show (h j).eval₂ ρ x.1 = (h k).eval₂ ρ x.1
  rw [hx, eval₂_at_apply, eval₂_at_apply]
  exact congrArg ρ hjk

theorem exists_radial_path_pair (hB : Base) (hRP : RootsDescendAlongEmbedding) (hMO : EquivarianceMonotone) (hCL : CuspLoopPartners) (hFZ : FZ) (hGE : StructureGaugeEquivalence) (hLIM : GaugeAtArcLimit)
    {m : ProfiniteInt₃} {B : Fam} (hS : Sys m B) {ι σ : K →+* ℂ} {E : Fam} (hP : Pre ι σ E B)
    [Finite I] [Nontrivial I] [Finite J] (S : I ↪ K) (j : I0 ↪ I) (i : I) (h : J → K[X])
    (hA : ∀ (L : Type) [Finite L] (g : L → K[X]), Function.Injective g →
      (∀ k, ∃ j, g k = h j ∨ g k = C ((h j).eval (S i))) → Col S g ∧ IsEquivariantTuple ι σ E S g)
    {l : C(PuncturedLine (cf ι (j.trans S)), M J)} {l' : C(PuncturedLine (cf σ (j.trans S)), M J)}
    (hl : Rep l (fun z j => (h j).eval₂ ι z.1)) (hl' : Rep l' (fun z j => (h j).eval₂ σ z.1))
    (x : PuncturedLine (cf ι (j.trans S))) (x' : PuncturedLine (cf σ (j.trans S)))
    (hx : x.1 = ι (S i)) (hx' : x'.1 = σ (S i)) :
    ∃ (y : PuncturedLine (cf ι S)) (y' : PuncturedLine (cf σ S)), AreTwoPlacesOfElement ι σ y y' ∧ ∃ d ∈ P (puncturedLineInclusion ι S j y) x,
      ∃ d' ∈ P (puncturedLineInclusion σ S j y') x', E _ (profinitePathMap (inc _) d) = profinitePathMap (inc _) d' ∧
        E J (profinitePathMap l d) = profinitePathMap l' d' := by
  have : Finite I0 := Finite.of_injective j j.injective
  have : CharZero K := ι.charZero
  have hi : i ∉ Set.range j := by
    rintro ⟨k, rfl⟩
    exact x.2 ⟨k, hx.symm⟩
  obtain ⟨ε, he, hn⟩ := exists_rat_norm_lt_norm_sub ι σ S i
  obtain ⟨y, z, r, hy, hz, hC, hr⟩ := exists_isCuspLoop_and_radial_path ι S j i hi he (fun k hk => (hn k hk).1) x hx
  obtain ⟨y', z', r', hy', hz', hC', hr'⟩ :=
    exists_isCuspLoop_and_radial_path σ S j i hi he (fun k hk => (hn k hk).2) x' hx'
  have hT : AreTwoPlacesOfElement ι σ y y' := ⟨S i + ε, by rw [hy, map_add, map_ratCast],
    by rw [hy', map_add, map_ratCast]⟩
  obtain ⟨c, hc, hE⟩ := hCL hB m B hS K ι σ E hP I S y y' hT i _ _ hC hC'
  have key : ∀ (L : Type) [Finite L] (g : L → K[X]),
      (∀ (L' : Type) [Finite L'] (g' : L' → K[X]), Function.Injective g' →
        (∀ k, ∃ j, g' k = g j ∨ g' k = C ((g j).eval (S i))) → Col S g' ∧ IsEquivariantTuple ι σ E S g') →
      ∀ (n : C(PuncturedLine (cf ι (j.trans S)), M L)) (n' : C(PuncturedLine (cf σ (j.trans S)), M L)),
      Rep n (fun z j => (g j).eval₂ ι z.1) → Rep n' (fun z j => (g j).eval₂ σ z.1) →
      E L (profinitePathMap n (cls r)) = profinitePathMap n' (cls r' * profinitePathMap (puncturedLineInclusion σ S j) c) := by
    intro L _ g hg n n' hn1 hn2
    rw [map_mul, ← profinitePathMap_comp]
    exact hFZ hB hRP hGE hLIM m B hS K ι σ E hP I L S i g ε (eval_injective_of_rep hn1 x hx) hg hn y y' z z'
      (fun s => ⟨hz s, hz' s⟩) c hc hE (n'.comp (puncturedLineInclusion σ S j))
      (fun w => hn2 (puncturedLineInclusion σ S j w)) _ _
      (Cv_gmap_cls_of_Rep hn1 r _ fun s => by simp only [hr s])
      (Cv_gmap_cls_of_Rep hn2 r' _ fun s => by simp only [hr' s])
  refine ⟨y, y', hT, cls r, cls_mem _, _, P.mul (cls_mem r') (P.map _ (mem_Pi.1 hc)),
    key _ _ ?_ _ _ (rep_inc_tautological ι _) (rep_inc_tautological σ _), key J h hA l l' hl hl'⟩
  intro L _ g hg H
  have H' : ∀ k, g k = X ∨ ∃ i, g k = C (S i) := by
    intro k
    obtain ⟨_ | o, e | e⟩ := H k
    · exact Or.inl e
    · exact Or.inr ⟨i, by simpa using e⟩
    · exact Or.inr ⟨j o, e⟩
    · exact Or.inr ⟨j o, by simpa using e⟩
  exact ⟨col_of_X_or_C S hg H', (hMO hB hRP B K ι σ E hP I L S g).2.2 H'⟩

theorem exists_enlarged_col_isEquivariantTuple (hB : Base) (hRP : RootsDescendAlongEmbedding) (hMO : EquivarianceMonotone) {B : Fam} {ι σ : K →+* ℂ} {E : Fam}
    (hP : Pre ι σ E B) {Cs : Set K[X]} (hC : ∀ c, C c ∈ Cs) (hW : WeaklyEquivariant ι σ E Cs) [Finite I0]
    [Finite J] (S0 : I0 ↪ K) (h : J → K[X]) (hh : ∀ j, h j ∈ Cs) (u v : K) :
    ∃ (I : Type) (_ : Finite I) (_ : Nontrivial I) (S : I ↪ K) (j : I0 ↪ I) (a b : I),
      S0 = j.trans S ∧ u = S a ∧ v = S b ∧
      ∀ (L : Type) [Finite L] (g : L → K[X]), Function.Injective g →
        (∀ k, ∃ j, g k = h j ∨ g k = C ((h j).eval u) ∨ g k = C ((h j).eval v)) →
        Col S g ∧ IsEquivariantTuple ι σ E S g := by
  let A : Set K[X] := Set.range h ∪ (Set.range (fun j => C ((h j).eval u)) ∪
    Set.range fun j => C ((h j).eval v))
  have : Finite A := ((Set.finite_range _).union
    ((Set.finite_range _).union (Set.finite_range _))).to_subtype
  obtain ⟨I1, _, _, S1, hcol, hqs⟩ := hW A Subtype.val (by
    rintro ⟨_, ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩⟩
    exacts [hh j, hC _, hC _]) Subtype.val_injective
  let T : Set K := insert u (insert v (Set.range S0 ∪ Set.range S1))
  have : Finite T := ((((Set.finite_range _).union (Set.finite_range _)).insert v).insert u).to_subtype
  let S : T ↪ K := Function.Embedding.subtype _
  let j0 : I0 ↪ T := ⟨fun k => ⟨S0 k, Or.inr (Or.inr (Or.inl ⟨k, rfl⟩))⟩,
    fun _ _ e => S0.injective (congrArg Subtype.val e)⟩
  let j1 : I1 ↪ T := ⟨fun k => ⟨S1 k, Or.inr (Or.inr (Or.inr ⟨k, rfl⟩))⟩,
    fun _ _ e => S1.injective (congrArg Subtype.val e)⟩
  have hcol' : Col S (Subtype.val : A → K[X]) := fun a b hab =>
    ⟨(hcol a b hab).1, (hcol a b hab).2.1, fun r hr => by
      obtain ⟨k, hk⟩ := (hcol a b hab).2.2 r hr
      exact ⟨j1 k, hk⟩⟩
  have hM := hMO hB hRP B K ι σ E hP T A S Subtype.val
  have hqs' : IsEquivariantTuple ι σ E S (Subtype.val : A → K[X]) := hM.1 I1 j1 hcol hqs
  refine ⟨T, this, j1.injective.nontrivial, S, j0, ⟨u, Or.inl rfl⟩, ⟨v, Or.inr (Or.inl rfl)⟩,
    rfl, rfl, rfl, fun L _ g hg H => ?_⟩
  let k : L ↪ A := ⟨fun n => ⟨g n, by
      obtain ⟨j, e | e | e⟩ := H n
      exacts [Or.inl ⟨j, e.symm⟩, Or.inr (Or.inl ⟨j, e.symm⟩), Or.inr (Or.inr ⟨j, e.symm⟩)]⟩,
    fun _ _ e => hg (congrArg Subtype.val e)⟩
  exact ⟨fun a b hab => hcol' (k a) (k b) (k.injective.ne hab), hM.2.1 L k hcol' hqs'⟩

theorem fundamentalGroupAction_eleventh_holds : WeakImpliesStrongEquivariance := by
  intro hB hRP hPA hMO hCL hFZ hGE hLIM m B hS K _ ι σ E hP Cs hC hW I0 J _ _ _ S0 h hh l l' hl hl'
    u v x y x' y' hx hy hx' hy' p hp p' hp' hE
  obtain ⟨I, _, _, S, j, a, b, rfl, rfl, rfl, hA⟩ := exists_enlarged_col_isEquivariantTuple hB hRP hMO hP hC hW S0 h hh u v
  obtain ⟨s, s', hs, d, hd, d', hd', e1, e2⟩ := exists_radial_path_pair hB hRP hMO hCL hFZ hGE hLIM hS hP S j a h
    (fun L _ g hg H => hA L g hg fun k => (H k).imp fun _ e => e.imp id Or.inl) hl hl' x x' hx hx'
  obtain ⟨t, t', ht, f, hf, f', hf', e3, e4⟩ := exists_radial_path_pair hB hRP hMO hCL hFZ hGE hLIM hS hP S j b h
    (fun L _ g hg H => hA L g hg fun k => (H k).imp fun _ e => e.imp id Or.inr) hl hl' y y' hy hy'
  obtain ⟨q, hq, eq⟩ : ∃ q ∈ P s t, profinitePathMap (puncturedLineInclusion ι S j) q = f⁻¹ * p * d :=
    (hB.fi I I0 j (cf ι S) s t).1 (P.mul (P.mul (P.inv hf) hp) hd)
  obtain ⟨q', ⟨hq', eq'⟩, -⟩ := (hPA hB B K ι σ E hP I S s t s' t' hs ht).1 q hq
  obtain ⟨u, hs, hs'⟩ := hs
  obtain ⟨v, ht, ht'⟩ := ht
  have e5 : E _ (profinitePathMap (inc _) (profinitePathMap (puncturedLineInclusion ι S j) q)) =
      profinitePathMap (inc _) (profinitePathMap (puncturedLineInclusion σ S j) q') := by
    rw [← profinitePathMap_comp, ← profinitePathMap_comp, puncturedLineInclusion_inc, puncturedLineInclusion_inc, profinitePathMap_comp, profinitePathMap_comp, ← eq']
    exact (hP.forgetAux (Option I) (Option I0) _ _ _ _ (profinitePathMap_inc_mem_consTuple hs ht hq)).symm
  have ep : p = f * profinitePathMap (puncturedLineInclusion ι S j) q * d⁻¹ := by rw [eq]; group
  have ep' : p' = f' * profinitePathMap (puncturedLineInclusion σ S j) q' * d'⁻¹ := by
    refine ((hPA hB B K ι σ E hP I0 _ x y x' y' ⟨_, hx, hx'⟩ ⟨_, hy, hy'⟩).1 p hp).unique
      ⟨hp', hE⟩ ⟨P.mul (P.mul hf' (P.map _ hq')) (P.inv hd'), ?_⟩
    rw [ep]
    simp only [map_mul, map_inv, e1, e3, e5]
  have hinj : Function.Injective h := fun c c' e =>
    eval_injective_of_rep hl x hx (congrArg (eval (S a)) e)
  have e6 := (hA J h hinj fun k => ⟨k, Or.inl rfl⟩).2 (l.comp (puncturedLineInclusion ι S j))
    (l'.comp (puncturedLineInclusion σ S j)) (fun w => hl (puncturedLineInclusion ι S j w)) (fun w => hl' (puncturedLineInclusion σ S j w))
    u v s t s' t' hs ht hs' ht' q hq q' hq' eq'
  rw [profinitePathMap_comp, profinitePathMap_comp] at e6
  rw [ep, ep']
  simp only [map_mul, map_inv, e2, e4, e6]

end EquivariantTuples
end PadicSections.GrothendieckTeichmullerTheory
