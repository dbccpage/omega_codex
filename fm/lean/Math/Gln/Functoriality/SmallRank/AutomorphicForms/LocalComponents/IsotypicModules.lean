import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
import Gln.Functoriality.SmallRank.LFunctions.ZetaIntegralNonvanishing.PeterWeylAveraging
import Gln.Functoriality.SmallRank.HarmonicAnalysis.UnitaryRepresentations.PeterWeyl
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.GaussIntegral
section
open NumberField IsDedekindDomain Matrix MeasureTheory MeasureTheory.Measure Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.Loc
open SymplecticTransfer (rt)
theorem exists_back {I V M : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]
    (oV : I → V →ₗ[ℂ] V) (oM : I → M →ₗ[ℂ] M)
    (hM : ∀ W : Submodule ℂ M, (∀ i, ∀ m ∈ W, oM i m ∈ W) → W = ⊥ ∨ W = ⊤) (𝓣 : Set (M →ₗ[ℂ] V))
    (hT : ∀ T ∈ 𝓣, ∀ i m, T (oM i m) = oV i (T m))
    (hs : ∀ x, x ∈ Submodule.span ℂ {y | ∃ T ∈ 𝓣, y ∈ T.range}) {x : V} (hx : x ≠ 0) :
    ∃ p : V →ₗ[ℂ] M, (∀ i y, p (oV i y) = oM i (p y)) ∧ p x ≠ 0 := by
  let St : Submodule ℂ V → Prop := fun N => ∀ i, ∀ y ∈ N, oV i y ∈ N
  obtain ⟨N, -, hN⟩ := zorn_le_nonempty₀ {N : Submodule ℂ V | St N ∧ x ∉ N} (fun c hc hch N0 h0 =>
    ⟨sSup c, ⟨fun i y hy => by
      obtain ⟨N, a, b⟩ := (Submodule.mem_sSup_of_directed ⟨_, h0⟩ hch.directedOn).1 hy
      exact le_sSup a ((hc a).1 i y b), fun hy => by
      obtain ⟨N, a, b⟩ := (Submodule.mem_sSup_of_directed ⟨_, h0⟩ hch.directedOn).1 hy
      exact (hc a).2 b⟩, fun _ => le_sSup⟩) ⊥ ⟨fun i y hy => by simp_all, by simpa using hx⟩
  have st : ∀ T ∈ 𝓣, St (N ⊔ T.range) := fun T h i y hy => by
    obtain ⟨a, ha, _, ⟨m, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hy
    rw [map_add, ← hT T h]
    exact Submodule.add_mem_sup (hN.1.1 i a ha) ⟨_, rfl⟩
  have big : ∀ T ∈ 𝓣, ¬ T.range ≤ N → x ∈ N ⊔ T.range := fun T h hn => by_contra fun hx =>
    hn (le_sup_right.trans (hN.2 ⟨st T h, hx⟩ le_sup_left))
  have cm : ∀ T ∈ 𝓣, ∀ N', St N' → T.range ≤ N' ∨ ∀ m, T m ∈ N' → m = 0 := fun T h N' s =>
    (hM (N'.comap T) fun i m hm => by simpa [hT T h] using s i _ hm).symm.imp
      (fun e => by rintro _ ⟨m, rfl⟩; exact (e.ge trivial : m ∈ N'.comap T)) fun e m hm => (Submodule.eq_bot_iff _).1 e m hm
  obtain ⟨T, h, hn⟩ : ∃ T ∈ 𝓣, ¬ T.range ≤ N := by
    by_contra! hc
    exact hN.1.2 (Submodule.span_le.2 (by rintro y ⟨T, h, hy⟩; exact hc T h hy) (hs x))
  have h0 := (cm T h N hN.1.1).resolve_left hn
  have top : ∀ y, y ∈ N ⊔ T.range := fun y => Submodule.span_le.2 (by
    rintro y ⟨T', h', hy⟩
    by_cases c : T'.range ≤ N
    · exact (le_sup_left : N ≤ _) (c hy)
    refine ((cm T' h' _ (st T h)).resolve_right fun z => hN.1.2 ?_) hy
    obtain ⟨a, ha, _, ⟨m, rfl⟩, e⟩ := Submodule.mem_sup.1 (big T' h' c)
    have : m = 0 := z m (by
      rw [eq_sub_of_add_eq' e]; exact sub_mem (big T h hn) ((le_sup_left : N ≤ _) ha))
    rw [← e, this, map_zero, add_zero]; exact ha) (hs y)
  have inj : Function.Injective T := (injective_iff_map_eq_zero T).2 fun m e => h0 m (e ▸ N.zero_mem)
  have ic : IsCompl T.range N := ⟨Submodule.disjoint_def.2 (by
    rintro _ ⟨m, rfl⟩ hm; rw [h0 m hm, map_zero]), codisjoint_iff.2 (by
      rw [sup_comm]; exact Submodule.eq_top_iff'.2 top)⟩
  have k : ∀ a ∈ N, ∀ m, LinearMap.linearProjOfIsCompl N T inj ic (a + T m) = m := fun a ha m => by
    rw [map_add, LinearMap.linearProjOfIsCompl_apply_left, LinearMap.linearProjOfIsCompl_apply_right' _ _ _ _ _ ha,
      zero_add]
  refine ⟨LinearMap.linearProjOfIsCompl N T inj ic, fun i y => ?_, fun e => hN.1.2 ?_⟩
  · obtain ⟨a, ha, _, ⟨m, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (top y)
    rw [k a ha, map_add, ← hT T h, k _ (hN.1.1 i a ha)]
  · obtain ⟨a, ha, _, ⟨m, rfl⟩, e'⟩ := Submodule.mem_sup.1 (top x)
    rw [← e', k a ha] at e
    rw [← e', e, map_zero, add_zero]; exact ha
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem exists_proj (hA : T.HeckeAbs) (hI : T.Inv) (π : Cusp K (Fin n)) (C : Subgroup (GA K (Fin n)))
    (hC : IsClosed (C : Set (GA K (Fin n)))) (hCK : C ≤ StandardMaximalCompactAdelic K n) {φ0} (h0 : φ0 ∈ π.1) (hn : φ0 ≠ 0) :
    ∃ E : (GA K (Fin n) → ℂ) →ₗ[ℂ] (GA K (Fin n) → ℂ), E φ0 ≠ 0 ∧
      (∀ φ ∈ π.1, E φ ∈ π.1 ∧ IsRightTranslationFinite (C : Set _) (E φ)) ∧
      (∀ h, (∀ k ∈ C, h * k = k * h) → ∀ φ ∈ π.1, E (rt h φ) = rt h (E φ)) ∧
      ∀ c : ℝ → GA K (Fin n), Continuous c → (∀ s t, c (s + t) = c s * c t) →
        (∀ t, ∀ k ∈ C, c t * k = k * c t) → ∀ φ ∈ π.1, ∀ ψ ∈ π.1,
        (∀ g, HasDerivAt (fun t => φ (g * c t)) (ψ g) 0) →
        ∀ g, HasDerivAt (fun t => E φ (g * c t)) (E ψ g) 0 := by
  have : CompactSpace C := isCompact_iff_compactSpace.1 (isCompact_adelicMaximalCompact₄.of_isClosed_subset hC hCK)
  let : MeasurableSpace C := _root_.borel C
  have : BorelSpace C := ⟨rfl⟩
  have ct : ∀ φ ∈ π.1, Continuous φ := fun φ h => ((hI K _ π).2.2.1 φ h).1
  obtain ⟨g0, hg⟩ := Function.ne_iff.1 hn
  obtain ⟨α, a1, a2, -, a3⟩ := SymplecticTransfer.E5.exists_leftFinite_peterWeyl_integral_ne_zero WhittakerFunctionals.peterWeylDensity_holds (T := fun k : C => φ0 (g0 * k))
    ((ct _ h0).comp (by fun_prop)) (Function.ne_iff.2 ⟨1, by simpa using hg⟩)
  set ν := SymplecticTransfer.normalizedHaar C Set.univ
  have it : ∀ {β : C → ℂ}, Continuous β → ∀ φ ∈ π.1, ∀ g, Integrable (fun k : C => β k * φ (g * k)) ν :=
    fun hβ φ h g => SymplecticTransfer.E5.int_cont (hβ.mul ((ct _ h).comp (by fun_prop)))
  let E0 : π.1 →ₗ[ℂ] (GA K (Fin n) → ℂ) :=
    { toFun := fun φ g => ∫ k : C, α k * φ.1 (g * k) ∂ν
      map_add' := fun a b => funext fun g => by
        simpa [mul_add] using integral_add (it a1 _ a.2 g) (it a1 _ b.2 g)
      map_smul' := fun c a => funext fun g => by simp [← integral_const_mul, mul_left_comm] }
  obtain ⟨E, hE⟩ := LinearMap.exists_extend E0
  have e : ∀ φ ∈ π.1, E φ = fun g => ∫ k : C, α k * φ (g * k) ∂ν := fun φ h =>
    DFunLike.congr_fun hE ⟨φ, h⟩
  refine ⟨E, Function.ne_iff.2 ⟨g0, by rw [e _ h0]; exact a3⟩, fun φ h => ⟨?_, ?_⟩, fun h hh φ hφ => ?_,
    fun c c1 c2 c3 φ hφ ψ hψ hd g => ?_⟩
  · rw [e _ h]; exact conv_mem hA π ν continuous_subtype_val (fun k => hCK k.2) a1 h
  · set W := Submodule.span ℂ (Set.range fun k0 : C => fun k => α (k0 * k))
    have wc : ∀ β ∈ W, Continuous β := fun β hβ => by
      induction hβ using Submodule.span_induction with
      | mem x hx => obtain ⟨k, rfl⟩ := hx; fun_prop
      | zero => exact continuous_const
      | add x y _ _ a b => exact a.add b
      | smul c x _ a => exact a.const_smul c
    let L : W →ₗ[ℂ] (GA K (Fin n) → ℂ) :=
      { toFun := fun β g => ∫ k : C, β.1 k * φ (g * k) ∂ν
        map_add' := fun a b => funext fun g => by
          simpa [add_mul] using integral_add (it (wc _ a.2) _ h g) (it (wc _ b.2) _ h g)
        map_smul' := fun c a => funext fun g => by simp [← integral_const_mul, mul_assoc] }
    have : FiniteDimensional ℂ W := a2
    refine Submodule.finiteDimensional_of_le (S₂ := L.range) (Submodule.span_le.2 ?_)
    rintro _ ⟨k, hk, rfl⟩
    refine ⟨⟨_, Submodule.subset_span ⟨(⟨k, hk⟩ : C)⁻¹, rfl⟩⟩, funext fun g => ?_⟩
    rw [e _ h]
    show ∫ x : C, α (_ * x) * φ (g * x) ∂ν = ∫ x : C, α x * φ (g * k * x) ∂ν
    rw [← integral_mul_left_eq_self _ (⟨k, hk⟩ : C)]
    simp [mul_assoc]
  · rw [e _ hφ, e _ ((hI K _ π).1 h φ hφ)]
    ext g
    simp only [rt, mul_assoc]
    exact integral_congr_ae (.of_forall fun k => by simp only [hh _ k.2])
  · rw [e _ hφ, e _ hψ]
    have cψ : Continuous fun p : ℝ × C => α p.2 * ψ (g * p.2 * c p.1) :=
      (a1.comp continuous_snd).mul ((ct _ hψ).comp (by fun_prop))
    obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : ℝ) 1).prod isCompact_univ).exists_bound_of_continuousOn
      cψ.continuousOn
    have c0 : c 0 = 1 := by have := c2 0 0; rw [add_zero] at this; exact left_eq_mul.1 this
    have := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (bound := fun _ => B)
      (F := fun t (k : C) => α k * φ (g * c t * k)) (F' := fun t k => α k * ψ (g * k * c t))
      (Metric.closedBall_mem_nhds (0 : ℝ) one_pos) (.of_forall fun t => (it a1 _ hφ _).1) (it a1 _ hφ _)
      (cψ.comp (Continuous.prodMk_right 0)).aestronglyMeasurable
      (.of_forall fun k t ht => hB (t, k) ⟨ht, trivial⟩) (integrable_const _)
      (.of_forall fun k t _ => ?_)).2
    · simpa only [c0, mul_one] using this
    refine HasDerivAt.const_mul _ ?_
    have h1 := hd (g * k * c t)
    rw [← sub_self t] at h1
    refine (h1.comp_sub_const t t).congr_of_eventuallyEq (.of_forall fun s => congrArg φ ?_)
    rw [mul_assoc g, c3 _ _ k.2, mul_assoc (g * k), ← c2, add_sub_cancel, mul_assoc]
end AutomorphicRepresentationsGL.Loc
end
end
section
open Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.Loc
open SymplecticTransfer (rt)
open AutomorphicComparison (Rp)
theorem exists_back' {I V M : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]
    (R : I → Submodule ℂ (V × V)) (hR : ∀ i y, (0, y) ∈ R i → y = 0) (oM : I → M →ₗ[ℂ] M)
    (hM : ∀ W : Submodule ℂ M, (∀ i, ∀ m ∈ W, oM i m ∈ W) → W = ⊥ ∨ W = ⊤) (𝓣 : Set (M →ₗ[ℂ] V))
    (hT : ∀ T ∈ 𝓣, ∀ i m, (T m, T (oM i m)) ∈ R i) {S : Submodule ℂ V}
    (hS : S = Submodule.span ℂ {y | ∃ T ∈ 𝓣, y ∈ T.range}) {x : V} (hx : x ∈ S) (h0 : x ≠ 0) :
    ∃ p : V →ₗ[ℂ] M, (∀ i, ∀ y ∈ S, ∀ y', (y, y') ∈ R i → p y' = oM i (p y)) ∧ p x ≠ 0 := by
  have u : ∀ i y a b, (y, a) ∈ R i → (y, b) ∈ R i → a = b := fun i y a b h h' =>
    sub_eq_zero.1 (hR i _ (by simpa using sub_mem h h'))
  have le : ∀ T ∈ 𝓣, ∀ m, T m ∈ S := fun T h m => hS ▸ Submodule.subset_span ⟨T, h, m, rfl⟩
  have ex : ∀ i (y : S), ∃ y' : S, (y.1, y'.1) ∈ R i := fun i ⟨y, hy⟩ => by
    suffices ∃ y' ∈ S, (y, y') ∈ R i by obtain ⟨a, b, c⟩ := this; exact ⟨⟨a, b⟩, c⟩
    replace hy := hS.le hy
    induction hy using Submodule.span_induction with
    | mem x hx => obtain ⟨T, h, m, rfl⟩ := hx; exact ⟨_, le T h _, hT T h i m⟩
    | zero => exact ⟨0, zero_mem _, zero_mem _⟩
    | add x y _ _ a b =>
      obtain ⟨a, a1, a2⟩ := a; obtain ⟨b, b1, b2⟩ := b; exact ⟨_, add_mem a1 b1, add_mem a2 b2⟩
    | smul c x _ a => obtain ⟨a, a1, a2⟩ := a; exact ⟨_, S.smul_mem c a1, (R i).smul_mem c a2⟩
  choose o ho using ex
  let oV : I → S →ₗ[ℂ] S := fun i =>
    { toFun := o i
      map_add' := fun a b => Subtype.ext (u i _ _ _ (ho i _) (add_mem (ho i a) (ho i b)))
      map_smul' := fun c a => Subtype.ext (u i _ _ _ (ho i _) ((R i).smul_mem c (ho i a))) }
  obtain ⟨p, h1, h2⟩ := exists_back oV oM hM {T | S.subtype ∘ₗ T ∈ 𝓣}
    (fun T h i m => Subtype.ext (u i _ _ _ (hT _ h i m) (ho i (T m)))) (fun y => by
      have : y.1 ∈ (Submodule.span ℂ {y : S | ∃ T ∈ {T | S.subtype ∘ₗ T ∈ 𝓣}, y ∈ T.range}).map S.subtype := by
        refine (hS.le.trans (Submodule.span_le.2 ?_)) y.2
        rintro _ ⟨T, h, m, rfl⟩
        exact ⟨⟨_, le T h m⟩, Submodule.subset_span ⟨T.codRestrict S (le T h), h, m, rfl⟩, rfl⟩
      obtain ⟨z, a, b⟩ := this
      exact Subtype.ext b ▸ a) (x := ⟨x, hx⟩) fun e => h0 (congrArg Subtype.val e)
  obtain ⟨q, hq⟩ := LinearMap.exists_extend p
  have e : ∀ y : S, q y = p y := fun y => DFunLike.congr_fun hq y
  refine ⟨q, fun i y hy y' h => ?_, by rw [e ⟨x, hx⟩]; exact h2⟩
  rw [u i _ _ _ h (ho i ⟨y, hy⟩), e, e ⟨y, hy⟩]; exact h1 i _
variable {H : Type} [Group H]
def rtL (h : H) : (H → ℂ) →ₗ[ℂ] (H → ℂ) := LinearMap.funLeft ℂ ℂ (· * h)
theorem rightTranslate_mul_eq (a b : H) (f : H → ℂ) : rt (a * b) f = rt a (rt b f) := funext fun g => by simp [rt, mul_assoc]
theorem finiteUnder_of_translates_of_finiteDimensional {Y : Type} [AddCommGroup Y] [Module ℂ Y] (J : Y →ₗ[ℂ] (H → ℂ)) (W : Submodule ℂ Y)
    [FiniteDimensional ℂ W] {C K : Set H} (h1 : ∀ y ∈ W, IsRightTranslationFinite C (J y)) {φ : H → ℂ}
    (h2 : ∀ k ∈ K, ∃ c ∈ C, ∃ y ∈ W, rt k φ = rt c (J y)) : IsRightTranslationFinite K φ := by
  obtain ⟨s, hs⟩ := (Module.Finite.iff_fg (N := W)).1 inferInstance
  have : ∀ y : s, FiniteDimensional ℂ (Submodule.span ℂ ((fun k => rt k (J y)) '' C)) := fun y =>
    h1 y (hs ▸ Submodule.subset_span y.2)
  refine Submodule.finiteDimensional_of_le (S₂ := ⨆ y : s, Submodule.span ℂ ((fun k => rt k (J y)) '' C))
    (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  obtain ⟨c, hc, y, hy, e⟩ := h2 k hk
  rw [← hs] at hy
  have : Submodule.span ℂ (s : Set Y) ≤ Submodule.comap (rtL c ∘ₗ J)
      (⨆ y : s, Submodule.span ℂ ((fun k => rt k (J y)) '' C)) := Submodule.span_le.2 fun y hy =>
    Submodule.mem_iSup_of_mem (p := fun y : s => Submodule.span ℂ ((fun k => rt k (J y)) '' C)) ⟨y, hy⟩
      (Submodule.subset_span ⟨c, hc, rfl⟩)
  show rt k φ ∈ _
  rw [e]; exact this hy
theorem RIso.symm {a b : Rp H} (h : IsIsomorphicRep a b) : IsIsomorphicRep b a :=
  let ⟨e, h⟩ := h; ⟨e.symm, fun g y => e.injective (by simp [h])⟩
theorem RIso.trans {a b c : Rp H} (h : IsIsomorphicRep a b) (h' : IsIsomorphicRep b c) : IsIsomorphicRep a c :=
  let ⟨e, h⟩ := h; let ⟨e', h'⟩ := h'; ⟨e.trans e', fun g y => by simp [h, h']⟩
theorem inj_of {a : Rp H} (ha : SymplecticTransfer.Irred a.π) {V : Type} [AddCommGroup V] [Module ℂ V] {j : a.Y →ₗ[ℂ] V}
    (h0 : j ≠ 0) (h : ∀ g y, j y = 0 → j (a.π g y) = 0) : Function.Injective j :=
  LinearMap.ker_eq_bot.1 ((ha.2 _ h).resolve_right fun e => h0 (LinearMap.ker_eq_top.1 e))
theorem iso_of_irreducible_of_ne_zero {a b : Rp H} (ha : SymplecticTransfer.Irred a.π) (hb : SymplecticTransfer.Irred b.π) (f : a.Y →ₗ[ℂ] b.Y) (h0 : f ≠ 0)
    (h : ∀ g y, f (a.π g y) = b.π g (f y)) : IsIsomorphicRep a b :=
  ⟨.ofBijective f ⟨inj_of ha h0 fun g y e => by rw [h, e, map_zero], LinearMap.range_eq_top.1
    ((hb.2 _ (by rintro g _ ⟨y, rfl⟩; exact ⟨_, h g y⟩)).resolve_left
      fun e => h0 (LinearMap.range_eq_bot.1 e))⟩, h⟩
theorem good_of {H' : Type} [Group H'] [TopologicalSpace H] [TopologicalSpace H'] [IsTopologicalGroup H']
    {a : Rp H} {b : Rp H'} (ha : a.Good) {σ : ℂ →+* ℂ} [RingHomSurjective σ] (e : a.Y →ₛₗ[σ] b.Y)
    (he : Function.Bijective e) (θ : H' → H) (hθ : Continuous θ) (hs : Function.Surjective θ)
    (h1 : θ 1 = 1) (c : H' → ℂ) (c0 : ∀ g, c g ≠ 0) (c1 : ∀ᶠ g in 𝓝 1, c g = 1)
    (h : ∀ g y, b.π g (e y) = c g • e (a.π (θ g) y)) : b.Good := by
  refine ⟨fun y => ?_, ?_, fun W hW => ?_⟩
  · obtain ⟨y, rfl⟩ := he.2 y
    let S : Subgroup H' :=
      { carrier := {g | b.π g (e y) = e y}
        mul_mem' := fun {g g'} h h' => by
          simp only [Set.mem_ofPred_eq, map_mul, Module.End.mul_apply] at *; rw [h', h]
        one_mem' := by simp
        inv_mem' := fun {g} h => by
          simp only [Set.mem_ofPred_eq] at *
          nth_rw 1 [← h]; rw [← Module.End.mul_apply, ← map_mul]; simp }
    refine Subgroup.isOpen_of_mem_nhds S (g := 1) ?_
    filter_upwards [c1, ((ha.1 y).preimage hθ).mem_nhds (by simp [h1])] with g a b
    show _ = _
    rw [h, a, one_smul, show _ = y from b]
  · have := ha.2.1; exact he.1.nontrivial
  · refine (ha.2.2 (W.comap e) fun g y hy => ?_).imp (fun z => ?_) fun z => ?_
    · obtain ⟨g, rfl⟩ := hs g
      have := W.smul_mem (c g)⁻¹ (hW g _ hy)
      rwa [h, inv_smul_smul₀ (c0 g)] at this
    · refine (Submodule.eq_bot_iff _).2 fun y hy => ?_
      obtain ⟨y, rfl⟩ := he.2 y
      rw [(Submodule.eq_bot_iff _).1 z y hy, map_zero]
    · refine Submodule.eq_top_iff'.2 fun y => ?_
      obtain ⟨y, rfl⟩ := he.2 y
      exact Submodule.eq_top_iff'.1 z y
end AutomorphicRepresentationsGL.Loc
end
end
section
open Matrix Filter Topology
open scoped ContDiff
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.Loc
open SymplecticTransfer (rt)
variable {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] [DecidableEq ι]
theorem expG_val (X : Matrix ι ι 𝕜) (t : ℝ) : (matrixExpGL X t).val = NormedSpace.exp ((t : 𝕜) • X) := rfl
theorem expG_add (X : Matrix ι ι 𝕜) (s t : ℝ) : matrixExpGL X (s + t) = matrixExpGL X s * matrixExpGL X t := Units.ext (by
  simp only [Units.val_mul, expG_val, RCLike.ofReal_add, add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl X).smul_left _).smul_right _))
theorem expG_zero (X : Matrix ι ι 𝕜) : matrixExpGL X 0 = 1 := Units.ext (by simp [expG_val])
theorem expG_neg (X : Matrix ι ι 𝕜) (t : ℝ) : matrixExpGL X (-t) = (matrixExpGL X t)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← expG_add, neg_add_cancel, expG_zero])
theorem expG_conj (X : Matrix ι ι 𝕜) (k : GL ι 𝕜) (t : ℝ) :
    matrixExpGL (k.val * X * (k⁻¹).val) t = k * matrixExpGL X t * k⁻¹ := Units.ext (by
  simp only [Units.val_mul, expG_val]
  rw [← Matrix.exp_units_conj]; simp)
set_option backward.isDefEq.respectTransparency false in
theorem exp_deriv (X : Matrix ι ι 𝕜) (s : ℝ) (a b : ι) :
    HasDerivAt (fun t : ℝ => (matrixExpGL X t).val a b) (((matrixExpGL X s).val * X) a b) s := by
  open scoped Matrix.Norms.Operator in
  have h := hasDerivAt_exp_smul_const (𝕂 := 𝕜) X (s : 𝕜)
  let L : Matrix ι ι 𝕜 →L[𝕜] 𝕜 := ⟨Matrix.entryLinearMap 𝕜 𝕜 a b, continuous_id.matrix_elem a b⟩
  have h2 := (L.hasFDerivAt.comp_hasDerivAt _ h).hasFDerivAt.restrictScalars ℝ
  refine (h2.comp_hasDerivAt s (RCLike.ofRealCLM (K := 𝕜)).hasDerivAt).congr_deriv ?_
  simp [L, expG_val]
theorem continuous_expG (X : Matrix ι ι 𝕜) : Continuous (matrixExpGL X) := by
  have : ∀ a b, Continuous fun t => (matrixExpGL X t).val a b := fun a b =>
    continuous_iff_continuousAt.2 fun s => (exp_deriv X s a b).continuousAt
  exact SymplecticTransfer.cont_gl this fun a b => by
    simp only [← expG_neg]; exact (this a b).comp continuous_neg
def ent (g : GL ι 𝕜) : ι → ι → 𝕜 := fun a b => g.val a b
def InvertibleMatrixSet (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] [DecidableEq ι] : Set (ι → ι → 𝕜) :=
  {x | (Matrix.of x).det ≠ 0}
theorem contDiff_det_of_entries {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : E → Matrix ι ι 𝕜}
    (h : ∀ a b, ContDiff ℝ ∞ fun x => M x a b) : ContDiff ℝ ∞ fun x => (M x).det := by
  simp only [det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => h _ _)
theorem contDiff_det_matrixOf : ContDiff ℝ ∞ fun x : ι → ι → 𝕜 => (Matrix.of x).det := contDiff_det_of_entries fun a b => by
  simp only [of_apply]; fun_prop
theorem isOpen_invertibleMatrixSet : IsOpen (InvertibleMatrixSet 𝕜 ι) := isOpen_ne_fun contDiff_det_matrixOf.continuous continuous_const
theorem ent_mem (g : GL ι 𝕜) : ent g ∈ InvertibleMatrixSet 𝕜 ι := g.det_ne_zero
theorem ent_deriv (g : GL ι 𝕜) (X : Matrix ι ι 𝕜) :
    HasDerivAt (fun t => ent (g * matrixExpGL X t)) (fun a b => (g.val * X) a b) 0 := by
  refine hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun b => ?_
  simp only [ent, Units.val_mul, mul_apply]
  exact HasDerivAt.fun_sum fun c _ => by simpa [expG_zero] using (exp_deriv X 0 c b).const_mul (g.val a c)
variable {f f' : GL ι 𝕜 → ℂ}
theorem hasDerivAt_mul_expG_fderiv {F : (ι → ι → 𝕜) → ℂ} (h : ContDiffOn ℝ ∞ F (InvertibleMatrixSet 𝕜 ι)) (e : ∀ g, f g = F (ent g)) (X g) :
    HasDerivAt (fun t => f (g * matrixExpGL X t)) (fderiv ℝ F (ent g) fun a b => (g.val * X) a b) 0 := by
  simp only [e]
  refine HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (((h.contDiffAt (isOpen_invertibleMatrixSet.mem_nhds (ent_mem g))).differentiableAt
    (by simp)).hasFDerivAt) (ent_deriv g X) (by simp [expG_zero])
abbrev lD (X : Matrix ι ι 𝕜) (f : GL ι 𝕜 → ℂ) := lieDerivativeAlong (MonoidHom.id _) X f
theorem hasDerivAt_lD_of_smoothG (h : SmoothG f) (X g) : HasDerivAt (fun t => f (g * matrixExpGL X t)) (lD X f g) 0 :=
  let ⟨_, h, e⟩ := h; (hasDerivAt_mul_expG_fderiv h e X g).differentiableAt.hasDerivAt
theorem lD_eq_of_hasDerivAt {X g z} (h : HasDerivAt (fun t => f (g * matrixExpGL X t)) z 0) : lD X f g = z := h.deriv
theorem smoothG_continuous_comp (h : SmoothG f) {Y : Type} [TopologicalSpace Y] {γ : Y → GL ι 𝕜}
    (hγ : ∀ a b, Continuous fun y => (γ y).val a b) : Continuous fun y => f (γ y) := by
  obtain ⟨F, h, e⟩ := h
  simp only [e]
  exact h.continuousOn.comp_continuous (continuous_pi fun a => continuous_pi (hγ a)) fun y => ent_mem (γ y)
theorem smoothG_const (c : ℂ) : SmoothG fun _ : GL ι 𝕜 => c := ⟨fun _ => c, contDiffOn_const, fun _ => rfl⟩
theorem smoothG_add₂ (h : SmoothG f) (h' : SmoothG f') : SmoothG (f + f') :=
  let ⟨_, h, e⟩ := h; let ⟨_, h', e'⟩ := h'; ⟨_, h.add h', fun g => by rw [Pi.add_apply, e, e']⟩
theorem smoothG_mul (h : SmoothG f) (h' : SmoothG f') : SmoothG (f * f') :=
  let ⟨_, h, e⟩ := h; let ⟨_, h', e'⟩ := h'; ⟨_, h.mul h', fun g => by rw [Pi.mul_apply, e, e']⟩
theorem smoothG_smul (c : ℂ) (h : SmoothG f) : SmoothG (c • f) := smoothG_mul (smoothG_const c) h
theorem smoothG_star (h : SmoothG f) : SmoothG (star f) :=
  let ⟨_, h, e⟩ := h; ⟨_, Complex.conjCLE.contDiff.comp_contDiffOn h, fun g => by rw [Pi.star_apply, e]; rfl⟩
theorem smoothG_comp (h : SmoothG f) {θ : GL ι 𝕜 → GL ι 𝕜} (hθ : ∀ a b, ∃ F : (ι → ι → 𝕜) → 𝕜,
    ContDiffOn ℝ ∞ F (InvertibleMatrixSet 𝕜 ι) ∧ ∀ g, (θ g).val a b = F (ent g)) : SmoothG (f ∘ θ) := by
  obtain ⟨F, h, e⟩ := h
  choose G h1 h2 using hθ
  refine ⟨F ∘ fun x a b => G a b x, h.comp (contDiffOn_pi.2 fun a => contDiffOn_pi.2 (h1 a)) fun x hx => ?_,
    fun g => by simp only [Function.comp, e, h2]; rfl⟩
  have := ent_mem (θ (GeneralLinearGroup.mkOfDetNeZero (of x) hx))
  rwa [show ent (θ _) = _ from funext fun a => funext fun b => h2 a b _] at this
theorem smoothG_rightTranslate (h : SmoothG f) (k) : SmoothG (rt k f) := smoothG_comp h (θ := (· * k)) fun a b =>
  ⟨fun x => ∑ c, x a c * k.val c b, by fun_prop, fun _ => rfl⟩
theorem smoothG_lieDerivative (h : SmoothG f) (X) : SmoothG (lD X f) := by
  obtain ⟨F, h, e⟩ := h
  refine ⟨fun x => fderiv ℝ F x fun a b => ∑ c, x a c * X c b, ContDiffOn.clm_apply
    (((contDiffOn_infty_iff_fderiv_of_isOpen isOpen_invertibleMatrixSet).1 h).2) (by fun_prop), fun g => lD_eq_of_hasDerivAt (hasDerivAt_mul_expG_fderiv h e X g)⟩
def SmS (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] [DecidableEq ι] : Submodule ℂ (GL ι 𝕜 → ℂ) where
  carrier := {f | SmoothG f}
  add_mem' := smoothG_add₂
  zero_mem' := smoothG_const 0
  smul_mem' c _ := smoothG_smul c
def lL (X : Matrix ι ι 𝕜) : SmS 𝕜 ι →ₗ[ℂ] (GL ι 𝕜 → ℂ) where
  toFun f := lD X f.1
  map_add' a b := funext fun g => lD_eq_of_hasDerivAt ((hasDerivAt_lD_of_smoothG a.2 X g).add (hasDerivAt_lD_of_smoothG b.2 X g))
  map_smul' c a := funext fun g => lD_eq_of_hasDerivAt ((hasDerivAt_lD_of_smoothG a.2 X g).const_mul c)
def lX (h : SmoothG f) : Matrix ι ι 𝕜 →ₗ[ℝ] (GL ι 𝕜 → ℂ) where
  toFun X := lD X f
  map_add' X Y := funext fun g => by
    obtain ⟨F, h, e⟩ := h
    simp only [Pi.add_apply, lD_eq_of_hasDerivAt (hasDerivAt_mul_expG_fderiv h e _ g), ← map_add, Matrix.mul_add]; rfl
  map_smul' c X := funext fun g => by
    obtain ⟨F, h, e⟩ := h
    simp only [Pi.smul_apply, lD_eq_of_hasDerivAt (hasDerivAt_mul_expG_fderiv h e _ g), ← map_smul, Matrix.mul_smul]; rfl
theorem rt_lD_eq_lD_conj (X : Matrix ι ι 𝕜) (k : GL ι 𝕜) : rt k (lD X f) = lD (k.val * X * (k⁻¹).val) (rt k f) :=
  funext fun g => by simp only [rt, lieDerivativeAlong, expG_conj]; simp [mul_assoc]
theorem lie_span {A : Set (GL ι 𝕜 → ℂ)} (h : ∀ f ∈ A, SmoothG f) {W : Submodule ℂ (GL ι 𝕜 → ℂ)} {X}
    (h' : ∀ f ∈ A, lD X f ∈ W) : ∀ f ∈ Submodule.span ℂ A, lD X f ∈ W := fun f hf => by
  have le : Submodule.span ℂ A ≤ SmS 𝕜 ι := Submodule.span_le.2 h
  have : Submodule.span ℂ A ≤ (W.comap (lL X)).map (SmS 𝕜 ι).subtype :=
    Submodule.span_le.2 fun f hf => ⟨⟨f, h f hf⟩, h' f hf, rfl⟩
  obtain ⟨g, a, rfl⟩ := this hf
  exact a
theorem finiteUnder_lieDerivative (h : SmoothG f) {S : Set (GL ι 𝕜)} (h' : IsRightTranslationFinite S f) (X) : IsRightTranslationFinite S (lD X f) := by
  obtain ⟨s, hs⟩ := (Module.Finite.iff_fg (N := Submodule.span ℂ ((fun k => rt k f) '' S))).1 h'
  have le : Submodule.span ℂ (s : Set (GL ι 𝕜 → ℂ)) ≤ SmS 𝕜 ι :=
    hs.le.trans (Submodule.span_le.2 (by rintro _ ⟨k, -, rfl⟩; exact smoothG_rightTranslate h k))
  let b := Module.finBasis ℝ (Matrix ι ι 𝕜)
  let W := Submodule.span ℂ (Set.range fun p : _ × s => lD (b p.1) p.2.1)
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite _ (Set.finite_range _)
  refine Submodule.finiteDimensional_of_le (S₂ := W) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  have key : ∀ Y, ∀ y ∈ Submodule.span ℂ (s : Set (GL ι 𝕜 → ℂ)), lD Y y ∈ W := fun Y =>
    lie_span (fun y hy => le (Submodule.subset_span hy)) fun y hy => by
      change lX (le (Submodule.subset_span hy)) Y ∈ W.restrictScalars ℝ
      rw [← b.sum_repr Y, map_sum]
      exact Submodule.sum_mem _ fun i _ => by
        rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, ⟨y, hy⟩), rfl⟩)
  show rt k _ ∈ _
  rw [rt_lD_eq_lD_conj]; exact key _ _ (hs.ge (Submodule.subset_span ⟨k, hk, rfl⟩))
theorem finiteUnder_rightTranslate {H : Type} [Group H] {S : Subgroup H} {f : H → ℂ} (h : IsRightTranslationFinite (S : Set H) f) {k} (hk : k ∈ S) :
    IsRightTranslationFinite (S : Set H) (rt k f) :=
  have : FiniteDimensional ℂ _ := h
  Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ ((fun k => rt k f) '' S)) (Submodule.span_mono (by
    rintro _ ⟨x, hx, rfl⟩; exact ⟨x * k, S.mul_mem hx hk, rightTranslate_mul_eq _ _ _⟩))
theorem isGK_span_of_stable {A : Set (GL ι 𝕜 → ℂ)} (h : ∀ f ∈ A, SmoothG f ∧ IsRightTranslationFinite (UnitaryMaximalCompact 𝕜 ι) f ∧
    (∀ k ∈ UnitaryMaximalCompact 𝕜 ι, rt k f ∈ A) ∧ ∀ X, lD X f ∈ A) : IsGK (Submodule.span ℂ A) := by
  have le : Submodule.span ℂ A ≤ SmS 𝕜 ι := Submodule.span_le.2 fun f hf => (h f hf).1
  refine fun f hf => ⟨le hf, ?_, fun k hk => ?_, fun X => ?_⟩
  · obtain ⟨s, a, b⟩ := Submodule.mem_span_finite_of_mem_span hf
    let J : Submodule ℂ (GL ι 𝕜 → ℂ) := ⨆ y : s, Submodule.span ℂ ((fun k => rt k y.1) '' UnitaryMaximalCompact 𝕜 ι)
    have : ∀ y : s, FiniteDimensional ℂ (Submodule.span ℂ ((fun k => rt k y.1) '' UnitaryMaximalCompact 𝕜 ι)) :=
      fun y => (h _ (a y.2)).2.1
    refine Submodule.finiteDimensional_of_le (S₂ := J) (Submodule.span_le.2 ?_)
    rintro _ ⟨k, hk, rfl⟩
    exact (Submodule.span_le.2 fun y hy => Submodule.mem_iSup_of_mem
      (p := fun y : s => Submodule.span ℂ ((fun k => rt k y.1) '' UnitaryMaximalCompact 𝕜 ι)) ⟨y, hy⟩
      (Submodule.subset_span ⟨k, hk, rfl⟩) : Submodule.span ℂ (s : Set _) ≤ J.comap (rtL k)) b
  · exact (Submodule.span_le.2 fun y hy => Submodule.subset_span ((h y hy).2.2.1 k hk) :
      Submodule.span ℂ A ≤ (Submodule.span ℂ A).comap (rtL k)) hf
  · exact lie_span (fun y hy => (h y hy).1) (fun y hy => Submodule.subset_span ((h y hy).2.2.2 X)) f hf
end AutomorphicRepresentationsGL.Loc
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.Loc
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer (rt IntegralGLSubgroup)
open AutomorphicComparison (Rp GLv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K}
theorem orbit_fd {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : Rp (GLv ι v)} (h : SymplecticTransfer.Smooth ρ.π) (y : ρ.Y) :
    ∃ W : Submodule ℂ ρ.Y, FiniteDimensional ℂ W ∧ ∀ k ∈ IntegralGLSubgroup v ι, ρ.π k y ∈ W := by
  let S : Subgroup (GLv ι v) :=
    { carrier := {g | ρ.π g y = y}
      mul_mem' := fun {g g'} h h' => by
        simp only [Set.mem_ofPred_eq, map_mul, Module.End.mul_apply] at *; rw [h', h]
      one_mem' := by simp
      inv_mem' := fun {g} h => by
        simp only [Set.mem_ofPred_eq] at *
        nth_rw 1 [← h]; rw [← Module.End.mul_apply, ← map_mul]; simp }
  obtain ⟨T, -, hT⟩ := SymplecticTransfer.cover_cosets (J := S) (h y) SymplecticTransfer.integralGLSubgroup_compact
  refine ⟨Submodule.span ℂ ((fun t => ρ.π t y) '' T), FiniteDimensional.span_of_finite _
    (T.finite_toSet.image _), fun k hk => Submodule.subset_span ?_⟩
  obtain ⟨t, a, b⟩ := hT k hk
  refine ⟨t, a, ?_⟩
  show ρ.π t y = _
  rw [← show ρ.π (t⁻¹ * k) y = y from b, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left,
    show ρ.π (t⁻¹ * k) y = y from b]
theorem loc_core (hF : FlathTheorem) (hA : T.HeckeAbs) (hI : T.Inv) (π : Cusp K (Fin n)) (v : Pl K) :
    ∃ ρ0 : Rp (GLv (Fin n) v), SymplecticTransfer.Admis ρ0.π ∧ π.IsLoc v ρ0 ∧ ∀ ρ, π.IsLoc v ρ → IsIsomorphicRep ρ ρ0 := by
  obtain ⟨ρ0, g0, a0, hs⟩ := (hF K n π).fin v
  refine ⟨ρ0, a0, ⟨g0, ?_⟩, fun ρ ⟨g, j, j0, j1, j2⟩ => ?_⟩
  · by_contra hc
    obtain ⟨φ, h, h0⟩ := (hF K n π).ne
    refine h0 ((Submodule.mem_bot ℂ).1 (Submodule.span_le.2 ?_ (hs h)))
    rintro _ ⟨j, j1, j2, y, rfl⟩
    have : j = 0 := by_contra fun z => hc ⟨j, z, fun y => (j1 y).1, j2⟩
    simp [this]
  let C : Subgroup (GA K (Fin n)) := StandardMaximalCompactAdelic K n ⊓ ((cp v).comp (MonoidHom.snd _ _)).ker
  obtain ⟨y0, hy⟩ := DFunLike.ne_iff.1 j0
  obtain ⟨E, e0, e1, e2, -⟩ := exists_proj hA hI π C (isCompact_adelicMaximalCompact₄.isClosed.inter
    (isClosed_eq ((continuous_localComponent₂ v).comp continuous_snd) continuous_const)) inf_le_left (j1 y0) hy
  have cm : ∀ g, ∀ k ∈ C, finitePlaceEmbeddingGL v g * k = k * finitePlaceEmbeddingGL v g := fun g k hk =>
    Prod.ext (by simp [finiteEmbedding_fst]) (gl_ext fun w => by
      by_cases e : w = v
      · subst e; simp [show cp w k.2 = 1 from hk.2]
      · simp [localComponent_finiteEmbedding_of_ne₂ e])
  have eq : ∀ g y, E (j (ρ.π g y)) = rt (finitePlaceEmbeddingGL v g) (E (j y)) := fun g y => by rw [j2, e2 _ (cm g) _ (j1 y)]
  have fin : ∀ y, E (j y) ∈ π.fin := fun y => by
    obtain ⟨W, w1, w2⟩ := orbit_fd g.1 y
    refine ⟨(e1 _ (j1 y)).1, finiteUnder_of_translates_of_finiteDimensional (E ∘ₗ j) W (fun y _ => (e1 _ (j1 y)).2) fun k hk => ?_⟩
    have kv := mem_Kf.1 (mem_adelicMaximalCompact.1 hk).2.2 v
    refine ⟨k * (finitePlaceEmbeddingGL v (cp v k.2))⁻¹, ⟨(StandardMaximalCompactAdelic K n).mul_mem hk (inv_mem (mem_adelicMaximalCompact.2 ⟨fun _ => one_mem _, fun _ => one_mem _,
      mem_Kf.2 fun w => ?_⟩)), ?_⟩, _, w2 _ kv, ?_⟩
    · by_cases e : w = v
      · subst e; rwa [cp_jF_snd]
      · rw [localComponent_finiteEmbedding_of_ne₂ e]; exact one_mem _
    · show cp v (k.2 * (finitePlaceEmbeddingGL v _).2⁻¹) = 1
      rw [map_mul, map_inv, cp_jF_snd, mul_inv_cancel]
    · rw [LinearMap.comp_apply, eq, ← rightTranslate_mul_eq, inv_mul_cancel_right]
  obtain ⟨p, p1, p2⟩ := exists_back' (fun g => (rtL (finitePlaceEmbeddingGL v g)).graph) (fun g y h => by simpa using h)
    ρ0.π g0.2.2 {j | (∀ y, j y ∈ π.fin) ∧ ∀ g y, j (ρ0.π g y) = rt (finitePlaceEmbeddingGL v g) (j y)}
    (fun T h i m => h.2 i m) (by simp only [Set.mem_ofPred_eq, and_assoc]) (hs (fin y0)) e0
  exact iso_of_irreducible_of_ne_zero g.2 g0.2 (p ∘ₗ E ∘ₗ j) (DFunLike.ne_iff.2 ⟨y0, p2⟩) fun g y =>
    p1 g _ (hs (fin y)) _ (eq g y)
theorem char_open {ι : Type} [Fintype ι] [DecidableEq ι] (c : GLv ι v →* ℂˣ) (hc : Continuous c) :
    ∀ᶠ g in 𝓝 1, (c g : ℂ) = 1 := by
  obtain ⟨m, hm⟩ := SymplecticTransfer.exists_principalCongruenceSubgroupGL (U := {g | ‖(c g : ℂ) - 1‖ < 1})
    ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp))
  filter_upwards [(SymplecticTransfer.principalCongruenceSubgroupGL_open m).mem_nhds (one_mem _)] with g hg
  have b : ∀ g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL v ι m, ‖(c g : ℂ)‖ ≤ 1 := fun g hg => by
    by_contra! h
    obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt h).eventually_gt_atTop 2).exists
    have h1 : ‖(c (g ^ k) : ℂ) - 1‖ < 1 := hm _ (pow_mem hg k)
    have h2 := norm_add_le ((c (g ^ k) : ℂ) - 1) 1
    simp at h1 h2; linarith
  refine AdelicSymplecticBasics.no_small (le_antisymm (b g hg) ?_) fun k => by simpa using hm _ (pow_mem hg k)
  have := b _ (inv_mem hg)
  rwa [map_inv, Units.val_inv_eq_inv_val, norm_inv, inv_le_one₀ (by simp)] at this
theorem adelicDet_finiteEmbedding {ι : Type} [Fintype ι] [DecidableEq ι] (g : GLv ι v) :
    adelicDet (finitePlaceEmbeddingGL v g) = localIdeleEmbedding₂ v (GeneralLinearGroup.det g) := by
  refine Prod.ext (by simp [adelicDet, finiteEmbedding_fst, localIdeleEmbedding₂]; exact ⟨rfl, rfl⟩) (Units.ext (ext_ev fun w => ?_))
  have : ev w (adelicDet (finitePlaceEmbeddingGL v g)).2.val = (cp w (finitePlaceEmbeddingGL v g).2).val.det := (ev w).map_det _
  rw [this]
  by_cases e : w = v
  · subst e; rw [cp_jF_snd]; exact (ev_update_self _ _ _).symm
  · rw [localComponent_finiteEmbedding_of_ne₂ e]; simp [localIdeleEmbedding₂, ev_update_ne e]
theorem jF_scalar_eq_scA_jI {ι : Type} [Fintype ι] [DecidableEq ι] (z : (Fv K v)ˣ) :
    finitePlaceEmbeddingGL v (GeneralLinearGroup.scalar ι z) = scA (localIdeleEmbedding₂ v z) := by
  refine Prod.ext (by simp [scA, finiteEmbedding_fst, localIdeleEmbedding₂]; rfl) (gl_ext fun w => ?_)
  by_cases e : w = v
  · subst e; rw [cp_jF_snd]; ext a b
    simp [scA, localIdeleEmbedding₂, GeneralLinearGroup.scalar, diagonal_apply, apply_ite (ev w), ev_update_self]
  · rw [localComponent_finiteEmbedding_of_ne₂ e]; ext a b
    simp [scA, localIdeleEmbedding₂, GeneralLinearGroup.scalar, diagonal_apply, apply_ite (ev w), ev_update_ne e, one_apply]
theorem ideleNorm_localEmbedding (x : (Fv K v)ˣ) : abI (localIdeleEmbedding₂ v x) = ‖x.val‖ := by
  rw [abI, finprod_eq_single _ v fun w h => by simp [localIdeleEmbedding₂, ev_update_ne h]]
  simp [localIdeleEmbedding₂, ev_update_self]
theorem adelicStar_mul (g h : GA K (Fin n)) : adelicOuterInvolution (g * h) = adelicOuterInvolution g * adelicOuterInvolution h := by
  simp only [adelicOuterInvolution, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, SymplecticTransfer.starGL_mul]; rfl
theorem adelicStar_adelicStar (g : GA K (Fin n)) : adelicOuterInvolution (adelicOuterInvolution g) = g := by simp [adelicOuterInvolution]
theorem adelicStar_finiteEmbedding (g : GLv (Fin n) v) : adelicOuterInvolution (finitePlaceEmbeddingGL v g) = finitePlaceEmbeddingGL v (SymplecticTransfer.starGL g) := by
  refine Prod.ext (by simp [adelicOuterInvolution, finiteEmbedding_fst]; exact ⟨rfl, rfl⟩) (gl_ext fun w => ?_)
  rw [adelicOuterInvolution, SymplecticTransfer.map_starGL]
  by_cases e : w = v
  · subst e; rw [cp_jF_snd, cp_jF_snd]
  · rw [localComponent_finiteEmbedding_of_ne₂ e, localComponent_finiteEmbedding_of_ne₂ e, SymplecticTransfer.starGL_one]
theorem isLoc_mul {π π' : Cusp K (Fin n)} {ρ ρ' : Rp (GLv (Fin n) v)} (h : π.IsLoc v ρ) {C : GA K (Fin n) → ℂ}
    (h1 : π'.1 = π.1.map (mulFn C)) (c : GLv (Fin n) v →* ℂˣ) (hc : Continuous c) (C0 : ∀ g, C g ≠ 0)
    (h2 : ∀ g x, C (g * finitePlaceEmbeddingGL v x) = C g * c x) (e : ρ.Y ≃ₗ[ℂ] ρ'.Y)
    (he : ∀ g y, ρ'.π g (e y) = (c g : ℂ) • e (ρ.π g y)) : π'.IsLoc v ρ' := by
  obtain ⟨g, j, j0, j1, j2⟩ := h
  refine ⟨good_of g e.toLinearMap e.bijective id continuous_id Function.surjective_id rfl _
    (fun g => (c g).ne_zero) (char_open c hc) he, mulFn C ∘ₗ j ∘ₗ e.symm.toLinearMap, fun z => j0 ?_,
    fun y => h1 ▸ ⟨_, j1 _, rfl⟩, fun x y => ?_⟩
  · ext y x
    simpa [mulFn, C0] using congrFun (DFunLike.congr_fun z (e y)) x
  · obtain ⟨y, rfl⟩ := e.surjective y
    ext g
    simp [he, mulFn, j2, rt, h2]; ring
theorem mem_conjSubmodule_iff {X : Type} {V : Submodule ℂ (X → ℂ)} {φ} : φ ∈ T.conjFunctionSubmodule V ↔ star φ ∈ V := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span ⟨_, h, star_star _⟩⟩
  induction h using Submodule.span_induction with
  | mem x hx => obtain ⟨y, h, rfl⟩ := hx; rwa [star_star]
  | zero => simp
  | add x y _ _ a b => rw [star_add]; exact add_mem a b
  | smul c x _ a => rw [star_smul]; exact V.smul_mem _ a
theorem pairing (hA : T.HeckeAbs) (π : Cusp K (Fin n)) (hu : π.Unitary) :
    ∃ B : π.1 →ₗ[ℂ] T.conjFunctionSubmodule π.1 →ₗ[ℂ] ℂ, (∀ φ ψ, ψ.1 = star φ.1 → B φ ψ = 0 → φ = 0) ∧
      ∀ h φ ψ φ' ψ', φ'.1 = rt h φ.1 → ψ'.1 = rt h ψ.1 → B φ' ψ' = B φ ψ := by
  obtain ⟨-, μ, D, hμ, hD, hσ, -⟩ := π.2
  obtain ⟨s, s0, hs⟩ := hu
  have := SymplecticTransfer.locallyCompactSpace_closed_subgroup (isClosed_normOneSubgroup₂ (K := K) (ι := Fin n) hA)
  have : BorelSpace (G1 K (Fin n)) := ⟨rfl⟩
  have := normOneSubgroup_isMulRightInvariant hA μ
  have c2 := fun φ (h : φ ∈ π.1) => hσ.1 (show res1 φ ∈ π.1.map res1 from ⟨φ, h, rfl⟩)
  have it : ∀ (φ : π.1) (ψ : T.conjFunctionSubmodule π.1), Integrable (fun x : G1 K (Fin n) => φ.1 x * ψ.1 x) (μ.restrict D) :=
    fun φ ψ => (c2 _ φ.2).2.2.1.integrable_mul (q := 2)
      ((memLp_congr_ae (.of_forall fun x => star_star _)).1 (c2 _ (mem_conjSubmodule_iff.1 ψ.2)).2.2.1.star)
  refine ⟨LinearMap.mk₂ ℂ (fun φ ψ => ∫ x in D, φ.1 x * ψ.1 x ∂μ)
    (fun a b c => by simpa [add_mul] using integral_add (it a c) (it b c))
    (fun a b c => by simp [← integral_const_mul, mul_assoc])
    (fun a b c => by simpa [mul_add] using integral_add (it a b) (it a c))
    (fun a b c => by simp [← integral_const_mul, mul_left_comm]), fun φ ψ e z => ?_,
    fun h φ ψ φ' ψ' e e' => ?_⟩
  · have z1 : res1 φ.1 = 0 := by
      refine SymplecticTransfer.WhittakerL2Bounds.zero_of_norm hD (c2 _ φ.2).1 (c2 _ φ.2).2.1 ?_
      have i2 : Integrable (fun x : G1 K (Fin n) => ‖φ.1 x‖ ^ 2) (μ.restrict D) := by
        simpa [e, sq] using (it φ ψ).norm
      have : ∫ x in D, ‖φ.1 (x : G1 K (Fin n))‖ ^ 2 ∂μ = 0 := by
        apply Complex.ofReal_injective
        rw [← integral_complex_ofReal, Complex.ofReal_zero, ← z]
        simp [e, Complex.mul_conj']
      rw [integral_eq_zero_iff_of_nonneg (fun _ => by positivity) i2] at this
      refine (lintegral_congr_ae (this.mono fun x hx => ?_)).trans lintegral_zero
      have : φ.1 x = 0 := by simpa using hx
      simp [res1, this]
    ext g
    rw [eq_splitCentre_mul_normOnePart hA g, aa, hs _ φ.2, show φ.1 _ = 0 from congrFun z1 _]; simp
  · simp only [LinearMap.mk₂_apply, e, e', rt]
    rw [← SymplecticTransfer.WhittakerL2Bounds.setIntegral_fundamentalDomain_mul_right hD (f := fun x : G1 K (Fin n) => φ.1 x * ψ.1 x) (fun γ hγ g => by
      have := (c2 _ (mem_conjSubmodule_iff.1 ψ.2)).2.1 γ hγ g
      exact congrArg₂ _ ((c2 _ φ.2).2.1 γ hγ g) (star_injective this)) (pr hA h)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have e1 : x.1 * h = aa (tau h) * (x * pr hA h).1 := by
      rw [Subgroup.coe_mul, ← mul_assoc, ← mul_splitCentre_comm, mul_assoc, ← eq_splitCentre_mul_normOnePart]
    have e2 := congrArg star (hs _ (mem_conjSubmodule_iff.1 ψ.2) (tau h) (x * pr hA h).1)
    simp only [Pi.star_apply, star_mul', star_star] at e2
    simp only [e1, aa, hs _ φ.2, e2]
    rw [mul_mul_mul_comm, Complex.star_def, Complex.mul_conj', Complex.norm_exp]
    simp [s0]
end AutomorphicRepresentationsGL.Loc
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.Loc
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer (rt IntegralGLSubgroup)
open AutomorphicComparison (Rp GLv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K}
theorem orElse_val {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] (π : Cusp K ι) {V} (h : IsCusp V) :
    (π.orElse V).1 = V := congrArg Subtype.val (dif_pos h)
theorem admis_iso {H : Type} [Group H] [TopologicalSpace H] {a b : Rp H} (h : IsIsomorphicRep a b) (ha : SymplecticTransfer.Smooth a.π)
    (hb : SymplecticTransfer.Admis b.π) : SymplecticTransfer.Admis a.π := by
  obtain ⟨e, h⟩ := h
  refine ⟨ha, fun J hJ => ?_⟩
  obtain ⟨W, w1, w2⟩ := hb.2 J hJ
  exact ⟨W.map e.symm.toLinearMap, inferInstance, fun ξ hξ =>
    ⟨e ξ, w2 _ fun j hj => by rw [← h, hξ j hj], by simp⟩⟩
theorem isDual_bar (hA : T.HeckeAbs) (hI : T.Inv) {π π' : Cusp K (Fin n)} (hu : π.Unitary)
    (e : π'.1 = T.conjFunctionSubmodule π.1) {ρ ρ' : Rp (GLv (Fin n) v)} (h : π.IsLoc v ρ)
    (h' : ∀ ρ, π'.IsLoc v ρ → IsIsomorphicRep ρ ρ') : IsDual ρ ρ' := by
  obtain ⟨g, j, j0, j1, j2⟩ := h
  have inj := inj_of g.2 j0 fun g y z => by rw [j2, z]; rfl
  let Y := T.conjFunctionSubmodule j.range
  have st : ∀ g, ∀ φ ∈ Y, rtL (finitePlaceEmbeddingGL v g) φ ∈ Y := fun g φ hφ => by
    obtain ⟨y, hy⟩ := mem_conjSubmodule_iff.1 hφ
    exact mem_conjSubmodule_iff.2 ⟨ρ.π g y, by rw [j2, hy]; rfl⟩
  let ρb : Rp (GLv (Fin n) v) := ⟨Y,
    { toFun := fun g => (rtL (finitePlaceEmbeddingGL v g)).restrict (st g)
      map_one' := by ext φ x; simp [rtL]
      map_mul' := fun a b => by ext φ x; simp [rtL, mul_assoc] }⟩
  let f : ρ.Y →ₛₗ[starRingEnd ℂ] ρb.Y :=
    { toFun := fun y => ⟨star (j y), mem_conjSubmodule_iff.2 ⟨y, (star_star _).symm⟩⟩
      map_add' := fun a b => Subtype.ext (by simp; rfl)
      map_smul' := fun c a => Subtype.ext (by simp; rfl) }
  have gb : ρb.Good := good_of g f ⟨fun a b z => inj (star_injective (congrArg Subtype.val z)),
    fun φ => let ⟨y, hy⟩ := mem_conjSubmodule_iff.1 φ.2; ⟨y, Subtype.ext (by show star (j y) = _; rw [hy, star_star])⟩⟩
    id continuous_id Function.surjective_id rfl 1 (by simp) (by simp) fun g y => Subtype.ext (by
      show rtL (finitePlaceEmbeddingGL v g) (star (j y)) = (1 : ℂ) • star (j (ρ.π g y))
      rw [j2, one_smul]; rfl)
  have le : Y ≤ T.conjFunctionSubmodule π.1 := fun φ hφ => let ⟨y, hy⟩ := mem_conjSubmodule_iff.1 hφ; mem_conjSubmodule_iff.2 (hy ▸ j1 y)
  obtain ⟨y0, hy⟩ := DFunLike.ne_iff.1 j0
  obtain ⟨i, hi⟩ := RIso.symm (h' ρb ⟨gb, Y.subtype, DFunLike.ne_iff.2 ⟨f y0, fun z => hy (star_eq_zero.1 z)⟩,
    fun y => e ▸ le y.2, fun _ _ => rfl⟩)
  obtain ⟨B, b1, b2⟩ := pairing hA π hu
  refine ⟨B.compl₁₂ (j.codRestrict _ j1) (Submodule.inclusion le ∘ₗ i.toLinearMap), fun z => hy ?_,
    fun g y y' => b2 (finitePlaceEmbeddingGL v g) _ _ _ _ (j2 g y) (congrArg Subtype.val (hi g y'))⟩
  exact congrArg Subtype.val (b1 ⟨_, j1 y0⟩ _ (congrArg Subtype.val (i.apply_symm_apply (f y0)))
    (DFunLike.congr_fun (DFunLike.congr_fun z y0) (i.symm (f y0))))
end AutomorphicRepresentationsGL.Loc
namespace AutomorphicRepresentationsGL
open Loc SymplecticTransfer
theorem locF_of_flath (hF : FlathTheorem) (hI : T.Inv) (hC : T.Cusps) (hA : T.HeckeAbs) : T.LocalComponentsAdmissible := by
  have core : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)) v, π.IsLoc v (π.loc v) ∧
      Admis (π.loc v).π ∧ ∀ ρ, π.IsLoc v ρ → IsIsomorphicRep ρ (π.loc v) := fun K _ _ n π v => by
    obtain ⟨ρ0, a, b, c⟩ := loc_core hF hA hI π v
    have h : π.IsLoc v (π.loc v) := Classical.epsilon_spec ⟨ρ0, b⟩
    exact ⟨h, admis_iso (c _ h) h.1.1 a, fun ρ hρ => RIso.trans (c ρ hρ) (RIso.symm (c _ h))⟩
  intro K _ _ n π v
  obtain ⟨h, a, u⟩ := core K n π v
  obtain ⟨c1, -, -, c4, c5, -⟩ := hC K n π
  have tw : ∀ χ : Hecke K, Continuous ((χ.loc v).comp (GeneralLinearGroup.det (n := Fin n))) ∧
      ∀ g x, (χ.χ (adelicDet (g * finitePlaceEmbeddingGL (ι := Fin n) v x)) : ℂ) =
        χ.χ (adelicDet g) * ((χ.loc v).comp GeneralLinearGroup.det x : ℂˣ) := fun χ =>
    ⟨(((hA K).2 χ).2 v).1.comp continuous_generalLinearGroup_det, fun g x => by
      rw [Loc.adelicDet_mul₂, map_mul, adelicDet_finiteEmbedding, ← (((hA K).2 χ).2 v).2]; rfl⟩
  refine ⟨h, a, u, fun χ => isLoc_mul h (orElse_val _ (c4 χ)) _ (tw χ).1 (fun _ => Units.ne_zero _) (tw χ).2
    (.refl _ _) fun _ _ => rfl, fun z => ?_, fun ω hω z => ?_, fun ρ ⟨e, he⟩ => ?_,
    fun hu π' e => isDual_bar hA hI hu e h (core K n π' v).2.2⟩
  · obtain ⟨χ, hχ⟩ := (hA K).1 z
    refine isLoc_mul h (orElse_val _ (c5 z)) _ (tw χ).1 (fun _ => hχ _ ▸ Units.ne_zero _)
      (fun g x => by rw [← hχ, ← hχ, (tw χ).2]) (.refl _ _) fun g y => ?_
    rw [MonoidHom.comp_apply, (((hA K).2 χ).2 v).2, hχ, Loc.ideleNorm_localEmbedding]; rfl
  · obtain ⟨g, j, j0, j1, j2⟩ := h
    ext y
    refine inj_of g.2 j0 (fun g y z => by rw [j2, z]; rfl) ?_
    ext x
    rw [j2, rt, jF_scalar_eq_scA_jI, Loc.mul_adelicScalar_comm, hω _ (j1 y), (((hA K).2 ω).2 v).2]; simp
  · obtain ⟨g, j, j0, j1, j2⟩ := h
    refine ⟨good_of g e.symm.toLinearMap e.symm.bijective starGL starGL_cont
      (Function.RightInverse.surjective starGL_starGL) starGL_one 1 (by simp) (by simp)
      fun g y => e.injective (by simp [he]), LinearMap.funLeft ℂ ℂ adelicOuterInvolution ∘ₗ j ∘ₗ e.toLinearMap,
      fun z => j0 ?_, fun y => (orElse_val π c1).ge ⟨_, j1 _, rfl⟩, fun g y => ?_⟩
    · ext y x
      simpa [adelicStar_adelicStar] using congrFun (DFunLike.congr_fun z (e.symm y)) (adelicOuterInvolution x)
    · ext x
      simp [he, j2, rt, Loc.adelicStar_mul, adelicStar_finiteEmbedding]
end AutomorphicRepresentationsGL
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.Loc
open SymplecticTransfer (rt)
variable {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] [DecidableEq ι] {H H' : Type} [Group H] [Group H']
  {P P' M : Submodule ℂ (GL ι 𝕜 → ℂ)}
def Rel (j : GL ι 𝕜 →* H) : UnitaryMaximalCompact 𝕜 ι ⊕ Matrix ι ι 𝕜 → Submodule ℂ ((H → ℂ) × (H → ℂ))
  | .inl k => (rtL (j k)).graph
  | .inr X =>
    { carrier := {p | ∀ g, HasDerivAt (fun t => p.1 (g * j (matrixExpGL X t))) (p.2 g) 0}
      add_mem' := fun a b g => (a g).add (b g)
      zero_mem' := fun _ => hasDerivAt_const _ _
      smul_mem' := fun c _ a g => (a g).const_mul c }
theorem rel_fun (j : GL ι 𝕜 →* H) : ∀ i y, (0, y) ∈ Rel j i → y = 0
  | .inl k, y, h => by simpa [Rel] using h
  | .inr X, y, h => funext fun g => (h g).unique (hasDerivAt_const _ _)
def opM (h : IsGK M) : UnitaryMaximalCompact 𝕜 ι ⊕ Matrix ι ι 𝕜 → M →ₗ[ℂ] M
  | .inl k => (rtL k.1).restrict fun f hf => (h f hf).2.2.1 _ k.2
  | .inr X => (lL X ∘ₗ Submodule.inclusion (fun f hf => (h f hf).1)).codRestrict M fun f => (h f.1 f.2).2.2.2 X
theorem eq_bot_or_top_of_opM_stable (h : IsIrreducibleAdmissibleLieKModule M) (W : Submodule ℂ M) (hW : ∀ i, ∀ m ∈ W, opM h.1 i m ∈ W) : W = ⊥ ∨ W = ⊤ := by
  refine (h.2.2.1 (W.map M.subtype) (Submodule.map_subtype_le _ _) ?_).imp (fun e => ?_) fun e => ?_
  · rintro _ ⟨f, hf, rfl⟩
    exact ⟨(h.1 _ f.2).1, (h.1 _ f.2).2.1, fun k hk => ⟨_, hW (.inl ⟨k, hk⟩) f hf, rfl⟩,
      fun X => ⟨_, hW (.inr X) f hf, rfl⟩⟩
  · exact Submodule.map_injective_of_injective M.injective_subtype (by rw [e, Submodule.map_bot])
  · exact Submodule.map_injective_of_injective M.injective_subtype (by rw [e, Submodule.map_subtype_top])
theorem gkModule_rel {j : GL ι 𝕜 →* H} {V T} (h : IsGK M) (hT : IsGKModuleMap j M V T) :
    ∀ i (m : M), (T m, T (opM h i m)) ∈ Rel j i
  | .inl k, m => (hT m m.2).2.1 k k.2
  | .inr X, m => (hT m m.2).2.2 X
theorem maps_comp {j : GL ι 𝕜 →* H} {V} (hM : IsIrreducibleAdmissibleLieKModule M) (h : Maps (MonoidHom.id _) P M) (h' : Maps j M V) :
    Maps j P V := by
  obtain ⟨T, t1, f, hf, t2⟩ := h
  obtain ⟨U, u1, f', hf', u2⟩ := h'
  refine ⟨U ∘ₗ T, fun y hy => ⟨(u1 _ (t1 y hy).1).1, fun k hk => ?_, fun X g => ?_⟩, f, hf, fun z => ?_⟩
  · rw [LinearMap.comp_apply, (t1 y hy).2.1 k hk]; exact (u1 _ (t1 y hy).1).2.1 k hk
  · rw [LinearMap.comp_apply, LinearMap.comp_apply,
      show T _ = lD X (T y) from funext fun g => (lD_eq_of_hasDerivAt ((t1 y hy).2.2 X g)).symm]
    exact (u1 _ (t1 y hy).1).2.2 X g
  · rcases eq_bot_or_top_of_opM_stable hM (U ∘ₗ M.subtype).ker (fun i m hm => rel_fun j i _ (by
      have := gkModule_rel hM.1 u1 i m
      rwa [show U m = 0 from hm] at this)) with e | e
    · exact t2 (congrArg Subtype.val ((Submodule.eq_bot_iff _).1 e ⟨_, (t1 f hf).1⟩ z))
    · exact u2 (Submodule.eq_top_iff'.1 e ⟨f', hf'⟩)
theorem arch_core {K : Type} [Field K] [NumberField K] {n : ℕ} (hA : T.HeckeAbs) (hI : T.Inv)
    (π : Cusp K (Fin n)) (j : GL ι 𝕜 →* GA K (Fin n)) (hj : Continuous j) (C : Subgroup (GA K (Fin n)))
    (hC : IsClosed (C : Set (GA K (Fin n)))) (hCK : C ≤ StandardMaximalCompactAdelic K n) (cm : ∀ g, ∀ k ∈ C, j g * k = k * j g)
    (dec : ∀ k ∈ StandardMaximalCompactAdelic K n, ∃ k' ∈ UnitaryMaximalCompact 𝕜 ι, k * (j k')⁻¹ ∈ C) (ne : ∃ φ ∈ π.fin, φ ≠ 0) (hM : IsIrreducibleAdmissibleLieKModule M)
    (hs : π.fin ⊆ Submodule.span ℂ {φ | ∃ T, IsGKModuleMap j M π.1 T ∧ (∀ f ∈ M, T f ∈ π.fin) ∧ φ ∈ M.map T})
    (hP : IsGK P) : Maps j P π.1 ↔ Maps (MonoidHom.id _) P M := by
  refine ⟨fun ⟨T, t1, f0, hf, t2⟩ => ?_, fun h => maps_comp hM h ?_⟩
  swap
  · by_contra hc
    obtain ⟨φ, h, h0⟩ := ne
    refine h0 ((Submodule.mem_bot ℂ).1 (Submodule.span_le.2 ?_ (hs h)))
    rintro _ ⟨T, a, -, y, hy, rfl⟩
    exact by_contra fun z => hc ⟨T, a, y, hy, z⟩
  obtain ⟨E, e0, e1, e2, e3⟩ := exists_proj hA hI π C hC hCK (t1 f0 hf).1 t2
  have eq : ∀ i (y : P), (E (T y), E (T (opM hP i y))) ∈ Rel j i := by
    rintro (k | X) y
    · show E (T (rt k.1 y.1)) = rt (j k) (E (T y.1))
      rw [(t1 _ y.2).2.1 _ k.2, e2 _ (cm _) _ (t1 _ y.2).1]
    · exact e3 _ (hj.comp (continuous_expG X)) (fun s t => by simp [expG_add]) (fun t => cm _) _ (t1 _ y.2).1 _
        (t1 _ ((hP _ y.2).2.2.2 X)).1 ((t1 _ y.2).2.2 X)
  have fin : ∀ y ∈ P, E (T y) ∈ π.fin := fun y hy => by
    have : FiniteDimensional ℂ _ := (hP y hy).2.1
    refine ⟨(e1 _ (t1 y hy).1).1, finiteUnder_of_translates_of_finiteDimensional (E ∘ₗ T) (Submodule.span ℂ ((fun k => rt k y) '' UnitaryMaximalCompact 𝕜 ι))
      (C := C) (fun z hz => (e1 _ (t1 z ?_).1).2) fun k hk => ?_⟩
    · exact Submodule.span_le.2 (by rintro _ ⟨k, hk, rfl⟩; exact (hP y hy).2.2.1 k hk) hz
    obtain ⟨k', a, b⟩ := dec k hk
    refine ⟨_, b, _, Submodule.subset_span ⟨k', a, rfl⟩, ?_⟩
    rw [LinearMap.comp_apply, show E (T ((fun k => rt k y) k')) = rt (j k') (E (T y)) from eq (.inl ⟨k', a⟩) ⟨y, hy⟩, ← rightTranslate_mul_eq,
      inv_mul_cancel_right]
  obtain ⟨p, p1, p2⟩ := exists_back' (Rel j) (rel_fun j) (opM hM.1) (eq_bot_or_top_of_opM_stable hM)
    {U | ∃ T, IsGKModuleMap j M π.1 T ∧ (∀ f ∈ M, T f ∈ π.fin) ∧ U = T ∘ₗ M.subtype}
    (by rintro _ ⟨T, a, -, rfl⟩; exact gkModule_rel hM.1 a) (by
      congr 1; ext φ
      exact ⟨fun ⟨T, a, b, y, hy, e⟩ => ⟨_, ⟨T, a, b, rfl⟩, ⟨y, hy⟩, e⟩,
       fun ⟨_, ⟨T, a, b, e'⟩, y, e⟩ => ⟨T, a, b, y.1, y.2, by rw [← e, e']; rfl⟩⟩) (hs (fin f0 hf)) e0
  have k := fun i (y : P) => congrArg Subtype.val (p1 i _ (hs (fin _ y.2)) _ (eq i y))
  refine ⟨M.subtype ∘ₗ p ∘ₗ E ∘ₗ T, fun y hy => ⟨(p _).2, fun x hx => k (.inl ⟨x, hx⟩) ⟨y, hy⟩, fun X g => ?_⟩,
    f0, hf, fun z => p2 (Subtype.ext z)⟩
  exact (hasDerivAt_lD_of_smoothG (hM.1 _ (p (E (T y))).2).1 X g).congr_deriv (congrFun (k (.inr X) ⟨y, hy⟩) g).symm
variable {j : GL ι 𝕜 →* H} {j' : GL ι 𝕜 →* H'} {V : Submodule ℂ (H → ℂ)} {V' : Submodule ℂ (H' → ℂ)}
theorem maps_aut (θ : GL ι 𝕜 →* GL ι 𝕜) (h2 : ∀ g, θ (θ g) = g) (hK : ∀ k ∈ UnitaryMaximalCompact 𝕜 ι, θ k ∈ UnitaryMaximalCompact 𝕜 ι)
    (hX : ∀ X, ∃ Y, ∀ t, θ (matrixExpGL X t) = matrixExpGL Y t) (Θ : H' →* H) (hΘ : Function.Surjective Θ)
    (hj : ∀ g, Θ (j' g) = j (θ g)) (hV : ∀ φ ∈ V, φ ∘ Θ ∈ V') (hP : ∀ f ∈ P', f ∘ θ ∈ P)
    (hP' : ∀ f ∈ P, f ∘ θ ∈ P') (h : Maps j P V) : Maps j' P' V' := by
  obtain ⟨T, t1, f, hf, t2⟩ := h
  refine ⟨LinearMap.funLeft ℂ ℂ Θ ∘ₗ T ∘ₗ LinearMap.funLeft ℂ ℂ θ, fun y hy =>
    ⟨hV _ (t1 _ (hP y hy)).1, fun k hk => funext fun g => ?_, fun X g => ?_⟩, _, hP' f hf, fun z => t2 ?_⟩
  · show T (rt k y ∘ θ) (Θ g) = T (y ∘ θ) (Θ (g * j' k))
    rw [map_mul, hj, show rt k y ∘ θ = rt (θ k) (y ∘ θ) from funext fun x => by simp [rt, h2],
      (t1 _ (hP y hy)).2.1 _ (hK k hk)]; rfl
  · obtain ⟨Y, hY⟩ := hX X
    show HasDerivAt (fun t => T (y ∘ θ) (Θ _)) (T (lD X y ∘ θ) (Θ g)) 0
    simp only [map_mul, hj, hY]
    rw [show lD X y ∘ θ = lD Y (y ∘ θ) from funext fun x => by simp [lieDerivativeAlong, ← hY, h2]]
    exact (t1 _ (hP y hy)).2.2 Y _
  · ext g
    obtain ⟨g, rfl⟩ := hΘ g
    refine Eq.trans ?_ (congrFun z g)
    show _ = T ((f ∘ θ) ∘ θ) (Θ g)
    rw [show (f ∘ θ) ∘ θ = f from funext fun x => by simp [h2]]
theorem maps_bar {V' : Submodule ℂ (H → ℂ)} (hV : ∀ φ ∈ V, star φ ∈ V') (hP : ∀ f ∈ P', star f ∈ P)
    (hP' : ∀ f ∈ P, star f ∈ P') (h : Maps j P V) : Maps j P' V' := by
  obtain ⟨T, t1, f, hf, t2⟩ := h
  refine ⟨⟨⟨fun y => star (T (star y)), fun a b => by simp⟩, fun c a => by simp⟩, fun y hy =>
    ⟨hV _ (t1 _ (hP y hy)).1, fun k hk => congrArg star ((t1 _ (hP y hy)).2.1 k hk), fun X g => ?_⟩, _,
    hP' f hf, fun z => t2 (by simpa using z)⟩
  have := ((t1 _ (hP y hy)).2.2 X g).star
  rwa [show lieDerivativeAlong _ X (star y) = star (lD X y) from funext fun x => deriv.star] at this
theorem maps_mul {V' : Submodule ℂ (H → ℂ)} (c c' : GL ι 𝕜 →* ℂ) (hc : ∀ g, c g * c' g = 1) (sm : SmoothG c')
    (sc : SmoothG c) (C : H →* ℂ) (hj : ∀ g, C (j g) = c g) (hV : ∀ φ ∈ V, (C : H → ℂ) * φ ∈ V')
    (sP : ∀ f ∈ P', SmoothG f) (hP : ∀ f ∈ P', (c' : _ → ℂ) * f ∈ P) (hP' : ∀ f ∈ P, (c : _ → ℂ) * f ∈ P')
    (h : Maps j P V) : Maps j P' V' := by
  obtain ⟨T, t1, f, hf, t2⟩ := h
  refine ⟨mulFn C ∘ₗ T ∘ₗ mulFn c', fun y hy => ⟨hV _ (t1 _ (hP y hy)).1, fun k hk => funext fun g => ?_,
    fun X g => ?_⟩, _, hP' f hf, fun z => t2 ?_⟩
  · show C g * T (⇑c' * rt k y) g = C (g * j k) * T (⇑c' * y) (g * j k)
    rw [show ⇑c' * rt k y = c k • rt k (⇑c' * y) from funext fun x => by
      simp only [rt, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, map_mul]; linear_combination (-c' x * y (x * k)) * hc k,
      map_smul, (t1 _ (hP y hy)).2.1 k hk, C.map_mul, hj]
    simp [rt, mul_assoc]
  · show HasDerivAt (fun t => C _ * T (⇑c' * y) _) (C g * T (⇑c' * lD X y) g) 0
    simp only [map_mul, hj]
    have d := hasDerivAt_lD_of_smoothG sc X 1
    have d' := hasDerivAt_lD_of_smoothG sm X 1
    simp only [one_mul] at d d'
    have s : lD X c 1 + lD X c' 1 = 0 := by
      have := d.mul d'
      simp only [expG_zero, map_one, mul_one, one_mul] at this
      exact this.unique ((hasDerivAt_const _ 1).congr_of_eventuallyEq (.of_forall fun t => hc _))
    have e : lD X (⇑c' * y) = lD X c' 1 • (⇑c' * y) + ⇑c' * lD X y := funext fun x => lD_eq_of_hasDerivAt (by
      simp only [Pi.mul_apply, map_mul]
      refine ((d'.const_mul (c' x)).mul (hasDerivAt_lD_of_smoothG (sP y hy) X x)).congr_deriv ?_
      simp [expG_zero]; ring)
    refine ((d.const_mul (C g)).mul ((t1 _ (hP y hy)).2.2 X g)).congr_deriv ?_
    rw [show lieDerivativeAlong _ X _ = _ from e, map_add, map_smul]
    simp only [expG_zero, map_one, mul_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination C g * T (⇑c' * y) g * s
  · ext g
    have := congrFun z g
    change C g * T (⇑c' * (⇑c * f)) g = 0 at this
    rw [show ⇑c' * (⇑c * f) = f from funext fun x => by
      simp only [Pi.mul_apply]; linear_combination f x * hc x] at this
    exact (mul_eq_zero.1 this).resolve_left ((Group.isUnit g).map C).ne_zero
end AutomorphicRepresentationsGL.Loc
end
end
section
open Matrix Filter Topology
open scoped ContDiff
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.Loc
open SymplecticTransfer (rt starGL)
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {f : GL (Fin n) 𝕜 → ℂ} {χ χ' : Fin n → 𝕜 → ℂ}
theorem finiteUnder_semilinear_map {H : Type} [Group H] {S : Set H} {f : H → ℂ} (h : IsRightTranslationFinite S f) {σ : ℂ →+* ℂ} [RingHomSurjective σ]
    (L : (H → ℂ) →ₛₗ[σ] (H → ℂ)) (e : ∀ k ∈ S, ∃ k' ∈ S, ∃ c : ℂ, rt k (L f) = c • L (rt k' f)) :
    IsRightTranslationFinite S (L f) := by
  have : FiniteDimensional ℂ _ := Module.Finite.iff_fg.2 ((Module.Finite.iff_fg.1 h).map L)
  refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ ((fun k => rt k f) '' S)).map L)
    (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  obtain ⟨k', a, c, b⟩ := e k hk
  show rt k _ ∈ _
  rw [b]; exact Submodule.smul_mem _ _ ⟨_, Submodule.subset_span ⟨k', a, rfl⟩, rfl⟩
theorem tri_det {b : GL (Fin n) 𝕜} (h : b.val.BlockTriangular id) : b.val.det = ∏ a, b.val a a :=
  det_of_isUpperTriangular h
theorem tri_ne {b : GL (Fin n) 𝕜} (h : b.val.BlockTriangular id) (a) : b.val a a ≠ 0 :=
  Finset.prod_ne_zero_iff.1 (fun e => b.det_ne_zero ((tri_det h).trans e)) a (Finset.mem_univ _)
theorem tri_inv {b : GL (Fin n) 𝕜} (h : b.val.BlockTriangular id) :
    (b⁻¹).val.BlockTriangular id ∧ ∀ a, (b⁻¹).val a a = (b.val a a)⁻¹ := by
  have h1 : (b⁻¹).val.BlockTriangular id := by
    rw [coe_units_inv]; exact blockTriangular_inv_of_blockTriangular h
  refine ⟨h1, fun a => eq_inv_of_mul_eq_one_right ?_⟩
  have := congrFun (congrFun b.mul_inv a) a
  rwa [mul_apply, Finset.sum_eq_single a (fun c _ hc => ?_) (by simp), one_apply_eq] at this
  rcases lt_or_gt_of_ne hc with e | e
  · rw [h e, zero_mul]
  · rw [h1 e, mul_zero]
theorem mem_prin_congr (e : ∀ a x, x ≠ 0 → χ a x = χ' a x) (h : f ∈ principalSeriesKFinite χ) : f ∈ principalSeriesKFinite χ' :=
  ⟨h.1, h.2.1, fun b g hb => by
    rw [h.2.2 b g hb]; congr 1; exact Finset.prod_congr rfl fun a _ => by rw [e a _ (tri_ne hb a)]⟩
theorem rightTranslate_mem_principalSeriesKFinite (h : f ∈ principalSeriesKFinite χ) {k} (hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) : rt k f ∈ principalSeriesKFinite χ :=
  ⟨smoothG_rightTranslate h.1 k, finiteUnder_rightTranslate h.2.1 hk, fun b g hb => by simp only [rt, mul_assoc, h.2.2 b _ hb]⟩
theorem lie_lD_mem_prin (h : f ∈ principalSeriesKFinite χ) (X) : lD X f ∈ principalSeriesKFinite χ :=
  ⟨smoothG_lieDerivative h.1 X, finiteUnder_lieDerivative h.1 h.2.1 X, fun b g hb => lD_eq_of_hasDerivAt (by
    simp only [mul_assoc, h.2.2 b _ hb]; exact (hasDerivAt_lD_of_smoothG h.1 X g).const_mul _)⟩
theorem isGK_span_prin : IsGK (Submodule.span ℂ (principalSeriesKFinite χ)) :=
  isGK_span_of_stable fun _ h => ⟨h.1, h.2.1, fun _ => rightTranslate_mem_principalSeriesKFinite h, lie_lD_mem_prin h⟩
theorem star_mem_prin (h : f ∈ principalSeriesKFinite χ) : star f ∈ principalSeriesKFinite fun a x => star (χ a x) := by
  refine ⟨smoothG_star h.1, finiteUnder_semilinear_map h.2.1 (starLinearEquiv ℂ (A := _ → ℂ)).toLinearMap
    fun k hk => ⟨k, hk, 1, (one_smul _ _).symm⟩, fun b g hb => ?_⟩
  simp only [Pi.star_apply, h.2.2 b g hb, star_mul', star_prod]
  congr 1; refine Finset.prod_congr rfl fun a _ => congrArg _ ?_
  have := Complex.conj_cpow (‖b.val a a‖ : ℂ) (Module.finrank ℝ 𝕜 * rhoB n a)
    (by simp [Complex.arg_ofReal_of_nonneg, Real.pi_ne_zero.symm])
  have e : starRingEnd ℂ (rhoB n a) = rhoB n a := by simp [rhoB, map_ofNat]
  rw [Complex.conj_ofReal, map_mul, map_natCast, e] at this
  exact this.symm
def charCompDet (c : 𝕜 →* ℂ) : GL (Fin n) 𝕜 →* ℂ := c.comp (detMonoidHom.comp (Units.coeHom _))
theorem cdet_apply_eq_det (c : 𝕜 →* ℂ) (g : GL (Fin n) 𝕜) : charCompDet c g = c g.val.det := rfl
theorem smoothG_cdet {c : 𝕜 →* ℂ} (h : ContDiffOn ℝ ∞ c {x | x ≠ 0}) : SmoothG (charCompDet (n := n) c) :=
  ⟨_, h.comp contDiff_det_matrixOf.contDiffOn fun _ hx => hx, fun _ => rfl⟩
theorem cdet_mul_mem_prin {c : 𝕜 →* ℂ} (hc : ContDiffOn ℝ ∞ c {x | x ≠ 0}) (h : f ∈ principalSeriesKFinite χ) :
    ⇑(charCompDet c) * f ∈ principalSeriesKFinite fun a x => c x * χ a x := by
  refine ⟨smoothG_mul (smoothG_cdet hc) h.1, finiteUnder_semilinear_map h.2.1 (mulFn (charCompDet c)) fun k hk => ⟨k, hk, charCompDet c k, ?_⟩,
    fun b g hb => ?_⟩
  · ext g; simp [rt, mulFn]; ring
  · simp only [Pi.mul_apply, map_mul, h.2.2 b g hb, cdet_apply_eq_det c b, tri_det hb, map_prod, mul_assoc,
      Finset.prod_mul_distrib]
    ring
set_option backward.isDefEq.respectTransparency false in
theorem map_matrix_exp (L : Matrix (Fin n) (Fin n) 𝕜 →+* Matrix (Fin n) (Fin n) 𝕜) (h : Continuous L) (A) :
    L (NormedSpace.exp A) = NormedSpace.exp (L A) := by
  open scoped Matrix.Norms.Operator in exact NormedSpace.map_exp L h A
theorem starGL_mem_unitaryMaximalCompact {k : GL (Fin n) 𝕜} (h : k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) : starGL k ∈ UnitaryMaximalCompact 𝕜 (Fin n) := by
  have := mul_eq_one_comm.1 (mem_unitaryMaximalCompact.1 (inv_mem h))
  rw [mem_unitaryMaximalCompact]
  change ((k⁻¹).valᵀ.submatrix Fin.rev Fin.rev)ᴴ * (k⁻¹).valᵀ.submatrix Fin.revPerm Fin.rev = 1
  rw [conjTranspose_submatrix]
  refine (submatrix_mul_equiv _ _ Fin.rev Fin.revPerm Fin.rev).trans ?_
  rw [show (k⁻¹).valᵀᴴ = (k⁻¹).valᴴᵀ from rfl, ← transpose_mul, this, transpose_one]
  exact submatrix_one_equiv Fin.revPerm
theorem star_exp (X : Matrix (Fin n) (Fin n) 𝕜) : ∃ Y, ∀ t, starGL (matrixExpGL X t) = matrixExpGL Y t := by
  refine ⟨-Xᵀ.submatrix Fin.rev Fin.rev, fun t => Units.ext ?_⟩
  change ((matrixExpGL X t)⁻¹).valᵀ.submatrix Fin.rev Fin.rev = _
  rw [← expG_neg, expG_val, expG_val, ← exp_transpose]
  refine (map_matrix_exp (reindexAlgEquiv 𝕜 𝕜 Fin.revPerm).toRingEquiv.toRingHom
    (continuous_matrix fun i j => continuous_id.matrix_elem _ _) _).trans (congrArg _ ?_)
  ext i j; simp [RCLike.real_smul_eq_coe_mul]
theorem smoothG_comp_starGL (h : SmoothG f) : SmoothG (f ∘ starGL) := smoothG_comp h fun a b =>
  ⟨fun x => (Matrix.of x).det⁻¹ * (Matrix.of x).adjugate b.rev a.rev,
    (contDiff_det_matrixOf.contDiffOn.inv fun _ hx => hx).mul (ContDiff.contDiffOn (by
      simp only [adjugate_apply]
      refine contDiff_det_of_entries fun i j => ?_
      simp only [updateRow_apply, of_apply]
      split_ifs <;> fun_prop)), fun g => by
    rw [SymplecticTransfer.starGL_val, coe_units_inv, inv_def, Ring.inverse_eq_inv']; rfl⟩
theorem comp_starGL_mem_prin (h : f ∈ principalSeriesKFinite χ) : f ∘ starGL ∈ principalSeriesKFinite fun a x => χ a.rev x⁻¹ := by
  refine ⟨smoothG_comp_starGL h.1, finiteUnder_semilinear_map h.2.1 (LinearMap.funLeft ℂ ℂ starGL) fun k hk =>
    ⟨_, starGL_mem_unitaryMaximalCompact hk, 1, funext fun g => by simp [rt, SymplecticTransfer.starGL_mul]⟩, fun b g hb => ?_⟩
  rw [Function.comp, SymplecticTransfer.starGL_mul, h.2.2 (starGL b) _ fun i j hij =>
    (tri_inv hb).1 (i := j.rev) (j := i.rev) (Fin.rev_lt_rev.2 hij)]
  congr 1
  refine Fintype.prod_equiv Fin.revPerm _ _ fun a => ?_
  simp only [SymplecticTransfer.starGL_val, (tri_inv hb).2, Fin.revPerm_apply, Fin.rev_rev, norm_inv, Complex.ofReal_inv]
  rw [Complex.inv_cpow _ _ (by simp [Complex.arg_ofReal_of_nonneg, Real.pi_ne_zero.symm]), ← Complex.cpow_neg]
  congr 2
  simp only [rhoB, Fin.val_rev, Nat.cast_sub a.2]; push_cast; ring
def cjG : GL (Fin n) 𝕜 →* GL (Fin n) 𝕜 := GeneralLinearGroup.map (starRingEnd 𝕜)
theorem conjGL_val (g : GL (Fin n) 𝕜) (a b) : (cjG g).val a b = starRingEnd 𝕜 (g.val a b) := rfl
theorem conjGL_conjGL₃ (g : GL (Fin n) 𝕜) : cjG (cjG g) = g := by ext a b; simp [conjGL_val]
theorem conjGL_mem_unitaryMaximalCompact {k : GL (Fin n) 𝕜} (h : k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) : cjG k ∈ UnitaryMaximalCompact 𝕜 (Fin n) := by
  have := congrArg (starRingEnd 𝕜).mapMatrix (mem_unitaryMaximalCompact.1 h)
  rw [map_mul, map_one] at this
  exact mem_unitaryMaximalCompact.2 this
theorem exists_conjGL_expG_eq (X : Matrix (Fin n) (Fin n) 𝕜) : ∃ Y, ∀ t, cjG (matrixExpGL X t) = matrixExpGL Y t := by
  refine ⟨X.map (starRingEnd 𝕜), fun t => Units.ext ?_⟩
  refine (map_matrix_exp (starRingEnd 𝕜).mapMatrix (continuous_id.matrix_map RCLike.continuous_conj) _).trans
    (congrArg _ ?_)
  ext i j; simp [RCLike.real_smul_eq_coe_mul]
theorem comp_cjG_mem_prin (h : f ∈ principalSeriesKFinite χ) : f ∘ cjG ∈ principalSeriesKFinite fun a x => χ a (starRingEnd 𝕜 x) := by
  refine ⟨smoothG_comp h.1 fun a b => ⟨fun x => RCLike.conjCLE (x a b), by fun_prop, fun _ => rfl⟩,
    finiteUnder_semilinear_map h.2.1 (LinearMap.funLeft ℂ ℂ cjG) fun k hk =>
    ⟨_, conjGL_mem_unitaryMaximalCompact hk, 1, funext fun g => by simp [rt]⟩, fun b g hb => ?_⟩
  rw [Function.comp, map_mul, h.2.2 _ _ fun i j hij => by rw [conjGL_val, hb hij, map_zero]]
  simp [conjGL_val]
theorem prin_apply_mul_scalar (h : f ∈ principalSeriesKFinite χ) (z : 𝕜ˣ) (g) :
    f (g * GeneralLinearGroup.scalar _ z) = (∏ a, χ a z) * f g := by
  rw [scalar_comm, h.2.2 _ _ (blockTriangular_diagonal _)]
  congr 1
  have : ∀ a, (GeneralLinearGroup.scalar (Fin n) z).val a a = z := fun a => by simp [GeneralLinearGroup.scalar]
  have z0 : ((‖(z : 𝕜)‖ : ℝ) : ℂ) ≠ 0 := by simp
  simp only [this, Finset.prod_mul_distrib, Complex.cpow_def_of_ne_zero z0, ← Complex.exp_sum, ← Finset.mul_sum]
  have : ∑ a, rhoB n a = 0 := by
    have e := Fintype.sum_equiv Fin.revPerm (fun a => -rhoB n a) (rhoB n) fun a => by
      simp only [rhoB, Fin.revPerm_apply, Fin.val_rev, Nat.cast_sub a.2]; push_cast; ring
    rw [Finset.sum_neg_distrib] at e
    linear_combination -e / 2
  simp [this]
end AutomorphicRepresentationsGL.Loc
end
end
section
open NumberField Matrix Filter Topology
open scoped ContDiff
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.Loc
open SymplecticTransfer (rt starGL starGLHom)
theorem span_map {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {σ : ℂ →+* ℂ}
    (L : V →ₛₗ[σ] V') {A : Set V} {B : Set V'} (h : ∀ f ∈ A, L f ∈ B) :
    ∀ f ∈ Submodule.span ℂ A, L f ∈ Submodule.span ℂ B := fun _ hf =>
  (Submodule.span_le.2 fun y hy => Submodule.subset_span (h y hy) :
    Submodule.span ℂ A ≤ (Submodule.span ℂ B).comap L) hf
theorem span_scalar {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {χ : Fin n → 𝕜 → ℂ} {A} (hA : ∀ f ∈ A, f ∈ principalSeriesKFinite χ) {f}
    (hf : f ∈ Submodule.span ℂ A) (z : 𝕜ˣ) (g) :
    f (g * GeneralLinearGroup.scalar _ z) = (∏ a, χ a z) * f g := by
  induction hf using Submodule.span_induction with
  | mem f hf => exact prin_apply_mul_scalar (hA f hf) z g
  | zero => simp
  | add x y _ _ a b => simp only [Pi.add_apply, a, b, mul_add]
  | smul c x _ a => simp only [Pi.smul_apply, a, smul_eq_mul, mul_left_comm]
theorem map_rev {α β : Type} {r : ℕ} (a : Fin r → α) (F : α → β) :
    (Finset.univ.val.map a).map F = Finset.univ.val.map fun i : Fin r => F (a i.rev) := by
  conv_lhs => rw [← Multiset.map_univ_val_equiv Fin.revPerm]
  simp only [Multiset.map_map]; rfl
theorem hom_eq {h c : ℝ → ℂ} (h1 : ∀ s t, h (s + t) = h s * h t) (c1 : ∀ s t, c (s + t) = c s * c t)
    (h0 : h 0 = 1) (c0 : c 0 = 1) {l : ℂ} (hd : HasDerivAt h l 0) (cd : HasDerivAt c l 0) (t) : h t = c t := by
  have D : ∀ {h : ℝ → ℂ}, (∀ s t, h (s + t) = h s * h t) → HasDerivAt h l 0 → ∀ t, HasDerivAt h (h t * l) t :=
    fun {h} h1 hd t => by
      rw [← sub_self t] at hd
      exact ((hd.comp_sub_const t t).const_mul (h t)).congr_of_eventuallyEq (.of_forall fun s => by
        simp only [← h1, add_sub_cancel])
  have q : ∀ t, HasDerivAt (fun t => h t * c (-t)) 0 t := fun t =>
    ((D h1 hd t).mul ((D c1 cd (-t)).scomp t (hasDerivAt_neg t))).congr_deriv (by simp; ring)
  have e := is_const_of_deriv_eq_zero (fun t => (q t).differentiableAt) (fun t => (q t).deriv) t 0
  have e2 := c1 (-t) t
  simp only [neg_zero, h0, c0, neg_add_cancel] at e e2
  linear_combination h t * e2 + c t * e
theorem complexChar_eq_zpow_mul_exp (k u) {x : ℂ} (h : x ≠ 0) : chC k u x = (x / ‖x‖) ^ k * Complex.exp (Real.log ‖x‖ * (2 * u)) := by
  rw [chC, Complex.cpow_def_of_ne_zero (by simpa using h), Complex.ofReal_log (norm_nonneg _)]
def complexCharHom (k : ℤ) (u : ℂ) : ℂ →* ℂ where
  toFun := chC k u
  map_one' := by simp [chC]
  map_mul' x y := by
    simp only [chC, norm_mul, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _),
      ← div_mul_div_comm, mul_zpow]; ring
theorem chC_mul (k u k' u') {x : ℂ} (h : x ≠ 0) : chC k u x * chC k' u' x = chC (k + k') (u + u') x := by
  simp only [complexChar_eq_zpow_mul_exp _ _ h, mul_add, Complex.exp_add, zpow_add₀ (show x / ‖x‖ ≠ 0 by simpa using h)]; ring
theorem chC_inv (k u) {x : ℂ} (h : x ≠ 0) : chC k u x⁻¹ = chC (-k) (-u) x := by
  simp only [complexChar_eq_zpow_mul_exp _ _ h, complexChar_eq_zpow_mul_exp _ _ (inv_ne_zero h), norm_inv, Real.log_inv, _root_.zpow_neg, ← _root_.inv_zpow]
  congr 2
  · simp [div_eq_mul_inv, mul_comm]
  · simp
theorem chC_conj (k u) {x : ℂ} (h : x ≠ 0) : chC k u (starRingEnd ℂ x) = chC (-k) u x := by
  simp only [chC, Complex.norm_conj, _root_.zpow_neg, ← _root_.inv_zpow]
  congr 2
  have : (‖x‖ : ℂ) ≠ 0 := by simpa using h
  field_simp
  rw [Complex.conj_mul']
theorem prod_complexChar {α : Type} (s : Finset α) (a : α → ℤ × ℂ) {x : ℂ} (h : x ≠ 0) :
    ∏ i ∈ s, chC (a i).1 (a i).2 x = chC (∑ i ∈ s, (a i).1) (∑ i ∈ s, (a i).2) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chC]
  | insert i s hi ih => simp only [Finset.prod_insert hi, Finset.sum_insert hi, ih, chC_mul _ _ _ _ h]
theorem contDiffAt_zpow_of_ne_zero₂ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℂ} {x} (h : ContDiffAt ℝ ∞ f x)
    (h0 : f x ≠ 0) (k : ℤ) : ContDiffAt ℝ ∞ (fun y => f y ^ k) x := by
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  · simpa using h.pow m
  · simp only [_root_.zpow_neg, zpow_natCast]; exact (h.pow m).inv (pow_ne_zero _ h0)
theorem contDiffOn_complexCharHom (k u) : ContDiffOn ℝ ∞ (complexCharHom k u) {x | x ≠ 0} := by
  refine ContDiffOn.congr (fun x hx => ContDiffAt.contDiffWithinAt ?_) fun x hx => complexChar_eq_zpow_mul_exp k u hx
  have n : ContDiffAt ℝ ∞ (fun y : ℂ => ‖y‖) x := contDiffAt_norm ℝ hx
  have o := Complex.ofRealCLM.contDiff (n := ∞)
  exact (contDiffAt_zpow_of_ne_zero₂ (contDiffAt_id.mul ((o.contDiffAt.comp x n).inv (by simpa using hx))) (by simpa using hx) k).mul
    (((o.contDiffAt.comp x (n.log (by simpa using hx))).mul contDiffAt_const).cexp)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem adelicDet_complexEmbedding (w : CP K) (g : GL (Fin n) ℂ) :
    adelicDet (jC w g) = adelicDet (jC w (GeneralLinearGroup.scalar (Fin 1) (GeneralLinearGroup.det g))) := by
  refine Prod.ext (Prod.ext (by simp [adelicDet, jC]) (funext fun w' => ?_)) (by simp [adelicDet, jC])
  by_cases e : w' = w
  · subst e; simp [adelicDet, jC]
  · simp [adelicDet, jC, e]
theorem jC_scalar_eq_scA_detA (w : CP K) (z : ℂˣ) :
    jC w (GeneralLinearGroup.scalar (Fin n) z) = scA (adelicDet (jC w (GeneralLinearGroup.scalar (Fin 1) z))) := by
  refine Prod.ext (Prod.ext (by simp [adelicDet, jC, scA]; rfl) (funext fun w' => ?_)) (by simp [adelicDet, jC, scA])
  by_cases e : w' = w
  · subst e; simp [adelicDet, jC, scA]
  · simp [adelicDet, jC, e, scA]
theorem adelicStar_complexEmbedding (w : CP K) (g : GL (Fin n) ℂ) : adelicOuterInvolution (jC w g) = jC w (starGL g) := by
  refine Prod.ext (Prod.ext (by simp [adelicOuterInvolution, jC]; rfl) (funext fun w' => ?_)) (by simp [adelicOuterInvolution, jC])
  by_cases e : w' = w
  · subst e; simp [adelicOuterInvolution, jC]
  · simp [adelicOuterInvolution, jC, e]
def adelicStarHom : GA K (Fin n) →* GA K (Fin n) := MonoidHom.mk' adelicOuterInvolution adelicStar_mul
theorem complexParameter_iff_eq₂ (hF : FlathTheorem) (hL : Langlands) (hA : T.HeckeAbs) (hI : T.Inv) (π : Cusp K (Fin n)) (w) (φ) :
    HasComplexParameter (jC w) π.1 φ ↔ φ = π.parC w := by
  classical
  obtain ⟨M, m1, m2⟩ := (hF K n π).co w
  have key : ∀ φ, HasComplexParameter (jC w) π.1 φ ↔ HasComplexParameter (MonoidHom.id _) M φ := fun φ =>
    exists_congr fun a => and_congr_right fun _ => and_congr_right fun _ => by
    refine arch_core hA hI π (jC w) ?_ (StandardMaximalCompactAdelic K n ⊓ ((Pi.evalMonoidHom _ w).comp
      ((MonoidHom.snd _ _).comp (MonoidHom.fst _ _))).ker) (isCompact_adelicMaximalCompact₄.isClosed.inter
      (isClosed_eq (show Continuous fun g : GA K (Fin n) => g.1.2 w by fun_prop) continuous_const)) inf_le_left (fun g k hk => ?_) (fun k hk => ?_)
      (hF K n π).ne m1 m2 isGK_span_prin
    · refine (continuous_const.prodMk (continuous_pi fun w' => ?_)).prodMk continuous_const
      by_cases e : w' = w
      · subst e; simpa using continuous_id'
      · simpa [e] using continuous_const
    · refine Prod.ext (Prod.ext (by simp [jC]) (funext fun w' => ?_)) (by simp [jC])
      by_cases e : w' = w
      · subst e; simp [show k.1.2 w' = 1 from hk.2]
      · simp [jC, e]
    · refine ⟨_, (mem_adelicMaximalCompact.1 hk).2.1 w, (StandardMaximalCompactAdelic K n).mul_mem hk (inv_mem (mem_adelicMaximalCompact.2
        ⟨fun _ => one_mem _, fun w' => ?_, one_mem _⟩)), by simp [jC]⟩
      by_cases e : w' = w
      · subst e; simpa [jC] using (mem_adelicMaximalCompact.1 hk).2.1 w'
      · simp [jC, e]
  obtain ⟨φ0, a, b⟩ := (hL n).2.1 M m1
  have : π.parC w = φ0 := b _ ((key _).1 (Classical.epsilon_spec ⟨φ0, (key _).2 a⟩ : HasComplexParameter (jC w) π.1 (π.parC w)))
  rw [this, key]; exact ⟨b _, fun e => e ▸ a⟩
variable {H H' : Type} [Group H] [Group H'] {V : Submodule ℂ (H → ℂ)} {V' : Submodule ℂ (H' → ℂ)}
  {j : GL (Fin n) ℂ →* H} {j' : GL (Fin n) ℂ →* H'} {φ}
theorem complexParameter_starGL (Θ : H' →* H) (hΘ : Function.Surjective Θ) (hj : ∀ g, Θ (j' g) = j (starGL g))
    (hV : ∀ φ ∈ V, φ ∘ Θ ∈ V') (h : HasComplexParameter j V φ) : HasComplexParameter j' V' (φ.map fun a => (-a.1, -a.2)) := by
  obtain ⟨a, a1, rfl, h⟩ := h
  refine ⟨fun i => (-(a i.rev).1, -(a i.rev).2), fun i j hij => ?_, map_rev _ _,
    maps_aut starGLHom SymplecticTransfer.starGL_starGL (fun _ => starGL_mem_unitaryMaximalCompact) star_exp Θ hΘ hj hV
    (span_map (LinearMap.funLeft ℂ ℂ starGL) fun f hf => mem_prin_congr (fun i x hx => ?_) (comp_starGL_mem_prin hf))
    (span_map (LinearMap.funLeft ℂ ℂ starGL) fun f hf => mem_prin_congr (fun i x hx => ?_) (comp_starGL_mem_prin hf)) h⟩
  · simpa using a1 (Fin.rev_le_rev.2 hij)
  · simp [chC_inv _ _ hx]
  · simp [chC_inv _ _ hx]
theorem complexParameter_conj (Θ : H' →* H) (hΘ : Function.Surjective Θ) (hj : ∀ g, Θ (j' g) = j (cjG g))
    (hV : ∀ φ ∈ V, φ ∘ Θ ∈ V') (h : HasComplexParameter j V φ) : HasComplexParameter j' V' (φ.map fun a => (-a.1, a.2)) := by
  obtain ⟨a, a1, rfl, h⟩ := h
  refine ⟨fun i => (-(a i).1, (a i).2), a1, Multiset.map_map _ _ _,
    maps_aut cjG conjGL_conjGL₃ (fun _ => conjGL_mem_unitaryMaximalCompact) exists_conjGL_expG_eq Θ hΘ hj hV
    (span_map (LinearMap.funLeft ℂ ℂ cjG) fun f hf => mem_prin_congr (fun i x hx => ?_) (comp_cjG_mem_prin hf))
    (span_map (LinearMap.funLeft ℂ ℂ cjG) fun f hf => mem_prin_congr (fun i x hx => ?_) (comp_cjG_mem_prin hf)) h⟩
  · simp [chC_conj _ _ hx]
  · simp [chC_conj _ _ hx]
theorem complexParameter_twist₂ {V' : Submodule ℂ (H → ℂ)} (k u) (C : H →* ℂ) (hj : ∀ g, C (j g) = chC k u g.val.det)
    (hV : ∀ φ ∈ V, (C : H → ℂ) * φ ∈ V') (h : HasComplexParameter j V φ) : HasComplexParameter j V' (φ.map fun a => (a.1 + k, a.2 + u)) := by
  obtain ⟨a, a1, rfl, h⟩ := h
  refine ⟨fun i => ((a i).1 + k, (a i).2 + u), fun i j hij => by simpa using a1 hij, Multiset.map_map _ _ _,
    maps_mul (charCompDet (complexCharHom k u)) (charCompDet (complexCharHom (-k) (-u))) (fun g => (chC_mul _ _ _ _ g.det_ne_zero).trans
      (by simp [chC])) (smoothG_cdet (contDiffOn_complexCharHom _ _)) (smoothG_cdet (contDiffOn_complexCharHom _ _)) C hj hV (fun f hf => (isGK_span_prin f hf).1)
    (span_map (mulFn _) fun f hf => mem_prin_congr (fun i x hx => ?_) (cdet_mul_mem_prin (contDiffOn_complexCharHom _ _) hf))
    (span_map (mulFn _) fun f hf => mem_prin_congr (fun i x hx => ?_) (cdet_mul_mem_prin (contDiffOn_complexCharHom _ _) hf)) h⟩
  · exact (chC_mul _ _ _ _ hx).trans (by simp)
  · exact (chC_mul _ _ _ _ hx).trans (by simp [add_comm])
theorem centralCharacter_eq_of_complexParameter (om : ℂˣ →* ℂ) (hV : ∀ φ ∈ V, ∀ z g, φ (g * j (GeneralLinearGroup.scalar _ z)) = om z * φ g)
    (h : HasComplexParameter j V φ) (y : ℂˣ) : om y = chC (φ.map (·.1)).sum (φ.map (·.2)).sum y := by
  obtain ⟨a, -, rfl, T, t1, f, hf, t2⟩ := h
  obtain ⟨g, hg⟩ := Function.ne_iff.1 t2
  let z := Complex.log y
  let u : ℝ → ℂˣ := fun t => Units.mk0 (Complex.exp (t * z)) (Complex.exp_ne_zero _)
  have u1 : ∀ s t, u (s + t) = u s * u t := fun s t => Units.ext (by simp [u, add_mul, Complex.exp_add])
  have u0 : u 0 = 1 := Units.ext (by simp [u])
  have e : ∀ t, matrixExpGL (diagonal fun _ : Fin n => z) t = GeneralLinearGroup.scalar _ (u t) := fun t => Units.ext (by
    rw [expG_val, ← diagonal_smul, exp_diagonal]
    ext i k; simp [u, GeneralLinearGroup.scalar, diagonal_apply, Pi.exp_def, Complex.exp_eq_exp_ℂ])
  let c := complexCharHom (∑ i, (a i).1) (∑ i, (a i).2)
  have cd : DifferentiableAt ℝ (fun t => c (u t)) 0 :=
    (((contDiffOn_complexCharHom _ _).contDiffAt (isOpen_ne.mem_nhds (u 0).ne_zero)).differentiableAt (by simp)).comp 0
      (f := fun t : ℝ => Complex.exp (t * z)) (by fun_prop)
  have fs : ∀ x t, f (x * matrixExpGL (diagonal fun _ : Fin n => z) t) = c (u t) * f x := fun x t => by
    rw [e, span_scalar (fun _ h => h) hf, prod_complexChar _ _ (u t).ne_zero]; rfl
  have d := (t1 f hf).2.2 (diagonal fun _ => z) g
  rw [show lieDerivativeAlong _ _ f = deriv (fun t => c (u t)) 0 • f from funext fun x => lD_eq_of_hasDerivAt (by
    simp only [fs]; exact cd.hasDerivAt.mul_const _), map_smul] at d
  simp only [e, hV _ (t1 f hf).1] at d
  have := hom_eq (h := fun t => om (u t)) (by simp [u1]) (by simp [u1]) (by simp [u0]) (by simp [u0])
    (by simpa [mul_assoc, show T f g ≠ 0 from hg] using d.mul_const (T f g)⁻¹) cd.hasDerivAt 1
  rw [show u 1 = y from Units.ext (by simp [u, z, Complex.exp_log])] at this
  simp only [Multiset.map_map]; exact this
end AutomorphicRepresentationsGL.Loc
end
end
