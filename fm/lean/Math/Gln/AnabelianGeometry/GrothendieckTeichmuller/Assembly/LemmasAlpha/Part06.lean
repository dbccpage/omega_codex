import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasAlpha.Part01
noncomputable section
open Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.Y.MeridianAsymptotics
variable {I J : Type}
theorem unitCirclePoint_ne_zero₂ (s : ℝ) : unitCirclePoint₂ s ≠ 0 := Complex.exp_ne_zero _
theorem norm_unitCirclePoint_eq_one₂ (s : ℝ) : ‖unitCirclePoint₂ s‖ = 1 := by
  have : (2 * Real.pi * Complex.I * s : ℂ) = ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [unitCirclePoint₂, this, Complex.norm_exp_ofReal_mul_I]
theorem circle_param_zero₂ : unitCirclePoint₂ 0 = 1 := by simp [unitCirclePoint₂]
theorem circle_param_one₂ : unitCirclePoint₂ 1 = 1 := by simp [unitCirclePoint₂, Complex.exp_two_pi_mul_I]
@[fun_prop] theorem unitCirclePoint_continuous₂ : Continuous unitCirclePoint₂ := by unfold unitCirclePoint₂; fun_prop
theorem isT_mv {A : Set I} {a a' : M I} {t q} (h : IsClusterTwist A a t) (hq : q ∈ P a a') :
    IsClusterTwist A a' (q * t * q⁻¹) := by
  obtain ⟨b, γ, hT, p, hp, rfl⟩ := h
  exact ⟨b, γ, hT, q * p, P.mul hq hp, by group⟩
theorem isT_mv' {A : Set I} {a a' : M I} {t q} (h : IsClusterTwist A a t) (hq : q ∈ P a' a) :
    IsClusterTwist A a' (q⁻¹ * t * q) := by simpa using isT_mv h (P.inv hq)
theorem pi_mv {X : Type} [TopologicalSpace X] {a a' : X} {t q} (h : t ∈ ProfiniteFundamentalGroup a) (hq : q ∈ P a a') :
    q * t * q⁻¹ ∈ ProfiniteFundamentalGroup a' := mem_Pi.2 (P.mul (P.mul hq (mem_Pi.1 h)) (P.inv hq))
theorem pi_mv' {X : Type} [TopologicalSpace X] {a a' : X} {t q} (h : t ∈ ProfiniteFundamentalGroup a) (hq : q ∈ P a' a) :
    q⁻¹ * t * q ∈ ProfiniteFundamentalGroup a' := by simpa using pi_mv h (P.inv hq)
theorem pi_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) {a : X} {t}
    (h : t ∈ ProfiniteFundamentalGroup a) : profinitePathMap f t ∈ ProfiniteFundamentalGroup (f a) := mem_Pi.2 (P.map f (mem_Pi.1 h))
theorem isT_mem {A : Set I} {a : M I} {t} (h : IsClusterTwist A a t) : t ∈ ProfiniteFundamentalGroup a := by
  obtain ⟨b, γ, -, p, hp, rfl⟩ := h
  exact pi_mv (pi_map mk (mem_Pi.2 (cls_mem γ))) hp
theorem isT_fg {A : Set I} {a : M I} {t} (h : IsClusterTwist A a t) (j : J ↪ I) :
    IsClusterTwist (j ⁻¹' A) (fg j a) (profinitePathMap (fg j) t) := by
  obtain ⟨b, γ, ⟨z, r, h1, h2, h3⟩, p, hp, rfl⟩ := h
  refine ⟨forgetConfiguration j b, γ.map (forgetConfiguration j).continuous, ⟨z, r, fun i hi => h1 _ hi, fun i hi => h2 _ hi,
    fun s => ⟨fun i hi => (h3 s).1 _ hi, fun i hi => (h3 s).2 _ hi⟩⟩, profinitePathMap (fg j) p, P.map (fg j) hp, ?_⟩
  rw [map_mul, map_mul, map_inv, gmap_cls_eq_cls_map, gmap_cls_eq_cls_map, gmap_cls_eq_cls_map]; rfl
theorem profinitePathMap_clc_eq_clc_comp {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (γ : C(unitInterval, X)) : profinitePathMap f (curveClass₂ γ) = curveClass₂ (f.comp γ) := by
  rw [curveClass₂, gmap_cls_eq_cls_map]; rfl
theorem clc_mem_profiniteFundamentalGroup {X : Type} [TopologicalSpace X] (γ : C(unitInterval, X)) {x : X} (h0 : γ 0 = x)
    (h1 : γ 1 = x) : curveClass₂ γ ∈ ProfiniteFundamentalGroup x := by
  have : curveClass₂ γ ∈ P (γ 0) (γ 1) := cls_mem _
  rw [mem_Pi]; rwa [h0, h1] at this
theorem cls_eq {X : Type} [TopologicalSpace X] {x y : X} (γ : Path x y) (δ : C(unitInterval, X))
    (h : ∀ s, γ s = δ s) : cls γ = curveClass₂ δ := cls_congr _ _ h
theorem lift {X : Type} [TopologicalSpace X] {f : C(X, M J)} {h : X → J → ℂ} (r : Rep f h)
    (c : Continuous h) : ∃ F : C(X, PlaneConfiguration J), (∀ x, (F x).1 = h x) ∧ f = mk.comp F := by
  choose a ha hb using r
  refine ⟨⟨a, continuous_induced_rng.2 ?_⟩, ha, ContinuousMap.ext hb⟩
  exact c.congr fun x => (ha x).symm
theorem continuous_configuration_coord {X : Type} [TopologicalSpace X] (g : C(X, PlaneConfiguration I)) (i : I) : Continuous fun x => (g x).1 i :=
  (continuous_apply i).comp (continuous_subtype_val.comp g.continuous)
theorem mk_eq {a b : PlaneConfiguration I} (c d : ℂ) (hc : c ≠ 0) (h : ∀ i, b.1 i = c * a.1 i + d) :
    mk a = mk b := Quotient.sound ⟨c, d, hc, h⟩
theorem hty (H : T.HomotopyStatement) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (F : C(unitInterval × Y, X)) (ψ : C(Y, X)) (h0 : ∀ y, F (0, y) = ψ y) (h1 : ∀ y, F (1, y) = ψ y)
    {x y : Y} (γ δ : C(unitInterval, X)) (hγ : ∀ s, γ s = F (s, x)) (hδ : ∀ s, δ s = F (s, y))
    {p} (hp : p ∈ P x y) : profinitePathMap ψ p * curveClass₂ γ = curveClass₂ δ * profinitePathMap ψ p := by
  have := (H Y X ψ ψ ⟨F, h0, h1⟩ x y).2 p hp
  rwa [cls_eq _ γ (fun s => (hγ s).symm), cls_eq _ δ (fun s => (hδ s).symm)] at this
theorem turn_of (A : Set I) (g : C(unitInterval, PlaneConfiguration I)) (z : ℂ) (r : ℝ)
    (h1 : ∀ i ∈ A, ‖(g 0).1 i - z‖ < r) (h2 : ∀ i ∉ A, r < ‖(g 0).1 i - z‖)
    (h3 : ∀ s : unitInterval, (∀ i ∈ A, (g s).1 i = z + unitCirclePoint₂ s * ((g 0).1 i - z)) ∧
      ∀ i ∉ A, (g s).1 i = (g 0).1 i) : ∃ γ : Path (g 0) (g 0), Turn A γ ∧ cls γ = curveClass₂ g := by
  have e : g 1 = g 0 := Subtype.ext (funext fun i => by
    by_cases hi : i ∈ A
    · rw [(h3 1).1 i hi]; simp [circle_param_one₂]
    · exact (h3 1).2 i hi)
  exact ⟨⟨g, rfl, e⟩, ⟨z, r, h1, h2, h3⟩, cls_eq _ _ fun _ => rfl⟩
theorem isT_turn {A : Set I} {b : PlaneConfiguration I} {γ : Path b b} (h : Turn A γ) :
    IsClusterTwist A (mk b) (profinitePathMap mk (cls γ)) := ⟨b, γ, h, 1, P.one _, by simp⟩
theorem sep [Finite I] (f : I → ℝ) (r : ℝ) (A : Set I) (h : ∀ i ∈ A, r < f i) :
    ∃ r', r < r' ∧ ∀ i ∈ A, r' < f i := by
  have : ∀ᶠ x in 𝓝[>] r, ∀ i : A, x < f i := eventually_all.2 fun i =>
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (h i i.2))
  obtain ⟨x, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
  exact ⟨x, h2, fun i hi => h1 ⟨i, hi⟩⟩
theorem isT_in [Finite I] (p : I) (g : C(unitInterval, PlaneConfiguration (Option I))) (b : I → ℂ) (η : ℂ)
    (h1 : ∀ s i, (g s).1 (some i) = b i) (h2 : ∀ s : unitInterval, (g s).1 none = b p + η * unitCirclePoint₂ s)
    (h3 : ∀ i ≠ p, ‖η‖ < ‖b i - b p‖) : IsClusterTwist {none, some p} (mk (g 0)) (profinitePathMap mk (curveClass₂ g)) := by
  obtain ⟨r, hr, hr'⟩ := sep (fun i => ‖b i - b p‖) ‖η‖ {p}ᶜ h3
  obtain ⟨γ, hT, e⟩ := turn_of {none, some p} g (b p) r (by
    rintro _ (rfl | rfl)
    · simpa [h2, circle_param_zero₂] using hr
    · simpa [h1] using (norm_nonneg _).trans_lt hr) (by
    rintro (_ | i) hi
    · simp at hi
    · rw [h1]; exact hr' i (by simpa using hi)) (fun s => ⟨by
    rintro _ (rfl | rfl)
    · simp [h2, circle_param_zero₂, mul_comm]
    · simp [h1], by
    rintro (_ | i) hi
    · simp at hi
    · simp [h1]⟩)
  exact e ▸ isT_turn hT
theorem isT_out [Finite I] (g : C(unitInterval, PlaneConfiguration (Option I))) (b : I → ℂ) (η : ℂ)
    (h1 : ∀ s i, (g s).1 (some i) = b i) (h2 : ∀ s : unitInterval, (g s).1 none = η * (unitCirclePoint₂ s)⁻¹)
    (h3 : ∀ i, ‖b i‖ < ‖η‖) : IsClusterTwist {none}ᶜ (mk (g 0)) (profinitePathMap mk (curveClass₂ g)) := by
  obtain ⟨r, hr, hr'⟩ := sep (fun i => -‖b i‖) (-‖η‖) Set.univ (fun i _ => neg_lt_neg (h3 i))
  let g' : C(unitInterval, PlaneConfiguration (Option I)) := ⟨fun s => ⟨fun i => unitCirclePoint₂ s * (g s).1 i,
    fun i j h => (g s).2 (mul_left_cancel₀ (unitCirclePoint_ne_zero₂ _) h)⟩, Continuous.subtype_mk (continuous_pi fun i =>
      (unitCirclePoint_continuous₂.comp continuous_subtype_val).mul (continuous_configuration_coord g i)) _⟩
  have e1 : mk.comp g = mk.comp g' := ContinuousMap.ext fun s =>
    mk_eq (unitCirclePoint₂ s) 0 (unitCirclePoint_ne_zero₂ _) fun i => by simp [g']
  obtain ⟨γ, hT, e⟩ := turn_of {none}ᶜ g' 0 (-r) (by
    rintro (_ | i) hi
    · simp at hi
    · have := hr' i trivial
      simp [g', h1, circle_param_zero₂]; linarith) (by
    rintro (_ | i) hi
    · simp [g', h2, circle_param_zero₂]; linarith
    · simp at hi) (fun s => ⟨by
    rintro (_ | i) hi
    · simp at hi
    · simp [g', h1, circle_param_zero₂], by
    rintro (_ | i) hi
    · simp [g', h2, circle_param_zero₂]; field_simp [unitCirclePoint_ne_zero₂]
    · simp at hi⟩)
  have e0 : mk (g 0) = mk (g' 0) := DFunLike.congr_fun e1 0
  rw [profinitePathMap_clc_eq_clc_comp, e1, ← profinitePathMap_clc_eq_clc_comp, ← e, e0]; exact isT_turn hT
theorem winding_clc_eq_zi {i j k l : I} {w} (h : IsRatioWinding i j k l w) (g : C(unitInterval, PlaneConfiguration I)) (e : g 1 = g 0)
    (c : ℂ) (hc : c ≠ 0) (n : ℤ) (hg : ∀ s : unitInterval,
      ((g s).1 i - (g s).1 j) / ((g s).1 k - (g s).1 l) = c * unitCirclePoint₂ s ^ n) :
    w (profinitePathMap mk (curveClass₂ g)) = zi n := by
  have := h (g 0) ⟨g, rfl, e⟩ ⟨fun s => Complex.log c + n * (2 * Real.pi * Complex.I * (s : ℝ)), by fun_prop⟩ n
    (fun s => by
      change _ = Complex.exp (_ + _)
      rw [Complex.exp_add, Complex.exp_log hc, Complex.exp_int_mul]; exact hg s) (by simp; ring)
  rw [cls_eq _ g fun _ => rfl] at this; exact this
end PadicSections.GrothendieckTeichmullerTheory.Y.MeridianAsymptotics
end
noncomputable section
open Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.Y.MeridianAsymptotics
variable {I J : Type}
theorem sub_cl {Q : Type} [Group Q] [TopologicalSpace Q] [IsProfiniteGroup Q] {S : Set Q} {x} (h : x ∈ S) : x ∈ cl S :=
  Subgroup.le_topologicalClosure _ (Subgroup.subset_closure h)
theorem mtw_mem_tor (L : List (Set I)) (g : Set I → G (M I)) : multiTwist L g ∈ tor L g :=
  Subgroup.list_prod_mem _ fun x hx => by
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hx
    exact sub_cl ⟨A, hA, rfl⟩
theorem dec_cm {L : List (Set I)} {a g c} (h : c ∈ dec L a g) : Commute c (multiTwist L g) :=
  Commute.list_prod_right _ _ fun x hx => by
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hx
    exact (Subgroup.mem_centralizer_iff.1 h.2 _ ⟨A, hA, rfl⟩).symm
theorem cm_dec (l : BaseFacts) [Finite I] {o L a g c} (t : Tor (I := I) o L a g) (h : c ∈ ProfiniteFundamentalGroup a)
    (hc : Commute c (multiTwist L g)) : c ∈ dec L a g :=
  (l.p3.tw I o L a g t).2 1 one_pos c h (by
    rw [pow_one, hc.eq, mul_inv_cancel_right]; exact mtw_mem_tor L g)
theorem multiTwist_mem (l : BaseFacts) [Finite I] {o L a g} (t : Tor (I := I) o L a g) : multiTwist L g ∈ ProfiniteFundamentalGroup a :=
  Subgroup.list_prod_mem _ fun x hx => by
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hx
    exact ((((l.p3.fr I o a).2.2 g t.1).1) A (t.2.2 A hA)).1
theorem vc (l : BaseFacts) : CuspLoopsInsidePiece := by
  intro I J _ o L a g A k u p W t rp lf cd pu hW on x x' hx hx' c c'
  have : Finite J := Finite.of_injective k k.injective
  have fx := (l.p3.fx I J o L a g A k u t rp lf).1 cd
  have ne : some (k p) ≠ some (k u) := by simpa using pu
  have pre : k ⁻¹' {k u, k p} = cuspCondition₂ u (some p) := by ext; simp [cuspCondition₂]
  have m : ∀ y, IsClusterTwist {k u, k p} a y → Commute y (multiTwist L g) → y ∈ dec L a g ⊓ PointPushingSubgroup (k u) a := fun y hy cy =>
    ⟨cm_dec l t (isT_mem hy) cy, ((l.p3.cu I a (k u) (some (k p)) ne).1 y hy).1⟩
  obtain ⟨v, hv, e⟩ := ((l.p3.cu J (fg k a) u (some p) (by simpa using pu)).1 _
    (pre ▸ isT_fg hx k)).2.1 _ (pre ▸ isT_fg hx' k)
  obtain ⟨h, hh, rfl⟩ := on hv
  have hm : h ∈ dec L a g ⊓ PointPushingSubgroup (k u) a := ⟨cm_dec l t (hW h hh).1.1 (hW h hh).2, (hW h hh).1⟩
  refine ⟨h, hh, fx.injOn (Subgroup.mul_mem _ (Subgroup.mul_mem _ hm (m x hx c))
    (Subgroup.inv_mem _ hm)) (m x' hx' c') ?_⟩
  rw [e, map_mul, map_mul, map_inv]
theorem tc (l : BaseFacts) : TorusMembersFromMultiTwist := by
  intro I _ o L a g t A hA T hT
  have fr := (l.p3.fr I o a).2.2 g t.1
  constructor
  · intro hc
    have hd : T ∈ dec L a g := cm_dec l t (isT_mem hT) (hc _ (multiTwist_mem l t) (Commute.refl _)).symm
    have ht : T ∈ tor L g := ((l.p3.nd I o L a g t).2 T hd).2 fun B hB => by
      obtain ⟨S, hS⟩ := ((l.p3.ord I).1 L t.2.1).2.2 B hB
      refine ⟨_, _, hS, l.b.ce _ _ _ (pi_map _ hd.1) fun y hy => ?_⟩
      obtain ⟨d, hd', rfl, -⟩ := (l.p3.nd I o L a g t).1 _ B _ hS y hy
      rw [← map_mul, ← map_mul, (hc d hd'.1 (dec_cm hd')).eq]
    have h2 := fr.1 A (t.2.2 A hA)
    have : T * (g A)⁻¹ ∈ tor L g ⊓ dr (ProfiniteFundamentalGroup a) := ⟨Subgroup.mul_mem _ ht (Subgroup.inv_mem _
      (sub_cl ⟨A, hA, rfl⟩)), (l.p3.ab I a _ (Subgroup.mul_mem _ hd.1 (Subgroup.inv_mem _ h2.1))).2
      fun i j k m w h1 h3 hw => by
        have := ((l.p3.wd.2 I i j k m h1 h3).2 w hw).2 A a
        rw [map_mul, map_inv, this T hT, this _ h2.2, mul_inv_cancel]⟩
    rw [(l.p3.te I o L a g t).2.1, Subgroup.mem_bot, mul_inv_eq_one] at this
    exact this
  · rintro rfl c hc h
    exact (Subgroup.mem_centralizer_iff.1 (cm_dec l t hc h).2 _ ⟨A, hA, rfl⟩).symm
theorem kr_some_eq_pu_none (l : BaseFacts) [Finite I] (a : M (Option I)) : ForgetKernel .some a = PointPushingSubgroup none a :=
  ((l.p3.on _ a a).2 I .some).2 none (by ext (_ | i) <;> simp)
theorem vw (l : BaseFacts) [Finite I] [Finite J] [Nontrivial J] {o L g A} (k : J ↪ I) (p : J) {W : Type}
    [TopologicalSpace W] (F : C(W, M (Option I))) (κ : PlaneConfiguration J) (e : C(W, PuncturedLine κ)) (w : W)
    (t : Tor o L (F w) g) (rp : IsChildRepresentative L A k.optionMap) (lf : ∀ i, Sib L A i none → i = none)
    (on : Set.SurjOn (profinitePathMap e) (P w w) (P (e w) (e w))) (h1 : ∀ x, fg k.optionMap (F x) = inc κ (e x))
    (h2 : ∀ x, fg .some (F x) = fg .some (F w))
    (cm : ∀ q ∈ ProfiniteFundamentalGroup w, Commute (profinitePathMap F q) (multiTwist L g)) {x x'} (hx : IsClusterTwist {none, some (k p)} (F w) x)
    (hx' : IsClusterTwist {none, some (k p)} (F w) x') (c : Commute x (multiTwist L g)) (c' : Commute x' (multiTwist L g)) :
    ∃ q ∈ ProfiniteFundamentalGroup w, profinitePathMap F q * x * (profinitePathMap F q)⁻¹ = x' := by
  have cd : 3 ≤ Nat.card (Option J) := by
    have := Finite.one_lt_card (α := J)
    rw [Finite.card_option]; omega
  obtain ⟨_, ⟨q, hq, rfl⟩, e⟩ := vc l _ _ o L (F w) g A k.optionMap none (some p) (profinitePathMap F '' ProfiniteFundamentalGroup w) t rp lf
    cd (by simp) (by
      rintro _ ⟨q, hq, rfl⟩
      refine ⟨?_, cm q hq⟩
      change _ ∈ PointPushingSubgroup none _
      rw [← kr_some_eq_pu_none l]
      refine ⟨pi_map F hq, ?_⟩
      change profinitePathMap _ _ = 1
      rw [← profinitePathMap_comp]; exact gmap_eq_one_of_const _ _ h2 q) (by
      intro y hy
      rw [h1, ← kr_some_eq_pu_none l] at hy
      obtain ⟨z, hz, rfl⟩ := (l.b.ex J κ (e w) (e w)).surjOn ⟨mem_Pi.1 hy.1, hy.2⟩
      obtain ⟨q, hq, rfl⟩ := on hz
      refine ⟨_, ⟨q, mem_Pi.2 hq, rfl⟩, ?_⟩
      rw [← profinitePathMap_comp, ← profinitePathMap_comp]; congr 2; exact ContinuousMap.ext h1) x x' hx hx' c c'
  exact ⟨q, hq, e⟩
end PadicSections.GrothendieckTeichmullerTheory.Y.MeridianAsymptotics
