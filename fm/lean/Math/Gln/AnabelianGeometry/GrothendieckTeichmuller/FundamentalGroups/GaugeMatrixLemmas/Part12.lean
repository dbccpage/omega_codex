import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Part02

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.R
variable {K : Type}

theorem norm_periodCoord_I_rot (θ : ℝ) (v : V) : ‖zz Complex.I (rot θ v)‖ = ‖zz Complex.I v‖ := by
  have : zz Complex.I (rot θ v) = Complex.exp (θ * Complex.I) * zz Complex.I v := by
    rw [Complex.exp_mul_I]
    simp only [zz, rot, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    linear_combination (-(Complex.sin θ) * (v 0 : ℂ)) * Complex.I_mul_I
  rw [this, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem periodCoord_I_smul (c : ℝ) (v : V) : zz Complex.I (c • v) = c * zz Complex.I v := by
  simp only [zz, Pi.smul_apply, smul_eq_mul]; push_cast; ring

theorem periodCoord_I_add (v w : V) : zz Complex.I (v + w) = zz Complex.I v + zz Complex.I w := by
  simp only [zz, Pi.add_apply]; push_cast; ring

theorem eq_zero_of_periodCoord_I {v : V} (h : zz Complex.I v = 0) : v = 0 := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [zz] at h1 h2
  ext k; fin_cases k <;> simp [h1, h2]

theorem rot_smul₂ (θ c : ℝ) (v : V) : rot θ (c • v) = c • rot θ v := by
  ext k; fin_cases k <;> simp [rot] <;> ring

theorem rot_zero_eq (v : V) : rot 0 v = v := by
  ext k; fin_cases k <;> simp [rot]

theorem rot_natTwo_mul_pi (v : V) : rot ((2 : ℕ) * Real.pi) v = v := by
  ext k; fin_cases k <;> simp [rot]

theorem rot_pi_eq_neg (v : V) : rot ((1 : ℕ) * Real.pi) v = -v := by
  ext k; fin_cases k <;> simp [rot]

theorem continuous_rot_mul (n : ℝ) (v : V) : Continuous fun s : unitInterval => rot (n * s) v := by
  refine continuous_pi fun k => ?_
  fin_cases k <;> simp [rot] <;> fun_prop

theorem ok_update_of_not_lat {A : K → V} (h : IsAdmissibleTuple A) (u : K) {v : V} (h1 : ¬ Lat 1 v)
    (h2 : ∀ i, i ≠ u → ¬ Lat 2 (v - A i) ∧ ¬ Lat 2 (v + A i)) : IsAdmissibleTuple (Function.update A u v) := by
  refine ⟨fun i => ?_, fun i j n => ?_⟩
  · by_cases e : i = u
    · subst e; simpa using h1
    · simpa [e] using h.1 i
  · by_cases e : i = u
    · subst e; simpa [n.symm] using h2 j n.symm
    · by_cases e' : j = u
      · subst e'
        simp only [Function.update_self, Function.update_of_ne e]
        refine ⟨fun c => (h2 i e).1 fun k => ?_, by rw [add_comm]; exact (h2 i e).2⟩
        obtain ⟨m, hm⟩ := c k
        refine ⟨-m, ?_⟩
        simp only [Pi.sub_apply] at hm ⊢
        push_cast at hm ⊢; linarith
      · simpa [e, e'] using h.2 i j n

theorem ok_update_reflection (x : X K) (u : K) (q : Fin 2 → ℤ) :
    IsAdmissibleTuple (Function.update x.1.2 u ((2 : ℝ) • rv q - x.1.2 u)) := by
  refine ok_update_of_not_lat x.2 u (fun c => x.2.1 u fun k => ?_) fun i n =>
    ⟨fun c => (x.2.2 u i n.symm).2 fun k => ?_, fun c => (x.2.2 u i n.symm).1 fun k => ?_⟩
  · obtain ⟨m, hm⟩ := c k
    refine ⟨2 * q k - m, ?_⟩
    simp [rv] at hm ⊢; linarith
  · obtain ⟨m, hm⟩ := c k
    refine ⟨q k - m, ?_⟩
    simp [rv] at hm ⊢; linarith
  · obtain ⟨m, hm⟩ := c k
    refine ⟨q k - m, ?_⟩
    simp [rv] at hm ⊢; linarith

def latticePointReflection (u : K) (q : Fin 2 → ℤ) : C(X K, X K) :=
  ⟨fun x => ⟨(x.1.1, Function.update x.1.2 u ((2 : ℝ) • rv q - x.1.2 u)), ok_update_reflection x u q⟩,
    by fun_prop⟩

variable [Finite K] (e : El)

theorem valueMap_latticePointReflection (u : K) (q : Fin 2 → ℤ) (x : X K) : e.Wm K (latticePointReflection u q x) = e.Wm K x := by
  refine ((e.cov.fib K x _).2 ⟨1, Function.update 1 u (-1), Function.update 0 u q,
    fun i j => by simp, by simp [latticePointReflection], fun i => ?_⟩).symm
  by_cases h : i = u
  · subst h; ext k; simp [latticePointReflection, rm, rv]; ring
  · ext k; simp [latticePointReflection, rm, h]

theorem valueClass_profinitePathMap_of_invariant (D : C(X K, X K)) (hD : ∀ x, e.Wm K (D x) = e.Wm K x) (g : G (X K)) :
    e.w (profinitePathMap D g) = e.w g := by
  rw [El.w, ← profinitePathMap_comp, show (e.Wm K).comp D = e.Wm K from ContinuousMap.ext hD]; rfl

theorem conj_mem_divisionPairs (L : ℕ) (h D D' : C(X K, X K)) (hh : ∀ z, Sc L z (h z))
    (hD : ∀ x, e.Wm K (D x) = e.Wm K x) (hD' : ∀ x, e.Wm K (D' x) = e.Wm K x)
    (hc : ∀ z, h (D z) = D' (h z)) {x y : X K} (p : Path x y) (γ : Path y (D y)) :
    ((e.w (cls p))⁻¹ * e.w (cls γ) * e.w (cls p),
      (e.w (profinitePathMap h (cls p)))⁻¹ * e.w (profinitePathMap h (cls γ)) * e.w (profinitePathMap h (cls p))) ∈ e.DivisionRelation L x (h x) := by
  let r := (p.trans γ).trans (p.map D.continuous).symm
  have er : cls r = (profinitePathMap D (cls p))⁻¹ * cls γ * cls p := by
    rw [cls_trans, cls_trans, cls_symm, gmap_cls_eq_cls_map, mul_assoc]
  refine subset_closure ⟨_, _, r, r.map h.continuous, fun s => (hh _).2, by rw [hc, hD'], ?_⟩
  have e1 := valueClass_profinitePathMap_of_invariant e D hD (cls p)
  have e2 := valueClass_profinitePathMap_of_invariant e D' hD' (profinitePathMap h (cls p))
  rw [← profinitePathMap_comp, show D'.comp h = h.comp D from ContinuousMap.ext fun z => (hc z).symm,
    profinitePathMap_comp] at e2
  rw [← gmap_cls_eq_cls_map, er]
  simp only [El.w, map_mul, map_inv] at e1 e2 ⊢
  rw [e1, e2]

omit [Finite K] in
theorem isScaledTuple_unique {L : ℕ} {x y y' : X K} (h : Sc L x y) (h' : Sc L x y') : y = y' := by
  have hL : (L : ℝ) ≠ 0 := by exact_mod_cast h.1.pos.ne'
  exact Subtype.ext (Prod.ext (h.2.1.symm.trans h'.2.1)
    (smul_right_injective _ hL (h.2.2.symm.trans h'.2.2)))

omit [Finite K] in
theorem smul_update_eq (c : ℝ) (A : K → V) (u : K) (v : V) :
    c • Function.update A u v = Function.update (c • A) u (c • v) := by
  ext1 i
  by_cases h : i = u
  · subst h; simp
  · simp [h]

theorem exists_meridian_division (L n : ℕ) (u : K) (q : V) (h D D' : C(X K, X K)) (hh : ∀ z, Sc L z (h z))
    (hD : ∀ x, e.Wm K (D x) = e.Wm K x) (hD' : ∀ x, e.Wm K (D' x) = e.Wm K x)
    (hc : ∀ z, h (D z) = D' (h z))
    (hn : ∀ y, (D y).1 = (y.1.1, Function.update y.1.2 u
      ((L : ℝ) • q + rot (n * Real.pi) (y.1.2 u - (L : ℝ) • q))))
    {x : X K} {m} (hm : e.IsMeridian n u ((L : ℝ) • q) x m) :
    ∃ m', (m, m') ∈ e.DivisionRelation L x (h x) ∧ e.IsMeridian n u q (h x) m' := by
  obtain ⟨y, p, g, ⟨hd, γ, hγ, rfl⟩, rfl⟩ := hm
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (hh x).1.pos
  have hL : (L : ℝ) ≠ 0 := hL0.ne'
  have hi : ∀ z i, z.1.2 i = (L : ℝ) • (h z).1.2 i := fun z i => congrFun (hh z).2.2 i
  let H : C(MovingPointFibre x u, MovingPointFibre (h x) u) := ⟨fun z => ⟨h z.1, by rw [← (hh _).2.1, ← (hh _).2.1, z.2.1],
    fun i n => smul_right_injective _ hL (by
      simp only []; rw [← hi, ← hi, z.2.2 i n])⟩, by fun_prop⟩
  have g0 : γ 0 = y.1 := Subtype.ext (Prod.ext (hγ 0).1 (by
    rw [(hγ 0).2]; simp [rot_zero_eq]))
  have g1 : γ 1 = D y.1 := Subtype.ext (by
    rw [hn]; exact Prod.ext (hγ 1).1 (by rw [(hγ 1).2]; simp))
  have key := conj_mem_divisionPairs e L h D D' hh hD hD' hc (p.map (fb x u).continuous) ⟨γ, g0, g1⟩
  have e1 : cls (⟨γ, g0, g1⟩ : Path y.1 (D y.1)) = curveClass₂ γ := cls_congr _ _ fun _ => rfl
  refine ⟨_, ?_, H y, p.map H.continuous, e.w (curveClass₂ (h.comp γ)), ⟨?_, _, ?_, rfl⟩, rfl⟩
  · have a1 : profinitePathMap (fb x u) (cls p) = cls (p.map (fb x u).continuous) := gmap_cls_eq_cls_map _ _
    have a2 : profinitePathMap (fb (h x) u) (cls (x := fb0 (h x) u) (p.map H.continuous)) =
        profinitePathMap h (cls (p.map (fb x u).continuous)) :=
      (gmap_cls_eq_cls_map _ _).trans ((cls_congr _ _ fun _ => rfl).trans (gmap_cls_eq_cls_map _ _).symm)
    have a3 : curveClass₂ (h.comp γ) = profinitePathMap h (cls (⟨γ, g0, g1⟩ : Path y.1 (D y.1))) :=
      ((gmap_cls_eq_cls_map _ _).trans (cls_congr _ (⟨h.comp γ, rfl, rfl⟩ : Path _ _) fun _ => rfl)).symm
    rw [a1, a2, a3, ← e1]
    exact key
  · intro v hv hle
    apply Ok_of_natCast_smul L
    rw [smul_update_eq]
    change IsAdmissibleTuple (Function.update ((L : ℝ) • (h y.1).1.2) u _)
    rw [← (hh _).2.2]
    refine hd _ (fun c => hv (smul_right_injective _ hL c)) ?_
    rw [hi y.1 u, ← smul_sub, ← smul_sub, periodCoord_I_smul, periodCoord_I_smul, norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
  · intro s
    refine ⟨(hh _).2.1.symm.trans ((hγ s).1.trans (hh _).2.1), smul_right_injective _ hL ?_⟩
    change (L : ℝ) • (h (γ s)).1.2 = (L : ℝ) • Function.update (h y.1).1.2 u
      (q + rot _ ((h y.1).1.2 u - q))
    rw [← (hh _).2.2, smul_update_eq, ← (hh _).2.2, (hγ s).2, smul_add, ← rot_smul₂, smul_sub, ← hi]

theorem exists_meridian_two_division (L : ℕ) (u : K) (q : V) (h : C(X K, X K)) (hh : ∀ z, Sc L z (h z))
    {x : X K} {m} (hm : e.IsMeridian 2 u ((L : ℝ) • q) x m) :
    ∃ m', (m, m') ∈ e.DivisionRelation L x (h x) ∧ e.IsMeridian 2 u q (h x) m' :=
  exists_meridian_division e L 2 u q h (.id _) (.id _) hh (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun y => by rw [rot_natTwo_mul_pi]; simp) hm

theorem exists_meridian_one_division (L : ℕ) (u : K) (q : Fin 2 → ℤ) (h : C(X K, X K)) (hh : ∀ z, Sc L z (h z))
    {x : X K} {m} (hm : e.IsMeridian 1 u (rv (L • q)) x m) :
    ∃ m', (m, m') ∈ e.DivisionRelation L x (h x) ∧ e.IsMeridian 1 u (rv q) (h x) m' := by
  have eq : rv (L • q) = (L : ℝ) • rv q := by ext k; simp [rv]
  rw [eq] at hm
  refine exists_meridian_division e L 1 u _ h (latticePointReflection u (L • q)) (latticePointReflection u q) hh (valueMap_latticePointReflection e u _) (valueMap_latticePointReflection e u _)
    (fun z => isScaledTuple_unique (hh _) ⟨(hh z).1, (hh z).2.1, ?_⟩) (fun y => ?_) hm
  · change Function.update _ _ _ = (L : ℝ) • Function.update _ _ _
    rw [smul_update_eq, ← (hh _).2.2, eq, congrFun (hh z).2.2 u, smul_sub, smul_comm]; rfl
  · rw [rot_pi_eq_neg]
    change (_, Function.update _ _ _) = _
    rw [eq]; congr 2; module

theorem exists_meridian_two_of_one (u : K) (q : V) (hq : Lat 1 q) {x : X K} {m} (hm : e.IsMeridian 1 u q x m) :
    ∃ m', e.IsMeridian 2 u q x m' := by
  obtain ⟨y, p, g, ⟨hd, -⟩, -⟩ := hm
  have ok : ∀ θ, IsAdmissibleTuple (Function.update y.1.1.2 u (q + rot θ (y.1.1.2 u - q))) := fun θ => by
    refine hd _ (fun c => ?_) (by rw [add_sub_cancel_left, norm_periodCoord_I_rot])
    have c1 := norm_periodCoord_I_rot θ (y.1.1.2 u - q)
    rw [add_eq_left.1 c] at c1
    have c2 : zz Complex.I (y.1.1.2 u - q) = 0 := by
      rw [← norm_eq_zero, ← c1]; simp [zz]
    exact y.1.2.1 u (sub_eq_zero.1 (eq_zero_of_periodCoord_I c2) ▸ hq)
  have := continuous_rot_mul ((2 : ℕ) * Real.pi) (y.1.1.2 u - q)
  exact ⟨_, y, p, _, ⟨hd, ⟨fun s => ⟨(y.1.1.1, Function.update y.1.1.2 u
    (q + rot ((2 : ℕ) * Real.pi * s) (y.1.1.2 u - q))), ok ((2 : ℕ) * Real.pi * s)⟩, by fun_prop⟩,
    fun _ => ⟨rfl, rfl⟩, rfl⟩, rfl⟩

theorem meridian_eq_one_of_admissible (l : BaseFacts) (u : K) (q : V) {x : X K} (hq : IsAdmissibleTuple (Function.update x.1.2 u q)) {m}
    (hm : e.IsMeridian 2 u q x m) : m = 1 := by
  obtain ⟨y, p, g, ⟨hd, γ, hγ, rfl⟩, rfl⟩ := hm
  let c : V → Prop := fun v => IsAdmissibleTuple (Function.update y.1.1.2 u v)
  let S : Set V := {v | ‖zz Complex.I (v - q)‖ ≤ ‖zz Complex.I (y.1.1.2 u - q)‖}
  have hS : Convex ℝ S := by
    intro v hv w hw a b ha hb hab
    have : a • v + b • w - q = a • (v - q) + b • (w - q) := by
      have : b = 1 - a := by linarith
      subst this; module
    change ‖_‖ ≤ _ at hv hw ⊢
    rw [this, periodCoord_I_add, periodCoord_I_smul, periodCoord_I_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg ha, Complex.norm_of_nonneg hb]
    have h1 := mul_le_mul_of_nonneg_left hv ha
    have h2 := mul_le_mul_of_nonneg_left hw hb
    refine (add_le_add h1 h2).trans ?_
    rw [← add_mul, hab, one_mul]
  have hc : ∀ v ∈ S, c v := fun v hv => by
    by_cases n : v = q
    · subst n
      have : Function.update y.1.1.2 u v = Function.update x.1.2 u v := by
        ext1 i
        by_cases h : i = u
        · subst h; simp
        · simp [h, y.2.2 i h]
      simpa only [c, this] using hq
    · exact hd v n hv
  have hs : ∀ θ, q + rot θ (y.1.1.2 u - q) ∈ S := fun θ => by
    change ‖_‖ ≤ _
    rw [add_sub_cancel_left, norm_periodCoord_I_rot]
  have := continuous_rot_mul ((2 : ℕ) * Real.pi) (y.1.1.2 u - q)
  let b : Subtype c := ⟨_, hc _ (hs 0)⟩
  let δ : Path b b := ⟨⟨fun s => ⟨_, hc _ (hs ((2 : ℕ) * Real.pi * s))⟩, by fun_prop⟩,
    Subtype.ext (by simp [b]), Subtype.ext (by
      change q + rot (_ * (1 : ℝ)) _ = q + rot 0 _
      rw [mul_one, rot_natTwo_mul_pi, rot_zero_eq])⟩
  have k : discretePathClass δ = 1 := l.ta.convex_holds V c S hS hc b δ (by rintro _ ⟨s, rfl⟩; exact hs _)
  let φ : C(Subtype c, X K) := ⟨fun v => ⟨(y.1.1.1, Function.update y.1.1.2 u v.1), v.2⟩, by fun_prop⟩
  have : curveClass₂ γ = profinitePathMap φ (cls δ) := by
    rw [gmap_cls_eq_cls_map]
    exact cls_congr _ _ fun s => Subtype.ext (Prod.ext (hγ s).1 (hγ s).2)
  rw [this, show cls δ = 1 by rw [cls, k, map_one]]
  simp [El.w]

theorem signedTranslation_mul (s s' : ℤˣ) (t t' : Fin 2 → ProfiniteIntegerRing₂) :
    oo s t * oo s' t' = oo (s * s') ((s' : ℤ) • t + t') := by
  simp only [oo, aff, fromBlocks_multiply]
  congr 1
  · simp [mul_comm]
  · simp
  · rw [Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul]
    ext1 i k
    simp only [Matrix.add_apply, Matrix.smul_apply, of_apply, Pi.smul_apply, Pi.add_apply]
    module
  · simp

theorem signedTranslation_entry (s : ℤˣ) (t : Fin 2 → ProfiniteIntegerRing₂) (k) : oo s t (.inr ()) (.inl k) = 2 * t k := by
  simp [oo, aff]

omit [Finite K] in
theorem isClusterTwist_conj_loop {I : Type} {A : Set I} {a : M I} {g c : G (M I)} (h : IsClusterTwist A a g) (hc : c ∈ ProfiniteFundamentalGroup a) :
    IsClusterTwist A a (c * g * c⁻¹) := by
  obtain ⟨b, γ, h1, t, ht, rfl⟩ := h
  exact ⟨b, γ, h1, c * t, P.mul (mem_Pi.1 hc) ht, by group⟩

theorem exists_conj_mem_divisionPairs (hRL1 : DivisionIsGraph) (hQL0 : DivisionClosedGroup) (hK4 : K4) {L : ℕ} {x x' : X K} (hs : Sc L x x') {u : K}
    {c} (hc : IsPointPushingLoop (e.Wm K x) (.inr u) c) {s r} (ho : e.om x u c = oo s r) (hr : IsDivisibleVector L r) :
    ∃ c' ∈ ProfiniteFundamentalGroup (e.Wm K x'), ∀ a b, (a, b) ∈ e.DivisionRelation L x x' →
      (c⁻¹ * a * c, c' * b * c'⁻¹) ∈ e.DivisionRelation L x x' := by
  have : c ∈ Prod.fst '' e.DivisionRelation L x x' := by
    rw [(hRL1 e K L x x' hs.1 hs.2.1 hs.2.2).2.1]
    refine ⟨hc.1, fun i k => ?_⟩
    by_cases n : i = u
    · subst n; rw [ho, signedTranslation_entry]; exact (hr k).mul_left _
    · rw [(hK4 e K x i c hc.1).2.1 u (Ne.symm n) hc]; simp
  obtain ⟨⟨c, c'⟩, h, rfl⟩ := this
  obtain ⟨-, ⟨Γ, hΓ⟩, h2⟩ := hQL0 e K L x x' hs
  refine ⟨c'⁻¹, inv_mem (h2 _ h).2.1, fun a b hab => ?_⟩
  rw [hΓ] at h hab ⊢
  have := Γ.mul_mem (Γ.mul_mem (Γ.inv_mem h) hab) h
  simpa using this

theorem exists_monodromy_eq_signedTranslation (hRK : ForgetTransportLiftCompatibility) {x : X K} {u : K} {c} (hc : IsPointPushingLoop (e.Wm K x) (.inr u) c) :
    ∃ s r, e.om x u c = oo s r := by
  have := Set.mem_image_of_mem (e.om x u) (a := {y | IsPointPushingLoop (e.Wm K x) (.inr u) y}) hc
  rw [(hRK e K x u).2.1] at this
  exact this

theorem exists_pointPushing_conj_cusp (l : BaseFacts) (hRK : ForgetTransportLiftCompatibility) (hZD : ProfiniteRingProperties) {L : ℕ} (hL : Odd L) {x : X K} {u : K} {w m m0 q q0}
    (h : e.IsTwoTorsionTwist x u w m q) (h0 : e.IsTwoTorsionTwist x u w m0 q0) (hq : IsDivisibleVector L (q - q0)) :
    ∃ c, IsPointPushingLoop (e.Wm K x) (.inr u) c ∧ m = c⁻¹ * m0 * c ∧ ∃ s r, e.om x u c = oo s r ∧ IsDivisibleVector L r := by
  have hw : w ≠ some (.inr u) := by
    rcases h.1 with rfl | ⟨k, rfl⟩ <;> simp
  have ec : cuspCondition₂ (.inr u) w = w.elim {.inr u}ᶜ fun w => {.inr u, w} := by cases w <;> rfl
  obtain ⟨hm, h2, -⟩ := (l.p3.cu _ (e.Wm K x) (.inr u) w hw).1 m (ec ▸ h.2.1)
  obtain ⟨c, hc, e0⟩ := h2 m0 (ec ▸ h0.2.1)
  have mul := (e.omega_compatibility K x u).2
  have key : ∀ c ∈ GrothendieckTeichmullerTheory.PointPushingSubgroup (.inr u) (e.Wm K x), m0 = c * m * c⁻¹ → ∀ r, e.om x u c = oo 1 r →
      ∃ c, IsPointPushingLoop (e.Wm K x) (.inr u) c ∧ m = c⁻¹ * m0 * c ∧ ∃ s r, e.om x u c = oo s r ∧ IsDivisibleVector L r := by
    intro c hc e0 r hr
    refine ⟨c, hc, by rw [e0]; group, 1, r, hr, fun k => ?_⟩
    have hm0 : m0 ∈ ProfiniteFundamentalGroup (e.Wm K x) := e0 ▸ mul_mem (mul_mem hc.1 hm.1) (inv_mem hc.1)
    have a : m0 * c = c * m := by rw [e0]; group
    have b := congrArg (fun g => e.om x u g (.inr ()) (.inl k)) a
    simp only [mul _ hm0 _ hc.1, mul _ hc.1 _ hm.1, hr, h.2.2, h0.2.2, signedTranslation_mul, signedTranslation_entry] at b
    have o := (hZD.2 L hL.pos).2.2.2.2 hL
    refine o _ (o _ ?_)
    have : 2 * (2 * r k) = 2 * (q - q0) k := by
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Units.val_one, Units.val_neg,
        one_smul] at b ⊢
      linear_combination b
    rw [this]; exact (hq k).mul_left _
  obtain ⟨s, r, hr⟩ := exists_monodromy_eq_signedTranslation e hRK (x := x) (u := u) (c := c) hc
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact key c hc e0 r hr
  · refine key (c * m) (mul_mem hc hm) (by rw [e0]; group) (((-1 : ℤˣ) : ℤ) • r + q) ?_
    rw [mul _ hc.1 _ hm.1, hr, h.2.2, signedTranslation_mul, show (-1 * -1 : ℤˣ) = 1 by simp]

theorem exists_pointPushing_conj_diagonal (l : BaseFacts) (hRK : ForgetTransportLiftCompatibility) (hQN2 : TwistNamesExistUnique) {L : ℕ} {x : X K} {u j : K} {m m0 s t t0}
    (h : e.IsDiagonalTwist x u j m (oo s t)) (h0 : e.IsDiagonalTwist x u j m0 (oo s t0)) (hq : IsDivisibleVector L (t - t0)) :
    ∃ c, IsPointPushingLoop (e.Wm K x) (.inr u) c ∧ m = c⁻¹ * m0 * c ∧ ∃ s r, e.om x u c = oo s r ∧ IsDivisibleVector L r := by
  obtain ⟨-, h2, -⟩ := (l.p3.cu _ (e.Wm K x) (.inr u) (some (.inr j)) (by simpa using h.1)).1 m h.2.1
  obtain ⟨c, hc, e0⟩ := h2 m0 h0.2.1
  have e1 : m = c⁻¹ * m0 * c := by rw [e0]; group
  obtain ⟨s', r, hr⟩ := exists_monodromy_eq_signedTranslation e hRK (x := x) (u := u) (c := c) hc
  refine ⟨c, hc, e1, s', r, hr, ?_⟩
  have := (((hQN2 e K x u m0).2 j).2 s t0 h0).2 c hc
  rw [← e1, hr, signedTranslation_mul] at this
  obtain ⟨a, b⟩ := (((hQN2 e K x u m).2 j).2 s t h).1 _ _ this
  have : s' = 1 := left_eq_mul.1 a
  subst this
  rw [b] at hq
  simpa using hq

theorem isLatticeClassLabel_of_cuspTwist (hQN2 : TwistNamesExistUnique) (hZD : ProfiniteRingProperties) {x : X K} {u : K} {w m q} (h : e.IsTwoTorsionTwist x u w m q)
    {q0 : Fin 2 → ℤ} (h0 : IsDivisibleVector 2 (q - zv q0)) : IsLatticeClassLabel (rv q0) w := by
  obtain ⟨q', h1, h2⟩ := (hQN2 e K x u m).1 w h.1 h.2.1
  have : q' = q := funext fun k => by
    have b := congrArg (fun g : M3 => g (.inr ()) (.inl k)) (h1.2.2.symm.trans h.2.2)
    simp only [signedTranslation_entry] at b
    exact sub_eq_zero.1 ((hZD.2 2 two_pos).1 _ (by push_cast; linear_combination b))
  exact (h2 q0).1 (this ▸ h0)

omit [Finite K] in
theorem admissible_update_of_division_lattice {L : ℕ} {x x' : X K} (hs : Sc L x x') (u : K) (q : Fin 2 → ℤ) (v : V)
    (hv : (L : ℝ) • v = rv q) (hq : ¬ ∀ k, (L : ℤ) ∣ q k) : IsAdmissibleTuple (Function.update x'.1.2 u v) := by
  have hv' : ∀ k, (L : ℝ) * v k = q k := fun k => congrFun hv k
  have hx : ∀ i k, x.1.2 i k = L * x'.1.2 i k := fun i k => congrFun (congrFun hs.2.2 i) k
  refine ok_update_of_not_lat x'.2 u (fun c => hq fun k => ?_) fun i n =>
    ⟨fun c => x.2.1 i fun k => ?_, fun c => x.2.1 i fun k => ?_⟩
  all_goals obtain ⟨m, hm⟩ := c k
  all_goals try simp only [Pi.add_apply, Pi.sub_apply] at hm
  all_goals push_cast at hm
  · refine ⟨m, Int.cast_injective (α := ℝ) ?_⟩
    push_cast; linear_combination L * hm - hv' k
  · refine ⟨q k - 2 * L * m, ?_⟩
    push_cast; linear_combination hx i k + hv' k - L * hm
  · refine ⟨2 * L * m - q k, ?_⟩
    push_cast; linear_combination hx i k - hv' k + L * hm

omit [Finite K] in
theorem admissible_update_of_division_translate {L : ℕ} {x x' : X K} (hs : Sc L x x') (u j : K) (s : ℤˣ) (t : Fin 2 → ℤ) (v : V)
    (hv : (L : ℝ) • v = ((s : ℤ) : ℝ) • x.1.2 j + (2 : ℝ) • rv t) (hq : ¬ ∀ k, (L : ℤ) ∣ t k) :
    IsAdmissibleTuple (Function.update x'.1.2 u v) := by
  have hv' : ∀ k, (L : ℝ) * v k = (s : ℤ) * x.1.2 j k + 2 * t k := fun k => congrFun hv k
  have hx : ∀ i k, x.1.2 i k = L * x'.1.2 i k := fun i k => congrFun (congrFun hs.2.2 i) k
  have hss : ((s : ℤ) : ℝ) * (s : ℤ) = 1 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  have A : ∀ i, ¬ Lat 2 (v - ((s : ℤ) : ℝ) • x'.1.2 i) ∧ ¬ Lat 2 (v + ((s : ℤ) : ℝ) • x'.1.2 i) := by
    intro i
    by_cases n : j = i
    · subst n
      refine ⟨fun c => hq fun k => ?_, fun c => x.2.1 j fun k => ?_⟩
      all_goals obtain ⟨m, hm⟩ := c k
      all_goals simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hm
      all_goals push_cast at hm
      · refine ⟨m, Int.cast_injective (α := ℝ) ?_⟩
        push_cast; linear_combination (L * hm - hv' k - ((s : ℤ) : ℝ) * hx j k) / 2
      · refine ⟨s * (L * m - t k), ?_⟩
        push_cast
        linear_combination ((s : ℤ) : ℝ) * (L * hm - hv' k + ((s : ℤ) : ℝ) * hx j k) / 2
          - x.1.2 j k * hss
    · refine ⟨fun c => (x.2.2 j i n).1 fun k => ?_, fun c => (x.2.2 j i n).2 fun k => ?_⟩
      all_goals obtain ⟨m, hm⟩ := c k
      all_goals refine ⟨s * (L * m - t k), ?_⟩
      all_goals simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hm ⊢
      all_goals push_cast at hm ⊢
      · linear_combination ((s : ℤ) : ℝ) * (L * hm - hv' k - ((s : ℤ) : ℝ) * hx i k)
          - (x.1.2 j k - x.1.2 i k) * hss
      · linear_combination ((s : ℤ) : ℝ) * (L * hm - hv' k + ((s : ℤ) : ℝ) * hx i k)
          - (x.1.2 j k + x.1.2 i k) * hss
  refine ok_update_of_not_lat x'.2 u (fun c => x.2.1 j fun k => ?_) fun i _ => ?_
  · obtain ⟨m, hm⟩ := c k
    refine ⟨s * (L * m - 2 * t k), ?_⟩
    push_cast at hm ⊢
    linear_combination ((s : ℤ) : ℝ) * (L * hm - hv' k) - x.1.2 j k * hss
  · have := A i
    rcases Int.units_eq_one_or s with rfl | rfl
    · simpa using this
    · simpa [and_comm, ← sub_eq_add_neg] using this

theorem qn3_of_qn1_qn2_c1_c2_rl1_ql0_k4_rk_zd (l : BaseFacts) (hQN1 : TwistNameFact1) (hQN2 : TwistNamesExistUnique) (hC1 : C1) (hC2 : C2) (hRL1 : DivisionIsGraph) (hQL0 : DivisionClosedGroup)
    (hK4 : K4) (hRK : ForgetTransportLiftCompatibility) (hZD : ProfiniteRingProperties) : TwistNameFact3 := by
  intro e K _ L x x' u m hs
  obtain ⟨h, hh⟩ := (hQL0 e K L x x' hs).1
  obtain rfl : x' = h x := isScaledTuple_unique hs (hh x)
  have hL : (L : ℝ) ≠ 0 := by exact_mod_cast hs.1.pos.ne'
  have nd : ∀ (q : Fin 2 → ProfiniteIntegerRing₂) (q0 : Fin 2 → ℤ), ¬ IsDivisibleVector L q → IsDivisibleVector L (q - zv q0) →
      ¬ ∀ k, (L : ℤ) ∣ q0 k := fun q q0 a b c => a fun k => by
    have := dvd_add (b k) (((hZD.2 L hs.1.pos).2.2.1 _).2 (c k))
    simpa [zv] using this
  refine ⟨fun w q hq hd => ?_, fun j s t ht hd => ?_, ?_⟩
  · choose q1 h1 using fun k => (hZD.2 2 two_pos).2.2.2.1 (q k)
    have h1' : IsDivisibleVector 2 (q - zv q1) := h1
    have h2 : IsDivisibleVector 2 (q - zv (L • q1)) := fun k => by
      obtain ⟨n, hn⟩ := hs.1
      have : (q - zv (L • q1)) k = (q k - q1 k) - (2 : ℕ) * (n * q1 k) := by
        simp only [zv, hn, Pi.sub_apply, Pi.smul_apply]; rw [nsmul_eq_mul]; push_cast; ring
      rw [this]; exact dvd_sub (h1 k) (dvd_mul_right _ _)
    have h3 : IsDivisibleVector L (q - zv (L • q1)) := fun k => by
      have : (q - zv (L • q1)) k = q k - L * q1 k := by
        simp only [zv, Pi.sub_apply, Pi.smul_apply]; rw [nsmul_eq_mul]; push_cast; ring
      rw [this]; exact dvd_sub (hd k) (dvd_mul_right _ _)
    obtain ⟨-, ⟨m0, hm0⟩, a, -⟩ := hC1 e K x u (L • q1)
    obtain ⟨c, hc, rfl, s, r, ho, hr⟩ :=
      exists_pointPushing_conj_cusp e l hRK hZD hs.1 hq (a m0 w hm0 (isLatticeClassLabel_of_cuspTwist e hQN2 hZD hq h2)) h3
    obtain ⟨c', hc', b⟩ := exists_conj_mem_divisionPairs e hRL1 hQL0 hK4 hs hc ho hr
    obtain ⟨m', d1, d2⟩ := exists_meridian_one_division e L u q1 h hh hm0
    exact ⟨_, b _ _ d1, isClusterTwist_conj_loop
      ((hC1 e K _ u q1).2.2.1 m' w d2 (isLatticeClassLabel_of_cuspTwist e hQN2 hZD hq h1')).2.1 hc'⟩
  · obtain ⟨m0, hm0⟩ := (hC2 e K x u j s 0 ht.1).1
    obtain ⟨c, hc, rfl, s', r, ho, hr⟩ := exists_pointPushing_conj_diagonal e l hRK hQN2 (L := L) ht
      (hQN1 e K x u j s 0 m0 ht.1 hm0) fun k => by simpa [zv] using hd k
    obtain ⟨c', hc', b⟩ := exists_conj_mem_divisionPairs e hRL1 hQL0 hK4 hs hc ho hr
    have : ((s : ℤ) : ℝ) • x.1.2 j + (2 : ℝ) • rv 0 =
        (L : ℝ) • (((s : ℤ) : ℝ) • (h x).1.2 j + (2 : ℝ) • rv 0) := by
      rw [congrFun hs.2.2 j]; ext k; simp [rv]; ring
    rw [this] at hm0
    obtain ⟨m', d1, d2⟩ := exists_meridian_two_division e L u _ h hh hm0
    exact ⟨_, b _ _ d1, isClusterTwist_conj_loop ((hC2 e K _ u j s 0 ht.1).2 m' d2) hc'⟩
  · rintro (⟨w, m, q, hq, hd, rfl⟩ | ⟨j, s, t, ht, hd⟩)
    · choose q0 h1 using fun k => (hZD.2 (2 * L) (by have := hs.1.pos; omega)).2.2.2.1 (q k)
      have h2 : IsDivisibleVector 2 (q - zv q0) := fun k => Dvd.dvd.trans (by simp) (h1 k)
      have h3 : IsDivisibleVector L (q - zv q0) := fun k => Dvd.dvd.trans (by simp) (h1 k)
      obtain ⟨-, ⟨m1, hm1⟩, a, a2⟩ := hC1 e K x u q0
      obtain ⟨m2, hm2⟩ := exists_meridian_two_of_one e u _ (fun k => ⟨q0 k, by simp [rv]⟩) hm1
      obtain ⟨m0, hm0, rfl⟩ := a2 m2 hm2
      obtain ⟨c, hc, rfl, s, r, ho, hr⟩ :=
        exists_pointPushing_conj_cusp e l hRK hZD hs.1 hq (a m0 w hm0 (isLatticeClassLabel_of_cuspTwist e hQN2 hZD hq h2)) h3
      obtain ⟨c', hc', b⟩ := exists_conj_mem_divisionPairs e hRL1 hQL0 hK4 hs hc ho hr
      have ev := smul_inv_smul₀ hL (rv q0)
      rw [← ev] at hm2
      obtain ⟨m', d1, d2⟩ := exists_meridian_two_division e L u _ h hh hm2
      obtain rfl := meridian_eq_one_of_admissible e l u _ (admissible_update_of_division_lattice hs u q0 _ ev (nd _ _ hd h3)) d2
      convert b _ _ d1 using 2 <;> group
    · choose t0 h1 using fun k => (hZD.2 L hs.1.pos).2.2.2.1 (t k)
      have h3 : IsDivisibleVector L (t - zv t0) := h1
      obtain ⟨m0, hm0⟩ := (hC2 e K x u j s t0 ht.1).1
      obtain ⟨c, hc, rfl, s', r, ho, hr⟩ := exists_pointPushing_conj_diagonal e l hRK hQN2 ht
        (hQN1 e K x u j s t0 m0 ht.1 hm0) h3
      obtain ⟨c', hc', b⟩ := exists_conj_mem_divisionPairs e hRL1 hQL0 hK4 hs hc ho hr
      have ev := smul_inv_smul₀ hL (((s : ℤ) : ℝ) • x.1.2 j + (2 : ℝ) • rv t0)
      rw [← ev] at hm0
      obtain ⟨m', d1, d2⟩ := exists_meridian_two_division e L u _ h hh hm0
      obtain rfl := meridian_eq_one_of_admissible e l u _ (admissible_update_of_division_translate hs u j s t0 _ ev (nd _ _ hd h3)) d2
      simpa using b _ _ d1

end PadicSections.GrothendieckTeichmullerTheory.R
