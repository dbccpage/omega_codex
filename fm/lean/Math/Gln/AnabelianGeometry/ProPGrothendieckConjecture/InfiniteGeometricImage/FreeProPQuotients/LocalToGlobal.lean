import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.LocallyConstantModule

noncomputable section
namespace ProPGrothendieck.SO.V
open MulAction Subgroup Topology Filter
variable {p : ℕ} {B S M N : Type} [Group B] [TopologicalSpace B] [TopologicalSpace S] [MulAction B S] [AddCommGroup M] [AddCommGroup N] {ρ : Representation ℤ B M} {τ : Representation ℤ B N}
  [IsTopologicalGroup B] [ContinuousSMul B S] [CompactSpace S]
theorem lo_core [CompactSpace B] [T2Space S] [TotallyDisconnectedSpace S] (h : IsSmoothPrimaryTorsion p ρ) {z : B → S → M} (lz : IsLocallyConstant z.uncurry) (cz : d1 ρ z = 0) (hs : ∀ s, ∃ m, ∀ a ∈ stabilizer B s, z a s = ρ a m - m) :
    ∃ w, IsLocallyConstant w ∧ z = d0 ρ w := by
  choose m hm using hs
  have co : ∀ g k s, z (g * k) s = z g s + ρ g (z k (g⁻¹ • s)) := fun g k s => (sub_eq_zero.1 (congrFun (congrFun (congrFun cz g) k) s)).symm
  have : ∀ s, ∃ U : Set S, IsClopen U ∧ s ∈ U ∧ ∀ y ∈ U, ∀ g : B, g • y ∈ U → z g (g • y) = ρ g (m s) - m s := fun s => by
    have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (s, s)) (P := fun (y : S × S) (g : B) => g • y.1 = y.2 → z g y.2 = ρ g (m s) - m s) fun g _ => by
      by_cases e : g • s = s
      · filter_upwards [(lz.comp_continuous (continuous_snd.prodMk continuous_fst.snd) : IsLocallyConstant fun a : (S × S) × B => z a.2 a.1.2).eventually_eq ((s, s), g),
          (h.lc continuous_snd (.const (m s)) : IsLocallyConstant fun a : (S × S) × B => ρ a.2 (m s)).eventually_eq ((s, s), g)] with a o o' _
        exact o.trans (o' ▸ hm s g e)
      · exact mem_of_superset ((isOpen_ne_fun (continuous_snd.smul continuous_fst.fst) continuous_fst.snd).mem_nhds e) fun a o q => absurd q o
    rw [nhds_prod_eq] at this
    obtain ⟨W, w, hW⟩ := mem_prod_self_iff.1 this
    obtain ⟨U, u, m, l⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.1 w
    exact ⟨U, u, m, fun y a g b => hW (Set.mk_mem_prod (l a) (l b)) g trivial rfl⟩
  choose U cU mU hU using this
  have wd : ∀ s y (g g' : B), g⁻¹ • y ∈ U s → g'⁻¹ • y ∈ U s → ρ g (m s) - z g y = ρ g' (m s) - z g' y := fun s y g g' a b => by
    have e : (g⁻¹ * g') • g'⁻¹ • y = g⁻¹ • y := by simp [mul_smul]
    have := co g (g⁻¹ * g') y
    rw [← e, hU s _ b _ (e ▸ a), map_sub, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left] at this
    rw [this]; abel
  have cΩ : ∀ s, IsClopen {y | ∃ g : B, g⁻¹ • y ∈ U s} := fun s => ⟨by
    convert ((isCompact_univ.prod (cU s).1.isCompact).image (continuous_smul (M := B))).isClosed using 1
    exact Set.ext fun y => ⟨fun ⟨g, o⟩ => ⟨(g, _), ⟨trivial, o⟩, by simp⟩, by rintro ⟨⟨g, x⟩, o, rfl⟩; exact ⟨g, by simpa using o.2⟩⟩, by
    rw [Set.setOf_exists]; exact isOpen_iUnion fun g => (cU s).2.preimage (continuous_const_smul _)⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U (fun s => (cU s).2) fun s _ => Set.mem_iUnion.2 ⟨s, mU s⟩
  let I : S → t → Prop := fun y s => ∃ g : B, g⁻¹ • y ∈ U s
  have lI : ∀ y, ∀ᶠ x in 𝓝 y, I x = I y := fun y => (eventually_all.2 fun s => show ∀ᶠ x in 𝓝 y, I x s = I y s from (em (I y s)).elim
    (fun o => mem_of_superset ((cΩ s).2.mem_nhds o) fun x q => propext (iff_of_true q o)) fun o => mem_of_superset ((cΩ s).1.isOpen_compl.mem_nhds o) fun x q => propext (iff_of_false q o)).mono fun _ => funext
  have ne : ∀ y, ∃ s, I y s := fun y => by
    obtain ⟨s, a, b⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y)); exact ⟨⟨s, a⟩, 1, by simpa⟩
  have ci : ∀ x y, I x = I y → (ne x).choose = (ne y).choose := fun x y e => by congr 1
  choose γ hγ using fun y => (ne y).choose_spec
  refine ⟨fun y => ρ (γ y) (m (ne y).choose) - z (γ y) y, (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_, funext₂ fun g y => ?_⟩
  · filter_upwards [lI y, ((cU _).2.preimage (continuous_const_smul (γ y)⁻¹)).mem_nhds (hγ y), (lz.comp_continuous (continuous_const.prodMk continuous_id) : IsLocallyConstant (z (γ y))).eventually_eq y] with x a b c
    rw [← show z (γ y) x = z (γ y) y from c, ← ci x y a] at *; exact wd _ _ _ _ (hγ x) b
  · have e := ci (g⁻¹ • y) y (funext fun s => propext ⟨fun ⟨k, o⟩ => ⟨g * k, by simpa [mul_smul] using o⟩, fun ⟨k, o⟩ => ⟨g⁻¹ * k, by simpa [mul_smul] using o⟩⟩)
    rw [d0, wd _ y (γ y) (g * γ (g⁻¹ • y)) (hγ y) (by simpa [mul_smul, ← e] using hγ (g⁻¹ • y)), co, e]; simp
theorem lo_holds : CocycleLocalToGlobal := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ => lo_core h
variable (ρ) in
def kr (π : M →+ N) (e : ∀ g m, π (ρ g m) = τ g (π m)) : Representation ℤ B π.ker := ρ.subrepresentation π.ker.toIntSubmodule fun g m (o : π m = 0) => show π (ρ g m) = 0 by rw [e, o, map_zero]
variable (S M) in
def cs : Submodule ℤ (LocallyConstant S M) := LinearMap.range (LocallyConstant.constₗ ℤ)
variable (S ρ) in
def dq : Representation ℤ B (LocallyConstant S M ⧸ cs S M) := (fn S ρ).quotient _ (by rintro g _ ⟨m, rfl⟩; exact ⟨ρ g m, rfl⟩)
def nu (s : S) : (LocallyConstant S M ⧸ cs S M) →+ LocallyConstant S M := ((cs S M).liftQ (.id - LocallyConstant.constₗ ℤ ∘ₗ LocallyConstant.evalₗ ℤ s) (by rintro _ ⟨m, rfl⟩; exact sub_self _)).toAddMonoidHom
omit [CompactSpace S] in
theorem nu_mk (s : S) (x : LocallyConstant S M ⧸ cs S M) : (cs S M).mkQ (nu s x) = x ∧ nu s x s = 0 := by
  obtain ⟨f, rfl⟩ := (cs S M).mkQ_surjective x
  exact ⟨(Submodule.Quotient.eq _).2 ⟨-f s, LocallyConstant.ext fun y => (sub_sub_cancel_left (f y) (f s)).symm⟩, sub_self (f s)⟩
omit [CompactSpace S] in
theorem mkQ_eq_iff_exists_add_const {f g : LocallyConstant S M} : (cs S M).mkQ f = (cs S M).mkQ g ↔ ∃ m, ∀ s, f s = g s + m :=
  (Submodule.Quotient.eq _).trans (exists_congr fun m => LocallyConstant.ext_iff.trans (forall_congr' fun s => (eq_sub_iff_add_eq' (a := m) (b := f s) (c := g s)).trans eq_comm))
theorem IsSmoothPrimaryTorsion.dq (h : IsSmoothPrimaryTorsion p ρ) : IsSmoothPrimaryTorsion p (dq S ρ) := h.fn.of_surj (cs S M).mkQ.toAddMonoidHom (cs S M).mkQ_surjective fun _ _ => rfl
omit [IsTopologicalGroup B] in
theorem IsSmoothPrimaryTorsion.kr (h : IsSmoothPrimaryTorsion p ρ) {π : M →+ N} (e) : IsSmoothPrimaryTorsion p (kr ρ (τ := τ) π e) := h.of_inj π.ker.subtype Subtype.val_injective fun _ _ => rfl
def cu {X : Type} [TopologicalSpace X] {z : X → S → M} (l : IsLocallyConstant z.uncurry) (x : X) : LocallyConstant S M := ⟨z x, l.comp_continuous (continuous_const.prodMk continuous_id)⟩
omit [AddCommGroup M] in
theorem isLocallyConstant_curry₃ {X : Type} [TopologicalSpace X] {z : X → S → M} (l : IsLocallyConstant z.uncurry) : IsLocallyConstant (cu l) := .desc _ (⇑) (isLocallyConstant_of_uncurry l) DFunLike.coe_injective
omit [AddCommGroup M] [CompactSpace S] in
theorem isLocallyConstant_uncurry {X : Type} [TopologicalSpace X] {z : X → LocallyConstant S M} (l : IsLocallyConstant z) : IsLocallyConstant fun a : X × S => z a.1 a.2 := isLocallyConstant_uncurry_of_apply (f := fun x => ⇑(z x)) (l.comp _) fun x => (z x).2
variable [CompactSpace B] [T2Space S] [TotallyDisconnectedSpace S]
theorem lo_sub (h : IsSmoothPrimaryTorsion p ρ) {A : Subgroup B} (c : IsClosed (A : Set B)) {d : B → LocallyConstant S M} (hd : Z1 A (fn S ρ) d) (hs : ∀ s, ∀ a ∈ A, a • s = s → d a s = 0) : ∃ w, ∀ a ∈ A, d a = fn S ρ a w - w := by
  have := isCompact_iff_compactSpace.1 c.isCompact
  obtain ⟨w, lw, e⟩ := lo_core (S := S) (z := fun (a : A) s => d a s) (h.comp A.subtype continuous_subtype_val) (isLocallyConstant_uncurry hd.1) (by ext a b s; exact sub_eq_zero.2 (DFunLike.congr_fun (hd.2 _ a.2 _ b.2) s).symm) fun s => ⟨0, fun a o => by simpa using hs s a a.2 o⟩
  exact ⟨⟨w, lw⟩, fun a m => LocallyConstant.ext (congrFun (congrFun e ⟨a, m⟩))⟩
omit [IsTopologicalGroup B] [CompactSpace B] in
theorem Z1.one {A : Subgroup B} {d : B → M} (h : Z1 A ρ d) : d 1 = 0 := by simpa using h.2 1 (one_mem _) 1 (one_mem _)
theorem lo_two [TotallyDisconnectedSpace B] (h : IsSmoothPrimaryTorsion p ρ) {c} (hc : Z2 (fn S ρ) c) (hs : ∀ s, ∃ u, IsCoboundaryOn (stabilizer B s) ρ (c · · s) u) : ∃ u, IsCoboundaryOn ⊤ (fn S ρ) c u := by
  have lZ : IsLocallyConstant (fun (a : B × S) (x : B) => c a.1 (a.1⁻¹ * x) a.2).uncurry := (isLocallyConstant_uncurry hc.1).comp_continuous ((continuous_fst.fst.prodMk (continuous_fst.fst.inv.mul continuous_snd)).prodMk continuous_fst.snd)
  have dZ : ∀ g k s x, cu lZ (g, s) x + ρ g (cu lZ (k, g⁻¹ • s) (g⁻¹ • x)) = cu lZ (g * k, s) x + c g k s := fun g k s x => by
    change c g (g⁻¹ * x) s + ρ g (c k (k⁻¹ * (g⁻¹ * x)) (g⁻¹ • s)) = c (g * k) ((g * k)⁻¹ * x) s + c g k s
    simpa [add_comm, mul_assoc] using DFunLike.congr_fun (hc.2 g k (k⁻¹ * (g⁻¹ * x))) s
  obtain ⟨w, lw, e⟩ := lo_core (ρ := dq B ρ) (z := fun g s => (cs B M).mkQ (cu lZ (g, s))) h.dq ((isLocallyConstant_curry₃ lZ).comp _) (by ext g k s; exact sub_eq_zero.2 (mkQ_eq_iff_exists_add_const.2 ⟨_, dZ g k s⟩)) fun s => by
    obtain ⟨u, lu, hu⟩ := hs s
    have z1 : Z1 (stabilizer B s) (fn B ρ) fun a => cu lZ (a, s) - .const B (u a) := ⟨((isLocallyConstant_curry₃ lZ).comp_continuous (continuous_subtype_val.prodMk continuous_const)).sub (lu.comp (LocallyConstant.const B)), fun g a k b => by
      ext x
      have := dZ g k s x
      rw [show g⁻¹ • s = s from inv_mem a, show c g k s = _ from hu g a k b] at this
      change _ - u _ = _ - u g + ρ g (cu lZ (k, s) (g⁻¹ • x) - u k)
      rw [map_sub]
      linear_combination (norm := abel) -this⟩
    obtain ⟨w, hw⟩ := lo_sub h (isClosed_eq (continuous_id.smul continuous_const) continuous_const) z1 fun x a _ o => by rw [mul_eq_right.1 o, z1.one]; rfl
    exact ⟨(cs B M).mkQ w, fun a m => mkQ_eq_iff_exists_add_const.2 ⟨u a, fun x => eq_add_of_sub_eq (DFunLike.congr_fun (hw a m) x)⟩⟩
  have : ∀ g s, ∃ m, ∀ x, cu lZ (g, s) x = d0 (fn B ρ) (fun s => nu 1 (w s)) g s x + m := fun g s => mkQ_eq_iff_exists_add_const.1 ((congrFun (congrFun e g) s).trans (by
    rw [d0, ← (nu_mk 1 (w s)).1, ← (nu_mk 1 (w (g⁻¹ • s))).1]; rfl))
  choose u hu using this
  have lu : IsLocallyConstant u.uncurry := by
    convert ((isLocallyConstant_curry₃ lZ).sub (h.fn.d0 (w := fun s => nu 1 (w s)) (lw.comp (nu 1 ·)))).comp (· 1) using 1
    exact funext fun a => eq_sub_of_add_eq' (hu a.1 a.2 1).symm
  refine ⟨cu lu, isCoboundaryOn_top_iff.2 ⟨isLocallyConstant_curry₃ lu, fun g k => LocallyConstant.ext fun s => ?_⟩⟩
  have := dZ g k s 1
  have q : d0 (fn B ρ) (fun s => nu 1 (w s)) g s 1 + ρ g (d0 (fn B ρ) (fun s => nu 1 (w s)) k (g⁻¹ • s) (g⁻¹ • 1)) - d0 (fn B ρ) (fun s => nu 1 (w s)) (g * k) s 1 = 0 := DFunLike.congr_fun (congrFun (congrFun (congrFun (d1_d0 (fun s => nu 1 (w s))) g) k) s) 1
  rw [hu, hu, hu, map_add] at this
  change _ = u g s + ρ g (u k (g⁻¹ • s)) - u (g * k) s
  linear_combination (norm := abel) q - this
theorem localToGlobal_input_of_productOfTrees (ti : ProductOfTrees) : CocyclesLift := by
  intro p _ B _ _ _ s pr de F o n fr M N _ _ ρ τ π d h su e a1 a2 hd
  obtain ⟨S, _, _, _, _, _, _, ⟨s₀⟩, fs, H⟩ := ti p B s pr de F o n fr
  obtain ⟨ld, cd⟩ := z1_top.1 hd
  obtain ⟨σ, hσ⟩ := su.hasRightInverse
  obtain ⟨w, lw, ew⟩ := lo_core (S := S) (z := fun g _ => d g) (h.of_surj π su e) (ld.comp_continuous continuous_fst) (by ext g k y; simp [d1, cd]) fun y =>
    (a2 _ d (fs y) ⟨ld.comp_continuous continuous_subtype_val, fun g _ k _ => cd g k⟩ fun _ _ => trivial).imp fun _ o => o.2
  have pw : ∀ g y, π (d0 ρ (σ ∘ w) g y) = d g := fun g y => by simpa [d0, e, hσ _] using (congrFun (congrFun ew g) y).symm
  obtain ⟨v, lv, hv⟩ := H π.ker (kr ρ π e) (h.kr e) (fun A x f z _ => by
      obtain ⟨m, a, b⟩ := a1 A (x ·) f ⟨z.1.comp _, fun g a k b => congrArg Subtype.val (z.2 g a k b)⟩ fun a _ => (x a).2
      exact ⟨⟨m, a⟩, trivial, fun g o => Subtype.ext (b g o)⟩) (fun g y => ⟨d0 ρ (σ ∘ w) g y - σ (d g), by simp [pw, hσ _]⟩)
    (.desc _ Subtype.val ((h.d0 (lw.comp σ)).sub ((ld.comp σ).comp_continuous continuous_fst)) Subtype.val_injective) fun g k y y' => Subtype.ext (by
      change _ - _ + ρ g (_ - _) - (_ - _) = _ - _ + ρ g (_ - _) - (_ - _)
      simp [d0, mul_smul]; abel)
  have q : ∀ g y, d0 ρ (σ ∘ w - Subtype.val ∘ v) g y = d0 ρ (σ ∘ w - Subtype.val ∘ v) g s₀ := fun g y => by
    have : d0 ρ (σ ∘ w) g y - σ (d g) - (ρ g (v (g⁻¹ • y)) - v y) = d0 ρ (σ ∘ w) g s₀ - σ (d g) - (ρ g (v (g⁻¹ • s₀)) - v s₀) := congrArg Subtype.val (hv g y s₀)
    simp only [d0, Pi.sub_apply, map_sub, Function.comp] at this ⊢
    linear_combination (norm := abel) this
  refine ⟨(d0 ρ (σ ∘ w - Subtype.val ∘ v) · s₀), z1_top.2 ⟨(h.d0 ((lw.comp σ).sub (lv.comp _))).comp_continuous (continuous_id.prodMk continuous_const), fun g k => ?_⟩, funext fun g => ?_⟩
  · rw [← q k (g⁻¹ • s₀)]; exact (sub_eq_zero.1 (congrFun (congrFun (congrFun (d1_d0 _) g) k) s₀)).symm
  · have z : ∀ y, π (v y) = 0 := fun y => (v y).2
    simpa [d0, e, z] using pw g s₀
def dm (π : M →+ N) : (LocallyConstant S M ⧸ cs S M) →+ LocallyConstant S N ⧸ cs S N := ((cs S M).mapQ _ (LocallyConstant.mapₗ ℤ π.toIntLinearMap) (by rintro _ ⟨m, rfl⟩; exact ⟨π m, rfl⟩)).toAddMonoidHom
theorem noFiniteSubgroupCohomology_quotient [T1Space B] (h : IsSmoothPrimaryTorsion p ρ) (u : ∀ A : Subgroup B, Finite A → A ≠ ⊥ → ∃! s : S, A ≤ stabilizer B s) (π : M →+ N) (e : ∀ g m, π (ρ g m) = τ g (π m)) : NoFiniteSubgroupCohomology (dq S ρ) (dm (S := S) π).ker := by
  intro A d f z k
  by_cases n : A = ⊥
  · exact ⟨0, zero_mem _, fun a m => by rw [n, Subgroup.mem_bot] at m; simp [m, z.one]⟩
  obtain ⟨s, hs, -⟩ := u A f n
  have k0 : ∀ a ∈ A, ∀ y, π (nu s (d a) y) = 0 := fun a m y => by
    obtain ⟨c, hc⟩ := (mkQ_eq_iff_exists_add_const (g := 0)).1 (show dm π ((cs S M).mkQ (nu s (d a))) = 0 by rw [(nu_mk s _).1]; exact k a m)
    exact (hc y).trans ((hc s).symm.trans (show π (nu s (d a) s) = 0 by rw [(nu_mk s _).2, map_zero]))
  classical
  let x : B → LocallyConstant S π.ker := fun a => (nu s (d a)).map fun m => if o : π m = 0 then ⟨m, o⟩ else 0
  have hx : ∀ a ∈ A, ∀ y, (x a y : M) = nu s (d a) y := fun a m y => by simp [x, k0 a m y]
  have z1 : Z1 A (fn S (kr ρ π e)) x := ⟨z.1.comp fun t => (nu s t).map _, fun g a l b => by
    ext y
    change (x _ y : M) = x g y + ρ g (x l _)
    rw [hx _ (mul_mem a b), hx _ a, hx _ b, z.2 g a l b, map_add]
    obtain ⟨t, ht⟩ := (cs S M).mkQ_surjective (d l)
    rw [← ht]
    change _ + (ρ g (t _) - ρ g (t (g⁻¹ • s))) = _ + ρ g (t _ - t s)
    rw [map_sub, show g⁻¹ • s = s from hs (inv_mem a)]⟩
  obtain ⟨w, hw⟩ := lo_sub (h.kr e) (Set.toFinite _).isClosed z1 fun y a m o => by
    by_cases a1 : a = 1
    · rw [a1, z1.one]; rfl
    have l := zpowers_le.2 m
    rw [(u (zpowers a) (.of_injective _ (inclusion_injective l)) (by simpa)).unique (zpowers_le.2 o) (l.trans hs)]
    exact Subtype.ext ((hx a m s).trans (nu_mk s _).2)
  exact ⟨(cs S M).mkQ (w.map (↑)), (mkQ_eq_iff_exists_add_const (g := 0)).2 ⟨0, fun y => (w y).2.trans (add_zero _).symm⟩, fun a m => (nu_mk s _).1.symm.trans (congrArg (cs S M).mkQ (LocallyConstant.ext fun y => by
    rw [← hx a m, hw a m]; rfl : _ = fn S ρ a (w.map (↑)) - w.map (↑)))⟩
theorem localToGlobal_statement_of (fz : FZ) (li : CocyclesLift) : SU := by
  intro p _ B _ _ _ t pr de S _ _ _ _ _ _ M _ ρ h F o n fr ⟨s₀⟩ u z lz cz
  have := F.quotient_finite_of_isOpen o
  have := Fintype.ofFinite (B ⧸ F)
  have : DiscreteTopology (B ⧸ F) := QuotientGroup.discreteTopology o
  classical
  let π : LocallyConstant (B ⧸ F) M →+ M := .mk' (∑ q, · q) fun _ _ => Finset.sum_add_distrib
  have e : ∀ g m, π (fn _ ρ g m) = ρ g (π m) := fun g m => (Equiv.sum_comp (toPerm g⁻¹) fun q => ρ g (m q)).trans (map_sum _ _ _).symm
  obtain ⟨d, hd, ed⟩ := li p B t pr de F o n fr _ _ (dq S (fn (B ⧸ F) ρ)) (dq S ρ) (dm π) ((cs S M).mkQ ∘ cu lz) h.fn.dq
    ((cs S M).mkQ_surjective.forall.2 fun f => ⟨(cs S _).mkQ (f.map fun m => ⟨Pi.single 1 m, .of_discrete _⟩), congrArg (cs S M).mkQ (LocallyConstant.ext fun y => by simp [π])⟩)
    (fun g => (cs S _).mkQ_surjective.forall.2 fun f => congrArg (cs S M).mkQ (LocallyConstant.ext fun y => e g _)) (noFiniteSubgroupCohomology_quotient h.fn u π e)
    (fun A x f a _ => (noFiniteSubgroupCohomology_quotient (τ := ρ) h u 0 (by simp) A x f a fun a _ => (cs S M).mkQ_surjective.forall.2 (fun _ => rfl) (x a)).imp fun _ o => ⟨trivial, o.2⟩)
    (z1_top.2 ⟨(isLocallyConstant_curry₃ lz).comp _, fun g k => (mkQ_eq_iff_exists_add_const.2 ⟨d1 ρ z g k s₀, fun y => eq_add_of_sub_eq' (cz g k y s₀)⟩).symm⟩)
  obtain ⟨ld, cd⟩ := z1_top.1 hd
  obtain ⟨c, hc, ec⟩ := exists_obstruction_twoCocycle (ρ := fn (B ⧸ F) ρ) (h.fn.fn (S := S)) (LocallyConstant.constₗ ℤ).toAddMonoidHom (fun _ _ q => DFunLike.congr_fun q s₀) (fun _ _ => rfl) (ld.comp (nu s₀ ·)) fun g k =>
    (Submodule.Quotient.eq (cs S _)).1 (show (cs S _).mkQ (nu s₀ (d g)) + dq S (fn (B ⧸ F) ρ) g ((cs S _).mkQ (nu s₀ (d k))) = (cs S _).mkQ (nu s₀ (d (g * k))) by simp only [(nu_mk s₀ _).1, cd])
  obtain ⟨v, hv⟩ := lo_two h hc fun q => by
    have st : stabilizer B q = F := by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      exact Subgroup.ext fun g => show (g : B ⧸ F) * x = x ↔ _ by simp
    obtain ⟨_, _, -, -, -, -, H⟩ := property_of_open_subgroup fz pr de o fr
    obtain ⟨v, hv⟩ := (H M (ρ.comp F.subtype) (h.comp _ continuous_subtype_val)).2 (fun a b => c a b q) ⟨(hc.1.comp (· q)).comp_continuous (continuous_subtype_val.prodMap continuous_subtype_val), fun g k l => by
      have := DFunLike.congr_fun (hc.2 g k l) q
      rwa [LocallyConstant.add_apply, fn_apply, show (g : B)⁻¹ • q = q from st.ge (inv_mem g.2)] at this⟩
    rw [st]
    exact ⟨Function.extend Subtype.val v 0, by simpa only [Subtype.val_injective.extend_apply] using (isCoboundaryOn_top_iff.1 hv).1, fun g a k b => by
      have := (isCoboundaryOn_top_iff.1 hv).2 ⟨g, a⟩ ⟨k, b⟩
      simp only [← Subtype.val_injective.extend_apply v 0] at this; exact this⟩
  obtain ⟨lv, cv⟩ := isCoboundaryOn_top_iff.1 hv
  choose r hr using fun g => mkQ_eq_iff_exists_add_const.1 (show (cs S M).mkQ (cu lz g) = dm π ((cs S _).mkQ (nu s₀ (d g))) by rw [(nu_mk s₀ _).1]; exact (congrFun ed g).symm)
  refine ⟨fun g a => nu s₀ (d g) a.2 a.1 - v g a.1, fun g => r g + π (v g), (isLocallyConstant_uncurry ((isLocallyConstant_uncurry (ld.comp (nu s₀ ·))).sub (lv.comp_continuous continuous_fst))).comp_continuous ((continuous_fst.prodMk continuous_snd.snd).prodMk continuous_snd.fst), ?_, fun g y => ?_⟩
  · ext g k ⟨q, y⟩
    have a : c g k q = nu s₀ (d g) y q + ρ g (nu s₀ (d k) (g⁻¹ • y) (g⁻¹ • q)) - nu s₀ (d (g * k)) y q := DFunLike.congr_fun (DFunLike.congr_fun (ec g k) y) q
    have b : c g k q = v g q + ρ g (v k (g⁻¹ • q)) - v (g * k) q := DFunLike.congr_fun (cv g k) q
    simp only [d1, map_sub, Prod.smul_mk, Pi.zero_apply]
    linear_combination (norm := abel) b - a
  · rw [finsum_eq_sum_of_fintype, Finset.sum_sub_distrib, show z g y = ∑ q, nu s₀ (d g) y q + r g from hr g y]
    change _ = r g + ∑ q, v g q + _; abel
theorem stabilizerDetection_of (su : SU) : StabilizerDetection := by
  intro p _ B _ _ _ t pr de S _ _ _ _ _ _ M _ ρ h F o n fr ⟨s₀⟩ u c hc hs
  have := F.quotient_finite_of_isOpen o
  have := Fintype.ofFinite (B ⧸ F)
  obtain ⟨z, hz⟩ := lo_two (S := S) (c := fun g k => .const S (c g k)) h ⟨hc.1.comp _, fun g k l => LocallyConstant.ext fun _ => hc.2 g k l⟩ hs
  obtain ⟨lz, cz⟩ := isCoboundaryOn_top_iff.1 hz
  replace cz : ∀ g k y, c g k = d1 ρ (fun g => ⇑(z g)) g k y := fun g k => DFunLike.congr_fun (cz g k)
  obtain ⟨y, v, ly, cy, e⟩ := su p B t pr de S M ρ h F o n fr ⟨s₀⟩ u (fun g => z g) (isLocallyConstant_uncurry lz) fun g k a b => (cz g k a).symm.trans (cz g k b)
  refine ⟨v, isCoboundaryOn_top_iff.2 ⟨?_, fun g k => ?_⟩⟩
  · convert (lz.comp (· s₀)).sub ((isLocallyConstant_of_uncurry ly).comp fun f => ∑ᶠ q, f (q, s₀)) using 1
    exact funext fun g => eq_sub_of_add_eq (e g s₀).symm
  · have : ∑ q, y (g * k) (q, s₀) = ∑ q, y g (q, s₀) + ∑ q, ρ g (y k (q, g⁻¹ • s₀)) := by
      rw [← Equiv.sum_comp (toPerm g⁻¹) fun q => ρ g (y k (q, g⁻¹ • s₀)), ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ => (sub_eq_zero.1 (congrFun (congrFun (congrFun cy g) k) (q, s₀))).symm
    simp only [cz g k s₀, d1, e, finsum_eq_sum_of_fintype, this, map_add, map_sum]; abel
end ProPGrothendieck.SO.V
