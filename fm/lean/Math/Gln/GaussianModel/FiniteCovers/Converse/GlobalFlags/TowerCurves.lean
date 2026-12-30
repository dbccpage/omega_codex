import Gln.GaussianModel.FiniteCovers.Converse.GlobalFlags.TwoWidths
import Gln.GaussianModel.FiniteCovers.Converse.GlobalFlags.Rescaling
import Gln.GaussianModel.FiniteCovers.Square.ChangeOfWidth

noncomputable section
namespace FiniteCoverTheory.Converse.Global
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open GaussianFoundations.Rules (IsOpenProfile mass)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z Y : Flow} (S : Scene L Z) {n w : ℕ} {φ ψ : Z → ℝ}

theorem exists_quotient (q : Onto Z Y) (lie : Y.Lie) (o : IsOpenProfile φ) {ε : ℝ} (p : 0 < ε) : ∃ (Y' : Flow) (r : Onto Z Y') (ψ : Y' → ℝ), Y'.Lie ∧
    (∀ t, r (Z.real t) = Y'.real t) ∧ (∀ u, r u = 1 → q u = 1) ∧ IsOpenProfile ψ ∧ ψ ∘ r ≤ φ ∧ mass φ - ε < mass (ψ ∘ r) := by
  obtain ⟨f, pf, c, l, k⟩ := Values.exists_inner o p
  obtain ⟨κ, k, (κ0 : 0 < κ)⟩ := (k.and self_mem_nhdsWithin).exists
  obtain ⟨Y₁, q₁, lie₁, small⟩ := Integers.exists_lie_hom (Metric.closedBall_mem_nhds (1 : Z) κ0)
  obtain ⟨Y', r, -, lie', -, ker, real⟩ := Onto.exists_lie (q.hom.prod (Onto.ofHom q₁).hom) (Local.noSmall_prod lie lie₁)
  have one {u} (e : r u = 1) := Prod.ext_iff.1 ((ker u).1 e).2
  have le {x z} (e : r x = r z) : f x⁻¹ ≤ φ z := (le_or_gt (f x⁻¹) 0).elim (·.trans (o.1 z)) fun a => by
    have := k x⁻¹ (z * x⁻¹) a (small _ (one (by simp [e])).2); simp at this; linarith
  let ψ (y) := sSup ((f ·⁻¹) '' (r ⁻¹' {y}))
  have ne z : ((f ·⁻¹) '' (r ⁻¹' {r z})).Nonempty := ⟨_, z, rfl, rfl⟩
  have up z : ψ (r z) ≤ φ z := csSup_le (ne z) (forall_mem_image.2 fun _ => le)
  have down z : f z⁻¹ ≤ ψ (r z) := le_csSup ⟨φ z, forall_mem_image.2 fun _ => le⟩ ⟨z, rfl, rfl⟩
  have op : IsOpenProfile ψ := by
    refine ⟨r.surjective.forall.2 fun z => (pf.1 _).trans (down z), r.surjective.forall.2 fun z a lt => ?_,
      o.bdd.imp fun b h => forall_mem_range.2 (r.surjective.forall.2 fun z => (up z).trans (h ⟨z, rfl⟩)),
      .intro (o.compact.image r.hom.continuous) (r.surjective.forall.2 fun z n =>
        ((up z).trans_eq (image_eq_zero_of_notMem_tsupport fun m => n ⟨z, m, rfl⟩)).antisymm ((pf.1 _).trans (down z)))⟩
    obtain ⟨_, ⟨x, e : r x = r z, rfl⟩, lt⟩ := exists_lt_of_lt_csSup (ne z) lt
    rw [← e, ← r.isOpenQuotientMap.map_nhds_eq]
    exact (((c.comp continuous_inv).tendsto x).eventually_const_lt lt).mono fun y l => l.trans_le (down y)
  exact ⟨Y', r, ψ, lie', real, fun _ e => (one e).1, op, up,
    l.trans_le ((integral_inv_eq_self f _).ge.trans (integral_mono pf.integrable.comp_inv (r.isOpenProfile op).profile.integrable down))⟩

theorem on_kernel (w ψ) : On (⋃ w, (S.c.factor w).sites) (S.c.kernel w ψ) := On.mono ((S.c.factor w).on_K ψ) (subset_iUnion (fun w => (S.c.factor w).sites) w)

theorem rk_kernel (o : IsOpenProfile ψ) (m : mass ψ < w) : rk (S.c.kernel w ψ) = 1 - mass ψ / w := by
  have p := (Rules.mass_nonneg o.profile).trans_lt m
  have e := S.c.width_factor (w := w) (mod_cast p)
  have := (S.c.factor w).rk_K o.profile
  rw [e, max_eq_left (sub_pos.2 m).le] at this; field_simp; linarith

theorem fibred (o : IsOpenProfile ψ) (m : mass ψ < w) : Fibred (S.c.kernel w) ψ w S.InGaussianSubspaces := by
  have le {φ} (p : IsOpenProfile φ) (l : φ ≤ ψ) : mass φ < w := (Rules.mass_mono p.profile o.profile l).trans_lt m
  have l (U : Set Z) : U.indicator ψ ≤ ψ := indicator_le_self' fun z _ => o.nonneg z
  have p := (Rules.mass_nonneg o.profile).trans_lt m
  refine ⟨o, p, by simp, fun u => rk_kernel S (o.onOpen u) (le (o.onOpen u) (l _)),
    fun u v s => (S.c.factor w).K_anti (o.onOpen u).profile (o.onOpen v).profile (indicator_le_indicator_of_subset s o.nonneg), fun {U V} u v d => ?_,
    isLat_class _, fun φ x => (On.indep x (on_kernel S w φ) S.off).rk_inf⟩
  rw [← (S.c.factor w).K_inf (o.onOpen u).profile (o.onOpen v).profile
    (S.c.width_factor (w := w) (mod_cast p) ▸ (le ((o.onOpen u).sup (o.onOpen v)) (sup_le (l _) (l _))).le), ← (S.c.factor w).K_zero]
  congr 1; ext z
  by_cases a : z ∈ U
  · simpa [disjoint_left.1 d a] using (o.onOpen u).nonneg z
  · simpa [a] using (o.onOpen v).nonneg z

open Plane.Widths Lin.Sub in
theorem exists_widening (p : 0 < n) (q : 0 < w) : ∃ E : Widening L w, E.W = S.G.sites ∧ E.S = (⋃ w, (S.c.factor w).sites) ∧
    ∀ ψ, E.Rel (S.c.kernel (n * 1) ψ) (S.c.kernel (n * w) ψ) := by
  obtain ⟨f, kf, ef⟩ := S.c.exists_frame_eq (w := n * 1) (by positivity)
  obtain ⟨f', kf', ef'⟩ := S.c.exists_frame_eq (w := n * w) (by positivity)
  have h := le_refl f.k
  have h' : f.k ≤ f'.k := by rw [kf, kf']; gcongr; exact q
  have s : f.factor.sites ⊆ _ := ef ▸ subset_iUnion (fun w => (S.c.factor w).sites) _
  have s' : f'.factor.sites ⊆ _ := ef' ▸ subset_iUnion (fun w => (S.c.factor w).sites) _
  have off := S.off; have c := S.G.countable_sites
  generalize (⋃ w, (S.c.factor w).sites) = A, S.G.sites = R at *
  change S.c.σ.sites ∪ _ ⊆ A at s s'
  have d := disjoint_left.1 off; have d₁ := disjoint_left.1 f.disjoint; have d₂ := disjoint_left.1 f'.disjoint
  obtain ⟨g, fix, new⟩ := GaussianFoundations.exists_copy (S.c.σ.countable.union c) f.countable ((S.c.σ.countable.union f'.countable).union c) (by grind)
  rw [disjoint_left] at new
  let Dom (X : L.Sub Unit) := On (S.c.σ.sites ∪ f.S ∪ R) X
  have on {X} (b : Dom X) : On (S.c.σ.sites ∪ R ∪ g '' f.S) (perm g X) := On.mono (On.image b g) <| by
    rintro _ ⟨t, (m | m) | m, rfl⟩
    exacts [.inl (.inl ((fix t (.inl m)).symm ▸ m)), .inr ⟨t, m, rfl⟩, .inl (.inr ((fix t (.inr m)).symm ▸ m))]
  have o := On.image f.on g
  generalize g '' f.S = B at new on o
  have pk := f.packing.perm g
  have k := S.c.C.perm g f.const
  have o' : On f'.Sᶜ (perm g f.Φ) := On.mono o (by grind)
  let e (X : L.Sub Unit) := carry h h' (perm g f.Φ) f'.Φ (perm g X)
  have top : pack f.Φ (S.c.σ.T f.k f.k) = ⊤ := f.factor.T_width
  have inf X Y : e (X ⊓ Y) = e X ⊓ e Y := by simp only [e, Hom.map_inf, carry_inf h h' pk f'.packing]
  have scale {X} (b : Dom X) : w * rk (e X) = rk X ∧ (Bdl X → w * ht (e X) = ht X) := by
    have := carry_scales h h' pk f'.packing o' f'.on (S.c.C.neutral k) (S.c.C.neutral f'.const) (On.mono (on b) (by grind)) <| by
      simpa using (perm g).mono ((le_top (a := X)).trans (top.ge.trans (pack_mono (Ψ := f.Φ) (S.c.σ.T_nat h).le)))
    have cancel {a b : ℝ} (e : f'.k * a = f.k * b) : w * a = b := mul_left_cancel₀ (Nat.cast_ne_zero.2 p.ne') (by simpa [kf, kf', mul_assoc] using e)
    exact ⟨by simpa using cancel this.1, fun b => Invariant.ht_perm g b ▸ cancel (this.2 (Invariant.bdl_perm g b))⟩
  have same {A} (a : On (S.c.σ.sites ∪ R) A) : e (pack f.Φ A) = pack f'.Φ (resize h h' A) := by
    obtain ⟨T, sub, -, fx⟩ := id a
    simp only [e, Hom.map_pack, fx g fun t m => fix t (sub m)]
    exact carry_pack h h' pk f'.packing o' f'.on ⟨B, o, Class.pack _ (On.mono f'.on (by grind)) (Class.map _ (Class.comap _ (On.mono a (by grind))))⟩
  have family (A : ∀ k, L.Sub (Fin k)) (a : On (S.c.σ.sites ∪ R) (A f.k)) (c : ∀ {j k} (h : j ≤ k), (A k).comap (.widen h) = A j) :
      e (pack f.Φ (A f.k)) = pack f'.Φ (A f'.k) ⊓ pack f'.Φ (S.c.σ.T f'.k f.k) := by
    rw [← inf_top_eq (pack f.Φ _), ← top, ← f.packing.packs.pack_inf, ← f'.packing.packs.pack_inf,
      same (Class.inf _ a (On.mono (S.c.σ.on_T ..) subset_union_left)), resize, Lin.Sub.comap_inf, c, ← c h', ← S.c.σ.map_T h le_rfl, comap_map_widen', inf_comm,
      map_inf_comap, S.c.σ.map_T h' le_rfl, inf_comm]
  have const {N} (a : On R N) : e N = N ⊓ pack f'.Φ (S.c.σ.T f'.k f.k) := by
    have := family (fun _ => N.pow _) (Class.pow _ (On.mono a subset_union_right)) (comap_widen_pow · N)
    rw [f.packing.packs.pack_pow ⟨_, f.on, On.mono a (by grind)⟩, f'.packing.packs.pack_pow ⟨_, f'.on, On.mono a (by grind)⟩] at this
    simpa using this
  have all := (const (Class.top _)).trans (top_inf_eq _)
  refine ⟨⟨q, R, A, off, Dom, isLat_class _, e, fun _ _ => inf .., fun {X Y} a b => ?_, fun b => (scale b).1, fun {X} b t => ?_, all ▸ f'.factor.on_T' s',
    fun a => ⟨On.mono a subset_union_right, all ▸ const a⟩⟩, rfl, rfl, fun ψ => ?_⟩
  · refine (eq_of_le_of_rk_le ((Monotone.of_map_inf inf).le_map_sup X Y) (le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 q))).symm
    have := (scale (Class.inf _ a b)).1
    rw [inf] at this
    linarith [(scale a).1, (scale b).1, (scale (Class.sup _ a b)).1, rk_sup_add_inf X Y, congrArg ((w : ℝ) * ·) (rk_sup_add_inf (e X) (e Y))]
  · have : Bdl (e X) := mem_carry h h' (S.c.C.bundle_of_constant k) (S.c.C.bundle_of_constant f'.const) (Invariant.bdl_perm g t)
    exact ⟨this, (scale b).2 t ▸ le_mul_of_one_le_left (ht_nonneg this) (mod_cast q)⟩
  simp only [Widening.Rel, GaussianFoundations.Curve.kernel, ef, ef', all]
  exact ⟨On.mono (f.factor.on_K ψ) subset_union_left, family (S.c.K · ψ) (On.mono (S.c.on_K ..) subset_union_left) (S.c.comap_widen_K · ψ)⟩

structure Over (r : Onto Z Y) (n : ℕ) (C : Motives.Curve S.D Y) : Prop where
  K (w : ℕ) (ψ : Y → ℝ) : C.K w ψ = S.c.kernel (n * w) (swell n (ψ ∘ r))
  energy : C.energy = fun ψ => S.c.energy (ψ ∘ r)
  sites : C.sites = ⋃ w, (S.c.factor w).sites
  frob (ω) : C.frob ω = r (S.T.θ ω)
  good (p) : (∀ u ∈ S.T.inertia p, r u = 1) → p ∈ C.good

theorem exists_over {r : Onto Z Y} (lie : Y.Lie) (real : ∀ t, r (Z.real t) = Y.real t) (p : 0 < n) : ∃ C, Over S r n C :=
  have ⟨C, _, k, e, s, f, g⟩ := S.curve r lie
  ⟨C.rescale n p, fun w ψ => (k ..).trans (by congr 1; ext z; simp [swell_apply, real]), funext e, s, f, g⟩

variable {S} {r : Onto Z Y} {C : Motives.Curve S.D Y}

theorem Over.subadditive (h : Over S r n C) : Subadditive C := fun φ ψ _ _ => by
  simp only [h.energy, GaussianFoundations.Curve.energy]
  by_cases a : S.c.square.Fin (φ ∘ r); swap; · simp [a]
  by_cases b : S.c.square.Fin (ψ ∘ r); swap; · simp [b]
  have ⟨c, l⟩ := Rules.Square.Subadditive.out a b
  rw [ite_eq_left a, ite_eq_left b, Pi.add_comp, ite_eq_left c]
  refine le_trans ?_ (mul_le_mul_right ENNReal.ofReal_add_le 2)
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul two_pos.le]
  exact ENNReal.ofReal_le_ofReal ((sqrt_le_iff.1 l).2.trans (add_sq_le.trans_eq (by rw [sq_sqrt a.nonneg, sq_sqrt b.nonneg])))

theorem Over.exists_widening (h : Over S r n C) (lie : Y.Lie) (p : 0 < n) (q : 0 < w) : ∃ E : Widening L w, E.W = S.G.sites ∧ E.Suits C ∧
    (∀ ψ N, S.InGaussianSubspaces N → E.Rel (N ⊔ S.c.kernel (n * 1) ψ) (N ⊔ S.c.kernel (n * w) ψ)) ∧
      ∀ v X, ∀ ρ ≥ 0, E.IsThinOnCovers C v ρ X → Thin (S.c.kernel (n * v)) (n * v : ℕ) ρ X := by
  obtain ⟨E, a, b, c⟩ := Global.exists_widening S p q
  have suits {Y r} {C : Motives.Curve S.D Y} (h : Over S r n C) : E.Suits C := ⟨h.sites.trans b.symm, fun ψ => by simpa only [h.K] using c _,
    fun p U m => by simpa [h.frob] using S.T.isPart p (m.preimage r.measurePreserving.1)⟩
  refine ⟨E, a, suits h, fun ψ N o => ?_, fun v X ρ ρ0 g φ o m => le_of_forall_pos_le_add fun ε ε0 => ?_⟩
  · have k := E.map_W (N := N) (a ▸ o)
    exact ⟨E.lat.sup k.1 (c ψ).1, by rw [sup_comm, E.map_sup (c ψ).1 k.1, (c ψ).2, k.2, sup_comm N,
      Cross.sup_inf_layer (On.indep (on_kernel S ..) o S.off.symm) (On.indep E.on_top o (a ▸ E.disjoint.symm))]⟩
  have n0 : (0 : ℝ) < n := mod_cast p
  obtain ⟨φ, o', rfl⟩ : ∃ ψ, IsOpenProfile ψ ∧ swell n ψ = φ := ⟨_, (o.shift (Z.real (log n))).smul (inv_pos.2 n0).le, by ext; simp [swell_apply, Flow.shift, p.ne']⟩
  obtain ⟨Y', r', ψ, lie', real, ker, op, le, lt⟩ := exists_quotient r lie o' (div_pos ε0 n0)
  obtain ⟨f, e⟩ := r'.exists_comp r ker
  obtain ⟨C', h'⟩ := exists_over S lie' real p
  have o₁ := isOpen_swell (r'.isOpenProfile op) n
  replace le : swell n (ψ ∘ r') ≤ swell n φ := fun z => by simp only [swell_apply]; gcongr; exact le _
  have l := Rules.mass_mono o₁.profile o.profile le
  have v0 := (Rules.mass_nonneg o.profile).trans_lt m
  grw [excess_triangle₄ _ (S.c.kernel (n * v) (swell n (ψ ∘ r'))), excess_of_ge₂ ((S.c.factor _).K_anti o₁.profile o.profile le), rk_kernel S o m,
    rk_kernel S o₁ (l.trans_lt m), sub_sub_sub_cancel_left, ← sub_div, mul_add, mul_div_cancel₀ _ v0.ne']
  simp only [mass_swell, Nat.cast_mul, r'.mass_comp op.lsc.measurable] at *
  have := g Y' f C' (suits h') (fun w ψ => by simp only [h.K, h'.K, Function.comp_def, e]) op (lt_of_mul_lt_mul_left (l.trans_lt m) n0.le)
  rw [h'.K] at this
  linarith [mul_le_mul_of_nonneg_left this n0.le, mul_le_mul_of_nonneg_left l ρ0, (lt_div_iff₀ n0).1 (sub_lt_comm.1 lt)]

theorem thin_pull {ρ X} (h : Thin (S.c.kernel w) w ρ X) {C : Motives.Curve S.D Y} (e : ∀ ψ, C.K w ψ = S.c.kernel w (ψ ∘ r)) : Thin (C.K w) w ρ X :=
  fun ψ o m => by rw [← r.mass_comp o.lsc.measurable] at m ⊢; exact e ψ ▸ h (r.isOpenProfile o) m

theorem thin_of_quotients {ρ X} (n : 0 < w)
    (h : ∀ (Y : Flow) (r : Onto Z Y) (C : Motives.Curve S.D Y), (∀ ψ, C.K w ψ = S.c.kernel w (ψ ∘ r)) → Thin (C.K w) w ρ X) :
    Thin (S.c.kernel w) w ρ X := fun φ o m => le_of_forall_pos_le_add fun ε ε0 => by
  obtain ⟨Y, q, -, lie, -⟩ := Onto.exists_lie (1 : Z →ₜ* Unit) Local.noSmall_discrete
  obtain ⟨Y', r, ψ, lie', -, -, op, le, lt⟩ := exists_quotient q lie o ε0
  obtain ⟨C, -, k, -⟩ := S.curve r lie'
  have o₁ := r.isOpenProfile op
  have l := Rules.mass_mono o₁.profile o.profile le
  have ρ0 := (far_le n (h _ r _ (k w))).exists.elim fun _ => (sh_nonneg ..).trans
  grw [excess_triangle₄ _ (S.c.kernel w (ψ ∘ r)), excess_of_ge₂ ((S.c.factor _).K_anti o₁.profile o.profile le), rk_kernel S o m,
    rk_kernel S o₁ (l.trans_lt m), sub_sub_sub_cancel_left, ← sub_div, mul_add, mul_div_cancel₀ _ (by positivity), ← k]
  rw [r.mass_comp op.lsc.measurable] at *
  nlinarith [h _ r _ (k w) op (l.trans_lt m)]

theorem slim_sup_and_slim_inf {θ θ' H H' X X'} (n : 0 < w) (a : S.IsThinBoundedSubbundle w θ H X) (b : S.IsThinBoundedSubbundle w θ' H' X') :
    S.IsThinBoundedSubbundle w (θ + θ') (H + H') (X ⊔ X') ∧ S.IsThinBoundedSubbundle w (θ + θ') (H + H') (X ⊓ X') :=
  have e := rk_sup_add_inf X X'
  ⟨⟨Bdl.sup a.1 b.1, by linarith [ht_sup_le a.1 b.1, a.2, b.2],
    thin_of_quotients n fun _ _ _ k => (thin_sup_inf n a.1 b.1 (thin_pull a.3 k) (thin_pull b.3 k)).1.mono le_rfl (by linarith)⟩,
   Bdl.inf a.1 b.1, by linarith [ht_inf_le a.1 b.1, a.2, b.2],
    thin_of_quotients n fun _ _ _ k => (thin_sup_inf n a.1 b.1 (thin_pull a.3 k) (thin_pull b.3 k)).2.mono le_rfl (by linarith)⟩

theorem linked_of_cells {I : Type} [Fintype I] {U : I → Set Z} {F : I → L.SubspaceFlag} {θ γ R h ξ : ℝ} {V : L.SubspaceFlag} {A : Z → L.SubspaceFlag} {d : Z → ℝ} (o : ∀ i, IsOpen (U i))
    (dis : Pairwise fun i j => Disjoint (U i) (U j)) (sub : ∀ i, U i ⊆ Z.pos ⁻¹' Ioo ξ (ξ + 1)) (full : ∀ᵐ z, Z.pos z ∈ Icc ξ (ξ + 1) → ∃ i, z ∈ U i)
    (p : h ∈ Ico (0 : ℝ) w) (f : ∀ g, (F g).In S.InGaussianSubspaces ∧ (F g).mean = 0 ∧ (F g).LawSupportedIn (Icc (-R) R)) (i : IntegrableOn d (SlidingFunctions.unitBand Z ξ))
    (near : ∀ g, ∀ z ∈ U g, d2 (F g) (A z) ≤ d z) (small : ∫ z in SlidingFunctions.unitBand Z ξ, d z ≤ γ)
    (under : ∀ τ, ∑ g, w * exc (V τ) (S.c.kernel w (constIndicatorProfile h (U g)) ⊔ F g (τ - θ)) ≤ θ * h) : S.Linked w θ γ R h ξ V A := by
  obtain ⟨g₀, -⟩ := Finset.nonempty_of_sum_ne_zero ((sum_volume (by linarith) o dis sub full).trans_ne (by simp))
  have out i : Disjoint (Z.pos ⁻¹' Icc ξ (ξ + 1))ᶜ (U i) := disjoint_compl_left.mono_right ((sub i).trans (preimage_mono Ioo_subset_Icc_self))
  obtain ⟨k, step, e⟩ := Stepwise.exists_index (U := fun i : Option I => i.elim (Z.pos ⁻¹' Icc ξ (ξ + 1))ᶜ U)
    (Option.forall.2 ⟨(isClosed_Icc.preimage Z.continuous_pos).isOpen_compl, o⟩)
    (fun | none, none, n => (n rfl).elim | none, some i, _ => out i | some i, none, _ => (out i).symm | some _, some _, n => dis (ne_of_apply_ne _ n))
    (full.mono fun z k => Option.exists.2 (imp_iff_not_or.1 k))
  have c : CellIn S.InGaussianSubspaces fun z => F ((k z).getD g₀) := ⟨step.comp fun i => F (i.getD g₀), fun _ => (f _).1⟩
  refine ⟨_, c, fun _ => (f _).2, (integral_mono_of_nonneg (.of_forall fun _ => d2_nonneg ..) i ((ae_restrict_iff' (SlidingFunctions.band_measurableSet ..)).2
    (full.mono fun z a m => (a (Ico_subset_Icc_self m)).elim fun g m => by simpa [e (some g) z m] using near g z m))).trans small, fun τ => le_trans ?_ (under τ)⟩
  rw [(fibred S (isOpenProfile_slab_preimage_Ioo p.1 ..) (by simpa [Values.mass_constIndicatorProfile_preimage] using p.2)).cellwise_eq_glue (s := .univ) (X := (F · (τ - θ)))
    (c.1.comp (· (τ - θ))) (fun z => c.2 z _) ⟨o, fun _ _ _ _ n => dis n, full.mono fun z k n => by
      simpa using k (Ioo_subset_Icc_self (mem_of_indicator_ne_zero (s := Z.pos ⁻¹' Ioo ξ (ξ + 1)) n))⟩ fun g _ z m _ => by simp [e (some g) z m], ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ((Values.exc_finsetInf_le_sum₃ ..).trans_eq (Finset.sum_congr rfl fun g _ => ?_)) w.cast_nonneg
  simp only [constIndicatorProfile, indicator_indicator, inter_eq_left.2 (sub g), sup_comm]

end FiniteCoverTheory.Converse.Global
