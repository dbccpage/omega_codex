import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.Main

noncomputable section
namespace ProPGrothendieck.SO.A
open MulAction Subgroup Topology Filter Multiplicative AbsoluteGrothendieck.SecondMomentDistributions PadicInt ProPGrothendieck.SO.V
open ProPGrothendieck.SO.U (IsFreeProPQuotient)
open scoped Pointwise
variable {p : ℕ} {B S X M N : Type} [Group B] [TopologicalSpace B] [TopologicalSpace S] [MulAction B S] [AddCommGroup M] [AddCommGroup N] {ρ : Representation ℤ B M} {τ : Representation ℤ B N}
  [MeasureValuedCocycles.Pf B] [ContinuousSMul B S] [CompactSpace S] [T2Space S] [TotallyDisconnectedSpace S]
variable (ρ) in
def CocyclesAreCoboundariesOn (A : Subgroup B) : Prop := ∀ d, Z1 A ρ d → ∃ m, ∀ a ∈ A, d a = ρ a m - m
theorem exists_coboundary_of_stabilizer_vanishing (h : IsSmoothPrimaryTorsion p ρ) {A : Subgroup B} (c : IsClosed (A : Set B)) {d : B → LocallyConstant S M} (hd : Z1 A (fn S ρ) d) (hs : ∀ s, (∀ a ∈ A, a • s = s → d a s = 0) ∨ CocyclesAreCoboundariesOn ρ (A ⊓ stabilizer B s)) : ∃ w, ∀ a ∈ A, d a = fn S ρ a w - w := by
  have := isCompact_iff_compactSpace.1 c.isCompact
  obtain ⟨w, lw, e⟩ := lo_core (S := S) (z := fun (a : A) s => d a s) (h.comp A.subtype continuous_subtype_val) (isLocallyConstant_uncurry hd.1) (by ext a b s; exact sub_eq_zero.2 (DFunLike.congr_fun (hd.2 _ a.2 _ b.2) s).symm) fun s => (hs s).elim (fun q => ⟨0, fun a o => by simpa using q a a.2 o⟩) fun q =>
    (q (d · s) ⟨(hd.1.comp (· s)).comp_continuous (continuous_inclusion inf_le_left), fun g a k b => (DFunLike.congr_fun (hd.2 g a.1 k b.1) s).trans (congrArg (fun y => d g s + ρ g (d k y)) (inv_mem a.2 : g⁻¹ ∈ stabilizer B s))⟩).imp fun _ o a m => o a ⟨a.2, m⟩
  exact ⟨⟨w, lw⟩, fun a m => LocallyConstant.ext (congrFun (congrFun e ⟨a, m⟩))⟩
theorem Ac_dq_dm (h : IsSmoothPrimaryTorsion p ρ) (π : M →+ N) (e : ∀ g m, π (ρ g m) = τ g (π m)) (u : ∀ A : Subgroup B, Finite A → ∃ s : S, A ≤ stabilizer B s ∧ ∀ y ≠ s, CocyclesAreCoboundariesOn (kr ρ π e) (A ⊓ stabilizer B y)) : NoFiniteSubgroupCohomology (dq S ρ) (dm (S := S) π).ker := by
  intro A d f z k
  obtain ⟨s, hs, u⟩ := u A f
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
  obtain ⟨w, hw⟩ := exists_coboundary_of_stabilizer_vanishing (h.kr e) (Set.toFinite _).isClosed z1 fun y => (eq_or_ne y s).imp (fun (o : y = s) a m _ => o ▸ Subtype.ext ((hx a m s).trans (nu_mk s _).2)) (u y)
  exact ⟨(cs S M).mkQ (w.map (↑)), (mkQ_eq_iff_exists_add_const (g := 0)).2 ⟨0, fun y => (w y).2.trans (add_zero _).symm⟩, fun a m => (nu_mk s _).1.symm.trans (congrArg (cs S M).mkQ (LocallyConstant.ext fun y => by
    rw [← hx a m, hw a m]; rfl : _ = fn S ρ a (w.map (↑)) - w.map (↑)))⟩
theorem exists_cocycle_lift_of_surjective₂ (s : IsSmoothPrimaryTorsion p ρ) (π : M →+ N) (su : Function.Surjective π) (e : ∀ g m, π (ρ g m) = τ g (π m)) {d : B → N} (z : Z1 ⊤ τ d)
    (h : ∀ c, Z2 (kr ρ π e) c → (∀ (K : Subgroup B) m, (∀ a ∈ K, d a = τ a m - m) → ∃ u, IsCoboundaryOn K (kr ρ π e) c u) → ∃ u, IsCoboundaryOn ⊤ (kr ρ π e) c u) : ∃ y, Z1 ⊤ ρ y ∧ ∀ g, π (y g) = d g := by
  classical
  obtain ⟨ld, cd⟩ := z1_top.1 z
  obtain ⟨σ, hσ⟩ := su.hasRightInverse
  have l := ld.comp (σ · - σ 0)
  obtain ⟨c, hc, ec⟩ := exists_obstruction_twoCocycle (ρ := kr ρ π e) s π.ker.subtype Subtype.val_injective (fun _ _ => rfl) l fun g k => by simp [e, hσ _, cd]
  obtain ⟨v, hv⟩ := h c hc fun K m q => by
    have k : ∀ a ∈ K, π (σ (d a) - σ 0 - (ρ a (σ m) - σ m)) = 0 := fun a o => by simp [e, hσ _, q a o]
    refine ⟨fun g => if o : π (σ (d g) - σ 0 - (ρ g (σ m) - σ m)) = 0 then ⟨_, o⟩ else 0, (((l.sub ((s.lc continuous_id (.const (σ m))).sub (.const (σ m)))).comp fun x => if o : π x = 0 then (⟨x, o⟩ : π.ker) else 0).comp_continuous continuous_subtype_val :), fun g a j b => Subtype.ext ((ec g j).trans ?_)⟩
    simp only [dif_pos (k _ a), dif_pos (k _ b), dif_pos (k _ (mul_mem a b))]
    change _ = _ - _ + ρ g (_ - _) - (_ - _)
    simp; abel
  obtain ⟨lv, cv⟩ := isCoboundaryOn_top_iff.1 hv
  refine ⟨_, z1_top.2 ⟨l.sub (lv.comp Subtype.val), fun g k => ?_⟩, fun g => by simp [hσ _, show π (v g) = 0 from (v g).2]⟩
  have : _ = (v g : M) + ρ g (v k) - v (g * k) := (ec g k).symm.trans (congrArg Subtype.val (cv g k))
  simp only [Pi.sub_apply, Function.comp, map_sub] at this ⊢
  linear_combination (norm := abel) -this
variable [TopologicalSpace X] [DiscreteTopology X] [Fintype X] [MulAction B X] [ContinuousSMul B X]
variable (X M) in
def sm : LocallyConstant X M →+ M := .mk' (∑ q, · q) fun _ _ => Finset.sum_add_distrib
variable (X ρ) in
omit [MeasureValuedCocycles.Pf B] [DiscreteTopology X] in
theorem sum_map_equivariant (g m) : sm X M (fn X ρ g m) = ρ g (sm X M m) := (Equiv.sum_comp (toPerm g⁻¹) fun q => ρ g (m q)).trans (map_sum _ _ _).symm
open Classical in
def sg (x : X) : M →+ LocallyConstant X M := .mk' (fun m => ⟨Pi.single x m, .of_discrete _⟩) fun _ _ => LocallyConstant.ext (congrFun (Pi.single_add ..))
theorem sm_apply_sg (x : X) (m : M) : sm X M (sg x m) = m := by simp [sm, sg]
theorem cocyclesAreCoboundariesOn_function_module (h : IsSmoothPrimaryTorsion p ρ) {A : Subgroup B} [Finite A] (a : ∀ A' ≤ A, CocyclesAreCoboundariesOn ρ A') : CocyclesAreCoboundariesOn (fn S ρ) A := fun _ z => exists_coboundary_of_stabilizer_vanishing h (Set.toFinite _).isClosed z fun _ => .inr (a _ inf_le_left)
theorem Aa_kr_of_le_stabilizer (h : IsSmoothPrimaryTorsion p ρ) {A : Subgroup B} [Finite A] (a : ∀ A' ≤ A, CocyclesAreCoboundariesOn ρ A') {x : X} (f : A ≤ stabilizer B x) : CocyclesAreCoboundariesOn (kr _ _ (sum_map_equivariant X ρ)) A := fun d z => by
  obtain ⟨w, e⟩ := cocyclesAreCoboundariesOn_function_module (S := X) h a (d ·) ⟨z.1.comp _, fun g a k b => congrArg Subtype.val (z.2 g a k b)⟩
  refine ⟨⟨w - sg x (sm X M w), by simp [sm_apply_sg]⟩, fun g m => Subtype.ext ((e g m).trans ?_)⟩
  have q : ρ g (sm X M w) = sm X M w := by rw [← sum_map_equivariant, ← sub_eq_zero, ← map_sub, ← e g m]; exact (d g).2
  have : fn X ρ g (sg x (sm X M w)) = sg x (sm X M w) := LocallyConstant.ext fun y => by
    have : g⁻¹ • y = x ↔ y = x := by rw [inv_smul_eq_iff, f m]
    by_cases o : y = x <;> simp [sg, Pi.single_apply, this, o, q, show g⁻¹ • x = x from f (inv_mem m)]
  change _ = fn X ρ g (_ - _) - (_ - _)
  rw [map_sub, this]; abel
variable [Fact p.Prime] {t : Finset B} (pr : ProP p B) (de : Dense (Subgroup.closure (t : Set B) : Set B)) {F : Subgroup B} (o : IsOpen (F : Set B)) (n : F.Normal) (fr : IsFreeProPQuotient p (⊥ : Subgroup F)) (h : IsSmoothPrimaryTorsion p ρ)
include pr de o n fr h
theorem exists_two_coboundary_of_finite_subgroups (a : NoFiniteSubgroupCohomology ρ .univ) {c} (hc : Z2 ρ c) (f : ∀ A : Subgroup B, Finite A → ∃ u, IsCoboundaryOn A ρ c u) : ∃ u, IsCoboundaryOn ⊤ ρ c u := by
  obtain ⟨S, _, _, _, _, _, _, ⟨s₀⟩, fs, H⟩ := productOfTrees_of fz_holds p B t pr de F o n fr
  obtain ⟨z, hz⟩ := lo_two (S := S) (c := fun g k => .const S (c g k)) h ⟨hc.1.comp _, fun g k l => LocallyConstant.ext fun _ => hc.2 g k l⟩ fun s => f _ (fs s)
  obtain ⟨lz, cz⟩ := isCoboundaryOn_top_iff.1 hz
  replace cz : ∀ g k y, c g k = d1 ρ (fun g => ⇑(z g)) g k y := fun g k => DFunLike.congr_fun (cz g k)
  obtain ⟨w, lw, e⟩ := H M ρ h a (fun g => z g) (isLocallyConstant_uncurry lz) fun g k a b => (cz g k a).symm.trans (cz g k b)
  refine ⟨fun g => z g s₀ - d0 ρ w g s₀, isCoboundaryOn_top_iff.2 ⟨(lz.comp (· s₀)).sub ((h.d0 lw).comp_continuous (continuous_id.prodMk continuous_const)), fun g k => ?_⟩⟩
  rw [cz g k s₀, e k s₀ (g⁻¹ • s₀)]
  simp [d1, d0, mul_smul]; abel
theorem exists_Db_top_of_stabilizers (x₀ : X) (hX : ∀ x : X, F ≤ stabilizer B x) (h1 : ∀ A : Subgroup B, Finite A → ∃ s : S, A ≤ stabilizer B s ∧ ∀ y ≠ s, ∃ x : X, A ⊓ stabilizer B y ≤ stabilizer B x) (h2 : ∀ (A : Subgroup B) (x : X), Finite A → A ≤ stabilizer B x → CocyclesAreCoboundariesOn ρ A)
    {c₀} (h₀ : Z2 ρ c₀) (hs : ∀ s : S, ∃ u, IsCoboundaryOn (stabilizer B s) ρ c₀ u) : ∃ u, IsCoboundaryOn ⊤ ρ c₀ u := by
  obtain ⟨s₀, -⟩ := h1 ⊥ inferInstance
  obtain ⟨z, hz⟩ := lo_two (S := S) (c := fun g k => .const S (c₀ g k)) h ⟨h₀.1.comp _, fun g k l => LocallyConstant.ext fun _ => h₀.2 g k l⟩ hs
  obtain ⟨lz, cz⟩ := isCoboundaryOn_top_iff.1 hz
  have fi : ∀ {A A' : Subgroup B}, Finite A → A' ≤ A → Finite A' := fun _ l => .of_injective _ (inclusion_injective l)
  obtain ⟨d, hd, ed⟩ := localToGlobal_input_of_productOfTrees (productOfTrees_of fz_holds) p B t pr de F o n fr _ _ (dq S (fn X ρ)) (dq S ρ) (dm (sm X M)) ((cs S M).mkQ ∘ z) h.fn.dq
    ((cs S M).mkQ_surjective.forall.2 fun f => ⟨(cs S _).mkQ (f.map (sg x₀)), congrArg (cs S M).mkQ (LocallyConstant.ext fun y => sm_apply_sg ..)⟩)
    (fun g => (cs S _).mkQ_surjective.forall.2 fun f => congrArg (cs S M).mkQ (LocallyConstant.ext fun y => sum_map_equivariant X ρ g _))
    (Ac_dq_dm h.fn _ (sum_map_equivariant X ρ) fun A f => (h1 A f).imp fun _ => And.imp_right fun q y m => (q y m).elim fun x l => have := fi f (inf_le_left (b := stabilizer B y)); Aa_kr_of_le_stabilizer h (fun A' k => h2 A' x (fi this k) (k.trans l)) l)
    (fun A x f a _ => (Ac_dq_dm (τ := ρ) h 0 (by simp) (fun A f => (h1 A f).imp fun _ => And.imp_right fun q y m d z => (q y m).elim fun x l => (h2 _ x (fi f inf_le_left) l (d ·) ⟨z.1.comp _, fun g a k b => congrArg Subtype.val (z.2 g a k b)⟩).elim fun m o => ⟨⟨m, rfl⟩, fun g a => Subtype.ext (o g a)⟩)
      A x f a fun a _ => (cs S M).mkQ_surjective.forall.2 (fun _ => rfl) (x a)).imp fun _ o => ⟨trivial, o.2⟩)
    (z1_top.2 ⟨lz.comp _, fun g k => (mkQ_eq_iff_exists_add_const.2 ⟨c₀ g k, fun y => eq_add_of_sub_eq' (DFunLike.congr_fun (cz g k) y).symm⟩).symm⟩)
  obtain ⟨ld, cd⟩ := z1_top.1 hd
  obtain ⟨c, hc, ec⟩ := exists_obstruction_twoCocycle (ρ := fn X ρ) (h.fn.fn (S := S)) (LocallyConstant.constₗ ℤ).toAddMonoidHom (fun _ _ q => DFunLike.congr_fun q s₀) (fun _ _ => rfl) (ld.comp (nu s₀ ·)) fun g k =>
    (Submodule.Quotient.eq (cs S _)).1 (show (cs S _).mkQ (nu s₀ (d g)) + dq S (fn X ρ) g ((cs S _).mkQ (nu s₀ (d k))) = (cs S _).mkQ (nu s₀ (d (g * k))) by simp only [(nu_mk s₀ _).1, cd])
  replace ec : ∀ g k y, c g k = nu s₀ (d g) y + fn X ρ g (nu s₀ (d k) (g⁻¹ • y)) - nu s₀ (d (g * k)) y := fun g k => DFunLike.congr_fun (ec g k)
  obtain ⟨v, hv⟩ := lo_two h hc fun q => by
    have oq := isOpen_mono (hX q) o
    have := profinite_of_isClosed₃ (isClosed_of_isOpen _ oq)
    obtain ⟨t', dt⟩ := fg_sub de oq
    have fx : ∀ g : stabilizer B q, g.1⁻¹ • q = q := fun g => (inv_mem g.2 : g.1⁻¹ ∈ stabilizer B q)
    have fm : ∀ A : Subgroup (stabilizer B q), Finite A → Finite (A.map (Subgroup.subtype _)) := fun A _ => .of_equiv _ (A.equivMapOfInjective _ (subtype_injective _)).toEquiv
    refine (exists_two_coboundary_of_finite_subgroups (pro_sub pr _) dt (o.preimage continuous_subtype_val) (n.subgroupOf _) ((freeQuotient_bot_iff_subgroupOf (hX q)).1 fr) (h.comp _ continuous_subtype_val) (fun A x f z _ => ?_) (c := fun a b => c a b q) ⟨(hc.1.comp (· q)).comp_continuous (continuous_subtype_val.prodMap continuous_subtype_val), fun g k l => ?_⟩ fun A f => ?_).elim fun _ => exists_isCoboundaryOn_of_subtype (c := (c · · q))
    · have := fm A f
      obtain ⟨m, e⟩ := h2 _ q this (map_subtype_le A) (Subtype.val.extend x 0) ⟨.of_discrete _, by
        rintro _ ⟨g, a, rfl⟩ _ ⟨k, b, rfl⟩
        have := z.2 g a k b
        simp only [← Subtype.val_injective.extend_apply x 0] at this; exact this⟩
      exact ⟨m, trivial, fun g a => (Subtype.val_injective.extend_apply x 0 g).symm.trans (e _ ⟨g, a, rfl⟩)⟩
    · have := DFunLike.congr_fun (hc.2 g k l) q
      rwa [LocallyConstant.add_apply, fn_apply, fx] at this
    obtain ⟨s, hs, -⟩ := h1 _ (fm A f)
    refine ⟨fun g => nu s₀ (d g) s q, .of_discrete _, fun g a k b => ?_⟩
    have := DFunLike.congr_fun (ec g k s) q
    rwa [LocallyConstant.sub_apply, LocallyConstant.add_apply, fn_apply, fx, show g.1⁻¹ • s = s from hs ⟨_, inv_mem a, rfl⟩] at this
  obtain ⟨lv, cv⟩ := isCoboundaryOn_top_iff.1 hv
  choose r hr using fun g => mkQ_eq_iff_exists_add_const.1 (show (cs S M).mkQ (z g) = dm (sm X M) ((cs S _).mkQ (nu s₀ (d g))) by rw [(nu_mk s₀ _).1]; exact (congrFun ed g).symm)
  replace hr : ∀ g y, z g y = sm X M (nu s₀ (d g) y) + r g := hr
  refine ⟨fun g => z g s₀ + sm X M (v g), isCoboundaryOn_top_iff.2 ⟨(lz.comp (· s₀)).add (lv.comp _), fun g k => ?_⟩⟩
  have a := congrArg (sm X M) ((cv g k).symm.trans (ec g k s₀))
  have b : c₀ g k = z g s₀ + ρ g (z k (g⁻¹ • s₀)) - z (g * k) s₀ := DFunLike.congr_fun (cz g k) s₀
  simp only [hr, map_add, map_sub, sum_map_equivariant, (nu_mk s₀ _).2, map_zero] at a b ⊢
  linear_combination (norm := abel) b - a
end ProPGrothendieck.SO.A
