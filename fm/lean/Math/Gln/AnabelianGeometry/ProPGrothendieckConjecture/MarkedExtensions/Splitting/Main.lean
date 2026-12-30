import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.Splitting.OpenComplement

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension
section
variable {G N : Type} [Group G] [CommGroup N] (a : G →* MulAut N)
theorem spl_b (V : Subgroup N) (h : ∀ d x, x ∈ V → a d x ∈ V) : ∃ b : G →* MulAut (N ⧸ V), ∀ d x, QuotientGroup.mk' V (a d x) = b d (QuotientGroup.mk' V x) := by
  have h1 (d) : V.map (a d).toMonoidHom = V := le_antisymm (by rintro _ ⟨x, hx, rfl⟩; exact h d x hx) fun x hx => ⟨a d⁻¹ x, h _ x hx, by simp⟩
  refine ⟨⟨⟨fun d => QuotientGroup.congr V V (a d) (h1 d), ?_⟩, fun d d' => ?_⟩, fun _ _ => rfl⟩
  · ext x
    induction x using QuotientGroup.induction_on
    change ((a 1 _ : N) : N ⧸ V) = _
    rw [map_one]; rfl
  · ext x
    induction x using QuotientGroup.induction_on
    change ((a (d * d') _ : N) : N ⧸ V) = _
    rw [map_mul]; rfl
def equivariantEndSubgroup [TopologicalSpace N] [IsTopologicalGroup N] (D : Subgroup G) : Subgroup (N →* N) where
  carrier := EquivariantEndomorphisms a D
  one_mem' := ⟨continuous_const, fun _ _ _ => by simp⟩
  mul_mem' := fun h h' => ⟨h.1.mul h'.1, fun d hd x => by simp [h.2 d hd, h'.2 d hd]⟩
  inv_mem' := fun h => ⟨h.1.inv, fun d hd x => by simp [h.2 d hd]⟩
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {F : Type} [Group F] [TopologicalSpace F] [Pf F] (S : CuspidalExtension.ProPSurfaceGroup p g n F)
  [TopologicalSpace G] [Pf G] [TopologicalSpace N] [Pf N] {T D : Subgroup G} [T.Normal] [D.Normal] [Pf T] (j : N →ₜ* T) (t : T →ₜ* F) (Y : Finset G)
omit [D.Normal] in
theorem spl_mem {A : Type} [CommGroup A] (b : G →* MulAut A) (q : N →* A) (hqs : Function.Surjective q) (hqo : IsOpen (q.ker : Set N)) (hq : ∀ d x, q (a d x) = b d (q x))
    (V : OpenNormalSubgroup G) (hV : ∀ x ∈ V, b x = 1)
    (hi : Function.Injective j) (hj : ∀ d x, j (a d x) = MulAut.conjNormal d (j x)) (hP : IsProPGroup₃ p T) (hT : T ≤ D) (hk : ∀ y, t y = 1 ↔ ∃ x, j x = y)
    (hY : (Y : Set G) ⊆ D) (hD : D ≤ (Subgroup.closure Y ⊔ T ⊔ D ⊓ Subgroup.centralizer T).topologicalClosure)
    {x : Fin g ⊕ Fin g ⊕ Fin n → T} (hx : ∀ i, t (x i) = surfaceGeneratorFamily S i) (e : N →* N) (he : e ∈ EquivariantEndomorphisms a D) (hr : ∃ m, q (e m) = 1 ∧ j m = surfaceRelationWord₃ x)
    (hν : ∀ y ∈ Y, ∀ i, ∃ m, q (e m) = 1 ∧ ∃ w ∈ (Subgroup.closure (Set.range x)).topologicalClosure, MulAut.conjNormal y (x i) = j m * w) :
    e ∈ cocycleExtendableSubgroup b q j.toMonoidHom D := by
  have hb (d) (h : ∀ m, MulAut.conjNormal d (j m) = j m) : b d = 1 := by
    ext u
    obtain ⟨m, rfl⟩ := hqs u
    rw [← hq, hi ((hj d m).trans (h m))]; rfl
  have hc (y w : T) : MulAut.conjNormal (y : G) w = y * w * y⁻¹ := Subtype.ext (by simp)
  have hb' (m) : b (j m) = 1 := hb _ fun m' => by rw [hc, ← map_mul, mul_comm, map_mul, mul_inv_cancel_right]
  have hM (d) (hd : d ∈ D) (m) (h : q (e m) = 1) : q (e (a d m)) = 1 := by rw [he.2 d hd, hq, h, map_one]
  obtain ⟨H, ho, h1, h2⟩ := spl_key S j t hP hi hk hx (q.ker.comap e) (hqo.preimage he.1)
    (fun y m h => ⟨a y m, hM _ (hT y.2) m h, by rw [hj, hc]⟩) hr
  have hcl := H.isClosed_of_isOpen ho
  have hg := spl_gen S j t hk hx H hcl h1
  choose μ σ hσ hμ using id hg
  have hz (m s) (hs : s ∈ H) : q (e (μ (j m * s))) = q (e m) := by
    have h3 : j (m⁻¹ * μ (j m * s)) = s * (σ (j m * s))⁻¹ := by
      rw [map_mul, map_inv, eq_mul_inv_iff_mul_eq, mul_assoc, ← hμ, inv_mul_cancel_left]
    have h4 : q (e (m⁻¹ * μ (j m * s))) = 1 := (h2 _).1 (h3 ▸ mul_mem hs (inv_mem (hσ _)))
    rw [map_mul, map_mul, map_inv, map_inv, inv_mul_eq_one] at h4
    exact h4.symm
  have hco : splCo b fun y => q (e (μ y)) := by
    intro y y'
    obtain ⟨m, s, hs, rfl⟩ := hg y
    obtain ⟨m', s', hs', rfl⟩ := hg y'
    have : j m * s * (j m' * s') = j (m * a s m') * (s * s') := by rw [map_mul, hj, hc]; group
    simp only
    rw [this, hz _ _ hs, hz _ _ hs', hz _ _ (mul_mem hs hs'), map_mul, map_mul, he.2 _ (hT s.2), hq, Subgroup.coe_mul, map_mul, hb', one_mul]
  have hev : ∀ᶠ y in nhds 1, q (e (μ y)) = 1 := by
    filter_upwards [ho.mem_nhds H.one_mem] with y hy
    simpa using hz 1 y hy
  have hW (H' : Subgroup T) (h : IsClosed (H' : Set T)) (h' : ∀ i, x i ∈ H') : (Subgroup.closure (Set.range x)).topologicalClosure ≤ H' :=
    Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 (Set.range_subset_iff.2 h')) h
  refine ⟨_, hco, hev, fun m => by simpa using hz m 1 H.one_mem, hD.trans (Subgroup.topologicalClosure_minimal _ ?_ (hco.cl hev V hV))⟩
  refine sup_le (sup_le ((Subgroup.closure_le _).2 fun y hy => ⟨1, fun u => ?_⟩) hco.le) fun d hd => ⟨1, fun u => ?_⟩
  · obtain ⟨m, w, hw, rfl⟩ := spl_gen S j t hk hx _ (Subgroup.isClosed_topologicalClosure _)
      (fun i => Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (k := Set.range x) ⟨i, rfl⟩)) u
    have h3 : MulAut.conjNormal y w ∈ H := hW (H.comap (MulAut.conjNormal y : MulAut T).toMonoidHom) (hcl.preimage (spl_cc y)) (fun i => by
      obtain ⟨m, h, w, hw, e⟩ := hν y hy i
      change MulAut.conjNormal y (x i) ∈ H
      rw [e]; exact mul_mem ((h2 m).2 h) (hW H hcl h1 hw)) hw
    simp only
    rw [map_mul, ← hj, hz _ _ h3, hz _ _ (hW H hcl h1 hw), he.2 _ (hY hy), hq]; simp
  · have h3 (u : T) : MulAut.conjNormal d u = u := Subtype.ext (by
      rw [MulAut.conjNormal_apply, ← hd.2 u u.2, mul_inv_cancel_right])
    rw [h3, hb d fun m => h3 _]; simp
include S in
theorem spl_lev (ψ : G) (hi : Function.Injective j) (hj : ∀ d x, j (a d x) = MulAut.conjNormal d (j x)) (hP : IsProPGroup₃ p T) (hT : T ≤ D) (hs : Function.Surjective t)
    (hk : ∀ y, t y = 1 ↔ ∃ x, j x = y) (hY : (Y : Set G) ⊆ D) (hD : D ≤ (Subgroup.closure Y ⊔ T ⊔ D ⊓ Subgroup.centralizer T).topologicalClosure)
    (hS : IsSpread₂ a D ψ) (U : OpenNormalSubgroup G) : ∃ H : Subgroup T, IsClosed (H : Set T) ∧ (∀ m, j m ∈ H → (j m : G) ∈ U) ∧ (∀ y, ∃ s ∈ H, t s = y) ∧
      ∀ d ∈ D, ∃ m, ∀ s ∈ H, MulAut.conjNormal d (j m * s * (j m)⁻¹) ∈ H := by
  let V : OpenSubgroup N := U.toOpenSubgroup.comap (T.subtype.comp j.toMonoidHom) (continuous_subtype_val.comp j.continuous)
  have hV (m) : m ∈ V.toSubgroup ↔ (j m : G) ∈ U.toSubgroup := Iff.rfl
  obtain ⟨b, hq⟩ := spl_b a V.toSubgroup fun d m h => by
    rw [hV, hj, MulAut.conjNormal_apply]; exact U.isNormal'.conj_mem _ h _
  set q := QuotientGroup.mk' V.toSubgroup
  have hqs : Function.Surjective q := QuotientGroup.mk'_surjective _
  have hq1 (m) : q m = 1 ↔ m ∈ V.toSubgroup := QuotientGroup.eq_one_iff _
  have hU (d) (hd : d ∈ U) : b d = 1 := by
    ext u
    obtain ⟨m, rfl⟩ := hqs u
    rw [← hq, MulAut.one_apply, ← mul_inv_eq_one, ← map_inv, ← map_mul, hq1, hV, map_mul, map_inv, hj]
    have := mul_mem (show d ∈ U.toSubgroup from hd) (U.isNormal'.conj_mem _ (inv_mem hd) (j m))
    simpa [mul_assoc] using this
  have hac (d) : Continuous (a d) := (j.continuous.isClosedEmbedding hi).isEmbedding.continuous_iff.2 (((spl_cc d).comp j.continuous).congr fun m => (hj d m).symm)
  choose x hx using fun i => hs (surfaceGeneratorFamily S i)
  obtain ⟨r, hr⟩ := (hk (surfaceRelationWord₃ x)).1 (by
    have := map_surfaceRelationWord t.toMonoidHom x
    rw [show (fun i => t.toMonoidHom (x i)) = surfaceGeneratorFamily S from funext hx, surfaceRelationWord_generators_eq_one] at this
    exact this)
  choose ν hν using fun k : Y × (Fin g ⊕ Fin g ⊕ Fin n) => spl_gen S j t hk hx _ (Subgroup.isClosed_topologicalClosure _)
      (fun i => Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (k := Set.range x) ⟨i, rfl⟩)) (MulAut.conjNormal k.1.1 (x k.2))
  have : Finite (N ⧸ V.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ V.isOpen
  let φ : (N →* N) →* (Option (Y × (Fin g ⊕ Fin g ⊕ Fin n)) → N ⧸ V.toSubgroup) := MonoidHom.pi fun k => q.comp (MonoidHom.eval (k.elim r ν))
  have hle : φ.ker ⊓ equivariantEndSubgroup a D ≤ cocycleExtendableSubgroup b q j.toMonoidHom D ⊓ equivariantEndSubgroup a D := fun e he => ⟨spl_mem a S j t Y b q hqs (by rw [QuotientGroup.ker_mk']; exact V.isOpen) hq U hU hi hj hP hT hk hY hD hx e he.2
    ⟨r, congrFun he.1 none, hr⟩ fun y hy i => ⟨_, congrFun he.1 (some (⟨y, hy⟩, i)), hν (⟨y, hy⟩, i)⟩, he.2⟩
  obtain ⟨⟨z, h1, h2, h3, h4⟩, -⟩ := hS V (cocycleExtendableSubgroup b q j.toMonoidHom D ⊓ equivariantEndSubgroup a D) (equivariantEndSubgroup a D) rfl inf_le_right
    (fun e he h => hle ⟨funext fun k => (hq1 _).2 (h ⟨_, rfl⟩), he⟩)
    (fun h => by
      have h' := Subgroup.relIndex_eq_zero_of_le_left hle h
      rw [Subgroup.inf_relIndex_right] at h'
      exact Subgroup.FiniteIndex.index_ne_zero h')
    fun e he => ⟨conj_mem_cocycleExtendableSubgroup b q _ D a hq hj ψ e he.1, (hac _).comp (he.2.1.comp (hac _)), fun d hd m => by
      have := he.2.2 _ (Subgroup.Normal.conj_mem' inferInstance d hd ψ) (a ψ⁻¹ m)
      change a ψ (e (a ψ⁻¹ (a d m))) = a d (a ψ (e (a ψ⁻¹ m)))
      rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel_right, map_mul, MulAut.mul_apply] at this
      rw [this]; simp⟩
  replace h3 : ∀ m, z (j m) = q m := h3
  have hb' (m) : b (j m) = 1 := by
    ext u
    obtain ⟨m', rfl⟩ := hqs u
    have : j (a (j m) m') = j m' := by
      rw [hj, show MulAut.conjNormal (j m : G) (j m') = j m * j m' * (j m)⁻¹ from Subtype.ext (by simp), ← map_mul, mul_comm, map_mul, mul_inv_cancel_right]
    rw [← hq, hi this]; rfl
  refine ⟨h1.ker, h1.ker.isClosed_of_isOpen (h1.ker.isOpen_of_mem_nhds h2), fun m h => (hq1 m).1 ((h3 m).symm.trans h), fun y => ?_, fun d hd => ?_⟩
  · obtain ⟨u, rfl⟩ := hs y
    obtain ⟨m, hm⟩ := hqs (z u)⁻¹
    refine ⟨j m * u, ?_, by rw [map_mul, (hk _).2 ⟨m, rfl⟩, one_mul]⟩
    change z _ = 1
    rw [h1, h3, hm, hb']; simp
  · obtain ⟨c, hc⟩ := h4 hd
    obtain ⟨m, hm⟩ := hqs c⁻¹
    refine ⟨m, fun s h => ?_⟩
    replace h : z s = 1 := h
    change z _ = 1
    rw [hc, ← map_inv, h1, h1, h3, h3, h, map_inv q, hm]
    simp only [Subgroup.coe_mul, map_mul b, hb']
    simp [mul_comm]
end
theorem spl_holds : SectionWithFixedClass := by
  intro p _ g n F _ _ _ S G N _ _ _ _ _ _ a ι T D t Y ψ hi ha hN hT hD hc hTD hι hs hk hY hG hS
  have : CompactSpace T := isCompact_iff_compactSpace.1 hc.isCompact
  have : Pf T := {}
  let j : N →ₜ* T := ⟨ι.toMonoidHom.codRestrict T hι, ι.continuous.subtype_mk hι⟩
  have hj (d x) : j (a d x) = MulAut.conjNormal d (j x) := Subtype.ext (ha d x)
  have hi' : Function.Injective j := fun x y h => hi (congrArg Subtype.val h)
  have hk' (y) : t y = 1 ↔ ∃ x, j x = y := (hk y).trans (exists_congr fun x => ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩)
  have hP := proP_of_extension_of_proP j t S.pro hN hs hk'
  have hm (U : OpenNormalSubgroup T) (K : Subgroup T) (y : T) : y ∈ K ⊔ U.toSubgroup ↔ QuotientGroup.mk' U.toSubgroup y ∈ K.map (QuotientGroup.mk' U.toSubgroup) := by
    rw [← Subgroup.mem_comap, Subgroup.comap_map_eq, QuotientGroup.ker_mk']
  let C (U : OpenNormalSubgroup T) : Set ((Fin g ⊕ Fin g ⊕ Fin n → T) × (D → N)) := {w | (∀ i, t (w.1 i) = surfaceGeneratorFamily S i) ∧ surfaceRelationWord₃ w.1 ∈ U.toSubgroup ∧
    ∀ (d : D) i, MulAut.conjNormal (d : G) (j (w.2 d) * w.1 i * (j (w.2 d))⁻¹) ∈ Subgroup.closure (Set.range w.1) ⊔ U.toSubgroup}
  have hmo (U V : OpenNormalSubgroup T) (h : U.toSubgroup ≤ V.toSubgroup) : C U ⊆ C V := fun w hw =>
    ⟨hw.1, h hw.2.1, fun d i => sup_le_sup_left h _ (hw.2.2 d i)⟩
  have hcl (U) : IsClosed (C U) := by
    let π := QuotientGroup.mk' U.toSubgroup
    have : DiscreteTopology (T ⧸ U.toSubgroup) := QuotientGroup.discreteTopology U.isOpen
    have hπ : Continuous π := QuotientGroup.continuous_mk
    have h0 : Continuous fun (w : (Fin g ⊕ Fin g ⊕ Fin n → T) × (D → N)) i => π (w.1 i) := by fun_prop
    simp only [C, Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const).inter (IsClosed.inter ?_ (isClosed_iInter fun d => isClosed_iInter fun i => ?_))
    · convert (isClosed_discrete {u | surfaceRelationWord₃ u = 1}).preimage h0 using 1
      ext w
      exact (QuotientGroup.eq_one_iff _).symm.trans (by rw [Set.mem_preimage, Set.mem_ofPred_eq, ← map_surfaceRelationWord]; rfl)
    · have h1 : Continuous fun w : (Fin g ⊕ Fin g ⊕ Fin n → T) × (D → N) => π (MulAut.conjNormal (d : G) (j (w.2 d) * w.1 i * (j (w.2 d))⁻¹)) :=
        hπ.comp ((spl_cc _).comp (by fun_prop))
      convert (isClosed_discrete {u | u.2 ∈ Subgroup.closure (Set.range u.1)}).preimage (h0.prodMk h1) using 1
      ext w
      rw [Set.mem_ofPred_eq, hm, MonoidHom.map_closure, ← Set.range_comp]; rfl
  have hne (U) : (C U).Nonempty := by
    obtain ⟨O, hO, h1⟩ := (mem_nhds_subtype _ _ _).1 (U.isOpen.mem_nhds U.toSubgroup.one_mem)
    obtain ⟨V, hV⟩ := exists_openNormalSubgroup_coset_subset_nhds hO
    obtain ⟨H, h2, h3, h4, h5⟩ := spl_lev a S j t Y ψ hi' hj hP hTD hs hk' hY hG hS V
    have h6 (m) (h : j m ∈ H) : j m ∈ U.toSubgroup := h1 (hV _ (by
      rw [Subgroup.coe_one, map_one]; exact ((QuotientGroup.eq_one_iff _).2 (h3 m h)).symm))
    choose x hx hx' using fun i => h4 (surfaceGeneratorFamily S i)
    choose μ hμ using fun d : D => h5 d d.2
    refine ⟨(x, μ), hx', ?_, fun d i => ?_⟩
    · obtain ⟨r, hr⟩ := (hk' (surfaceRelationWord₃ x)).1 (by
        have := map_surfaceRelationWord t.toMonoidHom x
        rw [show (fun i => t.toMonoidHom (x i)) = surfaceGeneratorFamily S from funext hx', surfaceRelationWord_generators_eq_one] at this
        exact this)
      have h7 : surfaceRelationWord₃ x ∈ H := (map_surfaceRelationWord H.subtype fun i => ⟨x i, hx i⟩) ▸ (surfaceRelationWord₃ fun i => (⟨x i, hx i⟩ : H)).2
      rw [← hr] at h7 ⊢
      exact h6 r h7
    · have h7 := hμ d _ (hx i)
      obtain ⟨m, s, h8, e⟩ := spl_gen S j t hk' hx' (H ⊓ (Subgroup.closure (Set.range x) ⊔ U.toSubgroup))
        (h2.inter (Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono le_sup_right U.isOpen)))
        (fun i => ⟨hx i, Subgroup.mem_sup_left (Subgroup.subset_closure ⟨i, rfl⟩)⟩) (MulAut.conjNormal (d : G) (j (μ d) * x i * (j (μ d))⁻¹))
      simp only
      rw [e] at h7 ⊢
      exact mul_mem (Subgroup.mem_sup_right (h6 m ((H.mul_mem_cancel_right h8.1).1 h7))) h8.2
  have : Nonempty (OpenNormalSubgroup T) := ⟨⟨⊤, inferInstanceAs (⊤ : Subgroup T).Normal⟩⟩
  obtain ⟨⟨x, μ⟩, hw⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C
    (fun U V => ⟨U ⊓ V, hmo _ _ inf_le_left, hmo _ _ inf_le_right⟩) hne (fun U => (hcl U).isCompact) hcl
  rw [Set.mem_iInter] at hw
  have h1 : surfaceRelationWord₃ x = 1 := eq_of_forall_openNormal_quotient_eq fun U => by rw [map_one]; exact (QuotientGroup.eq_one_iff _).2 (hw U).2.1
  obtain ⟨s, s1, s2, s3⟩ := (surfaceUniversalProperty_holds p g n F S T hP _ _ _ h1).exists
  have h2 (i) : s (surfaceGeneratorFamily S i) = x i := by
    rcases i with i | i | i
    exacts [s1 i, s2 i, s3 i]
  have h3 : IsClosed (s.toMonoidHom.range : Set T) := (isCompact_range s.continuous).isClosed
  refine ⟨s, mem_of_isClosed_of_surfaceGeneratorFamily_mem S ((t.comp s).toMonoidHom.eqLocus (MonoidHom.id F)) (isClosed_eq (t.comp s).continuous continuous_id) fun i => ?_, fun d hd => ?_⟩
  · change t (s _) = surfaceGeneratorFamily S i
    rw [h2]; exact (hw (Classical.arbitrary _)).1 i
  · let m := μ ⟨d, hd⟩
    refine ⟨a d m, fun q => ?_⟩
    obtain ⟨q', e⟩ := mem_of_isClosed_of_surfaceGeneratorFamily_mem S (s.toMonoidHom.range.comap ((MulAut.conjNormal (d * ι m) : MulAut T).toMonoidHom.comp s.toMonoidHom))
      (h3.preimage ((spl_cc _).comp s.continuous)) (fun i => by
        change MulAut.conjNormal (d * ι m) (s _) ∈ s.toMonoidHom.range
        have e : MulAut.conjNormal (d * ι m) (x i) = MulAut.conjNormal d (j m * x i * (j m)⁻¹) := Subtype.ext (by
          change d * ι m * x i * (d * ι m)⁻¹ = d * (ι m * x i * (ι m)⁻¹) * d⁻¹
          group)
        rw [h2, e]
        by_contra hn
        obtain ⟨U, hU⟩ := exists_openNormalSubgroup_coset_subset_nhds (h3.isOpen_compl.mem_nhds hn)
        obtain ⟨u, hu, e⟩ := (hm U _ _).1 ((hw U).2.2 ⟨d, hd⟩ i)
        exact hU u e.symm ((Subgroup.closure_le s.toMonoidHom.range).2 (Set.range_subset_iff.2 fun i => ⟨_, h2 i⟩) hu)) q
    refine ⟨q', ?_⟩
    rw [ha, inv_mul_cancel_right]
    exact (congrArg Subtype.val e).symm
end ProPGrothendieck.MarkedExtensions₂
