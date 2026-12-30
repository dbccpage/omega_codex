import Gln.ArtinConjecture.AllFields.SphereSpectrum.PoincareDuality.Cells
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.Products
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Function
open scoped Classical TensorProduct
open ArtinSoluble.Z.K hiding ExactAt cob
namespace ArtinAllFields.SphereSpectrum.PoincareDuality₃
open Ch
variable {p : ℕ} [Fact p.Prime] [StableData p] [Stable p] {I V B : Type} [SmallCategory I]
  {A C : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, Mean p (A i)] [∀ i, Module (ZMod p) (A i)] [∀ i, AddCommGroup (C i)] [∀ i, Mean p (C i)] [∀ i, Module (ZMod p) (C i)]
  {L : OrientedSphereDiagram p I} {n : ℕ}

theorem exists_inverse {X Y : Cx p I} {a : Lift X} {b : Lift Y} {f} (s : Sph (𝟭 I) a b 0 f) (bij : ∀ i, Bijective (f i)) :
    ∃ g, Sph (𝟭 I) b a 0 g ∧ ∀ i x, g i (f i x) = x := by
  choose g l r using fun i => bijective_iff_has_inverse.1 (bij i)
  have m := s.isMap
  refine ⟨g, s.cancel_source (n := 0) (fun i => m.quasiIso_of_bijective₂ (bij i))
    ⟨⟨fun i x y => (bij i).1 ?_, fun i n y k => ?_, fun {i j} φ y => (bij j).1 ?_⟩, fun i y => (bij i).1 ?_⟩ ((sph_id a).congr fun i x => (l i x).symm), l⟩
  · simp [m.add, r _ _]
  · have := (m.isHom i).deg.map_part (X.isDG i) (Y.isDG i) n (g i y)
    simp only [IsNat.lm_apply, r _ _, add_zero, (Y.isDG i).part_self k] at this
    rw [← this.trans ((Y.isDG i).part_self k), l, add_zero]; exact (X.isDG i).part_mem ..
  · simp [m.nat, r _ _]
  · simp [← m.comm, r _ _]

structure IsSph {T : Act I V} {K : List V → Prop} (b : IsSub T fun _ => K) (L : OrientedSphereDiagram p I) (n : ℕ) (κ : List V → ZMod p) : Prop where
  sph : (cells (.const p I (ZMod p)) (isSub_const T True) b).Spherical (.const p I (ZMod p)) L n fun _ s a => a * κ s

theorem IsSph.pull {J W : Type} [SmallCategory J] {T : Act I V} {K} {b : IsSub T fun _ => K} {κ} (h : IsSph b L n κ) (S : Act J W) (w : J ⥤ I) (π : W → V)
    (act : ∀ {i j} (φ : i ⟶ j) x, π (S.act φ x) = T.act (w.map φ) (π x)) :
    ∃ b : IsSub S fun _ s => K (s.map π), IsSph b (OrientedSphereDiagram.comap w L) n fun s => κ (s.map π) := by
  have b' : IsSub S fun _ s => K (s.map π) :=
    ⟨fun j _ _ l => b.anti (w.obj j) (List.map_subset π l), fun φ s k => by simpa [comp_def, act] using b.act (w.map φ) _ k⟩
  exact ⟨b', ⟨h.sph.pull (E := cells (.const p J (ZMod p)) (isSub_const S True) b') (w := w)
    (.strict (fun _ a => a) act (by simp) (by simp) (fun _ _ _ => rfl) (fun _ _ => rfl) fun _ => .id)⟩⟩

theorem IsSph.smul {T : Act I V} {K ok} {b : IsSub T fun _ => K} {κ} (h : IsSph b L n κ) (U : MeanDiagram p C) (o : IsSub T ok) :
    (cells U o b).Spherical U L n fun _ s a => κ s • a := by
  have pr : (cells U (isSub_const T True) b).IsProd (cells (.const p I (ZMod p)) (isSub_const T True) b) (.bar T U) id id fun i => .lsmul _ _ := by
    refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun φ => ZMod.map_smul (U.map φ), fun _ => .smul, fun i s _ => ?_⟩
    simp only [cells_sub, cells_null, Fam.bar_sub, when, if_true, List.map_id]
    exact .top (TensorProduct.lid (ZMod p) (C i)).bijective (by by_cases e : K s <;> simp [e])
  obtain ⟨c, s, e⟩ := pr.exists_cup (U := U) h.sph (.of_mean (Fam.bar_isCocycle T U) fun _ _ _ _ => rfl) (fun i => .lsmul _ _)
    (fun φ => ZMod.map_smul (U.map φ)) fun _ => .smul
  rw [mul_one] at s
  have k : (cells U o b).Hom (cells U (isSub_const T True) b) (𝟭 I) id fun _ _ a => a :=
    .strict _ (fun _ _ => rfl) (by simp) (by simp) (fun _ _ _ => rfl) (fun _ _ => rfl) fun _ => .id
  refine (s.pull' k).congr fun i s l a _ => ?_
  simpa [List.take_of_length_le l.le] using e i s l 1 (by simp) a trivial

section
variable {T : Act I V} {S : Act I B} {K : List (V × B) → Prop} (b : IsSub (T.prod S) fun _ => K) (U : MeanDiagram p C) (bij : ∀ {i j} (φ : i ⟶ j), Bijective (S.act φ))
include b bij

omit [StableData p] [Stable p] in
theorem exists_wedge : ∃ G : Fam p V fun i => B → C i, G.toAct = T ∧ (∀ {i j} (φ : i ⟶ j) g t, G.map φ g (S.act φ t) = U.map φ (g t)) ∧
    (∀ i s g, g ∈ G.sub i s ↔ {t | ¬ K (s.map (·, t)) ∧ g t ≠ 0}.Finite) ∧ ∀ i s g, g ∈ G.null i s ↔ ∀ t, ¬ K (s.map (·, t)) → g t = 0 := by
  obtain ⟨m, e⟩ : ∃ m : ∀ {i j} (_ : i ⟶ j), (B → C i) →+ B → C j, ∀ {i j} (φ : i ⟶ j) g t, m φ g (S.act φ t) = U.map φ (g t) :=
    ⟨fun φ => .mk' (fun g t => U.map φ (g ((Equiv.ofBijective _ (bij φ)).symm t))) fun _ _ => by ext; simp, by simp⟩
  have ext {i j} (φ : i ⟶ j) {g g' : B → C j} (h : ∀ t, g (S.act φ t) = g' (S.act φ t)) : g = g' := funext ((bij φ).2.forall.2 h)
  have act {i j} (φ : i ⟶ j) (s : List V) (t) (k : K (s.map (·, t))) : K ((s.map (T.act φ)).map (·, S.act φ t)) := by simpa [comp_def] using b.act φ _ k
  refine ⟨{
    toAct := T, map := m
    map_id i g := ext (𝟙 i) fun t => by rw [e, U.map_id, S.act_id]
    map_comp φ ψ g := ext (φ ≫ ψ) fun t => by rw [e, S.act_comp, e, e, U.map_comp]
    isMean φ v := ext φ fun t => by simp [e, U.isMean φ _]
    sub i s := ⟨⟨⟨{g | {t | ¬ K (s.map (·, t)) ∧ g t ≠ 0}.Finite}, fun a b => (Set.Finite.union a b).subset fun t => by simp; grind⟩, by simp⟩, by simp⟩
    null i s := .pi {t | ¬ K (s.map (·, t))} fun _ => ⊥
    sub_anti i _ _ _ l g h := Set.Finite.subset h fun t => .imp_left (mt (b.anti i (List.map_subset _ l)))
    null_anti i _ _ _ l g h t k := h t (mt (b.anti i (List.map_subset _ l)) k)
    sub_act φ s _ g h := (Set.Finite.image (S.act φ) h).subset <| (bij φ).2.forall.2 fun t k => ⟨t, ⟨mt (act φ s t) k.1, fun z => k.2 (by simp [e, z])⟩, rfl⟩
    null_act φ s _ g _ h := (bij φ).2.forall.2 fun t k => (e φ g t).trans (by rw [show g t = 0 from h t (mt (act φ s t) k), map_zero])
    pair i s _ := .vanish ⟨fun v h => Set.Finite.subset (h 0) fun t => .imp_right (mt fun z => (mean_apply v t).trans (mean_eq_zero 0 z))⟩
      {t | ¬ K (s.map (·, t))} fun _ _ => .rfl }, rfl, e, fun _ _ _ => .rfl, fun _ _ _ => .rfl⟩
end

theorem IsSph.collapse {F : Fam p V A} {S : Act I B} {K κ} {b : IsSub (F.toAct.prod S) fun _ => K} (h : IsSph b L n κ) (U : MeanDiagram p C)
    (bij : ∀ {i j} (φ : i ⟶ j), Bijective (S.act φ)) (f : ∀ i, A i → B → C i)
    (fin : ∀ i s, ∀ a ∈ F.sub i s, {t | ¬ K (s.map (·, t)) ∧ f i a t ≠ 0}.Finite)
    (null : ∀ i s, ∀ a ∈ F.null i s, a = 0 ∨ ∀ t, K (s.map (·, t)))
    (add : ∀ i s, ∀ a ∈ F.sub i s, ∀ a' ∈ F.sub i s, ∀ t, f i (a + a') t = f i a t + f i a' t)
    (nat : ∀ {i j} (φ : i ⟶ j) s, s ≠ [] → ∀ a ∈ F.sub i s, ∀ t, f j (F.map φ a) (S.act φ t) = U.map φ (f i a t))
    (me : ∀ i s, s ≠ [] → ∀ v : Fin p → A i, (∀ k, v k ∈ F.sub i s) → ∀ t, f i (mean v) t = mean fun k => f i (v k) t) :
    F.Spherical U L n fun i s a => ∑ᶠ t, κ (s.map (·, t)) • f i a t := by
  obtain ⟨G, ga, gm, gs, gn⟩ := exists_wedge b U bij
  suffices G.Spherical U L n fun i s g => ∑ᶠ t, κ (s.map (·, t)) • g t by
    refine (this.pull' (E := F) (π := id) (f := fun i _ => f i) ⟨by simp [ga], fun i s _ => by simpa [gs] using fin i s, fun i s _ a m z => (gn ..).2 fun t k => ?_,
      fun i s _ a m a' m' => ?_, by simp, fun φ s n a m => ?_, fun i s n v m => ?_⟩).congr (by simp)
    · obtain rfl | z := null i s a z
      exacts [by simpa using add i s _ m _ m t, (k (by simpa using z t)).elim]
    · simp [gn, add i s a m a' m']
    · exact (gn ..).2 ((bij φ).2.forall.2 (by simp [gm, nat φ s n a m]))
    · simp [gn, me i s n v m]
  have o : IsSub (F.toAct.prod S) fun _ s => ∃ t, ∀ x ∈ s, x.2 = t :=
    ⟨fun _ _ _ l => .imp fun _ h x m => h x (l m), fun φ s ⟨t, h⟩ => ⟨S.act φ t, List.forall_mem_map.2 fun x m => congrArg _ (h x m)⟩⟩
  obtain ⟨e, e0, e1⟩ : ∃ e : ∀ i, List (V × B) → C i →+ B → C i, (∀ i s, IsMean p (e i s)) ∧
      ∀ {s t}, s ≠ [] → (∀ x ∈ s, x.2 = t) → ∀ i a, e i s a = Pi.single t a := by
    refine ⟨fun i s => s.head?.elim 0 fun x => .single (fun _ => C i) x.2, ?_, ?_⟩
    · rintro i (_ | ⟨x, s⟩) v <;> ext t
      · simp
      · by_cases z : t = x.2 <;> simp [z]
    · rintro (_ | ⟨x, s⟩) t n h i a
      exacts [(n rfl).elim, by simp [h x]]
  have lab {s : List (V × B)} {t} (h : ∀ x ∈ s, x.2 = t) : (s.map Prod.fst).map (·, t) = s :=
    (List.map_map ..).trans ((List.map_congr_left (g := id) fun x m => by simp [← h x m]).trans s.map_id)
  have k : (cells U o b).Hom G (𝟭 I) Prod.fst fun i s => e i s := by
    refine ⟨by simp [ga], fun i s n a m => ?_, fun i s n a m z => ?_, by simp, fun i r s n l a m => ?_, fun φ s n a m => ?_, by simp [e0 _ _ _]⟩ <;>
      (obtain rfl | ⟨t, m⟩ := (mem_when.1 m).symm; · simp [-Functor.id_obj])
    · rw [gs, e1 n m]; exact (Set.finite_singleton t).subset fun _ h => Pi.support_single_subset h.2
    · rw [gn, e1 n m]; intro t' k
      obtain rfl | ne := eq_or_ne t' t
      exacts [by simpa using (mem_when.1 z).resolve_left (by rwa [lab m] at k), by simp [ne]]
    · simp [e1 n fun x h => m x (l h), e1 (by rintro rfl; simp_all) m]
    · rw [gn, e1 n m, e1 (t := S.act φ t) (by simpa) (List.forall_mem_map.2 fun x h => congrArg (S.act φ) (m x h)), (bij φ).2.forall]
      intro t' _; by_cases z : t' = t <;> simp [gm, z, (bij φ).1.eq_iff]
  have mem (i) (s : List V) (t a) : a ∈ (cells U o b).sub i (s.map (·, t)) := mem_when.2 (.inl ⟨t, List.forall_mem_map.2 fun _ _ => rfl⟩)
  have supp (i) (s : List V) (g : B → C i) : (support fun t => (cells U o b).of i (s.map (·, t)) (g t)) ⊆ {t | ¬ K (s.map (·, t)) ∧ g t ≠ 0} :=
    fun t n => not_or.1 fun z => n (Fam.of_null (mem_when.2 z))
  have fs {i s g} (m : g ∈ G.sub i s) := ((gs ..).1 m).subset (supp i s g)
  have sec {i s g} (n : s ≠ []) (m : g ∈ G.sub i s) : k.ch i (∑ᶠ t, (cells U o b).of i (s.map (·, t)) (g t)) = G.of i s g := by
    obtain ⟨R, hR⟩ := ((gs ..).1 m).exists_finset
    have sm (t) : Pi.single t (g t) ∈ G.sub i s := (gs ..).2 ((Set.finite_singleton t).subset fun _ h => Pi.support_single_subset h.2)
    have := map_sum (AddMonoidHom.mk' (fun a : G.sub i s => G.of i s a) fun a b => Fam.of_add a.2 b.2) (fun t => ⟨_, sm t⟩) R
    rw [finsum_eq_sum_of_support_subset (s := R) _ fun t h => (hR t).2 (supp i s g h), map_sum]
    refine (Finset.sum_congr rfl fun t _ => ?_).trans (this.symm.trans (Fam.of_eq (Subtype.prop _) m ((gn ..).2 fun t l => ?_)))
    · rw [k.chainMap_of₂ (mem ..), e1 (t := t) (by simpa) (List.forall_mem_map.2 fun _ _ => rfl)]; simp [comp_def]
    · by_cases z : g t = 0 <;> simp [hR, l, z]
  obtain ⟨v, sv, hv⟩ := exists_inverse k.sph fun i => by
    have co : G.IsCo i fun s g => ∑ᶠ t, (cells U o b).of i (s.map (·, t)) (g t) :=
      ⟨by simp, fun s _ a m a' m' => (finsum_congr fun t => Fam.of_add (mem ..) (mem ..)).trans (finsum_add_distrib (fs m) (fs m')),
        fun s _ a _ z => finsum_eq_zero_of_forall_eq_zero fun t => by_contra fun n => (supp i s a n).2 ((gn ..).1 z t (supp i s a n).1)⟩
    refine ⟨LeftInverse.injective (g := (G.sys i).desc fun s g => ∑ᶠ t, (cells U o b).of i (s.map (·, t)) (g t))
      (Fam.ext (fun x => (G.sys i).desc _ (k.ch i x)) id (by simp [-Functor.id_obj]) (by simp) fun s n a m => ?_),
      fun z => Fam.ind (P := fun z => ∃ a, k.ch i a = z) ⟨0, map_zero _⟩ (fun s n a m => ⟨_, sec n m⟩) (fun _ _ ⟨a, e⟩ ⟨b, f⟩ => ⟨a + b, by rw [map_add, e, f]⟩) z⟩
    rw [k.chainMap_of₂ m]; refine (co.desc_of (k.sub i s n a m)).trans ?_
    obtain ⟨t, m⟩ | rfl := mem_when.1 m
    · rw [e1 n m, finsum_eq_single _ t (by simp +contextual), lab m]; simp
    · simp
  have s := h.smul U o
  refine .of_sph (g := fun i z => (cells U o b).ev n (fun _ s a => κ s • a) i (v i z)) (s.sph.pre sv) fun i r l g m => ?_
  rw [← sec (List.ne_nil_of_length_eq_add_one l) m, hv, map_finsum _ (fs m)]
  exact finsum_congr fun t => s.ev_eq (by simpa) (mem ..)

end ArtinAllFields.SphereSpectrum.PoincareDuality₃
