import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Affine.Cochains
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Affine.SlantProduct
noncomputable section
namespace ArtinAllFields.Kron.AffineCocycles
open Filter Set Topology
open ArtinSoluble.Z.K (cob cob_cons cob_nil cob_add cob_sub cob_mul cob_map cob_congr Witt)
variable {V V' W X X' Y A : Type} [CommRing A] [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y] [T2Space X] [T2Space X'] [T2Space Y]
  (Λ : Lim A) (S : Site V X A) (S' : Site V' X' A) (R : Site W Y A) (f : V → ℕ → SquareVertex × V → V') (D : ℕ → Set X') (π : V → X' → X)

structure Lift : Prop where
  good : Good S
  good' : Good S'
  isOpen i : IsClopen (D i)
  cont u : Continuous (π u)
  proper u i {K} : IsCompact K → IsCompact (D i ∩ π u ⁻¹' K)
  dom u i : D i ∩ π u ⁻¹' S.dom ⊆ S'.dom
  allowed {s u r} : S.allowed s → u ∈ s → Over r s → ∀ i, S'.allowed (r.map (f u i))
  supp {s u r} : S.allowed s → u ∈ s → Over r s → r ≠ [] → ∀ i, ∀ z ∈ D i, z ∈ S'.supp (r.map (f u i)) → π u z ∈ S.supp s ∧ ¬ Face r
  sym : ∀ g ∈ S.sym, ∃ g' ∈ S'.sym, g.2.2 = g'.2.2 ∧ (∀ u i (w : SquareVertex × V), f (g.1 u) i (w.1, g.1 w.2) = g'.1 (f u i w)) ∧
    (∀ i z, g'.2.1 z ∈ D i ↔ z ∈ D i) ∧ ∀ u z, π (g.1 u) (g'.2.1 z) = g.2.1 (π u z)
  base {s u u'} : S.allowed s → u ∈ s → u' ∈ s → ∃ g : ℕ → _, (∀ i, g i ∈ S'.sym ∧ (g i).2.2 = 1 ∧ ∀ w, w.2 ∈ s → (g i).1 (f u i w) = f u' i w) ∧
    ∀ U, IsCompact U → IsOpen U → ∀ᶠ i in atTop, ∀ r, Over r s → r ≠ [] → ∀ z ∈ S'.supp (r.map (f u i)),
      z ∈ D i ∩ π u ⁻¹' U ↔ (g i).2.1 z ∈ D i ∩ π u' ⁻¹' U

def op (c : List V' → Set X' → A) (s : List V) (U : Set X) : A := Λ.val (fun u r i => c (r.map (f u i)) (D i ∩ π u ⁻¹' U)) s

abbrev opR (c : List (V' × W) → Set (X' × Y) → A) : List (V × W) → Set (X × Y) → A :=
  op Λ (fun u i w => (f u.1 i (w.1, w.2.1), w.2.2)) (fun i => Prod.fst ⁻¹' D i) (fun u => Prod.map (π u.1) id) c

def IsCohomologousToCup (o : Bool) (c : List V → Set X → A) (b : List W → Set Y → A) (x : List (V × W) → Set (X × Y) → A) : Prop :=
  ∃ (u : ℤˣ) (h : _), (S.prod R).IsCochain h ∧ ∀ s U U', (S.prod R).allowed s → IsTest S.dom U → IsTest R.dom U' →
    x s (U ×ˢ U') = (u : ℤ) * cup o (fun t => c (t.map Prod.fst) U) (fun t => b (t.map Prod.snd) U') s + cob (h · (U ×ˢ U')) s

variable {S S' R f D π}

theorem isProd_iff {n c b} {x : List V' → Set X' → A} (h : S.IsCocycle n c) (F) (e : X' ≃ X × Y) :
    S.IsProd R n c b x F e.symm ↔ IsCohomologousToCup S R true c b (pull F e x) := by
  have this (U) := fun b => cup_eq (a := fun t : List (V × W) => c (t.map Prod.fst) U) b (n := n) fun s l => congrFun (h.deg _ (by simpa)) U
  simp only [Site.IsProd, IsCohomologousToCup, this, mul_assoc, pull, Equiv.image_symm_eq_preimage]

theorem IsCohomologousToCup.coh {o c b x y} : IsCohomologousToCup S R o c b x → Coh (S.prod R) x y → IsCohomologousToCup S R o c b y := fun ⟨u, h, a, e⟩ ⟨u', h', a', e'⟩ =>
  ⟨u' * u, _, cochain_comb a a' (u' : ℤ) (-(u' : ℤ)), fun s U U' l t t' => by
    have := (e s U U' l t t').symm.trans (e' s _ l ⟨t.compact.prod t'.compact, t.isOpen.prod t'.isOpen, Set.prod_mono t.sub t'.sub⟩)
    have k : ((u' : ℤ) : A) * (u' : ℤ) = 1 := by simp [← Int.cast_mul]
    simp only [cob_add, cob_mul]; push_cast
    linear_combination -((u' : ℤ) : A) * this - y s (U ×ˢ U') * k⟩

theorem mor_swap : Mor (R.prod S) (S.prod R) Prod.swap Prod.swap where
  homeo := (Homeomorph.prodComm X Y).isHomeomorph
  dom _ a := a.symm
  allowed a := by simpa [Site.prod, Function.comp_def] using a.symm
  supp _ _ z a := by simpa [Site.prod, Function.comp_def] using a.symm
  sym := by
    rintro _ (⟨g, a, rfl⟩ | ⟨g, a, rfl⟩)
    exacts [⟨_, .inr ⟨g, a, rfl⟩, rfl, fun _ => rfl, fun _ => rfl⟩, ⟨_, .inl ⟨g, a, rfl⟩, rfl, fun _ => rfl, fun _ => rfl⟩]

theorem IsCohomologousToCup.swap {o c b x} : IsCohomologousToCup S R o c b x → IsCohomologousToCup R S (!o) b c (pull Prod.swap Prod.swap x) := fun ⟨u, h, a, e⟩ =>
  ⟨u, _, mor_swap.cochain a, fun s U U' l t t' => by
    simpa [pull, cup_not, cup_map, cob_map, Function.comp_def] using e _ U' U (mor_swap.allowed l) t' t⟩

theorem Over.map {r : List (SquareVertex × V)} {s} (h : Over r s) (e : V → W) : Over (r.map fun w => (w.1, e w.2)) (s.map e) :=
  List.forall_mem_map.2 fun w a => List.mem_map_of_mem (h w a)

theorem normal_op {c : List V' → Set X' → A} (h : ∀ U, Normal (c · U)) (U) : Normal (op Λ f D π c · U) := Λ.val_normal fun _ _ => (h _).map _

theorem finite_slices {U : Set (X × Y)} (c : IsCompact U) (o : IsOpen U) : (range fun y => (·, y) ⁻¹' U).Finite := by
  have l : IsLocallyConstant fun y => (·, y) ⁻¹' U := (IsLocallyConstant.iff_eventually_eq _).2 fun y => by
    have k (z) : ∀ᶠ w in 𝓝 z, w ∈ U ↔ z ∈ U := by
      by_cases a : z ∈ U
      exacts [(o.eventually_mem a).mono fun _ b => iff_of_true b a, (c.isClosed.isOpen_compl.eventually_mem a).mono fun _ b => iff_of_false b a]
    refine ((c.image continuous_fst).eventually_forall_of_forall_eventually (x₀ := y) (P := fun y' x => (x, y') ∈ U ↔ (x, y) ∈ U) fun x _ => ?_).mono
      fun y' a => Set.ext fun x => ⟨fun b => (a x ⟨_, b, rfl⟩).1 b, fun b => (a x ⟨_, b, rfl⟩).2 b⟩
    filter_upwards [(continuous_swap.tendsto (y, x)).eventually (k _), ((continuous_snd.prodMk (continuous_const (y := y))).tendsto (y, x)).eventually (k _)]
      with _ a b using a.trans b.symm
  have := isCompact_iff_compactSpace.1 (c.image continuous_snd)
  refine ((l.comp_continuous (continuous_subtype_val (p := (· ∈ Prod.snd '' U)))).range_finite.insert ∅).subset (range_subset_iff.2 fun y => ?_)
  exact (eq_empty_or_nonempty _).imp id fun ⟨x, a⟩ => ⟨⟨y, _, a, rfl⟩, rfl⟩

namespace Lift
variable (l : Lift S S' f D π) {c : List V' → Set X' → A} {s : List V} {U : Set X}
include l

theorem test (t : IsTest S.dom U) (u i) : IsTest S'.dom (D i ∩ π u ⁻¹' U) :=
  ⟨l.proper u i t.compact, (l.isOpen i).2.inter (t.isOpen.preimage (l.cont u)), fun _ a => l.dom u i ⟨a.1, t.sub a.2⟩⟩

theorem based (h : S'.IsCochain c) (a : S.allowed s) (t : IsTest S.dom U) : Based (fun u r i => c (r.map (f u i)) (D i ∩ π u ⁻¹' U)) s := by
  intro u hu u' hu' r o
  obtain rfl | n := eq_or_ne r []
  · simp [h.nil]
  obtain ⟨g, hg, e⟩ := l.base a hu hu'
  filter_upwards [e U t.compact t.isOpen] with i e
  obtain ⟨m, one, v⟩ := hg i
  obtain ⟨k, d⟩ := l.good'.sym _ m
  have t' := test_preimage k d (l.test t u' i)
  rw [supp_congr h (l.allowed a hu o i) (l.test t u i) t' (e r o n), ← h.sym _ m _ _ (l.allowed a hu o i) t', one, one_mul, k.surjective.image_preimage, List.map_map]
  exact congrArg (c · _) (List.map_congr_left fun w b => v w (o w b))

theorem cochain (h : S'.IsCochain c) : S.IsCochain (op Λ f D π c) where
  nil := rfl
  dist s a U U' t t' d := by
    simp only [op, ← Lim.val_add, preimage_union, inter_union_distrib_left]
    exact Λ.val_congr fun u hu r o i => h.dist _ (l.allowed a hu o i) _ _ (l.test t u i) (l.test t' u i) ((d.preimage _).mono inf_le_right inf_le_right)
  supp s U a t d := Λ.val_zero fun u hu r o e i => h.supp _ _ (l.allowed a hu o i) (l.test t u i) <| disjoint_left.2 fun z x y =>
    disjoint_left.1 d x.2 (l.supp a hu o (List.ne_nil_of_length_eq_add_one e) i z x.1 y).1
  sym g m s U a t := by
    obtain ⟨g', m', e, v, d, k⟩ := l.sym g m
    simp only [op, Lim.val_map, ← Lim.val_mul]
    refine Λ.val_congr fun u hu r o i => ?_
    rw [← h.sym g' m' _ _ (l.allowed a hu o i) (l.test t u i), e]
    congr 2
    · simp only [List.map_map, Function.comp_def, v]
    have b := (l.good'.sym _ m').1
    refine Set.ext (b.surjective.forall.2 fun z => ?_)
    simp only [b.injective.mem_set_image, mem_inter_iff, mem_preimage, d, k, (l.good.sym _ m).1.injective.mem_set_image]

theorem cob_op (h : S'.IsCochain c) (a : S.allowed s) (t : IsTest S.dom U) :
    cob (op Λ f D π c · U) s = op Λ f D π (fun s U => cob (c · U) s) s U := by
  simp only [op, cob_map]
  refine Λ.cob_val (l.based h a t) fun u hu r o k i => ?_
  obtain rfl | n := eq_or_ne r []
  exacts [congrFun h.nil _, h.supp _ _ (l.allowed a hu o i) (l.test t u i) <| disjoint_left.2 fun z x y => (l.supp a hu o n i z x.1 y).2 k]

theorem closed (h : S'.IsCochain c) (k : Closed S' c) : Closed S (op Λ f D π c) := fun _ _ a t =>
  (l.cob_op Λ h a t).trans (Λ.val_zero fun u hu _ o _ i => k _ _ (l.allowed a hu o i) (l.test t u i))

theorem cocycle {n} (h : S'.IsCocycle (2 + n) c) : S.IsCocycle n (op Λ f D π c) :=
  ⟨l.cochain Λ h.1, fun s e => funext fun _ => Λ.val_zero fun _ _ r _ k _ => congrFun (h.deg _ (by simp; omega)) _, l.closed Λ h.1 h.closed⟩

theorem prod (g : Good R) : Lift (S.prod R) (S'.prod R) (fun u i w => (f u.1 i (w.1, w.2.1), w.2.2)) (fun i => Prod.fst ⁻¹' D i) fun u => Prod.map (π u.1) id := by
  have e (u i) (r : List (SquareVertex × V × W)) : (r.map fun w => (f u i (w.1, w.2.1), w.2.2)).map Prod.fst = (r.map fun w => (w.1, w.2.1)).map (f u i) := by
    simp only [List.map_map]; rfl
  have e' {u i s} {r : List (SquareVertex × V × W)} (o : Over r s) : (r.map fun w => (f u i (w.1, w.2.1), w.2.2)).map Prod.snd ⊆ s.map Prod.snd :=
    List.forall_mem_map.2 (List.forall_mem_map.2 fun w a => List.mem_map_of_mem (f := Prod.snd) (o w a))
  refine ⟨l.good.prod g, l.good'.prod g, fun i => (l.isOpen i).preimage continuous_fst, fun u => (l.cont _).prodMap continuous_id, fun u i K k => ?_,
    fun u i z a => ⟨l.dom u.1 i ⟨a.1, a.2.1⟩, a.2.2⟩, fun a hu o i => ⟨?_, g.allowed a.2 (e' o)⟩, fun a hu o n i z d k => ?_, ?_, fun a hu hu' => ?_⟩
  · exact ((l.proper u.1 i (k.image continuous_fst)).prod (k.image continuous_snd)).of_isClosed_subset
      (((l.isOpen i).1.preimage continuous_fst).inter (k.isClosed.preimage ((l.cont _).prodMap continuous_id))) fun z a => ⟨⟨a.1, _, a.2, rfl⟩, _, a.2, rfl⟩
  · rw [e]; exact l.allowed a.1 (List.mem_map_of_mem hu) (o.map _) i
  · have := l.supp a.1 (List.mem_map_of_mem hu) (o.map _) (by simpa) i z.1 d (by rw [← e]; exact k.1)
    exact ⟨⟨this.1, g.supp a.2 (e' o) (by simpa) k.2⟩, by simpa only [Face, List.forall_mem_map] using this.2⟩
  · rintro _ (⟨γ, m, rfl⟩ | ⟨γ, m, rfl⟩)
    · obtain ⟨γ', m', e, v, d, k⟩ := l.sym γ m
      exact ⟨_, .inl ⟨γ', m', rfl⟩, e, fun u i w => Prod.ext (v u.1 i (w.1, w.2.1)) rfl, fun i z => d i z.1, fun u z => Prod.ext (k _ _) rfl⟩
    · exact ⟨_, .inr ⟨γ, m, rfl⟩, rfl, fun _ _ _ => rfl, fun _ _ => .rfl, fun _ _ => rfl⟩
  · obtain ⟨γ, m, k⟩ := l.base a.1 (List.mem_map_of_mem hu) (List.mem_map_of_mem hu')
    refine ⟨_, fun i => ⟨.inl ⟨_, (m i).1, rfl⟩, (m i).2.1, fun w b => Prod.ext ((m i).2.2 _ (List.mem_map_of_mem b)) rfl⟩, fun U c o => ?_⟩
    filter_upwards [(eventually_all_finite (finite_slices c o)).2 fun T ⟨y, b⟩ => k T
      (b ▸ (c.image continuous_fst).of_isClosed_subset (c.isClosed.preimage (by fun_prop)) fun x a => ⟨_, a, rfl⟩) (b ▸ o.preimage (by fun_prop))]
      with i k r o n z b using k _ ⟨z.2, rfl⟩ _ (o.map _) (by simpa) z.1 (by rw [← e]; exact b.1)

theorem pr (g : Good R) (h : S'.IsCochain c) {o b x} (k : IsCohomologousToCup S' R o c b x) (n : ∀ U, Normal (b · U)) :
    IsCohomologousToCup S R o (op Λ f D π c) b (opR Λ f D π x) := by
  obtain ⟨ε, y, hy, e⟩ := k
  refine ⟨ε, _, (l.prod g).cochain Λ hy, fun s U U' a t t' => ?_⟩
  rw [(l.prod g).cob_op Λ hy a ⟨t.compact.prod t'.compact, t.isOpen.prod t'.isOpen, Set.prod_mono t.sub t'.sub⟩]
  simp only [op, Lim.val_map]
  rw [Λ.cup_val (x := fun (u : V × W) r i => c ((r.map fun w => (w.1, w.2.1)).map (f u.1 i)) (D i ∩ π u.1 ⁻¹' U))
    (fun u hu u' hu' r o => l.based h a.1 t _ (List.mem_map_of_mem hu) _ (List.mem_map_of_mem hu') _ (o.map Prod.fst)) o ((n U').map _),
    ← Lim.val_mul, ← Lim.val_add]
  refine Λ.val_congr fun u hu r v i => ?_
  rw [show Prod.fst ⁻¹' D i ∩ Prod.map (π u.1) id ⁻¹' U ×ˢ U' = (D i ∩ π u.1 ⁻¹' U) ×ˢ U' from Set.ext fun _ => and_assoc.symm,
    e _ _ _ ((l.prod g).allowed a hu v i) (l.test t _ i) t', cup_map]
  simp only [List.map_map]; rfl

end Lift
end ArtinAllFields.Kron.AffineCocycles
