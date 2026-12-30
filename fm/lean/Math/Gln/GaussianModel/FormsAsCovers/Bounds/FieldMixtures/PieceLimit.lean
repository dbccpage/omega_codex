import Gln.GaussianModel.FormsAsCovers.Bounds.FieldMixtures.Eigenvalues
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Gluing.SelfGluing
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Main
import Gln.GaussianModel.Ramanujan.LengthCategory.Ultraproduct

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Bound.Field

open CategoryTheory Limits GaussianFoundations.Laurent Hall Filter Topology
open GaussianFoundations (Site)
open RamanujanBound (len rank SemiLength Length BddFamily NullSerreQuotient)
open QuaternionForms (NRing)

universe u v

variable {𝔄 ι : Type} [NRing 𝔄] {C : Type u} [Category.{v} C] [Abelian C] [SemiLength C] {X Y : C} {S T Q : Set Site}

def keeps (q : X ⟶ Y) : Subring (End X) where
  carrier := {w | ∃ w', w.asHom ≫ q = q ≫ w'}
  zero_mem' := ⟨0, zero_comp.trans comp_zero.symm⟩
  one_mem' := ⟨𝟙 _, (Category.id_comp _).trans (Category.comp_id _).symm⟩
  neg_mem' := fun ⟨a, h⟩ => ⟨-a, by rw [Preadditive.comp_neg, ← h]; exact Preadditive.neg_comp ..⟩
  add_mem' := fun ⟨a, h⟩ ⟨b, k⟩ => ⟨a + b, by rw [Preadditive.comp_add, ← h, ← k]; exact Preadditive.add_comp ..⟩
  mul_mem' {x y} := fun ⟨a, h⟩ ⟨b, k⟩ => ⟨b ≫ a, by rw [← reassoc_of% k, ← h]; exact Category.assoc ..⟩

theorem exists_restriction (q : X ⟶ Y) : ∃ (Z : C) (π : X ⟶ Z) (f : keeps q →+* End Z), Epi π ∧ (∀ {T} (k : T ⟶ X), rank (k ≫ π) = rank (k ≫ q)) ∧
    (∀ w, π ≫ (f w).asHom = w.1.asHom ≫ π) ∧ ∀ w, size (f w) = rank (w.1.asHom ≫ q) := by
  obtain ⟨f, h⟩ : ∃ f : keeps q → (Abelian.coimage q ⟶ Abelian.coimage q), ∀ w, Abelian.coimage.π q ≫ f w = w.1.asHom ≫ Abelian.coimage.π q :=
    ⟨fun w => cokernel.desc _ (w.1.asHom ≫ Abelian.coimage.π q) <| by
      obtain ⟨a, e⟩ := w.2
      rw [← cancel_mono (Abelian.factorThruCoimage q)]; simp [e], fun _ => cokernel.π_desc ..⟩
  have r {T} (k : T ⟶ X) : rank (k ≫ Abelian.coimage.π q) = rank (k ≫ q) := by
    rw [← RamanujanBound.rank_comp_mono _ (Abelian.factorThruCoimage q), Category.assoc, Abelian.coimage.fac]
  refine ⟨_, Abelian.coimage.π q, .mk' ⟨⟨f, ?_⟩, fun x y => ?_⟩ fun x y => ?_, inferInstance, r, h, fun w => ?_⟩
  · exact (cancel_epi (Abelian.coimage.π q)).1 ((h 1).trans ((Category.id_comp _).trans (Category.comp_id _).symm))
  · change f _ = f y ≫ f x
    rw [← cancel_epi (Abelian.coimage.π q), h, reassoc_of% h, h]; exact Category.assoc ..
  · change f _ = f x + f y
    rw [← cancel_epi (Abelian.coimage.π q), Preadditive.comp_add, h, h, h]; exact Preadditive.add_comp ..
  · change rank (f w) = _; rw [← r, ← h, RamanujanBound.rank_epi_comp]

theorem exists_ultraproduct {I B : Type} [Ring B] (𝒰 : Ultrafilter I) {C : I → Type u} [∀ i, Category.{v} (C i)] [∀ i, Abelian (C i)] [∀ i, SemiLength (C i)]
    (Z : ∀ i, C i) (A : I → Subring B) (f : ∀ i, A i →+* End (Z i)) (mem : ∀ b, ∀ᶠ i in 𝒰, b ∈ A i) (r : B → I → ℝ)
    (hr : ∀ i (b : A i), r b i = size (f i b) / len (Z i)) :
    ∃ (D : Type) (_ : SmallCategory D) (_ : Abelian D) (_ : Length D) (Y : D) (β : B →+* End Y), ∀ b, Tendsto (r b) 𝒰 (𝓝 (size (β b))) := by
  classical
  obtain ⟨L, one, hr⟩ : ∃ L : ∀ i, SemiLength (C i), (∀ i, (L i).len (Z i) ≤ 1) ∧ ∀ i (b : A i), r b i = @rank _ _ _ (L i) _ _ (f i b).asHom :=
    ⟨fun i => Glue.rescale (C i) (len (Z i))⁻¹ (by simp), fun i => inv_mul_le_one, fun i b => (hr i b).trans (div_eq_inv_mul ..)⟩
  let Y : BddFamily 𝒰 C := ⟨Z, RamanujanBound.isBdd_of_le one⟩
  obtain ⟨F, hF⟩ : ∃ F : B → (Y ⟶ Y), ∀ i (b : A i), (F b).hom i = f i b :=
    ⟨fun b => BddFamily.homMk fun i => if h : b ∈ A i then f i ⟨b, h⟩ else 0, fun i b => dite_eq_left b.2⟩
  have eq {a b : Y ⟶ Y} (h : ∀ᶠ i in 𝒰, a.hom i = b.hom i) : (NullSerreQuotient.Q _).map a = (NullSerreQuotient.Q _).map b :=
    RamanujanBound.Ultra.map_eq_iff.2 (tendsto_const_nhds.congr' (h.mono fun i e => by simp [e]))
  let β : B →+* End ((NullSerreQuotient.Q _).obj Y) := .mk' ⟨⟨fun b => (NullSerreQuotient.Q _).map (F b),
    (eq (.of_forall fun i => (hF i 1).trans (f i).map_one)).trans ((NullSerreQuotient.Q _).map_id Y)⟩,
    fun a b => (eq (((mem a).and (mem b)).mono fun i m => (hF i (⟨a, m.1⟩ * ⟨b, m.2⟩)).trans (by rw [map_mul, ← hF, ← hF]; rfl))).trans
      ((NullSerreQuotient.Q _).map_comp (F b) (F a))⟩
    fun a b => (eq (((mem a).and (mem b)).mono fun i m => (hF i (⟨a, m.1⟩ + ⟨b, m.2⟩)).trans (by rw [map_add, ← hF, ← hF]; rfl))).trans
      ((NullSerreQuotient.Q _).map_add (f := F a) (g := F b))
  obtain ⟨D, _, _, _, Y', γ, e⟩ := exists_small_action β
  refine ⟨D, _, _, inferInstance, Y', γ, fun b => ?_⟩
  rw [size, e, show rank (β b).asHom = rank (F b) from NullSerreQuotient.rank_map _]
  exact (BddFamily.tendsto_rank _).congr' ((mem b).mono fun i m => (congrArg rank (hF i ⟨b, m⟩)).trans (hr i _).symm)

variable {ρ : 𝔄 →+* End X} {𝒰 : Ultrafilter (𝔄 × 𝔄)} {ω : ι → End X} {w : End X} {g : GaussianFoundations.Laurent.Sym} {x : 𝔄}

theorem mem_wildOn : w ∈ wildOn ρ S ↔ ∀ x, Lies Sᶜ x → Commute (ρ x) w := by simp [wildOn, Subring.mem_centralizer_iff, commute_iff_eq]

theorem wildOn_mono (l : S ⊆ T) : wildOn ρ S ≤ wildOn ρ T := fun _ h => mem_wildOn.2 fun x o => mem_wildOn.1 h x (o.mono (Set.compl_subset_compl.2 l))

theorem wildOn_of_lies (o : Lies S x) : ρ x ∈ wildOn ρ S := mem_wildOn.2 fun _ l => commute_map ρ (l.apart o disjoint_compl_left)

@[simp] theorem mixed_word : mixed ρ ω g (.of (.inl x)) = ρ (g • x) := FreeRing.lift_of ..

@[simp] theorem mixed_wild (i) : mixed ρ ω g (.of (.inr i)) = ω i := FreeRing.lift_of ..

theorem mixed_eq (g) (f) : mixed ρ ω g f = mixed ρ ω 1 (FreeRing.map (Sum.map (g • ·) id) f) := by
  induction f with
  | of b => cases b <;> simp
  | _ => simp [*]

theorem exists_support (c : Q.Countable) (m : ∀ i, ω i ∈ wildOn ρ Q) (f) : ∃ S : Set Site, S.Countable ∧ mixed ρ ω 1 f ∈ wildOn ρ S ∧
    ∀ g h : GaussianFoundations.Laurent.Sym, (∀ s ∈ S, g s = h s) → mixed ρ ω g f = mixed ρ ω h f := by
  induction f with
  | neg_one => exact ⟨Q, c, by simp [-End.one_def], by simp⟩
  | of b =>
    obtain a | i := b
    · obtain ⟨S, s, o⟩ := exists_lies a
      exact ⟨S, s, by simpa using wildOn_of_lies o, fun g h e => by simp [o.congr e]⟩
    · exact ⟨Q, c, by simp [m], by simp⟩
  | add a b p q | mul a b p q =>
    obtain ⟨S, s, p, e⟩ := p; obtain ⟨T, t, q, k⟩ := q
    replace p := wildOn_mono (Set.subset_union_left (t := T)) p; replace q := wildOn_mono (Set.subset_union_right (s := S)) q
    refine ⟨_, s.union t, by simp [-End.mul_def, add_mem p q, mul_mem p q], fun g h n => ?_⟩
    simp [e g h fun _ m => n _ (.inl m), k g h fun _ m => n _ (.inr m)]

theorem eventually_keeps (c : S.Countable) (m : w ∈ wildOn ρ S) : ∀ᶠ p in fresh 𝔄, w ∈ keeps (piece ρ p) := (eventually_off c).mono fun p o => by
  have a : w.asHom ≫ act ρ p.1 = act ρ p.1 ≫ w.asHom := (mem_wildOn.1 m _ (lies_prod.1 o).1).eq
  exact ⟨cokernel.map _ _ w.asHom w.asHom (mem_wildOn.1 m _ (lies_prod.1 o).2).eq.symm, by simp [piece, reassoc_of% a]⟩

theorem share_zero : share ρ 𝒰 0 = 0 := tendsto_nhds_unique (tendsto_mean ..) <| tendsto_const_nhds.congr fun p => by
  rw [mean, show (0 : End X).asHom = 0 from rfl]; simp

theorem exists_action (le : ↑𝒰 ≤ fresh 𝔄) (c : Q.Countable) (m : ∀ i, ω i ∈ wildOn ρ Q) :
    ∃ (D : Type) (_ : SmallCategory D) (_ : Abelian D) (_ : Length D) (Z : D) (σ : 𝔄 →+* End Z) (ω' : ι → End Z),
      ∀ g f, size (mixed σ ω' g f) = share ρ 𝒰 (mixed ρ ω g f) := by
  choose Z π r _ _ _ rk using fun p => exists_restriction (piece ρ p)
  obtain ⟨D, _, _, _, Y, β, h⟩ := exists_ultraproduct 𝒰 (C := fun _ => C) Z (fun p => (keeps (piece ρ p)).comap (mixed ρ ω 1))
    (fun p => (r p).comp ((mixed ρ ω 1).restrict _ _ fun _ => id))
    (fun f => let ⟨_, s, k, _⟩ := exists_support c m f; le (eventually_keeps s k)) (fun f p => mean ρ p (mixed ρ ω 1 f)) fun p f => by
      rw [← size_one, ← (r p).map_one, RingHom.comp_apply, rk, rk]; exact congrArg (rank ((mixed ρ ω 1 f).asHom ≫ piece ρ p) / rank ·) (Category.id_comp (piece ρ p)).symm
  replace h (f) := tendsto_nhds_unique (h f) (tendsto_mean ρ 𝒰 _)
  have eq {f f'} (e : mixed ρ ω 1 f = mixed ρ ω 1 f') : β f = β f' := by
    rw [← sub_eq_zero, ← map_sub] at e ⊢
    exact RamanujanBound.rank_eq_zero_iff.1 ((h _).trans (by rw [e, share_zero]))
  let σ : 𝔄 →+* End Y := .mk' ⟨⟨fun a => β (.of (.inl a)), (eq (by simp)).trans β.map_one⟩, fun _ _ => (eq (by simp)).trans (β.map_mul ..)⟩
    fun _ _ => (eq (by simp)).trans (β.map_add ..)
  refine ⟨D, _, _, inferInstance, Y, σ, fun i => β (.of (.inr i)), fun g f => ?_⟩
  rw [mixed_eq, mixed_eq g, ← h]; congr 2
  exact FreeRing.hom_ext (by rintro (a | i) <;> simp; rfl)

namespace IsWild

variable (h : IsWild ρ Q ω)
include h

theorem exactOff (g f) : ∃ S : Set Site, S.Countable ∧ ExactOff ρ S (mixed ρ ω g f) := by
  rw [mixed_eq]; generalize FreeRing.map _ f = f
  obtain ⟨S, s, m, -⟩ := exists_support h.countable h.mem f
  obtain ⟨T, t, e⟩ := h.exact f
  exact ⟨_, s.union t, fun x o => ⟨(mem_wildOn.1 m x (o.mono (by simp))).symm, e x (o.mono (by simp))⟩⟩

theorem share_symm (e : IsEigen ρ 𝒰) (fix : ∀ t ∈ Q, g t = t) (f) : share ρ 𝒰 (mixed ρ ω g f) = share ρ 𝒰 (mixed ρ ω 1 f) := by
  obtain ⟨U, u, -, congr⟩ := exists_support h.countable h.mem f
  obtain ⟨S, s, a⟩ := h.exactOff g f; obtain ⟨T, t, b⟩ := h.exactOff 1 f
  have o : Lies (U ∪ Q) (Subtype.val : ↥(U ∪ Q) → Site) := (lies_iff (u.union h.countable)).2 fun g k => funext fun s => k s s.2
  obtain ⟨A, -, o⟩ := (o.apart (QuaternionForms.lies_one : Lies ∅ (1 : 𝔄)) (by simp)).exists_frame
  obtain ⟨V, v, l⟩ := exists_lies (A, g • A)
  refine e.share_congr ((s.union t).union v) (a.mono (by grind)) (b.mono (by grind)) fun x k => ?_
  have d := prod_apart.1 (l.apart k (disjoint_compl_right.mono_left Set.subset_union_right))
  obtain ⟨g', p, q⟩ := Frame.exists_perm₁ d.1 d.2
  have same (s) (m : s ∈ U ∪ Q) : g' s = g s := congrFun (o.congr (h := g) (Set.forall_mem_range.2 (Frame.smul_eq_iff.1 q))) ⟨s, m⟩
  have := h.symm (g := g') (fun s m => (same s (.inr m)).trans (fix s m)) (.of (.inl x) * f)
  rwa [map_mul, map_mul, mixed_word, mixed_word, p, one_smul, congr g' g fun s m => same s (.inl m)] at this

end IsWild

end FormsAsCovers.Bound.Field
