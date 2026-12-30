import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.ApproximateInclusion
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Line.RationalFunctions

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.True

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Set

variable {k F₀ Ω L F K R ι I : Type} [OpField k] [OpField F₀] [OpField Ω] [OpField L] [OpField F] [OpField K] [OpField R] [Consts k F₀] [Consts L F] [Consts Ω F]
  [Countable I] {s t : Set F}

def Swaps (s : Set F) : Prop := ∀ (g : 𝔖) (T : Set Site) (x : ℕ → F), T.Countable → (∀ i ∈ T, g i = i) → ∃ θ ∈ s, IsUnit θ ∧ Lies Tᶜ θ ∧ ∀ n, θ * x n = g • x n * θ

theorem Swaps.mono (h : Swaps s) (l : s ⊆ t) : Swaps t := fun g T x c f => (h g T x c f).imp fun _ => .imp_left (l ·)

variable (L F) in
theorem swaps_range [Serves L F] : Swaps (range (emb L F)) := fun g T x c f => let ⟨θ, u, l, e⟩ := Serves.out (K := L) g T x c f; ⟨_, ⟨θ, rfl⟩, u.map _, by simpa, e⟩

theorem Swaps.serves [Consts k K] (c : K →ₒ F) (h : Swaps (range (c <| emb k K ·))) : Serves k K := ⟨fun g T x n f => by
  obtain ⟨_, ⟨θ, rfl⟩, u, l, e⟩ := h g T (c <| x ·) n f
  exact ⟨θ, by simpa [isUnit_iff_rank] using u, by simpa using l, fun n => c.injective (show c (emb k K θ * _) = c (_ * emb k K θ) by simpa using e n)⟩⟩

theorem copy_mem_field (h : ∀ g : 𝔖, ∀ a ∈ s, g • a ∈ s) (g : 𝔖) {a} (m : a ∈ field s) : g • a ∈ field s :=
  field_le ((isSub_field s).comap (MulSemiringAction.toRingHom 𝔖 F g)) (fun a i => subset_field s (h g a i)) m

theorem exists_subfield (i : K →ₒ F) (h : Swaps (range i)) (le : range i ⊆ field s) (copy : ∀ g : 𝔖, ∀ a ∈ s, g • a ∈ s) :
    ∃ (R : Type) (_ : OpField R) (c : R →ₒ F), range c = field s := by
  obtain ⟨R, _, c, const, mem, top⟩ := ConstSubfield.exists_generated i (s := s) fun a _ g =>
    let ⟨_, ⟨θ, e⟩, u, _, k⟩ := h g ∅ (fun _ => a) countable_empty nofun; ⟨θ, by simpa [← e, isUnit_iff_rank] using u, e ▸ k 0⟩
  have sub := (isSub_field s).comap c.toRingHom
  refine ⟨R, _, c, subset_antisymm (range_subset_iff.2 fun a => ?_) (field_le (isSub_range c.toRingHom) mem)⟩
  refine ConstSubfield.adjoin_induction (P := (· ∈ (field s).comap c.toRingHom)) (fun a m g => subset_field s (by simpa using copy g _ m)) (fun a m => le (const.le ⟨a, m, rfl⟩))
    (fun _ _ => add_mem) (fun _ _ => mul_mem) ?_ sub.1 (top.ge ConstSubfield.mem_top)
  rintro _ ⟨u, rfl⟩; rw [Ring.inverse_unit]; exact sub.2

theorem exists_opHom (φ : F →+* R) (top : field s = ⊤) (h : ∀ g : 𝔖, ∀ a ∈ s, φ (g • a) = g • φ a) : ∃ ψ : F →ₒ R, ⇑ψ = φ :=
  ⟨⟨φ, fun g _ => field_le (isSub_eq (φ.comp (MulSemiringAction.toRingHom 𝔖 F g)) ((MulSemiringAction.toRingHom 𝔖 R g).comp φ)) (h g) (top.ge trivial), norm_hom φ⟩, rfl⟩

variable (F) in
theorem exists_flatten {J : Type} [Countable J] (U : Ultrafilter I) (V : Ultrafilter J) : ∃ (W : Ultrafilter (I × J)) (φ : UltraPower (UltraPower F V) U →ₒ UltraPower F W),
    ∀ a : I → J → F, φ (.mk U fun i => .mk V (a i)) = .mk W a.uncurry := by
  let m : (I × J → F) →+* UltraPower (UltraPower F V) U := (UltraPower.mk U).comp (RingHom.pi fun i => (UltraPower.mk V).comp (RingHom.pi fun j => Pi.evalRingHom _ (i, j)))
  have onto : Function.Surjective m := (UltraPower.mk_surjective U).forall.2 fun a => by
    choose b e using fun i => UltraPower.mk_surjective V (a i)
    exact ⟨b.uncurry, congrArg (UltraPower.mk U) (funext e)⟩
  obtain ⟨φ, e⟩ : ∃ φ : _ →+* _, ∀ a, φ (m a) = UltraPower.mk (U.bind fun i => V.map (i, ·)) a := ⟨m.liftOfSurjective onto ⟨UltraPower.mk _, fun a (e : m a = 0) =>
    (UltraPower.mk_eq_zero _).2 (NormedAddGroup.tendsto_nhds_zero.2 fun ε q => show ∀ᶠ i in U, ∀ᶠ j in V, ‖a (i, j)‖ < ε from
      (NormedAddGroup.tendsto_nhds_zero.1 ((UltraPower.mk_eq_zero U).1 e) ε q).mono fun i => ((UltraPower.tendsto_rank V _).eventually_lt_const ·))⟩,
    fun _ => RingHom.liftOfRightInverse_comp_apply ..⟩
  exact ⟨_, ⟨φ, fun g => onto.forall.2 fun a => by rw [e, UltraPower.smul_mk, ← e]; exact congrArg φ ((UltraPower.smul_mk ..).trans
    (congrArg (UltraPower.mk U) (funext fun _ => UltraPower.smul_mk ..))), norm_hom φ⟩, fun a => e a.uncurry⟩

theorem exists_shadow_lim (j : K →ₒ F) {U : Ultrafilter I} {s : Set (UltraPower K U)} (c : s.Countable) (t : F) :
    ∃ b, ‖b‖ = ‖t‖ ∧ ∀ x ∈ s, ‖x * .diag U b‖ ≤ ‖UltraPower.map U j x * .diag U t‖ := by
  have := c.to_subtype
  choose a e using fun x : s => UltraPower.mk_surjective U x.1
  obtain ⟨T, -, n, l⟩ := (lies_pi.2 fun x => lies_pi.2 (Nominal.lies <| a x ·)).exists_countable
  refine (Powers.exists_shadow j t n).imp fun b => .imp_right fun h => Subtype.forall'.2 fun x => ?_
  simp only [← e, UltraPower.map_mk, ← UltraPower.mk_const, ← map_mul]
  exact le_of_tendsto_of_tendsto' (UltraPower.tendsto_rank ..) (UltraPower.tendsto_rank ..) fun i => h _ ((l.apply x).apply i)

variable (k) in
def IsApart (a : F₀ →ₒ F) (s : Set F) : Prop := ∀ {z : F₀} {ω r : ℝ}, 0 < ω → (∀ b : k, ω * (‖b‖ - r) ≤ ‖z * emb k F₀ b‖) → ∀ t ∈ s, ω * (‖t‖ - r) ≤ ‖a z * t‖

variable (k) in
def HasValues (f : F₀ →ₒ F) (s : Set F) : Prop := ∃ (U : Ultrafilter ℕ) (K : Type) (_ : OpField K) (j : K →ₒ F) (p : F₀ →ₒ UltraPower K U), range j ⊆ s ∧
  (∀ a, UltraPower.map U j (p (emb k F₀ a)) = .diag U (f (emb k F₀ a))) ∧ IsApart k p (range (UltraPower.diag U))

variable (k F₀ L F ι) in
structure Product where
  f : ι → F₀ →ₒ F
  E : Type
  [group : AddCommGroup E]
  [module : Module ℚ E]
  [countable : Countable E]
  z : E → F
  scalar (g : 𝔖) (φ) : g • z φ = z φ
  legs (i a) : f i (emb k F₀ a) ∈ range (emb L F)
  swaps (i) : Swaps (range (f i <| emb k F₀ ·))
  top : field (range (emb L F) ∪ range z ∪ ⋃ i, range (f i)) = ⊤
  apart (i) : IsApart k (f i) (field (range (emb L F) ∪ range z ∪ ⋃ j ≠ i, range (f j)))
  rat : ℚ →+* F
  Δ : F →ₒ UltraPower F late
  Δ_base (a) : Δ (emb L F a) = .diag late (emb L F a)
  Δ_factor (i s) : Δ (f i s) = .diag late (f i s)
  Δ_scalar (φ) : Δ (z φ) = .mk late fun ω => rat (Line.chi ω φ)

namespace Product

attribute [instance] group module countable

variable (T : Product k F₀ L F ι)

def rest (i : ι) : Set F := range (emb L F) ∪ range T.z ∪ ⋃ j ≠ i, range (T.f j)

theorem base_mem (i a) : emb L F a ∈ T.rest i := .inl (.inl ⟨a, rfl⟩)
theorem scalar_mem (i φ) : T.z φ ∈ T.rest i := .inl (.inr ⟨φ, rfl⟩)
theorem factor_mem {i j} (h : j ≠ i) (s) : T.f j s ∈ T.rest i := .inr (mem_biUnion h ⟨s, rfl⟩)

theorem copy_mem (i) (g : 𝔖) : ∀ a ∈ T.rest i, g • a ∈ T.rest i := by
  rintro _ ((⟨a, rfl⟩ | ⟨a, rfl⟩) | m)
  · exact map_smul (emb L F) g a ▸ T.base_mem ..
  · exact (T.scalar g a).symm ▸ T.scalar_mem ..
  obtain ⟨j, h, s, rfl⟩ := mem_iUnion₂.1 m
  exact map_smul (T.f j) g s ▸ T.factor_mem h _

theorem top_rest (i) : field (range (T.f i) ∪ T.rest i) = ⊤ := top_unique <| T.top ▸ field_mono (union_subset (fun _ m => .inr (.inl m))
  (iUnion_subset fun j => range_subset_iff.2 fun s => (eq_or_ne j i).imp (fun e : j = i => e ▸ mem_range_self s) (T.factor_mem · s)))

theorem exists_rest (i) : ∃ (K : Type) (_ : OpField K) (_ : Consts k K) (c : K →ₒ F), Serves k K ∧ IsPair k (T.f i).toRingHom c.toRingHom ∧
    field (range (T.f i) ∪ range c) = ⊤ ∧ range c = field (T.rest i) := by
  have le (a) : T.f i (emb k F₀ a) ∈ field (T.rest i) := subset_field _ (.inl (.inl (T.legs i a)))
  obtain ⟨K, _, c, e⟩ := exists_subfield ((T.f i).comp (emb k F₀)) (T.swaps i) (range_subset_iff.2 le) (T.copy_mem i)
  obtain ⟨j, h⟩ := exists_lift c ((T.f i).comp (emb k F₀)) fun a => e.ge (le a)
  let _ : Consts k K := ⟨j⟩
  exact ⟨K, _, _, c, ((T.swaps i).mono (range_subset_iff.2 fun a => mem_range.2 ⟨a, h a⟩)).serves c,
    ⟨fun a => (h a).symm, free_hom c, fun p h t => c.rank_map t ▸ T.apart i p h _ (e.le ⟨t, rfl⟩)⟩,
    top_unique (T.top_rest i ▸ field_mono (union_subset_union_right _ (e ▸ subset_field _))), e⟩

variable (am : IsAmenable k F₀)
include am

theorem exists_hom (i) (a : F₀ →ₒ R) (y : F →ₒ R) (const : ∀ x, a (emb k F₀ x) = y (T.f i (emb k F₀ x))) (h : IsApart k a (y '' field (T.rest i))) :
    ∃ φ : F →ₒ R, (∀ s, φ (T.f i s) = a s) ∧ ∀ t ∈ T.rest i, φ t = y t := by
  obtain ⟨K, _, _, c, _, pair, top, e⟩ := T.exists_rest i
  obtain ⟨φ, one, two⟩ := pair.exists_hom (a' := a.toRingHom) (c' := (y.comp c).toRingHom) am
    ⟨fun x => (const x).trans (congrArg y (pair.const x)), free_hom _, fun p l t => (y.comp c).rank_map t ▸ h p l _ ⟨_, e.le ⟨t, rfl⟩, rfl⟩⟩ top
  replace one (s) : φ (T.f i s) = a s := one s
  replace two (t) (m : t ∈ T.rest i) : φ t = y t := let ⟨u, k⟩ := e.ge (subset_field _ m); k ▸ two u
  refine (exists_opHom φ (T.top_rest i) ?_).imp fun _ e => by rw [e]; exact ⟨one, two⟩
  rintro g t (⟨s, rfl⟩ | m)
  exacts [by rw [← map_smul, one, one, map_smul], by rw [two t m, two _ (T.copy_mem i g t m), map_smul]]

theorem exists_extension (i) {U : Ultrafilter I} {J : Site ↪ Site} (e : F₀ →+* UltraPower F₀ U) (const : ∀ x, e (emb k F₀ x) = .diag U (move J (emb k F₀ x))) :
    ∃ Θ : F →+* UltraPower F U, (∀ s, Θ (T.f i s) = .map U (T.f i) (e s)) ∧ ∀ t ∈ field (T.rest i), Θ t = .diag U (move J t) := by
  obtain ⟨K, _, _, c, _, pair, top, eq⟩ := T.exists_rest i
  exact (pair.exists_extension am top e const).imp fun _ => .imp_right fun h t m => let ⟨u, k⟩ := eq.ge m; by rw [← k, h, hom_move]

variable [Fintype ι] (le : range (emb Ω F) ⊆ range (emb L F)) (rat : ∀ q, T.rat q ∈ range (emb Ω F)) (values : ∀ i, HasValues k (T.f i) (range (emb Ω F)))
include le rat values

theorem exists_point : ∃ (I : Type) (_ : Countable I) (U : Ultrafilter I) (Ψ : F →ₒ UltraPower F U), (∀ a, Ψ (emb L F a) = .diag U (emb L F a)) ∧
    ∀ s ∈ range T.z ∪ ⋃ i, range (T.f i), Ψ s ∈ range (UltraPower.map U (emb Ω F)) := by
  classical
  suffices ∀ l : Finset ι, ∃ (I : Type) (_ : Countable I) (U : Ultrafilter I) (Ψ : F →ₒ UltraPower F U), (∀ a ∈ range (emb L F) ∪ ⋃ i ∉ l, range (T.f i), Ψ a = .diag U a) ∧
      ∀ s ∈ range T.z ∪ ⋃ i ∈ l, range (T.f i), ∃ w : I → Ω, Ψ s = .mk U (emb Ω F <| w ·) by
    obtain ⟨I, _, U, Ψ, a, b⟩ := this .univ
    exact ⟨I, _, U, Ψ, fun _ => a _ (.inl ⟨_, rfl⟩), fun s m => let ⟨w, e⟩ := b s (by simpa using m); ⟨.mk U w, by simp [e]⟩⟩
  refine Finset.induction ?_ fun i l new ⟨I, _, U, Ψ, fix, val⟩ => ?_
  · choose w e using rat
    refine ⟨ℕ, _, late, T.Δ, ?_, by simpa [T.Δ_scalar] using fun φ => ⟨(w <| Line.chi · φ), by simp [e]⟩⟩
    rintro _ (⟨a, rfl⟩ | ⟨_, ⟨i, rfl⟩, _, ⟨_, rfl⟩, s, rfl⟩); exacts [T.Δ_base a, T.Δ_factor i s]
  obtain ⟨V, K, _, j, p, sub, const, apart⟩ := values i
  obtain ⟨Θ, one, two⟩ := T.exists_hom am i ((UltraPower.map V j).comp p) (UltraPower.diag V) const fun {z _ _} q h => forall_mem_image.2 fun t _ =>
    let ⟨b, e, l⟩ := exists_shadow_lim j (countable_singleton (p z)) t; by simpa [e] using (apart q h _ ⟨b, rfl⟩).trans (l _ rfl)
  obtain ⟨W, φ, e⟩ := exists_flatten F V U
  refine ⟨_, _, W, φ.comp ((UltraPower.map V Ψ).comp Θ), fun a m => ?_, fun s m => ?_⟩
  · rw [OpHom.comp_apply, OpHom.comp_apply, two a (by simp [rest] at m ⊢; grind), UltraPower.map_diag, fix a (by simp at m ⊢; grind)]; exact e fun _ _ => a
  rw [Finset.set_biUnion_insert, union_left_comm] at m
  obtain ⟨s, rfl⟩ | m := m
  · obtain ⟨a, h⟩ := UltraPower.mk_surjective V (p s)
    choose w k using fun n => sub ⟨a n, rfl⟩
    exact ⟨(w ·.1), .trans (by simp [one, ← h, k, fix _ (.inl (le (sub ⟨_, rfl⟩)))]) (e fun n _ => emb Ω F (w n))⟩
  obtain ⟨w, k⟩ := val s m
  exact ⟨(w ·.2), .trans (by simp [two s (by simp [rest] at m ⊢; grind), k]) (e fun _ n => emb Ω F (w n))⟩

end Product
end FormsAsCovers.Summit.Diagonal.True
