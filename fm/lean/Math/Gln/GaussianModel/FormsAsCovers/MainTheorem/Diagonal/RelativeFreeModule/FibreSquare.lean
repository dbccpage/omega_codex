import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.GenericBaseModel
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.SurfaceModel

namespace FormsAsCovers.Summit.Diagonal.True

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology Set Layers
open Grand.Variety hiding Term
open FormsAsCovers.Cover.Model (Special)
open FormsAsCovers.Blur.Diagonal (Label translate)
open FormsAsCovers.Blur.True (special)
open scoped Pointwise Grand.Volume NumberField

variable {L : Lin} [World L] [Arith L] {n d : ℕ} [HasField n] [NeZero n] {P ι : Type} [Limit.Divisors P] [Fintype ι] {𝓖 : Grand.Setting L n} {X : Model P d}
  {Γ : Set (Special n)} {turn : (ι → Special n) → P → P} {label : (ι → Special n) → X.F →ₒ X.F}

theorem Fibred.exists_fixing (B : Fibred 𝓖 X ι) (τ : ι → Op (Sht (matrices L) n) →ₒ Op (Sht (matrices L) n)) (same : ∀ i a, τ i (emb (Legs 𝓖) _ a) = emb (Legs 𝓖) _ a) :
    ∃ φ : X.F →ₒ X.F, (∀ c, φ (emb B.L _ c) = emb B.L _ c) ∧ ∀ i s, φ (B.T.f i s) = B.T.f i (τ i s) := by
  classical
  suffices ∀ l : Finset ι, ∃ φ : X.F →ₒ X.F, (∀ c, φ (emb B.L _ c) = emb B.L _ c) ∧ ∀ i s, φ (B.T.f i s) = B.T.f i (if i ∈ l then τ i s else s) by simpa using this .univ
  refine fun l => l.induction ⟨.id _, fun _ => rfl, by simp⟩ fun i l new ⟨φ, fix, old⟩ => ?_
  obtain ⟨K, _, c, e⟩ := exists_subfield (s := B.T.rest i) _ (swaps_range X.k X.F) (fun _ m => subset_field _ (.inl (.inl (B.le (B.const m))))) (by
    rintro g _ ((⟨a, rfl⟩ | ⟨w, rfl⟩) | m)
    exacts [map_smul (emb B.L X.F) g a ▸ B.T.base_mem .., (B.T.scalar g w).symm ▸ B.T.scalar_mem ..,
      let ⟨j, ne, s, e⟩ := mem_iUnion₂.1 m; .inr (mem_iUnion₂.2 ⟨j, ne, g • s, e ▸ map_smul ..⟩)])
  have base (a) := e.ge (subset_field _ (B.T.base_mem i a))
  obtain ⟨j, const⟩ := Variety.exists_lift c ((B.T.f i).comp (emb (Legs 𝓖) _)) fun a => range_subset_iff.2 base (B.T.legs i a)
  let _ : Consts (Legs 𝓖) K := ⟨j⟩
  have : Serves (Legs 𝓖) K := ((B.T.swaps i).mono (range_subset_iff.2 fun a => mem_range.2 ⟨a, const a⟩)).serves c
  have pair (τ : Op (Sht (matrices L) n) →ₒ _) (same : ∀ a, τ (emb (Legs 𝓖) _ a) = emb _ _ a) : IsPair (Legs 𝓖) ((B.T.f i).comp τ).toRingHom c.toRingHom :=
    ⟨fun a => (congrArg (B.T.f i) (same a)).trans (const a).symm, free_hom c, fun {z _ _} p h t =>
      c.rank_map t ▸ B.T.apart i (z := τ z) p (fun b => by rw [← same, ← map_mul, τ.rank_map]; exact h b) _ (e.le ⟨t, rfl⟩)⟩
  have other {j} (h : j ≠ i) (s) : B.T.f j s ∈ range c := e.ge (subset_field _ (.inr (mem_iUnion₂.2 ⟨j, h, s, rfl⟩)))
  have top : field (range (B.T.f i) ∪ range c) = ⊤ := top_unique <| B.T.top ▸ field_mono (union_subset (fun _ m => .inr (e.ge (subset_field _ (.inl m))))
    (iUnion_subset fun j => range_subset_iff.2 fun s => (eq_or_ne j i).imp (fun e : j = i => e ▸ mem_range_self s) (other · s)))
  obtain ⟨χ, x, y⟩ := (pair (.id _) fun _ => rfl).exists_hom (isAmenable 𝓖 B.two) (pair _ (same i)) top
  replace x (s) : χ (B.T.f i s) = B.T.f i (τ i s) := x s
  replace y : ∀ a ∈ range c, χ a = a := forall_mem_range.2 y
  obtain ⟨ψ, eq⟩ := exists_opHom χ top (by rintro γ _ (⟨s, rfl⟩ | ⟨s, rfl⟩) <;> rw [← map_smul] <;> simp only [x, y, mem_range_self] <;> simp only [map_smul])
  refine ⟨φ.comp ψ, fun a => by rw [OpHom.comp_apply, eq, y _ (base a), fix], fun j s => ?_⟩
  obtain rfl | h := eq_or_ne j i
  exacts [by simp [eq, x, old, new], by simp [eq, y _ (other h s), old, h]]

theorem Ready.exists_fixing (h : Ready 𝓖 X Γ turn label) {g π φ} (k : h.Φ.IsLabel g π φ) : ∃ ψ : X.F →ₒ X.F, EqOn φ ψ h.B.core ∧ ∀ c, ψ (emb h.B.L _ c) = emb h.B.L _ c := by
  obtain ⟨ψ, fix, e⟩ := h.B.exists_fixing (fun i => .ofFEmb (Sht.act _ (g i))) fun i a => by
    obtain ⟨c, e⟩ := h.core.legs i a
    obtain ⟨b, o⟩ := h.exists_core.choose_spec.1.le ⟨c, (congrArg h.core.j e).trans (h.core.eq ..)⟩
    exact (h.B.T.f i).injective (by rw [← k.factor, ← o, k.small])
  refine ⟨ψ, field_le (isSub_eq φ.toRingHom ψ.toRingHom) ?_, fix⟩
  rintro _ (⟨a, rfl⟩ | ⟨_, ⟨i, rfl⟩, a, rfl⟩)
  exacts [(k.small a).trans (forall_mem_range (p := fun x => ψ x = x) |>.2 fix _ (h.B.le ⟨a, rfl⟩)).symm, (k.factor i a).trans (e i a).symm]

theorem Ready.hasKernels (h : Ready 𝓖 X Γ turn label) {E wide U} (base : h.Φ.IsBase E wide) (u : U ∈ 𝓝 1) : HasKernels E wide (Seeds.twice '' cell Γ label U) h.B.core := by
  refine base.hasKernels (forall_mem_image.2 fun g m => h.exists_fixing (h.isLabel g (m · |>.1))) (forall_mem_image.2 fun g m _ => map_mem_field _ ?_)
    (fun _ p => forall_mem_image.2 fun g m => (h.isLabel g (m · |>.1)).flow p) (fun _ p _ => h.Φ.core_mem p)
    fun _ v => (h.exists_thick u v).imp fun _ => .imp_right fun k S => (k S).imp_right fun cert => ⟨_, _, _, _, h.isCore S, cert⟩
  have k := h.isLabel g (m · |>.1)
  rintro _ (⟨a, rfl⟩ | ⟨_, ⟨i, rfl⟩, a, rfl⟩)
  exacts [h.B.small_mem ⟨a, (k.small a).symm⟩, k.factor i a ▸ h.B.factor_mem _ _]

theorem expMap_expMap {J B C : Type} [DecidableEq J] [DecidableEq B] [Fintype B] [Fintype C] (𝓕 : J → Powers.Factor) (g : B → J) (h : C → B) (ψ) :
    Powers.expMap 𝓕 g (Powers.expMap (𝓕 <| g ·) h ψ) = Powers.expMap 𝓕 (g <| h ·) ψ := by
  rw [Powers.expMap.eq_1 _ h, AddMonoidHom.mk'_apply, map_sum]; exact Finset.sum_congr rfl fun c _ => Square.expMap_single (h c) (ψ c)

variable [IsPrincipalIdealRing (𝓞 (Fld n))] [FormsAsCovers.Graph.IsGauss (Fld n)] [Subsingleton (NumberField.InfinitePlace (Fld n))] {𝓗 : Grand.Setting L (Graph.base n)}
  {S : Total.Surface L n} {T : Total 𝓖 𝓗 S} (layered : Layered 𝓖) (gen : Powers.HasGenerators S.F.consts)
include layered gen

theorem total_flow_over_base (full : T.IsFull) : ∃ Γ₀ : Set (Special n), Γ₀.Countable ∧ ∀ᶠ A₀ in (T.toBase full).counted.models, ∀ Γ ⊇ Γ₀, Γ.Countable → ∀ᶠ A in T.counted.models,
    ∃ h : Ready 𝓖 A.model Γ (fun g p => (g ())⁻¹ • p) fun g => (T.symmetry (g ())).change.hom,
      ∀ f : A₀.model.Hom A.model (T.toBase full).pull, f.change = (T.toBase full).hom.change → h.Φ.Footing f := by
  obtain ⟨⟨C⟩, Γ₀, count, ready⟩ := And.intro (nonempty_small gen full) (true_total layered gen full)
  refine ⟨Γ₀, count, ?_⟩
  filter_upwards [Counted.eventually_flow_over_base (P' := T.P) (W := T.counted) (W₀ := (T.toBase full).counted) full.fibres (T.toBase full).hom rfl C] with A₀ flow_over_base Γ l c
  filter_upwards [ready Γ l c C] with A ⟨h, good, S, a, b⟩
  exact ⟨h, fun f e => flow_over_base (Y := A.places) good S h.Φ f a b (congrArg (·.hom) e) fun ψ => (Counted.Base.descends_unit (B := T.toBase full) ψ).pull_eq.symm⟩

omit layered gen in
theorem square_over (k : T.HasSquare) (A₀ : (T.toBase k.full).counted.Atlas) : ∀ᶠ B in k.counted.aligned, ∀ ⦃A⦄ (above : k.Above A B),
    ∃ f : A₀.model.Hom above.model ((T.toBase k.full).pull · ∘ Twin.π 0), f.change.hom = k.fibres.hom.change.hom ∧
      ∀ ψ, (above.places.val · (k.fibres.hom.exp ψ)) = (T.toBase k.full).pull ((T.toBase k.full).counted.val · ψ) ∘ Twin.π 0 := by
  obtain ⟨_, f, -⟩ := ((T.toBase k.full).eventually_hom A₀).exists
  have exp (ψ) : k.fibres.hom.exp ψ = Square.expo 𝓖 𝓗 S (u := 1) 0 (k.full.hom.exp ψ) :=
    (expMap_expMap (Square.kinds 𝓖 𝓗 S 1) (.at' 0) Total.Core.lower ψ).symm
  have val (ψ) : (Total.HasSquare.val T · (k.fibres.hom.exp ψ)) = (T.toBase k.full).pull ((T.toBase k.full).counted.val · ψ) ∘ Twin.π 0 := funext fun p =>
    (congrArg _ (exp ψ)).trans ((Total.HasSquare.val_expo_eq_val_proj ..).trans (congrFun (Counted.Base.descends_unit (B := T.toBase k.full) ψ).pull_eq.symm _))
  filter_upwards [A₀.eventually_maps (W' := k.counted) k.fibres.hom] with B maps A above
  obtain ⟨⟨a, p, first⟩, b, q, second⟩ := And.intro f.weak (above.over.hom 0).weak
  exact ⟨⟨⟨fun _ => f.isPull.apply _, fun c => (above.over.hom 0).isPull.convex (f.isPull.convex c)⟩, k.fibres.hom.change, (maps · |>.exp), (maps · |>.chart), fun _ ψ => val ψ.1,
    a * b, mul_pos p q, fun x => (first _).trans ((mul_le_mul_of_nonneg_left (second x) p.le).trans (mul_assoc ..).ge)⟩, rfl, val⟩

theorem square_flow_over_base (k : T.HasSquare) : ∃ Γ₀ : Set (Special n), Γ₀.Countable ∧ ∀ᶠ A₀ in (T.toBase k.full).counted.models, ∀ Γ ⊇ Γ₀, Γ.Countable →
    ∀ᶠ B in k.counted.models, ∀ ⦃A⦄ (above : k.Above A B), ∃ h : Ready 𝓖 above.model Γ (Total.turn ·⁻¹) (k.symmetry · |>.change.hom),
      ∀ {pull} (f : A₀.model.Hom above.model pull), f.change.hom = k.fibres.hom.change.hom →
        (∀ ψ, (above.places.val · (k.fibres.hom.exp ψ)) = pull ((T.toBase k.full).counted.val · ψ)) → h.Φ.Footing f := by
  obtain ⟨⟨C⟩, Γ₀, count, ready⟩ := And.intro (nonempty_small gen k.full) (true_square layered gen k)
  refine ⟨Γ₀, count, ?_⟩
  filter_upwards [Counted.eventually_flow_over_base (P' := Twin T.under) (W := k.counted) (W₀ := (T.toBase k.full).counted) k.fibres k.fibres.hom rfl C] with A₀ flow_over_base Γ l c
  filter_upwards [ready Γ l c C] with B ready A above
  obtain ⟨h, good, S, a, b⟩ := ready above
  exact ⟨h, fun f => flow_over_base (Y := above.places) good S h.Φ f a b⟩

end FormsAsCovers.Summit.Diagonal.True
