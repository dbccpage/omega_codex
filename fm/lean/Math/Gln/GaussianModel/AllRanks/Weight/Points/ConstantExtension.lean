import Gln.GaussianModel.AllRanks.Weight.Points.Line
import Gln.GaussianModel.AllRanks.Line.Cells
import Gln.GaussianModel.AllRanks.Line.RankTransfer

noncomputable section

namespace Grand

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter

variable {k k₁ k₂ : Lin} [Tensor k] [Complete k] [IsRich k] [Tensor k₁] [Complete k₁] [IsRich k₁] [Tensor k₂] [Complete k₂] [IsRich k₂]
  {G : HaarGroup} {P P₁ P₂ : Type} [MulAction G P] [Points G P] [MulAction G P₁] [Points G P₁] [MulAction G P₂] [Points G P₂]
  {C : Maass.Curve k G P} {C₁ : Maass.Curve k₁ G P₁} {C₂ : Maass.Curve k₂ G P₂}

omit [Complete k] [IsRich k] in
theorem ext_frame_move (e : C.Ext C₁) {T} (m : T ∈ C.frames) (g) : e.frame (T.move g) = (e.frame T).move g := by
  have n := C.move_mem m g
  obtain ⟨x⟩ := Points.nonempty G (P := P)
  refine Frame.ext (Curve.K_eq_of_orbit (x := e.pt x) (e.mem n) (C₁.move_mem (e.mem m) g) fun ψ => ?_) ?_ ?_ ?_ <;>
    simp [e.K_about, e.width_eq, e.unit_eq, e.sites_eq, m, n]

omit [IsRich k] in
theorem ext_frame_D (e : C.Ext C₁) {T T'} (m : T ∈ C.frames) (m' : T' ∈ C.frames) (d : Disjoint T.sites T'.sites) (ψ) :
    (e.frame T).D (e.frame T') ψ = e.emb (T.D T' ψ) := by
  refine le_antisymm ?_ (Values.le_D (e.mem m) (e.mem m') (by rwa [e.sites_eq m, e.sites_eq m']) (by simpa [e.K_zero, m, m'] using T.D_le T' ψ) fun η p => ?_)
  · rw [← Frame.D_map, Frame.le_D]
    exact fun A B b => (Frame.D_le_box _ _ (b.push e.pt e.injective)).trans (by simp [Frame.box, e.K_push, e.K_zero, m, m'])
  · refine (Values.D_follows d ψ p).frequently.mono fun β h => (Points.nonempty G (P := P)).elim fun x => (Points.unbounded (e.pt x)).mono ?_
    rintro _ ⟨g, rfl⟩
    rw [e.unit_eq m']
    refine le_of_eq_of_le ?_ ((e.emb.excess_hom_eq ..).trans_le (h (g • x)))
    simp only [← map_smul, Frame.mark, pow_unit, e.K_about, e.K_zero, m, m', Hom.map_sup, Hom.map_inf]

section
variable (e₁ : C.Ext C₁) (e₂ : C.Ext C₂) {v₁ : C₁.Var} {v₂ : C₂.Var} (m₁ : ∀ T ∈ C.frames, e₁.frame T ∈ v₁.frames)
  (m₂ : ∀ T ∈ C.frames, e₂.frame T ∈ v₂.frames)
include m₁ m₂

omit [IsRich k] in
theorem exists_same_point (x : Point k₁ k₂) (c : ∀ B : k₁.Sub Unit, v₂.const (x B)) (h : ∀ X : k.Sub Unit, e₂.emb X = x (e₁.emb X)) :
    ∃ y : Maass.PPoint v₂.field k₂, y.Fixes v₂.const ∧ (∀ (ι : Type) [Finite ι] (A : k₂.Sub ι), v₂.field A → v₂.const (y A)) ∧
      ∀ T ∈ C.frames, ∀ ψ : Profile G, y ((e₂.frame T).K (ψ.about v₂.pt)) = x ((e₁.frame T).K (ψ.about v₁.pt)) := by
  have zero {T} (m : T ∈ C.frames) : (e₂.frame T).K 0 = x ((e₁.frame T).K 0) := by rw [e₂.K_zero m, h, e₁.K_zero m]
  let cell {T} (m : T ∈ C.frames) (α : Profile G) : Line.Cell v₂ := ⟨e₂.frame T, α, x ((e₁.frame T).K (α.about v₁.pt)), m₂ T m, c _,
    zero m ▸ x.mono (Frame.K_le ..), by rw [e₂.sites_eq m, ← e₁.sites_eq m]; exact x.on (Frame.on_K ..),
    by simp [Frame.rk_K, Curve.Ext.unit_eq _ m, Curve.Ext.width_eq _ m]⟩
  refine (Line.Cells.exists_point ⟨{c | ∃ (T : _) (m : T ∈ C.frames) (α : _), cell m α = c}, ?_,
    .of_forall fun α w => let ⟨T, m, l⟩ := C.unbounded w; ⟨_, ⟨T, m, α, rfl⟩, rfl, l.trans (e₂.width_eq m).ge⟩, ?_⟩).imp
    fun y k => ⟨k.1, k.2.1, fun T m ψ => k.2.2 _ ⟨T, m, ψ, rfl⟩⟩
  · rintro _ ⟨T, m, α, rfl⟩ g
    exact ⟨_, C.move_mem m g, α, by simp [cell, Line.Cell.move, ext_frame_move _ m]⟩
  rintro _ ⟨T, m, α, rfl⟩ ε p
  refine (v₁.jets_Γ_val (v₁.field_K (m₁ T m) α) p).mono ?_
  rintro _ k _ ⟨U, n, β, rfl⟩ rfl d
  dsimp only [cell, Line.Cell.size] at d k ⊢
  rw [e₂.sites_eq m, e₂.sites_eq n] at d
  have d' : Disjoint (e₁.frame T).sites (e₁.frame U).sites := by rwa [e₁.sites_eq m, e₁.sites_eq n]
  replace k := k _ (m₁ U n) (On.compl (Frame.on_K ..) d'.symm) v₁.pt
  rw [Values.Γ_K v₁ (m₁ T m) (m₁ U n) d', v₁.val_K _ (m₁ T m), Frame.jets, div_le_iff₀ (Frame.unit_pos _), ext_frame_D e₁ m n d] at k
  replace k := (x.excess_spec_le ..).trans k
  rw [Frame.mark, x.map_layer_pow (On.indep (Frame.on_K ..) (Frame.on_K ..) d') (On.indep (Frame.on_K ..) (Frame.on_K ..) d') (Frame.K_le ..),
    pow_unit, pow_unit, e₁.unit_eq n] at k
  rw [zero n, ext_frame_D e₂ m n d, h, e₂.unit_eq n]; linarith

omit [Complete k] [IsRich k] in
theorem exists_same_hom {o : P} (r : v₁.Rational (e₁.pt o)) (σ : PartialFieldEmb v₁.const k₂)
    (c : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : k₁.Sub ι⦄, v₁.const X → v₂.const (σ X)) (h : ∀ X : k.Sub Unit, e₂.emb X = σ (e₁.emb X)) :
    ∃ ρ : v₁.Hom v₂ (.refl G), (∀ {ι : Type} [Finite ι] {X : k₁.Sub ι}, v₁.const X → ρ.emb X = σ X) ∧
      ∀ T ∈ C.frames, ∀ ψ : Profile G, ρ.emb ((e₁.frame T).K (ψ.about v₁.pt)) = (e₂.frame T).K (ψ.about v₂.pt) := by
  have maps {T} (m : T ∈ C.frames) : (HaarGroup.Level.refl G).Maps (σ ·) (e₁.frame T) (e₁.pt o) (e₂.frame T) (e₂.pt o) :=
    ⟨by simp [Curve.Ext.width_eq _ m], by simp [Curve.Ext.K_about _ m, h]⟩
  obtain ⟨ρ, a, -, b⟩ := v₁.exists_hom v₂ (.refl G) σ c r fun w =>
    let ⟨T, m, l⟩ := C.unbounded w; ⟨_, m₁ T m, _, m₂ T m, l.trans (e₁.width_eq m).ge, maps m⟩
  exact ⟨ρ, a, fun T m => by simpa using (b _ (m₁ T m) _ (m₂ T m) (maps m)).K⟩

end

variable (C) in
theorem FunField.exists_line [NoncompactSpace G] [Divisible G] [C.IsLine] (o : P) (j : SitedFieldEmbedding k k₁) :
    ∃ (F : FunField k₁ G) (_ : F.Line) (e : C.Ext F.curve), e.pt o = 0 ∧ (∀ x, F.var.Rational (e.pt x)) ∧ (∀ T ∈ C.frames, e.frame T ∈ F.var.frames) ∧
      ∀ {ι : Type} [Finite ι] (X : k.Sub ι), e.emb X = F.emb (j X) := by
  obtain ⟨Ω, _, _, A, _, _, _, _, Φ, _, _, f, z, b, a⟩ := Curve.IsLine.exists_functionField (C.map j).full (Curve.isFull_full _) o
  let e := (Curve.Ext.ofFull _).comp (.ofMap C j)
  exact ⟨⟨Ω, A, Φ.curve, Φ.var, Φ.ext.emb, by simp [Φ.const_eq], Φ.world.field⟩, ⟨f, b, a⟩, Φ.ext.comp e, z, Φ.rational,
    fun T m => Φ.frames_eq.ge ⟨_, e.mem m, rfl⟩, fun _ => rfl⟩

end Grand
