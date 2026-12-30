import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.TotalSpaceSymmetry
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Layers.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.ThickPointLayers
import Gln.GaussianModel.AllRanks.TestFunctions.Families

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.True

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology Set Layers
open Grand.Variety hiding Term
open FormsAsCovers.Cover.Model (Special)
open FormsAsCovers.Blur.Diagonal (Label translate)
open FormsAsCovers.Blur.True (special)
open scoped Pointwise Grand.Volume NumberField

variable {L : Lin} [World L] [Arith L] {n d : ℕ} [HasField n] [NeZero n] {P ι : Type} [Limit.Divisors P] [Fintype ι] (𝓖 : Grand.Setting L n) (X : Model P d)
  (Γ : Set (Special n)) (turn : (ι → Special n) → P → P) (label : (ι → Special n) → X.F →ₒ X.F)

structure Ready where
  B : Fibred 𝓖 X ι
  Φ : B.Flows
  plain : B.IsPlain
  isLabel (g) : (∀ i, g i ∈ Γ) → Φ.IsLabel (fun i => resGL n (g i).toGL) (turn g) (label g)
  cells : ∃ F₀, F₀.Countable ∧ IsCofinal (Legs 𝓖) F₀ ∧ ∀ U ∈ 𝓝 (1 : Label n), ∃ β ∈ 𝓝 1, β ⊆ U ∧ ∃ 𝔻 ⊆ U, 𝔻.Nonempty ∧ (∀ h ∈ 𝔻, ∃ g ∈ Γ, resGL n g.toGL = h⁻¹.1) ∧
    ∀ i, Carries 𝓖 X {h ∈ β | h.1 ∈ special n} 𝔻 F₀ (B.T.f i)

variable {𝓖 X} in
def cell (U : Set (GL (Fin n) 𝔸)) : Set (X.F →ₒ X.F) := label '' {g | ∀ i, g i ∈ Γ ∧ resGL n (g i).toGL ∈ U}

def onLine {X : Model P d} (φ : X.F →ₒ X.F) : X.line.F →ₒ X.line.F := (Fibred.exists_line_flow φ 1).choose

theorem onLine_spec {X : Model P d} (φ : X.F →ₒ X.F) : (∀ s, onLine φ (old X s) = old X (φ s)) ∧ ∀ q, onLine φ (new X q) = new X q :=
  ((Fibred.exists_line_flow φ 1).choose_spec one_pos).imp_right fun h q => (h q).trans (congrArg (new X) (one_smul ..))

variable {𝓖 X Γ turn label}

namespace Ready

variable (h : Ready 𝓖 X Γ turn label)

def line : Ready 𝓖 X.line Γ (fun g => Prod.map (turn g) id) (onLine <| label ·) where
  B := h.B.line
  Φ := h.Φ.line
  plain := h.plain.line
  isLabel g m := let ⟨ψ, k, a, b⟩ := (h.isLabel g m).exists_line
    OpHom.ext (Fibred.line_ext _ ψ (onLine (label g)) (fun q => (b q).trans ((onLine_spec _).2 q).symm) fun s => (a s).trans ((onLine_spec _).1 s).symm) |>.subst k
  cells := h.cells.imp fun _ => .imp_right <| .imp_right fun k U u => let ⟨β, a, b, 𝔻, c, d, e, k⟩ := k U u
    ⟨β, a, b, 𝔻, c, d, e, fun i => (k i).map (old X) fun Q q => have c := X.toLine.isPull.convex q.1
      ⟨_, ⟨c, fun _ => q.2 _⟩, fun _ z => (scales_line_inclusion X).systems (Limit.Divisors.smul_mem z q.1) (Limit.Divisors.smul_mem z c) fun _ => (one_mul _).le⟩⟩

theorem isCell [NeZero d] (U) : IsCell h.B.core (Seeds.twice '' cell Γ label U) := h.plain.isCell (forall_mem_image.2 fun g m => ⟨_, _, h.isLabel g (m · |>.1)⟩)

theorem exists_core : ∃ 𝕂 : Core h.B, range (𝕂.j <| emb 𝕂.k _ ·) = range (emb h.B.Ω X.F) ∧ range 𝕂.j = h.B.core :=
  Layers.exists_core h.B _ h.B.le h.B.const fun i a => by
    obtain ⟨U, K, _, j, p, sub, e, -⟩ := h.B.values i
    obtain ⟨w, k⟩ := UltraPower.mk_surjective U (p (emb _ _ a))
    replace e := e a
    rw [← k, UltraPower.map_mk, ← UltraPower.mk_const, UltraPower.mk_eq_mk] at e
    exact sub ((isSub_range j.toRingHom).1.mem_of_tendsto (tendsto_iff_norm_sub_tendsto_zero.2 e) (.of_forall fun _ => ⟨_, rfl⟩))

def core : Core h.B := h.exists_core.choose

theorem range_core : range h.core.j = h.B.core := h.exists_core.choose_spec.2

theorem isCore (S : Amalgam h.B.L X.F) : (Fibred.square S).IsCore h.core.j h.B.core :=
  ⟨fun _ => rfl, fun c => h.plain.tight _ (h.range_core.le ⟨c, rfl⟩), (union_subset le_rfl fun _ m => h.B.small_mem (h.B.const m)).trans h.range_core.ge,
    fun _ _ _ l => h.range_core ▸ subset_union_left.trans l⟩

theorem exists_rep {P₀ : Type} [Limit.Divisors P₀] {d₀} {X₀ : Model P₀ d₀} {B₀ : Fibred 𝓖 X₀ ι} (φ : Fibred.Hom (B₀ := B₀) (B := h.B)) {U V} (u : U ∈ 𝓝 1) (v : V ∈ 𝓝 1) :
    ∃ R : Rep h.B.L X.F, Fibred.Within R V ∧ ∀ S, (B₀.Grows fun A => (Fibred.slight S R).Thick 4⁻¹ (φ.hom '' A)) ∧
      (Fibred.slight S R).HasCertificates h.core.K (range h.core.j) h.B.core (cell Γ label U) := by
  obtain ⟨F₀, count, cofinal, cells⟩ := h.cells
  obtain ⟨β, m, sub, 𝔻, le, ne, lift, carries⟩ := cells _ (inter_mem v (inv_mem_nhds_one _ (continuous_subtype_val.continuousAt.preimage_mem_nhds (x := (1 : Label n)) u)))
  obtain ⟨R, within, grows⟩ := φ.exists_thick m
  have mono {α} (l : touches L β ⊆ touches L α) : Fibred.Within R α := fun i => (within i).imp fun _ => .imp_right fun k δ p =>
    (k δ p).imp fun _ => .imp_right fun k N f thin => k N f fun t m => thin t (l m)
  have := ne.to_subtype
  choose g mem e using fun x : 𝔻 => lift x x.2
  refine ⟨R, mono (image_mono fun _ m => (sub m).1), fun S => ⟨grows S, ?_⟩⟩
  rw [← h.range_core]
  refine h.core.hasCertificates h.B.two S (mono (α := {h ∈ β | h.1 ∈ special n}) (image_mono fun t m => And.intro m t.special)) count carries cofinal fun x => ?_
  have k := h.isLabel (g <| x ·) fun _ => mem _
  refine ⟨_, ⟨(g <| x ·), fun i => ⟨mem _, (e _).symm ▸ (le (x i).2).2⟩, rfl⟩, fun c => ?_, fun i b => (k.factor i b).trans (by simp only [e]; rfl)⟩
  obtain ⟨a, e⟩ := h.exists_core.choose_spec.1.le ⟨c, rfl⟩
  exact e.subst (motive := fun s => label _ s = s) (k.small a)

theorem exists_thick {U V} (u : U ∈ 𝓝 1) (v : V ∈ 𝓝 1) : ∃ R : Rep h.B.L X.F, Fibred.Within R V ∧ ∀ S, h.B.Grows ((Fibred.slight S R).Thick 4⁻¹) ∧
    (Fibred.slight S R).HasCertificates h.core.K (range h.core.j) h.B.core (cell Γ label U) := by
  have e (A : Set X.F) : (Change.id h.B.L X.F).hom '' A = A := image_id A
  simpa only [e] using h.exists_rep (B₀ := h.B) ⟨.id .., fun _ _ => rfl, by simp [e]⟩ u v

end Ready

theorem exists_labels (layered : Layered 𝓖) {P₀ : Type} [FormsAsCovers.Graph.Meets d P₀] {W : Counted P₀} (H : W.Fibres 𝓖 ι) (gen : ∀ j, Powers.HasGenerators (W.𝓕 j).k)
    (upper : H.hom.emb.range ≤ ⨆ j, (W.𝓚.emb j).range) (f : (ι → Special n) → W.Hom W.toSource) (isLabel : ∀ g, H.IsLabel (fun i => resGL n (g i).toGL) (f g).emb)
    (exp : ∀ g ψ, (f g).exp (H.hom.exp ψ) = H.hom.exp ψ) (turn : (ι → Special n) → P → P) :
    ∃ Γ₀ : Set (Special n), Γ₀.Countable ∧ ∀ Γ ⊇ Γ₀, Γ.Countable → ∀ C : H.base.Small, ∀ᶠ A in W.models, ∀ Y : A.Places P, (∀ g p ψ, Y.val p ((f g).exp ψ) = Y.val (turn g p) ψ) →
      (∀ g, ∃ C > 0, ∀ p, Limit.majorant (turn g p) ≤ C * Limit.majorant p ∧ Y.weak (turn g p) ≤ C * Y.weak p) →
        ∃ (h : Ready 𝓖 Y.model Γ turn (f · |>.change.hom)) (k : Counted.IsGood P H C A) (S : _), h.B = k.fibred Y S ∧ h.Φ.hom = W.flow := by
  obtain ⟨F₀, count, cofinal⟩ := Layers.exists_cofinal H.two 𝓖
  obtain ⟨V, v, carries⟩ := eventually_smallSets.1 (eventually_all.2 fun i => layered.eventually_carries P H i <|
    H.transfer (fun 𝓕 σ => ∀ c, emb _ W.F (OpHom.ofFEmb σ (emb (Op 𝓕.k.lin) (Op 𝓕.F) c)) ∈ range (emb W.K W.F)) i fun c =>
      let ⟨j, e⟩ := Powers.exists_constHom (W.𝓚.const (H.index i)); ⟨j c, (W.scalars.adjoins.1 _).symm.trans (congrArg _ (by simp [e]))⟩)
  have : LocallyCompactSpace (Label n) := IsClosed.locallyCompactSpace (s := (Label n : Set (GL (Fin n) 𝔸)))
    (.inter (by apply isClosed_linearGL) (isClosed_eq 𝔸.continuous_absDet continuous_const))
  have : SecondCountableTopology (Label n) := IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨β, small, basis⟩ := ((compact_basis_nhds (1 : Label n)).restrict_subset v).exists_antitone_subbasis
  have compact (m) : IsCompact {h ∈ β m | h.1 ∈ special n} := (small m).1.2.inter_right FormsAsCovers.Blur.Thick.Embed.isClosed_special
  have ne (m) : {h ∈ β m | h.1 ∈ special n}.Nonempty := ⟨1, mem_of_mem_nhds (small m).1.1, one_mem _⟩
  choose 𝔻 sub few dense using fun m => (TopologicalSpace.IsSeparable.of_separableSpace {h ∈ β m | h.1 ∈ special n}).exists_countable_dense_subset
  have (h : Label n) (m : h.1 ∈ special n) : ∃ g : Special n, resGL n g.toGL = h⁻¹.1 := let ⟨g, k, e⟩ := inv_mem m
    ⟨⟨g, congrArg Units.val k⟩, (congrArg (resGL n) (Units.ext (v := g) (by rfl))).trans e⟩
  choose! g e using this
  refine ⟨⋃ m, g '' 𝔻 m, countable_iUnion fun m => (few m).image _, fun Γ all c C => ?_⟩
  filter_upwards [Counted.eventually_isGood P H C, Counted.eventually_isStable, Counted.eventually_isPlain P H C gen upper,
    (eventually_countable_ball (countable_pi fun _ : ι => c)).2 fun g _ => Counted.eventually_symmetric (f g),
    eventually_countable_forall.2 fun m => eventually_all.2 fun i => carries _ ((sep_subset ..).trans (small m).2) i (compact m) (ne m) (dense m) count]
    with A good stable plain maps carries Y val bound
  obtain ⟨S⟩ : Nonempty (Counted.Split H C A) := inferInstance
  let Φ := good.flows Y S stable
  refine ⟨⟨_, Φ, plain Y good S, fun g m => good.isLabel Y S stable (isLabel g) (exp g) (maps g m) (val g) (bound g), F₀, count, cofinal, fun U u => ?_⟩, good, S, rfl, rfl⟩
  obtain ⟨m, le⟩ := basis.mem_iff.1 u
  refine ⟨_, (small m).1.1, le, 𝔻 m, fun _ k => le (sub m k).1, closure_nonempty_iff.1 ((ne m).mono (dense m)),
    fun h k => ⟨_, all (mem_iUnion.2 ⟨m, h, k, rfl⟩), e h (sub m k).2⟩, fun i => carries m i Y fun t p D c a k => ((Φ.systems p c).comp k).congr fun j => ?_⟩
  exact image_singleton.trans (congrArg _ (Φ.factor p i (a j)))

variable [IsPrincipalIdealRing (𝓞 (Fld n))] [FormsAsCovers.Graph.IsGauss (Fld n)] [Subsingleton (NumberField.InfinitePlace (Fld n))] {𝓗 : Grand.Setting L (Graph.base n)}
  {S : Total.Surface L n} {T : Total 𝓖 𝓗 S} (layered : Layered 𝓖) (gen : Powers.HasGenerators S.F.consts)
include gen

theorem nonempty_small (full : T.IsFull) : Nonempty full.source.Small :=
  full.source.nonempty_small (fun _ => Total.Core.IsFull.hasGenerators gen _) full.generated

include layered

theorem true_total (full : T.IsFull) : ∃ Γ₀ : Set (Special n), Γ₀.Countable ∧ ∀ Γ ⊇ Γ₀, Γ.Countable → ∀ C, ∀ᶠ A in T.counted.models,
    ∃ (h : Ready 𝓖 A.model Γ (fun g p => (g ())⁻¹ • p) fun g => (T.symmetry (g ())).change.hom) (k : Counted.IsGood T.P (W := T.counted) full.fibres C A) (S : _),
      h.B = k.fibred A.places S ∧ h.Φ.hom = T.counted.flow :=
  (exists_labels (W := T.counted) layered full.fibres (Total.Core.IsFull.hasGenerators gen) full.upper (T.symmetry <| · ()) (full.isLabel <| · ()) (full.symmetry_exp <| · ())
    fun g (p : T.P) => (g ())⁻¹ • p).imp fun _ => .imp_right fun h Γ l c C => (h Γ l c C).mono fun A h =>
      h A.places (fun g p ψ => .trans (congrArg (T.val · _) (smul_inv_smul (g ()) p).symm) (T.val_symmetry (g ()) _ ψ)) fun _ => T.moves.bound _

theorem true_square (k : T.HasSquare) : ∃ Γ₀ : Set (Special n), Γ₀.Countable ∧ ∀ Γ ⊇ Γ₀, Γ.Countable → ∀ C, ∀ᶠ B in k.counted.models, ∀ ⦃A⦄ (above : k.Above A B),
    ∃ (h : Ready 𝓖 above.model Γ (Total.turn ·⁻¹) (k.symmetry · |>.change.hom)) (good : Counted.IsGood _ k.fibres C B) (S : _),
      h.B = good.fibred above.places S ∧ h.Φ.hom = k.counted.flow :=
  (exists_labels layered k.fibres (fun _ => Total.Core.IsFull.hasGenerators gen _) (k.full.range_twins_le_iSup_range _) k.symmetry k.isLabel k.symmetry_exp
    (Total.turn (T := T) ·⁻¹)).imp fun _ => .imp_right fun h Γ l c C => (h Γ l c C).mono fun _ h _ above => h above.places k.val_symmetry fun _ => Total.bound_turn _

end FormsAsCovers.Summit.Diagonal.True
