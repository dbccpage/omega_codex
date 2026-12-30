import Gln.GaussianModel.AllRanks.Units.CrossRatios
import Gln.GaussianModel.AllRanks.Units.Defs
import Gln.GaussianModel.AllRanks.Theta.AdelicHeights
import Gln.GaussianModel.AllRanks.Line.AdelicCoordinates

noncomputable section

namespace Grand
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Maass Function Jets HaarGroup

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {ι : Type} [Finite ι] {Λ ε c w s : ℝ}

namespace Base
variable {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {v : C.Var} {φ : Flow v}

def Flow.Pointed (φ : Flow v) : Prop := ∀ ⦃t⦄ (p : 0 < t), (φ.hom p).Takes v.base v.base

theorem profile_eq_smul (p : 0 < w) (ψ : Profile G) : (Level.ofEquiv (.refl G) w p).profile ψ = w • ψ := by ext; simp [p.le]

theorem tendsto_smul_thin (p : 0 < w) : Tendsto (fun ψ : Profile G => w • ψ) (thin G) (thin G) := fun s m => by
  obtain ⟨V, n, δ, q, h⟩ := eventually_thin.1 m
  exact eventually_thin.2 ⟨V, n, δ / w, by positivity, fun α z l b => h _ (Divisor.mass_pos.1 (by simp [p.le, p, Divisor.mass_pos, z]))
    (fun _ n => l (right_ne_zero_of_mul n)) fun g => by simpa [p.le] using (le_div_iff₀' p).1 (b g)⟩

namespace View
variable (h : View φ) {X A : Ω.Sub ι}

def rationalConstantsEmbedding : PartialFieldEmb v.const h.L := h.height.emb.comp (h.hom.emb.restrict v.const_le) fun _ _ _ => h.hom.const

def flowed (w : ℝ) : PartialFieldEmb v.const h.L := if p : 0 < w then h.rationalConstantsEmbedding.comp ((φ.emb w).restrict v.const_le) fun _ _ _ => φ.const p else h.rationalConstantsEmbedding

theorem toWorld_eq_height_emb_hom_emb : h.rationalConstantsEmbedding X = h.height.emb (h.hom.emb X) := rfl

theorem flowed_apply (p : 0 < w) : (h.flowed w) X = h.height.emb (h.hom.emb (φ.emb w X)) := by simp only [flowed, p, dite_true]; rfl

def bases (c : ℝ) : Filter (Frame Ω G P) := sSup {l | (∀ᶠ T in l, T ∈ v.frames) ∧ h.IsBase c l id}

variable {h} in
theorem IsBase.tendsto {I : Type*} {l : Filter I} {T : I → Frame Ω G P} (b : h.IsBase c l T) (m : ∀ᶠ i in l, T i ∈ v.frames) : Tendsto T l (h.bases c) :=
  le_sSup ⟨m, fun _ p T' k => have := b p (T' := fun i => T' (T i)) k; ⟨this.pos, this.one_le, this.frame, this.tilt⟩⟩

theorem eventually_takes (p : 0 < w) {q : Frame h.field G h.Pt → Prop} (k : ∀ᶠ U in h.height.bases c w, q U) :
    ∀ᶠ T in h.bases c, T ∈ v.frames ∧ ∀ U, h.Takes p T U → q U := eventually_sSup.2 fun l ⟨m, b⟩ => by
  have (T) (m : T ∈ v.frames) : ∃ U, h.Takes p T U ∧ (q U → ∀ U, h.Takes p T U → q U) := by
    obtain ⟨U, u, e⟩ := h.exists_frame p m
    by_cases! a : ∀ U, h.Takes p T U → q U
    exacts [⟨U, ⟨u, e⟩, fun _ => a⟩, a.imp fun _ h => ⟨h.1, fun k => (h.2 k).elim⟩]
  have : Nonempty (Frame h.field G h.Pt) := (h.curve.unbounded 0).nonempty
  choose! U t worst using ‹∀ T ∈ v.frames, _›
  filter_upwards [(b p (m.mono t)).tendsto.eventually k, m] with T k m using ⟨m, worst T m k⟩

theorem exists_takes_off (p : 0 < w) {T : Frame Ω G P} (m : T ∈ v.frames) (o : On T.sitesᶜ A) : ∃ U, h.Takes p T U ∧ On U.sitesᶜ A := by
  obtain ⟨U, u, e⟩ := h.exists_frame p m
  obtain ⟨R, l, c, o⟩ := On.exists_countable o
  obtain ⟨g, fix, new⟩ := exists_perm_disjoint T.countable U.countable c (Set.subset_compl_iff_disjoint_right.1 l)
  refine ⟨U.move g, ⟨h.var.move_mem u g, e.width, fun ψ => ?_⟩, On.compl o new.symm⟩
  rw [Frame.move_K, ← e.K]
  exact (On.fixed (h.hom.emb.toPPoint.on ((φ.hom p).field (v.field_K m ψ)) ((φ.emb w).toPPoint.on (v.field_K m ψ) (T.on_K _))) fix).symm

variable {h} in
theorem Takes.reduce_eq {p : 0 < w} {T U} (k : h.Takes p T U) (f : φ.Pointed) (t : h.hom.Takes v.base h.var.base) (m : T ∈ v.frames) (a : v.dom T A)
    (o : On U.sitesᶜ A) {ψ : Profile G} (l : ψ.mass ≤ T.width) :
    h.var.reduce U ((w • ψ).about h.var.base) (h.hom.emb (φ.emb w A)) = h.hom.emb (φ.emb w (v.reduce T (ψ.about v.base) A)) := by
  let ρ : v.Hom h.var (.ofEquiv (.refl G) w p) := ⟨h.hom.emb.comp (φ.emb w) fun _ _ _ => (φ.hom p).field, fun c => h.hom.const (φ.const p c), fun W =>
    let ⟨T, m, l, o⟩ := v.wide W; let ⟨U, u, e⟩ := h.exists_frame p ⟨m, o⟩; ⟨T, ⟨m, o⟩, U, u, l, e⟩⟩
  have t : ρ.Takes v.base h.var.base := ⟨t.rational, fun A a => (t.val_eq _ ((φ.hom p).field a)).trans (congrArg _ ((f p).val_eq A a))⟩
  obtain ⟨V, n, V', n', pos, e⟩ := ρ.wide 1
  have r := ρ.reduce_level m a l ((tendsto_smul_thin p).congr fun _ => (profile_eq_smul p _).symm) k.mem k.maps o
  have x := ρ.val_eq (y := v.base) (ρ.emb.restrict ((v.adjoin_le.2 ⟨le_rfl, fun _ m => m.2⟩).trans v.const_le)) (fun _ _ _ _ => rfl) n n' (by linarith) e (t.maps n n' e)
    (v.field_reduce m a l)
  rwa [← r, h.var.val_reduce k.mem ⟨ρ.field a.1, ρ.emb.toPPoint.on a.1 o⟩ (by grw [k.maps.width, Level.mass_profile, l]; exact (Level.scale_pos _).le),
    v.val_reduce m a l, profile_eq_smul] at x

theorem cross {β β' : Profile G} {σ ρ Θ} (f : φ.Pointed) (k : h.hom.Takes v.base h.var.base) (b : IsCell h.height β σ) (b' : IsCell h.height β' σ)
    (plenty : Plenty h.height) (t : h.height.IsTheta σ ρ s Θ) (c : ℝ) (p : 0 < Λ) (q : 0 < ε) :
    ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ᶠ θ in 𝓝[>] 0, ∀ᶠ T in h.bases c, ∀ F m m' : Auto Ω, v.dom T F.1.graph → HasDiv v v.base (w⁻¹ • σ) F.1.graph θ θ → v.const m.1.graph →
      v.const m'.1.graph → dist m.1.graph (v.reduce T (β.about v.base) F.1.graph) ≤ θ → dist m'.1.graph (v.reduce T (β'.about v.base) F.1.graph) ≤ θ →
      ∃ a a' : Auto h.L, (matrixClass (m * m'⁻¹)).map (h.flowed w) = matrixClass (a * a'⁻¹) ∧ Mixes Λ β ρ (matrixClass a) ε ∧ Mixes Λ β' ρ (matrixClass a') ε := by
  filter_upwards [Jets.cross b b' plenty t c p q, Ioc_mem_nhdsGT one_pos] with w ⟨η, pos, main⟩ ⟨z, one⟩
  filter_upwards [Ioc_mem_nhdsGT pos] with θ ⟨pos, le⟩
  filter_upwards [h.eventually_takes z (main.and (bases_fills (x := h.var.base) b.mass))] with T ⟨mem, main⟩ F m m' dom div cm cm' dm dm'
  obtain ⟨U, takes, o⟩ := h.exists_takes_off z mem dom.2
  obtain ⟨main, fills⟩ := main U takes
  have width : T.width = 1 := by
    have := fills.mass
    rwa [takes.maps.width, ← profile_eq_smul z, Divisor.mass_about, Level.mass_profile, b.mass, mul_right_inj' (Level.scale_pos _).ne', eq_comm] at this
  have field := (φ.hom z).field dom.1
  obtain ⟨F', e⟩ : ∃ F' : Auto h.field, F'.1.graph = h.hom.emb (φ.emb w F.1.graph) :=
    ⟨_, Auto.graph_map (h.hom.emb.comp (φ.emb w) fun _ _ _ => (φ.hom z).field).toPHom dom.1⟩
  have near {β : Profile G} {m : Auto Ω} (one : β.mass = 1) (c : v.const m.1.graph) (d : dist m.1.graph (v.reduce T (β.about v.base) F.1.graph) ≤ θ) :
      dist (Auto.map (h.flowed w).toPHom m).1.graph (h.height.emb (h.var.reduce U ((w • β).about h.var.base) F'.1.graph)) ≤ η := by
    rw [e, takes.reduce_eq f k mem dom o (by linarith), ← h.flowed_apply z, Auto.graph_map _ c,
      (h.flowed w).dist_eq c (v.const_reduce mem (by simp [one, width]) dom (v.rational_base.div _))]
    exact d.trans le
  rw [InvertibleMatrixClass.map_matrixClass _ (Auto.mul_mem cm (Auto.inv_mem cm')), Auto.map_mul _ cm (Auto.inv_mem cm'), Auto.map_inv _ cm']
  refine main F' _ _ (e ▸ ⟨h.hom.field field, h.hom.emb.toPPoint.on field ((φ.emb w).toPPoint.on dom.1 o)⟩) ?_ (near b.mass cm dm) (near b'.mass cm' dm')
  obtain ⟨ψ, ψ', eq, -⟩ := div.exists_profiles
  have := ((eq ▸ div).hom (f z) dom.1).hom_refl k field
  rw [profile_eq_smul, profile_eq_smul, Level.scale_ofEquiv _ _ _ (.id _), show ⇑(w • ψ) - ⇑(w • ψ') = w • (⇑ψ - ⇑ψ') by ext; simp [z.le, mul_sub], eq, smul_inv_smul₀ z.ne'] at this
  exact e ▸ this.mono (by nlinarith) le

end View
end Base

variable {n : ℕ} {P : Type} [MulAction (FarGroup n) P] [Points (FarGroup n) P] {C : Curve Ω (FarGroup n) P} {v : C.Var} {k : Lin} [Tensor k]

structure Lens (φ : Base.Flow v) extends Base.View φ where
  ρ : Scalars n L
  thetas : height.HasThetas ρ
  free : Injective fun g : FarGroup n => g • var.base
  takes : hom.Takes v.base var.base
  tame (X : Ω.Sub Unit) : v.field X → ∀ ε > 0, ∃ Y s, dist Y X ≤ ε ∧ toView.Tame Y s

abbrev Lens.sight {φ : Base.Flow v} (h : Lens φ) (j : SitedFieldEmbedding k Ω) (c : ∀ ⦃ι : Type⦄ [Finite ι] (X : k.Sub ι), v.const (j X)) : Sight n k :=
  ⟨h.L, h.rationalConstantsEmbedding.after j c, h.ρ⟩

end Grand
