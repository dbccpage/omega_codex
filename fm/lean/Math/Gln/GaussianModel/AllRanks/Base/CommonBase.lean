import Gln.GaussianModel.AllRanks.Base.Main
import Gln.GaussianModel.AllRanks.Base.DegreeBoundVote
import Gln.GaussianModel.AllRanks.Descent.Models

namespace Grand
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Base

variable {Ω L : Lin} [Tensor Ω] [Complete Ω] [World L] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {v : C.Var}
  {ι B Λ : Type} [Finite ι] {φ : Base.Flow v} {𝓗 : Set (View φ)} {𝒮 : Set (Profile G)} {X : Ω.Sub ι} {s w : ℝ}

def General.HasKernels (H : General v L) (𝒮 : Set (Profile G)) : Prop := ∀ w > 0, ∀ s : Finset (Profile G), ↑s ⊆ 𝒮 → ∃ c, ∀ t > 0, ∀ δ > 0,
  ∃ T, Whole v (t * w) T ∧ ∀ ψ ∈ s, H.Size (T.K ((t • ψ).about v.base)) (t * c) δ ∧ H.Size (T.K ((t • ψ).about v.pt)) (t * c) δ

namespace Base

def Limit (𝓗 : Set (View φ)) (X : Ω.Sub ι) : Prop := ∀ ε > 0, ∃ Y, v.Subbundle₃ Y ∧ dist Y X ≤ ε ∧ ∀ h ∈ 𝓗, ∃ s, h.Tame Y s

variable (v) in
def AreKernels (𝒮 : Set (Profile G)) (T : B → Λ → Ω.Sub Unit) : Prop :=
  ∀ b, ∃ w U, Whole v w U ∧ ∀ l, ∃ ψ ∈ 𝒮, ∃ p : Bool, U.K (ψ.about (bif p then v.base else v.pt)) = T b l

def Flow.Generated (φ : Flow v) : Prop := ∃ (k : Lin) (_ : Tensor k) (j : SitedFieldEmbedding k Ω) (B Λ : Type) (T : B → Λ → Ω.Sub Unit),
  (∀ (ι : Type) [Finite ι] (X : k.Sub ι), φ.neutral (j X)) ∧ AreKernels v .univ T ∧ v.const ≤ invariants j T

structure View.Ready (h : View φ) (𝒮 : Set (Profile G)) [IsRich Ω] : Prop where
  takes {t : ℝ} (p : 0 < t) : (h.after p).Takes v.base h.var.base
  kernels : h.height.HasKernels 𝒮

variable [IsRich Ω]

namespace View
variable (h : View φ)

def tame : Class Ω where
  Mem X := ∃ s, h.Tame X s
  top := ⟨0, Class.top _, fun _ => by simpa using .top⟩
  inf := fun ⟨s, a⟩ ⟨s', b⟩ => ⟨s + s', v.Subbundle₃.inf a.1 b.1, fun p => by
    rw [← h.after_apply p, (h.after p).emb.map_inf a.1.1 b.1.1, mul_add, ← add_zero 0]; exact (a.2 p).inf (b.2 p)⟩
  map := fun ⟨s, a⟩ => ⟨s, v.Subbundle₃.map a.1, fun p => by rw [← h.after_apply p, (h.after p).emb.map_map _ a.1.1]; exact (a.2 p).map _⟩
  comap := fun ⟨s, a⟩ => ⟨s, v.Subbundle₃.comap a.1, fun p => by rw [← h.after_apply p, (h.after p).emb.map_comap _ a.1.1]; exact (a.2 p).comap _⟩

theorem tame_neutral (n : φ.neutral X) : h.Tame X 0 :=
  ⟨(v.const_iff.1 (φ.le_const n)).1, fun p => by rw [φ.emb_neutral p n, mul_zero]; exact .neutral (h.hom.const (φ.le_const n)) (h.neutral n)⟩

variable {h}

protected theorem Tame.perm (a : h.Tame X s) (g) : h.Tame (perm g X) s :=
  ⟨by simpa using a.1, fun p => by rw [← h.after_apply p, (h.after p).emb.map_perm _ a.1.1]; exact (a.2 p).perm g⟩

theorem Ready.vote_tame_coordInvariant_of_bounded (r : h.Ready 𝒮) {T : B → Λ → Ω.Sub Unit} (k : AreKernels v 𝒮 T) {e : Formula Ω B Λ ι} {u S R} (b : IsUniformDisjointLabel u S R) (m : u.In φ.neutral.toClass)
    (o : On S e.rel) (rel : h.Tame e.rel s) (bdl : v.Subbundle₃ (e.formulaMixtureVote u S (.id Ω) T)) : h.tame (e.formulaMixtureVote u S (.id Ω) T) := by
  classical
  choose w U whole ψ smooth p eT using k
  choose c good using fun a : e.Frames => r.kernels _ (whole (e.kind a)).pos (Finset.univ.image fun s => ψ (e.kind a) (e.label s)) (by simp [Set.range_subset_iff, smooth])
  refine ⟨s + ∑ i, c (e.frame i), bdl, fun {t} t0 => h.height.size_of_forall fun ε ε0 => ?_⟩
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt ε0 (Fintype.card e.Slots)
  choose V wholeV size using fun a => good a t t0 δ δ0
  have field (b l) : v.field (T b l) := by rw [← eT]; cases p b l; exacts [v.field_K (whole b).mem _, v.const_le ((whole b).mem.2 _)]
  obtain ⟨u', b', m', eu⟩ := exists_ballot (ι := ι) (k' := (neutralConstants h.height).toClass) b (h.after t0).emb m (φ.le_const.trans v.const_le) fun X n => by
    rw [h.after_apply, φ.emb_neutral t0 n]; exact ⟨h.hom.const (φ.le_const n), h.neutral n⟩
  let e' : Formula h.field e.Frames e.Slots ι := ⟨⟨e.Slots, e.Frames, e.frame, id, id⟩, (h.after t0).emb e.rel⟩
  have o' : On S e'.rel := (h.after t0).emb.on rel.1.1 o
  let T₁ (a : e.Frames) (i : e.Slots) := (h.after t0).emb (T (e.kind a) (e.label i))
  let T₂ (a : e.Frames) (i : e.Slots) := (V a).K ((t • ψ (e.kind a) (e.label i)).about (bif p (e.kind a) (e.label i) then h.var.base else h.var.pt))
  have alike (a) : Grand.Alike (T₁ a) (T₂ a) := by
    obtain ⟨U', mem, maps⟩ := h.exists_frame t0 (whole (e.kind a)).mem
    refine Grand.Alike.trans (.of_eq fun _ _ _ _ => congrArg _ (funext fun i => ?_)) (((Takes.whole ⟨mem, maps⟩ (whole _)).alike (wholeV a)).comp _)
    simp only [T₁, ← eT, ← level_profile t0]
    cases p ..
    exacts [maps.K _, ((r.takes t0).maps (whole _).mem mem maps).K _]
  obtain ⟨g, e₀, e₁, e₂⟩ := ((Formula.vote_eventually_mixture_eq_eval b.shared o (.id Ω) u T).and <| (Formula.vote_eventually_mixture_eq_eval b.shared o' (.id _) u' T₁).and
    (Formula.vote_eventually_mixture_eq_eval b.shared o' (.id _) u' T₂)).exists
  have copy (i) := v.field.perm_mem (g (e.frame i)) (field (e.kind (e.frame i)) (e.label i))
  have eval : (h.after t0).emb (e.eval (.id Ω) T g) = e'.eval (.id _) T₁ g := by
    refine ((h.after t0).emb.map_relImage rel.1.1 (v.field.directSumSub_mem copy)).trans (congrArg _ ?_)
    simp only [Layout.input, spread, directSumSub₂]
    rw [(h.after t0).emb.map_reindex _ (v.field.pi copy), (h.after t0).emb.map_pi copy]
    congr 2
    exact funext fun i => (h.after t0).emb.map_perm _ (field _ _)
  have key : (h.after t0).emb (e.formulaMixtureVote u S (.id Ω) T) = subspaceMixtureVote u' S (e'.eval (.id _) T₂ g) := (congrArg _ e₀).trans <|
    (eu _ (v.field.relImage rel.1.1 (v.field.directSumSub_mem copy))).trans <| (congrArg _ eval).trans <| e₁.symm.trans <| (Formula.vote_mixture_eq_of_alike b' o' alike).trans e₂
  rw [← h.after_apply t0, key]
  refine (vote_size_coordInvariant b' m' (fun _ _ _ x => x.1) (fun _ x => x.2) ((rel.2 t0).relImage ((General.Size.pi (s := fun i => t * c (e.frame i)) (δ := fun _ => δ)
    fun i => General.Size.perm (show h.height.Size (T₂ (e.frame i) i) _ _ from ?_) _).reindex _))).mono (by rw [← Finset.mul_sum]; linarith) (by simpa using small.le)
  have := size (e.frame i) _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  simp only [T₂]
  cases p ..
  exacts [this.2, this.1]

end View

variable (𝓗) in
def limits : SubField Ω where
  Mem := Limit 𝓗
  top ε p := ⟨⊤, Class.top _, by simpa using p.le, fun h _ => h.tame.top⟩
  inf a b ε p := let ⟨_, x, d, s⟩ := a _ (half_pos p); let ⟨_, y, e, t⟩ := b _ (half_pos p)
    ⟨_, v.Subbundle₃.inf x y, (dist_inf_inf ..).trans (by linarith), fun h m => h.tame.inf (s h m) (t h m)⟩
  map a ε p := let ⟨_, x, d, s⟩ := a ε p; ⟨_, v.Subbundle₃.map x, (dist_map_le ..).trans d, fun h m => h.tame.map (s h m)⟩
  comap a ε p := let ⟨_, x, d, s⟩ := a ε p; ⟨_, v.Subbundle₃.comap x, (dist_comap_le ..).trans d, fun h m => h.tame.comap (s h m)⟩
  closed ι _ := isClosed_of_closure_subset fun X h ε p => by
    obtain ⟨Y, y, d⟩ := Metric.mem_closure_iff.1 h _ (half_pos p)
    exact (y _ (half_pos p)).imp fun Z z => ⟨z.1, by linarith [dist_triangle_right Z X Y, z.2.1], z.2.2⟩
  perm_mem g _ a ε p := let ⟨Y, x, d, s⟩ := a ε p; ⟨perm g Y, by simpa, by simpa, fun h m => (s h m).imp fun _ t => t.perm g⟩

theorem AreKernels.aux_of_areKernels {T : B → Λ → Ω.Sub Unit} (k : AreKernels v 𝒮 T) (b l) : v.Subbundle₃ (T b l) := by
  obtain ⟨w, U, h, k⟩ := k b
  obtain ⟨ψ, -, _ | _, e⟩ := k l <;> rw [← e]
  exacts [v.subbundle_kernel h.mem ψ, (v.const_iff.1 (h.mem.2 ψ)).1]

theorem invariants_step {T : Frame Ω G P} {A : Ω.Sub Unit} (h : Whole v w T) (a : v.dom T A) :
    invariants v.const.incl (fun (_ : Unit) (l : Profile G × Bool) => T.K (l.1.about (bif l.2 then v.base else v.pt))) (v.step A w) := fun ε p => by
  have w0 := h.pos
  obtain ⟨M, M0, large⟩ : ∃ M > 0, M⁻¹ = ε / 2 := ⟨_, by positivity, inv_inv _⟩
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt (half_pos p) (6 * (M + 1))
  obtain ⟨α, near, pos, one⟩ := (((v.tendsto_dist_step h.mem a).eventually_le_const (div_pos η0 w0)).and <|
    thin_mass_pos.and (tendsto_mass_thin.eventually_le_const w0)).exists
  obtain ⟨r, r0, r1, mass⟩ : ∃ r > 0, r ≤ 1 ∧ α.mass = r * w := ⟨_, div_pos pos w0, (div_le_one w0).2 one, by field_simp⟩
  obtain ⟨n, ψ, y, ry, h₁, h₂⟩ := h.exists_orbit_points_exc_le a (mul_pos η0 r0)
  choose X eX using fun j => v.const.exists_incl (v.const_val (ry j) a.1)
  simp only [Frame.mark, pow_unit, h.top, inf_top_eq, h.width, div_le_iff₀ pos] at near
  rw [mass, show η / w * (r * w) = η * r by field_simp] at near
  refine ⟨_, (Descent.gap_copies (e := Descent.jetFormula () (fun j : Fin n => (ψ j, true)) (X ·) (α, false)) (r := 1 - r) (η := 3 * (η * r)) (by linarith) (by linarith)
    (fun S c => ?_) ⌈M / r⌉₊).trans_lt ?_⟩
  · obtain ⟨U, lU, cU, o⟩ := On.exists_countable a.2
    filter_upwards [eventually_isFresh ((c.union cU).union T.countable)] with g f
    have d := Set.disjoint_union_left.1 ((f.disjoint ()).mono Set.subset_union_left (Set.image_mono Set.subset_union_right))
    obtain ⟨τ, e, e'⟩ := Site.exists_glue₂ cU T.countable 1 (g ()) (Set.subset_compl_iff_disjoint_right.1 lU) (by simpa using d.2)
    refine ⟨perm (g ()) (T.K (α.about v.pt)), On.compl (On.image (T.on_K _) _) d.1, ?_, ?_⟩
    · rw [Emb.rk_eq, T.rk_K_of_le (by simpa [h.width]), h.unit, h.width, α.mass_about, mass]; field_simp
    have le : dist (((Finset.range n).inf fun j => T.K ((ψ j).about v.base) ⊔ v.val (y j) A) ⊔ T.K (α.about v.pt)) (T.K (α.about v.pt) ⊔ v.step A w) ≤ 3 * (η * r) := by
      grw [dist_triangle _ (v.Γ T A ⊔ T.K (α.about v.pt)), near, dist_sup_sup, dist_self, dist_eq_excess_add_excess]
      linarith [h₂ T h a.2]
    rw [← (perm τ).dist_eq, ← Finset.image_fin_univ, Finset.inf_image] at le
    simpa only [Descent.eval_jetFormula, eX, Hom.map_sup, Hom.map_finsetInf, On.congr (T.on_K _) e', On.fixed ((v.val _).on a.1 o) e, On.fixed (v.on_step a.1 o w) e,
      Function.comp_def, Bool.cond_true, Bool.cond_false] using le
  · have lo := (div_le_iff₀ r0).1 (Nat.le_ceil (M / r))
    have hi : ⌈M / r⌉₊ * r ≤ M + 1 := by linear_combination r * (Nat.ceil_lt_add_one (div_pos M0 r0).le).le + r1 + div_mul_cancel₀ M r0.ne'
    have : (1 - r) ^ ⌈M / r⌉₊ ≤ M⁻¹ := by
      refine (pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg r) _).trans ?_
      rw [← Real.exp_nat_mul, mul_neg, Real.exp_neg]
      exact inv_anti₀ M0 (by linarith [Real.add_one_le_exp (⌈M / r⌉₊ * r)])
    linear_combination this + large + 6 * η * hi + small

variable (dense : ∀ ψ : Profile G, ∀ ε > 0, ∃ χ ∈ 𝒮, (ψ - χ).mass + (χ - ψ).mass ≤ ε) (ready : ∀ h ∈ 𝓗, h.Ready 𝒮)
include dense ready

theorem invariants_le_limits {k : Lin} [Tensor k] {j : SitedFieldEmbedding k Ω} {T : B → Λ → Ω.Sub Unit} (coeff : ∀ (ι : Type) [Finite ι] (X : k.Sub ι), Limit 𝓗 (j X))
    (kernels : AreKernels v .univ T) : invariants j T ≤ limits 𝓗 := fun ι _ X x ε p => by
  have q := div_pos p three_pos
  obtain ⟨e, gap⟩ := x _ q
  obtain ⟨rel, bdl, d, tame⟩ := coeff _ e.rel _ q
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt q (Fintype.card e.Slots)
  obtain ⟨T', smooth, near⟩ : ∃ T' : B → Λ → Ω.Sub Unit, AreKernels v 𝒮 T' ∧ ∀ b l, dist (T b l) (T' b l) ≤ δ := by
    choose w U whole ψ _ p e using kernels
    choose χ m d using fun b l => dense (ψ b l) _ (div_pos δ0 (U b).unit_pos)
    exact ⟨_, fun b => ⟨_, _, whole b, fun l => ⟨_, m b l, p b l, rfl⟩⟩, fun b l => e b l ▸ ((U b).dist_K_about_le ..).trans ((le_div_iff₀' (U b).unit_pos).1 (d b l))⟩
  obtain ⟨S, c, oX, o⟩ := Site.exists_large ((eventually_on X).and (eventually_on rel))
  obtain ⟨u, R, b, m⟩ := exists_isUniformDisjointLabel φ.rich.packings c
  let e' : Formula Ω B Λ ι := ⟨e.toLayout, rel⟩
  obtain ⟨g, e₁, e₂⟩ := ((e.eventually_gap j T X).and (Formula.vote_eventually_mixture_eq_eval (e := e') c o (.id Ω) u T')).exists
  have fin : v.Subbundle₃ (e'.formulaMixtureVote u S (.id Ω) T') :=
    e₂ ▸ vote_bounded_coordInvariant b (fun V => φ.le_const (m V)) (v.Subbundle₃.relImage bdl (v.Subbundle₃.directSumSub_mem fun _ => (v.subbundle_perm _).2 (smooth.aux_of_areKernels ..)))
  refine ⟨_, fin, ?_, fun h mem => let ⟨_, t⟩ := tame h mem; (ready h mem).vote_tame_coordInvariant_of_bounded smooth (e := e') b m o t fin⟩
  have le : dist (e.eval j T g) (e'.eval (.id Ω) T' g) ≤ ε / 3 + Fintype.card e.Slots * δ := (dist_relImage ..).trans (add_le_add (dist_comm rel _ ▸ d)
    (by simpa [spread, e'] using Finset.sum_le_card_nsmul Finset.univ _ δ fun i _ => near (e.kind (e.frame i)) (e.label i)))
  have := b.dist_subspaceMixtureVote_le X (e'.eval (.id Ω) T' g)
  rw [b.vote_mixture_eq_self_of_on oX] at this
  rw [e₂, dist_comm]
  exact this.trans (by linarith [dist_triangle X (e.eval j T g) (e'.eval (.id Ω) T' g)])

theorem Flow.Generated.limit (gen : φ.Generated) (full : C.IsFull) (A : Ω.Sub Unit) (a : v.field A) : Limit 𝓗 A := by
  obtain ⟨k, _, j, B, Λ, T, n, kernels, le⟩ := gen
  replace le := le.trans (invariants_le_limits dense ready (fun ι _ X ε p => ⟨j X, (v.const_iff.1 (φ.le_const (n ι X))).1, by simpa using p.le,
    fun h _ => ⟨0, h.tame_neutral (n ι X)⟩⟩) kernels)
  refine ((limits 𝓗).closed Unit).closure_subset (Metric.mem_closure_iff.2 fun ε p => (v.exists_subbundle_dist_lt₃ a p).imp fun A => And.imp_left fun a => ?_)
  refine ((limits 𝓗).closed Unit).mem_of_tendsto (v.tendsto_step a) ((eventually_gt_atTop 0).mono fun w p => ?_)
  obtain ⟨S, c, o⟩ := exists_on A
  obtain ⟨T, h, d⟩ := exists_whole (v := v) full p c
  exact invariants_le_limits dense ready (fun _ _ X => le (v.const.incl_mem X)) (fun _ => ⟨w, T, h, fun l => ⟨_, trivial, _, rfl⟩⟩) (invariants_step h ⟨a.1, On.compl o d⟩)

end Base
end Grand
