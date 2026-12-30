import Gln.GaussianModel.Foundations.Nullstellensatz.Shadow.Defs
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

noncomputable section
namespace FiniteCoverTheory.ApproximateModules
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz GaussianFoundations.Flag Set Equiv

variable {K L : Lin} [Tensor K] [Tensor L] {J J' κ : Type} [Fintype κ] {R S T : Set Site} {X Z : L.Sub Unit} {g : Perm Site} {b c : ℝ}

theorem bound_of_lattice [Complete L] {P : L.Sub Unit → Prop} (lat : IsLat P) (cl : IsClosed {X | P X}) (s : S.Countable)
    (inv : ∀ g X, (∀ s ∈ S, g s = s) → P X → P (perm g X)) (o : On S Z) {C : κ → L.Sub Unit} (p : ∀ k, P (C k))
    (h : ∀ Z, P Z → On S Z → ∑ k, rk (C k ⊓ Z) ≤ c * rk Z + b) : ∑ k, rk (C k ⊓ Z) ≤ c * rk Z + b := by
  have su := supermodular_meanOn (Shadow.lawSupportedIn_ind Z)
  obtain ⟨z, hz⟩ := su.exists_shadow lat cl
  have oz (t) : On S (z t) := (on_iff s).2 fun g f => by
    refine DFunLike.congr_fun ((hz.map (Map.isEmb_ofEmb (perm g)) (fun Y => ⟨fun y => ?_, ?_⟩) fun X => ?_).unique hz) t
    · exact ⟨perm g⁻¹ Y, inv _ _ (fun s m => by rw [Perm.inv_eq_iff_eq, f s m]) y, perm_perm_inv g Y⟩
    · rintro ⟨X, x, rfl⟩; exact inv g X f x
    · simpa [On.fixed o f] using (perm g).rk_eq (Z ⊓ X)
  have sc := lawSupportedIn_Icc_iff.1 (hz.lawSupportedIn_of_supermodular lat su)
  have := (Integrates.sum .univ fun k => z.integrates_meanOn (C k)).le
    ((z.integrates_mean.mul c).add ((const 1 : RankOneConstantFlag L).integrates_mean.mul b)) fun t => by
      rcases le_or_gt t 0 with l | l
      · simp [top_unique (sc.1.ge.trans (z.antitone l)), l, l.trans zero_le_one, const_apply]
      rcases le_or_gt t 1 with k | k
      · simpa [l.not_ge, k, const_apply, inf_comm] using h _ (hz.mem t) (oz t)
      · simp [sc.2 t k, l.not_ge, k.not_ge, const_apply]
  refine (Finset.sum_le_sum fun k _ => ?_).trans (this.trans (by simp [hz.mean_eq]))
  simpa [inf_comm] using hz.le (p k)

theorem bound_ext [Complete K] [Complete L] (j : SitedFieldEmbedding K L) {Y : K.Sub Unit} (h : ∀ Z, On S Z → rk (Y ⊓ Z) ≤ c * rk Z + b) (o : On S Z) :
    rk (j Y ⊓ Z) ≤ c * rk Z + b := by
  obtain ⟨S', l, s, o⟩ := On.exists_countable o
  have := bound_of_lattice (κ := Unit) (P := fun X => j.range X) (c := c) (b := b) (C := fun _ => j Y)
    ⟨Class.bot _, Class.top _, Class.inf _, Class.sup _⟩ (j.range.closed Unit) s (fun g _ _ => j.range.perm_mem g) o (fun _ => ⟨Y, trivial, rfl⟩) (by
      rintro _ ⟨Z, -, rfl⟩ o
      simpa [← Hom.map_inf] using h Z (On.mono (j.on_iff.1 o) l))
  simpa using this

structure Members (R T : Set Site) (Y : J → L.Sub Unit) : Prop where
  space : R.Countable
  spin : T.Countable
  disjoint : Disjoint R T
  lies (a) : On (R ∪ T) (Y a)
  thin (a) {X} : On Tᶜ X → rk (Y a ⊓ X) ≤ rk (Y a) * rk X
  comm (a b) {g : Perm Site} : (∀ s ∈ R, g s = s) → Disjoint T (g '' T) → rk (Y a) * rk (Y b) ≤ rk (Y a ⊓ perm g (Y b))

structure Submod (T : Set Site) (Y : J → L.Sub Unit) (X : L.Sub Unit) : Prop where
  lies : On Tᶜ X
  le (a) : rk (Y a) * rk X ≤ rk (Y a ⊓ X)

structure IsExpr (R T : Set Site) (Y : J → L.Sub Unit) (C : L.Sub Unit) : Prop where
  lies : On (R ∪ T) C
  copy {g : Perm Site} : (∀ s ∈ R, g s = s) → Disjoint T (g '' T) → Submod T Y (perm g C)

variable {Y : J → L.Sub Unit}

theorem submod_image {Y : J → K.Sub Unit} {X} (j : SitedFieldEmbedding K L) : Submod T (fun a => j (Y a)) (j X) ↔ Submod T Y X :=
  ⟨fun h => ⟨j.on_iff.1 h.1, fun a => by simpa [← Hom.map_inf] using h.2 a⟩, fun h => ⟨j.on h.1, fun a => by simpa [← Hom.map_inf] using h.2 a⟩⟩

theorem Submod.comp (h : Submod T Y X) (f : J' → J) : Submod T (fun a => Y (f a)) X := ⟨h.1, fun _ => h.2 _⟩

theorem isClosed_submod : IsClosed {X | Submod T Y X} := by
  convert (On.closed Tᶜ Unit).inter (isClosed_iInter fun a => isClosed_le (f := fun X => rk (Y a) * rk X) (g := fun X => rk (Y a ⊓ X))
    (by fun_prop) (by fun_prop))
  ext X; exact ⟨fun h => ⟨h.1, mem_iInter.2 h.2⟩, fun h => ⟨h.1, mem_iInter.1 h.2⟩⟩

namespace Members
variable (h : Members R T Y)
include h

theorem comp (f : J' → J) : Members R T fun a => Y (f a) := ⟨h.1, h.2, h.3, fun _ => h.lies _, fun _ => h.thin _, fun _ _ => h.comm _ _⟩

theorem mono (l : R ⊆ S) (s : S.Countable) (d : Disjoint S T) : Members S T Y :=
  ⟨s, h.2, d, fun a => On.mono (h.lies a) (by gcongr), h.thin, fun a b _ f => h.comm a b fun s m => f s (l m)⟩

theorem rk_inf (x : Submod T Y X) (a) : rk (Y a ⊓ X) = rk (Y a) * rk X := (h.thin a x.1).antisymm (x.2 a)

theorem isLat : IsLat (Submod T Y) := by
  have k {X Z} (x : Submod T Y X) (z : Submod T Y Z) (a) :
      rk (Y a) * rk (X ⊓ Z) ≤ rk (Y a ⊓ (X ⊓ Z)) ∧ rk (Y a) * rk (X ⊔ Z) ≤ rk (Y a ⊓ (X ⊔ Z)) := by
    have s := Shadow.meanOn_add_le (ind (Y a)) X Z
    simp only [meanOn_ind] at s
    have e := congr(rk (Y a) * $(rk_sup_add_inf X Z))
    have := h.thin a (Class.inf _ x.1 z.1); have := h.thin a (Class.sup _ x.1 z.1)
    constructor <;> linarith [x.2 a, z.2 a]
  exact ⟨⟨Class.bot _, by simp [rk_bot]⟩, ⟨Class.top _, by simp⟩, fun x z => ⟨Class.inf _ x.1 z.1, fun a => (k x z a).1⟩,
    fun x z => ⟨Class.sup _ x.1 z.1, fun a => (k x z a).2⟩⟩

theorem isLat_expr : IsLat (IsExpr R T Y) :=
  ⟨⟨Class.bot _, fun _ _ => by simpa using h.isLat.bot⟩, ⟨Class.top _, fun _ _ => by simpa using h.isLat.top⟩,
    fun x z => ⟨Class.inf _ x.1 z.1, fun f d => by simpa using h.isLat.inf (x.2 f d) (z.2 f d)⟩,
    fun x z => ⟨Class.sup _ x.1 z.1, fun f d => by simpa using h.isLat.sup (x.2 f d) (z.2 f d)⟩⟩

theorem expr_member (b) : IsExpr R T Y (Y b) := ⟨h.lies b, fun f d =>
  ⟨On.mono (On.copy (h.lies b) f) (union_subset h.disjoint.subset_compl_right d.subset_compl_left), fun a => by simpa using h.comm a b f d⟩⟩

theorem expr_spin (o : On T X) : IsExpr R T Y X := ⟨On.inr o, fun {g} f d => ⟨On.compl (On.image o g) d, fun a => by
  refine (Indep.rk_inf (On.indep (h.lies a) (On.image o g) (.union_left ?_ d))).ge
  rw [← Site.image_of_fix f]; exact (disjoint_image_iff g.injective).2 h.disjoint⟩⟩

omit h in
theorem _root_.FiniteCoverTheory.ApproximateModules.Submod.expr (x : Submod T Y X) (o : On R X) : IsExpr R T Y X := ⟨On.inl o, fun f _ => by rwa [On.fixed o f]⟩

theorem bound [Complete L] {C : κ → L.Sub Unit} (e : ∀ k, IsExpr R T Y (C k)) (s : S.Countable) (l : R ⊆ S) (d : Disjoint S T) (o : On S Z)
    (k : ∀ Z, Submod T Y Z → On S Z → ∑ k, rk (C k ⊓ Z) ≤ c * rk Z + b) : ∑ k, rk (C k ⊓ Z) ≤ c * rk Z + b := by
  obtain ⟨g, f, dg⟩ := exists_copy s h.spin h.spin d
  have q {Z : L.Sub Unit} (o : On S Z) (k) : rk (perm g (C k) ⊓ Z) = rk (C k ⊓ Z) := by simpa [On.fixed o f] using (perm g).rk_eq (C k ⊓ Z)
  simp only [← q o]
  refine bound_of_lattice h.isLat isClosed_submod (s.union h.spin) (fun g X f x => ⟨?_, fun a => ?_⟩) (On.inl o)
    (fun k => (e k).copy (fun s m => f s (l m)) dg) fun Z z o => ?_
  · refine On.mono (On.image x.1 g) ?_
    rw [g.image_compl, Site.image_of_fix fun s m => f s (.inr m)]
  · have := (perm g).rk_eq (Y a ⊓ X)
    rw [Hom.map_inf, On.fixed (h.lies a) fun s m => f s (m.imp_left (l ·))] at this
    simpa [this] using x.2 a
  · have o : On S Z := On.mono (On.inter o z.1) (by grind)
    simpa only [q o] using k Z z o

end Members

theorem Members.image [Complete K] [Complete L] {Y : J → K.Sub Unit} (h : Members R T Y) (j : SitedFieldEmbedding K L) : Members R T fun a => j (Y a) :=
  ⟨h.1, h.2, h.3, fun a => j.on (h.lies a),
    fun a _ o => by simpa using bound_ext j (Y := Y a) (c := rk (Y a)) (b := 0) (fun Z o => by simpa using h.thin a o) o,
    fun a b g f d => by simpa [← SitedFieldEmbedding.map_perm, ← Hom.map_inf] using h.comm a b f d⟩

end FiniteCoverTheory.ApproximateModules
