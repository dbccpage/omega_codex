import Gln.GaussianModel.AllRanks.Weight.Defs
import Gln.GaussianModel.AllRanks.Weight.Points.Reduction
import Gln.GaussianModel.AllRanks.Weight.Quotient
import Gln.GaussianModel.MaassForms.Curve.ChineseRemainder

noncomputable section

namespace Grand

open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois QuaternionForms Filter Topology
open Maass (HaarGroup PPoint Profile)

variable {k Ω : Lin} [Tensor k] [Complete k] [Tensor Ω] {E E' E'' ι : Type} [VField E] [VField E'] [VField E''] [Finite ι] {G : HaarGroup}

theorem abs_lenQuot_sub_le (s : ℝ) (X Y : (lin E).Sub Unit) (a : E) : |lenQuot s X a - lenQuot s Y a| ≤ |s| * dist X Y := by
  obtain l | l := le_total s 0
  · simp only [lenQuot_of_nonpos l, sub_self, abs_zero]; positivity
  rw [abs_of_nonneg l, abs_le, dist_eq_excess_add_excess]
  constructor <;> nlinarith [lenQuot_le_lenQuot_add_mul_exc l X Y a, lenQuot_le_lenQuot_add_mul_exc l Y X a, exc_nonneg X Y, exc_nonneg Y X]

theorem continuous_lenQuot_left (s : ℝ) (a : E) : Continuous (lenQuot s · a) :=
  (LipschitzWith.of_dist_le' fun X Y => abs_lenQuot_sub_le s X Y a).continuous

namespace FunField

section
variable (F : FunField k G)

theorem const_eq : F.var.const = F.emb.range := SubField.ext fun _ _ _ => by simp [F.const_iff]

theorem exists_down : ∃ σ : PartialFieldEmb F.var.const k, ∀ {ι : Type} [Finite ι] (X : k.Sub ι), σ (F.emb X) = X := by
  rw [F.const_eq]; exact ⟨F.emb.invOn, by simp⟩

def down : PartialFieldEmb F.var.const k := F.exists_down.choose

@[simp] theorem down_emb (X : k.Sub ι) : F.down (F.emb X) = X := F.exists_down.choose_spec X

theorem emb_down {A : F.K.Sub ι} (c : F.var.const A) : F.emb (F.down A) = A := by obtain ⟨X, rfl⟩ := F.const_iff.1 c; simp

variable {F} {x y : Point F.K Ω} {j : SitedFieldEmbedding k Ω}

variable (F j) in
def constEmb : PartialFieldEmb F.var.const Ω := (j.toPartialFieldEmb ⊤).comp F.down fun _ _ _ _ => trivial

@[simp] theorem constEmb_apply (A : F.K.Sub ι) : F.constEmb j A = j (F.down A) := rfl

theorem extends_of_over (h : x.Over F.emb j) : (x.toPPoint F.var.field).Extends (F.constEmb j) :=
  ⟨F.var.const_le, fun c => by obtain ⟨X, rfl⟩ := F.const_iff.1 c; simp [h.eq]⟩

theorem point_ext (h : x.Over F.emb j) (h' : y.Over F.emb j) (e : ∀ B : F.K.Sub Unit, x B = y B) (B : F.K.Sub ι) : x B = y B :=
  let ⟨_, m, w, _⟩ := F.var.exists_frame 1 Set.countable_empty
  F.var.eq_of_K m (w ▸ one_pos) (extends_of_over h) (extends_of_over h') (fun _ => e _) (F.field B)

variable (F) in
structure Aut where
  emb : SitedFieldEmbedding F.K F.K
  const {ι : Type} [Finite ι] (X : k.Sub ι) : emb (F.emb X) = F.emb X
  bdl {B : F.K.Sub Unit} : F.var.Subbundle₃ B → F.var.Subbundle₃ (emb B)
  ht (B : F.K.Sub Unit) : F.var.ht (emb B) = F.var.ht B

attribute [simp] Aut.const Aut.ht

end

variable {F : FunField (lin E) G}

namespace VPoint

variable (x : F.VPoint E') {T : Maass.Frame F.K G F.P} {ψ φ : Profile G}

theorem «over» : x.pt.Over F.emb (linEmb x.hom.toOpHom) := ⟨x.pt_emb⟩

abbrev pp : PPoint F.var.field (lin E') := x.pt.toPPoint _

theorem «extends» : x.pp.Extends (F.constEmb (linEmb x.hom.toOpHom)) := extends_of_over x.over

theorem pt_const {A : F.K.Sub ι} (c : F.var.const A) : x.pt A = linEmb x.hom.toOpHom (F.down A) := x.extends.eq c

@[simps] def push (j : E' →ᵥ E'') : F.VPoint E'' :=
  ⟨j.comp x.hom, (linEmb j.toOpHom).toPoint.comp x.pt, fun X => by simp [ValuedFieldHom.comp, linEmb_comp]⟩

@[simp] theorem space_push (j : E' →ᵥ E'') : (x.push j).space = x.space := by ext; simp

theorem space_eq_iff {z : F.VPoint E} (i : z.hom = .id E) : x.space = z.space ↔ ∀ (ι : Type) [Finite ι] (B : F.K.Sub ι), x.pt B = x.pt (F.emb (z.pt B)) := by
  refine ⟨fun h ι _ B => ?_, fun h => by ext s B a; simp [h _ B, i]⟩
  rw [x.pt_emb]
  refine point_ext (y := (z.push x.hom).pt) x.over ⟨fun X => by rw [pt_emb, push_hom, i]; rfl⟩ (fun B => (eq_of_le_of_rk_le ?_ (by simp)).symm) B
  obtain ⟨e, p, -, r⟩ := exists_int_idem (z.pt B)
  have k := rksQuot_eq_of_lenQuot (X := x.pt B) (Y := z.pt B) (a := x.hom e) (by simpa) p fun s => by
    simpa [i] using congrArg (·.lenQuot s B (.mk e p)) h
  have := tendsto_rksQuot (x.pt B) (x.hom e)
  simp only [k, rksQuot_of_le r.le, tendsto_const_nhds_iff] at this
  simpa [← r] using excess_eq_zero₂.1 this.symm

def K (T : Maass.Frame F.K G F.P) (ψ : Profile G) : (lin E').Sub Unit := x.pt (T.K (ψ.about F.var.pt))

theorem K_zero : x.K T 0 = x.pt (T.K 0) := by simp [K]
theorem K_anti (l : ψ ≤ φ) : x.K T φ ≤ x.K T ψ := x.pt.mono (by gcongr)
theorem K_le (ψ) : x.K T ψ ≤ x.pt (T.K 0) := x.pt.mono (T.K_le _)
theorem on_K (ψ) : On T.sites (x.K T ψ) := x.pt.on (T.on_K _)
theorem rk_K (ψ) : rk (x.K T ψ) = T.unit * max (T.width - ψ.mass) 0 := by simp [K, T.rk_K]
theorem K_move (g ψ) : x.K (T.move g) ψ = perm g (x.K T ψ) := by simp [K]

end VPoint

@[simps] def cell {T : Maass.Frame F.K G F.P} (m : T ∈ F.var.frames) {ψ : Profile G} (p : 0 < ψ.mass) (l : ψ.mass ≤ T.width) : F.System :=
  ⟨F.down (T.K 0), _, F.var.subbundle_kernel m ψ, by
    rw [F.emb_down (F.var.const_K_zero m)]
    exact (T.K_le _).lt_of_ne fun e => by simpa [T.rk_K, l, p.le.trans l, p.ne', T.unit_pos.ne'] using congrArg rk e⟩

theorem cell_unit {T : Maass.Frame F.K G F.P} (m : T ∈ F.var.frames) {ψ : Profile G} (p l) : (cell m (ψ := ψ) p l).unit = T.unit * ψ.mass := by
  simp [System.unit, F.down.rk_eq (F.var.const_K_zero m), T.rk_K, l, p.le.trans l]; ring

section
variable (p : PPoint F.var.field F.K) (f : p.Fixes F.var.const) (c : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : F.K.Sub ι⦄, F.var.field X → F.var.const (p X))

@[simps hom] def rational : F.VPoint E :=
  ⟨.id E, (F.down.toPPoint.comp p c).after (.id _) fun _ _ X => F.field X, fun X =>
    (congrArg (F.down ·) (f.eq (F.const_emb X))).trans (by simp [ValuedFieldHom.id])⟩

theorem emb_rational (B : F.K.Sub ι) : F.emb ((rational p f c).pt B) = p B := F.emb_down (c (F.field B))

end

theorem Space.exists_ne {x y : F.Space} (n : x ≠ y) : ∃ b : F.Capped, F.cappedLattices.basic b x ≠ F.cappedLattices.basic b y := by
  contrapose! n
  ext s B a
  obtain ⟨_, _, x, rfl⟩ := x.exists_point
  obtain ⟨_, _, y, rfl⟩ := y.exists_point
  obtain l | l := le_or_gt s 0
  · simp [lenQuot_of_nonpos l]
  refine (isClosed_eq ((continuous_lenQuot_left s (x.hom a)).comp x.pt.continuous) ((continuous_lenQuot_left s (y.hom a)).comp y.pt.continuous)
    ).closure_subset_iff (s := {B | F.var.Subbundle₃ B}).2 (fun B b => ?_) (Metric.mem_closure_iff.2 fun _ => F.var.exists_subbundle_dist_lt₃ (F.field B))
  obtain rfl | t := eq_or_ne B ⊤
  · simp [Grand.lenQuot, rksQuot_of_le]
  let S : F.System := ⟨⊤, B, b, by simpa [lt_top_iff_ne_top]⟩
  simpa [System.exponent_apply, S.unit_pos.ne'] using n ⟨S, a, s, le_top, l⟩

namespace Aut

variable (σ : F.Aut)

@[simps] def point (x : F.VPoint E') : F.VPoint E' := ⟨x.hom, x.pt.comp σ.emb.toPoint, by simp⟩

def space : C(F.Space, F.Space) :=
  ⟨fun x => ⟨fun s B => x.lenQuot s (σ.emb B), let ⟨_, _, y, h⟩ := x.out; ⟨_, _, σ.point y, fun _ _ => h _ _⟩⟩,
    continuous_induced_rng.2 (by dsimp only [Function.comp_def]; exact continuous_pi fun _ => continuous_pi fun _ => continuous_pi fun _ => by fun_prop)⟩

@[simp] theorem lenQuot_space (x s B a) : (σ.space x).lenQuot s B a = x.lenQuot s (σ.emb B) a := rfl

theorem space_point (x : F.VPoint E') : (σ.point x).space = σ.space x.space := rfl

@[simps] def system (S : F.System) : F.System := ⟨S.N, σ.emb S.B, σ.bdl S.bdl, by
  rw [← σ.const, lt_iff_le_not_ge, Emb.le_iff, Emb.le_iff]; exact lt_iff_le_not_ge.1 S.lt⟩

@[simp] theorem system_unit (S) : (σ.system S).unit = S.unit := by simp [System.unit]
@[simp] theorem system_deg (S) : (σ.system S).deg = S.deg := by simp [System.deg]

theorem system_injective : Function.Injective σ.system := fun _ _ => by simp [System.ext_iff]

@[simp] theorem system_exponent (S a η) : (σ.system S).exponent a η = (S.exponent a η).comp σ.space := by ext; simp [System.exponent_apply]

theorem zeros {S : F.System} {Y m D} (h : S.Zeros Y m D) : (σ.system S).Zeros Y m D := ⟨h.const, h.le, h.nonneg, fun o b y d n i => by
  have := h.ht_le o (σ.emb.on_iff.1 b) y d n i
  rw [← σ.ht] at this
  simpa using this⟩

@[simps] def capped (b : F.Capped) : F.Capped := { b with sys := σ.system b.sys }

theorem respects (s) : ∃ t, F.cappedLattices.degree t = F.cappedLattices.degree s ∧
    ∀ u : F.Weight, u.sys = s → ∃ w : F.Weight, w.sys = t ∧ w.fn = u.fn.comp σ.space ∧ ∀ Z, u.trap Z ≤ w.trap (σ.space ⁻¹' Z) := by
  refine ⟨s.mapDomain σ.system, by simp [CappedLatticeSystems.degree, Function.comp_def], ?_⟩
  rintro ⟨s, f, t, h⟩ rfl
  dsimp only
  induction h with
  | plain s c => exact ⟨F.cappedLattices.plain _ c, rfl, rfl, fun _ => le_rfl⟩
  | basic b =>
    refine ⟨F.cappedLattices.basic (σ.capped b), by simp, by simp, fun Z => csSup_le_csSup (Capped.bddAbove ..) (Set.insert_nonempty ..) ?_⟩
    exact Set.insert_subset_insert fun _ ⟨Y, m, D, τ, z, y, p, s, e⟩ => ⟨Y, m, D, τ, σ.zeros z, y, p, fun x h => s (by simpa using h), e⟩
  | add _ _ a b =>
    obtain ⟨u, p, q, r⟩ := a; obtain ⟨w, p', q', r'⟩ := b
    exact ⟨u + w, by simp [p, p', Finsupp.mapDomain_add], by simp [q, q'], fun Z => add_le_add (r Z) (r' Z)⟩
  | smul c _ a =>
    obtain ⟨u, p, q, r⟩ := a
    exact ⟨c • u, by simp [p, Finsupp.mapDomain_smul], by rw [CappedLatticeSystems.Weight.smul_fn, q]; rfl, fun Z => mul_le_mul_of_nonneg_left (r Z) c.2⟩
  | inf _ _ a b =>
    obtain ⟨u, p, q, r⟩ := a; obtain ⟨w, p', q', r'⟩ := b
    have k {t} {u : F.Weight} (r : ∀ Z, t Z ≤ u.trap (σ.space ⁻¹' Z)) (f g Z) :
        CappedLatticeSystems.minTrap f g t Z ≤ CappedLatticeSystems.minTrap (f.comp σ.space) (g.comp σ.space) u.trap (σ.space ⁻¹' Z) := by
      unfold CappedLatticeSystems.minTrap; split_ifs with a b
      exacts [r Z, (b fun _ h => a h).elim, u.capturedWeight_nonneg _, le_rfl]
    refine ⟨min u w, ?_, by rw [CappedLatticeSystems.Weight.min_fn, q, q']; rfl, fun Z => ?_⟩
    · ext S
      obtain ⟨S, rfl⟩ | n := em (S ∈ Set.range σ.system)
      · simp [p, p', Finsupp.mapDomain_apply_of_injective σ.system_injective]
      · simp [p, p', Finsupp.mapDomain_of_notMem_range _ _ n]
    · rw [CappedLatticeSystems.Weight.trap_min_eq_max, q, q']; exact max_le_max (k r ..) (k r' ..)

end Aut

end FunField

end Grand
