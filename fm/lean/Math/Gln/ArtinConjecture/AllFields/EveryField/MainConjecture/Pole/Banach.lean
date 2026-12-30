import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Pole.Generators
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Pole.Chart
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Pole.Pivot
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Galois
open scoped Matrix
noncomputable section
namespace ArtinAllFields.EF.MC.CohomologyPosition
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk ArtinSoluble.CA IsLocalRing Filter Topology
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {ι Λ A : Type} [Fintype ι] [DecidableEq ι] [CommRing Λ] [IsCNL Λ]
  [CommRing A] [IsCNL A] {t : Bool} {j : Unr p →+* Λ} {f : Λ →+* A} {r : MatRep K.fixingSubgroup ι Λ} {T : Λ}
namespace GeneratorProjection

section
variable {G R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)

def cm : (G → ι → R) →ₛₗ[φ] G → ι → S where
  toFun z g i := φ (z g i)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
@[simp] theorem cm_apply (z : G → ι → R) (g i) : cm φ z g i = φ (z g i) := rfl

def pair : Form G ι R →ₗ[R] (G → ι → R) →ₗ[R] R :=
  Finsupp.linearCombination R fun a => LinearMap.proj a.2 ∘ₗ LinearMap.proj (φ := fun _ : G => ι → R) a.1
theorem val_eq (c : Form G ι R) (z) : c.val z = pair c z := by simp [pair, Form.val, Finsupp.linearCombination_apply]
@[simp] theorem pair_single (a : G × ι) (b : R) (z) : pair (.single a b) z = b * z a.1 a.2 := by simp [pair]
theorem map_pair (c : Form G ι R) (z) : φ (pair c z) = pair (c.map φ) (cm φ z) := by
  simp [← val_eq, Form.val, Form.map, Finsupp.sum_mapRange_index, map_finsuppSum]
@[simp] theorem fmap_apply (c : Form G ι R) (a) : c.map φ a = φ (c a) := rfl

def tab {Y : Type} (q : Y → G → ι → R) : Matrix (G × ι) Y R := .of fun a l => q l a.1 a.2

variable (r) in
def bd (e : Λ →+* R) : (ι → R) →ₗ[R] K.fixingSubgroup → ι → R := .pi fun g => ((r g).map e).mulVecLin - .id
theorem bd_apply (e : Λ →+* R) (v g) : bd r e v g = (r g).map e *ᵥ v - v := rfl
theorem cm_bd (e : Λ →+* R) (v) : cm φ (bd r e v) = bd r (φ.comp e) (φ ∘ v) := by ext; simp [bd_apply, Matrix.mulVec, dotProduct]
end

theorem cont {G X R : Type} [TopologicalSpace G] [AddCommGroup X] [Module Λ X] [NormedCommRing R] {e : Λ →+* R} (pt : IsPoint e) {z : G → X}
    (h : IsCont Λ z) (l : X →ₗ[Λ] Λ) : Continuous fun g => e (l (z g)) := Metric.continuous_iff'.2 fun g ε e0 => by
  obtain ⟨M, ρ, r0, r1, le⟩ := pt
  obtain ⟨N, -, -, h⟩ := h
  obtain ⟨k, lt⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1).const_mul M).eventually_lt_const (u := ε) (by simpa)).exists
  filter_upwards [h k g] with a m
  rw [dist_eq_norm, ← map_sub, ← map_sub]; rw [ringJacobson_eq_maximalIdeal] at m
  exact (le k _ ((Submodule.smul_le (P := Submodule.comap l (maximalIdeal Λ ^ k))).2
    (fun b hb n _ => by simpa using Ideal.mul_mem_right (l n) _ hb) m)).trans_lt lt

variable (f r T) in
structure Data extends Gens f r where
  odd : p ≠ 2
  cts : r.Cont Λ
  char : (p : A) ∈ nonunits A
  elementT : IsUnit (f T)
  par : IsPar f r T
  γ : K.fixingSubgroup
  det : IsUnit (f (r γ - 1).det)

namespace Data
variable (D : Data f r T) {R : Type} [CommRing R] (e : Λ →+* R)

def Y (l : Fin D.N) : K.fixingSubgroup → ι → R := cm e (D.y l).1
def co : (K.fixingSubgroup → ι → R) →ₗ[R] Fin D.N → R := .pi fun l => pair ((D.L l).map e)
def form (v : Fin D.N → R) : Form K.fixingSubgroup ι R := ∑ l, v l • (D.L l).map e
theorem pair_form (v z) : pair (D.form e v) z = v ⬝ᵥ D.co e z := by simp [form, co, dotProduct]
theorem map_form {S : Type} [CommRing S] (φ : R →+* S) (v) : (D.form e v).map φ = D.form (φ.comp e) (φ ∘ v) := by ext; simp [form]

variable (x : BanachPoint j T)
def gal : K.fixingSubgroup →ₜ* Matrix ι ι x.R := ⟨r.map x.e, continuous_matrix fun i k => cont x.point (D.cts i k) .id⟩
def rep : ContinuousWeilRep K x.R ι := (D.gal x).comp weilToGalois
theorem rep_eq (w) : D.gal x (weilToGalois w) = D.rep x w := rfl
theorem gal_apply (g) : D.gal x g = (r g).map x.e := rfl
def cl : Blk.cocycles (D.gal x) →ₗ[x.R] Coh (D.rep x) :=
  ⟨⟨fun z => ofGal _ z.1, fun a b => ofGal_add (D.rep_eq x) a.2 b.2⟩, fun a b => ofGal_smul (D.rep_eq x) b.2 a⟩
theorem cl_surj : Function.Surjective (D.cl x) := fun c => have ⟨z, m, e⟩ := exists_ofGal (D.rep_eq x) c; ⟨⟨z, m⟩, e⟩
def sub (t : Bool) : Submodule x.R (K.fixingSubgroup → ι → x.R) := ((pos (D.rep x) (x.ctr K) t).comap (D.cl x)).map (Submodule.subtype _)

structure Good : Prop where
  cut : Cut (D.rep x) (x.ctr K)
  two : IsUnit (x.e D.Δ)
  zero : IsUnit (x.e (r D.γ - 1).det)

def Dec (t : Bool) (z q : K.fixingSubgroup → ι → x.R) : Prop := z - q ∈ D.sub x t ∧ q ∈ D.sub x (!t) ∧ q D.γ = 0

theorem cm_mem (z : contCocycles Λ r.lin ∅) : cm x.e z.1 ∈ Blk.cocycles fun g => (r g).map x.e :=
  ⟨continuous_pi fun i => cont x.point z.2.cont (.proj i), fun g h => by ext i; simp [z.2.mul, Matrix.mulVec, dotProduct]⟩

variable {D x} {z q w : K.fixingSubgroup → ι → x.R}

theorem mem_sub : z ∈ D.sub x t ↔ z ∈ Blk.cocycles (D.gal x) ∧ ofGal _ z ∈ pos (D.rep x) (x.ctr K) t :=
  ⟨by rintro ⟨z, m, rfl⟩; exact ⟨z.2, m⟩, fun h => ⟨⟨z, h.1⟩, h.2, rfl⟩⟩

variable (D) in
theorem in_iff : x.IsPositionCocycle t r z ↔ z ∈ D.sub x t := .trans (and_congr_right' ⟨fun h => h (D.rep x) fun _ => rfl, fun h ρ e => by
  obtain rfl : D.rep x = ρ := DFunLike.ext _ _ e; exact h⟩) mem_sub.symm

theorem expand (h : z ∈ Blk.cocycles (D.gal x)) : x.e D.Δ • z = ∑ l, D.co x.e z l • D.Y x.e l := by
  have := Coef.ultra p (R := x.R)
  ext g i; simpa [co, Y, val_eq] using D.eq x.R x.e x.point z h g i

theorem bd_mem (v) : bd r x.e v ∈ D.sub x t := by
  have m : (fun g => D.gal x g *ᵥ v - v) ∈ Blk.cocycles (D.gal x) :=
    ⟨((map_continuous (D.gal x)).matrix_mulVec continuous_const).sub continuous_const, by simp [Matrix.mulVec_sub, -Subtype.forall]⟩
  exact mem_sub.2 ⟨m, by rw [(ofGal_eq_zero (z := bd r x.e v) (D.rep_eq x) m).2 ⟨v, fun _ => rfl⟩]; exact zero_mem _⟩

variable [HasQuad K]

theorem sub_map {y : BanachPoint j T} {g : x.R →+* y.R} (c : Continuous g) (e : ∀ a, g (x.e a) = y.e a) (h : z ∈ D.sub x t) : cm g z ∈ D.sub y t := by
  obtain ⟨m, k⟩ := mem_sub.1 h
  obtain ⟨M, b⟩ := BanachPoint.bound K c e
  have o : Blk.Over g (D.rep x) (D.rep y) := ⟨⟨c, fun a => by rw [← x.unr, e, y.unr]⟩, fun _ _ _ => e _⟩
  have := o.map_pos b k
  rw [add_sub_cancel, map_ofGal (D.rep_eq x) o m] at this
  exact mem_sub.2 ⟨⟨continuous_pi fun i => c.comp (continuous_pi_iff.1 m.1 i), fun a b => by
    ext i; simp [m.2, gal_apply, Matrix.mulVec, dotProduct, e]⟩, this⟩

theorem Dec.map {l} (h : D.Dec x t (D.Y x.e l) q) {y : BanachPoint j T} {g : x.R →+* y.R} (c : Continuous g) (e : ∀ a, g (x.e a) = y.e a) :
    D.Dec y t (D.Y y.e l) (cm g q) :=
  ⟨by convert sub_map c e h.1 using 1; ext; simp [Y, e], sub_map c e h.2.1, by ext; simp [h.2.2]⟩

namespace Good
variable (g : D.Good x)
include g

theorem compl (t) : IsCompl (pos (D.rep x) (x.ctr K) t) (pos (D.rep x) (x.ctr K) !t) := by cases t; exacts [g.cut.isCompl.symm, g.cut.isCompl]

theorem bij : Function.Bijective fun v => bd r x.e v D.γ := by
  have u := g.zero
  rw [RingHom.map_det, ← Matrix.isUnit_iff_isUnit_det, map_sub, map_one] at u
  convert (show Function.Bijective _ from ⟨Matrix.mulVec_injective_of_isUnit u, Matrix.mulVec_surjective_iff_isUnit.2 u⟩) using 2
  simp [bd_apply, Matrix.sub_mulVec]

theorem exists_bd (a : z ∈ D.sub x t) (b : z ∈ D.sub x (!t)) : ∃ v, z = bd r x.e v := by
  rw [mem_sub] at a b
  exact ((ofGal_eq_zero (D.rep_eq x) a.1).1 (Submodule.disjoint_def.1 (g.compl t).1 _ a.2 b.2)).imp fun _ => funext

theorem unique (a : D.Dec x t z q) (b : D.Dec x t z w) : q = w := by
  obtain ⟨v, e⟩ := g.exists_bd (by simpa using sub_mem b.1 a.1) (sub_mem a.2.1 b.2.1)
  rwa [show v = 0 from g.bij.1 (by simp [← e, a.2.2, b.2.2]), map_zero, sub_eq_zero] at e

theorem exists_dec (t) (h : z ∈ Blk.cocycles (D.gal x)) : ∃ q, D.Dec x t z q := by
  obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 ((g.compl t).sup_eq_top.ge (Submodule.mem_top (x := D.cl x ⟨z, h⟩)))
  obtain ⟨b, rfl⟩ := D.cl_surj x b
  obtain ⟨v, hv⟩ := g.bij.2 (b.1 D.γ)
  rw [eq_sub_of_add_eq e, ← map_sub] at ha
  exact ⟨b.1 - bd r x.e v, by rw [← sub_add]; exact add_mem ⟨_, ha, rfl⟩ (bd_mem v), sub_mem ⟨b, hb, rfl⟩ (bd_mem v), sub_eq_zero.2 hv.symm⟩

variable {q : Fin D.N → K.fixingSubgroup → ι → x.R} (d : ∀ l, D.Dec x t (D.Y x.e l) (q l))
include d

theorem proj (h : D.Dec x t z w) (a) : tab q a ⬝ᵥ D.co x.e z = x.e D.Δ * w a.1 a.2 := by
  have : ∑ l, D.co x.e z l • q l = x.e D.Δ • w := by
    refine g.unique (t := t) (z := x.e D.Δ • z) ⟨?_, sum_mem fun l _ => Submodule.smul_mem _ _ (d l).2.1, by simp [(d _).2.2]⟩
      ⟨by rw [← smul_sub]; exact Submodule.smul_mem _ _ h.1, Submodule.smul_mem _ _ h.2.1, by simp [h.2.2]⟩
    rw [expand (sub_add_cancel z w ▸ add_mem (mem_sub.1 h.1).1 (mem_sub.1 h.2.1).1 : z ∈ _), ← Finset.sum_sub_distrib]
    exact sum_mem fun l _ => by rw [← smul_sub]; exact Submodule.smul_mem _ _ (d l).1
  simpa [tab, dotProduct, mul_comm] using congrFun₂ this a.1 a.2

theorem kill (h : z ∈ D.sub x t) (a) : tab q a ⬝ᵥ D.co x.e z = 0 :=
  (g.proj d (w := 0) ⟨by rwa [sub_zero], zero_mem _, rfl⟩ a).trans (mul_zero _)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {a : σ → K.fixingSubgroup × ι} {m : σ → Fin D.N} (P : IsPivotMinor (tab q) a m)
include P

theorem surj (v) : ∃ z ∈ Blk.cocycles (D.gal x), (tab q).submatrix a id *ᵥ D.co x.e z = v := by
  refine (Submodule.span_le (p := (Blk.cocycles (D.gal x)).map (((tab q).submatrix a id).mulVecLin ∘ₗ D.co x.e))).2 ?_
    (Submodule.eq_top_iff'.1 (span_of_det (w := fun l i => tab q (a i) l) P.unit) v)
  rintro _ ⟨l, rfl⟩
  exact (Submodule.smul_mem_iff_of_isUnit _ g.two).1 ⟨D.Y x.e l, cm_mem x _, funext fun i => g.proj d (d l) (a i)⟩

theorem ker (h : z ∈ Blk.cocycles (D.gal x)) : ofGal _ z ∈ pos (D.rep x) (x.ctr K) t ↔ (tab q).submatrix a id *ᵥ D.co x.e z = 0 := by
  refine ⟨fun k => funext fun i => g.kill d (mem_sub.2 ⟨h, k⟩) (a i), fun k => ?_⟩
  obtain ⟨w, hw⟩ := g.exists_dec t h
  obtain ⟨B, e⟩ := P.rows
  have : tab q *ᵥ D.co x.e z = 0 := by rw [← e, ← Matrix.mulVec_mulVec, k, Matrix.mulVec_zero]
  obtain rfl : w = 0 := funext₂ fun b i => g.two.mul_right_eq_zero.1 ((g.proj d hw (b, i)).symm.trans (congrFun this _))
  exact (mem_sub.1 (sub_zero z ▸ hw.1)).2

theorem finrank : Module.finrank x.R (pos (D.rep x) (x.ctr K) !t) = Fintype.card σ := by
  let u := (pos (D.rep x) (x.ctr K) t).mkQ ∘ₗ D.cl x
  let v := ((tab q).submatrix a id).mulVecLin ∘ₗ D.co x.e ∘ₗ (Blk.cocycles (D.gal x)).subtype
  have e : LinearMap.ker u = LinearMap.ker v := Submodule.ext fun z => (Submodule.Quotient.mk_eq_zero _).trans (g.ker d P z.2)
  rw [← (Submodule.quotientEquivOfIsCompl _ _ (g.compl t)).finrank_eq,
    ← (u.quotKerEquivOfSurjective ((Submodule.mkQ_surjective _).comp (D.cl_surj x))).finrank_eq, (Submodule.quotEquivOfEq _ _ e).finrank_eq,
    (v.quotKerEquivOfSurjective fun y => have ⟨z, m, e⟩ := g.surj d P y; ⟨⟨z, m⟩, e⟩).finrank_eq, Module.finrank_fintype_fun_eq_card]

end Good
end Data
end GeneratorProjection
end ArtinAllFields.EF.MC.CohomologyPosition
