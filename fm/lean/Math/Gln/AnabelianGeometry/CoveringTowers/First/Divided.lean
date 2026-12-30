import Gln.AnabelianGeometry.CoveringTowers.Crowell.ChainMap
import Gln.AnabelianGeometry.CoveringTowers.Crowell.Topology
import Gln.AnabelianGeometry.CoveringTowers.First.Splitting

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.First

open Matrix Topology

variable {p : ℕ} [Fact p.Prime] {T : Type} [CommGroup T] [TopologicalSpace T] {R : Type} [CommRing R]

structure Divided (K : Crowell p T) (φ : Iwasawa p T →+* R) (π : R) (m : Type) [Fintype m]
    [DecidableEq m] where
  relation : Fin K.rank → R
  param : Fin K.rank → R
  splitting : Splitting m relation param
  ne_zero : π ≠ 0
  comp_relation : φ ∘ K.relation = π • relation
  comp_param : φ ∘ K.param = π • param

namespace Divided

variable {K : Crowell p T} {φ : Iwasawa p T →+* R} {π : R} {m : Type} [Fintype m] [DecidableEq m]
  (D : Divided K φ π m)

theorem map_relation (i : Fin K.rank) : φ (K.relation i) = π * D.relation i := congr($D.comp_relation i)

theorem map_param (i : Fin K.rank) : φ (K.param i) = π * D.param i := congr($D.comp_param i)

def hom : K.module →ₛₗ[φ] m → R :=
  Submodule.liftQSpanSingleton _ (D.splitting.proj.mulVecLin ∘ₛₗ
    ({ toFun z := φ ∘ z.1, map_add' _ _ := by ext; simp, map_smul' _ _ := by ext; simp } :
      K.cycles →ₛₗ[φ] Fin K.rank → R)) <| by
    change D.splitting.proj *ᵥ (φ ∘ K.relation) = 0
    rw [D.comp_relation, mulVec_smul, D.splitting.proj_mulVec, smul_zero]

theorem hom_mkQ (z : K.cycles) : D.hom (K.mkQ z) = D.splitting.proj *ᵥ (φ ∘ z.1) := rfl

theorem smul_mem (y : m → R) : π • y ∈ Submodule.span R (Set.range D.hom) := by
  obtain ⟨z, hz, rfl⟩ : ∃ z, D.param ⬝ᵥ z = 0 ∧ D.splitting.proj *ᵥ z = y :=
    ⟨D.splitting.incl *ᵥ y, by simp [dotProduct_mulVec, D.splitting.vecMul_incl],
      by simp [D.splitting.proj_mul_incl]⟩
  have h : π • z = ∑ i, ∑ k, (z i * D.splitting.sect k) • (φ ∘ (K.koszul i k).1) := by
    ext l
    trans π * z l * D.param ⬝ᵥ D.splitting.sect - π * D.splitting.sect l * D.param ⬝ᵥ z
    · simp [hz, D.splitting.dotProduct_sect]
    · simp [Crowell.koszul, Pi.single_apply, apply_ite φ, mul_sub, sub_mul, D.map_param, dotProduct,
        Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]
  rw [← mulVec_smul, h]
  simp only [mulVec_sum, mulVec_smul, ← hom_mkQ]
  exact sum_mem fun i _ => sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

theorem eventually_dvd_hom {c : R} (hc : ∀ᶠ a in 𝓝 0, c ∣ φ a) (i : m) :
    ∀ᶠ v in 𝓝 0, c ∣ D.hom v i := by
  have h (k) : ∀ᶠ z : K.cycles in 𝓝 0, c ∣ φ (z.1 k) :=
    (((continuous_apply k).comp continuous_subtype_val).tendsto (0 : K.cycles)).eventually hc
  rw [← map_zero K.mkQ, ← K.isOpenQuotientMap_mkQ.map_nhds_eq, Filter.eventually_map]
  filter_upwards [Filter.eventually_all.2 h] with z hz
  rw [hom_mkQ, mulVec, dotProduct]
  exact Finset.dvd_sum fun k _ => (hz k).mul_left _

def matrix {j : T →ₜ* T} (c : K.ChainMap K j) : Matrix m m R :=
  D.splitting.proj * c.middle.map φ * D.splitting.incl

variable [IsDomain R]

theorem param_dotProduct (z : K.cycles) : D.param ⬝ᵥ (φ ∘ z.1) = 0 := by
  simpa [RingHom.map_dotProduct, D.comp_param, D.ne_zero, dotProduct_comm] using
    congr(φ $(K.mem_cycles.1 z.2))

theorem matrix_ext {B B' : Matrix m m R} (h : ∀ v, B *ᵥ D.hom v = B' *ᵥ D.hom v) : B = B' :=
  ext_iff_mulVec.2 fun y => smul_right_injective _ D.ne_zero <| by
    simpa using LinearMap.eqOn_span (f := B.mulVecLin) (g := B'.mulVecLin)
      (Set.forall_mem_range.2 h) (D.smul_mem y)

theorem eventually_dvd {X : Type*} {F : Filter X} {f : X → K.module → K.module} {B : X → Matrix m m R}
    (hf : ∀ v, F.Tendsto (f · v) (𝓝 v)) (hB : ∀ x v, D.hom (f x v) = B x *ᵥ D.hom v) {c : R}
    (hc : ∀ᶠ a in 𝓝 0, π * c ∣ φ a) (i j : m) : ∀ᶠ x in F, c ∣ (B x - 1) i j := by
  have h (y) (hy : y ∈ Submodule.span R (Set.range D.hom)) :
      ∀ᶠ x in F, π * c ∣ ((B x - 1) *ᵥ y) i := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v, rfl⟩ := hy
      simpa [hB, sub_mulVec] using
        (tendsto_sub_nhds_zero_iff.2 (hf v)).eventually (D.eventually_dvd_hom hc i)
    | zero => simp
    | add _ _ _ _ h h' => exact (h.and h').mono fun x h => by rw [mulVec_add]; exact h.1.add h.2
    | smul a _ _ h => exact h.mono fun x h => by rw [mulVec_smul]; exact h.mul_left a
  simpa [mulVec_smul, mul_dvd_mul_iff_left D.ne_zero] using h _ (D.smul_mem (Pi.single j 1))

theorem smul_hom_eq_iff (a a' : R) (v v' : K.module) : a • D.hom v = a' • D.hom v' ↔
    ∀ l : Module.Dual (Iwasawa p T) K.module, a * φ (l v) = a' * φ (l v') := by
  obtain ⟨z, rfl⟩ := K.mkQ_surjective v
  obtain ⟨z', rfl⟩ := K.mkQ_surjective v'
  rw [hom_mkQ, hom_mkQ, ← sub_eq_zero, ← mulVec_smul, ← mulVec_smul, ← mulVec_sub]
  set y := a • (φ ∘ z.1) - a' • (φ ∘ z'.1) with hy
  refine ⟨fun h l => ?_, fun h => ?_⟩
  · obtain ⟨w, hw, hl⟩ := K.exists_dotProduct l
    have hw' : D.relation ⬝ᵥ (φ ∘ w) = 0 := by
      simpa [RingHom.map_dotProduct, D.comp_relation, D.ne_zero] using congr(φ $hw)
    have : y ⬝ᵥ (φ ∘ w) = 0 := by
      rw [D.splitting.eq_add (z := y) (by simp [hy, D.param_dotProduct]), h]
      simp [hw']
    simpa [hl, RingHom.map_dotProduct, hy, sub_eq_zero] using this
  · have minor (i k) : D.relation k * y i = y k * D.relation i := by
      let l (i) : Module.Dual (Iwasawa p T) K.cycles := .proj i ∘ₗ K.cycles.subtype
      have : a * φ (K.relation k * z.1 i - K.relation i * z.1 k) =
          a' * φ (K.relation k * z'.1 i - K.relation i * z'.1 k) :=
        h (Submodule.liftQSpanSingleton _ (K.relation k • l i - K.relation i • l k)
          (sub_eq_zero.2 (mul_comm (K.relation k) (K.relation i))))
      simp only [map_sub, map_mul, D.map_relation] at this
      refine mul_left_cancel₀ D.ne_zero ?_
      simp only [hy, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
      linear_combination this
    have : (D.splitting.retr ⬝ᵥ D.relation) • y = (D.splitting.retr ⬝ᵥ y) • D.relation := by
      ext i
      simp only [Pi.smul_apply, smul_eq_mul, dotProduct, Finset.sum_mul, mul_assoc, minor]
    rw [D.splitting.retr_dotProduct, one_smul] at this
    rw [this, mulVec_smul, D.splitting.proj_mulVec, smul_zero]

theorem scalar_iff {f : K.module → K.module} {B : Matrix m m R} (hB : ∀ v, D.hom (f v) = B *ᵥ D.hom v) :
    (∃ c : R, B = c • 1) ↔ ∀ (v v' : K.module) (l l' : Module.Dual (Iwasawa p T) K.module),
      φ (l (f v) * l' v' - l v * l' (f v')) = 0 := by
  simp only [map_sub, map_mul]
  refine ⟨fun ⟨c, hc⟩ v v' l l' => ?_, fun h => ?_⟩
  · have h (v) := (D.smul_hom_eq_iff 1 c (f v) v).1 (by simp [hB, hc, smul_mulVec])
    linear_combination φ (l' v') * h v l - φ (l v) * h v' l'
  obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty m
  · exact ⟨0, Subsingleton.elim ..⟩
  obtain ⟨v', l', hne⟩ : ∃ (v : K.module) (l : Module.Dual (Iwasawa p T) K.module), φ (l v) ≠ 0 := by
    by_contra! h₀
    have : (1 : Matrix m m R) = 0 := D.matrix_ext fun v => by
      simpa using (D.smul_hom_eq_iff 1 0 v v).2 (by simp [h₀])
    simpa using congr($this i i)
  have key : φ (l' v') • B = φ (l' (f v')) • 1 := D.matrix_ext fun v => by
    rw [smul_mulVec, smul_mulVec, one_mulVec, ← hB, smul_hom_eq_iff]
    exact fun l => by linear_combination h v v' l l'
  have hi : φ (l' v') * B i i = φ (l' (f v')) := by simpa using congr($key i i)
  exact ⟨B i i, Matrix.ext fun k l => mul_left_cancel₀ hne <| by
    simpa [← hi, mul_assoc] using congr($key k l)⟩

variable {j : T →ₜ* T} (c : K.ChainMap K j) (hj : ∀ a, φ (Iwasawa.map p j a) = φ a)
include hj

theorem mulVec_relation : c.middle.map φ *ᵥ D.relation = φ c.top • D.relation := by
  refine smul_right_injective _ D.ne_zero (funext fun i => ?_)
  simpa [mulVec, dotProduct, hj, D.map_relation, Finset.mul_sum, mul_left_comm] using
    congr(φ ($c.mulVec_relation i))

theorem param_vecMul : D.param ᵥ* c.middle.map φ = φ c.bottom • D.param := by
  refine smul_right_injective _ D.ne_zero (funext fun i => ?_)
  simpa [vecMul, dotProduct, hj, D.map_param, Finset.mul_sum, mul_left_comm, mul_assoc] using
    congr(φ ($c.param_vecMul i))

theorem hom_hom (v : K.module) : D.hom (c.hom v) = D.matrix c *ᵥ D.hom v := by
  obtain ⟨z, rfl⟩ := K.mkQ_surjective v
  rw [c.hom_mkQ, hom_mkQ, hom_mkQ, matrix,
    ← D.splitting.proj_mulVec_mulVec (D.mulVec_relation c hj) (D.param_dotProduct z)]
  congr 1
  ext i
  simp [Crowell.ChainMap.onCycles, mulVec, dotProduct, hj]

theorem trace_matrix : (D.matrix c).trace = φ (c.middle.trace - c.bottom - c.top) := by
  rw [matrix, D.splitting.trace_eq (D.mulVec_relation c hj) (D.param_vecMul c hj)]
  simp [Matrix.trace]

end Divided

end MainClauses.AnabelianReciprocity.Tower.First
