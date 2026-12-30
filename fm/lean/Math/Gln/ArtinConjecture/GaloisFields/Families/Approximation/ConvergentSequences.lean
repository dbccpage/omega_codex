import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
set_option autoImplicit false
open Filter Topology
noncomputable section
namespace ArtinGaloisProofs.f7_73r

variable {K : Type} [NormedField K] (F : Filter ℕ)

def convergentSubring : Subring (ℕ → K) where
  carrier := {x | ∃ l, Tendsto x F (𝓝 l)}
  mul_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a * b, ha.mul hb⟩
  one_mem' := ⟨1, tendsto_const_nhds⟩
  add_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, ha.add hb⟩
  zero_mem' := ⟨0, tendsto_const_nhds⟩
  neg_mem' := by
    rintro x ⟨a, ha⟩
    exact ⟨-a, ha.neg⟩

variable [F.NeBot]

theorem convergentSubring_tendsto (x : convergentSubring (K := K) F) : Tendsto (fun n => x.1 n) F (𝓝 (limUnder F x.1)) :=
  tendsto_nhds_limUnder x.2

theorem convergentSubring_lim_eq (x : convergentSubring (K := K) F) {l : K} (h : Tendsto (fun n => x.1 n) F (𝓝 l)) :
    limUnder F x.1 = l :=
  tendsto_nhds_unique (convergentSubring_tendsto F x) h

def limitRingHom : convergentSubring (K := K) F →+* K where
  toFun x := limUnder F x.1
  map_one' := convergentSubring_lim_eq F 1 tendsto_const_nhds
  map_mul' x y := convergentSubring_lim_eq F (x * y) ((convergentSubring_tendsto F x).mul (convergentSubring_tendsto F y))
  map_zero' := convergentSubring_lim_eq F 0 tendsto_const_nhds
  map_add' x y := convergentSubring_lim_eq F (x + y) ((convergentSubring_tendsto F x).add (convergentSubring_tendsto F y))

theorem limitRingHom_tendsto (x : convergentSubring (K := K) F) : Tendsto (fun n => x.1 n) F (𝓝 (limitRingHom F x)) :=
  convergentSubring_tendsto F x

theorem limitRingHom_eq (x : convergentSubring (K := K) F) {l : K} (h : Tendsto (fun n => x.1 n) F (𝓝 l)) : limitRingHom F x = l :=
  convergentSubring_lim_eq F x h

def constConvergent (c : K) : convergentSubring (K := K) F := ⟨fun _ => c, c, tendsto_const_nhds⟩

theorem limitRingHom_constConvergent (c : K) : limitRingHom F (constConvergent F c) = c := limitRingHom_eq F _ tendsto_const_nhds

instance kerR_prime : (RingHom.ker (limitRingHom (K := K) F)).IsPrime := RingHom.ker_isPrime _

theorem kapR_h2 : (RingHom.ker (limitRingHom (K := K) F)).primeCompl ≤ (IsUnit.submonoid K).comap (limitRingHom F) :=
  fun x hx => isUnit_iff_ne_zero.mpr fun h => hx (RingHom.mem_ker.mpr h)


omit [F.NeBot] in
theorem lift_alg_gen {R : Type} [CommRing R] (f : R →+* K) [(RingHom.ker f).IsPrime]
    (h2 : (RingHom.ker f).primeCompl ≤ (IsUnit.submonoid K).comap f) (x : R) :
    Ideal.ResidueField.lift (RingHom.ker f) f le_rfl h2 (algebraMap R (RingHom.ker f).ResidueField x) = f x :=
  Ideal.ResidueField.lift_algebraMap _ _ _ _ x

def residueFieldLimitHom : (RingHom.ker (limitRingHom (K := K) F)).ResidueField →+* K :=
  Ideal.ResidueField.lift (RingHom.ker (limitRingHom (K := K) F)) (limitRingHom (K := K) F) le_rfl (kapR_h2 (K := K) F)

theorem residueFieldLimitHom_algebraMap (x : convergentSubring (K := K) F) :
    residueFieldLimitHom F (algebraMap (convergentSubring (K := K) F) (RingHom.ker (limitRingHom (K := K) F)).ResidueField x) = limitRingHom F x := by
  exact @lift_alg_gen K _ (convergentSubring (K := K) F) _ (limitRingHom F) (kerR_prime F) (kapR_h2 F) x

theorem residueFieldLimitHom_bijective : Function.Bijective (residueFieldLimitHom (K := K) F) :=
  ⟨(residueFieldLimitHom F).injective, fun c => ⟨algebraMap (convergentSubring (K := K) F) (RingHom.ker (limitRingHom (K := K) F)).ResidueField (constConvergent F c),
    (residueFieldLimitHom_algebraMap F (constConvergent F c)).trans (limitRingHom_constConvergent F c)⟩⟩

def residueFieldLimitEquiv : (RingHom.ker (limitRingHom (K := K) F)).ResidueField ≃+* K := RingEquiv.ofBijective _ (residueFieldLimitHom_bijective F)

theorem residueFieldLimitEquiv_apply (z : (RingHom.ker (limitRingHom (K := K) F)).ResidueField) : residueFieldLimitEquiv F z = residueFieldLimitHom F z := rfl

section simp
open Matrix
variable {k L : Type} [Field k] [Field L]

def SimpleSpanningCondition {r : ℕ} (GE : Set (Fin r → k)) (Bm : Submodule k (Fin r → k)) (Hs : Set (Matrix (Fin r) (Fin r) k)) :
    Prop :=
  ∀ f : Module.End k (Fin r → k), (∀ x ∈ GE, f x ∈ GE) → (∀ x ∈ Bm, f x ∈ Bm) →
    ∃ m ∈ Submodule.span k Hs, ∀ x ∈ GE, m *ᵥ x - f x ∈ Bm

theorem symm_mulVec_map (e : k ≃+* L) {a b : ℕ} (A : Matrix (Fin a) (Fin b) k) (v : Fin b → L) :
    e.symm ∘ (A.map e *ᵥ v) = A *ᵥ (e.symm ∘ v) := by
  funext i
  simp [Matrix.mulVec, dotProduct, map_sum]

theorem mulVec_map_comp (e : k ≃+* L) {a b : ℕ} (A : Matrix (Fin a) (Fin b) k) (w : Fin b → k) :
    A.map e *ᵥ (e ∘ w) = e ∘ (A *ᵥ w) := by
  funext i
  simp [Matrix.mulVec, dotProduct, map_sum]

theorem simpleSpanningCondition_transport (e : k ≃+* L) {r : ℕ} (GE : Set (Fin r → k)) (GE' : Set (Fin r → L))
    (Bm : Submodule k (Fin r → k)) (Bm' : Submodule L (Fin r → L)) (Hs : Set (Matrix (Fin r) (Fin r) k))
    (Hs' : Set (Matrix (Fin r) (Fin r) L)) (hGE : ∀ v, v ∈ GE' ↔ e.symm ∘ v ∈ GE)
    (hB : ∀ v, v ∈ Bm' ↔ e.symm ∘ v ∈ Bm) (hH : ∀ m ∈ Hs', m.map e.symm ∈ Hs) (h : SimpleSpanningCondition GE' Bm' Hs') :
    SimpleSpanningCondition GE Bm Hs := by
  intro f hfG hfB
  have hse : ∀ w : Fin r → k, e.symm ∘ (e ∘ w) = w := fun w => by funext i; simp
  let f' : Module.End L (Fin r → L) :=
    { toFun := fun v => e ∘ f (e.symm ∘ v)
      map_add' := fun v w => by
        have : e.symm ∘ (v + w) = e.symm ∘ v + e.symm ∘ w := by funext i; simp
        rw [this, map_add]; funext i; simp
      map_smul' := fun c v => by
        have : e.symm ∘ (c • v) = e.symm c • (e.symm ∘ v) := by funext i; simp
        rw [this, map_smul]; funext i; simp }
  have hf' : ∀ v, e.symm ∘ f' v = f (e.symm ∘ v) := fun v => hse _
  obtain ⟨m', hm', hmx⟩ := h f' (fun v hv => by rw [hGE, hf']; exact hfG _ ((hGE v).mp hv))
    (fun v hv => by rw [hB, hf']; exact hfB _ ((hB v).mp hv))
  have hspan : ∀ a ∈ Submodule.span L Hs', a.map e.symm ∈ Submodule.span k Hs := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem a ha => exact Submodule.subset_span (hH a ha)
    | zero => simp
    | add a b _ _ ha hb =>
      rw [Matrix.map_add _ (map_add e.symm)]; exact add_mem ha hb
    | smul c a _ ha =>
      have : (c • a).map e.symm = e.symm c • a.map e.symm := by ext i j; simp
      rw [this]
      exact Submodule.smul_mem _ _ ha
  refine ⟨m'.map e.symm, hspan _ hm', fun x hx => ?_⟩
  · have hx' : e ∘ x ∈ GE' := by rw [hGE, hse]; exact hx
    have h1 := (hB _).mp (hmx _ hx')
    have h2 : e.symm ∘ (m' *ᵥ (e ∘ x) - f' (e ∘ x)) = m'.map e.symm *ᵥ x - f x := by
      have h3 : e.symm ∘ (m' *ᵥ (e ∘ x)) = m'.map e.symm *ᵥ x := by
        rw [← mulVec_map_comp e.symm m' (e ∘ x), hse]
      have h4 : e.symm ∘ f' (e ∘ x) = f x := by rw [hf', hse]
      rw [← h3, ← h4]; funext i; simp
    rw [← h2]; exact h1
end simp

end ArtinGaloisProofs.f7_73r
