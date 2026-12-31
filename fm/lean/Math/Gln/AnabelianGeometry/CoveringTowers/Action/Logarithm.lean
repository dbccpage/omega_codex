import Gln.AnabelianGeometry.CoveringTowers.Action.Limit
import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Logarithm
import Gln.AnabelianGeometry.CoveringTowers.Surface.Layers

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Action.LastTerm

open Iwasawa (augmentation of)

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {X : Level p g k G}
  {a b u v : Iwasawa p (Layer (lastTerm X))}

variable (X) in
def toCover (n : ℕ) : Layer (lastTerm X) →ₜ* Layer (Cover.frattini X n).subgroup := move _ _ 1

theorem toCover_move (n : ℕ) (e : X.group) (t : Layer (lastTerm X)) :
    toCover X n (move _ _ e t) = move _ _ e (toCover X n t) := by
  have h := Carries.of_le (Cover.frattini X n).derived_le
  rw [toCover, move_move h (.of_normal _ e), move_move (.of_normal _ e) h, one_mul, mul_one]

theorem map_toCover_push (n : ℕ) (e : X.group) (a : Iwasawa p (Layer (lastTerm X))) :
    Iwasawa.map p (toCover X n) (push p _ _ e a) =
      Iwasawa.map p (move _ _ e) (Iwasawa.map p (toCover X n) a) :=
  (push_comm (.of_normal _ e) (Cover.frattini X n).derived_le (Cover.frattini X n).derived_le a).symm

theorem measure_ext (h : ∀ n, Iwasawa.map p (toCover X n) a = Iwasawa.map p (toCover X n) b) : a = b :=
  ext_of_iInf (fun n => (Cover.frattini X n).isClosed) (directed_frattini X) Cover.iInf_frattini h

theorem layer_ext {s t : Layer (lastTerm X)} (h : ∀ n, toCover X n s = toCover X n t) : s = t :=
  Iwasawa.of_injective (p := p) (measure_ext fun n => by simp only [Iwasawa.map_of, h])

theorem exists_measure (a : Iwasawa p (Layer (lastTerm X)))
    (F : ∀ n, Iwasawa p (Layer (Cover.frattini X n).subgroup) →
      Iwasawa p (Layer (Cover.frattini X n).subgroup))
    (hF : ∀ m n f, Iwasawa.map p f (F m (Iwasawa.map p (toCover X m) a)) =
      F n (Iwasawa.map p f (Iwasawa.map p (toCover X m) a))) :
    ∃ b, ∀ n, Iwasawa.map p (toCover X n) b = F n (Iwasawa.map p (toCover X n) a) :=
  exists_of_iInf (fun n => (Cover.frattini X n).isClosed) (directed_frattini X) Cover.iInf_frattini _
    fun m n h => (hF m n _).trans (congrArg (F n) (push_push_one h (Cover.frattini X m).derived_le a))

theorem exists_barycentre (a : Iwasawa p (Layer (lastTerm X))) :
    ∃ t, ∀ n, toCover X n t = Iwasawa.barycentre (Iwasawa.map p (toCover X n) a) := by
  induction a using Iwasawa.induction_on with
  | closed =>
    convert isClosedMap_fst_of_compactSpace _ (isClosed_iInter fun n => isClosed_eq
      (map_continuous (toCover X n)).snd'
      (Iwasawa.continuous_barycentre.comp (Iwasawa.continuous_map (p := p) (toCover X n))).fst') using 1
    ext
    simp
  | of t => exact ⟨t, by simp⟩
  | add a b ha hb =>
    obtain ⟨s, hs⟩ := ha
    obtain ⟨t, ht⟩ := hb
    exact ⟨s * t, by simp [hs, ht]⟩

def barycentre (a : Iwasawa p (Layer (lastTerm X))) : Layer (lastTerm X) := (exists_barycentre a).choose

@[simp]
theorem toCover_barycentre (n : ℕ) :
    toCover X n (barycentre a) = Iwasawa.barycentre (Iwasawa.map p (toCover X n) a) :=
  (exists_barycentre a).choose_spec n

@[simp]
theorem barycentre_of (t : Layer (lastTerm X)) : barycentre (of p t) = t := layer_ext (by simp)

@[simp]
theorem barycentre_zero : barycentre (X := X) 0 = 1 := layer_ext (by simp)

@[simp]
theorem barycentre_one : barycentre (X := X) 1 = 1 := layer_ext (by simp)

@[simp]
theorem barycentre_add : barycentre (a + b) = barycentre a * barycentre b := layer_ext (by simp)

@[simp]
theorem barycentre_sub : barycentre (a - b) = barycentre a / barycentre b := layer_ext (by simp)

@[simp]
theorem barycentre_push (e : X.group) : barycentre (push p _ _ e a) = move _ _ e (barycentre a) :=
  layer_ext (by simp [toCover_move, map_toCover_push])

@[simp]
theorem barycentre_mul (hu : augmentation p _ u = 1) (hv : augmentation p _ v = 1) :
    barycentre (u * v) = barycentre u * barycentre v :=
  layer_ext (by simp [Iwasawa.barycentre_mul_of_augmentation, hu, hv])

theorem forall_mem_sq_iff : (∀ n, Iwasawa.map p (toCover X n) a ∈ Iwasawa.augmentationIdeal p _ ^ 2) ↔
    augmentation p _ a = 0 ∧ barycentre a = 1 := by
  simp only [Iwasawa.mem_sq_iff, Iwasawa.augmentation_map, ← toCover_barycentre, forall_and, forall_const]
  exact and_congr_right' ⟨fun h => layer_ext fun n => by rw [h, map_one], fun h n => by rw [h, map_one]⟩

def integralLog (u : Iwasawa p (Layer (lastTerm X))) : Iwasawa p (Layer (lastTerm X)) :=
  Classical.epsilon fun a =>
    ∀ n, Iwasawa.map p (toCover X n) a = Iwasawa.integralLog (Iwasawa.map p (toCover X n) u)

variable (hp : p ≠ 2)

include hp

theorem map_integralLog (hu : augmentation p _ u = 1) (n : ℕ) :
    Iwasawa.map p (toCover X n) (integralLog u) = Iwasawa.integralLog (Iwasawa.map p (toCover X n) u) :=
  Classical.epsilon_spec (exists_measure u (fun _ => Iwasawa.integralLog) fun _ _ f =>
    Iwasawa.map_integralLog hp f (by rwa [Iwasawa.augmentation_map])) n

@[simp]
theorem integralLog_of (t : Layer (lastTerm X)) : integralLog (of p t) = 0 :=
  measure_ext (by simp [map_integralLog hp])

@[simp]
theorem integralLog_one : integralLog (X := X) 1 = 0 := measure_ext (by simp [map_integralLog hp])

@[simp]
theorem integralLog_mul (hu : augmentation p _ u = 1) (hv : augmentation p _ v = 1) :
    integralLog (u * v) = integralLog u + integralLog v :=
  measure_ext (by simp [map_integralLog hp, Iwasawa.integralLog_mul hp, hu, hv])

@[simp]
theorem integralLog_push (hu : augmentation p _ u = 1) (e : X.group) :
    integralLog (push p _ _ e u) = push p _ _ e (integralLog u) :=
  measure_ext (by simp [map_integralLog hp, Iwasawa.map_integralLog hp, map_toCover_push, hu])

@[simp]
theorem integralLog_mem_ker (hu : augmentation p _ u = 1) :
    augmentation p _ (integralLog u) = 0 ∧ barycentre (integralLog u) = 1 :=
  forall_mem_sq_iff.1 fun n => by
    rw [map_integralLog hp hu]
    exact Iwasawa.integralLog_mem_sq hp (by rwa [Iwasawa.augmentation_map])

theorem eq_of_integralLog_eq (hu : augmentation p _ u = 1) (hv : augmentation p _ v = 1)
    (hb : barycentre u = barycentre v) (h : integralLog u = integralLog v) : u = v :=
  measure_ext fun n => Iwasawa.eq_of_integralLog_eq hp (by simpa) (by simpa)
    (by rw [← toCover_barycentre, hb, toCover_barycentre])
    (by rw [← map_integralLog hp hu, h, map_integralLog hp hv])

theorem exists_integralLog_eq (t : Layer (lastTerm X)) (ha : augmentation p _ a = 0)
    (hb : barycentre a = 1) : ∃ u, augmentation p _ u = 1 ∧ barycentre u = t ∧ integralLog u = a := by
  have h := forall_mem_sq_iff.2 ⟨ha, hb⟩
  obtain ⟨u, hu⟩ := exists_measure a (fun _ => Iwasawa.integralExp) fun m _ f =>
    Iwasawa.map_integralExp hp f (h m)
  have hmass : augmentation p _ u = 1 := by
    rw [← Iwasawa.augmentation_map (toCover X 0), hu, Iwasawa.augmentation_integralExp hp (h 0)]
  refine ⟨of p t * u, by simpa, layer_ext fun n => ?_, measure_ext fun n => ?_⟩
  · simp [hmass, hu, Iwasawa.barycentre_integralExp hp (h n)]
  · simp [hp, hmass, map_integralLog hp, hu, Iwasawa.integralLog_integralExp hp (h n)]

end MainClauses.AnabelianReciprocity.Tower.Action.LastTerm
