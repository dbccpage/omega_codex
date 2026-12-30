import Gln.ArtinConjecture.GaloisFields.Families.EigenspaceRank.QuotientOperators
set_option autoImplicit false
open Matrix
namespace ArtinGaloisProofs.GeneralisedEigenspaceDimension
open ArtinGalois.Fam

section fix
variable {R : Type} [CommRing R] {L : Type} [Field L] (yb : R →+* L)
variable {r : ℕ → ℕ} (d : ∀ i, Matrix (Fin (r (i + 1))) (Fin (r i)) R)
variable {rD : ℕ → ℕ} (dD : ∀ i, Matrix (Fin (rD (i + 1))) (Fin (rD i)) R)
variable (f : ∀ i, Matrix (Fin (r i)) (Fin (rD i)) R) (g : ∀ i, Matrix (Fin (rD i)) (Fin (r i)) R)
variable (Ep : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R)

def Fix (i : ℕ) (x : Fin (r i) → L) : Prop := x ∈ BaseChangedCycles₂ yb d i ∧ (Ep i).map yb *ᵥ x - x ∈ BaseChangedBoundaries₂ yb d i

theorem map_smul'' {a b : Type} (c : R) (M : Matrix a b R) : (c • M).map yb = yb c • M.map yb := by
  ext; simp

theorem fix_zero (hf : ∀ i, d i * f i = f (i + 1) * dD i) (hfg : ChainHomotopic d (fun i => f i * g i) Ep) {i : ℕ}
    {x : Fin (r i) → L} (hx : Fix yb d Ep i x) (hg0 : (g i).map yb *ᵥ x ∈ BaseChangedBoundaries₂ yb dD i) : x ∈ BaseChangedBoundaries₂ yb d i := by
  have h1 := sub_mem_Bl_of_chainHomotopic yb d hfg hx.1
  have h2 := cm_B yb dD d f hf hg0
  rw [map_mul', ← mulVec_mulVec] at h1
  have e : x = (f i).map yb *ᵥ ((g i).map yb *ᵥ x) - ((f i).map yb *ᵥ ((g i).map yb *ᵥ x) - (Ep i).map yb *ᵥ x)
      - ((Ep i).map yb *ᵥ x - x) := by abel
  rw [e]
  exact Submodule.sub_mem _ (Submodule.sub_mem _ h2 h1) hx.2

theorem fix_T (T : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) (hT : IsChain d T)
    (hET : ChainHomotopic d (fun i => Ep i * T i) (fun i => T i * Ep i)) {i : ℕ} {x : Fin (r i) → L}
    (hx : Fix yb d Ep i x) : Fix yb d Ep i ((T i).map yb *ᵥ x) := by
  refine ⟨cm_Z yb d d T hT hx.1, ?_⟩
  have h1 := sub_mem_Bl_of_chainHomotopic yb d hET hx.1
  have h2 := cm_B yb d d T hT hx.2
  rw [map_mul', map_mul', ← mulVec_mulVec, ← mulVec_mulVec] at h1
  rw [mulVec_sub] at h2
  have e : (Ep i).map yb *ᵥ ((T i).map yb *ᵥ x) - (T i).map yb *ᵥ x =
      ((Ep i).map yb *ᵥ ((T i).map yb *ᵥ x) - (T i).map yb *ᵥ ((Ep i).map yb *ᵥ x)) +
      ((T i).map yb *ᵥ ((Ep i).map yb *ᵥ x) - (T i).map yb *ᵥ x) := by abel
  rw [e]
  exact Submodule.add_mem _ h1 h2

theorem fix_f (hf : ∀ i, d i * f i = f (i + 1) * dD i) (hfg : ChainHomotopic d (fun i => f i * g i) Ep)
    (hgf : ChainHomotopic dD (fun i => g i * f i) 1) {i : ℕ} {v : Fin (rD i) → L} (hv : v ∈ BaseChangedCycles₂ yb dD i) :
    Fix yb d Ep i ((f i).map yb *ᵥ v) := by
  have hZ := cm_Z yb dD d f hf hv
  refine ⟨hZ, ?_⟩
  have h1 := sub_mem_Bl_of_chainHomotopic yb d hfg hZ
  have h2 := sub_mem_Bl_of_chainHomotopic yb dD hgf hv
  have h1' : (1 : Matrix (Fin (rD i)) (Fin (rD i)) R).map yb = 1 := Matrix.map_one _ (map_zero yb) (map_one yb)
  simp only [Pi.one_apply] at h2
  rw [h1', one_mulVec] at h2
  have h3 := cm_B yb dD d f hf h2
  rw [map_mul', ← mulVec_mulVec] at h1
  rw [map_mul', ← mulVec_mulVec, mulVec_sub] at h3
  have e : (Ep i).map yb *ᵥ ((f i).map yb *ᵥ v) - (f i).map yb *ᵥ v =
      ((f i).map yb *ᵥ ((g i).map yb *ᵥ ((f i).map yb *ᵥ v)) - (f i).map yb *ᵥ v) -
      ((f i).map yb *ᵥ ((g i).map yb *ᵥ ((f i).map yb *ᵥ v)) - (Ep i).map yb *ᵥ ((f i).map yb *ᵥ v)) := by abel
  rw [e]
  exact Submodule.sub_mem _ h3 h1

theorem list_map_mulVec {Tt : Type} (T : Tt → ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) (i : ℕ) (x : Fin (r i) → L) :
    ∀ e : List (Tt × R), ((e.map fun p => p.2 • T p.1 i).sum).map yb *ᵥ x =
      (e.map fun p => yb p.2 • ((T p.1 i).map yb *ᵥ x)).sum
  | [] => by simp
  | p :: e => by
    rw [List.map_cons, List.sum_cons, map_add', add_mulVec, list_map_mulVec T i x e, map_smul'', smul_mulVec,
      List.map_cons, List.sum_cons]

theorem fix_of_GE {Tt : Type} (T : Tt → ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) (e : List (Tt × R)) (yt : Tt → L)
    (hd : ∀ i, d (i + 1) * d i = 0) (hEpP : ∀ i, Ep i * Ep i = Ep i) (hEpc : IsChain d Ep)
    (hT : ∀ t, IsChain d (T t)) (hTc : ∀ s t, ChainHomotopic d (fun i => T s i * T t i) (fun i => T t i * T s i))
    (hopE : ChainHomotopic d Ep (fun i => (e.map fun p => p.2 • T p.1 i).sum))
    (hlam : (e.map fun p => yb p.2 * yt p.1).sum ≠ 0) {i : ℕ} {x : Fin (r i) → L} (hx : x ∈ BaseChangedCycles₂ yb d i)
    (hge : ∀ t, ∃ k, ((T t i).map yb - yt t • (1 : Matrix (Fin (r i)) (Fin (r i)) L)) ^ k *ᵥ x ∈ BaseChangedBoundaries₂ yb d i) :
    Fix yb d Ep i x := by
  refine ⟨hx, ?_⟩
  have hBZ : ∀ y ∈ BaseChangedBoundaries₂ yb d i, y ∈ BaseChangedCycles₂ yb d i := fun y hy => mem_Zl_of_mem_Bl yb d hd hy
  refine core_vec (BaseChangedCycles₂ yb d i) (BaseChangedBoundaries₂ yb d i) ((Ep i).map yb) (fun y hy => cm_Z yb d d Ep hEpc hy)
    (fun y hy => cm_B yb d d Ep hEpc hy) (by rw [← map_mul', hEpP])
    (e.map fun p => ((T p.1 i).map yb, yb p.2, yt p.1)) ?_ ?_ ?_ ?_ ?_ x hx ?_
  · intro p hp y hy
    obtain ⟨q, _, rfl⟩ := List.mem_map.1 hp
    exact cm_Z yb d d (T q.1) (hT q.1) hy
  · intro p hp y hy
    obtain ⟨q, _, rfl⟩ := List.mem_map.1 hp
    exact cm_B yb d d (T q.1) (hT q.1) hy
  · intro p hp p' hp' y hy
    obtain ⟨q, _, rfl⟩ := List.mem_map.1 hp
    obtain ⟨q', _, rfl⟩ := List.mem_map.1 hp'
    have h := sub_mem_Bl_of_chainHomotopic yb d (hTc q.1 q'.1) hy
    rw [map_mul', map_mul', ← mulVec_mulVec, ← mulVec_mulVec] at h
    exact h
  · intro y hy
    have h := sub_mem_Bl_of_chainHomotopic yb d hopE hy
    rw [list_map_mulVec yb T i y e] at h
    rw [List.map_map]
    exact h
  · rw [List.map_map]; exact hlam
  · intro p hp
    obtain ⟨q, _, rfl⟩ := List.mem_map.1 hp
    exact hge q.1

def GenEigenSubmodule {Tt : Type} (T : Tt → ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) (yt : Tt → L) (hT : ∀ t, IsChain d (T t))
    (hd : ∀ i, d (i + 1) * d i = 0) (i : ℕ) : Submodule L (Fin (r i) → L) where
  carrier := {x | x ∈ BaseChangedCycles₂ yb d i ∧ ∀ t, ∃ k, ((T t i).map yb - yt t • (1 : Matrix (Fin (r i)) (Fin (r i)) L)) ^ k *ᵥ x ∈ BaseChangedBoundaries₂ yb d i}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ => ⟨0, by simp⟩⟩
  add_mem' := by
    intro x y hx hy
    refine ⟨Submodule.add_mem _ hx.1 hy.1, fun t => ?_⟩
    obtain ⟨k1, h1⟩ := hx.2 t
    obtain ⟨k2, h2⟩ := hy.2 t
    have hN : ∀ z ∈ BaseChangedBoundaries₂ yb d i, ((T t i).map yb - yt t • (1 : Matrix (Fin (r i)) (Fin (r i)) L)) *ᵥ z ∈ BaseChangedBoundaries₂ yb d i :=
      fun z hz => by
        rw [sub_mulVec, smul_mulVec, one_mulVec]
        exact Submodule.sub_mem _ (cm_B yb d d (T t) (hT t) hz) (Submodule.smul_mem _ _ hz)
    refine ⟨k1 + k2, ?_⟩
    rw [mulVec_add]
    refine Submodule.add_mem _ ?_ ?_
    · rw [add_comm, pow_add, ← mulVec_mulVec]; exact pow_pres _ _ hN _ _ h1
    · rw [pow_add, ← mulVec_mulVec]; exact pow_pres _ _ hN _ _ h2
  smul_mem' := by
    intro c x hx
    refine ⟨Submodule.smul_mem _ c hx.1, fun t => ?_⟩
    obtain ⟨k, h⟩ := hx.2 t
    exact ⟨k, by rw [mulVec_smul]; exact Submodule.smul_mem _ c h⟩

end fix

section lin2
variable {R : Type} [CommRing R] {L : Type} [Field L] (yb : R →+* L)

theorem span_pres {k m : ℕ} {H : Type} (G : H → Matrix (Fin k) (Fin k) R) (S : Submodule L (Fin k → L))
    (hG : ∀ h, ∀ v ∈ S, (G h).map yb *ᵥ v ∈ S) (M : Matrix (Fin k) (Fin k) R)
    (hM : M ∈ Submodule.span R (Set.range G)) : ∀ v ∈ S, M.map yb *ᵥ v ∈ S := by
  induction hM using Submodule.span_induction with
  | mem x hx => obtain ⟨h, rfl⟩ := hx; exact hG h
  | zero => intro v _; simp
  | add x y _ _ hx hy => intro v hv; rw [map_add', add_mulVec]; exact Submodule.add_mem _ (hx v hv) (hy v hv)
  | smul a x _ hx => intro v hv; rw [map_smul'' yb, smul_mulVec]; exact Submodule.smul_mem _ _ (hx v hv)

theorem zero_of_pres {k k' : ℕ} (dm : Matrix (Fin k') (Fin k) R)
    (hpres : ∀ M : Matrix (Fin k) (Fin k) R, ∀ v : Fin k → L, dm.map yb *ᵥ v = 0 → dm.map yb *ᵥ (M.map yb *ᵥ v) = 0)
    (v : Fin k → L) (hv : dm.map yb *ᵥ v = 0) (hv0 : v ≠ 0) : ∀ a b, yb (dm a b) = 0 := by
  obtain ⟨b0, hb0⟩ : ∃ b0, v b0 ≠ 0 := by
    by_contra h; exact hv0 (funext fun j => by_contra fun hj => h ⟨j, hj⟩)
  intro a b
  let E : Matrix (Fin k) (Fin k) R := fun i j => if i = b ∧ j = b0 then 1 else 0
  have h := congrFun (hpres E v hv) a
  have hE : E.map yb *ᵥ v = fun i => if i = b then v b0 else 0 := by
    funext i
    show ∑ j, yb (if i = b ∧ j = b0 then 1 else 0) * v j = _
    by_cases hi : i = b
    · subst hi; simp [apply_ite yb, ite_mul]
    · simp [hi]
  rw [hE] at h
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  exact (mul_eq_zero.1 h).resolve_right hb0

theorem finrank_count {m k : ℕ} (W B : Submodule L (Fin m → L)) (hBW : B ≤ W) (G : Matrix (Fin k) (Fin m) L)
    (hsurj : ∀ v, ∃ x ∈ W, G *ᵥ x = v) (hker : ∀ x ∈ W, G *ᵥ x = 0 ↔ x ∈ B) :
    Module.finrank L W - Module.finrank L B = k := by
  let φ : W →ₗ[L] (Fin k → L) := G.mulVecLin.domRestrict W
  have hr : LinearMap.range φ = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro v
    obtain ⟨x, hx, rfl⟩ := hsurj v
    exact ⟨⟨x, hx⟩, rfl⟩
  have hk : LinearMap.ker φ = B.comap W.subtype := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply]
    exact hker x.1 x.2
  have h := LinearMap.finrank_range_add_finrank_ker φ
  rw [hr, hk, finrank_top, Module.finrank_fin_fun, (Submodule.comapSubtypeEquivOfLe hBW).finrank_eq] at h
  omega

end lin2
end ArtinGaloisProofs.GeneralisedEigenspaceDimension
