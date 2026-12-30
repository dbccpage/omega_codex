import Gln.ArtinConjecture.GaloisFields.Statements.FamilyComplexes.FiniteLevelAndLimit
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ComplexRankBound
open ArtinGalois.Fam

section lin
variable {L : Type} [Field L]

def Bd {r : ℕ → ℕ} (d : ∀ i, Matrix (Fin (r (i + 1))) (Fin (r i)) L) : ∀ i, Submodule L (Fin (r i) → L)
  | 0 => ⊥
  | i + 1 => LinearMap.range (d i).mulVecLin

def Sys {T : Type} {r : ℕ → ℕ} (d : ∀ i, Matrix (Fin (r (i + 1))) (Fin (r i)) L) (i : ℕ)
    (A : T → Matrix (Fin (r i)) (Fin (r i)) L) (f : T → L) : Prop :=
  ∃ x : Fin (r i) → L, x ∈ LinearMap.ker (d i).mulVecLin ∧ x ∉ Bd d i ∧
    ∀ t, ∃ k : ℕ, (A t - f t • (1 : Matrix _ _ L)) ^ k *ᵥ x ∈ Bd d i

theorem sys_congr {T : Type} {r r' : ℕ → ℕ} (e : r = r') {d : ∀ i, Matrix (Fin (r (i + 1))) (Fin (r i)) L}
    {d' : ∀ i, Matrix (Fin (r' (i + 1))) (Fin (r' i)) L} {i : ℕ} {A : T → Matrix (Fin (r i)) (Fin (r i)) L}
    {A' : T → Matrix (Fin (r' i)) (Fin (r' i)) L} {f : T → L}
    (hd : ∀ j a b a' b', a.val = a'.val → b.val = b'.val → d j a b = d' j a' b')
    (hA : ∀ t a b a' b', a.val = a'.val → b.val = b'.val → A t a b = A' t a' b')
    (h : Sys d i A f) : Sys d' i A' f := by
  subst e
  have h1 : d = d' := funext fun j => Matrix.ext fun a b => hd j a b a b rfl rfl
  have h2 : A = A' := funext fun t => Matrix.ext fun a b => hA t a b a b rfl rfl
  rw [← h1, ← h2]; exact h

variable {T : Type} {r : ℕ → ℕ} (d : ∀ i, Matrix (Fin (r (i + 1))) (Fin (r i)) L) (i : ℕ)
  (A : T → Matrix (Fin (r i)) (Fin (r i)) L)

theorem sys_root {f : T → L} (hB : ∀ t, ∀ x ∈ Bd d i, A t *ᵥ x ∈ Bd d i) (h : Sys d i A f) (t : T) :
    (A t).charpoly.eval (f t) = 0 := by
  obtain ⟨x, -, hx, hk⟩ := h
  obtain ⟨k, hk⟩ := hk t
  by_contra hne
  set M := A t - f t • (1 : Matrix _ _ L) with hM
  have hu : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro h0; apply hne
    rw [Matrix.eval_charpoly, show Matrix.scalar (Fin (r i)) (f t) - A t = -M by
      rw [hM, neg_sub, Matrix.smul_one_eq_diagonal]; rfl, Matrix.det_neg, h0, mul_zero]
  have hinj : Function.Injective M.mulVec := Matrix.mulVec_injective_of_isUnit hu
  have hmap : ∀ y ∈ Bd d i, M *ᵥ y ∈ Bd d i := fun y hy => by
    rw [hM, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    exact sub_mem (hB t y hy) (Submodule.smul_mem _ _ hy)
  let g : Bd d i →ₗ[L] Bd d i := M.mulVecLin.restrict hmap
  have hs : Function.Surjective g := LinearMap.surjective_of_injective fun a b hab =>
    Subtype.ext (hinj (congrArg Subtype.val hab))
  have key : ∀ y, M *ᵥ y ∈ Bd d i → y ∈ Bd d i := fun y hy => by
    obtain ⟨z, hz⟩ := hs ⟨_, hy⟩
    rw [← hinj (congrArg Subtype.val hz)]; exact z.2
  have all : ∀ (k : ℕ) y, M ^ k *ᵥ y ∈ Bd d i → y ∈ Bd d i := by
    intro k
    induction k with
    | zero => intro y hy; simpa using hy
    | succ k ih => exact fun y hy => key y (ih _ (by rwa [Matrix.mulVec_mulVec, ← pow_succ]))
  exact hx (all k x hk)

theorem sys_count
    (hZ : ∀ t, ∀ x ∈ LinearMap.ker (d i).mulVecLin, A t *ᵥ x ∈ LinearMap.ker (d i).mulVecLin)
    (hB : ∀ t, ∀ x ∈ Bd d i, A t *ᵥ x ∈ Bd d i)
    (hc : ∀ s t, ∀ x ∈ LinearMap.ker (d i).mulVecLin, A s *ᵥ (A t *ᵥ x) - A t *ᵥ (A s *ᵥ x) ∈ Bd d i) :
    {f : T → L | Sys d i A f}.Finite ∧ {f : T → L | Sys d i A f}.ncard ≤ r i := by
  set Z := LinearMap.ker (d i).mulVecLin
  set P := (Bd d i).comap Z.subtype
  let a : T → Module.End L Z := fun t => (A t).mulVecLin.restrict (hZ t)
  have haP : ∀ t, P ≤ P.comap (a t) := fun t x hx => hB t _ hx
  let q : T → Module.End L (Z ⧸ P) := fun t => P.mapQ P (a t) (haP t)
  have hcm : ∀ s t, Commute (q s) (q t) := by
    intro s t
    refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
    show Submodule.Quotient.mk (a s (a t x)) = Submodule.Quotient.mk (a t (a s x))
    rw [Submodule.Quotient.eq]
    exact hc s t x.1 x.2
  let W : (T → L) → Submodule L (Z ⧸ P) := fun f => ⨅ t, (q t).maxGenEigenspace (f t)
  have hind : iSupIndep W := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo q
    fun s t μ => Module.End.mapsTo_maxGenEigenspace_of_comm (hcm t s) μ
  have hne : ∀ f, Sys d i A f → W f ≠ ⊥ := by
    rintro f ⟨x, hxZ, hxB, hk⟩ h0
    apply hxB
    have hmem : P.mkQ ⟨x, hxZ⟩ ∈ W f := by
      rw [Submodule.mem_iInf]
      intro t
      obtain ⟨k, hk⟩ := hk t
      rw [Module.End.mem_maxGenEigenspace]
      refine ⟨k, ?_⟩
      have key : ∀ (k : ℕ) (z : Z), ∃ w : Z, ((q t - f t • 1) ^ k) (P.mkQ z) = P.mkQ w ∧
          (w : Fin (r i) → L) = (A t - f t • (1 : Matrix _ _ L)) ^ k *ᵥ (z : Fin (r i) → L) := by
        intro k
        induction k with
        | zero => exact fun z => ⟨z, rfl, by simp⟩
        | succ k ih =>
          intro z
          obtain ⟨w, hw, hw'⟩ := ih z
          refine ⟨a t w - f t • w, ?_, ?_⟩
          · rw [pow_succ', Module.End.mul_apply, hw]; rfl
          · rw [pow_succ', ← Matrix.mulVec_mulVec, ← hw', Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
            rfl
      obtain ⟨w, hw, hw'⟩ := key k ⟨x, hxZ⟩
      rw [hw]
      refine (Submodule.Quotient.mk_eq_zero P).2 ?_
      show (w : Fin (r i) → L) ∈ Bd d i
      rw [hw']; exact hk
    rw [h0, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmem
    exact hmem
  let _ : Fintype {f // W f ≠ ⊥} := hind.fintypeNeBotOfFiniteDimensional
  have hfin : {f | W f ≠ ⊥}.Finite := Set.finite_coe_iff.1 (inferInstanceAs (Finite {f // W f ≠ ⊥}))
  refine ⟨hfin.subset hne, ?_⟩
  calc {f : T → L | Sys d i A f}.ncard ≤ {f | W f ≠ ⊥}.ncard := Set.ncard_le_ncard hne hfin
    _ = Fintype.card {f // W f ≠ ⊥} := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card]; rfl
    _ ≤ Module.finrank L (Z ⧸ P) := hind.subtype_ne_bot_le_finrank
    _ ≤ Module.finrank L Z := Submodule.finrank_quotient_le P
    _ ≤ Module.finrank L (Fin (r i) → L) := Submodule.finrank_le _
    _ = r i := Module.finrank_fin_fun L

end lin
end ArtinGaloisProofs.ComplexRankBound
