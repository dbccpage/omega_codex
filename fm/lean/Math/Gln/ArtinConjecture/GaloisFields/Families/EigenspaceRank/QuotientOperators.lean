import Gln.ArtinConjecture.GaloisFields.Families.EigenspaceRank.IdempotentFixesEigenvectors
set_option autoImplicit false
open Matrix
namespace ArtinGaloisProofs.GeneralisedEigenspaceDimension
open ArtinGalois.Fam

section qv
variable {L : Type} [Field L] {n : ℕ} (Z B : Submodule L (Fin n → L))

abbrev CyclesModBoundaries := ↥Z ⧸ B.comap Z.subtype

open Classical in
noncomputable def opQ (M : Matrix (Fin n) (Fin n) L) : Module.End L (CyclesModBoundaries Z B) :=
  if h : (∀ x ∈ Z, M *ᵥ x ∈ Z) ∧ (∀ x ∈ B, M *ᵥ x ∈ B) then
    (B.comap Z.subtype).mapQ (B.comap Z.subtype)
      (LinearMap.codRestrict Z (M.mulVecLin.domRestrict Z) (fun x => h.1 x.1 x.2))
      (fun x hx => h.2 x.1 hx)
  else 0

theorem quotientOperator_mk (M : Matrix (Fin n) (Fin n) L) (hZ : ∀ x ∈ Z, M *ᵥ x ∈ Z) (hB : ∀ x ∈ B, M *ᵥ x ∈ B) (x : Z) :
    opQ Z B M (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨M *ᵥ x.1, hZ x.1 x.2⟩ := by
  rw [opQ, dif_pos ⟨hZ, hB⟩]; rfl

theorem mk_eq_mk {x y : Z} : (Submodule.Quotient.mk x : CyclesModBoundaries Z B) = Submodule.Quotient.mk y ↔ x.1 - y.1 ∈ B := by
  rw [Submodule.Quotient.eq]; simp

theorem mk_eq_zero' {x : Z} : (Submodule.Quotient.mk x : CyclesModBoundaries Z B) = 0 ↔ x.1 ∈ B := by
  rw [Submodule.Quotient.mk_eq_zero]; simp

theorem cyclesModBoundaries_end_ext {f g : Module.End L (CyclesModBoundaries Z B)}
    (h : ∀ z : Z, f (Submodule.Quotient.mk z) = g (Submodule.Quotient.mk z)) : f = g :=
  LinearMap.ext fun q => Submodule.Quotient.induction_on _ q h

theorem pow_pres (N : Matrix (Fin n) (Fin n) L) (S : Submodule L (Fin n → L)) (h : ∀ x ∈ S, N *ᵥ x ∈ S) :
    ∀ m, ∀ x ∈ S, (N ^ m) *ᵥ x ∈ S
  | 0, x, hx => by simpa using hx
  | m + 1, x, hx => by rw [pow_succ, ← mulVec_mulVec]; exact pow_pres N S h m _ (h x hx)

theorem quotientOperator_pow (N : Matrix (Fin n) (Fin n) L) (hZ : ∀ x ∈ Z, N *ᵥ x ∈ Z) (hB : ∀ x ∈ B, N *ᵥ x ∈ B) :
    ∀ m, opQ Z B (N ^ m) = (opQ Z B N) ^ m
  | 0 => cyclesModBoundaries_end_ext Z B fun z => by
      rw [quotientOperator_mk Z B _ (pow_pres N Z hZ 0) (pow_pres N B hB 0), pow_zero (opQ Z B N), Module.End.one_apply, mk_eq_mk]
      simp
  | m + 1 => cyclesModBoundaries_end_ext Z B fun z => by
      rw [pow_succ (opQ Z B N), Module.End.mul_apply, quotientOperator_mk Z B N hZ hB, ← quotientOperator_pow N hZ hB m,
        quotientOperator_mk Z B _ (pow_pres N Z hZ _) (pow_pres N B hB _), quotientOperator_mk Z B _ (pow_pres N Z hZ _) (pow_pres N B hB _),
        mk_eq_mk]
      show N ^ (m + 1) *ᵥ (z : Fin n → L) - N ^ m *ᵥ (N *ᵥ (z : Fin n → L)) ∈ B
      rw [pow_succ, ← mulVec_mulVec, sub_self]
      exact B.zero_mem

theorem list_sum_smul_quotientOperator_mk (l : List (Matrix (Fin n) (Fin n) L × L × L)) (hZ : ∀ p ∈ l, ∀ x ∈ Z, p.1 *ᵥ x ∈ Z)
    (hB : ∀ p ∈ l, ∀ x ∈ B, p.1 *ᵥ x ∈ B) (z : Z) :
    ∃ w : Z, w.1 = (l.map fun p => p.2.1 • (p.1 *ᵥ z.1)).sum ∧
      ((l.map fun p => p.2.1 • opQ Z B p.1).sum) (Submodule.Quotient.mk z) = Submodule.Quotient.mk w := by
  induction l with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons p l ih =>
    obtain ⟨w, hw1, hw2⟩ := ih (fun q hq => hZ q (List.mem_cons.2 (Or.inr hq)))
      (fun q hq => hB q (List.mem_cons.2 (Or.inr hq)))
    have hp : p ∈ p :: l := List.mem_cons.2 (Or.inl rfl)
    refine ⟨p.2.1 • ⟨p.1 *ᵥ z.1, hZ p hp _ z.2⟩ + w, by simp [hw1], ?_⟩
    rw [List.map_cons, List.sum_cons, LinearMap.add_apply, LinearMap.smul_apply, hw2, quotientOperator_mk Z B p.1 (hZ p hp) (hB p hp)]
    rfl

theorem core_vec (Pm : Matrix (Fin n) (Fin n) L) (hPZ : ∀ x ∈ Z, Pm *ᵥ x ∈ Z) (hPB : ∀ x ∈ B, Pm *ᵥ x ∈ B)
    (hPP : Pm * Pm = Pm) (l : List (Matrix (Fin n) (Fin n) L × L × L))
    (hZ : ∀ p ∈ l, ∀ x ∈ Z, p.1 *ᵥ x ∈ Z) (hB : ∀ p ∈ l, ∀ x ∈ B, p.1 *ᵥ x ∈ B)
    (hc : ∀ p ∈ l, ∀ p' ∈ l, ∀ x ∈ Z, p.1 *ᵥ (p'.1 *ᵥ x) - p'.1 *ᵥ (p.1 *ᵥ x) ∈ B)
    (hPs : ∀ x ∈ Z, Pm *ᵥ x - (l.map fun p => p.2.1 • (p.1 *ᵥ x)).sum ∈ B)
    (hlam : (l.map fun p => p.2.1 * p.2.2).sum ≠ 0) (x : Fin n → L) (hx : x ∈ Z)
    (hq : ∀ p ∈ l, ∃ m, (p.1 - p.2.2 • (1 : Matrix (Fin n) (Fin n) L)) ^ m *ᵥ x ∈ B) : Pm *ᵥ x - x ∈ B := by
  have key := core_Q (opQ Z B Pm) (cyclesModBoundaries_end_ext Z B fun z => by
      simp only [Module.End.mul_apply, quotientOperator_mk Z B Pm hPZ hPB]
      rw [mk_eq_mk]
      simp [mulVec_mulVec, hPP])
    (l.map fun p => (opQ Z B p.1, p.2))
    (by
      intro a ha b hb
      obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
      obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
      refine cyclesModBoundaries_end_ext Z B fun z => ?_
      dsimp only
      simp only [Module.End.mul_apply, quotientOperator_mk Z B b'.1 (hZ b' hb') (hB b' hb'),
        quotientOperator_mk Z B a'.1 (hZ a' ha') (hB a' ha')]
      rw [mk_eq_mk]
      exact hc a' ha' b' hb' _ z.2)
    (by
      rw [List.map_map]
      refine cyclesModBoundaries_end_ext Z B fun z => ?_
      obtain ⟨w, hw1, hw2⟩ := list_sum_smul_quotientOperator_mk Z B l hZ hB z
      have e : (l.map ((fun p : Module.End L (CyclesModBoundaries Z B) × L × L => p.2.1 • p.1) ∘ fun p => (opQ Z B p.1, p.2))) =
          l.map fun p => p.2.1 • opQ Z B p.1 := rfl
      rw [e, hw2, quotientOperator_mk Z B Pm hPZ hPB, mk_eq_mk, hw1]
      exact hPs _ z.2)
    (by rw [List.map_map]; exact hlam)
    (Submodule.Quotient.mk ⟨x, hx⟩)
    (by
      intro a ha
      obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
      obtain ⟨m, hm⟩ := hq a' ha'
      refine ⟨m, ?_⟩
      dsimp only
      have hNZ : ∀ y ∈ Z, (a'.1 - a'.2.2 • (1 : Matrix (Fin n) (Fin n) L)) *ᵥ y ∈ Z := fun y hy => by
        rw [sub_mulVec, smul_mulVec, one_mulVec]; exact Z.sub_mem (hZ a' ha' y hy) (Z.smul_mem _ hy)
      have hNB : ∀ y ∈ B, (a'.1 - a'.2.2 • (1 : Matrix (Fin n) (Fin n) L)) *ᵥ y ∈ B := fun y hy => by
        rw [sub_mulVec, smul_mulVec, one_mulVec]; exact B.sub_mem (hB a' ha' y hy) (B.smul_mem _ hy)
      have e : opQ Z B a'.1 - algebraMap L (Module.End L (CyclesModBoundaries Z B)) a'.2.2 =
          opQ Z B (a'.1 - a'.2.2 • (1 : Matrix (Fin n) (Fin n) L)) := cyclesModBoundaries_end_ext Z B fun z => by
        rw [LinearMap.sub_apply, Module.algebraMap_end_apply, quotientOperator_mk Z B _ hNZ hNB, quotientOperator_mk Z B _ (hZ a' ha') (hB a' ha'),
          ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub, mk_eq_mk]
        simp [sub_mulVec, smul_mulVec]
      rw [e, ← quotientOperator_pow Z B _ hNZ hNB, quotientOperator_mk Z B _ (pow_pres _ Z hNZ m) (pow_pres _ B hNB m), mk_eq_zero']
      exact hm)
  rw [quotientOperator_mk Z B Pm hPZ hPB, mk_eq_mk] at key
  exact key

end qv
end ArtinGaloisProofs.GeneralisedEigenspaceDimension
