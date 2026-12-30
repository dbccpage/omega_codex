import Gln.GaussianModel.AbcAndZeta.ModuloPrime.SpectralMeasure.Orbit.Lines
later_mathlib

open Matrix ValuedModule

noncomputable section

namespace ModP.SpectralMeasure

open CenteredFamily IsSelfAbsorbing

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {W : GaussianModel K} [W.IsModP p]
  {S : SpectralMeasure W p} {n : ℕ} {δ : Profile}

local notation "R" => ZMod (p ^ n)
local notation "X" => ValuedModule.Sub (S.characters n δ)
local notation "𝒳" => ValuedModule.Carrier (S.characters n δ)
local notation "π" => (p : R) ^ (n - 1)

def torsionDiagonal (d : ℕ) : X (Fin 2) := .comap !![1, -1; p ^ d, 0] ⊥

local notation "Λ" d:max => (torsionDiagonal d : X (Fin 2))

@[simp] theorem mem_torsionDiagonal {d} {a : Fin 2 → 𝒳} :
    a ∈ Λ d ↔ a 0 = a 1 ∧ (p : R) ^ d • a 0 = 0 := by
  simp [torsionDiagonal, funext_iff, onTuples_apply, add_neg_eq_zero]

theorem HasOrbit.torsionDiagonal_succ {d q : ℕ} (h : HasOrbit (Λ (d + 1)) ![0, q]) :
    HasOrbit (Λ (d + 2)) ![0, p * q] := by
  let multiples (j : Fin (p + 1)) := (p : R) • selectionMatrix R ![none, some j]
  let z := Finset.univ.inf fun j => (Λ (d + 1)).comap (multiples j)
  have mem_z (a) :
      a ∈ z ↔ (∀ j, (p : R) • a none = (p : R) • a (some j)) ∧ (p : R) ^ (d + 2) • a none = 0 := by
    simp [z, multiples, Sub.mem_finset_inf, onTuples_smul, forall_and, pow_succ, mul_smul]
  let sums (i : Fin (p + 1)) : Matrix (Fin 2) (Option (Fin (p + 1))) R :=
    of ![(·.elim (p + 1) (-Pi.single i 1)), (·.elim 0 (1 - Pi.single i 1))]
  have sums_apply (i a) :
      (sums i).onTuples 𝒳 a = ![(p : R) • a none + a none - a i, ∑ j, a (some j) - a i] := by
    simp [sums, funext_iff, onTuples_apply, Pi.single_apply, sub_smul, add_smul, ← sub_eq_add_neg]
  have killed (i a) (ha : a ∈ z) :
      (p : R) ^ (d + 1) • ((p : R) • a none + a none - a (some i)) = 0 := by
    simpa [smul_sub, pow_succ, mul_smul, ← ((mem_z a).1 ha).1] using ((mem_z a).1 ha).2
  let y (i) := z ⊓ (Λ (d + 1)).comap (sums i)
  have mem (i a) : a ∈ y i ↔ a ∈ z ∧ (p : R) • a none + a none = ∑ j, a (some j) := by
    simpa [y, sums_apply] using fun ha _ => killed i a ha
  let w (i : Fin (p + 1)) (k : Option (Fin (p + 1))) := if k = none ∨ k = i then 0 else q
  have orbit (i) : HasOrbit (y i) (w i) := by
    have graded : (sums i).IsGraded ![0, q] (w i) := by
      simp [IsGraded, sums, w, Option.forall, Pi.single_apply, imp.swap (b := _ = i)]
    refine .inf (.finset_inf fun j _ => ?_) (h.comap graded)
    obtain rfl | ne := eq_or_ne j i
    · exact .comap .zero (by simp +contextual [IsGraded, multiples, selectionMatrix, w])
    · exact h.comap (by simp +contextual [IsGraded, multiples, selectionMatrix, w, ne])
  have same (i) : y i = y 0 := Sub.ext (by simp [mem])
  have total : HasOrbit (y 0) (∑ i, w i) :=
    Finset.sum_induction w _ (fun _ _ => HasOrbit.add) .zero fun i _ => same i ▸ orbit i
  have weights (k) : (∑ i, w i) k = ![0, p * q] (k.elim 0 1) := by
    cases k <;> simp [w, Finset.sum_ite, Finset.filter_ne]
  have preimage : Λ (d + 2) = (y 0).comap (selectionMatrix R (·.elim 0 1)) := Sub.ext fun a => by
    have equal : a 0 = a 1 ↔
        (p : R) • a 0 = (p : R) • a 1 ∧ (p : R) • a 0 + a 0 = (p : R) • a 1 + a 1 := by grind
    simp [mem, mem_z, add_smul, ← Nat.cast_smul_eq_nsmul R, equal, and_right_comm]
  exact preimage ▸ total.comap (isGraded_selectionMatrix _ weights)

variable [NeZero n]

theorem smul_eq_zero_iff_exists {a : 𝒳} : (p : R) • a = 0 ↔ ∃ u, π • u = a := by
  refine ⟨fun zero => ?_, fun ⟨u, eq⟩ => by
    simp [← eq, smul_smul, mul_pow_sub_one (NeZero.ne n), ← Nat.cast_pow p n]⟩
  let V := S.filtration n (.onAllDigits δ)
  let scalar (c : R) : Matrix Unit Unit R := of fun _ _ => c
  let kernel : X Unit := .comap (scalar p) ⊥
  let image : X Unit := .map (scalar π) ⊤
  let e := Pi.constAddMonoidHom Unit R
  have along {c} {x y : X Unit} (maps : scalar c ∈ x.hom y) :
      x.family.LeAlong (DistribSMul.toAddMonoidHom _ c) y.family :=
    (mem_hom_iff_leAlong.1 maps).congr (by simp [scalar, funext_iff, vecMul, dotProduct, mul_comm])
  have bounded : kernel.family.LeAlong e V := .of_le_left family_le (.pi_left fun _ => le_self)
  have zero_le : (⊥ : X Unit).family.LeAlong e 0 := by simp only [family_bot, LeAlong.zero_left]
  have killed : kernel.family.LeAlong (e ∘ nsmulAddMonoidHom (p ^ 1)) 0 :=
    ((along (Sub.mem_hom_infComap ⊤ _ ⊥)).trans zero_le).congr (by simp [e, funext_iff])
  have below := leAlong_meetAlong bounded killed
  rw [S.meetAlong_zero_eq_restrict (Nat.sub_add_cancel NeZero.one_le)] at below
  have read : V.LeAlong (Pi.evalAddMonoidHom _ ()) (⊤ : X Unit).family := by
    rw [family_top]
    exact .pi_right (s := ()) (f := id) le_self
  have above : V.LeAlong (nsmulAddMonoidHom (p ^ (n - 1)) ∘ (· ())) image.family :=
    (read.trans (along (Sub.mem_hom_mapSup ⊤ _ ⊥))).congr (by simp)
  have le : kernel ≤ image := le_iff_family_le.2 (below.trans (restrict_leAlong_iff.2 above))
  have mem : (fun _ => a) ∈ kernel := by simpa [kernel, scalar, funext_iff, onTuples_apply]
  obtain ⟨u, -, eq⟩ := Sub.mem_map.1 (le mem)
  exact ⟨u (), by simpa [scalar, onTuples_apply] using congrFun eq ()⟩

theorem hasOrbit_diagonal (base : HasOrbit (S.line δ π) ![0, 1]) :
    HasOrbit (S.line δ (1 : R)) ![0, p ^ n] := by
  have image : Λ 1 = (S.line δ π).map !![π, 0; 0, 1] := Sub.ext fun a =>
    calc _ ↔ ∃ u, π • u = a 0 ∧ π • u = a 1 := by
          grind [mem_torsionDiagonal, pow_one, smul_eq_zero_iff_exists]
      _ ↔ _ := by simp [Sub.mem_map, Fin.exists_fin_succ_pi, funext_iff, onTuples_apply]
  have all (d) : HasOrbit (Λ (d + 1)) ![0, p ^ d] := by
    induction d with
    | zero => exact image ▸ base.map (by simp [IsGraded])
    | succ d ih => exact pow_succ' p d ▸ ih.torsionDiagonal_succ
  have diagonal : S.line δ 1 = Λ (n + 1) := by simp [Sub.ext_iff, pow_succ, ← Nat.cast_pow]
  exact diagonal ▸ all n

end ModP.SpectralMeasure
