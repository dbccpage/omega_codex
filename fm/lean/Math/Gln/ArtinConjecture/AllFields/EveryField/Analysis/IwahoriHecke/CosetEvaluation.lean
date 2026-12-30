import Gln.ArtinConjecture.AllFields.EveryField.Analysis.IwahoriHecke.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.IwahoriHecke.HeckeRepresentatives
import Gln.ArtinConjecture.AllFields.IwahoriLevel.IwahoriFactorization
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.UniformisersDigits
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.An.IwAux
open ArtinSoluble ArtinSoluble.L ArtinSoluble.C.Rec
variable {p N j : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {x : GL (Fin N) K} {z : Kˣ}

theorem tame : Loc.IsTame (Loc.units K) where
  nontrivial := ⟨.mk0 _ (LF.p_ne p K), LF.norm_p_lt p K⟩
  norm_eq _ := Loc.IwahoriGroup₂.mem_units.1
  mem u h := Loc.IwahoriGroup₂.mem_units.2 <| by
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (h.trans_eq (norm_one (α := K)).symm).ne
    rwa [sub_add_cancel, norm_one, max_eq_right h.le] at this

theorem mem_loc : x ∈ Loc.iwahoriSubgroupWithDiagonal (Fin N) (Loc.units K) ↔ x ∈ Vec.cpt K N ∧ ∀ i j, j < i → ‖x i j‖ < 1 := by
  refine ⟨fun h => ⟨Loc.IwahoriGroup₂.mem_maxCompact_iff_det.1 (Loc.IwahoriGroup₂.iwahori_le_maxCompact_of_isTame (ι := Fin N) (F := K) tame h), ((Loc.IwahoriGroup₂.mem_iw' (ι := Fin N) (F := K) tame).1 h).1.2⟩, fun h => ?_⟩
  have := (Loc.IwahoriGroup₂.mem_maxCompact_iff_diag (g := x) ⟨h.1.1, h.2⟩).1 (Loc.IwahoriGroup₂.mem_maxCompact_iff_det.2 h.1)
  exact (Loc.IwahoriGroup₂.mem_iw' (ι := Fin N) (F := K) tame).2 ⟨⟨h.1.1, h.2⟩, fun i => ⟨.mk0 _ (norm_ne_zero_iff.1 ((this i).trans_ne one_ne_zero)), Loc.IwahoriGroup₂.mem_units.2 (this i), rfl⟩⟩

theorem iwahori_eq_local_iwahori : iwahoriSubgroup₈ K N = Loc.iwahoriSubgroupWithDiagonal (Fin N) (Loc.units K) :=
  Subgroup.closure_eq_of_le (G := GL (Fin N) K) _ (fun x h => (mem_loc (x := x)).2 h) fun x h => Subgroup.subset_closure ((mem_loc (x := x)).1 h)

theorem to_loc (h : x ∈ iwahoriSubgroup₈ K N) : x ∈ Loc.iwahoriSubgroupWithDiagonal (Fin N) (Loc.units K) := by rwa [iwahori_eq_local_iwahori] at h

theorem facts {F : Type} [NormedField F] [IsUltrametricDist F] (_ : ProperSpace F) (t : Loc.IsTame (Loc.units F)) (J : Subgroup (GL (Fin N) F))
    (e : J = Loc.iwahoriSubgroupWithDiagonal (Fin N) (Loc.units F)) :
    IsOpen (J : Set (GL (Fin N) F)) ∧ IsCompact (J : Set (GL (Fin N) F)) ∧ ∀ c : GL (Fin N) F ⧸ J, (MulAction.orbit J c).Finite := by
  subst e
  have o := Loc.IwahoriGroup₂.isOpen_iw' (ι := Fin N) t
  exact ⟨o, Loc.IwahoriGroup₂.isCompact_maxCompact'.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ o) (Loc.IwahoriGroup₂.iwahori_le_maxCompact_of_isTame t),
    Loc.IwahoriGroup₂.finite_orbit' t (Loc.IwahoriGroup₂.iwahori_le_maxCompact_of_isTame t) le_rfl⟩

theorem fin (c : GL (Fin N) K ⧸ iwahoriSubgroup₈ K N) : (MulAction.orbit (iwahoriSubgroup₈ K N) c).Finite :=
  (facts (F := K) (N := N) (LF.proper p K) tame (iwahoriSubgroup₈ K N) iwahori_eq_local_iwahori).2.2 c

theorem T_eq : IwahoriModuleEnd.T x = Loc.hk ℤ (iwahoriSubgroup₈ K N) (iwahoriSubgroup₈ K N) x⁻¹ := rfl

theorem T_one : IwahoriModuleEnd.T (1 : GL (Fin N) K) = 1 :=
  Finsupp.lhom_ext fun c n => QuotientGroup.induction_on c fun c => Loc.hecke_single_of_le_of_mem le_rfl (inv_mem (one_mem _)) c n

theorem norm_mul_le {A B : Matrix (Fin N) (Fin N) K} {a b : ℝ} (hA : ∀ i j, ‖A i j‖ ≤ a) (hB : ∀ i j, ‖B i j‖ ≤ b) (i j) :
    ‖(A * B) i j‖ ≤ a * b :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty ⟨i, Finset.mem_univ _⟩ fun k _ => norm_mul_le_of_le (hA i k) (hB k j)

theorem norm_sum_lt {α : Type} {s : Finset α} {f : α → K} {c : ℝ} (h0 : 0 < c) (h : ∀ i ∈ s, ‖f i‖ < c) : ‖∑ i ∈ s, f i‖ < c :=
  Finset.sum_induction f (‖·‖ < c) (fun a b ha hb => (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt ha hb)) (by rwa [norm_zero]) h

theorem norm_one_le (i j) : ‖(1 : Matrix (Fin N) (Fin N) K) i j‖ ≤ 1 := by rw [Matrix.one_apply]; split_ifs <;> simp

theorem mem_of_near (h : ∀ i j, ‖(x.val - 1) i j‖ < 1) : x ∈ iwahoriSubgroup₈ K N := by
  rw [iwahori_eq_local_iwahori, Loc.IwahoriGroup₂.mem_iw' (ι := Fin N) (F := K) tame]
  have : x.val - 1 ∈ Loc.IwahoriGroup₂.order K id := ⟨fun i j => (h i j).le, fun i j _ => h i j⟩
  exact ⟨sub_add_cancel x.val 1 ▸ add_mem this (one_mem _), fun i => Loc.IwahoriGroup₂.mem_tame_of_norm_sub_lt_one (F := K) tame ⟨1, one_mem _, Matrix.one_apply_eq i⟩ (h i i)⟩

theorem stepDiagonal_val : (dg N j z).val = Matrix.diagonal fun i => if i.1 < j then 1 else (z : K) :=
  congrArg Matrix.diagonal (funext fun _ => apply_ite Units.val _ _ _)

theorem stepDiagonal_isDiag : (dg N j z).val.IsDiag := stepDiagonal_val (z := z) ▸ Matrix.isDiag_diagonal _

theorem antitone_norm_dg_diag (hz : ‖(z : K)‖ ≤ 1) : Antitone fun i => ‖dg N j z i i‖ := fun a b (h : a.1 ≤ b.1) => by
  simp only [stepDiagonal_val, Matrix.diagonal_apply_eq]
  split_ifs
  exacts [le_rfl, by omega, by rwa [norm_one], le_rfl]

variable (K N) in
def borel₂ : Subgroup (GL (Fin N) K) where
  carrier := {g | g.val.BlockTriangular id}
  one_mem' := Matrix.blockTriangular_one
  mul_mem' a b := Matrix.BlockTriangular.mul a b
  inv_mem' {g} a := by have := g.invertible; simpa using Matrix.blockTriangular_inv_of_blockTriangular a

theorem conj_mem {d : Fin N → K} (d0 : ∀ i, d i ≠ 0) {u v : GL (Fin N) K} (hu : u ∈ iwahoriSubgroup₈ K N) (e : ∀ i j, v i j = d i * u i j / d j)
    (h : ∀ i j, u i j ≠ 0 → ‖d i‖ ≤ ‖d j‖) : v ∈ iwahoriSubgroup₈ K N := by
  rw [iwahori_eq_local_iwahori, Loc.IwahoriGroup₂.mem_iw' (ι := Fin N) (F := K) tame] at hu ⊢
  have this (i j) : ‖v i j‖ ≤ ‖u i j‖ := by
    by_cases h0 : u i j = 0
    · rw [e, h0, mul_zero, zero_div]
    rw [e, norm_div, norm_mul, div_le_iff₀' (norm_pos_iff.2 (d0 j))]
    exact mul_le_mul_of_nonneg_right (h i j h0) (norm_nonneg _)
  refine ⟨⟨fun i j => (this i j).trans (hu.1.1 i j), fun i j h => (this i j).trans_lt (hu.1.2 i j h)⟩, fun i => ?_⟩
  rw [e, mul_div_cancel_left₀ _ (d0 i)]; exact hu.2 i

theorem good (hx : x.val.IsDiag) (ax : Antitone fun i => ‖x i i‖) : Good (iwahoriSubgroup₈ K N) (borel₂ N K) x := by
  obtain ⟨d, e⟩ : ∃ d, x.val = Matrix.diagonal d := ⟨_, hx.diagonal_diag.symm⟩
  simp only [e, Matrix.diagonal_apply_eq] at ax
  have d0 (i) : d i ≠ 0 := (Pi.isUnit_iff.1 (Matrix.isUnit_diagonal.1 (e ▸ x.isUnit)) i).ne_zero
  have e' : x⁻¹.val = Matrix.diagonal fun i => (d i)⁻¹ := Units.inv_eq_of_mul_eq_one_right (by simp [e, d0])
  refine ⟨fun i j h => hx h.ne', fun u hu b => ?_, fun k hk => ?_⟩
  · refine conj_mem (fun i => inv_ne_zero (d0 i)) hu (fun i j => ?_) fun i j h => ?_
    · simp only [Units.val_mul, e, e', Matrix.mul_diagonal, Matrix.diagonal_mul, div_inv_eq_mul]
    · rw [norm_inv, norm_inv]; exact inv_anti₀ (norm_pos_iff.2 (d0 j)) (ax (not_lt.1 fun c => h (b c)))
  · obtain ⟨b, hb, n, hn, low, rfl⟩ := Loc.IwahoriGroup₂.exists_lower_mul_unip' (ι := Fin N) (F := K) tame (to_loc hk)
    rw [← iwahori_eq_local_iwahori] at hb
    refine ⟨⟨n, (mul_mem_cancel_left hb).1 hk⟩, hn.1, conj_mem d0 hb (fun i j => ?_) fun i j h => ax (not_lt.1 fun c => h (low i j c))⟩
    rw [show x * (b * n) * (x * n)⁻¹ = x * b * x⁻¹ by group]
    simp only [Units.val_mul, e, e', Matrix.mul_diagonal, Matrix.diagonal_mul, div_eq_mul_inv]

variable {M : Type} [AddCommGroup M] {Δ : Submonoid (GL (Fin N) K)} {A : GL (Fin N) K → M → M} {m : M}

variable (A m) in
def ev : (GL (Fin N) K ⧸ iwahoriSubgroup₈ K N →₀ ℤ) →ₗ[ℤ] M := Finsupp.linearCombination ℤ fun c => A c.out⁻¹ m

theorem op_eq (a : IwahoriModuleEnd K N) : a.op A m = ev A m (a (.single ((1 : GL (Fin N) K) : _ ⧸ iwahoriSubgroup₈ K N) 1)) := rfl

variable (hA : IsAct Δ A) (hm : ∀ k ∈ iwahoriSubgroup₈ K N, A k m = m)
include hA hm

theorem ev_single (hx : x⁻¹ ∈ Δ) : ev A m (.single (x : _ ⧸ iwahoriSubgroup₈ K N) 1) = A x⁻¹ m := by
  obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul (iwahoriSubgroup₈ K N) x
  rw [ev, Finsupp.linearCombination_single, one_smul, e, mul_inv_rev, hA.mul _ (hA.le ((iwahoriSubgroup₈ K N).inv_mem k.2)) _ hx, hm _ (inv_mem k.2)]

theorem ev_smul (hx : x⁻¹ ∈ Δ) {f : GL (Fin N) K ⧸ iwahoriSubgroup₈ K N →₀ ℤ} (hf : ∀ y : GL (Fin N) K, f y ≠ 0 → y⁻¹ ∈ Δ) :
    ev A m (f.mapDomain (x • ·)) = A x⁻¹ (ev A m f) := by
  rw [Finsupp.mapDomain, map_finsuppSum]
  refine .trans (Finsupp.sum_congr fun c hc => ?_) (map_finsuppSum (AddMonoidHom.mk' _ (hA.add x⁻¹)) f fun c n => n • A c.out⁻¹ m).symm
  have h := hf c.out (by simpa using hc)
  rw [← Finsupp.smul_single_one, map_zsmul, map_zsmul, ← MulAction.Quotient.mk_smul_out, smul_eq_mul,
    ev_single hA hm (by rw [mul_inv_rev]; exact mul_mem h hx), mul_inv_rev, hA.mul _ h _ hx]
  rfl
end ArtinAllFields.EF.An.IwAux
