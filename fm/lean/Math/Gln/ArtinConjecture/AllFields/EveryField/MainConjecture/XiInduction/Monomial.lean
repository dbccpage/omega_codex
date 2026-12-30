import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Selmer.Multiplicativity
import Gln.ArtinConjecture.SolubleLayers.Algebra.Determinants.NewtonIdentities
noncomputable section
namespace ArtinAllFields.EF.MC.XiInduction
open ArtinSoluble Matrix
open scoped Kronecker
variable {G R R' ι τ m I : Type} [Group G] [CommRing R] [CommRing R'] [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
  [Fintype m] [DecidableEq m] [Fintype I] {κ : I → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]

def kron (ρ : MatRep G ι R) (W : MatRep G τ R) : MatRep G (ι × τ) R := ⟨⟨fun g => ρ g ⊗ₖ W g, by simp⟩, by simp [mul_kronecker_mul]⟩
theorem kron_apply (ρ : MatRep G ι R) (W : MatRep G τ R) (g i j) : kron ρ W g i j = ρ g i.1 j.1 * W g i.2 j.2 := rfl
theorem kron_map (ρ : MatRep G ι R) (W : MatRep G τ R) (f : R →+* R') : (kron ρ W).map f = kron (ρ.map f) (W.map f) := by ext; simp [kron_apply]

abbrev ev {E : Type} [Ring E] [Algebra R E] (W : G →* E) : MonoidAlgebra R G →ₐ[R] E := MonoidAlgebra.lift R E G W

section
variable (M : Matrix m m (MonoidAlgebra R G))
def dt (W : MatRep G τ R) : R := (comp m m τ τ R (M.map (ev W))).det

theorem map_groupRingDet (f : R →+* R') (W : MatRep G τ R) : f (dt M W) = dt (M.map (MonoidAlgebra.mapRingHom G f)) (W.map f) := by
  rw [dt, dt, f.map_det]; congr 1; ext i j
  simp only [RingHom.mapMatrix_apply, map_apply, comp_apply]
  induction M i.1 j.1 using MonoidAlgebra.induction_linear <;> simp [*]

theorem dt_eq_of_charpolyRev_eq {W W' : MatRep G τ R} (h : ∀ g, (W g).charpolyRev = (W' g).charpolyRev) : dt M W = dt M W' := by
  refine (Amitsur.compare (ev (R := R) W).toRingHom (ev (R := R) W').toRingHom fun y => ?_).2 M
  induction y using MonoidAlgebra.induction_linear with
  | zero => exact zero_mem _
  | add a b ha hb => exact add_mem ha hb
  | single g n => exact AddSubmonoid.subset_closure (by simp [Amitsur.charpolyRev_smul, h])

theorem dt_dsum_eq_prod [DecidableEq I] (W : ∀ i, MatRep G (κ i) R) : dt M (Selmer.directSum₂ W) = ∏ i, dt M (W i) := by
  let e : (Σ i, m × κ i) ≃ m × Σ i, κ i := ⟨fun x => (x.2.1, ⟨x.1, x.2.2⟩), fun x => ⟨x.2.1, x.1, x.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  have k (y : MonoidAlgebra R G) : ev (Selmer.directSum₂ W) y = blockDiagonal' fun i => ev (W i) y := by
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp only [map_zero]; exact blockDiagonal'_zero.symm
    | add a b ha hb => simp only [map_add, ha, hb]; exact (blockDiagonal'_add ..).symm
    | single g n => simp only [MonoidAlgebra.lift_single]; exact (blockDiagonal'_smul ..).symm
  unfold dt
  rw [← Selmer.det_blockDiagonal', ← det_submatrix_equiv_self e]
  congr 1; ext ⟨i, a⟩ ⟨j, b⟩
  obtain rfl | h := eq_or_ne i j
  · simp [e, k]
  · simp [e, k, blockDiagonal'_apply, h]

theorem groupRingDet_one : dt M (1 : MatRep G τ R) = (M.map (ev (1 : G →* R))).det ^ Fintype.card τ := by
  rw [← Finset.card_univ, ← Finset.prod_const, ← det_blockDiagonal, dt]; congr 1; ext i j
  simp only [map_apply, comp_apply, blockDiagonal_apply]
  induction M i.1 j.1 using MonoidAlgebra.induction_linear <;> simp [one_apply, ite_add_ite, *]

theorem prod_groupRingDet_eq_of_trace_eq (c : ℂ →+* R) {W W' : ∀ i, MatRep G (κ i) ℂ} (h : ∀ g, ∑ i, (W i g).trace = ∑ i, (W' i g).trace) :
    ∏ i, dt M ((W i).map c) = ∏ i, dt M ((W' i).map c) := by
  classical
  rw [← dt_dsum_eq_prod, ← dt_dsum_eq_prod]
  refine dt_eq_of_charpolyRev_eq M fun g => ?_
  simp only [Selmer.directSum_apply_eq_blockDiagonal, MatRep.map_apply, ← blockDiagonal'_map _ _ c.map_zero, Amitsur.charpolyRev_map]
  exact congrArg _ (Newton.charpolyRev_eq fun k => by
    rw [← blockDiagonal'_pow, ← blockDiagonal'_pow, trace_blockDiagonal', trace_blockDiagonal']; simpa using h (g ^ k))

theorem det_augmentation_mem_of_groupRingDet_mem {p : ℕ} [Fact p.Prime] {P : Ideal R} [hP : P.IsPrime] (hp : (p : R) ∈ P) {W : MatRep G τ R} (pow : ∀ g, ∃ e, W g ^ p ^ e = 1)
    (h : dt M W ∈ P) : (M.map (ev (1 : G →* R))).det ∈ P := by
  refine hP.mem_of_pow_mem (Fintype.card τ) ?_
  rw [← Ideal.Quotient.eq_zero_iff_mem] at h hp ⊢
  rw [← groupRingDet_one, ← h, map_groupRingDet, map_groupRingDet]
  have : CharP (R ⧸ P) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hp
  refine dt_eq_of_charpolyRev_eq _ fun g => ?_
  obtain ⟨e, k⟩ := pow g
  cases isEmpty_or_nonempty τ
  · exact congrArg _ (Subsingleton.elim _ _)
  have key (A : Matrix τ τ R) (k : A ^ p ^ e = 1) : (A.map (Ideal.Quotient.mk P)).charpolyRev ^ p ^ e =
      (1 - (.X : Polynomial (R ⧸ P)) ^ p ^ e • 1 : Matrix τ τ (Polynomial (R ⧸ P))).det := by
    rw [charpolyRev, ← det_pow, sub_pow_char_pow_of_commute _ _ (.one_left _), smul_pow, ← Matrix.map_pow, ← Matrix.map_pow, k]; simp
  exact iterateFrobenius_inj _ p e ((key 1 (one_pow _)).trans (key _ k).symm)
end

abbrev RelativeCosets (K L : Subgroup G) : Type := K ⧸ L.subgroupOf K
variable {K L : Subgroup G} (χ : L →* Rˣ) (g : K) (a b : RelativeCosets K L)

def org : RelativeCosets K L := (1 : K)
theorem eq_smul : a = g • b ↔ (a.out⁻¹ * g * b.out).1 ∈ L := by
  rw [← Subgroup.mem_subgroupOf, mul_assoc, ← QuotientGroup.eq, ← smul_eq_mul, MulAction.Quotient.mk_smul_out, QuotientGroup.out_eq']
def cc : L := ⟨_, (eq_smul g _ a).1 rfl⟩
theorem cc_mul (k : K) : cc (g * k) a = cc g (k • a) * cc k a := Subtype.ext (by simp [cc, mul_assoc, mul_smul])
theorem cc_one : cc 1 a = 1 := Subtype.ext (by simp [cc])
theorem out_org_mem : (org : RelativeCosets K L).out.1 ∈ L := by simpa [Subgroup.mem_subgroupOf] using QuotientGroup.eq.1 (org : RelativeCosets K L).out_eq'
theorem inclusion_smul_org_eq_org (le : L ≤ K) (l : L) : Subgroup.inclusion le l • (org : RelativeCosets K L) = org := QuotientGroup.eq.2 (by simp [Subgroup.mem_subgroupOf])
theorem apply_cc_inclusion_org (le : L ≤ K) (l : L) : χ (cc (Subgroup.inclusion le l) org) = χ l := by
  rw [show cc (Subgroup.inclusion le l) org = ⟨_, out_org_mem (K := K)⟩⁻¹ * l * ⟨_, out_org_mem (K := K)⟩ from Subtype.ext (by simp [cc, inclusion_smul_org_eq_org])]; simp

variable [Fintype (RelativeCosets K L)] [DecidableEq (RelativeCosets K L)]

variable (K) in
def mon : MatRep K (RelativeCosets K L) R where
  toFun g := of fun a b => if a = g • b then χ (cc g b) else 0
  map_one' := by ext; simp [cc_one, one_apply]
  map_mul' g k := by ext; simp [cc_mul, mul_apply, mul_smul]

theorem mon_apply : mon K χ g a b = if a = g • b then (χ (cc g b) : R) else 0 := rfl

open Classical in
theorem mon_eq : mon K χ g a b = if h : (a.out⁻¹ * g * b.out).1 ∈ L then (χ ⟨_, h⟩ : R) else 0 :=
  dite_congr (propext (eq_smul g a b)) (fun h => by obtain rfl := (eq_smul ..).2 h; rfl) fun _ => rfl

theorem mon_map (f : R →+* R') {η : L →* R'ˣ} (h : ∀ l, f (χ l) = η l) : (mon K χ).map f = mon K η := by ext; simp [mon_apply, apply_ite f, h]

theorem mon_one (h : ∀ k : K, ∃ m : (k⁻¹ * g * k).1 ∈ L, χ ⟨_, m⟩ = 1) : mon K χ g = 1 := by
  ext a b
  obtain ⟨m, e⟩ := h b.out
  simp only [mon_apply, cc, ← (eq_smul ..).2 m, e, one_apply, Units.val_one]

end ArtinAllFields.EF.MC.XiInduction
