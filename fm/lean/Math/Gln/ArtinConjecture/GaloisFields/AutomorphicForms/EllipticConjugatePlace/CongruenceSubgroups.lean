import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpanOfForm.Main
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
noncomputable section
namespace ArtinGaloisProofs.EllipticFormTranslates
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {w : RamanujanSelberg.Pl K}

theorem norm_unif {ϖ : (w.adicCompletion K)ˣ} (h : RamanujanSelberg.Unif w ϖ) : ‖ϖ.val‖ = (SymplecticTransfer.qv w)⁻¹ := by
  rw [SymplecticTransfer.norm_of_val w h, zpow_neg_one]

theorem res_zero {x : w.adicCompletionIntegers K} (h : ‖(x : w.adicCompletion K)‖ < 1) :
    IsLocalRing.residue _ x = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, hu⟩
  have h1' : ‖((u : w.adicCompletionIntegers K) : w.adicCompletion K)‖ *
      ‖(((u⁻¹ : (w.adicCompletionIntegers K)ˣ) : w.adicCompletionIntegers K) : w.adicCompletion K)‖ = 1 := by
    rw [← norm_mul, ← MulMemClass.coe_mul, Units.mul_inv, OneMemClass.coe_one, norm_one]
  have h2 := (SymplecticTransfer.mem_int_iff _).1 ((u⁻¹ : (w.adicCompletionIntegers K)ˣ) : w.adicCompletionIntegers K).2
  rw [hu] at h1'
  have h3 : 0 ≤ ‖(x : w.adicCompletion K)‖ := norm_nonneg _
  nlinarith

def IsCongruenceElement (ϖ : (w.adicCompletion K)ˣ) (m : ℕ) (g : GL (Fin n) (w.adicCompletion K))
    (X : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers K)) : Prop :=
  g.val = 1 + ϖ.val ^ m • X.map (fun y => (y : w.adicCompletion K))

theorem mem_principalCongruenceSubgroupGL_iff₂ {ϖ : (w.adicCompletion K)ˣ} (hϖ : RamanujanSelberg.Unif w ϖ) {m : ℕ} (hm : 0 < m) (g : GL (Fin n) (w.adicCompletion K)) :
    g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin n) m ↔ ∃ X, IsCongruenceElement ϖ m g X := by
  have hn : ‖ϖ.val ^ m‖ = (SymplecticTransfer.qv w)⁻¹ ^ m := by rw [norm_pow, norm_unif hϖ]
  have h0 : (ϖ.val ^ m) ≠ 0 := pow_ne_zero _ ϖ.ne_zero
  have hq : 0 < (SymplecticTransfer.qv w)⁻¹ ^ m := pow_pos (inv_pos.2 (SymplecticTransfer.residueCard_pos₃ w)) m
  rw [SymplecticTransfer.mem_principalCongruenceSubgroupGL_pos hm]
  constructor
  · intro hc
    refine ⟨fun i j => ⟨(ϖ.val ^ m)⁻¹ * (g.val - 1) i j, (SymplecticTransfer.mem_int_iff _).2 ?_⟩, ?_⟩
    · rw [norm_mul, norm_inv, hn, inv_mul_le_iff₀ hq, mul_one]
      exact hc i j
    · unfold IsCongruenceElement
      refine Matrix.ext fun i j => ?_
      show g.val i j = (1 : Matrix (Fin n) (Fin n) (w.adicCompletion K)) i j + ϖ.val ^ m * ((ϖ.val ^ m)⁻¹ * (g.val - 1) i j)
      rw [mul_inv_cancel_left₀ h0, Matrix.sub_apply]; ring
  · rintro ⟨X, hX⟩ i j
    rw [hX, add_sub_cancel_left, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, norm_mul, hn]
    exact mul_le_of_le_one_right hq.le ((SymplecticTransfer.mem_int_iff _).1 (X i j).2)

theorem isCongruenceElement_unique {ϖ : (w.adicCompletion K)ˣ} {m : ℕ} {g : GL (Fin n) (w.adicCompletion K)}
    {X Y : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers K)} (hX : IsCongruenceElement ϖ m g X) (hY : IsCongruenceElement ϖ m g Y) : X = Y := by
  have h0 : (ϖ.val ^ m) ≠ 0 := pow_ne_zero _ ϖ.ne_zero
  refine Matrix.ext fun i j => ?_
  have := congrFun (congrFun (hX.symm.trans hY) i) j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, add_right_inj] at this
  exact Subtype.ext (mul_left_cancel₀ h0 this)

open Classical in
def chi (ϖ : (w.adicCompletion K)ˣ) (m : ℕ) (ψ₀ : AddChar (IsLocalRing.ResidueField (w.adicCompletionIntegers K)) ℂ)
    (β : Matrix (Fin n) (Fin n) (IsLocalRing.ResidueField (w.adicCompletionIntegers K)))
    (g : GL (Fin n) (w.adicCompletion K)) : ℂ :=
  if h : ∃ X, IsCongruenceElement ϖ m g X then ψ₀ (Matrix.trace (β * h.choose.map (IsLocalRing.residue _))) else 0

theorem chi_eq {ϖ : (w.adicCompletion K)ˣ} {m : ℕ}
    {ψ₀ : AddChar (IsLocalRing.ResidueField (w.adicCompletionIntegers K)) ℂ}
    {β : Matrix (Fin n) (Fin n) (IsLocalRing.ResidueField (w.adicCompletionIntegers K))}
    {g : GL (Fin n) (w.adicCompletion K)} {X : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers K)} (h : IsCongruenceElement ϖ m g X) :
    chi ϖ m ψ₀ β g = ψ₀ (Matrix.trace (β * X.map (IsLocalRing.residue _))) := by
  have hex : ∃ X, IsCongruenceElement ϖ m g X := ⟨X, h⟩
  rw [chi, dif_pos hex, isCongruenceElement_unique hex.choose_spec h]

theorem unif_int {ϖ : (w.adicCompletion K)ˣ} (hϖ : RamanujanSelberg.Unif w ϖ) : ϖ.val ∈ w.adicCompletionIntegers K :=
  (SymplecticTransfer.mem_int_iff _).2 (by rw [norm_unif hϖ]; exact inv_le_one_of_one_le₀ (SymplecticTransfer.one_lt_residueCard₇ w).le)

theorem unif_res {ϖ : (w.adicCompletion K)ˣ} (hϖ : RamanujanSelberg.Unif w ϖ) :
    IsLocalRing.residue _ (⟨ϖ.val, unif_int hϖ⟩ : w.adicCompletionIntegers K) = 0 :=
  res_zero (by show ‖ϖ.val‖ < 1; rw [norm_unif hϖ]; exact inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ w))

theorem stab_open {ϖ : (w.adicCompletion K)ˣ} (hϖ : RamanujanSelberg.Unif w ϖ) {e : ℕ} (he : 2 ≤ e)
    {ψ₀ : AddChar (IsLocalRing.ResidueField (w.adicCompletionIntegers K)) ℂ}
    {β : Matrix (Fin n) (Fin n) (IsLocalRing.ResidueField (w.adicCompletionIntegers K))} {φ : RamanujanSelberg.G K n → ℂ}
    (h : ∀ (X : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers K)) (g : GL (Fin n) (w.adicCompletion K)),
      IsCongruenceElement ϖ (e - 1) g X → ∀ x, φ (x * RamanujanSelberg.finitePlaceEmbedding w g) = ψ₀ (Matrix.trace (β * X.map (IsLocalRing.residue _))) * φ x) :
    IsOpen (ArtinGaloisProofs.B3span.stab w φ : Set (GL (Fin n) (w.adicCompletion K))) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1)
    (Filter.mem_of_superset ((SymplecticTransfer.principalCongruenceSubgroupGL_open e).mem_nhds (one_mem _)) ?_)
  intro g hg
  obtain ⟨X, hX⟩ := (mem_principalCongruenceSubgroupGL_iff₂ hϖ (by omega) g).1 hg
  set p : w.adicCompletionIntegers K := ⟨ϖ.val, unif_int hϖ⟩ with hp_def
  have hK : IsCongruenceElement ϖ (e - 1) g (p • X) := by
    unfold IsCongruenceElement at hX ⊢
    rw [hX]
    have he' : e = e - 1 + 1 := by omega
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    rw [he', pow_succ, Nat.add_sub_cancel]
    push_cast [hp_def]
    ring
  intro x
  show φ (x * RamanujanSelberg.finitePlaceEmbedding w g) = φ x
  rw [h _ g hK x]
  have hp0 : IsLocalRing.residue (w.adicCompletionIntegers K) p = 0 := unif_res hϖ
  have h0 : (p • X).map (IsLocalRing.residue (w.adicCompletionIntegers K)) = 0 := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, hp0, zero_mul, Matrix.zero_apply]
  rw [h0, Matrix.mul_zero, Matrix.trace_zero, AddChar.map_zero_eq_one, one_mul]

end ArtinGaloisProofs.EllipticFormTranslates
