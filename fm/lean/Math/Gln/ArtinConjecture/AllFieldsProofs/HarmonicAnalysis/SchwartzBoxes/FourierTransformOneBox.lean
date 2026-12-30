import Gln.ArtinConjecture.AllFieldsProofs.Adeles.SubfieldCoordinates.FourierVariablePoint
import Gln.ArtinConjecture.AllFieldsProofs.Adeles.SubfieldCoordinates.TracePairing
import Gln.ArtinConjecture.AllFieldsProofs.Adeles.SubfieldCoordinates.LinearHomeomorphism
import Gln.ArtinConjecture.AllFieldsProofs.Adeles.SubfieldCoordinates.BaseChangeMap
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.KatzMeasure.HaarModulus
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000

noncomputable section

open Matrix NumberField IsDedekindDomain
open ArtinSoluble.X.Katz ArtinSoluble.X.Katz.MatrixCoordinates₂ ArtinSoluble.X.Katz.AdelicMatrixHaarIntegral
open ArtinSoluble.Z.K (idem psi box schwartz coset)
open ArtinSoluble.Z.K.Ad (boxGrp mem_box ev_idem ev_ext idem_idem glue_mem box_congr sub_mem_box)
open scoped Classical

namespace ArtinAllFieldsLemmas.FourierTransformBoxes

variable {k K n : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [Fintype n] [DecidableEq n]
  {N : ℕ} (B : Bases k K n N) (P : Set (RamanujanSelberg.Pl k))

def G : SquareMatrix₂ N (ArtinGalois.Z.FiniteAdeles₈ K) →+ (n → ArtinGalois.Z.FiniteAdeles₈ k) :=
  (AddEquiv.ofBijective (lin B.d) (ArtinAllFieldsProofs.Z.X.headLin_holds k K n N B.d).2.2.bijective).symm.toAddMonoidHom

theorem lin_G (u : SquareMatrix₂ N (ArtinGalois.Z.FiniteAdeles₈ K)) : lin B.d (G B u) = u :=
  (AddEquiv.ofBijective (lin B.d) (ArtinAllFieldsProofs.Z.X.headLin_holds k K n N B.d).2.2.bijective).apply_symm_apply u

theorem G_lin (v : n → ArtinGalois.Z.FiniteAdeles₈ k) : G B (lin B.d v) = v :=
  (AddEquiv.ofBijective (lin B.d) (ArtinAllFieldsProofs.Z.X.headLin_holds k K n N B.d).2.2.bijective).symm_apply_apply v

theorem continuous_G : Continuous (G B) := by
  have h := (ArtinAllFieldsProofs.Z.X.headLin_holds k K n N B.d).2.2
  have e : ⇑(G B) = ⇑h.homeomorph.symm := funext fun u => h.bijective.1 <| by
    rw [lin_G]; exact (h.homeomorph.apply_symm_apply u).symm
  rw [e]; exact h.homeomorph.symm.continuous

theorem lin_idem (b : Module.Basis n k (SquareMatrix₂ N K)) (Q : Set (RamanujanSelberg.Pl k)) (v : n → ArtinGalois.Z.FiniteAdeles₈ k) :
    lin b (idem Q • v) = idem (above K Q) • lin b v := by
  rw [(ArtinAllFieldsProofs.Z.X.headLin_holds k K n N b).1, (ArtinAllFieldsProofs.Z.X.headUp_holds k K).2.2.2]

theorem smul_smul_self {F : Type} [Field F] [NumberField F] {M : Type} [AddCommMonoid M] [Module (ArtinGalois.Z.FiniteAdeles₈ F) M]
    (Q : Set (RamanujanSelberg.Pl F)) (v : M) : idem Q • idem Q • v = idem Q • v := by
  rw [smul_smul, ArtinAllFieldsLemmas.FourierVariablePoint.idem_mul_self]

theorem compl_smul {F : Type} [Field F] [NumberField F] {M : Type} [AddCommMonoid M] [Module (ArtinGalois.Z.FiniteAdeles₈ F) M]
    (Q : Set (RamanujanSelberg.Pl F)) (v : M) : idem Qᶜ • idem Q • v = 0 := by
  rw [smul_smul, mul_comm, ArtinAllFieldsLemmas.FourierVariablePoint.idem_mul_compl, zero_smul]

theorem smul_compl {F : Type} [Field F] [NumberField F] {M : Type} [AddCommMonoid M] [Module (ArtinGalois.Z.FiniteAdeles₈ F) M]
    (Q : Set (RamanujanSelberg.Pl F)) (v : M) : idem Q • idem Qᶜ • v = 0 := by
  rw [smul_smul, ArtinAllFieldsLemmas.FourierVariablePoint.idem_mul_compl, zero_smul]

theorem split_smul {F : Type} [Field F] [NumberField F] {M : Type} [AddCommMonoid M] [Module (ArtinGalois.Z.FiniteAdeles₈ F) M]
    (Q : Set (RamanujanSelberg.Pl F)) (v : M) : idem Q • v + idem Qᶜ • v = v := by
  rw [← add_smul, ArtinAllFieldsLemmas.FourierVariablePoint.idem_add_compl, one_smul]

def off : SquareMatrix₂ N (ArtinGalois.Z.FiniteAdeles₈ K) →+ SquareMatrix₂ N (ArtinGalois.Z.FiniteAdeles₈ K) :=
  .mk' (fun u => idem (above K P)ᶜ • u) fun u v => smul_add _ u v

theorem continuous_off : Continuous (off P : SquareMatrix₂ N (ArtinGalois.Z.FiniteAdeles₈ K) →+ SquareMatrix₂ N (ArtinGalois.Z.FiniteAdeles₈ K)) :=
  show Continuous fun u : SquareMatrix₂ N (ArtinGalois.Z.FiniteAdeles₈ K) => idem (above K P)ᶜ • u from continuous_const_smul _

theorem mem_integralOutside_above_iff {u : SquareMatrix₂ N (ArtinGalois.Z.FiniteAdeles₈ K)} : u ∈ integralMatricesOff (above K P) ↔ off P u ∈ lat K N := by
  rw [← SetLike.mem_coe, coe_lat]
  refine ⟨fun h w _ i j => ?_, fun h w hw i j => ?_⟩
  · show ‖ArtinSoluble.Z.K.Ad.ev w (idem (above K P)ᶜ * u i j)‖ ≤ 1
    rw [map_mul, ev_idem]
    by_cases hw : w ∈ above K P
    · simp [hw]
    · rw [Set.mem_compl_iff, if_pos hw, one_mul]; exact h w hw i j
  · have := h w id i j
    change ‖ArtinSoluble.Z.K.Ad.ev w (idem (above K P)ᶜ * u i j)‖ ≤ 1 at this
    rw [map_mul, ev_idem] at this
    simp only [Set.mem_compl_iff, hw, not_false_eq_true, if_true, one_mul] at this
    exact this

def H (m : ℕ) : AddSubgroup (SquareMatrix₂ N (ArtinGalois.Z.FiniteAdeles₈ K)) :=
  (boxGrp n P (m : k)).comap (G B) ⊓ (lat K N).comap (off P)

theorem isOpen_H {m : ℕ} (hm : m ≠ 0) : IsOpen (H B P m : Set (SquareMatrix₂ N (ArtinGalois.Z.FiniteAdeles₈ K))) :=
  ((ArtinSoluble.Z.K.Ad.isClopen_box P 0 (Nat.cast_ne_zero.2 hm)).2.preimage (continuous_G B)).inter
    (lat_open.preimage (continuous_off P))

theorem isClopen_H {m : ℕ} (hm : m ≠ 0) : IsClopen (H B P m : Set (SquareMatrix₂ N (ArtinGalois.Z.FiniteAdeles₈ K))) :=
  ⟨(H B P m).isClosed_of_isOpen (isOpen_H B P hm), isOpen_H B P hm⟩

theorem idem_smul_mem_box_univ_zero {v : n → ArtinGalois.Z.FiniteAdeles₈ k} {m : k} (h : v ∈ box P 0 m) : idem P • v ∈ box Set.univ (0 : n → ArtinGalois.Z.FiniteAdeles₈ k) m := by
  have := (glue_mem (P := P) (x := (0 : n → ArtinGalois.Z.FiniteAdeles₈ k)) (y := v) (l := 0) (m := m)).2 ⟨h, ArtinSoluble.Z.K.Ad.mem_box_self 0 _⟩
  simpa using this

theorem isCompact_H {m : ℕ} (hm : m ≠ 0) : IsCompact (H B P m : Set (SquareMatrix₂ N (ArtinGalois.Z.FiniteAdeles₈ K))) := by
  have c := (((ArtinSoluble.Z.K.Ad.isCompact_box (0 : n → ArtinGalois.Z.FiniteAdeles₈ k) (m : k)).image
    (ArtinAllFieldsProofs.Z.X.headLin_holds k K n N B.d).2.2.continuous).add (lat_cpt (K := K) (N := N)))
  refine c.of_isClosed_subset (isClopen_H B P hm).1 fun u hu => ?_
  refine ⟨_, ⟨idem P • G B u, idem_smul_mem_box_univ_zero P hu.1, rfl⟩, off P u, hu.2, ?_⟩
  show lin B.d (idem P • G B u) + idem (above K P)ᶜ • u = u
  rw [lin_idem, lin_G, split_smul]

theorem mem_sub {v x : n → ArtinGalois.Z.FiniteAdeles₈ k} {m : k} : v - idem P • x ∈ box P 0 m ↔ v ∈ box P x m := by
  simp only [mem_box]
  refine forall_congr' fun i => forall₂_congr fun w hw => ?_
  simp [ArtinSoluble.Z.K.Ad.val_eq, ev_idem, hw]

theorem lin_mem_H {v : n → ArtinGalois.Z.FiniteAdeles₈ k} {m : ℕ} (h : v ∈ box P 0 (m : k)) : lin B.d (idem P • v) ∈ H B P m := by
  refine ⟨?_, ?_⟩
  · show G B (lin B.d (idem P • v)) ∈ box P 0 (m : k)
    rw [G_lin]
    exact (box_congr (P := P) fun i w hw => by simp [ev_idem, hw]).2 h
  · show idem (above K P)ᶜ • lin B.d (idem P • v) ∈ lat K N
    rw [lin_idem, compl_smul]
    exact zero_mem _

theorem J_index {L V : AddSubgroup (SquareMatrix₂ N (ArtinGalois.Z.FiniteAdeles₈ K))} (o : IsOpen (L : Set (SquareMatrix₂ N (ArtinGalois.Z.FiniteAdeles₈ K)))) (le : L ≤ lat K N)
    (ov : IsOpen (V : Set (SquareMatrix₂ N (ArtinGalois.Z.FiniteAdeles₈ K)))) (cv : IsCompact (V : Set (SquareMatrix₂ N (ArtinGalois.Z.FiniteAdeles₈ K)))) (lv : L ≤ V) :
    J (Set.indicator (V : Set (SquareMatrix₂ N (ArtinGalois.Z.FiniteAdeles₈ K))) 1) = L.relIndex V * J (Set.indicator (L : Set (SquareMatrix₂ N (ArtinGalois.Z.FiniteAdeles₈ K))) 1) := by
  have s : IsSchwartzBruhat₂ (Set.indicator (V : Set (SquareMatrix₂ N (ArtinGalois.Z.FiniteAdeles₈ K))) (1 : SquareMatrix₂ N (ArtinGalois.Z.FiniteAdeles₈ K) → ℂ)) :=
    ⟨(LocallyConstant.charFn ℂ ⟨V.isClosed_of_isOpen ov, ov⟩).2, .intro cv fun _ e => Set.indicator_of_notMem e _⟩
  rw [isInt_J.riemann s o le fun x y m => by simp [Set.indicator_apply, add_mem_cancel_right (lv m)]]
  let Q := V.map (QuotientAddGroup.mk' L)
  have e (q : _ ⧸ L) : Set.indicator (V : Set (SquareMatrix₂ N (ArtinGalois.Z.FiniteAdeles₈ K))) (1 : SquareMatrix₂ N (ArtinGalois.Z.FiniteAdeles₈ K) → ℂ) q.out = Set.indicator Q (fun _ => 1) q := by
    rw [← AddSubgroup.comap_map_eq_self (f := QuotientAddGroup.mk' L) (H := V) (by simpa using lv)]
    exact congrArg (Set.indicator (Q : Set _) fun _ => (1 : ℂ)) q.out_eq'
  have r : L.relIndex V = Nat.card Q := by rw [← AddSubgroup.relIndex_ker, QuotientAddGroup.ker_mk']
  have c (α : Type) : ∑ᶠ _ : α, (1 : ℂ) = Nat.card α := by
    cases fintypeOrInfinite α
    · simp [finsum_eq_sum_of_fintype]
    · rw [finsum_of_infinite_support (by simpa [Function.support] using Set.infinite_univ)]; simp
  rw [finsum_congr e, ← finsum_mem_def, ← finsum_set_coe_eq_finsum_mem, c, r]; rfl

theorem J_H {m : ℕ} (hm : m ≠ 0) :
    J (Set.indicator (H B P m : Set (SquareMatrix₂ N (ArtinGalois.Z.FiniteAdeles₈ K))) 1) =
      ((∏ᶠ w ∈ P, FinitePlace.mk w (m : k) : ℝ) : ℂ) ^ Fintype.card n *
        J (Set.indicator (H B P 1 : Set (SquareMatrix₂ N (ArtinGalois.Z.FiniteAdeles₈ K))) 1) := by
  have le1 : boxGrp n P (m : k) ≤ boxGrp n P ((1 : ℕ) : k) := fun v hv i w hw =>
    (hv i w hw).trans (by simpa using ArtinSoluble.Z.K.Ad.v_dvd (w := w) (one_dvd (m : 𝓞 k)))
  have sub : H B P m ≤ H B P 1 := fun u hu => ⟨le1 hu.1, hu.2⟩
  let L := lat K N ⊓ H B P m
  have o : IsOpen (L : Set (SquareMatrix₂ N (ArtinGalois.Z.FiniteAdeles₈ K))) := lat_open.inter (isOpen_H B P hm)
  have e1 := J_index o inf_le_left (isOpen_H B P one_ne_zero) (isCompact_H B P one_ne_zero) (inf_le_right.trans sub)
  have em := J_index o inf_le_left (isOpen_H B P hm) (isCompact_H B P hm) inf_le_right
  rw [← AddSubgroup.relIndex_mul_relIndex L (H B P m) (H B P 1) inf_le_right sub, Nat.cast_mul] at e1
  have eH : H B P m = (boxGrp n P (m : k)).comap (G B) ⊓ H B P 1 := by
    refine le_antisymm (fun u hu => ⟨hu.1, sub hu⟩) fun u hu => ⟨hu.1, hu.2.2⟩
  have r : (H B P m).relIndex (H B P 1) = (boxGrp n P (m : k)).relIndex (boxGrp n Set.univ 1) := by
    rw [eH, AddSubgroup.inf_relIndex_right, AddSubgroup.relIndex_comap, ← AddSubgroup.relIndex_sup_right,
      ← AddSubgroup.relIndex_sup_right (boxGrp n Set.univ (1 : k))]
    congr 1
    have off0 : ∀ v : n → ArtinGalois.Z.FiniteAdeles₈ k, idem Pᶜ • v ∈ boxGrp n P (m : k) := fun v =>
      show idem Pᶜ • v ∈ box P 0 (m : k) from mem_box.2 fun i w hw => by simp [ArtinSoluble.Z.K.Ad.val_eq, ev_idem, hw]
    refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right)
    · rintro _ ⟨u, hu, rfl⟩
      have hu' : G B u ∈ box P 0 (1 : k) := by
        have h1 : G B u ∈ box P 0 ((1 : ℕ) : k) := hu.1
        rwa [Nat.cast_one] at h1
      rw [← split_smul P (G B u)]
      exact add_mem (AddSubgroup.mem_sup_left (show idem P • G B u ∈ box Set.univ 0 (1 : k) from idem_smul_mem_box_univ_zero P hu'))
        (AddSubgroup.mem_sup_right (off0 _))
    · intro v hv
      rw [← split_smul P v]
      refine add_mem (AddSubgroup.mem_sup_left ⟨lin B.d (idem P • v), lin_mem_H B P ?_, G_lin B _⟩)
        (AddSubgroup.mem_sup_right (off0 _))
      rw [Nat.cast_one]; exact fun i w _ => hv i w trivial
  have v : ((∏ᶠ w ∈ P, FinitePlace.mk w (m : k) : ℝ) : ℂ) ^ Fintype.card n * ((H B P m).relIndex (H B P 1) : ℂ) = 1 := by
    rw [r]; exact_mod_cast ArtinSoluble.Z.K.Ad.relIndex_box (n := n) P hm
  rw [e1, em]
  linear_combination -(L.relIndex (H B P m) : ℂ) * J (Set.indicator (L : Set (SquareMatrix₂ N (ArtinGalois.Z.FiniteAdeles₈ K))) 1) * v

def chi (y : n → ArtinGalois.Z.FiniteAdeles₈ k) (u : SquareMatrix₂ N (ArtinGalois.Z.FiniteAdeles₈ K)) : ℂ := psi k (-(idem P * (G B u ⬝ᵥ y)))

theorem chi_add (y : n → ArtinGalois.Z.FiniteAdeles₈ k) (u v : SquareMatrix₂ N (ArtinGalois.Z.FiniteAdeles₈ K)) : chi B P y (u + v) = chi B P y u * chi B P y v := by
  rw [chi, map_add, add_dotProduct, mul_add, neg_add, AddChar.map_add_eq_mul]; rfl

theorem chi_lin (y v : n → ArtinGalois.Z.FiniteAdeles₈ k) :
    chi B P y (lin B.d (idem P • v)) = psi k (-(idem P * (v ⬝ᵥ y))) := by
  rw [chi, G_lin, smul_dotProduct, smul_eq_mul, idem_idem]

theorem psi_eq (y : n → ArtinGalois.Z.FiniteAdeles₈ k) (u : SquareMatrix₂ N (ArtinGalois.Z.FiniteAdeles₈ K)) :
    psi K (-(idem (above K P) * (u * lin B.b y).trace)) = chi B P y u := by
  rw [chi, AddChar.map_neg_eq_inv, AddChar.map_neg_eq_inv, ← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.smul_mul]
  conv_lhs => rw [← lin_G B u, ← lin_idem B.d P, ArtinAllFieldsProofs.Z.X.headPsiLin_holds k K n N B, smul_dotProduct, smul_eq_mul]

theorem schwartz_indicator_character (y : n → ArtinGalois.Z.FiniteAdeles₈ k) {m : ℕ} (hm : m ≠ 0) :
    IsSchwartzBruhat₂ ((H B P m : Set (SquareMatrix₂ N (ArtinGalois.Z.FiniteAdeles₈ K))).indicator (chi B P y)) := by
  have c := continuous_G B
  refine ⟨(LocallyConstant.indicator ⟨chi B P y, ArtinSoluble.Z.K.Ad.psi_spec.1.comp_continuous
    (f := fun u => -(idem P * (G B u ⬝ᵥ y))) (by fun_prop)⟩ (isClopen_H B P hm)).2,
    .intro (isCompact_H B P hm) fun _ h => Set.indicator_of_notMem h _⟩

theorem integral_indicator_char_eq {x y : n → ArtinGalois.Z.FiniteAdeles₈ k} {m : ℕ} (hm : m ≠ 0) (hy : y ∈ box Pᶜ x (m : k)) :
    psi k (-(idem P * (x ⬝ᵥ y))) * J ((H B P m : Set (SquareMatrix₂ N (ArtinGalois.Z.FiniteAdeles₈ K))).indicator (chi B P y)) =
      J (Set.indicator (H B P 1 : Set (SquareMatrix₂ N (ArtinGalois.Z.FiniteAdeles₈ K))) 1) * schwartz P x m y := by
  rw [schwartz]
  by_cases h : y ∈ coset P x m
  · have e : (H B P m : Set (SquareMatrix₂ N (ArtinGalois.Z.FiniteAdeles₈ K))).indicator (chi B P y) = Set.indicator (H B P m) 1 := by
      refine Set.indicator_congr fun u hu => ?_
      have := h.2 _ (idem_smul_mem_box_univ_zero P hu.1)
      rw [smul_dotProduct, smul_eq_mul, idem_idem] at this
      rw [chi, AddChar.map_neg_eq_inv, this, inv_one]; rfl
    rw [Set.indicator_of_mem h, e, J_H B P hm]
    ring
  · obtain ⟨v, hv, ne⟩ := not_forall₂.1 (not_and.1 h hy)
    rw [Set.indicator_of_notMem h]
    have mem := lin_mem_H B P (m := m) (fun i w _ => hv i w trivial)
    have ne' : chi B P y (lin B.d (idem P • v)) ≠ 1 := by
      rw [chi_lin, AddChar.map_neg_eq_inv]; exact inv_ne_one.2 ne
    have s := schwartz_indicator_character B P y hm
    have t := isInt_J.inv (lin B.d (idem P • v)) _ s
    have e : (fun u => (H B P m : Set (SquareMatrix₂ N (ArtinGalois.Z.FiniteAdeles₈ K))).indicator (chi B P y) (u + lin B.d (idem P • v))) =
        chi B P y (lin B.d (idem P • v)) • (H B P m : Set (SquareMatrix₂ N (ArtinGalois.Z.FiniteAdeles₈ K))).indicator (chi B P y) := by
      funext u
      simp only [Set.indicator_apply, SetLike.mem_coe, add_mem_cancel_right mem, Pi.smul_apply, smul_eq_mul, chi_add,
        mul_ite, mul_zero]
      split_ifs <;> ring
    rw [e, isInt_J.smul _ _ s] at t
    have z := eq_zero_of_mul_eq_self_left ne' t
    rw [z, mul_zero, mul_zero]

def F (x : n → ArtinGalois.Z.FiniteAdeles₈ k) (m : ℕ) (y : n → ArtinGalois.Z.FiniteAdeles₈ k) : SquareMatrix₂ N (ArtinGalois.Z.FiniteAdeles₈ K) → ℂ :=
  (integralMatricesOff (above K P)).indicator fun u =>
    (B.pt P '' box Set.univ x (m : k)).indicator 1 (mix (above K P) u (lin B.b y)) *
      psi K (-(idem (above K P) * (u * lin B.b y).trace))

theorem mix_eq (y : n → ArtinGalois.Z.FiniteAdeles₈ k) (u : SquareMatrix₂ N (ArtinGalois.Z.FiniteAdeles₈ K)) :
    mix (above K P) u (lin B.b y) = B.pt P (idem P • G B u + idem Pᶜ • y) := by
  simp only [Bases.pt, mix, map_add, smul_add, lin_idem, lin_G, smul_smul_self]
  rw [show above K Pᶜ = (above K P)ᶜ from rfl]
  simp only [smul_compl, compl_smul, smul_smul_self, add_zero, zero_add]

theorem F_eq (x : n → ArtinGalois.Z.FiniteAdeles₈ k) (m : ℕ) (y : n → ArtinGalois.Z.FiniteAdeles₈ k) :
    F B P x m y = if y ∈ box Pᶜ x (m : k) then psi k (-(idem P * (x ⬝ᵥ y))) •
      (fun u => (H B P m : Set (SquareMatrix₂ N (ArtinGalois.Z.FiniteAdeles₈ K))).indicator (chi B P y) (u + -lin B.d (idem P • x))) else 0 := by
  have inj := (ArtinAllFieldsProofs.Z.X.headPt_holds k K n N B P).1.bijective.1
  funext u
  simp only [F, Set.indicator_apply, psi_eq, mix_eq, inj.mem_set_image, glue_mem]
  by_cases hy : y ∈ box Pᶜ x (m : k)
  swap
  · simp [hy]
  have mem : u + -lin B.d (idem P • x) ∈ H B P m ↔ u ∈ integralMatricesOff (above K P) ∧ G B u ∈ box P x (m : k) := by
    rw [H, AddSubgroup.mem_inf, AddSubgroup.mem_comap, AddSubgroup.mem_comap, mem_integralOutside_above_iff, and_comm, map_add, map_add,
      map_neg, map_neg, G_lin, ← sub_eq_add_neg, ← sub_eq_add_neg]
    have z : off P (lin B.d (idem P • x)) = 0 := by
      show idem (above K P)ᶜ • lin B.d (idem P • x) = 0
      rw [lin_idem, compl_smul]
    rw [z, sub_zero]
    exact and_congr Iff.rfl (mem_sub P)
  simp only [hy, if_true, and_true, SetLike.mem_coe, Pi.smul_apply, smul_eq_mul, mem, mul_ite, mul_zero, ite_mul,
    zero_mul, Pi.one_apply, one_mul]
  have e : psi k (-(idem P * (x ⬝ᵥ y))) * chi B P y (u + -lin B.d (idem P • x)) = chi B P y u := by
    rw [← chi_lin B P y x, mul_comm, ← chi_add, neg_add_cancel_right]
  rw [e]
  by_cases h1 : u ∈ integralMatricesOff (above K P) <;> simp [h1]

theorem schwartz_F (x : n → ArtinGalois.Z.FiniteAdeles₈ k) {m : ℕ} (hm : m ≠ 0) (y : n → ArtinGalois.Z.FiniteAdeles₈ k) : IsSchwartzBruhat₂ (F B P x m y) := by
  rw [F_eq]
  split_ifs
  · exact (schwartzBruhatMatrix K N).smul_mem _ (isSchwartzBruhat_comp (schwartz_indicator_character B P y hm) (.addRight _))
  · exact (schwartzBruhatMatrix K N).zero_mem

theorem J_F (x : n → ArtinGalois.Z.FiniteAdeles₈ k) {m : ℕ} (hm : m ≠ 0) (y : n → ArtinGalois.Z.FiniteAdeles₈ k) :
    J (F B P x m y) = J (Set.indicator (H B P 1 : Set (SquareMatrix₂ N (ArtinGalois.Z.FiniteAdeles₈ K))) 1) * schwartz P x m y := by
  rw [F_eq]
  split_ifs with hy
  · rw [isInt_J.smul _ _ (by exact isSchwartzBruhat_comp (schwartz_indicator_character B P y hm) (.addRight _)), isInt_J.inv _ _ (schwartz_indicator_character B P y hm),
      integral_indicator_char_eq B P hm hy]
  · rw [ArtinSoluble.Z.K.Ad.schwartz_zero hy, mul_zero]
    have := isInt_J.smul (K := K) (N := N) 0 0 (schwartzBruhatMatrix K N).zero_mem
    simpa using this

theorem fourier_sum_eq_selfDual_pow_mul_sum {ι : Type} [Fintype ι] (c : ι → ℂ) (x : ι → n → ArtinGalois.Z.FiniteAdeles₈ k) (m : ι → ℕ) (hm : ∀ j, m j ≠ 0)
    (y : n → ArtinGalois.Z.FiniteAdeles₈ k) :
    ft (above K P) (∑ j, c j • (B.pt P '' box Set.univ (x j) (m j : k)).indicator 1) (lin B.b y) =
      (selfDual (above K P) : ℂ) ^ (N * N) * J (Set.indicator (H B P 1 : Set (SquareMatrix₂ N (ArtinGalois.Z.FiniteAdeles₈ K))) 1) *
        ∑ j, c j * schwartz P (x j) (m j) y := by
  let s : ι → schwartzBruhatMatrix K N := fun j => ⟨F B P (x j) (m j) y, schwartz_F B P (x j) (hm j) y⟩
  let Lm : schwartzBruhatMatrix K N →ₗ[ℂ] ℂ := ⟨⟨fun f => J f.1, fun a b => isInt_J.add _ _ a.2 b.2⟩, fun d a => isInt_J.smul d _ a.2⟩
  have e : (integralMatricesOff (above K P)).indicator (fun u =>
      (∑ j, c j • (B.pt P '' box Set.univ (x j) (m j : k)).indicator 1) (mix (above K P) u (lin B.b y)) *
        psi K (-(idem (above K P) * (u * lin B.b y).trace))) = (∑ j, c j • s j : schwartzBruhatMatrix K N).1 := by
    funext u
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, s, F,
      Set.indicator_apply (integralMatricesOff (above K P))]
    split_ifs <;> simp [Finset.sum_mul, mul_assoc]
  rw [ft, e, mean_eq (∑ j, c j • s j : schwartzBruhatMatrix K N).2]
  rw [show J (∑ j, c j • s j : schwartzBruhatMatrix K N).1 = Lm (∑ j, c j • s j) from rfl, map_sum]
  conv_rhs => rw [mul_assoc, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [map_smul, smul_eq_mul, show Lm (s j) = J (F B P (x j) (m j) y) from rfl, J_F B P (x j) (hm j) y]
  ring

theorem vol_eq : B.vol P =
    (selfDual (above K P) : ℂ) ^ (N * N) * J (Set.indicator (H B P 1 : Set (SquareMatrix₂ N (ArtinGalois.Z.FiniteAdeles₈ K))) 1) := by
  have h := fourier_sum_eq_selfDual_pow_mul_sum B P (fun _ : Unit => 1) (fun _ => 0) (fun _ => 1) (fun _ => one_ne_zero) 0
  have one : schwartz P (0 : n → ArtinGalois.Z.FiniteAdeles₈ k) 1 0 = 1 := by
    rw [schwartz, Set.indicator_of_mem]
    · simp
    · exact ⟨ArtinSoluble.Z.K.Ad.mem_box_self 0 _, by simp⟩
  simpa [one, Bases.vol] using h

theorem fourier_sum_boxes_eq_vol_mul_sum {ι : Type} [Fintype ι] (c : ι → ℂ) (x : ι → n → ArtinGalois.Z.FiniteAdeles₈ k) (m : ι → ℕ) (hm : ∀ j, m j ≠ 0)
    (y : n → ArtinGalois.Z.FiniteAdeles₈ k) :
    ft (above K P) (∑ j, c j • (B.pt P '' box Set.univ (x j) (m j : k)).indicator 1) (lin B.b y) =
      B.vol P * ∑ j, c j * schwartz P (x j) (m j) y := by
  rw [vol_eq B P, fourier_sum_eq_selfDual_pow_mul_sum B P c x m hm y]

end ArtinAllFieldsLemmas.FourierTransformBoxes
