import Gln.ArtinConjecture.GaloisFields.Families.AxisTower.Statements
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DescentBaseChange.PrimeStep
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicTowerBaseChange.CyclicStep
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
open NumberField
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.PrimeDegreeCyclicChain
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal IsFrob)
open ArtinGalois.Fam
open ArtinGalois.Data (CycExt)
open ArtinGaloisProofs.DescendedBaseChange (gal_sup gal_anti cc_one F_le_kF)

def PrimeDegreeChain : List ℕ → Fld → Fld → Prop
  | [], A, C => A = C
  | l :: ls, A, C => ∃ A1, CycExt l A A1 ∧ PrimeDegreeChain ls A1 C

theorem cyclicChain_append : ∀ (u v : List ℕ) (A X C : Fld), PrimeDegreeChain u A X → PrimeDegreeChain v X C → PrimeDegreeChain (u ++ v) A C
  | [], v, A, X, C, h, h' => by subst h; exact h'
  | l :: u, v, A, X, C, ⟨A1, h1, h2⟩, h' => ⟨A1, h1, cyclicChain_append u v A1 X C h2 h'⟩

theorem cyclicChain_exists_fun : ∀ (u : List ℕ) (A C : Fld), PrimeDegreeChain u A C → ∃ M : ℕ → Fld, M 0 = A ∧ M u.length = C ∧
    ∀ j < u.length, CycExt (u.getD j 0) (M j) (M (j + 1))
  | [], A, C, h => ⟨fun _ => A, rfl, h, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | l :: u, A, C, ⟨A1, h1, h2⟩ => by
    obtain ⟨M, h0, hl, hs⟩ := cyclicChain_exists_fun u A1 C h2
    refine ⟨fun j => Nat.casesOn j A M, rfl, hl, fun j hj => ?_⟩
    cases j with
    | zero => show CycExt l A (M 0); rw [h0]; exact h1
    | succ i => simpa using hs i (by simpa using hj)

theorem e_pos {e : ℕ} {A C : Fld} (hc : CycExt e A C) : 0 < e := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · haveI := hc.2.1
    have := hc.2.2.1
    rw [zero_mul] at this
    exact absurd this (Module.finrank_pos (R := ℚ) (M := C)).ne'
  · exact he

theorem split_list : ∀ (u : List ℕ) (A C : Fld) [NumberField A], (∀ l ∈ u, 0 < l) → CycExt u.prod A C → PrimeDegreeChain u A C
  | [], A, C, _, _, hc => by
    haveI := hc.2.1
    exact IntermediateField.eq_of_le_of_finrank_eq hc.1 (by rw [hc.2.2.1, List.prod_nil, one_mul])
  | l :: u, A, C, _, hu, hc => by
    rw [List.prod_cons] at hc
    obtain ⟨A1, h1, h2⟩ := ArtinGaloisProofs.F8T_tower.cyc_split (hu l (by simp)) (Nat.pos_of_ne_zero fun h => by
      have := e_pos hc
      rw [h, mul_zero] at this
      exact this.false) hc
    haveI := ArtinGaloisProofs.F8T_tower.numberField_of h1.2.1
    exact ⟨A1, h1, split_list u A1 C (fun x hx => hu x (by simp [hx])) h2⟩

def deg (e : ℕ → ℕ) (m : ℕ) : List ℕ := (List.range m).flatMap fun i => (e i).primeFactorsList

theorem deg_prime {e : ℕ → ℕ} {m j : ℕ} (hj : j < (deg e m).length) : ((deg e m).getD j 0).Prime := by
  rw [List.getD_eq_getElem _ _ hj]
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 (List.getElem_mem hj)
  exact Nat.prime_of_mem_primeFactorsList hi

theorem refine_steps (e : ℕ → ℕ) (L : ℕ → Fld) [NumberField (L 0)] : ∀ m,
    (∀ i < m, CycExt (e i) (L i) (L (i + 1))) → PrimeDegreeChain (deg e m) (L 0) (L m) ∧ FiniteDimensional ℚ (L m) := by
  intro m
  induction m with
  | zero => exact fun _ => ⟨rfl, inferInstance⟩
  | succ m ih =>
    intro h
    obtain ⟨h1, h2⟩ := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    haveI := ArtinGaloisProofs.F8T_tower.numberField_of h2
    have hc := h m (Nat.lt_succ_self m)
    refine ⟨?_, hc.2.1⟩
    have : deg e (m + 1) = deg e m ++ (e m).primeFactorsList := by
      simp [deg, List.range_succ]
    rw [this]
    refine cyclicChain_append _ _ _ _ _ h1 (split_list _ _ _ (fun l hl => (Nat.prime_of_mem_primeFactorsList hl).pos) ?_)
    rwa [Nat.prod_primeFactorsList (e_pos hc).ne']

theorem tower_le {M : ℕ → Fld} {l : ℕ → ℕ} {k : ℕ} (h : ∀ j < k, CycExt (l j) (M j) (M (j + 1))) :
    ∀ i ≤ k, ∀ j ≤ i, M j ≤ M i := by
  intro i
  induction i with
  | zero => intro _ j hj; rw [Nat.le_zero.1 hj]
  | succ i ih =>
    intro hi j hj
    rcases Nat.lt_or_eq_of_le hj with hj | rfl
    · exact (ih (Nat.le_of_succ_le hi) j (Nat.lt_succ_iff.1 hj)).trans (h i hi).1
    · exact le_rfl

variable {B : Base} {D : Datum B} (A : F0 D)

theorem kF_le_K : D.kF ≤ D.K := sup_le D.hEK D.hFK

theorem Kt_le_of_cc_eq_zero_of_omega_eq_one {C : Fld} (hC : D.K ≤ C) (h : ∀ g ∈ Gal C, A.cc g = 0 ∧ A.ω g = 1) : A.TildeCompositumField ≤ C := by
  refine sup_le hC ?_
  have h' : Gal C ≤ Gal A.Mt := fun g hg => (A.hMt g).2 ⟨gal_anti (D.hFK.trans hC) hg, h g hg⟩
  have := IntermediateField.fixedField_antitone h'
  rwa [show IntermediateField.fixedField (Gal C) = C from InfiniteGalois.fixedField_fixingSubgroup _,
    show IntermediateField.fixedField (Gal A.Mt) = A.Mt from InfiniteGalois.fixedField_fixingSubgroup _] at this

theorem gal_normal {C X : Fld} (hinv : ∀ g ∈ Gal X, ∀ x ∈ C, g x ∈ C) {s h : AbsGaloisRat} (hs : s ∈ Gal X) (hh : h ∈ Gal C) :
    s * h * s⁻¹ ∈ Gal C := fun x => by
  show s (h (s⁻¹ x.1)) = x.1
  have e : h (s⁻¹ x.1) = s⁻¹ x.1 := hh ⟨_, hinv _ (inv_mem hs) _ x.2⟩
  rw [e]
  exact s.apply_symm_apply x.1

theorem rot_pow {g : AbsGaloisRat} (hg : g ∈ Gal D.F) (hw : A.ω g = 1) :
    ∀ k : ℕ, A.cc (g ^ k) = k * A.cc g ∧ A.ω (g ^ k) = 1 := by
  intro k
  induction k with
  | zero =>
    refine ⟨by rw [pow_zero, cc_one A, Nat.cast_zero, zero_mul], ?_⟩
    rw [pow_zero]
    have h2 := A.ωmul 1 (one_mem _) 1 (one_mem _)
    rw [one_mul] at h2
    rcases A.ωpm 1 with h3 | h3 <;> rw [h3] at h2 ⊢
    norm_num at h2
  | succ k ih =>
    have hk : g ^ k ∈ Gal D.F := pow_mem hg k
    refine ⟨?_, by rw [pow_succ, A.ωmul _ hk _ hg, ih.2, hw, one_mul]⟩
    rw [pow_succ, A.cocyc _ hk _ hg, ih.1, ih.2]
    push_cast
    ring

theorem rot_normalise {G : Subgroup AbsGaloisRat} {g : AbsGaloisRat} (hg : g ∈ G) (hF : g ∈ Gal D.F) (hw : A.ω g = 1) (hc : A.cc g ≠ 0) :
    ∃ s ∈ G, A.cc s = 1 ∧ A.ω s = 1 := by
  haveI := B.fp
  refine ⟨g ^ ((A.cc g)⁻¹).val, pow_mem hg _, ?_, (rot_pow A hF hw _).2⟩
  rw [(rot_pow A hF hw _).1, ZMod.natCast_zmod_val, inv_mul_cancel₀ hc]

theorem rot_step {X C : Fld} (hX : D.K ≤ X) (hXC : X ≤ C) (hinv : ∀ g ∈ Gal X, ∀ x ∈ C, g x ∈ C)
    (hn : ¬ A.TildeCompositumField ≤ C) (hr : ∃ s ∈ Gal X, A.cc s = 1 ∧ A.ω s = 1) : ∃ s ∈ Gal C, A.cc s = 1 ∧ A.ω s = 1 := by
  obtain ⟨h, hh, hne⟩ : ∃ h ∈ Gal C, ¬ (A.cc h = 0 ∧ A.ω h = 1) := by
    by_contra hc
    exact hn (Kt_le_of_cc_eq_zero_of_omega_eq_one A (hX.trans hXC) fun g hg => by_contra fun h0 => hc ⟨g, hg, h0⟩)
  obtain ⟨s, hs, sc, sw⟩ := hr
  have hFC : D.F ≤ C := D.hFK.trans (hX.trans hXC)
  have hhF : h ∈ Gal D.F := gal_anti hFC hh
  rcases A.ωpm h with hw | hw
  · exact rot_normalise A hh hhF hw fun h0 => hne ⟨h0, hw⟩
  · have hsF : s ∈ Gal D.F := gal_anti (D.hFK.trans hX) hs
    have hsi := inv_mem hsF
    have hhi := inv_mem hhF
    have w1 : A.ω 1 = 1 := by simpa using (rot_pow A hsF sw 0).2
    have wsi : A.ω s⁻¹ = 1 := by
      have := A.ωmul _ hsF _ hsi
      rw [mul_inv_cancel, w1, sw, one_mul] at this
      exact this.symm
    have csi : A.cc s⁻¹ = -1 := by
      have := A.cocyc _ hsF _ hsi
      rw [mul_inv_cancel, cc_one A, sw, sc, Int.cast_one, one_mul] at this
      linear_combination -this
    have whi : A.ω h⁻¹ = -1 := by
      have := A.ωmul _ hhF _ hhi
      rw [mul_inv_cancel, w1, hw] at this
      linarith
    have chi : A.cc h⁻¹ = A.cc h := by
      have := A.cocyc _ hhF _ hhi
      rw [mul_inv_cancel, cc_one A, hw] at this
      push_cast at this
      linear_combination this
    have h2 := mul_mem hsF hhF
    have h3 := mul_mem h2 hsi
    refine rot_normalise A (mul_mem (gal_normal hinv hs hh) (inv_mem hh)) (mul_mem h3 hhi) ?_ ?_
    · rw [A.ωmul _ h3 _ hhi, A.ωmul _ h2 _ hsi, A.ωmul _ hsF _ hhF, sw, hw, wsi, whi]
      norm_num
    · rw [A.cocyc _ h3 _ hhi, A.cocyc _ h2 _ hsi, A.cocyc _ hsF _ hhF, A.ωmul _ h2 _ hsi, A.ωmul _ hsF _ hhF,
        sw, hw, wsi, sc, csi, chi]
      push_cast
      ring_nf
      intro h0
      haveI := B.fp
      have : ((2 : ℕ) : ZMod B.p) = 0 := by exact_mod_cast h0
      rw [ZMod.natCast_eq_zero_iff] at this
      have := Nat.le_of_dvd (by norm_num) this
      have := B.h7
      omega

theorem rot_tower {e : ℕ → ℕ} {L : ℕ → Fld} (h0 : L 0 = D.K) :
    ∀ m, (∀ i < m, CycExt (e i) (L i) (L (i + 1))) → ¬ A.TildeCompositumField ≤ L m →
      D.K ≤ L m ∧ ∃ s ∈ Gal (L m), A.cc s = 1 ∧ A.ω s = 1 := by
  intro m
  induction m with
  | zero =>
    intro _ _
    rw [h0]
    obtain ⟨g, hg, hc, hw⟩ := A.onto 1 1 (Or.inl rfl)
    exact ⟨le_rfl, g, hg, hc, hw⟩
  | succ m ih =>
    intro h hn
    obtain ⟨hle, -, -, hinv, -⟩ := h m (Nat.lt_succ_self m)
    obtain ⟨hK, hr⟩ := ih (fun i hi => h i (Nat.lt_succ_of_lt hi)) fun hk => hn (hk.trans hle)
    exact ⟨hK.trans hle, rot_step A hK hle hinv hn hr⟩

theorem chain_at (e : ℕ → ℕ) (L : ℕ → Fld) (m : ℕ) (h0 : L 0 = D.K)
    (hs : ∀ i < m, CycExt (e i) (L i) (L (i + 1))) (hn : ¬ A.TildeCompositumField ≤ L m) :
    ∃ M : ℕ → Fld, M 0 = D.K ∧ M (deg e m).length = L m ∧
      ∀ j < (deg e m).length, CycExt ((deg e m).getD j 0) (M j) (M (j + 1)) ∧ A.Rot (M (j + 1)) := by
  haveI : NumberField (L 0) := h0 ▸ D.nK
  obtain ⟨M, hM0, hMk, hM⟩ := cyclicChain_exists_fun _ _ _ (refine_steps e L m hs).1
  obtain ⟨-, s, hsm, sc, sw⟩ := rot_tower A h0 m hs hn
  refine ⟨M, hM0.trans h0, hMk, fun j hj => ⟨hM j hj, ?_, s, ?_, sc, sw⟩⟩
  · exact (kF_le_K (D := D)).trans ((hM0.trans h0) ▸ tower_le hM (j + 1) hj 0 (Nat.zero_le _))
  · exact gal_anti (hMk ▸ tower_le hM _ le_rfl (j + 1) hj) hsm

end ArtinGaloisProofs.PrimeDegreeCyclicChain
end
