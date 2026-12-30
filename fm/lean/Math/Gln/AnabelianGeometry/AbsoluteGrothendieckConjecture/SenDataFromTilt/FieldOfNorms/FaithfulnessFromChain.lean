import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FieldOfNorms.Statement

namespace AbsoluteGrothendieck.SenDataFromTilt.FieldOfNormsFaithful

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.T1

noncomputable section

variable {p : ℕ} [Fact p.Prime]

section Chain

variable {k : ℕ} {H : ℕ → Subgroup (baseGaloisGroup p)} {σ : ℕ → baseGaloisGroup p} {m : ℕ → ℕ}

theorem le_of_isCyclicQuotientBy_chain (hc : ∀ i < k, isCyclicQuotientBy p (H i) (H (i + 1)) (σ i) (m i)) :
    ∀ i j, i ≤ j → j ≤ k → H j ≤ H i := by
  intro i j hij hjk
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact ((hc j (by omega)).1).trans (ih (by omega))

theorem chain_reps (hc : ∀ i < k, isCyclicQuotientBy p (H i) (H (i + 1)) (σ i) (m i)) :
    ∀ i ≤ k, ∃ S : Finset (baseGaloisGroup p), (∀ s ∈ S, s ∈ H 0) ∧
      ∀ g ∈ H 0, ∃ s ∈ S, s⁻¹ * g ∈ H i := by
  classical
  intro i hi
  induction i with
  | zero => exact ⟨{1}, by simp, fun g hg => ⟨1, by simp, by simpa using hg⟩⟩
  | succ i ih =>
    obtain ⟨S, hS0, hS⟩ := ih (by omega)
    obtain ⟨-, hσ, -, -, hrep⟩ := hc i (by omega)
    have hσ0 : σ i ∈ H 0 := le_of_isCyclicQuotientBy_chain hc 0 i (Nat.zero_le _) (by omega) hσ
    refine ⟨(S ×ˢ Finset.range (m i)).image (fun q => q.1 * σ i ^ q.2), ?_, ?_⟩
    · intro s hs
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hs
      exact (H 0).mul_mem (hS0 _ (Finset.mem_product.1 hq).1) ((H 0).pow_mem hσ0 _)
    · intro g hg
      obtain ⟨s, hs, hsg⟩ := hS g hg
      obtain ⟨j, hj, hjg⟩ := hrep _ hsg
      refine ⟨s * σ i ^ j, Finset.mem_image.2 ⟨(s, j), Finset.mem_product.2 ⟨hs,
        Finset.mem_range.2 hj⟩, rfl⟩, ?_⟩
      rw [mul_inv_rev, mul_assoc]
      exact hjg

end Chain

section Tilt

variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]

variable (Cb) in
def tiltFixedSubmonoid (K : Subgroup (baseGaloisGroup p)) : Submonoid Cb where
  carrier := {x | isFixedBySubgroup p K x}
  one_mem' := fun g _ => smul_one g
  mul_mem' := fun {a b} ha hb g hg => by rw [smul_mul', ha g hg, hb g hg]

def tiltSmulChar (K : Subgroup (baseGaloisGroup p)) (g : baseGaloisGroup p) : tiltFixedSubmonoid Cb K →* Cb where
  toFun x := g • (x : Cb)
  map_one' := by simp only [OneMemClass.coe_one, smul_one]
  map_mul' x y := by simp only [Submonoid.coe_mul, smul_mul']

def tiltSmulCompChar {X : Type} [MulOneClass X] (g : baseGaloisGroup p) (c : X →* Cb) : X →* Cb :=
  (MulSemiringAction.toRingHom (baseGaloisGroup p) Cb g).toMonoidHom.comp c

theorem tiltSmulCompChar_apply {X : Type} [MulOneClass X] (g : baseGaloisGroup p) (c : X →* Cb) (x : X) :
    tiltSmulCompChar g c x = g • c x := rfl

theorem tiltSmulCompChar_chi (K : Subgroup (baseGaloisGroup p)) (g h : baseGaloisGroup p) :
    tiltSmulCompChar g (tiltSmulChar (Cb := Cb) K h) = tiltSmulChar K (g * h) := by
  ext x
  show g • h • (x : Cb) = (g * h) • (x : Cb)
  rw [mul_smul]

theorem tiltSmulCompChar_inv {X : Type} [MulOneClass X] (g : baseGaloisGroup p) (c : X →* Cb) :
    tiltSmulCompChar g⁻¹ (tiltSmulCompChar g c) = c := by
  ext x
  simp only [tiltSmulCompChar_apply, inv_smul_smul]

theorem faith_core {K A : Subgroup (baseGaloisGroup p)} {S : Finset (baseGaloisGroup p)}
    (hKA : K ≤ A) (hA0 : A ≤ cyclotomicCharKer p) (hS0 : ∀ s ∈ S, s ∈ cyclotomicCharKer p)
    (hS : ∀ g ∈ cyclotomicCharKer p, ∃ s ∈ S, s⁻¹ * g ∈ K)
    (hfaith : ∀ g ∈ cyclotomicCharKer p, g ∉ K → ∃ W : Cb, isFixedBySubgroup p K W ∧ g • W ≠ W)
    {σ : baseGaloisGroup p} (hσ0 : σ ∈ cyclotomicCharKer p) (hσA : σ ∉ A) :
    ∃ x : Cb, isFixedBySubgroup p A x ∧ σ • x ≠ x := by
  classical
  have heq : ∀ g ∈ cyclotomicCharKer p, ∀ g' ∈ cyclotomicCharKer p,
      tiltSmulChar (Cb := Cb) K g = tiltSmulChar K g' → g⁻¹ * g' ∈ K := by
    intro g hg g' hg' he
    by_contra hn
    obtain ⟨W, hW, hne⟩ := hfaith _ ((cyclotomicCharKer p).mul_mem ((cyclotomicCharKer p).inv_mem hg) hg') hn
    have h1 : g • W = g' • W :=
      congrArg (fun c : tiltFixedSubmonoid Cb K →* Cb => c (⟨W, hW⟩ : tiltFixedSubmonoid Cb K)) he
    apply hne
    rw [mul_smul, ← h1, inv_smul_smul]
  have heq' : ∀ g g', g⁻¹ * g' ∈ K → tiltSmulChar (Cb := Cb) K g = tiltSmulChar K g' := by
    intro g g' hk
    ext x
    show g • (x : Cb) = g' • (x : Cb)
    have : g' = g * (g⁻¹ * g') := by group
    rw [this, mul_smul, x.2 _ hk]
  set X := (S.filter (· ∈ A)).image (tiltSmulChar (Cb := Cb) K) with hXdef
  have hmapX : ∀ h ∈ A, ∀ c ∈ X, tiltSmulCompChar h c ∈ X := by
    intro h hh c hc
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hc
    rw [Finset.mem_filter] at hs
    rw [tiltSmulCompChar_chi]
    obtain ⟨s'', hs'', hk⟩ := hS (h * s) ((cyclotomicCharKer p).mul_mem (hA0 hh) (hA0 hs.2))
    refine Finset.mem_image.2 ⟨s'', Finset.mem_filter.2 ⟨hs'', ?_⟩, heq' _ _ hk⟩
    have : s'' = h * s * (s''⁻¹ * (h * s))⁻¹ := by group
    rw [this]
    exact A.mul_mem (A.mul_mem hh hs.2) (A.inv_mem (hKA hk))
  have hfixA : ∀ y : tiltFixedSubmonoid Cb K, isFixedBySubgroup p A (∑ c ∈ X, c y) := by
    intro y h hh
    rw [Finset.smul_sum]
    refine Finset.sum_nbij' (tiltSmulCompChar h) (tiltSmulCompChar h⁻¹) (hmapX h hh)
      (hmapX _ (A.inv_mem hh)) (fun c _ => tiltSmulCompChar_inv h c) (fun c _ => ?_) (fun c _ => rfl)
    simpa using tiltSmulCompChar_inv h⁻¹ c
  by_contra hcon
  push Not at hcon
  have hT : ∀ y : tiltFixedSubmonoid Cb K, σ • (∑ c ∈ X, c y) = ∑ c ∈ X, c y :=
    fun y => hcon _ (hfixA y)
  set Y := X.image (tiltSmulCompChar σ) with hYdef
  have hdisj : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro c hcX hcY
    obtain ⟨c', hc', hc'e⟩ := Finset.mem_image.1 hcY
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hcX
    obtain ⟨s', hs', rfl⟩ := Finset.mem_image.1 hc'
    rw [Finset.mem_filter] at hs hs'
    rw [tiltSmulCompChar_chi] at hc'e
    have hk := heq _ (hS0 _ hs.1) _ ((cyclotomicCharKer p).mul_mem hσ0 (hS0 _ hs'.1)) hc'e.symm
    apply hσA
    have : σ = s * (s⁻¹ * (σ * s')) * s'⁻¹ := by group
    rw [this]
    exact A.mul_mem (A.mul_mem hs.2 (hKA hk)) (A.inv_mem hs'.2)
  have hinj : Set.InjOn (tiltSmulCompChar (Cb := Cb) (X := tiltFixedSubmonoid Cb K) σ) X := by
    intro c _ c' _ he
    rw [← tiltSmulCompChar_inv σ c, he, tiltSmulCompChar_inv]
  have hY : ∀ y : tiltFixedSubmonoid Cb K, ∑ c ∈ Y, c y = ∑ c ∈ X, c y := by
    intro y
    rw [hYdef, Finset.sum_image hinj, ← hT y, Finset.smul_sum]
    rfl
  obtain ⟨s0, hs0, hs0k⟩ := hS 1 (cyclotomicCharKer p).one_mem
  have hs0A : s0 ∈ A := by
    have := A.inv_mem (hKA hs0k)
    simpa using this
  have hX0 : tiltSmulChar K s0 ∈ X := Finset.mem_image.2 ⟨s0, Finset.mem_filter.2 ⟨hs0, hs0A⟩, rfl⟩
  have hli := linearIndependent_monoidHom (tiltFixedSubmonoid Cb K) Cb
  rw [linearIndependent_iff'] at hli
  have := hli (X ∪ Y) (fun c => if c ∈ X then (-1 : Cb) else 1) ?_ _
    (Finset.mem_union_left _ hX0)
  · simp [hX0] at this
  · funext y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [Finset.sum_union hdisj]
    have e1 : ∑ c ∈ X, (if c ∈ X then (-1 : Cb) else 1) * c y = -∑ c ∈ X, c y := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun c hc => by rw [if_pos hc, neg_one_mul])
    have e2 : ∑ c ∈ Y, (if c ∈ X then (-1 : Cb) else 1) * c y = ∑ c ∈ Y, c y :=
      Finset.sum_congr rfl (fun c hc => by rw [if_neg (Finset.disjoint_right.1 hdisj hc), one_mul])
    rw [e1, e2, hY y, neg_add_cancel]

theorem faithful_of_cyclic_chain (TP : PreTiltData p Cb) : faithfulOfCyclicChain TP := by
  classical
  intro hp2 hCh hA hB hP0 H1 hH1 σ hσ0 hσ1
  obtain ⟨k, H, s, m, h0, hk, hst⟩ := hCh H1 hH1
  have hc : ∀ i < k, isCyclicQuotientBy p (H i) (H (i + 1)) (s i) (m i) := fun i hi => (hst i hi).2.1
  have hanti := le_of_isCyclicQuotientBy_chain hc
  have hle0 : ∀ i ≤ k, H i ≤ cyclotomicCharKer p := by
    intro i hi
    rw [← h0]
    exact hanti 0 i (Nat.zero_le _) hi
  have hstep : ∀ i ≤ k, hasSharpApproxModP TP (H i) ∧ ∀ j < i, ∃ W : Cb, isFixedBySubgroup p (H (j + 1)) W ∧
      ∀ τ ∈ H j, τ ∉ H (j + 1) → τ • W ≠ W := by
    intro i hi
    induction i with
    | zero => exact ⟨by rw [h0]; exact hP0, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ i ih =>
      obtain ⟨hPi, hW⟩ := ih (by omega)
      obtain ⟨hmp, hcyc, hy⟩ := hst i (by omega)
      have hle : H i ≤ cyclotomicCharKer p := hle0 i (by omega)
      have hcon : faithfulAndSharpApprox TP (H i) (H (i + 1)) := by
        by_cases hmp' : m i = p
        · rw [hmp'] at hcyc
          exact hB hp2 _ _ _ hle hcyc hy hPi
        · exact hA _ _ _ _ hmp hmp' hle hcyc hy hPi
      refine ⟨hcon.2, fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact hW j hj
      · exact hcon.1
  have hfaith : ∀ g ∈ cyclotomicCharKer p, g ∉ H k → ∃ W : Cb, isFixedBySubgroup p (H k) W ∧ g • W ≠ W := by
    intro g hg hgk
    have hex : ∃ j, g ∉ H j := ⟨k, hgk⟩
    have hj : g ∉ H (Nat.find hex) := Nat.find_spec hex
    have hjk : Nat.find hex ≤ k := Nat.find_min' hex hgk
    have hj0 : Nat.find hex ≠ 0 := by
      intro h
      rw [h, h0] at hj
      exact hj hg
    obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    have hgj' : g ∈ H j' := by
      by_contra hn
      exact Nat.find_min hex (show j' < Nat.find hex by omega) hn
    rw [hj'] at hj hjk
    obtain ⟨W, hW, hmv⟩ := (hstep k le_rfl).2 j' (by omega)
    have hkj : H k ≤ H (j' + 1) := hanti (j' + 1) k hjk le_rfl
    exact ⟨W, fun τ hτ => hW τ (hkj hτ), hmv g hgj' hj⟩
  obtain ⟨S, hS0, hS⟩ := chain_reps hc k le_rfl
  rw [h0] at hS0 hS
  exact faith_core (le_inf hk (hle0 k le_rfl)) inf_le_right hS0 hS hfaith hσ0
    (fun h => hσ1 (inf_le_left (a := H1) h))

end Tilt

end

end AbsoluteGrothendieck.SenDataFromTilt.FieldOfNormsFaithful
