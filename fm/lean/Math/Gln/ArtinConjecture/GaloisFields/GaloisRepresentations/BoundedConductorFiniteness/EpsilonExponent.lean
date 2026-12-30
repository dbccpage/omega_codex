import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BoundedConductorFiniteness.ConductorBound
import Gln.ArtinConjecture.GaloisFields.LocalFields.InducedConductors.ConductorBound
set_option autoImplicit false
set_option maxHeartbeats 400000
open LocalCorrespondence (WD)
noncomputable section
namespace ArtinGaloisProofs.BoundedConductorFiniteness₂

def E (x : LocalCorrespondence.LF) (g : ℤ) (s : ℂ) : ℂ := (x.q : ℂ) ^ (-((g : ℂ) * s))

def HasEpsilonExponent₃ (ε : LocalCorrespondence.EpsilonFactorFunction) (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (t : x.W → ℂ) (g : ℤ) : Prop :=
  ∃ b : ℂ, b ≠ 0 ∧ ∀ s, ε x D.ψ (t * LocalCorrespondence.LF.nrm s) = b * E x g s

theorem q_ne_zero (x : LocalCorrespondence.LF) : (x.q : ℂ) ≠ 0 := by
  have := q_gt_one x; exact_mod_cast (by omega : x.q ≠ 0)

theorem E_zero (x : LocalCorrespondence.LF) (g : ℤ) : E x g 0 = 1 := by simp [E]

theorem E_add (x : LocalCorrespondence.LF) (g g' : ℤ) (s : ℂ) : E x (g + g') s = E x g s * E x g' s := by
  unfold E
  rw [← Complex.cpow_add _ _ (q_ne_zero x)]
  congr 1; push_cast; ring

theorem E_sum (x : LocalCorrespondence.LF) {k : ℕ} (g : Fin k → ℤ) (s : ℂ) : E x (∑ i, g i) s = ∏ i, E x (g i) s := by
  induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
  | empty => simp [E]
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, E_add, ih]

theorem E_uniq (x : LocalCorrespondence.LF) {K K' : ℂ} {g g' : ℤ} (hK : K ≠ 0) (h : ∀ s, K * E x g s = K' * E x g' s) :
    K = K' ∧ g = g' := by
  have h0 := h 0
  rw [E_zero, E_zero, mul_one, mul_one] at h0
  subst h0
  refine ⟨rfl, cpow_int_inj x ?_⟩
  have := mul_left_cancel₀ hK (h 1)
  exact this

theorem epsilon_exponent_unique {ε : LocalCorrespondence.EpsilonFactorFunction} {x : LocalCorrespondence.LF} {D : LocalCorrespondence.Ms x} {t : x.W → ℂ} {g g' : ℤ} (h : HasEpsilonExponent₃ ε x D t g) (h' : HasEpsilonExponent₃ ε x D t g') :
    g = g' := by
  obtain ⟨b, hb, e⟩ := h
  obtain ⟨b', -, e'⟩ := h'
  exact (E_uniq x hb fun s => (e s).symm.trans (e' s)).2

theorem epsilon_exponent_congr {ε : LocalCorrespondence.EpsilonFactorFunction} {x : LocalCorrespondence.LF} {D : LocalCorrespondence.Ms x} {t t' : x.W → ℂ} {g : ℤ} (ht : t = t') (h : HasEpsilonExponent₃ ε x D t g) :
    HasEpsilonExponent₃ ε x D t' g := ht ▸ h

variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}

theorem exists_epsilon_exponent (hP : ArtinGalois.DeligneLocalConstants.Loc) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {n : ℕ} (V : WD x n) :
    ∃ g, HasEpsilonExponent₃ ε x D V.tr g := by
  obtain ⟨b, g, hb, h⟩ := ArtinGaloisProofs.InducedConductorBound.eps_pure hP hL D V
  exact ⟨g, b, hb, h⟩

theorem epsilon_exponent_sum (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {k : ℕ} {d : Fin k → ℕ} (V : ∀ i, WD x (d i)) {l : ℕ}
    (S : WD x l) (hS : S.tr = ∑ i, (V i).tr) (g : Fin k → ℤ) (hg : ∀ i, HasEpsilonExponent₃ ε x D (V i).tr (g i)) :
    HasEpsilonExponent₃ ε x D S.tr (∑ i, g i) := by
  choose b hb e using hg
  refine ⟨∏ i, b i, Finset.prod_ne_zero_iff.mpr fun i _ => hb i, fun s => ?_⟩
  have h1 := ArtinGaloisProofs.InducedConductorBound.eps_sum hL.2.1 D k d (fun i => LocalCorrespondence.LocalFieldBasicFacts.twistWeilDeligne₂ (V i) s) l (LocalCorrespondence.LocalFieldBasicFacts.twistWeilDeligne₂ S s)
    (by rw [LocalCorrespondence.LocalFieldBasicFacts.tr_tw, hS, Finset.sum_mul]; simp only [LocalCorrespondence.LocalFieldBasicFacts.tr_tw])
  simp only [LocalCorrespondence.LocalFieldBasicFacts.tr_tw] at h1
  rw [h1, E_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => e i s

theorem eps_form {x : LocalCorrespondence.LF} {D : LocalCorrespondence.Ms x} {n : ℕ} {V : WD x n} {g : ℤ} (h : HasEpsilonExponent₃ ε x D V.tr g) (Φ : x.W) :
    ∃ (K : ℂ) (d' : ℤ), d'.natAbs ≤ n ∧ ∀ s, V.eps ε Φ D.ψ s = K * E x (g + d') s := by
  obtain ⟨b, -, e⟩ := h
  obtain ⟨K, d', hd', hK⟩ := ArtinGaloisProofs.InducedConductorBound.ratio V Φ
  refine ⟨b * K, d', hd', fun s => ?_⟩
  show ε x D.ψ (V.tr * LocalCorrespondence.LF.nrm s) * _ = _
  rw [e s, hK s, E_add]; unfold E; ring

theorem condLe_of {x : LocalCorrespondence.LF} {D : LocalCorrespondence.Ms x} {n : ℕ} {V : WD x n} {g : ℤ} (h : HasEpsilonExponent₃ ε x D V.tr g) (C : ℕ)
    (hg : g.natAbs ≤ C) : ArtinGalois.LocalGlobalCompatibilityInputs.CondLe ε D V (C + n) := by
  intro Φ _
  obtain ⟨K, d', hd', e⟩ := eps_form h Φ
  refine ⟨K, g + d', ?_, fun s => e s⟩
  have : (g + d').natAbs ≤ C + n := by
    have := Int.natAbs_add_le g d'; omega
  rw [Int.abs_eq_natAbs]; exact_mod_cast this

theorem cond_form (hLLC : LocalCorrespondence.LLC) (hC : WeilDeligneDictionary.Conductors) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {d : ℤ}
    (hd : IsGreatest {d : ℤ | ∀ a : x.K, ‖a‖ ≤ (x.q : ℝ) ^ d → D.ψ a = 1} d) {n : ℕ} (V : WD x n) {g : ℤ}
    (h : HasEpsilonExponent₃ ε x D V.tr g) : ∃ (f : ℕ) (d' : ℤ), d'.natAbs ≤ n ∧ g + d' = f + n * d ∧
      ∀ Φ, LocalCorrespondence.LF.deg Φ = -1 → ∀ (b : ℂ) (f' : ℤ), (∀ s, V.eps ε Φ D.ψ s = b * (x.q : ℂ) ^ (-((f' : ℂ) * s))) →
        f' = f + n * d := by
  obtain ⟨Φ, hΦ⟩ := (hLLC.2.1.1 x).2.2
  obtain ⟨f, c, hf, hc, ec⟩ := (hC.2.2 a ε r hL).1 x D n V Φ d hΦ hd
  obtain ⟨K, d', hd', eK⟩ := eps_form h Φ
  have key : ∀ Φ, LocalCorrespondence.LF.deg Φ = -1 → ∀ (b : ℂ) (f' : ℤ),
      (∀ s, V.eps ε Φ D.ψ s = b * (x.q : ℂ) ^ (-((f' : ℂ) * s))) → f' = f + n * d := by
    intro Φ' hΦ' b f' e'
    obtain ⟨f2, c2, hf2, hc2, ec2⟩ := (hC.2.2 a ε r hL).1 x D n V Φ' d hΦ' hd
    have hff : f2 = f := isCond_unique hf2 hf
    subst hff
    have := E_uniq x hc2 (g := f2 + n * d) (g' := f') (K' := b) fun s => by
      simp only [E]; push_cast; rw [← ec2 s, ← e' s]
    exact this.2.symm
  refine ⟨f, d', hd', ?_, key⟩
  have := E_uniq x hc (g := f + n * d) (g' := g + d') (K' := K) fun s => by
    rw [← eK s]; simp only [E]; push_cast; rw [← ec s]
  exact this.2.symm

end ArtinGaloisProofs.BoundedConductorFiniteness₂
