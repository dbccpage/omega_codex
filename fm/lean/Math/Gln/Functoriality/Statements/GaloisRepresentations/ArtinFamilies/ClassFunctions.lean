import Gln.Functoriality.Statements.NumberFields.Places.FrobeniusElements
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TransferCuspidality.ClassFunctionFamilies
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

theorem pairsPow (a b : Multiset ℂ) (k : ℕ) :
    ((pairs (· * ·) a b).map (· ^ k)).sum = (a.map (· ^ k)).sum * (b.map (· ^ k)).sum := by
  induction a using Multiset.induction_on with
  | empty => simp [pairs]
  | cons x a ih =>
    have e : pairs (· * ·) (x ::ₘ a) b = b.map (x * ·) + pairs (· * ·) a b := by
      simp [pairs, Multiset.cons_bind]
    rw [e, Multiset.map_add, Multiset.sum_add, ih, Multiset.map_cons, Multiset.sum_cons, add_mul,
      Multiset.map_map]
    simp only [Function.comp_def, mul_pow]
    rw [Multiset.sum_map_mul_left]

theorem repTrace_conj {G : Type} [Group G] {N : ℕ} (ρ : G →* GL (Fin N) ℂ) (c g : G) :
    trc ρ (c * g * c⁻¹) = trc ρ g := by
  have e : (ρ (c * g * c⁻¹)).val = (ρ c).val * ((ρ g).val * (ρ c⁻¹).val) := by
    rw [map_mul, map_mul, mul_assoc]; rfl
  have e' : (ρ c⁻¹).val * (ρ c).val = 1 := by
    rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
  simp only [trc]
  rw [e, Matrix.trace_mul_comm, mul_assoc, e', mul_one]

theorem repTrace_pow_eq_sum_roots {G : Type} [Group G] {N : ℕ} (ρ : G →* GL (Fin N) ℂ) (g : G) (k : ℕ) :
    trc ρ (g ^ k) = ((ρ g).val.charpoly.roots.map (· ^ k)).sum := by
  rw [← AutomorphicRepresentationsGL.tr_pow]
  simp only [trc, map_pow, Units.val_pow_eq_pow_val]

theorem repTrace_one {G : Type} [Group G] {N : ℕ} (ρ : G →* GL (Fin N) ℂ) : trc ρ (1 : G) = N := by
  simp [trc]

theorem finOrdAt {G : Type} [Group G] {N n : ℕ} (ρ : G →* GL (Fin N) ℂ) (M : Multiset ℂ) (σ : G)
    (a : ∀ k : ℕ, trc ρ (σ ^ k) = (M.map (· ^ k)).sum) (hn : σ ^ n = 1) : ∀ z ∈ M, z ^ n = 1 := by
  have e : M.map (· ^ n) = Multiset.replicate (Multiset.card M) 1 := by
    refine AutomorphicRepresentationsGL.psum_inj fun k => ?_
    have h0 := a 0
    have h1 := a (n * k)
    rw [pow_mul, hn, one_pow] at h1
    rw [pow_zero] at h0
    rw [Multiset.map_map]
    simp only [Function.comp_def, ← pow_mul]
    rw [← h1, h0]
    simp
  intro z hz
  have : z ^ n ∈ M.map (· ^ n) := Multiset.mem_map_of_mem _ hz
  rw [e] at this
  exact Multiset.eq_of_mem_replicate this

theorem iso_of_matches [IsGalois F L] {θ : Gal(L/F) → ℂ} {b b' : Fam F} (h : MatchesFrobeniusPowers θ b) (h' : MatchesFrobeniusPowers θ b') : Iso b b' :=
  (h.and h').mono fun v ⟨a, a'⟩ => by
    obtain ⟨σ, hσ⟩ := frobEx (L := L) v
    exact AutomorphicRepresentationsGL.psum_inj fun k => (a σ hσ k).symm.trans (a' σ hσ k)

theorem exFam [IsGalois F L] (N : ℕ) (ρ : Gal(L/F) →* GL (Fin N) ℂ) : ∃ b, MatchesFrobeniusPowers (trc ρ) b := by
  choose s hs using fun v : Pl F => frobEx (L := L) v
  refine ⟨fun v => (ρ (s v)).val.charpoly.roots, (frobConj' (L := L)).mono fun v hv σ hσ k => ?_⟩
  obtain ⟨c, hc⟩ := isConj_iff.1 (hv σ (s v) hσ (hs v))
  rw [← repTrace_pow_eq_sum_roots, ← hc, conj_pow, repTrace_conj]

theorem rootsIff (N : ℕ) (ρ : Gal(L/F) →* GL (Fin N) ℂ) (b : Fam F) : MatchesFrobeniusPowers (trc ρ) b ↔
    ∀ᶠ v in cofinite, ∀ σ, FrobOver L v σ → b v = (ρ σ).val.charpoly.roots :=
  ⟨fun h => h.mono fun v a σ hσ => AutomorphicRepresentationsGL.psum_inj fun k => (a σ hσ k).symm.trans (repTrace_pow_eq_sum_roots ρ σ k),
    fun h => h.mono fun v a σ hσ k => by rw [a σ hσ, repTrace_pow_eq_sum_roots]⟩

theorem matches_dual_rank_finOrd [IsGalois F L] (N : ℕ) (ρ : Gal(L/F) →* GL (Fin N) ℂ) (b : Fam F) (h : MatchesFrobeniusPowers (trc ρ) b) :
    MatchesFrobeniusPowers (fun g => trc ρ g⁻¹) (dual b) ∧ Rank b N ∧ FinOrd b := by
  have hn : ∀ σ : Gal(L/F), σ ^ Nat.card Gal(L/F) = 1 := fun σ => pow_card_eq_one'
  have pos : 0 < Nat.card Gal(L/F) := Nat.card_pos
  refine ⟨h.mono fun v a σ hσ k => ?_, h.mono fun v a => ?_, Nat.card Gal(L/F), pos, h.mono fun v a => ?_⟩
  · have hz := finOrdAt ρ (b v) σ (a σ hσ) (hn σ)
    obtain ⟨m, hm⟩ : ∃ m, Nat.card Gal(L/F) = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos pos).symm⟩
    have e : (σ ^ k)⁻¹ = σ ^ (m * k) := by
      refine inv_eq_of_mul_eq_one_left ?_
      rw [← pow_add, ← Nat.succ_mul, Nat.succ_eq_add_one, ← hm, pow_mul, hn, one_pow]
    show trc ρ (σ ^ k)⁻¹ = _
    rw [e, a σ hσ (m * k)]
    simp only [dual, Multiset.map_map, Function.comp_def]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun z hzz => ?_)
    have h1 : z ^ m * z = 1 := by rw [← pow_succ, ← hm]; exact hz z hzz
    rw [pow_mul, eq_inv_of_mul_eq_one_left h1]
  · obtain ⟨σ, hσ⟩ := frobEx (L := L) v
    have h0 := a σ hσ 0
    rw [pow_zero, repTrace_one] at h0
    simp only [pow_zero, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_one] at h0
    exact (Nat.cast_injective h0).symm
  · obtain ⟨σ, hσ⟩ := frobEx (L := L) v
    exact finOrdAt ρ (b v) σ (a σ hσ) (hn σ)

end TransferCuspidality.ClassFunctionFamilies

namespace TransferCuspidality
open ClassFunctionFamilies in
theorem classFunctionMatching₂ : ClassFunctionMatching := fun F L _ _ _ _ _ hG =>
  { frob := frobEx
    conj := frobConj'
    uniq := fun θ b b' h => ⟨fun h' => iso_of_matches h h', fun hi => (h.and hi).mono fun v ⟨a, e⟩ σ hσ k => by
      rw [← e]; exact a σ hσ k⟩
    add := fun θ θ' b b' h h' => (h.and h').mono fun v ⟨a, a'⟩ σ hσ k => by
      simp only [Pi.add_apply, Multiset.map_add, Multiset.sum_add, a σ hσ k, a' σ hσ k]
    mul := fun θ θ' b b' h h' => (h.and h').mono fun v ⟨a, a'⟩ σ hσ k => by
      simp only [Pi.mul_apply, tensorSatake]
      rw [pairsPow, a σ hσ k, a' σ hσ k]
    zero := Eventually.of_forall fun v σ hσ k => by simp
    one := Eventually.of_forall fun v σ hσ k => by simp [triv]
    ex := exFam
    roots := rootsIff
    du := matches_dual_rank_finOrd
    conjugation₂ := fun θ b h x => h.mono fun v a σ hσ k => by
      show θ (x * σ ^ k * x⁻¹) = _
      rw [← conj_pow]
      exact a _ (frobConj v σ x hσ) k }
end TransferCuspidality
