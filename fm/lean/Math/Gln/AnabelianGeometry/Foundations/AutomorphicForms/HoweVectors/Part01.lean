import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.LFunctions.RankinSelberg.Part03
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.HoweVectors.EntryBounds
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2

theorem hk_eq_self_of_right_invariant {G Om : Type} [Group G] [Field Om] (J : Subgroup G) (Y : Set G) (hY : ∀ h, h ∈ Y ↔ h ∈ J)
    (F : G → Om) (g : G) (hF : ∀ h ∈ J, F (g * h) = F g) : DoubleCosetMass.hk J Y F g = F g := by
  have e : ∀ c : G ⧸ J, Quotient.out c ∈ J ↔ c = ((1 : G) : G ⧸ J) := fun c => by
    conv_rhs => rw [← QuotientGroup.out_eq' c, eq_comm, QuotientGroup.eq]
    simp
  unfold DoubleCosetMass.hk
  simp only [hY, e]
  rw [finsum_eq_single _ ((1 : G) : G ⧸ J) (fun c hc => by simp [hc])]
  simp only [finsum_true, eq_self]
  exact hF _ ((e _).2 rfl)

theorem congruent_zero_of_congruent {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {V : P ka K} {n : ℤ} (hn : 0 ≤ n)
    {h : GL (Fin k) K} (hh : Cong V n h) : Cong V 0 h := by
  refine ⟨hh.1, fun t ht i j => (hh.2 t ht i j).trans ?_⟩
  lift n to ℕ using hn
  rw [zpow_zero, zpow_natCast]
  exact pow_le_one' ht.1.le _

theorem localHoweMean_of_iwasawa_of_howeVectors : Lo.IwasawaCartanDecomposition → Lo.HoweSubgroupProperties → G0 → G1 → LevelOffBadSetForLocalGroups → LC := by
  intro _ hH h0 h1 hL ka K Om _ _ _ _ gen K0 om ψ k fr pi S m N hpi hm hN hS hC
  have hg : ∀ (z : P ka K) (h h' : GL (Fin (k + 1)) K), Lo.InHoweSubgroup z.1 (pi z) m h → Lo.InHoweSubgroup z.1 (pi z) m h' →
      Lo.InHoweSubgroup z.1 (pi z) m (h * h'⁻¹) := fun z h h' a b => by
    obtain ⟨ψ', f, -⟩ := ((h1 ka K Om gen K0 om ψ k fr).1 z (pi z) (hpi z)).2
    exact ((hH K z.1 (pi z) Om ψ' k f m hm).1 h h' a b).1
  have hi : ∀ (z : P ka K) (h : GL (Fin (k + 1)) K), Lo.InHoweSubgroup z.1 (pi z) m h → Lo.InHoweSubgroup z.1 (pi z) m h⁻¹ := fun z h a => by
    simpa using hg z 1 h (one_mem_howeGroup _ _ _) a
  let H : P ka K → Subgroup (GL (Fin (k + 1)) K) := fun z =>
    { carrier := {h | Lo.InHoweSubgroup z.1 (pi z) m h}
      one_mem' := one_mem_howeGroup _ _ _
      inv_mem' := fun a => hi z _ a
      mul_mem' := fun {x y} a b => by
        have := hg z x y⁻¹ a (hi z _ b)
        rw [inv_inv] at this
        exact this }
  obtain ⟨c, hc, hF⟩ := hL ka K Om gen K0 om ψ k fr pi S N H hpi hN.1 (fun z hz => ⟨hC z hz,
    ((pi z : K) ^ (-((2 * m * k : ℕ) : ℤ)))⁻¹, inv_ne_zero (zpow_ne_zero _ (pi z).ne_zero), fun h hh i j => by
      have := howeGroup_entry_divisible (hpi z) hh i j
      rw [Lo.IsDivisibleByUniformizerPow, div_eq_inv_mul] at this
      exact this⟩)
  refine ⟨c, hc, fun d F hA hU hW hf => ?_⟩
  have hJ := ((h0 ka K Om gen K0 om ψ (k + 1) fr).2.2 N hN.1).1
  rw [hF d F hA hU (fun g ag z hz => ⟨fun h => by
    obtain ⟨n, x, a, b, e⟩ := (hW g ag z hz).1 h
    exact ⟨n, x, b, a, e⟩, (hW g ag z hz).2⟩) hf]
  congr 1
  refine finsum_congr fun a => finsum_congr fun _ => ?_
  congr 1
  refine hk_eq_self_of_right_invariant _ _ (fun h => ?_) F _ (fun h hh => ?_)
  · rw [hJ]
    refine ⟨fun hh V => ?_, fun hh => ⟨fun V => congruent_zero_of_congruent (hN.1 V) (hh V), fun z _ => hh z⟩⟩
    by_cases hV : V ∈ S
    · exact hh.2 V hV
    · rw [hS V hV]; exact hh.1 V
  · have := hA.2 _ (adelic_torus_power pi a) 1 (one_mem _) h ((hJ h).1 hh)
    rwa [show (cst 1 : Fam ka K (k + 1)) = 1 from rfl, one_mul] at this

end PadicSections.G.FunctionFieldLanglands.B2
