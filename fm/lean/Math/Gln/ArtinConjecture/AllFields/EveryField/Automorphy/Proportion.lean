import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TowerAutomorphy
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.Descent
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.GroundField
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.Fields
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.Count
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.PotentialDiagonalisability
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.LocalPath
import Gln.ArtinConjecture.AllFields.EveryField.Assembly.Statement
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy
open ArtinSoluble ArtinSoluble.L NumberField
variable {p : ℕ} [Fact p.Prime] 

theorem proportion (I : ∀ (p : ℕ) [Fact p.Prime], Input p) : Proportion := by
  intro K₀ _ Z
  obtain ⟨M, _, hM, l₀⟩ : ∃ (M : DworkFamily.St.Fld) (_ : NumberField M), Normal ℚ M ∧ K₀ ≤ M :=
    ⟨IntermediateField.normalClosure ℚ K₀ Qb, {}, normalClosure.normal ℚ K₀ Qb, K₀.le_normalClosure⟩
  obtain ⟨p₀, H⟩ := exists_ground M hM
  filter_upwards [Filter.eventually_ge_atTop p₀, Nat.cofinite_eq_atTop ▸ Z.eventually_cofinite_notMem] with p ge nZ hp
  have := Fact.mk hp
  obtain ⟨C, k, k', _, _, _, hk, su, le, ab, sp⟩ := H p ge Z nZ
  obtain ⟨ι, hι⟩ := exists_iota C.B
  have : NumberField ↥(K₀ ⊔ k') := {}
  refine ⟨k, k', M ⊔ k', ‹_›, ‹_›, ‹_›, ‹_›, towSetting hM le ab l₀, hk.base, ab,
    fun l m hl => degrees_of_split hl (fun e => nZ (e ▸ m)) ab (sp l m hl), fun N₀ => ?_⟩
  have p7 := C.B.seven_le
  obtain ⟨N, hN, gt, md⟩ := Nat.exists_prime_gt_modEq_one (k := p - 1) (N₀ + p) (by omega)
  obtain ⟨b, rfl⟩ := hN.odd_of_ne_two (by omega)
  refine ⟨_, by omega, hN, fun g₀ => ?_⟩
  have big : g₀ + 1 ≤ C.κ * (g₀ + 1) := Nat.le_mul_of_pos_left _ C.κ_pos
  let C' : Const p := { C with b, two_le := by omega, prime := hN, κ := C.κ * (g₀ + 1), κ_pos := by omega, dvd_κ := C.dvd_κ.mul_right _ }
  have hk' : IsGround C' k := { hk with }
  have lt : p < C'.N := show p < 2 * b + 1 by omega
  obtain ⟨w, hw, pa⟩ := path C' (plainPotentiallyDiagonalisable_holds₂ C')
  obtain ⟨Tw, eN, gap, δ, pos, ev⟩ := count hk' ((Nat.modEq_iff_dvd' (by omega)).1 md.symm) lt hw ι
  obtain ⟨e₀, ev⟩ := Filter.eventually_atTop.1 ev
  refine ⟨Tw, eN, Nat.le_of_succ_le_succ (big.trans gap), δ, pos, e₀ + 1, fun x hx => ?_⟩
  have e0 : (0 : ℝ) ≤ e₀ := e₀.cast_nonneg
  obtain ⟨fin, c⟩ := ev ⌈x⌉₊ (Nat.cast_le (α := ℝ).1 (by linarith [Nat.le_ceil x]))
  refine ⟨⌈x⌉₊, Nat.le_ceil x, by linarith [Nat.ceil_lt_add_one (a := x) (by linarith)],
    c.trans (Nat.cast_le.2 (Set.ncard_le_ncard ?_ (fin.subset fun _ h => h.1)))⟩
  rintro t ⟨m, r, el, pu, bc⟩
  have key (K : DworkFamily.St.Fld) [NumberField K] (h : k ≤ K) (a : k' ≤ K) (b : K ≤ M ⊔ k') := bc K h (matched (mid (I p)) hk' su lt hw pa hι el pu a b)
  exact ⟨m, key _ _ le_sup_right (sup_le_sup_right l₀ _), fun K _ h l => key K h l.1 l.2.1⟩

end ArtinAllFields.EF.EveryFieldAutomorphy
