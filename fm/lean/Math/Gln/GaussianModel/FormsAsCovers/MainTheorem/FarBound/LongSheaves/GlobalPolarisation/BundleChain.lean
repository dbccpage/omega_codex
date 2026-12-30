import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.GlobalPolarisation.ContractedBandChain
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Bundle

noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Submodule Boxes

variable {K F P : Type} [OpField K] [OpField F] [Consts K F] {S : Surface K F P} {r j : ℕ} {D₀ : S.Excess} (B : Bundle S r D₀) {u v R D U V : P → ℝ} {x ξ : Fˣ}

theorem row_iter (mU : U ∈ S.cone) (mV : V ∈ S.cone) : ∀ (a b : ℕ) {D}, D ∈ S.cone →
    B.row (D + (a + b + r) • (U ⊔ V)) ≤ B.row (D + a • U + (b + r) • (U ⊔ V)) ⊔ B.row (D + b • V + (a + r) • (U ⊔ V))
  | 0, _, _, _ => le_sup_of_le_left B.congr
  | _ + 1, 0, _, _ => le_sup_of_le_right B.congr
  | a + 1, b + 1, _, m => (B.congr).trans <| (B.skoda (add_mem m (nsmul_mem (S.sup_mem mU mV) (a + b + 1))) mU mV).trans <| sup_le
    ((B.congr).trans <| (row_iter mU mV a (b + 1) (add_mem m mU)).trans <| sup_le_sup B.congr <| B.mono <| sub_nonneg.1 <| (sub_nonneg.2 (le_sup_left : U ≤ U ⊔ V)).trans_eq (by module))
    ((B.congr).trans <| (row_iter mU mV (a + 1) b (add_mem m mV)).trans <| sup_le_sup (B.mono <| sub_nonneg.1 <| (sub_nonneg.2 (le_sup_right : V ≤ U ⊔ V)).trans_eq (by module)) B.congr)

variable (S u x) in
structure IsScalar : Prop where
  central (a) : Commute x.1 a
  mem : u ∈ S.cone ∧ x.1 ∈ S.sec u
  inv_mem : -u ∈ S.cone ∧ x⁻¹.1 ∈ S.sec (-u)

theorem IsScalar.map_row (h : IsScalar S u x) (D) : ∀ n : ℕ, (B.row D).map (B.φ x ^ n) = B.row (D + n • u)
  | 0 => by simp [Module.End.one_eq_id]
  | n + 1 => by
    rw [pow_succ', ← Chain.map_map, h.map_row D n, succ_nsmul, ← add_assoc]
    exact (B.keeps _ h.2.1 h.2.2).antisymm fun w m => ⟨_, B.congr (by module) (B.keeps _ h.3.1 h.3.2 (mem_map_of_mem m)), by rw [← Module.End.mul_apply, ← map_mul]; simp⟩

variable (v R D) in
def twists (s : ℕ) : B.Sub := ⨆ n : ℕ, B.row (D + (s + r) • v⁺ + n • R⁺)

theorem row_le_twists {s} (n : ℕ) (l : U ≤ D + (s + r) • v⁺ + n • R⁺ := by exact le_of_eq (by module)) : B.row U ≤ twists B v R D s := le_iSup_of_le n (B.mono l)

theorem IsScalar.map_twists (h : IsScalar S u x) (s a : ℕ) : (twists B v R D s).map (B.φ x ^ a) = twists B v R (D + a • u) s :=
  (Submodule.map_iSup ..).trans (iSup_congr fun _ => (h.map_row ..).trans (congrArg _ (by module)))

variable [Limit.Divisors P] (h : IsBranch u v R j) (slow : IsScalar S u x) (fast : IsScalar S v ξ) (mR : R ∈ S.cone) (mD : D ∈ S.cone)

def IsBranch.onBundle : Chain B.N B.G where
  V := twists B v R D
  x := B.φ x
  ξ := B.φ ξ
  j := j
  mono _ _ _ := iSup_mono fun _ => B.mono (add_le_add (add_le_add le_rfl (nsmul_le_nsmul_left (posPart_nonneg v) (by omega))) le_rfl)
  injective := ((Module.End.isUnit_iff _).1 (x.isUnit.map B.φ)).1
  comm := (slow.central _).map _
  lower s := (slow.map_twists B _ 1).trans_le <| iSup_le fun n => row_le_twists B (n + 1) <| sub_nonneg.1 <| (sub_nonneg.2 (h.le.trans (le_posPart R))).trans_eq (by module)
  raise s := (fast.map_twists B _ 1).trans_le <| iSup_le fun n => row_le_twists B n <| sub_nonneg.1 <| (sub_nonneg.2 (le_posPart v)).trans_eq (by module)
  divide s t := B.G.eq_zero <| iSup_le fun n => by
    have iter := row_iter B (zero_mem _) fast.2.1 t s (add_mem mD (nsmul_mem (show R⁺ ∈ _ from S.sup_mem mR (zero_mem _)) n))
    rw [sup_comm 0, ← posPart_def] at iter
    rw [fast.map_twists]; exact (B.congr).trans (iter.trans (sup_le_sup (row_le_twists B n) (row_le_twists B n)))
  finite s := by
    obtain ⟨k, ge⟩ := h.ge
    have m := add_mem mD (nsmul_mem (show v⁺ ∈ _ from S.sup_mem fast.2.1 (zero_mem _)) (s + r))
    have : twists B v R D s ≤ twists B v R (D + 1 • u) (s + j) ⊔ B.row (D + (s + r) • v⁺ + (1 + r) • R⁺) := iSup_le fun n => by
      have iter := row_iter B mR (zero_mem _) 1 n m
      rw [← posPart_def] at iter
      exact (B.mono (add_le_add le_rfl (nsmul_le_nsmul_left (posPart_nonneg R) (by omega)))).trans
        (iter.trans (sup_le_sup (row_le_twists B (k + n + r) (sub_nonneg.1 ((sub_nonneg.2 ge).trans_eq (by module)))) B.congr))
    refine ne_top_of_le_ne_top (B.ne_top (add_mem m (nsmul_mem (S.sup_mem mR (zero_mem _)) (1 + r))) le_rfl ⊥) ((B.G.mono_left this).trans ?_)
    rw [← slow.map_twists, pow_one, sup_comm, B.G.sup_self]; exact B.G.anti_right bot_le

theorem IsBranch.onBundle_deep (a s : ℕ) : (h.onBundle B slow fast mR mD).deep a s ≤ twists B v R (D + a • R) s :=
  (slow.map_twists B (s + j * a) a).trans_le <| iSup_le fun n => row_le_twists B n <| sub_nonneg.1 <| (nsmul_nonneg (sub_nonneg.2 h.le) a).trans_eq (by module)

end FormsAsCovers.Summit.Far.Long
