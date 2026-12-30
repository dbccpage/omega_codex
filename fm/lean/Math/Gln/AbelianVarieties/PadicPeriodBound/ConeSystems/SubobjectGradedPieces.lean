import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.ConeLatticeStatements
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.RationalLattice

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PP
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open Classical
variable {F k ι κ μ ν ν' B B' : Type} [Field F] [Field k] [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] [Fintype ν'] [Fintype B]
  [Fintype B'] {W : LeveledPartitionPartyModel F}
theorem rename_directSum (g) (x : ι → W.M.Sub Unit) : rn g (HarderNarasimhan.directSumSub x : W.M.Sub ι) = HarderNarasimhan.directSumSub fun s => rn g (x s) := by
  unfold rn; rw [subobjectDirectSum_eq_pi_map, subobjectDirectSum_eq_pi_map, Hom.app_map, Hom.app_pi]
theorem act_projection_apply (E : ι → Prop) (x : ι → W.M.W) (a) : act W.M.W (pj F E) x a = if E a then x a else 0 := by
  by_cases h : E a <;> simp [act_apply, pj, h, ite_smul]
def zr (W : LeveledPartitionPartyModel F) (E : ι → Prop) : W.M.Sub ι := Sub.comap (pj F E) ⊥
theorem mem_vanishingSub {E : ι → Prop} {x} : x ∈ (zr W E).1 ↔ ∀ a, E a → x a = 0 := by
  change act W.M.W _ x = 0 ↔ _
  simp [funext_iff, act_projection_apply]
theorem rename_vanishingSub (g) (E : ι → Prop) : rn g (zr W E) = zr W E := by unfold rn; rw [zr, Hom.app_comap, Hom.app_bot]
variable {d : ι → ℕ} {c : ℕ} {S S' : W.M.Sub ι} {ρ : ι → GG Name}
theorem mem_gradedPiece {y} : y ∈ (pc d c S).1 ↔ ∃ x ∈ S.1, (∀ a, d a < c → x a = 0) ∧ ∀ a, y a = if d a = c then x a else 0 :=
  ⟨fun ⟨x, h, e⟩ => ⟨x, h.1, mem_vanishingSub.1 h.2, fun a => by rw [← e, act_projection_apply]; congr⟩,
    fun ⟨x, h, h', e⟩ => ⟨x, ⟨h, mem_vanishingSub.2 h'⟩, funext fun a => by rw [e, act_projection_apply]; congr⟩⟩
theorem rename_gradedPiece (g) : rn g (pc d c S) = pc d c (rn g S) := by unfold rn; rw [pc, pc, Hom.app_map, Hom.app_inf, Hom.app_comap, Hom.app_bot]
theorem graded_piece_mono (h : S ≤ S') : pc d c S ≤ pc d c S' := Sub.map_mono _ (inf_le_inf_right _ h)
theorem graded_piece_le_vanishing : pc d c S ≤ zr W (d · ≠ c) := fun _ h => let ⟨_, _, _, e⟩ := mem_gradedPiece.1 h; mem_vanishingSub.2 fun a n => (e a).trans (if_neg n)
theorem le_gradedPiece₂ (h : S' ≤ S) (h' : S' ≤ zr W (d · ≠ c)) : S' ≤ pc d c S := fun x hx =>
  mem_gradedPiece.2 ⟨x, h hx, fun a l => mem_vanishingSub.1 (h' hx) a l.ne, fun a => by split_ifs with e; exacts [rfl, mem_vanishingSub.1 (h' hx) a e]⟩
theorem graded_mono₂ (h : S ≤ S') : grS d ρ S ≤ grS d ρ S' := iSup_mono fun _ => Hom.mono _ (graded_piece_mono h)
theorem le_grS (a) : rn (ρ a) (pc d (d a) S) ≤ grS d ρ S := le_iSup (fun a => rn (ρ a) (pc d (d a) S)) a
theorem rn_grS (g g') : rn g (grS d ρ (rn g' S)) = grS d (fun a => g * ρ a * g') S := by
  refine ((W.act.orderIso g ι).map_iSup _).trans (iSup_congr fun a => ?_)
  rw [← rename_gradedPiece, rn, rn, rn, W.act.mul, W.act.mul]; rfl
theorem grS_congr {d' : ι → ℕ} (h : ∀ a a', d' a ≤ d' a' ↔ d a ≤ d a') : grS d' ρ S = grS d ρ S := iSup_congr fun a => by
  have e : (fun x => d' x < d' a) = fun x => d x < d a := funext fun x => by simp only [← not_le, h]
  have e' : (fun x => d' x = d' a) = fun x => d x = d a := funext fun x => by simp only [le_antisymm_iff, h]
  rw [pc, pc, e, e']
theorem length_gradedSubobject (h : ∀ a a', d a = d a' → ρ a = ρ a') : lg (grS d ρ S) = lg S := by
  have key : ∀ n, lg (⨆ a : {a // d a < n}, rn (ρ a) (pc d (d a) S)) + lg (S ⊓ zr W (d · < n)) = lg S := by
    intro n
    induction n with
    | zero =>
      haveI : IsEmpty {a // d a < 0} := ⟨fun a => Nat.not_lt_zero _ a.2⟩
      rw [iSup_of_empty, length_bot₂, zero_add, inf_eq_left.2 fun _ _ => mem_vanishingSub.2 fun _ h => absurd h (Nat.not_lt_zero _)]
    | succ n ih =>
      have e : S ⊓ zr W (d · < n) ⊓ zr W (d · = n) = S ⊓ zr W (d · < n + 1) := Sub.ext fun x => by
        simp only [Sub.coe_inf, Submodule.mem_inf, mem_vanishingSub, Nat.lt_succ_iff_lt_or_eq, or_imp, forall_and, and_assoc]
      have l : lg (S ⊓ zr W (d · < n)) = lg (pc d n S) + lg (S ⊓ zr W (d · < n + 1)) := e ▸ length_eq_map_add_ker _ _
      obtain ⟨g, hg⟩ : ∃ g, ∀ a, d a = n → ρ a = g := by
        by_cases x : ∃ a, d a = n
        · exact ⟨ρ x.choose, fun a e => h _ _ (e.trans x.choose_spec.symm)⟩
        · exact ⟨1, fun a e => (x ⟨a, e⟩).elim⟩
      have z : rn g (pc d n S) ≤ zr W (d · ≠ n) := rename_gradedPiece (S := S) g ▸ graded_piece_le_vanishing
      have m := length_modular₂ (⨆ a : {a // d a < n}, rn (ρ a) (pc d (d a) S)) (rn g (pc d n S))
      have i : (⨆ a : {a // d a < n}, rn (ρ a) (pc d (d a) S)) ≤ zr W (d · = n) := iSup_le fun a => by
        rw [rename_gradedPiece]; exact fun x hx => mem_vanishingSub.2 fun i e => mem_vanishingSub.1 (graded_piece_le_vanishing hx) i (e ▸ a.2.ne')
      rw [le_bot_iff.1 ((inf_le_inf i z).trans fun x hx => funext fun a =>
        (Classical.em (d a = n)).elim (mem_vanishingSub.1 hx.1 a) (mem_vanishingSub.1 hx.2 a)), length_bot₂, W.act_length] at m
      have u : (⨆ a : {a // d a < n + 1}, rn (ρ a) (pc d (d a) S)) =
          (⨆ a : {a // d a < n}, rn (ρ a) (pc d (d a) S)) ⊔ rn g (pc d n S) := by
        refine le_antisymm (iSup_le fun a => ?_) (sup_le (iSup_le fun a => le_iSup_of_le ⟨a, a.2.trans n.lt_succ_self⟩ le_rfl) ?_)
        · rcases Nat.lt_succ_iff_lt_or_eq.1 a.2 with l | l
          · exact le_sup_of_le_left (le_iSup_of_le ⟨a, l⟩ le_rfl)
          · rw [hg _ l, l]; exact le_sup_right
        · by_cases x : ∃ a, d a = n
          · obtain ⟨a, e⟩ := x
            exact le_iSup_of_le ⟨a, e ▸ n.lt_succ_self⟩ (by rw [hg _ e, e])
          · exact (z.trans fun y hy => funext fun a => mem_vanishingSub.1 hy a fun e => x ⟨a, e⟩ : _ ≤ ⊥).trans bot_le
      rw [u]; linarith
  have b : ∀ a, d a < Finset.univ.sup d + 1 := fun a => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ a))
  have := key (Finset.univ.sup d + 1)
  rw [le_bot_iff.1 (inf_le_right.trans fun x hx => funext fun a => mem_vanishingSub.1 hx a (b a) : S ⊓ _ ≤ ⊥), length_bot₂, add_zero] at this
  rw [← this]
  exact congrArg _ (le_antisymm (iSup_le fun a => le_iSup_of_le ⟨a, b a⟩ le_rfl) (iSup_le fun a => le_grS a.1))
theorem graded_piece_map_le_of_triangular {d' : κ → ℕ} {t t₀ : Matrix κ ι F} (h : Tri d' d t t₀) : (pc d c S).map t₀ ≤ pc d' c (S.map t : W.M.Sub κ) := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, hx, z, e⟩ := mem_gradedPiece.1 hy
  have z' : ∀ a b, d' a ≤ c → (d b ≠ c ∨ d' a < c) → t a b • x b = 0 := fun a b l n => by
    by_cases u : d b < c
    · rw [z b u, _root_.smul_zero]
    · rw [(h a b).1 (by omega), zero_smul]
  refine mem_gradedPiece.2 ⟨_, ⟨x, hx, rfl⟩, fun a l => Finset.sum_eq_zero fun b _ => z' a b l.le (.inr l), fun a => ?_⟩
  rw [act_apply, act_apply]
  split_ifs with u
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [e, (h a b).2, u]
    by_cases v : d b = c
    · rw [if_pos v, if_pos v.symm]
    · rw [if_neg v, _root_.smul_zero, z' a b u.le (.inl v)]
  · refine Finset.sum_eq_zero fun b _ => ?_
    rw [e, (h a b).2]
    by_cases v : d b = c
    · rw [if_neg (v ▸ u), zero_smul]
    · rw [if_neg v, _root_.smul_zero]
theorem graded_map_le {d' : κ → ℕ} {ρ' : κ → GG Name} {t t₀ : Matrix κ ι F} (f : ∀ a a', d a = d a' → ρ a = ρ a') (h : Tri d' d t t₀)
    (r : ∀ a' a, t₀ a' a ≠ 0 → ρ' a' = ρ a) : (grS d ρ S).map t₀ ≤ grS d' ρ' (S.map t : W.M.Sub κ) := by
  refine Sub.map_le_iff.2 (iSup_le fun a => Sub.map_le_iff.1 ?_)
  rw [← Hom.app_map]
  by_cases x : ∃ a' b, t₀ a' b ≠ 0 ∧ d b = d a
  · obtain ⟨a', b, n, e⟩ := x
    have u : d' a' = d a := by_contra fun u => n (by rw [(h a' b).2, e, if_neg u])
    rw [← f _ _ e, ← r _ _ n, ← u]
    exact (Hom.mono _ (graded_piece_map_le_of_triangular h)).trans (le_grS a')
  · have : (pc d (d a) S).map t₀ ≤ (⊥ : W.M.Sub κ) := by
      rintro _ ⟨y, hy, rfl⟩
      refine funext fun a' => Finset.sum_eq_zero fun b _ => ?_
      by_cases v : d b = d a
      · rw [(by_contra fun n => x ⟨a', b, n, v⟩ : t₀ a' b = 0), zero_smul]
      · rw [mem_vanishingSub.1 (graded_piece_le_vanishing hy) b v, _root_.smul_zero]
    rw [le_bot_iff.1 this, Hom.app_bot]; exact bot_le
theorem graded_mul_le_graded_graded {d' : ι → ℕ} {ρ' : ι → GG Name} (h : ∀ a a', d a = d a' → d' a = d' a') :
    grS d (ρ' * ρ) S ≤ grS d' ρ' (grS d ρ S) := iSup_le fun a => by
  refine le_trans ?_ (le_grS a)
  rw [Pi.mul_apply, rn, W.act.mul]
  refine Hom.mono _ (le_gradedPiece₂ (le_grS a) ?_)
  rw [show (W.act.hom (ρ a)).app ι _ = _ from rename_gradedPiece _]
  exact fun x hx => mem_vanishingSub.2 fun i n => mem_vanishingSub.1 (graded_piece_le_vanishing hx) i fun e => n (h _ _ e)
theorem graded_directSum_le (f : ∀ a a', d a = d a' → ρ a = ρ a') (z : ι → W.M.Sub Unit) :
    grS d ρ (HarderNarasimhan.directSumSub z : W.M.Sub ι) ≤ HarderNarasimhan.directSumSub fun a => rn (ρ a) (z a) := iSup_le fun a => by
  rw [rename_gradedPiece, rename_directSum]
  intro y hy
  obtain ⟨x, hx, -, e⟩ := mem_gradedPiece.1 hy
  refine mem_subobjectDirectSum_iff.2 fun i => ?_
  rw [e]; split_ifs with u
  exacts [f _ _ u ▸ mem_subobjectDirectSum_iff.1 hx i, Submodule.zero_mem _]
omit [Fintype ι] [Fintype κ] in
theorem FieldMatrixRepresentation.tri (r : FieldMatrixRepresentation F k) {d' : κ → ℕ} {t t₀ : Matrix κ ι k} (h : Tri d' d t t₀) :
    Tri (fun p => d' p.1) (fun p => d p.1) (r.m t) (r.m t₀) := fun a b =>
  ⟨fun l => by simp [FieldMatrixRepresentation.m, (h _ _).1 l], by rw [FieldMatrixRepresentation.m, (h _ _).2]; split_ifs <;> simp [FieldMatrixRepresentation.m]⟩

end PeriodBoundConeSystems
