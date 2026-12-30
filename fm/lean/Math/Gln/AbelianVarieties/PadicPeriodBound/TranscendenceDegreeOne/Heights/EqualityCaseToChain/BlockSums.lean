import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CarriersInCharts.JetsToModules
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.ProjectionsInCone

open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Fsp
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S De
open MumfordTateTateForms.N (mx Tri)
variable {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] {S : UltrafilterModuleSystem b R G} {ι o ν : ExponentialSizeIndexSets b}
local notation "𝓘" => ExponentialSizeIndexSets.mul (ExponentialSizeIndexSets.mul ι o) ν
theorem pl : S.DirectSumLaws := piecesStatement_holds _ _ _ S
def dg (ι o ν : ExponentialSizeIndexSets b) (j : ℕ) (x : ((ι.mul o).mul ν).ι j) : ℕ := equivFin ((ι.mul ν).ι j) (x.1.1, x.2)
theorem index_map_eq_iff_fst_fst_and_snd {j} {x x' : (𝓘).ι j} : dg ι o ν j x = dg ι o ν j x' ↔ x.1.1 = x'.1.1 ∧ x.2 = x'.2 :=
  Fin.val_inj.trans ((Equiv.apply_eq_iff_eq _).trans Prod.ext_iff)
variable (S) in
def tw (ρ : Rg G (ι.mul ν)) : S.X 𝓘 → S.X 𝓘 := S.gr (ι := 𝓘) (dg ι o ν) fun j x => ρ j (x.1.1, x.2)
variable (S ι o ν) in
def D : Set (S.X 𝓘) := {y | S.gr (dg ι o ν) 1 y = y}
variable {ρ ρ' : Rg G (ι.mul ν)} {y : S.X (ExponentialSizeIndexSets.mul (ExponentialSizeIndexSets.mul ι o) ν)}
theorem fb (ρ : Rg G (ι.mul ν)) : IsConstantOnFibres (ι := 𝓘) (dg ι o ν) fun j x => ρ j (x.1.1, x.2) := fun j _ _ h => congrArg (ρ j) (Prod.ext (index_map_eq_iff_fst_fst_and_snd.1 h).1 (index_map_eq_iff_fst_fst_and_snd.1 h).2)
theorem fb1 {ι : ExponentialSizeIndexSets b} (d) : IsConstantOnFibres (G := G) (ι := ι) d 1 := fun _ _ _ _ => rfl
theorem D_cl : IsClosed (D S ι o ν) := isClosed_eq (lw.gr_lip _ _).1.continuous continuous_id
theorem blockSet_isCone : IsClosedUnderAddSmul (D S ι o ν) := (lw.gr_tw _ _ (fb1 _)).1
theorem tw_iso (ρ : Rg G (ι.mul ν)) : IsoOn (D S ι o ν) (tw S ρ) := (lw.gr_tw _ _ (fb ρ)).2
theorem tw_tw (y : S.X 𝓘) : tw S ρ' (tw S ρ y) = tw S (ρ' * ρ) y := lw.gr_gr _ _ _ _ (fb _) (fb _) (fun _ _ _ h => h) y
theorem tw_mem (y : S.X 𝓘) : tw S ρ y ∈ D S ι o ν := (tw_tw (ρ' := 1) y).trans (by rw [one_mul])
theorem gr_eq (m : y ∈ D S ι o ν) (ρ : Rg G (ι.mul ν)) (d : ∀ j, (ι.mul ν).ι j → ℕ) (f : IsConstantOnFibres d ρ) :
    S.gr (ι := 𝓘) (fun j x => d j (x.1.1, x.2)) (fun j x => ρ j (x.1.1, x.2)) y = tw S ρ y := by
  have := lw.gr_gr (S := S) (ι := 𝓘) (dg ι o ν) (fun j x => d j (x.1.1, x.2)) 1 (fun j x => ρ j (x.1.1, x.2)) (fb1 _) (fun j _ _ h => f j _ _ h)
    (fun j _ _ h => congrArg (d j) (Prod.ext (index_map_eq_iff_fst_fst_and_snd.1 h).1 (index_map_eq_iff_fst_fst_and_snd.1 h).2)) y
  rwa [m, mul_one] at this
theorem tw_congr (h : ∀ᶠ j in (b.U : Filter ℕ), ∀ x, ρ j x = ρ' j x) (y : S.X 𝓘) : tw S ρ y = tw S ρ' y :=
  congrFun (lw.gr_congr _ _ _ _ (h.mono fun _ h => ⟨fun _ _ => .rfl, funext fun _ => h _⟩) (fb _) (fb _)) y
theorem rename_twist (g) (y : S.X 𝓘) : S.ren g (tw S ρ y) = tw S (fun j x => g j * ρ j x) y := by
  have := lw.grading_rename_compat (S := S) _ _ g (fun _ => 1) y (fb ρ)
  simp only [renaming_one_apply, mul_one] at this; exact this
theorem twist_rename (g) (y : S.X 𝓘) : tw S ρ (S.ren g y) = tw S (fun j x => ρ j x * g j) y := by
  have := lw.grading_rename_compat (S := S) _ _ (fun _ => 1) g y (fb ρ)
  simp only [renaming_one_apply, one_mul] at this; exact this
theorem tw_comm {g : ∀ j, G j} (h : ∀ᶠ j in (b.U : Filter ℕ), ∀ x, Commute (g j) (ρ j x)) (y : S.X 𝓘) : S.ren g (tw S ρ y) = tw S ρ (S.ren g y) := by
  rw [rename_twist, twist_rename]; exact tw_congr h y
theorem rename_mem₂ (g) (m : y ∈ D S ι o ν) : S.ren g y ∈ D S ι o ν :=
  (tw_comm (ρ := 1) (.of_forall fun _ _ => Commute.one_right _) y).symm.trans (congrArg _ m)
theorem exists_pieces_of_mem (m : y ∈ D S ι o ν) : ∃ y', S.IsDirectSumOfPieces y y' :=
  (pl.ex y (fun _ q => equivFin _ q) fun _ => Fin.val_injective.comp (Equiv.injective _)).2 ((gr_eq m 1 (fun _ x => equivFin _ x.2) (fb1 _)).trans m)
theorem mem_of {y'} (p : S.IsDirectSumOfPieces y y') {d : ∀ j, ι.ι j → ℕ} (i : ∀ j, Function.Injective (d j)) (h : S.gr (ι := 𝓘) (fun j x => d j x.1.1) 1 y = y) : y ∈ D S ι o ν := by
  have a := pl.gr (ι := ι.mul o) (fun j x => d j x.1.1) 1 y y' (fb1 _) p
  rw [h] at a
  refine dist_le_zero.1 ((pl.le _ _ _ _ 0 (pl.gr _ 1 y y' (fb1 _) p) p).1 (((pl.congr _ _ _ a).1 p).mono fun q e => dist_le_zero.2 ?_))
  have := lw.gr_gr (S := S) (ι := ι.mul o) (fun j x => d j x.1) (fun j x => dg ι o ν j (x, q j)) 1 1 (fb1 _) (fb1 _) (fun j _ _ h => index_map_eq_iff_fst_fst_and_snd.2 ⟨i j h, rfl⟩) (y' q)
  rw [mul_one] at this
  exact (congrArg _ e.symm).trans (this.trans e)
abbrev BlockPermutations (ι ν : ExponentialSizeIndexSets b) := ∀ j, ν.ι j → Equiv.Perm (ι.ι j)
def pe (o : ExponentialSizeIndexSets b) (e : BlockPermutations ι ν) (j : ℕ) : (𝓘).ι j ≃ (𝓘).ι j :=
  ⟨fun x => ((e j x.2 x.1.1, x.1.2), x.2), fun x => (((e j x.2).symm x.1.1, x.1.2), x.2), fun _ => by simp, fun _ => by simp⟩
variable (S) in
def pm (e : BlockPermutations ι ν) : S.X 𝓘 → S.X 𝓘 := S.op (ι := 𝓘) (κ := 𝓘) fun j => mx _ (pe o e j)
variable {e e' : BlockPermutations ι ν}
theorem isometry_blockPermute (e : BlockPermutations ι ν) : Iso (pm (o := o) S e) := (lw.op_iso _ (quasiInvertible_of_equiv _)).1
theorem block_perm_block_perm (y : S.X 𝓘) : pm S e' (pm S e y) = pm S (e' * e) y := mm _ _ y
theorem block_perm_congr (h : ∀ᶠ j in (b.U : Filter ℕ), ∀ q, e j q = e' j q) (y : S.X 𝓘) : pm S e y = pm S e' y :=
  congrFun (qC (quasiInvertible_of_equiv _) (h.mono fun j h => by simp only [pe, h])).2.symm y
theorem rename_blockPermute (g) (y : S.X 𝓘) : S.ren g (pm S e y) = pm S e (S.ren g y) := lw.rename_operator_comm _ _ (quasiInvertible_of_equiv _) y
theorem twist_permute_comm (m : y ∈ D S ι o ν) : tw S ρ (pm S e y) = pm S e (tw S (fun j x => ρ j (e j x.2 x.1, x.2)) y) := by
  have f : IsConstantOnFibres (ι := ι.mul ν) (fun j x => (equivFin ((ι.mul ν).ι j) (e j x.2 x.1, x.2) : ℕ)) fun j x => ρ j (e j x.2 x.1, x.2) :=
    fun _ _ _ h => congrArg _ ((Equiv.injective _) (Fin.val_injective h))
  rw [← gr_eq m _ _ f]
  refine lw.gr_op _ _ _ _ _ _ (fun j _ _ h => f j _ _ h) (fb ρ) (quasiInvertible_of_equiv _) (.of_forall fun j => ⟨fun a a' => ?_, fun a a' h => ?_⟩) y
  · by_cases h : a = pe o e j a'
    · subst h; exact ⟨fun l => absurd l (lt_irrefl _), (if_pos rfl).symm⟩
    · simp [mx, h]
  · obtain rfl : a = pe o e j a' := by_contra fun n => h (if_neg n)
    rfl
theorem block_perm_mem (m : y ∈ D S ι o ν) : pm S e y ∈ D S ι o ν := (twist_permute_comm (ρ := 1) m).trans (congrArg _ m)
theorem block_perm_pieces {y'} (p : S.IsDirectSumOfPieces y y') : S.IsDirectSumOfPieces (pm S e y) fun q => S.op (k1 o fun j => mx _ (e j (q j))) (y' q) := by
  have h : (fun j => mx (R j) (pe o e j)) = blockDiagonalFamily (ι := ι.mul o) (κ := ι.mul o) (ν := ν) fun j q => mx (R j) (e j q) ⊗ₖ (1 : Matrix (o.ι j) (o.ι j) (R j)) := by
    funext j; ext ⟨⟨a, a'⟩, q⟩ ⟨⟨x, x'⟩, q'⟩
    by_cases h : q = q' <;> by_cases h' : a' = x' <;> simp [mx, pe, blockDiagonal_apply, one_apply, h, h']
  have := pl.op _ y y' p (h ▸ quasiInvertible_of_equiv (S := S) (pe o e))
  rwa [← h] at this
theorem ev_all {F : Filter ℕ} {A : ℕ → Type} [∀ j, Nonempty (A j)] {P : ∀ j, A j → Prop} (h : ∀ f : ∀ j, A j, ∀ᶠ j in F, P j (f j)) : ∀ᶠ j in F, ∀ a, P j a :=
  (h fun j => epsilon fun a => ¬P j a).mono fun j p a => by_contra fun n => epsilon_spec (p := fun a => ¬P j a) ⟨a, n⟩ p

end TranscendenceDegreeOne.E.Fsp
