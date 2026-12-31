import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.IndexMap.ColumnAtoms
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.LongMap.SmallColumnMultiples

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc
open MumfordTateTateForms (slotwiseTensorAction)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
open JetTheory (NameSampleSpace Ren coord iv nm Loc)
open Ca
namespace Cx
omit [Fact l.Prime]
variable {v : Win c.F} {N : ℕ → ℕ} {σ : Type} [Fintype σ]
variable (H : c.Regs) (I : c.WindowInRange v)
include H I
theorem small_column_multiples_keep_atoms : SmallColumnMultiplesKeepAtoms v := fun N y₀ b₀ i B₀ hb d q => by
  let x := fun j (α : y₀.σ g δ) => b₀ j (y₀.at _ α) ((), Fin.ofNat _ i)
  obtain ⟨o, φ, a⟩ := exists_coefficient_ringEquiv (v := v)
  have U := fun (S : Type) [CommRing S] j => show IsUnit (Aff.map (Int.castRingHom S) (⟨1, b₀ j⟩ : c.LevelAffineMap j ℤ)) from (Aff.tr _).isUnit.map _
  let s : ∀ j, c.toRc.Co j := fun j => ((), Fin.ofNat _ i)
  let 𝓘 := fun j => insert (nm (c.μ () j) (c.nc j (s j))) (nms c j)
  let f : ℤ → ℤ → ℕ → y₀.σ g δ → NameSampleSpace → ℤ := fun u u' j α ω => -(((c.LetterResidueMap j (y₀.at _ α) ω + (u * x j α * c.ξ j (s j) ω : ℤ)).val % N j : ℕ) : ℤ) + u' * x j α * c.ξ j (s j) ω
  have dep : ∀ u u' j α, DependsOn (f u u' j α) (𝓘 j : Set Name) := fun u u' j α ω ω' e => by
    have e₁ := congrFun (coordinateVector_dependsOn_names j fun y m => e y (Finset.mem_insert_of_mem m)) (y₀.at _ α)
    have e₂ : c.ξ j (s j) ω = c.ξ j (s j) ω' := by simp only [Rc.ξ, iv, JetTheory.coord, e _ (Finset.mem_insert_self _ _)]
    simp only [f, e₂, show c.LetterResidueMap j _ ω = c.LetterResidueMap j _ ω' from e₁]
  have sm : ∀ u, ∀ u' ∈ ({0, 1} : Set ℤ), c.Sm' (c.sg fun _ => y₀.at _) (f u u') := fun u u' m => ⟨Rc.Adm.ad ⟨i + 1, .of_forall fun j => ⟨_, dep u u' j, fun r p n =>
    (Finset.mem_insert.1 n).elim (fun n => by
      have := congrArg (fun r : c.toRc.Co j => (r.2 : ℕ)) ((c.nc j).injective (congrArg Prod.snd n))
      exact absurd (this.trans_le (Nat.mod_le _ _)) (by omega)) (column_name_notMem_names j r)⟩⟩, by
    filter_upwards [N_bd (c := c), μ_LP (c := c.toRc), c.Q_top.eventually_ge_atTop (B₀ + 1)] with j b w t
    refine ⟨(Pi.linearIndependent_single_one _ ℤ).comp _ fun _ _ e => Subtype.ext (congrArg Prod.fst e), fun α => ⟨fun y => ?_, fun ω => ?_⟩⟩
    · refine le_trans ?_ (Nat.cast_le.2 (b.1.trans (LP_le b.1 (by omega))))
      rw [Rc.sg, Pi.single_apply]; split_ifs <;> simp
    have t₁ : (|x j α| + 1 : ℤ) ≤ c.LP 4 j := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast (Nat.succ_le_succ (hb _ _ _).1).trans
        (t.trans (Nat.le_self_pow (by have := c.lam_ge; omega) _))
    have t₂ : |c.ξ j (s j) ω| ≤ c.LP 4 j := (ξ_le j _ ω).trans (Nat.cast_le.2 (by simpa using (w _).2))
    have t₃ : |u'| ≤ 1 := by rcases m with rfl | rfl <;> simp
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, Nat.abs_cast, abs_mul, abs_mul, show c.LP 8 j = c.LP 4 j * c.LP 4 j by rw [← pow_add, ← add_mul], Nat.cast_mul]
    refine le_trans (add_le_add (Nat.cast_le.2 (((Nat.mod_le _ _).trans (ZMod.val_lt _).le).trans b.2.2)) (mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) t₃) t₂ (abs_nonneg _) (abs_nonneg _))) ?_
    nlinarith [Nat.cast_nonneg (α := ℤ) (c.LP 4 j)]⟩
  have e₀ : letterAtom v N y₀ = xa v (c.sg fun _ => y₀.at _) (f 0 0) := by simp only [f, zero_mul, Int.cast_zero, add_zero]; rfl
  have r : ∀ j u, ⇑(c.π j u⁻¹).1.symm = (c.π j u).1 := fun j u => by rw [map_inv]; rfl
  have k₀ : ∀ j u s ω, c.ξ j s ((c.π j u).1 ω) = c.ξ j s ω := fun j u s ω => by simp only [Rc.ξ, iv, JetTheory.coord, (c.π_eq j _ ω).2 _ (col_ne j s)]
  have row : ∀ (S : Type) [CommRing S] j α r, (Aff.map (Int.castRingHom S) (⟨1, b₀ j⟩ : c.LevelAffineMap j ℤ)).b (y₀.at _ α) r = if r = s j then (x j α : ℤ) else 0 := fun S _ j α r => by
    change ((b₀ j _ r : ℤ) : S) = _
    split_ifs with e
    exacts [e ▸ rfl, congrArg _ ((hb _ _ _).2 e)]
  have ra : ∀ (S : Type) [CommRing S] j, (Aff.map (Int.castRingHom S) (⟨1, b₀ j⟩ : c.LevelAffineMap j ℤ)).a = 1 := fun S _ j => Matrix.map_one _ Int.cast_zero Int.cast_one
  have e₁ : (fun j α => f 0 0 j α ∘ (c.π j (PeriodBoundGradedLattices.unitOrOne₂ (nA (Aff.map (Int.castRingHom _) (⟨1, b₀ j⟩ : c.LevelAffineMap j ℤ))))⁻¹).1.symm) = f 1 0 := funext₃ fun j α ω => by
    have := congrFun (c.π_eq j (PeriodBoundGradedLattices.unitOrOne₂ (nA (Aff.map (Int.castRingHom _) (⟨1, b₀ j⟩ : c.LevelAffineMap j ℤ)))) ω).1 (y₀.at _ α)
    rw [coe_toUnit_of_isUnit (a := nA _) ((U _ j).map nH)] at this
    simp only [f, r, Function.comp, zero_mul, Int.cast_zero, add_zero, one_mul, LetterResidueMap, this]
    simp [Aff.app, nA, ra, row, mulVec, dotProduct, Fintype.sum_prod_type, one_apply, s]
  refine (op_ind _ (a _ 0 (.of_forall (U K))).1 _).trans ?_
  rw [e₀]
  refine congrArg _ ((congrArg _ (rename_atomPoint H I (sm 0 0 (.inl rfl)) (fun j s => funext (k₀ j _ s)) (e₁ ▸ (sm 1 0 (.inl rfl)).1))).trans ?_)
  rw [e₁]
  refine Eq.trans (b := xa v (c.sg fun _ => y₀.at _) (f 1 1)) ((c.K.S.cp_iso (ν := o.ν) 1).1.injective ((a _ _ (.of_forall (U K))).2.symm.trans ?_)) ?_
  · have w : IsQuasiIsomorphism₂ (o.on (M := P v) fun j => tq v j (Aff.map (φ j).toRingHom (Aff.map (Int.castRingHom K) (⟨1, b₀ j⟩ : c.LevelAffineMap j ℤ)))) :=
      PeriodBoundConeSystems.IsQuasiIsomorphism₂.unit (.of_forall fun j => S.isUnit_blockSubst _ (isUnit_affineActionMatrix ((U K j).map _)))
    have := xa_op w (fun r l => (H.hon v I _ r l _ _ (sm 1 0 (.inl rfl))).2.aff o _ (fun j α => Pi.single (s j) (x j α)) _ _ (sm 1 1 (.inr rfl)) w (by
      filter_upwards [D₁_pos (c := c.toRc), c.Q_top.eventually_gt_atTop 0] with j d o' α
      refine ⟨funext fun _ => by simp [lin, f, Pi.single_apply], fun y => ?_⟩
      rw [vecMul_fromCols, show (fun y => ((c.sg (fun _ => y₀.at _) j α y : ℤ) : o.𝔞 j)) = Pi.single (y₀.at _ α) 1 from funext fun y => by simp [Rc.sg, Pi.single_apply],
        single_one_vecMul, single_one_vecMul]
      refine pow_eq_zero_of_le (Nat.mul_pos (pow_pos o' _) d) ((pow_one _).trans (sub_eq_zero.2 ?_))
      rcases y with y | y
      · change φ j _ = _; rw [ra]; simp [Rc.sg, Pi.single_apply, one_apply, eq_comm, apply_ite (φ j)]
      · change φ j _ = _; rw [row]; simp [Pi.single_apply, apply_ite (φ j)])) sm_unit
    rwa [pp, pt_unit, box_comm, box_zero, box_comm, box_zero] at this
  rw [atomPoint_eq_box_univ H I (sm 1 1 (.inr rfl)), atomPoint_eq_box_univ H I (sm 0 0 (.inl rfl))]
  refine congrArg _ ((rx H I (sm 0 0 (.inl rfl))).small _ (gen_of (sm 1 1 (.inr rfl))) fun α => squeeze_zero' (.of_forall fun j =>
    div_nonneg (JetTheory.H_nonneg _) (Real.log_natCast_nonneg _)) ?_ (log_τ (2 * (B₀ + 2) + 1)))
  filter_upwards [d, q, c.τ_pos] with j d q p
  refine div_le_div_of_nonneg_right (H_le_log ⟨𝓘 j, fun ω ω' e => congrArg₂ (· - ·) (dep 1 1 j _ e) (dep 0 0 j _ e)⟩ ?_) (Real.log_natCast_nonneg _)
  generalize hB : (B₀ + 2) * c.τ j ^ 2 = B
  have p₂ := pow_pos p 2
  refine (Set.ncard_le_ncard (t := (Finset.Icc (-B : ℤ) B).image ((N j : ℤ) * ·)) ?_).trans ?_
  · rintro _ ⟨ω, rfl⟩
    have N0 : 0 < N j := Nat.pos_of_dvd_of_pos d (NeZero.pos _)
    haveI : NeZero (N j) := ⟨N0.ne'⟩
    simp only [f, Pi.sub_apply, zero_mul, Int.cast_zero, add_zero, one_mul]
    have b := (ξ_le j (s j) ω).trans (Nat.cast_le.2 q)
    generalize c.ξ j (s j) ω = y, c.LetterResidueMap j _ ω = Z at b ⊢
    obtain ⟨w, e⟩ : (N j : ℤ) ∣ -(((Z + (x j α.1 * y : ℤ)).val % N j : ℕ) : ℤ) + x j α.1 * y - -((Z.val % N j : ℕ) : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by
      rw [← val_cast d, ← val_cast d]; simp only [Int.cast_sub, Int.cast_add, Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val, map_add, map_intCast]; ring)
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨w, Finset.mem_Icc.2 (abs_le.1 (le_of_mul_le_mul_left (a := (N j : ℤ)) ?_ (Nat.cast_pos.2 N0))), e.symm⟩)
    have b₁ := Nat.cast_lt (α := ℤ).2 (Nat.mod_lt (Z + (x j α.1 * y : ℤ)).val N0)
    have b₂ := Nat.cast_lt (α := ℤ).2 (Nat.mod_lt Z.val N0)
    have b₃ := abs_le.1 ((abs_mul _ _).trans_le (mul_le_mul (show |x j α.1| ≤ (B₀ : ℤ) by rw [Int.abs_eq_natAbs]; exact_mod_cast (hb _ _ _).1) b (abs_nonneg _) (Nat.cast_nonneg _)))
    have b₄ := Nat.cast_le (α := ℤ).2 (Nat.le_mul_of_pos_right (N j) p₂)
    rw [← Nat.abs_cast (R := ℤ) (N j), ← abs_mul, ← e, Nat.abs_cast, ← hB, abs_le]
    generalize (Z + _).val % N j = z₁, Z.val % N j = z₂ at b₁ b₂ ⊢
    push_cast at b₃ b₄ ⊢
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℤ) z₁, Nat.cast_nonneg (α := ℤ) z₂]
  · rw [Set.ncard_coe_finset]
    refine Finset.card_image_le.trans ?_
    rw [Int.card_Icc, add_mul, mul_assoc, hB]; omega
end Cx
theorem Ca.long_map_end_case : LongMapEndPart := fun _ _ _ _ _ => .of_forall fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z J S _ _ H sj _ => highLow_end_condition z J S (Cx.small_column_multiples_keep_atoms z.H z.I) H sj

end TranscendenceDegreeOne.E
