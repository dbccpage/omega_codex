import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.GradedProjection
import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.TameInverse

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PP Classical PeriodBoundGradedLattices.Gr
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
namespace GB
open Sight Scale
variable {A : Arith} {dg : Degree A} {b : Base} {F : Fld} {W : BoundedHeightWordSystem dg b F} {W₀ : BoundedHeightWordSystem dg b Rat} {S : Sight b F} (V : LV W W₀ S)
  {ι : ExponentialSizeIndexSets b} {d : ∀ j, ι.ι j → ℕ} {ρ : RenamingFamily ι}
abbrev gU {F' : Fld} (W : BoundedHeightWordSystem dg b F') (d : ∀ j, ι.ι j → ℕ) (ρ : RenamingFamily ι) := um (W.L.U ι) (W.L.U ι) fun j => W.L.grV ι j (d j) (ρ j)
abbrev gF (d : ∀ j, ι.ι j → ℕ) (ρ : RenamingFamily ι) := (V.fr ι).comp (fm V fun j => W₀.L.grV ι j (d j) (ρ j))
theorem fib_one : Fib d 1 := fun _ _ _ _ => rfl
theorem graded_class_eq (f : Fib d ρ) {x : ∀ j, W.L.T ι j} (w : ∀ᶠ j in (b.U : Filter ℕ), A.Word (W.L.e (x j))) :
    Adm (k := amb V.fit ι) (fun j => redL (S.σ j) (grS (W := A.toLeveledPartitionPartyModel) (fun p => d j p.1) (fun p => ρ j p.1) (W.L.e (x j)))) ∧
    (V.rd ι).f ((gU W d ρ).f ((W.L.U ι).cls x)) =
      (V.Λ ι).cls fun j => redL (S.σ j) (grS (W := A.toLeveledPartitionPartyModel) (fun p => d j p.1) (fun p => ρ j p.1) (W.L.e (x j))) := by
  have := V.reduction_class₂ ι (fun j => (W.L.grV ι j (d j) (ρ j)).f (x j)) (w.mono fun j h => by rw [W.L.e_gr _ _ _ (f j)]; exact gr_word _ _ h)
  simp only [fun j => W.L.e_gr (d j) (ρ j) (x j) (f j)] at this
  rw [ultraproductMap_class]; exact this
theorem fr_gr (f : Fib d ρ) {x : ∀ j, MeanLengthFamily S.P (W₀.L.T ι) j} (w : ∀ j p, A.Word (W₀.L.e (x j p))) :
    Adm (k := amb V.fit ι) (fun j => Obj.plain (fam fun p => grS (W := A.toLeveledPartitionPartyModel) (d j) (ρ j) (un0 (W₀.L.e (x j p))))) ∧
    (gF V d ρ).f ((V.UF ι).cls x) = (V.Λ ι).cls fun j => Obj.plain (fam fun p => grS (W := A.toLeveledPartitionPartyModel) (d j) (ρ j) (un0 (W₀.L.e (x j p)))) := by
  have := V.fr_cls ι (fun j p => (W₀.L.grV ι j (d j) (ρ j)).f (x j p)) (.of_forall fun j p => by
    beta_reduce; rw [W₀.L.e_gr _ _ _ (f j)]; exact gr_word _ _ (w j p))
  have e : ∀ j p, un0 (W₀.L.e ((W₀.L.grV ι j (d j) (ρ j)).f (x j p))) = grS (W := A.toLeveledPartitionPartyModel) (d j) (ρ j) (un0 (W₀.L.e (x j p))) :=
    fun j p => (congrArg un0 (W₀.L.e_gr _ _ _ (f j))).trans (rationalDescent_graded (f j) _)
  simp only [e] at this
  exact ⟨this.1, (congrArg _ (ultraproductMap_class _ _ _ _)).trans this.2⟩
theorem twist (hB : BlkGoal) (h₀ : W₀.Laws) {y} (f : Fib d ρ) (h : (V.φ ι).In y) : (V.φ ι).In (fun p => W₀.L.gr d ρ (y p)) ∧ ∀ x,
    dist (V.red (W.L.gr d ρ x)) ((V.φ ι).fam fun p => W₀.L.gr d ρ (y p)) =
      dist (V.red (W.L.gr d 1 x)) ((V.φ ι).fam fun p => W₀.L.gr d 1 (y p)) := by
  obtain ⟨a, e⟩ := in_mv V _ (h₀.low_fibre₂ _ ι d ρ f) h
  obtain ⟨-, e'⟩ := in_mv V _ (h₀.low_fibre₂ _ ι d 1 fib_one) h
  obtain ⟨C, -, -, hC⟩ := hB dg
  have M := morLaws formLaws A
  have k : ∀ u c, val (((V.rd ι).comp (gU W d ρ)).f u ⊔ (gF V d ρ).f c) = val (((V.rd ι).comp (gU W d 1)).f u ⊔ (gF V d 1).f c) := fun u c => by
    obtain ⟨u, rfl, w⟩ := rep_w W u
    obtain ⟨c, rfl, w'⟩ := rep_f V c
    obtain ⟨a₁, e₁⟩ := graded_class_eq V f (.of_forall w)
    obtain ⟨a₂, e₂⟩ := graded_class_eq V (fib_one (d := d)) (.of_forall w)
    obtain ⟨a₃, e₃⟩ := fr_gr V f w'
    obtain ⟨a₄, e₄⟩ := fr_gr V (fib_one (d := d)) w'
    change val ((V.rd ι).f ((gU W d ρ).f _) ⊔ _) = val ((V.rd ι).f ((gU W d 1).f _) ⊔ _)
    rw [e₁, e₂, e₃, e₄, ← (V.Λ ι).cls_add _ _ a₁ a₃, ← (V.Λ ι).cls_add _ _ a₂ a₄]
    exact ((V.Λ ι).val_cls _ (a₁.add M a₃)).unique (((V.Λ ι).val_cls _ (a₂.add M a₄)).of_near ((a₁.sm.add a₃.sm).mu (2 * C))
      (.of_forall fun j => len_twist hC (f j) _ (w j) (fun p => Arith.word_map _ (w' j p)) _))
  refine ⟨a, fun x => ?_⟩
  have t : x ∈ St (⊤ : Sublattice _) := fun _ => ValLat.subset_cl _ trivial
  exact (congrArg _ e).trans ((le_antisymm (join₂ _ _ _ _ (fun u _ c => (k u c).le) t _) (join₂ _ _ _ _ (fun u _ c => (k u c).ge) t _)).trans
    (congrArg _ e').symm)

theorem grade (hC : CutGoal) (h₀ : W₀.Laws) {θ θ₀ : S.Mat ι ι} {y} (tθ : Sight.Tame θ) (tθ₀ : Sight.Tame θ₀) (bθ : Sight.Bd θ)
    (tri : ∀ᶠ j in (b.U : Filter ℕ), ∀ p, Tri (d j) (d j) (θ j p) (θ₀ j p)) (h : (V.φ ι).In y) (fx : ∀ p, W₀.L.gr d 1 (y p) = y p) {x}
    (hx : x ∈ W.K S.et ι) : dist (V.act θ₀ (V.red (W.L.gr d 1 x))) ((V.φ ι).fam y) ≤ dist (V.act θ (V.red x)) ((V.φ ι).fam y) := by
  obtain ⟨-, e⟩ := in_mv V _ (h₀.low_fibre₂ _ ι d 1 fib_one) h
  rw [← funext fx, LV.act, LV.act, dif_pos tθ, dif_pos tθ₀]
  refine ((congrArg _ e).trans_le (join₂ ((V.ac θ₀ tθ₀).comp ((V.rd ι).comp (gU W d 1))) ((V.ac θ tθ).comp (V.rd ι)) _ _ ?_ hx _)).trans
    (congrArg _ e).ge
  rintro _ ⟨x, a, rfl, hx⟩ c
  obtain ⟨c, rfl, w'⟩ := rep_f V c
  replace hx := hx.mono fun _ => mem_K W
  obtain ⟨-, -, K, h⟩ := head
  obtain ⟨Ta, ⟨C, H, Fl⟩, -⟩ := h A dg
  have C0 : 0 ≤ C := zero_le_one.trans H.one_le
  have M := morLaws formLaws A
  obtain ⟨c₁, bu⟩ := exists_eventually_size_bound W.small ι
  obtain ⟨a₁, e₁⟩ := graded_class_eq V (fib_one (d := d)) (hx.mono fun _ h => h.1)
  obtain ⟨a₂, e₂⟩ := V.reduction_class₂ ι x (hx.mono fun _ h => h.1)
  obtain ⟨a₃, e₃⟩ := fr_gr V (fib_one (d := d)) w'
  obtain ⟨a₄, e₄⟩ := V.ac_cls θ₀ θ₀ tθ₀ (bθ.imp fun _ k => (k.and tri).mono fun _ k p => up_diag (k.2 p) (k.1 p))
    (.of_eq (.of_forall fun _ _ => rfl)) _ a₁
  obtain ⟨a₅, e₅⟩ := V.ac_cls θ θ tθ bθ (.of_eq (.of_forall fun _ _ => rfl)) _ a₂
  change val ((V.ac θ₀ tθ₀).f ((V.rd ι).f ((gU W d 1).f _)) ⊔ (gF V d 1).f _) ≤ val ((V.ac θ tθ).f ((V.rd ι).f _) ⊔ (gF V d 1).f _)
  rw [e₁, e₂, e₃, e₄, e₅, ← (V.Λ ι).cls_add _ _ a₄ a₃, ← (V.Λ ι).cls_add _ _ a₅ a₃]
  obtain ⟨Ct, bt⟩ := bθ
  refine ((V.Λ ι).val_cls _ (a₄.add M a₃)).le ((V.Λ ι).val_cls _ (a₅.add M a₃))
    (((deep V ι).mul₀ (a + C * (2 * c₁) + (8 * c₁ + 6) * (C * (64 * c₁)))).add₀ ((adm V ι).er (abs_nonneg Ct) 1)) ?_
  filter_upwards [hx, bu, bt, tri] with j ⟨w, l⟩ q bt tri
  obtain ⟨d', hd, od, ct⟩ := hC (A := A) (d j)
  have eq : ∀ a a', d' a = d' a' ↔ d j a = d j a' := fun a a' => by simp only [le_antisymm_iff, od]
  have et := zero_le_one.trans (S.one_le_placeWeight j)
  let k := Nat.log 2 (card (ι.ι j)) + 1
  have e₀ : (fun p => bl d' (θ j p) 0) = θ₀ j := by
    ext p a b; simp [bl, (tri p a b).2, eq]
  have e₁ : (fun p => bl d' (θ j p) k) = θ j := by
    have : ∀ a, d' a / 2 ^ k = 0 := fun a => Nat.div_eq_of_lt ((hd a).trans (Nat.lt_pow_succ_log_self one_lt_two _))
    ext p a b; simp [bl, this]
  have st := fun p => dyadic_block_binary_digit_step (d := d') fun a b l => (tri p a b).1 (lt_of_not_ge fun g => l.not_ge ((od _ _).2 g))
  have ky := len_cuts (E := PeriodBoundGradedLattices.Gr.ev d' _) (E' := PeriodBoundGradedLattices.Gr.ev d' _)
    (M := fun i => realMatrixOfComplexFamily (fun p => bl d' (θ j p) i) * embM (S.σ j) (ι.ι j)) Ta H ((K _).pos _) numberFieldForm_coordProj_le
    (fun i x => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, embeddingMatrix_mulVec_coordProj]
      refine mulVec_coordProj (fun a b => ?_) _
      let φ : ℂ → ℝ := fun u => realMatrixOfComplexFamily (fun _ _ _ => u) a b
      have := congrArg φ (st a.2.1 i a.1 b.1).1
      rw [apply_ite φ, apply_ite φ, show φ 0 = 0 by simp [φ, realMatrixOfComplexFamily, realOrImaginaryPart]] at this
      convert this using 2 <;> rfl)
    (fun i x e => by
      rw [← mulVec_mulVec, ← mulVec_mulVec]
      refine mul_off (E := PeriodBoundGradedLattices.Gr.ev d' _ i) (fun a b n => ?_) (by rw [← embeddingMatrix_mulVec_coordProj, e, mulVec_zero])
      unfold realMatrixOfComplexFamily
      simp only [(st a.2.1 i a.1 b.1).2 n])
    (Z := fam fun p => grS (W := A.toLeveledPartitionPartyModel) (d j) 1 (un0 (W₀.L.e (c j p)))) (Word.pi fun p => gr_word _ _ (Arith.word_map _ (w' j p.1)))
    (fam_prj hd fun p => gr_prj _ _ fun _ _ => (eq _ _).2) w k (S.r j) (mul_nonneg (abs_nonneg Ct) et) fun v => by
      rw [e₁, ← mulVec_mulVec]
      refine ((K ℚ).real_bd _ _ (fun p v => (Ga.all_rel (Ga.rel_mono le_rfl (mul_le_mul_of_nonneg_right (le_abs_self Ct) et) (bt p)) v).trans_eq
        (by rw [one_mulVec]; rfl)) _).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
      linarith [(K _).le _ _ (S.places j) v, euclideanForm_nonneg (embM (S.σ j) (ι.ι j) *ᵥ v)]
  simp only [e₀, e₁] at ky
  have m := marg q (S.bud j) C0 (n := card (ι.ι j × B (F.L j) ⊕ ι.ι j × S.P j × Bool)) (by rw [card_sum, ← card_eq S]; omega)
  have lo := q.lower C0 (Fl _) _ (cuts_word (E := PeriodBoundGradedLattices.Gr.ev d' _) k w)
  have c0 : 0 ≤ c₁ := nonneg_of_mul_nonneg_left q.cH (one_pos.trans_le q.one)
  have hh : C * (2 * c₁ * (b.H₀ j * card (ι.ι j × B (F.L j)))) ≤ C * (2 * c₁ * (S.et j * card (ι.ι j × B (F.L j)))) := by
    gcongr; exact (S.et_ge j).1
  have := le_mu (card (ι.ι j × B (F.L j)))
  change ((ob _ _ (grS (W := A.toLeveledPartitionPartyModel) (fun p => d j p.1) 1 (W.L.e (x j)))).add _).len dg _ ≤ ((ob _ _ (W.L.e (x j))).add _).len dg _ + _
  rw [ct]
  unfold er
  change (4 * (k : ℝ) + 2) * _ ≤ _ at m
  rw [add_assoc, add_assoc] at ky
  exact le_trans ky (add_le_add le_rfl (by linarith))

end GB
end PeriodBoundConeSystems
