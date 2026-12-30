import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Reduction.Grading
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Reduction.GradedIsometry
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Reduction.Pieces
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Truncation.GradedWords

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open PP PeriodBoundGradedLattices PeriodBoundConeSystems.GB Scale PeriodBoundConeSystems.Sight TruncationEvaluationBound Ct
namespace ReductionNearSupport
variable {A : Arith} {dg : Degree A} {b : Base} {F : Fld} {W : BoundedHeightWordSystem dg b F} {W₀ : BoundedHeightWordSystem dg b PeriodBoundConeSystems.Rat} {S : PeriodBoundConeSystems.Sight b F} (V : LV W W₀ S) {ι κ : ExponentialSizeIndexSets b}
theorem near_sup {j} (E : κ.ι j → ι.ι j → Prop) {t : S.P j → Matrix (κ.ι j) (ι.ι j) ℂ} (h : ∀ p a' a, t p a' a ≠ 0 → E a' a) (c) :
    ∃ θ : Matrix _ _ (F.L j), (∀ a' a, θ a' a ≠ 0 → E a' a) ∧ ∀ p, Up 0 c (t p - θ.map (S.σ j p)) := by
  let U : Submodule (F.L j) (Matrix (κ.ι j) (ι.ι j) (F.L j)) := ⟨⟨⟨{θ | ∀ a' a, ¬E a' a → θ a' a = 0}, fun x y a' a n => by simp [x _ _ n, y _ _ n]⟩,
    fun _ _ _ => rfl⟩, fun _ _ x a' a n => by simp [x _ _ n]⟩
  refine (near_mat (S.places j) U (fun p => ?_) c).imp fun θ k => ⟨fun a' a => not_imp_comm.1 (k.1 a' a), k.2⟩
  rw [matrix_eq_sum_single (t p)]
  refine sum_mem fun a' _ => sum_mem fun a _ => ?_
  by_cases z : t p a' a = 0
  · simp [z]
  · rw [← mul_one (t p a' a), ← smul_eq_mul, ← smul_single]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨single a' a 1, fun x y n => single_apply_of_ne _ _ _ _ _ fun e => n (e.1 ▸ e.2 ▸ h p a' a z), by simp⟩)
variable {V}
theorem off_of {t t' : S.Mat κ ι} (k : ∀ᶠ j in (b.U : Filter ℕ), ∀ p, Up 0 (-S.r j) (t j p - t' j p)) : Off t t' :=
  ⟨0, fun _ p => k.mono fun j k q => Ga.rel_mono (mul_pos p (ι.pos j)).le (by simp) (k q)⟩
theorem act_rat (a : V.LawsA) {t : S.Mat κ ι} {θ : Mat F.L κ ι} (h : Sight.Tame t) (o : Off t fun j p => (θ j).map (S.σ j p)) :
    IsQuasiIsomorphism₂ θ ∧ ∀ x, V.act t (V.red x) = V.red (W.S.op θ x) := ⟨(h.off o).qi, fun x => by rw [← a.act_off _ _ h o, a.act_red _ (h.off o)]⟩
theorem act_one (y : V.Y ι) : V.act (fun _ _ => 1) y = y := by
  rw [Ga.act_eq Sight.Tame.one]
  exact Ga.fil_ext _ (identityValuationMap _) (cls_ind _ fun X x => ((V.ac_cls _ _ _ Sight.Bd.one Ga.off_refl X x).2.trans
    (Ga.cls_one (fun s => ((head.2.2.2 A dg).2.2 s).2) V.Λ x)).le) y
theorem up_blk {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq ι] [DecidableEq ν] {t : ν → Matrix κ ι ℂ} {h} (u : ∀ q, Up 0 h (t q)) :
    Up 0 h (blockDiagonal t) := Ga.rel_all fun v => by
  rw [one_mulVec, MumfordTateTateForms.N.n2, MumfordTateTateForms.N.n2, sum_prod_type_right, sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  have := Ga.all_rel (u q) fun i => v (i, q)
  rw [one_mulVec] at this
  simpa [mulVec, dotProduct, sum_prod_type, blockDiagonal_apply, MumfordTateTateForms.N.n2] using this
theorem moduleReduction_of_limitLaws (hI : ModuleSystemIntoStatement) (hP : DirectSumPiecesStatement) (hD : GradingProjectionStatement) (hL : LimitLawsStatement) : FourthFoundationStatement := by
  intro A dg b F W m h W₀ S V c _ a hc
  have I := hI _ _ _ m.ms
  have inv : ∀ {ι κ} {t : S.Mat κ ι}, Sight.Tame t → ∃ u, Sight.Tame u ∧ (∀ y, V.act u (V.act t y) = y) ∧ ∀ y, V.act t (V.act u y) = y := fun tt =>
    let ⟨u, tu, o, o'⟩ := tt.inv
    ⟨u, tu, fun y => by rw [← a.act_mul _ _ tu tt, a.act_off _ _ Sight.Tame.one o, act_one],
      fun y => by rw [← a.act_mul _ _ tt tu, a.act_off _ _ Sight.Tame.one o', act_one]⟩
  refine ⟨fun {ι κ} 𝒱 x y g t t' i mn tt o k => ?_, fun _ => LengthPreservingMonotoneMap.smul _ _, act_one, fun t tt y => let ⟨_, _, _, e⟩ := inv tt; ⟨_, e y⟩,
    fun {ι} g g' y => ⟨?_, ?_⟩, fun {ι κ} g t y tt => ?_, fun ι ν ρ => hc ι ν ρ ▸ LengthPreservingMonotoneMap.iso (copy_inf₂ V ρ), fun {ι ν} ρ g g' y => ?_,
    fun {ι ν ν'} ρ ρ' t x κ s tt ts k => ?_, fun {ι ι' κ ν} t t' s s' x x' y y' e ts _ ts' _ k p p' => ?_, fun {ι ι' κ} d d' e t t' s x x' k k' => ?_,
    fun _ _ _ _ a₁ a₂ a₃ a₄ _ a₅ _ => grade V a₁ a₂ a₃ a₄ a₅, fun {ι κ} c t tt f x hx x' hx' y hy y' hy' e e' => ?_⟩
  · obtain ⟨θ, e⟩ := Wb.ev_choice (k.mono fun j k => near_mat (S.places j) (Submodule.span _ {θ | (g j, θ) ∈ 𝒱 j}) (fun p => Submodule.span_mono
      (by rintro _ ⟨θ, m, e⟩; exact ⟨θ, Submodule.subset_span m, e⟩) (k p)) (-S.r j))
    obtain ⟨q, z⟩ := act_rat a tt (o.trans (off_of (e.mono fun _ e => e.2)))
    rw [a.rename_reduction_comm, z]
    exact congrArg _ (I.eq _ x y g θ (I.mono _ 𝒱.sp _ _ i (.of_forall fun _ => le_rfl)) (e.mono fun _ e => e.1) q mn)
  · refine Ga.fil_ext _ ((V.rv ι g).comp (V.rv ι g')) (cls_ind _ fun X x => le_of_eq ?_) y
    change _ = (V.rv ι g).f ((V.rv ι g').f _)
    rw [V.renameMap_class _ _ _ x, V.renameMap_class _ _ _ x, V.renameMap_class _ _ _ (x.admissible_relabel g')]
    exact congrArg _ (funext fun j => congrArg (X j).on (A.act.mul _ _ _ _))
  · exact Ga.fil_ext _ (identityValuationMap _) (cls_ind _ fun X x => ((V.renameMap_class _ _ _ x).trans
      (congrArg _ (funext fun j => congrArg (X j).on (A.act.one _ _)))).le) y
  · rw [Ga.act_eq tt]
    obtain ⟨u, u₁, u₂⟩ := V.ac_ex t tt
    refine Ga.fil_ext ((V.rv κ g).comp (V.ac t tt)) ((V.ac t tt).comp (V.rv ι g)) (cls_ind _ fun X x => le_of_eq ?_) y
    change (V.rv κ g).f ((V.ac t tt).f _) = (V.ac t tt).f ((V.rv ι g).f _)
    rw [V.renameMap_class _ _ _ x, (V.ac_cls _ _ _ u₁ u₂ _ x).2, (V.ac_cls _ _ _ u₁ u₂ _ (x.admissible_relabel g)).2, V.renameMap_class _ _ _ (V.ac_cls _ _ tt u₁ u₂ _ x).1]
    rfl
  · rw [hc, hc]
    refine Ga.fil_ext ((V.rv _ g).comp ((cpY V ρ ι).comp (V.rv ι g'))) _ (cls_ind _ fun X x => le_of_eq ?_) y
    change (V.rv _ g).f ((cpY V ρ ι).f ((V.rv ι g').f _)) = _
    rw [V.renameMap_class _ _ _ x, cpY, cpY, (exists_copy_valuation_map V _ ι).choose_spec _ x, (exists_copy_valuation_map V _ ι).choose_spec _ (x.admissible_relabel g'), V.renameMap_class _ _ _ (admissible_copy V ρ (x.admissible_relabel g'))]
    refine congrArg _ (funext fun j => congrArg (cpO (ρ j) (X j)).on ((Hom.app_pi _ _).trans (congrArg Sub.pi (funext fun q => ?_))))
    exact ((A.act.mul _ _ _ _).trans (A.act.mul _ _ _ _)).symm
  · choose θ _ e using fun j => near_sup (S := S) (fun _ _ => True) (t := s j) (fun _ _ _ _ => trivial) (-S.r j)
    obtain ⟨u, e'⟩ := Wb.ev_choice (k.mono fun j k => near_sup _ k (-S.r j))
    have o := off_of (e'.mono fun _ e => e.2)
    rw [(act_rat a ts (off_of (.of_forall e))).2, c.cp_red, c.cp_red, (act_rat a (θ := fun j => 1 ⊗ₖ u j) (tt.kron_one κ).2
      ((o.kron tt.1 Sight.Tame.one).2.trans (.of_eq (.of_forall fun j p => by ext; simp [one_apply, apply_ite (S.σ j p)])))).2]
    exact congrArg _ ((W.h.copies_operator_compat ρ ρ' _ u IsQuasiIsomorphism₂.one (act_rat a tt o).1 (e'.mono fun _ e => e.1) _).trans (congrArg _ (W.h.op_one _)))
  · have z : ∀ {ι : ExponentialSizeIndexSets b} {t : ∀ j, S.P j → ν.ι j → Matrix (κ.ι j) (ι.ι j) ℂ} {s : S.Mat (κ.mul ν) (ι.mul ν)} {x y}, (∀ j p, s j p = blockDiagonal (t j p)) →
        Sight.Tame s → m.ms.IsDirectSumOfPieces x y → ∃ w z, m.ms.IsDirectSumOfPieces w z ∧ V.act s (V.red x) = V.red w ∧ ∀ q : ∀ j, ν.ι j, Sight.Tame (S := S) (fun j p => t j p (q j)) →
          V.act (fun j p => t j p (q j)) (V.red (y q)) = V.red (z q) := fun {ι t s x y} e ts p => by
      choose θ _ o using fun j q => near_sup (S := S) (fun _ _ => True) (t := fun p => t j p q) (fun _ _ _ _ => trivial) (-S.r j)
      obtain ⟨q, z⟩ := act_rat a (θ := blockDiagonalFamily θ) ts (off_of (.of_forall fun j p => by
        rw [e, blockDiagonalFamily, blockDiagonal_map _ _ (map_zero _), ← blockDiagonal_sub]; exact up_blk fun q => o j q p))
      exact ⟨_, _, (hP _ _ _ m.ms).op θ x y p q, z x, fun q tq => (act_rat a (θ := fun j => θ j (q j)) tq (off_of (.of_forall fun j => o j _))).2 _⟩
    obtain ⟨w, u, p₁, p₂, p₃⟩ := z (fun j p => (e j p).1) ts p
    obtain ⟨w', u', q₁, q₂, q₃⟩ := z (fun j p => (e j p).2) ts' p'
    rw [p₂, q₂, le_antisymm_iff, piece_le_iff_eventually_le V m p₁ q₁, piece_le_iff_eventually_le V m q₁ p₁, ← eventually_and]
    exact eventually_congr (k.mono fun q k => by rw [p₃ q k.1, q₃ q k.2, le_antisymm_iff])
  · rw [Ga.act_eq k.1, Ga.act_eq k'.1]
    let f := fun {ι : ExponentialSizeIndexSets b} (d : ∀ j, ι.ι j → ℕ) {t : S.Mat κ ι} (k : Blk e d t) (s : ℕ → ℕ → GG Name) =>
      (V.ac t k.1).comp ((V.rd ι).comp (gU W d fun j a => s j (d j a)))
    have z : ∀ {ι : ExponentialSizeIndexSets b} {d : ∀ j, ι.ι j → ℕ} {t : S.Mat κ ι} (k : Blk e d t) u, ∃ (X : Seq A (amb V.fit κ)) (D : ∀ j, (X j).ι → ℕ), Adm X ∧
        (∀ᶠ j in (b.U : Filter ℕ), IsGradedObject (fun a => e j a.1) (X j) (D j)) ∧ ∀ s, (f d k s).f u = (V.Λ κ).cls fun j => twO (s j) (X j) (D j) := fun {ι d t} k u => by
      obtain ⟨u, rfl, w⟩ := rep_w W u
      refine ⟨fun j => (redL (S.σ j) (W.L.e (u j))).map (realMatrixOfComplexFamily (t j)), fun j a => d j a.1,
        (V.ac_cls t t k.1 k.2.1 Ga.off_refl _ (V.reduction_class₂ _ _ (.of_forall w)).1).1,
        k.2.2.mono fun j o => (isGradedObject_reduction _ _ (d j)).map (IsDegreeCompatibleMatrix.real o), fun s => ?_⟩
      obtain ⟨a₁, e₁⟩ := Ct.graded_class_eq (d := d) V s w
      exact (congrArg _ e₁).trans (V.ac_cls t t k.1 k.2.1 Ga.off_refl _ a₁).2
    have q : ∀ u u', val ((f d k s).f u ⊔ (f d' k' s).f u') = val ((f d k fun _ => 1).f u ⊔ (f d' k' fun _ => 1).f u') := fun u u' => by
      obtain ⟨X, D, x₁, x₂, x₃⟩ := z k u
      obtain ⟨Y, D', y₁, y₂, y₃⟩ := z k' u'
      rw [x₃, x₃, y₃, y₃]; exact TruncationEvaluationBound.val_tw _ x₁ y₁ (x₂.and y₂) s
    have n : x ∈ St (⊤ : Sublattice _) := fun _ => ValLat.subset_cl _ trivial
    exact le_antisymm (join₂ _ _ _ _ (fun u _ c => (q u c).le) n _) (join₂ _ _ _ _ (fun u _ c => (q u c).ge) n _)
  · wlog l : ∀ᶠ j in (b.U : Filter ℕ), card (κ.ι j) ≤ card (ι.ι j) generalizing ι κ
    · obtain ⟨u, tu, i, -⟩ := inv tt
      exact (this u tu y hy y' hy' x hx x' hx' (e ▸ i _) (e' ▸ i _) ((Ultrafilter.eventually_not.2 l).mono fun _ l => (not_le.1 l).le)).symm
    obtain ⟨i, hi⟩ := Wb.ev_choice (l := b.U) (β := fun j => κ.ι j → ι.ι j) (r := fun j i => Function.Injective i)
      (l.mono fun j l => (Function.Embedding.nonempty_of_card_le l).elim fun i => ⟨i, i.2⟩)
    have ti := (Sight.Tame.mx (S := S) (e := fun j _ => i j) (hi.mono fun _ k _ => k) (ExponentialSizeIndexSets.Sim.symm tt.1)).1
    let θ : Mat (fun j => 𝓞 (F.L j)) ι κ := fun j => mx _ (i j)
    obtain ⟨q, z⟩ := act_rat a (θ := fun j => up (θ j)) ti (.of_eq (.of_forall fun j p => by
      ext u v; by_cases n : u = i j v <;> simp [θ, mx, n]))
    have mm := h.int_mem _ _ _ θ 0 S.bud q (.of_forall fun j a' a σ => by by_cases n : a' = i j a <;> simp [θ, mx, n])
    refine Eq.trans ?_ (gr_sq V ι c f (ti.mul tt) hx hx' ((mm y).2 hy) ((mm y').2 hy') (by rw [a.act_mul _ _ ti tt, e, z]) (by rw [a.act_mul _ _ ti tt, e', z]))
    obtain ⟨g, hg⟩ := (hL m).gr c
    have q' : g.S'.AsymptoticMatrixCondition fun j => (up (θ j)).map (RingHom.id _) := ExponentialSizeIndexSets.Lil.congr q fun j => by rw [g.rk]; rfl
    have o := ((hD g.D).op _ _ _ q').2
    refine (hg _ _ _).symm.trans (Eq.trans ?_ (hg _ _ _))
    refine Eq.trans ?_ (congrArg₂ dist (o y) (o y')).symm
    rw [g.S'.op_eq q']
    exact ((LengthPreservingMonotoneMap.iso (g.S'.op_inf _ _)).1.dist_eq _ _).symm
end ReductionNearSupport

end JetModuleSystems
