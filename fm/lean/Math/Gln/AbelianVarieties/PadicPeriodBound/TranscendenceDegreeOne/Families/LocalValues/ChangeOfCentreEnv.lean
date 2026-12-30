import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.LocalDataStatementEnv
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Branches.Statement
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.JetsAtReading
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.CancellationEnv
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.ScalesAndPlaces
import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.PadicPoints.QuotientCardinality
import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.PadicPoints.PointLifting

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx Cx.Pt MumfordTateTateForms.LU
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax}
section
variable {N : ℕ} (X : Tow Φ K N)
theorem cst_fix {f : X.S} {r : K} (h : f.1 = fun _ => (r : ℂ)) : ∀ σ ∈ X.G, σ f = f := fun σ s => by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (Algebra.IsAlgebraic.isAlgebraic r)).exists_integral_multiple
  have m : ((d : X.S) * f).1 ∈ RegK Φ K := by
    have e : ((d : X.S) * f).1 = MumfordTateTateForms.LG.cst Φ ((d • r : K) : ℂ) := by funext τ; simp [h, MumfordTateTateForms.LG.cst]
    exact e ▸ pol_le (cst_pol (Subring.subset_closure (.inr ⟨(d • r).2, i.map (IsScalarTower.toAlgHom ℤ K ℂ)⟩)))
  have := (X.fixed _).2 m σ s
  rw [map_mul, map_intCast] at this
  exact Subtype.ext (funext fun τ => mul_left_cancel₀ (Int.cast_ne_zero.2 d0 : (d : ℂ) ≠ 0) (by simpa using congrFun (congrArg Subtype.val this) τ))
variable {φ₀ : RegK Φ K →+* ℂ_[p]} {φ : X.S →+* ℂ_[p]} (e : φ.comp (Subring.inclusion X.le) = φ₀)
include e
omit [NumberField K] in
theorem lift_eq (f : X.S) (m : f.1 ∈ RegK Φ K) : φ f = φ₀ ⟨f, m⟩ := e ▸ rfl
theorem lift_vc {io : K →+* ℂ_[p]} (h : ∀ f (y : K), f.1 = (fun _ => (y : ℂ)) → φ₀ f = io y) : ExtendsOnConstants X io φ := fun f y a =>
  (lift_eq X e f ((X.fixed f).1 (cst_fix X a))).trans (h _ y a)
omit [NumberField K] in
theorem lift_int (h : ∀ f, ‖φ₀ f‖ ≤ 1) (f) : ‖φ f‖ ≤ 1 := by
  let v : Valuation ℂ_[p] NNReal := NormedField.valuation
  let ψ : RegK Φ K →+* v.integer := φ₀.codRestrict _ fun f => show ‖φ₀ f‖₊ ≤ 1 from h f
  obtain ⟨P, m, z⟩ := X.int f.1 f.2
  have z' : P.eval₂ (Subring.inclusion X.le) f = 0 := Subtype.ext ((Polynomial.hom_eval₂ _ _ X.S.subtype f).trans z)
  have i : IsIntegral v.integer (φ f) := ⟨P.map ψ, m.map _, by
    rw [Polynomial.eval₂_map, ← map_zero φ, ← z', Polynomial.hom_eval₂, e]; rfl⟩
  exact show ‖φ f‖₊ ≤ 1 from (Valuation.integer.integers v).mem_of_integral i
end
theorem std_of (c : Cx A Φ K l k δ Ax) : Std Φ K l := ⟨c.std.2.1, c.std.2.2.1, inferInstance⟩
theorem field_family_lemma (io : K →+* ℂ_[p]) (r : ℕ → ℕ) (F : ℕ → IntermediateField ℚ_[p] ℂ_[p]) (h : ∀ j, FiniteDimensional ℚ_[p] (F j) ∧ 0 < r j ∧ ∀ x, io x ∈ F j) :
    ∃ o : Pw io r, o.k = F := by
  choose J q using fun j => haveI := (h j).1; exists_ideal_residue_quotient (h j).2.1 (V := PadicFieldIntegerSubring (F j)) (mem_closure_unitBall_iff _)
  have m : ∀ j (x : 𝓞 K), io x ∈ PadicFieldIntegerSubring (F j) := fun j x => (mem_closure_unitBall_iff _ _).2 ⟨(h j).2.2 _, norm_embedding_integer_le_one₃ io x⟩
  exact ⟨{ k := F, fin := h, O := fun j => PadicFieldIntegerSubring (F j) ⧸ J j, π := fun _ => Ideal.Quotient.mk _, surj := fun j => (q j).surj, ker := fun j => (q j).ker
           ρ := fun _ => (Ideal.Quotient.mk _).comp (io.restrict _ _ fun _ a => a), ρ_eq := fun _ _ => rfl
           ρ₀ := fun j => (Ideal.Quotient.mk _).comp ((io.comp (algebraMap _ K)).codRestrict _ (m j)), ρ₀_eq := fun _ _ _ => rfl }, rfl⟩
theorem has_pt {C : ℕ} (W : ∀ (p : ℕ) [Fact p.Prime] (io : K →+* ℂ_[p]) r (o : Pw io r), ∃ w : FixedPlaceWindow c.g.m o, w.Gen C) : c.HasPt C :=
  fun p _ io r φ₀ k₀ x r0 f0 i0 x0 h t => ⟨fun j => vlift _ φ₀, fun φ e => by
  obtain ⟨D, hD⟩ := exists_finite_field_containing_branch_values (std_of c)
  have t' : ∀ᶠ j in c.UU, ∀ φ', RelatedPadicPoints (c.X j) (φ j) φ' → (∀ f, ‖φ' f‖ ≤ 1) ∧ (c.fr j).Tame _ φ' := (e.and t).mono fun j a φ' v =>
    have i := norm_le_one_of_relatedPadicPoints (std_of c) _ (lift_int _ a.1 fun f => (h f).1) v
    ⟨i, a.2 φ' i (funext fun i => (v _ (coordinate_mem_polynomialSubring i)).trans ((lift_eq _ a.1 _ (pol_le (coordinate_mem_polynomialSubring i))).trans ((h _).2.2 i rfl)))⟩
  have m : Pol Φ K ≤ (k₀.toSubfield.toSubring.comap φ₀).map (RegK Φ K).subtype := pol_ind
    (fun y a => ⟨⟨_, pol_le (cst_pol a)⟩, by
      have b : y ∈ K := (Subring.closure_le (t := K.toSubfield.toSubring)).2 (Set.insert_subset (by simp) fun _ a => a.1) a
      change φ₀ _ ∈ k₀; rw [(h _).2.1 ⟨y, b⟩ rfl]; exact i0 _, rfl⟩)
    fun i => ⟨⟨_, pol_le (coordinate_mem_polynomialSubring i)⟩, show φ₀ _ ∈ k₀ by rw [(h _).2.2 i rfl]; exact x0 i, rfl⟩
  let P := fun j (F : IntermediateField ℚ_[p] ℂ_[p]) => Module.finrank ℚ_[p] F ≤ Module.finrank ℚ_[p] k₀ * (D * card (c.X j).G) ^ D ∧ ∀ φ', RelatedPadicPoints (c.X j) (φ j) φ' → ∀ f, φ' f ∈ F
  have q : ∀ᶠ j in c.UU, ∃ F ≥ k₀, FiniteDimensional ℚ_[p] F ∧ P j F := (e.and t').mono fun j a => hD p _ _ _ _ (c.fr j) k₀ (φ j) f0
    (fun f b => by obtain ⟨⟨_, u⟩, v, rfl⟩ := m b; exact lift_eq _ a.1 f u ▸ v) fun φ' v => ((a.2 φ' v).2.1 1).2
  choose F hF using fun j => show ∃ F, (k₀ ≤ F ∧ FiniteDimensional ℚ_[p] F) ∧ ((∃ F ≥ k₀, FiniteDimensional ℚ_[p] F ∧ P j F) → P j F) from
    (Classical.em _).elim (fun ⟨F', a'⟩ => ⟨F', ⟨a'.1, a'.2.1⟩, fun _ => a'.2.2⟩) fun a => ⟨k₀, ⟨le_rfl, f0⟩, fun b => (a b).elim⟩
  obtain ⟨o, rfl⟩ := field_family_lemma io r F fun j => ⟨(hF j).1.2, r0 j, fun y => (hF j).1.1 (i0 y)⟩
  obtain ⟨w, G⟩ := W p io r o
  refine ⟨⟨io, r, o, w, φ₀, φ, ?_⟩, rfl, rfl, rfl, rfl, G, fun j => (hF j).1.1⟩
  filter_upwards [e, t', q, c.ν_eq, c.Q_top.eventually_ge_atTop (Module.finrank ℚ_[p] k₀ * D ^ D + 1), c.τ_top.eventually_ge_atTop (3 * c.lam * c.C₀ * D + 1)] with j e t q s a b
  have u := (hF j).2 q
  have z := fun φ' v f => (mem_closure_unitBall_iff _ _).2 ⟨u.2 φ' v f, (t φ' v).1 f⟩
  refine ⟨e, z _ fun _ _ => rfl, lift_vc _ e fun f => (h f).2.1, u.1.trans ?_, fun φ' v => ⟨(t φ' v).2, z φ' v⟩⟩
  have y : card (c.X j).G ≤ c.Q j ^ (3 * c.lam * c.C₀) := (c.nice j).2.1.trans (by rw [pow_mul', pow_mul _ _ c.C₀]; exact Nat.pow_le_pow_left s.2.1 _)
  rw [mul_pow, ← mul_assoc]
  refine le_trans (Nat.mul_le_mul (by omega : _ ≤ c.Q j) (Nat.pow_le_pow_left y D)) ?_
  rw [← pow_mul, ← pow_succ']
  exact Nat.pow_le_pow_right (by omega) b⟩
theorem point_proposition (W : FixedPlaceWindowProperty) : PtStmt := W.imp fun _ W _ _ _ _ _ => .of_forall fun _ _ _ _ _ _ _ _ _ _ _ _ c _ _ _ _ _ => has_pt (W _ _ _ _ _ _ c.g.hK)

variable (π : c.Pt p)
theorem ex_psi (j : ℕ) {φ : (c.X j).S →+* ℂ_[p]} (v : ExtendsOnConstants _ π.io φ) {B : Type} [Fintype B] [DecidableEq B] (o : Fin n → ℕ) (σ : B → (c.X j).G)
    (w : B → Ax → MvPowerSeries (Fin n) ℂ_[p]) : ∃ ψ : c.cov.S j →+* Matrix (ExponentBox₅ o × B) (ExponentBox₅ o × B) ℂ_[p],
    (∀ f : (c.X j).S, ψ (c.em j f) = blockDiagonal fun q => jm o ((c.X j).residueDiscTaylorSeries φ ((σ q).1 f))) ∧ ∀ u, ψ (c.cov.y j (.X (Sum.inr u))) = blockDiagonal fun q => jm o (w q u) := by
  choose T hT hw using fun q => exists_extendsTaylorMap_X_eq (std_of c) (c.X j) (io := π.io) (φ := φ.comp (σ q).1.toRingHom)
    (fun f y a => (congrArg φ (cst_fix _ a _ (σ q).2)).trans (v f y a)) (w q)
  refine ⟨(blockDiagonalRingHom _ B _).comp (Pi.ringHom fun q => (jH o).comp ((T q).comp (c.iso j).symm.toRingHom)), fun f => ?_, fun u => ?_⟩
  · have m : f.1 ∈ TranscendenceDegreeOne.E.TowerFunctionSubring (c.X j) := Subring.subset_closure (.inl f.2)
    refine congrArg blockDiagonal (funext fun q => congrArg (jm o) ?_)
    refine (congrArg (T q) ((congrArg _ (dif_pos m)).trans ((c.iso j).symm_apply_apply _))).trans (((hT q ⟨f, m⟩).1 f rfl).trans ?_)
    exact funext fun β => congrArg (φ · / _) (Subtype.ext ((c.X j).comm (σ q) β f))
  · refine congrArg blockDiagonal (funext fun q => congrArg (jm o) ?_)
    exact (congrArg (T q) ((congrArg _ ((c.iso_eq j).1 u).symm).trans ((c.iso j).symm_apply_apply _))).trans (hw q u)
theorem has_loc : π.HasLoc := fun Sh sh o a w N h h' i => by
  obtain ⟨j₀, e, -, v, -⟩ := π.ok.exists
  have q : ∀ j, ∃ φ, ExtendsOnConstants (c.X j) π.io φ ∧ (ExtendsOnConstants (c.X j) π.io (π.φ j) → φ = π.φ j) := fun j => (Classical.em _).elim (fun a => ⟨_, a, fun _ => rfl⟩) fun a =>
    (vlift (c.X j) π.φ₀).imp fun φ b => ⟨lift_vc _ b fun f y z => e ▸ v _ y z, fun b => (a b).elim⟩
  choose φ v e using q
  choose ψ a₁ a₂ using fun j => ex_psi π j (v j) (o.e j) (fun q : (Sh.mul a.ix).ι j => sh j q.1) fun q u => w j u + ((q.2 u : ℕ) : MvPowerSeries (Fin n) ℂ_[p])
  exact ⟨ψ, (π.ok.and i).mono fun j b => ⟨fun f => (a₁ j f).trans (by rw [e j b.1.2.2.1]; rfl), fun u => ⟨a₂ j u, b.2 u⟩⟩, _, rfl⟩
theorem local_change_of_centre : LocalDataExist₂ := fun _ _ _ _ _ => .of_forall fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ π _ => has_loc π

variable {π} {e e' : BoxSides c.b c.V} {ι : ExponentialSizeIndexSets c.b} {Λ : π.Loc} {E : Fin n → Prop}
theorem Cx.Pt.Loc.SidesAgreeExceptOrderOne.localData_fits_of_exact (h : Λ.SidesAgreeExceptOrderOne e E) : Λ.Fit e E := ⟨h.1, e, Sd1 _ _, h, .of_forall fun _ _ _ => rfl, fun _ => up_iff.2 (.refl e)⟩
theorem Cx.Pt.Loc.Fit.up (h : Λ.Fit e E) {u} (f : Fam (ι := ι) e u) : ∃ (e' : BoxSides c.b c.V) (u' : c.S.X ((ι.mul c.β).mul e'.ix)), Cx.Up u u' ∧ Λ.SidesAgreeExceptOrderOne e' E :=
  let ⟨e', r, x, _, q⟩ := h.2; ⟨e', _, ⟨f, r, q _, rfl⟩, x⟩
theorem whole_of_up {u : c.S.X ((ι.mul c.β).mul e.ix)} {u' : c.S.X ((ι.mul c.β).mul e'.ix)} (h : Cx.Up u u') (x : Λ.SidesAgreeExceptOrderOne e' fun _ => False) : WholeJets Λ e :=
  let ⟨r, q, _⟩ := h.2; ⟨h.1.1, e', r, x, .of_forall fun _ _ => False.elim, fun _ => up_all q⟩
def sdIn (t : BoxSides c.b (Fin n)) : BoxSides c.b c.V := ⟨fun j => Sum.elim (t.e j) 1, fun j u => by cases u; exacts [t.pos j _, one_pos], by
  have : ∀ j, ∏ u : c.V, Sum.elim (t.e j) 1 u = ∏ i, t.e j i := fun j => (prod_sum_type _).trans (by simp)
  simpa [this] using t.small⟩
theorem exists_whole_change_order (Λ : π.Loc) (o : BoxSides c.b (Fin n)) : ∃ ψ h, ∀ t : BoxSides c.b (Fin n), (WholeJets Λ e ∧ ∀ᶠ j in c.UU, ∀ i, o.e j i = t.e j i * Λ.o.e j i) →
    WholeJets ({ Λ with o := o, ψ := ψ, eq := h } : π.Loc) e := by
  obtain ⟨ψ, h, -⟩ := has_loc π Λ.Sh Λ.sh o Λ.a Λ.w Λ.N Λ.share Λ.tame (Λ.eq.mono fun _ a u => (a.2 u).2)
  refine ⟨ψ, h, fun t ⟨⟨G, e', r, x, _, q⟩, s⟩ => ⟨G, SdMul (sdIn t) e', SdMul (sdIn t) r, ⟨x.1.mono (.of_forall fun j u => Nat.le_mul_of_pos_left _ ((sdIn t).pos j u)),
    (x.2.and s).mono fun j a => ⟨fun u => (a.1.1 u).trans (one_mul _).symm, fun i => ?_⟩⟩, .of_forall fun _ _ => False.elim,
    fun ι => up_iff.2 ((up_iff.1 (q ι)).scale (sdIn t).e (.of_forall fun _ _ => ⟨rfl, rfl⟩))⟩⟩
  rw [if_neg id]
  exact (a.2 i).trans (congrArg _ ((a.1.2 i).trans (if_neg id)))
theorem wholeJets_change_centre (Λ Λ' : π.Loc) (s : ∀ᶠ j in c.UU, Λ'.a.e j = Λ.a.e j) : ∃ ψ h h', WholeJets Λ e →
    WholeJets ({ Λ with w := Λ'.w, N := Λ'.N, ψ := ψ, tame := h, eq := h' } : π.Loc) e := by
  have t : ∀ u, Lil c.b (fun j => (Λ'.N j + 1) * Λ.a.e j u) (π.r ·) := fun u => (Λ'.tame u).congr' (s.mono fun j a => by simp only [a])
  obtain ⟨ψ, h, -⟩ := has_loc π Λ.Sh Λ.sh Λ.o Λ.a Λ'.w Λ'.N Λ.share t (Λ'.eq.mono fun _ a u => (a.2 u).2)
  exact ⟨ψ, t, h, id⟩

end TranscendenceDegreeOne.E
