import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.MonomialMoves.DividedPowerSeries
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.MonomialMoves.FiniteType
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.Main
import Gln.AbelianVarieties.MumfordTate.TateForms.Algebra.GenericModule.Main

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw JetModuleSystems.Vl JetModuleSystems.UltrafilterModuleSystem
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
theorem cyc_mul {k S V β ν μ : Type} [Field k] [CommRing S] [Fintype V] [DecidableEq V] [Fintype β] [Fintype ν] [DecidableEq ν] (y : MvPolynomial V k →+* S) (ψ : S →+* Matrix ν ν k)
    (lin : ∀ r, ψ (y (.C r)) = r • 1) (fr : β → S) (w : Matrix ν μ k) {e : V → ℕ} (p : β → MvPolynomial V k) {t : S} {x : β} (a : ExponentBox₅ e)
    (h : t * fr x = ∑ x', y (p x') * fr x') (d : ∀ x' v, (p x').degreeOf v + a v < e v) (z m) :
    ∑ x', ∑ c : ExponentBox₅ e, (ψ (fr x' * y (.monomial (mon c) 1)) * w) z m * (p x' * .monomial (mon a) 1).coeff (mon c) =
      ∑ q, ψ t z q * (ψ (fr x * y (.monomial (mon a) 1)) * w) q m := by
  rw [← Matrix.mul_apply, ← Matrix.mul_assoc, ← map_mul, ← mul_assoc, h, Finset.sum_mul, map_sum, Matrix.sum_mul, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun x' _ => ((Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans (box_sum (e := e) (k := k) ⟨⟨fun p => (ψ (fr x' * y p) * w) z m,
    fun p p' => by simp [mul_add, Matrix.add_mul]⟩, fun r p => by simp [MvPolynomial.smul_eq_C_mul, lin]⟩ _ fun _ u => .inl (lt_of_coeff (d x') u))).trans ?_
  change (ψ (_ * y _) * w) _ _ = _
  rw [map_mul y, ← mul_assoc, mul_comm (fr x')]
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax]
namespace Cx
variable {c : Cx A Φ K l k δ Ax} {ι κ μ ν : ExponentialSizeIndexSets c.b} {e e' : BoxSides c.b c.V} {Ψ : c.cov.CoverModuleFamily ν} {t : Mat c.cov.S κ ι}
  {θ : PM (fun _ => K) c.V (κ.mul c.β) (ι.mul c.β)} {y y' : c.S.X ((ι.mul c.β).mul e.ix)} {x : c.S.X (ι.mul ν)}
theorem lw (c : Cx A Φ K l k δ Ax) : c.S.Laws := moduleSystemLawsStatement_holds _ _ _ _
def Co {j : ℕ} {ι κ : Type} (t : Matrix κ ι (c.cov.S j)) (θ : Matrix (κ × c.β.ι j) (ι × c.β.ι j) (MvPolynomial c.V K)) : Prop :=
  ∀ a i x, t a i * c.cov.fr j x = ∑ x', c.cov.y j (θ (a, x') (i, x)) * c.cov.fr j x'
abbrev mc (e : BoxSides c.b c.V) (θ : PM (fun _ => K) c.V κ ι) : Mat (fun _ => K) (κ.mul e.ix) (ι.mul e.ix) := fun j => truncatedMulMatrix _ _ (θ j)
def Full (e : BoxSides c.b c.V) (Ψ : c.cov.CoverModuleFamily ν) : Prop := ∃ (μ : ExponentialSizeIndexSets c.b) (w : Mat (fun _ => K) ν μ), ∀ ι, c.S.AsymptoticMatrixCondition (Ψ.cyc ι e w)
theorem full_ex (G : c.cov.Good e) (f : ∀ j, c.cov.S j) (h : ∀ j, f j ≠ 0) : ∃ Ψ : c.cov.CoverModuleFamily (c.β.mul e.ix), Full e Ψ ∧ ∀ j, IsUnit (Ψ.ψ j (f j)) := by
  have := fun j => (G.2 j).1
  choose ψ w B m Λ a b d u using fun j => MumfordTateTateForms.LU.genMod (c.cov.y j) (c.cover_coordinateHom_finiteType j)
    (c.cov.fr j) (G.2 j).2.2.2.1 (G.2 j).2.2.2.2 (RingHom.id _) Function.injective_id (algebraMap _ (FractionRing (c.cov.S j))) (IsFractionRing.injective _ _)
    {(algebraMap _ _ (f j))⁻¹} (Set.finite_singleton _) (Set.singleton_subset_iff.2 (inv_mem (Subfield.subset_closure ⟨_, rfl⟩))) (e.e j)
  refine ⟨⟨ψ, b⟩, ⟨one _, fun j z _ => w j z, fun ι => ?_⟩, fun j => .of_mul_eq_one (Λ j ⟨_, a j rfl⟩) ?_⟩
  · have q : c.S.AsymptoticMatrixCondition (ι := ι.mul (c.β.mul e.ix)) (κ := ι.mul (c.β.mul e.ix)) _ :=
      .left (.refl _) (.of_forall fun j => ((isUnit_one (M := Matrix (ι.ι j) (ι.ι j) K)).kronecker (u j)).exists_left_inv)
    convert q.mul (UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv (ι := ((ι.mul c.β).mul e.ix).mul (one _)) fun j => (Equiv.prodPUnit _).trans (Equiv.prodAssoc _ _ _)) using 1
    ext j z s
    rw [Vl.mul_functionMatrix]; by_cases o : z.1 = s.1.1.1 <;> simp [Cov.CoverModuleFamily.cyc, o, one_apply, mon, Matrix.mul_apply, mulVec, dotProduct]
  · change ψ j (RingHom.id _ (f j)) * _ = 1
    rw [← d, ← map_mul, ← map_one (Λ j)]
    exact congrArg _ (Subtype.ext (mul_inv_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (h j))))
theorem full_ex' (G : c.cov.Good e) : ∃ Ψ : c.cov.CoverModuleFamily (c.β.mul e.ix), Full e Ψ :=
  (full_ex G 1 fun j => have := (G.2 j).1; one_ne_zero).imp fun _ h => h.1
theorem quasiInvertible_of_low_degree {d : ℕ → c.V → ℕ} (h : ∀ ε > (0 : ℝ), ∀ᶠ j in c.UU, ∀ v, (d j v : ℝ) ≤ ε * e.e j v) :
    c.S.AsymptoticMatrixCondition (ι := e.ix) (κ := e.ix) fun j => diagonal fun a => if ∀ v, d j v + a v < e.e j v then 1 else 0 :=
  UltrafilterModuleSystem.AsymptoticMatrixCondition.iff.2 ⟨.refl _, (share h).of_le (.of_forall fun j => ⟨sub_nonneg.2 (c.S.rk_le _).1, sub_le_sub_left (Nat.cast_le.2 (by
    rw [rank_diagonal]
    refine le_of_eq_of_le (by simp) (card_le_of_injective (α := ExponentBox₅ fun v => e.e j v - d j v) (fun a => ⟨fun v => (a v).castLE (Nat.sub_le _ _), ?_⟩) fun a a' q =>
      funext fun v => Fin.ext (congrArg (fun z => (z.1 v).1) q))
    exact (if_pos fun v => Nat.add_lt_of_lt_sub' (a v).2).trans_ne one_ne_zero)) _⟩)⟩
theorem quasiInvertible_of_factor {θ₁ : Mat (fun _ => K) μ ι} {φ : Mat (fun _ => K) μ κ} {θ' : Mat (fun _ => K) κ ι} (q₁ : c.S.AsymptoticMatrixCondition θ₁) (q' : c.S.AsymptoticMatrixCondition θ')
    (z : ∀ᶠ j in c.UU, θ₁ j = φ j * θ' j) : c.S.AsymptoticMatrixCondition φ := (UltrafilterModuleSystem.AsymptoticMatrixCondition.of_mul (φ := φ) (θ := θ') (q₁.nr (UltrafilterModuleSystem.AreNearMatrices.of_eq z)) q'.sim).1
theorem quasiInvertible_onModule_of_full (F : Full e Ψ) (s : e.HasLittleODegrees θ) (q : c.S.AsymptoticMatrixCondition (mc e θ)) (h : ∀ᶠ j in c.UU, Co (t j) (θ j)) : c.S.AsymptoticMatrixCondition (onM Ψ t) := by
  obtain ⟨μ, w, F⟩ := F
  have p := c.lw.quasiIso_kronecker _ _ (c.lw.quasiIso_kronecker _ _ (UltrafilterModuleSystem.AsymptoticMatrixCondition.one (ι := ι.mul c.β)) (quasiInvertible_of_low_degree (eventually_maxDegree_le_of_small s))) (UltrafilterModuleSystem.AsymptoticMatrixCondition.one (ι := μ))
  refine quasiInvertible_of_factor (((F κ).mul (c.lw.quasiIso_kronecker _ _ q (UltrafilterModuleSystem.AsymptoticMatrixCondition.one (ι := μ)))).mul p) ((F ι).mul p) (h.mono fun j h => ?_)
  beta_reduce
  rw [← Matrix.mul_assoc, ← diagonal_one, ← diagonal_one (n := (ι.mul c.β).ι j), diagonal_kronecker_diagonal, diagonal_kronecker_diagonal, diagonal_one]
  ext z s
  rw [mul_diagonal, mul_diagonal]
  split_ifs with o
  · congr 1
    refine .trans ?_ ((cyc_mul (c.cov.y j) (Ψ.ψ j) (Ψ.lin j) (c.cov.fr j) (w j) _ s.1.2 (h z.1 s.1.1.1 s.1.1.2)
      (fun _ v => (Nat.add_le_add_right (degreeOf_le_maxDegree _ _ _ _) _).trans_lt (o v)) z.2 s.2).trans ?_)
    · simp [Matrix.mul_apply (N := _ ⊗ₖ _), sum_prod_type, Cov.CoverModuleFamily.cyc, one_apply, truncatedMulMatrix]
    · rw [Matrix.mul_apply]; simp [sum_prod_type, Cov.CoverModuleFamily.cyc, onM, via]
  · simp
theorem co_val (G : c.cov.Good e) (s : e.HasLittleODegrees θ) {f : ∀ j, c.cov.S j} (h : ∀ᶠ j in c.UU, Co (f j • t j) (θ j)) (q : c.S.AsymptoticMatrixCondition (onM Ψ fun j => f j • t j)) :
    Rep e t θ ∧ c.S.AsymptoticMatrixCondition (onM Ψ t) ∧ ∀ y, (Fam e (c.S.op (mc e θ) y) ↔ Fam e y) ∧
      ∀ x, c.bk.Val Ψ y x → c.bk.Val (e := e) Ψ (c.S.op (mc e θ) y) (c.S.op (onM Ψ t) x) := by
  have a := fun y x => c.bk.op Ψ _ θ _ y x G s (h.mono fun j h a i => ⟨h a i, fun _ _ => rfl⟩) q
  have m : (onM Ψ fun j => f j • t j) = fun j => onM Ψ t j * oneKronecker _ (Ψ.ψ j (f j)) := funext fun j => via_smul' _ _ _
  rw [m] at q
  have b := UltrafilterModuleSystem.AsymptoticMatrixCondition.of_mul (ι := ι.mul ν) (κ := ι.mul ν) q (.refl _)
  refine ⟨⟨s, (a 0 0).1, h.mono fun j h => ⟨_, h⟩⟩, b.1, fun y => ⟨(a y 0).2.1, fun x v => ?_⟩⟩
  have d := (mapsIntoStatement_holds _ _ _ c.S).eq _ _ _ 1 _ (c.bk.hom Ψ Ψ y x x v v)
    (.of_forall fun j => ⟨rfl, _, fun p => by rw [← map_mul, ← map_mul, mul_comm (f j)], rfl⟩) b.2 le_rfl
  have := (a y x).2.2 v
  rw [c.lw.rename_one₂ 1 (.of_forall fun _ => rfl)] at d
  rw [m, c.lw.op_mul _ _ b.1 b.2] at this
  exact (congrArg (fun x' => c.bk.Val (e := e) Ψ _ (c.S.op (onM Ψ t) x')) d).mp this
theorem Rep.val (r : Rep e t θ) (G : c.cov.Good e) (F : Full e Ψ) : c.S.AsymptoticMatrixCondition (onM Ψ t) ∧ ∀ y, (Fam e (c.S.op (mc e θ) y) ↔ Fam e y) ∧
    ∀ x, c.bk.Val Ψ y x → c.bk.Val (e := e) Ψ (c.S.op (mc e θ) y) (c.S.op (onM Ψ t) x) :=
  let ⟨_, h⟩ := Filter.skolem.1 r.2.2; (co_val G r.1 h (quasiInvertible_onModule_of_full F r.1 r.2.1 h)).2
theorem Full.ex (F : Full e Ψ) (h : Fam e y) : ∃ x, c.bk.Val Ψ y x := let ⟨_, w, F⟩ := F; ⟨_, (c.bk.fam Ψ w y _ h.1 (F ι) h.2.1 rfl).2 h⟩
theorem val_uniq {x'} (h : c.bk.Val Ψ y x) (h' : c.bk.Val Ψ y x') : x = x' := dist_le_zero.1 ((c.bk.lip Ψ _ _ _ _ h h').1.trans_eq (dist_self _))
theorem Full.inj (F : Full e Ψ) (h : c.bk.Val Ψ y x) (h' : c.bk.Val Ψ y' x) : y = y' := by
  obtain ⟨_, w, F⟩ := F
  have a := fun y (h : c.bk.Val Ψ y x) => have f := (c.bk.into Ψ _ _ h).1; val_uniq h ((c.bk.fam Ψ w y _ f.1 (F ι) f.2.1 rfl).2 f)
  exact (c.lw.cp_iso 1).1.injective ((c.lw.op_iso _ (F ι)).1.1.injective ((a y h).symm.trans (a y' h')))
theorem Rep.eps (r : Rep e t θ) : Rep e t (epsilon (Rep e t)) := epsilon_spec ⟨_, r⟩
theorem Rep.mv_val (r : Rep e t θ) (F : Full e Ψ) (h : c.bk.Val Ψ y x) : c.bk.Val Ψ (mv e t y) (c.S.op (onM Ψ t) x) :=
  ((r.eps.val (c.bk.into Ψ _ _ h).1.1 F).2 y).2 x h
theorem Rep.mv_eq (r : Rep e t θ) (h : Fam e y) : mv e t y = c.S.op (mc e θ) y :=
  let ⟨_, F⟩ := full_ex' h.1; let ⟨x, v⟩ := F.ex h; F.inj (r.mv_val F v) (((r.val h.1 F).2 y).2 x v)
theorem Rep.iso (r : Rep e t θ) : Iso (mv e t) ∧ Function.Surjective (mv e t) := c.lw.op_iso _ r.eps.2.1
theorem Rep.fam (r : Rep e t θ) (G : c.cov.Good e) : Fam e (mv e t y) ↔ Fam e y := let ⟨_, F⟩ := full_ex' G; ((r.eps.val G F).2 y).1
theorem Rep.congr (r : Rep e t θ) {t'} (h : ∀ᶠ j in c.UU, t j = t' j) : Rep e t' θ := ⟨r.1, r.2.1, (r.2.2.and h).mono fun _ a => a.2 ▸ a.1⟩
theorem Rep.mul {t' : Mat c.cov.S μ κ} {θ'} (r' : Rep e t' θ') (r : Rep e t θ) : Rep e (fun j => t' j * t j) fun j => θ' j * θ j := by
  refine ⟨fun ε z => ?_, (r'.2.1.mul r.2.1).nr (UltrafilterModuleSystem.AreNearMatrices.of_eq (.of_forall fun j => (atM_mul (J _ _) _ _).symm)), ?_⟩
  · filter_upwards [eventually_maxDegree_le_of_small r'.1 _ (half_pos z), eventually_maxDegree_le_of_small r.1 _ (half_pos z)] with j a b p q v
    have : ((θ' j * θ j) p q).degreeOf v ≤ degreeBoundInVariable θ' j v + degreeBoundInVariable θ j v := (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun o _ =>
      (MvPolynomial.degreeOf_mul_le v (θ' j p o) (θ j o q)).trans (add_le_add (degreeOf_le_maxDegree (θ := θ') j p o v) (degreeOf_le_maxDegree (θ := θ) j o q v)))
    linarith [a v, b v, (Nat.cast_le (α := ℝ)).2 this, Nat.cast_add (R := ℝ) (degreeBoundInVariable θ' j v) (degreeBoundInVariable θ j v)]
  · filter_upwards [r'.2.2, r.2.2] with j ⟨f', a'⟩ ⟨f, a₀⟩
    refine ⟨f' * f, fun p q s => ?_⟩
    calc _ = ∑ o, f' * t' j p o * (f * t j o q * c.cov.fr j s) := by
          simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
          simp only [a₀, Finset.mul_sum, mul_left_comm (f' * _), a', Matrix.mul_apply, sum_prod_type, map_sum, map_mul, Finset.sum_mul]
          rw [Finset.sum_comm_cycle]; simp only [mul_assoc, mul_left_comm]
theorem Rep.mv_mul {t' : Mat c.cov.S μ κ} {θ'} (r' : Rep e t' θ') (r : Rep e t θ) (h : Fam e y) : mv e (fun j => t' j * t j) y = mv e t' (mv e t y) := by
  rw [(r'.eps.mul r.eps).mv_eq h, mv, mv, ← c.lw.op_mul _ _ r'.eps.2.1 r.eps.2.1]
  exact congrArg (c.S.op · y) (funext fun j => atM_mul (J _ _) _ _)
theorem Rep.mv_congr (r : Rep e t θ) {t'} (h : ∀ᶠ j in c.UU, t j = t' j) (f : Fam e y) : mv e t y = mv e t' y := (r.mv_eq f).trans ((r.congr h).mv_eq f).symm
abbrev oK (c : Cx A Φ K l k δ Ax) (j : ℕ) : K →+* c.cov.S j := (c.cov.y j).comp MvPolynomial.C
theorem rep_cst {s : Mat (fun _ => K) κ ι} (q : c.S.AsymptoticMatrixCondition s) : ∃ θ, Rep e (fun j => (s j).map (c.oK j)) θ ∧ c.S.op (mc e θ) = o₂ c.S e s := by
  have m : mc (ι := ι.mul c.β) (κ := κ.mul c.β) e (fun j => (s j ⊗ₖ (1 : Matrix (c.β.ι j) (c.β.ι j) K)).map MvPolynomial.C) =
      fun j => (s j ⊗ₖ (1 : Matrix (c.β.ι j) (c.β.ι j) K)) ⊗ₖ (1 : Matrix (e.ix.ι j) (e.ix.ι j) K) := by
    ext j p q
    rw [mc, truncatedMulMatrix, map_apply, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, kroneckerMap_apply _ _ 1, one_apply]
    exact congrArg Subtype.val (congrArg₂ (· * ·) rfl (if_congr (mon_inj.trans eq_comm) rfl rfl))
  refine ⟨_, ⟨fun ε z => .of_forall fun j p q v => ?_, ?_, .of_forall fun j => ⟨1, fun p q u => ?_⟩⟩, congrArg c.S.op m⟩
  · rw [map_apply, MvPolynomial.degreeOf_C, Nat.cast_zero]; positivity
  · exact (congrArg c.S.AsymptoticMatrixCondition m).mpr (c.lw.quasiIso_kronecker _ _ (c.lw.quasiIso_kronecker _ _ q UltrafilterModuleSystem.AsymptoticMatrixCondition.one) UltrafilterModuleSystem.AsymptoticMatrixCondition.one)
  · rw [Finset.sum_eq_single u (fun _ _ o => by simp [o]) (by simp)]; simp
theorem up_fam {y₁} (u : Up (e' := e') y y₁) (G : c.cov.Good e') : Fam e' y₁ := by
  obtain ⟨f, r, q, rfl⟩ := u
  obtain ⟨Ψ, F⟩ := full_ex' f.1
  obtain ⟨x, v⟩ := F.ex f
  exact (c.bk.into Ψ _ _ ((c.bk.up Ψ _ _ f.1 G q).1 v)).1
theorem Rep.up {t : Mat c.cov.S ι ι} {θ} (r : Rep e t θ) (r' : Rep e' t θ) (G : c.cov.Good e') (f : Fam e y) {o} (q : c.S.AsymptoticMatrixCondition (upM (ι.mul c.β) e' e (blk _ e o))) :
    mv e' t (c.S.op (upM _ e' e (blk _ e o)) (c.S.cp 1 y)) = c.S.op (upM _ e' e (blk _ e o)) (c.S.cp 1 (mv e t y)) := by
  obtain ⟨Ψ, F⟩ := full_ex' G
  obtain ⟨x, v⟩ := F.ex (up_fam ⟨f, o, q, rfl⟩ G)
  obtain ⟨_, h⟩ := Filter.skolem.1 r.2.2
  exact F.inj (r'.mv_val F v) ((c.bk.up Ψ _ _ f.1 G q).1 (r.mv_eq f ▸ ((co_val f.1 r.1 h (quasiInvertible_onModule_of_full F r'.1 r'.2.1 h)).2.2 y).2 x ((c.bk.up Ψ _ _ f.1 G q).2 v)))
end Cx

end TranscendenceDegreeOne.E
