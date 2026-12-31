import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.FamiliesAndPlaces
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.AllLaws

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo mx Tri)
open PP
variable {b : Base} {R G R' G' : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] [∀ j, CommRing (R' j)] [∀ j, Group (G' j)] {S : UltrafilterModuleSystem b R G} {S' : UltrafilterModuleSystem b R' G'}
  {ι κ μ : ExponentialSizeIndexSets b} {V : Type} [Fintype V] [DecidableEq V] {a a' r a'' r'' : BoxSides b V}
theorem upMatrix_block_apply (j y x) : upM ι a' a (blk R a r) j y x = if y.1 = x.1.1 ∧ ∀ u, (y.2 u : ℕ) = x.1.2 u + a.e j u * x.2 u then 1 else 0 := by
  rw [upM, JetModuleSystems.blk, show ∏ u, MvPolynomial.X u ^ (a.e j u * x.2 u) = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun u => a.e j u * x.2 u) (1 : R j) by
    rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]; rfl, MvPolynomial.monomial_mul, MvPolynomial.coeff_monomial,
    one_mul, ← ite_and]
  congr 1
  exact propext (and_congr .rfl (by simp [Finsupp.ext_iff, mon, eq_comm, add_comm]))
theorem transpose_indexMatrix_mul_self {T I J : Type} [CommRing T] [Fintype J] [DecidableEq I] {f : I → J} (h : Function.Injective f) : (mx T f)ᵀ * mx T f = 1 := by
  ext x y; simp [mul_apply, mx, one_apply, h.eq_iff, eq_comm]
theorem rank_mul_transpose_eq_card {I J J' : Type} [Fintype I] [Fintype J] [Fintype J'] {f : I → J} {g : I → J'} (h : Function.Injective f) (h' : Function.Injective g) (j) :
    S.rk (mx (R j) f * (mx (R j) g)ᵀ) = card I := by
  refine ((S.rk_mul _ _).1.trans (S.rk_le _).1).antisymm ?_
  have e : (mx (R j) f)ᵀ * (mx (R j) f * (mx (R j) g)ᵀ) * mx (R j) g = 1 := by rw [← Matrix.mul_assoc, transpose_indexMatrix_mul_self h, Matrix.one_mul, transpose_indexMatrix_mul_self h']
  rw [← S.rk_one (j := j), ← e]
  exact (S.rk_mul _ _).1.trans (S.rk_mul _ _).2.1
theorem rk_up (j) : S.rk (upM ι a' a (blk R a r) j) = card (ι.ι j) * ∏ u, (min (a.e j u * r.e j u) (a'.e j u) : ℕ) := by
  let I := ι.ι j × ExponentBox₅ fun u => min (a.e j u * r.e j u) (a'.e j u)
  let f : I → (ι.mul a'.ix).ι j := fun z => (z.1, fun u => ⟨z.2 u, (z.2 u).2.trans_le (min_le_right _ _)⟩)
  let g : I → ((ι.mul a.ix).mul r.ix).ι j := fun z => ((z.1, fun u => ⟨z.2 u % a.e j u, Nat.mod_lt _ (a.pos j u)⟩),
    fun u => ⟨z.2 u / a.e j u, Nat.div_lt_of_lt_mul ((z.2 u).2.trans_le (min_le_left _ _))⟩)
  have hf : Function.Injective f := fun z z' e => Prod.ext (Prod.ext_iff.1 e).1 (funext fun u => Fin.ext (congrArg (fun y : (ι.mul a'.ix).ι j => (y.2 u).1) e))
  have hg : Function.Injective g := fun z z' e => Prod.ext (congrArg (·.1.1) e) (funext fun u => Fin.ext (by
    rw [← Nat.mod_add_div (z.2 u) (a.e j u), ← Nat.mod_add_div (z'.2 u) (a.e j u)]
    exact congrArg (fun y => (y.1.2 u).1 + a.e j u * (y.2 u).1) e))
  have e : upM ι a' a (blk R a r) j = mx (R j) f * (mx (R j) g)ᵀ := by
    ext1 y x
    rw [upMatrix_block_apply, mul_apply]
    split_ifs with h
    · let z : I := (y.1, fun u => ⟨y.2 u, lt_min (by rw [h.2 u]; nlinarith [(x.1.2 u).2, Nat.succ_le_of_lt (x.2 u).2]) (y.2 u).2⟩)
      have q : x = g z := Prod.ext (Prod.ext h.1.symm (funext fun u => Fin.ext (by simp [g, z, h.2 u, Nat.mod_eq_of_lt])))
        (funext fun u => Fin.ext (by simp [g, z, h.2 u, Nat.add_mul_div_left _ _ (a.pos j u), Nat.div_eq_of_lt]))
      rw [Finset.sum_eq_single z (fun z' _ n => by rw [mx, if_neg fun e => n (hf e.symm), zero_mul]) (by simp), transpose_apply, mx, mx, if_pos q, if_pos rfl, mul_one]
    · refine (Finset.sum_eq_zero fun z _ => ?_).symm
      rw [transpose_apply, mx, mx]
      split_ifs with p q <;> try simp
      exact (h (by subst p q; exact ⟨rfl, fun u => (Nat.mod_add_div _ _).symm⟩)).elim
  rw [e, rank_mul_transpose_eq_card hf hg]; simp [I]
def Til (a' a r : BoxSides b V) : Prop := Tendsto (fun j => ((∏ u, a.e j u * r.e j u : ℕ) + (∏ u, a'.e j u : ℕ) - 2 * (∏ u, min (a.e j u * r.e j u) (a'.e j u) : ℕ) : ℝ) /
  (∏ u, a.e j u * r.e j u : ℕ)) b.U (𝓝 0)
theorem up_iff : S.AsymptoticMatrixCondition (upM ι a' a (blk R a r)) ↔ Til a' a r := tendsto_congr fun j => by
  beta_reduce
  rw [rk_up]
  simp only [card_prod, card_pi, Fintype.card_fin, Finset.prod_mul_distrib]
  push_cast
  rw [eq_comm, ← mul_div_mul_left _ _ (ι.pos j).ne']
  congr 1 <;> ring
theorem up_all (h : S.AsymptoticMatrixCondition (upM ι a' a (blk R a r))) : S'.AsymptoticMatrixCondition (upM κ a' a (blk R' a r)) := up_iff.2 (up_iff.1 h)
theorem Til.of_eq (h : ∀ᶠ j in (b.U : Filter ℕ), ∀ u, a'.e j u = a.e j u * r.e j u) : Til a' a r := tendsto_const_nhds.congr' (h.mono fun j h => by
  simp only [h, min_self]; ring)
theorem Til.scale (h : Til a' a r) (t : ℕ → V → ℕ) (e : ∀ᶠ j in (b.U : Filter ℕ), ∀ u, a''.e j u = t j u * a'.e j u ∧ r''.e j u = t j u * r.e j u) : Til a'' a r'' :=
  Tendsto.congr' (e.mono fun j e => by
    have p : ((∏ u, t j u : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun u _ z => (a''.pos j u).ne' (by rw [(e u).1, z, zero_mul]))
    simp only [fun u => (e u).1, fun u => (e u).2, mul_left_comm (a.e j _), Nat.mul_min_mul_left, Finset.prod_mul_distrib (f := t j), Nat.cast_mul]
    rw [← mul_div_mul_left _ _ p]; congr 1; ring) h
def Sd1 (b : Base) (V : Type) [Fintype V] [DecidableEq V] : BoxSides b V := ⟨1, fun _ _ => one_pos, 0, .of_forall fun _ => by simp⟩
def SdMul (a r : BoxSides b V) : BoxSides b V := ⟨fun j u => a.e j u * r.e j u, fun j u => mul_pos (a.pos j u) (r.pos j u), by
  simpa [Finset.prod_mul_distrib] using (a.ix.mul r.ix).small⟩
theorem Til.refl (a : BoxSides b V) : Til a a (Sd1 b V) := .of_eq (.of_forall fun _ _ => (mul_one _).symm)
theorem Cov.Good.mono {β : ExponentialSizeIndexSets b} {c : Cov R V β} (h : c.Good a) (l : ∀ᶠ j in (b.U : Filter ℕ), ∀ u, a.e j u ≤ a'.e j u) : c.Good a' :=
  ⟨fun i ε p => ((h.1 i ε p).and l).mono fun _ q y x u => (q.1 y x u).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (q.2 u)) p.le), h.2⟩
theorem into_cancel {𝒱 : RenamingMatrixPairSets R G κ ι} {𝒱' : RenamingMatrixPairSets R G μ ι} {θ : Mat R μ κ} {x y} (q : S.AsymptoticMatrixCondition θ) (h : S.Into 𝒱' x (S.op θ y))
    (m : ∀ᶠ j in (b.U : Filter ℕ), ∀ p ∈ 𝒱 j, (p.1, θ j * p.2) ∈ 𝒱' j) : S.Into 𝒱 x y := UltrafilterModuleSystem.into_iff.2 fun c => by
  obtain ⟨s, s', e, e', r⟩ := UltrafilterModuleSystem.into_iff.1 h c
  refine ⟨s, fun j => S.e.symm ((S.e (s' j)).comap (θ j)), e, le_of_map_le_map_of_inf (S.op_inf θ q) ?_, (r.and m).mono fun j a p i => ?_⟩
  · rw [S.op_eq q, LengthPreservingMonotoneMap.fil_step] at e'
    rw [S.op_cls']
    refine le_trans (S.cls_le (y := s') (.of_forall fun j => ?_)) e'
    exact (S.e_mp _ _).trans_le (Sub.map_le_iff.2 (S.e.apply_symm_apply _).le)
  · have := a.1 _ (a.2 p i)
    rw [← Sub.map_map] at this
    exact (Sub.map_le_iff.1 this).trans (S.e.apply_symm_apply _).ge

end TranscendenceDegreeOne.E
