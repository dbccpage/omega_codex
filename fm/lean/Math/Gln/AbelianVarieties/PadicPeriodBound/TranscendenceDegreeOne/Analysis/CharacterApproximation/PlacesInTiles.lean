import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.JetsAtReading
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.Main

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo Rel mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
section
variable {n : ℕ} {S : Type} [CommRing S]
def tl (m ρ : ℕ) : ExponentBox₅ (fun _ : Fin n => ρ * m) ≃ ExponentBox₅ (fun _ : Fin n => m) × ExponentBox₅ fun _ : Fin n => ρ where
  toFun y := (fun i => (finProdFinEquiv.symm (y i)).2, fun i => (finProdFinEquiv.symm (y i)).1)
  invFun p i := finProdFinEquiv (p.2 i, p.1 i)
  left_inv y := funext fun i => finProdFinEquiv.apply_symm_apply _
  right_inv p := by simp
theorem coord_eq_tile_decomposition {m ρ : ℕ} (y : ExponentBox₅ fun _ : Fin n => ρ * m) (i) : (y i : ℕ) = (tl m ρ y).1 i + m * (tl m ρ y).2 i := (Nat.mod_add_div _ _).symm
def dt {m ρ : ℕ} (y : ExponentBox₅ fun _ : Fin n => ρ * m) : ℕ := ∑ i, ((tl m ρ y).2 i : ℕ)
theorem jetMatrix_triangular_tiling (m ρ : ℕ) (F : PS n S) (y x : ExponentBox₅ fun _ : Fin n => ρ * m) : (dt y < dt x → jm _ F y x = 0) ∧
    jm _ F (tl m ρ y).1 (tl m ρ x).1 * (1 : Matrix _ _ S) (tl m ρ y).2 (tl m ρ x).2 = if dt y = dt x then jm _ F y x else 0 := by
  have a : mon x ≤ mon y → ∀ i ∈ Finset.univ, ((tl m ρ x).2 i : ℕ) ≤ (tl m ρ y).2 i := fun l i _ => Nat.div_le_div_right (l i)
  simp only [jm, MvPowerSeries.coeff_mul_monomial, mul_one]
  refine ⟨fun l => if_neg fun k => l.not_ge (Finset.sum_le_sum (a k)), ?_⟩
  by_cases e : (tl m ρ y).2 = (tl m ρ x).2
  · have p : ∀ i, (y i : ℕ) + (tl m ρ x).1 i = x i + (tl m ρ y).1 i := fun i => by rw [coord_eq_tile_decomposition y, coord_eq_tile_decomposition x, e]; ring
    rw [e, one_apply_eq, mul_one, if_pos (show dt y = dt x by rw [dt, dt, e])]
    refine if_congr (forall_congr' fun i => ?_) (congrArg (MvPowerSeries.coeff · F) (Finsupp.ext fun i => ?_)) rfl
    · have := p i; change ((tl m ρ x).1 i : ℕ) ≤ (tl m ρ y).1 i ↔ (x i : ℕ) ≤ y i; omega
    · have := p i; change ((tl m ρ y).1 i : ℕ) - (tl m ρ x).1 i = (y i : ℕ) - x i; omega
  · rw [one_apply_ne e, mul_zero]
    split_ifs with u v
    exacts [absurd (funext fun i => Fin.ext ((Finset.sum_eq_sum_iff_of_le (a v)).1 u.symm i (Finset.mem_univ i)).symm) e, rfl, rfl]
end
variable {b : Base} {n : ℕ}
abbrev sd (n : ℕ) (m : ℕ → ℕ) (p : ∀ j, 0 < m j) (s : ∃ C : ℝ, ∀ᶠ j in (b.U : Filter ℕ), Real.log (m j) ≤ C * b.H₀ j) : BoxSides b (Fin n) where
  e j _ := m j
  pos j _ := p j
  small := let ⟨C, s⟩ := s; ⟨n * C, s.mono fun j s => by
    rw [card_pi]; simp only [Fintype.card_fin, Finset.prod_const, Finset.card_univ, Nat.cast_pow, Real.log_pow, mul_assoc]; gcongr⟩
structure OrderAndTileCount (b : Base) where
  m : ℕ → ℕ
  ρ : ℕ → ℕ
  pos : ∀ j, 0 < ρ j * m j
  small : ∃ C : ℝ, ∀ᶠ j in (b.U : Filter ℕ), Real.log (ρ j * m j : ℕ) ≤ C * b.H₀ j
namespace OrderAndTileCount
variable (t : OrderAndTileCount b) (n)
abbrev O : BoxSides b (Fin n) := sd n (fun j => t.ρ j * t.m j) t.pos t.small
abbrev o : BoxSides b (Fin n) := sd n t.m (fun j => Nat.pos_of_mul_pos_left (t.pos j)) (t.small.imp fun _ s => s.mono fun j => le_trans
  (Real.log_le_log (Nat.cast_pos.2 (Nat.pos_of_mul_pos_left (t.pos j))) (Nat.cast_le.2 (Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right (t.pos j))))))
abbrev q : BoxSides b (Fin n) := sd n t.ρ (fun j => Nat.pos_of_mul_pos_right (t.pos j)) (t.small.imp fun _ s => s.mono fun j => le_trans
  (Real.log_le_log (Nat.cast_pos.2 (Nat.pos_of_mul_pos_right (t.pos j))) (Nat.cast_le.2 (Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left (t.pos j))))))
variable {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] (S : UltrafilterModuleSystem b R G) (ι Γ : ExponentialSizeIndexSets b)
abbrev I := ι.mul (Γ.mul (t.O n).ix)
abbrev I₀ := ι.mul (Γ.mul (t.o n).ix)
abbrev I₁ := (t.I₀ n ι Γ).mul (t.q n).ix
def e₀ (j : ℕ) : (Γ.mul (t.O n).ix).ι j ≃ ((Γ.mul (t.o n).ix).mul (t.q n).ix).ι j := ((Equiv.refl _).prodCongr (tl _ _)).trans (Equiv.prodAssoc _ _ _).symm
def e₁ (j : ℕ) : (t.I n ι Γ).ι j ≃ (t.I₁ n ι Γ).ι j := ((Equiv.refl _).prodCongr (t.e₀ n Γ j)).trans (Equiv.prodAssoc _ _ _).symm
variable {n ι Γ}
def gz (x : S.X (t.I n ι Γ)) : S.X (t.I₁ n ι Γ) := S.op (fun j => mx _ (t.e₁ n ι Γ j)) (S.gr (ι := t.I n ι Γ) (fun _ a => dt a.2.2) 1 x)
variable {t S}
theorem tileGrid_shift_property : JetModuleSystems.Sh (t.gz S (n := n) (ι := ι) (Γ := Γ)) :=
  (JetModuleSystems.Sh.of ((moduleSystemLawsStatement_holds _ _ _ S).op_iso _ (UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv _)).1).comp ((moduleSystemLawsStatement_holds _ _ _ S).gr_lip _ _)
theorem tileMap_rename (g) (x : S.X (t.I n ι Γ)) : t.gz S (S.ren g x) = S.ren g (t.gz S x) := by
  have L := moduleSystemLawsStatement_holds _ _ _ S
  have a := L.grading_rename_compat (ι := t.I n ι Γ) (fun _ a => dt a.2.2) 1 1 g x fun _ _ _ _ => rfl
  have c := L.grading_rename_compat (ι := t.I n ι Γ) (fun _ a => dt a.2.2) 1 g 1 x fun _ _ _ _ => rfl
  rw [L.rename_one₂ 1 (.of_forall fun _ => rfl)] at a c
  rw [gz, gz, L.rename_operator_comm _ _ (UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv _), a, c]; simp
def Same (θ : Mat R (t.I n ι Γ) (t.I n ι Γ)) (θ₀ : Mat R (t.I₀ n ι Γ) (t.I₀ n ι Γ)) : Prop := ∀ j a σ a' σ', ∃ F : PS n (R j),
  (∀ y x, θ j (a, σ, y) (a', σ', x) = jm _ F y x) ∧ ∀ y x, θ₀ j (a, σ, y) (a', σ', x) = jm _ F y x
theorem tileMap_op {θ θ₀} (h : Same (t := t) (n := n) (ι := ι) (Γ := Γ) θ θ₀) (q : S.AsymptoticMatrixCondition θ₀) (x) :
    t.gz S (S.op θ x) = S.op (ι := t.I₁ n ι Γ) (κ := t.I₁ n ι Γ) (fun j => θ₀ j ⊗ₖ (1 : Matrix ((t.q n).ix.ι j) _ _)) (t.gz S x) := by
  have L := moduleSystemLawsStatement_holds _ _ _ S
  have k := q.kron1 (t.q n).ix
  have e : S.AsymptoticMatrixCondition (ι := t.I n ι Γ) (κ := t.I₁ n ι Γ) _ := UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv (t.e₁ n ι Γ)
  have e' : S.AsymptoticMatrixCondition (ι := t.I₁ n ι Γ) (κ := t.I n ι Γ) _ := UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv fun j => (t.e₁ n ι Γ j).symm
  have p := e'.mul (k.mul e)
  rw [gz, gz, L.gr_op (ι := t.I n ι Γ) (κ := t.I n ι Γ) (fun _ a => dt a.2.2) _ 1 1 θ _ (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) p (.of_forall fun j => ⟨fun y x => by
    obtain ⟨F, u, w⟩ := h j y.1 y.2.1 x.1 x.2.1
    rw [MumfordTateTateForms.N.mul_functionMatrix, MumfordTateTateForms.N.indexMatrix_equiv_mul_eq_submatrix, show θ j y x = _ from u y.2.2 x.2.2]
    exact ⟨(jetMatrix_triangular_tiling _ _ F _ _).1, (congrArg (· * _) (w _ _)).trans (jetMatrix_triangular_tiling _ _ F _ _).2⟩, fun _ _ _ => rfl⟩), ← L.op_mul _ _ e p, ← L.op_mul _ _ k e]
  congr 1; funext j
  rw [← Matrix.mul_assoc, MumfordTateTateForms.N.functionMatrix_mul_functionMatrix, Equiv.self_comp_symm, MumfordTateTateForms.N.functionMatrix_id, Matrix.one_mul]
variable {V : Type} [Fintype V] [DecidableEq V] {β : ExponentialSizeIndexSets b} {c : Cov R V β} (B : Blk c S) {e : BoxSides b V}
theorem tileMap_value_eq_copy {Ψ : c.CoverModuleFamily (Γ.mul (t.O n).ix)} {Ψ₀ : c.CoverModuleFamily (Γ.mul (t.o n).ix)} (h : ∀ j f σ σ', ∃ F : PS n (R j),
    (∀ y x, Ψ.ψ j f (σ, y) (σ', x) = jm _ F y x) ∧ ∀ y x, Ψ₀.ψ j f (σ, y) (σ', x) = jm _ F y x) {u : S.X ((ι.mul β).mul e.ix)} {z z₀}
    (v : B.Val Ψ u z) (v₀ : B.Val Ψ₀ u z₀) : t.gz S z = S.cp 1 z₀ := by
  have L := moduleSystemLawsStatement_holds _ _ _ S
  let Ψ₁ : c.CoverModuleFamily ((Γ.mul (t.o n).ix).mul (t.q n).ix) :=
    { ψ := fun j => (blockMatrixHom (algebraMap (R j) _) _).comp (Ψ₀.ψ j)
      lin := fun j r => by
        change via (algebraMap (R j) (Matrix ((t.q n).ix.ι j) ((t.q n).ix.ι j) (R j))) (Ψ₀.ψ j _) = _
        rw [Ψ₀.lin, via_smul, Algebra.algebraMap_eq_smul_one, kronecker_smul, one_kronecker_one] }
  have e₁ : ∀ j f, Ψ₁.ψ j f = Ψ₀.ψ j f ⊗ₖ 1 := fun j f => by
    ext y x; exact congrArg (fun t : Matrix _ _ (R j) => t y.2 x.2) (Algebra.algebraMap_eq_smul_one (Ψ₀.ψ j f y.1 x.1))
  let Ψ₂ : c.CoverModuleFamily (Γ.mul (t.O n).ix) :=
    { ψ := fun j => (reindexAlgEquiv (R j) (R j) (t.e₀ n Γ j).symm).toRingEquiv.toRingHom.comp (Ψ₁.ψ j)
      lin := fun j r => by
        change reindexAlgEquiv (R j) (R j) (t.e₀ n Γ j).symm (Ψ₁.ψ j _) = _
        rw [Ψ₁.lin, map_smul, map_one] }
  have v₁ := B.dup Ψ₀ Ψ₁ u z₀ e₁ v₀
  have H : ∀ j, Ψ₁.Hom Ψ₂ j (mx _ (t.e₀ n Γ j).symm) ∧ Ψ₂.Hom Ψ₁ j (mx _ (t.e₀ n Γ j)) := fun j => ⟨fun f => by
    rw [MumfordTateTateForms.N.mul_functionMatrix, MumfordTateTateForms.N.indexMatrix_equiv_mul_eq_submatrix]; ext; simp [Ψ₂], fun f => by rw [MumfordTateTateForms.N.mul_functionMatrix, MumfordTateTateForms.N.indexMatrix_equiv_mul_eq_submatrix]; ext; simp [Ψ₂]⟩
  obtain ⟨⟨z₂, v₂⟩, -⟩ := B.part Ψ₁ Ψ₂ 1 u _ v₁ (.of_forall fun j => ⟨by rw [one_mul, card_congr (t.e₀ n Γ j)], _, _, (H j).1, (H j).2, by
    rw [MumfordTateTateForms.N.functionMatrix_mul_functionMatrix, Equiv.symm_comp_self, MumfordTateTateForms.N.functionMatrix_id]⟩)
  obtain ⟨z', v', g⟩ := B.tri Ψ Ψ₂ (fun _ a => dt a.2) u z₂ (fun j f y x => by
    obtain ⟨F, u, w⟩ := h j f y.1 x.1
    rw [show Ψ.ψ j f y x = _ from u y.2 x.2]
    exact ⟨(jetMatrix_triangular_tiling _ _ F _ _).1, ((congrFun₂ (e₁ j f) _ _).trans (congrArg (· * _) (w _ _))).trans (jetMatrix_triangular_tiling _ _ F _ _).2⟩) v₂
  obtain rfl : z = z' := dist_le_zero.1 ((B.lip Ψ u z u z' v v').1.trans_eq (dist_self _))
  have q : S.AsymptoticMatrixCondition (ι := t.I n ι Γ) (κ := ι.mul ((Γ.mul (t.o n).ix).mul (t.q n).ix)) _ := UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv fun j => (Equiv.refl _).prodCongr (t.e₀ n Γ j)
  have q' : S.AsymptoticMatrixCondition (ι := t.I₁ n ι Γ) (κ := ι.mul ((Γ.mul (t.o n).ix).mul (t.q n).ix)) _ := UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv fun j => Equiv.prodAssoc _ _ _
  have i := (mapsIntoStatement_holds _ _ _ S).eq _ _ _ 1 _ (B.hom Ψ₂ Ψ₁ u _ _ v₂ v₁) (.of_forall fun j => ⟨rfl, _, (H j).2, by
    rw [← MumfordTateTateForms.N.functionMatrix_id, MumfordTateTateForms.N.functionMatrix_kronecker]; rfl⟩) q (le_of_eq (congrArg (fun μ => ∫ a, a ∂μ) ((B.into _ _ _ v₁).2.2.trans (B.into _ _ _ v₂).2.2.symm)))
  rw [L.rename_one₂ 1 (.of_forall fun _ => rfl)] at i
  refine (L.op_iso _ q').1.1.injective (Eq.trans ?_ i)
  rw [gz, g, ← L.op_mul _ _ q' (UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv _)]
  congr 1; funext j; rw [MumfordTateTateForms.N.functionMatrix_mul_functionMatrix]; rfl
end OrderAndTileCount

end TranscendenceDegreeOne.E
