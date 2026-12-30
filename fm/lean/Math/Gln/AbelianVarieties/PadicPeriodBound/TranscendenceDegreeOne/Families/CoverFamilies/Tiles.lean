import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CoverFamilies.Defs
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.AllLaws
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.PolynomialValues.ModularToGeneric

open Filter Topology Matrix Fintype MvPolynomial
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems JetModuleSystems.Vl JetModuleSystems.UltrafilterModuleSystem PP PeriodBoundGradedLattices.Gd
open MumfordTateTateForms.N (mx Tri)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
theorem map_congr {k σ κ : Type} [CommRing k] [Fintype σ] [Fintype κ] {M : FiniteLengthSystem.{0} k} {x : M.Sub σ} {B : σ → Prop} {t t' : Matrix κ σ k}
    (h : x ≤ vanishingOnSubmodule M B) (h' : ∀ y s, ¬B s → t y s = t' y s) : x.map t ≤ x.map t' := by
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨z, hz, _root_.funext fun y => Finset.sum_congr rfl fun s _ => ?_⟩
  by_cases u : B s
  · rw [mem_vanishingOnSubmodule.1 (h hz) _ u, _root_.smul_zero, _root_.smul_zero]
  · rw [h' _ _ u]
variable {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] {S : UltrafilterModuleSystem b R G} {ι κ μ : ExponentialSizeIndexSets b} {I : ℕ → Type}
theorem into_of {t : ∀ j, I j → Matrix (κ.ι j) (ι.ι j) (R j)} {x y} : S.Into (RenamingMatrixPairSets.of fun j => Set.range (t j)) x y ↔ ∀ c, ∃ (s : S.SubobjectSequence ι) (s' : S.SubobjectSequence κ),
    cl ι s = x.step c ∧ cl κ s' = y.step c ∧ ∀ᶠ j in (b.U : Filter ℕ), ∀ i, (s j).map (t j i) ≤ s' j := into_iff.trans (forall_congr' fun c =>
  ⟨fun h => let ⟨s, s', e, e', r⟩ := h.eq; ⟨_, _, (cl_e s).trans e, (cl_e s').trans e', r.mono fun j a i =>
    (congrArg (Sub.map _) ((S.a j).one _ _)).ge.trans (a (1, _) ⟨rfl, i, rfl⟩)⟩,
  fun ⟨s, s', e, e', r⟩ => ⟨_, _, e.ge, e'.le, r.mono fun j a p ⟨m, i, q⟩ => by
    rw [m, rnR, (S.a j).one, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply, ← q]; exact a i⟩⟩)
abbrev two (b : Base) : ExponentialSizeIndexSets b := { ι := fun _ => Fin 2, small := ⟨1, .of_forall fun j => by
  have := b.ge j; have := Real.log_le_sub_one_of_pos two_pos; simp only [Fintype.card_fin, Nat.cast_ofNat]; linarith⟩ }
theorem cl_slice {x : S.X ι} {c} {U : S.SubobjectSequence (ι.mul (two b))} (h : cl _ U = (S.cp 1 x).step c) (q : Fin 2) :
    (cl ι fun j => (U j).comap (inB (R j) _ q)) = x.step c := by
  obtain ⟨y, e⟩ := cl_surj (x.step c)
  rw [← class_copy_eq_step e] at h
  have l : ∀ f : ℕ → ℝ, (ι.mul (two b)).Lil f → ι.Lil f := fun f a => a.of_abs 2 (by positivity) (.of_forall fun j => by simp; linarith)
  refine (le_antisymm (cl_le_iff.2 ((l _ (cl_le_iff.1 h.le)).of_le (.of_forall fun j => ⟨sub_nonneg.2 (sub_length_mono inf_le_left), ?_⟩)))
    (cl_le_iff.2 ((l _ (cl_le_iff.1 h.ge)).of_le (.of_forall fun j => ⟨sub_nonneg.2 (sub_length_mono inf_le_left), rel_comap (pi_le.1 le_rfl q)⟩)))).trans e
  refine le_trans (sub_le_sub_left (sub_length_mono (inf_le_inf_left _ fun z hz => ?_)) _) (rel_comap (t := inB (R j) _ q) (Sub.map_le_iff.2 le_rfl))
  simpa [act_blockInclusion_apply] using Sub.mem_pi.1 hz q
section
variable {k H σ : Type} [CommRing k] [Group H] [Fintype σ] [DecidableEq σ] {g θ g' θ' : Matrix σ σ k}
def E2 (g θ : Matrix σ σ k) : Matrix (σ × Fin 2) (σ × Fin 2) k := g ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) k) + θ ⊗ₖ single 0 1 1
theorem dualBlock_mul : E2 g θ * E2 g' θ' = E2 (g * g') (g * θ' + θ * g') := by
  simp only [E2, add_mul, mul_add, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, add_kronecker,
    show single (0 : Fin 2) (1 : Fin 2) (1 : k) * single 0 1 1 = 0 from single_mul_single_of_ne _ _ _ _ one_ne_zero _, kronecker_zero]; abel
theorem dualBlock_one : E2 (1 : Matrix σ σ k) 0 = 1 := by simp [E2]
theorem dualBlock_inv_mul {γ : (Matrix σ σ k)ˣ} (h : Commute γ.1 θ) : E2 γ⁻¹.1 (γ⁻¹.1 * -θ) * E2 γ.1 (γ.1 * θ) = 1 := by
  rw [dualBlock_mul, mul_assoc, neg_mul, ← h.eq, ← mul_add, add_neg_cancel, mul_zero, γ.inv_mul, dualBlock_one]
theorem dualBlock_block_eq (q' q) : (Matrix.of fun a' a => E2 g θ (a', q') (a, q)) = (1 : Matrix _ _ k) q' q • g + single (0 : Fin 2) (1 : Fin 2) (1 : k) q' q • θ := by
  ext; simp [E2, mul_comm]
theorem inBlock_mul_eq_dualBlock_sub : inB k σ (0 : Fin 2) * θ = (E2 g θ + (-1 : k) • E2 g (g * 0)) * inB k σ (1 : Fin 2) := by
  ext ⟨a, q⟩ a'; fin_cases q <;> simp [E2, Matrix.mul_apply, inB]
theorem map_copies_dualBlock_le {M : FiniteLengthSystem.{0} k} {s s' : M.Sub σ} (h : s ≤ s') (h' : s.map θ ≤ s') : (cpS _ s).map (E2 g (g * θ)) ≤ cpS _ (s'.map g : M.Sub σ) :=
  pi_map_pi fun q' q => by
    rw [dualBlock_block_eq]
    exact (sub_map_add_le_sup _ _ _).trans (sup_le ((sub_map_smul_le _ _ _).trans (Sub.map_mono _ h)) ((sub_map_smul_le _ _ _).trans ((Sub.map_map _ _ _).ge.trans (Sub.map_mono _ h'))))
theorem piece_le {μ : Type} [Fintype μ] [DecidableEq μ] [Nonempty σ] {M : FiniteLengthSystem.{0} k} {α : FiniteLengthSystem.Act H M} {s s' : M.Sub (σ × μ)} {d : μ → ℕ} (i : d.Injective) (q : μ)
    (h : s.map (θ ⊗ₖ (1 : Matrix μ μ k)) ≤ s') : (gradedTranslateSubmodule α (fun x => d x.2) (fun _ => 1) s).map (θ ⊗ₖ single q q 1) ≤ gradedTranslateSubmodule α (fun x => d x.2) (fun _ => 1) s' := by
  rw [show θ ⊗ₖ single q q (1 : k) = θ ⊗ₖ (1 : Matrix μ μ k) * pjR _ fun x => d x.2 = d q by
    rw [← kronecker_coordProjection (fun x => d x = d q), ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]; congr 1
    ext x x'; simp only [pjR, single_apply, i.eq_iff]; congr 1; aesop, ← Sub.map_map]
  have a := le_grR (α := α) (ρ := fun _ => 1) (d := fun x : σ × μ => d x.2) (S := s') (Classical.arbitrary σ, q)
  rw [rnR, α.one] at a
  refine (Sub.map_mono _ map_coordProjection_graded_le_gradedPiece).trans ((map_gradedPiece_le_of_triangular (d' := fun x : σ × μ => d x.2) (t := θ ⊗ₖ (1 : Matrix μ μ k)) fun x x' => ?_).trans ((gradedPiece_mono₂ h).trans a))
  obtain ⟨x, y⟩ := x; obtain ⟨x', y'⟩ := x'
  by_cases v : y = y' <;> simp [v, i.eq_iff]
variable (H) in
def G2 (Γ : Subgroup (Matrix σ σ k)ˣ) (T : Submodule k (Matrix σ σ k)) (m : ∀ γ ∈ Γ, ∀ θ ∈ T, Commute γ.1 θ) :
    Subgroup (H × (Matrix (σ × Fin 2) (σ × Fin 2) k)ˣ) where
  carrier := {p | p.1 = 1 ∧ ∃ γ ∈ Γ, ∃ θ ∈ T, p.2.1 = E2 γ.1 (γ.1 * θ)}
  one_mem' := ⟨rfl, 1, one_mem _, 0, zero_mem _, by rw [mul_zero]; exact dualBlock_one.symm⟩
  mul_mem' := fun ⟨a, γ, k, θ, l, p⟩ ⟨a', γ', k', θ', l', p'⟩ => ⟨by rw [Prod.fst_mul, a, a', one_mul], _, mul_mem k k', _, add_mem l' l, by
    rw [Prod.snd_mul, Units.val_mul, p, p', dualBlock_mul, mul_add, Units.val_mul, mul_assoc γ.1 θ, ← (m γ' k' θ l).eq, mul_assoc, mul_assoc]⟩
  inv_mem' := fun ⟨a, γ, k, θ, l, p⟩ => ⟨inv_eq_one.2 a, _, inv_mem k, _, neg_mem l,
    Units.inv_eq_of_mul_eq_one_left ((congrArg (_ * ·) p).trans (dualBlock_inv_mul (m γ k θ l)))⟩
end
theorem op_dualBlock_copies_fixed {t : ∀ j, I j → Matrix (ι.ι j) (ι.ι j) (R j)} {x} (h : S.Into (RenamingMatrixPairSets.of fun j => Set.range (t j)) x x) {γ θ : Mat R ι ι} (u : S.AsymptoticMatrixCondition γ)
    (f : S.op γ x = x) (l : ∀ j, θ j ∈ Submodule.span (R j) (Set.range (t j))) {p : Mat R (ι.mul (two b)) (ι.mul (two b))} (q : S.AsymptoticMatrixCondition p)
    (e : ∀ j, p j = E2 (γ j) (γ j * θ j)) : S.op p (S.cp 1 x) = S.cp 1 x := ext_le fun c => by
  obtain ⟨s, s', a, a', r⟩ := into_of.1 h c
  refine ⟨?_, (val_op q).ge⟩
  rw [← cl_op q (class_copy_eq_step ((cl_inf (y := s) (y' := s')).trans (by rw [a, a', inf_idem]))), ← class_copy_eq_step ((cl_op u a').trans (congrArg (Fil.step · c) f))]
  exact cl_mono (r.mono fun j r => (e j).symm ▸ map_copies_dualBlock_le inf_le_right ((Sub.map_mono _ inf_le_left).trans (sub_map_le_of_mem_span (Set.forall_mem_range.2 r) (l j))))
theorem comm {t : ∀ j, I j → Matrix (ι.ι j) (ι.ι j) (R j)} {x} (h : S.Into (RenamingMatrixPairSets.of fun j => Set.range (t j)) x x) (Γ : ∀ j, Subgroup (Matrix (ι.ι j) (ι.ι j) (R j))ˣ)
    (f : ∀ γ : ∀ j, Γ j, S.op (fun j => (γ j).1.1) x = x) (m : ∀ j i, ∀ γ ∈ Γ j, Commute γ.1 (t j i)) (c) : ∃ s s' : S.SubobjectSequence ι,
    cl ι s = x.step c ∧ cl ι s' = x.step c ∧ ∀ j i, ∀ γ ∈ Γ j, (s j).map (γ.1 * t j i) ≤ s' j := by
  have m' : ∀ j, ∀ γ ∈ Γ j, ∀ θ ∈ Submodule.span (R j) (Set.range (t j)), Commute γ.1 θ := fun j γ a θ k =>
    Submodule.span_induction (fun _ ⟨i, e⟩ => e ▸ m j i γ a) (.zero_right _) (fun _ _ _ _ => .add_right) (fun _ _ _ a => a.smul_right _) k
  obtain ⟨U, e, r⟩ := fix_rep (S := S) (ι := ι.mul (two b)) (x := S.cp 1 x) (fun j => G2 _ _ _ (m' j)) (fun p => by
    choose γ k θ l q using fun j => (p j).2.2
    rw [rename_eq_self_of_forall_eq_one fun j => (p j).2.1]
    exact op_dualBlock_copies_fixed h (.left (.refl _) (.of_forall fun j => ⟨_, (γ j).inv_mul⟩)) (f fun j => ⟨γ j, k j⟩) l
      (.left (.refl _) (.of_forall fun j => ⟨_, (p j).1.2.inv_mul⟩)) q) c
  refine ⟨_, _, cl_slice ((cl_e U).trans e) 1, cl_slice ((cl_e U).trans e) 0, fun j i γ k => Sub.map_le_iff.1 ?_⟩
  have w : ∀ θ ∈ Submodule.span (R j) (Set.range (t j)), (S.e (U j)).map (E2 γ.1 (γ.1 * θ)) ≤ S.e (U j) := fun θ l => by
    have := r j (1, ⟨_, _, mul_eq_one_comm.1 (dualBlock_inv_mul (m' j γ k θ l)), dualBlock_inv_mul (m' j γ k θ l)⟩) ⟨rfl, γ, k, θ, l, rfl⟩
    rw [rnR, (S.a j).one] at this; exact this.le
  rw [Sub.map_map, inBlock_mul_eq_dualBlock_sub (g := γ.1), ← Sub.map_map]
  exact (Sub.map_mono _ (Sub.map_le_iff.2 le_rfl)).trans ((sub_map_add_le_sup _ _ _).trans (sup_le (w _ (Submodule.subset_span ⟨i, rfl⟩))
    ((sub_map_smul_le _ _ _).trans (w _ (zero_mem _)))))
theorem into_tile {a : ∀ j, I j → Matrix (ι.ι j) (ι.ι j) (R j)} {φ : ∀ j, I j → Matrix (κ.ι j) (κ.ι j) (R j)} {τ : Mat R κ (ι.mul μ)} (q : S.AsymptoticMatrixCondition τ)
    {B : ∀ j, ι.ι j → Prop} (z : ι.Lil fun j => card (ι.ι j) - lg (vanishingOnSubmodule (S.M j) (B j)))
    (h : ∀ j i y s, ¬B j s.1 → (φ j i * τ j) y s = (τ j * a j i ⊗ₖ (1 : Matrix (μ.ι j) (μ.ι j) (R j))) y s) (u) :
    S.Into (RenamingMatrixPairSets.of fun j => Set.range (a j)) u u ↔ S.Into (RenamingMatrixPairSets.of fun j => Set.range (φ j)) (S.op τ (S.cp 1 u)) (S.op τ (S.cp 1 u)) := by
  have lo : ∀ j (y : (S.M j).Sub (ι.ι j)), cpS (μ.ι j) (y ⊓ vanishingOnSubmodule _ (B j)) ≤ vanishingOnSubmodule _ fun s => B j s.1 := fun j y x hx =>
    mem_vanishingOnSubmodule.2 fun s => mem_vanishingOnSubmodule.1 (Sub.mem_pi.1 hx s.2).2 s.1
  refine ⟨fun k => into_of.2 fun c => ?_, fun k => ?_⟩
  · obtain ⟨s, s', e, e', r⟩ := into_of.1 k c
    refine ⟨_, _, cl_op q (class_copy_eq_step ((cl_top z).trans e)), cl_op q (class_copy_eq_step e'), r.mono fun j r i => ?_⟩
    rw [Sub.map_map]
    refine (map_congr (lo j _) (h j i)).trans ?_
    rw [← Sub.map_map, ← copy_map_eq_map_kronecker_one]
    exact Sub.map_mono _ (Sub.pi_mono fun _ => (Sub.map_mono _ inf_le_left).trans (r i))
  have p := (piecesStatement_holds _ _ _ S).cp (ν := μ) 1 u
  simp only [rename_eq_self_of_forall_eq_one (S := S) (g := fun j => (1 : Rg G μ) j _) fun _ => rfl] at p
  have g := (exists_pieces_iff_graded _ (fun j q => equivFin _ q) fun j => Fin.val_injective.comp (equivFin _).injective).1 ⟨_, p⟩
  refine ((IsDirectSumOfPieces.into (fun j _ => RenamingMatrixPairSets.of (fun j => Set.range (a j)) j) p p).1 (into_iff.2 fun c => ?_)).exists.choose_spec
  obtain ⟨s, s', e, e', r⟩ := into_of.1 k c
  obtain ⟨y, hy⟩ := cl_surj (u.step c)
  have e₁ := cl_comap q (class_copy_eq_step ((cl_top z).trans hy)) e.ge
  have e₂ : (cl _ fun j => (s' j).comap (τ j)) = (S.cp 1 u).step c := (ValLat.eq_of_le_of_val_le
    ((cl_comap q (class_copy_eq_step hy) e'.ge).ge.trans (cl_mono (.of_forall fun _ => inf_le_right))) (by
      rw [← val_op q, ← e', ← (S.opV _ q).hv, cl, S.op_cls', ← cl_e]
      exact ValLat.val_mono (cl_mono (.of_forall fun j => by rw [S.e_mp, OrderIso.apply_symm_apply]; exact Sub.map_le_iff.2 le_rfl)))).symm
  refine ⟨_, _, ((cl_gr (fun _ _ _ _ => rfl) e₁).trans (congrArg (Fil.step · c) g)).ge, ((cl_gr (fun _ _ _ _ => rfl) e₂).trans (congrArg (Fil.step · c) g)).le,
    r.mono fun j r p ⟨q₀, θ, ⟨m, i, n⟩, l⟩ => ?_⟩
  rw [show p.1 = 1 from m, rnR, (S.a j).one, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply, l, show θ = a j i from n.symm]
  refine piece_le (Fin.val_injective.comp (equivFin _).injective) q₀ (Sub.map_le_iff.1 ?_)
  · rw [Sub.map_map]
    refine (map_congr (inf_le_left.trans (lo j _)) fun y s n => (h j i y s n).symm).trans ?_
    rw [← Sub.map_map]
    exact (Sub.map_mono _ (Sub.map_le_iff.2 inf_le_right)).trans (r i)

end TranscendenceDegreeOne.E
