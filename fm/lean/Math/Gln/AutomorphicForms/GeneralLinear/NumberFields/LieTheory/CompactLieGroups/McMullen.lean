import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.WeightLemmas

open Matrix Function Complex Module Topology
open GaussianFoundations.Lie (IsLie Exp Ad diff dmap)
open ModelCorollaries.Statement (Rep)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Unique.McMullenTheorem₂
attribute [local instance 100] LieRing.ofAssociativeRing
variable {G G' : Cpt} [IsLie G] [IsLie G'] {R : G → G' → Prop}

def Phi (S : Set (CompactLieAlgebra G × CompactLieAlgebra G')) : Subgroup (G × G') where
  carrier := {p | ∀ (d : ℕ) (ρ : Rep G d) (ρ' : Rep G' d) (B : Mat d), (∀ W ∈ S, B * HermitianGenerator ρ W.1 = HermitianGenerator ρ' W.2 * B) → B * (ρ p.1).1 = (ρ' p.2).1 * B}
  one_mem' := fun d ρ ρ' B _ => by simp
  mul_mem' := fun {p q} hp hq d ρ ρ' B h => by
    rw [Prod.fst_mul, Prod.snd_mul, val_mul, val_mul]; exact SemiconjBy.mul_right (hp d ρ ρ' B h) (hq d ρ ρ' B h)
  inv_mem' := fun {p} hp d ρ ρ' B h => by
    have e := hp d ρ ρ' B h
    calc B * (ρ p.1⁻¹).1 = (ρ' p.2⁻¹).1 * ((ρ' p.2).1 * B) * (ρ p.1⁻¹).1 := by rw [← mul_assoc, ← val_mul, inv_mul_cancel, val_one, one_mul]
      _ = (ρ' p.2⁻¹).1 * B := by rw [← e, mul_assoc, mul_assoc, ← val_mul, mul_inv_cancel, val_one, mul_one]

theorem closed_Phi (S : Set (CompactLieAlgebra G × CompactLieAlgebra G')) : IsClosed (Phi S : Set (G × G')) := by
  show IsClosed {p : G × G' | ∀ (d : ℕ) (ρ : Rep G d) (ρ' : Rep G' d) (B : Mat d), (∀ W ∈ S, B * HermitianGenerator ρ W.1 = HermitianGenerator ρ' W.2 * B) → B * (ρ p.1).1 = (ρ' p.2).1 * B}
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun d => isClosed_iInter fun ρ => isClosed_iInter fun ρ' => isClosed_iInter fun B => isClosed_iInter fun _ => isClosed_eq ?_ ?_
  · exact continuous_const.matrix_mul ((continuous_mats ρ).comp continuous_fst)
  · exact ((continuous_mats ρ').comp continuous_snd).matrix_mul continuous_const

theorem Exp_Phi {S : Set (CompactLieAlgebra G × CompactLieAlgebra G')} {W} (m : W ∈ S) (t : ℝ) : (Exp (t • W.1), Exp (t • W.2)) ∈ Phi S := fun d ρ ρ' B h => by
  simp only [rep_Exp, hermitianGenerator_smul]
  exact semi_exp (by simp only [mul_smul_comm, smul_mul_assoc, h W m])

theorem onto [ConnectedSpace G] {K : Cpt} (f : K →* G) (c : Continuous f) {S : Set (CompactLieAlgebra G)} (s : LieSubalgebra.lieSpan ℝ (CompactLieAlgebra G) S = ⊤)
    (h : ∀ W ∈ S, ∀ t : ℝ, Exp (t • W) ∈ f.range) : Surjective f := by
  have k : IsClosed (f.range : Set G) := (isCompact_range c).isClosed
  refine MonoidHom.range_eq_top.1 (GaussianFoundations.Lie.eq_top_of_Exp_mem fun X => GaussianFoundations.Lie.Exp_mem k ?_)
  have : LieSubalgebra.lieSpan ℝ (CompactLieAlgebra G) S ≤ GaussianFoundations.Lie.subAlg f.range := LieSubalgebra.lieSpan_le.2 fun W m => (GaussianFoundations.Lie.mem_subAlg k).2 (h W m)
  exact this (s ▸ trivial)

theorem inside (h1 : St_char) (h5 : St_pair) (M : Match R) {S : Set (CompactLieAlgebra G × CompactLieAlgebra G')}
    (h : ∀ (d : ℕ) (ρ : Rep G d) (ρ' : Rep G' d), IrrOn Set.univ ρ → AgreeOnRelated R (tr ρ) (tr ρ') → ∃ B : Mat d, Bᴴ * B = 1 ∧ ∀ W ∈ S, B * HermitianGenerator ρ W.1 = HermitianGenerator ρ' W.2 * B)
    (p) (m : p ∈ Phi S) : R p.1 p.2 := by
  refine (h5 G G' R M).2.1 _ _ fun f f' c _ w => ?_
  suffices ∃ f'', AgreeOnRelated R f f'' ∧ f p.1 = f'' p.2 by
    obtain ⟨f'', w', e⟩ := this
    obtain ⟨g, hg⟩ := M.2.total p.2
    rw [e, ← w' _ _ hg, w _ _ hg]
  clear w
  replace c := ((h1 G).1 f).1 c
  induction c using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨d, ρ, i, rfl⟩ := hx
    obtain ⟨ρ', w, -⟩ := (h5 G G' R M).2.2.1 d ρ
    obtain ⟨B, u, b⟩ := h d ρ ρ' i w
    refine ⟨_, w, ?_⟩
    calc tr ρ p.1 = (Bᴴ * (B * (ρ p.1).1)).trace := by rw [← mul_assoc, u, one_mul, tr]
      _ = _ := by rw [m d ρ ρ' B b, trace_mul_comm, mul_assoc, mul_eq_one_comm.1 u, mul_one, tr]
  | zero => exact ⟨0, fun _ _ _ => rfl, rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨x', a, b⟩ := hx
    obtain ⟨y', a', b'⟩ := hy
    exact ⟨x' + y', fun g g' q => by simp [a g g' q, a' g g' q], by simp [b, b']⟩

theorem iso [ConnectedSpace G] [ConnectedSpace G'] (h5 : St_pair) (M : Match R) {S : Set (CompactLieAlgebra G × CompactLieAlgebra G')} (i : ∀ p ∈ Phi S, R p.1 p.2)
    (s : LieSubalgebra.lieSpan ℝ (CompactLieAlgebra G) (Prod.fst '' S) = ⊤) (s' : LieSubalgebra.lieSpan ℝ (CompactLieAlgebra G') (Prod.snd '' S) = ⊤) : ∃ φ : G ≃ₜ* G', ∀ g, R g (φ g) := by
  let K := (G.prod G').sub (Phi S) (closed_Phi S)
  let f : K →* G := (MonoidHom.fst G G').comp (Phi S).subtype
  let f' : K →* G' := (MonoidHom.snd G G').comp (Phi S).subtype
  have c : Continuous f := continuous_fst.comp continuous_subtype_val
  have c' : Continuous f' := continuous_snd.comp continuous_subtype_val
  have o : ∀ x : K, f x = 1 ↔ f' x = 1 := fun x => (h5 G G' R M).1.2.2.2.2 _ _ (i x.1 x.2)
  have b : Bijective f := ⟨(injective_iff_map_eq_one f).2 fun x e => Subtype.ext (Prod.ext e ((o x).1 e)),
    onto f c s (by rintro _ ⟨W, m, rfl⟩ t; exact ⟨⟨_, Exp_Phi m t⟩, rfl⟩)⟩
  have b' : Bijective f' := ⟨(injective_iff_map_eq_one f').2 fun x e => Subtype.ext (Prod.ext ((o x).2 e) e),
    onto f' c' s' (by rintro _ ⟨W, m, rfl⟩ t; exact ⟨⟨_, Exp_Phi m t⟩, rfl⟩)⟩
  have : CompactSpace K := K.cpt
  refine ⟨(GaussianFoundations.Lie.equivOfBijective f c b).symm.trans (GaussianFoundations.Lie.equivOfBijective f' c' b'), fun g => ?_⟩
  obtain ⟨x, rfl⟩ := (GaussianFoundations.Lie.equivOfBijective f c b).surjective g
  rw [ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.symm_apply_apply]
  exact i x.1 x.2

variable {r d : ℕ} {j : RealCoordinateSpace₂ r →ₗ[ℝ] CompactLieAlgebra G} {j' : RealCoordinateSpace₂ r →ₗ[ℝ] CompactLieAlgebra G'} {H : RealCoordinateSpace₂ r} (P : Pin j H) (P' : Pin j' H) (t : ∀ Z, R (Exp (j Z)) (Exp (j' Z)))
  {ρ : Rep G d} {ρ' : Rep G' d}
include P P' t
theorem mult (h14 : St_wt) (w : AgreeOnRelated R (tr ρ) (tr ρ')) (μ) : finrank ℂ (sp (HermitianGenerator ρ ∘ j) μ) = finrank ℂ (sp (HermitianGenerator ρ' ∘ j') μ) :=
  mult_eq h14 (toral_hermitianGenerator_comp ρ j P.reg.1.lie) (toral_hermitianGenerator_comp ρ' j' P'.reg.1.lie) (fun Z => by simpa only [tr, rep_Exp, Function.comp_apply] using w _ _ (t Z)) μ

variable [ConnectedSpace G] [ConnectedSpace G']
theorem high (h6 : St_classes) (h14 : St_wt) (h21 : St_top) (M : Match R) (w : AgreeOnRelated R (tr ρ) (tr ρ')) (i : IrrOn Set.univ ρ) {μ v} (hv : High (HermitianGenerator ρ ∘ j) (P.e ρ) μ v) :
    IrrOn (G0 G') ρ' ∧ ∃ v', High (HermitianGenerator ρ' ∘ j') (P'.e ρ') μ v' := by
  have i' := irr_top (((h6 G G' R M).irr _ _ _ _ w).2.1 i)
  obtain ⟨μ', v', hv'⟩ := (h21 G' r j' H P' d ρ').2.1 i.1
  obtain rfl : μ = μ' := eq_of_cones (fun i => (P.pos i).1) (fun i => (P'.pos i).1)
    ((((h21 G r j H P d ρ).2.2 μ v hv).2 (irr_top i)).2.2 _ (ne_bot_of_mult (mult P P' t h14 w μ').symm (ne_bot_of_mem hv'.2.1 hv'.1)))
    ((((h21 G' r j' H P' d ρ').2.2 μ' v' hv').2 i').2.2 _ (ne_bot_of_mult (mult P P' t h14 w μ) (ne_bot_of_mem hv.2.1 hv.1)))
  exact ⟨i', v', hv'⟩

theorem cone_le (h5 : St_pair) (h6 : St_classes) (h14 : St_wt) (h17 : St_words) (h21 : St_top) (h23 : SatoTateAuxiliaryProperty) (M : Match R) : cone P.a ≤ cone P'.a := by
  refine AddSubmonoid.closure_le.2 ?_
  rintro _ ⟨i, rfl⟩
  obtain ⟨d, ρ, μ, v, ir, hv, -, n⟩ := (h23 G r j H P).2 i
  obtain ⟨ρ', w, -⟩ := (h5 G G' R M).2.2.1 d ρ
  obtain ⟨ir', v', hv'⟩ := high P P' t h6 h14 h21 M w ir hv
  have q := h17 _ _ _ _ _ _ _ _ _ (h21 G r j H P d ρ).1 hv
  have := (((h21 G' r j' H P' d ρ').2.2 μ v' hv').2 ir').2.2 _ (ne_bot_of_mult (mult P P' t h14 w _) (ne_bot_of_mem (q.1 [i]) (mt (q.2.2.1 i).1 n)))
  simpa using this

end GeneralLinearForms.Unique.McMullenTheorem₂

namespace GeneralLinearForms.Unique
open McMullenTheorem₂
theorem mcMullen_theorem_of_lie_theory (h1 : St_char) (h5 : St_pair) (h6 : St_classes) (h14 : St_wt) (h16 : St_indep) (h17 : St_words) (h20 : St_pin) (h21 : St_top) (h23 : SatoTateAuxiliaryProperty)
    (h25 : St_tori) : McMullenTheorem := by
  intro G G' _ _ _ _ R M
  obtain ⟨r, j, j', H, g, g', t⟩ := h25 G G' R M
  obtain ⟨n, π, i⟩ := exists_faithful G
  obtain ⟨π', w, q⟩ := (h5 G G' R M).2.2.1 n π
  have i' : Injective π' := (injective_iff_map_eq_one π').2 fun x e => by
    obtain ⟨y, hy⟩ := M.2.total x
    have : y = 1 := (injective_iff_map_eq_one π).1 i y ((q.2.2.2.2 y x hy).2 e)
    simpa [this] using (h5 G G' R M).1.2.2.2.2 y x hy
  obtain ⟨P, N⟩ := h20 G r n j H π i g
  obtain ⟨P', N'⟩ := h20 G' r n j' H π' i' g'
  obtain ⟨σ, a⟩ := h16.2 r _ _ P.a P'.a P.indep P'.indep
    (le_antisymm (cone_le P P' t h5 h6 h14 h17 h21 h23 M) (cone_le (R := flip R) P' P t h5 h6 h14 h17 h21 h23 M.symm))
  have T := toral_hermitianGenerator_comp π j g.1.lie
  have e : ∀ Z Z', ((HermitianGenerator π ∘ j) Z * (HermitianGenerator π ∘ j) Z').trace = ((HermitianGenerator π' ∘ j') Z * (HermitianGenerator π' ∘ j') Z').trace := fun Z Z' => by
    rw [((h14 r).2 _ _ T).2.1, ((h14 r).2 _ _ (toral_hermitianGenerator_comp π' j' g'.1.lie)).2.1]
    simp only [mult P P' t h14 w]
  have h : ∀ i, P'.h (σ i) = P.h i := fun k => by
    refine g.1.1 (Hm_injective_of_injective π i (sub_eq_zero.1 ?_))
    have := T.1.map_sub (P'.h (σ k)) (P.h k)
    refine this.symm.trans (herm_zero (T.2 _).1 ?_)
    nth_rw 1 [this]
    rw [sub_mul, trace_sub, e, N, N', ← a, Function.comp_apply, sub_self]
  let S : Set (CompactLieAlgebra G × CompactLieAlgebra G') := (Set.range fun Z => (j Z, j' Z)) ∪ (Set.range fun i => (P.X i, P'.X (σ i))) ∪ Set.range fun i => (P.Y i, P'.Y (σ i))
  refine iso h5 M (S := S) (inside h1 h5 M fun d ρ ρ' ir w => ?_) ?_ ?_
  · obtain ⟨μ, v, hv⟩ := (h21 G r j H P d ρ).2.1 ir.1
    obtain ⟨-, v', hv'⟩ := high P P' t h6 h14 h21 M w ir hv
    have L := (h21 G' r j' H P' d ρ').1
    obtain ⟨B, u, b, b'⟩ := (h17 _ _ _ _ _ _ _ _ _ (h21 G r j H P d ρ).1 hv).2.2.2 d (HermitianGenerator ρ' ∘ j') (P'.e ρ' ∘ σ) v'
      ⟨L.1, fun i => a ▸ L.2.1 (σ i), fun i k => by simpa [h] using L.2.2 (σ i) (σ k)⟩ ⟨hv'.1, hv'.2.1, fun i => hv'.2.2 _⟩
      (((h21 G r j H P d ρ).2.2 μ v hv).2 (irr_top ir)).1
    refine ⟨B, u, ?_⟩
    rintro _ ((⟨Z, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact b Z
    · simp only [X_eq, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, b', Function.comp_apply]
    · simp only [Y_eq, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, b', Function.comp_apply]
  · simp only [S, Set.image_union, ← Set.range_comp]; exact P.span
  · simp only [S, Set.image_union, ← Set.range_comp]
    have := P'.span
    rwa [← σ.surjective.range_comp P'.X, ← σ.surjective.range_comp P'.Y] at this
end GeneralLinearForms.Unique
