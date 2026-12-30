import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.JetsOfGeneratorsEnv
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.TranslationsEnv
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.DegreeOnePoint.ImageStatement

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems JetModuleSystems.Vl JetModuleSystems.UltrafilterModuleSystem PP Classical
open MumfordTateTateForms.N (mx Tri)
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open MvPowerSeries (coeff constantCoeff)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx Cx.Pt
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax}
variable {π : c.Pt p} {ι : ExponentialSizeIndexSets c.b} {e : BoxSides c.b c.V} {u : c.S.X ((ι.mul c.β).mul e.ix)} {Λ : π.Loc} {z : π.w.S.X (Λ.I ι)} (R : Le' (c := c) 4 1 (π.r ·))
open Cx.Pt.Loc
include R
theorem v_mul (h : Λ.V u z) (W : WholeJets Λ e) (f : Fam e u) {i : Fin n} {a : ℕ → ℕ} {s : Mat π.o.O (Λ.I ι) (Λ.I ι)} (q : π.w.S.AsymptoticMatrixCondition s)
    (d : ∀ j y x, s j y x = if y.1.1 = x.1.1 ∧ y.2 = x.2 ∧ mon y.1.2 = mon x.1.2 + .single i (a j) then 1 else 0) : π.w.S.op s z = z := UltrafilterModuleSystem.ext_le fun t => ⟨by
  obtain ⟨e', u', U, X⟩ := Fit.up W f
  have L := IsLinked₂.up U
  obtain ⟨F', G⟩ := L.cg t
  obtain ⟨x, _, a₁, _, a₂⟩ := L.gd t F' G
  have w := (h.max L.nice G le_rfl (nearModuleBound_of_has_generators Λ.gp Λ.tm (SidesAgreeExceptOrderOne.le X) (a₂.mono fun _ b => b.1))).antisymm
    ((V.im R h X Λ.tm L t _ (cl_red a₁)).ge.trans (UltrafilterModuleSystem.cl_mono (.of_forall (cM_le x))))
  exact (cl_op q w).ge.trans ((UltrafilterModuleSystem.cl_mono (.of_forall fun j => mul_le_pi _ (fun q y s => π.o.rs j (π.TT (Λ.ph j q.1) (sf (Λ.w j) q.2)
    (gn p c j ((Λ.N j + 1) * ∑ u, Λ.a.e j u) (e'.e j) _ y s))) (fun _ _ _ => Pw.residue_jetMatrix _ _) (d j))).trans w.le), (val_op q).ge⟩
theorem v_img (h : Λ.V u z) (X : Λ.LocalJetData e) (f : Fam e u) {a : ℕ → ℂ_[p]} {η : ℕ → ℕ} {t} (l : Lil c.b (η ·) (π.r ·))
    (d : ∀ᶠ j in c.UU, a j ∈ PadicFieldIntegerSubring (π.o.k j) ∧ ((p : ℝ) ^ η j)⁻¹ ≤ ‖a j‖ ∧ π.Red (Λ.row ι e (a j) j) (t j)) : Img π.w.S t (π.w.D.red u) z := by
  obtain ⟨C, sr⟩ := src_le (ι := ι) R X
  obtain ⟨m, T⟩ : ∃ m, Λ.Tm m := ⟨_, Λ.tm⟩
  have E : ∀ᶠ j in c.UU, (∃ r : π.o.O j, (p : π.o.O j) ^ m j • t j = r • Λ.cM ι e m Λ.ph j) ∧ ∃ r : π.o.O j, (p : π.o.O j) ^ η j • Λ.cM ι e m Λ.ph j = r • t j := by
    filter_upwards [d, Λ.psi, Λ.gp, Λ.iw, T.1, SidesAgreeExceptOrderOne.le X] with j ⟨a₁, a₂, a₃⟩ ps gp iw T le
    have a0 : 0 < ‖a j‖ := (inv_pos.2 (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _)).trans_le a₂
    have pw : ∀ i : ℕ, (p : ℂ_[p]) ^ i ∈ PadicFieldIntegerSubring (π.o.k j) := fun i => pow_mem (natCast_mem _ _) _
    have b : (p : ℂ_[p]) ^ η j / a j ∈ PadicFieldIntegerSubring (π.o.k j) := mem_admissible_iff.2 ⟨div_mem (mem_admissible_iff.1 (pw _)).1 (mem_admissible_iff.1 a₁).1, by
      rwa [norm_div, div_le_one a0, norm_pow, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p, inv_pow]⟩
    have key : ∀ y s, ∃ G : ℂ_[p], a j * G ∈ PadicFieldIntegerSubring (π.o.k j) ∧ (p : ℂ_[p]) ^ m j * G ∈ PadicFieldIntegerSubring (π.o.k j) ∧ t j y s = π.o.rd j (a j * G) ∧
        Λ.cM ι e m Λ.ph j y s = π.o.rd j ((p : ℂ_[p]) ^ m j * G) := fun y s => by
      obtain ⟨v, v'⟩ := a₃ y s
      have r₁ : Λ.row ι e (a j) j y s = a j * coeff (mon y.1.2) (π.TT (Λ.ph j y.2.1) (sf (Λ.w j) y.2.2) (c.cov.gen j _ (e.e j) y.1.1 s)) := by
        rw [Loc.row, Cov.gen, rowS, ps, blockDiagonal_apply_eq]
        split_ifs
        · exact congrArg _ (mon_z (Λ.o.pos j) _ _)
        · simp
      have r₂ : coeff (mon y.1.2) (π.TT (Λ.ph j y.2.1) (sf (Λ.w j) y.2.2) (gn p c j (m j) (e.e j) _ y.1.1 s)) = (p : ℂ_[p]) ^ m j *
          coeff (mon y.1.2) (π.TT (Λ.ph j y.2.1) (sf (Λ.w j) y.2.2) (c.cov.gen j _ (e.e j) y.1.1 s)) := by
        rw [gn, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow, map_natCast, p_coeff]
      exact ⟨_, r₁ ▸ v, r₂ ▸ (gp _).generator_mem_integralSeries (iw.sf _) le T _ _ _, v'.trans ((Pw.placeReduction_eq_projection v).symm.trans (congrArg _ r₁)), congrArg (π.o.rd j) r₂⟩
    refine ⟨⟨π.o.rd j (a j), Matrix.ext fun y s => ?_⟩, π.o.rd j (p ^ η j / a j * p ^ m j), Matrix.ext fun y s => ?_⟩ <;> obtain ⟨G, k₁, k₂, k₃, k₄⟩ := key y s <;>
      rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, k₃, k₄, ← Pw.placeReduction_prime_pow]
    · rw [← Pw.placeReduction_mul (pw _) k₁, ← Pw.placeReduction_mul a₁ k₂, mul_left_comm]
    · rw [← Pw.placeReduction_mul (pw _) k₂, ← Pw.placeReduction_mul (mul_mem b (pw _)) k₁]
      congr 1; field_simp [norm_pos_iff.1 a0]
  refine .of_eq sr fun x s hs => (V.im R h X T (.refl f) x _ ((cl_e s).trans hs)).symm.trans ?_
  rw [← cl_e]
  simp only [π.w.S.e_mp]
  refine le_antisymm (cl_pow l (E.mono fun j ⟨_, _, b'⟩ => ?_)) (cl_pow T.2 (E.mono fun j ⟨⟨_, b'⟩, _⟩ => ?_)) <;>
    (rw [Sub.map_map, Matrix.smul_mul, Matrix.one_mul, b']; exact sub_map_smul_le _ _ _)
theorem values_on_branches (B : ∀ u, Fam (ι := ι) e u → Λ.V u (Λ.bar u)) (i : Fin n) (x : ℂ_[p]) (x' : ∀ j, π.o.O j) (X : Λ.LocalJetData e) (hx : ∀ f, f.1 = yy Φ i → π.φ₀ f = x)
    (hx' : ∀ᶠ j in c.UU, ∃ h, x' j = π.o.π j ⟨x, h⟩) : ∃ (ν : ExponentialSizeIndexSets c.b) (f : ∀ j, Λ.B.ι j ↪ ν.ι j) (C : ℝ) (Θ Θ₀ : Mat π.o.O ((ι.mul Λ.o.ix).mul ν) ((ι.mul c.β).mul e.ix))
      (y : _ → (∀ j, ν.ι j) → π.w.S.X (ι.mul Λ.o.ix)), π.w.S.AsymptoticMatrixCondition Θ₀ ∧ (∀ᶠ j in c.UU, (card (ν.ι j) : ℝ) ≤ C * card (Λ.B.ι j) ∧
        Tri (fun a => (a.1.2 i : ℕ)) (fun a => (a.2 (Sum.inl i) : ℕ)) (Θ j) (Θ₀ j)) ∧ ∀ u, Fam (ι := ι) e u →
      π.w.S.IsDirectSumOfPieces (π.w.S.op Θ (π.w.S.op (trI _ e (Sum.inl i) x') (π.w.D.red u))) (y u) ∧ π.w.S.IsDirectSumOfPieces (Λ.bar u) (fun q => y u fun j => f j (q j)) ∧
        ∀ u', Fam e u' → ∀ᶠ q in JetModuleSystems.most ν, dist (y u q) (y u' q) ≤ dist u u' := by
  obtain ⟨Ψ, f, H⟩ := ex_tot π
  obtain ⟨C, s⟩ := Λ.exists_card_index_le_const_mul
  obtain ⟨m, T⟩ : ∃ m, Λ.Tm m := ⟨_, Λ.tm⟩
  let Θ : (∀ j, PS n (π.o.O j) → PS n (π.o.O j)) → Mat π.o.O ((ι.mul Λ.o.ix).mul (c.β.mul Λ.a.ix)) ((ι.mul c.β).mul e.ix) := fun τ j y s => if y.1.1 = s.1.1 then coeff (mon y.1.2)
    (τ j (π.o.rs j (Pt.FrameSeries (m j) (Ψ j y.2.1) (sf (Λ.w j) y.2.2) s.1.2 fun u => s.2 (Sum.inr u))) * trP (Function.update (fun v => π.o.rd j (π.x v)) i 0) fun v => s.2 (Sum.inl v)) else 0
  have E : ∀ᶠ j in c.UU, Λ.cM ι e m Ψ j = Θ (fun _ => id) j * trI _ e (Sum.inl i) x' j := by
    filter_upwards [H, T.1, SidesAgreeExceptOrderOne.le X, Λ.iw, hx'] with j H T l w ⟨v₀, v'⟩
    ext y s
    rw [mul_translationMatrix_apply, Loc.cM, (H.1 _).residueSeries_generator (w.sf _) l T]
    by_cases a : y.1.1 = s.1.1
    · rw [if_pos a, show ∏ v, _ = trP (fun v => π.o.rd j (π.x v)) fun v => s.2 (Sum.inl v) from rfl, translatedMonomial_eq_sum_choose (i := i) _ _ (s.2 (Sum.inl i)).2, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_smul_comm, map_smul, smul_eq_mul, show π.x i = x from hx _ rfl, Pw.placeReduction_eq_projection v₀, ← v']
      refine congrArg _ (Eq.trans ?_ (if_pos a).symm)
      congr 3
      · exact congrArg _ (funext fun u => congrArg Fin.val (Function.update_of_ne (α := c.V) Sum.inr_ne_inl _ s.2).symm)
      · exact Function.update_eq_iff.2 ⟨congrArg Fin.val (Function.update_self _ _ s.2).symm, fun u b => congrArg Fin.val (Function.update_of_ne (α := c.V) (Sum.inl_injective.ne b) _ s.2).symm⟩
    · rw [if_neg a, map_zero]
      exact (Finset.sum_eq_zero fun k _ => (congrArg _ (if_neg a)).trans (mul_zero _)).symm
  have q := quasiInvertible_cyclicMatrix (ι := ι) R X H T
  have q' := (q.nr (.of_eq E)).of_mul (.refl _)
  have L := moduleSystemLawsStatement_holds _ _ _ π.w.S
  have Vt := fun u (a : Fam (ι := ι) e u) => stepwiseImage_jets_of_generators R X H T (.refl a)
  choose y hy using fun u => show ∃ y, Fam (ι := ι) e u → π.w.S.IsDirectSumOfPieces (π.w.S.op (Λ.cM ι e m Ψ) (π.w.D.red u)) y from
    (Classical.em _).elim (fun a => (Vt u a).pc.1.imp fun _ b _ => b) fun a => ⟨fun _ => 0, fun b => (a b).elim⟩
  refine ⟨_, Λ.emb f, C, Θ fun _ => id, Θ fun _ => cut0 i, y, nearlyInvertible_of_total R X H T (.of_forall fun j => ⟨_, cut0 i, fun F => show cut0 i F 0 = coeff 0 F from if_pos rfl, fun _ _ => rfl⟩),
    s.mono fun j s => ⟨s, fun y z => ?_⟩, fun u a => ⟨?_, (Vt u a).sub _ s (IsLinked₂.refl a).nice ((B u a).congr ((χ_emb H).mono fun _ => Eq.symm)) (hy u a), fun u' a' =>
      (((Vt u a).pc.2 _ (hy u a)).and ((Vt u' a').pc.2 _ (hy u' a'))).mono fun _ b => b.1.lip (IsLinked₂.refl a).nice b.2⟩⟩
  · by_cases a : y.1.1 = z.1.1
    · simp only [Θ, if_pos a]; exact tri_cut (i := i) _ _ (fun v => z.2 (Sum.inl v)) (mon y.1.2)
    · simp only [Θ, if_neg a, ite_self, implies_true, and_self]
  · rw [← L.op_mul _ _ q'.1 q'.2, L.op_nr _ _ q (.of_eq E)]; exact hy u a

end TranscendenceDegreeOne.E
