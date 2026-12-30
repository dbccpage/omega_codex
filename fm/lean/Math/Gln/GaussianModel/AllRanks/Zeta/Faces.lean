import Gln.GaussianModel.AllRanks.ThetaLift.LeviConstantTerms
import Gln.GaussianModel.AllRanks.Zeta.FunctionalEquation

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Grand.Jacquet

open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Topology Grand.Cusp
open Filter hiding join
open MeasureTheory hiding integral
open Grand.Edge (Mat rationalMatrix IsRapid IsBruhat hat power norm_power continuous_power)
open Real (exp)
open scoped ENNReal Classical
open Grand.Edge (join block parabolic face)
open RamanujanBound.Cusp.Volume (corner)
open Module (finrank)

variable {n a b N k : ℕ} {E : Type} [Field E] [NumberField E] {F : Mat n (n + 1) E → ℂ} {Φ : Mat a b E → ℂ} {C : Set (GA (n + 1) E)}

def sect (i : Bool) (F : Mat n (n + 1) E → ℂ) (h : GA (n + 1) E) : Mat n n E → ℂ := face i fun Y => F (Y * h.1)

section

variable {R : Type} [CommRing R]

theorem join_corner (X : Matrix (Fin n) (Fin n) R) (v) (d : Rˣ) : join X v * (corner (.last n) d).1 = join X (d.1 • v) := by
  ext i j; cases j using Fin.lastCases <;> simp [Volume.coe_corner, join, mul_comm]

theorem neg_join (X : Matrix (Fin n) (Fin n) R) (v) : -join X v = join (-X) (-v) := by ext i j; cases j using Fin.lastCases <;> simp [join]

omit [CommRing R] in
theorem continuous_join [TopologicalSpace R] {Z : Type} [TopologicalSpace Z] {X : Z → Matrix (Fin n) (Fin n) R} {v : Z → Fin n → R} (p : Continuous X) (q : Continuous v) :
    Continuous fun z => join (X z) (v z) := continuous_matrix fun i j => by
  cases j using Fin.lastCases
  · simpa [join] using! (continuous_apply i).comp q
  · simpa [join] using p.matrix_elem i _

def flip (g : GL (Fin n) R) : GL (Fin n) R := (dual g)⁻¹

theorem coe_flip (g : GL (Fin n) R) : (flip g).1 = g.1ᵀ := rfl
@[simp] theorem flip_flip (g : GL (Fin n) R) : flip (flip g) = g := rfl
theorem flip_mul (g h : GL (Fin n) R) : flip (g * h) = flip h * flip g := by simp [flip]
@[fun_prop] theorem continuous_flip [TopologicalSpace R] [IsTopologicalRing R] : Continuous (flip : GL (Fin n) R → _) := continuous_dual.inv

end

@[simp] theorem detPos_flip (g : GA n E) : detPos (flip g) = detPos g := by simp [flip]
@[simp] theorem power_flip (z) (g : GA n E) : power z (flip g) = power z g := by simp [power]
theorem preserving_flip : MeasurePreserving flip (.haar : Measure (GA n E)) .haar := (Measure.measurePreserving_inv _).comp preserving_dual
theorem integral_flip (u : GA n E → ℂ) : ∫ g, u (flip g) ∂.haar = ∫ g, u g ∂.haar := (integral_dual (u ·⁻¹)).trans (integral_inv_eq_self ..)

theorem integral_mulVec (f : (Fin n → Adele E) → ℂ) (g : GA n E) : ∫ x, f (g.1 *ᵥ x) = power (-1) g * ∫ x, f x := by
  simpa only [coe_flip, vecMul_transpose, power_flip] using Edge.integral_vecMul f (flip g)

theorem bruhat_right (h : IsBruhat Φ) (g : GA b E) : IsBruhat fun Y : Mat a b E => Φ (Y * g.1) := by simpa using h.slide 1 g
theorem bruhat_transpose (h : IsBruhat Φ) : IsBruhat fun X : Mat b a E => Φ Xᵀ := Edge.bruhat_reindex h (.prodComm _ _)
theorem bruhat_sect (b : IsBruhat F) (i h) : IsBruhat (sect i F h) := (bruhat_right b h).face i

theorem tilde_transpose (Φ : Mat a b E → ℂ) (X) : tilde (fun X : Mat b a E => Φ Xᵀ) X = tilde Φ Xᵀ := by
  simp only [tilde, Edge.hat_eq]
  rw [← Edge.integral_reindex (.prodComm _ _)]
  congr! 6 with y
  exact (trace_transpose_mul ..).trans (by rw [transpose_transpose]; rfl)

theorem Under.transpose {K} (u : Under N k K Φ) : Under N k K fun X : Mat b a E => Φ Xᵀ :=
  ⟨u.1, fun X => major_transpose X ▸ u.direct Xᵀ, fun X => by simpa only [tilde_transpose, major_transpose] using u.dual Xᵀ⟩

theorem tilde_right (Φ : Mat a b E → ℂ) (g : GA b E) (X) : tilde (fun Y : Mat a b E => Φ (Y * g.1)) X = power (-a) g * tilde Φ (X * (dual g).1) := by
  simpa [tilde, power, coe_dual, -coe_units_inv] using Edge.hat_slide (Φ := Φ) 1 g Xᵀ

theorem tilde_face (b : IsBruhat F) (i) : tilde (face i F) = face (!i) (tilde F) := by
  have one {F : Mat n (n + 1) E → ℂ} (b : IsBruhat F) : tilde (face true F) = face false (tilde F) := funext fun X => by
    have := Edge.transform_elim b.join.toRapid (fun p => X p.1 p.2) 0
    simp only [transform_zero] at this
    refine this.symm.trans ?_
    let e : Fin n × Fin n ⊕ Fin n ≃ Fin n × Fin (n + 1) := ⟨Sum.elim (fun p => (p.1, p.2.castSucc)) (·, .last n), fun p => p.2.lastCases (.inr p.1) fun j => .inl (p.1, j),
      by rintro (_ | _) <;> simp, fun ⟨_, j⟩ => by cases j using Fin.lastCases <;> simp⟩
    rw [transform, ← Edge.integral_reindex e]
    refine congrArg _ (funext fun y => congrArg₂ (fun Y t => F Y * psi (-t)) ?_ ?_)
    · ext i j; cases j using Fin.lastCases <;> simp [join, e]
    · refine .trans ?_ (e.sum_comp _); simp [dotProduct, e, join]
  cases i
  swap; · exact one b
  obtain ⟨G, g, rfl⟩ : ∃ G, IsBruhat G ∧ tilde G = F :=
    have ⟨G, g, e⟩ := Edge.exists_transform b; ⟨fun X => G fun p => X p.1 p.2, g, funext fun X => congrFun e fun p => X p.1 p.2⟩
  ext X
  rw [← one g, tilde_tilde (g.face _)]
  simp only [face, Bool.not_false, ite_true, tilde_tilde g, neg_join]
  exact (integral_neg_eq_self (fun v => G (join (-X) v)) volume).symm

theorem tilde_sect (b : IsBruhat F) (i h X) : tilde (sect i F h) X = power (-n) h * sect (!i) (tilde F) (dual h) X := by
  rw [sect, tilde_face (bruhat_right b h)]; cases i <;> simp [sect, face, tilde_right, integral_const_mul]

theorem sect_parabolic (x A h X) : sect true F (parabolic true x A * h) X = sect true F h (X * A.1) := by
  simpa [sect, face, ← Matrix.mul_assoc, Edge.val_parabolic_true, Edge.join_mul] using integral_add_right_eq_self (fun v => F (join (X * A.1) v * h.1)) (X *ᵥ x)

theorem sect_corner (i d h) : sect i F (corner (.last n) d * h) = fun X => power (-(i.toNat * n)) (corner (.last n) d : GA _ E) * sect i F h X := by
  ext X
  cases i <;> simp only [sect, face, Units.val_mul, ← Matrix.mul_assoc, join_corner]
  · simp
  · have := integral_mulVec (fun v => F (join X v * h.1)) (GeneralLinearGroup.scalar _ d)
    simpa [power, detPos, mul_assoc] using this

theorem major_join (X : Mat n n E) (v) : major N k (join X v) = major N k X * ∏ i, envelope N k (v i) := by
  simp [major, Fintype.prod_prod_type, Fin.prod_univ_castSucc, join, Finset.prod_mul_distrib]

theorem exists_join_le (r : IsRapid F) (c : IsCompact C) : ∃ N ≠ 0, ∀ k, ∃ e, Integrable e ∧ 0 ≤ e ∧ ∀ h ∈ C, ∀ X v, ‖F (join X v * h.1)‖ ≤ e v * major N k X := by
  obtain ⟨N, ne, l⟩ := r.le_envelope (isCompact_singleton (x := 1)) c
  refine ⟨N, ne, fun k => ?_⟩
  obtain ⟨K, p, l⟩ := l (k + (finrank ℚ E + 1))
  have q (v : Fin n → Adele E) : 0 ≤ K * ∏ i, envelope N (k + (finrank ℚ E + 1)) (v i) := mul_nonneg p (Finset.prod_nonneg fun _ _ => envelope_nonneg)
  refine ⟨_, (Integrable.fintype_prod (f := fun _ => envelope N (k + (finrank ℚ E + 1))) fun _ => integrable_envelope (F := E) ne (by omega)).const_mul K, q, fun h m X v => ?_⟩
  have := l 1 rfl h m (join X v)
  rw [inv_one, Units.val_one, Matrix.one_mul, ← major, major_join, ← mul_assoc, mul_right_comm] at this
  exact this.trans (mul_le_mul_of_nonneg_left (major_mono (by simp)) (q v))

theorem exists_sect_le (r : IsRapid F) (c : IsCompact C) (i) : ∃ N ≠ 0, ∀ k, ∃ K ≥ 0, ∀ h ∈ C, ∀ X, ‖sect i F h X‖ ≤ K * major N k X := by
  obtain ⟨N, ne, l⟩ := exists_join_le r c
  refine ⟨N, ne, fun k => ?_⟩
  obtain ⟨e, int, p, l⟩ := l k
  cases i
  · exact ⟨_, p 0, fun h m X => l h m X 0⟩
  · exact ⟨∫ v, e v, integral_nonneg p, fun h m X => (norm_integral_le_of_norm_le (int.mul_const _) (.of_forall (l h m X))).trans_eq (integral_mul_const ..)⟩

theorem under_sect (b : IsBruhat F) (c : IsCompact C) (i) : ∃ N ≠ 0, ∀ k, ∃ K, ∀ h ∈ C, Under N k K (sect i F h) := by
  obtain ⟨N, ne, u⟩ := exists_sect_le b.rapid c i
  obtain ⟨M, me, v⟩ := exists_sect_le (bruhat_tilde b).rapid (c.image continuous_dual) !i
  obtain ⟨B, w⟩ := c.exists_bound_of_continuousOn (continuous_power (-n)).continuousOn
  refine ⟨N * M, by positivity, fun k => ?_⟩
  obtain ⟨K, p, u⟩ := u k
  obtain ⟨L, q, v⟩ := v k
  refine ⟨max K (B * L), fun h m => ⟨by positivity, fun X => (u h m X).trans (mul_le_mul (by simp) (major_of_dvd (by simp) X) (major_nonneg ..) (by positivity)), fun X => ?_⟩⟩
  grw [tilde_sect b, norm_mul_le_of_le (w h m) (v _ ⟨h, m, rfl⟩ X), ← mul_assoc]
  exact mul_le_mul (by simp) (major_of_dvd (by simp) X) (major_nonneg ..) (by positivity)

theorem continuous_sect (r : IsRapid F) (i) : Continuous fun p : GA (n + 1) E × Mat n n E => sect i F p.1 p.2 := by
  have c (v) : Continuous fun p : GA (n + 1) E × Mat n n E => F (join p.2 v * p.1.1) :=
    r.continuous.comp ((continuous_join continuous_snd continuous_const).matrix_mul Units.continuous_val.fst')
  cases i
  · exact c 0
  refine continuous_iff_continuousAt.2 fun p => ?_
  obtain ⟨C, k, m⟩ := exists_compact_mem_nhds p.1
  obtain ⟨N, -, l⟩ := exists_join_le r k
  obtain ⟨e, int, pos, l⟩ := l 0
  exact continuousAt_of_dominated (.of_forall fun p => (r.continuous.comp ((continuous_join continuous_const continuous_id).matrix_mul continuous_const)).aestronglyMeasurable)
    ((continuous_fst.continuousAt.eventually m).mono fun p m => .of_forall fun v => (l _ m _ v).trans (mul_le_of_le_one_right (pos v) (Edge.prod_envelope_le_one _)))
    int (.of_forall fun v => (c v).continuousAt)

end Grand.Jacquet
