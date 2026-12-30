import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.Gluing
import Gln.GaussianModel.Ramanujan.Stability.Mass

noncomputable section

namespace FormsAsCovers.Infinity.ExcessMassBand

open CategoryTheory Limits RamanujanBound Real Set MeasureTheory
open RamanujanBound.Descent (cone toCone tri_cone ext_cone ext_comp)

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] (σ : Stability D) {a b c d : ℝ} {A B C E K H Q : D}

def excess (b : ℝ) (E : D) : ℝ := ∫ θ in Ioi (b + π / 2), σ.rk θ E

theorem excess_ext (b) (t : IsExt A B C) : excess σ b B ≤ excess σ b A + excess σ b C := by
  have i (E : D) := (σ.integrable_rk E).restrict (s := Ioi (b + π / 2))
  exact (integral_mono (i B) ((i A).add (i C)) fun θ => σ.rk_le₂ t θ).trans (integral_add (i A) (i C)).le

theorem excess_le (b) (E : D) : excess σ b E ≤ 2 * σ.mass E :=
  σ.integral_rk E ▸ setIntegral_le_integral (σ.integrable_rk E) (.of_forall fun θ => σ.rk_nonneg θ E)

theorem excess_anti (l : a ≤ b) (E : D) : excess σ b E ≤ excess σ a E :=
  setIntegral_mono_set (σ.integrable_rk E).integrableOn (.of_forall fun θ => σ.rk_nonneg θ E) (Ioi_subset_Ioi (by linarith)).eventuallyLE

theorem excess_below (h : σ.below b E) : excess σ b E = 0 := setIntegral_eq_zero_of_forall_eq_zero fun θ (l : _ < θ) => σ.rk_of_below h (by linarith)

theorem excess_retract (b) (r : Retract A B) : excess σ b A ≤ excess σ b B := by
  refine integral_mono (σ.integrable_rk A).restrict (σ.integrable_rk B).restrict fun θ => ?_
  obtain ⟨C, g, h, t⟩ := IsTri.cone r.i
  obtain ⟨e, -⟩ := Pretriangulated.exists_iso_binaryBiproduct_of_distTriang _ t (Pretriangulated.Triangle.mor₃_eq_zero_of_mono₁ _ t (inferInstanceAs (Mono r.i)))
  exact le_of_le_of_eq (le_add_of_nonneg_right (σ.rk_nonneg θ C)) ((σ.rk_iso e).trans (σ.rk_biprod θ A C)).symm

theorem excess_shift (b) (E : D) : excess σ b (E⟦(1 : ℤ)⟧) = excess σ (b + π) E := by
  have := (measurePreserving_add_right volume π).setIntegral_preimage_emb (measurableEmbedding_addRight π) (σ.rk · E) (Ioi (b + π + π / 2))
  rw [preimage_add_const_Ioi, show b + π + π / 2 - π = b + π / 2 by ring] at this
  simpa [excess, σ.rk_shift] using this

def margin : ℝ := (1 - cos (π / 8))⁻¹

theorem margin_pos : 0 < margin := inv_pos.2 (sub_pos.2 (by simpa using cos_lt_cos_of_nonneg_of_le_pi le_rfl (y := π / 8) (by angles) (by angles)))

theorem mass_le_excess (h : σ.above (b + π / 8) E) : σ.mass E ≤ margin * excess σ b E := by
  have := σ.le_setIntegral_rk (E := E) (S := Ioi (b + π / 2)) (a := -(π / 2)) (b := π / 8 - π / 2) le_rfl (by angles) (by angles)
    ((σ.ae_of_above h).mono fun t l x m => by have := m.1; change _ < x; linarith)
  rw [sin_sub_pi_div_two, sin_neg, sin_pi_div_two] at this
  rw [margin, le_inv_mul_iff₀ (inv_pos.1 margin_pos), excess]; linarith

theorem mass_hi_le_excess (l : b + π / 8 ≤ a) (E : D) : σ.mass (σ.hi a E) ≤ margin * excess σ b E := by
  have := excess_ext σ b (σ.isExt (b + π / 8) E).rot
  rw [excess_below σ ((σ.below_lo (b + π / 8) E).shift 1), add_zero] at this
  exact (σ.antitone_mass_hi E l).trans ((mass_le_excess σ (σ.above_hi ..)).trans (by gcongr; exact margin_pos.le))

def Onto (b c : ℝ) (u : A ⟶ B) : Prop := excess σ b (cone u) ≤ c

variable {σ} {u : A ⟶ B} {v : B ⟶ C}

theorem onto_iff (t : IsTri u v) : Onto σ b c u ↔ excess σ b C ≤ c :=
  let ⟨e, _⟩ := (tri_cone u).cone_unique t; ⟨(excess_retract σ b e.symm.retract).trans, (excess_retract σ b e.retract).trans⟩

theorem onto_iff' (t : IsTri u v) : Onto σ b c v ↔ excess σ (b + π) A ≤ c := by rw [onto_iff t.rot.choose_spec, excess_shift]

theorem Onto.comp (h : Onto σ b c u) (k : Onto σ b d v) : Onto σ b (c + d) (u ≫ v) := (excess_ext σ b (ext_comp rfl)).trans (add_le_add h k)

theorem onto_of_below (t : IsTri u v) (h : σ.below (b + π) A) : Onto σ b 0 v := (onto_iff' t).2 (excess_below σ h).le

theorem excess_middle {h : K ⟶ H} {q : H ⟶ Q} {r : Q ⟶ C} (l : b + π ≤ a) (epi : Onto σ b 0 h) (t : IsTri q r) (mono : σ.above (a + π / 8 - π) C)
    (zero : ∃ (P : D) (u : P ⟶ σ.lo a K), u ≫ σ.loι a K ≫ h ≫ q = 0 ∧ Onto σ b c u) :
    excess σ b H ≤ (2 * margin + 1) * c + 2 * σ.mass (σ.hi a K) := by
  obtain ⟨P, u, z, o⟩ := zero
  have e : excess σ a P ≤ c := by
    have := excess_ext σ (a - π) (ext_cone u).rot.rot
    rw [excess_below σ ((σ.below_lo a K).shift 1), excess_shift, sub_add_cancel, add_zero] at this
    exact this.trans ((excess_anti σ (by linarith) _).trans o)
  have m := (mass_hi_le_excess σ le_rfl P).trans (mul_le_mul_of_nonneg_left e margin_pos.le)
  have all := ((onto_iff (σ.isTri (a + π / 8) P)).2 (excess_le σ b _)).comp (o.comp (((onto_iff (σ.isTri a K)).2 (excess_le σ b _)).comp epi))
  have z : σ.loι (a + π / 8) P ≫ u ≫ σ.loι a K ≫ h = 0 := t.cancel_left ((σ.below_lo ..).perp (mono.shift (θ := a + π / 8) (-1))) (by simp [z])
  rw [z] at all
  obtain ⟨s, e⟩ := (tri_cone (0 : σ.lo (a + π / 8) P ⟶ H)).desc (𝟙 H) zero_comp
  exact (excess_retract σ b ⟨_, s, e⟩).trans (all.trans (by linarith))

theorem exists_cross {A' C' : D} {u' : A' ⟶ B} {v' : B ⟶ C'} (t : IsTri u v) (t' : IsTri u' v') :
    ∃ (O : D) (p : C ⟶ O) (p' : C' ⟶ O), IsTri (u' ≫ v) p ∧ IsTri (u ≫ v') p' := by
  have s : IsTri (biprod.inr : A' ⟶ A ⊞ A') biprod.fst := (IsTri.biprod A' A).of_iso (.refl _) (biprod.braiding ..) (.refl _) (by ext <;> simp)
  obtain ⟨a, p, x, e, -⟩ := (IsTri.biprod A A').exists_octahedron (s := v) (tri_cone (biprod.desc u u')) (by simpa)
  obtain ⟨a', p', x', e', -⟩ := s.exists_octahedron (s := v') (tri_cone (biprod.desc u u')) (by simpa)
  obtain rfl : a = u' ≫ v := by simpa using biprod.inr ≫= e
  obtain rfl : a' = u ≫ v' := by simpa using biprod.inl ≫= e'
  exact ⟨_, p, p', x, x'⟩

theorem mass_le_proj {θ : ℝ} (h : σ.Between (θ - 3 * π / 8) (θ + 3 * π / 8) E) : σ.mass E * cos (3 * π / 8) ≤ σ.proj θ E := σ.mass_mul_cos_le h (by angles)

theorem le_of_cos {x y : ℝ} (p : 0 ≤ x) (h : x * cos (3 * π / 8) ≤ y) : x ≤ 4 * y := by
  have := mul_le_sin (x := π / 8) (by angles) (by angles)
  rw [← cos_pi_div_two_sub, show π / 2 - π / 8 = 3 * π / 8 by ring, show 2 / π * (π / 8) = 4⁻¹ by field_simp; norm_num] at this
  nlinarith

theorem proj_sub (θ w : ℝ) (E : D) : σ.proj (θ + w) E - σ.proj (θ - w) E = 2 * sin w * σ.proj (θ + π / 2) E := by
  simp [Stability.proj, cos_add, sin_add, cos_sub, sin_sub]; ring

theorem mass_coker {θ : ℝ} (t : IsExt A B C) (x : σ.below (θ + π / 2) A) (y : σ.Between θ (θ + π / 2) B) (z : σ.above (θ - 3 * π / 4) C) :
    σ.mass C ≤ 4 * (σ.proj (θ + 3 * π / 8) B - σ.proj (θ - 3 * π / 8) A) := by
  obtain ⟨P, p, p'⟩ := t.assoc' (σ.isExt θ C)
  have top : σ.below (θ + π / 2) C := t.below₃ x y.below
  have lo := mass_le_proj (θ := θ - 3 * π / 8) (z.between_lo θ).mono
  have hi := mass_le_proj (θ := θ + 3 * π / 8) (top.between_hi θ).mono
  have pos := σ.proj_nonneg (θ := θ + π / 2) (E := P) ⟨p'.above₁ y.above.mono (σ.above_hi ..), p.below₂ x.mono (σ.below_lo θ C).mono⟩
  refine le_of_cos (σ.mass_nonneg C) ?_
  rw [← σ.mass_lo_add_hi θ C]
  linarith [σ.proj_additive (θ - 3 * π / 8) p, σ.proj_additive (θ + 3 * π / 8) p', proj_sub (σ := σ) θ (3 * π / 8) P,
    mul_nonneg (sin_nonneg_of_nonneg_of_le_pi (x := 3 * π / 8) (by angles) (by angles)) pos]

end FormsAsCovers.Infinity.ExcessMassBand
