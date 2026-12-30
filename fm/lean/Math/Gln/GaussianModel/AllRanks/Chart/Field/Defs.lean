import Gln.GaussianModel.AllRanks.Chart.Field.Unique

namespace Grand
open Matrix Tube 𝔸 Limit OverField
noncomputable section

@[irreducible] def fieldLevel (n : ℕ) [HasField n] : ℕ := (exists_unique n).choose * (exists_small n).choose

theorem fieldLevel_ne_zero (n : ℕ) [HasField n] : fieldLevel n ≠ 0 := by
  rw [fieldLevel]; exact mul_ne_zero (exists_unique n).choose_spec.1 (exists_small n).choose_spec.choose_spec.1

theorem Tube.OverField.HasAction.unique {n : ℕ} [HasField n] {N : Window} {U : Chart n N} {ρ ρ'} (h : HasAction U ρ) (h' : HasAction U ρ')
    (d : fieldLevel n ∣ N.size) : ρ' = ρ := by
  rw [fieldLevel] at d; exact (exists_unique n).choose_spec.2 (dvd_of_mul_right_dvd d) h h'

theorem Tube.OverField.exists_frames (n : ℕ) [HasField n] : ∃ (β : Box n → FieldAction n → GL (Fin n) ℚ) (C : ℕ), ∀ b ρ,
    OverField.Small (fieldLevel n) (big b.height ^ C) (β b ρ) ∧ OverField.Small (fieldLevel n) (big b.height ^ C) (β b ρ)⁻¹ ∧
      ((∃ x ∈ b, x.Over ρ) ∧ Integral ρ → ∀ a, ρ a * β b ρ = β b ρ * mult n a) := by
  obtain ⟨C, -, h⟩ := (exists_small n).choose_spec
  have this (b : Box n) (ρ) : ∃ β : GL (Fin n) ℚ, OverField.Small (fieldLevel n) (big b.height ^ C) β ∧ OverField.Small (fieldLevel n) (big b.height ^ C) β⁻¹ ∧
      ((∃ x ∈ b, x.Over ρ) ∧ Integral ρ → ∀ a, ρ a * β = β * mult n a) := by
    by_cases k : (∃ x ∈ b, x.Over ρ) ∧ Integral ρ
    · obtain ⟨⟨x, m, v⟩, i⟩ := k
      obtain ⟨β, l, s, s'⟩ := h m v i
      have mul {D T} {β : GL (Fin n) ℚ} (s : OverField.Small D T β) (L : ℕ) : OverField.Small (L * D) T β := fun i j =>
        (s i j).imp_left fun ⟨m, e⟩ => ⟨L * m, by simp [mul_assoc, e]⟩
      rw [fieldLevel]; exact ⟨β, mul s _, mul s' _, fun _ => l⟩
    have s : OverField.Small (n := n) (fieldLevel n) (big b.height ^ C) 1 := fun i j => by
      have o := one_le_pow₀ (n := C) (one_le_big b.height)
      rw [Units.val_one, one_apply]; split_ifs
      exacts [⟨⟨fieldLevel n, by simp⟩, by simpa⟩, ⟨⟨0, by simp⟩, by simpa using zero_le_one.trans o⟩]
    exact ⟨1, s, s, (absurd · k)⟩
  choose β h using this
  exact ⟨β, C, h⟩

namespace Chart

open Classical in
@[irreducible] def frame {n : ℕ} [HasField n] {N : Window} (U : Chart n N) : GL (Fin n) ℚ :=
  (exists_frames n).choose U.box (if h : ∃ ρ, HasAction U ρ then h.choose else mult n)

variable {n M : ℕ} [HasField n] [NeZero M] {N N' : Window} {c : Chain n} {t : ℝ} {x : Coord n}

abbrev frameIn (U : Chart n N) (R : Type) [CommRing R] [Algebra ℚ R] : GL (Fin n) R := .map (algebraMap ℚ R) U.frame

theorem _root_.Grand.Tube.OverField.HasAction.frame_eq {U : Chart n N} {ρ} (h : HasAction U ρ) (d : fieldLevel n ∣ N.mod) :
    U.frame = (exists_frames n).choose U.box ρ := by
  rw [frame]; split_ifs with k
  · rw [h.unique k.choose_spec (d.trans (Dvd.intro_left _ N.den_mul_mod))]
  · exact (k ⟨ρ, h⟩).elim

theorem _root_.Grand.Tube.OverField.HasAction.mul_frame {U : Chart n N} {ρ} (h : HasAction U ρ) (d : fieldLevel n ∣ N.mod) :
    ∀ a, ρ a * U.frame = U.frame * mult n a := by
  rw [h.frame_eq d]; exact ((exists_frames n).choose_spec.choose_spec _ _).2.2 ⟨h.coord, fun e => (h.stable e).imp fun _ => And.left⟩

variable (n) in
theorem small_frame : ∃ C : ℕ, ∀ {N} (U : Chart n N),
    OverField.Small (fieldLevel n) (big U.height ^ C) U.frame ∧ OverField.Small (fieldLevel n) (big U.height ^ C) U.frame⁻¹ :=
  (exists_frames n).choose_spec.imp fun _ h _ U => by rw [frame]; exact (h _ _).imp_right And.left

theorem frame_den (U : Chart n N) (i j) : ∃ m : ℤ, fieldLevel n * U.frame.1 i j = m := (((small_frame n).choose_spec U).1 i j).1

theorem frame_inv_den (U : Chart n N) (i j) : ∃ m : ℤ, fieldLevel n * U.frame⁻¹.1 i j = m := (((small_frame n).choose_spec U).2 i j).1

variable (n) in
theorem exists_frame_le : ∃ C : ℕ, ∀ {N} (U : Chart n N) i j,
    |(U.frame.1 i j : ℝ)| ≤ big U.height ^ C ∧ |(U.frame⁻¹.1 i j : ℝ)| ≤ big U.height ^ C :=
  (small_frame n).imp fun _ h _ U i j => ⟨((h U).1 i j).2, ((h U).2 i j).2⟩

theorem _root_.Grand.Tube.OverField.HasAction.frame_mulVec {U : Chart n N} {ρ} (h : HasAction U ρ) (d : fieldLevel n ∣ N.mod) (a v) :
    (U.frameIn ℝ).1 *ᵥ multIn n ℝ a *ᵥ v = ρ.on ℝ a *ᵥ (U.frameIn ℝ).1 *ᵥ v := by
  rw [mulVec_mulVec, mulVec_mulVec, ← on_mult]; exact congrArg (· *ᵥ v) (on_conj ℝ (h.mul_frame d) a).symm

variable (n) in
theorem exists_quad_mult_le (a : Fld n) : ∃ C : ℝ, ∀ {M} [NeZero M] {U : Chart n (.sym M)} {c : Chain n}, fieldLevel n ∣ M → c.IsFixed → c ∈ U.patch →
    ∀ x ∈ U.box, ∀ v, quad x.Q ((U.frameIn ℝ).1 *ᵥ multIn n ℝ a *ᵥ v) ≤ C * quad x.Q ((U.frameIn ℝ).1 *ᵥ v) := by
  refine (OverField.exists_quad_le a).imp fun C l M _ U c d f ⟨t, y, m⟩ x k v => ?_
  obtain ⟨ρ, o, h, -⟩ := exists_action m f
  rw [h.frame_mulVec d]; exact l.2 m.mem o k _

variable {U : Chart n (.sym M)} {U' : Chart n N'} (d : fieldLevel n ∣ M)
include d

theorem commute_g (f : c.IsFixed) (m : c ∈ U.patch) (a) : Commute (U.g c * (U.frameIn ℝ).1) (multIn n ℝ a) := by
  obtain ⟨t, x, m⟩ := m
  obtain ⟨ρ, o, h, -⟩ := exists_action m f
  rw [m.g_eq]; exact (linear_iff (h.mul_frame d)).1 o.g a

theorem Meets.hermitian (m : U.Meets c t x) (f : c.IsFixed) : ∃ w : NumberField.InfinitePlace (Fld n), ∀ a,
    (∀ v, quad x.q ((U.frameIn ℝ).1 *ᵥ multIn n ℝ a *ᵥ v) = w a ^ 2 * quad x.q ((U.frameIn ℝ).1 *ᵥ v)) ∧
    multIn n ℝ a * x.q' * (multIn n ℝ a)ᵀ = w a ^ 2 • x.q' :=
  have ⟨_, o, h, _⟩ := exists_action m f
  o.forms.imp fun _ k a => (k a).imp_left fun k v => by rw [h.frame_mulVec d, k]

theorem exists_mult_atoms (f : c.IsFixed) (m : c ∈ U.patch) {a} {A : Matrix (Fin n) (Fin n) ℤ} (e : A.map Int.cast = mult n a) :
    ∃ B : Matrix (Fin n) (Fin n) ℤ, B.map Int.cast * U.frame.1 = U.frame.1 * mult n a ∧
      ∀ p ∈ U.datum.atoms, (B *ᵥ p.1, A.map Int.cast *ᵥ p.2) ∈ U.datum.atoms :=
  have ⟨_, _, m⟩ := m
  have ⟨_, _, h, _⟩ := exists_action m f
  (h.stable e).imp fun _ => And.imp_left fun e => by rw [e, h.mul_frame d]

theorem exists_linear_ev (f : c.IsFixed) (m : c ∈ U.patch) : (∀ a ∈ U.datum.tors, ∃ k : ℕ, c.leg ^ k • a = 0) ∧
    ∃ K : Matrix (Fin n) (Fin n) Zhat, K.map (Window.sym M).residue = U.datum.cell ∧
      ∀ (p : ℕ) [Fact p.Prime], p ≠ c.leg → ∀ a, Commute ((K.map Zhat.subtype * (U.frameIn 𝔸f).1).map (ev p)) (multIn n ℚ_[p] a) := by
  refine ⟨fun a k => ?_, ?_⟩
  · rcases c.z_nonneg.eq_or_lt' with s | s
    · have h : U.IsSharp c := ⟨m, s⟩
      obtain ⟨u, e⟩ := h.mem_Ico_iff.1 ⟨le_rfl, h.enter_lt⟩
      exact (c.exists_leg_pow_smul _ s u (e.ge (h.points_ball.le (h.isSharp_ball.mem_tors.1 (by simpa [ball])))) rfl).imp fun _ => congrArg Prod.snd
    · exact ⟨0, by simpa [(clean_of_pos m s).1] using k⟩
  obtain ⟨t, x, m⟩ := m
  obtain ⟨ρ, -, h, ⟨K, r, l⟩, -⟩ := exists_action m f
  refine ⟨K, r, fun p _ z => ?_⟩
  rw [Matrix.map_mul, show (U.frameIn 𝔸f).1.map (ev p) = U.frame.1.map (algebraMap ℚ _) by ext; simp]
  exact (linear_iff (h.mul_frame d)).1 (l p z)

theorem IsSheet.exists_action (s : U'.IsSheet U) (f : c.IsFixed) (m : c ∈ U'.patch) : ∃ (ρ : FieldAction n) (l : GL (Fin n) Zhat),
    HasAction U' ρ ∧ HasAction U ρ ∧ U'.datum = .clean (.map N'.residue l) ∧ Linear ρ (l.1.map Zhat.subtype) := by
  obtain ⟨t, x, m⟩ := m
  obtain ⟨ρ, -, h, -, k⟩ := OverField.exists_action m f
  obtain ⟨K, r, lin⟩ := k s.clean.1
  obtain ⟨a, b⟩ := (small_frame n).choose_spec U'
  have d := d.trans s.divides.mod
  obtain ⟨l, e, lin⟩ := lin.exists_unit (r ▸ s.clean.2) (h.mul_frame d) a b (d.trans (Dvd.intro_left _ N'.den_mul_mod))
  have base : U.datum = .clean (.map (Window.sym M).residue l) := s.datum.trans <| Datum.ext rfl <| by
    rw [← r, ← e]; exact Matrix.ext fun _ _ => s.divides.reduce_residue _
  exact ⟨ρ, l, h, ⟨s.box ▸ h.coord, by rw [base]; exact lin.stable, base ▸ pure_clean _⟩, Datum.ext s.clean.1 (e.trans r).symm, lin⟩

theorem IsSheet.exists_linear (s : U'.IsSheet U) (f : c.IsFixed) (m : c ∈ U'.patch) : ∃ l : GL (Fin n) Zhat,
    U'.datum = .clean (.map N'.residue l) ∧ GeneralLinearGroup.map Zhat.subtype l * U.frameIn 𝔸f ∈ linearIn n 𝔸f :=
  have ⟨_, l, _, h, e, lin⟩ := s.exists_action d f m
  ⟨l, e, mem_linearIn.2 ((linear_iff (h.mul_frame d)).1 lin)⟩

theorem IsSheet.frame_eq (s : U'.IsSheet U) (f : c.IsFixed) (m : c ∈ U'.patch) : U'.frame = U.frame := by
  obtain ⟨ρ, _, h', h, -⟩ := s.exists_action d f m
  rw [h.frame_eq d, h'.frame_eq (d.trans s.divides.mod), s.box]

theorem frame_unique {g : GL (Fin n) ℝ} {l : GL (Fin n) Zhat} {β : GL (Fin n) ℚ} (m : .mk g.1 0 0 ∈ U.box)
    (e : U.datum = .clean (.map (Window.sym M).residue l)) (h : Chain.join g l * ratGL β ∈ linearGL n) :
    β⁻¹ * U.frame ∈ linearIn n ℚ ∧ Chain.join g l * ratGL U.frame ∈ linearGL n := by
  obtain ⟨ρ, conj⟩ := exists_conj (mult n) β
  have lin {R : Type} [CommRing R] [Algebra ℚ R] (f : 𝔸 →+* R) : Linear ρ ((Chain.join g l).1.map f) := (linear_iff conj).2 <| by
    rw [Subsingleton.elim (algebraMap ℚ R) (f.comp (algebraMap ℚ 𝔸)), RingHom.coe_comp, ← Matrix.map_map, ← Matrix.map_mul]
    exact mem_linearIn.1 (map_mem_linearIn f h)
  have k : HasAction U ρ := ⟨⟨_, m, (lin (.fst ℝ 𝔸f)).over⟩, by rw [e]; exact Linear.stable (lin (.snd ℝ 𝔸f)), e ▸ pure_clean _⟩
  have q : β⁻¹ * U.frame ∈ linearIn n ℚ := mem_linearIn.2 fun a => by
    rw [multIn_rat]; exact (SemiconjBy.units_inv_symm_left (conj a).symm).mul_left (k.mul_frame d a).symm
  have : ratGL (β⁻¹ * U.frame) ∈ linearGL n := map_mem_linearIn _ q
  exact ⟨q, by simpa only [map_mul, map_inv, mul_assoc, mul_inv_cancel_left] using mul_mem h this⟩

end Chart
end
end Grand
