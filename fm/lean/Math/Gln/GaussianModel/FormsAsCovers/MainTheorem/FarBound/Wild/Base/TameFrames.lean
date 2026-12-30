import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.FreeModuleValues

noncomputable section

namespace FormsAsCovers.Summit.Far.Wild.Base

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Model.Over Tiles Filter Topology

theorem exists_unit {K F : Type} [OpField K] [OpField F] [Consts K F] [Serves K F] [Algebra ℚ K] {A : Submodule Kᵐᵒᵖ F} (left : ∀ c, ∀ a ∈ A, emb K F c * a ∈ A)
    {σ} (m : σ ∈ A) (ne : σ ≠ 0) : ∃ a ∈ A, IsUnit a := by
  let _ : Algebra ℚ F := RingHom.toAlgebra' _ (commute_rat ((emb K F).toRingHom.comp (algebraMap ℚ K)))
  have pos := norm_pos_iff.2 ne
  obtain ⟨a, i, h⟩ := exists_column A ⊥ 1 one_half_pos (half_pos pos)
  suffices 1 / 2 ≤ ‖a‖ from let ⟨b, c, u⟩ := Diagonal.Seeds.exists_double K this; ⟨_, add_mem i (A.smul_mem (.op c) (left b a i)), u⟩
  simp only [map_one, mul_one, sup_bot_eq] at h
  obtain h | h := h
  · exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).1 (by rw [norm_one, sub_half] at h; simpa using h)
  obtain ⟨q, k⟩ := Diagonal.Seeds.exists_ann a
  obtain ⟨g, apart⟩ := exists_apart_copy σ q
  obtain ⟨_, ⟨θ, rfl⟩, -, e⟩ := Serves.out (K := K) g ∅ (fun _ => σ) Set.countable_empty nofun
  have mem : emb K F θ * σ * emb K F θ⁻¹.1 ∈ A := A.smul_mem (.op _) (left _ σ m)
  rw [show emb _ _ θ.1 * σ = g • σ * emb _ _ θ.1 from e 0, mul_assoc, ← map_mul, θ.mul_inv, map_one, mul_one] at mem
  have l := (Rk.map_le (DistribSMul.toLinearMap Fᵐᵒᵖ F q) ..).trans (h _ mem)
  rw [← img_mul', ← img_mul', k.1] at l
  replace l : ‖q * g • σ‖ ≤ ‖σ‖ / 2 := (ENNReal.ofReal_le_ofReal_iff (half_pos pos).le).1 (by simpa using l)
  rw [apart.symm.rank_mul, rank_smul] at l
  nlinarith [k.norm]

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {D E u : P → ℝ} {x : (Fn Y)ˣ}

namespace Pencils
variable (π : Pencils Y)

def Clears (D : P → ℝ) : Prop := ∃ (n : ℕ) (σ : (Fn Y)ˣ), ∀ ⦃E t⦄, IsConvex E → t ∈ sec Y (E + D) → σ * t ∈ sec Y (E + π.deg n n)

theorem clears (h : IsMonomial Y u x) : π.Clears u⁺ := by
  have c := Fibres.Finer.convex_pos h.1
  obtain ⟨n, vol, z⟩ := ((tendsto_inv_nat.eventually (π.eventually_vol c (half_pos π.pos))).and (eventually_gt_atTop 0)).exists
  have r := π.convex n n
  obtain ⟨v, m, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := row Y (π.deg n n) ⊓ (row Y (π.deg n n)).comap ((space Y).φ x)) fun e => by
    have l := Rk.mono_left (Y := row Y (π.deg n n)) (row_mono Y (c.plus r) (add_le_add (le_posPart u) (le_refl (π.deg n n))))
    have p : 0 < n ^ 2 * π.area := mul_pos (by positivity) π.pos
    rw [← h.map_row r, Rk.map_left, ← Rk.self_inf, e, Rk_row Y r, Rk_rows r (c.plus r) (le_add_of_nonneg_left (posPart_nonneg u)),
      show u⁺ + π.deg n n = n • ((n : ℝ)⁻¹ • u⁺ + π.deg 1 1) by unfold deg; match_scalars <;> field,
      π.vol_smul (Divisors.add_mem (Divisors.smul_mem (by positivity) c) (π.convex 1 1)), π.vol, ENNReal.ofReal_le_ofReal_iff'] at l
    obtain l | l := l <;> linarith [mul_le_mul_of_nonneg_left vol (sq_nonneg (n : ℝ))]
  obtain ⟨σ, ne, a, b, e⟩ := ((not_eventually.1 (mt eq_zero_of_models ne)).and_eventually ((areModels.mem r m.1).and ((areModels.mem r m.2).and (areModels.smul x.1 v)))).exists
  have left {D s} c (m : s ∈ sec Y D) := sec_mono (zero_add D).le (sec_mul (emb_mem_sec c) m)
  obtain ⟨_, ⟨a, b⟩, σ, rfl⟩ := exists_unit (A := sec Y (π.deg n n) ⊓ (sec Y (π.deg n n)).comap (lmul _ x.1))
    (fun c s m => ⟨left c m.1, show x.1 * (_ * s) ∈ sec Y _ by rw [(h.2 _).left_comm]; exact left c m.2⟩) ⟨a, (congrArg (· ∈ sec Y _) e).mp b⟩ ne
  refine ⟨n, σ, fun E t k m => Fibres.Finer.sec_inf (F := Y.wide) rfl (k.plus r) c (Fibres.Finer.convex_pos h.inv.1) (posPart_inf_negPart_eq_zero u)
    (sec_mono (le_of_eq (by abel)) (sec_mul a m)) ?_⟩
  have : x⁻¹.1 * (x.1 * σ.1 * t) ∈ _ := sec_mul h.4 (sec_mul b m)
  rw [mul_assoc, x.inv_mul_cancel_left] at this
  exact sec_mono (le_of_eq (by rw [posPart_neg]; linear_combination posPart_sub_negPart u)) this

def cleared : AddSubmonoid (P → ℝ) where
  carrier := {D | IsConvex D ∧ π.Clears D}
  zero_mem' := ⟨convex_zero, 0, 1, by simp [deg]⟩
  add_mem' := fun ⟨a, m, σ, h⟩ ⟨b, n, τ, k⟩ => ⟨a.plus b, m + n, σ * τ, fun E t c i => (mul_assoc σ.1 τ t).symm ▸ sec_mono (le_of_eq (by unfold deg; module))
    (h (c.plus (π.convex n n)) (sec_mono (add_right_comm ..).le (k (c.plus a) (sec_mono (add_assoc ..).ge i))))⟩

variable {K Ψ : Type} [OpField K] [OpField Ψ] [Consts K Ψ] {B : Degrees K Ψ}

variable (Y B) in
def _root_.FormsAsCovers.Summit.Far.Wild.Base.Receives (j : Ψ →ₒ Fn Y) : Prop := ∀ c, ∃ D ∈ AddSubmonoid.closure {u⁺ | (u) (_ : ∃ x, IsMonomial Y u x)}, ∀ s ∈ B.sec c, j s ∈ sec Y D

variable {j : Ψ →ₒ Fn Y} (h : Receives Y B j)
include h

theorem isTame_image {L} (t : B.IsTame L) : π.degrees.IsTame (j '' L) := fun e p => by
  obtain ⟨c, l⟩ := t e p
  obtain ⟨D, m, h⟩ := h c
  obtain ⟨-, n, σ, k⟩ := (AddSubmonoid.closure_le (S := π.cleared)).2 (by rintro _ ⟨u, ⟨x, h⟩, rfl⟩; exact ⟨Fibres.Finer.convex_pos h.1, π.clears h⟩) m
  obtain ⟨n, le⟩ := π.exists_le n n
  refine ⟨n, fun R N _ _ _ G φ Z => le_of_eq_of_le (by rw [times, iSup_image]; rfl) ((l G (φ.comp j.toRingHom) Z).trans (mul_le_mul_right ?_ _))⟩
  rw [← G.map_eq ((Module.End.isUnit_iff _).1 (σ.isUnit.map φ)).1, Submodule.map_bot]
  exact G.mono_left (Submodule.map_le_iff_le_comap.2 (iSup₂_le fun s m => Submodule.map_le_iff_le_comap.1 (le_iSup₂_of_le (σ * j s)
    (sec_mono ((zero_add _).trans_le le) (k convex_zero (sec_mono (zero_add _).ge (h s m)))) (by rw [map_mul]; exact (Submodule.map_comp ..).ge))))

def frame {V F : Type} [Fintype V] [OpField F] {secs : V → V → AddSubgroup F} (f : B.Frame secs) (const : ∀ a, ∃ b, j (emb K Ψ b) = emb (ConstantUltraPower Y) _ a) : π.degrees.Frame secs where
  S := f.S
  ring := f.ring.map j.toRingHom
  isRing := ⟨f.isRing.1, f.isRing.2, by rintro _ ⟨s, m, rfl⟩; exact j.toNHom.lies (f.isRing.lies m),
    by rintro g _ ⟨s, m, rfl⟩; exact ⟨_, f.isRing.copy g m, map_smul j ..⟩, π.isTame_image h f.isRing.tame⟩
  const a := let ⟨b, e⟩ := const a; ⟨_, f.const b, (map_ev j _).trans (congrArg ev e)⟩
  act v w := j.toRingHom.toAddMonoidHom.comp (f.act v w)
  mem m := ⟨_, f.mem m, rfl⟩
  mul w t m := (map_mul j ..).symm.trans (congrArg j (f.mul w t m))
  orth u w s t ne := (map_mul j ..).symm.trans ((congrArg j (f.orth u w s t ne)).trans (map_zero j))
  sum_one := (map_sum j ..).symm.trans ((congrArg j f.sum_one).trans (map_one j))
  copy g _ _ _ m := (congrArg j (f.copy g m)).trans (map_smul j ..)

end Pencils
end FormsAsCovers.Summit.Far.Wild.Base
