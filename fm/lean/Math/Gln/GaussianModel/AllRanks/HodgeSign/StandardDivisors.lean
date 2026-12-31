import Gln.GaussianModel.AllRanks.HodgeSign.DivisorPolynomials
import Gln.GaussianModel.AllRanks.Limit.StandingHypotheses

noncomputable section

namespace Grand.HodgeSignConclusion

open Limit Filter

variable {n S S' T T' : ℕ} [HasField n] {P ι : Type} [Setting n P] {R : ι → ℝ} {u v w w' H : ι → P → ℝ} {U : ι → Set P}

@[simp] theorem mirror_twice (p : P) : mirror (mirror p) = p := chain_injective P (by simp [chain_mirror])

theorem z_mirror (p : P) : z (mirror p) = z' p := by rw [z, chain_mirror, Chain.fieldMirror_z]

theorem z'_mirror (p : P) : z' (mirror p) = z p := by rw [← z_mirror, mirror_twice]

theorem z_nonneg (p : P) : 0 ≤ z p := Chain.z_nonneg _

theorem z'_nonneg (p : P) : 0 ≤ z' p := Chain.z_nonneg _

theorem convex_z : IsConvex (z : P → ℝ) :=
  ((IsConvex.of_unit (neg_mem (mem_units.2 ⟨_, rfl⟩))).max .zero).div_const (Real.log_nonneg one_le_two)

theorem convex_z' : IsConvex (z' : P → ℝ) := (FixedPlaces.convex_mirror convex_z).congr z_mirror

theorem majorant_mirror : ∃ M, ∀ p : P, majorant (mirror p) ≤ M * majorant p := (FixedPlaces.convex_mirror isConvex_majorant).exists_size.imp fun _ h => h.le

theorem sized_convex {u : P → ℝ} (h : IsConvex u) : Sized R fun _ => u := (mild_const (tame_of_dominates h.dominates)).sized

theorem Thin.sized_mirror (h : Sized R u) : Sized R fun i p => u i (mirror p) :=
  (h.move majorant_mirror).trans (sized_convex (FixedPlaces.convex_mirror isConvex_majorant))

theorem Thin.min_min (hu : Thin R U w u) (hv : Thin R U w' v) : Thin R U (fun i p => min |w i p| |w' i p|) fun i p => min |u i p| |v i p| := by
  refine (Thin.union (S := fun i => {p ∈ U i | |w i p| ≤ |w' i p|}) (S' := fun i => {p ∈ U i | |w' i p| ≤ |w i p|}) ?_ ?_).mono
    fun i p hp => (le_total _ _).imp (⟨hp, ·⟩) (⟨hp, ·⟩)
  · exact ((hu.abs.mono fun _ _ h => h.1).trans (.of_le fun i p h => le_min le_rfl h.2)).le fun i p _ => by rw [abs_of_nonneg (by positivity)]; simp
  · exact ((hv.abs.mono fun _ _ h => h.1).trans (.of_le fun i p h => le_min h.2 le_rfl)).le fun i p _ => by rw [abs_of_nonneg (by positivity)]; simp

def Space.lim (𝓢 : ℕ → Space P R) : Space P R where
  Mem u := ∀ᶠ T in atTop, (𝓢 T).Mem u
  zero := .of_forall fun _ => Space.zero _
  add a b := by filter_upwards [a, b] with _ using .add
  smul a h := a.mono fun _ a => a.smul h

section

variable {𝓢 : ℕ → Space P R}

omit [HasField n] [Setting n P] in
theorem Space.Mem.out (h : (Space.lim 𝓢).Mem u) : ∀ᶠ T in atTop, (𝓢 T).Mem u := h

theorem Std.out (h : Std (.lim 𝓢) H) : ∀ᶠ T in atTop, Std (𝓢 T) H := h.3.out.mono fun _ a => ⟨h.1, h.2, a⟩

theorem reg_out : Reg (.lim 𝓢) u → ∀ᶠ T in atTop, Reg (𝓢 T) u := fun ⟨a, H, b, c⟩ => b.out.mono fun _ b => ⟨a, H, b, c⟩

theorem near_out : Near (.lim 𝓢) u → ∀ᶠ T in atTop, Near (𝓢 T) u := fun ⟨a, v, b, c⟩ => (reg_out b).mono fun _ b => ⟨a, v, b, c⟩

theorem large_out {Q : (ι → P → ℝ) → Prop} : (∀ᶠ H in large (.lim 𝓢), Q H) → ∀ᶠ T in atTop, ∀ᶠ H in large (𝓢 T), Q H :=
  fun ⟨H, a, b⟩ => a.out.mono fun _ a => ⟨H, a, b⟩

end

structure Frame (P : Type) [Setting n P] where
  Ω : ℝ → Set P
  E : ℝ → P → ℝ
  x : P → ℝ
  ξ : Class P
  Ω_mono : Monotone Ω
  E_mono : Monotone E
  E_nonneg (r : ℝ) (p : P) : 0 ≤ E r p
  E_support {r : ℝ} {p : P} : p ∉ Ω r → E r p = 0
  z_le : ∃ C : ℕ, ∀ r, ∀ p ∈ Ω r, z p ≤ big r ^ C * z' p
  E_le : ∃ C : ℕ, ∀ r p, E r p ≤ big r ^ C * (z p + E (big r ^ C) (mirror p))
  second : cls (z' : P → ℝ) * ξ = 0

namespace Frame

variable (F : Frame P)

section

variable (R S T)

def tube (i : ι) : Set P := F.Ω (big (R i) ^ S)

def both (i : ι) : Set P := F.tube S R i ∪ mirror ⁻¹' F.tube S R i

def reach (i : ι) : P → ℝ := F.E (big (R i) ^ T)

abbrev Tub (u : ι → P → ℝ) : Prop := Thin R (F.both S R) (fun i p => z p + F.reach T R i p) u

abbrev Weak (u : ι → P → ℝ) : Prop := Thin R (F.both S R) (fun i p => z p + F.reach T R i p + z' p) u

def tubular : Space P R := .lim fun T => thin R (F.both S R) fun i p => z p + F.reach T R i p

def weak : Space P R := .lim fun T => thin R (F.both S R) fun i p => z p + F.reach T R i p + z' p

def null : Space P R where
  Mem v := Mild R v ∧ Thin R all (fun _ p => z p + z' p) v ∧ Negligible R fun i => cls (v i) * F.ξ
  zero := ⟨Space.zero _, .zero, by
    simpa using (negligible_prod (R := R) (k := 1) (fun _ _ (_ : P) => 0) (fun _ => all) (fun _ => ⟨Space.zero _, .zero⟩) (by simp)).mul_bounded (.const F.ξ)⟩
  add a b := ⟨a.1.add b.1, a.2.1.add b.2.1, (a.2.2.add b.2.2).congr fun i => by rw [cl_add (a.1.tame i) (b.1.tame i), add_mul]⟩
  smul a h := ⟨a.1.smul h, a.2.1.smul h, (negligible_smul h.ofReal a.2.2).congr fun i => by rw [cl_smul (a.1.tame i), smul_mul_assoc]⟩

def std : Space P R where
  Mem u := ∃ (c c' : ι → ℝ) (v : _), Bounded R c ∧ Bounded R c' ∧ (F.null R).Mem v ∧ F.Tub S T R fun i p => u i p - c i * F.x p - c' i * F.x (mirror p) - v i p
  zero := ⟨_, _, _, .const 0, .const 0, Space.zero _, .of_eq_zero (by simp)⟩
  add := fun ⟨_, _, _, a, b, c, d⟩ ⟨_, _, _, a', b', c', d'⟩ => ⟨_, _, _, a.add a', b.add b', c.add c', (d.add d').congr⟩
  smul := fun ⟨_, _, _, a, b, c, d⟩ h => ⟨_, _, _, h.mul a, h.mul b, c.smul h, (d.smul h).congr⟩

def standard : Space P R := .lim fun T => F.std S T R

theorem reach_nonneg (i p) : 0 ≤ F.reach T R i p := F.E_nonneg _ _

theorem z'_le : ∃ J : ι → ℝ, Bounded R J ∧ (∀ i, 1 ≤ J i) ∧ ∀ i p, mirror p ∈ F.tube S R i → z' p ≤ J i * z p := by
  obtain ⟨C, h⟩ := F.z_le
  exact ⟨_, (Bounded.self.big.pow S).big.pow C, fun i => one_le_pow₀ (one_le_big _), fun i p hp => by simpa only [z_mirror, z'_mirror] using h _ _ hp⟩

theorem thin_z' : Thin R (fun i => mirror ⁻¹' F.tube S R i) (fun _ => z) fun _ => z' :=
  let ⟨_, a, _, b⟩ := F.z'_le S R
  .of_le_mul a fun i p h => (abs_of_nonneg (z'_nonneg p)).trans_le (b i p h)

theorem reach_le : ∃ T', Thin R all (fun i p => z p + F.reach T' R i (mirror p)) (F.reach T R) := by
  obtain ⟨C, h⟩ := F.E_le
  have b := ((Bounded.self (R := R)).big.pow T).big.pow C
  refine b.exists_le.imp fun T' l => .of_le_mul b fun i p _ => (abs_of_nonneg (F.E_nonneg _ _)).trans_le ((h _ p).trans ?_)
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (F.E_mono (l i) _)) (pow_pos (big_pos _) C).le

theorem thin_min : Thin R all (fun _ => z) fun i p => min |F.reach T R i p| |z p + z' p| := by
  obtain ⟨T', h⟩ := F.reach_le T R
  refine (Thin.union ((Thin.refl.add (F.thin_z' T' R)).abs.le fun i p _ => ?_)
    ((h.on.trans (S := fun i => (mirror ⁻¹' F.tube T' R i)ᶜ) (Thin.refl.congr_on fun i p h => add_eq_left.2 (F.E_support h))).abs.le fun i p _ => ?_)).mono (by simp)
  all_goals rw [abs_of_nonneg (by positivity)]; simp

end

variable {F}

theorem tube_mono (l : S ≤ S') (i) : F.tube S R i ⊆ F.tube S' R i := F.Ω_mono (big_pow_le _ l)

theorem both_mono (l : S ≤ S') (i) : F.both S R i ⊆ F.both S' R i := Set.union_subset_union (tube_mono l i) (Set.preimage_mono (tube_mono l i))

theorem tubular_const_z : F.Tub S T R fun _ => z := .of_nonneg (fun _ => z_nonneg) fun _ _ => le_add_of_nonneg_right (F.reach_nonneg ..)

theorem tubularBound_reach (l : T ≤ T') : F.Tub S T' R (F.reach T R) :=
  .of_nonneg (F.reach_nonneg T R) fun _ p => le_add_of_nonneg_of_le (z_nonneg p) (F.E_mono (big_pow_le _ l) p)

theorem tubularBound_mono (h : F.Tub S T R u) (l : T ≤ T') : F.Tub S T' R u := h.trans (tubular_const_z.add (tubularBound_reach l))

theorem weak_z' : F.Weak S T R fun _ => z' := .of_nonneg (fun _ => z'_nonneg) fun _ p => le_add_of_nonneg_left (add_nonneg (z_nonneg p) (F.reach_nonneg ..))

theorem weak_of_tubularBound (h : F.Tub S T R u) : F.Weak S T R u :=
  h.trans (.of_nonneg (fun _ p => add_nonneg (z_nonneg p) (F.reach_nonneg ..)) fun _ p => le_add_of_nonneg_right (z'_nonneg p))

theorem tubular_mem_of_tubularBound (h : F.Tub S T R u) : (F.tubular S R).Mem u := (eventually_ge_atTop T).mono fun _ => tubularBound_mono h

theorem tubular_le_weak : F.tubular S R ≤ F.weak S R := fun _ h => h.out.mono fun _ => weak_of_tubularBound

theorem weak_mirror (h : (F.weak S R).Mem u) : (F.weak S R).Mem fun i p => u i (mirror p) := by
  obtain ⟨T, h⟩ := h.out.exists
  obtain ⟨T', t⟩ := F.reach_le T R
  have a {T} : F.Weak S T R fun _ p => z (mirror p) := weak_z'.congr fun _ => z_mirror
  refine (eventually_ge_atTop T').mono fun T'' l => Thin.trans ((Thin.move h majorant_mirror).mono fun i p => by simp [both, or_comm]) ?_
  exact (a.add ((Thin.on (t.move majorant_mirror)).trans (a.add (by simpa using weak_of_tubularBound (tubularBound_reach l))))).add ((weak_of_tubularBound tubular_const_z).congr fun _ => z'_mirror)

theorem null_z' : (F.null R).Mem fun _ => z' :=
  ⟨mild_const (tame_of_dominates convex_z'.dominates), .of_nonneg (fun _ => z'_nonneg) fun _ p => le_add_of_nonneg_left (z_nonneg p), Negligible.zero.congr fun _ => F.second.symm⟩

theorem weak_of_null (h : (F.null R).Mem v) : F.Weak S T R v := h.2.1.on.trans ((weak_of_tubularBound tubular_const_z).add weak_z')

theorem thin_le_std : thin R (F.both S R) (fun i p => z p + F.reach T R i p) ≤ F.std S T R :=
  fun _ h => ⟨_, _, _, .const 0, .const 0, Space.zero _, Thin.congr h⟩

theorem std_mono (l : T ≤ T') : F.std S T R ≤ F.std S T' R := fun _ ⟨c, c', v, a, b, d, e⟩ => ⟨c, c', v, a, b, d, tubularBound_mono e l⟩

theorem std_anti (l : S ≤ S') : F.std S' T R ≤ F.std S T R := fun _ ⟨c, c', v, a, b, d, e⟩ => ⟨c, c', v, a, b, d, e.mono (both_mono l)⟩

theorem std_le : F.std S T R ≤ F.standard S R := fun _ h => (eventually_ge_atTop T).mono fun _ l => std_mono l h

theorem standard_anti (l : S ≤ S') : F.standard S' R ≤ F.standard S R := fun _ h => h.out.mono fun _ h => std_anti l h

theorem reg_z : Reg (F.std S T R) fun _ => z := Std.reg ⟨fun _ => convex_z, sized_convex convex_z, thin_le_std tubular_const_z⟩

theorem reg_z' : Reg (F.std S T R) fun _ => z' := Std.reg ⟨fun _ => convex_z', sized_convex convex_z', _, _, _, .const 0, .const 0, null_z', .of_eq_zero (by simp)⟩

theorem weak_of_standard (h : (F.standard S R).Mem u) :
    ∃ c c' : ι → ℝ, Bounded R c ∧ Bounded R c' ∧ (F.weak S R).Mem fun i p => u i p - c i * F.x p - c' i * F.x (mirror p) := by
  obtain ⟨T, c, c', v, a, b, d, e⟩ := h.out.exists
  exact ⟨c, c', a, b, (eventually_ge_atTop T).mono fun _ l => ((weak_of_tubularBound (tubularBound_mono e l)).add (weak_of_null d)).congr⟩

variable (F R S) in
structure Ample : Prop where
  cover (T : ℕ) : ∃ D, Near (F.standard S R) D ∧ (F.tubular S R).Mem D ∧ ∀ i p, F.reach T R i p ≤ D i p
  first : ∃ a, Reg (F.standard S R) a ∧ (F.weak S R).Mem fun i p => a i p - F.x p
  second : ∃ b, Reg (F.standard S R) b ∧ (F.weak S R).Mem fun i p => b i p - F.x (mirror p)

theorem Ample.mirror (A : F.Ample S R) (hu : Reg (F.standard S R) u) (hw : Reg (F.standard S R) w) (h : (F.weak S R).Mem fun i p => u i (mirror p) - w i p) :
    ∃ v, Reg (F.standard S R) v ∧ ((F.tubular S R).Mem fun i p => v i p - w i p) ∧ (∀ i p, |v i p - w i p| ≤ |u i (mirror p) - w i p|) ∧
      Thin R (fun i => mirror ⁻¹' F.tube S R i) 0 fun i p => u i (mirror p) - v i p := by
  obtain ⟨v, ev⟩ : ∃ v : ι → P → ℝ, ∀ i p, v i p = u i (Limit.mirror p) - w i p := ⟨_, fun _ _ => rfl⟩
  have sv : Sized R v := (hu.1.sized_mirror.sub hw.1).congr ev
  obtain ⟨L, y, sL, dL, hy, wL⟩ : ∃ L y, Sized R L ∧ (∀ i, Dominates (L i) (v i)) ∧ Reg (F.standard S R) y ∧ (F.weak S R).Mem fun i p => L i p - y i p := by
    obtain ⟨H, s, d⟩ := hu.2
    obtain ⟨H', s', d'⟩ := hw.2
    obtain ⟨_, _, c₁, c₂, e⟩ := weak_of_standard s.3
    obtain ⟨_, _, c₃, c₄, e'⟩ := weak_of_standard s'.3
    obtain ⟨a, ra, wa⟩ := A.first
    obtain ⟨b, rb, wb⟩ := A.second
    refine ⟨_, _, s.2.sized_mirror.add s'.2, fun i => ?_, (ra.smul (c₂.add c₃)).add (rb.smul (c₁.add c₄)),
      ((((weak_mirror e).add e').sub (wa.smul (c₂.add c₃))).sub (wb.smul (c₁.add c₄))).congr fun i p => by rw [mirror_twice]; ring⟩
    exact (Dominates.sub (H := fun p => H i (Limit.mirror p)) (u := fun p => u i (Limit.mirror p)) ⟨FixedPlaces.convex_mirror (d i).1, FixedPlaces.convex_mirror (d i).2⟩ (d' i)).congr (fun _ => rfl) fun p => (ev i p).symm
  obtain ⟨T, wL, wv⟩ := (wL.out.and (h.congr ev).out).exists
  have t := (Thin.abs wL).add (Thin.abs wv)
  obtain ⟨D, nD, tD, lD⟩ := A.cover T
  obtain ⟨T', l, hy, ⟨-, D', rD, eD⟩, tD⟩ := ((eventually_ge_atTop T).and ((reg_out hy).and ((near_out nD).and tD.out))).exists
  have tE : F.Tub S T' R fun i p => max (D' i p) (z p) := Thin.max (Thin.sub tD eD.of_zero.on).congr tubular_const_z
  have rE := stable_reg thin_le_std isOp_max rD reg_z tE
  have E0 (i p) : 0 ≤ max (D' i p) (z p) := le_max_of_le_right (z_nonneg p)
  have zE : Thin R (fun i => Limit.mirror ⁻¹' F.tube S R i) (fun i p => max (D' i p) (z p)) fun _ => z := .of_nonneg (fun _ => z_nonneg) (by simp)
  obtain ⟨J, bJ, J1, tJ⟩ := t.excess fun _ => z'_nonneg
  have z'E := (F.thin_z' S R).trans zE
  obtain ⟨J', bJ', J1', tJ'⟩ := (((t.mono fun _ => Set.subset_union_right).trans ((zE.add ((Thin.refl.add eD.abs.of_zero.on).le fun i p _ => by
    have := lD i p; have := F.reach_nonneg T R i p; grind)).add z'E)).add (z'E.smul bJ)).excess' E0
  obtain ⟨y', ey⟩ : ∃ y' : ι → P → ℝ, ∀ i p, y' i p = y i p + J i * z' p - J' i * max (D' i p) (z p) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨sy, H, s, d⟩ := ((hy.add (reg_z'.smul bJ)).sub (rE.smul bJ')).congr ey
  have key {v'} (sv' : Sized R v') (dv : ∀ i, Dominates (L i) (v' i)) (e : ∀ i p, v' i p ≤ |v i p|) :
      (F.Tub S T' R fun i p => max (L i p + v' i p - y' i p) 0) ∧ Reg (F.std S T' R) fun i p => max (L i p + v' i p - y' i p) 0 := by
    have a : F.Tub S T' R fun i p => max (L i p + v' i p - y' i p) 0 := ((tubularBound_mono tJ l).add (tE.smul bJ')).le fun i p _ => by
      rw [abs_of_nonneg (le_max_right _ _), ey]
      refine max_le ?_ (add_nonneg (le_max_right _ _) (mul_nonneg (zero_le_one.trans (J1' i)) (E0 i p)))
      grw [← le_max_left _ (0 : ℝ), ← le_abs_self, ← le_abs_self, e]
      linarith
    have b := ((sL.add sv').sub sy).max .zero
    have s2 := s.add s
    have c (i) := (s2.1 i).dominates_of_add (w := fun p => max (L i p + v' i p - y' i p) 0)
      (((((dv i).1.add (s.1 i)).max (d i).1).add (d i).2).congr fun p => by simp only [max_def]; split_ifs <;> linarith)
    exact ⟨a, b, _, ⟨fun i => (c i).convex, b.add (s2.2.smul (.const 2)), (thin_le_std a).add (s2.3.smul (.const 2))⟩, c⟩
  obtain ⟨a, b⟩ := key sv dL fun _ _ => le_abs_self _
  obtain ⟨a', b'⟩ := key sv.neg (fun i => (dL i).neg) fun _ _ => neg_le_abs _
  refine ⟨_, hw.add (reg_mono std_le ((b.sub b').smul (.const 2⁻¹))), tubular_mem_of_tubularBound ((a.sub a').smul (.const 2⁻¹)).congr, fun i p => ?_, tJ'.le fun i p _ => ?_⟩
  · rw [← ev, add_sub_cancel_left]
    clear * -; grind
  · rw [← sub_sub, ← ev, ey]
    generalize J' i * max (D' i p) (z p) = e
    generalize J i * z' p = f
    clear * -; grind

end Frame

end Grand.HodgeSignConclusion
