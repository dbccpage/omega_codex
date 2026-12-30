import Gln.GaussianModel.FormsAsCovers.Cover.EulerCharacteristics.IntersectionNumbers
import Gln.GaussianModel.FormsAsCovers.Cover.EulerCharacteristics.StructureSheaf

noncomputable section

namespace FormsAsCovers.Cover.Thick
open Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Tests FormsAsCovers.Tests.Sheaves FormsAsCovers.Period Filter Topology
open GaussianFoundations.Rules (mass)

variable {P : Type} {T : Sheaves P} {O : T.Ob} {χ : T.Ob → ℝ} {E J U V g : P → ℝ}

theorem mass_box_le (e : T.Eff E) (j : T.Flat E J) (v : T.Flat E V) (meet : J ⊓ V = E) (O) :
    T.mass (T.cone V (T.cone J O)) ≤ (2 * T.cost 1 + 1) * T.mass (T.cone E O) + T.mass (T.cone E (T.twist (-E) O)) := by
  have a : T.Eff (J - E) := ⟨sub_mem j.div e.1, by simp [← meet]⟩
  have b : T.Eff (V - E) := ⟨sub_mem v.div e.1, by simp [← meet]⟩
  have w : T.Eff V := ⟨v.div, e.2.trans (sub_nonneg.1 b.2)⟩
  have apart : (J - E) ⊓ (V - E) = 0 := by rw [← inf_sub, meet, sub_self]
  have h₁ := T.mass_ext (T.cone_ext w (T.cone_add a e O))
  have h₂ := T.mass_ext (T.cone_ext a (T.cone_add b e (T.twist (-E) O)))
  have h₃ := mass_third (T.ext_cone a (T.cone E (T.twist (-E) O)))
  rw [sub_add_cancel] at h₁ h₂
  rw [← T.cone_twist a (neg_mem e.1), T.cone_comm w a] at h₁
  rw [((liesOn_cone a _).inf ((thick_liesOn _).cone a ((thick_liesOn _).twist (-E) (liesOn_cone b _))) a b (apart ▸ zero_mem _)).mass_eq apart.le] at h₂
  nth_rw 2 [T.cone_twist e (neg_mem e.1)] at h₃
  rw [← T.twist_add (neg_mem a.1) (neg_mem e.1), ← neg_add, sub_add_cancel] at h₃
  linarith [mass_third (T.ext_cone w (T.cone E O)), j.neg.mass_le (liesOn_cone e O), v.neg.mass_le (liesOn_cone e O)]

variable {d : ℕ} [Meets d P]

namespace IsStructure
variable (h : IsStructure T χ O)
include h

theorem cone (e : T.Eff E) (M) : χ (T.cone E M) = χ M - χ (T.twist (-E) M) := eq_sub_of_add_eq' ((h.test ⊤).1 (T.ext_cone e M) trivial trivial trivial).symm

theorem euler_cone (e : T.Eff E) (m : g ∈ T.Div) : χ (T.cone E (T.twist g O)) = volume g - volume (-E + g) := by
  rw [h.cone e, ← T.twist_add (neg_mem e.1) m, h.euler m, h.euler (add_mem (neg_mem e.1) m)]

theorem mass_cone_le (e : T.Eff E) (u : T.Flat E U) (a : U + g ∈ T.Nef) (b : U + g - E ∈ T.Nef) :
    T.mass (T.cone E (T.twist g O)) ≤ T.cost 1 * ((d + 2) * ∑ n ∈ .range (d + 2), (volume (g + n • T.H) - volume (-E + (g + n • T.H)))) := by
  have m : g ∈ T.Div := by simpa using sub_mem (mem_div a) u.div
  have l := u.neg.mass_le (liesOn_cone e (T.twist (U + g) O))
  rw [← T.cone_twist e (neg_mem u.div), ← T.twist_add (neg_mem u.div) (mem_div a), neg_add_cancel_left] at l
  refine l.trans (mul_le_mul_of_nonneg_left ((h.mass_le a b e.2).trans_eq (congrArg _ (Finset.sum_congr rfl fun n _ => ?_))) (cost_cut_constant_pos le_rfl).le)
  have k := nsmul_mem (mem_div T.nef) n
  rw [← T.cone_twist e k, ← T.twist_add k (mem_div a), add_comm, add_assoc, T.twist_add u.div (add_mem m k), T.cone_twist e u.div,
    u.test_twist (h.test _) (liesOn_cone e _), h.euler_cone e (add_mem m k)]

end IsStructure

variable {F ι : Type} [Field F] [NumberField F] {Z : GaussianFoundations.Flow} {B : Boxes F Z ι} {𝒯 : AddSubmonoid (Z → ℝ)} (D : Period.Base B (total P) 𝒯) (slow : P → ℝ)

structure HasClasses : Prop where
  square (J : ι) : cl (D.fibre J) * cl (D.fibre J) = 0
  legs (𝔭) : ∀ z ∈ ({D.z 𝔭, D.z' 𝔭} : Set _), IsConvex z ∧ (total P).FlatOn {p | 0 < D.special 𝔭 p} z
  degree (J : ι) {θ : Z → ℝ} : θ ∈ D.thetas → 0 ≤ θ → ∀ x, deg (cl (D.fibre J) * cl (D.theta θ) * x) = mass θ * deg (cl D.fast * cl slow * x)
  integrable {θ : Z → ℝ} : θ ∈ D.thetas → MeasureTheory.Integrable θ
  light : Tendsto (fun n => mass (D.slack n)) atTop (𝓝 0)
  shallow (𝔭) {x} : Nef x → Tendsto (fun n => deg (cl (D.special 𝔭 ⊓ D.theta (D.slack n)) * x)) atTop (𝓝 0)

theorem isDivisor (h : U ∈ (total P).Div) : IsDivisor U := let ⟨_, (a : IsConvex _), (b : IsConvex _)⟩ := mem_span_cone.1 h; by simpa using b.isDivisor.sub a.isDivisor

variable {D slow} {θ : Z → ℝ}

theorem exists_le (J) (m : θ ∈ D.thetas ∧ 0 ≤ θ) : ∃ k ≥ (0 : ℝ), ∀ p, (D.fibre J ⊓ D.theta θ) p ≤ k * D.special (B.prime J) p :=
  let ⟨k, p, l⟩ := (D.cuts (B.prime J) m).meet
  ⟨k, p, fun x => le_of_abs_le (l x)⟩

theorem subset_special (J) (m : θ ∈ D.thetas ∧ 0 ≤ θ) : {p | 0 < (D.fibre J ⊓ D.theta θ) p} ⊆ {p | 0 < D.special (B.prime J) p} :=
  let ⟨_, k, l⟩ := exists_le J m; fun p h => pos_of_mul_pos_right (lt_of_lt_of_le h (l p)) k

theorem isBox (J) (m : θ ∈ D.thetas ∧ 0 ≤ θ) : IsBox (D.fibre J) (D.theta θ) :=
  have c := D.cuts (B.prime J) m
  ⟨⟨isDivisor (D.fibre_div J), isDivisor c.div⟩, ⟨D.fibre_nonneg J, c.nonneg⟩, (D.flat_fibre _ J).mono (subset_special J m), c.isFlat.flat.mono (subset_special J m)⟩

namespace HasClasses
variable (h : HasClasses D slow) (J : ι)
include h

theorem eventually_mass (m : θ ∈ D.thetas ∧ 0 ≤ θ) (i : ℕ) : letI E := D.fibre J ⊓ D.theta θ; ∀ᶠ T in (total P).rich, ∀ ⦃χ O⦄, IsStructure T χ O →
    T.mass (T.cone E (T.twist ((-i : ℝ) • E) O)) ≤
      T.cost 1 * ((d + 2) * ∑ n ∈ .range (d + 2), (volume ((-i : ℝ) • E + n • T.H) - volume ((-i - 1 : ℝ) • E + n • T.H))) := by
  obtain ⟨k, k0, le⟩ := exists_le J m
  have box := isBox J m; have sub := subset_special J m
  have div := Space.inf_div (D.fibre_div J) (D.cuts (B.prime J) m).div
  obtain ⟨⟨v, cv : IsConvex v, ev⟩, w, cw, ew⟩ := (D.cuts (B.prime J) m).isFlat.flat
  obtain ⟨⟨cz, -, y, cy, ey⟩, cz', -, y', cy', ey'⟩ := And.intro (h.legs (B.prime J) _ (.inl rfl)) (h.legs (B.prime J) _ (.inr rfl))
  obtain ⟨-, x, cx, ex⟩ := D.flat_fibre (B.prime J) J
  have cj : D.fibre J ∈ (total P).Convex := by simpa using (D.fibre_class J 1).1
  have a := (total P).sup_mem cv (zero_mem _); have b := (total P).Convex.smul_mem k0 cz; have c := (total P).Convex.smul_mem k0 cz'
  obtain ⟨U, cU, cE, flat⟩ : ∃ U ∈ (total P).Convex, U - D.fibre J ⊓ D.theta θ ∈ (total P).Convex ∧ (total P).ConvexOn {p | 0 < (D.fibre J ⊓ D.theta θ) p} (-U) := by
    refine ⟨_, add_mem (add_mem cj a) (add_mem b c), ?_, _, add_mem (add_mem cx cw) ((total P).Convex.smul_mem k0 (add_mem cy cy')), fun p l => ?_⟩
    · convert (total P).sup_mem (add_mem ((total P).sup_mem cj a) (add_mem b c)) (add_mem (add_mem cj a) ((total P).sup_mem b c)) using 1
      ext p
      have e : (D.fibre J ⊓ D.theta θ) p = min (min (D.fibre J p) (max (v p) 0)) (k * D.special (B.prime J) p) := by
        obtain l | l := (show 0 ≤ D.special (B.prime J) p from le_inf_iff.2 (D.legs_nonneg _) p).eq_or_lt
        · simpa [← l, show 0 ≤ D.fibre J p from D.fibre_nonneg J p] using (le p).antisymm (by simpa [← l] using le_inf_iff.2 box.nonneg p)
        · rw [← ev l, max_eq_left (show 0 ≤ D.theta θ p from box.nonneg.2 p)]; exact (min_eq_left (le p)).symm
      rw [Pi.sub_apply, e, Period.Base.special, Pi.inf_apply, mul_min_of_nonneg _ _ k0]
      simp only [Pi.add_apply, Pi.sup_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; clear * -; grind
    · replace l := sub l
      simp [← ex l, ← ew l, ← ey l, ← ey' l, ← ev l, show 0 ≤ D.theta θ p from box.nonneg.2 p]; ring
  have nef (j : ℕ) (l : j ≤ i + 1) := Space.eventually_nef (add_mem ((total P).Convex.smul_mem j.cast_nonneg cE)
    ((total P).Convex.smul_mem (sub_nonneg.2 (Nat.cast_le.2 l)) cU))
  filter_upwards [Space.eventually_div div, Flat.eventually div (Space.mem_div cU) ⟨⟨U, cU, fun _ _ => rfl⟩, flat⟩, nef i (by simp), nef (i + 1) le_rfl] with T e f a b χ O s
  refine (s.mass_cone_le ⟨e, le_inf_iff.2 box.nonneg⟩ (f.smul (show (0 : ℝ) ≤ i + 1 by positivity)) (by convert a using 1; push_cast; module)
    (by convert b using 1; push_cast; module)).trans_eq ?_
  congr! 5; module

theorem isThick : ∀ᶠ T in (total P).rich, ∀ ⦃χ O⦄, IsStructure T χ O → ∀ g ∈ T.Div, D.IsThick T (T.twist g O) J := by
  have box (n) := isBox J (D.slack_mem n); have v (n) := (D.cuts (B.prime J) (D.slack_mem n)).div; have div (n) := Space.inf_div (D.fibre_div J) (v n)
  have z := isDivisor (D.special_div (B.prime J)); have z0 := le_inf_iff.2 (D.legs_nonneg (B.prime J)); have pos (n) := le_inf_iff.2 (box n).nonneg
  have vol := tendsto_volume box (tendsto_deg_of_le (fun n => isDivisor (div n)) pos (box 0).div.1 z z0 (by simp) (fun n => (exists_le J (D.slack_mem n)).imp fun _ => And.right)
    fun x nef => squeeze_zero (fun n => nef.nonneg (z.min (isDivisor (div n))) (le_inf z0 (pos n)))
      (fun n => nef.mono (z.min (isDivisor (div n))) (z.min (box n).div.2) fun _ => min_le_min le_rfl (min_le_right ..)) (h.shallow _ nef))
    fun x => by simpa only [h.degree J (D.slack_mem _).1 (D.slack_mem _).2, zero_mul] using h.light.mul_const _
  filter_upwards [Space.eventually_div (D.fibre_div J), eventually_countable_forall.2 fun n => (Space.eventually_div (div n)).and
    ((Flat.eventually (div n) (D.fibre_div J) (box n).flat.1).and (Flat.eventually (div n) (v n) (box n).flat.2)),
    eventually_countable_forall.2 fun n => eventually_countable_forall.2 (h.eventually_mass J (D.slack_mem n))] with T j flat le χ O s g m
  have lim (i) := squeeze_zero (f := fun n => T.mass _) (fun _ => T.mass_nonneg _) (fun n => le n i s) (t₀ := atTop) (by
    simpa only [sub_self, Finset.sum_const_zero, mul_zero] using
      ((tendsto_finsetSum (.range (d + 2)) fun n _ => (vol (-i) (n • T.H)).sub (vol (-i - 1) (n • T.H))).const_mul (d + 2 : ℝ)).const_mul (T.cost 1))
  obtain ⟨R, one, dom⟩ := exists_dom m
  refine squeeze_zero (fun _ => T.mass_nonneg _) (fun n => le_trans ?_ (mul_le_mul_of_nonneg_left (mass_box_le ⟨(flat n).1, pos n⟩ (flat n).2.1 (flat n).2.2 rfl O)
    (cost_cut_constant_pos (T := T) one).le)) (by simpa [T.twist_zero] using (((lim 0).const_mul (2 * T.cost 1 + 1)).add (lim 1)).const_mul (T.cost R))
  rw [T.cone_twist ⟨j, D.fibre_nonneg J⟩ m, T.cone_twist ⟨(flat n).2.2.div, (box n).nonneg.2⟩ m]; exact dom.mass_le one _

theorem euler_box (supply : IsDenseProfileMonoid 𝒯) {ψ} (m : ψ ∈ 𝒯) : ∀ᶠ T in (total P).rich, ∀ ⦃χ O b⦄, IsStructure T χ O → HasSummands T b → ∀ g ∈ T.Div,
    χ (D.box T (T.twist g O) J ψ) = d * deg (cl D.fast * cl slow * cl g ^ (d - 1)) / d.factorial * mass ψ := by
  obtain ⟨θ, near⟩ := (D.near m).choice
  have good := near.mono fun n k => And.intro k.1 (le_trans (a := 0) (supply.profile m).1 k.2.1)
  have i := (supply.profile m).integrable
  have lim : Tendsto (fun n => mass (θ n)) atTop (𝓝 (mass ψ)) := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (add_zero (mass ψ) ▸ h.light.const_add (mass ψ))
    (near.mono fun n k => MeasureTheory.integral_mono i (h.integrable k.1) k.2.1) (near.mono fun n k =>
      have j := h.integrable (D.slack_mem n).1; (MeasureTheory.integral_mono (h.integrable k.1) (i.add j) k.2.2).trans_eq (MeasureTheory.integral_add' i j))
  filter_upwards [h.isThick J, D.tendsto_box (J := J) (c := 1) m ((near.and good).mono fun n k => ⟨θ n, D.cuts _ k.2, by simpa using k.1.2⟩),
    Space.eventually_div (D.fibre_div J), eventually_countable_forall.2 fun n => eventually_imp_distrib_left.2
      fun k => Space.eventually_div (D.cuts (θ := θ n) (B.prime J) k).div] with T thick box j v χ O b s summands g m
  refine tendsto_nhds_unique (box summands (s.test _) (thick s g m)) ((lim.const_mul _).congr' (good.mono fun n k => ?_))
  have e : T.Eff (D.fibre J) := ⟨j, D.fibre_nonneg J⟩
  dsimp only
  rw [s.cone ⟨v n k, (isBox J k).nonneg.2⟩, ← T.cone_twist e (neg_mem (v n k)), ← T.twist_add (neg_mem (v n k)) m, s.euler_cone e m,
    s.euler_cone e (add_mem (neg_mem (v n k)) m), (isBox J k).volume_eq (h.square J), h.degree J k.1 k.2]; ring

end HasClasses

end FormsAsCovers.Cover.Thick
