import Gln.GaussianModel.ArthurParameters.AmbientVariety.LinearShtukas.GalleryFamilies
import Gln.GaussianModel.ArthurParameters.AmbientVariety.LinearShtukas.SeshadriBound

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace ArthurParameters.Carrier

open Matrix Cartan Chevalley Word Ground
open scoped MatrixGroups LaurentSeries PowerSeries

variable {ι n R : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground}
  [CommRing R] [Algebra 𝔊.k R] [IsReduced R] {w : List C.Node} {𝔖 : Setup G 𝔊 w} (b : n) (j : Fin (w.length + 1))

variable (𝔖) in
structure Inside where
  Γ : Subgroup SL(𝔊.N n, 𝔊.F₀.K)
  sub : ∀ δ ∈ 𝔖.Γ, ∃ e ∈ Γ, e.toGL = toK δ
  near : ∀ e ∈ Γ, ∀ g ∈ G.points 𝔊.F.K, ∀ h ∈ G.points 𝔊.F.K,
    (∃ C : 𝔊.Big n 𝔊.F₀.O, (toK h).1 * C.map (algebraMap _ 𝔊.F₀.K) = 𝔊.F₀.ϖ • (e.1 * (toK g).1)) → ∃ δ ∈ 𝔖.Γ, toK δ = e.toGL
  H : Linear.Hodge (breadth G w) (2 * 𝔖.reach) Γ

theorem Close.coeff_series {c m : ℕ} {g g'} (p : Close (R := R) G 𝔊 c g g') {z : 𝔊.Δ R} {a b} (e : algebraMap _ _ z = (𝔊.τ R).1 ^ m * g a b) {i : ℤ}
    (l : i + c < 𝔊.r) : (z.series : R⸨X⸩).coeff i = (g' a b).coeff (i - m) := by
  obtain ⟨γ, -, k, rfl, rfl⟩ := p
  obtain ⟨y, h⟩ : ∃ y : both R 𝔊, algebraMap _ _ y = (double R 𝔊).τ.1 ^ c * γ a b := ⟨_, congr($(Disc.map_num k.1) a b)⟩
  have p : algebraMap _ _ y.1.1 = (𝔊.τ R).1 ^ c * (γ a b).1 := congr(($h).1)
  have q : (y.1.2 : R⸨X⸩) = ((loop R).τ ^ (c : ℤ)).1 * (γ a b).2 := congr(($h).2)
  replace p : 𝔊.t R ^ c * z = 𝔊.t R ^ m * y.1.1 := (𝔊.disc R).injective (by simp [e, p, mul_left_comm])
  replace p : (loop R).t ^ 𝔊.r ∣ (loop R).t ^ c * z.series - (loop R).t ^ m * y.1.2 := by
    rw [← Ideal.Quotient.eq_zero_iff_dvd, map_sub, sub_eq_zero]; simpa [z.trunc_eq, show y.1.1.trunc = _ from y.2, loop] using! congr(($p).trunc)
  replace p := Loop.mem_pow.1 (((loop R).map_mem_iff _).2 p) _ l
  simp only [map_sub, map_mul, map_pow, Disc.map_t, ← Units.val_pow_eq_pow_val, ← zpow_natCast, HahnSeries.coeff_sub, Loop.coeff_τ_mul, add_sub_cancel_right] at p
  exact (sub_eq_zero.1 p).trans (congr(($q).coeff _).trans (by rw [Loop.coeff_τ_mul]; congr 1; ring))

theorem Family.polar_iff (x : Family R 𝔖) (room : 4 * breadth G w + 2 * 𝔖.reach ≤ 𝔊.r) {g} (p : Close G 𝔊 (2 * (G.stride * 𝔖.radius)) (x.pos j) g) (I : Ideal R) :
    (∀ s t, Ground.top (x.linear b j).B (fun _ => breadth G w) s t ∈ I) ↔
      ∀ a c, (g.map (Loop.map (Ideal.Quotient.mk I)))⁻¹ a c ∈ (loop _).pow (G.depth b a - G.depth b c) := by
  have key (a c : n) {i : ℤ} (l : i < breadth G w) :
      (((x.linear b j).B a c).series : R⸨X⸩).coeff i = (g⁻¹ a c).coeff (i - (breadth G w + (G.depth b c - G.depth b a))) := by
    obtain ⟨m, e⟩ := Int.eq_ofNat_of_zero_le (a := breadth G w + (G.depth b c - G.depth b a)) (by unfold breadth pad depth; omega)
    refine e ▸ p.inv.coeff_series (congr($(Disc.map_num (x.gap_within b j).1) a c).trans ?_) (by unfold Setup.reach at room; omega)
    rw [Matrix.smul_apply, Shtuka.gap, Disc.scale_apply, smul_eq_mul, ← mul_assoc]
    exact congrArg (· * _) (by simpa [_root_.zpow_add] using congr((𝔊.τ R ^ $e).1))
  simp only [top_apply (e := fun _ : n => breadth G w) (𝔊 := 𝔊) fun _ => by omega, Loop.mem_pow]
  refine ⟨fun h a c i l => Ideal.Quotient.eq_zero_iff_mem.2 (?_ : (g⁻¹ a c).coeff i ∈ I), fun h ⟨a, i⟩ ⟨c, l⟩ => ?_⟩
  · rw [← add_sub_cancel_right i (breadth G w + (G.depth b c - G.depth b a)), ← key a c (by omega), PowerSeries.coeff_coe]
    split_ifs; exacts [zero_mem _, h ⟨a, (i + (breadth G w + (G.depth b c - G.depth b a))).natAbs, by omega⟩ ⟨c, 0, by omega⟩]
  · dsimp only; split_ifs
    · rw [← LaurentSeries.coeff_coe_powerSeries, key a c (by omega)]; exact Ideal.Quotient.eq_zero_iff_mem.1 (h a c _ (by omega))
    · exact zero_mem _

namespace Inside

variable (A : Inside 𝔖)

include A in
theorem le : breadth G w ≤ 𝔊.r := by have := A.H.room; omega

theorem isSection {e} (f : Linear.Section (breadth G w) (2 * 𝔖.reach) e A.Γ) :
    IsSection (𝔖 := 𝔖) (fun l => -(e * G.wallDeg b w[l] * if l.1 < j then 1 else 𝔊.q)) fun _ _ _ _ x => f.val (x.linear b j) where
  map a x y e l := by
    have := f.iso (Family.iso_of_eq (x := x) (y := y) b j A.le a (.id _ _) y.radical l le_rfl (by ext; simp [← e]) (fun _ _ => by ext; simp [← e]) (by simp [← e]))
    rwa [f.map, f.map, one_pow, one_mul] at this
  iso {R _ _ _ x y} I e := by
    obtain ⟨y, J, rad, frob⟩ := y
    obtain rfl : J = x.J := e
    obtain ⟨U, h⟩ := Family.exists_iso b j A.le A.sub I Linear.le_frob
    rw [f.twist h, ← mul_assoc (G := R), ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Finset.prod_pow, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one fun l _ => by split_ifs <;> push_cast <;> group, Units.val_one, one_mul]
  congr a c x y N nil rad l l' h μ e := by
    have := complete_of_nil nil.choose_spec
    have := f.iso (Family.iso_of_eq b j A.le a c rad l l' h μ e)
    rwa [f.map, f.map, one_pow, one_mul, eq_comm] at this

def system : System 𝔖 where
  σ := n → A.H.ι
  weight l := ∑ b, -((2 * A.H.c : ℕ) * G.wallDeg b w[l] * if l.1 < j then 1 else 𝔊.q)
  val i _ _ _ _ x := ∏ b, (A.H.f (i b)).val (x.linear b j)
  isSection i :=
    have h (b : n) := A.isSection b j (A.H.f (i b))
    { map a _ _ e l := by rw [map_prod]; exact Finset.prod_congr rfl fun b _ => (h b).map a e l
      iso I e := by
        simp only [← Finset.prod_pow, fun b => (h b).iso I e, Finset.prod_mul_distrib, ← Units.coe_prod]
        rw [Finset.prod_comm]; congr 3; ext1 l; exact (Finset.sum_smul (R := ℤ) (x := Additive.ofMul (I.u l))).symm
      congr a c _ _ _ nil rad l l' p μ e := by rw [map_prod, map_prod]; exact Finset.prod_congr rfl fun b _ => (h b).congr a c nil rad l l' p μ e }
  free z := by
    choose i n using fun b => A.H.exists_ne (z.family.linear b j)
    exact ⟨i, Finset.prod_ne_zero_iff.2 fun b _ => n b⟩

theorem isHodge : (A.system j).IsHodge j A.H.c A.H.N where
  weight l := by
    simp only [system, ← two_mul_wallDeg, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by push_cast; ring
  seshadri := by
    refine ⟨{i | ∃ b, i b ∈ A.H.P}, fun R _ _ _ x g I p => ⟨fun m i ⟨b, h⟩ => ?_, fun π l prime h => ?_⟩⟩
    · exact Ideal.prod_mem _ (Finset.mem_univ b) (A.H.order _ I ((x.polar_iff b j A.H.room p I).2 (G.keeps_depth _ b _ (inv_mem m))) _ h)
    refine inv_mem_iff.1 (G.mem_I_of_keeps _ (inv_mem (G.map_mem_scheme _ p.scheme.2)) fun b =>
      (x.polar_iff b j A.H.room p I).1 (A.H.zeros _ I π l fun t m => ?_))
    choose i ne using fun b => A.H.exists_ne ((x.linear b j).map (.of π) (le_sup_left.trans l))
    obtain ⟨a, -, k⟩ := Ideal.IsPrime.prod_mem_iff.1 (h (Function.update i b t) ⟨b, by simpa⟩)
    obtain rfl | n := eq_or_ne a b
    · rwa [Function.update_self] at k
    · rw [Function.update_of_ne n] at k; exact (ne a (((A.H.f _).map ..).trans (l (Ideal.mem_sup_right k)))).elim

theorem proportional (x : Family R 𝔖) (j : Fin w.length) (z : x.moves j = 0) (i i' : n → A.H.ι) :
    (A.system j.castSucc).val i x * (A.system j.succ).val i' x = (A.system j.castSucc).val i' x * (A.system j.succ).val i x := by
  simp only [system, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun b _ => (pow_q_inj (𝔊 := 𝔊)).1 ?_
  obtain ⟨U, u, h⟩ := Family.exists_iso_succ (Γ := A.Γ) b A.le j z
  simp only [mul_pow, Linear.Section.twist _ h]; ring

end Inside

end ArthurParameters.Carrier
