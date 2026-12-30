import Gln.GaussianModel.Cohomology.Spreading.Equations
import Gln.GaussianModel.Cohomology.Variety.Ample

noncomputable section

namespace GaussianCohomology.Spread

open Finset RamanujanBound Variety Function Filter

variable {k L : Type} [Field k] [Field L] [Algebra k L] {X Y : Variety k} {h : X.G} {α β : X.A →ₐ[k] L}

def Same (α β : X.A →ₐ[k] L) : Prop := ∀ g, ∃ c : L, ∀ a ∈ X.deg g, β a = c * α a

theorem eventually_ne_zero (n : ¬X.irr ≤ RingHom.ker α) (hh : X.Ample h) (g : X.G) : ∀ᶠ n : ℕ in atTop, ∃ a ∈ X.deg (g + n • h), α a ≠ 0 :=
  have := RingHom.ker_isPrime α
  (hh (.of _ n) g).mono fun _ ⟨a, m, e⟩ => ⟨a, m, (mem_core m).not.1 e⟩

theorem exists_ne_zero (n : ¬X.irr ≤ RingHom.ker α) (hh : X.Generated h) : ∃ a ∈ X.deg h, α a ≠ 0 :=
  have := RingHom.ker_isPrime α
  (hh (.of _ n)).imp fun _ ⟨m, e⟩ => ⟨m, (mem_core m).not.1 e⟩

theorem same_of_veryAmple (n : ¬X.irr ≤ RingHom.ker α) (n' : ¬X.irr ≤ RingHom.ker β) (hh : X.VeryAmple h)
    (e : ∀ a ∈ X.deg h, ∀ b ∈ X.deg h, α a * β b = α b * β a) : Same α β := fun g => by
  obtain ⟨s, hs, ne⟩ := exists_ne_zero n hh.generated
  have pow (r a) (ha : a ∈ X.deg h ^ r) : β a = (β s / α s) ^ r * α a := by
    induction ha using Submodule.pow_induction_on_left' with
    | algebraMap => simp
    | add _ _ _ _ _ a b => simp [a, b, mul_add]
    | mem_mul b hb _ _ _ ih => rw [map_mul, map_mul, ih, eq_div_of_mul_eq ne ((mul_comm ..).trans (e s hs b hb)), pow_succ]; ring
  obtain ⟨r, ⟨c, hc, ne⟩, pos⟩ := ((eventually_ne_zero n' hh.polarises.ample (-g)).and (eventually_gt_atTop 0)).exists
  refine ⟨(β s / α s) ^ r * α c / β c, fun a ha => ?_⟩
  rw [eq_div_of_mul_eq ne ((map_mul ..).symm.trans (pow r (a * c) ((hh.deg_eq pos).le (X.mul_mem ha hc)))), map_mul]
  ring

theorem Same.cover (D : X.Double h) (hh : X.Generated h) {α β : D.cover.A →ₐ[k] L} (n : ¬X.irr ≤ RingHom.ker (α.comp D.proj.alg))
    (e : Same (α.comp D.proj.alg) (β.comp D.proj.alg)) : Same α β ∨ Same (α.comp D.inv.alg) β := by
  choose c e using e
  obtain ⟨s, hs, ne⟩ := exists_ne_zero n hh
  simp only [AlgHom.comp_apply, Map.alg_apply] at e ne
  have key (γ : D.cover.A →ₐ[k] L) (p : ∀ a, γ (D.proj.ring a) = α (D.proj.ring a)) (w : β D.w - c h * γ D.w = 0) : Same γ β := by
    refine fun (g : X.G) => ⟨c g, fun z hz => ?_⟩
    have := e g _ (X.mul_mem hz.2 hs (sub_add_cancel ..))
    rw [← show _ = z from D.add_mul_w z.1 z.2]
    simp only [map_add, map_mul, e _ _ hz.1, e _ _ hz.2, e _ _ hs, p, sub_eq_zero.1 w] at this ⊢
    exact mul_right_cancel₀ ne (by linear_combination γ D.w * this)
  refine (mul_eq_zero.1 (mul_right_cancel₀ (mul_ne_zero ne ne) ?_)).imp (key _ fun _ => rfl) (key _ (by simp))
  have a := congr(α $(D.w_eq))
  have b := congr(β $(D.w_eq))
  have q := e _ _ (X.mul_mem hs hs rfl)
  simp only [map_mul, map_sub, e _ _ hs, e _ _ D.f_mem, e _ _ D.Q_mem, AlgHom.comp_apply, Map.alg_apply, D.inv_w] at a b q ⊢
  linear_combination α (D.proj.ring s) ^ 2 * (b - c h ^ 2 * a) - α (D.proj.ring D.Q) * q

theorem Same.imageIdeal_le {θ : (X.prod Y).A →ₐ[k] L} (f : Map X Y) [f.Linear]
    (e : Same ((θ.comp (X.fst Y).alg).comp f.alg) (θ.comp (X.snd Y).alg)) : ((Map.id X).pair f).imageIdeal ≤ RingHom.ker θ := le_of_forms fun s m => by
  obtain ⟨c, e⟩ := e s.deg.2
  suffices θ s.val = c * θ ((X.fst Y).ring (((Map.id X).pair f).ring s.val)) by rwa [Map.imageIdeal_eq_zero _ m, map_zero, map_zero, mul_zero] at this
  refine prod_induction (C := fun a => θ a = c * θ ((X.fst Y).ring (((Map.id X).pair f).ring a))) s.mem (fun a _ b hb => ?_)
    fun (a b : (X.prod Y).A) p q => show θ (a + b) = c * θ ((X.fst Y).ring (((Map.id X).pair f).ring (a + b))) by simp only [map_add, p, q, mul_add]
  refine (congrArg θ (show _ = (X.fst Y).ring a * (X.snd Y).ring b from
    ((Algebra.TensorProduct.tmul_mul_tmul (R := k) a 1 1 b).trans (by simp)).symm)).trans (show _ = c * θ ((X.fst Y).ring (a * f.ring b)) from ?_)
  simp only [map_mul]
  exact congr(_ * $(e b hb)).trans (mul_left_comm ..)

theorem le_or_le (D : X.Double h) (hh : X.VeryAmple h) (y : (D.cover.prod D.cover).Point) {σ : Type} {s : σ → X.A}
    (span : X.deg (h + h) ≤ .span k (.range s))
    (dep : ∀ i j, (D.proj.comp (fst ..)).ring (s i) * (D.proj.comp (snd ..)).ring (s j) - (D.proj.comp (fst ..)).ring (s j) * (D.proj.comp (snd ..)).ring (s i) ∈ y.ideal) :
    ((Map.id _).pair (.id _)).imageIdeal ≤ y.ideal ∨ ((Map.id _).pair D.inv).imageIdeal ≤ y.ideal := by
  obtain ⟨L, _, _, θ, ker⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (θ : (D.cover.prod D.cover).A →ₐ[k] L), RingHom.ker θ = y.ideal :=
    ⟨y.ideal.ResidueField, _, _, IsScalarTower.toAlgHom .., y.ideal.ker_algebraMap_residueField⟩
  have n {Y : Variety k} (f : Map (D.cover.prod D.cover) Y) [f.Linear] : ¬Y.irr ≤ RingHom.ker (θ.comp f.alg) :=
    fun l => f.irr_not_le y fun _ m => ker.le (l m)
  let α := θ.comp (D.proj.comp (fst ..)).alg
  let β := θ.comp (D.proj.comp (snd ..)).alg
  have same : Same α β := same_of_veryAmple (n _) (n _) hh.add_self fun a ha b hb => by
    refine Submodule.span_induction₂ (p := fun a b _ _ => α a * β b = α b * β a) ?_ (by simp) (by simp) (by simp +contextual [add_mul, mul_add])
      (by simp +contextual [add_mul, mul_add]) (by simp +contextual) (by simp +contextual) (span ha) (span hb)
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    have := ker.ge (dep i j)
    rwa [RingHom.mem_ker, map_sub, sub_eq_zero, map_mul, map_mul] at this
  rw [← ker]
  exact (Same.cover (α := θ.comp (fst ..).alg) (β := θ.comp (snd ..).alg) D hh.generated (n (D.proj.comp (fst ..))) same).imp
    (Same.imageIdeal_le (.id _)) (Same.imageIdeal_le _)

end GaussianCohomology.Spread
