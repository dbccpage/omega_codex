import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Flag.Vertex
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Flag.SmallResolution
namespace ArtinAllFields.EisensteinContinuation₃.FlagBlowupChart
open IsLocalRing Matrix Polynomial
variable {A B Λ : Type} [CommRing A] [CommRing B] [CommRing Λ] [IsLocalRing A] [IsLocalRing B]
  {h : ℕ} {π : B →+* Λ} {N : Ideal B} {y : Fin h → B} {p : B}

structure Chart (n : Form π N y p) (f : B →+* A) (t : B) : Prop where
  ker : N ≤ RingHom.ker f
  cancel : ∀ x, f t * x = 0 → x = 0
  dvd : ∀ b, f t ∣ f b ↔ b ∈ N ⊔ ideal n.U
  t_mem : t ∈ n.𝔢
  mem : ideal (f ∘ vecCons t y) ≤ maximalIdeal A
  unit : IsUnit (f p)
  gen : ∀ R : Subring A, Full R → (∀ b x, f b = f t * x → x ∈ R) → ∀ x, x ∈ R

namespace Chart
variable [IsNoetherianRing A] [IsNoetherianRing B] {n : Form π N y p} {f : B →+* A} {t : B} (c : Chart n f t)
include c

theorem exists_e : ∃ e : Fin 3 → A, ∀ i, f (n.U i) = f t * e i :=
  Classical.skolem.1 fun i => (c.dvd _).2 (Ideal.mem_sup_right (mem_ideal n.U i))

theorem ev_mem {b : B} (hb : b ∈ n.ev) : f b ∈ ideal (f ∘ vecCons t y) :=
  (sup_le (c := (ideal (f ∘ vecCons t y)).comap f) (fun b hb => Ideal.mem_comap.2 <| Ideal.mem_of_dvd _ ((c.dvd b).2 hb) (mem_ideal (f ∘ vecCons t y) 0))
    (ideal_le.2 fun i => mem_ideal (f ∘ vecCons t y) i.succ) : n.ev ≤ _) hb

theorem unit_q : IsUnit (f n.q) := by obtain ⟨e, he⟩ := n.pow; rw [he, map_pow]; exact c.unit.pow _

theorem isUnit_map_y_add_q : IsUnit (f (n.y₁ + n.q)) := not_not.1 fun h =>
  ((maximalIdeal A).add_mem_iff_right (c.mem (c.ev_mem (n.y_le n.y₁_mem)))).1 (map_add f _ _ ▸ h) c.unit_q

section
variable {e : Fin 3 → A} (he : ∀ i, f (n.U i) = f t * e i)
include he

theorem lin {b : B} {x : A} (hx : f b = f t * x) :
    ∃ μ : Fin 3 → B, x = f (μ 0) * e 0 + f (μ 1) * e 1 + f (μ 2) * e 2 ∧ (b ∈ n.𝔢 → μ 0 ∈ n.ev) := by
  obtain ⟨μ, hμ⟩ := exists_lin ((c.dvd b).1 ⟨x, hx⟩)
  refine ⟨μ, sub_eq_zero.1 (c.cancel _ ?_), fun h => n.meets.lin μ ((Submodule.sub_mem_iff_right _ h).1 (n.le hμ))⟩
  have := c.ker hμ
  simp [dotProduct, Fin.sum_univ_three, he, hx] at this
  linear_combination this

theorem rel {a b : B} {i j} (h : a * n.U i + b * n.U j ∈ N ⊔ ideal n.U * ideal n.U) : f t ∣ f a * e i + f b * e j := by
  obtain ⟨ν, hν⟩ := exists_quad h
  refine ⟨∑ i, ∑ j, f (ν i j) * e i * e j, sub_eq_zero.1 (c.cancel _ ?_)⟩
  have := c.ker hν
  simp [dotProduct, Fin.sum_univ_three, he] at this ⊢
  linear_combination this

theorem inv {b : B} {x : A} (hx : f b = f t * x) (hb : b ∈ n.𝔢) : ∃ m, x - f m * e 1 ∈ ideal (f ∘ vecCons t y) := by
  obtain ⟨μ, rfl, h0⟩ := c.lin he hx
  have h2 : e 2 ∈ ideal (f ∘ vecCons t y) := (Ideal.unit_mul_mem_iff_mem _ c.isUnit_map_y_add_q).1 <|
    (Ideal.add_mem_iff_right _ (Ideal.mul_mem_right (e 1) _ (c.ev_mem (n.y_le (neg_mem n.y₂_mem))))).1
      (Ideal.mem_of_dvd _ (c.rel he n.rel₃) (mem_ideal (f ∘ vecCons t y) 0))
  refine ⟨μ 1, ?_⟩
  convert add_mem (Ideal.mul_mem_right (e 0) _ (c.ev_mem (h0 hb))) (Ideal.mul_mem_left _ (f (μ 2)) h2) using 1
  ring

theorem one : ∃ m, 1 - f m * e 1 ∈ ideal (f ∘ vecCons t y) ∧ IsUnit (f m) ∧ IsUnit (e 1) := by
  obtain ⟨m, hm⟩ := c.inv he (mul_one _).symm c.t_mem
  exact ⟨m, hm, IsUnit.mul_iff.1 (isUnit_of_mem_nonunits_one_sub_self _ (c.mem hm))⟩
end

theorem ratio {b : B} {x : A} (hx : f b = f t * x) (hb : b ∈ n.𝔢) : ∃ l m, IsUnit (f l) ∧ f l * x - f m ∈ ideal (f ∘ vecCons t y) := by
  obtain ⟨e, he⟩ := c.exists_e
  obtain ⟨m, hm⟩ := c.inv he hx hb
  obtain ⟨l, hl, u, -⟩ := c.one he
  refine ⟨l, m, u, ?_⟩
  convert sub_mem (Ideal.mul_mem_left _ (f l) hm) (Ideal.mul_mem_left _ (f m) hl) using 1
  ring

theorem main : IsCoord (f ∘ vecCons t y) ∧ ∃ u z, IsUnit u ∧ f (n.U 1) = f t * u ∧ f (n.U 0) = z * f (n.U 1) ∧
    ∀ F : B[X], F.eval₂ f z ∈ ideal (f ∘ y) → F ∈ n.vertex.map C := by
  obtain ⟨e, he⟩ := c.exists_e
  obtain ⟨-, -, -, u⟩ := c.one he
  obtain ⟨z, hz⟩ := u.dvd (a := e 0)
  obtain ⟨w, hw⟩ := u.dvd (a := e 2)
  let v := Ideal.Quotient.mk (Ideal.span {f t})
  have hv (x) : v x = 0 ↔ f t ∣ x := Ideal.Quotient.eq_zero_iff_dvd _ _
  have : Nontrivial (A ⧸ Ideal.span {f t}) :=
    Ideal.Quotient.nontrivial_iff.2 (Ideal.span_singleton_ne_top (c.mem (mem_ideal (f ∘ vecCons t y) 0)))
  have : IsLocalRing (A ⧸ Ideal.span {f t}) := .of_surjective' _ Ideal.Quotient.mk_surjective
  obtain ⟨g, hg⟩ : ∃ g : Λ →+* A ⧸ Ideal.span {f t}, ∀ b, g (π b) = v (f b) :=
    ⟨π.liftOfSurjective n.onto ⟨v.comp f, fun b hb => (hv _).2 ((c.dvd b).2 (n.ker_le hb))⟩, fun b => π.liftOfRightInverse_comp_apply _ _ _ b⟩
  have r1 : v (f n.r₁ + f n.y₁ * z) = 0 := (hv _).2 (u.dvd_mul_left.1 ((c.rel he n.rel₁).trans (dvd_of_eq (by rw [hz]; ring))))
  have r2 : v (f n.r₂ + f n.y₂ * z) = 0 := (hv _).2 (u.dvd_mul_left.1 ((c.rel he n.rel₂).trans (dvd_of_eq (by rw [hz]; ring))))
  have r3 : v (f (n.y₁ + n.q) * w - f n.y₂) = 0 := (hv _).2 (u.dvd_mul_left.1 ((c.rel he n.rel₃).trans (dvd_of_eq (by rw [hw, map_neg]; ring))))
  rw [map_sub, sub_eq_zero] at r3
  have co : IsCoord (Sum.elim (π ∘ y) ![π n.r₁, π n.r₂, π n.ω]) := by
    convert n.coord.comp (Function.injective_id.sumMap (Fin.succ_injective 3)) using 1
    ext (i | i)
    · rfl
    · fin_cases i <;> rfl
  obtain ⟨d, hd, i, hi⟩ := n.y₁_eq
  obtain ⟨h1, h2⟩ := line (y₁ := π n.y₁) (y₂ := π n.y₂) (q := π n.q) co ⟨π ∘ d, by simp [← hd], i, hi.map π⟩
    (map_ideal π y ▸ Ideal.mem_map_of_mem π n.y₂_mem) g (v z)
    (by
      ext x
      obtain ⟨b, rfl⟩ := n.onto x
      rw [RingHom.mem_ker, hg, hv, c.dvd, n.eis]; simp)
    (fun i => by
      rw [Function.comp, hg]
      exact (map_mem_max Ideal.Quotient.mk_surjective).2 (c.mem (mem_ideal (f ∘ vecCons t y) i.succ)))
    (hg _ ▸ c.unit_q.map v) (by simpa [hg] using r1) (by simpa [hg] using r2) fun R full hR zR x => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      have full : Full (R.comap v) := fun u x hu => full (v u) (v x) (hu.map v)
      have hR (b) : f b ∈ R.comap v := by rw [Subring.mem_comap, ← hg]; exact hR _
      have wR := full _ w c.isUnit_map_y_add_q (hR _) (by rw [Subring.mem_comap, r3]; exact hR _)
      have key (b x) (hx : f b = f t * x) : ∃ r ∈ R.comap v, r * e 1 = x := by
        obtain ⟨μ, rfl, -⟩ := c.lin he hx
        exact ⟨f (μ 0) * z + f (μ 1) + f (μ 2) * w, add_mem (add_mem (mul_mem (hR _) zR) (hR _)) (mul_mem (hR _) wR), by rw [hz, hw]; ring⟩
      obtain ⟨r, hr, e1⟩ := key t 1 (mul_one _).symm
      refine c.gen _ full (fun b x hx => ?_) x
      obtain ⟨s, hs, rfl⟩ := key b x hx
      exact mul_mem hs (full r _ (.of_mul_eq_one _ e1) hr (e1 ▸ one_mem _))
  rw [show g ∘ π ∘ y = v ∘ f ∘ y from funext fun _ => hg _] at h1 h2
  refine ⟨?_, e 1, z, u, he 1, by rw [he, he, hz]; ring, fun F hF => Ideal.mem_map_C_iff.2 fun k => ?_⟩
  · rw [vecCons, Fin.comp_cons]; exact coord_cons c.cancel h1
  have mem := Ideal.mem_map_C_iff.1 (h2 (F.map π) (by
    rw [eval₂_map, show g.comp π = v.comp f from RingHom.ext hg, ← hom_eval₂, ← map_ideal]
    exact Ideal.mem_map_of_mem v hF)) k
  have hr : n.r₁ ∈ n.vertex := Ideal.mem_sup_left (Ideal.subset_span (.inl rfl))
  have hω : n.ω ∈ n.vertex := Ideal.mem_sup_left (Ideal.subset_span (.inr rfl))
  have ev : n.ev ≤ n.vertex := le_sup_right
  have mem := (ideal_le (K := n.vertex.map π)).2 (by
    rintro (i | i)
    · exact Ideal.mem_map_of_mem π (ev (n.y_le (mem_ideal y i)))
    · fin_cases i <;> refine Ideal.mem_map_of_mem π ?_
      exacts [hr, (Ideal.add_mem_iff_left _ (Ideal.mul_mem_left _ _ hω)).1 (ev n.r₂_mem), hω]) mem
  rw [coeff_map, ← Ideal.mem_comap, Ideal.comap_map_of_surjective' π n.onto] at mem
  exact sup_le le_rfl (n.ker_le.trans (le_sup_left.trans ev)) mem

theorem good : ∃ 𝔤 : Ideal B, 𝔤.IsPrime ∧ (ideal (f ∘ y)).comap f ⊔ n.ev ≤ 𝔤 ∧ p ∈ 𝔤 ∧ n.r₁ ∉ 𝔤 := by
  obtain ⟨co, u, z, hu, h1, h0, tr⟩ := c.main
  have : (ideal (f ∘ y)).IsPrime := (co.comp (Fin.succ_injective h)).isFrame.prime
  have := n.vertex_prime.1
  have ne : f (n.U 1) ∉ ideal (f ∘ y) := fun h => by
    obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.1 h
    obtain ⟨_, -, ind⟩ := co
    simp only [Function.comp] at ha
    exact ind (vecCons u (-a)) (by simp [Fin.sum_univ_succ, ha, h1, mul_comm u]) 0 hu
  obtain ⟨𝔮, _, mem, lt, lt'⟩ := exists_curve (K := (ideal (f ∘ y)).comap (eval₂RingHom f z)) (a := n.U 0) (b := n.U 1) tr
    (Ideal.mem_sup_right (n.U_le (mem_ideal _ _))) (by simpa using ne) (by simp [h0, mul_comm z])
  exact n.exists_good (c.ker.trans (Ideal.ker_le_comap f)) (ideal_le.2 (mem_ideal (f ∘ y))) ne (fun b hb => lt.le (by simpa using hb)) mem lt'
end ArtinAllFields.EisensteinContinuation₃.FlagBlowupChart.Chart
