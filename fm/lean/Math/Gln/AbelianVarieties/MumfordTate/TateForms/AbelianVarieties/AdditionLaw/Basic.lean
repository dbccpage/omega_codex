import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.AdditionLaw.JetsAtPlaces
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.AdditionLaw.AlgebraicRelations

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

open Filter Topology

structure AddLaw (g : ℕ) (ι : Type) [Fintype ι] where
  θ : ι → (Fin g → ℂ) → ℂ
  an : ∀ i, AnalyticOnNhd ℂ (θ i) Set.univ
  o : ι
  one : θ o 0 = 1
  alg : ∀ i, θ i 0 ∈ Qb
  B : ι → ι → ι × ι × ι × ι → ℂ
  B_alg : ∀ i j x, B i j x ∈ Qb
  fe : ∀ i j u w, θ i (u + w) * θ j (u - w)
    = ∑ x, B i j x * (θ x.1 u * θ x.2.1 u * (θ x.2.2.1 w * θ x.2.2.2 w))
  Nu : ι → ι → ℂ
  Nu_alg : ∀ i j, Nu i j ∈ Qb
  null : ∀ i z, θ i z ^ 4 = ∑ j, Nu i j * θ j (z + z)
  imm : ∀ v (c : ℂ), (∀ i, fderiv ℂ (θ i) 0 v = c * θ i 0) → v = 0

namespace AddLaw
variable {ι : Type} [Fintype ι] (Θ : AddLaw g ι)

noncomputable def y (i : ι) (z : Fin g → ℂ) : ℂ := Θ.θ i z / Θ.θ Θ.o z
noncomputable def bb (i j : ι) (u w : Fin g → ℂ) : ℂ :=
  ∑ x, Θ.B i j x * (Θ.y x.1 u * Θ.y x.2.1 u * (Θ.y x.2.2.1 w * Θ.y x.2.2.2 w))

theorem ne0 : Θ.θ Θ.o 0 ≠ 0 := Θ.one ▸ one_ne_zero
theorem y0 (i) : Θ.y i 0 ∈ Qb := div_mem (Θ.alg _) (Θ.alg _)
theorem cont (i) : Continuous (Θ.θ i) := continuousOn_univ.1 (Θ.an i).continuousOn
theorem dif (i) {z} (h : Θ.θ Θ.o z ≠ 0) : DifferentiableAt ℂ (Θ.y i) z :=
  ((Θ.an i z trivial).div (Θ.an _ z trivial) h).differentiableAt

theorem eq_theta_add_mul_theta_sub_div {u w} (hu : Θ.θ Θ.o u ≠ 0) (hw : Θ.θ Θ.o w ≠ 0) (i j) :
    Θ.bb i j u w = Θ.θ i (u + w) * Θ.θ j (u - w) / (Θ.θ Θ.o u ^ 2 * Θ.θ Θ.o w ^ 2) := by
  rw [Θ.fe, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by simp only [y]; field_simp

theorem addition_law_quotient_formula {u w} (hu : Θ.θ Θ.o u ≠ 0) (hw : Θ.θ Θ.o w ≠ 0) (h : Θ.bb Θ.o Θ.o u w ≠ 0) :
    Θ.θ Θ.o (u + w) ≠ 0 ∧ Θ.θ Θ.o (u - w) ≠ 0 ∧ ∀ i,
      Θ.y i (u + w) = Θ.bb i Θ.o u w * (Θ.bb Θ.o Θ.o u w)⁻¹ ∧
      Θ.y i (u - w) = Θ.bb Θ.o i u w * (Θ.bb Θ.o Θ.o u w)⁻¹ := by
  rw [Θ.eq_theta_add_mul_theta_sub_div hu hw] at h
  obtain ⟨a, b⟩ := mul_ne_zero_iff.1 (div_ne_zero_iff.1 h).1
  refine ⟨a, b, fun i => ?_⟩
  simp only [Θ.eq_theta_add_mul_theta_sub_div hu hw, y]
  constructor <;> field_simp

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {A : Pl → E → ℝ → Prop}
  {κ : Type} [Fintype κ] {τ : κ → E → ℂ} {z w : E → Fin g → ℂ}

structure Good (A : Pl → E → ℝ → Prop) (τ : κ → E → ℂ) (z : E → Fin g → ℂ) : Prop where
  cont : ContinuousAt z 0
  ne : Θ.θ Θ.o (z 0) ≠ 0
  jet : ∀ i, Jet A τ fun Q => Θ.y i (z Q)
  ev : EventuallyAtPlaces A fun _ Q _ => Θ.θ Θ.o (z Q) ≠ 0

variable {Θ}
theorem Good.near (h : Θ.Good A τ z) : ∀ᶠ Q in 𝓝 0, Θ.θ Θ.o (z Q) ≠ 0 :=
  ((Θ.cont _).continuousAt.comp h.cont).eventually_ne h.ne

theorem Good.const {c : Fin g → ℂ} (h : Θ.θ Θ.o c ≠ 0) (k : ∀ i, Θ.y i c ∈ Qb) :
    Θ.Good A τ fun _ => c :=
  ⟨continuousAt_const, h, fun i => .const (k i), .of_forall fun _ _ _ _ _ _ => h⟩

theorem Good.add_sub (hτ : ∀ k, Lip A (τ k)) (h : Θ.Good A τ z) (k : Θ.Good A τ w)
    (a : Θ.θ Θ.o (z 0 + w 0) ≠ 0) (b : Θ.θ Θ.o (z 0 - w 0) ≠ 0) :
    Θ.Good A τ (fun Q => z Q + w Q) ∧ Θ.Good A τ fun Q => z Q - w Q := by
  have j : ∀ i j, Jet A τ fun Q => Θ.bb i j (z Q) (w Q) := fun i j =>
    Jet.sum _ fun x => (Jet.const (Θ.B_alg i j x)).mul hτ
      (((h.jet _).mul hτ (h.jet _)).mul hτ ((k.jet _).mul hτ (k.jet _)))
  have n0 : Θ.bb Θ.o Θ.o (z 0) (w 0) ≠ 0 := by
    rw [Θ.eq_theta_add_mul_theta_sub_div h.ne k.ne]
    exact div_ne_zero (mul_ne_zero a b) (mul_ne_zero (pow_ne_zero _ h.ne) (pow_ne_zero _ k.ne))
  have l := (j Θ.o Θ.o).lip hτ
  have e1 := (h.near.and (k.near.and (l.dif.continuousAt.eventually_ne n0))).mono
    fun Q q => Θ.addition_law_quotient_formula q.1 q.2.1 q.2.2
  have e2 := (Eventually.and h.ev (Eventually.and k.ev (l.ne n0))).mono
    fun π q Q r r0 r1 s => Θ.addition_law_quotient_formula (q.1 Q r r0 r1 s) (q.2.1 Q r r0 r1 s) (q.2.2 Q r r0 r1 s).1
  exact ⟨⟨h.cont.add k.cont, a, fun i => ((j i Θ.o).mul hτ ((j _ _).inv hτ n0)).congr
      (e1.mono fun _ q => (q.2.2 i).1) (e2.mono fun _ q Q r a b c => ((q Q r a b c).2.2 i).1),
      e2.mono fun _ q Q r a b c => (q Q r a b c).1⟩,
    ⟨h.cont.sub k.cont, b, fun i => ((j Θ.o i).mul hτ ((j _ _).inv hτ n0)).congr
      (e1.mono fun _ q => (q.2.2 i).2) (e2.mono fun _ q Q r a b c => ((q Q r a b c).2.2 i).2),
      e2.mono fun _ q Q r a b c => (q Q r a b c).2.1⟩⟩
end

def IsNearOrigin (π : Pl) (r : ℝ) (Q : Fin g → ℂ) : Prop :=
  Θ.θ Θ.o Q ≠ 0 ∧ ∀ i, AbsAtPlaceLe π r (Θ.y i Q - Θ.y i 0)

theorem isNearOrigin_zero (π) {r : ℝ} (h : 0 ≤ r) : Θ.IsNearOrigin π r 0 := ⟨Θ.ne0, fun _ => by simpa using AbsAtPlaceLe.zero h⟩

theorem lip {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {A : Pl → E → ℝ → Prop}
    (L : E →L[ℂ] Fin g → ℂ) (h : ∀ π Q r, A π Q r → Θ.IsNearOrigin π r (L Q)) (i) :
    Lip A fun Q => Θ.y i (L Q) :=
  ⟨by simpa using Θ.y0 i, (Θ.dif i (by simpa using Θ.ne0)).comp 0 L.differentiableAt,
    .of_forall fun π Q r _ _ q => by simpa using (h π Q r q).2 i⟩

theorem coord_add_approx_of_isNearOrigin : ∀ᶠ π in PlaceFilter, ∀ r, 0 ≤ r → r < 1 → ∀ Q Q', Θ.IsNearOrigin π r Q → Θ.IsNearOrigin π r Q' →
    Θ.θ Θ.o (Q + Q') ≠ 0 ∧ ∀ i, AbsAtPlaceLe π (r * r)
      (Θ.y i (Q + Q') - Θ.y i 0 - (Θ.y i Q - Θ.y i 0) - (Θ.y i Q' - Θ.y i 0)) := by
  let A : Pl → (Fin g → ℂ) × (Fin g → ℂ) → ℝ → Prop := fun π Q r => Θ.IsNearOrigin π r Q.1 ∧ Θ.IsNearOrigin π r Q.2
  let τ : ι ⊕ ι → (Fin g → ℂ) × (Fin g → ℂ) → ℂ :=
    Sum.elim (fun i Q => Θ.y i Q.1) fun i Q => Θ.y i Q.2
  have hτ : ∀ k, Lip A (τ k) := by
    rintro (i | i)
    exacts [Θ.lip (A := A) (.fst ℂ _ _) (fun _ _ _ q => q.1) i,
      Θ.lip (A := A) (.snd ℂ _ _) (fun _ _ _ q => q.2) i]
  have g1 : Θ.Good A τ Prod.fst := ⟨continuousAt_fst, Θ.ne0, fun i => Jet.var hτ (.inl i),
    .of_forall fun _ _ _ _ _ q => q.1.1⟩
  have g2 : Θ.Good A τ Prod.snd := ⟨continuousAt_snd, Θ.ne0, fun i => Jet.var hτ (.inr i),
    .of_forall fun _ _ _ _ _ q => q.2.1⟩
  have g3 := (g1.add_sub hτ g2 (by simpa using Θ.ne0) (by simpa using Θ.ne0)).1
  choose M hM using g3.jet
  filter_upwards [g3.ev, ev_all fun i => (hM i).ev] with π a b r r0 r1 Q Q' q q'
  refine ⟨a (Q, Q') r r0 r1 ⟨q, q'⟩, fun i => (((b (Q, Q') r r0 r1 ⟨q, q'⟩ i).sub
    (b (Q, 0) r r0 r1 ⟨q, Θ.isNearOrigin_zero π r0⟩ i)).sub
    (b (0, Q') r r0 r1 ⟨Θ.isNearOrigin_zero π r0, q'⟩ i)).congr ?_⟩
  simp only [τ, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Prod.fst_zero, Prod.snd_zero,
    add_zero, zero_add, sub_self, mul_zero, Finset.sum_const_zero]
  ring

theorem neighbourhood_nsmul : ∀ᶠ π in PlaceFilter, ∀ r, 0 ≤ r → r < 1 → ∀ Q, Θ.IsNearOrigin π r Q → ∀ m : ℕ,
    Θ.IsNearOrigin π r (m • Q) ∧ ∀ i, AbsAtPlaceLe π (r * r) (Θ.y i (m • Q) - Θ.y i 0 - m * (Θ.y i Q - Θ.y i 0)) := by
  filter_upwards [Θ.coord_add_approx_of_isNearOrigin] with π a r r0 r1 Q q m
  induction m with
  | zero => exact ⟨by simpa using Θ.isNearOrigin_zero π r0, fun i => by simpa using AbsAtPlaceLe.zero (mul_nonneg r0 r0)⟩
  | succ m ih =>
    obtain ⟨b, c⟩ := a r r0 r1 _ _ ih.1 q
    rw [succ_nsmul]
    refine ⟨⟨b, fun i => ((((c i).mono (by nlinarith)).add (ih.1.2 i)).add (q.2 i)).congr (by ring)⟩,
      fun i => ((c i).add (ih.2 i)).congr (by push_cast; ring)⟩

open MvPolynomial in
theorem neighbourhood_linear_relation {κ : Type} [Fintype κ] (L : κ → (Fin g → ℂ) →L[ℂ] Fin g → ℂ) (χ : κ → ℂ)
    (hχ : ∀ k, χ k ∈ Qb) (h0 : ∑ k, χ k • L k = 0) {S : Set (Fin g → ℂ)} (hS : Dense S)
    (ha : ∀ z ∈ S, ∀ i, Θ.y i z ∈ Qb ∧ ∀ k, Θ.y i (L k z) ∈ Qb)
    (dep : ∀ k i (t : Fin g → ι), ∃ Q : MvPolynomial (Option (Fin g)) ℂ, Q ≠ 0 ∧
      ∀ z, Θ.θ Θ.o z * Θ.θ Θ.o (L k z) ≠ 0 →
        eval (fun s => s.elim (Θ.y i (L k z)) fun j => Θ.y (t j) z) Q = 0) :
    ∀ᶠ π in PlaceFilter, ∀ Q r, 0 ≤ r → r < 1 → (Θ.IsNearOrigin π r Q ∧ ∀ k, Θ.IsNearOrigin π r (L k Q)) →
      ∀ i, AbsAtPlaceLe π (r * r) (∑ k, χ k * (Θ.y i (L k Q) - Θ.y i 0)) := by
  classical
  obtain ⟨t, ht⟩ := exists_indep_ratios Θ.an Θ.ne0 Θ.imm
  have anL : ∀ k i, AnalyticOnNhd ℂ (fun z => Θ.θ i (L k z)) Set.univ := fun k i z _ =>
    (Θ.an i _ trivial).comp ((L k).analyticAt z)
  have rel := fun k i => exists_relation_alg
    (x := fun s z => s.elim (Θ.y i (L k z)) fun j => Θ.y (t j) z)
    (f := fun s z => s.elim (Θ.θ Θ.o z * Θ.θ i (L k z)) fun j => Θ.θ (t j) z * Θ.θ Θ.o (L k z))
    (o := fun z => Θ.θ Θ.o z * Θ.θ Θ.o (L k z))
    (by rintro (_ | j); exacts [(Θ.an _).mul (anL _ _), (Θ.an _).mul (anL _ _)])
    ((Θ.an _).mul (anL _ _)) (by simpa using Θ.ne0)
    (by
      rintro (_ | j) z hz <;> obtain ⟨a, b⟩ := mul_ne_zero_iff.1 hz <;>
        simp only [y, Option.elim] <;> field_simp)
    ht hS (by rintro z hz (_ | j); exacts [(ha z hz i).2 k, (ha z hz _).1]) (dep k i t)
  choose Ψ U u1 u2 u3 u4 using rel
  have nr : ∀ M : (Fin g → ℂ) →L[ℂ] Fin g → ℂ, ∀ᶠ z in 𝓝 0, Θ.θ Θ.o (M z) ≠ 0 := fun M =>
    ((Θ.cont _).comp M.continuous).continuousAt.eventually_ne (by simpa using Θ.ne0)
  obtain ⟨O, o1, o2, o3⟩ := eventually_nhds_iff.1 (ht.and ((nr (.id ℂ _)).and ((eventually_all.2
    fun k => nr (L k)).and (eventually_all.2 fun k => nr (L k + L k)))))
  have d1 : Dense (⋂ x : κ × ι, U x.1 x.2) := dense_iInter_of_isOpen (fun _ => u1 _ _) fun _ => u2 _ _
  obtain ⟨c, ⟨c1, c2⟩, c3⟩ := hS.inter_open_nonempty _
    (o2.inter (isOpen_iInter_of_finite fun x : κ × ι => u1 x.1 x.2))
    (d1.inter_open_nonempty _ o2 ⟨0, o3⟩)
  obtain ⟨p1, p2, p3, p4⟩ := o1 c c1
  let A : Pl → (Fin g → ℂ) → ℝ → Prop := fun π Q r => Θ.IsNearOrigin π r Q ∧ ∀ k, Θ.IsNearOrigin π r (L k Q)
  have sh : ∀ M : (Fin g → ℂ) →L[ℂ] Fin g → ℂ, (∀ π Q r, A π Q r → Θ.IsNearOrigin π r (M Q)) →
      Θ.θ Θ.o (M c) ≠ 0 → (∀ i, Θ.y i (M c) ∈ Qb) →
      (∀ i, Lip A fun Q => Θ.y i (M (c + Q))) ∧ (∀ᶠ Q in 𝓝 0, Θ.θ Θ.o (M (c + Q)) ≠ 0) ∧
        EventuallyAtPlaces A fun _ Q _ => Θ.θ Θ.o (M (c + Q)) ≠ 0 := fun M m1 m2 m3 => by
    have hτ := Θ.lip M m1
    have g1 : Θ.Good A (fun i Q => Θ.y i (M Q)) M := ⟨M.continuous.continuousAt,
      by simpa using Θ.ne0, Jet.var hτ, .of_forall fun _ _ _ _ _ q => (m1 _ _ _ q).1⟩
    have g2 := ((Good.const m2 m3).add_sub hτ g1 (by simpa using m2) (by simpa using m2)).1
    simp only [map_add]
    exact ⟨fun i => (g2.jet i).lip hτ, g2.near, g2.ev⟩
  obtain ⟨s1, s2, s3⟩ := sh (.id ℂ _) (fun _ _ _ q => q.1) p2 fun i => (ha c c3 i).1
  have hτ : ∀ j, Lip A fun Q => Θ.y (t j) (c + Q) := fun j => s1 (t j)
  have jt : ∀ k i, Jet A (fun j Q => Θ.y (t j) (c + Q)) fun Q => Θ.y i (L k Q) := fun k => by
    obtain ⟨q1, q2, q3⟩ := sh (L k) (fun _ _ _ q => q.2 k) (p3 k) fun i => (ha c c3 i).2 k
    have g1 : Θ.Good A (fun j Q => Θ.y (t j) (c + Q)) fun Q => L k (c + Q) := by
      refine ⟨by fun_prop, by simpa using p3 k, fun i => ?_, q3⟩
      have hx : ∀ s : Option (Fin g), Lip A fun Q =>
          s.elim (Θ.y i (L k (c + Q))) fun j => Θ.y (t j) (c + Q) := by
        rintro (_ | j); exacts [q1 i, hτ j]
      refine ⟨_, JetM.solve hx ((JetM.poly hx (Ψ k i)).congr ?_ ?_) ?_⟩
      · exact (s2.and q2).mono fun Q q => (u3 k i _ (mul_ne_zero q.1 q.2)).symm
      · exact (Eventually.and s3 q3).mono fun _ q Q r a b d =>
          (u3 k i _ (mul_ne_zero (q.1 Q r a b d) (q.2 Q r a b d))).symm
      · simpa using u4 k i c (Set.mem_iInter.1 c2 (k, i))
    have g2 := (g1.add_sub hτ (Good.const (p3 k) fun i => (ha c c3 i).2 k) (by simpa using p4 k)
      (by simpa using Θ.ne0)).2
    simpa using g2.jet
  refine ev_all (A := A) fun i => ?_
  have := (Jet.sum Finset.univ fun k => (Jet.const (hχ k)).mul hτ (jt k i)).flat
    (by simp only [fderiv_comp_add_left, add_zero]; exact p1) (by
      have d := (Θ.dif i Θ.ne0).hasFDerivAt
      have := HasFDerivAt.fun_sum (u := Finset.univ) fun k _ =>
        (HasFDerivAt.comp 0 (f := L k) (by simpa using d) (L k).hasFDerivAt).const_mul (χ k)
      have e : ∑ k, χ k • (fderiv ℂ (Θ.y i) 0).comp (L k) = 0 := ContinuousLinearMap.ext fun v => by
        simpa using congrArg (fun M => fderiv ℂ (Θ.y i) 0 (M v)) h0
      exact e ▸ this)
  simpa only [map_zero, mul_sub, Finset.sum_sub_distrib] using this

end AddLaw

end MumfordTateTateForms
