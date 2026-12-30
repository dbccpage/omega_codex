import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.WeierstrassPreparation.PowerSums
noncomputable section
namespace ArtinAllFields.EisensteinLadder.WeierstrassPreparation₂
open ArtinSoluble Iwasawa IsLocalRing AdicCompletionLimits Polynomial Fld.Lev
variable {p : ℕ} [Fact p.Prime] {O R R' : Type} [CommRing O] [IsCoef p O] [CommRing R] [CommRing R']
  {E : ImagQuad p} {F : Fld E} {n : ℕ} {S T : F.Lev} {𝔰 : Ideal (S.𝔸 O (n + 1))} {θ Ξ : S.BoundedMeasures 𝔰} {c : T.LevelClassGroup →ₜ* Multiplicative ℤ_[p]}
  {γ : 𝔾 p → ℤ_[p]} {j : ℕ} {f : 𝔾 p → ℤ} {x : Pt O (S.Tor (n + 1)) R} {U : OpenSubgroup T.LevelClassGroup}

lemma over_fin (h : S.Over 𝔰 x) (U : OpenSubgroup T.LevelClassGroup) : S.Over 𝔰 (x.fin U).fst := by
  rw [fin_fst]; exact ⟨by rw [Pt.map, ← Ideal.map_map]; exact complete_free h.1, fun a m => (h.2 a m).map (algebraMap R _)⟩

lemma over_germ (h : S.Over 𝔰 x) (H : Type) [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] : S.Over 𝔰 (x.germ H).fst := by
  rw [Pt.germ_fst]; exact ⟨(Ov.iwasawa (M := ⊥) H ⟨h.1, by simp⟩).1, fun a m => (h.2 a m).map (algebraMap R _)⟩

lemma tors_fin (h : CommGroup.torsion T.LevelClassGroup ≤ U.toSubgroup) : tors O _ ≤ RingHom.ker (x.fin U).snd := augIdeal_le.2 fun a m => by
  simp [Pt.pull_apply, Pt.fin, Pt.map_apply, Pt.germ_of, (QuotientGroup.eq_one_iff a).2 (h m), ← MonoidAlgebra.one_def]

lemma cl_out (a : T.LevelClassGroup) : T.toCl (T.out a) = a := Function.surjInv_eq _ a

lemma test_inv (h : TestBy T f U) (a b : T.LevelClassGroup) (e : (a : T.LevelClassGroup ⧸ U.toSubgroup) = b) : f (T.out a) = f (T.out b) := by
  simpa using (h.eq (T.out a) ((T.out a)⁻¹ * T.out b) (by rw [map_mul, map_inv, cl_out, cl_out]; exact QuotientGroup.eq.1 e)).symm

def fn (h : IsTestFn T f) : LocallyConstant T.LevelClassGroup ℤ := ⟨fun a => f (T.out a), h.elim fun U h => (IsLocallyConstant.iff_eventually_eq _).2 fun a =>
  (((IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk (N := U.toSubgroup))).eventually_eq a).mono fun b => test_inv h b a⟩

variable (hθ : Reduces θ) (le : S.DeepLE T)
include hθ le

lemma psum_weier (hc : T.IsAxis c) {y : Pt O (S.Tor (n + 1) × T.LevelClassGroup) R} {y' g} (o : S.Over 𝔰 y.fst) (e : y' = (y.map g : Pt O _ R')) (o' : S.Over 𝔰 y'.fst) :
    psum j (θ.weier c y') = g (psum j (θ.weier c y)) := by
  subst e; rw [w_map hθ le hc o g o', psum_map (w_is hθ le hc o).1]

lemma sum_eq (hc : T.IsAxis c) (hx : S.Over 𝔰 x) (h : TestBy T f U) :
    ((psum j (θ.weier c (x.fin U))).coeff.sum fun a m => f (T.out a.out) • m) = integral (psum j (θ.weier c (x.germ T.LevelClassGroup))) (fn ⟨U, h⟩) := by
  rw [psum_weier hθ le hc (y' := x.fin U) (g := (proj U).toRingHom) (over_germ hx T.LevelClassGroup) rfl (over_fin hx U),
    integral_eq (φ := fn ⟨U, h⟩) (test_inv h), Integral.lev_apply]
  exact (Finsupp.sum_of_support_subset _ (fun _ _ => by simp) _ fun _ _ => smul_zero _).trans (Finset.sum_congr rfl fun _ _ => zsmul_eq_mul _ _)

lemma mass_int (hc : AxisBy T γ c) (hx : S.Over 𝔰 x) (h : IsTestFn T f) : mass T γ j f θ x = integral (psum j (θ.weier c (x.germ T.LevelClassGroup))) (fn h) := by
  obtain ⟨c', U, a, b, e⟩ := Classical.epsilon_spec (p := fun r => ∃ c U, AxisBy T γ c ∧ TestBy T f U ∧
    r = (psum j (θ.weier c (x.fin U))).coeff.sum fun a m => f (T.out a.out) • m) ⟨_, c, _, hc, h.choose_spec, rfl⟩
  obtain rfl : c' = c := ContinuousMonoidHom.ext fun g => Multiplicative.toAdd.injective (by rw [← cl_out g, a.eq, hc.eq])
  exact e.trans (sum_eq hθ le hc.1 hx b)

lemma homog (hc : T.IsAxis c) (hx : S.Over 𝔰 x) (j) : of R (1, .ofAdd 1) ^ j * push R (.prod (.id _) c) (psum j (θ.weier c (x.germ T.LevelClassGroup))) =
    push R (.inl _ _) (psum j (θ.weier c (x.germ T.LevelClassGroup))) := by
  obtain ⟨z, a, b, u, o⟩ : ∃ z : Pt O ((S.Tor (n + 1) × T.LevelClassGroup) × Multiplicative ℤ_[p]) (Iwasawa R (T.LevelClassGroup × Multiplicative ℤ_[p])),
      z.along c = (x.germ T.LevelClassGroup).map (push R (.prod (.id _) c)).toRingHom ∧ z.fst = (x.germ T.LevelClassGroup).map (push R (.inl _ _)).toRingHom ∧
      uu z = of R (1, .ofAdd 1) ∧ S.Over 𝔰 z.fst.fst := by
    refine ⟨(x.germ _).pull (.prod (.comp (.fst _ _) (.fst _ _)) (.prodMap (.snd _ _) (.id _))), ?_⟩
    simp only [Pt.germ_push, Pt.along, Pt.fst, Pt.pull_pull]
    exact ⟨rfl, rfl, by simp [uu, Pt.pull_apply, Pt.germ_of], over_germ hx _⟩
  have := congrArg (psum j) (w_along hθ le hc o)
  rwa [psum_scale, psum_weier hθ le hc (over_germ hx _) a (by rwa [along_fst]), psum_weier hθ le hc (over_germ hx _) b o, u] at this

variable (hΞ : Reduces Ξ)
include hΞ

theorem agree_map (hc : T.IsAxis c) {d} (h : AgreeMod T θ Ξ x d) [IsNoetherianRing R'] {g : R →+* R'} {y : Pt O (S.Tor (n + 1) × T.LevelClassGroup) R'}
    (e : y.fst = x.map g) (oy : S.Over 𝔰 y.fst) (t : tors O _ ≤ RingHom.ker y.snd) :
    (θ.weier c y).map (Ideal.Quotient.mk (.span {g d})) = (Ξ.weier c y).map (Ideal.Quotient.mk _) := by
  obtain ⟨_, dist, H⟩ := main O n le hc
  have o := liesOver_eisensteinIdeal_iff_over_fst.2 oy
  obtain ⟨A, _, k, a, o', m, su, dvd⟩ := (H hΞ).root o
  have := isNoetherianRing_of_surjective _ _ _ su
  obtain ⟨z, ez, rfl⟩ := dist.point _ o'.complete m
  obtain ⟨b, hb⟩ : k (g d) ∣ (θ.weier c y).eval₂ k (uu z) := Ideal.mem_span_singleton.1 <| mem_of_forall_artinian_map_eq_zero o'.complete fun C _ _ _ q cq l => by
    have oq : Ov (ExtendedEisensteinIdeal O n S T) (MM T 𝔰) (y.map (q.comp k)) := ⟨by rw [Ideal.map_map] at cq; exact cq, fun a m => (o'.2 a m).map q⟩
    have eq : (z.map q).fst = y.map (q.comp k) := congrArg (Pt.map · q) ez
    have ass := h ((q.comp k).comp g) ((z.map q).along c) (l (Ideal.mem_span_singleton_self _))
      (by rw [along_fst, eq]; exact congrArg (Pt.map · (q.comp k)) e) (ov_fst_iff_over_along.1 (eq ▸ oq)) (augIdeal_le.2 fun a m => by
        have one : c a = 1 := (c.toMonoidHom.isOfFinOrder m).eq_one'
        have t : y (of O (1, a)) = 1 := by simpa [Pt.pull_apply, sub_eq_zero] using augIdeal_le.1 t a m
        simpa [Pt.along, Pt.pull_apply, Pt.map_apply, one, t, sub_eq_zero] using RingHom.congr_fun eq (of O (1, a)))
    have := ((((H hθ).associated_pull_eval_map o oq eq).symm.trans ass).trans ((H hΞ).associated_pull_eval_map o oq eq)).eq_zero_iff
    rw [show uu (z.map q) = q (uu z) from rfl, ← hom_eval₂, ← hom_eval₂, (dvd _).2 dvd_rfl] at this
    exact this.2 (map_zero q)
  obtain ⟨P, rfl⟩ := su b
  have a := (w_is hθ le hc oy).1
  have b := (w_is hΞ le hc oy).1
  refine eq_of_dvd (b.map _) (a.map _) (fun _ => by rw [a.natDegree_map, b.natDegree_map, w_deg hθ le hc hΞ oy]) ?_
  simpa using Polynomial.map_dvd (Ideal.Quotient.mk (.span {g d})) ((dvd (θ.weier c y - C (g d) * P)).1 (by simp [hb]))

theorem agree_coeff (hc : T.IsAxis c) {d} (h : AgreeMod T θ Ξ x d) [IsNoetherianRing R'] {g : R →+* R'} {y : Pt O (S.Tor (n + 1) × T.LevelClassGroup) R'}
    (e : y.fst = x.map g) (oy : S.Over 𝔰 y.fst) (t : tors O _ ≤ RingHom.ker y.snd) (i) : g d ∣ (θ.weier c y - Ξ.weier c y).coeff i := by
  rw [coeff_sub, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, ← coeff_map, agree_map hθ le hΞ hc h e oy t, coeff_map]

theorem agree_of [IsLocalRing R] [IsAddTorsionFree R] (hc : AxisBy T γ c) (hx : S.Over 𝔰 x)
    (h : ∀ j f, IsTestFn T f → mass T γ j f θ x = mass T γ j f Ξ x) : AgreeMod T θ Ξ x 0 := by
  have fin (U : OpenSubgroup T.LevelClassGroup) (t : CommGroup.torsion T.LevelClassGroup ≤ U.toSubgroup) : θ.weier c (x.fin U) = Ξ.weier c (x.fin U) := by
    have o := over_fin hx U
    have : IsAddTorsionFree (Iwasawa.Level R U) := ⟨fun n ne a b e => by ext g; exact nsmul_right_injective ne (congrArg (·.coeff g) e)⟩
    refine eq_of_psum (w_is hθ le hc.1 o).1 (w_is hΞ le hc.1 o).1 (w_deg hθ le hc.1 hΞ o) fun j => ?_
    ext a
    have ts : IsTestFn T (Subtype.val.extend (fun g : F.G => Integral.ind U a (T.toCl g)) 0) := ⟨U, t, fun g k m => by
      rw [← Subgroup.coe_mul, Subtype.val_injective.extend_apply, Subtype.val_injective.extend_apply, map_mul]
      exact Integral.inv_ind U a _ _ (QuotientGroup.mk_mul_of_mem _ m)⟩
    have e : fn ts = Integral.ind U a := LocallyConstant.ext fun g => by rw [fn, LocallyConstant.coe_mk, Subtype.val_injective.extend_apply, cl_out]
    have this {θ : S.BoundedMeasures 𝔰} (r : Reduces θ) := psum_weier r le hc.1 (j := j) (y' := x.fin U) (g := (proj U).toRingHom) (over_germ hx T.LevelClassGroup) rfl o
    have h := h j _ ts
    rw [mass_int hθ le hc hx ts, mass_int hΞ le hc hx ts, e, integral_ind, integral_ind] at h
    rw [this hθ, this hΞ]; exact h
  intro A _ _ _ g y _ e o t
  have up {B : Type} [CommRing B] {v : Pt O _ B} (o : Ov (S.eis O _) x.centre.primeCompl v) : S.Over 𝔰 v := ⟨o.1, fun a m => o.2 a (not_not.2 (hx.2 a m))⟩
  have eq : θ.weier c y = Ξ.weier c y := Polynomial.ext fun i => sub_eq_zero.1 <|
    eq_zero_of_fin (f := fun _ _ y => (θ.weier c y).coeff i - (Ξ.weier c y).coeff i) hx.1
      (fun _ _ _ _ y g a b => by simp only [w_map hθ le hc.1 (up a) g (up b), w_map hΞ le hc.1 (up a) g (up b), coeff_map, map_sub])
      (fun U t => by simp only [fin U t, sub_self]) e o.1 t
  obtain ⟨z, a, rfl⟩ : ∃ z : Pt O (_ × Multiplicative ℤ_[p]) A, z.along c = y ∧ z.fst = y :=
    ⟨y.pull (.fst _ _), (Pt.pull_pull ..).trans y.pull_id, (Pt.pull_pull ..).trans y.pull_id⟩
  rw [← a]
  exact (associated_weierstrass_eval hθ le hc.1 o).trans (eq ▸ (associated_weierstrass_eval hΞ le hc.1 o).symm)

end ArtinAllFields.EisensteinLadder.WeierstrassPreparation₂
