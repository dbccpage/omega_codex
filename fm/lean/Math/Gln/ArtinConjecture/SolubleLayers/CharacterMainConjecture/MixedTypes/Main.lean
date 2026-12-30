import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.ExponentOne

noncomputable section
namespace ArtinSoluble.C.Mix
open Iwasawa System Expansion PowerSeries Lines Wt0
open PadicHodge (Qp)

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T U : Set (Place p)} {w : Place p}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Coef p W] {fr : Frame t K}
  {fr' : Frame t.bar K} {z : P.Roots p} {u u' : (GQ → ℤ) → ℂ_[p]} {T₀ T₀' : Set (Place p)} {χ₀ χ : Z.Twist K}

theorem Wt0.exists_frob (h : IsPt S χ) (hw : w ∉ S) (n : ¬ TrivOn (up χ) w.D) : ∃ g : K.toSubgroup, w.IsFrob K g ∧ χ g ≠ 1 :=
  (w.exists_isFrob K).elim fun φ hφ => ⟨⟨φ, hφ.mem⟩, hφ, fun e => n fun g hg => Units.ext (up_one.2
    ((Subgroup.mem_map_iff_mem K.toSubgroup.subtype_injective).1 (hφ.D_le (H := χ.toMonoidHom.ker.map K.toSubgroup.subtype)
      (K.isClosed.isClosedMap_subtype_val _ (isClosed_eq χ.continuous continuous_const))
      (fun x hx => ⟨⟨x, hx.2⟩, h.unr w hw _ hx.1, rfl⟩) ⟨_, e, rfl⟩ ⟨hg, g.2⟩)))⟩

theorem Wt0.not_trivOn (h : IsPt S χ) (hS : IsLevel K S) (nd : Nondeg (ev S W χ).toRingHom) (hw : w ∈ S) : ¬ TrivOn (up χ) w.D :=
  fun e => (nd.one w hw).elim fun g a => a.2.ne_zero (by simp [h.ev_of hS, e g a.1])

theorem Wt0.four_injective {G : Type} [CommGroup G] {x y e : G} (a : x ≠ e / x) (b : y ≠ e / y) (c : x ≠ y) (d : x ≠ e / y) :
    Function.Injective ![x, e / x, y, e / y] := by
  have : e / x ≠ y := fun h => d (by simp [← h])
  exact List.nodup_ofFn.1 (by simp [*])

theorem Wt0.along_zero [IsFiniteZpModule p (Cl K.toSubgroup T)] {F : fr.Form T W} {c l} : constantCoeff (along F (ev T W χ) c l) = val F χ c := by simp [along, val, Function.comp_def]

theorem den_regular (hS : IsLevel K S) {α β : Fin fr.n → K.toSubgroup} (a : ∀ i, ¬ IsOfFinOrder (toCl _ S (α i)))
    (b : ∀ i, ¬ IsOfFinOrder (toCl _ S (β i))) : fr.den W α β S ∈ nonZeroDivisors _ := by
  have := zpFinite hS
  have r := fun (g : Cl K.toSubgroup S) h (c : W) => (isPrimitive_aeval (g := g) h ((Polynomial.monic_X_sub_C c).map _).ne_zero).mem_nonZeroDivisors
  simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at r
  exact prod_mem fun i _ => mul_mem (by simpa only [map_one] using r _ (a i) 1) (r _ (b i) _)

theorem Wt0.lead_eq_of_eq_mul {n} {f g : (𝕌 p)⟦X⟧} {r r' x y q₀} (a : Lead n (PowerSeries.C r * f) x) (b : Lead n (PowerSeries.C r' * g) y) :
    (∃ q, constantCoeff q = q₀ ∧ f = q * g) → (r' ≠ 0 → x = r * q₀ / r' * y) ∧ (r' = 0 → y = 0) := by
  rintro ⟨q, rfl, rfl⟩
  refine ⟨fun n => ?_, fun z => by simpa [z] using b.coeff.symm⟩
  have a := a.mul (.zero (PowerSeries.C r'))
  rw [show PowerSeries.C r * (q * g) * PowerSeries.C r' = PowerSeries.C r' * g * (PowerSeries.C r * q) by ring] at a
  have := a.unique (b.mul (.zero _))
  simp only [map_mul, constantCoeff_C] at this
  field_simp; linear_combination this

set_option maxHeartbeats 600000 in
theorem Imports.C8_4 (I : Imports W fr z u T₀) (I' : Imports W fr' z u' T₀') {S₀} (w0 : Wide t K S₀) (k0 : T₀ ⊆ S₀) {a : ℤ_[p]ˣ}
    (cr : Cross t K S₀ U W a) (hU : IsLevel K U) (dU : ∀ w ∈ U \ pPlaces p, w.IsDeep K) : a = 1 := by
  by_contra a1
  replace a1 : a.1 ≠ 1 := fun e => a1 (Units.ext e)
  have E := I.setup w0 k0
  have h0 := w0.level
  obtain ⟨η, e, hη, he, vη, ve, ue, zη, zη'⟩ := exists_eta fr I.good I.le I.fixed I.mu fr'
  obtain ⟨χ₀, h₀, fin, br⟩ := exists_fin_branch h0 (pt_mono hη h0.pPlaces_subset)
  obtain ⟨α, β, T₁, loc, h1, k1, d1, nz⟩ := E.nonzero h₀ fin
  obtain ⟨U₃, _, m, w3, -, d3, mS, two⟩ := exists_two_dirs I.odd I'.good I'.le h0
  have w0' := wide_mono w3 ((h0.union I'.zeta.level.toIsPrimeSet).union w3.level.toIsPrimeSet) Set.subset_union_right
  have E' := I'.setup w0' (Set.subset_union_right.trans Set.subset_union_left)
  obtain ⟨U', b, wU', dU', cr'⟩ := E'.H.cross W I'.le w0'.level
  obtain ⟨S, kS, am, dS⟩ := E.H.exists_ample I.le (((w0'.level.union h1.toIsPrimeSet).union hU.toIsPrimeSet).union wU'.level.toIsPrimeSet)
  simp only [Set.union_subset_iff] at kS
  obtain ⟨⟨⟨⟨⟨k, k'⟩, k3⟩, kT⟩, kU⟩, kU'⟩ := kS
  replace dS : ∀ w ∈ S \ S₀, w.IsDeep K := fun w hw => by_contra fun n => n (dS w ⟨hw.1, by
    have np : w ∉ pPlaces p := fun h => hw.2 (h0.pPlaces_subset h)
    rintro (((((h | h) | h) | h) | h) | h) <;> apply n
    exacts [(hw.2 h).elim, I'.zeta.deep w ⟨h, np⟩, d3 w ⟨h, np⟩, d1 w ⟨h, hw.2⟩, dU w ⟨h, np⟩, dU' w ⟨h, np⟩]⟩)
  have hS := am.level
  have := zpFinite hS
  have wide := wide_mono w0 hS k
  have wide' := wide_mono w3 hS k3
  replace hη := pt_mono hη hS.pPlaces_subset
  replace he := pt_mono he hS.pPlaces_subset
  have minf : ∀ {g}, m (toCl _ U₃ g) = .ofAdd 1 → ¬ IsOfFinOrder (toCl _ S g) := fun e h => by
    simpa [e] using ((m.comp (Cl.map le_rfl k3)).toMonoidHom.isOfFinOrder h).eq_one'
  have inf : ∀ w ∈ S, ∃ g : K.toSubgroup, ↑g ∈ w.D ∧ ¬ IsOfFinOrder (toCl _ S g) := fun w hw => by
    by_cases c : w ∈ S₀
    · exact (mS w c).imp fun _ h => ⟨h.1, minf h.2⟩
    obtain ⟨g, _, a, -, l, _, l1, -⟩ := am.pair w hw (.inr (dS w ⟨hw, c⟩))
    exact ⟨g, a, fun h => l1 (l.toMonoidHom.isOfFinOrder h).eq_one'⟩
  obtain ⟨_, g, -, g1, -, -, g2⟩ := two _ (.inl rfl)
  replace g2 := minf g2
  obtain ⟨γ, hγ⟩ : ∃ γ, ¬ IsOfFinOrder (e γ) := (exists_imagQuad I.good I.le).elim fun Q _ => (exists_eps K Q.v_mem).imp fun γ h f => by
    obtain ⟨n, n0, k⟩ := f.exists_pow_eq_one
    rw [← map_pow, ← up_one, ue] at k
    exact h.2 n n0.ne' (padic_injective (Z.ofZp p) (by simpa using k))
  choose α' αD αi using fun i => inf _ (hS.pPlaces_subset (E'.place i))
  have loc' := fun i => And.intro (αD i) (αD i)
  obtain ⟨N, -, hF⟩ := I.zeta.ex α β loc
  obtain ⟨N', -, hF'⟩ := I'.zeta.ex α' α' loc'
  choose! F hF using hF
  choose! F' hF' using hF'
  have isZ := I.isZ w0 loc fun T h k => hF T h (k0.trans k)
  have isZ' := I'.isZ wide' loc' fun T h k => hF' T h (k'.trans k)
  obtain ⟨A, hA⟩ := exists_twist_padicPower K S a
  obtain ⟨A', hA'⟩ := exists_twist_padicPower K S b
  have f0 := Aff.id he
  have f0' := f0.dag he
  have f1 := f0.pow he hA
  have f2 := f0'.pow he hA'
  refine nz _ _ isZ S (am.chain h1 kT) (E.vanish hS k (pt_mono h₀ k) fin (isZ.form S hS k) (branch_mono br k) (fun i s =>
    ⟨fun _ n => ⟨0, by simpa using zη i s n⟩, fun n => (n ((fr.place_mem I.good I.le i).imp fun _ h => ⟨trivial, h.2⟩)).elim⟩) ?_)
  have a0 := a.ne_zero
  have b0 := b.ne_zero
  have dist : ∀ᶠ χ in general K S W, Function.Injective ![A χ, e / A χ, A' (e / χ), e / A' (e / χ)] := by
    filter_upwards [f1.distinct W hS (f1.dag he) he hγ (by simp [CharZero.eq_neg_self_iff]), f2.distinct W hS (f2.dag he) he hγ (by simp [CharZero.neg_eq_self_iff]),
      f1.distinct W hS f2 he hγ (by simp [b0.symm]), f1.distinct W hS (f2.dag he) he hγ fun x y => a1 (by linear_combination x + y)] with χ
    exact four_injective
  filter_upwards [dist, f0.good W hS one_ne_zero I.odd I.good I.le ue inf g1 g2 hη zη E.place,
    f0'.good W hS (by simp) I.odd I'.good I'.le ue inf g1 g2 hη zη' E'.place,
    f1.good W hS (by simp) I.odd I.good I.le ue inf g1 g2 hη (onZero_of hη zη a one_pos fun g => by rw [(hA η hη).2]) E.place,
    f2.good W hS (by simp) I.odd I'.good I'.le ue inf g1 g2 hη (onZero_of (pt_div he hη) zη' b one_pos fun g => by rw [(hA' _ (pt_div he hη)).2]) E'.place,
    Filter.eventually_all.2 fun i => (f0'.ne W hS (by simp) (αi i) 1).and (f0'.ne W hS (by simp) (αi i) (e (α' i)))] with χ dist G0 G0' G1 G2 den _ f
  obtain ⟨p0, r0, n0, z0, c0, s0⟩ := G0 f
  obtain ⟨p0', -, n0', z0', c0', s0'⟩ := G0' f
  obtain ⟨p1, r1, n1, -, c1, s1⟩ := G1 f
  obtain ⟨p2, r2, n2, -, c2, s2⟩ := G2 f
  refine ⟨c0, s0, by_contra fun ne => ?_⟩
  rw [Wt0.val_smul, mul_eq_zero, not_or] at ne
  have d0 : ev S W (e / χ) (fr'.den W α' α' S) ≠ 0 := by
    simp only [Frame.den, map_prod, Finset.prod_ne_zero_iff, map_mul, map_sub, map_one, AlgHom.commutes, Coef.zp, ← ue, p0'.ev_of hS, mul_ne_zero_iff, sub_ne_zero]
    exact fun i _ => ⟨mt up_one.1 (den i).1, mt up_inj.1 (den i).2⟩
  obtain ⟨T, n, Q, test, aux, H⟩ := exists_test_ne I.odd I.good I.le wide I'.good I'.le wide' ue p1 p2 p0 n1 n2 dist s1 s2 ⟨g, g1, g2, r1, r2, r0⟩
  have fe := fun T hT sub deep => functional_equation_along_twists (T := T) I.good I.le I.fixed I.zeta.unit I'.zeta.unit loc loc'
    (fun T h s => ⟨hF T h (k0.trans (k.trans s)), hF' T h (k'.trans s)⟩) hS hT sub deep p0 p0' (fun g => by rw [← ve, tdiv, ← Units.val_mul, mul_div_cancel])
    ((PointsOnArcs.fin_iff.1 f).imp fun n h => ⟨h.1, fun g => by
      have := h.2 g
      rw [tdiv, div_pow, div_eq_one] at this
      simpa [← vη, PadicComplex.coe_eq] using congrArg (fun x : (Qp p)ˣ => algebraMap _ ℂ_[p] x.1) this⟩)
    (fun w hw => ⟨not_trivOn p0 hS n0 hw.1, not_trivOn p0' hS n0' hw.1⟩) ne.1 d0 s0 s0'
  replace aux := fun w hw => exists_frob p0 (fun e => hw.2 (.inl e)) (aux w hw)
  obtain ⟨Δ, r, xi, e1⟩ := E.proportional cr kU dS wide loc (isZ.mono k) test p0 (hA χ p0) n0 z0 aux s0.toBK s1.toBK ne.1 ne.2
  obtain ⟨Δ', r', xi', e2⟩ := E'.proportional cr' kU' (fun w hw => dS w ⟨hw.1, fun e => hw.2 (.inl (.inl e))⟩) wide' loc' isZ' test p0' (hA' _ p0') n0' z0'
    (fun w hw => (aux w hw).imp fun g h => ⟨h.1, by
      rw [tdiv, show e g = 1 from up_one.1 (by rw [ue, show eps p g = 1 from (test.aux w hw).1.2 ⟨h.1.mem_D, g.2⟩]; simp)]; simpa using h.2⟩) s0'.toBK s2.toBK d0 fun z => ne.2 (by
      obtain ⟨_, -, h⟩ := fe S hS le_rfl (by simp)
      obtain ⟨q, -, h⟩ := h 1 (one_mem _)
      simpa only [map_mul, along_zero, z, mul_zero] using congrArg constantCoeff h)
  obtain ⟨q, -, fe⟩ := fe T test.level test.le fun w hw => by_contra fun n => n (test.aux w ⟨hw.1, fun e => e.elim hw.2 fun e => n (by
    obtain ⟨i, g, rfl⟩ := mem_primes.1 e; exact (test.new.deep i).deep.smul g.2)⟩).1
  obtain ⟨l, hl, l', hl', H⟩ := H Δ Δ' xi xi'
  obtain ⟨x1, y1⟩ := lead_eq_of_eq_mul (e1 l hl) (e2 _ (inv_mem hl)) (fe l hl)
  obtain ⟨x2, y2⟩ := lead_eq_of_eq_mul (e1 l' hl') (e2 _ (inv_mem hl')) (fe l' hl')
  by_cases z : r' = 0
  · exact H (by rw [y1 z, y2 z, mul_zero, mul_zero])
  · exact H (by rw [x1 z, x2 z, mul_right_comm])

theorem Imports.C9_3 (I : Imports W fr z u T₀) (I' : Imports W fr' z u' T₀') (wide : Wide t K S) (k : T₀ ⊆ S) (h : IsPt S χ₀) (fin : IsOfFinOrder χ₀)
    (ram : ∀ w ∈ S \ pPlaces p, ¬ w.IsDeep K → ¬ TrivOn (up χ₀) w.I) {F Δ : fr.Form S W} {d} (hF : fr.IsZeta z u d F) (xi : fr.IsXi Δ)
    (reg : d ∈ nonZeroDivisors _) : UnitEq χ₀ F (d • Δ) := by
  have E := I.setup wide k
  have hS := wide.level
  have := zpFinite hS
  obtain ⟨U, a, wU, dU, cr⟩ := E.H.cross W I.le hS
  obtain rfl := I.C8_4 I' wide k cr wU.level dU
  obtain ⟨Δ, hΔ, rfl⟩ : ∃ Δ' : ∀ T, fr.Form T W, AllXi Δ' ∧ Δ' S = Δ := by
    classical
    choose! Δ' hΔ using fun T => fr.exists_isXi (T := T) W I.odd I.good I.le
    refine ⟨Function.update Δ' S Δ, fun T a b => ?_, by simp⟩
    obtain rfl | n := eq_or_ne T S
    exacts [by simpa, by simpa [n] using hΔ T a b]
  obtain ⟨_, e, -, he, -, -, ue, -⟩ := exists_eta fr I.good I.le I.fixed I.mu fr'
  choose α αD α1 using fun i => exists_eps K (E.place i)
  have inf : ∀ i, ¬ IsOfFinOrder (toCl _ S (α i)) := fun i f => by
    obtain ⟨n, n0, k⟩ := f.exists_pow_eq_one
    have := pt_congr (pt_mono he hS.pPlaces_subset) (g := α i ^ n) (g' := 1) (by simpa)
    rw [map_one, ← up_one, ue] at this
    exact α1 i n n0.ne' (padic_injective (Z.ofZp p) (by simpa using this))
  obtain ⟨N, F', hF'⟩ := E.zeta α α fun i => ⟨αD i, αD i⟩
  obtain ⟨𝔽, _, tw, b, G⟩ := E.gen hS le_rfl h fin
  refine (G.transfer hF.form (isForm_smul (E.form hΔ hS le_rfl) d) hS le_rfl (E.C9_3 hΔ cr wU.level dU hF' h fin ram)
    (G.regular (mul_mem reg (pow_mem (den_regular hS inf inf) N))) isUnit_one fun χ c a n => ?_).imp fun μ h => ⟨h.1, h.2.1 trivial, h.2.2⟩
  rw [map_mul, mul_ne_zero_iff] at n
  obtain ⟨n, n'⟩ := n
  rw [Wt0.val_smul, Wt0.val_smul, hF'.val S hS le_rfl χ c a, map_one,
    hF.at_zero I.zeta.unit I.good I.uniform (E.H.zero ⟨.one hS, I.le, wide.et⟩) I.le I.fixed hS wide.et a.toIsPt a.fin n a.sen]
  exact ⟨_, ratio_aux n'⟩

end ArtinSoluble.C.Mix
