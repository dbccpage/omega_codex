import Gln.AnabelianGeometry.Foundations.LFunctions.Duality.CosetSums
import Gln.AnabelianGeometry.Foundations.LFunctions.RankOneTwists.CoverConductors
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR CosetSums LocalFrobenius BrauerInductionTensorProduct ComapCoprimePartFixed FieldOfCover IntegralDerivations FinitelyManyRamifiedPlaces CoverConductors FunctionFieldLFunctionRoots FunctionFieldLFunctionRoots₂
variable {l p : ℕ} [Fact l.Prime] {K ka' K' : Type} [Field K] [Field ka'] [Field K'] [Algebra ka' K'] {H N : Subgroup (GK K)} {s : ClosureValuationSubring K} {χ : GK K → PadicAlgClosure₃ l}
  {j : Cl K' ≃+* Cl K} {i : GK K' ≃ₜ* H} {r : ℕ} {b : B.HPlace ka' K' ≃ {o : PlaceOrbitQuotient H // o.out ≠ ⊤}} {pi : B.HPlace ka' K' → K'ˣ}
  {M : Finset (B.HPlace ka' K')} {ch : Ide ka' K' →* (PadicAlgClosure₃ l)ˣ}
theorem mn_eq_ite_of_hm [N.FiniteIndex] (h : IsMultiplicativeOn₄ H (o1 χ)) (h1 : ∀ g ∈ N, χ g = 1) {g : GK K} (hg : g ∈ H) :
    mn H N χ s g = if ∀ a ∈ H ⊓ InertiaGroupAt s, χ a = 1 then χ g else 0 := by
  have m := (isMultiplicativeOn_rankOne_iff.1 h).2
  split_ifs with e
  · exact inertiaMean_eq_of_invariant fun x hx => by rw [m _ hg _ hx.1, e x hx, mul_one]
  push Not at e
  obtain ⟨a, ha, e⟩ := e
  have u := cs_sh (A := H ⊓ InertiaGroupAt s) (B := N) (φ := fun x => χ (g * x)) (fun x hx c hc hc' => by
    rw [← mul_assoc, m _ (H.mul_mem hg hx.1) _ hc.1, h1 c hc', mul_one]) ha
  have v := (cs_map (A := H ⊓ InertiaGroupAt s) (B := N) (φ := fun x => χ (g * x)) (AddMonoidHom.mulLeft (χ a))).trans ((cs_cg fun x hx => by
    simp only [AddMonoidHom.coe_mulLeft, m _ hg _ hx.1, m _ hg _ (H.mul_mem ha.1 hx.1), m _ ha.1 _ hx.1]; ring).trans u)
  rw [inertiaMean_eq_cosetSum_div, ((mul_left_eq_self₀.1 v).resolve_left e :), zero_div]
variable (D : CoverFieldWithUniformizers l p H j i r b pi)
include D
theorem sa_eq_ite_dvd_mul_tS [N.FiniteIndex] (h : IsMultiplicativeOn₄ H (o1 χ)) (h1 : ∀ g ∈ N, χ g = 1) (hr : 1 ≤ r) (hM : ∀ x, x ∉ M ↔ ∀ a ∈ H ⊓ InertiaGroupAt (b x).1.out, χ a = 1)
    (hR : MatchesFrobeniusOffPlaces p b pi M ch χ) (n : ℕ) : sa p H N χ n = if r ∣ n then r * tS pi M (fun _ => 1) ch (n / r) else 0 := by
  have m := isMultiplicativeOn_rankOne_iff.1 h
  have pw : ∀ g ∈ H, ∀ k, χ (g ^ k) = χ g ^ k := fun g hg k => by
    induction k with
    | zero => simp [m.1]
    | succ k ih => rw [pow_succ, m.2 _ (H.pow_mem hg k) _ hg, ih, pow_succ]
  have fa : ∀ G : PlaceOrbitQuotient H → PadicAlgClosure₃ l, (∀ o : PlaceOrbitQuotient H, o.out = ⊤ → G o = 0) → ∑ᶠ o, G o = ∑ᶠ x, G (b x).1 := fun G h => by
    rw [finsum_comp_equiv b (f := fun y => G y.1), finsum_subtype_eq_finsum_cond]
    exact finsum_congr fun o => by by_cases e : o.out = ⊤ <;> simp [e, h]
  refine (fa _ fun o e => finsum_eq_if.trans (if_neg fun a => a.1 e)).trans ?_
  show ∑ᶠ (x) (_ : (b x).1.out ≠ ⊤ ∧ dg p H (b x).1.out ∣ n), dg p H (b x).1.out * mn H N χ (b x).1.out ((fr p H (b x).1.out)⁻¹ ^ (n / dg p H (b x).1.out)) = _
  simp only [D.dg, finsum_eq_if]
  split_ifs with e
  · obtain ⟨n, rfl⟩ := e
    rw [tS, mul_finsum, Nat.mul_div_cancel_left _ hr]
    refine finsum_congr fun x => ?_
    rw [mn_eq_ite_of_hm h h1 (H.pow_mem (H.inv_mem (fm D x)) _), ← hM, pw _ (H.inv_mem (fm D x)), Nat.mul_div_mul_left _ _ hr, finsum_eq_if]
    by_cases hx : x ∈ M
    · simp [hx]
    · simp [hx, (b x).2, Nat.mul_dvd_mul_iff_left hr, hR x hx, mul_assoc]
  · exact finsum_eq_zero_of_forall_eq_zero fun x => if_neg fun a => e (dvd_of_mul_right_dvd a.2)
theorem exists_prD_support_iff_and_rl (hR : Rec) (h : IsMultiplicativeOn₄ H (o1 χ)) (h1 : ∀ g ∈ N, χ g = 1) (ho : IsOpenGaloisSubgroup₂ N) {Z : ValuationSubringSet K} (hZ : Z.Finite) (hz : InertiaOff₂ Z ⊆ N) :
    ∃ f ch, PrD f ch ∧ (∀ x, x ∉ f.support ↔ ∀ a ∈ H ⊓ InertiaGroupAt (b x).1.out, χ a = 1) ∧ MatchesFrobeniusOffPlaces p b pi f.support ch χ := by
  have m := isMultiplicativeOn_rankOne_iff.1 h
  have ie := fun x => (D.ek H D.op _ (b x).2).2.2.2.1
  let e : GK K' →* PadicAlgClosure₃ l := ⟨⟨fun g => χ (i g⁻¹).1, by simp [m.1]⟩, fun x y => by
    simp only [mul_inv_rev, map_mul, Subgroup.coe_mul, m.2 _ (i _).2 _ (i _).2, mul_comm]⟩
  have e1 : ∀ g, e.toHomUnits g = 1 ↔ χ (i g).1 = 1 := fun g => by
    rw [← inv_eq_one, ← map_inv, Units.ext_iff]
    show χ (i g⁻¹⁻¹).1 = 1 ↔ _
    rw [inv_inv]
  obtain ⟨T, hT⟩ := CoverConductors.fs D hZ
  have X := hR l p ka' K' D.bs pi (T.filter fun x => ¬ ∀ a ∈ H ⊓ InertiaGroupAt (b x).1.out, χ a = 1) e.toHomUnits D.un
    (Subgroup.isOpen_mono (H₁ := N.comap (H.subtype.comp i.toMonoidHom)) (fun g hg => (e1 g).2 (h1 _ hg))
      (ho.preimage (f := fun g => (i g).1) (by fun_prop))) fun w hw hw' g hg => ?_
  · obtain ⟨f, ch, u, v, w⟩ := X
    refine ⟨f, ch, u, fun x => ⟨fun hx a ha => ?_, fun a hx => (Finset.mem_filter.1 (v hx)).2 a⟩, gal D w fun g => by simp [e]⟩
    have hi := (ie x a).1 ha.2
    obtain ⟨g, rfl⟩ : ∃ g, (i g).1 = a := ⟨i.symm ⟨a, ha.1⟩, by simp⟩
    have bl : below ((b x).1.out.comap j.toRingHom) = x.1 := D.comapEqPlace₂ x
    refine (e1 g).1 (w.2.1 ((b x).1.out.comap j.toRingHom) (fun z => x.2.2 (by rw [← bl, z]; rfl)) (fun y hy z => hx ?_) g
      ⟨fun x => by simpa [D.ji] using hi.1 _, fun x hx => by rw [vlt]; simpa [D.ji] using hi.2 _ hx⟩)
    rwa [he.1 (bl.symm.trans z)]
  have q : ∀ x, j.symm ((i g).1 x) = g (j.symm x) := fun x => by rw [j.symm_apply_eq, D.ji]; simp
  have hs : w.comap j.symm.toRingHom ≠ ⊤ := fun z => hw (eq_top_iff.2 fun x _ => by
    have : j x ∈ w.comap j.symm.toRingHom := z ▸ trivial
    simpa using this)
  have hi : InertAt (i g).1 (w.comap j.symm.toRingHom) := ⟨fun x => by simpa [q] using hg.1 _, fun x hx => by
    rw [vlt]; simpa [q] using hg.2 _ hx⟩
  have e2 := pl D hs
  generalize b.symm ⟨mk H _, out_ne hs⟩ = v at e2
  obtain ⟨a, ha, e3⟩ := (rel D hs).1 e2
  have hj := inert_conj a⁻¹ hi
  rw [← e3, act_inv] at hj
  rw [e1, ← character_conj_eq_of_isMultiplicativeOn h _ (i g).2 _ (H.inv_mem ha)]
  by_contra z
  refine hw' v (Finset.mem_filter.2 ⟨(hT v).2 (by_contra fun y => z (h1 _ (hz ⟨_, ⟨(b v).2, y⟩, hj⟩))),
    fun y => z (y _ ⟨(conj_mem_iff_of_mem_subgroup (H.inv_mem ha)).2 (i g).2, (ie v _).2 hj⟩)⟩) ?_
  rw [← e2]; ext x; simp [below, ph]
omit D
theorem frobeniusCount_three_implication_holds : FrobeniusCountImplication := by
  intro hb hA hK hR hE hD h0 l p _ ka K _ _ _ hB H N χ hN h h1
  have hH : IsOpenGaloisSubgroup₂ H := Subgroup.isOpen_mono hN N.isOpen
  have := fi (H := N.toSubgroup) N.isOpen
  obtain ⟨ka', K', _, _, _, j, i, r, b, a, hc, c, d, e⟩ := hD l p ka K hB H hH
  obtain ⟨a1, a2, _, _, a3⟩ := id a
  obtain ⟨g, K0, om, ψ, pi, hv⟩ := hA l ka' K' a3
  have D : CoverFieldWithUniformizers l p H j i r b pi := ⟨hH, fun H h => (hE l p ka K hB H h).2, a, base_holds ka' K' a3, hv.2.2.2, c, d,
    fun x => (e x).1, fun x => (e x).2.1, fun x => (e x).2.2, (hE l p ka K hB H hH).1⟩
  have hr : 1 ≤ r := Nat.pos_of_ne_zero fun z => by simpa [hc, z] using Finite.one_lt_card (α := ka')
  have := hB.2.2.1
  obtain ⟨Z, hZ, hz⟩ := ram (pk hB.2.2.2.2) N.toSubgroup N.isOpen (lk hD hB _ N.isOpen).1
  obtain ⟨f, ch, u, v, w⟩ := exists_prD_support_iff_and_rl D hR h h1 N.isOpen hZ hz
  have m := isMultiplicativeOn_rankOne_iff.1 h
  have iv : ∀ g ∈ H, χ g⁻¹ = (χ g)⁻¹ := fun g hg => eq_inv_of_mul_eq_one_left (by rw [← m.2 _ (inv_mem hg) _ hg, inv_mul_cancel, m.1])
  have s1 := sa_eq_ite_dvd_mul_tS D h h1 hr v w
  have s2 := sa_eq_ite_dvd_mul_tS (N := N.toSubgroup) (χ := fun g => χ g⁻¹) (ch := ch⁻¹) D
    (isMultiplicativeOn_rankOne_iff.2 ⟨by simp [m.1], fun g hg h hh => by rw [mul_inv_rev, m.2 _ (inv_mem hh) _ (inv_mem hg), mul_comm]⟩) (fun g hg => h1 _ (inv_mem hg)) hr
    (fun x => (v x).trans (forall₂_congr fun a ha => by rw [iv a ha.1, inv_eq_one])) fun x hx => by
      show _ = χ _
      rw [iv _ (inv_mem (fm D x)), ← w x hx]; simp
  obtain ⟨P, Q, b1, b2⟩ : ∃ P Q : Multiset (PadicAlgClosure₃ l), (∀ m, 1 ≤ m → tS pi f.support (fun _ => 1) ch m = psm Q m - psm P m ∧ tS pi f.support (fun _ => 1) ch⁻¹ m =
      psm (Q.map ((Nat.card ka' : PadicAlgClosure₃ l) / ·)) m - psm (P.map ((Nat.card ka' : PadicAlgClosure₃ l) / ·)) m) ∧ ∀ b ∈ P + Q, ‖b‖ = 1 := by
    by_cases f0 : f = 0
    · subst f0
      obtain ⟨P, Q, b1, b2, -⟩ := hb l p a1 a2 ka' K' g K0 om ψ pi hv ∅ ch ⟨u.1.2.1, u.1.2.2.1, fun x hx _ => u.1.2.2.2 x (Subgroup.subset_closure
        ⟨hx, fun w => BoundedPoleProjection.of_mem (sub_mem ((w.1.valuation_le_one_iff _).1 (hx w).le) (one_mem _))⟩)⟩
      exact ⟨P, Q, b1, b2⟩
    · obtain ⟨P, b1, b2, -⟩ := hK l p a1 a2 ka' K' g K0 om ψ pi hv f ch u f0
      exact ⟨P, 0, fun m hm => by simpa [psm, ps] using b1 m hm, by simpa using b2⟩
  obtain ⟨f1, -, f2⟩ := h0 l r hr
  have q0 : (p : PadicAlgClosure₃ l) ≠ 0 := Nat.cast_ne_zero.2 a1.ne_zero
  have k : ∀ A : Multiset (PadicAlgClosure₃ l), (∀ b ∈ A, ‖b‖ = 1) → ∃ B : Multiset (PadicAlgClosure₃ l), (∀ b ∈ B, ‖b‖ = 1) ∧ ∀ n, (psm B n = if r ∣ n then r * psm A (n / r) else 0) ∧
      psm (B.map ((p : PadicAlgClosure₃ l) / ·)) n = if r ∣ n then r * psm (A.map ((Nat.card ka' : PadicAlgClosure₃ l) / ·)) (n / r) else 0 := fun A hA => by
    have z : 0 ∉ A := fun h => by simpa using hA 0 h
    obtain ⟨B, c1, c2⟩ := f1 A z
    obtain ⟨-, c3, c4, c5⟩ := f2 A B z c1 c2
    refine ⟨B, fun b hb => ?_, fun n => ⟨c4 n, ?_⟩⟩
    · have := hA _ ((c3 b).1 hb)
      rwa [norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.ne_of_gt hr)] at this
    · rw [hc, Nat.cast_pow]
      exact (f2 _ _ (by simpa [q0] using z) (by simpa [q0] using c1) (c5 p)).2.2.1 n
  obtain ⟨P', p1, p2⟩ := k P fun b hb => b2 b (by simp [hb])
  obtain ⟨Q', q1, q2⟩ := k Q fun b hb => b2 b (by simp [hb])
  refine ⟨P', Q', fun b hb => (Multiset.mem_add.1 hb).elim (p1 b) (q1 b), fun n hn => ?_⟩
  rw [s1, s2, (p2 n).1, (p2 n).2, (q2 n).1, (q2 n).2]
  split_ifs with z
  · have := b1 _ (Nat.div_pos (Nat.le_of_dvd hn z) hr)
    rw [this.1, this.2, mul_sub, mul_sub]; exact ⟨rfl, rfl⟩
  · simp
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
