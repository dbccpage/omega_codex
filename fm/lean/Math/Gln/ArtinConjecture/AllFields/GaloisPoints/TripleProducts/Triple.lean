import Gln.ArtinConjecture.AllFields.GaloisPoints.TripleProducts.Heisenberg
import Gln.ArtinConjecture.AllFields.GaloisPoints.TripleProducts.Wronskian
import Gln.ArtinConjecture.AllFields.GaloisPoints.DiamondRationalFunction
import Gln.ArtinConjecture.AllFields.BaseChange.SelmerClasses.Links
noncomputable section
namespace ArtinAllFields.Gal.TripleProducts
open ArtinSoluble BaseChange₃
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S T : F.Lev} {y z : Point (Y n b T)}
  {v : F.Prime} {j : Fin n} {g h : F.G}

theorem x_one (z : Point (Y n b T)) (e : (upt n b T).x g = 1) : z.pt.x g = 1 := by simp [Point.pt, e]

theorem x_ramKer (m : ↑g ∈ ramKer F.G S.set) : (upt n b S).x g = 1 := by
  suffices ∀ K, IsNilPt b S ((upt n b S).map (Ideal.Quotient.mk K)) → ((upt n b S).x g).map (Ideal.Quotient.mk K) = 1 by
    ext i k <;> refine sub_eq_zero.1 ((Univ.good n b S).1.sep _ fun K h => Ideal.Quotient.eq.1 ?_)
    · simpa [Matrix.one_apply] using congr($(this K h).y i k)
    · exact congr($(this K h).e i)
  intro K h
  obtain ⟨o, -⟩ := Univ.galPExt h
  obtain ⟨x, hx, e⟩ := (ramKer_le_iff S.isLevel.stable (Subgroup.isClosed_of_isOpen _ o)).2
    (fun w hw x hx => ⟨⟨x, hx.2⟩, h.unr _ ⟨w, hw, hx.1⟩, rfl⟩) m
  obtain rfl : x = g := Subtype.ext e
  exact hx

variable (z j v g) in
def term : z.k := (z.pt.loc v g).e j / minor 0 j (z.pt.loc v g).y - if Wild v then 0 else
  (z.pt.loc v g).y j.succ j.castSucc / (z.pt.loc v g).y j.succ j.succ * z.pt.entry j.castSucc j.succ (frob v) /
    (z.pt.ratio j.castSucc j.succ (frob v) - 1)

theorem tripleAt_eq (a) : z.pt.tripleAt T j a = ∑ v : T.primes, term z v j (locRep T a v) := rfl

theorem term_wild (w : Wild v) : term z v j g = (z.pt.loc v g).e j / minor 0 j (z.pt.loc v g).y := by rw [term, if_pos w, sub_zero]

section
variable (h0 : I0 n b T ≤ z.ker)
include h0

theorem term_deep (d : Deep v) :
    term z v j g = (heis h0 j).e g - (heis h0 j).C g * (heis h0 j).B (frob v) / ((heis h0 j).ℓ (frob v) - 1) := by
  rw [term, if_neg d.not_wild, GPt.loc, z.isPt.k_tame v d.not_wild, one_unipotentConj, ratio_eq h0, entry_eq h0]; rfl

theorem term_one (d : Deep v) (e : z.pt.x g = 1) : term z v j g = 0 := by simp [term_deep h0 d, heis_one h0 j e]

theorem loc_mul (g h) : z.pt.loc v (g * h) = groupLaw₂ 0 (z.pt.loc v g) (z.pt.loc v h) := by
  rw [GPt.loc, z.isPt.mul, (z.isPt.uni v).uconj_gmul_distrib, ← (I0_le_iff.1 h0).2]; rfl

theorem minor_ne (g) : minor 0 j (z.pt.loc v g).y ≠ 0 := fun e => by
  have := congr(minor 0 j $(loc_mul h0 (v := v) g g⁻¹).y)
  rw [mul_inv_cancel, GPt.loc, z.isPt.one, (z.isPt.uni v).uconj_one] at this
  simp [minor_algebraMul_eq_mul_add_defect, e] at this

theorem not_collides (A : z.pt.Apart v) : ¬ ∀ g ∈ Dec v, z.pt.χ j.castSucc g = z.pt.χ j.succ g := fun e =>
  (Fin.castSucc_lt_succ (i := j)).ne (Finset.singleton_inj.1 (A _ _ rfl fun g m _ => by simpa [δ_eq_χ h0] using e g m))

theorem ℓ_frob (d : Deep v) (A : z.pt.Apart v) : (heis h0 j).ℓ (frob v) ≠ 1 := fun e =>
  not_collides h0 (j := j) A (collides_of_frob h0 d (eq_of_div_eq_one e))

theorem exists_apply_cl_eq_term (k : Wild v ∨ Deep v) (A : z.pt.Apart v) : ∃ χ ∈ UnitsAndCharacters.Ch v.H z.k, ∀ g ∈ Dec v, χ (cl v.D Set.univ g) = term z v j g := by
  have mul (g) (hg : g ∈ Dec v) (h) (hh : h ∈ Dec v) : term z v j (g * h) = term z v j g + term z v j h := by
    obtain w | d := k
    · have := minor_ne h0 (v := v) (j := j) g; have := minor_ne h0 (v := v) (j := j) h
      simp only [term_wild w, loc_mul h0, groupLaw₂, minor_algebraMul_eq_mul_add_defect, defect_tri 0 (z.isPt.tri v w g hg) (z.isPt.tri v w h hh), Pi.zero_apply,
        zero_mul, add_zero]
      field_simp; ring
    · simp only [term_deep h0 d, Heis.e_mul, Heis.C_mul]
      rw [(heis h0 j).B_comm (g := h) (Subtype.ext (Place.IsDeep.commute d ⟨hh, h.2⟩ ⟨frob_mem v, (frob v).2⟩)) (ℓ_frob h0 d A)]
      ring
  let f : v.D →* Multiplicative z.k := .mk' (fun g => .ofAdd (term z v j ⟨g, g.2.2⟩)) fun g h => mul ⟨g, g.2.2⟩ g.2.1 ⟨h, h.2.2⟩ h.2.1
  have ker (g : F.G) (hg : g ∈ Dec v) (e : cl v.D Set.univ g = 1) : term z v j g = 0 := by
    obtain w | d := k
    · simp [term_wild w, (z.isPt.tors v w g ⟨hg, e ▸ .one⟩).2]
    · exact term_one h0 d (x_one z (Tm.deep_one d hg e))
  let χ : v.H →* Multiplicative z.k := QuotientGroup.lift (clKer v.D Set.univ) f fun g m =>
    ker ⟨g, g.2.2⟩ g.2.1 ((cl_coe g).trans ((QuotientGroup.eq_one_iff g).2 m))
  exact ⟨_, UnitsAndCharacters.toAdd_hom_mem_Ch χ, fun g hg => by rw [cl_of_mem (show g.1 ∈ v.D from ⟨hg, g.2⟩)]; rfl⟩

theorem tripleAt_pair (ok : Ok n b T) (A : ∀ v ∈ T.primes, z.pt.Apart v) (lev : ∀ g : F.G, ↑g ∈ ramKer F.G S.set → z.pt.x g = 1)
    (unr : ∀ g ∈ inertiaOff F.G S.set, z.pt.x g = 1) {u u' q q' η} (mu : u ∈ commutator F.G) (mu' : u' ∈ commutator F.G)
    (P : IsPair S (u * u' * u⁻¹ * u'⁻¹) q q' η) (m : q.w ∈ T) (m' : q'.w ∈ T) {a} (ha : a ∈ T.U) (e : T.kummerClass a = bar η) :
    z.pt.tripleAt T j a = -(heis h0 j).e (u * u' * u⁻¹ * u'⁻¹) := by
  have : CharP z.k p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by simpa using h0 p_mem_I0)
  choose χ c hχ using fun v : T.primes => exists_apply_cl_eq_term h0 (j := j) (ok.deep _ (T.mem_primes.1 v.2)) (A v v.2)
  have t (v : T.primes) : term z v j (locRep T a v) = χ v (T.proj v a) := by rw [← hχ v _ (Mx.locRep_mem a v), Mx.cl_locRep]
  rw [tripleAt_eq, Fintype.sum_congr _ _ t, sum_pair (UnitsAndCharacters.surj_of_full ok.full) P m m' ha e χ c (heis h0 j).θ]
  · let φ : F.G := ⟨_, P.fst.deep.isFrob.mem⟩
    obtain ⟨a, b, c, d⟩ := heis_one h0 j (lev ((φ * (u * u' * u⁻¹ * u'⁻¹))⁻¹ * ⟨_, P.snd.deep.isFrob.mem⟩) P.frob)
    have := Heis.θ_mul _ (φ * (u * u' * u⁻¹ * u'⁻¹)) a b c
    rw [d, mul_inv_cancel_left, Heis.θ_comm _ _ mu mu'] at this
    rw [this]; ring
  intro v o new
  obtain ⟨s, hs, lc⟩ : ∃ s : F.G, s.1 • o.w = v.1.place ∧ ∀ g, o.lc g = cl v.1.D Set.univ (s * g * s⁻¹ : F.G) :=
    ⟨⟨_, F.mover_mem o.w⟩, by rw [F.mover_smul, o.eq], fun _ => rfl⟩
  have nv : v.1.place ∉ S := by rwa [← hs, S.smul_mem_iff s.2]
  have d : Deep v.1 := (ok.deep _ (T.mem_primes.1 v.2)).resolve_left fun w => nv (S.isLevel.pPlaces_subset w)
  refine ⟨fun g hg => ?_, fun φ hφ => ?_⟩
  · have i : (s * g * s⁻¹).1 ∈ v.1.place.I := by rw [← hs, Place.mem_I_smul]; simpa [mul_assoc] using hg
    rw [Function.comp_apply, lc, hχ v _ (Place.I_le_D _ i), term_one h0 d (unr _ ⟨_, nv, i⟩)]
  have f : v.1.place.IsFrob F.G (s * φ * s⁻¹ : F.G) := hs ▸ hφ.smul s.2
  have n := ℓ_frob h0 (j := j) d (A v v.2)
  obtain ⟨a, b, -⟩ := heis_one h0 j (unr ((s * φ * s⁻¹)⁻¹ * frob v.1) ⟨_, nv, (f.isFrob_iff.1 (isFrob_frob v.1)).1⟩)
  rw [lc, hχ v _ f.mem_D, term_deep h0 d]
  rw [← mul_inv_cancel_left (s * φ * s⁻¹) (frob v.1), map_mul, a, mul_one] at n ⊢
  rw [Heis.B_mul, b, mul_zero, add_zero]
  exact Heis.θ_conj _ s (by rwa [Heis.ℓ_conj] at n)
end

variable (y z) in
def Spec (t : y.k) (t' : z.k) : Prop := ∃ r s, y.f s ≠ 0 ∧ z.f s ≠ 0 ∧ t = y.f r / y.f s ∧ t' = z.f r / z.f s

namespace Spec
variable {s t : y.k} {s' t' : z.k}
theorem of (r) : Spec y z (y.f r) (z.f r) := ⟨r, 1, by simp⟩
theorem zero : Spec y z 0 0 := ⟨0, 1, by simp⟩
theorem one : Spec y z 1 1 := ⟨1, 1, by simp⟩
theorem add : Spec y z s s' → Spec y z t t' → Spec y z (s + t) (s' + t') := by
  rintro ⟨a, c, _, _, rfl, rfl⟩ ⟨e, f, _, _, rfl, rfl⟩; exact ⟨a * f + c * e, c * f, by simp [div_add_div, *]⟩
theorem sub : Spec y z s s' → Spec y z t t' → Spec y z (s - t) (s' - t') := by
  rintro ⟨a, c, _, _, rfl, rfl⟩ ⟨e, f, _, _, rfl, rfl⟩; exact ⟨a * f - c * e, c * f, by simp [div_sub_div, *]⟩
theorem mul : Spec y z s s' → Spec y z t t' → Spec y z (s * t) (s' * t') := by
  rintro ⟨a, c, _, _, rfl, rfl⟩ ⟨e, f, _, _, rfl, rfl⟩; exact ⟨a * e, c * f, by simp [div_mul_div_comm, *]⟩
theorem div (le : y.ker ≤ z.ker) (n : t' ≠ 0) : Spec y z s s' → Spec y z t t' → Spec y z (s / t) (s' / t') := by
  rintro h ⟨e, f, _, _, rfl, rfl⟩
  have n := (div_ne_zero_iff.1 n).1
  rw [div_eq_mul_inv s, div_eq_mul_inv s']
  exact h.mul ⟨f, e, fun x => n (le x), n, inv_div _ _, inv_div _ _⟩
theorem corner (le : y.ker ≤ z.ker) (x : El n (Y n b T)) (n : minor 0 j (x.map z.f).y ≠ 0) :
    Spec y z ((x.map y.f).e j / minor 0 j (x.map y.f).y) ((x.map z.f).e j / minor 0 j (x.map z.f).y) :=
  div le n (of (x.e j)) (by simpa [map_minor] using of (y := y) (z := z) (minor 0 j x.y))
end Spec

theorem regular (hy : I0 n b T ≤ y.ker) (le : y.ker ≤ z.ker) (hT : T.IsDeep) {a} (A : ∀ v : T.primes, T.proj v a = 1 ∨ z.pt.Apart v)
    (ne : (heis (hy.trans le) j).e h ≠ 0) : ∃ r s, z.f s ≠ 0 ∧ y.f s * y.pt.tripleAt T j a = y.f r * (heis hy j).e h := by
  have hz := hy.trans le
  have e (g) : Spec y z ((heis hy j).e g) ((heis hz j).e g) :=
    .corner le ((upt n b T).x g) (by rw [minor_zero]; exact Finset.prod_ne_zero_iff.2 fun i _ => diag_ne hz g i)
  have q (g i l) := Spec.div le (diag_ne hz g j.succ) (.of (((upt n b T).x g).y i l)) (.of (((upt n b T).x g).y j.succ j.succ))
  obtain ⟨t, ht⟩ : ∃ t, Spec y z (y.pt.tripleAt T j a) t := by
    rw [tripleAt_eq]
    refine Finset.sum_induction _ (fun s => ∃ t, Spec y z s t) (fun _ _ ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.add b⟩) ⟨_, .zero⟩ fun v _ => ?_
    obtain w | d := hT _ (T.mem_primes.1 v.2)
    · rw [term_wild w, Point.pt, GPt.loc_map]
      exact ⟨_, .corner le _ (by rw [← GPt.loc_map]; exact minor_ne hz _)⟩
    obtain o | A := A v
    · rw [term_one hy d (x_one y (Tm.deep_one d (Mx.locRep_mem a v) ((Mx.cl_locRep a v).trans o)))]; exact ⟨_, .zero⟩
    · rw [term_deep hy d]
      exact ⟨_, (e _).sub (.div le (sub_ne_zero.2 (ℓ_frob hz (j := j) d A))
        ((q _ j.succ j.castSucc).mul (q _ j.castSucc j.succ)) ((q _ j.castSucc j.castSucc).sub .one))⟩
  have ny : (heis hy j).e h ≠ 0 := by
    obtain ⟨r, s, a, -, c, d⟩ := e h
    rw [c]; exact div_ne_zero (fun x => (div_ne_zero_iff.1 (d ▸ ne)).1 (le x)) a
  obtain ⟨r, s, a, c, d, -⟩ := Spec.div le ne ht (e h)
  exact ⟨r, s, c, (mul_comm _ _).trans ((div_eq_div_iff ny a).1 d)⟩

theorem mem_specialFibrePrime_iff_lift (h0 : I0 n b T ≤ z.ker) {x} : x ∈ z.specialFibrePrime ↔ Ideal.Quotient.lift _ z.f h0 x = 0 := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact Ideal.mem_quotient_iff_mem h0

theorem link (seed : y.IsSeed) (j : Fin n) : T.IsLink (y.characterRatioPrimes j.castSucc j.succ) := (GenericPointOpenness.seed_iff.1 ⟨seed.seed, seed.chain⟩ _ _).1 rfl

theorem dvdOn (ok : Ok n b T) (seed : y.IsSeed) (le : y.ker ≤ z.ker) {a a'} (ha : a ∈ T.U) (ha' : a' ∈ T.U)
    (A : ∀ v : T.primes, T.proj v a = 1 ∨ z.pt.Apart v) (ne : (z.pt.x h).e j / minor 0 j (z.pt.x h).y ≠ 0)
    (e : y.pt.tripleAt T j a' = -(heis seed.le j).e h) {W c : T.Λ} (hc : c ∉ z.characterRatioPrimes j.castSucc j.succ)
    (hW : W - c * T.zetaDifferential (T.kummerClass a') ^ 2 ∈ y.characterRatioPrimes j.castSucc j.succ) :
    z.DvdOn y (Y0.ratio b T j.castSucc j.succ W) (Y0.ratio b T j.castSucc j.succ (T.zetaDifferential (T.kummerClass a)) ^ 2) := by
  have hz := seed.le.trans le
  obtain ⟨r, s, s0, k⟩ := regular seed.le le ok.deep A ne
  obtain ⟨u, u0, hu⟩ := tripleAt_eq_dzeta seed.le ok j (isSimple_of_isLink (link seed j))
  refine ⟨Ideal.Quotient.mk _ s ^ 2 * Y0.ratio b T j.castSucc j.succ c, ?_, Ideal.Quotient.mk _ r ^ 2, (mem_specialFibrePrime_iff_lift seed.le).2 ?_⟩
  · rw [mem_specialFibrePrime_iff_lift hz, RingHom.map_mul, RingHom.map_pow]
    exact mul_ne_zero (pow_ne_zero _ s0) fun x => hc ((mem_specialFibrePrime_iff_lift hz).2 x)
  have w := (mem_specialFibrePrime_iff_lift seed.le).1 (Ideal.mem_comap.1 hW)
  rw [hu a ha] at k
  rw [hu a' ha'] at e
  simp only [RingHom.map_sub, RingHom.map_mul, RingHom.map_pow] at w ⊢
  have key {s r D d ε W c : y.k} (k : s * (u * D) = r * ε) (e : u * d = -ε) (w : W - c * d ^ 2 = 0) : s ^ 2 * c * D ^ 2 - W * r ^ 2 = 0 := by
    have : s * D = -(r * d) := mul_left_cancel₀ u0 (by linear_combination k + r * e)
    linear_combination c * (s * D - r * d) * this - r ^ 2 * w
  exact key k e w

theorem play_pair (z : Point (Y n b S)) (m : h ∈ comm₂ S) : ∀ᶠ T in z.play, ∃ q q' η, IsPair S h q q' η ∧ q.w ∈ T ∧ q'.w ∈ T := by
  intro 𝒬 fr
  obtain ⟨q, q', η, P, -, s, s'⟩ := exists_fresh_pair m fr isOpen_univ ⟨1, map_one _, trivial⟩
  refine ⟨(S.add q.w).add q'.w, fun _ x => .inl (.inl x), ?_, fun U l _ => ⟨q, q', η, P, l (.inl (S.mem_add_self _)), l (Fld.Lev.mem_add_self _ _)⟩⟩
  rintro w ((x | x) | x) n
  exacts [(n x).elim, s x, s' x]

end ArtinAllFields.Gal.TripleProducts
