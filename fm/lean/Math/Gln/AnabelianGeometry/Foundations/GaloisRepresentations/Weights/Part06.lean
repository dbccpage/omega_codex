import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Weights.LocalFactorRoots
noncomputable section
open Classical Polynomial
namespace PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues ProductFormulaPart04 CongruenceComparison MultisetOfRthRoots LocalFactorRoots
variable {l p d r : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {σ : Gal K l d}
theorem rc_top_of_unr_outside [Finite ka] {S : Finset (P ka K)} (h : ∀ V ∉ S, σ.Unr V) : IsEllAdicRepUnramifiedOff ⊤ (B2.sS S) fun g => (σ.ρ g).val :=
  ⟨hm σ, σ.cont.continuousOn, σ.fin.imp fun _ e => ⟨e.1, fun g _ => e.2 g⟩, fun g _ ⟨s, a, b⟩ => by
    obtain ⟨x, hx⟩ := FinitelyManyRamifiedPlaces.exists_place_eq_below (ka := ka) a.1
    exact congrArg Units.val (h x (fun k => a.2 ⟨x, k, hx⟩) s hx.symm g b)⟩
theorem iv_and_eq_charpoly_roots_of_rt (hB : IsFunctionFieldCharPrimeToEll l p ka K) {x : P ka K} {a} (h : σ.HasFrobeniusRootsAt x a) : σ.HasInertiaInvariantRoots x a ∧ a = (σ.ρ (FunctionFieldLFunctionRoots.frX x)⁻¹).val.charpoly.roots := by
  obtain ⟨s, h1, h2⟩ := fx hB x
  exact ⟨⟨s, _, h1, h2, d, 1, _, fun _ _ e => by simpa using e, fun v => ⟨fun _ g hg => by simp [h.1 s h1 g hg], fun _ => ⟨v, by simp⟩⟩,
    by rw [mul_one, one_mul], (h.2 s h1 _ h2).symm⟩, (h.2 s h1 _ h2).symm⟩
theorem map_psm {R R' : Type} [Field R] [Field R'] (φ : R →+* R') (A : Multiset R) (n : ℕ) : φ (psm A n) = psm (A.map φ) n := by
  simp [psm, map_multiset_sum]
theorem multiset_add_add_eq_of_add_eq {a b c e f g x y : Multiset ℂ} (u : a + e + c = f + b + g) (w : e + x = f + y) : a + c + y = b + g + x := by
  ext z
  have := congrArg (Multiset.count z) u
  have := congrArg (Multiset.count z) w
  simp only [Multiset.count_add] at *
  omega
theorem completeLFunctionSymmetry_of_traceFormula : ProductFormulaTraceTheory.LFunctionRationality → ProductFormulaTraceTheory.LFunctionDuality → ProductFormulaTraceTheory.E1 → K0 → LocalEigenvaluesNormLeOne → CompleteLFunctionSymmetry := by
  intro hT hU _ h0 hY ka K _ _ _ _ l _ sq d hK hl hq σ S A io hP Y hI
  have := Fintype.ofFinite ka
  obtain ⟨p, _, r, hp, hr⟩ := FiniteField.card' ka
  replace hr := Nat.card_eq_fintype_card.trans hr
  generalize (r : ℕ) = r at hr
  have hB : IsFunctionFieldCharPrimeToEll l p ka K := ⟨hp, fun e => hl (e ▸ CharP.cast_eq_zero ka p), ‹_›, ‹_›, hK⟩
  have r0 := r1 hB hr
  obtain ⟨τ, hτ⟩ := (h0 ka K l sq d hK hl hq σ).1
  have hP' : IsPureOffSet τ S A.inv io := ⟨hP.1, fun V hV => ⟨⟨fun s hs g hg => Units.ext (by simp [hτ, (hP.2 V hV).1.1 s hs g hg]), fun s hs g hg => by
    rw [hτ, Matrix.charpoly_transpose, map_inv, Matrix.coe_units_inv, TopologicallyUnipotent.roots_inv _ (Units.isUnit _), (hP.2 V hV).1.2 s hs g hg]; rfl⟩, fun a ha => by
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 ha
    simp [(hP.2 V hV).2 c hc]⟩⟩
  have y1 := hY ka K l sq d hK hl hq σ S A io hP
  have y2 := hY ka K l sq d hK hl hq τ S _ io hP'
  choose Yv hI' using fun V => (y2 V).1.exists
  have z1 : ∀ x, 0 ∉ Y x := fun x k => ((y1 x).2 _ (hI x) 0 k).1 rfl
  have z2 : ∀ x, ∀ a ∈ Yv x, a ≠ 0 := fun x a k => ((y2 x).2 _ (hI' x) a k).1
  have e1 : ∀ x ∉ S, Y x = A x := fun x k => (y1 x).1.unique (hI x) (iv_and_eq_charpoly_roots_of_rt hB (hP.2 x k).1).1
  have fZ : (B2.sS S).Finite := S.finite_toSet.image _
  obtain ⟨x₀, hx₀⟩ := hP.1
  have nZ : ∃ V ∈ B2.sS S, V ≠ ⊤ := ⟨_, mS.2 hx₀, x₀.2.2⟩
  have R1 := rc_top_of_unr_outside fun V k => (hP.2 V k).1.1
  obtain ⟨B, B', b1, b2, b3⟩ := core (A := Y) hT hB hr fZ nZ R1 fun x k => (e1 x (mt mS.2 k)).trans (iv_and_eq_charpoly_roots_of_rt hB (hP.2 x (mt mS.2 k)).1).2
  obtain ⟨E, E', c1, c2, c3⟩ := core (A := A.inv) hT hB hr fZ nZ (rc_top_of_unr_outside fun V k => (hP'.2 V k).1.1) fun x k => (iv_and_eq_charpoly_roots_of_rt hB (hP'.2 x (mt mS.2 k)).1).2
  have ed : (fun g => (τ.ρ g).val) = du fun g => (σ.ρ g).val := funext hτ
  have : Nonempty (P ka K) := ⟨x₀⟩
  choose! pl hpl using fun s (hs : s ≠ ⊤) => FinitelyManyRamifiedPlaces.exists_place_eq_below (ka := ka) (K := K) hs
  have u := hU l p ka K hB ⊤ _ _ _ _ _ _ _ (fun s => Y (pl s)) (fun s => Yv (pl s)) isOpen_univ fZ R1 b2 (ed ▸ c2) fun s hs =>
    ⟨isY hB hr σ (hI _) (hpl s hs).symm, ed ▸ isY hB hr τ (hI' _) (hpl s hs).symm⟩
  obtain ⟨b, hb⟩ := KroneckerEigenvalues.p0 l p ka K hB r hr
  have hd := fun x => And.intro (hb x).1 ((hb x).2 _ (hb x).1).2.1
  have pb : ∀ x, pl (b x).1.out = x := fun x => Subtype.ext ((hpl _ (b x).2).trans (hb x).1)
  have p0 : (p : ProductFormulaTraceTheory.PadicAlgClosure₃ l) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have q0 := pow_ne_zero r p0
  let Y' : Sat ka K (ProductFormulaTraceTheory.PadicAlgClosure₃ l) := fun x => (Yv x).map (((p : ProductFormulaTraceTheory.PadicAlgClosure₃ l) ^ r) ^ x.deg / ·)
  have z3 : ∀ x, 0 ∉ Y' x := fun x k => PowerSums₂.dv0 _ (z2 x) (pow_ne_zero _ q0) 0 k rfl
  have z4 : ∀ {M : Multiset (ProductFormulaTraceTheory.PadicAlgClosure₃ l)}, 0 ∉ M → 0 ∉ M.map ((p : ProductFormulaTraceTheory.PadicAlgClosure₃ l) ^ r / ·) := fun h k => PowerSums₂.dv0 _ (MultisetOfRthRoots.nz h) q0 0 k rfl
  rw [RootsAtPlace.local_factor_eq_expand b hd S (fun s => Y (pl s)) Y (fun x k => ⟨mS.2 k, by rw [pb]⟩) fun x k k' => (k (mS.1 k')).elim,
    RootsAtPlace.local_factor_eq_expand b hd S _ Y' (fun x k => ⟨mS.2 k, by rw [pb, (hd x).2, pow_mul]⟩) fun x k k' => (k (mS.1 k')).elim,
    ← rootMultiset_map_div r0 c1 p0, ← rootMultiset_map_div r0 c3.1 p0, reciprocalPoly_rootMultiset_eq_expand r0 b1, reciprocalPoly_rootMultiset_eq_expand r0 b3.1, reciprocalPoly_rootMultiset_eq_expand r0 (z4 c1), reciprocalPoly_rootMultiset_eq_expand r0 (z4 c3.1), ← map_mul, ← map_mul, ← map_mul, ← map_mul,
    ppD hB S z1, ppD hB S z3, ← reciprocalPoly_add, ← reciprocalPoly_add, ← reciprocalPoly_add, ← reciprocalPoly_add] at u
  replace u := expand_injective r0 u
  have n1 : 0 ∉ B + E'.map ((p : ProductFormulaTraceTheory.PadicAlgClosure₃ l) ^ r / ·) + DD S Y' := by simp only [Multiset.mem_add, b3.1, z4 c1, nzD hB z3, or_self, not_false_iff]
  have n2 : 0 ∉ E.map ((p : ProductFormulaTraceTheory.PadicAlgClosure₃ l) ^ r / ·) + B' + DD S Y := by simp only [Multiset.mem_add, b1, z4 c3.1, nzD hB z1, or_self, not_false_iff]
  replace u := congrArg (Multiset.map io) (le_antisymm (le_of_reciprocalPoly_dvd n1 n2 u.dvd) (le_of_reciprocalPoly_dvd n2 n1 u.symm.dvd))
  let co : ProductFormulaTraceTheory.PadicAlgClosure₃ l →+* ℂ := (starRingEnd ℂ).comp io
  have w : E'.map io + B.map co = E.map io + B'.map co := (localSystem_roots_holds ℂ _ _ (by simp [c1, b3.1]) (by simp [c3.1, b1])).2 1 fun n hn => by
    have F := finite_places_deg_dvd₃ hB hr hn
    have : io (A.inv.sn (B2.sS S) n) = co (Y.sn (B2.sS S) n) := by
      rw [snf F, snf F, map_sum, map_sum]
      refine Finset.sum_congr rfl fun x k => ?_
      have k := mt mS.2 ((@Finset.mem_filter _ _ (_) _ _).1 k).2
      rw [map_mul, map_mul, map_natCast, map_natCast, map_psm, map_psm, e1 x k, Sat.inv, Multiset.map_map]
      congr 2
      exact Multiset.map_congr rfl fun a ha => (map_inv₀ io a).trans (Complex.inv_eq_conj ((hP.2 x k).2 a ha))
    rw [b3.2 n hn, c3.2 n hn, map_sub, map_sub, map_psm, map_psm, map_psm, map_psm] at this
    simp only [Multiset.map_add, Multiset.sum_add]
    unfold psm at this
    linear_combination this
  have q1 : io ((p : ProductFormulaTraceTheory.PadicAlgClosure₃ l) ^ r) = ((Nat.card ka : ℝ) : ℂ) := by rw [hr]; simp
  refine ⟨B, B', DD S Y, DD S Y', b3, full hB hr S z1 b3, by simp [b1, b3.1], fun a ha => ?_, fun a ha => ?_, ?_⟩
  · obtain ⟨x, e⟩ := memD hB ha
    have := ((y1 x).2 _ (hI x) _ e).2
    rwa [map_pow, norm_pow, pow_le_one_iff_of_nonneg (norm_nonneg _) (Nat.ne_of_gt (d1 hB x))] at this
  · obtain ⟨x, e⟩ := memD hB ha
    obtain ⟨c, hc, e⟩ := Multiset.mem_map.1 e
    have k := (y2 x).2 _ (hI' x) _ hc
    refine le_of_pow_le_pow_left₀ (Nat.ne_of_gt (d1 hB x)) (norm_nonneg _) ?_
    rw [← norm_pow, ← map_pow, ← e, map_div₀, map_pow, q1, norm_div, norm_pow, Complex.norm_real, Real.norm_natCast]
    exact le_div_self (by positivity) (norm_pos_iff.2 ((map_ne_zero io).2 k.1)) k.2
  replace w := congrArg (Multiset.map (((Nat.card ka : ℝ) : ℂ) / ·)) w
  simp only [Multiset.map_add, Multiset.map_map, Function.comp_def, map_div₀, q1] at u w ⊢
  change _ + B.map (fun b => _ / star (io b)) = _ + B'.map (fun b => _ / star (io b)) at w
  exact multiset_add_add_eq_of_add_eq u w
end PadicSections.G.PurityGeneralLinear
