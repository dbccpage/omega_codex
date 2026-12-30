import Gln.AnabelianGeometry.Foundations.TraceFormula.FrobeniusTrace.FrobeniusOrbits
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.FrobeniusTracePart02
open HE HR LocalFrobenius ComapCoprimePartFixed GeometricIndexFinite FrobeniusOrbits
variable {l p : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {H H₁ : Subgroup (GK K)} {Z : ValuationSubringSet K} {d n : ℕ}
  {f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d} {F g a : GK K} {s : ClosureValuationSubring K}
theorem finsum_places_eq_finsum_fiber_mul {A B : Subgroup (GK K)} (P : ClosureValuationSubring K → Prop) (ψ : ClosureValuationSubring K → PadicAlgClosure₃ l) (hP : ∀ g ∈ B, ∀ s, P s → P (act g s) ∧ ψ (act g s) = ψ s)
    (c : PlaceOrbitQuotient B → ℕ) (hc : ∀ o : PlaceOrbitQuotient B, P o.out → ∃ T : Finset (PlaceOrbitQuotient A), (∀ o', o' ∈ T ↔ mk B o'.out = o) ∧ T.card = c o)
    (hf : {o : PlaceOrbitQuotient B | P o.out}.Finite) : {o : PlaceOrbitQuotient A | P o.out}.Finite ∧
      ∑ᶠ (o : PlaceOrbitQuotient A) (_ : P o.out), ψ o.out = ∑ᶠ (o : PlaceOrbitQuotient B) (_ : P o.out), c o * ψ o.out := by
  have h1 : ∀ s, P s → P (mk B s).out := fun s hs => by
    obtain ⟨g, hg, e⟩ := (mk_eq (s := s) (mk B s)).1 rfl
    exact e ▸ (hP g hg s hs).1
  have hA : {o : PlaceOrbitQuotient A | P o.out}.Finite := by
    refine (hf.biUnion (t := fun o => {o' : PlaceOrbitQuotient A | mk B o'.out = o}) fun o ho => ?_).subset fun o ho => Set.mem_biUnion (h1 _ ho) rfl
    obtain ⟨T, hT, -⟩ := hc o ho
    exact T.finite_toSet.subset fun o' h => (hT o').2 h
  refine ⟨hA, (finsum_mem_eq_finite_toFinset_sum _ hA).trans (Eq.trans ?_ (finsum_mem_eq_finite_toFinset_sum _ hf).symm)⟩
  rw [← Finset.sum_fiberwise_of_maps_to (t := hf.toFinset) (g := fun o => mk B o.out) fun o ho => hf.mem_toFinset.2 (h1 _ (by simpa using ho))]
  refine Finset.sum_congr rfl fun o ho => ?_
  replace ho := hf.mem_toFinset.1 ho
  obtain ⟨T, hT, e⟩ := hc o ho
  have h2 : ∀ o' : PlaceOrbitQuotient A, mk B o'.out = o → P o'.out ∧ ψ o'.out = ψ o.out := fun o' h => by
    obtain ⟨g, hg, e⟩ := (mk_eq' o).1 h
    exact e ▸ hP g hg _ ho
  rw [← e, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr (Finset.ext fun o' => ?_) fun o' h => (h2 o' ((hT o').1 h)).2
  rw [Finset.mem_filter, hA.mem_toFinset, hT]
  exact ⟨fun h => h.2, fun h => ⟨(h2 o' h).1, h⟩⟩
def tv (p : ℕ) (H : Subgroup (GK K)) (f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d) (n : ℕ) (s : ClosureValuationSubring K) : PadicAlgClosure₃ l := (f (epsilon fun a => a ∈ H ∧ Fr p a s n)⁻¹).trace
def HasFrobeniusOfDegreeOff (p : ℕ) (H : Subgroup (GK K)) (Z : ValuationSubringSet K) (n : ℕ) (s : ClosureValuationSubring K) : Prop := IsPlaceOff Z s ∧ ∃ a ∈ H, Fr p a s n
theorem localTrace_eq_trace_inv (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hR : IsEllAdicRepUnramifiedOff H Z f) (hs : IsPlaceOff Z s) (ha : a ∈ H) (h : Fr p a s n) : tv p H f n s = (f a⁻¹).trace := by
  obtain ⟨hb, h'⟩ := epsilon_spec (p := fun a => a ∈ H ∧ Fr p a s n) ⟨a, ha, h⟩
  unfold tv
  generalize (epsilon fun a => a ∈ H ∧ Fr p a s n) = b at hb h'
  have hn := h.1
  rw [fr_iff hB hs.1 hn] at h h'
  have m := H.mul_mem ha (H.inv_mem hb)
  have := hR.2.2.2 _ m (mem_inertiaOff_of_act_eq hB hs (ge_div h.2 h'.2 m) (by rw [act_mul, act_i h'.1, h.1]))
  rw [← inv_mul_cancel_left a b⁻¹, hR.1.2 _ (H.inv_mem ha) _ m, this, mul_one]
theorem hasFrobeniusOfDegreeOff_act (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hR : IsEllAdicRepUnramifiedOff H Z f) (g : GK K) (hg : g ∈ H) (s : ClosureValuationSubring K) (h : HasFrobeniusOfDegreeOff p H Z n s) :
    HasFrobeniusOfDegreeOff p H Z n (act g s) ∧ tv p H f n (act g s) = tv p H f n s := by
  obtain ⟨hs, a, ha, h⟩ := h
  have i := H.inv_mem hg
  have j := H.inv_mem ha
  have m := H.mul_mem (H.mul_mem hg ha) i
  refine ⟨⟨of_act g hs, _, m, fr_conj p g h⟩, ?_⟩
  rw [localTrace_eq_trace_inv hB hR (of_act g hs) m (fr_conj p g h), localTrace_eq_trace_inv hB hR hs ha h, show (g * a * g⁻¹)⁻¹ = g * (a⁻¹ * g⁻¹) by group,
    hR.1.2 _ hg _ (H.mul_mem j i), trace_mul_comm, ← hR.1.2 _ (H.mul_mem j i) _ hg, inv_mul_cancel_right]
theorem kf_fr (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hT : IsUnramifiedNormalTower p H H₁ Z f F n) (hs : s ≠ ⊤) (h : Kf p H₁ F s g) : g * F ∈ H ∧ Fr p (g * F) s n :=
  ⟨H.mul_mem (hT.2.1 h.1.1) hT.2.2.2.2.2.2.1, (fr_iff hB hs hT.2.2.2.2.2.2.2.1).2 ⟨h.2, actsAsFrobeniusPow_geometric_mul h.1 hT.2.2.2.2.2.2.2.2⟩⟩
theorem fs_eq (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hT : IsUnramifiedNormalTower p H H₁ Z f F n) :
    fs p H₁ Z f F = ∑ᶠ (o : PlaceOrbitQuotient (GeometricGaloisSubgroup₇ p H₁)) (_ : IsPlaceOff Z o.out ∧ ∃ g, Kf p H₁ F o.out g), tv p H f n o.out :=
  finsum_congr fun o => finsum_congr fun h =>
    have k := kf_fr hB hT h.1.1 (epsilon_spec h.2)
    (localTrace_eq_trace_inv hB hT.2.2.2.2.2.1 h.1 k.1 k.2).symm
theorem isPlaceOff_fixed_iff_hasFrobeniusOfDegreeOff (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hT : IsUnramifiedNormalTower p H H Z f F n) : (IsPlaceOff Z s ∧ ∃ g, Kf p H F s g) ↔ HasFrobeniusOfDegreeOff p H Z n s := by
  refine and_congr_right fun hs => ⟨fun ⟨g, h⟩ => ⟨_, kf_fr hB hT hs.1 h⟩, fun ⟨a, ha, h⟩ => ?_⟩
  rw [fr_iff hB hs.1 h.1] at h
  exact ⟨a * F⁻¹, ge_div h.2 hT.2.2.2.2.2.2.2.2 (H.mul_mem ha (H.inv_mem hT.2.2.2.2.2.2.1)), by rw [inv_mul_cancel_right, h.1]⟩
theorem fs_self (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hT : IsUnramifiedNormalTower p H H Z f F n) :
    fs p H Z f F = ∑ᶠ (o : PlaceOrbitQuotient (GeometricGaloisSubgroup₇ p H)) (_ : HasFrobeniusOfDegreeOff p H Z n o.out), tv p H f n o.out := by
  rw [fs_eq hB hT]; simp only [isPlaceOff_fixed_iff_hasFrobeniusOfDegreeOff hB hT]
theorem mk_out_mk_act_out {A B : Subgroup (GK K)} (h : A ≤ B) (hg : g ∈ B) (o : PlaceOrbitQuotient B) : mk B (mk A (act g o.out)).out = o := by
  obtain ⟨b, hb, e⟩ := (mk_eq (s := act g o.out) (mk A _)).1 rfl
  exact (mk_eq' o).2 ⟨b * g, B.mul_mem (h hb) hg, by rw [act_mul, e]⟩
theorem mk_eq_mk_iff_exists_act {A : Subgroup (GK K)} {t : ClosureValuationSubring K} : mk A s = mk A t ↔ ∃ g ∈ A, act g s = t := by
  rw [← (eqv A).eqvGen_iff, ← Quot.eq]; rfl
theorem geo (h1 : E1) (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hH : IsOpenGaloisSubgroup₂ H) {r : ℕ} (hC : IsConstantFieldFrobeniusLift p H r F) (o : PlaceOrbitQuotient H) (ho : o.out ≠ ⊤) : r ∣ dg p H o.out ∧
    ∃ T : Finset (PlaceOrbitQuotient (GeometricGaloisSubgroup₇ p H)), (∀ o', o' ∈ T ↔ mk H o'.out = o) ∧ T.card = dg p H o.out / r := by
  obtain ⟨e1, e2, -, -, e3, -⟩ := (h1 l p ka K hB H hH).2 _ ho
  have d1 := e2.1
  rw [fr_iff hB ho d1] at e2
  obtain ⟨e, he⟩ := hC.2.2.1 _ e1 _ e2.2
  have e0 : 0 < e := Nat.pos_of_ne_zero fun z => by rw [he, z] at d1; simp at d1
  have hF := hC.2.2.2.1
  refine ⟨⟨e, he⟩, (Finset.range e).image fun i => mk (GeometricGaloisSubgroup₇ p H) (act (F ^ i) o.out), fun o' => ?_, ?_⟩
  · rw [Finset.mem_image]
    refine ⟨fun ⟨i, _, h⟩ => h ▸ mk_out_mk_act_out ge_le (H.pow_mem hF i) o, fun h => ?_⟩
    obtain ⟨g, hg, e'⟩ := (mk_eq' o).1 h
    obtain ⟨i, hi, b, hb, e''⟩ := orb hB hH hC e0 e1 e2.1 (he ▸ e2.2) hg
    exact ⟨i, Finset.mem_range.2 hi, (mk_eq o').2 ⟨b, hb, e''.trans e'⟩⟩
  have key : ∀ i j, i < j → j < e → mk (GeometricGaloisSubgroup₇ p H) (act (F ^ j) o.out) ≠ mk (GeometricGaloisSubgroup₇ p H) (act (F ^ i) o.out) := fun i j hij hj h => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
    obtain ⟨b, hb, e'⟩ := mk_eq_mk_iff_exists_act.1 h
    have m : (F ^ i)⁻¹ * b * (F ^ i)⁻¹⁻¹ ∈ GeometricGaloisSubgroup₇ p H := conj_mem_geometricSubgroup hb (H.mul_mem (H.mul_mem (H.inv_mem (H.pow_mem hF i)) hb.1) (by simpa using H.pow_mem hF i))
    have := (e3 _ (H.mul_mem m.1 (H.pow_mem hF (k + 1))) _ ((fr_iff hB ho (Nat.mul_pos hC.1 k.succ_pos)).2 ⟨by
      rw [inv_inv, mul_assoc, ← pow_add, ← add_assoc, act_mul, act_mul, e', act_inv], actsAsFrobeniusPow_geometric_mul m (hC.2.2.2.2.1 _)⟩)).1
    rw [he] at this
    have := Nat.le_of_dvd k.succ_pos (Nat.dvd_of_mul_dvd_mul_left hC.1 this)
    omega
  rw [Finset.card_image_of_injOn fun i hi j hj h => ?_, he, Nat.mul_div_cancel_left _ hC.1, Finset.card_range]
  rcases lt_trichotomy i j with c | c | c
  exacts [absurd h.symm (key i j c (by simpa using hj)), c, absurd h (key j i c (by simpa using hi))]
theorem frobenius_pow_div_degree_mem (h1 : E1) (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hH : IsOpenGaloisSubgroup₂ H) (hn : 1 ≤ n) (hs : s ≠ ⊤) (h : dg p H s ∣ n) :
    fr p H s ^ (n / dg p H s) ∈ H ∧ Fr p (fr p H s ^ (n / dg p H s)) s n := by
  obtain ⟨e1, e2, -⟩ := (h1 l p ka K hB H hH).2 _ hs
  rw [fr_iff hB hs e2.1] at e2
  exact ⟨H.pow_mem e1 _, (fr_iff hB hs hn).2 ⟨act_pow e2.1 _, by simpa [Nat.mul_div_cancel' h] using actsAsFrobeniusPow_pow₂ e2.2 (n / dg p H s)⟩⟩
theorem main (h1 : E1) (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hH : IsOpenGaloisSubgroup₂ H) (hR : IsEllAdicRepUnramifiedOff H Z f) (hn : 1 ≤ n) {r : ℕ} (hC : IsConstantFieldFrobeniusLift p H r F) :
    {o : PlaceOrbitQuotient (GeometricGaloisSubgroup₇ p H) | HasFrobeniusOfDegreeOff p H Z n o.out}.Finite ∧
    sn p H Z (fun g => (f g).trace) n = r * ∑ᶠ (o : PlaceOrbitQuotient (GeometricGaloisSubgroup₇ p H)) (_ : HasFrobeniusOfDegreeOff p H Z n o.out), tv p H f n o.out := by
  have e : ∀ s, HasFrobeniusOfDegreeOff p H Z n s ↔ IsPlaceOff Z s ∧ dg p H s ∣ n := fun s => and_congr_right fun hs =>
    ⟨fun ⟨a, ha, h⟩ => (((h1 l p ka K hB H hH).2 _ hs.1).2.2.2.2.1 a ha n h).1, fun h => ⟨_, frobenius_pow_div_degree_mem h1 hB hH hn hs.1 h⟩⟩
  have hf : {o : PlaceOrbitQuotient H | HasFrobeniusOfDegreeOff p H Z n o.out}.Finite := ((Set.finite_le_nat n).biUnion fun k _ => (h1 l p ka K hB H hH).1 k).subset
    fun o ho => Set.mem_biUnion (Nat.le_of_dvd hn ((e _).1 ho).2) ⟨ho.1.1, rfl⟩
  obtain ⟨a1, a2⟩ := finsum_places_eq_finsum_fiber_mul (A := GeometricGaloisSubgroup₇ p H) _ _ (hasFrobeniusOfDegreeOff_act hB hR) (fun o => dg p H o.out / r) (fun o ho => (geo h1 hB hH hC o ho.1.1).2) hf
  refine ⟨a1, ?_⟩
  rw [a2]; unfold sn
  simp only [← e]
  refine (finsum_mem_eq_finite_toFinset_sum _ hf).trans (Eq.trans ?_ (congrArg _ (finsum_mem_eq_finite_toFinset_sum _ hf).symm))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun o ho => ?_
  replace ho := hf.mem_toFinset.1 ho
  have k := frobenius_pow_div_degree_mem h1 hB hH hn ho.1.1 ((e _).1 ho).2
  rw [localTrace_eq_trace_inv hB hR ho.1 k.1 k.2, inv_pow, ← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' (geo h1 hB hH hC o ho.1.1).1]
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.FrobeniusTracePart02
