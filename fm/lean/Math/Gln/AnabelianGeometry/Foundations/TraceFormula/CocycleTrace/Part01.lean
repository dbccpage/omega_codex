import Gln.AnabelianGeometry.Foundations.TraceFormula.CocycleTrace.Corestriction
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.CocycleTracePart01
open HE HR LocalFrobenius ComapCoprimePartFixed Corestriction₂
variable {l p : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {H H₁ : Subgroup (GK K)} {Z : ValuationSubringSet K} {d n : ℕ}
  {f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d} {F g a : GK K} {s : ClosureValuationSubring K}
theorem finsum_places_eq_finsum_weighted {A B : Subgroup (GK K)} (P : ClosureValuationSubring K → Prop) (ψ : ClosureValuationSubring K → PadicAlgClosure₃ l) (hP : ∀ g ∈ B, ∀ s, P s → P (act g s) ∧ ψ (act g s) = ψ s)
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
def HasFrobeniusDegreeOff (p : ℕ) (H : Subgroup (GK K)) (Z : ValuationSubringSet K) (n : ℕ) (s : ClosureValuationSubring K) : Prop := IsPlaceOff Z s ∧ ∃ a ∈ H, Fr p a s n
theorem localTrace_eq_trace_frobenius_inv (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hR : IsEllAdicRepUnramifiedOff H Z f) (hs : IsPlaceOff Z s) (ha : a ∈ H) (h : Fr p a s n) : tv p H f n s = (f a⁻¹).trace := by
  obtain ⟨hb, h'⟩ := epsilon_spec (p := fun a => a ∈ H ∧ Fr p a s n) ⟨a, ha, h⟩
  unfold tv
  generalize (epsilon fun a => a ∈ H ∧ Fr p a s n) = b at hb h'
  have hn := h.1
  rw [fr_iff hB hs.1 hn] at h h'
  have m := H.mul_mem ha (H.inv_mem hb)
  have := hR.2.2.2 _ m (mem_inertiaOff_of_geometric_of_act_eq hB hs (ge_div h.2 h'.2 m) (by rw [act_mul, act_i h'.1, h.1]))
  rw [← inv_mul_cancel_left a b⁻¹, hR.1.2 _ (H.inv_mem ha) _ m, this, mul_one]
theorem hasFrobeniusDegreeOff_act (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hR : IsEllAdicRepUnramifiedOff H Z f) (g : GK K) (hg : g ∈ H) (s : ClosureValuationSubring K) (h : HasFrobeniusDegreeOff p H Z n s) :
    HasFrobeniusDegreeOff p H Z n (act g s) ∧ tv p H f n (act g s) = tv p H f n s := by
  obtain ⟨hs, a, ha, h⟩ := h
  have i := H.inv_mem hg
  have j := H.inv_mem ha
  have m := H.mul_mem (H.mul_mem hg ha) i
  refine ⟨⟨of_act g hs, _, m, fr_conj p g h⟩, ?_⟩
  rw [localTrace_eq_trace_frobenius_inv hB hR (of_act g hs) m (fr_conj p g h), localTrace_eq_trace_frobenius_inv hB hR hs ha h, show (g * a * g⁻¹)⁻¹ = g * (a⁻¹ * g⁻¹) by group,
    hR.1.2 _ hg _ (H.mul_mem j i), trace_mul_comm, ← hR.1.2 _ (H.mul_mem j i) _ hg, inv_mul_cancel_right]
theorem kf_fr (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hT : IsUnramifiedNormalTower p H H₁ Z f F n) (hs : s ≠ ⊤) (h : Kf p H₁ F s g) : g * F ∈ H ∧ Fr p (g * F) s n :=
  ⟨H.mul_mem (hT.2.1 h.1.1) hT.2.2.2.2.2.2.1, (fr_iff hB hs hT.2.2.2.2.2.2.2.1).2 ⟨h.2, actsAsFrobeniusPow_mul_of_mem_geometric h.1 hT.2.2.2.2.2.2.2.2⟩⟩
theorem fs_eq (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hT : IsUnramifiedNormalTower p H H₁ Z f F n) :
    fs p H₁ Z f F = ∑ᶠ (o : PlaceOrbitQuotient (GeometricGaloisSubgroup₇ p H₁)) (_ : IsPlaceOff Z o.out ∧ ∃ g, Kf p H₁ F o.out g), tv p H f n o.out :=
  finsum_congr fun o => finsum_congr fun h =>
    have k := kf_fr hB hT h.1.1 (epsilon_spec h.2)
    (localTrace_eq_trace_frobenius_inv hB hT.2.2.2.2.2.1 h.1 k.1 k.2).symm
theorem isPlaceOff_fixed_iff_hasFrobeniusDegreeOff (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hT : IsUnramifiedNormalTower p H H Z f F n) : (IsPlaceOff Z s ∧ ∃ g, Kf p H F s g) ↔ HasFrobeniusDegreeOff p H Z n s := by
  refine and_congr_right fun hs => ⟨fun ⟨g, h⟩ => ⟨_, kf_fr hB hT hs.1 h⟩, fun ⟨a, ha, h⟩ => ?_⟩
  rw [fr_iff hB hs.1 h.1] at h
  exact ⟨a * F⁻¹, ge_div h.2 hT.2.2.2.2.2.2.2.2 (H.mul_mem ha (H.inv_mem hT.2.2.2.2.2.2.1)), by rw [inv_mul_cancel_right, h.1]⟩
theorem fs_self (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hT : IsUnramifiedNormalTower p H H Z f F n) :
    fs p H Z f F = ∑ᶠ (o : PlaceOrbitQuotient (GeometricGaloisSubgroup₇ p H)) (_ : HasFrobeniusDegreeOff p H Z n o.out), tv p H f n o.out := by
  rw [fs_eq hB hT]; simp only [isPlaceOff_fixed_iff_hasFrobeniusDegreeOff hB hT]
theorem orbit_mk_out_mk_act_out {A B : Subgroup (GK K)} (h : A ≤ B) (hg : g ∈ B) (o : PlaceOrbitQuotient B) : mk B (mk A (act g o.out)).out = o := by
  obtain ⟨b, hb, e⟩ := (mk_eq (s := act g o.out) (mk A _)).1 rfl
  exact (mk_eq' o).2 ⟨b * g, B.mul_mem (h hb) hg, by rw [act_mul, e]⟩
theorem orbit_mk_eq_iff_exists_act {A : Subgroup (GK K)} {t : ClosureValuationSubring K} : mk A s = mk A t ↔ ∃ g ∈ A, act g s = t := by
  rw [← (eqv A).eqvGen_iff, ← Quot.eq]; rfl
theorem geo (h1 : E1) (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hH : IsOpenGaloisSubgroup₂ H) {r : ℕ} (hC : IsConstantsFrobeniusLift p H r F) (o : PlaceOrbitQuotient H) (ho : o.out ≠ ⊤) : r ∣ dg p H o.out ∧
    ∃ T : Finset (PlaceOrbitQuotient (GeometricGaloisSubgroup₇ p H)), (∀ o', o' ∈ T ↔ mk H o'.out = o) ∧ T.card = dg p H o.out / r := by
  obtain ⟨e1, e2, -, -, e3, -⟩ := (h1 l p ka K hB H hH).2 _ ho
  have d1 := e2.1
  rw [fr_iff hB ho d1] at e2
  obtain ⟨e, he⟩ := hC.2.2.1 _ e1 _ e2.2
  have e0 : 0 < e := Nat.pos_of_ne_zero fun z => by rw [he, z] at d1; simp at d1
  have hF := hC.2.2.2.1
  refine ⟨⟨e, he⟩, (Finset.range e).image fun i => mk (GeometricGaloisSubgroup₇ p H) (act (F ^ i) o.out), fun o' => ?_, ?_⟩
  · rw [Finset.mem_image]
    refine ⟨fun ⟨i, _, h⟩ => h ▸ orbit_mk_out_mk_act_out ge_le (H.pow_mem hF i) o, fun h => ?_⟩
    obtain ⟨g, hg, e'⟩ := (mk_eq' o).1 h
    obtain ⟨i, hi, b, hb, e''⟩ := orb hB hH hC e0 e1 e2.1 (he ▸ e2.2) hg
    exact ⟨i, Finset.mem_range.2 hi, (mk_eq o').2 ⟨b, hb, e''.trans e'⟩⟩
  have key : ∀ i j, i < j → j < e → mk (GeometricGaloisSubgroup₇ p H) (act (F ^ j) o.out) ≠ mk (GeometricGaloisSubgroup₇ p H) (act (F ^ i) o.out) := fun i j hij hj h => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
    obtain ⟨b, hb, e'⟩ := orbit_mk_eq_iff_exists_act.1 h
    have m : (F ^ i)⁻¹ * b * (F ^ i)⁻¹⁻¹ ∈ GeometricGaloisSubgroup₇ p H := conj_mem_geometricSubgroup_of_mem hb (H.mul_mem (H.mul_mem (H.inv_mem (H.pow_mem hF i)) hb.1) (by simpa using H.pow_mem hF i))
    have := (e3 _ (H.mul_mem m.1 (H.pow_mem hF (k + 1))) _ ((fr_iff hB ho (Nat.mul_pos hC.1 k.succ_pos)).2 ⟨by
      rw [inv_inv, mul_assoc, ← pow_add, ← add_assoc, act_mul, act_mul, e', act_inv], actsAsFrobeniusPow_mul_of_mem_geometric m (hC.2.2.2.2.1 _)⟩)).1
    rw [he] at this
    have := Nat.le_of_dvd k.succ_pos (Nat.dvd_of_mul_dvd_mul_left hC.1 this)
    omega
  rw [Finset.card_image_of_injOn fun i hi j hj h => ?_, he, Nat.mul_div_cancel_left _ hC.1, Finset.card_range]
  rcases lt_trichotomy i j with c | c | c
  exacts [absurd h.symm (key i j c (by simpa using hj)), c, absurd h (key j i c (by simpa using hi))]
theorem frobenius_pow_div_frobeniusDegree (h1 : E1) (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hH : IsOpenGaloisSubgroup₂ H) (hn : 1 ≤ n) (hs : s ≠ ⊤) (h : dg p H s ∣ n) :
    fr p H s ^ (n / dg p H s) ∈ H ∧ Fr p (fr p H s ^ (n / dg p H s)) s n := by
  obtain ⟨e1, e2, -⟩ := (h1 l p ka K hB H hH).2 _ hs
  rw [fr_iff hB hs e2.1] at e2
  exact ⟨H.pow_mem e1 _, (fr_iff hB hs hn).2 ⟨act_pow e2.1 _, by simpa [Nat.mul_div_cancel' h] using actsAsFrobeniusPow_pow_mul e2.2 (n / dg p H s)⟩⟩
theorem main (h1 : E1) (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hH : IsOpenGaloisSubgroup₂ H) (hR : IsEllAdicRepUnramifiedOff H Z f) (hn : 1 ≤ n) {r : ℕ} (hC : IsConstantsFrobeniusLift p H r F) :
    {o : PlaceOrbitQuotient (GeometricGaloisSubgroup₇ p H) | HasFrobeniusDegreeOff p H Z n o.out}.Finite ∧
    sn p H Z (fun g => (f g).trace) n = r * ∑ᶠ (o : PlaceOrbitQuotient (GeometricGaloisSubgroup₇ p H)) (_ : HasFrobeniusDegreeOff p H Z n o.out), tv p H f n o.out := by
  have e : ∀ s, HasFrobeniusDegreeOff p H Z n s ↔ IsPlaceOff Z s ∧ dg p H s ∣ n := fun s => and_congr_right fun hs =>
    ⟨fun ⟨a, ha, h⟩ => (((h1 l p ka K hB H hH).2 _ hs.1).2.2.2.2.1 a ha n h).1, fun h => ⟨_, frobenius_pow_div_frobeniusDegree h1 hB hH hn hs.1 h⟩⟩
  have hf : {o : PlaceOrbitQuotient H | HasFrobeniusDegreeOff p H Z n o.out}.Finite := ((Set.finite_le_nat n).biUnion fun k _ => (h1 l p ka K hB H hH).1 k).subset
    fun o ho => Set.mem_biUnion (Nat.le_of_dvd hn ((e _).1 ho).2) ⟨ho.1.1, rfl⟩
  obtain ⟨a1, a2⟩ := finsum_places_eq_finsum_weighted (A := GeometricGaloisSubgroup₇ p H) _ _ (hasFrobeniusDegreeOff_act hB hR) (fun o => dg p H o.out / r) (fun o ho => (geo h1 hB hH hC o ho.1.1).2) hf
  refine ⟨a1, ?_⟩
  rw [a2]; unfold sn
  simp only [← e]
  refine (finsum_mem_eq_finite_toFinset_sum _ hf).trans (Eq.trans ?_ (congrArg _ (finsum_mem_eq_finite_toFinset_sum _ hf).symm))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun o ho => ?_
  replace ho := hf.mem_toFinset.1 ho
  have k := frobenius_pow_div_frobeniusDegree h1 hB hH hn ho.1.1 ((e _).1 ho).2
  rw [localTrace_eq_trace_frobenius_inv hB hR ho.1 k.1 k.2, inv_pow, ← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' (geo h1 hB hH hC o ho.1.1).1]
theorem exists_geometricCocycles_conj_linearMap {f' : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d} {A B : Matrix (Fin d) (Fin d) (PadicAlgClosure₃ l)} (h : B * A = 1) (e : ∀ g, du f' g = A * du f g * B) :
    ∃ φ : GeometricCocycles₂ p H Z f →ₗ[PadicAlgClosure₃ l] GeometricCocycles₂ p H Z f', ∀ z g, (φ z).1 g = A *ᵥ z.1 g := by
  refine ⟨(A.mulVecLin.compLeft (GK K)).restrict fun z hz => ?_, fun _ _ => rfl⟩
  obtain ⟨z1, z2, z3, z4⟩ := mem_geometricCocycles.1 hz
  refine mem_geometricCocycles.2 ⟨(continuous_const.matrix_mulVec continuous_id).comp_continuousOn z1, fun g hg => by simp [z2 g hg],
    fun g hg => by simp [z3 g hg], fun g hg k hk => ?_⟩
  simp [z4 g hg k hk, e, mulVec_add, mul_assoc, h]
theorem lefschetzFormula_of_conj (P : GL (Fin d) (PadicAlgClosure₃ l)) (h : LefschetzTraceFormula p H Z (fun g => P.val * f g * P⁻¹.val) F n) : LefschetzTraceFormula p H Z f F n := by
  have a : P.valᵀ * P⁻¹.valᵀ = 1 := by rw [← transpose_mul, Units.inv_mul, transpose_one]
  have b : P⁻¹.valᵀ * P.valᵀ = 1 := by rw [← transpose_mul, Units.mul_inv, transpose_one]
  have e : ∀ g, du (fun g => P.val * f g * P⁻¹.val) g = P⁻¹.valᵀ * du f g * P.valᵀ := fun g => by
    simp only [du, transpose_mul, mul_assoc]
  have e' : ∀ g, du f g = P.valᵀ * du (fun g => P.val * f g * P⁻¹.val) g * P⁻¹.valᵀ := fun g => by
    rw [e, mul_assoc, mul_assoc, a, mul_one, ← mul_assoc, a, one_mul]
  obtain ⟨φ, hφ⟩ := exists_geometricCocycles_conj_linearMap (p := p) (H := H) (Z := Z) a e
  obtain ⟨ψ, hψ⟩ := exists_geometricCocycles_conj_linearMap (p := p) (H := H) (Z := Z) b e'
  have k : ψ ∘ₗ φ = LinearMap.id := LinearMap.ext fun z => Subtype.ext (funext fun g => by
    show (ψ (φ z)).1 g = z.1 g
    rw [hψ, hφ, mulVec_mulVec, a, one_mulVec])
  have := h.1
  have : Module.Finite (PadicAlgClosure₃ l) (GeometricCocycles₂ p H Z f) := Module.Finite.of_surjective ψ fun z => ⟨φ z, congrArg (· z) k⟩
  refine ⟨this, fun T hT => ?_⟩
  have := h.2 (φ ∘ₗ T ∘ₗ ψ) fun z g => by
    show (φ (T (ψ z))).1 g = _
    rw [hφ, hT, hψ, e, mulVec_mulVec, mulVec_mulVec]
  rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc, k, LinearMap.comp_id, e, trace_mul_cycle, a, one_mul] at this
  rw [← this]
  unfold fs
  simp only [trace_units_conj]
theorem isEllAdicRepUnramifiedOff_conj (P : GL (Fin d) (PadicAlgClosure₃ l)) (h : IsEllAdicRepUnramifiedOff H Z f) : IsEllAdicRepUnramifiedOff H Z fun g => P.val * f g * P⁻¹.val := by
  obtain ⟨h1, h2, ⟨E, _, hE⟩, h3⟩ := h
  refine ⟨⟨by simp only [h1.1, mul_one, Units.mul_inv], fun a ha b hb => by simp only [h1.2 a ha b hb, mul_assoc, Units.inv_mul_cancel_left]⟩,
    (continuousOn_const.mul h2).mul continuousOn_const, ?_, fun g hg hi => by simp only [h3 g hg hi, mul_one, Units.mul_inv]⟩
  let S : Set (PadicAlgClosure₃ l) := Set.range (Sum.elim (Function.uncurry P.val) (Function.uncurry P⁻¹.val))
  have : FiniteDimensional ℚ_[l] (IntermediateField.adjoin ℚ_[l] S) := IntermediateField.finiteDimensional_adjoin fun _ _ => Algebra.IsIntegral.isIntegral _
  have k : ∀ x ∈ S, x ∈ E ⊔ IntermediateField.adjoin ℚ_[l] S := fun x hx => le_sup_right (a := E) (IntermediateField.subset_adjoin _ _ hx)
  refine ⟨E ⊔ IntermediateField.adjoin ℚ_[l] S, inferInstance, fun g hg i j => ?_⟩
  simp only [mul_apply]
  exact sum_mem fun a _ => mul_mem (sum_mem fun b _ => mul_mem (k _ ⟨.inl (i, b), rfl⟩) (le_sup_left (a := E) (hE g hg b a))) (k _ ⟨.inr (a, j), rfl⟩)
theorem slt {ι : Type} (T : Finset ι) (x : ι → PadicAlgClosure₃ l) {c : ℝ} (hc : 0 < c) (h : ∀ i, ‖x i‖ < c) : ‖∑ i ∈ T, x i‖ < c := by
  induction T using Finset.induction_on with
  | empty => simpa
  | insert a T ha ih => rw [Finset.sum_insert ha]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (h a) ih)
theorem ml {A B : Matrix (Fin d) (Fin d) (PadicAlgClosure₃ l)} (h : ∀ i j, ‖A i j‖ ≤ 1) (h' : ∀ i j, ‖B i j‖ < 1) : (∀ i j, ‖(A * B) i j‖ < 1) ∧ ∀ i j, ‖(B * A) i j‖ < 1 :=
  ⟨fun i j => by
    rw [mul_apply]; exact slt _ _ one_pos fun k => by rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right (h _ _) (norm_nonneg _) (h' _ _),
   fun i j => by
    rw [mul_apply]; exact slt _ _ one_pos fun k => by rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (h' _ _) (h _ _)⟩
theorem exh (hH : IsOpenGaloisSubgroup₂ H) (hR : IsEllAdicRepUnramifiedOff H Z f) (h : ∀ g ∈ H, ∀ i j, ‖f g i j‖ ≤ 1) : ∃ H₁, IsOpenGaloisSubgroup₂ H₁ ∧ H₁ ≤ H ∧ (∀ g ∈ H, ∀ h ∈ H₁, g * h * g⁻¹ ∈ H₁) ∧
    H.carrier ∩ InertiaOff₂ Z ⊆ H₁ ∧ IsIntegralCongruentOne H H₁ f := by
  have iv : ∀ g ∈ H, f g * f g⁻¹ = 1 := fun g hg => by rw [← hR.1.2 _ hg _ (H.inv_mem hg), mul_inv_cancel, hR.1.1]
  refine ⟨⟨⟨⟨{g | g ∈ H ∧ ∀ i j, ‖(f g - 1) i j‖ < 1}, fun {a b} ha hb => ⟨H.mul_mem ha.1 hb.1, fun i j => ?_⟩⟩, H.one_mem, by simp [hR.1.1]⟩,
    fun {a} ha => ⟨H.inv_mem ha.1, fun i j => ?_⟩⟩, ?_, fun _ h => h.1, fun g hg a ha => ⟨H.mul_mem (H.mul_mem hg ha.1) (H.inv_mem hg), ?_⟩,
    fun g hg => ⟨hg.1, by simp [hR.2.2.2 g hg.1 hg.2]⟩, fun g hg i j => ⟨h g hg i j, fun k => k.2 i j⟩⟩
  · rw [hR.1.2 _ ha.1 _ hb.1, show f a * f b - 1 = f a * (f b - 1) + (f a - 1) by noncomm_ring, Matrix.add_apply]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ((ml (h a ha.1) hb.2).1 i j) (ha.2 i j))
  · rw [show f a⁻¹ - 1 = -((f a - 1) * f a⁻¹) by rw [sub_mul, iv a ha.1, one_mul, neg_sub], Matrix.neg_apply, norm_neg]
    exact (ml (h _ (H.inv_mem ha.1)) ha.2).2 i j
  · refine hR.2.1.isOpen_inter_preimage (t := {A | ∀ i j, ‖(A - 1) i j‖ < 1}) hH ?_
    simp only [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_lt (by fun_prop) continuous_const
  · rw [hR.1.2 _ (H.mul_mem hg ha.1) _ (H.inv_mem hg), hR.1.2 _ hg _ ha.1,
      show f g * f a * f g⁻¹ - 1 = f g * (f a - 1) * f g⁻¹ by rw [mul_sub, sub_mul, mul_one, iv g hg]]
    exact (ml (h _ (H.inv_mem hg)) (ml (h g hg) ha.2).1).2
theorem finite_geometric_places_above (h1 : E1) (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hH : IsOpenGaloisSubgroup₂ H) (hZ : Z.Finite) : {o : PlaceOrbitQuotient (GeometricGaloisSubgroup₇ p H) | o.out ≠ ⊤ ∧ below o.out ∈ Z}.Finite := by
  obtain ⟨r, F, hC⟩ := cs hB hH
  exact (finsum_places_eq_finsum_weighted (B := H) (fun s => s ≠ ⊤ ∧ below s ∈ Z) (fun _ => (0 : PadicAlgClosure₃ l)) (fun g _ s hs => ⟨⟨act_ne g hs.1, by rw [below_act]; exact hs.2⟩, rfl⟩) _
    (fun o ho => (geo h1 hB hH hC o ho.1).2) ((hZ.biUnion fun V _ => finite_places_above₅ H hH V).subset fun o ho => Set.mem_biUnion ho.2 rfl)).1
theorem iz_subset_iz_of_subset {Z' : ValuationSubringSet K} (h : Z ⊆ Z') : InertiaOff₂ Z' ⊆ InertiaOff₂ Z := fun _ ⟨s, hs, e⟩ => ⟨s, ⟨hs.1, fun k => hs.2 (h k)⟩, e⟩
theorem isUnramifiedNormalTower_mono {Z' : ValuationSubringSet K} (hT : IsUnramifiedNormalTower p H H₁ Z f F n) (h : Z ⊆ Z') (h' : Z'.Finite) : IsUnramifiedNormalTower p H H₁ Z' f F n := by
  obtain ⟨h1, h2, h3, h4, -, ⟨a, b, c, e⟩, k⟩ := hT
  exact ⟨h1, h2, h3, fun g hg => h4 ⟨hg.1, iz_subset_iz_of_subset h hg.2⟩, h', ⟨a, b, c, fun g hg hi => e g hg (iz_subset_iz_of_subset h hi)⟩, k⟩
theorem cpt (hH : IsOpenGaloisSubgroup₂ H) : CompactSpace (GeometricGaloisSubgroup₇ p H) := by
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  refine isCompact_iff_compactSpace.1 (IsClosed.isCompact ?_)
  convert (H.isClosed_of_isOpen hH).inter (isClosed_iInter fun x => isClosed_setOf_galois_apply₂ x fun y => x ∈ kSet (K := K) p → y = x)
  ext g; simp [mem_ge, barPart]
theorem mv {A : Matrix (Fin d) (Fin d) (PadicAlgClosure₃ l)} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i j, ‖A i j‖ ≤ c) (v : Fin d → PadicAlgClosure₃ l) : ‖A *ᵥ v‖ ≤ c * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [mulVec, dotProduct]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_
  rw [norm_mul]
  exact mul_le_mul (h i j) (norm_le_pi_norm v j) (norm_nonneg _) hc
theorem z_one (h : IsMultiplicativeOn₄ H f) {z : GK K → Fin d → PadicAlgClosure₃ l} {A : Subgroup (GK K)} (hz : z ∈ GeometricCocycles₂ p A Z f) : z 1 = 0 := by
  have := (mem_geometricCocycles.1 hz).2.2.2 1 (one_mem _) 1 (one_mem _)
  rwa [mul_one, dualRep_map_one h, one_mulVec, left_eq_add] at this
theorem small (hH : IsOpenGaloisSubgroup₂ H) (hR : IsEllAdicRepUnramifiedOff H Z f) (h2 : ∀ g ∈ GeometricGaloisSubgroup₇ p H, ∀ i j, ‖(f g - 1) i j‖ < 1) {z : GK K → Fin d → PadicAlgClosure₃ l} (hz : z ∈ GeometricCocycles₂ p H Z f)
    {ε : ℝ} (hε : 0 < ε) : ∃ e, ∀ g ∈ GeometricGaloisSubgroup₇ p H, ‖z (g ^ l ^ e)‖ < ε := by
  have := cpt (p := p) hH
  obtain ⟨z1, -, -, z4⟩ := mem_geometricCocycles.1 hz
  let φ : GeometricGaloisSubgroup₇ p H → Fin d × Fin d → PadicAlgClosure₃ l := fun g x => (du f g - 1) x.1 x.2
  have hφ : Continuous φ := continuous_pi fun x => (((dualRep_continuousOn hR).comp_continuous continuous_subtype_val fun g : GeometricGaloisSubgroup₇ p H => g.2.1).sub continuous_const).matrix_elem _ _
  obtain ⟨g₀, -, m⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hφ.norm.continuousOn
  have m1 : ‖φ g₀‖ < 1 := (pi_norm_lt_iff one_pos).2 fun x => by
    have := h2 _ (inv_mem g₀.2) x.2 x.1
    simpa [φ, du, one_apply, eq_comm] using this
  obtain ⟨g₁, -, m'⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty (z1.comp_continuous continuous_subtype_val fun g : GeometricGaloisSubgroup₇ p H => g.2).norm.continuousOn
  have l1 : ‖(l : PadicAlgClosure₃ l)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[l] (PadicAlgCl l)), norm_algebraMap']; exact Padic.norm_p_lt_one
  have k1 : ∀ g ∈ GeometricGaloisSubgroup₇ p H, ∀ k : ℕ, ‖z (g ^ k) - (k : PadicAlgClosure₃ l) • z g‖ ≤ ‖φ g₀‖ * ‖z g‖ := fun g hg k => by
    induction k with
    | zero => simp [z_one hR.1 hz, mul_nonneg]
    | succ k ih =>
      rw [pow_succ, z4 _ (pow_mem hg k) _ hg, show z (g ^ k) + du f (g ^ k) *ᵥ z g - ((k + 1 : ℕ) : PadicAlgClosure₃ l) • z g =
        (z (g ^ k) - (k : PadicAlgClosure₃ l) • z g) + (du f (g ^ k) - 1) *ᵥ z g by rw [sub_mulVec, one_mulVec, Nat.cast_succ, add_smul, one_smul]; abel]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih (mv (norm_nonneg _)
        (fun i j => (norm_le_pi_norm (φ ⟨_, pow_mem hg k⟩) (i, j)).trans (m (Set.mem_univ _))) _))
  have r0 : 0 ≤ max ‖φ g₀‖ ‖(l : PadicAlgClosure₃ l)‖ := le_max_of_le_left (norm_nonneg _)
  have k2 : ∀ e, ∀ g ∈ GeometricGaloisSubgroup₇ p H, ‖z (g ^ l ^ e)‖ ≤ max ‖φ g₀‖ ‖(l : PadicAlgClosure₃ l)‖ ^ e * ‖z g₁‖ := fun e g hg => by
    induction e with
    | zero => simpa using m' (Set.mem_univ ⟨g, hg⟩)
    | succ e ih =>
      rw [pow_succ, pow_mul, ← sub_add_cancel (z (_ ^ l)) ((l : PadicAlgClosure₃ l) • z (g ^ l ^ e)), pow_succ', mul_assoc]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((k1 _ (pow_mem hg _) l).trans ?_) ((norm_smul _ _).trans_le ?_))
      exacts [mul_le_mul (le_max_left _ _) ih (norm_nonneg _) r0, mul_le_mul (le_max_right _ _) ih (norm_nonneg _) r0]
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one r0 (max_lt m1 l1)).mul_const ‖z g₁‖
  rw [zero_mul] at this
  obtain ⟨e, he⟩ := (this.eventually (gt_mem_nhds hε)).exists
  exact ⟨e, fun g hg => (k2 e g hg).trans_lt he⟩
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.CocycleTracePart01
