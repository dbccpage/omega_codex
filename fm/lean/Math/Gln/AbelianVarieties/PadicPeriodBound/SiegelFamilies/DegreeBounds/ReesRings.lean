import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.DegreeBounds.CompletedRing
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.CechCohomology.Finiteness

noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.T
open Polynomial P
section
variable {A : Type} [CommRing A] {Γ U : Set A}
def ReesSubring (Γ U : Set A) : Subring A[X] := Subring.closure (insert X (monomial 1 '' Γ) ∪ C '' U)
theorem mono_Re {D x} (h : x ∈ GeneratorDegreeSubgroup Γ U D) : monomial D x ∈ ReesSubring Γ U := by
  change HasGeneratorDegreeLE _ _ _ _ at h
  induction h with
  | one => rw [← X_pow_eq_monomial]; exact pow_mem (Subring.subset_closure (.inl (.inl rfl))) _
  | sub _ _ a b => rw [map_sub]; exact sub_mem a b
  | mu u _ a => rw [← C_mul_monomial]; exact mul_mem (Subring.subset_closure (.inr ⟨_, u, rfl⟩)) a
  | mg u _ a => rw [add_comm, ← monomial_mul_monomial]; exact mul_mem (Subring.subset_closure (.inl (.inr ⟨_, u, rfl⟩))) a
theorem coeff_monomial_mem_degreeSubgroup {D x} (h : x ∈ GeneratorDegreeSubgroup Γ U D) (e) : (monomial D x).coeff e ∈ GeneratorDegreeSubgroup Γ U e := by
  rw [coeff_monomial]
  split_ifs with a
  exacts [a ▸ h, zero_mem _]
theorem mem_Re {p : A[X]} : p ∈ ReesSubring Γ U ↔ ∀ e, p.coeff e ∈ GeneratorDegreeSubgroup Γ U e := by
  refine ⟨fun h => ?_, fun h => p.as_sum_support ▸ sum_mem fun e _ => mono_Re (h e)⟩
  induction h using Subring.closure_induction with
  | mem x h =>
    rcases h with (rfl | ⟨x, h, rfl⟩) | ⟨x, h, rfl⟩
    exacts [coeff_monomial_mem_degreeSubgroup GeneratorDegreeSubgroup.one, coeff_monomial_mem_degreeSubgroup (GeneratorDegreeSubgroup.ofG h), coeff_monomial_mem_degreeSubgroup (D := 0) (GeneratorDegreeSubgroup.ofU h)]
  | zero => simp
  | one => exact coeff_monomial_mem_degreeSubgroup (D := 0) GeneratorDegreeSubgroup.one
  | add _ _ _ _ a b => exact fun e => by rw [coeff_add]; exact add_mem (a e) (b e)
  | neg _ _ a => exact fun e => by rw [coeff_neg]; exact neg_mem (a e)
  | mul _ _ _ _ a b =>
    intro e
    rw [coeff_mul]
    exact sum_mem fun c hc => Finset.HasAntidiagonal.mem_antidiagonal.1 hc ▸ GeneratorDegreeSubgroup.mul (a _) (b _)
theorem noe (h : Γ.Finite) (h' : U.Finite) : IsNoetherianRing (ReesSubring Γ U) :=
  is_noetherian_subring_closure _ (((h.image _).insert _).union (h'.image _))

theorem exists_common_multiple_forall {ι : Type} [Finite ι] (Q : ι → ℕ → Prop) (hm : ∀ i N K, Q i N → Q i (K * N)) (h : ∀ i, ∃ N ≠ 0, Q i N) :
    ∃ N ≠ 0, ∀ i, Q i N := by
  classical
  haveI := Fintype.ofFinite ι
  choose N a b using h
  refine ⟨∏ i, N i, Finset.prod_ne_zero_iff.2 fun i _ => a i, fun i => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  exact hm _ _ _ (b i)

theorem tors {L W : Type} [CommRing L] [AddCommGroup W] [Module L W] [IsNoetherianRing L] {Z E : Submodule L W} (h : FinQ Z E) :
    ∃ M ≠ 0, ∀ k : ℕ, k ≠ 0 → k.Coprime M → ∀ z ∈ Z, k • z ∈ E → z ∈ E := by
  let Q : Submodule L W :=
    { carrier := {z | ∃ k : ℕ, k ≠ 0 ∧ k • z ∈ E}
      zero_mem' := ⟨1, by simp⟩
      smul_mem' := fun c z ⟨k, a, b⟩ => ⟨k, a, smul_comm c k z ▸ E.smul_mem c b⟩
      add_mem' := fun {x y} ⟨k, a, b⟩ ⟨l, c, d⟩ => ⟨k * l, mul_ne_zero a c, by
        rw [smul_add]
        exact add_mem (by rw [mul_comm, mul_smul]; exact nsmul_mem b _) (by rw [mul_smul]; exact nsmul_mem d _)⟩ }
  obtain ⟨S, a, b, c⟩ := h.pull LinearMap.id (Z ⊓ Q) (by simp)
  obtain ⟨r, z, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 a
  obtain ⟨M, h1, h2⟩ := exists_common_multiple_forall (fun i N => N • z i ∈ E) (fun i N K h => by rw [mul_smul]; exact nsmul_mem h _)
    fun i => (b (Submodule.subset_span ⟨i, rfl⟩)).2
  refine ⟨M, h1, fun k h3 h4 x hx h5 => ?_⟩
  have h6 : M • x ∈ E := by
    refine (c.trans (sup_le (b := _) (c := E.comap (M • LinearMap.id)) (Submodule.span_le.2 ?_) fun y hy => nsmul_mem hy.2 _)) ⟨hx, k, h3, h5⟩
    rintro _ ⟨i, rfl⟩
    exact h2 i
  obtain ⟨u, w, e⟩ := Nat.isCoprime_iff_coprime.2 h4
  have := add_mem (zsmul_mem h5 u) (zsmul_mem h6 w)
  rwa [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, e, one_smul] at this

theorem gr (h : Γ.Finite) (h' : U.Finite) : ∃ M ≠ 0, ∀ k : ℕ, k ≠ 0 → k.Coprime M → ∀ D, ∀ b ∈ Subring.closure (U ∪ Γ),
    k • b ∈ GeneratorDegreeSubgroup Γ U D → b ∈ GeneratorDegreeSubgroup Γ U D := by
  haveI := noe h h'
  obtain ⟨M, h1, h2⟩ := tors (L := ReesSubring Γ U) (Z := ⊤) (E := Ideal.span {⟨X, mono_Re GeneratorDegreeSubgroup.one⟩}) ⟨⊤, Module.Finite.fg_top, le_sup_left⟩
  refine ⟨M, h1, fun k h3 h4 D b hb h5 => ?_⟩
  obtain ⟨E, hE⟩ := GeneratorDegreeSubgroup.ex hb
  induction E with
  | zero => exact GeneratorDegreeSubgroup.up hE (Nat.zero_le _)
  | succ E ih =>
    by_cases e : E + 1 ≤ D
    · exact GeneratorDegreeSubgroup.up hE e
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (h2 k h3 h4 ⟨_, mono_Re hE⟩ trivial (Ideal.mem_span_singleton'.2
      ⟨⟨_, mono_Re (GeneratorDegreeSubgroup.up h5 (E := E) (by omega))⟩, Subtype.ext ((monomial_mul_X _ _).trans (map_nsmul _ _ _))⟩))
    have := congrArg (fun p : ReesSubring Γ U => p.1.coeff (E + 1)) hc
    simp only [Subring.coe_mul, coeff_mul_X, coeff_monomial_same] at this
    exact ih (this ▸ mem_Re.1 c.2 E)
end

variable {A κ v : Type} [CommRing A] [Fintype κ] [LinearOrder κ] {n g : ℕ} {Z : Dat A n g κ} {γ : v → A} {O : Set A}
abbrev ChartFiltration (Z : Dat A n g κ) (γ : v → A) (O : Set A) (s : Set κ) := GeneratorDegreeSubgroup (Set.range γ) (O ∪ us Z s)
def FilteredCochainCondition (Z : Dat A n g κ) (γ : v → A) (O : Set A) (r D : ℕ) (f : Finset κ → A) : Prop :=
  ∀ s : Finset κ, f s ∈ ChartFiltration Z γ O s D ∧ (s.card ≠ r ∨ s = ∅ → f s = 0)
omit [LinearOrder κ] in
theorem FilteredDatumConditions.B' (h : FilteredDatumConditions Z γ O) (s) : Z.B s = Subring.closure (O ∪ us Z s ∪ Set.range γ) := by
  rw [h.B, Set.union_assoc, Set.union_comm (us Z s)]
omit [LinearOrder κ] in
theorem FilteredDatumConditions.mem_chartRing_of_mem_chartFiltration (h : FilteredDatumConditions Z γ O) {s D x} (hx : x ∈ ChartFiltration Z γ O s D) : x ∈ Z.B s :=
  GeneratorDegreeSubgroup.mem _ hx (fun _ a => h.B' s ▸ Subring.subset_closure (.inr a)) fun _ a => h.B' s ▸ Subring.subset_closure (.inl a)

theorem FilteredDatumConditions.sys (h : FilteredDatumConditions Z γ O) : ∃ M : Finset κ → Submodule (ReesSubring (Set.range γ) O) A[X], (∀ r, HasFiniteCechGroup M r) ∧
    ∀ r G, G ∈ P.Co M r ↔ ∀ e, FilteredCochainCondition Z γ O r e fun s => (G s).coeff e := by
  haveI := h.fin.2
  haveI := noe (Set.finite_range γ) h.fin.1
  obtain ⟨o⟩ := h.rules.coc.1
  let x : κ → A[X]ˣ := fun j => Units.map (C : A →+* A[X]).toMonoidHom ⟨Z.u o j, Z.u j o, h.inv _ _, h.inv _ _⟩
  have e1 : ∀ s, chB (ReesSubring (Set.range γ) O) (P.uu x) s = ReesSubring (Set.range γ) (O ∪ us Z s) := by
    intro s
    rw [chB, ReesSubring, Subring.closure_union, Subring.closure_eq, ← Subring.closure_union, ReesSubring, Set.image_union, Set.union_assoc]
    have : ∀ i j, P.uu x i j = C (Z.u i j) := fun i j => by
      rw [← h.rules.coc.2.2 i o j, mul_comm, map_mul]; rfl
    congr 3
    ext p
    simp only [this]
    exact ⟨fun ⟨i, a, j, b⟩ => ⟨_, ⟨i, a, j, rfl⟩, b.symm⟩, fun ⟨_, ⟨i, a, j, rfl⟩, b⟩ => ⟨i, a, j, b.symm⟩⟩
  refine ⟨_, twistedGenerators_hasFiniteCechGroup x (fun _ : Unit => (1 : A[X])) 0, fun r G => ?_⟩
  rw [mem_Co]
  refine (forall_congr' fun s => ?_).trans forall_comm
  rw [mem_twistedModule_iff_mem_span, e1, forall_and, ← mem_Re]
  simp only [Polynomial.ext_iff (p := G s), coeff_zero]
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp only [Finset.coe_empty, Set.mem_empty_iff_false, false_and, exists_false, Set.setOf_false, Submodule.span_empty,
      Submodule.mem_bot, or_true, true_imp_iff]
    exact ⟨fun a => by simp [a.1], fun a => ⟨Polynomial.ext a.2, fun _ => a.2⟩⟩
  · have : {w : A[X] | ∃ i ∈ (s : Set κ), ∃ a : Unit, w = (x i ^ (0 : Unit → ℤ) a) • (1 : A[X])} = {1} := by
      ext w
      obtain ⟨i, hi⟩ := hs
      simpa using fun _ => ⟨i, hi⟩
    rw [this, Submodule.mem_span_singleton]
    simp only [hs.ne_empty, or_false]
    exact and_congr ⟨fun ⟨a, b⟩ => b ▸ (by simp [Subring.smul_def]), fun a => ⟨⟨_, a⟩, by simp [Subring.smul_def]⟩⟩ forall_comm

omit [Fintype κ] in
theorem FilteredCochainCondition.dd {r D f} (hf : FilteredCochainCondition Z γ O r D f) : FilteredCochainCondition Z γ O (r + 1) D (P.dd f) := fun s =>
  ⟨sum_mem fun j _ => zsmul_mem (GeneratorDegreeSubgroup.mono (hf _).1 le_rfl (Set.union_subset_union_right _ (chartCoordinates_mono _ (by simp))) le_rfl) _,
    fun e => coboundary_eq_zero_of_card_ne (fun s e => (hf s).2 (.inl e)) s (e.elim id fun e => by simp [e])⟩
omit [Fintype κ] in
theorem coboundary_nsmul (k : ℕ) (f : Finset κ → A) : P.dd (k • f) = k • P.dd f := map_nsmul (dL ℤ) k f
def CombinationSubgroup (γ : v → A) (O : Set A) (T : Set (Finset κ → A)) (D : ℕ) : AddSubgroup (Finset κ → A) :=
  AddSubgroup.closure {w | ∃ a ∈ GeneratorDegreeSubgroup (Set.range γ) O D, ∃ z ∈ T, w = a • z}

omit [Fintype κ] in
theorem cechCoboundary_coeff (e) (G : Finset κ → A[X]) : P.dd (fun s => (G s).coeff e) = fun s => (P.dd G s).coeff e :=
  coboundary_map_addMonoidHom (lcoeff A e).toAddMonoidHom G
omit [Fintype κ] in
theorem cechCoboundary_monomial (D) (f : Finset κ → A) : P.dd (fun s => monomial D (f s)) = fun s => monomial D (P.dd f s) := by
  funext s
  simp only [P.dd, map_sum, map_zsmul]
omit [Fintype κ] [LinearOrder κ] in
theorem FilteredCochainCondition.mo {r D f} (a : FilteredCochainCondition Z γ O r D f) (e) : FilteredCochainCondition Z γ O r e fun s => (monomial D (f s)).coeff e :=
  fun s => ⟨coeff_monomial_mem_degreeSubgroup (a s).1 e, fun b => by simp [(a s).2 b]⟩

theorem FilteredDatumConditions.core1 (h : FilteredDatumConditions Z γ O) (r : ℕ) : ∃ M ≠ 0, ∀ k : ℕ, k ≠ 0 → k.Coprime M → ∀ D f, FilteredCochainCondition Z γ O r D f →
    (∀ s : Finset κ, ∃ b ∈ Z.B s, P.dd f s = k • b) → ∃ f2, FilteredCochainCondition Z γ O r D f2 ∧ P.dd (f - k • f2) = 0 := by
  haveI := h.fin.2
  haveI := noe (Set.finite_range γ) h.fin.1
  obtain ⟨M, hF, hM⟩ := h.sys
  obtain ⟨M1, a1, b1⟩ := tors (hF r)
  obtain ⟨M2, a2, b2⟩ := exists_common_multiple_forall (fun (s : Finset κ) M => ∀ k : ℕ, k ≠ 0 → k.Coprime M → ∀ D, ∀ b ∈ Z.B s, k • b ∈ ChartFiltration Z γ O s D → b ∈ ChartFiltration Z γ O s D)
    (fun s N K a k b c => a k b c.coprime_mul_left_right) fun s => by
      rw [h.B']
      exact gr (Set.finite_range γ) (h.fin.1.union
        ((Set.finite_range fun w : κ × κ => Z.u w.1 w.2).subset fun _ ⟨i, _, j, e⟩ => ⟨(i, j), e.symm⟩))
  refine ⟨M1 * M2, mul_ne_zero a1 a2, fun k k0 kc D f hf hd => ?_⟩
  choose β β1 β2 using hd
  have β3 : P.dd f = k • β := funext β2
  have tf : ∀ x : A, k • x = 0 → x = 0 := fun x e => h.tf k k0 x (by rwa [← nsmul_eq_mul])
  have β4 : FilteredCochainCondition Z γ O (r + 1) D β := fun s =>
    ⟨b2 s k k0 kc.coprime_mul_left_right D _ (β1 s) (by rw [← β2]; exact (hf.dd s).1), fun e => tf _ (by rw [← β2]; exact (hf.dd s).2 e)⟩
  have β5 : P.dd β = 0 := funext fun s => tf _ (congrFun (show k • P.dd β = 0 by rw [← coboundary_nsmul, ← β3, coboundary_coboundary_eq_zero]) s)
  have β6 : P.dd (fun s => monomial D (β s)) = 0 := by rw [cechCoboundary_monomial, β5]; funext s; simp
  have β7 : P.dd (fun s => monomial D (f s)) = k • fun s => monomial D (β s) := by
    rw [cechCoboundary_monomial, β3]; funext s; exact map_nsmul (monomial D) k (β s)
  obtain ⟨H, h1, h2⟩ := b1 k k0 kc.coprime_mul_right_right _ (Submodule.mem_inf.2 ⟨(hM _ _).2 β4.mo, LinearMap.mem_ker.2 β6⟩)
    (Submodule.mem_map.2 ⟨_, (hM _ _).2 hf.mo, β7⟩)
  rw [coboundaryLinear_apply] at h2
  refine ⟨_, (hM _ _).1 h1 D, ?_⟩
  rw [coboundary_sub₃, coboundary_nsmul, cechCoboundary_coeff, h2, β3]
  simp

theorem FilteredDatumConditions.core2 (h : FilteredDatumConditions Z γ O) (r : ℕ) : ∃ T : Set (Finset κ → A), T.Finite ∧ (∀ z ∈ T, P.dd z = 0 ∧ ∃ e, FilteredCochainCondition Z γ O (r + 1) e z) ∧
    ∀ D f, FilteredCochainCondition Z γ O (r + 1) D f → P.dd f = 0 → ∃ w ∈ CombinationSubgroup γ O T D, ∃ f1, FilteredCochainCondition Z γ O r D f1 ∧ f = w + P.dd f1 := by
  haveI := h.fin.2
  haveI := noe (Set.finite_range γ) h.fin.1
  obtain ⟨M, hF, hM⟩ := h.sys
  obtain ⟨S, a, b, c⟩ := (hF r).pull LinearMap.id _ (Submodule.map_id _).le
  obtain ⟨N, z, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 a
  refine ⟨⋃ i, Set.range fun e s => (z i s).coeff e, Set.finite_iUnion fun i => ?_, ?_, fun D f hf h5 => ?_⟩
  · refine (Set.Finite.pi' fun s => (z i s).coeffs.finite_toSet.insert 0).subset ?_
    rintro _ ⟨e, rfl⟩ s
    by_cases e0 : (z i s).coeff e = 0
    exacts [.inl e0, .inr (coeff_mem_coeffs e0)]
  · simp only [Set.mem_iUnion]
    rintro _ ⟨i, e, rfl⟩
    obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 (b (Submodule.subset_span ⟨i, rfl⟩))
    rw [LinearMap.mem_ker, coboundaryLinear_apply] at h2
    exact ⟨by rw [cechCoboundary_coeff, h2]; funext s; simp, e, (hM _ _).1 h1 e⟩
  have β6 : P.dd (fun s => monomial D (f s)) = 0 := by rw [cechCoboundary_monomial, h5]; funext s; simp
  obtain ⟨y, hy, w, hw, e⟩ := Submodule.mem_sup.1 (c (Submodule.mem_inf.2 ⟨(hM _ _).2 hf.mo, LinearMap.mem_ker.2 β6⟩))
  obtain ⟨G, g1, g2⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 (Submodule.mem_inf.1 hw).2)
  rw [coboundaryLinear_apply, LinearMap.id_apply] at g2
  obtain ⟨ρ, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hy
  refine ⟨fun s => ((∑ i, ρ i • z i) s).coeff D, ?_, _, (hM _ _).1 g1 D, ?_⟩
  · have : (fun s => ((∑ i, ρ i • z i) s).coeff D) =
        ∑ i, ∑ c ∈ Finset.HasAntidiagonal.antidiagonal D, (ρ i).1.coeff c.1 • fun s => (z i s).coeff c.2 := by
      funext s
      simp [Subring.smul_def, coeff_mul]
    rw [this]
    exact sum_mem fun i _ => sum_mem fun c hc => AddSubgroup.subset_closure ⟨_, GeneratorDegreeSubgroup.up (mem_Re.1 (ρ i).2 _)
      (Nat.le.intro (Finset.HasAntidiagonal.mem_antidiagonal.1 hc)), _, Set.mem_iUnion.2 ⟨i, _, rfl⟩, rfl⟩
  · rw [cechCoboundary_coeff, g2]
    funext s
    have := congrArg (fun F => (F s).coeff D) e
    simp only [coeff_monomial_same, Pi.add_apply, coeff_add] at this
    exact this.symm

end MumfordTateTateForms.LG.LevelRing.T
