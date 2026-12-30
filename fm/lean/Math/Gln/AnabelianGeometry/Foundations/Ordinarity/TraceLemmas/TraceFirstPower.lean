import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.ValueStatements
import Gln.AnabelianGeometry.Foundations.Ordinarity.Automorphisms.CanonicalClassInvariant
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.RiemannRochSpace

universe u

namespace PadicSections
namespace O
open PadicSections.B PadicSections.Y

section
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

private lemma sd_nonneg (S : Finset (HPlace k F)) (V : HPlace k F) : 0 ≤ ReducedDivisorOfFinset₃ S V := by
  classical
  unfold ReducedDivisorOfFinset₃
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_nonneg fun W _ => by
    rw [Finsupp.single_apply]; split_ifs <;> norm_num

private lemma sd_single (S : Finset (HPlace k F)) (x : HPlace k F) (hx : x ∈ S) :
    Finsupp.single x (1 : ℤ) ≤ ReducedDivisorOfFinset₃ S := by
  classical
  intro V
  unfold ReducedDivisorOfFinset₃
  rw [Finsupp.finsetSum_apply]
  by_cases h : x = V
  · subst h
    rw [Finset.sum_eq_single x (fun W _ hW => by rw [Finsupp.single_apply, if_neg hW])
      (fun h' => absurd hx h')]
  · rw [Finsupp.single_apply, if_neg h]
    exact Finset.sum_nonneg fun W _ => by
      rw [Finsupp.single_apply]; split_ifs <;> norm_num

private lemma R_mono (S : Finset (HPlace k F)) {a b : ℕ} {f : F}
    (hf : InL ((a : ℤ) • ReducedDivisorOfFinset₃ S) f) (hab : a ≤ b) : InL ((b : ℤ) • ReducedDivisorOfFinset₃ S) f := by
  refine inL_mono_divisor₄ (fun V => ?_) hf
  simp only [Finsupp.smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hab) (sd_nonneg S V)

private lemma R_mul (S : Finset (HPlace k F)) {a b : ℕ} {f g : F}
    (hf : InL ((a : ℤ) • ReducedDivisorOfFinset₃ S) f) (hg : InL ((b : ℤ) • ReducedDivisorOfFinset₃ S) g) :
    InL (((a + b : ℕ) : ℤ) • ReducedDivisorOfFinset₃ S) (f * g) := by
  have := inL_add_mul₄ hf hg
  rwa [← add_smul, ← Nat.cast_add] at this

private lemma R_add {E : HDiv k F} {f g : F} (hf : InL E f) (hg : InL E g) : InL E (f + g) :=
  fun V t ht => (Valuation.map_add _ _ _).trans (max_le (hf V t ht) (hg V t ht))

private lemma R_zero (E : HDiv k F) : InL E (0 : F) := fun V t _ => by
  rw [map_zero]; exact zero_le

private lemma R_alg {E : HDiv k F} (c : k) {f : F} (hf : InL E f) :
    InL E (algebraMap k F c * f) := fun V t ht => by
  rw [map_mul]
  have hc : V.1.valuation (algebraMap k F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  exact (mul_le_of_le_one_left' hc).trans (hf V t ht)

private lemma R_one (S : Finset (HPlace k F)) (a : ℕ) : InL ((a : ℤ) • ReducedDivisorOfFinset₃ S) (1 : F) :=
  inL_one_of_effective₂ fun V => by
    simp only [Finsupp.smul_apply, smul_eq_mul]
    exact mul_nonneg (by positivity) (sd_nonneg S V)

private lemma R_pow (S : Finset (HPlace k F)) {a : ℕ} {f : F}
    (hf : InL ((a : ℤ) • ReducedDivisorOfFinset₃ S) f) : ∀ n : ℕ, InL (((n * a : ℕ) : ℤ) • ReducedDivisorOfFinset₃ S) (f ^ n)
  | 0 => by simpa using R_one S 0
  | n + 1 => by
    have := R_mul S (R_pow S hf n) hf
    rw [pow_succ]
    convert this using 3
    ring

private lemma R_inv (σ : ConstantPreservingAut₃ k F) (S : Finset (HPlace k F)) (hS : ∀ V ∈ S, HPlace.push σ V = V)
    {a : ℕ} {c : F} (hc : InL ((a : ℤ) • ReducedDivisorOfFinset₃ S) c) : InL ((a : ℤ) • ReducedDivisorOfFinset₃ S) (σ.σ.symm c) := by
  have h := inL_push_map (ConstantPreservingAut₃.inv σ) hc
  have e : HDiv.push (ConstantPreservingAut₃.inv σ) (ReducedDivisorOfFinset₃ S) = ReducedDivisorOfFinset₃ S := by
    unfold ReducedDivisorOfFinset₃
    rw [map_sum]
    refine Finset.sum_congr rfl fun V hV => ?_
    have hV' : HPlace.push (ConstantPreservingAut₃.inv σ) V = V := by
      conv_lhs => rw [← hS V hV]
      exact HPlace.inv_push σ V
    simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single, hV']
  rw [map_zsmul, e] at h
  exact h

end

section
variable {K M : Type u} [Field K] [AddCommGroup M] [Module K M]

private lemma sup_top (Wt A : Submodule K M) {ι : Type u} (S : Finset ι) (B : ι → Submodule K M)
    (hA : A ≤ Wt) (hB : ∀ i ∈ S, B i ≤ Wt) (h : Wt = A ⊔ ⨆ i ∈ S, B i) :
    A.comap Wt.subtype ⊔ ⨆ i ∈ S, (B i).comap Wt.subtype = ⊤ := by
  apply Submodule.map_injective_of_injective Wt.injective_subtype
  rw [Submodule.map_sup, Submodule.map_iSup, Submodule.map_subtype_top,
    Submodule.map_comap_subtype, inf_eq_right.2 hA]
  have e : ∀ i, Submodule.map Wt.subtype (⨆ (_ : i ∈ S), (B i).comap Wt.subtype) =
      ⨆ (_ : i ∈ S), B i := fun i => by
    rw [Submodule.map_iSup]
    exact iSup_congr fun hi => by rw [Submodule.map_comap_subtype, inf_eq_right.2 (hB i hi)]
  rw [iSup_congr e]
  exact h.symm

private lemma tr_restrict (Wt A : Submodule K M) (hA : A ≤ Wt) (U : Wt →ₗ[K] Wt)
    (hU : ∀ w ∈ A.comap Wt.subtype, U w ∈ A.comap Wt.subtype) (L0 : A →ₗ[K] A)
    (hL : ∀ (ω : M) (hω : ω ∈ A), (L0 ⟨ω, hω⟩ : M) = (U ⟨ω, hA hω⟩ : M)) :
    LinearMap.trace K A L0 = LinearMap.trace K _ (U.restrict hU) := by
  rw [← LinearMap.trace_conj' (U.restrict hU) (Submodule.comapSubtypeEquivOfLe hA)]
  congr 1
  ext y
  simp [LinearEquiv.conj_apply, LinearMap.restrict_apply]
  exact hL y.1 y.2

end

section
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

private lemma tr_eq (U : KaehlerDifferential k F → KaehlerDifferential k F) (E : HDiv k F)
    (L : BoundedPoleForms k F E →ₗ[k] BoundedPoleForms k F E) (hL : ∀ ω, (L ω : KaehlerDifferential k F) = U ω) :
    DifferentialSpaceTrace U E = LinearMap.trace k (BoundedPoleForms k F E) L := by
  classical
  have h : ∃ L : BoundedPoleForms k F E →ₗ[k] BoundedPoleForms k F E, ∀ ω, (L ω : KaehlerDifferential k F) = U ω :=
    ⟨L, hL⟩
  unfold DifferentialSpaceTrace
  rw [dif_pos h]
  congr 1
  ext ω
  rw [h.choose_spec ω, hL ω]

end

section
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

private noncomputable def Tr (C P : KaehlerDifferential k F →+ KaehlerDifferential k F) (s : ℕ) (a : F)
    (D : HDiv k F) (S : Finset (HPlace k F)) (j : ℕ) (x : F) : k :=
  DifferentialSpaceTrace (fun ω => TwistedCartierOperator C P s a (x • ω)) (D + (j : ℤ) • ReducedDivisorOfFinset₃ S)

end

theorem traceFormulaFirstPowerOfStages_holds (q : ℕ) : TraceFormulaFirstPowerOfStages.{u} q := by
  intro hCart hRR hDeg1 hPD hNull hSep hH0 hLin hPsW hTS hTK hTL hTU hRes hW1 hReducedTowerOverConstants₂
  intro k F _ _ _ _ _ hq hk hF g hg hg2 hgq m C P hC hP S hS D a ha hdiv hDS hdeg hprin
  have hSfix : ∀ V ∈ S, HPlace.push m.pi V = V := fun V hV => (hS V).1 hV
  have hQ : 0 < m.Q := pow_pos hq.pos _
  obtain ⟨n, b, c, hb, hc, hsum⟩ := hTU k F hq hk hF g hg hg2 hgq m hPD hCart hNull hSep S hS
  unfold IsRegularOffDivisor at hb hc
  choose nb hnb using hb
  choose nc hnc using hc
  set n0 := ∑ i, nb i + ∑ i, nc i with hn0
  have hb0 : ∀ i, InL ((n0 : ℤ) • ReducedDivisorOfFinset₃ S) (b i) := fun i => R_mono S (hnb i)
    ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (Nat.le_add_right _ _))
  have hc0 : ∀ i, InL ((n0 : ℤ) • ReducedDivisorOfFinset₃ S) (c i) := fun i => R_mono S (hnc i)
    ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (Nat.le_add_left _ _))
  set R := m.Q * n0 with hR
  set N := n0 + R + n0 with hN
  have hPhc : ∀ i, InL ((R : ℤ) • ReducedDivisorOfFinset₃ S) (m.InverseAutPow (c i)) := fun i => by
    unfold FrobeniusModel.InverseAutPow
    exact R_pow S (R_inv m.pi S hSfix (hc0 i)) m.Q
  have hx1 : ∀ i, InL ((N : ℤ) • ReducedDivisorOfFinset₃ S) (b i * m.InverseAutPow (c i)) := fun i =>
    R_mono S (R_mul S (hb0 i) (hPhc i)) (by omega)
  have hx2 : ∀ i, InL ((N : ℤ) • ReducedDivisorOfFinset₃ S) (b i * c i) := fun i =>
    R_mono S (R_mul S (hb0 i) (hc0 i)) (by omega)
  choose j0 hj0 using fun i =>
    hTK k F hq hk hF g hg hg2 hgq m hCart hRR hH0 hLin hPsW C P hC hP S hS D a ha hdiv hDS n0 (b i) (c i) (hb0 i) (hc0 i)
  set J := N + 1 + ∑ i, j0 i with hJ
  have hJN : N + 1 ≤ J := Nat.le_add_right _ _
  have hadd : ∀ x y, InL ((N : ℤ) • ReducedDivisorOfFinset₃ S) x → InL ((N : ℤ) • ReducedDivisorOfFinset₃ S) y →
      Tr C P m.s a D S J (x + y) = Tr C P m.s a D S J x + Tr C P m.s a D S J y :=
    fun x y hx hy => (hTL k F hq hk hF g hg hg2 hgq m hCart hRR hH0 hLin hPsW C P hC hP S hS D a ha hdiv hDS N x y hx hy J hJN).1
  have hsmul : ∀ x, InL ((N : ℤ) • ReducedDivisorOfFinset₃ S) x → ∀ e : k,
      Tr C P m.s a D S J (algebraMap k F e * x) = e * Tr C P m.s a D S J x :=
    fun x hx => (hTL k F hq hk hF g hg hg2 hgq m hCart hRR hH0 hLin hPsW C P hC hP S hS D a ha hdiv hDS N x x hx hx J hJN).2
  have hkill : ∀ i, Tr C P m.s a D S J (b i * m.InverseAutPow (c i)) = Tr C P m.s a D S J (b i * c i) :=
    fun i => hj0 i J ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (Nat.le_add_left _ _))
  have hf : ∀ i, InL ((N : ℤ) • ReducedDivisorOfFinset₃ S) (b i * (m.InverseAutPow (c i) - c i)) ∧
      Tr C P m.s a D S J (b i * (m.InverseAutPow (c i) - c i)) = 0 := fun i => by
    have e : b i * (m.InverseAutPow (c i) - c i) = b i * m.InverseAutPow (c i) + algebraMap k F (-1) * (b i * c i) := by
      rw [map_neg, map_one]; ring
    rw [e]
    refine ⟨R_add (hx1 i) (R_alg _ (hx2 i)), ?_⟩
    rw [hadd _ _ (hx1 i) (R_alg _ (hx2 i)), hsmul _ (hx2 i), hkill i]
    ring
  have h0 : Tr C P m.s a D S J 0 = 0 := by
    have e : (0 : F) = algebraMap k F 0 * 1 := by simp
    rw [e, hsmul 1 (R_one S N), zero_mul]
  have key : ∀ s : Finset (Fin n), InL ((N : ℤ) • ReducedDivisorOfFinset₃ S) (∑ i ∈ s, b i * (m.InverseAutPow (c i) - c i)) ∧
      Tr C P m.s a D S J (∑ i ∈ s, b i * (m.InverseAutPow (c i) - c i)) = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using ⟨R_zero _, h0⟩
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      refine ⟨R_add (hf i).1 ih.1, ?_⟩
      rw [hadd _ _ (hf i).1 ih.1, (hf i).2, ih.2, add_zero]
  have hT1 : Tr C P m.s a D S J 1 = 0 := by
    rw [← hsum]; exact (key Finset.univ).2
  have hdesc : ∀ j, 1 ≤ j → Tr C P m.s a D S j 1 = Tr C P m.s a D S 1 1 := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      exact (show Tr C P m.s a D S (j + 1) 1 = Tr C P m.s a D S j 1 from
        hTS k F hq hk hF g hg hg2 hgq m hCart hRR hH0 hLin hPsW C P hC hP S hS D a ha hdiv hDS 0 1
          (R_one S 0) j (by omega)).trans ih
  have hz : DifferentialSpaceTrace (TwistedCartierOperator C P m.s a) (D + ReducedDivisorOfFinset₃ S) = 0 := by
    have h := (hdesc J (by omega)).symm.trans hT1
    unfold Tr at h
    simpa using h
  have hmap1 : ∀ ω ∈ BoundedPoleForms k F (D + ReducedDivisorOfFinset₃ S), TwistedCartierOperator C P m.s a ω ∈ BoundedPoleForms k F (D + ReducedDivisorOfFinset₃ S) := by
    intro ω hω
    have h := hPsW k F hq hk hF g hg hg2 hgq m hCart C P hC hP S hS D a ha hdiv hDS 0 1 (R_one S 0) 1 ω
      (by simpa using hω)
    rw [show (1 + 0 + m.Q - 1) / m.Q = 1 by
      rw [show 1 + 0 + m.Q - 1 = m.Q by omega]; exact Nat.div_self hQ] at h
    simpa using h
  have hmap0 : ∀ ω ∈ BoundedPoleForms k F D, TwistedCartierOperator C P m.s a ω ∈ BoundedPoleForms k F D := by
    intro ω hω
    have h := hPsW k F hq hk hF g hg hg2 hgq m hCart C P hC hP S hS D a ha hdiv hDS 0 1 (R_one S 0) 0 ω
      (by simpa using hω)
    rw [show (0 + 0 + m.Q - 1) / m.Q = 0 from Nat.div_eq_of_lt (by omega)] at h
    simpa using h
  obtain ⟨L1, hL1⟩ := hLin k F hq hk hF g hg hg2 hgq m C P a (D + ReducedDivisorOfFinset₃ S) hC hP hmap1
  obtain ⟨L0, hL0⟩ := hLin k F hq hk hF g hg hg2 hgq m C P a D hC hP hmap0
  have : FiniteDimensional k (BoundedPoleForms k F (D + ReducedDivisorOfFinset₃ S)) := (hRR k F hq hk hF g hg hg2 hgq m _).1
  obtain ⟨hW1a, hW1b, hW1c⟩ := hW1 k F hq hk hF g hg hg2 hgq m hRR hDeg1 hPD S D hdeg hprin hDS
  have hmono := (hH0 k F hq hk hF g hg hg2 hgq m hCart).1
  have hle0 : BoundedPoleForms k F D ≤ BoundedPoleForms k F (D + ReducedDivisorOfFinset₃ S) :=
    hmono _ _ (le_add_of_nonneg_right (by intro V; simpa using sd_nonneg S V))
  have hlex : ∀ x ∈ S, BoundedPoleForms k F (D + Finsupp.single x 1) ≤ BoundedPoleForms k F (D + ReducedDivisorOfFinset₃ S) :=
    fun x hx => hmono _ _ ((add_le_add_iff_left D).2 (sd_single S x hx))
  have hD0x : ∀ x ∈ S, BoundedPoleForms k F D ≤ BoundedPoleForms k F (D + Finsupp.single x 1) := fun x _ =>
    hmono _ _ (le_add_of_nonneg_right (by
      classical
      intro V; simp only [Finsupp.coe_zero, Pi.zero_apply]
      rw [Finsupp.single_apply]; split_ifs <;> norm_num))
  have hU0 : ∀ w ∈ (BoundedPoleForms k F D).comap (BoundedPoleForms k F (D + ReducedDivisorOfFinset₃ S)).subtype,
      L1 w ∈ (BoundedPoleForms k F D).comap (BoundedPoleForms k F (D + ReducedDivisorOfFinset₃ S)).subtype := by
    intro w hw
    simp only [Submodule.mem_comap, Submodule.subtype_apply] at hw ⊢
    rw [hL1]; exact hmap0 _ hw
  have hfr : ∀ A (hA : A ≤ BoundedPoleForms k F (D + ReducedDivisorOfFinset₃ S)),
      Module.finrank k (A.comap (BoundedPoleForms k F (D + ReducedDivisorOfFinset₃ S)).subtype) = Module.finrank k A :=
    fun A hA => (Submodule.comapSubtypeEquivOfLe hA).finrank_eq
  have hRT := hReducedTowerOverConstants₂ k (BoundedPoleForms k F (D + ReducedDivisorOfFinset₃ S)) (HPlace k F)
    ((BoundedPoleForms k F D).comap (BoundedPoleForms k F (D + ReducedDivisorOfFinset₃ S)).subtype) S
    (fun x => (BoundedPoleForms k F (D + Finsupp.single x 1)).comap (BoundedPoleForms k F (D + ReducedDivisorOfFinset₃ S)).subtype)
    (fun x => PlaceValue₂ x a) L1 hU0
    (fun x hx => Submodule.comap_mono (hD0x x hx))
    (fun x hx => by rw [hfr _ (hlex x hx), hfr _ hle0]; exact hW1a x hx)
    (sup_top _ _ S _ hle0 hlex hW1c)
    (by rw [hfr _ hle0]; exact hW1b)
    (fun x hx w hw => by
      simp only [Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub,
        Submodule.coe_smul] at hw ⊢
      rw [hL1]; exact hRes k F hq hk hF g hg hg2 hgq m hCart C P hC hP S hS D a ha hdiv hDS x hx _ hw)
  rw [tr_eq _ _ L0 hL0, tr_restrict _ _ hle0 L1 hU0 L0 (fun ω hω => by rw [hL0, hL1])]
  rw [tr_eq _ _ L1 hL1] at hz
  rw [hz] at hRT
  linear_combination -hRT

end O
end PadicSections
