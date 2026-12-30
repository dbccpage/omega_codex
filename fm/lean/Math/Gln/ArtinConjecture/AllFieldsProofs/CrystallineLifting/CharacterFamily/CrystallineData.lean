import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CharacterFamily.UniversalCharacter

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
open IsLocalRing PeriodModule PeriodModule.UnitValueMap PeriodModule.ExpSeriesCongruence
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement
open ArtinAllFieldsProofs.CrystallinePath (H0 K0 IsChi IsUnr UnramifiedQuadraticBase)
open scoped Classical
noncomputable section
namespace ArtinAllFieldsProofs.CrystallineUnitCharacters
variable {p : ℕ} [Fact p.Prime]

theorem unitValue_mul₂ {E : PadicCoeffField p} (a b : (PadicHodge.OE E)ˣ) : unitValue (a * b) = unitValue a * unitValue b := by simp [unitValue]

theorem exists_residueDegree_of_isOpen₃ {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) : ∃ f, PeriodModule.RDx H f := by
  have sub : ∀ a b, EichlerShimuraIwahori.ResidueFieldDegreeDivides H a → EichlerShimuraIwahori.ResidueFieldDegreeDivides H b → b < a → EichlerShimuraIwahori.ResidueFieldDegreeDivides H (a - b) := by
    intro a b ha hb hlt
    refine ⟨by omega, fun x hx hn => ?_⟩
    have hyf : ∀ g ∈ H, g (x ^ p ^ (a - b)) = x ^ p ^ (a - b) := fun g hg => by rw [map_pow, hx g hg]
    have hyn : ‖x ^ p ^ (a - b)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hn
    have e1 := hb.2 _ hyf hyn
    have e2 := ha.2 x hx hn
    rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hlt.le] at e1
    rw [show x ^ p ^ (a - b) - x = -(x ^ p ^ a - x ^ p ^ (a - b)) + (x ^ p ^ a - x) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by rw [norm_neg]; exact e1) e2)
  obtain ⟨g, hg, f0, f00, hd⟩ := PhiModuleTheory.G.FrobeniusDegreeOpen.ex_deg_open hH
  have ex : ∃ f, EichlerShimuraIwahori.ResidueFieldDegreeDivides H f := ⟨f0, residueDegree_of_frobenius hg f00 hd⟩
  refine ⟨Nat.find ex, Nat.find_spec ex, fun f' hf' => ?_⟩
  induction f' using Nat.strong_induction_on with
  | _ f' ih =>
    rcases (Nat.find_min' ex hf').lt_or_eq with hlt | heq
    · have := ih (f' - Nat.find ex) (by have := (Nat.find_spec ex).1; omega) (sub _ _ hf' (Nat.find_spec ex) hlt)
      have e : f' = (f' - Nat.find ex) + Nat.find ex := by omega
      rw [e]; exact Nat.dvd_add this dvd_rfl
    · rw [heq]

theorem isResidueDegree_resDeg_of_isOpen (𝒦 : ArtinSoluble.L.PField p) (hop : IsOpen (𝒦.fixingSubgroup : Set (Γ p))) :
    PeriodModule.RDx 𝒦.fixingSubgroup (ArtinAllFields.EF.EveryFieldAutomorphy.resDeg 𝒦) := by
  obtain ⟨f, hf⟩ := exists_residueDegree_of_isOpen₃ hop
  obtain ⟨g, hg, hd⟩ := SemistableCompatibility.FrobeniusElementResidueDegree.frob_ex hop hf
  have key : ∀ s : Γ p, ∀ n, ArtinSoluble.L.HasDeg s n ↔ Deg s 0 n := fun s n =>
    ⟨fun h x hx => by simpa using h x hx, fun h x hx => by simpa using h x hx⟩
  suffices ArtinAllFields.EF.EveryFieldAutomorphy.resDeg 𝒦 = f by rw [this]; exact hf
  refine le_antisymm (Nat.sInf_le ⟨hf.1.1, g, hg, (key g f).2 hd⟩) (le_csInf ⟨f, hf.1.1, g, hg, (key g f).2 hd⟩ ?_)
  rintro n ⟨n0, s, hs, hsn⟩
  exact Nat.le_of_dvd n0 (hf.2 n (residueDegree_of_frobenius hs n0 ((key s n).1 hsn)))

theorem resDeg_even {C : ArtinAllFields.EF.Const p} {𝒦 : ArtinSoluble.L.PField p} (h : UnramifiedQuadraticBase C ≤ 𝒦)
    (hop : IsOpen (𝒦.fixingSubgroup : Set (Γ p))) : 2 ∣ ArtinAllFields.EF.EveryFieldAutomorphy.resDeg 𝒦 := by
  obtain ⟨g, hg, hd⟩ := SemistableCompatibility.FrobeniusElementResidueDegree.frob_ex hop (isResidueDegree_resDeg_of_isOpen 𝒦 hop)
  exact two_dvd (fix_le h) hg hd

theorem mem_H0_root (C : ArtinAllFields.EF.Const p) (δ : Γ p) : δ ∈ H0 p ↔ δ (C.B.j C.B.root) = C.B.j C.B.root := by
  rw [ArtinAllFieldsProofs.CrystallinePath.H0, ArtinAllFieldsProofs.CrystallinePath.k0_eq C]
  refine ⟨fun h => (IntermediateField.mem_fixingSubgroup_iff _ _).1 h _ (IntermediateField.mem_adjoin_simple_self _ _),
    fun h => (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_⟩
  refine IntermediateField.adjoin_induction (p := fun y _ => δ y = y) ℚ_[p] ?_ ?_ ?_ ?_ ?_ hx
  · rintro y rfl; exact h
  · exact fun y => δ.commutes y
  · intro a b _ _ ha hb; rw [map_add, ha, hb]
  · intro a _ ha; rw [map_inv₀, ha]
  · intro a b _ _ ha hb; rw [map_mul, ha, hb]

theorem unitValue_zpow₂ {E : PadicCoeffField p} (x : (PadicHodge.OE E)ˣ) (a : ℤ) : unitValue (x ^ a) = unitValue x ^ a :=
  (congrArg Units.val (map_zpow (Units.map (PadicHodge.OE E).val.toRingHom.toMonoidHom) x a)).trans
    (Units.val_zpow_eq_zpow_val _ _)

theorem unramified_value_prod {E : PadicCoeffField p} {H : Subgroup (Γ p)} {f : ℕ} (hop : IsOpen (H : Set (Γ p))) {ι : Type} (s : Finset ι)
    (v : ι → Γ p → (PadicHodge.OE E)ˣ) (z : ι → Qp p) (h : ∀ i ∈ s, IsUnramifiedCharWithValue₂ H f (v i) (z i)) :
    IsUnramifiedCharWithValue₂ H f (∏ i ∈ s, v i) (∏ i ∈ s, z i) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨isContinuousRep_of_norm_sub_one_le hop ?_ (fun a ha b hb => ?_) (fun k => ⟨⊤, isOpen_univ, fun g _ _ => ?_⟩), fun g _ _ => ?_, fun g _ _ => ?_⟩
    · simp [unitValue]
    · simp [unitValue]
    · simp [unitValue]
    · simp
    · simp [unitValue]
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    refine ⟨isContinuousRep_char_mul hop h1.1 h2.1, fun g hg hd => ?_, fun g hg hd => ?_⟩
    · rw [Pi.mul_apply, h1.2.1 g hg hd, h2.2.1 g hg hd, one_mul]
    · show unitValue (v a g * (∏ i ∈ s, v i) g) = _
      rw [unitValue_mul₂]
      exact congrArg₂ (· * ·) (h1.2.2 g hg hd) (h2.2.2 g hg hd)

variable {N : ℕ} (σ : Fin N ≃ Fin N) (last : Fin N)

def IndicesBelow (l : ℕ) : Finset (Fin N) := Finset.univ.filter fun m => m.val < l

def xe (l : ℕ) : ℕ := ∑ m ∈ IndicesBelow l, if σ m = last then 1 else 0

theorem Sl_succ (m : Fin N) : IndicesBelow (N := N) (m.val + 1) = insert m (IndicesBelow m.val) := by
  ext x; simp [IndicesBelow, Fin.ext_iff]; omega

theorem prod_zpow_sum {ι : Type} (s : Finset ι) {c : Qp p} (hc : c ≠ 0) (a : ι → ℤ) :
    ∏ i ∈ s, c ^ a i = c ^ ∑ i ∈ s, a i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, zpow_add₀ hc, ih]

theorem family (C : ArtinAllFields.EF.Const p) {𝒦 : ArtinSoluble.L.PField p} (h𝒦 : UnramifiedQuadraticBase C ≤ 𝒦)
    (hε : ∀ γ ∈ 𝒦.fixingSubgroup, ‖(PadicHodge.epsL γ : Qp p) - 1‖ ≤ ‖(p : Qp p)‖) (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E]
    (hE : UnramifiedQuadraticBase C ≤ E) (k : Fld) (P : Ideal Zb) (j : Qb →+* Qp p) (hI : PadicHodge.Ind j P) (hk : FiniteDimensional ℚ k)
    (hl : localGaloisComap j k P = 𝒦.fixingSubgroup) (ϖ : LocalLiftingRing.OE E) (hϖ : PeriodModule.IsIntegerUniformiser ϖ) (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (wS : A.R)
    (hw : algebraMap (LocalLiftingRing.OE E) A.R ϖ ∣ wS) (I : Type) (h : Fin N → ℤ) (z : I → Fin N → A.R)
    (hz : ∀ i m, algebraMap (LocalLiftingRing.OE E) A.R ϖ ∣ z i m - 1) {χ : Γ p → (Qp p)ˣ} (hχ : IsChi χ) :
    ∃ η : I → ℕ → G → A.Rˣ,
      (∀ i l, ∀ g ∈ loc k P, ∀ g' ∈ loc k P, η i l (g * g') = η i l g * η i l g') ∧
      (∀ i l, ∀ K : ℕ, ∃ M : Fld, FiniteDimensional ℚ M ∧ ∀ g ∈ loc k P, g ∈ Gal M →
        ((η i l g : A.Rˣ) : A.R) - 1 ∈ maximalIdeal A.R ^ K) ∧
      (∀ i l g, g ∈ loc k P → ((η i l g : A.Rˣ) : A.R) - 1 ∈ Ideal.span {algebraMap (LocalLiftingRing.OE E) A.R ϖ ^ 1}) ∧
      (∀ (d : A.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E) (D : A.R →ₗ[LocalLiftingRing.OE E] Qp p), DerAt d D → D wS = 0 →
        (∀ i l, ∀ g ∈ loc k P ⊓ Ine P, D ((η i l g : A.Rˣ) : A.R) = 0) ∧
        ((∀ i l, 1 ≤ l → l ≤ N → ∀ g ∈ loc k P, D ((η i l g : A.Rˣ) : A.R) = 0) → ∀ i m, D (z i m) = 0)) ∧
      ∀ (E' : PadicCoeffField p) (x : A.R →+* PadicHodge.OE E') (w : ℕ), E ≤ E' → FiniteDimensional ℚ_[p] E' → IsIdentityOnIntegers x →
        p ^ 2 - 1 ∣ w → ((x wS : PadicHodge.OE E') : Qp p) = w → ∀ i l,
        ∃ v : Γ p → (PadicHodge.OE E')ˣ,
          IsUnramifiedCharWithValue₂ 𝒦.fixingSubgroup (ArtinAllFields.EF.EveryFieldAutomorphy.resDeg 𝒦) v (∏ m ∈ IndicesBelow l, ((x (z i (σ m)) : PadicHodge.OE E') : Qp p)) ∧
          ∀ γ ∈ 𝒦.fixingSubgroup, ((x ((η i l (res j γ) : A.Rˣ) : A.R) : PadicHodge.OE E') : Qp p) =
            (PadicHodge.epsL γ : Qp p) ^ (∑ m ∈ IndicesBelow l, h (σ m)) * (χ γ : Qp p) ^ (w * xe σ last l) * unitValue (v γ) := by
  have hop : IsOpen (𝒦.fixingSubgroup : Set (Γ p)) := by rw [← hl]; exact ((PadicHodge.trans p).op P j k hI hk).1
  have hK0 : K0 p ≤ E := by rw [ArtinAllFieldsProofs.CrystallinePath.k0_eq C]; exact hE
  have hZ : ∀ i l, algebraMap (LocalLiftingRing.OE E) A.R ϖ ∣ (∏ m ∈ IndicesBelow l, z i (σ m)) - 1 := by
    intro i l
    induction IndicesBelow (N := N) l using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, show z i (σ a) * ∏ m ∈ s, z i (σ m) - 1 =
        (z i (σ a) - 1) * ∏ m ∈ s, z i (σ m) + ((∏ m ∈ s, z i (σ m)) - 1) by ring]
      exact dvd_add (dvd_mul_of_dvd_left (hz i _) _) ih
  have H1 := fun (i : I) (l : ℕ) => eta_one C hχ E hK0 k P j hI hk (by rw [hl]; exact fix_le h𝒦)
    (by rw [hl]; exact isResidueDegree_resDeg_of_isOpen 𝒦 hop) ϖ hϖ (by rw [hl]; exact hε) A wS hw (∑ m ∈ IndicesBelow l, h (σ m)) (xe σ last l)
    (∏ m ∈ IndicesBelow l, z i (σ m)) (hZ i l)
  choose η em ec es ed ep using H1
  refine ⟨η, em, ec, es, fun d D hD hw0 => ⟨fun i l => (ed i l d D hD hw0).1, fun hall i m => ?_⟩, ?_⟩
  · have hZ0 : ∀ l, l ≤ N → D (∏ a ∈ IndicesBelow l, z i (σ a)) = 0 := by
      intro l hlN
      rcases Nat.eq_zero_or_pos l with rfl | h0
      · have : IndicesBelow (N := N) 0 = ∅ := by simp [IndicesBelow]
        rw [this, Finset.prod_empty]; exact ExponentialUnitDerivation.der_one hD
      · exact (ed i l d D hD hw0).2 (hall i l h0 hlN)
    obtain ⟨a, rfl⟩ := σ.surjective m
    have h1 := hZ0 (a.val + 1) a.isLt
    rw [Sl_succ, Finset.prod_insert (by simp [IndicesBelow]), hD, hZ0 a.val a.isLt.le, mul_zero, zero_add] at h1
    refine (mul_eq_zero.1 h1).resolve_left fun h0 => ?_
    obtain ⟨c, hc⟩ := hZ i a.val
    have hm : 1 - (∏ b ∈ IndicesBelow a.val, z i (σ b)) ∈ maximalIdeal A.R := by
      rw [← neg_sub, hc]; exact neg_mem (Ideal.mul_mem_right _ _ (A.lam ϖ hϖ.1))
    have hu := ((IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ ((IsLocalRing.mem_maximalIdeal _).1 hm)))
    rw [sub_sub_cancel] at hu
    have hu2 := hu.map d
    exact not_isUnit_zero (by rwa [show d _ = 0 from Subtype.ext h0] at hu2)
  · intro E' x w h1 h2 h3 h4 h5 i l
    obtain ⟨v, v1, v2⟩ := ep i l E' x w h1 h2 h3 h4 h5
    rw [hl] at v1 v2
    refine ⟨v, ?_, v2⟩
    simpa only [map_prod, SubmonoidClass.coe_finsetProd] using v1

theorem value_eq {C : ArtinAllFields.EF.Const p} {𝒦 : ArtinSoluble.L.PField p} (h𝒦 : UnramifiedQuadraticBase C ≤ 𝒦)
    (hop : IsOpen (𝒦.fixingSubgroup : Set (Γ p))) {E : PadicCoeffField p} (hE : UnramifiedQuadraticBase C ≤ E) (h : Fin N → ℤ)
    {χ : Γ p → (Qp p)ˣ} (w : ℕ) {u : Fin N → Γ p → (Qp p)ˣ} {zz : Fin N → Qp p} (hu : ∀ m, IsUnr (u m) (zz m))
    (l : ℕ) (v : Γ p → (PadicHodge.OE E)ˣ)
    (hv : IsUnramifiedCharWithValue₂ 𝒦.fixingSubgroup (ArtinAllFields.EF.EveryFieldAutomorphy.resDeg 𝒦) v (∏ m ∈ IndicesBelow l, zz (σ m) ^ (ArtinAllFields.EF.EveryFieldAutomorphy.resDeg 𝒦 / 2)))
    {γ : Γ p} (hγ : γ ∈ 𝒦.fixingSubgroup) :
    (PadicHodge.epsL γ : Qp p) ^ (∑ m ∈ IndicesBelow l, h (σ m)) * (χ γ : Qp p) ^ (w * xe σ last l) * unitValue (v γ) =
      ∏ m : Fin N, if m.val < l then
        (PadicHodge.epsL γ : Qp p) ^ h (σ m) * (u (σ m) γ : Qp p) * (if σ m = last then (χ γ : Qp p) ^ w else 1) else 1 := by
  have hK0 : K0 p ≤ E := by rw [ArtinAllFieldsProofs.CrystallinePath.k0_eq C]; exact hE
  have hev : 2 * (ArtinAllFields.EF.EveryFieldAutomorphy.resDeg 𝒦 / 2) = ArtinAllFields.EF.EveryFieldAutomorphy.resDeg 𝒦 := Nat.mul_div_cancel' (resDeg_even h𝒦 hop)
  have hs := unramified_value_prod hop (IndicesBelow (N := N) l) (fun m => integralUnitCharacter₂ E (u (σ m))) (fun m => zz (σ m) ^ (ArtinAllFields.EF.EveryFieldAutomorphy.resDeg 𝒦 / 2))
    fun m _ => by
      have := integralUnitCharacter_unramified_value (hu (σ m)) hK0 (fix_le h𝒦) hop (ArtinAllFields.EF.EveryFieldAutomorphy.resDeg 𝒦 / 2)
      rwa [hev] at this
  rw [unramified_eq_of_frobenius_value_eq (isResidueDegree_resDeg_of_isOpen 𝒦 hop) hv hs γ hγ, ← Finset.prod_filter]
  have e1 : unitValue ((∏ m ∈ IndicesBelow (N := N) l, integralUnitCharacter₂ E (u (σ m))) γ) = ∏ m ∈ IndicesBelow (N := N) l, (u (σ m) γ : Qp p) := by
    rw [Finset.prod_apply, unitValue, Units.coe_prod, SubmonoidClass.coe_finsetProd]
    exact Finset.prod_congr rfl fun m _ => val_integralUnitCharacter (PeriodModule.CrystallineDataRestriction.isRepL_res (hu (σ m)).rep (fix_le h𝒦) hop)
      (fun g hg => hK0 ((hu (σ m)).val g (fix_le h𝒦 hg))) hγ
  rw [e1, Finset.prod_mul_distrib, Finset.prod_mul_distrib, prod_zpow_sum _ (Units.ne_zero _), xe, Finset.mul_sum,
    ← Finset.prod_pow_eq_pow_sum]
  have e2 : ∀ m, (χ γ : Qp p) ^ (w * if σ m = last then 1 else 0) = if σ m = last then (χ γ : Qp p) ^ w else 1 :=
    fun m => by split_ifs <;> simp
  simp only [e2, IndicesBelow]
  ring

theorem crys_data {C : ArtinAllFields.EF.Const p} {𝒦 : ArtinSoluble.L.PField p} (h𝒦 : UnramifiedQuadraticBase C ≤ 𝒦)
    (hop : IsOpen (𝒦.fixingSubgroup : Set (Γ p))) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (hE : UnramifiedQuadraticBase C ≤ E)
    (h : Fin N → ℤ) {χ : Γ p → (Qp p)ˣ} (hχ : IsChi χ) (w : ℕ) (zz : Fin N → Qp p) (l : ℕ)
    (v : Γ p → (PadicHodge.OE E)ˣ) (hv : IsUnramifiedCharWithValue₂ 𝒦.fixingSubgroup (ArtinAllFields.EF.EveryFieldAutomorphy.resDeg 𝒦) v (∏ m ∈ IndicesBelow l, zz (σ m)))
    (φ : Γ p → (Qp p)ˣ) (hφ : ∀ γ ∈ 𝒦.fixingSubgroup, (φ γ : Qp p) =
      (PadicHodge.epsL γ : Qp p) ^ (∑ m ∈ IndicesBelow l, h (σ m)) * (χ γ : Qp p) ^ (w * xe σ last l) * unitValue (v γ)) (hw : 2 ∣ w) :
    Crys 𝒦.fixingSubgroup (dg1 φ) ∧
    EichlerShimuraIwahori.HasFrobeniusMatrix 𝒦.fixingSubgroup (dg1 φ) (ArtinAllFields.EF.EveryFieldAutomorphy.resDeg 𝒦) (Matrix.scalar (Fin 1)
      (∏ m : Fin N, if m.val < l then
        (if σ m = last then (p : Qp p) ^ (-((ArtinAllFields.EF.EveryFieldAutomorphy.resDeg 𝒦 : ℤ) * (h last + ((w / 2 : ℕ) : ℤ)))) * zz last
         else (p : Qp p) ^ (-((ArtinAllFields.EF.EveryFieldAutomorphy.resDeg 𝒦 : ℤ) * h (σ m))) * zz (σ m)) else 1)) ∧
    ∀ δ, PhiModuleTheory.T.DBs (dg1 φ) δ ![∑ m : Fin N, if m.val < l then
      -h (σ m) - (if σ m = last ∧ δ (C.B.j C.B.root) = C.B.j C.B.root then (w : ℤ) else 0) else 0] := by
  have hK0 : K0 p ≤ E := by rw [ArtinAllFieldsProofs.CrystallinePath.k0_eq C]; exact hE
  have hle := fix_le h𝒦
  obtain ⟨t, ht⟩ := resDeg_even h𝒦 hop
  have hf := isResidueDegree_resDeg_of_isOpen 𝒦 hop
  rw [ht] at hf hv ⊢
  have hp0 : (p : Qp p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have L := PeriodModule.crystalline_character_laws p
  have c1 := L.zpow E _ _ _ _ _ (∑ m ∈ IndicesBelow l, h (σ m)) (cyc_crys E hop hf)
  have c2 := L.zpow E _ _ _ _ _ ((w * xe σ last l : ℕ) : ℤ) (integralUnitCharacter_chi_crystalline hχ hK0 hle hop t)
  have c3 := L.unr E _ _ v _ inferInstance hf hv
  have c := L.mul E _ _ _ _ _ _ _ _ (L.mul E _ _ _ _ _ _ _ _ c1 c2) c3
  obtain ⟨r1, r2, r3⟩ := crystalline_data_of_integral_character c φ fun γ hγ => by
    rw [hφ γ hγ, Pi.mul_apply, Pi.mul_apply, Pi.pow_apply, Pi.pow_apply, unitValue_mul₂, unitValue_mul₂, unitValue_zpow₂, unitValue_zpow₂,
      cyc_val, val_integralUnitCharacter (PeriodModule.CrystallineDataRestriction.isRepL_res hχ.crys.1 hle hop) (fun g hg => hK0 (hχ.val g (hle hg))) hγ, zpow_natCast]
  refine ⟨r1, ?_, fun δ => ?_⟩
  · convert r2 using 2
    congr 1
    rw [← Finset.prod_filter]
    have e : ∀ m, (if σ m = last then (p : Qp p) ^ (-(((2 * t : ℕ) : ℤ) * (h last + ((w / 2 : ℕ) : ℤ)))) * zz last
        else (p : Qp p) ^ (-(((2 * t : ℕ) : ℤ) * h (σ m))) * zz (σ m)) =
        (((p : Qp p) ^ (2 * t))⁻¹) ^ h (σ m) * ((p : Qp p)⁻¹ ^ t) ^ (w * if σ m = last then 1 else 0) * zz (σ m) := by
      intro m
      obtain ⟨w2, rfl⟩ := hw
      split_ifs with hm
      · rw [hm, ← pow_mul, inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_neg, ← zpow_mul, ← zpow_add₀ hp0]
        congr 2
        rw [show 2 * w2 / 2 = w2 by omega]
        push_cast
        ring
      · rw [mul_zero, pow_zero, mul_one, ← zpow_natCast, ← zpow_neg, ← zpow_mul]
        congr 2
        ring
    rw [Finset.prod_congr rfl fun m _ => e m, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      prod_zpow_sum _ (inv_ne_zero (pow_ne_zero _ hp0)), Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
    simp only [IndicesBelow, xe, zpow_natCast]
  · convert r3 δ using 3
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, add_zero, mem_H0_root C δ, xe, Nat.cast_mul,
      Nat.cast_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> simp_all <;> ring

end ArtinAllFieldsProofs.CrystallineUnitCharacters
