import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Statement
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.DegreeSum
import Gln.Functoriality.SmallRank.NumberFields.SUnits.Hermite
section
open scoped NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement GaloisComparison
set_option linter.unusedSectionVars false
namespace WeilDeligneTheory
variable {k k' : Fld} {P : Ideal Zb} {φ g : G} {n : ℤ}

lemma relIndex_eq_of_mul {Γ : Type} [Group Γ] {A B H : Subgroup Γ} (hA : A ≤ H)
    (h : ∀ x ∈ H, ∃ a ∈ A, a⁻¹ * x ∈ B) : B.relIndex H = B.relIndex A := by
  refine (Nat.card_eq_of_bijective (Subgroup.quotientSubgroupOfEmbeddingOfLE B hA)
    ⟨Function.Embedding.injective _, fun y => ?_⟩).symm
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨a, ha, e⟩ := h x x.2
  exact ⟨QuotientGroup.mk ⟨a, ha⟩, QuotientGroup.eq.2 e⟩

lemma finiteIndex_gal_of_finiteDimensional (k : Fld) [FiniteDimensional ℚ k] : (Gal k).FiniteIndex :=
  haveI := Subgroup.quotient_finite_of_isOpen _ (isOpen_Gal k)
  Subgroup.finiteIndex_of_finite_quotient

variable [FiniteDimensional ℚ k] [FiniteDimensional ℚ k'] [hP : P.IsMaximal]
attribute [local instance] Ideal.Quotient.field

lemma exists_residueCard_eq_pow₃ (h : k ≤ k') (P : Ideal Zb) [P.IsMaximal] : ∃ f : ℕ, 0 < f ∧ qq k' P = qq k P ^ f := by
  have := fin_res k' P
  let i := NumberField.RingOfIntegers.mapRingHom (IntermediateField.inclusion h).toRingHom
  let _ : Algebra (𝓞 k ⧸ P.under (𝓞 k)) (𝓞 k' ⧸ P.under (𝓞 k')) :=
    (Ideal.quotientMap (P.under (𝓞 k')) i fun a ha => ha).toAlgebra
  exact ⟨_, Module.finrank_pos, Module.natCard_eq_pow_finrank⟩

lemma inertia_le_of_le (h : k ≤ k') : LocalInertiaGroup k' P ≤ LocalInertiaGroup k P := inf_le_inf_left _ (Gal_anti h)
lemma isDeg_sub (h : k ≤ k') {f : ℕ} (hf : qq k' P = qq k P ^ f) (hg : IsDeg k' P g n) :
    IsDeg k P g (f * n) := by
  obtain ⟨h1, a, b, rfl, e⟩ := hg
  refine ⟨Gal_anti h h1, f * a, f * b, by push_cast; ring, fun x => ?_⟩
  simpa only [hf, ← pow_mul] using e x
lemma weilGroup_le_of_le (h : k ≤ k') : WW k' P ≤ WW k P := fun g hg => by
  obtain ⟨f, -, hf⟩ := exists_residueCard_eq_pow₃ h P
  exact mem_weilGroup_iff_exists_isDeg.2 ⟨_, isDeg_sub h hf (isDeg_deg hg)⟩
lemma deg_sub (h : k ≤ k') {f : ℕ} (hf : qq k' P = qq k P ^ f) (hg : g ∈ WW k' P) :
    deg k P g = f * deg k' P g := (isDeg_sub h hf (isDeg_deg hg)).deg_eq

lemma small_deg {f r : ℕ} (hf : qq k' P = qq k P ^ f) (hr : r < f) (hg : IsDeg k P g r)
    (hg' : g ∈ Gal k') : r = 0 := by
  obtain ⟨φ, hφ⟩ := ex_frob k P
  have := fin_res k' P
  let _ := Fintype.ofFinite (𝓞 k' ⧸ P.under (𝓞 k'))
  have h1 : Fintype.card (𝓞 k' ⧸ P.under (𝓞 k')) - 1 ∣ qq k P ^ r - 1 := by
    rw [← FiniteField.forall_pow_eq_one_iff]
    intro x
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective x.val
    have h2 := (smul_mem_iff_of_Dec (pow_mem (loc_Dec (frob_loc hφ)) r) _).2
      (mem_inertia_of_mem_localInertiaGroup ((isDeg_iff hφ).1 hg) (algebraMap _ Zb a))
    rw [zpow_natCast, smul_sub, mul_smul, smul_inv_smul, smul_alg hg', ← Ideal.Quotient.eq,
      frob_pow hφ, ← map_pow, ← map_pow, Ideal.Quotient.eq, ← map_sub] at h2
    have h3 : x.val = x.val ^ qq k P ^ r := by rw [← ha, ← map_pow, Ideal.Quotient.eq]; exact h2
    have h4 : x ^ (qq k P ^ r - 1) * x = 1 * x := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by have := one_lt_residueCard₁₃ k P; omega)), one_mul]
      exact Units.ext (by simpa using h3.symm)
    exact mul_right_cancel h4
  rw [← Nat.card_eq_fintype_card] at h1
  change qq k' P - 1 ∣ _ at h1
  have h2 := Nat.pow_lt_pow_right (one_lt_residueCard₁₃ k P) hr
  by_contra h0
  have h3 := Nat.one_lt_pow h0 (one_lt_residueCard₁₃ k P)
  have := Nat.le_of_dvd (by omega) h1
  omega

lemma weilGroup_eq_inf_gal (h : k ≤ k') : WW k' P = WW k P ⊓ Gal k' := by
  refine le_antisymm (le_inf (weilGroup_le_of_le h) (weilGroup_le_loc.trans loc_le)) fun g hg => ?_
  obtain ⟨f, f0, hf⟩ := exists_residueCard_eq_pow₃ h P
  obtain ⟨φ, hφ⟩ := ex_frob k' P
  have f0' : (0 : ℤ) < f := by exact_mod_cast f0
  set n := deg k P g
  have h1 := (isDeg_sub h hf (isDeg_deg (zpow_mem (mem_weilGroup_of_isFrob hφ) (n / f)))).inv.mul (isDeg_deg hg.1)
  have h2 : (φ ^ (n / f))⁻¹ * g ∈ Gal k' := (Gal k').mul_mem (inv_mem (zpow_mem hφ.1 _)) hg.2
  rw [deg_zpow (mem_weilGroup_of_isFrob hφ), deg_frob hφ, mul_one,
    show -(f * (n / f)) + deg k P g = ((n % f).toNat : ℤ) by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ f0'.ne'), Int.emod_def]; ring] at h1
  rw [small_deg hf (by have := Int.emod_lt_of_pos n f0'; omega) h1 h2] at h1
  exact mem_weilGroup_iff_exists_isDeg.2 ⟨_, (isDeg_iff hφ).2 ⟨mem_inertia_of_mem_localInertiaGroup (isDeg_zero.1 h1), h2⟩⟩

lemma relIndex_weilGroup_eq_relIndex_inertia_mul (h : k ≤ k') {f : ℕ} (f0 : 0 < f) (hf : qq k' P = qq k P ^ f) :
    (WW k' P).relIndex (WW k P) = (LocalInertiaGroup k' P).relIndex (LocalInertiaGroup k P) * f := by
  have : NeZero f := ⟨f0.ne'⟩
  let ψ : WW k P →* Multiplicative (ZMod f) :=
    (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod f))).comp (weilDegreeHom₇ k P)
  have hψ : ∀ w, w ∈ ψ.ker ↔ (f : ℤ) ∣ deg k P w := fun w =>
    ZMod.intCast_zmod_eq_zero_iff_dvd (deg k P w) f
  have hs : Function.Surjective ψ := fun y => by
    obtain ⟨φ, hφ⟩ := ex_frob k P
    obtain ⟨n, e⟩ := ZMod.intCast_surjective y.toAdd
    refine ⟨⟨_, zpow_mem (mem_weilGroup_of_isFrob hφ) n⟩, ?_⟩
    change Multiplicative.ofAdd ((deg k P (φ ^ n) : ℤ) : ZMod f) = y
    rw [deg_zpow (mem_weilGroup_of_isFrob hφ), deg_frob hφ, mul_one, e]; rfl
  have h1 : ψ.ker.index = f := by
    rw [Subgroup.index_ker, ψ.range_eq_top_of_surjective hs]; simp
  have h2 : (WW k' P).subgroupOf (WW k P) ≤ ψ.ker := fun w hw => (hψ w).2 ⟨_, deg_sub h hf hw⟩
  have h3 : LocalInertiaGroup k' P = WW k' P ⊓ LocalInertiaGroup k P := by
    rw [weilGroup_eq_inf_gal h, inf_right_comm, inf_eq_right.2 localInertiaGroup_le_weilGroup, LocalInertiaGroup, LocalInertiaGroup, inf_assoc,
      inf_eq_right.2 (Gal_anti h)]
  rw [Subgroup.relIndex, ← Subgroup.relIndex_mul_index h2, h1, h3, Subgroup.inf_relIndex_right,
    ← Subgroup.relIndex_subgroupOf (localInertiaGroup_le_weilGroup (k := k) (P := P))]
  congr 1
  refine relIndex_eq_of_mul (fun w hw => (hψ w).2 (by rw [deg_eq_zero_of_mem_localInertiaGroup (g := w) hw]; simp)) fun w hw => ?_
  obtain ⟨c, hc⟩ := (hψ w).1 hw
  obtain ⟨φ, hφ⟩ := ex_frob k' P
  have hz := zpow_mem (mem_weilGroup_of_isFrob hφ) c
  refine ⟨w * ⟨_, weilGroup_le_of_le h hz⟩⁻¹, ?_, by simpa [Subgroup.mem_subgroupOf] using hz⟩
  refine (deg_eq_zero (g := w * (φ ^ c)⁻¹) (mul_mem w.2 (inv_mem (weilGroup_le_of_le h hz)))).1 ?_
  rw [deg_mul w.2 (inv_mem (weilGroup_le_of_le h hz)), deg_inv (weilGroup_le_of_le h hz), deg_sub h hf hz,
    deg_zpow (mem_weilGroup_of_isFrob hφ), deg_frob hφ, hc]; ring

section
variable (K N : Type) [Field K] [Field N] [NumberField K] [NumberField N] [Algebra K N]
  [Algebra K Qb] [Algebra N Qb] [IsScalarTower K N Qb]
lemma ram_eq (P : Ideal Zb) [P.IsMaximal] :
    (P.under (𝓞 N)).ramificationIdx (𝓞 K) = (GaloisFixingSubgroupOfAlgebra N).relIndex (Ine P ⊓ GaloisFixingSubgroupOfAlgebra K) := by
  have : IsGalois K Qb := IsGalois.tower_top_of_isGalois ℚ K Qb
  let M := IntermediateField.normalClosure K N Qb
  have : FiniteDimensional ℚ M := Module.Finite.trans K M
  have : NumberField M := NumberField.mk
  have : IsGalois K M :=
    { to_isSeparable := Algebra.IsAlgebraic.isSeparable_of_perfectField
      to_normal := normalClosure.normal K N Qb }
  have : IsGalois N M := IsGalois.tower_top_of_isGalois K N M
  have : (P.under (𝓞 M)).LiesOver (P.under (𝓞 N)) := ⟨by simp only [Ideal.under_under]⟩
  have : (P.under (𝓞 M)).IsMaximal := Ideal.IsMaximal.under _ P
  have t1 := Ideal.ramificationIdx_tower (R := 𝓞 K) (P.under (𝓞 N)) (P.under (𝓞 M))
  have p1 := Ideal.ramificationIdx_pos (R := 𝓞 N) (P.under (𝓞 M))
  have k1 := Subgroup.relIndex_inf_mul_relIndex (GaloisFixingSubgroupOfAlgebra M) (GaloisFixingSubgroupOfAlgebra N) (Ine P ⊓ GaloisFixingSubgroupOfAlgebra K)
  rw [inf_eq_left.2 (galoisFixingSubgroupOfAlgebra_le N M), inf_left_comm, inf_eq_left.2 (galoisFixingSubgroupOfAlgebra_le K N), ← (cards K M P).1,
    ← (cards N M P).1, t1, mul_comm] at k1
  exact (Nat.eq_of_mul_eq_mul_right p1 k1).symm
end

lemma idx {F K : SymmetricPowerDeduction.TotallyRealSubfield} (h : F ≤ K) (w : SymmetricPowerDeduction.TotallyRealFieldFinitePlace K) :
    (LocalInertiaGroup K.K (pt K w).P).relIndex (LocalInertiaGroup F.K (pt K w).P) = SymmetricPowerDeduction.placeRamificationIdx h w ∧
    (WW K.K (pt K w).P).relIndex (WW F.K (pt K w).P) = SymmetricPowerDeduction.deg h (.inl w) := by
  have := (pt K w).max
  have := K.fd
  have := F.fd
  have ov : (pt K w).P.under (𝓞 K.K) = w.asIdeal := (pt K w).ov
  have e1 : (LocalInertiaGroup K.K (pt K w).P).relIndex (LocalInertiaGroup F.K (pt K w).P) = SymmetricPowerDeduction.placeRamificationIdx h w := by
    let _ := (SymmetricPowerDeduction.incl h).toAlgebra
    have : IsScalarTower F.K K.K Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : w.asIdeal.LiesOver (SymmetricPowerDeduction.finitePlaceBelow h w).asIdeal := ⟨rfl⟩
    have := w.isPrime
    rw [SymmetricPowerDeduction.GlobalParameters₂.eIdx_eq, Ideal.ramificationIdx'_eq_ramificationIdx _ _ (SymmetricPowerDeduction.finitePlaceBelow h w).ne_bot, ← ov,
      ram_eq, galoisFixingSubgroupOfAlgebra_eq_gal, galoisFixingSubgroupOfAlgebra_eq_gal, ← Subgroup.inf_relIndex_right (Gal K.K), LocalInertiaGroup, LocalInertiaGroup, inf_left_comm,
      inf_eq_left.2 (Gal_anti h)]
  refine ⟨e1, ?_⟩
  obtain ⟨f, f0, hf⟩ := exists_residueCard_eq_pow₃ (k := F.K) (k' := K.K) h (pt K w).P
  rw [relIndex_weilGroup_eq_relIndex_inertia_mul h f0 hf, e1]
  change _ = _ * Nat.log _ _
  have a1 : SymmetricPowerDeduction.qv w = qq K.K (pt K w).P := by rw [qq, ov]; rfl
  have a2 : SymmetricPowerDeduction.qv (SymmetricPowerDeduction.finitePlaceBelow h w) = qq F.K (pt K w).P := by
    have : (pt K w).P.under (𝓞 F.K) = (SymmetricPowerDeduction.finitePlaceBelow h w).asIdeal := by
      ext a
      change _ ↔ NumberField.RingOfIntegers.mapRingHom (SymmetricPowerDeduction.incl h) a ∈ w.asIdeal
      rw [← ov]; rfl
    rw [qq, this]; rfl
  rw [a1, a2, hf, Nat.log_pow (one_lt_residueCard₁₃ _ _)]

theorem weil : T.Weil where
  mem x g := haveI := x.fd; haveI := x.max; mem_weilGroup_iff_exists_isDeg
  uniq x g n h := haveI := x.fd; haveI := x.max; h.deg_eq
  le x := haveI := x.fd; haveI := x.max; ⟨localInertiaGroup_le_weilGroup, weilGroup_le_loc⟩
  mul x a ha b hb := haveI := x.fd; haveI := x.max; deg_mul ha hb
  ker x a ha := haveI := x.fd; haveI := x.max; ⟨deg_eq_zero ha, deg_eq_one ha⟩
  phi x := by
    have := x.fd; have := x.max
    have h := frob_Phi x.k x.P
    have h1 : Phi x.k x.P ∈ x.W := by simpa using mem_weilGroup_of_isFrob h
    refine ⟨h1, ?_, one_lt_residueCard₁₃ _ _, by rw [← x.ov]; rfl⟩
    have := deg_inv h1; rw [deg_frob h] at this; omega
  dense x N hN d hd := haveI := x.fd; haveI := x.max; exists_mem_weilGroup_inv_mul_mem_gal N hd
  conj x s g hs := by
    have := x.fd; have := x.max
    have : (s • x.P).IsMaximal := Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb s)
    refine ⟨by simp only [mem_weilGroup_iff_exists_isDeg, isDeg_smul hs], ?_⟩
    unfold deg; congr 1; funext n; exact propext (isDeg_smul hs)
  sub x y h := by
    obtain ⟨k, fd, v, P, hP, ho⟩ := x
    obtain ⟨k', fd', v', P', hP', ho'⟩ := y
    obtain ⟨h, rfl⟩ : k ≤ k' ∧ P = P' := h
    obtain ⟨f, f0, hf⟩ := exists_residueCard_eq_pow₃ h P
    refine ⟨weilGroup_eq_inf_gal h, f, f0, hf, fun g hg => deg_sub h hf hg, ?_, relIndex_weilGroup_eq_relIndex_inertia_mul h f0 hf⟩
    have := finiteIndex_gal_of_finiteDimensional k'
    change ((WW k' P).subgroupOf (WW k P)).FiniteIndex
    rw [weilGroup_eq_inf_gal h, Subgroup.inf_subgroupOf_left]; infer_instance
  idx := idx
  mv x y _ ho := by
    have := x.max; have := y.max
    exact Classical.epsilon_spec (p := fun s => s ∈ Gal x.k ∧ y.P = s • x.P)
      (trans_primes x.k x.P y.P (x.ov.trans ho.symm))
end WeilDeligneTheory
end
section
open scoped NumberField Pointwise Classical commutatorElement
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField
noncomputable section
namespace WeilDeligneTheory.B
def Sol (F E : Fld) : Prop := FiniteDimensional ℚ E ∧ GalOver F E ∧
  ∃ n, ∀ g ∈ derivedSeries (Gal F) n, (g : G) ∈ Gal E
lemma Sol.step {F E : Fld} (h : Sol F E) : SolStep F E := by
  obtain ⟨h1, h2, n, hn⟩ := h
  have : ((Gal E).subgroupOf (Gal F)).Normal := ⟨fun x hx g => h2.2 g g.2 x hx⟩
  refine ⟨h2.1, h1, this, n, ?_⟩
  rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective _), Subgroup.map_eq_bot_iff]
  rw [QuotientGroup.ker_mk']; exact hn
lemma sol_refl (F : Fld) [FiniteDimensional ℚ F] : Sol F F :=
  ⟨inferInstance, ⟨le_rfl, fun _ hg _ hx => mul_mem (mul_mem hg hx) (inv_mem hg)⟩, 0, fun g _ => g.2⟩

lemma core_field {F E : Fld} (h : Sol F E) {A : Type} [CommGroup A] (ξ : Gal E →* A) (N : Fld)
    [FiniteDimensional ℚ N] (hN : ∀ g : Gal E, (g : G) ∈ Gal N → ξ g = 1) :
    ∃ E', Sol F E' ∧ ∀ g, g ∈ Gal E' ↔ g ∈ Gal E ∧
      ∀ s ∈ Gal F, ∀ x : Gal E, (x : G) = s⁻¹ * g * s → ξ x = 1 := by
  obtain ⟨h1, h2, n, hn⟩ := h
  let c : Gal F → Gal E →* A := fun s => ξ.comp
    (((MulAut.conj (s : G)⁻¹).toMonoidHom.comp (Gal E).subtype).codRestrict _ fun g => by
      simpa using (GalOver.conj_iff h2 s.2).2 g.2)
  let H : Subgroup G := (⨅ s, (c s).ker).map (Gal E).subtype
  have mH : ∀ g, g ∈ H ↔ g ∈ Gal E ∧ ∀ s ∈ Gal F, ∀ x : Gal E, (x : G) = s⁻¹ * g * s → ξ x = 1 :=
    fun g => by
      constructor
      · rintro ⟨g, hg, rfl⟩
        refine ⟨g.2, fun s hs x e => ?_⟩
        have := Subgroup.mem_iInf.1 hg ⟨s, hs⟩
        rw [← MonoidHom.mem_ker.1 this]
        exact congrArg ξ (Subtype.ext (by simpa using e))
      · rintro ⟨a, b⟩
        exact ⟨⟨g, a⟩, Subgroup.mem_iInf.2 fun s => b s s.2 _ (by simp), rfl⟩
  obtain ⟨N', hf, hle, hn'⟩ := exists_normal (N ⊔ E)
  have hH : IsOpen (H : Set G) := Subgroup.isOpen_mono (H₁ := Gal N') (fun g hg =>
    (mH g).2 ⟨Gal_anti (le_sup_right.trans hle) hg, fun s _ x e => hN x (by
      rw [e]; exact Gal_anti (le_sup_left.trans hle) (by simpa using hn' s⁻¹ g hg))⟩) (isOpen_Gal N')
  let k' : Fld := IntermediateField.fixedField H
  have e : Gal k' = H := InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen hH⟩
  refine ⟨k', ⟨(InfiniteGalois.isOpen_iff_finite k').1 (by change IsOpen (Gal k' : Set G); rwa [e]),
    ⟨fun x hx => ?_, fun g hg a ha => ?_⟩, n + 1, ?_⟩, fun g => by rw [e, mH]⟩
  · rw [IntermediateField.mem_fixedField_iff]
    exact fun g hg => mem_Gal.1 ((mH g).1 hg).1 x (h2.1 hx)
  · rw [e, mH] at ha ⊢
    exact ⟨h2.2 g hg a ha.1, fun s hs x ex => ha.2 (g⁻¹ * s) (mul_mem (inv_mem hg) hs) x (by
      rw [ex]; group)⟩
  · refine Subgroup.commutator_le (H₃ := (Gal k').subgroupOf (Gal F)).2 fun a ha b hb => ?_
    rw [Subgroup.mem_subgroupOf, e]
    refine ⟨⁅(⟨a, hn a ha⟩ : Gal E), ⟨b, hn b hb⟩⁆, Subgroup.mem_iInf.2 fun s => ?_, rfl⟩
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]

lemma conj_mem {F : Fld} {v : InfinitePlace F} (hv : v.IsReal) {c : G} (h : IsConjAt F v c) :
    c ∈ Gal F := by
  obtain ⟨φ, rfl, h⟩ := h
  rw [InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff] at hv
  exact mem_Gal.2 fun x hx => φ.injective ((h x).trans (RingHom.congr_fun hv ⟨x, hx⟩))

variable {F : Fld} [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
  (P : HeightOneSpectrum (𝓞 F) → Ideal Zb) (M : HeightOneSpectrum (𝓞 F) → Fld) (b : InfinitePlace F → Prop)
def Hyp : Prop := ∀ v ∈ S, (P v).IsMaximal ∧ (P v).under (𝓞 F) = v.asIdeal ∧ F ≤ M v ∧
  FiniteDimensional ℚ (M v) ∧
    ∀ g ∈ AutomorphyLiftingStatement.loc F (P v), ∀ h ∈ AutomorphyLiftingStatement.loc (M v) (P v), g * h * g⁻¹ ∈ AutomorphyLiftingStatement.loc (M v) (P v)
def Inv (E : Fld) : Prop := Sol F E ∧ (∀ v ∈ S, AutomorphyLiftingStatement.loc (M v) (P v) ≤ Gal E) ∧
  ∀ v : InfinitePlace F, v.IsReal → ∀ c, IsConjAt F v c → (c ∈ Gal E ↔ b v)
variable {S P M}
lemma dec_conj {Q : Ideal Zb} {g : G} (hg : g ∈ CharactersWithLocalConditions.Dec Q) (s : G) : s⁻¹ * g * s ∈ CharactersWithLocalConditions.Dec (s⁻¹ • Q) :=
  mem_Dec_smul.2 (by simpa [mul_assoc] using hg)

lemma inv0 (hC : Chebotarev) (hG : GlobRec) (hH : T.Hecke) (hW : T.Weil) (h : Hyp S P M) :
    ∃ E, Inv S P M b E := by
  obtain ⟨ξ, N, hN, h0, h1, h2⟩ := grunwald_real_places hC hG hH hW S b
  obtain ⟨E, hE, m⟩ := core_field (sol_refl F) ξ N h0
  refine ⟨E, hE, fun v hv g hg => (m g).2 ⟨Gal_anti (h v hv).2.2.1 hg.2, fun s hs x e => ?_⟩,
    fun v hv c hc => ?_⟩
  · have := smul_max (h v hv).1 s⁻¹
    refine h2 (s⁻¹ • P v) ?_ x (e ▸ dec_conj hg.1 s)
    rwa [show placeUnderMaximalIdeal₃ F (s⁻¹ • P v) = v from HeightOneSpectrum.ext
      ((Same.under ⟨_, inv_mem hs, rfl⟩).symm.trans (h v hv).2.1)]
  · have hc' := conj_mem hv hc
    rw [m, ← h1 v ⟨c, hc'⟩ hc]
    refine ⟨fun a => a.2 1 (one_mem _) _ (by simp), fun a => ⟨hc', fun s hs x e => ?_⟩⟩
    rw [show x = (⟨s, hs⟩ : Gal F)⁻¹ * ⟨c, hc'⟩ * ⟨s, hs⟩ from Subtype.ext e]
    simp [a]

variable {b}
lemma inv_step (hC : Chebotarev) (hG : GlobRec) (hH : T.Hecke) (hR : T.Rec) (hW : T.Weil)
    (h : Hyp S P M) {E : Fld} (hE : Inv S P M b E) {v₀} (hv₀ : v₀ ∈ S)
    (hne : ¬ AutomorphyLiftingStatement.loc E (P v₀) ≤ Gal (M v₀)) :
    ∃ E', Inv S P M b E' ∧ Gal E' ≤ Gal E ∧ ¬ AutomorphyLiftingStatement.loc E (P v₀) ≤ Gal E' := by
  obtain ⟨hs, hM, hb⟩ := hE
  have := hs.1
  have := nf E
  obtain ⟨hQ, ho, -, hf, hn⟩ := h v₀ hv₀
  have hFE := Gal_anti hs.2.1.1
  let D := AutomorphyLiftingStatement.loc E (P v₀)
  let H := (Gal (M v₀)).subgroupOf D
  have : H.Normal := ⟨fun x hx g => (hn g ⟨g.2.1, hFE g.2.2⟩ x ⟨x.2.1, hx⟩).2⟩
  have : H.FiniteIndex := by have := finiteIndex_gal_of_finiteDimensional (M v₀); infer_instance
  obtain ⟨n, hd⟩ := dec_solv (M v₀) (P v₀)
  obtain ⟨r, hr, ψ, hψ, g₀, hg₀⟩ := exists_psi H (fun e => hne fun g hg =>
    (show (⟨g, hg⟩ : D) ∈ H from e ▸ Subgroup.mem_top _)) (n := n) fun g hg =>
      hd _ (map_derivedSeries_le_derivedSeries (Subgroup.inclusion (inf_le_left : D ≤ _)) n ⟨g, hg, rfl⟩)
  obtain ⟨B, hB, hB', -⟩ := exists_B S one_ne_zero
  obtain ⟨S', hS'⟩ := exists_places E B hB
  have mS : ∀ v ∈ S, ∀ (Q : Ideal Zb) [Q.IsMaximal], Q.under (𝓞 F) = v.asIdeal → placeUnderMaximalIdeal₃ E Q ∈ S' :=
    fun v hv Q _ e => (hS' _).2 ((hB' v hv).imp fun p hp =>
      ⟨hp.1, (nat_mem_under E Q p).2 ((nat_mem_under F Q p).1 (e ▸ hp.2))⟩)
  obtain ⟨ξ, N, hN, h0, h1, h2, h3⟩ := grunwald_finite_place hC hG hH hR hW hr S' (P v₀) (mS v₀ hv₀ _ ho) ψ (M v₀) hψ
  obtain ⟨E', hE', m⟩ := core_field hs ξ N h0
  refine ⟨E', ⟨hE', fun v hv g hg => (m g).2 ⟨hM v hv hg, fun s hs x e => ?_⟩, fun v hv c hc => ?_⟩,
    fun g hg => ((m g).1 hg).1, fun a => hg₀ ?_⟩
  · have := smul_max (h v hv).1 s⁻¹
    have e1 : (s⁻¹ • P v).under (𝓞 F) = v.asIdeal :=
      (Same.under ⟨_, inv_mem hs, rfl⟩).symm.trans (h v hv).2.1
    by_cases hw : placeUnderMaximalIdeal₃ E (s⁻¹ • P v) = placeUnderMaximalIdeal₃ E (P v₀)
    · obtain ⟨t, ht, et⟩ := trans_primes E (P v₀) (s⁻¹ • P v)
        (congrArg HeightOneSpectrum.asIdeal hw.symm)
      obtain rfl : v = v₀ := HeightOneSpectrum.ext (by
        rw [← e1, ← ho]; exact (Same.under ⟨t, hFE ht, et⟩).symm)
      have hd : s * t ∈ AutomorphyLiftingStatement.loc F (P v) := ⟨mem_Dec.2 (by rw [mul_smul, ← et, smul_inv_smul]),
        mul_mem hs (hFE ht)⟩
      have hy := hn _ (inv_mem hd) g hg
      have := (h2 ⟨_, hy.1, hM v hv hy⟩).trans (hψ _ hy.2)
      rw [show x = ⟨t, ht⟩ * ⟨_, hM v hv hy⟩ * (⟨t, ht⟩ : Gal E)⁻¹ from Subtype.ext (by
        rw [e]; push_cast; group), map_mul, map_mul, this]
      simp
    · exact h3 _ (mS v hv _ e1) hw x (e ▸ dec_conj hg.1 s)
  · rw [← hb v hv c hc, m]
    refine ⟨fun a => a.1, fun a => ⟨a, fun s _ x e => ?_⟩⟩
    obtain ⟨φ, -, hφ⟩ := hc
    exact h1 (φ.comp (s : Qb →+* Qb)) x fun z => by
      rw [e]; simp [hφ]
  · exact (h2 g₀).symm.trans (((m _).1 (a g₀.2)).2 1 (one_mem _) _ (by simp))
end WeilDeligneTheory.B
end
end
