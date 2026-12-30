import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.SimpleZeros.Basic
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section
namespace ArtinAllFieldsProofs.CharacterZeros.LevelAux
open ArtinSoluble ArtinAllFields ArtinAllFields.EF.BlockStep₂ Iwasawa IsLocalRing

variable {p : ℕ} [hp : Fact p.Prime]

section Gen
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def homOf (ψ : G → ℤ_[p]) (h : ∀ a b, ψ (a * b) = ψ a + ψ b) : G →* Multiplicative ℤ_[p] :=
  MonoidHom.mk' (fun g => Multiplicative.ofAdd (ψ g)) fun a b => by rw [h]; rfl

theorem homOf_apply (ψ : G → ℤ_[p]) (h : ∀ a b, ψ (a * b) = ψ a + ψ b) (g : G) :
    (homOf ψ h g).toAdd = ψ g := rfl

def subOf (ψ : G → ℤ_[p]) (h : ∀ a b, ψ (a * b) = ψ a + ψ b) (I : Ideal ℤ_[p]) : Subgroup G :=
  (AddSubgroup.toSubgroup I.toAddSubgroup).comap (homOf ψ h)

theorem mem_subOf {ψ : G → ℤ_[p]} {h : ∀ a b, ψ (a * b) = ψ a + ψ b} {I : Ideal ℤ_[p]} {g : G} :
    g ∈ subOf ψ h I ↔ ψ g ∈ I := Iff.rfl

theorem map_pow_eq (ψ : G → ℤ_[p]) (h : ∀ a b, ψ (a * b) = ψ a + ψ b) (g : G) (k : ℕ) :
    ψ (g ^ k) = (k : ℤ_[p]) * ψ g := by
  rw [← homOf_apply ψ h, map_pow, toAdd_pow, homOf_apply, nsmul_eq_mul]

theorem map_inv_eq (ψ : G → ℤ_[p]) (h : ∀ a b, ψ (a * b) = ψ a + ψ b) (g : G) : ψ g⁻¹ = -ψ g := by
  rw [← homOf_apply ψ h, map_inv, toAdd_inv, homOf_apply]

theorem map_conj_eq (ψ : G → ℤ_[p]) (h : ∀ a b, ψ (a * b) = ψ a + ψ b) (a g : G) : ψ (a⁻¹ * g * a) = ψ g := by
  rw [h, h, map_inv_eq ψ h]; ring

theorem map_commutator_eq (ψ : G → ℤ_[p]) (h : ∀ a b, ψ (a * b) = ψ a + ψ b) (a b : G) :
    ψ (a * b * a⁻¹ * b⁻¹) = 0 := by
  rw [h, h, h, map_inv_eq ψ h, map_inv_eq ψ h]; ring

theorem isOpen_span_pow (n : ℕ) : IsOpen ((Ideal.span {(p : ℤ_[p]) ^ n} : Ideal ℤ_[p]) : Set ℤ_[p]) := by
  have e : ((Ideal.span {(p : ℤ_[p]) ^ n} : Ideal ℤ_[p]) : Set ℤ_[p]) = Metric.closedBall 0 ((p : ℝ) ^ (-(n : ℤ))) := by
    ext x; simp [← PadicInt.norm_le_pow_iff_mem_span_pow]
  rw [e]
  exact IsUltrametricDist.isOpen_closedBall _ (zpow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero))

theorem isOpen_subOf {ψ : G → ℤ_[p]} (h : ∀ a b, ψ (a * b) = ψ a + ψ b) (c : Continuous ψ) (n : ℕ) :
    IsOpen (subOf ψ h (Ideal.span {(p : ℤ_[p]) ^ n}) : Set G) :=
  (isOpen_span_pow n).preimage c

end Gen

theorem mem_of_clKer {K' : Subgroup (𝔾 p)} {S' : Set (Place p)} {ψ : K' → ℤ_[p]} (h : ∀ a b, ψ (a * b) = ψ a + ψ b)
    (c : Continuous ψ) (n : ℕ) (hI : ∀ w ∉ S', ∀ x : K', ↑x ∈ w.I → ψ x ∈ Ideal.span {(p : ℤ_[p]) ^ n}) :
    ∀ g ∈ clKer K' S', ψ g ∈ Ideal.span {(p : ℤ_[p]) ^ n} := by
  intro g hg
  have le : clKer K' S' ≤ subOf ψ h (Ideal.span {(p : ℤ_[p]) ^ n}) := by
    refine sInf_le ⟨isOpen_subOf h c n, ?_, ⟨n, fun x => ?_⟩, fun w hw x hx => ?_⟩
    · exact Subgroup.commutator_le.2 fun a _ b _ => by
        rw [mem_subOf, commutatorElement_def, map_commutator_eq ψ h]; exact zero_mem _
    · rw [mem_subOf, map_pow_eq ψ h, Nat.cast_pow]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    · exact hI w hw x (Subgroup.mem_subgroupOf.1 hx)
  exact le hg


section Fld
variable {E : ImagQuad p} {F : Fld E}

theorem homs_mono {T U : F.Lev} (le : T ≤ U) {ψ : F.G → ℤ_[p]} (hψ : ψ ∈ T.homs ℤ_[p]) : ψ ∈ U.homs ℤ_[p] := by
  obtain ⟨a, b, c⟩ := (T.mem_homs_iff_continuous inferInstance).1 hψ
  exact (U.mem_homs_iff_continuous inferInstance).2 ⟨a, b, fun w hw => c w (fun h => hw (le h))⟩

theorem eq_zero_of_tors {ψ : F.G → ℤ_[p]} (h : ∀ a b, ψ (a * b) = ψ a + ψ b) (c : Continuous ψ) {v : Place p}
    {g : F.G} (hg : ↑g ∈ v.D) (o : IsOfFinOrder (cl (v.D ⊓ F.G) Set.univ ↑g)) : ψ g = 0 := by
  let K' := v.D ⊓ F.G
  let ψ' : K' → ℤ_[p] := fun y => ψ ⟨y.1, (Subgroup.mem_inf.1 y.2).2⟩
  have h' : ∀ a b, ψ' (a * b) = ψ' a + ψ' b := fun a b => by simp only [ψ', ← h]; rfl
  have c' : Continuous ψ' := c.comp (continuous_subtype_val.subtype_mk _)
  have mg : ↑g ∈ K' := Subgroup.mem_inf.2 ⟨hg, g.2⟩
  obtain ⟨k, hk, e⟩ := o.exists_pow_eq_one
  have hx : (⟨↑g, mg⟩ : K') ^ k ∈ clKer K' Set.univ := by
    rw [cl_of_mem mg, ← map_pow] at e
    exact (QuotientGroup.eq_one_iff _).1 e
  have m := fun n => mem_of_clKer h' c' n (fun w hw => absurd (Set.mem_univ w) hw) _ hx
  have e2 : ψ' ((⟨↑g, mg⟩ : K') ^ k) = (k : ℤ_[p]) * ψ g := map_pow_eq ψ' h' _ k
  by_contra hne
  have hne' : (k : ℤ_[p]) * ψ g ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 hk.ne') hne
  have := (PadicInt.mem_span_pow_iff_le_valuation _ hne' (((k : ℤ_[p]) * ψ g).valuation + 1)).1 (e2 ▸ m _)
  omega

theorem maximalIdeal_eq : maximalIdeal ℤ_[p] = Ideal.span {(p : ℤ_[p]) ^ 1} := by
  rw [pow_one, PadicInt.maximalIdeal_eq_span_p]

theorem mem_of_tau {ψ : F.G → ℤ_[p]} (h : ∀ a b, ψ (a * b) = ψ a + ψ b) (c : Continuous ψ) {q : Marked p}
    (hq : q.IsDeep F.G) (hτ : ψ (Lines.inK F.G q.τ) ∈ maximalIdeal ℤ_[p]) {v : Place p}
    (hv : v ∈ Place.prime F.G q.w) (x : F.G) (hx : ↑x ∈ v.I) : ψ x ∈ maximalIdeal ℤ_[p] := by
  let U := subOf ψ h (Ideal.span {(p : ℤ_[p]) ^ 1})
  have hU : IsClosed (U : Set F.G) := U.isClosed_of_isOpen (isOpen_subOf h c 1)
  let H : Subgroup (𝔾 p) := U.map F.G.subtype
  have hH : IsClosed (H : Set (𝔾 p)) := by
    rw [Subgroup.coe_map]; exact (F.K.isClosed.isClosedMap_subtype_val) _ hU
  have hτH : q.τ ∈ H :=
    ⟨Lines.inK F.G q.τ, by rw [SetLike.mem_coe, mem_subOf, ← maximalIdeal_eq]; exact hτ,
      by rw [Lines.inK_of_mem hq.isTau.1.2]; rfl⟩
  have le := hq.isTau.I_le (K := F.K) hq.moving hH hτH
  obtain ⟨a, ha, rfl⟩ := hv
  let y : F.G := (⟨a, ha⟩ : F.G)⁻¹ * x * ⟨a, ha⟩
  have hy : (y : 𝔾 p) ∈ q.w.I := Place.mem_I_smul.1 hx
  obtain ⟨z, hz, hzy⟩ := le (Subgroup.mem_inf.2 ⟨hy, y.2⟩)
  have e : z = y := Subtype.ext hzy
  rw [e, SetLike.mem_coe, mem_subOf, map_conj_eq ψ h] at hz
  rwa [maximalIdeal_eq]

theorem exists_mod {T : F.Lev} {ψ : F.G → ℤ_[p]} (hψ : ψ ∈ T.homs ℤ_[p]) :
    ∃ η : ClassGroupModTorsion T →* Multiplicative (ZMod p), ∀ g, η (toG T g) = Multiplicative.ofAdd (PadicInt.toZMod (ψ g)) := by
  obtain ⟨ξ, hξ, rfl⟩ := BaseChange₃.UnitsAndCharacters.exists_additiveCharacter_comp_toCl hψ
  let f : T.LevelClassGroup →* Multiplicative ℤ_[p] := BaseChange₃.UnitsAndCharacters.additiveCharacterHom hξ
  have fc : Continuous f := continuous_ofAdd.comp (BaseChange₃.UnitsAndCharacters.continuous_of_mem_Ch hξ)
  have hle : tor T ≤ f.ker := by
    refine Subgroup.topologicalClosure_minimal _ (fun x hx => ?_) (isClosed_singleton.preimage fc)
    obtain ⟨k, hk, e⟩ := (show IsOfFinOrder x from hx).exists_pow_eq_one
    have h1 : f x ^ k = 1 := by rw [← map_pow, e, map_one]
    have h2 : (k : ℤ_[p]) * (f x).toAdd = 0 := by rw [← nsmul_eq_mul, ← toAdd_pow, h1, toAdd_one]
    have h3 := (mul_eq_zero.1 h2).resolve_left (Nat.cast_ne_zero.2 hk.ne')
    rw [MonoidHom.mem_ker]; exact toAdd_eq_zero.1 h3
  exact ⟨(AddMonoidHom.toMultiplicative (PadicInt.toZMod (p := p)).toAddMonoidHom).comp
    (QuotientGroup.lift (tor T) f hle), fun g => rfl⟩

end Fld

section Unit
variable {E : ImagQuad p} {F : Fld E}

theorem homs_fg (T : F.Lev) : (T.homs ℤ_[p]).FG := by
  let e : BaseChange₃.UnitsAndCharacters.Ch T.LevelClassGroup ℤ_[p] ≃ₗ[ℤ_[p]] T.homs ℤ_[p] :=
    LinearEquiv.ofBijective (⟨⟨fun ξ => ⟨_, BaseChange₃.UnitsAndCharacters.comp_mem_homs ξ.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩ :
        BaseChange₃.UnitsAndCharacters.Ch T.LevelClassGroup ℤ_[p] →ₗ[ℤ_[p]] T.homs ℤ_[p])
      ⟨fun _ _ e => Subtype.ext ((toCl_surjective _ _).injective_comp_right (congrArg Subtype.val e)),
        fun η => let ⟨ξ, c, e⟩ := BaseChange₃.UnitsAndCharacters.exists_additiveCharacter_comp_toCl η.2; ⟨⟨ξ, c⟩, Subtype.ext e.symm⟩⟩
  have : Module.Finite ℤ_[p] (T.homs ℤ_[p]) := Module.Finite.equiv e
  exact Module.Finite.iff_fg.1 this

open Classical in
theorem card_lt {T : F.Lev} {q : Marked p} (hq : q.IsDeep F.G) (hw : q.w ∉ T) :
    {v ∈ T.primes | Place.IsDeep F.G v.place}.card < {v ∈ (T.add q.w).primes | Place.IsDeep F.G v.place}.card := by
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ⟨F.prime q.w, ?_, ?_⟩)
  · intro v hv
    rw [Finset.mem_filter] at hv ⊢
    exact ⟨(Fld.Lev.mem_primes _).2 (Or.inl ((Fld.Lev.mem_primes _).1 hv.1)), hv.2⟩
  · rw [Finset.mem_filter]
    refine ⟨(Fld.Lev.prime_mem_primes _).2 (Or.inr (Place.mem_prime_self _ _)), ?_⟩
    rw [← F.mover_smul]; exact hq.deep.smul (F.mover_mem _)
  · rw [Finset.mem_filter, Fld.Lev.prime_mem_primes]; exact fun h => hw h.1

theorem exists_unit {T : F.Lev} (hT : T.Full) {q : Marked p} (hq : q.IsDeep F.G) (hw : q.w ∉ T) :
    ∃ ψ ∈ (T.add q.w).homs ℤ_[p], ψ (Lines.inK F.G q.τ) ∉ maximalIdeal ℤ_[p] := by
  by_contra H
  push Not at H
  have le : T ≤ T.add q.w := Set.subset_union_left
  have hT' : (T.add q.w).Full := BaseChange₃.full_mono hT ⟨le, fun w hw' hwT => by
    rcases hw' with h | ⟨a, ha, rfl⟩
    · exact absurd h hwT
    · exact hq.deep.smul ha⟩
  have hNM : T.homs ℤ_[p] ≤ (T.add q.w).homs ℤ_[p] := fun ψ hψ => homs_mono le hψ
  have hpm : (p : ℤ_[p]) ∈ maximalIdeal ℤ_[p] := by
    rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.mem_span_singleton_self _
  have key : (T.add q.w).homs ℤ_[p] ≤ T.homs ℤ_[p] ⊔ maximalIdeal ℤ_[p] • (T.add q.w).homs ℤ_[p] := by
    intro ψ hψ
    obtain ⟨hadd, hcont, hin⟩ := ((T.add q.w).mem_homs_iff_continuous inferInstance).1 hψ
    have hm : ∀ g ∈ clKer F.G T.set, ψ g ∈ maximalIdeal ℤ_[p] := by
      rw [maximalIdeal_eq]
      refine mem_of_clKer hadd hcont 1 fun w hwT x hx => ?_
      by_cases hw' : w ∈ (T.add q.w).set
      · rw [← maximalIdeal_eq]
        exact mem_of_tau hadd hcont hq (H ψ hψ) (hw'.resolve_left hwT) x hx
      · rw [hin w hw' x hx]; exact zero_mem _
    have hbar : BaseChange₃.bar ψ ∈ T.homs (ZMod p) := by
      refine ⟨fun a b => by simp only [BaseChange₃.bar, hadd, map_add], fun g hg => ?_⟩
      have := hm g hg
      rw [← PadicInt.ker_toZMod, RingHom.mem_ker] at this
      exact this
    have tors : ∀ w ∈ T, ¬ Place.IsDeep F.G w → ∀ g : F.G, ↑g ∈ w.D →
        IsOfFinOrder (cl (w.D ⊓ F.G) Set.univ ↑g) → BaseChange₃.bar ψ g = 0 := fun w _ _ g hg o => by
      simp only [BaseChange₃.bar, eq_zero_of_tors hadd hcont hg o, map_zero]
    obtain ⟨η, hηN, hηb⟩ := BaseChange₃.exists_lift hT hbar tors
    have hdiv : ∀ g, ψ g - η g ∈ Ideal.span {(p : ℤ_[p])} := fun g => by
      rw [← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, sub_eq_zero]
      exact (congrFun hηb g).symm
    choose χ hχ using fun g => Ideal.mem_span_singleton'.1 (hdiv g)
    have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
    have hηM := hNM hηN
    have hχM : χ ∈ (T.add q.w).homs ℤ_[p] := by
      refine ⟨fun a b => mul_right_cancel₀ hp0 ?_, fun g hg => (mul_eq_zero.1 ?_).resolve_right hp0⟩
      · rw [add_mul, hχ, hχ, hχ, hadd, hηM.1]; ring
      · rw [hχ, hψ.2 g hg, hηM.2 g hg, sub_zero]
    have e : ψ = η + (p : ℤ_[p]) • χ := funext fun g => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [mul_comm, hχ]; ring
    rw [e]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hηN)
      (Submodule.mem_sup_right (Submodule.smul_mem_smul hpm hχM))
  have hle := Submodule.le_of_le_smul_of_le_jacobson_bot (homs_fg _)
    (jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge key
  have eq : (T.add q.w).homs ℤ_[p] = T.homs ℤ_[p] := le_antisymm hle hNM
  have h1 := BaseChange₃.finrank_homs hT
  have h2 := BaseChange₃.finrank_homs hT'
  rw [eq] at h2
  have := card_lt (T := T) hq hw
  omega

end Unit

section Good
variable {E : ImagQuad p} {F : Fld E} {S T₀ : F.Lev} {n : ℕ} {O : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [CA.IsCNL O] [PComplete p O] {ρ : MatRep F.G (Fin n) O} {χ : F.G →* Oˣ} {g : F.G}

theorem toLevelGroup_eq_one_of_mem_inertia {v : Place p} (hv : v ∉ S) {x : F.G} (hx : (x : 𝔾 p) ∈ v.I) : toG S x = 1 := by
  have : S.toCl x = 1 := (cl_coe x).symm.trans (cl_eq_one_of_mem_I hv hx)
  show ClassGroupModTorsion.mk S (S.toCl x) = 1
  rw [this, map_one]

theorem toLevelGroup_eq_one_of_mem_ramificationKernel {x : F.G} (hx : (x : 𝔾 p) ∈ ramKer F.G S.set) : toG S x = 1 := by
  have : S.toCl x = 1 := (cl_coe x).symm.trans (cl_eq_one_of_mem_ramKer hx)
  show ClassGroupModTorsion.mk S (S.toCl x) = 1
  rw [this, map_one]

theorem frob_data (pair : IsPair S ρ χ) (le : S ≤ T₀) {q : Marked p} (hover : q.IsOver F.G)
    (hnew : ∀ h : 𝔾 p, h • q.w ∉ T₀.set) (hram : (g : 𝔾 p)⁻¹ * q.φ ∈ ramKer F.G T₀.set)
    {v : Place p} (hv : v ∈ Place.prime F.G q.w) {φ : F.G} (hφ : v.IsFrob F.G φ) :
    toG S φ = toG S g ∧ (ρ φ).charpoly = (ρ g).charpoly ∧ χ φ = χ g := by
  obtain ⟨a, ha, rfl⟩ := hv
  have hvS : a • q.w ∉ S := fun h => hnew a (le h)
  have hqφ : q.φ ∈ F.G := hover.isFrob.1
  let A : F.G := ⟨a, ha⟩
  let Φ : F.G := ⟨q.φ, hqφ⟩
  have hx := (hover.isFrob.smul ha).isFrob_iff.1 hφ
  let x : F.G := (A * Φ * A⁻¹)⁻¹ * φ
  have hxI : (x : 𝔾 p) ∈ (a • q.w).I := (Subgroup.mem_inf.1 hx).1
  let y : F.G := g⁻¹ * Φ
  have hyR : (y : 𝔾 p) ∈ ramKer F.G S.set := ramKer_mono le_rfl le hram
  have eφ : φ = A * g * y * A⁻¹ * x := by simp only [x, y]; group
  have ρx : ρ x = 1 := pair.rep.unr x ⟨_, hvS, hxI⟩
  have ρy : ρ y = 1 := pair.rep.ramKer S.isLevel.stable hyR
  have Gx : toG S x = 1 := toLevelGroup_eq_one_of_mem_inertia hvS hxI
  have Gy : toG S y = 1 := toLevelGroup_eq_one_of_mem_ramificationKernel hyR
  have χx : χ x = 1 := pair.level x Gx
  have χy : χ y = 1 := pair.level y Gy
  refine ⟨?_, ?_, ?_⟩
  · rw [eφ, map_mul, map_mul, map_mul, map_mul, Gx, Gy, mul_one, mul_one, map_inv]
    exact mul_inv_cancel_comm _ _
  · rw [eφ, map_mul, map_mul, map_mul, map_mul, ρx, ρy, mul_one, mul_one]
    have := Matrix.charpoly_units_conj (ρ.toHomUnits A) (ρ g)
    rwa [MonoidHom.coe_toHomUnits, Matrix.inv_eq_left_inv (B := ρ A⁻¹) (by rw [← map_mul, inv_mul_cancel, map_one])] at this
  · rw [eφ, map_mul, map_mul, map_mul, map_mul, χx, χy, mul_one, mul_one, map_inv]
    exact mul_inv_cancel_comm _ _

theorem exists_good_prime (pair : IsPair S ρ χ) (reg : IsReg S ρ χ g) (good : IsGood S T₀ ρ χ) :
    ∃ q : Marked p, q.IsDeep F.G ∧ q.w ∉ T₀ ∧ IsGood S (T₀.add q.w) ρ χ := by
  obtain ⟨q, hover, -, -, hnew, hram, heps, -, -⟩ :=
    chebotarev (K := F.K) T₀.isLevel.toIsPrimeSet g.2 (𝓜 := ∅) Set.countable_empty
  have hdeep : q.w.IsDeep F.G :=
    (hover.isFrob.isDeep_iff (K := F.K) hover.moving.not_mem_pPlaces).2 (heps.trans (by exact reg.eps))
  have hw : q.w ∉ T₀ := by simpa using hnew 1
  have le : S ≤ T₀ := good.le
  refine ⟨q, ⟨hover, hdeep⟩, hw, ⟨⟨⟨le.trans Set.subset_union_left, fun v hv hvS => ?_⟩,
    fun v hv hvS φ hφ => ?_⟩, fun v hv hvS φ hφ => ?_⟩⟩
  · rcases hv with hv | ⟨a, ha, rfl⟩
    · exact good.deep v hv hvS
    · exact hdeep.smul ha
  · rcases hv with hv | hv
    · exact good.inf v hv hvS φ hφ
    · rw [(frob_data pair le hover hnew hram hv hφ).1]; exact reg.inf
  · rcases hv with hv | hv
    · exact good.euler v hv hvS φ hφ
    · obtain ⟨-, e1, e2⟩ := frob_data pair le hover hnew hram hv hφ
      rw [e1, e2]; exact reg.ne

end Good

end ArtinAllFieldsProofs.CharacterZeros.LevelAux
