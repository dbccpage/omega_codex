import Gln.AnabelianGeometry.PadicSection.Excision.Lifting
import Gln.AnabelianGeometry.PadicSection.Excision.Genus
import Gln.AnabelianGeometry.PadicSection.Excision.Sylow

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Excision
open SectionsAndComplements.FunctionField₂ Curve Filter Topology
open scoped Pointwise IntermediateField ENNReal NNReal

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {Z₀ : X.Cover} {v : ValuationSubring X.Ω}

namespace DoubleCover
open MulAction

variable {W Y Z : X.Cover} {P : Subgroup X.Galois} {γ σ : X.Galois} {n : ℕ} {s t : X.Ω}

theorem apply_eq_of_mem (hσ : σ ∈ W.fixingSubgroup) (hs : s ∈ W) : σ s = s := hσ ⟨s, hs⟩

theorem conj_mem_fixingSubgroup (hγ : γ ∈ Z.fixingSubgroup)
    (hσ : σ ∈ (Z ⊔ X.geometric).fixingSubgroup) : γ⁻¹ * σ * γ ∈ (Z ⊔ X.geometric).fixingSubgroup := by
  rw [mem_fixingSubgroup_sup] at hσ ⊢
  exact ⟨mul_mem (mul_mem (inv_mem hγ) hσ.1) hγ, (normal_fixingSubgroup _).conj_mem' _ hσ.2 _⟩

theorem apply_div_pow (hs : IsUnramifiedAt W v n s) (hσ : σ ∈ W.fixingSubgroup) :
    (σ s / s) ^ n = 1 := by
  rw [div_pow, ← map_pow, apply_eq_of_mem hσ hs.pow_mem, div_self (pow_ne_zero _ hs.ne_zero)]

theorem isUnramifiedAt_one : IsUnramifiedAt W v n 1 :=
  ⟨one_ne_zero, pow_mem W.one_mem _, fun _ _ => ⟨1, W.one_mem, rfl⟩⟩

theorem isUnramifiedAt_mul (hs : IsUnramifiedAt W v n s) (ht : IsUnramifiedAt W v n t) :
    IsUnramifiedAt W v n (s * t) := by
  refine ⟨mul_ne_zero hs.ne_zero ht.ne_zero, mul_pow s t n ▸ mul_mem hs.pow_mem ht.pow_mem, fun w hw => ?_⟩
  obtain ⟨a, ha, ea⟩ := hs.valuation w hw
  obtain ⟨b, hb, eb⟩ := ht.valuation w hw
  exact ⟨a * b, mul_mem ha hb, by rw [map_mul, map_mul, ea, eb]⟩

theorem isUnramifiedAt_mono (h : W ≤ Y) (hs : IsUnramifiedAt W v n s) : IsUnramifiedAt Y v n s :=
  ⟨hs.ne_zero, h hs.pow_mem, fun w hw => (hs.valuation w hw).imp fun _ ha => ⟨h ha.1, ha.2⟩⟩

theorem isUnramifiedAt_apply (hγ : γ ∈ decomposition Z v)
    (hs : IsUnramifiedAt (Z ⊔ X.geometric) v n s) : IsUnramifiedAt (Z ⊔ X.geometric) v n (γ s) := by
  refine ⟨by simpa using hs.ne_zero, map_pow γ s n ▸ apply_mem_sup hγ.1 hs.pow_mem, fun w hw => ?_⟩
  obtain ⟨a, ha, e⟩ := hs.valuation (γ⁻¹ • w) fun f hf =>
    (smul_eq_iff_forall.1 hγ.2 f).1 (hw (ValuationSubring.mem_inv_pointwise_smul_iff.1 hf))
  rw [← valuation_smul_eq_iff (σ := γ), smul_inv_smul] at e
  exact ⟨γ a, apply_mem_sup hγ.1 ha, e⟩

theorem hasRootOff_one : HasRootOff W v n 1 := ⟨fun _ => 1, by simp⟩

theorem hasRootOff_mul (hs : HasRootOff W v n s) (ht : HasRootOff W v n t) :
    HasRootOff W v n (s * t) := by
  obtain ⟨a, ha⟩ := hs
  obtain ⟨b, hb⟩ := ht
  refine ⟨fun x => a x * b x, fun x hx => ?_⟩
  obtain ⟨a₁, a₂, a₃⟩ := ha x hx
  obtain ⟨b₁, b₂, b₃⟩ := hb x hx
  exact ⟨by rw [mul_pow, a₁, b₁], by filter_upwards [a₂, b₂] with y h h'; rw [h, h'],
    fun σ hσ => by simp only [map_mul, a₃ σ hσ, b₃ σ hσ]⟩

theorem hasRootOff_apply (hγ : γ ∈ decomposition Z v) (hs : HasRootOff (Z ⊔ X.geometric) v n s) :
    HasRootOff (Z ⊔ X.geometric) v n (γ s) := by
  obtain ⟨a, ha⟩ := hs
  refine ⟨fun x => γ (a (γ⁻¹ • x)), fun x hx => ?_⟩
  obtain ⟨a₁, a₂, a₃⟩ := ha (γ⁻¹ • x)
    (mt (smul_mem_pointsOver_of_smul_eq (inv_mem hγ).1 (inv_mem hγ).2).1 hx)
  refine ⟨by rw [← map_pow, a₁], (((continuous_const_smul γ⁻¹).tendsto x).eventually a₂).mono
    fun y h => congrArg γ h, fun σ hσ => ?_⟩
  simpa [mul_smul] using congrArg γ (a₃ _ (conj_mem_fixingSubgroup hγ.1 hσ))

theorem mem_universalCover (hZ : X.IsEtale Z) (hv : X.IsTypeTwo v) (hn : n ≠ 0) (h0 : s ≠ 0)
    (hs : HasRootOff (Z ⊔ X.geometric) v n (s ^ n)) : s ∈ X.universalCover := by
  refine mem_universalCover_iff.2 fun w σ hw hσ => ?_
  have hW := le_universalCover_iff.1 (sup_le hZ.le X.geometric_le_universalCover) w σ hw hσ
  obtain ⟨x, hx, hfix⟩ := exists_fixed_notMem_pointsOver hv (Z ⊔ X.geometric) hw
  obtain ⟨a, ha⟩ := hs
  obtain ⟨a₁, -, a₃⟩ := ha x hx
  have ha0 : a x ≠ 0 := ne_zero_pow hn (a₁ ▸ pow_ne_zero n h0)
  have := mem_fixingSubgroup_geometric.1 (mem_fixingSubgroup_sup.1 hW).2 (s / a x)
    (isAlgebraic_of_pow_eq_one hn (by rw [div_pow, a₁, div_self (pow_ne_zero n h0)]))
  rwa [map_div₀, ← a₃ σ hW, hfix σ hσ, div_left_inj' ha0] at this

theorem index_stabilizer_eq (hP : IsProGroup p P) (s : X.Ω) : ∃ k, (stabilizer P s).index = p ^ k :=
  hP (stabilizer X.Galois s) (stabilizer_isOpen_of_isIntegral s)

theorem exists_finset_orbit (hP : IsProGroup p P) (s : X.Ω) :
    ∃ (S : Finset X.Ω) (k : ℕ), S.card = p ^ k ∧ s ∈ S ∧ (∀ t ∈ S, ∃ γ ∈ P, γ s = t) ∧
      ∀ γ ∈ P, ∀ t ∈ S, γ t ∈ S := by
  obtain ⟨k, hk⟩ := index_stabilizer_eq hP s
  rw [index_stabilizer] at hk
  have hfin : (orbit P s).Finite :=
    Set.finite_of_ncard_ne_zero (hk ▸ pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  refine ⟨hfin.toFinset, k, by rwa [← Set.ncard_eq_toFinset_card _ hfin], ?_⟩
  simp only [Set.Finite.mem_toFinset]
  exact ⟨mem_orbit_self s, fun t ⟨γ, h⟩ => ⟨γ, γ.2, h⟩,
    fun γ hγ t ht => mem_orbit_of_mem_orbit (⟨γ, hγ⟩ : P) ht⟩

theorem apply_eq_of_isProGroup (hP : IsProGroup p P) (hn : ¬ p ∣ n)
    (hs : IsUnramifiedAt (Z ⊔ X.geometric) v n s) (hσP : σ ∈ P)
    (hσ : σ ∈ (Z ⊔ X.geometric).fixingSubgroup) : σ s = s := by
  have hζ := apply_div_pow hs hσ
  have hfix := mem_fixingSubgroup_geometric.1 (mem_fixingSubgroup_sup.1 hσ).2 _
    (isAlgebraic_of_pow_eq_one (by rintro rfl; exact hn (dvd_zero p)) hζ)
  have hpow (m : ℕ) : (σ ^ m) s = (σ s / s) ^ m * s := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hfix, pow_succ,
        mul_assoc, div_mul_cancel₀ _ hs.ne_zero]
  obtain ⟨k, hk⟩ := hP.exists_pow_mem (U := stabilizer X.Galois s) (stabilizer_isOpen_of_isIntegral s) hσP
  rw [mem_stabilizer_iff, AlgEquiv.smul_def, hpow, mul_eq_right₀ hs.ne_zero] at hk
  exact eq_of_div_eq_one ((pow_eq_one_iff_of_coprime
    (((Fact.out : p.Prime).coprime_iff_not_dvd.2 hn).pow_left k)).1 ⟨hk, hζ⟩)

theorem isClosed_sup {N : Subgroup X.Galois} (hP : IsClosed (P : Set X.Galois))
    (hN : IsClosed (N : Set X.Galois)) (h : P ≤ Subgroup.normalizer (N : Set X.Galois)) :
    IsClosed ((P ⊔ N : Subgroup X.Galois) : Set X.Galois) := by
  rw [Subgroup.coe_mul_of_left_le_normalizer_right _ _ h]
  exact (hP.isCompact.mul hN.isCompact).isClosed

theorem exists_descent (hY : X.IsEtale Y) (hle : Z₀ ≤ Y) (hP : IsClosed (P : Set X.Galois))
    (hP₀ : P ≤ Z₀.fixingSubgroup)
    (hnorm : P ≤ Subgroup.normalizer ((Y ⊔ X.geometric).fixingSubgroup : Set X.Galois))
    (hgeom : ∀ σ ∈ P, σ ∈ X.geometric.fixingSubgroup → σ ∈ Y.fixingSubgroup) :
    ∃ Z, Z₀ ≤ Z ∧ X.IsEtale Z ∧ P ≤ Z.fixingSubgroup ∧ Z ⊔ X.geometric = Y ⊔ X.geometric := by
  obtain ⟨L, hL⟩ : ∃ L : X.Cover, L.fixingSubgroup = P ⊔ (Y ⊔ X.geometric).fixingSubgroup :=
    ⟨_, InfiniteGalois.fixingSubgroup_fixedField
      ⟨_, isClosed_sup hP (InfiniteGalois.fixingSubgroup_isClosed _) hnorm⟩⟩
  have hLY : L ≤ Y ⊔ X.geometric := le_iff_fixingSubgroup_le.2 (le_sup_right.trans hL.ge)
  have hYL : Y ≤ X.geometric ⊔ L := le_iff_fixingSubgroup_le.2 fun σ hσ => by
    obtain ⟨hg, h⟩ := mem_fixingSubgroup_sup.1 hσ
    rw [hL, ← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right _ _ hnorm] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    obtain ⟨hbY, hbg⟩ := mem_fixingSubgroup_sup.1 hb
    exact mul_mem (hgeom a ha ((Subgroup.mul_mem_cancel_right _ hbg).1 hg)) hbY
  have := hY.finite
  obtain ⟨K, hKL, hK, hYK⟩ := exists_finite_le_sup hYL
  refine ⟨Z₀ ⊔ K, le_sup_left, (hY.of_le hle).sup
    ⟨hK, (hKL.trans hLY).trans (sup_le hY.le X.geometric_le_universalCover)⟩,
    fun σ hσ => mem_fixingSubgroup_sup.2
      ⟨hP₀ hσ, le_iff_fixingSubgroup_le.1 hKL (hL.ge (Subgroup.mem_sup_left hσ))⟩,
    le_antisymm (sup_le (sup_le (le_sup_of_le_left hle) (hKL.trans hLY)) le_sup_right)
      (sup_le (hYK.trans (sup_le le_sup_right (le_sup_of_le_left le_sup_right))) le_sup_right)⟩

theorem finiteDimensional_sup_simple (Z : X.Cover) [FiniteDimensional X.F Z] (s : X.Ω) :
    FiniteDimensional X.F ↥(Z ⊔ X.F⟮s⟯) :=
  have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := X.F) s)
  inferInstance

def GenusOneMod (Z : X.Cover) (v : ValuationSubring X.Ω) (n : ℕ) : Prop :=
  ∃ g : ℕ, X.genusAt (Z ⊔ X.geometric) v = g ∧ (g : ZMod n) = 1

theorem genusOneMod_of_inert [FiniteDimensional X.F Z] (hv : X.IsTypeTwo v) (hn : n.Prime) (hp : n ≠ p)
    (hs : IsUnramifiedAt (Z ⊔ X.geometric) v n s) (h : ∃ σ ∈ decomposition (Z ⊔ X.geometric) v, σ s ≠ s) :
    GenusOneMod (Z ⊔ X.F⟮s⟯) v n := by
  have := finiteDimensional_sup_simple Z s
  obtain ⟨g, hg, -⟩ := card_unramifiedCharacters Z hv hn hp
  obtain ⟨g', hg', -⟩ := card_unramifiedCharacters (Z ⊔ X.F⟮s⟯) hv hn hp
  have e := genusAt_of_inert hv hn hp hs h
  rw [hg, hg'] at e
  have e' : g' + n = n * g + 1 := by exact_mod_cast e
  exact ⟨g', hg', by simpa using congrArg (Nat.cast (R := ZMod n)) e'⟩

theorem GenusOneMod.adjoin [FiniteDimensional X.F Z] (h : GenusOneMod Z v n) (hv : X.IsTypeTwo v)
    (hn : n.Prime) (hp : n ≠ p) {S : Finset X.Ω} (hS : ∀ s ∈ S, IsUnramifiedAt (Z ⊔ X.geometric) v n s) :
    GenusOneMod (Z ⊔ .adjoin X.F S) v n := by
  classical
  induction S using Finset.induction generalizing Z with
  | empty => simpa using h
  | insert s S _ ih =>
    have := finiteDimensional_sup_simple Z s
    have hs := hS s (Finset.mem_insert_self _ _)
    rw [Finset.coe_insert, Set.insert_eq, IntermediateField.adjoin_union, ← sup_assoc]
    refine ih ?_ fun t ht =>
      isUnramifiedAt_mono (sup_le_sup_right le_sup_left _) (hS t (Finset.mem_insert_of_mem ht))
    by_cases! hd : ∀ σ ∈ decomposition (Z ⊔ X.geometric) v, σ s = s
    · rwa [GenusOneMod, genusAt_of_split hv hn hp hs hd]
    · exact genusOneMod_of_inert hv hn hp hs hd

theorem exists_genusOneMod (hZ : X.IsEtale Z₀) (hv : X.IsTypeTwo v)
    (hg : 2 ≤ X.genusAt (Z₀ ⊔ X.geometric) v) (hn : n.Prime) (hp : n ≠ p) (hP : IsProGroup p P)
    (hcl : IsClosed (P : Set X.Galois)) (hPD : P ≤ decomposition Z₀ v) :
    ∃ Z, Z₀ ≤ Z ∧ X.IsEtale Z ∧ P ≤ Z.fixingSubgroup ∧ GenusOneMod Z v n := by
  have := hZ.finite
  have hpn : ¬ p ∣ n := fun h => hp ((Nat.prime_dvd_prime_iff_eq Fact.out hn).1 h).symm
  obtain ⟨g, eg, hcard⟩ := card_unramifiedCharacters Z₀ hv hn hp
  have hg2 : 2 ≤ g := by rw [eg] at hg; exact_mod_cast hg
  obtain ⟨χ, ⟨s₀, hs₀, hχ⟩, hne⟩ := Set.exists_ne_of_one_lt_ncard
    (s := unramifiedCharacters (Z₀ ⊔ X.geometric) v n)
    (by rw [← Nat.card_coe_set_eq, hcard]; exact Nat.one_lt_pow (by omega) hn.one_lt) 1
  obtain ⟨s, hs, hroot, heq⟩ := exists_lift hv hpn hs₀
  obtain ⟨δ, hδ⟩ := Function.ne_iff.1 hne
  have h₁ := genusOneMod_of_inert hv hn hp hs
    ⟨δ, δ.2, fun h => hδ (by rw [hχ, ← heq _ δ.2, h, div_self hs.ne_zero, Pi.one_apply])⟩
  obtain ⟨S, -, -, hsS, horb, hstab⟩ := exists_finset_orbit hP s
  have hS : ∀ t ∈ S, IsUnramifiedAt (Z₀ ⊔ X.geometric) v n t ∧ t ∈ X.universalCover := fun t ht => by
    obtain ⟨γ, hγ, rfl⟩ := horb t ht
    exact ⟨isUnramifiedAt_apply (hPD hγ) hs,
      apply_mem_of_normal γ (mem_universalCover hZ hv hn.ne_zero hs.ne_zero hroot)⟩
  have := finiteDimensional_sup_simple Z₀ s
  have h₂ := h₁.adjoin hv hn hp fun t ht =>
    isUnramifiedAt_mono (sup_le_sup_right le_sup_left _) (hS t ht).1
  rw [sup_assoc, sup_of_le_right (IntermediateField.adjoin.mono X.F {s} S (by simpa using hsS))] at h₂
  obtain ⟨Z, h₀, hZ', hPZ, e⟩ := exists_descent
    (hZ.sup (isEtale_adjoin S.finite_toSet fun t ht => (hS t ht).2)) le_sup_left hcl
    (fun _ h => (hPD h).1)
    (Subgroup.le_normalizer_iff.2 fun γ hγ σ hσ => by
      rw [sup_right_comm, mem_fixingSubgroup_sup, mem_fixingSubgroup_adjoin] at hσ ⊢
      refine ⟨inv_inv γ ▸ conj_mem_fixingSubgroup (hPD (inv_mem hγ)).1 hσ.1, fun t ht => ?_⟩
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hσ.2 _ (hstab _ (inv_mem hγ) t ht)]
      exact γ.apply_symm_apply t)
    fun σ hσ hgeom => mem_fixingSubgroup_sup.2 ⟨(hPD hσ).1, mem_fixingSubgroup_adjoin.2 fun t ht =>
      apply_eq_of_isProGroup hP hpn (hS t ht).1 hσ (mem_fixingSubgroup_sup.2 ⟨(hPD hσ).1, hgeom⟩)⟩
  exact ⟨Z, h₀, hZ', hPZ, by rwa [GenusOneMod, e]⟩

theorem exists_prime (hp : 5 ≤ p) :
    ∃ n, n.Prime ∧ n ≠ p ∧ ∀ g : ℕ, (g : ZMod n) = 1 → ¬ p ∣ 2 ^ (2 * g) - 1 := by
  have small (m : ℕ) (h0 : 0 < m) (h : m < 5) : (m : ZMod p) ≠ 0 := fun e => by
    have := Nat.le_of_dvd h0 ((ZMod.natCast_eq_zero_iff _ _).1 e)
    omega
  obtain ⟨n, hn, hd⟩ := Nat.exists_prime_and_dvd (n := orderOf (4 : ZMod p)) fun h =>
    small 3 (by omega) (by omega) (by push_cast; linear_combination orderOf_eq_one_iff.1 h)
  have := Nat.le_of_dvd (by omega)
    (hd.trans (ZMod.orderOf_dvd_card_sub_one (by exact_mod_cast small 4 (by omega) (by omega))))
  refine ⟨n, hn, by omega, fun g hg h => ?_⟩
  have := Fact.mk hn
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow, sub_eq_zero, pow_mul] at h
  exact one_ne_zero (hg.symm.trans ((ZMod.natCast_eq_zero_iff _ _).2
    (hd.trans (orderOf_dvd_of_pow_eq_one (by simpa using h)))))

theorem exists_fixed_sqrt [FiniteDimensional X.F Z] (hp : 2 ≠ p) (hv : X.IsTypeTwo v)
    (hP : IsProGroup p P) (hPD : P ≤ decomposition Z v)
    (hcard : ¬ p ∣ Nat.card (unramifiedCharacters (Z ⊔ X.geometric) v 2) - 1) :
    ∃ s, IsUnramifiedAt (Z ⊔ X.geometric) v 2 s ∧ HasRootOff (Z ⊔ X.geometric) v 2 (s ^ 2) ∧
      (∀ γ ∈ P, γ s = s) ∧ ∃ σ ∈ decomposition (Z ⊔ X.geometric) v, σ s ≠ s := by
  let D := decomposition (Z ⊔ X.geometric) v
  let kummer (s : X.Ω) (σ : D) : X.Ω := σ.1 s / s
  let act (γ : P) (χ : D → X.Ω) (σ : D) : X.Ω := γ.1 (χ ⟨_, conj_mem_decomposition (hPD γ.2) σ.2⟩)
  have act_one (χ) : act 1 χ = χ := rfl
  have act_mul (γ δ χ) : act (γ * δ) χ = act γ (act δ χ) := rfl
  have act_kummer (γ s) : act γ (kummer s) = kummer (γ.1 s) := by funext σ; simp [act, kummer]
  let A := unramifiedCharacters (Z ⊔ X.geometric) v 2 \ {1}
  have hA (χ : A) : ∃ s, IsUnramifiedAt (Z ⊔ X.geometric) v 2 s ∧ χ.1 = kummer s :=
    χ.2.1.imp fun _ h => ⟨h.1, funext h.2⟩
  have act_mem (γ : P) (χ : A) : act γ χ.1 ∈ A := by
    obtain ⟨s, hs, e⟩ := hA χ
    refine ⟨⟨_, isUnramifiedAt_apply (hPD γ.2) hs, congrFun (e ▸ act_kummer γ s)⟩,
      fun (h : act γ χ.1 = 1) => χ.2.2 (?_ : χ.1 = 1)⟩
    rw [← act_one χ.1, ← inv_mul_cancel γ, act_mul, h]
    exact funext fun _ => map_one _
  let _ : MulAction P A :=
    { smul γ χ := ⟨_, act_mem γ χ⟩
      one_smul _ := Subtype.ext (act_one _)
      mul_smul _ _ _ := Subtype.ext (act_mul _ _ _) }
  obtain ⟨χ, hχ⟩ := exists_fixed_of_not_dvd_card (p := p) (G := P) (α := A)
    (by rwa [Nat.card_coe_set_eq, Set.ncard_sdiff_singleton_of_mem
      (show 1 ∈ unramifiedCharacters _ v 2 from ⟨1, isUnramifiedAt_one, by simp⟩), ← Nat.card_coe_set_eq])
    fun χ => by
      obtain ⟨s, -, e⟩ := hA χ
      obtain ⟨k, hk⟩ := index_stabilizer_eq hP s
      have hle : stabilizer P s ≤ stabilizer P χ := fun γ (h : γ.1 s = s) =>
        Subtype.ext (show act γ χ.1 = χ.1 by rw [e, act_kummer, h])
      exact ((Nat.dvd_prime_pow Fact.out).1 (hk ▸ Subgroup.index_dvd_of_le hle)).imp fun _ h => h.2
  obtain ⟨s₀, hs₀, e₀⟩ := hA χ
  obtain ⟨s, hs, hroot, heq⟩ := exists_lift hv
    (fun h => hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h).symm) hs₀
  have e : χ.1 = kummer s := e₀.trans (funext fun σ => (heq _ σ.2).symm)
  obtain ⟨σ, hσ⟩ := Function.ne_iff.1 (χ.2.2 : χ.1 ≠ 1)
  have hneg : χ.1 σ = -1 := (sq_eq_one_iff.1 (by rw [e]; exact apply_div_pow hs σ.2.1)).resolve_left hσ
  obtain ⟨S, k, hk, -, horb, hstab⟩ := exists_finset_orbit hP s
  have hS : ∀ t ∈ S, IsUnramifiedAt (Z ⊔ X.geometric) v 2 t ∧
      HasRootOff (Z ⊔ X.geometric) v 2 (t ^ 2) ∧ σ.1 t / t = -1 := fun t ht => by
    obtain ⟨γ, hγ, rfl⟩ := horb t ht
    have : act ⟨γ, hγ⟩ χ.1 σ = -1 := (congrFun (congrArg Subtype.val (hχ ⟨γ, hγ⟩)) σ).trans hneg
    rw [e, act_kummer] at this
    exact ⟨isUnramifiedAt_apply (hPD hγ) hs, map_pow γ s 2 ▸ hasRootOff_apply (hPD hγ) hroot, this⟩
  have hprod : IsUnramifiedAt (Z ⊔ X.geometric) v 2 (∏ t ∈ S, t) :=
    Finset.prod_induction _ _ (fun _ _ => isUnramifiedAt_mul) isUnramifiedAt_one fun t ht => (hS t ht).1
  refine ⟨_, hprod, ?_, fun γ hγ => ?_, σ, σ.2, fun h => ?_⟩
  · rw [← Finset.prod_pow]
    exact Finset.prod_induction _ _ (fun _ _ => hasRootOff_mul) hasRootOff_one fun t ht => (hS t ht).2.1
  · rw [map_prod]
    exact Finset.prod_nbij' γ γ.symm (hstab γ hγ) (hstab _ (inv_mem hγ)) (by simp) (by simp) (by simp)
  · rw [← div_eq_one_iff_eq hprod.ne_zero, map_prod, ← Finset.prod_div_distrib,
      Finset.prod_eq_pow_card fun t ht => (hS t ht).2.2, hk,
      ((Fact.out : p.Prime).odd_of_ne_two hp.symm).pow.neg_one_pow] at h
    norm_num at h

theorem isDoubleCoverAt_sqrt (hZ : X.IsEtale (Z ⊔ X.F⟮s⟯)) (hs : IsUnramifiedAt (Z ⊔ X.geometric) v 2 s)
    (hroot : HasRootOff (Z ⊔ X.geometric) v 2 (s ^ 2))
    (h : ∃ σ ∈ decomposition (Z ⊔ X.geometric) v, σ s ≠ s) : IsDoubleCoverAt Z (Z ⊔ X.F⟮s⟯) v := by
  classical
  obtain ⟨a, ha⟩ := hroot
  refine ⟨le_sup_left, hZ, h.imp fun σ h => ⟨h.1, fun h' => h.2 (mem_fixingSubgroup_sup_simple.1 h').2⟩,
    fun x => if a x = s then 0 else 1, fun x hx => ?_, fun σ hσ x hx => ?_⟩
  · exact ContinuousAt.continuousWithinAt (tendsto_nhds_of_eventually_eq
      ((ha x hx).2.1.mono fun y h => by simp only [h]))
  · obtain ⟨a₁, -, a₃⟩ := ha x hx
    have hne : -s ≠ s := fun h => hs.ne_zero (CharZero.neg_eq_self_iff.1 h)
    have hσs : σ s ^ 2 = s ^ 2 := by rw [← map_pow, apply_eq_of_mem hσ hs.pow_mem]
    rw [mem_fixingSubgroup_sup_simple, and_iff_right (mem_fixingSubgroup_sup.1 hσ).1]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 a₁ with e | e <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hσs with e' | e' <;> simp [a₃ σ hσ, e, e', hne]

theorem isClosed_decomposition (W : X.Cover) (v : ValuationSubring X.Ω) :
    IsClosed (decomposition W v : Set X.Galois) :=
  (InfiniteGalois.fixingSubgroup_isClosed W).inter (Curve.isClosed_stabilizer v)

theorem exists_isGaloisFixed (hc : Z₀ ⊓ X.geometric = ⊥) (hfix : X.IsGaloisFixed Z₀ v) (Y : X.Cover) :
    ∃ K ≤ X.geometric, Y ⊓ X.geometric ≤ K ∧ X.IsGaloisFixed (Y ⊔ K) v ∧
      Module.finrank X.F K ∣ Y.fixingSubgroup.relIndex (decomposition Z₀ v) := by
  obtain ⟨K, hK⟩ : ∃ K : X.Cover, K.fixingSubgroup = decomposition Y v ⊔ X.geometric.fixingSubgroup :=
    ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨_, isClosed_sup (isClosed_decomposition Y v)
      (InfiniteGalois.fixingSubgroup_isClosed _) Subgroup.le_normalizer_of_normal⟩⟩
  have hD : decomposition Y v ≤ K.fixingSubgroup := le_sup_left.trans hK.ge
  have hg : X.geometric.fixingSubgroup ≤ K.fixingSubgroup := le_sup_right.trans hK.ge
  refine ⟨K, le_iff_fixingSubgroup_le.2 hg, le_iff_fixingSubgroup_le.2 (hK.trans_le (sup_le
    (fun _ h => le_iff_fixingSubgroup_le.1 inf_le_left h.1) (le_iff_fixingSubgroup_le.1 inf_le_right))),
    isGaloisFixed_iff.2 fun σ hσ => ?_, ?_⟩
  · obtain ⟨δ, hδ, τ, hτ, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (hK.le (mem_fixingSubgroup_sup.1 hσ).2)
    exact ⟨δ, mem_fixingSubgroup_sup.2 ⟨hδ.1, hD hδ⟩, hδ.2,
      fun a ha => congrArg δ (mem_fixingSubgroup_geometric.1 hτ a ha).symm⟩
  let π := X.restrictConstants.toMonoidHom
  have hmap : (⊤ : Subgroup X.Galois).map π = (decomposition Z₀ v).map π := by
    refine le_antisymm ?_ (Subgroup.map_mono le_top)
    rintro _ ⟨σ, -, rfl⟩
    obtain ⟨τ, hτ, e⟩ := exists_fixing_eqOn_constants (Z := Z₀) (σ := σ)
      (mem_fixingSubgroup_inf_geometric.1 (by rw [hc, IntermediateField.fixingSubgroup_bot]; trivial))
    obtain ⟨δ, hδ, hv, e'⟩ := isGaloisFixed_iff.1 hfix τ hτ
    exact ⟨δ, ⟨hδ, hv⟩, restrictConstants_eq_iff.2 fun a ha => (e' a ha).trans (e a ha)⟩
  have hindex : K.fixingSubgroup.index = K.fixingSubgroup.relIndex (decomposition Z₀ v) := by
    rw [← Subgroup.relIndex_top_right, ← Subgroup.comap_map_eq_self (f := π) (H := K.fixingSubgroup)
      fun _ h => hg (restrictConstants_eq_one.1 h), Subgroup.relIndex_comap, Subgroup.relIndex_comap, hmap]
  rw [IntermediateField.finrank_eq_fixingSubgroup_index, hindex,
    ← Subgroup.inf_relIndex_right Y.fixingSubgroup]
  exact Subgroup.relIndex_dvd_of_le_left _ fun _ h => hD ⟨h.1, h.2.2⟩

end DoubleCover

open DoubleCover in
theorem exists_isDoubleCoverAt (hp : 5 ≤ p) (hZ : X.IsEtale Z₀) (hc : Z₀ ⊓ X.geometric = ⊥)
    (hv : X.IsTypeTwo v) (hfix : X.IsGaloisFixed Z₀ v) (hg : 2 ≤ X.genusAt (Z₀ ⊔ X.geometric) v) :
    ∃ Z Z', Z₀ ≤ Z ∧ IsDoubleCoverAt Z Z' v ∧ Z' ⊓ X.geometric = Z ⊓ X.geometric ∧
      ¬ p ∣ Module.finrank X.F ↥(Z ⊓ X.geometric) ∧ X.IsGaloisFixed Z' v := by
  obtain ⟨P, hPD, hP⟩ := exists_sylow p (DoubleCover.isClosed_decomposition Z₀ v)
  obtain ⟨n, hn, hnp, hcount⟩ := exists_prime hp
  obtain ⟨Z, hle, hZ, hPZ, g, eg, hg⟩ := exists_genusOneMod hZ hv hg hn hnp hP hPD.isClosed hPD.le
  have := hZ.finite
  obtain ⟨g', eg', hcard⟩ := card_unramifiedCharacters Z hv Nat.prime_two (by omega)
  obtain rfl : g = g' := by exact_mod_cast eg.symm.trans eg'
  obtain ⟨s, hs, hroot, hPs, hinert⟩ := exists_fixed_sqrt (Z := Z) (by omega) hv hP
    (fun _ h => ⟨hPZ h, (hPD.le h).2⟩) (by rw [hcard]; exact hcount g hg)
  have hY : X.IsEtale (Z ⊔ X.F⟮s⟯) := hZ.sup (isEtale_adjoin (Set.finite_singleton s)
    (Set.singleton_subset_iff.2 (mem_universalCover hZ hv two_ne_zero hs.ne_zero hroot)))
  have := hY.finite
  obtain ⟨K, hK, hYK, hfixed, hdvd⟩ := exists_isGaloisFixed hc hfix (Z ⊔ X.F⟮s⟯)
  have hpK : ¬ p ∣ Module.finrank X.F K := fun h => hPD.not_dvd _ (Z ⊔ X.F⟮s⟯).fixingSubgroup_isOpen
    (fun γ hγ => mem_fixingSubgroup_sup_simple.2 ⟨hPZ hγ, hPs γ hγ⟩) (h.trans hdvd)
  have hKe : X.IsEtale K := ⟨Module.finite_of_finrank_pos (Nat.pos_of_ne_zero fun h =>
    hpK (by rw [h]; exact dvd_zero p)), hK.trans X.geometric_le_universalCover⟩
  have e : Z ⊔ K ⊔ X.geometric = Z ⊔ X.geometric := by rw [sup_assoc, sup_of_le_right hK]
  have eK : (Z ⊔ K) ⊓ X.geometric = K := by
    rw [sup_inf_normal hK, sup_of_le_right ((inf_le_inf_right _ le_sup_left).trans hYK)]
  refine ⟨Z ⊔ K, Z ⊔ X.F⟮s⟯ ⊔ K, le_sup_of_le_left hle, ?_,
    by rw [eK, sup_inf_normal hK, sup_of_le_right hYK], by rwa [eK], hfixed⟩
  rw [← e] at hs hroot hinert
  rw [sup_right_comm]
  exact isDoubleCoverAt_sqrt (by rw [sup_right_comm]; exact hY.sup hKe) hs hroot hinert

end MainClauses.AnabelianReciprocity.PadicSection.Excision
