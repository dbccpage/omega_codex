import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.Statement
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.GaloisGroups
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrescribedQuadraticCharacter
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Pointwise
noncomputable section
namespace CMBaseChange
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory

theorem finite_subgroups_ge_of_finiteIndex {Γ : Type} [Group Γ] (N : Subgroup Γ) [N.FiniteIndex] : {H : Subgroup Γ | N ≤ H}.Finite := by
  refine Set.Finite.of_finite_image (f := fun H : Subgroup Γ => (QuotientGroup.mk '' (H : Set Γ) : Set (Γ ⧸ N)))
    (Set.toFinite _) ?_
  have key : ∀ H H' : Subgroup Γ, N ≤ H' → (QuotientGroup.mk '' (H : Set Γ) : Set (Γ ⧸ N)) =
      QuotientGroup.mk '' (H' : Set Γ) → H ≤ H' := fun H H' hN e x hx => by
    have : (x : Γ ⧸ N) ∈ QuotientGroup.mk '' (H' : Set Γ) := e ▸ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, e'⟩ := this
    have := hN (QuotientGroup.eq.1 e')
    simpa using mul_mem hy this
  exact fun H hH H' hH' e => le_antisymm (key _ _ hH' e) (key _ _ hH e.symm)

theorem exists_half_of_involution {α : Type} (c : α → α) (hc : ∀ a, c (c a) = a) (S : Finset α) (hS : ∀ a ∈ S, c a ≠ a) :
    ∃ T ⊆ S, (∀ a ∈ T, c a ∉ T) ∧ ∀ a ∈ S, a ∈ T ∨ c a ∈ T := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, subset_rfl, by simp, by simp⟩
  | insert a S ha ih =>
    obtain ⟨T, h1, h2, h3⟩ := ih fun x hx => hS x (Finset.mem_insert_of_mem hx)
    by_cases m : c a ∈ T
    · exact ⟨T, h1.trans (Finset.subset_insert _ _), h2, fun x hx => by
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact .inr m
        · exact h3 x hx⟩
    · refine ⟨insert a T, Finset.insert_subset_insert _ h1, fun x hx => ?_, fun x hx => ?_⟩
      · rcases Finset.mem_insert.1 hx with rfl | hx
        · exact fun h => (Finset.mem_insert.1 h).elim (hS _ (Finset.mem_insert_self _ _)) m
        · refine fun h => (Finset.mem_insert.1 h).elim (fun e => m ?_) (h2 x hx)
          rw [← e, hc]; exact hx
      · rcases Finset.mem_insert.1 hx with rfl | hx
        · exact .inl (Finset.mem_insert_self _ _)
        · exact (h3 x hx).imp (Finset.mem_insert_of_mem) Finset.mem_insert_of_mem

theorem exists_prime_order_character_trivial_on_normal {Γ : Type} [Group Γ] (N H D : Subgroup Γ) [N.FiniteIndex] (hD : H = D ⊔ N)
    (hn : ∀ h ∈ H, ∀ g ∈ N, h * g * h⁻¹ ∈ N) (hne : H ≠ N) {n : ℕ}
    (hs : ∀ g ∈ derivedSeries D n, (g : Γ) ∈ N) :
    ∃ r : ℕ, r.Prime ∧ ∃ φ : H →* Multiplicative (ZMod r), (∀ h : H, (h : Γ) ∈ N → φ h = 1) ∧ ∃ g, φ g ≠ 1 := by
  have hDH : D ≤ H := hD ▸ le_sup_left
  have hNH : N ≤ H := hD ▸ le_sup_right
  let N' : Subgroup H := N.subgroupOf H
  have : N'.Normal := ⟨fun g hg h => by
    simpa [N', Subgroup.mem_subgroupOf] using hn h h.2 g (Subgroup.mem_subgroupOf.1 hg)⟩
  have : N'.FiniteIndex := inferInstance
  have hne' : N' ≠ ⊤ := fun e => hne (le_antisymm (fun x hx => by
    have : (⟨x, hx⟩ : H) ∈ N' := e ▸ Subgroup.mem_top _
    exact Subgroup.mem_subgroupOf.1 this) hNH)
  let f : D →* H ⧸ N' := (QuotientGroup.mk' N').comp (Subgroup.inclusion hDH)
  have hf : Function.Surjective f := by
    let K : Subgroup H := f.range.comap (QuotientGroup.mk' N')
    have hK : H ≤ K.map H.subtype := by
      conv_lhs => rw [hD]
      refine sup_le (fun d hd => ⟨⟨d, hDH hd⟩, ⟨⟨d, hd⟩, rfl⟩, rfl⟩) fun g hg => ⟨⟨g, hNH hg⟩, ?_, rfl⟩
      have hg' : (⟨g, hNH hg⟩ : H) ∈ N' := hg
      show QuotientGroup.mk' N' _ ∈ f.range
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff _).2 hg']
      exact one_mem _
    intro q
    obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective N' q
    obtain ⟨h', m, e⟩ := hK h.2
    obtain rfl : h' = h := Subtype.ext e
    exact m
  have h1 : derivedSeries (H ⧸ N') n = ⊥ := by
    rw [← map_derivedSeries_eq hf, Subgroup.map_eq_bot_iff]
    intro g hg
    exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2 (hs g hg))
  have h2 : derivedSeries H n ≤ N' := by
    rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective N'), Subgroup.map_eq_bot_iff] at h1
    simpa using h1
  obtain ⟨r, hr, φ, a, b⟩ := WeilDeligneTheory.B.exists_psi N' hne' h2
  exact ⟨r, hr, φ, fun h hh => a h (Subgroup.mem_subgroupOf.2 hh), b⟩

theorem decomposition_smul (t : G) (P : Ideal Zb) : Dec (t • P) = MulAut.conj t • Dec P := by
  ext x
  rw [mem_Dec_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  simp [MulAut.smul_def]

theorem dec_smul_inf_sup_eq_conj {t : G} {A N : Subgroup G} (hA : MulAut.conj t • A = A) (hN : MulAut.conj t • N = N) (P : Ideal Zb) :
    (Dec (t • P) ⊓ A) ⊔ N = MulAut.conj t • ((Dec P ⊓ A) ⊔ N) := by
  rw [Subgroup.smul_sup, Subgroup.smul_inf, hA, hN, decomposition_smul]

theorem conj_smul_eq_of_conj_mem {t : G} {A : Subgroup G} (h : ∀ g ∈ A, t * g * t⁻¹ ∈ A) (h' : ∀ g ∈ A, t⁻¹ * g * t ∈ A) :
    MulAut.conj t • A = A := by
  ext x
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  simp only [MulAut.smul_def, MulAut.conj_inv_apply]
  exact ⟨fun m => by simpa [mul_assoc] using h _ m, h' x⟩

section cx
variable {c : G}
theorem complexConj_commute_of_isCMField (hc : AutomorphicRepresentationsGL.IsCx c) (L : Fld) [NumberField L] [IsCMField L] (h : G) {y : Qb} (hy : y ∈ L) : h (c y) = c (h y) := by
  have e := AutomorphicRepresentationsGL.La.cc_eq hc (⟨y, hy⟩ : L)
  obtain ⟨φ, hφ⟩ := hc
  refine φ.injective ?_
  rw [hφ]
  have := IsCMField.complexEmbedding_complexConj L ((φ.comp (h : Qb →+* Qb)).comp (algebraMap L Qb)) ⟨y, hy⟩
  exact (congrArg (fun z => φ (h z)) e).symm.trans this

theorem complexConj_commutator_mem_gal (hc : AutomorphicRepresentationsGL.IsCx c) (L : Fld) [NumberField L] [IsCMField L] (h : G) : h⁻¹ * c * h * c ∈ Gal L :=
  mem_Gal.2 fun y hy => by
    have e : c (c (h y)) = h y := by
      have := DFunLike.congr_fun (AutomorphicRepresentationsGL.La.complexConjugation_sq hc) (h y); simpa using this
    simp only [AlgEquiv.mul_apply]
    rw [complexConj_commute_of_isCMField hc L h hy, e]
    simp

theorem inv_eq_self_of_isCx (hc : AutomorphicRepresentationsGL.IsCx c) : c⁻¹ = c := inv_eq_of_mul_eq_one_left (AutomorphicRepresentationsGL.La.complexConjugation_sq hc)

theorem conj_smul_eq_of_isCx_of_gal_le (hc : AutomorphicRepresentationsGL.IsCx c) (L : Fld) [NumberField L] [IsCMField L] {H : Subgroup G} (hL : Gal L ≤ H) :
    MulAut.conj c • H = H := by
  have k : ∀ g ∈ H, c * g * c ∈ H := fun g hg => by
    have := mul_mem hg (hL (complexConj_commutator_mem_gal hc L g))
    simpa [mul_assoc] using this
  exact conj_smul_eq_of_conj_mem (by simpa [inv_eq_self_of_isCx hc] using k) (by simpa [inv_eq_self_of_isCx hc] using k)

theorem conj_smul_gal_of_isCx (hc : AutomorphicRepresentationsGL.IsCx c) (F : Fld) [NumberField F] [IsCMField F] : MulAut.conj c • Gal F = Gal F := by
  have k : ∀ g ∈ Gal F, c * g * c ∈ Gal F := fun g hg => mem_Gal.2 fun x hx => by
    have m : c x ∈ F := by
      rw [← AutomorphicRepresentationsGL.La.cc_eq hc (⟨x, hx⟩ : F)]; exact SetLike.coe_mem _
    have e : c (c x) = x := by
      have := DFunLike.congr_fun (AutomorphicRepresentationsGL.La.complexConjugation_sq hc) x; simpa using this
    simp only [AlgEquiv.mul_apply]
    rw [mem_Gal.1 hg _ m, e]
  exact conj_smul_eq_of_conj_mem (by simpa [inv_eq_self_of_isCx hc] using k) (by simpa [inv_eq_self_of_isCx hc] using k)

end cx
end CMBaseChange
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Pointwise WithZeroTopology
noncomputable section
namespace CMBaseChange
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL BaseChangeAndInduction AutomorphicTensorProduct

theorem exists_localCharacter_cycExt_gal_le_ker {k : Fld} [NumberField k] (v : AutomorphicTensorProduct.Pl k) (P : Ideal Zb) (hP : P.IsMaximal) (ho : P.under (𝓞 k) = v.asIdeal)
    {d : ℕ} (hd : d.Prime) (ψ : AutomorphyLiftingStatement.loc k P →* Multiplicative (ZMod d)) (M : Fld) [FiniteDimensional ℚ M]
    (h : ∀ g : AutomorphyLiftingStatement.loc k P, (g : G) ∈ Gal M → ψ g = 1) :
    ∃ η : Chr (ptV k v), Continuous η ∧ η ^ d = 1 ∧ ∀ (k' : Fld) [NumberField k'] s σ ξ (C : CycExt k k' d s σ ξ),
      ξ.loc v = η → ∀ g : AutomorphyLiftingStatement.loc k P, (g : G) ∈ Gal k' → ψ g = 1 := by
  have : NeZero d := ⟨hd.ne_zero⟩
  let x : Pt := ⟨k, inferInstance, v, P, hP, ho⟩
  obtain ⟨χ, hχ⟩ := WeilDeligneTheory.B.exists_chi (rec' ClassFieldsTheory.classFieldTheory_of_reciprocity weil) weil x ψ M h
  let η : (v.adicCompletion k)ˣ →* ℂˣ := (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.zc d).comp χ
  have hc : Continuous η := by
    refine continuous_of_continuousAt_one η (continuousAt_const.congr (f := fun _ => 1) ?_)
    filter_upwards [WeilDeligneTheory.pow_nhds v hd.ne_zero] with a ⟨y, e⟩
    show 1 = AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.zc d (χ a)
    rw [e, map_pow, WeilDeligneTheory.pow_r, map_one]
  refine ⟨η, hc, ?_, ?_⟩
  · ext a
    show ((AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.zc d (χ a)) ^ d : ℂˣ).1 = 1
    rw [← map_pow, WeilDeligneTheory.pow_r, map_one]; rfl
  · intro k' _ s σ ξ C hξ g hg
    obtain ⟨θ, hk, ha⟩ := C.eta
    have hθ : Continuous θ := cont_fin (N := k') inferInstance fun g hg => (hk g).2 hg
    let D1 : x.D →* ℂˣ := θ.comp (Subgroup.inclusion inf_le_right)
    let D2 : x.D →* ℂˣ := (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.zc d).comp ψ
    have e : D1 g = D2 g := WeilDeligneTheory.B.ext_D weil x D1 D2 (k' ⊔ M) inferInstance (fun g hg => by
      have hg' := AutomorphyLiftingStatement.mem_Gal_sup.1 hg
      show θ _ = AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.zc d (ψ g)
      rw [(hk _).2 hg'.1, h g hg'.2, map_one]) (fun g hg => by
      let w : x.W := ⟨g, hg⟩
      have e1 := ((hecke' ClassFieldsTheory.classFieldTheory_of_reciprocity weil).spec k _ θ hθ).2.2.2 v P hP ho w ⟨g, g.2.2⟩ _ rfl (isConcentratedAt_localIdeleInclusion v (weilReciprocityMap x w))
      have e2 : ξ.loc v (weilReciprocityMap x w) = ξ.χ (localIdeleEmbedding₂ v (weilReciprocityMap x w)) := Hecke.loc_apply ξ v _
      have e3 := ha (localIdeleEmbedding₂ v (weilReciprocityMap x w))
      have e4 : ξ.loc v (weilReciprocityMap x w) = AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.zc d (χ (weilReciprocityMap x w)) := by rw [hξ]; rfl
      rw [hχ w] at e4
      exact (e1.symm.trans (e3.symm.trans (e2.symm.trans e4)))) g
    have e5 : D1 g = 1 := (hk _).2 hg
    exact AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.zc_injective d ((e.symm.trans e5).trans (map_one _).symm)
end CMBaseChange
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Pointwise
noncomputable section
namespace CMBaseChange
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL BaseChangeAndInduction AutomorphicTensorProduct

def relDecompGroup (L k : Fld) (P : Ideal Zb) : Subgroup G := (Dec P ⊓ Gal k) ⊔ Gal L

theorem gal_le_relDecompGroup (L k : Fld) (P : Ideal Zb) : Gal L ≤ relDecompGroup L k P := le_sup_right

theorem relDecompGroup_anti (L : Fld) {k k' : Fld} (h : k ≤ k') (P : Ideal Zb) : relDecompGroup L k' P ≤ relDecompGroup L k P :=
  sup_le_sup_right (inf_le_inf_left _ (Gal_anti h)) _

theorem relDecompGroup_complexConj_smul {c : G} (hc : IsCx c) (L F : Fld) [NumberField L] [IsCMField L] [NumberField F] [IsCMField F] (P : Ideal Zb) :
    relDecompGroup L F (c • P) = relDecompGroup L F P := by
  have := dec_smul_inf_sup_eq_conj (conj_smul_gal_of_isCx hc F) (conj_smul_eq_of_isCx_of_gal_le hc L le_rfl) P
  exact this.trans (conj_smul_eq_of_isCx_of_gal_le hc L (gal_le_relDecompGroup L F P))

theorem exists_maximal_relDecompGroup {L k : Fld} [FiniteDimensional ℚ L] {B : Set (Ideal Zb)} {P₁ : Ideal Zb} (h₁ : P₁ ∈ B)
    (hne : ¬ Dec P₁ ⊓ Gal k ≤ Gal L) : ∃ P₀ ∈ B, relDecompGroup L k P₀ ≠ Gal L ∧ ∀ P ∈ B, relDecompGroup L k P₀ ≤ relDecompGroup L k P → relDecompGroup L k P = relDecompGroup L k P₀ := by
  have : (Gal L).FiniteIndex := gal_fi inferInstance
  have hf : (relDecompGroup L k '' B).Finite := (finite_subgroups_ge_of_finiteIndex (Gal L)).subset (by
    rintro _ ⟨P, -, rfl⟩; exact gal_le_relDecompGroup L k P)
  obtain ⟨m, hm, hmax⟩ := hf.exists_le_maximal (Set.mem_image_of_mem _ h₁)
  obtain ⟨P₀, h₀, rfl⟩ := hmax.prop
  refine ⟨P₀, h₀, fun e => hne ?_, fun P hP hle => le_antisymm (hmax.le_of_ge (Set.mem_image_of_mem _ hP) hle) hle⟩
  exact (le_sup_left.trans hm).trans e.le

theorem exists_prime_order_character_relDecompGroup {k₀ L k : Fld} [NumberField L] (g₀ : GalOver k₀ L) (hk : k₀ ≤ k) (P : Ideal Zb) (hP : P.IsMaximal)
    (hne : relDecompGroup L k P ≠ Gal L) : ∃ d : ℕ, d.Prime ∧ ∃ φ : relDecompGroup L k P →* Multiplicative (ZMod d),
      (∀ h : relDecompGroup L k P, (h : G) ∈ Gal L → φ h = 1) ∧ ∃ g, φ g ≠ 1 := by
  have : (Gal L).FiniteIndex := gal_fi inferInstance
  obtain ⟨n, hn⟩ := WeilDeligneTheory.B.dec_solv L P
  have hle : relDecompGroup L k P ≤ Gal k₀ := sup_le (inf_le_right.trans (Gal_anti hk)) (Gal_anti g₀.1)
  refine exists_prime_order_character_trivial_on_normal (Gal L) (relDecompGroup L k P) (Dec P ⊓ Gal k) rfl (fun h hh g hg => g₀.2 h (hle hh) g hg) hne (n := n) fun g hg => ?_
  let f : (Dec P ⊓ Gal k : Subgroup G) →* Dec P := Subgroup.inclusion inf_le_left
  exact hn (f g) (map_derivedSeries_le_derivedSeries f n ⟨g, hg, rfl⟩)

theorem relDecompGroup_smul_eq_conj {k₀ L k k' : Fld} [NumberField k] (g₀ : GalOver k₀ L) (hk : k₀ ≤ k) (hk' : k ≤ k')
    (hn : ∀ t ∈ Gal k, ∀ g ∈ Gal k', t * g * t⁻¹ ∈ Gal k') {t : G} (ht : t ∈ Gal k) (P : Ideal Zb) :
    relDecompGroup L k' (t • P) = MulAut.conj t • relDecompGroup L k' P := by
  have hL : ∀ s ∈ Gal k, MulAut.conj s • Gal L = Gal L := fun s hs =>
    conj_smul_eq_of_conj_mem (g₀.2 s (Gal_anti hk hs)) (by
      simpa using g₀.2 s⁻¹ (Gal_anti hk (inv_mem hs)))
  exact dec_smul_inf_sup_eq_conj (conj_smul_eq_of_conj_mem (hn t ht) (by simpa using hn t⁻¹ (inv_mem ht))) (hL t ht) P

theorem conj_mem_gal_of_cycExt {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {ξ : Hecke k} (C : CycExt k k' d s σ ξ) :
    ∀ t ∈ Gal k, ∀ g ∈ Gal k', t * g * t⁻¹ ∈ Gal k' := fun t ht g hg => by
  obtain ⟨θ, hθ, -⟩ := C.eta
  have hgk := Gal_anti C.le hg
  have h1 : θ ((⟨t, ht⟩ : Gal k) * ⟨g, hgk⟩ * (⟨t, ht⟩ : Gal k)⁻¹) = 1 := by
    rw [map_mul, map_mul, map_inv, (hθ ⟨g, hgk⟩).2 hg, mul_one, mul_inv_cancel]
  have h2 := (hθ _).1 h1
  simpa using h2

theorem not_relDecompGroup_le_of_cycExt {k₀ L k : Fld} [NumberField k] [FiniteDimensional ℚ L] (g₀ : GalOver k₀ L) (hk : k₀ ≤ k) {d : ℕ} (hd : d.Prime)
    (v : AutomorphicTensorProduct.Pl k) (P : Ideal Zb) (hP : P.IsMaximal) (ho : P.under (𝓞 k) = v.asIdeal)
    (φ : relDecompGroup L k P →* Multiplicative (ZMod d)) (hφ : ∀ h : relDecompGroup L k P, (h : G) ∈ Gal L → φ h = 1) (hg : ∃ g, φ g ≠ 1) :
    ∃ η : Chr (ptV k v), Continuous η ∧ η ^ d = 1 ∧ ∀ (k' : Fld) [NumberField k'] s σ ξ (C : CycExt k k' d s σ ξ),
      ξ.loc v = η → ∀ (Q : Ideal Zb), Q.IsMaximal → Q.under (𝓞 k) = v.asIdeal → relDecompGroup L k Q = relDecompGroup L k P → ¬ relDecompGroup L k P ≤ relDecompGroup L k' Q := by
  have hle : AutomorphyLiftingStatement.loc k P ≤ relDecompGroup L k P := le_sup_left
  obtain ⟨η, h1, h2, h3⟩ := exists_localCharacter_cycExt_gal_le_ker v P hP ho hd (φ.comp (Subgroup.inclusion hle)) L fun g hg => hφ _ hg
  refine ⟨η, h1, h2, fun k' _ s σ ξ C hξ Q hQ hoQ hHQ hsub => ?_⟩
  obtain ⟨t, ht, et⟩ := trans_primes k P Q (ho.trans hoQ.symm)
  subst et
  have e1 : relDecompGroup L k (t • P) = MulAut.conj t • relDecompGroup L k P :=
    relDecompGroup_smul_eq_conj (L := L) g₀ hk le_rfl (fun t ht g hg => mul_mem (mul_mem ht hg) (inv_mem ht)) ht P
  have e2 : relDecompGroup L k' (t • P) = MulAut.conj t • relDecompGroup L k' P := relDecompGroup_smul_eq_conj (L := L) g₀ hk C.le (conj_mem_gal_of_cycExt C) ht P
  rw [hHQ] at e1
  rw [e2] at hsub
  have hsub' : relDecompGroup L k P ≤ relDecompGroup L k' P :=
    (Subgroup.pointwise_smul_le_pointwise_smul_iff (a := MulAut.conj t)).1 (by rw [← e1]; exact hsub)
  let K : Subgroup G := φ.ker.map (relDecompGroup L k P).subtype
  have hK : relDecompGroup L k' P ≤ K := by
    refine sup_le (fun g hg => ?_) fun g hg => ?_
    · have m : g ∈ AutomorphyLiftingStatement.loc k P := ⟨hg.1, Gal_anti C.le hg.2⟩
      exact ⟨⟨g, hle m⟩, h3 k' s σ ξ C hξ ⟨g, m⟩ hg.2, rfl⟩
    · exact ⟨⟨g, gal_le_relDecompGroup L k P hg⟩, hφ _ hg, rfl⟩
  obtain ⟨g, hg⟩ := hg
  obtain ⟨g', m, e⟩ := hK (hsub' g.2)
  obtain rfl : g' = g := Subtype.ext e
  exact hg m

theorem not_le_relDecompGroup_of_eq {k₀ L k : Fld} [NumberField k] [FiniteDimensional ℚ L] (g₀ : GalOver k₀ L) (hk : k₀ ≤ k) {H₀ : Subgroup G} {d : ℕ} (hd : d.Prime)
    (φ : H₀ →* Multiplicative (ZMod d)) (hφ : ∀ h : H₀, (h : G) ∈ Gal L → φ h = 1) (hg : ∃ g, φ g ≠ 1)
    (v : AutomorphicTensorProduct.Pl k) (P : Ideal Zb) (hP : P.IsMaximal) (ho : P.under (𝓞 k) = v.asIdeal) (hH : relDecompGroup L k P = H₀) :
    ∃ η : Chr (ptV k v), Continuous η ∧ η ^ d = 1 ∧ ∀ (k' : Fld) [NumberField k'] s σ ξ (C : CycExt k k' d s σ ξ),
      ξ.loc v = η → ∀ (Q : Ideal Zb), Q.IsMaximal → Q.under (𝓞 k) = v.asIdeal → relDecompGroup L k Q = H₀ → ¬ H₀ ≤ relDecompGroup L k' Q := by
  subst hH
  exact not_relDecompGroup_le_of_cycExt g₀ hk hd v P hP ho φ hφ hg
end CMBaseChange
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Pointwise
noncomputable section
namespace CMBaseChange
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL BaseChangeAndInduction AutomorphicTensorProduct

theorem fieldStep_holds : CyclicStepLowersDecomposition := by
  intro k₀ L _ _ _ _ g₀
  refine ⟨fun k B => {H : Subgroup G | Gal L ≤ H ∧ ∃ P ∈ B, H ≤ relDecompGroup L k P}.ncard, ?_⟩
  intro k _ _ R hk hU hR
  by_cases hall : ∀ P ∈ ovr (↑R : Set (AutomorphicTensorProduct.Pl k)), Dec P ⊓ Gal k ≤ Gal L
  · exact .inl hall
  refine .inr fun U => ?_
  push Not at hall
  obtain ⟨P₁, h₁, hne⟩ := hall
  obtain ⟨P₀, h₀, hne₀, hmax⟩ := exists_maximal_relDecompGroup h₁ hne
  obtain ⟨d, hd, φ, hφ, hg⟩ := exists_prime_order_character_relDecompGroup g₀ hk P₀ h₀.1 hne₀
  obtain ⟨c, hc⟩ := AutomorphicRepresentationsGL.La.exists_complexConjugation₂
  have cvv : ∀ v : AutomorphicTensorProduct.Pl k, cv (cv v) = v := fun v => by
    have h := (AutomorphicTensorProduct.splitF k k k le_rfl le_rfl).2.2.2.2
    exact (h.1 v).1
  let S : Finset (AutomorphicTensorProduct.Pl k) := R.filter fun v =>
    ∃ Q : Ideal Zb, Q.IsMaximal ∧ Q.under (𝓞 k) = v.asIdeal ∧ relDecompGroup L k Q = relDecompGroup L k P₀
  obtain ⟨T, hTS, hT1, hT2⟩ := exists_half_of_involution cv cvv S fun v hv => (hR v (Finset.mem_filter.1 hv).1).1
  have hTR : ∀ v ∈ T, v ∈ R := fun v hv => (Finset.mem_filter.1 (hTS hv)).1
  have hex : ∀ v : AutomorphicTensorProduct.Pl k, ∃ η : Chr (ptV k v), (v ∉ T → η = 1) ∧ (v ∈ T → Continuous η ∧ η ^ d = 1 ∧
      ∀ (k' : Fld) [NumberField k'] s σ ξ (C : CycExt k k' d s σ ξ), ξ.loc v = η → ∀ (Q : Ideal Zb), Q.IsMaximal →
        Q.under (𝓞 k) = v.asIdeal → relDecompGroup L k Q = relDecompGroup L k P₀ → ¬ relDecompGroup L k P₀ ≤ relDecompGroup L k' Q) := fun v => by
    by_cases hv : v ∈ T
    · obtain ⟨Q, hQ, ho, e⟩ := (Finset.mem_filter.1 (hTS hv)).2
      obtain ⟨η, a, b, c'⟩ := not_le_relDecompGroup_of_eq g₀ hk hd φ hφ hg v Q hQ ho e
      exact ⟨η, fun h => (h hv).elim, fun _ => ⟨a, b, c'⟩⟩
    · exact ⟨1, fun _ => rfl, fun h => (hv h).elim⟩
  choose η hη1 hη2 using hex
  have gX : GalOver k (L ⊔ k) := ⟨le_sup_right, fun g hg h hh =>
    mem_Gal_sup.2 ⟨g₀.2 g (Gal_anti hk hg) h (mem_Gal_sup.1 hh).1,
      mul_mem (mul_mem hg (mem_Gal_sup.1 hh).2) (inv_mem hg)⟩⟩
  have hη : ∀ v ∈ T ∪ (U \ R), Continuous (η v) ∧ η v ^ d = 1 ∧ (η v ≠ 1 → Split v ∧ cv v ∉ T ∪ (U \ R)) := fun v _ => by
    by_cases m : v ∈ T
    · obtain ⟨a, b, -⟩ := hη2 v m
      refine ⟨a, b, fun _ => ⟨(hR v (hTR v m)).1, fun h => ?_⟩⟩
      rcases Finset.mem_union.1 h with h | h
      · exact hT1 v m h
      · exact (Finset.mem_sdiff.1 h).2 (hR v (hTR v m)).2
    · rw [hη1 v m]
      exact ⟨continuous_const, MonoidHom.ext fun a => by simp, fun h => (h rfl).elim⟩
  obtain ⟨k', i₁, i₂, s, σ, ξ, C, hOk, hDj, hloc⟩ := AutomorphicTensorProduct.grunwaldWangPrimeDegreeSplit_holds k d (L ⊔ k) (T ∪ (U \ R)) η hU hd inferInstance gX hη
  have key : ∀ P ∈ ovr (↑R : Set (AutomorphicTensorProduct.Pl k)), ¬ relDecompGroup L k P₀ ≤ relDecompGroup L k' P := fun P hP hle => by
    obtain ⟨hPm, w, hw, ho⟩ := id hP
    have eP : relDecompGroup L k P = relDecompGroup L k P₀ := hmax P hP (hle.trans (relDecompGroup_anti L C.le P))
    have hS : w ∈ S := Finset.mem_filter.2 ⟨hw, P, hPm, ho, eP⟩
    rcases hT2 w hS with m | m
    · exact (hη2 w m).2.2 k' s σ ξ C (hloc w (Finset.mem_union_left _ m)) P hPm ho eP hle
    · have ho' : (c • P).under (𝓞 k) = (cv w).asIdeal := (BaseChangeAndInduction.Q.conjPlace_asIdeal_eq_under_smul hc w ho).symm
      exact (hη2 _ m).2.2 k' s σ ξ C (hloc _ (Finset.mem_union_left _ m)) (c • P) (WeilDeligneTheory.max_smul c hPm) ho'
        ((relDecompGroup_complexConj_smul hc L k P).trans eP) (by rw [relDecompGroup_complexConj_smul hc L k' P]; exact hle)
  refine ⟨k', i₁, i₂, d, s, σ, ξ, C, hd, hOk.1, hDj, fun v hv hvR => ?_, ?_⟩
  · have m : v ∉ T := fun h => hvR (hTR v h)
    have e : ξ.loc v = 1 := (hloc v (Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hv, hvR⟩))).trans (hη1 v m)
    exact ((AutomorphicTensorProduct.places k k' d s σ ξ C hd v).2.1).2 e
  · have : (Gal L).FiniteIndex := gal_fi inferInstance
    have hfin : {H : Subgroup G | Gal L ≤ H ∧ ∃ P ∈ ovr (↑R : Set (AutomorphicTensorProduct.Pl k)), H ≤ relDecompGroup L k P}.Finite :=
      (finite_subgroups_ge_of_finiteIndex (Gal L)).subset fun H h => h.1
    refine Set.ncard_lt_ncard ⟨fun H ⟨h1, P, hP, h2⟩ => ⟨h1, P, hP, h2.trans (relDecompGroup_anti L C.le P)⟩, fun hsub => ?_⟩ hfin
    obtain ⟨-, P, hP, h⟩ := hsub ⟨gal_le_relDecompGroup L k P₀, P₀, h₀, le_rfl⟩
    exact key P hP h

theorem cyclicStepLowersDecomposition_holds (_ : F1) : CyclicStepLowersDecomposition := fieldStep_holds
end CMBaseChange
end
end
