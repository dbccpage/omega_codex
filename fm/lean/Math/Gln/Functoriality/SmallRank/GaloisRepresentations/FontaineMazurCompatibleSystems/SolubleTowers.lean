import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Hypotheses
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.GrothendieckQuasiUnipotence
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.TameCharacters
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.SolubleExtensionTower
open PolarisedDeformation PolarisedDeformation.ke

theorem tower_sup_of_solubleStep {L₀ E : Fld} (h0 : Fd L₀) (hfd : ∀ L k : Fld, FieldTower₃ L₀ L → k ≤ E → Fd (L ⊔ k))
    (ram : ∀ P : Ideal Zb, P.IsMaximal → Spl L₀ P ∨ Ine P ≤ Gal E) :
    ∀ (N : ℕ) (F L : Fld), ((Gal E).subgroupOf (Gal F)).index = N → SolStep F E → F ≤ L →
      FieldTower₃ L₀ L → FieldTower₃ L₀ (L ⊔ E) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro F L hN S hFL tL
  obtain ⟨le, fd, nm, sol⟩ := S
  haveI := fd
  haveI := nm
  haveI := sol
  have := WeilDeligneTheory.finiteIndex_gal_of_finiteDimensional E
  have fL : Fd L := (fieldTower_isUnramifiedCMField_and_le tL h0).1
  by_cases c : Nontrivial (Gal F ⧸ (Gal E).subgroupOf (Gal F))
  swap
  · have : (Gal E).subgroupOf (Gal F) = ⊤ := by simpa [QuotientGroup.nontrivial_iff] using c
    have eF : E ≤ F := fun a ha => mem_of_fixed fun g hg =>
      CharactersWithLocalConditions.mem_Gal.1 (Subgroup.subgroupOf_eq_top.1 this hg) a ha
    rw [sup_eq_left.2 (eF.trans hFL)]
    exact tL
  obtain ⟨d, f, s, hd, hs⟩ := AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.ex_zmod (Γ := Gal F ⧸ (Gal E).subgroupOf (Gal F))
  obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective s
  let x := f.comp (QuotientGroup.mk' ((Gal E).subgroupOf (Gal F)))
  let H : Subgroup G := x.ker.map (Gal F).subtype
  have l1 : Gal E ≤ H := fun g hg => ⟨⟨g, Gal_anti le hg⟩, by
    show f _ = 1
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff (N := (Gal E).subgroupOf (Gal F)) _).2 hg,
      map_one], rfl⟩
  have hH : IsOpen (H : Set G) := Subgroup.isOpen_mono l1 (isOpen_Gal E)
  let k : Fld := IntermediateField.fixedField H
  have e : Gal k = H := InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen hH⟩
  have l2 : Gal k ≤ Gal F := e ▸ Subgroup.map_subtype_le _
  have a2 : k ≤ E := fun a ha => mem_of_fixed fun g hg => CharactersWithLocalConditions.mem_Gal.1 (e ▸ l1 hg) a ha
  have mk : ∀ g : Gal F, x g = 1 ↔ (g : G) ∈ Gal k := fun g => by
    rw [e]; exact ⟨fun h => ⟨g, h, rfl⟩, fun ⟨y, h, e⟩ => Subtype.ext e ▸ h⟩
  haveI : Fact d.Prime := ⟨hd⟩
  have fk : FiniteDimensional ℚ k := FiniteDimensional.of_injective
    (IntermediateField.inclusion a2).toLinearMap (IntermediateField.inclusion_injective a2)
  have tL' : FieldTower₃ L₀ (L ⊔ k) := by
    let ξ : G → Multiplicative (ZMod d) := WeilDeligneTheory.R.ext1 (H := Gal F) fun g => x g
    have hξ : ∀ g (hg : g ∈ Gal F), ξ g = x ⟨g, hg⟩ := fun g hg => WeilDeligneTheory.R.ext1_mem _ hg
    have hGL : ∀ {g}, g ∈ Gal L → g ∈ Gal F := fun hg => Gal_anti hFL hg
    by_cases triv : ∀ g ∈ Gal L, ξ g = 1
    · have : k ≤ L := fun a ha => mem_of_fixed fun g hg =>
        CharactersWithLocalConditions.mem_Gal.1 ((mk ⟨g, hGL hg⟩).1 ((hξ g (hGL hg)).symm.trans (triv g hg))) a ha
      rw [sup_eq_left.2 this]
      exact tL
    push Not at triv
    obtain ⟨g, hg, hne⟩ := triv
    have ha : Multiplicative.toAdd (ξ g) ≠ 0 := fun h => hne (toAdd_eq_zero.1 h)
    have hom : IsHom (Gal L) ξ := fun a ha' b hb => by
      rw [hξ a (hGL ha'), hξ b (hGL hb), hξ _ (mul_mem (hGL ha') (hGL hb)), ← map_mul]
      rfl
    have fLk := hfd L k tL a2
    refine tL.tail ⟨d, fL, fLk, hd, le_sup_left,
      ⟨ξ, hom, fun y hy => ?_, g ^ (Multiplicative.toAdd (ξ g))⁻¹.val, pow_mem hg _, ?_⟩,
      fun P hP => ?_⟩
    · rw [mem_Gal_sup, hξ y (hGL hy), mk]
      exact ⟨fun h => ⟨hy, h⟩, fun h => h.2⟩
    · rw [hom_pow hom hg, ← ofAdd_toAdd (ξ g), ← ofAdd_nsmul, toAdd_ofAdd, nsmul_eq_mul,
        ZMod.natCast_zmod_val, inv_mul_cancel₀ ha]
    · rcases ram P hP with h | h
      · exact Or.inl (spl_of_tower tL fL h)
      · exact Or.inr fun y hy => mem_Gal_sup.2 ⟨hy.2, Gal_anti a2 (h hy.1)⟩
  have lt : ((Gal E).subgroupOf (Gal k)).index < N := by
    rw [← hN]
    have m := Subgroup.relIndex_mul_relIndex (Gal E) (Gal k) (Gal F) (Gal_anti a2) l2
    have i0 : (Gal E).relIndex (Gal F) ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
    have i1 : (Gal k).relIndex (Gal F) ≠ 1 := fun h => by
      have := (mk s).2 (Subgroup.relIndex_eq_one.1 h s.2)
      exact one_ne_zero (α := ZMod d) (hs.symm.trans this)
    show (Gal E).relIndex (Gal k) < (Gal E).relIndex (Gal F)
    rw [← m] at i0 ⊢
    exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero (left_ne_zero_of_mul i0))
      (Nat.one_lt_iff_ne_zero_and_ne_one.2 ⟨right_ne_zero_of_mul i0, i1⟩)
  have sk : SolStep k E := by
    obtain ⟨m, hm⟩ := sol
    rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective _), Subgroup.map_eq_bot_iff,
      QuotientGroup.ker_mk'] at hm
    exact WeilDeligneTheory.B.Sol.step ⟨fd, ⟨a2, fun g hg a ha => nm.conj_mem ⟨a, Gal_anti le ha⟩ ha ⟨g, l2 hg⟩⟩, m,
      fun g hg => hm (map_derivedSeries_le_derivedSeries (Subgroup.inclusion l2) m ⟨g, hg, rfl⟩)⟩
  have := ih _ lt k (L ⊔ k) rfl sk le_sup_right tL'
  rwa [sup_assoc, sup_eq_right.2 a2] at this

lemma K0_le_cyc (N n u : ℕ) : K0 N n u ≤ cyc N := by
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro y ⟨z, hz, rfl⟩
  have hz' : z ∈ cyc N := IntermediateField.subset_adjoin ℚ _ hz
  exact sum_mem fun j _ => pow_mem hz' _

theorem cycTwr_aux : Z.CyclotomicTower := by
  intro k N n u fk hp hN hs
  have hK := K0_le_cyc N n u
  have f1 := fd_cyc hN.pos
  have fK : FiniteDimensional ℚ (K0 N n u) := FiniteDimensional.of_injective
    (IntermediateField.inclusion hK).toLinearMap (IntermediateField.inclusion_injective hK)
  have hfd : ∀ L m : Fld, FieldTower₃ k L → m ≤ K0 N n u → Fd (L ⊔ m) := fun L m tL hm =>
    fd_sup_of_le_cyclotomic₂ (fieldTower_isUnramifiedCMField_and_le tL fk).1 hN (hm.trans hK) fun P hP hNP =>
      spl_of_tower tL (fieldTower_isUnramifiedCMField_and_le tL fk).1 (hs P hP hNP)
  have ram : ∀ P : Ideal Zb, P.IsMaximal → Spl k P ∨ Ine P ≤ Gal (K0 N n u) := fun P hP => by
    by_cases hNP : (N : Zb) ∈ P
    · exact Or.inl (hs P hP hNP)
    · refine Or.inr fun g hg => Gal_anti hK ?_
      obtain ⟨p, hp', hpP⟩ := exists_prime_under P
      exact unram_cyc hp' hN (fun e => hNP (by rw [← e]; exact hpP)) P hP hpP hg
  have nG : (Gal (K0 N n u)).Normal := ⟨fun g hg a => norm_cyc hN hK a hg⟩
  have sol : SolStep ⊥ (K0 N n u) := ⟨bot_le, fK, inferInstance, Group.isSolvable_of_comm fun a b => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq, Subgroup.mem_subgroupOf]
    exact Gal_anti hK (comm_cyc hN (b : G) (a : G))⟩
  exact tower_sup_of_solubleStep fk hfd ram _ ⊥ k rfl sol bot_le Relation.ReflTransGen.refl

end DworkFamily.SolubleExtensionTower
end
end
section

noncomputable section
namespace DworkFamily.Z

theorem omNeg : DworkFamily.Z.ConjActsByNeg := DworkFamily.SolubleExtensionTower.omNeg_aux
theorem cycTwr : DworkFamily.Z.CyclotomicTower := DworkFamily.SolubleExtensionTower.cycTwr_aux
theorem typePersistsUnramified_holds : DworkFamily.Z.TypePersistsUnramified := DworkFamily.SolubleExtensionTower.typePersistsUnramified_aux

end DworkFamily.Z

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily
namespace GaloisDataAscent
open PolarisedDeformation

lemma iso_mono {m : ℕ} {A : Type} [CommRing A] {H H' : Subgroup G} (h : H' ≤ H) {r r' : Rep m A}
    (i : Iso H r r') : Iso H' r r' := by
  obtain ⟨X, hX⟩ := i
  exact ⟨X, fun g hg => hX g (h hg)⟩

lemma isConjDualFiniteOrderChar_sup_mono {A : Type} [CommRing A] {Lp Lp' L L1 : Fld} (hL : Fd L) (hL1 : Fd L1) (le : L ≤ L1)
    (tr : TR Lp') (hs : Lp ≤ Lp') {η : G → Aˣ} (h : IsConjDualFiniteOrderChar (Lp ⊔ L) η) : IsConjDualFiniteOrderChar (Lp' ⊔ L1) η := by
  have le2 : Lp ⊔ L ≤ Lp' ⊔ L1 := sup_le_sup hs le
  obtain ⟨N, fN, hN⟩ := h.sm
  refine ⟨fun a ha b hb => h.hom a (Gal_anti le2 ha) b (Gal_anti le2 hb),
    ⟨N, fN, fun g hg => hN g (Gal_anti le2 hg)⟩, fun s hs' sn g hg => ?_⟩
  refine h.cd s (Gal_anti (BrauerDescentCMFields.maximalRealSubfield_mono₂ le2) hs') (fun m => sn ?_) g (Gal_anti le2 hg)
  have h1 : s ∈ Gal (kp L1) := Gal_anti (BrauerDescentCMFields.maximalRealSubfield_mono₂ le_sup_right) hs'
  have h2 : s ∈ Gal L := (mem_Gal_sup.1 m).2
  exact FieldExtensionAscent.gal_of tr hs' (BrauerDescentCMFields.cm_key hL hL1 le ⟨h1, h2⟩)

lemma repConj_inv_repConj {n : ℕ} {A : Type} [CommRing A] (X : GL (Fin n) A) (r : Rep n A) : cj X⁻¹ (cj X r) = r := by
  funext g
  simp only [cj]
  group

lemma unramified_repConj {n : ℕ} {A : Type} [CommRing A] (X : GL (Fin n) A) {r : Rep n A} {K : Fld} {P : Ideal Zb}
    (h : Unram K P r) : Unram K P (cj X r) := fun g hg => by
  simp only [cj, h g hg]
  group

lemma charpoly_units_conj₂ {n : ℕ} {R : Type} [CommRing R] (A B : GL (Fin n) R) : (A * B * A⁻¹).val.charpoly = B.val.charpoly := by
  rw [Units.val_mul, Units.val_mul, Matrix.coe_units_inv]
  exact Matrix.charpoly_units_conj A B.val

lemma charpoly_gen_repConj {l n : ℕ} [Fact l.Prime] (X : GL (Fin n) (Ol l)) (r : Rep n (Ol l)) (g : G) :
    (gen (cj X r) g).val.charpoly = (gen r g).val.charpoly := by
  have e : gen (cj X r) g = Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) X * gen r g *
      (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) X)⁻¹ := by
    simp only [gen, cj, map_mul, map_inv]
  rw [e]
  exact charpoly_units_conj₂ _ _

lemma frobCharpoly_of_repConj {l n : ℕ} [Fact l.Prime] (X : GL (Fin n) (Ol l)) {r : Rep n (Ol l)} {ι : Ql l ≃+* ℂ} {K : Fld}
    {P : Ideal Zb} {H : ℂ[X]} (h : UnramifiedWithFrobeniusCharpoly ι K P (cj X r) H) : UnramifiedWithFrobeniusCharpoly ι K P r H := by
  refine ⟨?_, fun φ hφ => ?_⟩
  · have := unramified_repConj X⁻¹ h.1
    rwa [repConj_inv_repConj] at this
  · rw [← charpoly_gen_repConj X r]
    exact h.2 φ hφ

end GaloisDataAscent
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily
namespace GaloisDataAscent
open PolarisedDeformation

lemma loc_eq {L L1 : Fld} {P : Ideal Zb} (le : L ≤ L1) (s : loc L P ≤ Gal L1) : loc L1 P = loc L P :=
  le_antisymm (BrauerDescentCMFields.loc_anti le P) fun _ hg => ⟨hg.1, s hg⟩

lemma inertia_inf_gal_eq_of_split {L L1 : Fld} {P : Ideal Zb} (le : L ≤ L1) (s : loc L P ≤ Gal L1) :
    Ine P ⊓ Gal L1 = Ine P ⊓ Gal L :=
  le_antisymm (inf_le_inf_left _ (Gal_anti le)) fun _ hg => ⟨hg.1, s ⟨Ine_le_Dec P hg.1, hg.2⟩⟩

lemma galoisType_mono_of_split {l n e : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {L L1 : Fld} [NumberField L] [NumberField L1]
    {P : Ideal Zb} {R : Rep n (Ol l)} (le : L ≤ L1) (s : loc L P ≤ Gal L1) (h : TyG ι L P R e) :
    TyG ι L1 P R e := by
  obtain ⟨a, b, c, d, f, ϑ, t, cp, o, i⟩ := h
  have q : GaloisComparison.qq L1 P = GaloisComparison.qq L P := mh1.residueCard_eq_of_split₂ le d s
  have e1 := inertia_inf_gal_eq_of_split le s
  refine ⟨a, b, c, d, f, ϑ, ?_, ?_, ?_, ?_⟩
  · unfold Tm at t ⊢
    rwa [e1]
  · rwa [q]
  · rwa [q]
  · unfold InT at i ⊢
    rwa [e1, q]

lemma cris_up {l n : ℕ} [Fact l.Prime] {L L1 : Fld} {P : Ideal Zb} {r : Rep n (Ol l)}
    (fd : FiniteDimensional ℚ L1) (e : loc L1 P = loc L P) (h : PadicHodge.D.cris n l L P r) :
    PadicHodge.D.cris n l L1 P r := by
  have h' : PadicHodge.cris n l L P r := h
  show PadicHodge.cris n l L1 P r
  unfold PadicHodge.cris PadicHodge.Loc PadicHodge.localGaloisComap at h' ⊢
  rw [e]
  exact ⟨⟨fd, h'.1.2⟩, h'.2⟩

lemma deRham_of_loc_eq {l n : ℕ} [Fact l.Prime] {L L1 : Fld} {P : Ideal Zb} {r : Rep n (Ol l)} {M : HodgeTateWeightFamily l}
    (fd : FiniteDimensional ℚ L1) (e : loc L1 P = loc L P) (h : PadicHodge.D.dR n l L P r M) :
    PadicHodge.D.dR n l L1 P r M := by
  have h' : PadicHodge.deRhamWithHodgeTateWeights n l L P r M := h
  show PadicHodge.deRhamWithHodgeTateWeights n l L1 P r M
  unfold PadicHodge.deRhamWithHodgeTateWeights PadicHodge.Loc PadicHodge.localGaloisComap at h' ⊢
  rw [e]
  exact ⟨⟨fd, h'.1.2⟩, h'.2⟩

lemma divisionPlaces_of_extension {l : ℕ} {L L1 : Fld} {D : Set (Ideal Zb)} (hL : Fd L) (hL1 : Fd L1) (le : L ≤ L1) (d : IsSplitPlaceSetAwayFromEll l L D) :
    IsSplitPlaceSetAwayFromEll l L1 D :=
  ⟨d.max, fun P h => BrauerDescentCMFields.spl_mono hL hL1 le (d.spl P h), d.ne, d.fin,
    fun P hP g hg => d.inv P hP g (Gal_anti (BrauerDescentCMFields.maximalRealSubfield_mono₂ le) hg)⟩

lemma frob_pow_act {K : Fld} {P : Ideal Zb} {φ : G} (h : IsFrob K P φ) (f : ℕ) (x : Zb) :
    φ ^ f • x - x ^ (GaloisComparison.qq K P ^ f) ∈ P := by
  induction f with
  | zero => simp
  | succ f ih =>
    have a : φ • (φ ^ f • x) - (φ ^ f • x) ^ GaloisComparison.qq K P ∈ P := h.2 _
    have b : (φ ^ f • x) ^ GaloisComparison.qq K P - (x ^ (GaloisComparison.qq K P ^ f)) ^ GaloisComparison.qq K P ∈ P :=
      Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow _ _ _) ih
    have c := P.add_mem a b
    rw [pow_succ', mul_smul, pow_succ (GaloisComparison.qq K P), pow_mul]
    simpa using c

lemma inv_mul_mem_inertia_of_smul_sub_pow_mem {P : Ideal Zb} {a b : G} {Q : ℕ} (hD : a ∈ Dec P) (ha : ∀ x : Zb, a • x - x ^ Q ∈ P)
    (hb : ∀ x : Zb, b • x - x ^ Q ∈ P) : a⁻¹ * b ∈ Ine P := by
  have hD' : a⁻¹ • P = P := (inv_mem hD : a⁻¹ ∈ MulAction.stabilizer G P)
  show ∀ x : Zb, (a⁻¹ * b) • x - x ∈ P
  intro x
  have z : b • x - a • x ∈ P := by simpa using P.sub_mem (hb x) (ha x)
  have w := Ideal.smul_mem_pointwise_smul a⁻¹ _ P z
  rw [hD'] at w
  simpa [mul_smul, smul_sub] using w

lemma hom_pow {Q : Type} [Group Q] {H : Subgroup G} {θ : G → Q} (h : IsHom H θ) {g : G} (hg : g ∈ H) (f : ℕ) :
    θ (g ^ f) = θ g ^ f := by
  induction f with
  | zero =>
    have := h 1 H.one_mem 1 H.one_mem
    rw [mul_one] at this
    simpa using this
  | succ f ih => rw [pow_succ, h _ (pow_mem hg f) _ hg, ih, pow_succ]

lemma chr_one {A : Type} [CommRing A] {θ : G → Aˣ} {g : G} (h : c1 θ g = 1) : θ g = 1 := by
  have := congrArg (fun M : GL (Fin 1) A => M.val 0 0) h
  exact Units.ext (by simpa [TensorProductLifting.dg] using this)

lemma chr_frob {l : ℕ} [Fact l.Prime] {L L1 : Fld} [NumberField L] [NumberField L1] {P : Ideal Zb}
    (le : L ≤ L1) (hP : P.IsMaximal) {φ φ₀ : G} (h : IsFrob L1 P φ) (h₀ : IsFrob L P φ₀) {f : ℕ}
    (hf : GaloisComparison.qq L1 P = GaloisComparison.qq L P ^ f) {θ : G → (Ol l)ˣ} (hr : IsRep (Gal L) (c1 θ))
    (hu : Unram L P (c1 θ)) : θ φ⁻¹ = θ φ₀⁻¹ ^ f := by
  have := hP
  have hh : IsHom (Gal L) θ := (TensorProductLifting.isRep_diagonalCharacters_iff.1 hr 0).1
  have m : φ ∈ Gal L := Gal_anti le h.1
  have i : φ⁻¹ * φ₀ ^ f ∈ Ine P := inv_mul_mem_inertia_of_smul_sub_pow_mem (Q := GaloisComparison.qq L1 P) (frob_Dec h) h.2
    (fun x => by rw [hf]; exact frob_pow_act h₀ f x)
  have m2 : φ⁻¹ * φ₀ ^ f ∈ Gal L := mul_mem (inv_mem m) (pow_mem h₀.1 f)
  have u : θ (φ⁻¹ * φ₀ ^ f) = 1 := chr_one (hu _ ⟨i, m2⟩)
  have e : φ⁻¹ = (φ⁻¹ * φ₀ ^ f) * φ₀⁻¹ ^ f := by simp
  rw [e, hh _ m2 _ (pow_mem (inv_mem h₀.1) f), u, one_mul,
    hom_pow hh (inv_mem h₀.1)]

end GaloisDataAscent
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace Z
open GaloisDataAscent

theorem resUp : ResUp := by
  intro N n p l _ _ L L1 Lp D c Rp Rl ρb τ η η' h st fL _ _ tr gal _
  have fL1 : Fd L1 := st.2.1
  have le : L ≤ L1 := st.2.2.2.1
  have lk : kp L ≤ kp L1 := BrauerDescentCMFields.maximalRealSubfield_mono₂ le
  have s1 : Lp ≤ Lp ⊔ kp L1 := le_sup_left
  have le2 : Lp ⊔ L ≤ (Lp ⊔ kp L1) ⊔ L1 := sup_le_sup s1 le
  exact
    { tr := tr
      gal := gal
      mem := s1 h.mem
      splD := fun P hP g hg => FieldExtensionAscent.sup_mem (h.splD P hP (BrauerDescentCMFields.loc_anti lk P hg)) hg.2
      splL := fun P hm hl g hg => FieldExtensionAscent.sup_mem (h.splL P hm hl (BrauerDescentCMFields.loc_anti lk P hg)) hg.2
      good := h.good
      isoL := iso_mono (Gal_anti le2) h.isoL
      isoP := iso_mono (Gal_anti le2) h.isoP
      cdL := isConjDualFiniteOrderChar_sup_mono fL fL1 le tr s1 h.cdL
      cdP := isConjDualFiniteOrderChar_sup_mono fL fL1 le tr s1 h.cdP
      trivL := fun P hm d g hg => h.trivL P hm d g (BrauerDescentCMFields.loc_anti le2 P hg)
      unrP := fun P hP g hg => h.unrP P hP g ⟨hg.1, Gal_anti le2 hg.2⟩ }

theorem changeOfPrimeQuadraticAscent_holds : ChangeOfPrimeQuadraticAscent := by
  intro N n u p l _ _ jp jl ιp ιl Jp Jl Fp Fl C L L1 _ _ c D r ψp ψl h st sD sP
  have fL : Fd L := h.fd
  have fL1 : Fd L1 := st.2.1
  have le : L ≤ L1 := st.2.2.2.1
  have lk : kp L ≤ kp L1 := BrauerDescentCMFields.maximalRealSubfield_mono₂ le
  have fd1 : FiniteDimensional ℚ L1 := inferInstance
  obtain ⟨d0, d1, d2⟩ := h.dgp
  have hq : ∀ P ∈ D, GaloisComparison.qq L1 P = GaloisComparison.qq L P := fun P hP => mh1.residueCard_eq_of_split₂ le (d0.max P hP) (sD P hP)
  have eP : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → loc L1 P = loc L P :=
    fun P hm hp => loc_eq le (sP P hm (Or.inl hp))
  have eL : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc L1 P = loc L P :=
    fun P hm hl => loc_eq le (sP P hm (Or.inr hl))
  exact
    { par := h.par
      prime := h.prime
      comp := h.comp
      fd := fL1
      k0 := h.k0.trans le
      c0 := h.c0
      const_mem_plusField := lk h.const_mem_plusField
      dgp := ⟨divisionPlaces_of_extension fL fL1 le d0, d1, fun P hP => by rw [hq P hP]; exact d2 P hP⟩
      dvl := divisionPlaces_of_extension fL fL1 le h.dvl
      dN := h.dN
      localType_at_primes := fun P hP => galoisType_mono_of_split le (sD P hP) (h.localType_at_primes P hP)
      tyW := fun P hP => galoisType_mono_of_split le (sD P hP) (h.tyW P hP)
      rep := BrauerDescentCMFields.isRep_mono (Gal_anti le) h.rep
      pol := BrauerDescentCMFields.pol_mono fL fL1 le h.pol
      cris := fun P hm hp => ⟨cris_up fd1 (eP P hm hp) (h.cris P hm hp).1,
        deRham_of_loc_eq fd1 (eP P hm hp) (h.cris P hm hp).2⟩
      unr := fun P hm hD hp => BrauerDescentCMFields.unram_mono le (h.unr P hm hD hp)
      im := fun K lK fK hD => h.im K (le.trans lK) fK fun P hP g hg => hD P hP ⟨hg.1, sD P hP hg⟩
      ψrp := BrauerDescentCMFields.isRep_mono (Gal_anti le) h.ψrp
      ψrl := BrauerDescentCMFields.isRep_mono (Gal_anti le) h.ψrl
      ψcd := fun s hs sn g hg => h.ψcd s (Gal_anti lk hs) (fun m => sn (BrauerDescentCMFields.cm_key fL fL1 le ⟨hs, m⟩)) g
        (Gal_anti le hg)
      psiConjugateDual := fun s hs sn g hg => h.psiConjugateDual s (Gal_anti lk hs) (fun m => sn (BrauerDescentCMFields.cm_key fL fL1 le ⟨hs, m⟩)) g
        (Gal_anti le hg)
      ψcmp := by
        obtain ⟨B, hB⟩ := h.ψcmp
        refine ⟨B, fun P hm o hp hl => ?_⟩
        obtain ⟨a, b, e⟩ := hB P hm o hp hl
        refine ⟨BrauerDescentCMFields.unram_mono le a, BrauerDescentCMFields.unram_mono le b, fun φ hφ => ?_⟩
        have := hm
        obtain ⟨f, -, hf⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ le P
        obtain ⟨φ₀, h₀⟩ := exists_frob L P
        rw [chr_frob le hm hφ h₀ hf h.ψrp a, chr_frob le hm hφ h₀ hf h.ψrl b]
        have := e φ₀ h₀
        push_cast
        rw [map_pow, map_pow, this]
      ψD := fun P hP => ⟨BrauerDescentCMFields.unram_mono le (h.ψD P hP).1, BrauerDescentCMFields.unram_mono le (h.ψD P hP).2⟩
      ψl1 := fun P hm hl => cris_up fd1 (eL P hm hl) (h.ψl1 P hm hl)
      wtW := fun P hm hl => deRham_of_loc_eq fd1 (eL P hm hl) (h.wtW P hm hl)
      lC := h.lC
      boundLtPrime := h.boundLtPrime
      pl := h.pl
      lN := h.lN
      l1N := h.l1N
      pN := h.pN
      lsplit := fun P hm hl g hg => sP P hm (Or.inr hl) ⟨hg, h.lsplit P hm hl hg⟩
      cl := h.cl
      split_over_p := fun P hm hp => BrauerDescentCMFields.spl_mono fL fL1 le (h.split_over_p P hm hp)
      lD := fun P hP => by rw [hq P hP]; exact h.lD P hP
      pD := by
        obtain ⟨P, hP, o⟩ := h.pD
        exact ⟨P, hP, by rw [hq P hP]; exact o⟩ }

theorem attAll : AttachedAtAllPrimes := by
  intro n F _ φ₀ r H B π p _ ιp hr hH hA l _ ι
  obtain ⟨-, B₀, hB₀⟩ := hA
  refine ⟨hr l ι, B₀ ∪ B ∪ {p, l}, fun P hP o => ?_⟩
  have o₀ : Off B₀ P := fun q hq => o q (by simp [hq])
  have o₁ : Off B P := fun q hq => o q (by simp [hq])
  have np : (p : Zb) ∉ P := o p (by simp) Fact.out
  have nl : (l : Zb) ∉ P := o l (by simp) Fact.out
  obtain ⟨s, f⟩ := hB₀ P hP o₀
  have := hP
  obtain ⟨φ, hφ⟩ := exists_frob F P
  have e : hp π (hf n) P hP = (H P).map φ₀ := (f.2 φ hφ).symm.trans ((hH p ιp P hP o₁ np).2 φ hφ)
  exact ⟨s, e ▸ hH l ι P hP o₁ nl⟩

theorem autCj : AutomorphicConjInvariant := by
  intro l n _ K _ ι r X D π h
  obtain ⟨rg, w0, ⟨hr, B, hB⟩, sc, su⟩ := h
  refine ⟨rg, w0, ⟨?_, B, fun P hP o => ⟨(hB P hP o).1, frobCharpoly_of_repConj X (hB P hP o).2⟩⟩, sc,
    fun P hm hD hl hu => su P hm hD hl (unramified_repConj X hu)⟩
  have := isRep_conjRep₂ hr X⁻¹
  rwa [GaloisDataAscent.repConj_inv_repConj] at this

end Z
end DworkFamily

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily
namespace ConjugationInvariance
open PolarisedDeformation

lemma conj_notin {F : Fld} [NumberField F] [IsCMField F] {c : G} (hc : GreenbergWilesCohomology.Conj c) : c ∉ Gal F := by
  intro m
  obtain ⟨φ, hφ⟩ := hc
  let ψ : F →+* ℂ := φ.comp (algebraMap F Qb)
  have hr : ComplexEmbedding.IsReal ψ := by
    rw [ComplexEmbedding.isReal_iff]
    ext x
    have h := hφ (x : Qb)
    rw [mem_Gal.1 m x x.2] at h
    simpa [ψ, ComplexEmbedding.conjugate_coe_eq] using h.symm
  have h1 := IsTotallyComplex.isComplex (InfinitePlace.mk ψ)
  have h2 : (InfinitePlace.mk ψ).IsReal := ⟨ψ, hr, rfl⟩
  exact InfinitePlace.not_isReal_iff_isComplex.2 h1 h2

lemma chainField_start_of_tower {K K' : Fld} (h : FieldTower₃ K K') (f : Fd K') : Fd K := by
  rcases Relation.ReflTransGen.cases_head h with e | ⟨M, ⟨d, s⟩, -⟩
  · exact e ▸ f
  · exact s.1

lemma pol_up {F k : Fld} [NumberField F] [IsCMField F] (le : F ≤ k) (fk : Fd k) {n : ℕ} {A : Type} [CommRing A]
    {e : G → A} {r : Rep n A} (hp : Pol (kp F) F e r) : Pol (kp k) k e r := by
  intro s hs sn g hg
  refine hp s (Gal_anti (BrauerDescentCMFields.maximalRealSubfield_mono₂ le) hs) (fun m => ?_) g (Gal_anti le hg)
  obtain ⟨c, hc⟩ := BrauerDescentCMFields.conj_ex
  have t := fk.1.two s hs c (BrauerDescentCMFields.conj_mem hc) sn (fk.1.cx c hc)
  have m2 := Gal_anti le t
  exact conj_notin hc (by simpa using mul_mem (inv_mem m) m2)

lemma gen_repConj {l n : ℕ} [Fact l.Prime] (X : GL (Fin n) (Ol l)) (r : Rep n (Ol l)) :
    gen (cj X r) = cj (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) X) (gen r) := by
  funext g
  simp only [gen, cj, map_mul, map_inv]

lemma polarised_repConj {l n : ℕ} [Fact l.Prime] (X : GL (Fin n) (Ol l)) {r : Rep n (Ol l)} {F L : Fld}
    (hp : Pol F L (eps l) (gen r)) : Pol F L (eps l) (gen (cj X r)) := by
  have tr : ∀ g, (gen (cj X r) g).val.trace = (gen r g).val.trace := fun g => by
    rw [gen_repConj]
    simp only [cj]
    rw [Units.val_mul, Units.val_mul]
    exact Matrix.trace_units_conj _ _
  intro s hs sn g hg
  rw [tr, tr]
  exact hp s hs sn g hg

lemma isRep_repConj {l n : ℕ} [Fact l.Prime] (X : GL (Fin n) (Ol l)) {r : Rep n (Ol l)} {H : Subgroup G}
    (h : IsRep H r) : IsRep H (cj X r) := by
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · simp only [cj, h.1 a ha b hb]
    group
  · rw [gen_repConj]
    set Y := Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) X
    have c : Continuous fun M : Matrix (Fin n) (Fin n) (Ql l) => Y.val * M * Y⁻¹.val :=
      (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    have := c.comp_continuousOn h.2
    refine this.congr fun g _ => ?_
    simp [cj]

lemma irreducible_of_repConj {A : Type} [Field A] {n : ℕ} {H : Subgroup G} (Y : GL (Fin n) A) {ρ : Rep n A}
    (h : Irr H (cj Y ρ)) : Irr H ρ := by
  intro V hV
  have e1 : ∀ v : Fin n → A, Y⁻¹.val *ᵥ (Y.val *ᵥ v) = v := fun v => by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul]
    simp
  have hk := h (V.comap (Matrix.mulVecLin Y⁻¹.val)) fun g hg v hv => by
    simp only [Submodule.mem_comap, Matrix.mulVecLin_apply] at hv ⊢
    have := hV g hg _ hv
    have e2 : Y⁻¹.val *ᵥ ((cj Y ρ g).val *ᵥ v) = (ρ g).val *ᵥ (Y⁻¹.val *ᵥ v) := by
      simp only [cj, Units.val_mul, Matrix.mulVec_mulVec]
      congr 1
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul]
      simp
    rwa [e2]
  rcases hk with hk | hk
  · left
    rw [Submodule.eq_bot_iff]
    intro v hv
    have : Y.val *ᵥ v ∈ V.comap (Matrix.mulVecLin Y⁻¹.val) := by
      simpa [Submodule.mem_comap, Matrix.mulVecLin_apply, e1] using hv
    rw [hk, Submodule.mem_bot] at this
    have h2 := e1 v
    rw [this] at h2
    simpa using h2.symm
  · right
    rw [Submodule.eq_top_iff']
    intro v
    have : Y.val *ᵥ v ∈ V.comap (Matrix.mulVecLin Y⁻¹.val) := by
      rw [hk]
      trivial
    simpa [Submodule.mem_comap, Matrix.mulVecLin_apply, e1] using this

lemma irreducible_gen_of_repConj {l n : ℕ} [Fact l.Prime] {H : Subgroup G} (X : GL (Fin n) (Ol l)) {r : Rep n (Ol l)}
    (h : Irr H (gen (cj X r))) : Irr H (gen r) :=
  irreducible_of_repConj _ (gen_repConj X r ▸ h)

lemma unramifiedAtNonsplitPlaces_repConj {l n : ℕ} [Fact l.Prime] (X : GL (Fin n) (Ol l)) {r : Rep n (Ol l)} {K : Fld}
    (h : UnramifiedAtNonsplitPlaces K l r) : UnramifiedAtNonsplitPlaces K l (cj X r) := fun P hP =>
  (h P hP).imp id fun a => ⟨a.1, GaloisDataAscent.unramified_repConj X a.2⟩

end ConjugationInvariance
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily
open PolarisedDeformation ConjugationInvariance

theorem fontaineMazur_compatible_system_reduction : FontaineMazurAssembly := by
  intro hFAM _ _ hRES hSW hDesc hDescT hDescF hQuadraticStepRamification hS0
  intro n e F E _ _ φ₀ r H B P₁ P₂ np n2 fE hE rep frob fin cris far s₁ s₂ t₁ t₂ n₁ n₂ ty hz
  have hF : FontaineMazurCompatibleSystemHypotheses n e F E φ₀ r H B P₁ P₂ :=
    ⟨np, n2, fE, hE, rep, frob, fin, cris, far, s₁, s₂, t₁, t₂, n₁, n₂, ty, hz⟩
  let J : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l), Jac l j := fun l _ j => (hFAM l j).choose
  have Fm : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (N u : ℕ), Par N n u → ¬ l ∣ N → Fam N n u l j (J l j) :=
    fun l _ j N u hp hl => ((hFAM l j).choose_spec N n u hp hl).some
  obtain ⟨C, hC⟩ := hSW e n
  obtain ⟨p, _, ιp, D, B₀, hCp, hBD, hQ⟩ := hS0 n e F E φ₀ r H B P₁ P₂ J Fm C hF
  have odd : Odd n := np.odd_of_ne_two n2
  have key : ∀ Q : TotallyRealFunctoriality.QuadraticTowerSquare F, Q.Spl B₀ → ∃ π : Cusp Q.k (Fin n),
      IsSplitPlaceSetAwayFromEll p Q.k D ∧ Two D ∅ ∧ Irr (Gal Q.k) (gen (r p ιp)) ∧ UnramifiedAtNonsplitPlaces Q.k p (r p ιp) ∧
      AutOver p n Q.k ιp (r p ιp) D π := by
    intro Q hs
    obtain ⟨L, _, u, l, _, ιl, hpar, hp, hl, c, X, ψp, ψl, tw, hCl, hpl, ord, nde, rh, sw, two, dvk, unk⟩ := hQ Q hs
    have fL : Fd L := rh.fd
    obtain ⟨Lp, τ, η, η', ro⟩ := hRES e n u p l _ _ _ _ _ _ L D c _ rh.par rh.pl rh.pN rh.lN rh.p1 rh.l1
      rh.pn rh.p2 rh.auxiliary_condition rh.fd rh.k0 rh.om rh.const_mem_plusField rh.c0 rh.dv rh.dl rh.rho rh.irr rh.ex rh.fermatFibreLocalMatch₂ rh.atl
    obtain ⟨L1, st, rs, gal1, tr1, sup1, hT⟩ := hQuadraticStepRamification L Lp
      (D ∪ {P | P.IsMaximal ∧ ((p : Zb) ∈ P ∨ (l : Zb) ∈ P)}) fL ro.tr ro.gal
      (by
        rintro P (h | h)
        · exact rh.dv.max P h
        · exact h.1)
      (by
        obtain ⟨B1, hB1⟩ := hBD
        refine ⟨B1 ∪ {p, l}, ?_⟩
        rintro P (h | ⟨-, h | h⟩) o
        · exact hB1 P h fun q hq => o q (by simp [hq])
        · exact o p (by simp) Fact.out h
        · exact o l (by simp) Fact.out h)
    have fL1 : Fd L1 := st.2.1
    have le : L ≤ L1 := st.2.2.2.1
    have : NumberField L1 := { to_charZero := inferInstance, to_finiteDimensional := fL1.1.fd }
    have sD : ∀ P ∈ D, loc L P ≤ Gal L1 := fun P h => hT P (Or.inl h)
    have sP : ∀ P : Ideal Zb, P.IsMaximal → ((p : Zb) ∈ P ∨ (l : Zb) ∈ P) → loc L P ≤ Gal L1 :=
      fun P hm h => hT P (Or.inr ⟨hm, h⟩)
    have ro1 := Z.resUp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ro st fL sD (fun P hm h => sP P hm (Or.inr h)) tr1 gal1 sup1
    have sw1 := Z.changeOfPrimeQuadraticAscent_holds _ _ _ _ _ _ _ _ _ _ _ _ _ _ L L1 _ _ _ _ _ sw st sD sP
    obtain ⟨_, π', ao⟩ := hC u p l _ _ ιp ιl _ _ _ _ L1 c D _ ψp ψl _ τ η η' sw1 ro1
    have dv1 : IsSplitPlaceSetAwayFromEll p L1 D := GaloisDataAscent.divisionPlaces_of_extension fL fL1 le rh.dv
    have twr1 : FieldTower₃ Q.k L1 := Relation.ReflTransGen.tail tw ⟨2, st⟩
    have leK : Q.k ≤ L1 := BrauerDescentCMFields.le_of_tower₁₃ twr1
    have fk : Fd Q.k := chainField_start_of_tower twr1 fL1
    have two' : Two D ∅ := two
    obtain ⟨P, hP, -⟩ := two
    obtain ⟨-, -, -, hm, -, ϑ, tm, cop, ordq, it⟩ := sw1.localType_at_primes P hP
    have i0 := (K.tyIrr p n e L1 ιp (cj X (r p ιp)) P ϑ inferInstance hm
      (BrauerDescentCMFields.isRep_mono inf_le_right sw1.rep) tm cop ordq it).1
    have irrS : Irr (Gal ((Lp ⊔ kp L1) ⊔ L1)) (gen (cj X (r p ιp))) :=
      BrauerDescentCMFields.irr_mono (fun g hg => FieldExtensionAscent.sup_mem (ro1.splD P hP (BrauerDescentCMFields.loc_anti inf_le_left P hg)) hg.2) i0
    have irrL : Irr (Gal L1) (gen (cj X (r p ιp))) := BrauerDescentCMFields.irr_mono inf_le_right i0
    have unr1 : UnramifiedAtNonsplitPlaces L1 p (cj X (r p ιp)) := fun P hm => by
      by_cases h1 : (p : Zb) ∈ P
      · exact Or.inl (sw1.split_over_p P hm h1)
      · by_cases h2 : P ∈ D
        · exact Or.inl (dv1.spl P h2)
        · exact Or.inr ⟨h1, sw1.unr P hm h2 h1⟩
    obtain ⟨π1, a1⟩ := hDesc p n L1 _ ιp _ D π' odd np.one_lt fL1 ro1.tr ro1.gal rs sw1.rep sw1.pol irrS unr1
      dv1 two' ro1.splD ao
    have lF : Gal Q.k ≤ Gal F := Gal_anti Q.le
    obtain ⟨π2, a2, -⟩ := hDescT p n Q.k L1 ιp _ D π1 odd np.one_lt twr1
      (isRep_repConj X (BrauerDescentCMFields.isRep_mono lF (rep p ιp).1)) (polarised_repConj X (pol_up Q.le fk (rep p ιp).2)) irrL
      (unramifiedAtNonsplitPlaces_repConj X unk) dvk two' a1
    exact ⟨π2, dvk, two', irreducible_gen_of_repConj X (BrauerDescentCMFields.irr_mono (Gal_anti leK) irrL), unk,
      Z.autCj _ _ _ _ _ _ _ _ a2⟩
  obtain ⟨π, w0, att⟩ := hDescF p n F ιp (r p ιp) D B₀ odd np.one_lt (rep p ιp).1 (rep p ιp).2 hBD key
  exact ⟨π, w0, fun l _ ι => Z.attAll n F φ₀ r H B π p ιp (fun l _ ι => (rep l ι).1) frob att l ι⟩

end DworkFamily

end
end
