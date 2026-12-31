import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.SmoothPoints
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.CharactersOverTowers
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.TypeAndCoefficientField
import Gln.Functoriality.SmallRank.NumberFields.Towers.SplittingPrescribedPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.Transfer
import Gln.Functoriality.SmallRank.GaloisRepresentations.Adequacy.DihedralCase
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace AutomorphyLifting
namespace LiftBaseChangeFields
open PolarisedDeformation
variable {l n : ℕ} [Fact l.Prime]

lemma big_iso {K : Fld} {r s : Rep n (kl l)} (i : AutomorphyLiftingStatement.Iso (Gal K) r s) (b : Big K r) : Big K s := by
  refine ⟨mm1.irr_iso (mm1.iso_mono inf_le_left i) b.1, ?_, b.2.2⟩
  obtain ⟨X, hX⟩ := i
  have e : s '' (Gal K ⊓ Gal (cyc l) : Subgroup G) =
      (fun g => X * g * X⁻¹) '' (r '' (Gal K ⊓ Gal (cyc l) : Subgroup G)) := by
    ext y
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨r g, ⟨g, hg, rfl⟩, (hX g hg.1).symm⟩
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨g, hg, hX g hg.1⟩
  rw [e]
  exact TameTaylorWilesSystems.Ad.adequate_conj _ X b.2.1

lemma box_up {K K' : Fld} [FiniteDimensional ℚ K] [FiniteDimensional ℚ K'] (h : K ≤ K') {P : Ideal Zb}
    (hs : loc K P ≤ Gal K') {m b : ℕ} {R : Rep m (Ol l)} (hB : TameTaylorWilesSystems.Box m b K P R) : TameTaylorWilesSystems.Box m b K' P R := by
  have e := hu.loc_eq h hs
  obtain ⟨⟨⟨-, h1, h2, h3⟩, h4⟩, M, ⟨⟨-, h5, h6, h7⟩, h8⟩, h9⟩ := hB
  refine ⟨⟨⟨inferInstance, h1, h2, e.symm ▸ h3⟩, fun j hj => ?_⟩, M, ⟨⟨inferInstance, h5, h6, e.symm ▸ h7⟩, fun j hj => ?_⟩, h9⟩
  · have := h4 j hj; simp only [PadicHodge.localGaloisComap, e] at this ⊢; exact this
  · have := h8 j hj; simp only [PadicHodge.localGaloisComap, e] at this ⊢; exact this

lemma ne_of_primes {P : Ideal Zb} (hP : P.IsMaximal) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (h1 : (p : Zb) ∈ P) (h2 : (q : Zb) ∈ P) : False := by
  have c : IsCoprime (p : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp hq).2 ne)
  obtain ⟨a, b, e⟩ := c
  have : (1 : Zb) ∈ P := by
    have e' : ((a : Zb)) * (p : Zb) + (b : Zb) * (q : Zb) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → Zb) e
    rw [← e']
    exact P.add_mem (P.mul_mem_left _ h1) (P.mul_mem_left _ h2)
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 this)

lemma first (hB : T.BfF) (hIm : H.ImUp) {K : Fld} {R : Rep n (Ol l)} (fd : Fd K) (rep : IsRep (Gal K) R)
    (big : Big K (red R)) :
    ∃ X K₁ : Fld, FiniteDimensional ℚ X ∧ cyc l ≤ X ∧ (∀ g ∈ Gal X, red R g = 1) ∧ FieldTower₃ K K₁ ∧ IsDefiniteUnitaryBaseField l n K₁ ∧
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc K P ≤ Gal K₁) ∧ Big K₁ (red R) := by
  obtain ⟨X, fX, gX, KX, tX, cX, hX⟩ := hIm l n K R fd rep
  have gX' : GalOver (kp K) X := ⟨(inf_le_left : kp K ≤ K).trans KX, fun g hg => gX.2 g (Gal_bot _)⟩
  obtain ⟨K₁, t, -, dj, bf, hl⟩ := (hB l n K Fact.out).2.2 X fd fX gX'
  have le := mh1.le_of_fieldTower₃ t
  obtain ⟨e, -, ir⟩ := hX X K₁ le_rfl le dj
  exact ⟨X, K₁, fX, cX, tX, t, bf, hl, ir big.1, e ▸ big.2.1, fun h z hz => le (big.2.2 h z hz)⟩

lemma second (hB : T.BfF) (hT : T.Tow) {K N : Fld} {R : Rep n (Ol l)} {B : Finset ℕ} (fd : Fd K) (bf : IsDefiniteUnitaryBaseField l n K)
    (rep : IsRep (Gal K) R) (big : Big K (red R)) (lB : l ∉ B) (fN : FiniteDimensional ℚ N) :
    ∃ K', FieldTower₃ K K' ∧ Fd K' ∧ IsDefiniteUnitaryBaseField l n K' ∧ (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl K' P ∧ loc K P ≤ Gal K') ∧
      Big K' (red R) ∧ ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → Spl K' P ∧ loc K' P ≤ Gal N := by
  obtain ⟨K', t, fd', h1, h2, h3, -⟩ := hT l n K N R B {l} fd rep fN (by simpa using lB)
  refine ⟨K', t, fd', (hB l n K Fact.out).1 K' bf t, fun P hP hl => h2 P hP fun o => o l (by simp) Fact.out hl,
    h3 big, h1⟩

def PlacesOver₄ (B : Finset ℕ) : Set (Ideal Zb) := {P | P.IsMaximal ∧ ¬ Off B P}

lemma dv_Ub_of_forall_spl {K : Fld} {B : Finset ℕ} (lB : l ∉ B) (hs : ∀ P ∈ PlacesOver₄ B, Spl K P) : IsSplitPlaceSetAwayFromEll l K (PlacesOver₄ B) := by
  refine ⟨fun P h => h.1, hs, fun P h hl => ?_, ⟨B, fun P h => h.2⟩, fun P h g _ => ⟨LocalLiftingRing.smul_max g h.1, ?_⟩⟩
  · apply h.2
    intro p hp pp m
    exact ne_of_primes h.1 pp Fact.out (fun e : p = l => lB (e ▸ hp)) m hl
  · exact fun o => h.2 fun p hp pp m => o p hp pp (mh1.nat_mem_smul.2 m)

lemma bc (hBc : K.BaseChangeExistsAlongTower) (hAt : K.At) (hUp : K.Up) (hLo : K.Lo) {K K' : Fld} [NumberField K] [NumberField K']
    {π : Cusp K (Fin n)} {r : Rep n (Ol l)} {ι : Ql l ≃+* ℂ} (n0 : 0 < n) (fd : Fd K) (t : FieldTower₃ K K') (w0 : W0 π)
    (att : IsAttachedIntegerExponent π ι (hf n) r) (ir : Irr (Gal K' ⊓ Gal (cyc l)) (red r)) :
    ∃ π' : Cusp K' (Fin n), W0 π' ∧ IsWeakBaseChangeOf π π' ∧ IsAttachedIntegerExponent π' ι (hf n) r ∧ (∀ P, Sph π P → Sph π' P) := by
  have ig : Irr (Gal K') (gen r) := (TensorProductLifting.irr_gen ir).mono inf_le_left
  obtain ⟨π', v, b⟩ := hBc l n K K' ι π (hf n) r n0 t w0.1.1 att ig
  have u := hUp n K K' π π' fd t w0.1.1 v b
  have fd' := u.1
  have ap : HasArithmeticProgressionWeights π 1 := ((hLo n K π ⊥ n0 fd w0.1.1).1.1 w0).2
  have w' : W0 π' := (hLo n K' π' ⊥ n0 fd' v).1.2 ⟨u.2.1 w0.1, (u.2.2.2.2.2.1 1).1 ap⟩
  exact ⟨π', w', b, ((hAt l n K ι π _ r n0 w0.1.1 att).1 K' π' (mh1.le_of_fieldTower₃ t)).1 b, fun P h => (u.2.2.2.2.2.2 P).2.1 h⟩

theorem exists_jordanType_data (hTG : TameTaylorWilesSystems.T.TameGal) (hFl : K.Fl) (hJ : DworkFamily.T.UnipotentJordanForm) {K : Fld} {U : Set (Ideal Zb)} {R r : Rep n (Ol l)}
    (fd : Fd K) (dU : IsSplitPlaceSetAwayFromEll l K U) (nl : n < l) (cU : ∀ P ∈ U, loc K P ≤ Gal (cyc l))
    (tr : ∀ P ∈ U, ∀ g ∈ loc K P, red r g = 1)
    (nil : ∀ P ∈ U, ∀ x ∈ Ine P ⊓ Gal K, IsNilpotent ((gen R x).val - 1)) :
    ∃ Y : TameTypeData l n, Y.Ok K ∅ (red r) ∧ Y.U K = U ∧ ∀ P ∈ Y.T, TameTaylorWilesSystems.JordanTypeEquations (Y.n P) (fun _ => 1) (gen R (Y.τ P)).val ∧
      TameTaylorWilesSystems.Exact (Y.n P) (gen R (Y.τ P)).val := by
  have fK : FiniteDimensional ℚ K := fd.1.fd
  obtain ⟨B, hB⟩ := dU.fin
  obtain ⟨T, rT, tT, cT⟩ := mh1.reps_of hFl (F := kp K) (S := U) (B := B) fd.1.tr.1
    (fun P hP => ⟨dU.max P hP, hB P hP⟩)
  have place : ∀ P, ∃ (s : ℕ) (nf : Fin s → ℕ) (τ : G) (cc : Fin s → Ql l), P ∈ U → TameTaylorWilesSystems.GeneratesProLInertia l K P τ ∧
      ∑ j, nf j = n ∧ (∀ j, 0 < nf j) ∧ Function.Injective cc ∧
      (∀ j, cc j ^ TameTaylorWilesSystems.residueFieldCard₃ K P = cc j ∧ ‖cc j - 1‖ < 1) ∧
      TameTaylorWilesSystems.JordanTypeEquations nf (fun _ => 1) (gen R τ).val ∧ TameTaylorWilesSystems.Exact nf (gen R τ).val := fun P => by
    by_cases h : P ∈ U
    · obtain ⟨τ, hτ⟩ := (hTG l 0 (⊥ : Cf l) K P ⟨fK, dU.max P h, dU.ne P h⟩ inferInstance).1
      obtain ⟨s, m, pos, sum, te, ex⟩ := hJ l n (gen R τ).val (nil P h τ hτ.1)
      have hs : s ≤ n := by
        rw [← sum]
        calc s = ∑ _j : Fin s, 1 := by simp
          _ ≤ ∑ j, m j := Finset.sum_le_sum fun j _ => pos j
      refine ⟨s, m, τ, fun j => RankTwoModularityLifting.PrimeTypeCoefficientField.zt l ^ j.val, fun _ => ⟨hτ, sum, pos, fun i j e => ?_, fun j => ?_, te, ex⟩⟩
      · exact Fin.ext (RankTwoModularityLifting.PrimeTypeCoefficientField.isPrimitiveRoot_zt.pow_inj (lt_of_lt_of_le i.2 (hs.trans nl.le)) (lt_of_lt_of_le j.2 (hs.trans nl.le)) e)
      · have hy : (RankTwoModularityLifting.PrimeTypeCoefficientField.zt l ^ j.val) ^ l = 1 := by
          rw [← pow_mul, mul_comm, pow_mul, RankTwoModularityLifting.PrimeTypeCoefficientField.isPrimitiveRoot_zt.pow_eq_one, one_pow]
        have hq : TameTaylorWilesSystems.residueFieldCard₃ K P % l = 1 % l := PolarisedDeformation.th3.q_mod fK (dU.max P h) (dU.ne P h) (cU P h)
        refine ⟨?_, TameTaylorWilesSystems.RootOfUnityCharacter₂.close_one (N := 1) (by rwa [pow_one])⟩
        rw [pow_eq_pow_mod _ hy, hq, ← pow_eq_pow_mod _ hy, pow_one]
    · exact ⟨0, Fin.elim0, 1, Fin.elim0, fun z => (h z).elim⟩
  choose sf nf τ cc hY using place
  let Y : TameTypeData l n := ⟨T, sf, nf, τ, cc⟩
  have hU : Y.U K = U := by
    ext P
    constructor
    · intro h
      obtain ⟨Q, hQ, g, hg, rfl⟩ := mh1.not_out h
      exact dU.inv Q (tT Q hQ) g hg
    · exact cT P
  refine ⟨Y, ⟨rT, hU.symm ▸ dU, Set.empty_disjoint _, fun P hP => cU P (tT P hP), fun P hP => tr P (tT P hP),
    fun P hP => (hY P (tT P hP)).2.1, fun P hP => (hY P (tT P hP)).2.2.1, fun P hP => (hY P (tT P hP)).1,
    fun P hP => (hY P (tT P hP)).2.2.2.1, fun P hP => (hY P (tT P hP)).2.2.2.2.1⟩, hU,
    fun P hP => (hY P (tT P hP)).2.2.2.2.2⟩

end LiftBaseChangeFields
end AutomorphyLifting
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

noncomputable section
namespace AutomorphyLifting
open PolarisedDeformation
namespace LiftBaseChangeFields
variable {l n : ℕ} [Fact l.Prime]

lemma natCast_notMem_of_mem_Ub {B : Finset ℕ} (lB : l ∉ B) {P : Ideal Zb} (h : P ∈ PlacesOver₄ B) : (l : Zb) ∉ P := fun hl =>
  h.2 fun p hp pp m => ne_of_primes h.1 pp Fact.out (fun e : p = l => lB (e ▸ hp)) m hl

lemma repIso_symm₃ {A : Type} [CommRing A] {H : Subgroup G} {r r' : Rep n A} (h : AutomorphyLiftingStatement.Iso H r r') : AutomorphyLiftingStatement.Iso H r' r := by
  obtain ⟨X, hX⟩ := h
  exact ⟨X⁻¹, fun g hg => by rw [hX g hg]; group⟩

lemma repIso_trans₂ {A : Type} [CommRing A] {H : Subgroup G} {r r' r'' : Rep n A} (h : AutomorphyLiftingStatement.Iso H r r')
    (h' : AutomorphyLiftingStatement.Iso H r' r'') : AutomorphyLiftingStatement.Iso H r r'' := by
  obtain ⟨X, hX⟩ := h
  obtain ⟨Y, hY⟩ := h'
  exact ⟨Y * X, fun g hg => by rw [hY g hg, hX g hg]; group⟩

lemma dec_up {K K' : Fld} {P : Ideal Zb} (h : Dec P ≤ Gal K) (h2 : loc K P ≤ Gal K') : Dec P ≤ Gal K' :=
  fun g hg => h2 ⟨hg, h hg⟩

lemma off_of {B₁ : Finset ℕ} {P : Ideal Zb} (o : Off (B₁.erase l) P) (hl : (l : Zb) ∉ P) : Off B₁ P :=
  fun p hp pp m => o p (Finset.mem_erase.2 ⟨fun e => hl (e ▸ m), hp⟩) pp m

end LiftBaseChangeFields
open LiftBaseChangeFields

theorem liftB_of (hL : AutomorphyLifting.IharaAvoidanceParahoricOddRank) (hC : AutomorphyLifting.CongruenceWeightZero) (hD : AutomorphyLifting.TowerDescentOddRank) (hG : AutomorphyLifting.GaloisRepresentationExistsOddRank) (hIw : AutomorphyLifting.T.PotentiallyIwahoriLevel) (hB : AutomorphyLifting.T.BfF)
    (hT : AutomorphyLifting.T.Tow) (hQ : DworkFamily.T.GrothendieckQuasiUnipotence) (hJ : DworkFamily.T.UnipotentJordanForm) (hTG : TameTaylorWilesSystems.T.TameGal) (hAt : PolarisedDeformation.K.At) (hUp : PolarisedDeformation.K.Up)
    (hLo : PolarisedDeformation.K.Lo) (hBc : PolarisedDeformation.K.BaseChangeExistsAlongTower) (hK : PolarisedDeformation.K.Kill) (hFl : PolarisedDeformation.K.Fl) (hIm : PolarisedDeformation.H.ImUp) : AutomorphyLifting.LiftB := by
  intro n
  obtain ⟨C₁, h1⟩ := hL n
  obtain ⟨C₂, h2⟩ := hC n
  refine ⟨max (max C₁ C₂) (n + 2), ?_⟩
  intro l _ K _ ι π r R od n1 fd lrg w0 sl att lf box
  have n0 : 0 < n := by omega
  have ln : n + 2 < l := lt_of_le_of_lt (le_max_right _ _) lrg.1
  have l1 : C₁ < l := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) lrg.1
  have l2 : C₂ < l := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) lrg.1
  obtain ⟨B₁, hB₁⟩ := (hLo n K π ⊥ n0 fd w0.1.1).2.2.1
  obtain ⟨B₂, hB₂⟩ := lf.ae
  obtain ⟨B, hBdef⟩ : ∃ B, B = (B₁ ∪ B₂).erase l := ⟨_, rfl⟩
  have lB : l ∉ B := hBdef ▸ Finset.notMem_erase _ _
  have off : ∀ P, Off B P → (l : Zb) ∉ P → Off B₁ P ∧ Off B₂ P := fun P o hl =>
    have o' : Off (B₁ ∪ B₂) P := off_of (hBdef ▸ o) hl
    ⟨fun p hp => o' p (Finset.mem_union_left _ hp), fun p hp => o' p (Finset.mem_union_right _ hp)⟩
  have offU : ∀ P : Ideal Zb, P.IsMaximal → P ∉ PlacesOver₄ B → Off B P := fun P hP hU => by
    by_contra z
    exact hU ⟨hP, z⟩
  obtain ⟨X, K₁, fX, cX, tX, t1, bf1, ll1, big1⟩ := first hB hIm fd lf.rep lf.big
  have fd1 := bf1.fd
  have le1 := mh1.le_of_fieldTower₃ t1
  obtain ⟨Nq, fq, -, kq⟩ := DworkFamily.ClearedFamilyPolarisation.exists_field_inertia_unipotent_uniform hQ hFl fd.1.fd lf.rep (Z := PlacesOver₄ B) (B := B)
    (fun P h => ⟨h.1, h.2, natCast_notMem_of_mem_Ub lB h⟩)
  obtain ⟨Nw, fw, hw⟩ := hIw n K π n0 fd w0.1.1
  have fN : FiniteDimensional ℚ ((Nw ⊔ X) ⊔ Nq : Fld) := by
    haveI := fq; haveI := fw; haveI := fX; infer_instance
  obtain ⟨K₂, t2, fd2, bf2, ll2, big2, hu2⟩ := second hB hT (N := (Nw ⊔ X) ⊔ Nq) (B := B) fd1 bf1
    (lf.rep.mono (Gal_anti le1)) big1 lB fN
  have le2 := mh1.le_of_fieldTower₃ t2
  have t12 := t1.trans t2
  haveI nf2 : NumberField K₂ := mt1.nf fd2
  have i2 : AutomorphyLiftingStatement.Iso (Gal K₂) (red R) (red r) := mm1.iso_mono (Gal_anti (le1.trans le2)) lf.iso
  have big2r := big_iso i2 big2
  obtain ⟨π₂, w2, b2, a2, s2⟩ := bc hBc hAt hUp hLo n0 fd t12 w0 att big2r.1
  have dU2 : IsSplitPlaceSetAwayFromEll l K₂ (PlacesOver₄ B) := dv_Ub_of_forall_spl lB fun P h => (hu2 P h.1 h.2).1
  have uX : Gal ((Nw ⊔ X) ⊔ Nq : Fld) ≤ Gal X := Gal_anti (le_sup_right.trans le_sup_left)
  have uW : Gal ((Nw ⊔ X) ⊔ Nq : Fld) ≤ Gal Nw := Gal_anti (le_sup_left.trans le_sup_left)
  have uQ : Gal ((Nw ⊔ X) ⊔ Nq : Fld) ≤ Gal Nq := Gal_anti le_sup_right
  have cyc2 : ∀ P ∈ PlacesOver₄ B, loc K₂ P ≤ Gal (cyc l) := fun P h => (hu2 P h.1 h.2).2.trans (uX.trans (Gal_anti cX))
  have iw2 : ∀ P ∈ PlacesOver₄ B, HasIwahoriFixedVector π₂ P := fun P h => hw K₂ π₂ t12 w2.1.1 b2 P h.1 ((hu2 P h.1 h.2).2.trans uW)
  have sph2 : ∀ P : Ideal Zb, P.IsMaximal → P ∉ PlacesOver₄ B → Sph π₂ P := fun P hP hU => s2 P (by
    by_cases hl : (l : Zb) ∈ P
    · exact sl P hP hl
    · exact hB₁ P hP (off P (offU P hP hU) hl).1)
  have gd2 : PolarisedDeformation.Gd π₂ := fun P hP => by
    by_cases h : P ∈ PlacesOver₄ B
    · exact Or.inl (hu2 P h.1 h.2).1
    · exact Or.inr (sph2 P hP h)
  have ap2 : HasArithmeticProgressionWeights π₂ 1 := ((hLo n K₂ π₂ ⊥ n0 fd2 w2.1.1).1.1 w2).2
  have rg2 : Rg π₂ := mm1.inDefiniteUnitaryRangeOdd_of_ap hLo fd2 w2.1 ap2 one_pos od n1 gd2
  have dec1 : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal K₁ := fun P hP hl =>
    dec_up (lrg.2 P hP hl) (ll1 P hP hl)
  have dec2 : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal K₂ := fun P hP hl =>
    dec_up (dec1 P hP hl) (ll2 P hP hl).2
  obtain ⟨π₃, r₃, w3, a3, i3, ps3, sp3⟩ := h2 l K₂ ι π₂ r (PlacesOver₄ B) rg2 w2.2 bf2 ⟨l2, dec2⟩ a2
    (mm1.irr_mono inf_le_left big2r.1) dU2 (fun P h => ⟨iw2 P h, cyc2 P h⟩) sph2
  have i23 : AutomorphyLiftingStatement.Iso (Gal K₂) (red R) (red r₃) := repIso_trans₂ i2 (repIso_symm₃ i3)
  obtain ⟨N₃, f3, -, k3⟩ := hK n K₂ π₃ (PlacesOver₄ B) B fd2 w3.1.1 (fun P h => h.2)
  obtain ⟨K₃, t3, fd3, bf3, ll3, big3, hu3⟩ := second hB hT (N := N₃) (B := B) fd2 bf2
    (lf.rep.mono (Gal_anti (le1.trans le2))) big2 lB f3
  have le3 := mh1.le_of_fieldTower₃ t3
  have leK : K ≤ K₃ := le1.trans (le2.trans le3)
  haveI nf3 : NumberField K₃ := mt1.nf fd3
  have i33 : AutomorphyLiftingStatement.Iso (Gal K₃) (red R) (red r₃) := mm1.iso_mono (Gal_anti le3) i23
  have big3r := big_iso i33 big3
  obtain ⟨π₄, w4, b4, a4, s4⟩ := bc hBc hAt hUp hLo n0 fd2 t3 w3 a3 big3r.1
  have sph4 : ∀ P : Ideal Zb, P.IsMaximal → Sph π₄ P := fun P hP => by
    by_cases h : P ∈ PlacesOver₄ B
    · exact (k3 K₃ π₄ t3 w4.1.1 b4 P h (hu3 P h.1 h.2).2).1 (ps3 P h)
    · exact s4 P (sp3 P hP h)
  have ap4 : HasArithmeticProgressionWeights π₄ 1 := ((hLo n K₃ π₄ ⊥ n0 fd3 w4.1.1).1.1 w4).2
  have ra4 : π₄.IsRegularAlgebraic := (hLo n K₃ π₄ ⊥ n0 fd3 w4.1.1).2.1 1 one_pos od ap4
  have ig4 : Irr (Gal K₃) (gen r₃) := (TensorProductLifting.irr_gen big3r.1).mono inf_le_left
  have cm := (hG l n K₃ ι π₄ od fd3 w4.1 ra4).2 r₃ a4 (hu.semisimple_of_irreducible₁₀ ig4)
  have kn : Known K₃ ι π₄ r₃ ∅ := ⟨od, n1, fd3, w4, a4, ⟨by simp, by simp, by simp, ⟨∅, by simp⟩, by simp⟩,
    fun P hP hl => (ll3 P hP hl).1, fun P hP _ => sph4 P hP, fun P h => absurd h (by simp), big3r.1, cm.1,
    fun P hP _ hl => ((cm.2 P hP hl).1 (sph4 P hP)).1⟩
  have dU3 : IsSplitPlaceSetAwayFromEll l K₃ (PlacesOver₄ B) := dv_Ub_of_forall_spl lB fun P h => (hu3 P h.1 h.2).1
  have loc3 : ∀ P ∈ PlacesOver₄ B, loc K₃ P ≤ Gal ((Nw ⊔ X) ⊔ Nq : Fld) := fun P h =>
    (hu.loc_anti le3 P).trans (hu2 P h.1 h.2).2
  obtain ⟨Y, ok, hYU, hty⟩ := exists_jordanType_data (R := R) (r := r₃) hTG hFl hJ fd3 dU3 (by omega)
    (fun P h => (loc3 P h).trans (uX.trans (Gal_anti cX)))
    (fun P h g hg => by
      obtain ⟨Y₀, hY₀⟩ := i33
      rw [hY₀ g hg.2, tX g (uX (loc3 P h hg))]
      simp)
    (fun P h x hx => kq P h x ⟨⟨hx.1, Gal_anti leK hx.2⟩, uQ (loc3 P h ⟨Ine_le_Dec P hx.1, hx.2⟩)⟩)
  have dec3 : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal K₃ := fun P hP hl =>
    dec_up (dec2 P hP hl) (ll3 P hP hl).2
  obtain ⟨ex, -⟩ := h1 l K₃ ι π₄ r₃ Y kn bf3 ⟨l1, dec3⟩ ok big3r
  have fK : FiniteDimensional ℚ K := fd.1.fd
  have fK₃ : FiniteDimensional ℚ K₃ := fd3.1.fd
  obtain ⟨π₅, out, -⟩ := ex true R ⟨lf.rep.mono (Gal_anti leK), DworkFamily.BrauerDescentCMFields.pol_mono fd fd3 leK lf.pol, i33,
    fun P hP hU hl => by
      rw [hYU] at hU
      exact fun g hg => hB₂ P hP (off P (offU P hP hU) hl).2 g ⟨hg.1, Gal_anti leK hg.2⟩⟩
    (fun P hP => ⟨fun hl => box_up leK (fun x hx => (ll3 P hP hl).2 ⟨hx.1, (ll2 P hP hl).2 ⟨hx.1, ll1 P hP hl hx⟩⟩)
      (box P hP hl), fun hY => by simpa using (hty P hY).1⟩)
    (fun _ P hY => (hty P hY).2)
  have w5 : W0 π₅ := out.1
  have a5 : IsAttachedIntegerExponent π₅ ι (hf n) R := out.2.1
  have ra5 : π₅.IsRegularAlgebraic := (hLo n K₃ π₅ ⊥ n0 fd3 w5.1.1).2.1 1 one_pos od ((hLo n K₃ π₅ ⊥ n0 fd3 w5.1.1).1.1 w5).2
  have e2 : 2 * ((n - 1) / 2) = n - 1 := by
    obtain ⟨k, rfl⟩ := od
    omega
  have pe : IsPolarisedOnTraces₂ (2 * ((n - 1) / 2)) (kp K) K (eps l) (gen R) := by
    rw [e2]
    exact lf.pol
  obtain ⟨π₆, c6, -, -, a6, wt⟩ := hD l n ((n - 1) / 2) K K₃ ι π₅ R od n1 fd (t12.trans t3) w5.1 ra5 lf.rep lf.ae pe
    ((TensorProductLifting.irr_gen big3.1).mono inf_le_left) a5
  exact ⟨π₆, ⟨c6, wt w5.2⟩, a6⟩
end AutomorphyLifting
end
end
