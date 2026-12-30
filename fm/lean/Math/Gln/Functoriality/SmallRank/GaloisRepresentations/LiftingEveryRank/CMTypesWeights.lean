import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.ChangeOfWeight
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryEveryRank.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.HarrisTrickStatement
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.UnitaryHeckeCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Statement
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace AutomorphyLifting.E
namespace CMTypeTargetWeight
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil
open AutomorphyLifting.LiftingFieldLattice PolarisedDeformation.mh1
variable {l n : ℕ} [Fact l.Prime]

theorem exists_isPlaceCMType_of_split (hFl : PolarisedDeformation.K.Fl) {K : Fld} (hK : Fd K)
    (sp : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl K P) : ∃ Φ, IsPlaceCMType l K Φ := by
  have lp : l.Prime := Fact.out
  obtain ⟨T, rT, tT, cT⟩ := reps_of hFl hK.1.tr.1 (S := {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P}) (B := {l})
    fun P h => ⟨h.1, fun o => o l (by simp) lp h.2⟩
  have GK : Gal K ≤ Gal (kp K) := Gal_anti hK.1.le
  refine ⟨{P | ∃ Q ∈ T, ∃ g ∈ Gal K, P = g • Q}, ⟨?_, ?_, ?_⟩⟩
  · rintro P ⟨Q, hQ, g, -, rfl⟩
    exact ⟨max_smul (tT Q hQ).1 g, (nat_smul_mem g Q l).2 (tT Q hQ).2⟩
  · rintro P ⟨Q, hQ, g, hg, rfl⟩ h hh
    exact ⟨Q, hQ, h * g, mul_mem hh hg, (mul_smul h g Q).symm⟩
  · intro P m hl s hs sn
    constructor
    · rintro ⟨Q, hQ, g, hg, rfl⟩ ⟨Q', hQ', g', hg', e⟩
      have e1 : Q' = (g'⁻¹ * s * g) • Q := by
        rw [mul_smul, mul_smul, e, inv_smul_smul]
      have mem : g'⁻¹ * s * g ∈ Gal (kp K) := mul_mem (mul_mem (inv_mem (GK hg')) hs) (GK hg)
      have eq : Q = Q' := rT.2 Q hQ Q' hQ' ⟨_, mem, e1⟩
      have dec : g'⁻¹ * s * g ∈ Dec Q := by
        rw [mem_Dec]
        exact (e1.symm.trans eq.symm)
      have sp' := sp Q (tT Q hQ).1 (tT Q hQ).2 ⟨dec, mem⟩
      apply sn
      have : s = g' * (g'⁻¹ * s * g) * g⁻¹ := by group
      rw [this]
      exact mul_mem (mul_mem hg' sp') (inv_mem hg)
    · intro h
      obtain ⟨Q, hQ, t, ht, rfl⟩ := not_out (cT P ⟨m, hl⟩)
      by_cases tK : t ∈ Gal K
      · exact ⟨Q, hQ, t, tK, rfl⟩
      · exact (h ⟨Q, hQ, s * t, hK.1.two s hs t ht sn tK, (mul_smul s t Q).symm⟩).elim

lemma isPlaceCMType_of_le {K K' : Fld} {Φ : Set (Ideal Zb)} (hK : Fd K) (hK' : Fd K') (le : K ≤ K') (h : IsPlaceCMType l K Φ) :
    IsPlaceCMType l K' Φ :=
  ⟨h.max, fun P hP g hg => h.inv P hP g (Gal_anti le hg), fun P m hl s hs sn =>
    h.cj P m hl s (Gal_anti (mh1.maximalReal_mono le) hs) fun z => sn (hu.cm_key hK hK' le ⟨hs, z⟩)⟩

variable (Φ : Set (Ideal Zb)) (ι : Ql l ≃+* ℂ)
def InducesPrimeOfCMType (ψ : Qb →+* ℂ) : Prop := ∃ P ∈ Φ, Induces (ι.symm.toRingHom.comp ψ) P
variable {Φ ι}

lemma emb_eq' (ι : Ql l ≃+* ℂ) (ψ ψ' : Qb →+* ℂ) : ∃ g : G, ∀ x, ψ (g x) = ψ' x := by
  obtain ⟨g, e⟩ := PolarisedDeformation.th2.emb_conj (ι.symm.toRingHom.comp ψ) (ι.symm.toRingHom.comp ψ')
  exact ⟨g, fun x => ι.symm.injective (e x)⟩

lemma inducesPrimeOfCMType_congr {K : Fld} (h : IsPlaceCMType l K Φ) {ψ ψ' : Qb →+* ℂ} (e : rsC K ψ = rsC K ψ') : InducesPrimeOfCMType Φ ι ψ ↔ InducesPrimeOfCMType Φ ι ψ' := by
  have key : ∀ {ψ ψ' : Qb →+* ℂ}, rsC K ψ = rsC K ψ' → InducesPrimeOfCMType Φ ι ψ → InducesPrimeOfCMType Φ ι ψ' := by
    rintro ψ ψ' e ⟨P, hP, hi⟩
    obtain ⟨g, eg⟩ := emb_eq' ι ψ ψ'
    have gK : g ∈ Gal K := mem_Gal.2 fun x hx => ψ.injective (by
      rw [eg]
      exact (RingHom.congr_fun e ⟨x, hx⟩).symm)
    exact ⟨g⁻¹ • P, h.inv P hP _ (inv_mem gK), PolarisedDeformation.th2.induces_smul (fun x => congrArg ι.symm (eg x)) hi⟩
  exact ⟨key e, key e.symm⟩

lemma inducesPrimeOfCMType_conj_iff {K : Fld} (hK : Fd K) (h : IsPlaceCMType l K Φ) (ψ : Qb →+* ℂ) :
    InducesPrimeOfCMType Φ ι ((starRingEnd ℂ).comp ψ) ↔ ¬ InducesPrimeOfCMType Φ ι ψ := by
  obtain ⟨c, ec⟩ := emb_eq' ι ψ ((starRingEnd ℂ).comp ψ)
  have cc : GreenbergWilesCohomology.Conj c := ⟨ψ, ec⟩
  obtain ⟨P, m, hl, hi⟩ := EllipticTateModule.UnitaryHeckeCharacterCM.UnitaryHeckeCharacter.exI (ι.symm.toRingHom.comp ψ)
  have i2 : Induces (ι.symm.toRingHom.comp ((starRingEnd ℂ).comp ψ)) (c⁻¹ • P) :=
    PolarisedDeformation.th2.induces_smul (fun x => congrArg ι.symm (ec x)) hi
  have cs := h.cj P m hl c⁻¹ (inv_mem (hu.conj_mem cc)) fun z => hK.1.cx c cc (by simpa using inv_mem z)
  have a1 : InducesPrimeOfCMType Φ ι ψ ↔ P ∈ Φ := ⟨fun ⟨Q, hQ, hq⟩ => PolarisedDeformation.th2.induces_uniq hi hq ▸ hQ, fun z => ⟨P, z, hi⟩⟩
  have a2 : InducesPrimeOfCMType Φ ι ((starRingEnd ℂ).comp ψ) ↔ c⁻¹ • P ∈ Φ :=
    ⟨fun ⟨Q, hQ, hq⟩ => PolarisedDeformation.th2.induces_uniq i2 hq ▸ hQ, fun z => ⟨_, z, i2⟩⟩
  rw [a1, a2, cs, not_not]

def ex {K : Fld} [NumberField K] (φ : K →+* ℂ) : Qb →+* ℂ := Classical.choose (AutomorphicRepresentationsGL.La.ext_emb φ)
lemma rsC_ex {K : Fld} [NumberField K] (φ : K →+* ℂ) : rsC K (ex φ) = φ :=
  RingHom.ext fun a => Classical.choose_spec (AutomorphicRepresentationsGL.La.ext_emb φ) a

variable (Φ ι) in
def targetWeight (n s : ℕ) {K : Fld} [NumberField K] (φ : K →+* ℂ) (i : Fin n) : ℤ :=
  (if InducesPrimeOfCMType Φ ι (ex φ) then 0 else ((n : ℤ) - 1) * (1 - s)) + s * ((n : ℤ) - 1 - i) - ((n : ℤ) - 1) + i

lemma anti_aux (s : ℕ) (hs : 0 < s) (c : ℤ) (i j : ℕ) (h : i ≤ j) :
    c + s * ((n : ℤ) - 1 - j) - ((n : ℤ) - 1) + j ≤ c + s * ((n : ℤ) - 1 - i) - ((n : ℤ) - 1) + i := by
  have h1 : (1 : ℤ) ≤ s := by exact_mod_cast hs
  have h2 : (i : ℤ) ≤ j := by exact_mod_cast h
  nlinarith

lemma rev_z (i : Fin n) : ((i.rev.val : ℕ) : ℤ) = (n : ℤ) - 1 - i.val := by
  have h : i.rev.val + i.val + 1 = n := by
    have := Fin.val_rev i
    have := i.2
    omega
  have h' : ((i.rev.val : ℕ) : ℤ) + i.val + 1 = n := by exact_mod_cast h
  linarith

theorem targetWeight_admissible {K : Fld} [NumberField K] (hK : Fd K) (h : IsPlaceCMType l K Φ) {s : ℕ} (hs : 0 < s) :
    TameTaylorWilesSystems.IsDominantConjSelfDualWeight (targetWeight Φ ι n s (K := K)) := by
  intro φ
  refine ⟨fun i j hij => anti_aux s hs _ _ _ hij, fun i => ?_⟩
  have e : NumberField.ComplexEmbedding.conjugate φ = rsC K ((starRingEnd ℂ).comp (ex φ)) := by
    conv_lhs => rw [← rsC_ex φ]
    rfl
  have h1 : InducesPrimeOfCMType Φ ι (ex (NumberField.ComplexEmbedding.conjugate φ)) ↔ ¬ InducesPrimeOfCMType Φ ι (ex φ) := by
    rw [inducesPrimeOfCMType_congr h ((rsC_ex _).trans e), inducesPrimeOfCMType_conj_iff hK h]
  simp only [targetWeight, rev_z]
  by_cases z : InducesPrimeOfCMType Φ ι (ex φ)
  · rw [if_pos z, if_neg (by rw [h1]; exact not_not.2 z)]
    ring
  · rw [if_neg z, if_pos (h1.2 z)]
    ring
end CMTypeTargetWeight
end AutomorphyLifting.E
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace AutomorphyLifting.E
namespace CMTypeTargetWeight
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil
variable {l n : ℕ} [Fact l.Prime] {Φ : Set (Ideal Zb)} {ι : Ql l ≃+* ℂ}

omit [Fact l.Prime] in
lemma rng {α : Type} (f : ℕ → α) : (Multiset.range n).map f = Finset.univ.val.map fun i : Fin n => f i.val := by
  rw [Fin.univ_val_map, List.ofFn_eq_map]
  have : (List.finRange n).map (fun i : Fin n => f i.val) = ((List.finRange n).map Fin.val).map f := by
    rw [List.map_map]
    rfl
  rw [this, List.map_coe_finRange_eq_range]
  rfl

omit [Fact l.Prime] in
lemma rng_rev {α : Type} (f : ℕ → α) :
    (Multiset.range n).map f = Finset.univ.val.map fun i : Fin n => f i.rev.val := by
  rw [rng]
  conv_lhs => rw [← Multiset.map_univ_val_equiv (Fin.revPerm (n := n)), Multiset.map_map]
  rfl

omit [Fact l.Prime] in
lemma rev_c (i : Fin n) : ((i.rev.val : ℕ) : ℂ) = (n : ℂ) - 1 - i.val := by
  have := congrArg (Int.cast (R := ℂ)) (CMTypeTargetWeight.rev_z i)
  simpa using this

theorem infinityTypeMatchesHodgeTate_of_wt_wtg {K : Fld} [NumberField K] (h : IsPlaceCMType l K Φ) {π : Cusp K (Fin n)} {s : ℕ}
    (hw : π.Wt (targetWeight Φ ι n s (K := K))) : InfinityTypeMatchesHodgeTate ι π (htx l Φ n s 0) := by
  intro ψ
  rw [(hw (rsC K ψ)).2]
  have hz : InducesPrimeOfCMType Φ ι (ex (rsC K ψ)) ↔ InducesPrimeOfCMType Φ ι ψ := inducesPrimeOfCMType_congr h (rsC_ex _)
  simp only [htx, Multiset.map_map]
  by_cases z : InducesPrimeOfCMType Φ ι ψ
  · have e : ∀ x y, sw Φ (ι.symm.toRingHom.comp ψ) x y = x := fun _ _ => if_pos z
    simp only [e]
    rw [rng_rev]
    refine Multiset.map_congr rfl fun i _ => ?_
    simp only [targetWeight, if_pos (hz.2 z), AutomorphicRepresentationsGL.rhoB, Function.comp]
    push_cast
    rw [rev_c]
    ring
  · have e : ∀ x y, sw Φ (ι.symm.toRingHom.comp ψ) x y = y := fun _ _ => if_neg z
    simp only [e]
    rw [rng]
    refine Multiset.map_congr rfl fun i _ => ?_
    simp only [targetWeight, if_neg (fun q => z (hz.1 q)), AutomorphicRepresentationsGL.rhoB, Function.comp]
    push_cast
    ring

theorem htx_eq_map_range {u : ℕ} {a : ℤ} (ha : 2 * a = ((n : ℤ) - 1) * (1 - u)) (τ : Qb →+* Ql l) :
    htx l Φ n u a τ = (Multiset.range n).map fun j : ℕ => a + u * j := by
  by_cases z : ∃ P ∈ Φ, Induces τ P
  · have e : ∀ x y, sw Φ τ x y = x := fun _ _ => if_pos z
    simp only [htx, e]
  · have e : ∀ x y, sw Φ τ x y = y := fun _ _ => if_neg z
    simp only [htx, e]
    rw [rng_rev, rng]
    refine Multiset.map_congr rfl fun i _ => ?_
    rw [rev_z]
    linarith

theorem ap_of {K : Fld} [NumberField K] {A : Cusp K (Fin n)} {u : ℕ} {a : ℤ}
    (ha : 2 * a = ((n : ℤ) - 1) * (1 - u)) (hI : InfinityTypeMatchesHodgeTate ι A (htx l Φ n u a)) : HasArithmeticProgressionWeights A u := by
  intro φ
  obtain ⟨ψ, hψ⟩ := AutomorphicRepresentationsGL.La.ext_emb φ
  have e : φ = rsC K ψ := RingHom.ext fun a => (hψ a).symm
  have hc : (2 : ℂ) * a = ((n : ℂ) - 1) * (1 - u) := by exact_mod_cast congrArg (Int.cast (R := ℂ)) ha
  rw [e, hI ψ, htx_eq_map_range ha, Multiset.map_map, apM, rng, rng_rev]
  refine Multiset.map_congr rfl fun i _ => ?_
  simp only [Function.comp]
  push_cast
  rw [rev_c]
  linear_combination (-1 / 2 : ℂ) * hc

theorem regularAlgebraic_of_infinityType_progression {K : Fld} [NumberField K] {A : Cusp K (Fin n)} {u : ℕ} {a : ℤ} (u0 : 0 < u)
    (ha : 2 * a = ((n : ℤ) - 1) * (1 - u)) (hI : InfinityTypeMatchesHodgeTate ι A (htx l Φ n u a)) : A.IsRegularAlgebraic := by
  refine ⟨fun _ i => a + u * ((n : ℤ) - 1 - i) - ((n : ℤ) - 1) + i, fun τ => ⟨fun i j hij => anti_aux u u0 _ _ _ hij, ?_⟩⟩
  obtain ⟨ψ, hψ⟩ := AutomorphicRepresentationsGL.La.ext_emb τ
  have e : τ = rsC K ψ := RingHom.ext fun a => (hψ a).symm
  rw [e, hI ψ, htx_eq_map_range ha, Multiset.map_map, rng_rev]
  refine Multiset.map_congr rfl fun i _ => ?_
  simp only [Function.comp, AutomorphicRepresentationsGL.rhoB]
  push_cast
  rw [rev_c]
  ring
end CMTypeTargetWeight
end AutomorphyLifting.E
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil
open PolarisedDeformation.mh1 AutomorphyLifting.LiftingFieldLattice AutomorphyLifting.LiftingInductionStage AutomorphyLifting.E.CMTypeTargetWeight

theorem liftG_of_attachedPropertiesHalfExponent (hW : E.JacobiSumWeightsMetabelianRigidity) (hH : E.T.HsG) (hD : E.TowerDescentEveryRank) (hIw : AutomorphyLifting.T.PotentiallyIwahoriLevel) (hB : AutomorphyLifting.T.BfF)
    (hT : AutomorphyLifting.T.Tow) (hAt : E.At) (hUp : PolarisedDeformation.K.Up) (hLo : PolarisedDeformation.K.Lo) (hK : PolarisedDeformation.K.Kill)
    (hFl : PolarisedDeformation.K.Fl) (hIm : PolarisedDeformation.H.ImUp) : E.LiftG := by
  intro l n u a _ K _ ι π r R h2 n1 ou hln ha fK cπ ra att lf hI hl
  have lp : l.Prime := Fact.out
  have n0 : 0 < n := by omega
  have u0 : 0 < u := ou.pos
  have uπ : π.Unitary := cπ.1
  have fdK : FiniteDimensional ℚ K := fK.1.fd
  obtain ⟨K₁, t1, bf1, big1⟩ := stage (n * (n * u)) hB hIm fK lf.rep lf.big
  obtain ⟨B₀, hB₀⟩ := (hLo n K π ⊥ n0 fK uπ).2.2.1
  obtain ⟨B₁, hB₁⟩ := lf.ae
  obtain ⟨N₁, f1, hN₁⟩ := hIw n K π n0 fK uπ
  obtain ⟨N, fN, nN, KN, XN, hUn, hCr⟩ := field_ex (n := n) (l := l) hFl fdK
    (fd_sup f1 (fd_cyc (pow_pos lp.pos n))) lf.rep (insert l (B₀ ∪ B₁)) (by simp) hI fun P m h => (hl P m h).1
  generalize hBdef : insert l (B₀ ∪ B₁) = B at hUn
  have lB : ∀ P : Ideal Zb, (l : Zb) ∈ P → ¬ Off B P := fun P h o => o l (by simp [← hBdef]) lp h
  have oB : ∀ {P : Ideal Zb}, Off B P → Off B₀ P ∧ Off B₁ P := fun o => off_of (hBdef ▸ o)
  obtain ⟨K₂, t2, f2, tb, -, bg2, -⟩ := hT l n K₁ N R B ∅ bf1.fd
    (lf.rep.mono (Gal_anti (le_of_fieldTower₃ t1))) fN (Finset.disjoint_empty_right _)
  have big2 := bg2 big1
  have t12 : FieldTower₃ K K₂ := t1.trans t2
  have : FiniteDimensional ℚ K₂ := f2.1.fd
  have : FiniteDimensional ℚ N := fN
  have : NumberField K₂ := { to_charZero := inferInstance, to_finiteDimensional := f2.1.fd }
  have irr2 : Irr (Gal K₂) (red r) :=
    (Irr.mono big2.1 inf_le_left).iso (lf.iso.mono (Gal_anti (le_of_fieldTower₃ t12)))
  have A₁ := (hAt l n K ι π (hf n) r).2 n0 uπ att
  obtain ⟨π₂, u2, bc2⟩ := A₁.2.2.2.2.2.2 K₂ t12 (TensorProductLifting.irr_gen irr2)
  have att2 : IsAttachedHalfExponent π₂ ι (hf n) r := (A₁.1 K₂ π₂ (le_of_fieldTower₃ t12)).1 bc2
  have up2 := hUp n K K₂ π π₂ fK t12 uπ u2 bc2
  have sph2 : ∀ P : Ideal Zb, Off B P → P.IsMaximal → Sph π₂ P := fun P o m =>
    (up2.2.2.2.2.2.2 P).2.1 (hB₀ P m (oB o).1)
  have rg : Rg π₂ := ⟨n1, f2, up2.2.1 cπ, regularAlgebraic_baseChange_of_tower hUp fK t12 uπ u2 bc2 ra, fun P m => by
    by_cases o : Off B P
    · exact .inr (sph2 P o m)
    · exact .inl (tb P m o).1⟩
  have bf2 : IsDefiniteUnitaryBaseField l (n * (n * u)) K₂ := (hB l (n * (n * u)) K₁ lp).1 K₂ bf1 t2
  let U : Set (Ideal Zb) := {P | P.IsMaximal ∧ ¬ Off B P ∧ (l : Zb) ∉ P}
  have dv : IsSplitPlaceSetAwayFromEll l K₂ U := ⟨fun _ h => h.1, fun P h => (tb P h.1 h.2.1).1, fun P h => h.2.2,
    ⟨B, fun P h => h.2.1⟩, fun P h g _ => ⟨max_smul h.1 g, by rw [off_smul]; exact h.2.1,
      by rw [nat_smul_mem]; exact h.2.2⟩⟩
  obtain ⟨Φ, hΦ⟩ := exists_isPlaceCMType_of_split (l := l) hFl f2 fun P m h => (bf2.ell P m h).1
  obtain ⟨π₃, r₃, c3, w3, at3, iso3, loc3⟩ := hW l n K₂ ι π₂ r U (targetWeight Φ ι n (n * u)) rg
    ((hB l (n * (n * u)) K₂ lp).2.1 n (Nat.le_mul_of_pos_right n (Nat.mul_pos n0 u0)) bf2)
    (targetWeight_admissible f2 hΦ (Nat.mul_pos n0 u0)) att2 irr2 dv
    (fun P h => ⟨hN₁ K₂ π₂ t12 u2 bc2 P h.1 (((tb P h.1 h.2.1).2).trans (Gal_anti (le_sup_left.trans XN))),
      ((tb P h.1 h.2.1).2).trans (Gal_anti (le_sup_right.trans XN))⟩)
    (fun P m h => by
      have := m
      exact (hCr P m h).2.trans (qq_le_of_local_galois_fixes (tb P m (lB P h)).2))
    (fun P m hU h => sph2 P (by
      by_contra o
      exact hU ⟨m, o, h⟩) m)
  have sm : ∀ P : Ideal Zb, Off B P → (l : Zb) ∉ P := fun P o h => lB P h o
  obtain ⟨N₃, f3, -, hk⟩ := hK n K₂ π₃ {P | P.IsMaximal ∧ ¬ Off B P} B f2 c3.1 fun P h => h.2
  obtain ⟨K₃, t3, f3', tb3, -, bg3, -⟩ := hT l n K₂ N₃ R B ∅ f2
    (lf.rep.mono (Gal_anti (le_of_fieldTower₃ t12))) f3 (Finset.disjoint_empty_right _)
  have big3 := bg3 big2
  have t13 : FieldTower₃ K K₃ := t12.trans t3
  have : FiniteDimensional ℚ K₃ := f3'.1.fd
  have : NumberField K₃ := { to_charZero := inferInstance, to_finiteDimensional := f3'.1.fd }
  have le23 : K₂ ≤ K₃ := le_of_fieldTower₃ t3
  have le13 : K ≤ K₃ := le_of_fieldTower₃ t13
  have isoR : AutomorphyLiftingStatement.Iso (Gal K₃) (red R) (red r₃) :=
    (lf.iso.mono (Gal_anti le13)).trans (iso3.mono (Gal_anti le23)).symm
  have A₃ := (hAt l n K₂ ι π₃ (hf n) r₃).2 n0 c3.1 at3
  obtain ⟨π₄, u4, bc4⟩ := A₃.2.2.2.2.2.2 K₃ t3 (TensorProductLifting.irr_gen ((Irr.mono big3.1 inf_le_left).iso isoR))
  have at4 : IsAttachedHalfExponent π₄ ι (hf n) r₃ := (A₃.1 K₃ π₄ le23).1 bc4
  have up4 := hUp n K₂ K₃ π₃ π₄ f2 t3 c3.1 u4 bc4
  have sph4 : ∀ P : Ideal Zb, P.IsMaximal → Sph π₄ P := fun P m => by
    by_cases o : Off B P
    · exact (up4.2.2.2.2.2.2 P).2.1 ((loc3 P m).2 (fun h => h.2.1 o) (sm P o))
    · refine (hk K₃ π₄ t3 u4 bc4 P ⟨m, o⟩ (tb3 P m o).2).1 ((loc3 P m).1 ?_)
      by_cases h : (l : Zb) ∈ P
      · exact .inr h
      · exact .inl ⟨m, o, h⟩
  have bf3 : IsDefiniteUnitaryBaseField l (n * (n * u)) K₃ := (hB l (n * (n * u)) K₂ lp).1 K₃ bf2 t3
  have pol3 : Pol (kp K₃) K₃ (eps l) (gen R) := fun s hs hn g hg => lf.pol s (Gal_anti (maximalReal_mono le13) hs) (not_gal fK.1 f3'.1 le13 hs hn) g (Gal_anti le13 hg)
  have tg : Tgt K₃ R r₃ ∅ := ⟨lf.rep.mono (Gal_anti le13), pol3, isoR, fun P m _ h g hg => by
    by_cases o : Off B P
    · exact hB₁ P m (oB o).2 g ⟨hg.1, Gal_anti le13 hg.2⟩
    · exact hUn P m o h g ⟨⟨hg.1, Gal_anti le13 hg.2⟩,
        (tb P m o).2 ⟨Ine_le_Dec P hg.1, Gal_anti le23 hg.2⟩⟩⟩
  have Lw := BreuilKisin.deformationRing_hypotheses_holds.L
  have cr : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris n l K₃ P R ∧ PadicHodge.D.dR n l K₃ P R (htx l Φ n u a) :=
    fun P m h => by
      have r3 : IsRep (loc K₃ P) R := lf.rep.mono (loc_le.trans (Gal_anti le13))
      refine ⟨(Lw.res n l N K₃ P R R ⟨fN, m, h⟩ ⟨f3'.1.fd, m, h⟩
        (fun x hx => ⟨hx.1, (tb P m (lB P h)).2 (loc_mono le23 hx)⟩)
        (lf.rep.mono (loc_le.trans (Gal_anti KN))) r3 (.refl _ _)).1 (hCr P m h).1, ?_⟩
      rw [show htx l Φ n u a = fun _ => (Multiset.range n).map fun j : ℕ => a + u * j from funext (htx_eq_map_range ha)]
      exact (Lw.res n l K K₃ P R R ⟨fdK, m, h⟩ ⟨f3'.1.fd, m, h⟩ (loc_mono le13)
        (lf.rep.mono loc_le) r3 (.refl _ _)).2 _ (hl P m h).2
  have hΦ3 : IsPlaceCMType l K₃ Φ := isPlaceCMType_of_le f2 f3' le23 hΦ
  have inf3 : InfinityTypeMatchesHodgeTate ι π₃ (htx l Φ n (n * u) 0) := infinityTypeMatchesHodgeTate_of_wt_wtg hΦ w3
  obtain ⟨M, _, A, t4, irrM, cA, iA, attA⟩ := hH l n u a 0 K₃ ι Φ π₄ r₃ R h2 n1 ou hln bf3 hΦ3 (up4.2.1 c3)
    (fun ψ => (up4.2.2.1 ψ).trans (inf3 ψ)) sph4 at4 tg big3 cr
  have t14 : FieldTower₃ K M := t13.trans t4
  have fM : Fd M := fd_of_fd_of_twr fK t14
  have apA : HasArithmeticProgressionWeights A u := ap_of ha iA
  have raA : A.IsRegularAlgebraic := regularAlgebraic_of_infinityType_progression u0 ha iA
  obtain ⟨π', cs, -, bc', at', -⟩ := hD l n K M ι A R n1 fK t14 cA raA
    lf.rep lf.ae lf.pol (TensorProductLifting.irr_gen irrM) attA
  exact ⟨π', cs, ((hUp n K M π' A fK t14 cs.1 cA.1 bc').2.2.2.2.2.1 u).2 apA, at'⟩
end AutomorphyLifting.E
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace AutomorphyLifting.X
namespace WeightSpreadDescent
open AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil
variable {l n : ℕ} [Fact l.Prime]

def multisetSpread (m : Multiset ℤ) : ℕ := (m.toFinset ×ˢ m.toFinset).sup fun p => (p.1 - p.2).toNat

lemma sub_le_spread {m : Multiset ℤ} {x y : ℤ} (hx : x ∈ m) (hy : y ∈ m) : x - y ≤ multisetSpread m := by
  have h : (x - y).toNat ≤ multisetSpread m :=
    Finset.le_sup (f := fun p : ℤ × ℤ => (p.1 - p.2).toNat) (b := (x, y))
      (Finset.mem_product.2 ⟨Multiset.mem_toFinset.2 hx, Multiset.mem_toFinset.2 hy⟩)
  have := Int.self_le_toNat (x - y)
  omega

theorem spread_ex {K : Fld} [NumberField K] (ι : Ql l ≃+* ℂ) {f : ℤ} {h : HodgeTateWeightFamily l} (w : IsConjugateSymmetricWeights K f h) :
    ∃ B : ℕ, ∀ τ, ∀ x ∈ h τ, ∀ y ∈ h τ, x - y < B := by
  let ρ : (Qb →+* Ql l) → (K →+* ℂ) := fun τ => (ι.toRingHom.comp τ).comp (algebraMap K Qb)
  have eq : ∀ τ τ', ρ τ = ρ τ' → h τ = h τ' := fun τ τ' e => by
    obtain ⟨g, eg⟩ := PolarisedDeformation.th2.emb_conj τ τ'
    have gK : g ∈ Gal K := mem_Gal.2 fun x hx => τ.injective (by
      rw [eg]
      have := RingHom.congr_fun e ⟨x, hx⟩
      exact (ι.injective this).symm)
    have : τ' = τ.comp (g : Qb →+* Qb) := RingHom.ext fun x => (eg x).symm
    rw [this]
    exact ((w τ).1 g gK).symm
  have fin : (Set.range h).Finite := by
    refine (Set.finite_range fun σ : Set.range ρ => h (Classical.choose σ.2)).subset ?_
    rintro _ ⟨τ, rfl⟩
    exact ⟨⟨ρ τ, τ, rfl⟩, eq _ _ (Classical.choose_spec (⟨τ, rfl⟩ : ρ τ ∈ Set.range ρ))⟩
  refine ⟨fin.toFinset.sup multisetSpread + 1, fun τ x hx y hy => ?_⟩
  have h1 := sub_le_spread hx hy
  have h2 : multisetSpread (h τ) ≤ fin.toFinset.sup multisetSpread := Finset.le_sup (fin.mem_toFinset.2 ⟨τ, rfl⟩)
  push_cast
  omega

lemma step_ex (B : ℕ) : ∃ t : ℕ, ¬ l ∣ 2 * t + 1 ∧ B ≤ 2 * t + 1 := by
  have lp : l.Prime := Fact.out
  refine ⟨l * B, fun d => ?_, ?_⟩
  · have e : 2 * (l * B) + 1 = l * (2 * B) + 1 := by ring
    rw [e] at d
    exact lp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right (Dvd.intro _ rfl)).1 d))
  · nlinarith [lp.pos]

def wc (K : Fld) (n t : ℕ) : (K →+* ℂ) → Fin n → ℤ := fun _ i => t * ((n : ℤ) - 1) - 2 * t * i

theorem wtOk_wc {K : Fld} [NumberField K] (t : ℕ) : TameTaylorWilesSystems.IsDominantConjSelfDualWeight (wc K n t) := fun φ => by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · have : (i.val : ℤ) ≤ j.val := by exact_mod_cast hij
    have h0 : (0 : ℤ) ≤ t := by positivity
    simp only [wc]
    nlinarith
  · simp only [wc, AutomorphyLifting.E.CMTypeTargetWeight.rev_z]
    ring

theorem arithmeticProgression_of_wt_wc {K : Fld} [NumberField K] {π : Cusp K (Fin n)} {t : ℕ} (h : π.Wt (wc K n t)) : HasArithmeticProgressionWeights π (2 * t + 1) := fun τ =>
  (h τ).2.trans (PolarisedDeformation.kb.univ_map_eq _ _ fun i => by
    simp only [wc, AutomorphicRepresentationsGL.rhoB]
    push_cast
    ring)
end WeightSpreadDescent
end AutomorphyLifting.X
end
end
