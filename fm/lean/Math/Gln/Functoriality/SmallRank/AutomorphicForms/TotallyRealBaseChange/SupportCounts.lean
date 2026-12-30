import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.EulerPolynomialCounts
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.TrivialCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.NonunitarySums
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
namespace TotallyRealFunctoriality.QuadraticStepLifting
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)

theorem sum_toList_eq_map_sum {L : Fld} [NumberField L] {M : Type*} [AddCommMonoid M] (A : Isob L) (g : CF L → M) :
    ∑ i : Fin A.toList.length, g (A.toList[i.1]) = (A.map g).sum := by
  rw [Fin.sum_univ_fun_getElem A.toList g, ← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList]

theorem prod_toList_eq_map_prod {L : Fld} [NumberField L] {M : Type*} [CommMonoid M] (A : Isob L) (g : CF L → M) :
    ∏ i : Fin A.toList.length, g (A.toList[i.1]) = (A.map g).prod := by
  rw [Fin.prod_univ_fun_getElem A.toList g, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]

section
variable {x : Pt}
theorem FF_bind_left {ι : Type*} (A : Multiset ι) (g : ι → Multiset (Cl x)) (T : Multiset (Cl x)) (s : ℂ) :
    FF (A.bind g) T s = (A.map fun a => FF (g a) T s).sum := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a A ih => simp [Multiset.cons_bind, ih]

theorem FF_bind_right {ι : Type*} (A : Multiset ι) (g : ι → Multiset (Cl x)) (S : Multiset (Cl x)) (s : ℂ) :
    FF S (A.bind g) s = (A.map fun a => FF S (g a) s).sum := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a A ih => simp [Multiset.cons_bind, ih]

theorem FF_singleton_ch_eq_count (S : Multiset (Cl x)) (μ : Chr x) (s : ℂ) : FF S {ch μ} s = S.count (ch (μ⁻¹ * nu x (-s))) := by
  have e : ch μ⁻¹ = tw (nu x s) (ch (μ⁻¹ * nu x (-s))) := by
    rw [twist_charClass]
    congr 1
    have h1 : nu x s * nu x (-s) = 1 := by rw [← BaseChangeAndInduction.nu_add, add_neg_cancel, BaseChangeAndInduction.nu_zero]
    refine MonoidHom.ext fun a => ?_
    have h2 := congrArg (fun f : Chr x => f a) h1
    simp only [MonoidHom.mul_apply, MonoidHom.one_apply] at h2 ⊢
    rw [mul_left_comm, h2, mul_one]
  rw [FF, Multiset.map_singleton, classDual_character, classScalarProduct_comm, scalarProduct_singleton_left, e, Multiset.count_map_eq_count' _ _ (tw_inj _)]
end

theorem eul_add' (s t : Multiset ℂ) : AutomorphicTensorProduct.eulerPolynomial₂ (s + t) = AutomorphicTensorProduct.eulerPolynomial₂ s * AutomorphicTensorProduct.eulerPolynomial₂ t := by
  simp [AutomorphicTensorProduct.eulerPolynomial₂, Multiset.map_add, Multiset.prod_add]

theorem eul_bind {ι : Type*} (A : Multiset ι) (g : ι → Multiset ℂ) : AutomorphicTensorProduct.eulerPolynomial₂ (A.bind g) = (A.map fun a => AutomorphicTensorProduct.eulerPolynomial₂ (g a)).prod := by
  induction A using Multiset.induction_on with
  | empty => simp [AutomorphicTensorProduct.eulerPolynomial₂]
  | cons a A ih => simp [Multiset.cons_bind, ih, eul_add']

theorem tens_bind {ι : Type*} (A : Multiset ι) (g : ι → Multiset ℂ) (t : Multiset ℂ) :
    tens (A.bind g) t = A.bind fun a => tens (g a) t := Multiset.bind_assoc

theorem eul_tens_r {ι : Type*} (B : Multiset ι) (g : ι → Multiset ℂ) (s : Multiset ℂ) :
    AutomorphicTensorProduct.eulerPolynomial₂ (tens s (B.bind g)) = (B.map fun b => AutomorphicTensorProduct.eulerPolynomial₂ (tens s (g b))).prod := by
  induction B using Multiset.induction_on with
  | empty => simp [tens, AutomorphicTensorProduct.eulerPolynomial₂]
  | cons b B ih =>
    have e : tens s (g b + B.bind g) = tens s (g b) + tens s (B.bind g) := by
      simp [tens, Multiset.map_add, Multiset.bind_add]
    simp [Multiset.cons_bind, e, eul_add', ih]

variable {F L : Fld} [NumberField F] [NumberField L]

def pI (h : F ≤ L) (A : Isob L) (uA : AutomorphicTensorProduct.Unit A) (θ : CF L) (uθ : θ.f.Unitary) (i : Fin A.toList.length) : UnitaryCuspFormPair F :=
  @UnitaryCuspFormPair.mk F L _ h (A.toList[i.1]) θ (uA _ (Multiset.mem_toList.1 (List.getElem_mem _))) uθ

theorem count_inducedPair_eq_sum_over (h : F ≤ L) (A : Isob L) (uA : AutomorphicTensorProduct.Unit A) (θ : CF L) (uθ : θ.f.Unitary) (v : AutomorphicTensorProduct.Pl F) (s : ℂ) (i) :
    ffP (pI h A uA θ uθ i) v s = ∑ w ∈ ov h v, FF (supp (localComponentClass (A.toList[i.1]).f w)) (supp (localComponentClass θ.f w)) s := rfl

theorem eulerFactor_inducedPair (h : F ≤ L) (A : Isob L) (uA : AutomorphicTensorProduct.Unit A) (θ : CF L) (uθ : θ.f.Unitary) (v : AutomorphicTensorProduct.Pl F) (i) :
    (pI h A uA θ uθ i).eul v = ∏ w ∈ ov h v, expand ℂ (fd h w) (AutomorphicTensorProduct.eulerPolynomial₂ (tens (sat ((A.toList[i.1]).f.loc w)) (sat (θ.f.loc w)))) := rfl

theorem sum_count_inducedPair (h : F ≤ L) (A : Isob L) (uA : AutomorphicTensorProduct.Unit A) (θ : CF L) (uθ : θ.f.Unitary) (v : AutomorphicTensorProduct.Pl F) (s : ℂ) :
    ∑ i, ffP (pI h A uA θ uθ i) v s = ∑ w ∈ ov h v, FF (isobaricSupport A w) (supp (localComponentClass θ.f w)) s := by
  simp only [count_inducedPair_eq_sum_over]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [isobaricSupport, FF_bind_left]
  exact sum_toList_eq_map_sum A fun π => FF (supp (localComponentClass π.f w)) (supp (localComponentClass θ.f w)) s

theorem prod_eulerFactor_inducedPair (h : F ≤ L) (A : Isob L) (uA : AutomorphicTensorProduct.Unit A) (θ : CF L) (uθ : θ.f.Unitary) (v : AutomorphicTensorProduct.Pl F) :
    ∏ i, (pI h A uA θ uθ i).eul v = ∏ w ∈ ov h v, expand ℂ (fd h w) (AutomorphicTensorProduct.eulerPolynomial₂ (tens (satI A w) (sat (θ.f.loc w)))) := by
  simp only [eulerFactor_inducedPair]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [← map_prod, satI, tens_bind, eul_bind]
  congr 1
  exact prod_toList_eq_map_prod A fun π => AutomorphicTensorProduct.eulerPolynomial₂ (tens (sat (π.f.loc w)) (sat (θ.f.loc w)))

def pairOfIsobaricConstituents (A B : Isob F) (uA : AutomorphicTensorProduct.Unit A) (uB : AutomorphicTensorProduct.Unit B) (j : Fin B.toList.length × Fin A.toList.length) : UnitaryCuspFormPair F :=
  pI (le_refl F) A uA (B.toList[j.1.1]) (uB _ (Multiset.mem_toList.1 (List.getElem_mem _))) j.2

theorem sum_count_pair_eq_supportCount (A B : Isob F) (uA : AutomorphicTensorProduct.Unit A) (uB : AutomorphicTensorProduct.Unit B) (v : AutomorphicTensorProduct.Pl F) (s : ℂ) :
    ∑ j, ffP (pairOfIsobaricConstituents A B uA uB j) v s = FF (isobaricSupport A v) (isobaricSupport B v) s := by
  rw [Fintype.sum_prod_type]
  have e : ∀ b : Fin B.toList.length, ∑ a, ffP (pairOfIsobaricConstituents A B uA uB (b, a)) v s = FF (isobaricSupport A v) (supp (localComponentClass (B.toList[b.1]).f v)) s := fun b => by
    have := sum_count_inducedPair (le_refl F) A uA (B.toList[b.1]) (uB _ (Multiset.mem_toList.1 (List.getElem_mem _))) v s
    rw [Ar.placesOver_refl₃, Finset.sum_singleton] at this
    exact this
  simp only [e]
  show _ = FF _ (B.bind fun π => supp (localComponentClass π.f v)) s
  rw [FF_bind_right]
  exact sum_toList_eq_map_sum B fun π => FF (isobaricSupport A v) (supp (localComponentClass π.f v)) s

theorem prod_eulerFactor_pair_eq_tensor (A B : Isob F) (uA : AutomorphicTensorProduct.Unit A) (uB : AutomorphicTensorProduct.Unit B) (v : AutomorphicTensorProduct.Pl F) :
    ∏ j, (pairOfIsobaricConstituents A B uA uB j).eul v = AutomorphicTensorProduct.eulerPolynomial₂ (tens (satI A v) (satI B v)) := by
  rw [Fintype.prod_prod_type]
  have e : ∀ b : Fin B.toList.length, ∏ a, (pairOfIsobaricConstituents A B uA uB (b, a)).eul v = AutomorphicTensorProduct.eulerPolynomial₂ (tens (satI A v) (sat ((B.toList[b.1]).f.loc v))) := fun b => by
    have := prod_eulerFactor_inducedPair (le_refl F) A uA (B.toList[b.1]) (uB _ (Multiset.mem_toList.1 (List.getElem_mem _))) v
    rw [Ar.placesOver_refl₃, Finset.prod_singleton, Ar.fd_refl, expand_one] at this
    exact this
  simp only [e]
  rw [satI.eq_def B, eul_tens_r]
  exact prod_toList_eq_map_prod B fun π => AutomorphicTensorProduct.eulerPolynomial₂ (tens (satI A v) (sat (π.f.loc v)))

abbrev o1 (L : Fld) [NumberField L] : CF L := cf (Hecke.one L).cusp one_pos

theorem supportCount_trivial_eq_count {w : AutomorphicTensorProduct.Pl L} (S : Multiset (Cl (ptV L w))) (s : ℂ) : FF S (supp (localComponentClass (o1 L).f w)) s = S.count (ch (nu _ (-s))) := by
  show FF S (supp (localComponentClass (Hecke.one L).cusp w)) s = _
  rw [localClass_hecke_one_eq_nu_zero, BaseChangeAndInduction.nu_zero, (cuspidal_charClass continuous_const).supp, FF_singleton_ch_eq_count]
  congr 2
  exact MonoidHom.ext fun a => by simp

theorem aiE (L' : GammaComparisonOverExtensions) (gl : Glob) {k : Fld} [NumberField k] (hL : F ≤ L) (hk : F ≤ k) {B : Isob L} {A : Isob k}
    (uB : AutomorphicTensorProduct.Unit B) (uA : AutomorphicTensorProduct.Unit A)
    (E : ∀ᶠ v in cofinite, ∏ y ∈ ov hL v, expand ℂ (fd hL y) (AutomorphicTensorProduct.eulerPolynomial₂ (satI B y)) =
      ∏ x ∈ ov hk v, expand ℂ (fd hk x) (AutomorphicTensorProduct.eulerPolynomial₂ (satI A x))) (v : AutomorphicTensorProduct.Pl F) (s : ℂ) :
    ∑ y ∈ ov hL v, (isobaricSupport B y).count (ch (nu _ (-s))) = ∑ x ∈ ov hk v, (isobaricSupport A x).count (ch (nu _ (-s))) := by
  have e := sum_count_eq_of_eulerFactor_eventually_eq L' gl (pI hL B uB (o1 L) Ar.one_unitary) (pI hk A uA (o1 k) Ar.one_unitary) (by
    filter_upwards [E] with v e
    rw [prod_eulerFactor_inducedPair, prod_eulerFactor_inducedPair]
    simpa only [Ar.sat_one gl, BaseChangeAndInduction.Ar.tens_one] using e) v s
  simpa only [sum_count_inducedPair, supportCount_trivial_eq_count] using e

end TotallyRealFunctoriality.QuadraticStepLifting
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
namespace TotallyRealFunctoriality.QuadraticStepLifting
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)

theorem nr_count {f : ℕ} (f0 : 0 < f) {a : ℂ} (a0 : a ≠ 0) (r : ℂ) : (nthRoots f a).count r = if r ^ f = a then 1 else 0 := by
  have nd : (nthRoots f a).Nodup := nodup_roots (separable_X_pow_sub_C a (by exact_mod_cast f0.ne') a0)
  rw [Multiset.count_eq_of_nodup nd]
  simp only [mem_nthRoots f0]

theorem nr_card {f : ℕ} (f0 : 0 < f) (a : ℂ) : Multiset.card (nthRoots f a) = f := by
  have := (IsAlgClosed.splits (X ^ f - C a : ℂ[X])).natDegree_eq_card_roots
  rw [natDegree_X_pow_sub_C] at this
  exact this.symm

theorem bind_count {f : ℕ} (f0 : 0 < f) (s : Multiset ℂ) (hs : ∀ a ∈ s, a ≠ 0) (r : ℂ) :
    (s.bind (nthRoots f)).count r = s.count (r ^ f) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.cons_bind, Multiset.count_add, ih fun b m => hs b (Multiset.mem_cons_of_mem m),
      nr_count f0 (hs a (Multiset.mem_cons_self _ _)), Multiset.count_cons, add_comm]

theorem bind_card {f : ℕ} (f0 : 0 < f) (s : Multiset ℂ) : Multiset.card (s.bind (nthRoots f)) = f * Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [Multiset.cons_bind, Multiset.card_add, ih, nr_card f0, Multiset.card_cons]; ring

variable {F K : Fld} [NumberField F] [NumberField K]

def tv (h : F ≤ K) (B : Isob K) (v : AutomorphicTensorProduct.Pl F) : Multiset ℂ := ∑ w ∈ ov h v, (satI B w).bind (nthRoots (fd h w))

theorem eulerPoly_inducedSatake (h : F ≤ K) (B : Isob K) (v : AutomorphicTensorProduct.Pl F) :
    AutomorphicTensorProduct.eulerPolynomial₂ (tv h B v) = ∏ w ∈ ov h v, expand ℂ (fd h w) (AutomorphicTensorProduct.eulerPolynomial₂ (satI B w)) := Polynomial.funext fun X => by
  rw [SupportCharacterSeparation.ev_eul, tv, SupportCharacterSeparation.ev_sum, eval_prod]
  exact Finset.prod_congr rfl fun w _ => by rw [expand_eval, SupportCharacterSeparation.ev_eul, (SupportCharacterSeparation.ev_roots (BaseChangeAndInduction.fd_pos _ w) _ _).1]

theorem inducedSatake_ne_zero (h : F ≤ K) (B : Isob K) (v : AutomorphicTensorProduct.Pl F) (H : ∀ w ∈ ov h v, ∀ a ∈ satI B w, a ≠ 0) : ∀ r ∈ tv h B v, r ≠ 0 := by
  intro r m
  obtain ⟨w, hw, m⟩ := Multiset.mem_sum.1 m
  obtain ⟨a, ha, m⟩ := Multiset.mem_bind.1 m
  rintro rfl
  have := (mem_nthRoots (BaseChangeAndInduction.fd_pos _ w)).1 m
  rw [zero_pow (BaseChangeAndInduction.fd_pos _ w).ne'] at this
  exact H w hw a ha this.symm

theorem count_tv_eq_sum_count_satI (h : F ≤ K) (B : Isob K) (v : AutomorphicTensorProduct.Pl F) (H : ∀ w ∈ ov h v, ∀ a ∈ satI B w, a ≠ 0) (r : ℂ) :
    (tv h B v).count r = ∑ w ∈ ov h v, (satI B w).count (r ^ fd h w) := by
  rw [tv, Multiset.count_sum']
  exact Finset.sum_congr rfl fun w hw => bind_count (BaseChangeAndInduction.fd_pos _ w) _ (H w hw) r

theorem card_tv_eq_sum_fd_mul_card_satI (h : F ≤ K) (B : Isob K) (v : AutomorphicTensorProduct.Pl F) :
    Multiset.card (tv h B v) = ∑ w ∈ ov h v, fd h w * Multiset.card (satI B w) := by
  rw [tv, Multiset.card_sum]
  exact Finset.sum_congr rfl fun w _ => bind_card (BaseChangeAndInduction.fd_pos _ w) _

section
variable {x : Pt}
theorem ch_nu_eq_iff_cpow_neg_eq {z z' : ℂ} : ch (nu x z) = ch (nu x z') ↔ (SymplecticTransfer.qv x.v : ℂ) ^ (-z) = (SymplecticTransfer.qv x.v : ℂ) ^ (-z') := by
  refine ⟨fun e => ?_, fun e => congrArg ch (SupportCharacterSeparation.nu_eq e)⟩
  have := congrArg (fun χ : Chr x => (χ (SymplecticTransfer.unif x.v) : ℂ)) (charClass_injective e)
  simpa only [BaseChangeAndInduction.QuadraticCharacterInduction.nu_unif] using this

theorem count_unramifiedChar_eq_count_cpow (Y : Multiset ℂ) (z₀ : ℂ) : (Y.map fun z => ch (nu x z)).count (ch (nu x z₀)) =
    (Y.map fun z => (SymplecticTransfer.qv x.v : ℂ) ^ (-z)).count ((SymplecticTransfer.qv x.v : ℂ) ^ (-z₀)) := by
  induction Y using Multiset.induction_on with
  | empty => simp
  | cons a Y ih =>
    simp only [Multiset.map_cons, Multiset.count_cons, ih]
    simp only [ch_nu_eq_iff_cpow_neg_eq]
end

theorem exists_small_exponents_of_spherical (I : In) (A : Isob K) (v : AutomorphicTensorProduct.Pl K) (uA : AutomorphicTensorProduct.Unit A) (hs : SphI A v) : ∃ Y : Multiset ℂ, (∀ z ∈ Y, |z.re| < 1 / 2) ∧
    satI A v = Y.map (fun z => (SymplecticTransfer.qv v : ℂ) ^ (-z)) ∧ isobaricSupport A v = Y.map fun z => ch (nu _ z) := by
  induction A using Multiset.induction_on with
  | empty => exact ⟨0, by simp, rfl, rfl⟩
  | cons π A ih =>
    obtain ⟨Y, h0, h1, h2⟩ := ih (fun a ha => uA a (Multiset.mem_cons_of_mem ha)) fun a ha => hs a (Multiset.mem_cons_of_mem ha)
    obtain ⟨Y', g1, g2, g3⟩ := UnitarityOfLifts.exists_satake_exponents_lt_half I.glob I.exp π.f π.2 (uA π (Multiset.mem_cons_self _ _)) v (hs π (Multiset.mem_cons_self _ _))
    refine ⟨Y' + Y, fun z m => (Multiset.mem_add.1 m).elim (g3 z) (h0 z), ?_, ?_⟩
    · rw [Multiset.map_add, ← g1, ← h1]; simp [satI, Multiset.cons_bind]
    · rw [Multiset.map_add, ← g2, ← h2]; simp [isobaricSupport, Multiset.cons_bind]

theorem re_eq {w : AutomorphicTensorProduct.Pl K} {z z' : ℂ} (e : (SymplecticTransfer.qv w : ℂ) ^ (-z) = (SymplecticTransfer.qv w : ℂ) ^ (-z')) : z.re = z'.re := by
  have q1 := SymplecticTransfer.one_lt_residueCard₇ w
  have q0 := SymplecticTransfer.residueCard_pos₃ w
  have := congrArg (fun c : ℂ => ‖c‖) e
  rw [show (SymplecticTransfer.qv w : ℂ) = ((SymplecticTransfer.qv w : ℝ) : ℂ) from rfl, Complex.norm_cpow_eq_rpow_re_of_pos q0, Complex.norm_cpow_eq_rpow_re_of_pos q0] at this
  have := (Real.rpow_right_inj q0 q1.ne').1 this
  simpa using this

end TotallyRealFunctoriality.QuadraticStepLifting
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
namespace TotallyRealFunctoriality.QuadraticStepLifting
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)

variable {F K : Fld} [NumberField F] [NumberField K]

theorem sup_eq (I : In) {v : AutomorphicTensorProduct.Pl F} {U : Isob F} {t : Multiset ℂ} (ht : ∀ r ∈ t, r ≠ 0) (hr : rank U = Multiset.card t)
    (hc : ∀ r ∈ t, (isobaricSupport U v).count (ch (nu _ (SupportCharacterSeparation.lq v r))) = t.count r) :
    isobaricSupport U v = t.map fun r => ch (nu _ (SupportCharacterSeparation.lq v r)) := by
  have inj : Set.InjOn (fun r => ch (nu (ptV F v) (SupportCharacterSeparation.lq v r))) {r | r ∈ t} := fun r m r' m' e => by
    have e' : ch (nu (ptV F v) (SupportCharacterSeparation.lq v r)) = ch (nu (ptV F v) (SupportCharacterSeparation.lq v r')) := e
    have : (SymplecticTransfer.qv v : ℂ) ^ (-SupportCharacterSeparation.lq v r) = (SymplecticTransfer.qv v : ℂ) ^ (-SupportCharacterSeparation.lq v r') := (ch_nu_eq_iff_cpow_neg_eq (x := ptV F v)).1 e'
    rwa [SupportCharacterSeparation.lq_spec v (ht r m), SupportCharacterSeparation.lq_spec v (ht r' m')] at this
  have le : (t.map fun r => ch (nu (ptV F v) (SupportCharacterSeparation.lq v r))) ≤ isobaricSupport U v := by
    refine Multiset.le_iff_count.2 fun c => ?_
    by_cases m : c ∈ t.map fun r => ch (nu (ptV F v) (SupportCharacterSeparation.lq v r))
    · obtain ⟨r, mr, rfl⟩ := Multiset.mem_map.1 m
      rw [Multiset.count_map_eq_count _ _ inj _ mr, hc r mr]
    · rw [Multiset.count_eq_zero_of_notMem m]; exact Nat.zero_le _
  obtain ⟨S', e⟩ := Multiset.le_iff_exists_add.1 le
  have r1 : rk (isobaricSupport U v) = rank U := CuspFormLocalComponents₂.rank_isobaricSupport U v
  have r2 : rk (t.map fun r => ch (nu (ptV F v) (SupportCharacterSeparation.lq v r))) = Multiset.card t := by
    rw [rk, Multiset.map_map]
    have : (t.map (dm ∘ fun r => ch (nu (ptV F v) (SupportCharacterSeparation.lq v r)))) = t.map fun _ => 1 :=
      Multiset.map_congr rfl fun r _ => dim_charClass (nu_cont _)
    rw [this]; simp
  have r3 : rk S' = 0 := by
    have : rk (isobaricSupport U v) = rk (t.map fun r => ch (nu (ptV F v) (SupportCharacterSeparation.lq v r))) + rk S' := by rw [e]; simp [rk]
    omega
  have z : S' = 0 := Multiset.eq_zero_of_forall_notMem fun a m => by
    have pa : a ∈ isobaricSupport U v := e ▸ Multiset.mem_add.2 (.inr m)
    obtain ⟨π, -, m'⟩ := Multiset.mem_bind.1 pa
    have p := (allCuspidal_support (CuspFormLocalComponents₂.rank_localComponent_pos π v) a m').pos
    have := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem dm m)
    rw [show (S'.map dm).sum = 0 from r3] at this
    omega
  rw [e, z, add_zero]

theorem sat_of_sup (I : In) {U : Isob F} {v : AutomorphicTensorProduct.Pl F} {t : Multiset ℂ} (ht : ∀ r ∈ t, r ≠ 0) (sph : SphI U v)
    (S : isobaricSupport U v = t.map fun r => ch (nu (ptV F v) (SupportCharacterSeparation.lq v r))) : satI U v = t := by
  obtain ⟨Y', e1, e2⟩ := exists_exponents_of_spherical I U v sph
  have e3 : (Y'.map fun z => ch (nu (ptV F v) z)) = t.map fun r => ch (nu (ptV F v) (SupportCharacterSeparation.lq v r)) := e2.symm.trans S
  have g : ∀ z, (cc (ch (nu (ptV F v) z)) (SymplecticTransfer.unif v) : ℂ) = (SymplecticTransfer.qv v : ℂ) ^ (-z) := fun z => by
    rw [centralChar_charClass (nu_cont _)]
    exact BaseChangeAndInduction.QuadraticCharacterInduction.nu_unif z
  have m := congrArg (Multiset.map fun a => (cc a (SymplecticTransfer.unif v) : ℂ)) e3
  rw [Multiset.map_map, Multiset.map_map] at m
  rw [e1]
  have a1 : (Y'.map ((fun a => (cc a (SymplecticTransfer.unif v) : ℂ)) ∘ fun z => ch (nu (ptV F v) z))) = Y'.map fun z => (SymplecticTransfer.qv v : ℂ) ^ (-z) :=
    Multiset.map_congr rfl fun z _ => g z
  have a2 : (t.map ((fun a => (cc a (SymplecticTransfer.unif v) : ℂ)) ∘ fun r => ch (nu (ptV F v) (SupportCharacterSeparation.lq v r)))) = t :=
    (Multiset.map_congr rfl fun r hr => (g _).trans (SupportCharacterSeparation.lq_spec v (ht r hr))).trans (Multiset.map_id' _)
  rw [← a1, m, a2]

theorem place (I : In) (h : F ≤ K) {B : Isob K} {U : Isob F} (uB : AutomorphicTensorProduct.Unit B)
    (hr : rank U = F.relfinrank K * rank B) (v : AutomorphicTensorProduct.Pl F) (hv : UnrIn h v) (hs : ∀ w ∈ ov h v, SphI B w)
    (hc : ∀ s, (isobaricSupport U v).count (ch (nu _ (-s))) = ∑ w ∈ ov h v, (isobaricSupport B w).count (ch (nu _ (-s)))) :
    SphI U v ∧ satI U v = tv h B v := by
  have dat : ∀ w, ∃ Y : Multiset ℂ, w ∈ ov h v → (∀ z ∈ Y, |z.re| < 1 / 2) ∧
      satI B w = Y.map (fun z => (SymplecticTransfer.qv w : ℂ) ^ (-z)) ∧ isobaricSupport B w = Y.map fun z => ch (nu _ z) := fun w => by
    by_cases m : w ∈ ov h v
    · obtain ⟨Y, a⟩ := exists_small_exponents_of_spherical I B w uB (hs w m)
      exact ⟨Y, fun _ => a⟩
    · exact ⟨0, fun a => absurd a m⟩
  choose Y hY using dat
  have nz : ∀ w ∈ ov h v, ∀ a ∈ satI B w, a ≠ 0 := fun w m a ma => by
    rw [(hY w m).2.1] at ma
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 ma
    exact SupportCharacterSeparation.qPow_ne_zero w _
  have ht := inducedSatake_ne_zero h B v nz
  have card_s : ∀ w ∈ ov h v, Multiset.card (satI B w) = rank B := fun w m => by
    have r1 := CuspFormLocalComponents₂.rank_isobaricSupport B w
    rw [(hY w m).2.2, rk, Multiset.map_map] at r1
    have : ((Y w).map (dm ∘ fun z => ch (nu (ptV K w) z))) = (Y w).map fun _ => 1 :=
      Multiset.map_congr rfl fun r _ => dim_charClass (nu_cont _)
    rw [this] at r1
    rw [(hY w m).2.1, Multiset.card_map, ← r1]; simp
  have fsum : ∑ w ∈ ov h v, fd h w = F.relfinrank K := by
    have : ∑ᶠ w ∈ {w | und h w = v}, fd h w = F.relfinrank K := hv
    rwa [show {w | und h w = v} = ↑(ov h v) from Set.ext fun _ => BaseChangeAndInduction.mem_placesOver₆.symm, finsum_mem_coe_finset] at this
  have card_t : rank U = Multiset.card (tv h B v) := by
    rw [hr, card_tv_eq_sum_fd_mul_card_satI, ← fsum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun w m => by rw [card_s w m]
  have cnt : ∀ r ∈ tv h B v, (isobaricSupport U v).count (ch (nu _ (SupportCharacterSeparation.lq v r))) = (tv h B v).count r := fun r m => by
    have := hc (-SupportCharacterSeparation.lq v r)
    rw [neg_neg] at this
    rw [this, count_tv_eq_sum_count_satI h B v nz]
    refine Finset.sum_congr rfl fun w hw => ?_
    have e : (SymplecticTransfer.qv w : ℂ) ^ (-SupportCharacterSeparation.lq v r) = r ^ fd h w := by
      rw [SupportCharacterSeparation.qv_cpow_eq_qv_placeUnder_cpow_pow h w, BaseChangeAndInduction.mem_placesOver₆.1 hw, SupportCharacterSeparation.lq_spec v (ht r m)]
    have c1 := count_unramifiedChar_eq_count_cpow (x := ptV K w) (Y w) (SupportCharacterSeparation.lq v r)
    rw [(hY w hw).2.2]
    refine c1.trans ?_
    show ((Y w).map fun z => (SymplecticTransfer.qv w : ℂ) ^ (-z)).count ((SymplecticTransfer.qv w : ℂ) ^ (-SupportCharacterSeparation.lq v r)) = _
    rw [← (hY w hw).2.1, e]
  have S := sup_eq I ht card_t cnt
  have hZ : ∀ z ∈ (tv h B v).map (SupportCharacterSeparation.lq v), |z.re| < 1 / 2 := fun z m => by
    obtain ⟨r, m₁, rfl⟩ := Multiset.mem_map.1 m
    have r0 := ht r m₁
    obtain ⟨w, hw, m₂⟩ := Multiset.mem_sum.1 m₁
    obtain ⟨a, ha, m₃⟩ := Multiset.mem_bind.1 m₂
    have e1 := (mem_nthRoots (BaseChangeAndInduction.fd_pos _ w)).1 m₃
    rw [(hY w hw).2.1] at ha
    obtain ⟨z₀, hz, rfl⟩ := Multiset.mem_map.1 ha
    have e : (SymplecticTransfer.qv w : ℂ) ^ (-SupportCharacterSeparation.lq v r) = (SymplecticTransfer.qv w : ℂ) ^ (-z₀) := by
      rw [← e1, SupportCharacterSeparation.qv_cpow_eq_qv_placeUnder_cpow_pow h w, BaseChangeAndInduction.mem_placesOver₆.1 hw, SupportCharacterSeparation.lq_spec v r0]
    rw [re_eq e]
    exact (hY w hw).1 z₀ hz
  have S' : isobaricSupport U v = ((tv h B v).map (SupportCharacterSeparation.lq v)).map fun z => ch (nu (ptV F v) z) := by
    rw [Multiset.map_map]; exact S
  have sph : SphI U v := SplitPlaceTransport.mem_sph I.glob hZ S'
  exact ⟨sph, sat_of_sup I ht sph S⟩

end TotallyRealFunctoriality.QuadraticStepLifting
end
end
