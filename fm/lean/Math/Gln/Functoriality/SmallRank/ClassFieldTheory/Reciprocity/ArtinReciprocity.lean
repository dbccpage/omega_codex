import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Statement
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.LocalNormCompatibility
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.WildInertia
import Gln.Functoriality.SmallRank.NumberFields.SUnits.Hermite
section
namespace ClassFieldsTheory
open T
variable (rc : Recip) (wa : WeakApproximation₃) (os : OpenSub) (ni : ExistsIdeleNorm) (ng : NormGroupProperties) (lg : LocGal) (lp : LocPow) (su : SUnitPowerIndex₂)
include rc wa os ni ng lg lp su
theorem kummerExistence_holds₂ : KummerExistence := K.kummerExistence_of_local_and_sUnit ⟨rc, wa, os, ni, ng⟩ lg lp su
theorem kummer_second_statement_holds : KummerCompleteSplitting := K.second_kummer_statement ⟨rc, wa, os, ni, ng⟩ lg lp su
theorem split : Split := K.split ⟨rc, wa, os, ni, ng⟩ (kummer_second_statement_holds rc wa os ni ng lg lp su)
theorem globEx : WeilDeligneTheory.GlobEx := K.globEx ⟨rc, wa, os, ni, ng⟩ (kummerExistence_holds₂ rc wa os ni ng lg lp su)
theorem locGlob (ln : LocalNormSubgroupOpen) (la : LocAb) : LocGlob :=
  K.locGlob ⟨rc, wa, os, ni, ng⟩ (kummer_second_statement_holds rc wa os ni ng lg lp su) ln la
theorem realGlob : RealGlob := K.realGlob ⟨rc, wa, os, ni, ng⟩ (kummer_second_statement_holds rc wa os ni ng lg lp su)
end ClassFieldsTheory
end
section
open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField Filter WithZero
noncomputable section
namespace ClassFieldsTheory.R

section
variable {k : Type} [Field k] [NumberField k] {A : Type} [CommGroup A]
lemma fin_dvd {N : ℕ} (hN : N ≠ 0) : {v : Pl k | (N : 𝓞 k) ∈ v.asIdeal}.Finite :=
  (Ideal.finite_factors (I := Ideal.span {(N : 𝓞 k)}) (by simpa using hN)).subset fun v hv => by
    simpa [Ideal.dvd_span_singleton] using hv
lemma top_of (hW : T.WeakApproximation₃) {N : ℕ} (hN : N ≠ 0) {Z : Subgroup (IdeleGroup₄ k)} (h1 : IsOpen (Z : Set (IdeleGroup₄ k)))
    (h2 : ∀ u, principalIdele₄ k u ∈ Z) (h3 : ∀ v : Pl k, (N : 𝓞 k) ∉ v.asIdeal → ∀ b, atI v b ∈ Z) (a) : a ∈ Z := by
  rw [hW k Z (fin_dvd hN).toFinset h1 (by rintro _ ⟨u, rfl⟩; exact h2 u) fun v hv => h3 v (by simpa using hv)]
  trivial
lemma rng_of (hW : T.WeakApproximation₃) {N : ℕ} (hN : N ≠ 0) {ω : IdeleGroup₄ k →* A} (h : IsOpenKernelHeckeCharacter₃ ω) {B : Subgroup A}
    (h3 : ∀ v : Pl k, (N : 𝓞 k) ∉ v.asIdeal → ∀ b, ω (atI v b) ∈ B) (a) : ω a ∈ B :=
  top_of hW hN (Z := B.comap ω) (Subgroup.isOpen_mono (fun x hx => by
    rw [Subgroup.mem_comap, show ω x = 1 from hx]; exact one_mem _) h.1)
    (fun u => by rw [Subgroup.mem_comap, h.2]; exact one_mem _) h3 a
lemma heckeCharacter_ext_of_eq_away_from_level (hW : T.WeakApproximation₃) {N : ℕ} (hN : N ≠ 0) {ω ω' : IdeleGroup₄ k →* A} (h : IsOpenKernelHeckeCharacter₃ ω) (h' : IsOpenKernelHeckeCharacter₃ ω')
    (h3 : ∀ v : Pl k, (N : 𝓞 k) ∉ v.asIdeal → ∀ b, ω (atI v b) = ω' (atI v b)) : ω = ω' :=
  MonoidHom.ext <| top_of hW hN (Z := ω.eqLocus ω')
    (Subgroup.isOpen_mono (H₁ := ω.ker ⊓ ω'.ker) (fun x hx => hx.1.trans hx.2.symm) (h.1.inter h'.1))
    (fun u => (h.2 u).trans (h'.2 u).symm) h3
lemma isOpenKernelHeckeCharacter_comp₂ {B : Type} [CommGroup B] {ω : IdeleGroup₄ k →* A} (h : IsOpenKernelHeckeCharacter₃ ω) (c : A →* B) : IsOpenKernelHeckeCharacter₃ (c.comp ω) :=
  ⟨Subgroup.isOpen_mono (fun x hx => by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, show ω x = 1 from hx, map_one]) h.1,
    fun u => by rw [MonoidHom.comp_apply, h.2, map_one]⟩
lemma isOpenKernelHeckeCharacter_one₂ : IsOpenKernelHeckeCharacter₃ (1 : IdeleGroup₄ k →* A) := ⟨by rw [MonoidHom.ker_one]; exact isOpen_univ, fun _ => rfl⟩
lemma identityComponent_le_ker_heckeCharacter (hO : T.OpenSub) {ω : IdeleGroup₄ k →* A} (h : IsOpenKernelHeckeCharacter₃ ω) : C0 k ≤ ω.ker := (hO k _ h.1).1
end

variable {k L M : Fld} [NumberField k] [NumberField L] [NumberField M] {A B : Type} [CommGroup A] [CommGroup B]
def IsArtinMapAt₂ (k : Fld) [NumberField k] (U : Ideal Zb → Prop) (χ : Gal k →* A) (ω : IdeleGroup₄ k →* A) : Prop :=
  IsOpenKernelHeckeCharacter₃ ω ∧ ∀ (v : Pl k) (P : Ideal Zb), P.IsMaximal → P.under (𝓞 k) = v.asIdeal →
    U P → ∀ φ : Gal k, IsFrob k P φ → ∀ a, ω (atI v a) = χ φ ^ od a
def Out (N : ℕ) (P : Ideal Zb) : Prop := (N : Zb) ∉ P
def Unr (χ : Gal k →* A) (P : Ideal Zb) : Prop := ∀ g : Gal k, (g : G) ∈ Ine P → χ g = 1
lemma isArt_iff {χ : Gal k →* A} {ω} : IsArt k χ ω ↔ IsArtinMapAt₂ k (Unr χ) χ ω := Iff.rfl
def rs (h : k ≤ L) (χ : Gal k →* A) : Gal L →* A := χ.comp (Subgroup.inclusion (Gal_anti h))
variable {U U' : Ideal Zb → Prop} {χ : Gal k →* A} {ω ω' : IdeleGroup₄ k →* A} {N : ℕ}
lemma IsArtinMapAt₂.mono (h : IsArtinMapAt₂ k U χ ω) (hU : ∀ P, P.IsMaximal → U' P → U P) : IsArtinMapAt₂ k U' χ ω :=
  ⟨h.1, fun v P a b c => h.2 v P a b (hU P a c)⟩
lemma IsArtinMapAt₂.comp (h : IsArtinMapAt₂ k U χ ω) (c : A →* B) : IsArtinMapAt₂ k U (c.comp χ) (c.comp ω) :=
  ⟨isOpenKernelHeckeCharacter_comp₂ h.1 c, fun v P a b d φ e x => by simp only [MonoidHom.comp_apply, h.2 v P a b d φ e, map_zpow]⟩
lemma out_l {N N' : ℕ} (P : Ideal Zb) (_ : P.IsMaximal) (h : Out (N * N') P) : Out N P :=
  fun e => h (by push_cast; exact P.mul_mem_right _ e)
lemma out_r {N N' : ℕ} (P : Ideal Zb) (_ : P.IsMaximal) (h : Out (N * N') P) : Out N' P :=
  fun e => h (by push_cast; exact P.mul_mem_left _ e)
lemma exists_prime_over_and_frobenius (v : Pl k) : ∃ P : Ideal Zb, P.IsMaximal ∧ P.under (𝓞 k) = v.asIdeal ∧
    (∀ N : ℕ, (N : 𝓞 k) ∉ v.asIdeal → Out N P) ∧ ∃ φ : Gal k, IsFrob k P φ := by
  obtain ⟨P, h1, h2⟩ := WeilDeligneTheory.exists_over k v
  obtain ⟨φ, h⟩ := exists_frob k P
  exact ⟨P, h1, h2, fun N hN e => hN (h2 ▸ (nat_mem_under k P N).2 e), ⟨φ, h.1⟩, h⟩
lemma IsArtinMapAt₂.uniq (hW : T.WeakApproximation₃) (hN : N ≠ 0) (h : IsArtinMapAt₂ k (Out N) χ ω) (h' : IsArtinMapAt₂ k (Out N) χ ω') : ω = ω' :=
  heckeCharacter_ext_of_eq_away_from_level hW hN h.1 h'.1 fun v hv b => by
    obtain ⟨P, h1, h2, h3, φ, h4⟩ := exists_prime_over_and_frobenius v
    rw [h.2 v P h1 h2 (h3 N hv) φ h4, h'.2 v P h1 h2 (h3 N hv) φ h4]
lemma IsArtinMapAt₂.rng_le (hW : T.WeakApproximation₃) (hN : N ≠ 0) (h : IsArtinMapAt₂ k (Out N) χ ω) : ω.range ≤ χ.range := by
  rintro _ ⟨a, rfl⟩
  refine rng_of hW hN h.1 (fun v hv b => ?_) a
  obtain ⟨P, h1, h2, h3, φ, h4⟩ := exists_prime_over_and_frobenius v
  rw [h.2 v P h1 h2 (h3 N hv) φ h4]
  exact zpow_mem (MonoidHom.mem_range.2 ⟨φ, rfl⟩) _
lemma frob_mul {P : Ideal Zb} [P.IsMaximal] {φ g : G} (h : IsFrob k P φ) (hg : g ∈ LocalInertiaGroup k P) :
    IsFrob k P (φ * g) := frob_iff.2 (by simpa using (frob_iff.1 h).mul (isDeg_zero.2 hg))
lemma IsArtinMapAt₂.unr (h : IsArtinMapAt₂ k U χ ω) {P : Ideal Zb} [hP : P.IsMaximal] (hU : U P) : Unr χ P := fun g hg => by
  obtain ⟨φ, hφ⟩ := exists_frob k P
  obtain ⟨π, hπ⟩ := ex_pi (placeUnderMaximalIdeal₃ k P)
  have h1 := h.2 (placeUnderMaximalIdeal₃ k P) P hP rfl hU ⟨φ, hφ.1⟩ hφ π
  have h2 := h.2 (placeUnderMaximalIdeal₃ k P) P hP rfl hU (⟨φ, hφ.1⟩ * g) (frob_mul hφ ⟨hg, g.2⟩) π
  rw [h1, hπ, zpow_one, zpow_one, map_mul] at h2
  simpa using h2
lemma IsArtinMapAt₂.pull (h : IsArtinMapAt₂ k U χ ω) {ι : B →* A} (hι : Function.Injective ι) {χ' : Gal k →* B}
    (e : ι.comp χ' = χ) (hr : ∀ a, ω a ∈ ι.range) : ∃ ω', IsArtinMapAt₂ k U χ' ω' ∧ ι.comp ω' = ω := by
  let ω' : IdeleGroup₄ k →* B := (MonoidHom.ofInjective hι).symm.toMonoidHom.comp (ω.codRestrict _ hr)
  have e' : ∀ a, ι (ω' a) = ω a := fun a => MonoidHom.apply_ofInjective_symm hι _
  refine ⟨ω', ⟨⟨Subgroup.isOpen_mono (fun x hx => hι ?_) h.1.1, fun u => hι ?_⟩,
    fun v P a b c φ d x => hι ?_⟩, MonoidHom.ext e'⟩
  · rw [e', map_one]; exact hx
  · rw [e', map_one, h.1.2]
  · rw [e', h.2 v P a b c φ d, ← e, map_zpow]; rfl

lemma loc_pow {x y : Pt} (h : x.IsLocalExtension y) {χ : Gal x.k →* A} (hu : Unr χ x.P) {φ : Gal x.k} {φ' : Gal y.k}
    (h1 : IsFrob x.k x.P φ) (h2 : IsFrob y.k x.P φ') {a : x.Kˣ} {b : y.Kˣ} (e : (a : x.K) = x.nm y b) :
    χ φ ^ od a = rs h.1 χ φ' ^ od b := by
  obtain ⟨f, f0, hf⟩ := exists_residueCard_eq_pow₃ h.1 x.P
  have h3 := (isDeg_iff h1).1 (isDeg_sub h.1 hf (frob_iff.1 h2))
  have h4 := hu ((φ ^ ((f : ℤ) * 1))⁻¹ * Subgroup.inclusion (Gal_anti h.1) φ') h3.1
  rw [map_mul, map_inv, inv_mul_eq_one, map_zpow, mul_one] at h4
  rw [WeilDeligneTheory.L.ord_localNorm h f0 hf e, zpow_mul, h4]; rfl
lemma mem_plOver_of_under_eq (h : k ≤ L) {v : Pl k} {w : Pl L} {P : Ideal Zb} (h1 : P.under (𝓞 k) = v.asIdeal)
    (h2 : P.under (𝓞 L) = w.asIdeal) : w ∈ placesOver₅ h v := by
  rw [mem_plOver, ← h1, ← h2]; rfl
lemma n_at {h : k ≤ L} {n} (hn : T.IsIdeleNorm h n) {v : Pl k} {w : Pl L} {P : Ideal Zb} (hP : P.IsMaximal)
    (h1 : P.under (𝓞 k) = v.asIdeal) (h2 : P.under (𝓞 L) = w.asIdeal) {a : (FinitePlaceCompletion v)ˣ} {b : (FinitePlaceCompletion w)ˣ}
    (e : (a : FinitePlaceCompletion v) = Pt.nm ⟨k, inferInstance, v, P, hP, h1⟩ ⟨L, inferInstance, w, P, hP, h2⟩ b.val) :
    n (atI w b) = atI v a := hn.2.2.1 v w (mem_plOver_of_under_eq h h1 h2) b a e
lemma exists_unit_eq_local_norm (h : k ≤ L) {v : Pl k} {w : Pl L} {P : Ideal Zb} (hP : P.IsMaximal)
    (h1 : P.under (𝓞 k) = v.asIdeal) (h2 : P.under (𝓞 L) = w.asIdeal) (b : (FinitePlaceCompletion w)ˣ) : ∃ a : (FinitePlaceCompletion v)ˣ,
    (a : FinitePlaceCompletion v) = Pt.nm ⟨k, inferInstance, v, P, hP, h1⟩ ⟨L, inferInstance, w, P, hP, h2⟩ b.val := by
  obtain ⟨m, hm⟩ := exists_localNorm_hom (x := ⟨k, inferInstance, v, P, hP, h1⟩) (y := ⟨L, inferInstance, w, P, hP, h2⟩) ⟨h, rfl⟩
  exact ⟨m b, hm b⟩
lemma isOpenKernelHeckeCharacter_comp_norm₂ (hO : T.OpenSub) {h : k ≤ L} {n} (hn : T.IsIdeleNorm h n) (hω : IsOpenKernelHeckeCharacter₃ ω) : IsOpenKernelHeckeCharacter₃ (ω.comp n) := by
  refine ⟨hω.1.preimage hn.1, fun u => ?_⟩
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have := identityComponent_le_ker_heckeCharacter hO hω (hn.2.1 u (Units.map (Algebra.norm k : L →* k) u) rfl)
  rwa [MonoidHom.mem_ker, map_mul, map_inv, hω.2, inv_one, mul_one] at this
lemma IsArtinMapAt₂.norm (hO : T.OpenSub) (H : IsArtinMapAt₂ k U χ ω) {h : k ≤ L} {n} (hn : T.IsIdeleNorm h n) :
    IsArtinMapAt₂ L U (rs h χ) (ω.comp n) := ⟨isOpenKernelHeckeCharacter_comp_norm₂ hO hn H.1, fun w P hP h2 hU φ' hφ' b => by
  obtain ⟨a, e⟩ := exists_unit_eq_local_norm h (v := placeUnderMaximalIdeal₃ k P) hP rfl h2 b
  obtain ⟨φ, hφ⟩ := exists_frob k P
  rw [MonoidHom.comp_apply, n_at hn hP rfl h2 e, H.2 _ P hP rfl hU ⟨φ, hφ.1⟩ hφ]
  exact loc_pow (x := ⟨k, inferInstance, placeUnderMaximalIdeal₃ k P, P, hP, rfl⟩) (y := ⟨L, inferInstance, w, P, hP, h2⟩)
    ⟨h, rfl⟩ (H.unr hU) hφ hφ' e⟩
lemma n_trans (hW : T.WeakApproximation₃) (hO : T.OpenSub) {h : k ≤ L} {h' : L ≤ M} {h'' : k ≤ M} {n n' n''} (hn : T.IsIdeleNorm h n)
    (hn' : T.IsIdeleNorm h' n') (hn'' : T.IsIdeleNorm h'' n'') (hω : IsOpenKernelHeckeCharacter₃ ω) : (ω.comp n).comp n' = ω.comp n'' :=
  heckeCharacter_ext_of_eq_away_from_level hW one_ne_zero (isOpenKernelHeckeCharacter_comp_norm₂ hO hn' (isOpenKernelHeckeCharacter_comp_norm₂ hO hn hω)) (isOpenKernelHeckeCharacter_comp_norm₂ hO hn'' hω) fun u _ c => by
    obtain ⟨P, hP, h3⟩ := WeilDeligneTheory.exists_over M u
    obtain ⟨b, e'⟩ := exists_unit_eq_local_norm h' (v := placeUnderMaximalIdeal₃ L P) hP rfl h3 c
    obtain ⟨a, e⟩ := exists_unit_eq_local_norm h (v := placeUnderMaximalIdeal₃ k P) (w := placeUnderMaximalIdeal₃ L P) hP rfl rfl b
    simp only [MonoidHom.comp_apply]
    rw [n_at hn' hP rfl h3 e', n_at hn hP rfl rfl e, n_at hn'' hP rfl h3 (a := a)]
    rw [e, e']
    exact WeilDeligneTheory.L.localNorm_trans₂ (x := ⟨k, inferInstance, placeUnderMaximalIdeal₃ k P, P, hP, rfl⟩) (y := ⟨L, inferInstance, placeUnderMaximalIdeal₃ L P, P, hP, rfl⟩)
      (z := ⟨M, inferInstance, u, P, hP, h3⟩) ⟨h, rfl⟩ ⟨h', rfl⟩ _
lemma ideleNormGroup_le_ker₂ (hO : T.OpenSub) {h : k ≤ L} {n} (hn : T.IsIdeleNorm h n) (hG : GalOver k L) (hω : IsOpenKernelHeckeCharacter₃ ω)
    (e : ω.comp n = 1) : IdeleNormGroup k L ≤ ω.ker := by
  refine sup_le ((Subgroup.closure_le _).2 fun a ha => ?_) (by rintro _ ⟨u, rfl⟩; exact hω.2 u)
  refine (sup_le ?_ (identityComponent_le_ker_heckeCharacter hO hω) : n.range ⊔ C0 k ≤ ω.ker) ((hn.2.2.2.2.2 hG a).1 ha)
  rintro _ ⟨b, rfl⟩
  exact DFunLike.congr_fun e b
lemma norm_mem_ideleNormGroup {h : k ≤ L} {n} (hn : T.IsIdeleNorm h n) (hG : GalOver k L) (b) : n b ∈ IdeleNormGroup k L :=
  Subgroup.mem_sup_left (Subgroup.subset_closure ((hn.2.2.2.2.2 hG _).2 (Subgroup.mem_sup_left ⟨b, rfl⟩)))
lemma IsArtinMapAt₂.kill (hW : T.WeakApproximation₃) (hO : T.OpenSub) (hI : T.ExistsIdeleNorm) (hN : N ≠ 0) (H : IsArtinMapAt₂ k (Out N) χ ω)
    (hG : GalOver k L) (e : ∀ g : Gal k, (g : G) ∈ Gal L → χ g = 1) : IdeleNormGroup k L ≤ ω.ker := by
  obtain ⟨n, hn⟩ := hI k L hG.1
  refine ideleNormGroup_le_ker₂ hO hn hG H.1 ((H.norm hO hn).uniq hW hN ⟨isOpenKernelHeckeCharacter_one₂, fun v P a b c φ d x => ?_⟩)
  rw [show rs hG.1 χ φ = 1 from e _ φ.2]; simp
end ClassFieldsTheory.R
end
end
section
open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField Filter WithZero
noncomputable section
namespace ClassFieldsTheory.R

structure Hyp : Prop where
  wa : T.WeakApproximation₃
  os : T.OpenSub
  ni : T.ExistsIdeleNorm
  ng : T.NormGroupProperties
  ln : T.LocalNormSubgroupOpen
  i1 : T.FirstInequality
  i2 : T.SecondInequality
variable {k L M : Fld} {A B : Type} [CommGroup A] [CommGroup B] {χ : Gal k →* A}
def Cut (χ : Gal k →* A) (L : Fld) : Prop := ∀ g, χ g = 1 ↔ (g : G) ∈ Gal L
def CharacterHasFiniteLevel (χ : Gal k →* A) : Prop := ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : Gal k, (g : G) ∈ Gal N → χ g = 1
lemma CharacterHasFiniteLevel.comp (h : CharacterHasFiniteLevel χ) (c : A →* B) : CharacterHasFiniteLevel (c.comp χ) :=
  h.imp fun _ h => ⟨h.1, fun g hg => by rw [MonoidHom.comp_apply, h.2 g hg, map_one]⟩
lemma CharacterHasFiniteLevel.rs (h : CharacterHasFiniteLevel χ) (e : k ≤ L) : CharacterHasFiniteLevel (rs e χ) := h.imp fun _ h => ⟨h.1, fun _ hg => h.2 _ hg⟩
lemma Cut.lv (h : Cut χ L) (hL : FiniteDimensional ℚ L) : CharacterHasFiniteLevel χ := ⟨L, hL, fun g => (h g).2⟩
lemma le_of_Gal (h : Gal L ≤ Gal k) : k ≤ L := fun x hx => mem_of_fixed fun g hg => mem_Gal.1 (h hg) x hx
lemma Cut.idx (h : Cut χ L) : (Gal L).relIndex (Gal k) = Nat.card χ.range := by
  rw [← Subgroup.index_ker, Subgroup.relIndex]; congr 1; ext g; exact (h g).symm
lemma Cut.ab (h : Cut χ L) (hL : FiniteDimensional ℚ L) (e : k ≤ L) : AbG k L := by
  refine ⟨e, hL, fun a ha b hb => ?_⟩
  have : ∀ a b : Gal k, χ (a * b * a⁻¹ * b⁻¹) = 1 := fun a b => by
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_cancel_comm, mul_inv_cancel]
  exact (h _).1 (this ⟨a, ha⟩ ⟨b, hb⟩)
lemma ab_gal (h : AbG k L) : GalOver k L := ⟨h.1, fun g hg x hx => by
  simpa using mul_mem (h.2.2 g hg x (Gal_anti h.1 hx)) hx⟩
lemma Cut.cyc (h : Cut χ L) [IsCyclic χ.range] : IsCyclicQuotient₂ (Gal k) (Gal L) := by
  obtain ⟨⟨_, σ, rfl⟩, hσ⟩ := IsCyclic.exists_generator (α := χ.range)
  refine ⟨σ, σ.2, fun g hg => ?_⟩
  obtain ⟨n, hn⟩ := hσ ⟨_, ⟨g, hg⟩, rfl⟩
  refine ⟨n, (h ((σ ^ n)⁻¹ * ⟨g, hg⟩)).1 ?_⟩
  rw [map_mul, map_inv, map_zpow, inv_mul_eq_one]
  exact congrArg Subtype.val hn
variable [NumberField k]
lemma CharacterHasFiniteLevel.cut (h : CharacterHasFiniteLevel χ) : ∃ L, AbG k L ∧ Cut χ L := by
  obtain ⟨N, hN, h⟩ := h
  obtain ⟨L, hL, e⟩ := fld_of_sub (N := k ⊔ N) (χ.ker.map (Gal k).subtype) inferInstance fun g hg =>
    ⟨⟨g, Gal_sup_le_left hg⟩, h _ (Gal_sup_le_right hg), rfl⟩
  have c : Cut χ L := fun g => by
    rw [e]; exact ⟨fun a => ⟨g, a, rfl⟩, fun ⟨g', a, b⟩ => Subtype.ext b ▸ a⟩
  exact ⟨L, c.ab hL (le_of_Gal (e ▸ Subgroup.map_subtype_le _)), c⟩
omit [NumberField k] in
lemma idx_ne (k L : Fld) [FiniteDimensional ℚ L] : (Gal L).relIndex (Gal k) ≠ 0 :=
  haveI := finiteIndex_gal_of_finiteDimensional L; Subgroup.FiniteIndex.index_ne_zero
lemma CharacterHasFiniteLevel.fin (h : CharacterHasFiniteLevel χ) : Finite χ.range := by
  obtain ⟨L, a, c⟩ := h.cut
  have := a.2.1
  exact Nat.finite_of_card_ne_zero (c.idx ▸ idx_ne k L)
lemma loc_le_Gal [FiniteDimensional ℚ M] (h : k ≤ M) {P : Ideal Zb} [P.IsMaximal] {φ : G} (hφ : IsFrob k P φ)
    (h1 : φ ∈ Gal M) (h2 : LocalInertiaGroup k P ≤ Gal M) : AutomorphyLiftingStatement.loc k P ≤ Gal M := fun g hg => by
  obtain ⟨j, i, hi, n, hn, rfl⟩ := CharactersWithLocalConditions.cyc M h hφ hg.2 hg.1
  exact mul_mem (mul_mem (pow_mem h1 _) (h2 hi)) hn
lemma D_eq {x y : Pt} (h : x.IsLocalExtension y) (e : x.D ≤ Gal y.k) : y.D = x.D := (ab_D h).trans (inf_eq_left.2 e)
lemma localIdele_mem_norms_of_split (hL : T.LocalNormSubgroupOpen) {v : Pl k} (h : ∀ P : Ideal Zb, P.IsMaximal → P.under (𝓞 k) = v.asIdeal →
    AutomorphyLiftingStatement.loc k P ≤ Gal M) (b) : atI v b ∈ NmI k M := by
  refine ⟨fun w P hP ho y hy e => ?_, fun w _ _ _ => by rw [(isLocalIdeleAtFinitePlace_localIdele v b).1]; simp⟩
  by_cases e' : w = v
  · subst e'
    rw [(isLocalIdeleAtFinitePlace_localIdele w b).2.1]
    exact ((hL _ y hy).2.2.1 (D_eq hy (e ▸ h P hP ho))).ge (Set.mem_univ b)
  · obtain ⟨m, hm⟩ := exists_localNorm_hom hy
    exact ⟨1, by rw [(isLocalIdeleAtFinitePlace_localIdele v b).2.2 w e', ← hm, map_one]; rfl⟩
instance cycC {χ : Gal k →* ℂˣ} [Finite χ.range] : IsCyclic χ.range := isCyclic_subgroup_units _
lemma sep {A : Type} [CommGroup A] [Finite A] {a : A} (h : a ≠ 1) : ∃ c : A →* ℂˣ, c a ≠ 1 :=
  CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity A ℂ h
lemma gen (H : Hyp) {N : ℕ} (hN : N ≠ 0) (h : CharacterHasFiniteLevel χ)
    (hφ : ∀ P : Ideal Zb, P.IsMaximal → Out N P → ∀ φ : Gal k, IsFrob k P φ → χ φ = 1) (g) : χ g = 1 := by
  by_contra hg
  have := h.fin
  obtain ⟨c, hc⟩ := sep (a := χ.rangeRestrict g) fun e => hg (congrArg Subtype.val e)
  have l : CharacterHasFiniteLevel (c.comp χ.rangeRestrict) := h.imp fun _ h => ⟨h.1, fun g hg => by
    rw [MonoidHom.comp_apply, show χ.rangeRestrict g = 1 from Subtype.ext (h.2 g hg), map_one]⟩
  obtain ⟨M, a, cM⟩ := l.cut
  have := l.fin
  have := a.2.1
  have hF : ∀ P : Ideal Zb, P.IsMaximal → Out N P → ∀ φ, IsFrob k P φ → φ ∈ Gal M := fun P hP o φ e =>
    (cM ⟨φ, e.1⟩).1 (by
      rw [MonoidHom.comp_apply, show χ.rangeRestrict ⟨φ, e.1⟩ = 1 from Subtype.ext (hφ P hP o _ e), map_one])
  have ht : IdeleNormGroup k M = ⊤ := eq_top_iff.2 fun x _ => top_of H.wa hN (H.ng k M a.2.1 (ab_gal a)).1
    (fun u => Subgroup.mem_sup_right ⟨u, rfl⟩) (fun v hv b => Subgroup.mem_sup_left (Subgroup.subset_closure
      (localIdele_mem_norms_of_split H.ln (fun P hP ho => by
        have o : Out N P := fun e => hv (ho ▸ (nat_mem_under k P N).2 e)
        obtain ⟨φ, e⟩ := exists_frob k P
        exact loc_le_Gal a.1 e (hF P hP o φ e) fun i hi =>
          (mul_mem_cancel_left (hF P hP o φ e)).1 (hF P hP o _ (frob_mul e hi))) b))) x
  have h1 := H.i1 k M a cM.cyc
  rw [ht, Subgroup.index_top] at h1
  have h2 : (Gal M).relIndex (Gal k) = 1 := by have := idx_ne k M; omega
  exact hc ((cM g).2 (Subgroup.relIndex_eq_one.1 h2 g.2))
variable {ω : IdeleGroup₄ k →* A} {N : ℕ}
lemma IsArtinMapAt₂.rng (H : Hyp) (hN : N ≠ 0) (l : CharacterHasFiniteLevel χ) (h : IsArtinMapAt₂ k (Out N) χ ω) : ω.range = χ.range := by
  refine le_antisymm (h.rng_le H.wa hN) ?_
  rintro _ ⟨g, rfl⟩
  refine (QuotientGroup.eq_one_iff _).1 (gen H hN (l.comp (QuotientGroup.mk' ω.range)) (fun P hP o φ e => ?_) g)
  obtain ⟨π, hπ⟩ := ex_pi (placeUnderMaximalIdeal₃ k P)
  refine (QuotientGroup.eq_one_iff _).2 ⟨atI _ π, ?_⟩
  rw [h.2 _ P hP rfl o φ e, hπ, zpow_one]
lemma ideleNormGroup_finiteIndex (H : Hyp) (a : AbG k L) : (IdeleNormGroup k L).FiniteIndex :=
  (H.os k _ (H.ng k L a.2.1 (ab_gal a)).1).2.2.1 le_sup_right
lemma IsArtinMapAt₂.ker (H : Hyp) (hN : N ≠ 0) (a : AbG k L) (c : Cut χ L) (h : IsArtinMapAt₂ k (Out N) χ ω) : ω.ker = IdeleNormGroup k L := by
  have := a.2.1
  have := nf L
  have le := h.kill H.wa H.os H.ni hN (ab_gal a) fun g => (c g).2
  have := ideleNormGroup_finiteIndex H a
  have h1 := H.i2 k L a.2.1 (ab_gal a)
  rw [c.idx, ← h.rng H hN (c.lv a.2.1), ← Subgroup.index_ker] at h1
  exact (le.eq_of_not_lt fun h => absurd (Subgroup.index_strictAnti h) (not_lt.2 h1)).symm
omit [NumberField k] in
lemma CharacterHasFiniteLevel.out (l : CharacterHasFiniteLevel χ) : ∃ N : ℕ, N ≠ 0 ∧ ∀ P, Out N P → Unr χ P := by
  obtain ⟨L, hL, h⟩ := l
  obtain ⟨n, n0, hn⟩ := ram_finite L
  exact ⟨n, n0, fun P o g hg => h g (hn P o hg)⟩
lemma isOpenKernelHeckeCharacter_mod_ideleNormGroup (H : Hyp) (a : AbG k L) : IsOpenKernelHeckeCharacter₃ (k := k) (A := IdeleGroup₄ k ⧸ IdeleNormGroup k L) (QuotientGroup.mk' (IdeleNormGroup k L)) :=
  ⟨by rw [QuotientGroup.ker_mk']; exact (H.ng k L a.2.1 (ab_gal a)).1,
    fun u => (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sup_right ⟨u, rfl⟩)⟩
end ClassFieldsTheory.R
end
end
section
open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField Filter WithZero
noncomputable section
namespace ClassFieldsTheory.R

section
variable {m : ℕ} [NeZero m] {k F : Fld} {P : Ideal Zb} {g : G}
def ze (m : ℕ) [NeZero m] : Qb := (HasEnoughRootsOfUnity.exists_primitiveRoot Qb m).choose
lemma isPrimitiveRoot_chosenRootOfUnity (m : ℕ) [NeZero m] : IsPrimitiveRoot (ze m) m :=
  (HasEnoughRootsOfUnity.exists_primitiveRoot Qb m).choose_spec
def ep (m : ℕ) [NeZero m] : G →* (ZMod m)ˣ := (isPrimitiveRoot_chosenRootOfUnity m).autToPow ℚ
lemma modCyclotomicChar_spec (g : G) {z : Qb} (hz : z ^ m = 1) : g z = z ^ (ep m g : ZMod m).val := by
  obtain ⟨i, -, rfl⟩ := (isPrimitiveRoot_chosenRootOfUnity m).eq_pow_of_pow_eq_one hz
  rw [map_pow, ← (isPrimitiveRoot_chosenRootOfUnity m).autToPow_spec ℚ g, ← pow_mul, ← pow_mul, mul_comm]; rfl
lemma modCyclotomicChar_eq_of_apply_eq_pow {n : ℕ} (h : g (ze m) = ze m ^ n) : (ep m g : ZMod m) = n := by
  rw [modCyclotomicChar_spec g (isPrimitiveRoot_chosenRootOfUnity m).pow_eq_one, prim_pow_eq (isPrimitiveRoot_chosenRootOfUnity m) (NeZero.ne m)] at h
  simpa using h
lemma modCyclotomicChar_eq_one_iff : ep m g = 1 ↔ g ∈ Gal (AutomorphyLiftingStatement.cyc m) := by
  rw [mem_Gal_cyc]
  refine ⟨fun h z hz => ?_, fun h => Units.ext (by simpa using modCyclotomicChar_eq_of_apply_eq_pow (n := 1) (by simpa using h _ (isPrimitiveRoot_chosenRootOfUnity m).pow_eq_one))⟩
  rw [modCyclotomicChar_spec g hz, h, Units.val_one, ← Nat.cast_one, ZMod.val_natCast, ← pow_eq_pow_mod _ hz, pow_one]
lemma modCyclotomicChar_frobenius [P.IsMaximal] (h : Out m P) (hg : IsFrob k P g) : (ep m g : ZMod m) = GaloisComparison.qq k P :=
  modCyclotomicChar_eq_of_apply_eq_pow (frob_root h (isPrimitiveRoot_chosenRootOfUnity m).pow_eq_one hg)
lemma modCyclotomicChar_eq_one_of_mem_inertia [P.IsMaximal] (h : Out m P) (hg : g ∈ Ine P) : ep m g = 1 :=
  modCyclotomicChar_eq_one_iff.2 (mem_Gal_cyc.2 fun _ hz => inertia_fixes_rootOfUnity₄ h hz hg)
lemma modCyclotomicChar_surjective (t : (ZMod m)ˣ) : ∃ g, ep m g = t := by
  have h := (isPrimitiveRoot_chosenRootOfUnity m).pow_of_coprime _ (ZMod.val_coe_unit_coprime t)
  have e : IsConjRoot ℚ (ze m ^ (t : ZMod m).val) (ze m) := by
    rw [IsConjRoot, ← Polynomial.cyclotomic_eq_minpoly_rat h (NeZero.pos m),
      ← Polynomial.cyclotomic_eq_minpoly_rat (isPrimitiveRoot_chosenRootOfUnity m) (NeZero.pos m)]
  obtain ⟨g, hg⟩ := e.exists_algEquiv
  exact ⟨g, Units.ext (by simpa using modCyclotomicChar_eq_of_apply_eq_pow hg)⟩
instance : FiniteDimensional ℚ (AutomorphyLiftingStatement.cyc m) := fd_cyc (NeZero.pos m)
lemma cyc_dvd {a b : ℕ} (h : a ∣ b) : Gal (AutomorphyLiftingStatement.cyc b) ≤ Gal (AutomorphyLiftingStatement.cyc a) := fun _ hg =>
  mem_Gal_cyc.2 fun z hz => mem_Gal_cyc.1 hg z (by obtain ⟨c, rfl⟩ := h; rw [pow_mul, hz, one_pow])
lemma minkowski_mem_of_forall_inertia_le {V : Subgroup G} [FiniteDimensional ℚ F] (h : Gal F ≤ V)
    (hI : ∀ P : Ideal Zb, P.IsMaximal → Ine P ≤ V) (g : G) : g ∈ V := by
  obtain ⟨M, hM, rfl⟩ := fld_of_sub V inferInstance h
  have := nf M
  have : Module.finrank ℚ M = 1 := by
    by_contra H
    obtain ⟨Q, hQ, h⟩ := NumberField.exists_not_isUnramifiedAt_int (𝒪 := 𝓞 M) H
    obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over M ⟨Q, inferInstance,
      Ring.ne_bot_of_isMaximal_of_not_isField hQ (RingOfIntegers.not_isField M)⟩
    obtain rfl : P.under (𝓞 M) = Q := e
    exact h (unram_int M P (hI P hP))
  rw [IntermediateField.finrank_eq_one_iff.1 this]; exact Gal_bot g
lemma exists_bound_cyclotomic_linearly_disjoint (F : Fld) [FiniteDimensional ℚ F] : ∃ B : ℕ, ∀ (p : ℕ) [NeZero p], p.Prime → B < p →
    ∀ (g : G) (t : (ZMod p)ˣ), ∃ g', g⁻¹ * g' ∈ Gal F ∧ ep p g' = t := by
  obtain ⟨B, B0, hB⟩ := ram_finite F
  refine ⟨B, fun p _ hp hl g t => ?_⟩
  obtain ⟨s, hs⟩ := modCyclotomicChar_surjective ((ep p g)⁻¹ * t)
  obtain ⟨h, h1, h2⟩ := minkowski_mem_of_forall_inertia_le (V := ((Gal F).map (ep p)).comap (ep p)) (F := F) (Subgroup.le_comap_map _ _)
    (fun P hP i hi => by
      by_cases o : Out p P
      · rw [Subgroup.mem_comap, modCyclotomicChar_eq_one_of_mem_inertia o hi]; exact one_mem _
      · refine ⟨i, hB P (fun e => hP.ne_top ?_) hi, rfl⟩
        have c : IsCoprime (p : Zb) B := Nat.Coprime.cast
          ((Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero B0) hl))
        obtain ⟨a, b, c⟩ := c
        exact (Ideal.eq_top_iff_one _).2 (c ▸ add_mem (P.mul_mem_left _ (not_not.1 o)) (P.mul_mem_left _ e))) s
  exact ⟨g * h, by simpa using h1, by rw [map_mul, h2, hs, mul_inv_cancel_left]⟩
lemma residueCard_eq_absNorm₄ [NumberField k] {v : Pl k} (h : P.under (𝓞 k) = v.asIdeal) : GaloisComparison.qq k P = Ideal.absNorm v.asIdeal := by
  rw [GaloisComparison.qq, h]; rfl
end

section
variable {K : Type} [Field K] [NumberField K] {A : Type} [CommGroup A]
lemma hasFiniteMulSupport_pow_order (c : Pl K → A) (a : IdeleGroup₄ K) : Function.HasFiniteMulSupport fun v => c v ^ od (evI v a) :=
  (eventually_cofinite.1 (FiniteAdeleRing.isUnit_iff.1 a.2.isUnit).2).subset fun v hv e => hv (by
    simp [show od (evI v a) = 0 from mem_completionUnits_iff_valued.2 e])
def pr (c : Pl K → A) : IdeleGroup₄ K →* A :=
  MonoidHom.mk' (fun a => ∏ᶠ v, c v ^ od (evI v a)) fun a b => by
    rw [← finprod_mul_distrib (hasFiniteMulSupport_pow_order c a) (hasFiniteMulSupport_pow_order c b)]
    exact finprod_congr fun v => by rw [map_mul, completion_ord_mul, zpow_add]
lemma orderPowProd_apply (c : Pl K → A) (a) : pr c a = ∏ᶠ v, c v ^ od (evI v a) := rfl
lemma orderPowProd_localIdele (c : Pl K → A) (v a) : pr c (atI v a) = c v ^ od a := by
  rw [orderPowProd_apply, finprod_eq_single _ v fun w hw => by
    rw [(isLocalIdeleAtFinitePlace_localIdele v a).ne hw, show od (1 : (FinitePlaceCompletion w)ˣ) = 0 from (CompletionUnits w).one_mem, zpow_zero], (isLocalIdeleAtFinitePlace_localIdele v a).self]
lemma unitIdeles_le_ker_orderPowProd (c : Pl K → A) : IdelesUnitOutside₂ ∅ ≤ (pr c).ker := fun a ha => finprod_eq_one_of_forall_eq_one fun v => by
  rw [show od (evI v a) = 0 from mem_completionUnits_iff_valued.2 (mem_idelesUnitOutside₂.1 ha v (Set.notMem_empty _)), zpow_zero]
lemma orderPowProd_principalIdele_eq_absNorm {m : ℕ} (c : Pl K → (ZMod m)ˣ) {x : 𝓞 K} {u : Kˣ} (e : (u : K) = x)
    (h : ∀ v, x ∈ v.asIdeal → (c v : ZMod m) = Ideal.absNorm v.asIdeal) :
    (pr c (principalIdele₄ K u) : ZMod m) = Ideal.absNorm (Ideal.span {x}) := by
  have x0 : x ≠ 0 := fun h => u.ne_zero (by rw [e, h]; rfl)
  have hI : Ideal.span {x} ≠ 0 := by simpa using x0
  let f : Ideal (𝓞 K) →* ZMod m := (Nat.castRingHom _).toMonoidHom.comp Ideal.absNorm.toMonoidHom
  change _ = f _
  rw [← Ideal.finprod_heightOneSpectrum_factorization hI, f.map_finprod (Ideal.hasFiniteMulSupport hI), orderPowProd_apply]
  refine ((Units.coeHom _).map_finprod (hasFiniteMulSupport_pow_order c _)).trans (finprod_congr fun v => ?_)
  have h1 : od (evI v (principalIdele₄ K u)) = ((Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {x})).factors : ℕ) := by
    rw [completion_ord_eq_iff, ideleComponent_principalIdele₂]
    refine (val_alg v u).trans ?_
    rw [e, show v.valuation K (x : K) = v.intValuation x from v.valuation_of_algebraMap x, v.intValuation_if_neg x0]
  rw [h1, zpow_natCast, HeightOneSpectrum.maxPowDividing, map_pow, map_pow]
  by_cases hv : x ∈ v.asIdeal
  · exact congrArg (· ^ _) (h v hv)
  · have : (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {x})).factors = 0 := by
      by_contra h0
      exact hv (Ideal.dvd_span_singleton.1 ((Associates.count_ne_zero_iff_dvd hI v.irreducible).1 h0))
    rw [this, pow_zero, pow_zero]
def RayIdeles (K : Type) [Field K] [NumberField K] (m : ℕ) : Subgroup (IdeleGroup₄ K) :=
  (⨅ v, ⨅ _ : (m : 𝓞 K) ∈ v.asIdeal, (PrincipalUnits₅ v (log (v.valuation K m))).comap (evI v)) ⊓
    ⨅ w, (Units.posSubgroup ℝ).comap ((Pi.evalMonoidHom _ w).comp ((MonoidHom.fst _ _).comp (MonoidHom.fst _ _)))
lemma mem_rayIdeles_iff {m : ℕ} {a : IdeleGroup₄ K} : a ∈ RayIdeles K m ↔ (∀ v : Pl K, (m : 𝓞 K) ∈ v.asIdeal →
    evI v a ∈ PrincipalUnits₅ v (log (v.valuation K m))) ∧ ∀ w, 0 < (a.1.1 w : ℝ) := by
  simp only [RayIdeles, Subgroup.mem_inf, Subgroup.mem_iInf]; rfl
lemma isOpen_rayIdeles {m : ℕ} (hm : m ≠ 0) : IsOpen (RayIdeles K m : Set (IdeleGroup₄ K)) := by
  have : (RayIdeles K m : Set (IdeleGroup₄ K)) = (⋂ v ∈ {v : Pl K | (m : 𝓞 K) ∈ v.asIdeal},
      evI v ⁻¹' PrincipalUnits₅ v (log (v.valuation K m))) ∩ ⋂ w, {a | 0 < (a.1.1 w : ℝ)} := by
    ext a; simp [mem_rayIdeles_iff]
  rw [this]
  exact ((fin_dvd hm).isOpen_biInter fun v _ => (isOpen_principalUnits₃ v _).preimage (continuous_ideleComponent₄ v)).inter
    (isOpen_iInter_of_finite fun w => isOpen_lt continuous_const (by fun_prop))
lemma localIdele_mem_rayIdeles {m : ℕ} {v : Pl K} (h : (m : 𝓞 K) ∉ v.asIdeal) (b) : atI v b ∈ RayIdeles K m :=
  mem_rayIdeles_iff.2 ⟨fun w hw => by rw [(isLocalIdeleAtFinitePlace_localIdele v b).ne (by rintro rfl; exact h hw)]; exact one_mem _,
    fun w => by rw [(isLocalIdeleAtFinitePlace_localIdele v b).1]; simp⟩
lemma exists_congr_of_principalIdele_mem_rayIdeles {m : ℕ} (hm : m ≠ 0) {u : Kˣ} (h : principalIdele₄ K u ∈ RayIdeles K m) : ∃ x y : 𝓞 K, (x : K) = u * y ∧
    (m : 𝓞 K) ∣ y - 1 ∧ (m : 𝓞 K) ∣ x - y := by
  have h1 : ∀ v : Pl K, (m : 𝓞 K) ∈ v.asIdeal → v.valuation K u = 1 ∧
      v.valuation K ((u : K) - 1) ≤ v.valuation K m := fun v hv => by
    obtain ⟨a, b⟩ := (mem_rayIdeles_iff.1 h).1 v hv
    rw [exp_log ((Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hm))] at b
    refine ⟨(val_alg v u).symm.trans a, ?_⟩
    rw [← val_alg, map_sub, map_one]; exact b
  let D : Ideal (𝓞 K) := Submodule.comap (LinearMap.toSpanSingleton (𝓞 K) K u) 1
  have hD : ∀ y, y ∈ D ↔ ∃ x : 𝓞 K, (x : K) = u * y := fun y => by
    simp only [D, Submodule.mem_comap, Submodule.mem_one, LinearMap.toSpanSingleton_apply, Algebra.smul_def,
      mul_comm]
  have hT : D ⊔ Ideal.span {(m : 𝓞 K)} = ⊤ := by
    by_contra hT
    obtain ⟨Q, hQ, le⟩ := Ideal.exists_le_maximal _ hT
    let v : Pl K := ⟨Q, inferInstance, Ring.ne_bot_of_isMaximal_of_not_isField hQ (RingOfIntegers.not_isField K)⟩
    obtain ⟨a, b, e⟩ := v.exists_primeCompl_mul_eq_of_integer (K := K) u
      (h1 v (le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))).1.le
    exact b.2 (le (Ideal.mem_sup_left ((hD b).2 ⟨a, e.symm⟩)))
  obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 hT)
  obtain ⟨x, hx⟩ := (hD y).1 hy
  have m0 : (m : K) ≠ 0 := Nat.cast_ne_zero.2 hm
  obtain ⟨t, ht⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K (((x : K) - y) / m) fun v => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 m0))]
    by_cases hv : (m : 𝓞 K) ∈ v.asIdeal
    · rw [hx, ← sub_one_mul, map_mul]
      exact (mul_le_of_le_one_right' (v.valuation_le_one y)).trans (h1 v hv).2
    · have : v.valuation K (m : K) = 1 := by
        have := (v.valuation_eq_one_iff_notMem (K := K) (r := (m : 𝓞 K))).2 hv
        simpa using this
      rw [this]
      exact (Valuation.map_sub_le _ (v.valuation_le_one x) (v.valuation_le_one y))
  refine ⟨x, y, hx, ?_, t, RingOfIntegers.ext ?_⟩
  · rw [← e, sub_add_cancel_left]; exact (Ideal.mem_span_singleton.1 hz).neg_right
  · change algebraMap (𝓞 K) K (x - y) = algebraMap (𝓞 K) K (m * t)
    rw [map_sub, map_mul, map_natCast, ht, mul_div_cancel₀ _ m0]
lemma extend {M : Type} [CommGroup M] {U R : Subgroup M} (h : ∀ a, a ∈ U ⊔ R) (f : M →* A)
    (hf : ∀ a ∈ U, a ∈ R → f a = 1) : ∃ g : M →* A, (∀ a ∈ U, g a = f a) ∧ ∀ a ∈ R, g a = 1 := by
  let p : U →* M ⧸ R := (QuotientGroup.mk' R).comp U.subtype
  have hp : Function.Surjective p := fun x => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨u, hu, r, hr, rfl⟩ := Subgroup.mem_sup.1 (h a)
    exact ⟨⟨u, hu⟩, QuotientGroup.eq.2 (by simpa using hr)⟩
  let q : { g : U →* A // p.ker ≤ g.ker } :=
    ⟨f.comp U.subtype, fun a ha => hf a a.2 ((QuotientGroup.eq_one_iff _).1 ha)⟩
  refine ⟨(p.liftOfSurjective hp q).comp (QuotientGroup.mk' R), fun a ha =>
    p.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hp) q ⟨a, ha⟩, fun a ha => ?_⟩
  rw [MonoidHom.comp_apply, show QuotientGroup.mk' R a = 1 from (QuotientGroup.eq_one_iff _).2 ha, map_one]
end
end ClassFieldsTheory.R
end
end
section
open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField Filter WithZero
noncomputable section
namespace ClassFieldsTheory.R

variable {m : ℕ} [NeZero m] {A : Type} [CommGroup A]
def ek (k : Fld) (m : ℕ) [NeZero m] : Gal k →* (ZMod m)ˣ := (ep m).comp (Gal k).subtype
lemma abs_int [NumberField (⊥ : Fld)] (a : ℤ) : Ideal.absNorm (Ideal.span {(a : 𝓞 (⊥ : Fld))}) = a.natAbs := by
  rw [Ideal.absNorm_span_singleton, show (a : 𝓞 (⊥ : Fld)) = algebraMap ℤ _ a from rfl, Algebra.norm_algebraMap, RingOfIntegers.rank, IntermediateField.finrank_bot,
    pow_one]
omit [NeZero m] in
lemma dvd_bot {a : ℤ} (h : (m : 𝓞 (⊥ : Fld)) ∣ a) : (m : ℤ) ∣ a := by
  obtain ⟨c, h⟩ := h
  obtain ⟨n, rfl⟩ := bot_int c
  exact ⟨n, by exact_mod_cast h⟩
lemma real_bot : Nonempty {w : InfinitePlace (⊥ : Fld) // w.IsReal} := by
  let f : (⊥ : Fld) →+* ℂ := (algebraMap ℚ ℂ).comp (IntermediateField.botEquiv ℚ Qb).toRingEquiv.toRingHom
  exact ⟨⟨.mk f, f, RingHom.ext fun x => by simp [f], rfl⟩⟩
lemma exists_artinMap_cyclotomicChar_rat (hW : T.WeakApproximation₃) [NumberField (⊥ : Fld)] (m : ℕ) [NeZero m] : ∃ ω, IsArtinMapAt₂ ⊥ (Out m) (ek ⊥ m) ω := by
  have m0 := NeZero.ne m
  let c : Pl (⊥ : Fld) → (ZMod m)ˣ := fun v => ek ⊥ m (exists_prime_over_and_frobenius v).choose_spec.2.2.2.choose
  have hc : ∀ v : Pl (⊥ : Fld), (m : 𝓞 (⊥ : Fld)) ∉ v.asIdeal → (c v : ZMod m) = Ideal.absNorm v.asIdeal := fun v hv => by
    obtain ⟨h1, h2, h3, h4⟩ := (exists_prime_over_and_frobenius v).choose_spec
    rw [← residueCard_eq_absNorm₄ h2]
    exact modCyclotomicChar_frobenius (h3 m hv) (exists_prime_over_and_frobenius v).choose_spec.2.2.2.choose_spec
  have hx : ∀ (x : ℤ) (u : (⊥ : Fld)ˣ), (u : (⊥ : Fld)) = x → (m : ℤ) ∣ x - 1 →
      (pr c (principalIdele₄ _ u) : ZMod m) = x.natAbs := fun x u e h => by
    rw [← abs_int]
    refine orderPowProd_principalIdele_eq_absNorm c (by simpa using e) fun v hv => hc v fun hm => v.isPrime.ne_top ?_
    obtain ⟨t, ht⟩ := h
    have : (1 : 𝓞 (⊥ : Fld)) = x - m * t := by exact_mod_cast (by linarith : (1 : ℤ) = x - m * t)
    exact (Ideal.eq_top_iff_one _).2 (this ▸ sub_mem hv (Ideal.mul_mem_right _ _ hm))
  obtain ⟨ω, h1, h2⟩ := extend (U := RayIdeles (⊥ : Fld) m) (R := (principalIdele₄ _).range) (top_of hW m0
    (Subgroup.isOpen_mono le_sup_left (isOpen_rayIdeles m0)) (fun u => Subgroup.mem_sup_right ⟨u, rfl⟩)
    fun v hv b => Subgroup.mem_sup_left (localIdele_mem_rayIdeles hv b)) (pr c) (by
      rintro _ hu ⟨u, rfl⟩
      rcases Nat.eq_or_lt_of_le (Nat.pos_of_ne_zero m0) with e | m1
      · subst e; exact Subsingleton.elim _ _
      obtain ⟨x, y, e, hy, hxy⟩ := exists_congr_of_principalIdele_mem_rayIdeles m0 hu
      obtain ⟨x, rfl⟩ := bot_int x
      obtain ⟨y, rfl⟩ := bot_int y
      have hy : (m : ℤ) ∣ y - 1 := dvd_bot (by simpa using hy)
      have hxy : (m : ℤ) ∣ x - y := dvd_bot (by simpa using hxy)
      have y0 : y ≠ 0 := by
        rintro rfl
        have := Int.le_of_dvd one_pos (by simpa using hy : (m : ℤ) ∣ 1)
        omega
      have e : (x : (⊥ : Fld)) = u * y := by simpa using e
      let y' : (⊥ : Fld)ˣ := Units.mk0 y (Int.cast_ne_zero.2 y0)
      have a1 := hx y y' rfl hy
      have a2 := hx x (u * y') e.symm (by simpa using hxy.add hy)
      obtain ⟨w⟩ := real_bot
      have hp : 0 < InfinitePlace.embedding_of_isReal w.2 (u : (⊥ : Fld)) := (mem_rayIdeles_iff.1 hu).2 w
      have e' := congrArg (InfinitePlace.embedding_of_isReal w.2) e
      rw [map_mul, map_intCast, map_intCast] at e'
      have hz : (x : ZMod m) = y := ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 hxy).symm
      have : (x.natAbs : ZMod m) = y.natAbs := by
        rw [Nat.cast_natAbs, Nat.cast_natAbs]
        rcases le_total 0 y with h | h
        · have : (0 : ℝ) ≤ x := e' ▸ mul_nonneg hp.le (by exact_mod_cast h)
          rw [abs_of_nonneg h, abs_of_nonneg (by exact_mod_cast this), hz]
        · have : (x : ℝ) ≤ 0 := e' ▸ mul_nonpos_of_nonneg_of_nonpos hp.le (by exact_mod_cast h)
          rw [abs_of_nonpos h, abs_of_nonpos (by exact_mod_cast this), Int.cast_neg, Int.cast_neg, hz]
      rw [this, ← a1, Units.val_inj, map_mul, map_mul] at a2
      exact mul_eq_right.1 a2)
  refine ⟨ω, ⟨Subgroup.isOpen_mono (H₁ := RayIdeles _ m ⊓ IdelesUnitOutside₂ ∅) (fun a ha => (h1 a ha.1).trans (unitIdeles_le_ker_orderPowProd c ha.2))
    ((isOpen_rayIdeles m0).inter (isOpen_idelesUnitOutside _)), fun u => h2 _ ⟨u, rfl⟩⟩, fun v P hP ho o φ hφ a => ?_⟩
  have hv : (m : 𝓞 (⊥ : Fld)) ∉ v.asIdeal := fun e => o ((nat_mem_under _ P m).1 (ho ▸ e))
  rw [h1 _ (localIdele_mem_rayIdeles hv a), orderPowProd_localIdele]
  congr 1
  exact Units.ext (((hc v hv).trans (congrArg _ (residueCard_eq_absNorm₄ ho).symm)).trans (modCyclotomicChar_frobenius o hφ).symm)
variable {k : Fld} [NumberField k]
lemma exists_artinMap_cyclotomicChar (hW : T.WeakApproximation₃) (hO : T.OpenSub) (hI : T.ExistsIdeleNorm) (k : Fld) [NumberField k] (m : ℕ) [NeZero m] :
    ∃ ω, IsArtinMapAt₂ k (Out m) (ek k m) ω := by
  have := nf ⊥
  obtain ⟨ω, h⟩ := exists_artinMap_cyclotomicChar_rat hW m
  obtain ⟨n, hn⟩ := hI ⊥ k bot_le
  exact ⟨_, h.norm hO hn⟩
theorem cycRec (hW : T.WeakApproximation₃) (hO : T.OpenSub) (hI : T.ExistsIdeleNorm) : T.CycRec := fun k _ m hm => by
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨ω, h⟩ := exists_artinMap_cyclotomicChar hW hO hI k m
  refine ⟨ω, h.1, fun v hv a q hq => ?_⟩
  obtain ⟨P, h1, h2, h3, φ, h4⟩ := exists_prime_over_and_frobenius v
  rw [h.2 v P h1 h2 (h3 m hv) φ h4]
  congr 1
  exact Units.ext ((modCyclotomicChar_frobenius (h3 m hv) h4).trans ((congrArg _ (residueCard_eq_absNorm₄ h2)).trans hq.symm))
lemma fac {Γ B : Type} [Group Γ] [Group B] (f : Γ →* B) (χ : Γ →* A) (h : ∀ g, f g = 1 → χ g = 1) :
    ∃ c : f.range →* A, c.comp f.rangeRestrict = χ :=
  ⟨f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective ⟨χ, fun g hg => h g (congrArg Subtype.val hg)⟩,
    f.rangeRestrict.liftOfRightInverse_comp _ _ _⟩
lemma exists_artinMap_of_factors_cyclotomic (H : Hyp) (χ : Gal k →* A) (h : ∀ g : Gal k, (g : G) ∈ Gal (AutomorphyLiftingStatement.cyc m) → χ g = 1) :
    ∃ ω, IsArtinMapAt₂ k (Out m) χ ω := by
  obtain ⟨ω, hω⟩ := exists_artinMap_cyclotomicChar H.wa H.os H.ni k m
  obtain ⟨c, rfl⟩ := fac (ek k m) χ fun g hg => h g (modCyclotomicChar_eq_one_iff.1 hg)
  obtain ⟨ω', h', -⟩ := hω.pull (ι := (ek k m).range.subtype) Subtype.val_injective (χ' := (ek k m).rangeRestrict) rfl
    fun a => by simpa using hω.rng_le H.wa (NeZero.ne m) ⟨a, rfl⟩
  exact ⟨_, h'.comp c⟩
end ClassFieldsTheory.R
end
end
section
open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField Filter WithZero
noncomputable section
namespace ClassFieldsTheory.R

lemma geom_other {l y : ℕ} (hl : l.Prime) (hy : 2 ≤ y) :
    ∃ p, p.Prime ∧ p ≠ l ∧ p ∣ ∑ i ∈ Finset.range l, (y ^ l) ^ i := by
  have := Fact.mk hl
  by_contra H
  have x2 : 1 < y ^ l := Nat.one_lt_pow hl.ne_zero hy
  have hT : l < ∑ i ∈ Finset.range l, (y ^ l) ^ i := by
    conv_lhs => rw [← Finset.card_range l, Finset.card_eq_sum_ones]
    exact Finset.sum_lt_sum (fun i _ => Nat.one_le_pow _ _ (by omega)) ⟨1, Finset.mem_range.2 hl.one_lt, by simpa⟩
  have e := Nat.eq_prime_pow_of_unique_prime_dvd (p := l) (by omega : ∑ i ∈ Finset.range l, (y ^ l) ^ i ≠ 0)
    fun {p} a b => by_contra fun c => H ⟨p, a, c, b⟩
  have h2 : l ^ 2 ∣ ∑ i ∈ Finset.range l, (y ^ l) ^ i := by
    rw [e] at hT ⊢
    exact pow_dvd_pow _ ((Nat.pow_lt_pow_iff_right hl.one_lt).1 (by rwa [pow_one]))
  have h1 : (y : ZMod l) = 1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).2 ((dvd_pow_self l two_ne_zero).trans h2)
    push_cast at h
    have := geom_sum_mul ((y : ZMod l) ^ l) l
    rwa [h, zero_mul, eq_comm, sub_eq_zero, ZMod.pow_card, ZMod.pow_card] at this
  have h3 := dvd_sub_pow_of_dvd_sub (R := ℤ) (p := l) (a := y) (b := 1)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by push_cast; rw [h1, sub_self])) 1
  have h4 : (y : ZMod (l ^ 2)) ^ l = 1 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd ((y : ℤ) ^ l - 1) (l ^ 2)).2 (by simpa using h3)
    push_cast at this
    exact sub_eq_zero.1 this
  have h := (ZMod.natCast_eq_zero_iff _ _).2 h2
  push_cast at h
  simp only [h4, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
  have := Nat.le_of_dvd hl.pos ((ZMod.natCast_eq_zero_iff _ _).1 h)
  nlinarith [hl.one_lt]
lemma big_ord {l q : ℕ} (hl : l.Prime) (hq : 2 ≤ q) (s B : ℕ) :
    ∃ p, p.Prime ∧ B < p ∧ l ^ s ∣ orderOf (q : ZMod p) := by
  have := Fact.mk hl
  obtain ⟨p, hp, ne, h⟩ := geom_other (y := q ^ l ^ (s + B)) hl (Nat.one_lt_pow (pow_ne_zero _ hl.ne_zero) hq)
  have := Fact.mk hp
  have h := (ZMod.natCast_eq_zero_iff _ _).2 h
  push_cast at h
  rw [← pow_mul, ← pow_succ] at h
  have h1 := geom_sum_mul ((q : ZMod p) ^ l ^ (s + B + 1)) l
  rw [h, zero_mul, eq_comm, sub_eq_zero, ← pow_mul, ← pow_succ] at h1
  have h2 := orderOf_eq_prime_pow (fun e => by
    simp only [e, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
    exact ne ((Nat.prime_dvd_prime_iff_eq hp hl).1 ((ZMod.natCast_eq_zero_iff _ _).1 h))) h1
  refine ⟨p, hp, ?_, h2 ▸ pow_dvd_pow _ (by omega)⟩
  have h3 := orderOf_le_card (x := (q : ZMod p))
  rw [h2, Nat.card_zmod] at h3
  have := Nat.lt_pow_self (n := s + B + 1 + 1) hl.one_lt
  omega

variable {k L : Fld} [NumberField k] {P : Ideal Zb} [hP : P.IsMaximal] {A : Type} [CommGroup A]
lemma out_big {p : ℕ} (hp : p.Prime) (h : GaloisComparison.qq k P < p) : Out p P := fun e => by
  have q : (GaloisComparison.qq k P : Zb) ∈ P := q_mem (ptP k inferInstance P hP)
  obtain ⟨a, b, c⟩ : IsCoprime (p : Zb) (GaloisComparison.qq k P) := Nat.Coprime.cast
    ((Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt (zero_lt_one.trans (one_lt_residueCard₁₃ k P)) h))
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (c ▸ add_mem (P.mul_mem_left _ e) (P.mul_mem_left _ q)))
lemma out_mul {a b : ℕ} (ha : Out a P) (hb : Out b P) : Out (a * b) P := fun e =>
  (hP.isPrime.mem_or_mem (by exact_mod_cast e)).elim ha hb
lemma exists_V {φ : G} (hφ : IsFrob k P φ) (d : ℕ) (d0 : d ≠ 0) : ∀ (F : Fld) [FiniteDimensional ℚ F] (g : G),
    ∃ m, m ≠ 0 ∧ Out m P ∧ ∃ g', g⁻¹ * g' ∈ Gal F ∧ ∃ V : Subgroup G, Gal (AutomorphyLiftingStatement.cyc m) ≤ V ∧ g' ∈ V ∧
      ∀ b : ℤ, φ ^ b ∈ V → (d : ℤ) ∣ b := by
  induction d using Nat.recOnPosPrimePosCoprime with
  | zero => exact absurd rfl d0
  | one => exact fun F _ g => ⟨1, one_ne_zero, fun e => hP.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using e)),
      g, by simp, ⊤, le_top, trivial, by simp⟩
  | prime_pow l s hl _ =>
    intro F _ g
    obtain ⟨B, hB⟩ := exists_bound_cyclotomic_linearly_disjoint F
    obtain ⟨p, hp, h1, h2⟩ := big_ord hl (one_lt_residueCard₁₃ k P) s (B + GaloisComparison.qq k P)
    have : NeZero p := ⟨hp.ne_zero⟩
    obtain ⟨g', a, b⟩ := hB p hp (by omega) g 1
    have o := out_big (k := k) (P := P) hp (by omega)
    refine ⟨p, hp.ne_zero, o, g', a, _, le_rfl, modCyclotomicChar_eq_one_iff.1 b, fun b hb => ?_⟩
    rw [← modCyclotomicChar_eq_one_iff, map_zpow, ← orderOf_dvd_iff_zpow_eq_one, ← orderOf_units, modCyclotomicChar_frobenius o hφ] at hb
    exact (Int.natCast_dvd_natCast.2 h2).trans hb
  | coprime a b ha hb c h1 h2 =>
    intro F _ g
    obtain ⟨m, m0, o, g1, e, V, x, y, z⟩ := h1 (by omega) F g
    have : NeZero m := ⟨m0⟩
    obtain ⟨m', m0', o', g2, e', V', x', y', z'⟩ := h2 (by omega) (F ⊔ AutomorphyLiftingStatement.cyc m) g1
    refine ⟨m * m', mul_ne_zero m0 m0', out_mul o o', g2, by simpa using mul_mem e (Gal_sup_le_left e'), V ⊓ V',
      le_inf ((cyc_dvd (dvd_mul_right _ _)).trans x) ((cyc_dvd (dvd_mul_left _ _)).trans x'),
      ⟨by simpa using mul_mem y (x (Gal_sup_le_right e')), y'⟩, fun n hn => ?_⟩
    push_cast
    exact (Nat.Coprime.cast c).mul_dvd (z n hn.1) (z' n hn.2)
lemma artin {χ : Gal k →* A} (l : CharacterHasFiniteLevel χ) (hu : Unr χ P) {E₀ : Fld} [FiniteDimensional ℚ E₀] (h0 : k ≤ E₀)
    (g : Gal k) (hg : (g : G) ∈ Gal E₀) : ∃ m, m ≠ 0 ∧ Out m P ∧ ∃ E : Fld, FiniteDimensional ℚ E ∧ k ≤ E ∧
      (∀ x : Gal k, (x : G) ∈ Gal E → (x : G) ∈ Gal (AutomorphyLiftingStatement.cyc m) → χ x = 1) ∧ AutomorphyLiftingStatement.loc k P ≤ Gal E ∧
      ∃ g' : Gal k, (g' : G) ∈ Gal E ∧ (g' : G) ∈ Gal E₀ ∧ χ g' = χ g := by
  have := l.fin
  obtain ⟨L, hL, c⟩ := l
  obtain ⟨φ, hφ⟩ := exists_frob k P
  have n0 : Nat.card χ.range ≠ 0 := Nat.card_pos.ne'
  have hn : ∀ (x) (a : ℤ), (Nat.card χ.range : ℤ) ∣ a → χ x ^ a = 1 := by
    rintro x _ ⟨a, rfl⟩
    have : χ x ^ Nat.card χ.range = 1 := congrArg Subtype.val (pow_card_eq_one' (x := χ.rangeRestrict x))
    rw [zpow_mul, zpow_natCast, this, one_zpow]
  obtain ⟨B, hB⟩ := exists_bound_cyclotomic_linearly_disjoint (E₀ ⊔ L)
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_gt_modEq_one (B + GaloisComparison.qq k P) n0
  have := Fact.mk hp
  have o := out_big (k := k) (P := P) hp (by omega)
  obtain ⟨t, ht⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  obtain ⟨g1, a1, b1⟩ := hB p hp (by omega) g t
  obtain ⟨m, m0, o', g2, a2, V, xV, y, z⟩ := exists_V hφ (Nat.card χ.range * Nat.card (ZMod p)ˣ)
    (mul_ne_zero n0 Nat.card_pos.ne') (E₀ ⊔ L ⊔ AutomorphyLiftingStatement.cyc p) g1
  have a3 : (g : G)⁻¹ * g2 ∈ Gal (E₀ ⊔ L) := by simpa using mul_mem a1 (Gal_sup_le_left a2)
  have a4 : g2 ∈ Gal E₀ := by simpa using mul_mem hg (Gal_sup_le_left a3)
  have b2 : ep p g2 = t := by
    have := modCyclotomicChar_eq_one_iff.2 (Gal_sup_le_right a2)
    rwa [map_mul, map_inv, inv_mul_eq_one, b1, eq_comm] at this
  let g' : Gal k := ⟨g2, Gal_anti h0 a4⟩
  let φ' : Gal k := ⟨φ, hφ.1⟩
  have : NeZero (m * p) := ⟨mul_ne_zero m0 hp.ne_zero⟩
  let Ψ := χ.prod (ek k (m * p))
  obtain ⟨E, hE, e⟩ := fld_of_sub (N := k ⊔ L ⊔ AutomorphyLiftingStatement.cyc (m * p))
    (((Subgroup.closure {Ψ g', Ψ φ'}).comap Ψ).map (Gal k).subtype) inferInstance fun x hx =>
    ⟨⟨x, Gal_sup_le_left (Gal_sup_le_left hx)⟩, by
      rw [SetLike.mem_coe, Subgroup.mem_comap, show Ψ ⟨x, _⟩ = 1 from
        Prod.ext (c _ (Gal_sup_le_right (Gal_sup_le_left hx))) ((modCyclotomicChar_eq_one_iff (g := x)).2 (Gal_sup_le_right hx))]
      exact one_mem _, rfl⟩
  have kE : k ≤ E := le_of_Gal (e ▸ Subgroup.map_subtype_le _)
  have hE' : ∀ x : Gal k, (x : G) ∈ Gal E ↔ Ψ x ∈ Subgroup.closure {Ψ g', Ψ φ'} := fun x => by
    rw [e]; exact ⟨fun ⟨_, a, b⟩ => Subtype.ext b ▸ a, fun a => ⟨x, a, rfl⟩⟩
  refine ⟨m * p, NeZero.ne _, out_mul o' o, E, hE, kE, fun x h3 h4 => ?_,
    loc_le_Gal kE hφ ((hE' φ').2 (Subgroup.subset_closure (by simp))) fun i hi => (hE' ⟨i, hi.2⟩).2 ?_,
    g', (hE' g').2 (Subgroup.subset_closure (by simp)), a4, ?_⟩
  · obtain ⟨a, b, h⟩ := Subgroup.mem_closure_pair.1 ((hE' x).1 h3)
    rw [← map_zpow, ← map_zpow, ← map_mul] at h
    have h5 : g2 ^ a * φ ^ b ∈ Gal (AutomorphyLiftingStatement.cyc (m * p)) := modCyclotomicChar_eq_one_iff.1 ((congrArg Prod.snd h).trans (modCyclotomicChar_eq_one_iff.2 h4))
    have h6 := z b ((mul_mem_cancel_left (zpow_mem y a)).1 (xV (cyc_dvd (dvd_mul_right _ _) h5)))
    push_cast at h6
    have h7 := modCyclotomicChar_eq_one_iff.2 (cyc_dvd (dvd_mul_left p m) h5)
    rw [map_mul, map_zpow, map_zpow, b2, orderOf_dvd_iff_zpow_eq_one.1
      ((Int.natCast_dvd_natCast.2 (orderOf_dvd_natCard _)).trans (dvd_of_mul_left_dvd h6)), mul_one,
      ← orderOf_dvd_iff_zpow_eq_one, ht, Nat.card_eq_fintype_card, ZMod.card_units] at h7
    rw [← show χ (g' ^ a * φ' ^ b) = χ x from congrArg Prod.fst h, map_mul, map_zpow, map_zpow,
      hn _ b (dvd_of_mul_right_dvd h6), hn _ a ((Int.natCast_dvd_natCast.2
        ((Nat.modEq_iff_dvd' hp.one_le).1 h2.symm)).trans h7), mul_one]
  · rw [show Ψ ⟨i, hi.2⟩ = 1 from Prod.ext (hu _ hi.1) (modCyclotomicChar_eq_one_of_mem_inertia (g := i) (out_mul o' o) hi.1)]
    exact one_mem _
  · have := c (g⁻¹ * g') (Gal_sup_le_right a3)
    rwa [map_mul, map_inv, inv_mul_eq_one, eq_comm] at this
end ClassFieldsTheory.R
end
end
section
open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField Filter WithZero
noncomputable section
namespace ClassFieldsTheory.R

variable {k L E E' : Fld} [NumberField k] [NumberField E] [NumberField E'] {A B : Type} [CommGroup A] [CommGroup B]
  {χ : Gal k →* A} {p : IdeleGroup₄ k →* B} {m m' : ℕ} {θ θ' : A →* B}
def Th (h : k ≤ E) (m : ℕ) (χ : Gal k →* A) (p : IdeleGroup₄ k →* B) (θ : A →* B) : Prop :=
  ∃ ω n, IsArtinMapAt₂ E (Out m) (rs h χ) ω ∧ T.IsIdeleNorm h n ∧ p.comp n = θ.comp ω
lemma ex_th (H : Hyp) (a : AbG k L) (c : Cut χ L) (hp : IsOpenKernelHeckeCharacter₃ p) (hk : IdeleNormGroup k L ≤ p.ker) (h : k ≤ E) (m0 : m ≠ 0)
    (h1 : ∀ x : Gal k, (x : G) ∈ Gal E → (x : G) ∈ Gal (AutomorphyLiftingStatement.cyc m) → χ x = 1)
    (h2 : Function.Surjective (rs h χ)) : ∃ θ, Th h m χ p θ := by
  have : NeZero m := ⟨m0⟩
  have := a.2.1
  have := nf L
  have := nf (E ⊔ L)
  obtain ⟨ω, hω⟩ := exists_artinMap_of_factors_cyclotomic (m := m) H (rs h χ) fun g hg => h1 _ g.2 hg
  have c' : Cut (rs h χ) (E ⊔ L) := fun g => (c _).trans (by rw [mem_Gal_sup]; exact ⟨fun e => ⟨g.2, e⟩, And.right⟩)
  have a' := c'.ab inferInstance le_sup_left
  have hs : Function.Surjective ω := by
    rw [← MonoidHom.range_eq_top, hω.rng H m0 (c'.lv inferInstance), MonoidHom.range_eq_top]; exact h2
  obtain ⟨n, hn⟩ := H.ni k E h
  obtain ⟨n1, hn1⟩ := H.ni E (E ⊔ L) le_sup_left
  obtain ⟨n2, hn2⟩ := H.ni k (E ⊔ L) (h.trans le_sup_left)
  obtain ⟨n3, hn3⟩ := H.ni k L a.1
  obtain ⟨n4, hn4⟩ := H.ni L (E ⊔ L) le_sup_right
  have le : ω.ker ≤ (p.comp n).ker := by
    rw [hω.ker H m0 a' c']
    refine ideleNormGroup_le_ker₂ H.os hn1 (ab_gal a') (isOpenKernelHeckeCharacter_comp_norm₂ H.os hn hp) ?_
    rw [n_trans H.wa H.os hn hn1 hn2 hp, ← n_trans H.wa H.os hn3 hn4 hn2 hp]
    exact MonoidHom.ext fun b => hk (norm_mem_ideleNormGroup hn3 (ab_gal a) _)
  exact ⟨ω.liftOfSurjective hs ⟨_, le⟩, ω, n, hω, hn, (ω.liftOfRightInverse_comp _ _ ⟨_, le⟩).symm⟩
lemma Th.eq (H : Hyp) (l : CharacterHasFiniteLevel χ) (hp : IsOpenKernelHeckeCharacter₃ p) {h : k ≤ E} {h' : k ≤ E'} (m0 : m ≠ 0) (m0' : m' ≠ 0)
    (t : Th h m χ p θ) (t' : Th h' m' χ p θ')
    (hs : Function.Surjective (rs (h.trans le_sup_left : k ≤ E ⊔ E') χ)) : θ = θ' := by
  have := nf (E ⊔ E')
  obtain ⟨ω, n, hω, hn, e⟩ := t
  obtain ⟨ω', n', hω', hn', e'⟩ := t'
  obtain ⟨n1, hn1⟩ := H.ni E (E ⊔ E') le_sup_left
  obtain ⟨n2, hn2⟩ := H.ni E' (E ⊔ E') le_sup_right
  obtain ⟨n3, hn3⟩ := H.ni k (E ⊔ E') (h.trans le_sup_left)
  have M0 := mul_ne_zero m0 m0'
  have a1 : IsArtinMapAt₂ (E ⊔ E') (Out (m * m')) (rs (h.trans le_sup_left) χ) _ := (hω.norm H.os hn1).mono out_l
  have a2 : IsArtinMapAt₂ (E ⊔ E') (Out (m * m')) (rs (h.trans le_sup_left) χ) _ := (hω'.norm H.os hn2).mono out_r
  have e1 := a1.uniq H.wa M0 a2
  refine MonoidHom.ext fun x => ?_
  obtain ⟨b, rfl⟩ : x ∈ (ω.comp n1).range := by rw [a1.rng H M0 (l.rs _)]; exact hs x
  have e2 := n_trans H.wa H.os hn hn1 hn3 hp
  rw [← n_trans H.wa H.os hn' hn2 hn3 hp, e, e', MonoidHom.comp_assoc, MonoidHom.comp_assoc, ← e1] at e2
  exact DFunLike.congr_fun e2 b
lemma Th.loc (H : Hyp) {h : k ≤ E} (t : Th h m χ p θ) {v : Pl k} {P : Ideal Zb} [hP : P.IsMaximal]
    (ho : P.under (𝓞 k) = v.asIdeal) (o : Out m P) (hu : Unr χ P) (hl : AutomorphyLiftingStatement.loc k P ≤ Gal E) {φ : Gal k}
    (hφ : IsFrob k P φ) (a) : p (atI v a) = θ (χ φ) ^ od a := by
  obtain ⟨ω, n, hω, hn, e⟩ := t
  have le : Pt.IsLocalExtension ⟨k, inferInstance, v, P, hP, ho⟩ ⟨E, inferInstance, placeUnderMaximalIdeal₃ E P, P, hP, rfl⟩ := ⟨h, rfl⟩
  obtain ⟨b, hb⟩ := ((H.ln _ _ le).2.2.1 (D_eq le hl)).ge (Set.mem_univ a)
  obtain ⟨φ', hφ'⟩ := exists_frob E P
  rw [← n_at hn hP ho rfl hb, ← map_zpow, loc_pow le hu hφ (φ' := ⟨φ', hφ'.1⟩) hφ' hb,
    ← hω.2 _ P hP rfl o ⟨φ', hφ'.1⟩ hφ']
  exact DFunLike.congr_fun e _
omit [NumberField k] [NumberField E] in
lemma restrict_surjective_of_generator₂ (h : k ≤ E) {σ : A} (hσ : ∀ x, x ∈ Subgroup.zpowers σ) {g : Gal k} (hg : (g : G) ∈ Gal E)
    (e : χ g = σ) : Function.Surjective (rs h χ) := fun x =>
  (Subgroup.zpowers_le.2 (MonoidHom.mem_range.2 ⟨⟨g, hg⟩, e⟩) : _ ≤ (rs h χ).range) (hσ x)
lemma exists_artinMap_of_cyclic_surjective (H : Hyp) [IsCyclic A] (l : CharacterHasFiniteLevel χ) (hs : Function.Surjective χ) : ∃ ω, IsArtinMapAt₂ k (Unr χ) χ ω := by
  obtain ⟨L, a, c⟩ := l.cut
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := A)
  obtain ⟨g, rfl⟩ := hs σ
  have hp := isOpenKernelHeckeCharacter_mod_ideleNormGroup H a
  have hk := (QuotientGroup.ker_mk' (IdeleNormGroup k L)).ge
  obtain ⟨N, N0, hN⟩ := l.out
  obtain ⟨q, q1, hq⟩ := Nat.exists_infinite_primes (N + 1)
  obtain ⟨P₀, hP₀, h0⟩ := AutomorphyLiftingStatement.exists_over hq
  have u0 : Unr χ P₀ := hN _ fun e => by
    obtain ⟨a, b, c⟩ : IsCoprime (q : Zb) N := Nat.Coprime.cast
      ((Nat.Prime.coprime_iff_not_dvd hq).2 (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero N0) q1))
    exact hP₀.ne_top ((Ideal.eq_top_iff_one _).2 (c ▸ add_mem (P₀.mul_mem_left _ h0) (P₀.mul_mem_left _ e)))
  obtain ⟨m₀, m0, -, E₀, fd, h₀, a1, -, g₀, a2, -, a3⟩ := artin l u0 le_rfl g g.2
  have := nf E₀
  obtain ⟨θ, t₀⟩ := ex_th H a c hp hk h₀ m0 a1 (restrict_surjective_of_generator₂ h₀ hσ a2 a3)
  have A1 : IsArtinMapAt₂ k (Unr χ) (θ.comp χ) (QuotientGroup.mk' (IdeleNormGroup k L)) := ⟨hp, fun v P hP ho hu φ hφ x => by
    obtain ⟨m, m1, o, E, fd, h, b1, b2, g', b3, b4, b5⟩ := artin l hu h₀ g₀ a2
    have := nf E
    obtain ⟨θ', t⟩ := ex_th H a c hp hk h m1 b1 (restrict_surjective_of_generator₂ h hσ b3 (b5.trans a3))
    rw [t₀.eq H l hp m0 m1 t (restrict_surjective_of_generator₂ _ hσ (mem_Gal_sup.2 ⟨b4, b3⟩) (b5.trans a3))]
    exact t.loc H ho o hu b2 hφ x⟩
  have r := (A1.mono fun P _ => hN P).rng_le H.wa N0
  have s : Function.Surjective θ := fun y => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨z, hz⟩ := r ⟨x, rfl⟩
    exact ⟨_, hz⟩
  have := l.fin
  have : Finite A := Finite.of_surjective (fun x : χ.range => (x : A)) fun x => ⟨⟨x, hs x⟩, rfl⟩
  have h1 := H.i1 k L a c.cyc
  rw [c.idx, MonoidHom.range_eq_top.2 hs, Subgroup.card_top] at h1
  obtain ⟨ω, h, -⟩ := A1.pull (s.bijective_of_nat_card_le h1).1 rfl fun x => s _
  exact ⟨ω, h⟩
lemma exists_artinMap_complexCharacter (H : Hyp) {χ : Gal k →* ℂˣ} (l : CharacterHasFiniteLevel χ) : ∃ ω, IsArtinMapAt₂ k (Unr χ) χ ω := by
  have := l.fin
  obtain ⟨ω, h⟩ := exists_artinMap_of_cyclic_surjective H (χ := χ.rangeRestrict) (l.imp fun _ h => ⟨h.1, fun g hg => Subtype.ext (h.2 g hg)⟩)
    χ.rangeRestrict_surjective
  exact ⟨_, (h.comp χ.range.subtype).mono fun P _ u g hg => Subtype.ext (u g hg)⟩
lemma exists_artinMap_of_finite (H : Hyp) [Finite A] (l : CharacterHasFiniteLevel χ) : ∃ ω, IsArtinMapAt₂ k (Unr χ) χ ω := by
  choose ω h using fun c : A →* ℂˣ => exists_artinMap_complexCharacter H (l.comp c)
  have : Finite (A →* ℂˣ) := Finite.of_equiv _
    (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity A ℂ).some.symm.toEquiv
  let ι : A →* ((A →* ℂˣ) → ℂˣ) := MonoidHom.pi fun c => c
  have hι : Function.Injective ι := (injective_iff_map_eq_one _).2 fun a e => by_contra fun n => by
    obtain ⟨c, hc⟩ := sep n
    exact hc (congrFun e c)
  have A1 : IsArtinMapAt₂ k (Unr χ) (ι.comp χ) (MonoidHom.pi ω) := by
    refine ⟨⟨?_, fun u => funext fun c => (h c).1.2 u⟩, fun v P hP ho hu φ hφ x => funext fun c =>
      (h c).2 v P hP ho (fun g hg => by rw [MonoidHom.comp_apply, hu g hg, map_one]) φ hφ x⟩
    convert isOpen_iInter_of_finite fun c => (h c).1.1
    ext x; simp [funext_iff]
  obtain ⟨N, N0, hN⟩ := l.out
  obtain ⟨ω', h', -⟩ := A1.pull hι rfl fun x => by
    obtain ⟨z, hz⟩ := (A1.mono fun P _ => hN P).rng_le H.wa N0 ⟨x, rfl⟩
    exact ⟨_, hz⟩
  exact ⟨ω', h'⟩
lemma exists_artinMap_of_finite_level (H : Hyp) (l : CharacterHasFiniteLevel χ) : ∃ ω, IsArt k χ ω := by
  have := l.fin
  obtain ⟨ω, h⟩ := exists_artinMap_of_finite H (χ := χ.rangeRestrict) (l.imp fun _ h => ⟨h.1, fun g hg => Subtype.ext (h.2 g hg)⟩)
  exact ⟨_, (h.comp χ.range.subtype).mono fun P _ u g hg => Subtype.ext (u g hg)⟩
end ClassFieldsTheory.R
namespace ClassFieldsTheory
theorem cycRec (hW : T.WeakApproximation₃) (hO : T.OpenSub) (hI : T.ExistsIdeleNorm) : T.CycRec := R.cycRec hW hO hI
theorem recip (hW : T.WeakApproximation₃) (hO : T.OpenSub) (hI : T.ExistsIdeleNorm) (hG : T.NormGroupProperties) (hL : T.LocalNormSubgroupOpen) (h1 : T.FirstInequality)
    (h2 : T.SecondInequality) : T.Recip := fun k L _ a A _ χ c => by
  have H : R.Hyp := ⟨hW, hO, hI, hG, hL, h1, h2⟩
  have l := R.Cut.lv c a.2.1
  obtain ⟨ω, h⟩ := R.exists_artinMap_of_finite_level H l
  obtain ⟨N, N0, hN⟩ := l.out
  have h' := (R.isArt_iff.1 h).mono fun P _ => hN P
  exact ⟨ω, h, h'.ker H N0 a c, h'.rng H N0 l⟩
end ClassFieldsTheory
end
end
