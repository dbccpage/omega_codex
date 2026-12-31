import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.BigResidualImageStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.ChoiceOfFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.QuadraticStep
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.AutomorphicDatum
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.IntermediateStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.PolarisationOfTwists
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.RationalTransvections
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CyclicMatrices
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.ConjugateDual
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.CharactersOverTowers
import Gln.Functoriality.SmallRank.GaloisRepresentations.Adequacy.DihedralCase
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.RationalityOfReduction
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.F.ChoiceOfFields
open PolarisedDeformation DworkFamily DworkFamily.InitialDataFieldChoice

lemma exists_inertia_apply_primitiveRoot_eq {e : ℕ} (ep : e.Prime) {P : Ideal Zb} (hP : P.IsMaximal) (eP : (e : Zb) ∈ P) {ζ : Qb}
    (hζ : IsPrimitiveRoot ζ e) (g : G) : ∃ t ∈ Ine P, t ζ = g ζ := by
  have : Fact e.Prime := ⟨ep⟩
  refine TotallyRealModularity.FontaineLaffaille.c.exists_inertia_map_primitiveRoot_eq hP eP hζ ?_
  exact hζ.map_of_injective (f := (g : Qb →+* Qb)) g.injective

lemma disj_tr {K L L' X : Fld} (h : LinearlyDisjointFromGalois K L X) (h' : LinearlyDisjointFromGalois L L' X) : LinearlyDisjointFromGalois K L' X := fun g hg => by
  obtain ⟨a, ha, a2⟩ := h g hg
  obtain ⟨b, hb, b2⟩ := h' a ha
  refine ⟨b, hb, ?_⟩
  have : b⁻¹ * g = (b⁻¹ * a) * (a⁻¹ * g) := by group
  rw [this]
  exact mul_mem b2 a2

lemma mem_cyc_of {e : ℕ} {ζ : Qb} (hζ : IsPrimitiveRoot ζ e) (e0 : 0 < e) {h : G} (m : h ζ = ζ) : h ∈ Gal (cyc e) :=
  SolubleExtensionTower.mem_Gal_cyc fun z hz => by
    haveI : NeZero e := ⟨e0.ne'⟩
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
    rw [map_pow, m]

lemma exists_inertia_acts_by_pow {e u : ℕ} (ep : e.Prime) {P : Ideal Zb} (hP : P.IsMaximal) (eP : (e : Zb) ∈ P) (hu : u.Coprime e) :
    ∃ t ∈ Ine P, ∀ z : Qb, z ^ e = 1 → t z = z ^ u := by
  have : Fact e.Prime := ⟨ep⟩
  haveI : NeZero e := ⟨ep.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := SolubleExtensionTower.ex_prim ep
  obtain ⟨t, ht, e1⟩ := TotallyRealModularity.FontaineLaffaille.c.exists_inertia_map_primitiveRoot_eq hP eP hζ (hζ.pow_of_coprime u hu)
  refine ⟨t, ht, fun z hz => ?_⟩
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
  rw [map_pow, e1, ← pow_mul, ← pow_mul, mul_comm]

lemma frob_cosets (hCh : TotallyRealModularity.ChebotarevDegreeOne₂) {F X : Fld} [NumberField F] (hFX : F ≤ X) (fX : FiniteDimensional ℚ X) :
    ∃ S : Finset (AutomorphicTensorProduct.Pl F), ∀ g ∈ Gal F, ∃ (P : Ideal Zb) (hP : P.IsMaximal) (φ : G), (pt F P hP).v ∈ S ∧
      IsFrob F P φ ∧ φ⁻¹ * g ∈ Gal X := by
  have : Finite (G ⧸ Gal X) := Subgroup.quotient_finite_of_isOpen _ (isOpen_Gal X)
  have : Fintype (G ⧸ Gal X) := Fintype.ofFinite _
  have ex : ∀ c : G ⧸ Gal X, ∃ S : Finset (AutomorphicTensorProduct.Pl F), ∀ g ∈ Gal F, (g : G ⧸ Gal X) = c →
      ∃ (P : Ideal Zb) (hP : P.IsMaximal) (φ : G), (pt F P hP).v ∈ S ∧ IsFrob F P φ ∧ φ⁻¹ * g ∈ Gal X := fun c => by
    by_cases h : ∃ g ∈ Gal F, (g : G ⧸ Gal X) = c
    · obtain ⟨g, hg, rfl⟩ := h
      obtain ⟨P, hP, -, -, -, φ, hφ, m⟩ := hCh F X hFX fX g hg ∅
      refine ⟨({(pt F P hP).v} : Finset (AutomorphicTensorProduct.Pl F)), fun g' _ e => ⟨P, hP, φ, Finset.mem_singleton.2 rfl, hφ, ?_⟩⟩
      have : φ⁻¹ * g' = (φ⁻¹ * g) * (g⁻¹ * g') := by group
      rw [this]
      exact mul_mem m (QuotientGroup.eq.1 e.symm)
    · exact ⟨∅, fun g hg e => absurd ⟨g, hg, e⟩ h⟩
  choose S hS using ex
  refine ⟨Finset.univ.biUnion S, fun g hg => ?_⟩
  obtain ⟨P, hP, φ, a, b, c⟩ := hS _ g hg rfl
  exact ⟨P, hP, φ, Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, a⟩, b, c⟩

lemma disj_sq {F X : Fld} [NumberField F] (Q : TotallyRealFunctoriality.QuadraticTowerSquare F) {B₀ : Finset (AutomorphicTensorProduct.Pl F)} (hQ : Q.Spl B₀)
    (h : ∀ g ∈ Gal F, ∃ (P : Ideal Zb) (hP : P.IsMaximal) (φ : G), (pt F P hP).v ∈ B₀ ∧
      IsFrob F P φ ∧ φ⁻¹ * g ∈ Gal X) : LinearlyDisjointFromGalois F Q.k X := fun g hg => by
  obtain ⟨P, hP, φ, a, b, c⟩ := h g hg
  have := hP
  exact ⟨φ, sq_loc Q hQ hP a (WeilDeligneTheory.frob_loc b), c⟩

theorem l0_ex (hFl : K.Fl) (hCyc : Z.CyclotomicTower) {F X : Fld} [NumberField F] (Q : TotallyRealFunctoriality.QuadraticTowerSquare F) {B₀ : Finset (AutomorphicTensorProduct.Pl F)} (hQ : Q.Spl B₀)
    (hFX : F ≤ X) (gX : GalOver ⊥ X) {e n u : ℕ} (par : Par e n u) (ep : e.Prime) (uX : UnramIn e X)
    (hu : u.Coprime e)
    (he : ∀ (P : Ideal Zb) (hP : P.IsMaximal), (e : Zb) ∈ P → (pt F P hP).v ∈ B₀)
    (h : ∀ g ∈ Gal F, ∃ (P : Ideal Zb) (hP : P.IsMaximal) (φ : G), (pt F P hP).v ∈ B₀ ∧
      IsFrob F P φ ∧ φ⁻¹ * g ∈ Gal X) :
    FieldTower₃ Q.k (Q.k ⊔ K0 e n u) ∧ Fd (Q.k ⊔ K0 e n u) ∧ LinearlyDisjointFromGalois F (Q.k ⊔ K0 e n u) X ∧
      ∃ t ∈ Gal (Q.k ⊔ K0 e n u : Fld), ∀ z : Qb, z ^ e = 1 → t z = z ^ u := by
  have fk := sq_fd hFl Q
  have tw0 : FieldTower₃ Q.k (Q.k ⊔ K0 e n u) := hCyc Q.k e n u fk par ep fun P hP eP =>
    sq_spl hFl Q hQ hP (he P hP eP)
  obtain ⟨P₀, hP₀, eP₀⟩ := ex_max ep
  have iF : Ine P₀ ≤ Gal X := uX P₀ hP₀ eP₀
  have ik : Ine P₀ ≤ Gal Q.k := fun x hx => sq_loc Q hQ hP₀ (he P₀ hP₀ eP₀)
    (hf.mem_local_of_mem_inertia₂ hx (Gal_anti hFX (iF hx)))
  obtain ⟨ζ, hζ⟩ := SolubleExtensionTower.ex_prim ep
  refine ⟨tw0, fd_top tw0 fk, disj_tr (disj_sq Q hQ h) fun g hg => ?_, ?_⟩
  · obtain ⟨t, ht, e1⟩ := exists_inertia_apply_primitiveRoot_eq ep hP₀ eP₀ hζ g
    refine ⟨t⁻¹ * g, mem_Gal_sup.2 ⟨mul_mem (inv_mem (ik ht)) hg, Gal_anti (SolubleExtensionTower.K0_le_cyc e n u) ?_⟩, ?_⟩
    · refine mem_cyc_of hζ ep.pos ?_
      rw [AlgEquiv.mul_apply, ← e1]
      exact t.symm_apply_apply ζ
    · have := gX.2 g⁻¹ (Gal_bot _) t (iF ht)
      simpa using this
  · obtain ⟨t, ht, e1⟩ := exists_inertia_acts_by_pow ep hP₀ eP₀ hu
    exact ⟨t, mem_Gal_sup.2 ⟨ik ht, M.MonodromyTraceIdentity.tau_K0 par e1⟩, e1⟩

end DworkFamily.F.ChoiceOfFields
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.F.ChoiceOfFields
open PolarisedDeformation DworkFamily DworkFamily.ClearedFamilyPolarisation
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
variable {l n : ℕ} [Fact l.Prime]

theorem tower_d (hFl : PolarisedDeformation.K.Fl) {K N₀ X : Fld} {S Z : Set (Ideal Zb)} {B : Finset ℕ} (hK : Fd K)
    (fX : FiniteDimensional ℚ X) (gX : GalOver (kp K) X)
    (fN : FiniteDimensional ℚ N₀) (gN : GalOver ⊥ N₀)
    (hS : ∀ P ∈ S, P.IsMaximal ∧ ¬ Off B P) (hZ : ∀ P ∈ Z, P.IsMaximal ∧ ¬ Off B P)
    (iS : ∀ P ∈ S, ∀ g ∈ Gal (kp K), g • P ∈ S) :
    ∃ K₁, FieldTower₃ K K₁ ∧ Fd K₁ ∧ LinearlyDisjointFromGalois K K₁ X ∧ (∀ P ∈ S, Spl K₁ P ∧ loc K₁ P = loc K P) ∧
      ∀ P ∈ Z, P ∉ S → Spl K₁ P ∧ loc K₁ P ≤ Gal N₀ := by
  obtain ⟨T, r, t, c⟩ := mh1.reps_of hFl hK.1.tr.1 (S := S ∪ Z) (B := B) (by
    rintro P (h | h)
    · exact hS P h
    · exact hZ P h)
  obtain ⟨N, hN⟩ : ∃ N : Ideal Zb → Fld, ∀ Q, (Q ∈ S → N Q = ⊥) ∧ (Q ∉ S → N Q = N₀) :=
    ⟨fun Q => if Q ∈ S then ⊥ else N₀, fun Q => ⟨fun h => if_pos h, fun h => if_neg h⟩⟩
  obtain ⟨K₁, h1, h2, -, d, h5⟩ := hFl.1 K X T N hK fX gX r
    (fun P _ => by
      by_cases h : P ∈ S
      · rw [(hN P).1 h]; exact ⟨inferInstance, fun g _ h _ => Gal_bot _⟩
      · rw [(hN P).2 h]; exact ⟨fN, fun g _ h hh => gN.2 g (Gal_bot _) h hh.2⟩)
  refine ⟨K₁, h1, h2, d, fun P hP => ?_, fun P hP hn => ?_⟩
  · obtain ⟨Q, hQ, g, hg, rfl⟩ := mh1.not_out (c _ (.inl hP))
    obtain ⟨a, b⟩ := h5 Q hQ g hg
    have hQS : Q ∈ S := by
      have := iS _ hP g⁻¹ (inv_mem hg)
      rwa [inv_smul_smul] at this
    rw [(hN Q).1 hQS] at b
    refine ⟨a, Subgroup.ext fun x => ?_⟩
    rw [mh1.loc_smul hK.1 hg]
    have := b (g⁻¹ * x * g)
    simp only [show g * (g⁻¹ * x * g) * g⁻¹ = x by group] at this
    exact this.trans ⟨fun h => h.1, fun h => ⟨h, Gal_bot _⟩⟩
  · obtain ⟨Q, hQ, g, hg, rfl⟩ := mh1.not_out (c _ (.inr hP))
    obtain ⟨a, b⟩ := h5 Q hQ g hg
    have hQS : Q ∉ S := fun z => hn (iS Q z g hg)
    rw [(hN Q).2 hQS] at b
    refine ⟨a, fun x hx => ?_⟩
    have := ((b (g⁻¹ * x * g)).1 (by rw [show g * (g⁻¹ * x * g) * g⁻¹ = x by group]; exact hx)).2
    have e := gN.2 g (Gal_bot _) _ this
    simpa [mul_assoc] using e

theorem top_d (hQU : T.GrothendieckQuasiUnipotence) (hFl : PolarisedDeformation.K.Fl) {L' X : Fld} {Vl R' : Rep n (Ol l)} {D : Set (Ideal Zb)} {B : Finset ℕ}
    (fd : Fd L') (fX : FiniteDimensional ℚ X) (gX : GalOver (kp L') X)
    (rV : IsRep (Gal L') Vl) (rR : IsRep (Gal L') R') (lB : l ∈ B)
    (hD : ∀ P ∈ D, P.IsMaximal ∧ ¬ Off B P ∧ (l : Zb) ∉ P) (iD : ∀ P ∈ D, ∀ g ∈ Gal (kp L'), g • P ∈ D)
    {q : ℕ} (q0 : 0 < q) :
    ∃ K, FieldTower₃ L' K ∧ Fd K ∧ LinearlyDisjointFromGalois L' K X ∧ (∀ P ∈ D, Spl K P ∧ loc K P = loc L' P) ∧
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl K P ∧ loc K P = loc L' P) ∧
      ∀ P ∈ RemainingBadPlaces l D B, Spl K P ∧ loc K P ≤ Gal (cyc q) ∧ (∀ g ∈ loc K P, red R' g = 1) ∧
        ∀ x ∈ Ine P ⊓ Gal K, IsNilpotent ((gen Vl x).val - 1) ∧ IsNilpotent ((gen R' x).val - 1) := by
  have lp : l.Prime := Fact.out
  have fL := fd.1.fd
  have hZ : ∀ P ∈ RemainingBadPlaces l D B, P.IsMaximal ∧ ¬ Off B P ∧ (l : Zb) ∉ P := fun P h => ⟨h.1, h.2.1, h.2.2.2⟩
  obtain ⟨M, fM, hM⟩ := th2.sm_red_of_isRep rR
  obtain ⟨N₁, f1, -, k1⟩ := exists_field_inertia_unipotent_uniform hQU hFl fL rV hZ
  obtain ⟨N₂, f2, -, k2⟩ := exists_field_inertia_unipotent_uniform hQU hFl fL rR hZ
  have fc := fd_cyc q0
  obtain ⟨N₀, fN, nN, le, -⟩ := TensorProductLifting.big_normal (∅ : Finset ℕ) (fun _ => ⊥) (by simp)
    (fd_sup (fd_sup fM fc) (fd_sup f1 f2))
  have gN : GalOver ⊥ N₀ := ⟨bot_le, fun g _ h hh => nN g h hh⟩
  have hS : ∀ P ∈ D ∪ {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P}, P.IsMaximal ∧ ¬ Off B P := by
    rintro P (h | ⟨h, h'⟩)
    · exact ⟨(hD P h).1, (hD P h).2.1⟩
    · exact ⟨h, fun o => o l lB lp h'⟩
  obtain ⟨K, t, fK, dK, kS, kZ⟩ := tower_d hFl (S := D ∪ {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P}) (Z := RemainingBadPlaces l D B)
    fd fX gX fN gN hS (fun P h => ⟨h.1, h.2.1⟩) (by
      rintro P (h | ⟨h, h'⟩) g hg
      · exact .inl (iD P h g hg)
      · exact .inr ⟨LocalLiftingRing.smul_max g h, mh1.nat_mem_smul.2 h'⟩)
  have leK : Gal K ≤ Gal L' := Gal_anti (mh1.le_of_fieldTower₃ t)
  refine ⟨K, t, fK, dK, fun P h => kS P (.inl h), fun P h h' => kS P (.inr ⟨h, h'⟩), fun P h => ?_⟩
  have nS : P ∉ D ∪ {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P} := by
    rintro (z | ⟨-, z⟩)
    · exact h.2.2.1 z
    · exact h.2.2.2 z
  obtain ⟨sp, lo⟩ := kZ P h nS
  have u1 : Gal N₀ ≤ Gal M := Gal_anti (le_sup_left.trans (le_sup_left.trans le))
  have u2 : Gal N₀ ≤ Gal (cyc q) := Gal_anti (le_sup_right.trans (le_sup_left.trans le))
  have u3 : Gal N₀ ≤ Gal N₁ := Gal_anti (le_sup_left.trans (le_sup_right.trans le))
  have u4 : Gal N₀ ≤ Gal N₂ := Gal_anti (le_sup_right.trans (le_sup_right.trans le))
  refine ⟨sp, lo.trans u2, fun g hg => hM g (leK hg.2) (u1 (lo hg)), fun x hx => ?_⟩
  have xl : x ∈ loc K P := ⟨Ine_le_Dec P hx.1, hx.2⟩
  exact ⟨k1 P h x ⟨⟨hx.1, leK hx.2⟩, u3 (lo xl)⟩, k2 P h x ⟨⟨hx.1, leK hx.2⟩, u4 (lo xl)⟩⟩

end DworkFamily.F.ChoiceOfFields
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.F.ChoiceOfFields
open PolarisedDeformation DworkFamily

section nums
variable {e n p u : ℕ}

lemma ex_u (ep : e.Prime) (np : n.Prime) (h : e ≡ 1 [MOD n]) : ∃ u : ℕ, orderOf (u : ZMod e) = n := by
  have : Fact e.Prime := ⟨ep⟩
  have d : n ∣ e - 1 := (Nat.modEq_iff_dvd' ep.one_le).1 h.symm
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod e)ˣ)
  have oc : orderOf g = e - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime ep]
  obtain ⟨m, hm⟩ := d
  have m0 : 0 < m := Nat.pos_of_ne_zero fun z => by
    have := ep.one_lt
    rw [z, mul_zero] at hm
    omega
  have o2 : orderOf (g ^ m) = n := by
    rw [orderOf_pow' _ m0.ne', oc, hm, Nat.gcd_mul_left_left, Nat.mul_div_cancel _ m0]
  refine ⟨(((g ^ m : (ZMod e)ˣ) : ZMod e)).val, ?_⟩
  rw [ZMod.natCast_zmod_val, orderOf_units, o2]

lemma cop_of_ord [Fact e.Prime] (n0 : 0 < n) (hu : orderOf (u : ZMod e) = n) : u.Coprime e := by
  have ep : e.Prime := Fact.out
  refine ((Nat.Prime.coprime_iff_not_dvd ep).2 fun d => ?_).symm
  have z : (u : ZMod e) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 d
  have := pow_orderOf_eq_one (u : ZMod e)
  rw [hu, z, zero_pow n0.ne'] at this
  exact zero_ne_one this

variable [Fact e.Prime]

lemma no_neg (e2 : e ≠ 2) (hf : Nat.Coprime (orderOf (p : ZMod e)) (2 * n * (n - 1))) (hf0 : 0 < orderOf (p : ZMod e))
    (no : Odd n) (hu : orderOf (u : ZMod e) = n) (a b : ℕ) : (p : ZMod e) ^ a * (u : ZMod e) ^ b ≠ -1 := fun h => by
  set f := orderOf (p : ZMod e) with hfd
  have h1 : (p : ZMod e) ^ f = 1 := pow_orderOf_eq_one _
  have h2 : (u : ZMod e) ^ n = 1 := hu ▸ pow_orderOf_eq_one _
  have fo : Odd f := by
    have : Nat.Coprime f 2 := Nat.Coprime.coprime_dvd_right (Dvd.intro _ (by ring : 2 * (n * (n - 1)) = 2 * n * (n - 1))) hf
    exact Nat.Coprime.odd_of_right this
  have e1 := congrArg (· ^ (f * n)) h
  simp only [mul_pow] at e1
  have a1 : ((p : ZMod e) ^ a) ^ (f * n) = 1 := by
    rw [← pow_mul, show a * (f * n) = f * (a * n) by ring, pow_mul, h1, one_pow]
  have a2 : ((u : ZMod e) ^ b) ^ (f * n) = 1 := by
    rw [← pow_mul, show b * (f * n) = n * (b * f) by ring, pow_mul, h2, one_pow]
  rw [a1, a2, one_mul, (fo.mul no).neg_one_pow] at e1
  have : Fact (2 < e) := ⟨by
    have := (Fact.out : e.Prime).two_le
    omega⟩
  exact ZMod.neg_one_ne_one e1.symm

lemma no_meet (hf : Nat.Coprime (orderOf (p : ZMod e)) (2 * n * (n - 1))) (hu : orderOf (u : ZMod e) = n) (a b : ℕ)
    (h : (p : ZMod e) ^ a = (u : ZMod e) ^ b) : (p : ZMod e) ^ a = 1 := by
  set f := orderOf (p : ZMod e) with hfd
  have h1 : (p : ZMod e) ^ f = 1 := pow_orderOf_eq_one _
  have h2 : (u : ZMod e) ^ n = 1 := hu ▸ pow_orderOf_eq_one _
  have c : Nat.Coprime f n := Nat.Coprime.coprime_dvd_right
    (Dvd.dvd.mul_right (Dvd.intro_left 2 rfl) (n - 1)) hf
  have d1 : orderOf ((p : ZMod e) ^ a) ∣ f := orderOf_dvd_of_pow_eq_one (by
    rw [← pow_mul, mul_comm, pow_mul, h1, one_pow])
  have d2 : orderOf ((p : ZMod e) ^ a) ∣ n := orderOf_dvd_of_pow_eq_one (by
    rw [h, ← pow_mul, mul_comm, pow_mul, h2, one_pow])
  have := Nat.dvd_gcd d1 d2
  rw [c] at this
  exact orderOf_eq_one_iff.1 (Nat.dvd_one.1 this)

lemma pf_n (np : n.Prime) (pn : p ≠ n) (pp : p.Prime) (hn : ¬ p ≡ 1 [MOD n])
    (hf : Nat.Coprime (orderOf (p : ZMod e)) (2 * n * (n - 1))) : ¬ p ^ orderOf (p : ZMod e) ≡ 1 [MOD n] := fun h => by
  have : Fact n.Prime := ⟨np⟩
  set f := orderOf (p : ZMod e) with hfd
  have c : Nat.Coprime f (n - 1) := Nat.Coprime.coprime_dvd_right (Dvd.intro_left _ rfl) hf
  have p0 : (p : ZMod n) ≠ 0 := fun z => pn ((Nat.prime_dvd_prime_iff_eq np pp).1 ((ZMod.natCast_eq_zero_iff _ _).1 z)).symm
  have h1 : (p : ZMod n) ^ f = 1 := by
    have := (ZMod.natCast_eq_natCast_iff _ _ _).2 h
    simpa using this
  have h2 : (p : ZMod n) ^ (n - 1) = 1 := ZMod.pow_card_sub_one_eq_one p0
  have := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h1) (orderOf_dvd_of_pow_eq_one h2)
  rw [c] at this
  have e1 : (p : ZMod n) = 1 := orderOf_eq_one_iff.1 (Nat.dvd_one.1 this)
  exact hn ((ZMod.natCast_eq_natCast_iff _ _ _).1 (by simpa using e1))

end nums

section fix
variable {n p : ℕ} {K : Type} [Field K] [Fact p.Prime] [CharP K p]

lemma fix_mul_of_fix {A B : Matrix (Fin n) (Fin n) K} (a : C.Fix p A) (b : C.Fix p B) : C.Fix p (A * B) := by
  have := Fr.fix_mul (p := p) (f := 1) (A := A) (B := B) (by simpa using a) (by simpa using b)
  simpa using this

theorem split_fix (n0 : 0 < n) (hc : Nat.Coprime n (p - 1)) {H : Subgroup G} {ρ : Rep n K} (hom : IsHom H ρ)
    (hfix : ∀ g ∈ H, ∃ μ : Kˣ, C.Fix p (μ • ρ g).val) :
    ∃ (ρ₀ : Rep n K) (χ : G → Kˣ), IsHom H ρ₀ ∧ (∀ g ∈ H, C.Fix p (ρ₀ g).val) ∧
      ∀ g ∈ H, (ρ g).val = (χ g : K) • (ρ₀ g).val := by
  have pp : p.Prime := Fact.out
  have cd : Fintype.card (Fin n) = n := Fintype.card_fin n
  have ex : ∀ g, ∃ s : Kˣ, g ∈ H → C.Fix p (s • ρ g).val ∧ (s • ρ g).val.det = 1 := fun g => by
    by_cases hg : g ∈ H
    · obtain ⟨μ, hμ⟩ := hfix g hg
      have d0 : (μ • ρ g).val.det ≠ 0 := (Matrix.isUnits_det_units _).ne_zero
      obtain ⟨a, a0, ap, an⟩ := DworkFamily.R.D.root p n hc _ d0 (DworkFamily.R.D.fix_det p _ hμ)
      refine ⟨μ * (Units.mk0 a a0)⁻¹, fun _ => ?_⟩
      have e1 : ((μ * (Units.mk0 a a0)⁻¹) • ρ g).val = a⁻¹ • (μ • ρ g).val := by
        ext i j
        simp [Units.smul_def, mul_comm, mul_assoc, mul_left_comm]
      rw [e1]
      refine ⟨DworkFamily.R.D.fix_smul p _ hμ _ (by rw [inv_pow, ap]), ?_⟩
      rw [Matrix.det_smul, cd, inv_pow, an, inv_mul_cancel₀ d0]
    · exact ⟨1, fun h => absurd h hg⟩
  choose s hs using ex
  refine ⟨fun g => s g • ρ g, fun g => (s g)⁻¹, fun a ha b hb => ?_, fun g hg => (hs g hg).1, fun g hg => ?_⟩
  · have hab := mul_mem ha hb
    obtain ⟨fa, da⟩ := hs a ha
    obtain ⟨fb, db⟩ := hs b hb
    obtain ⟨fc, dc⟩ := hs _ hab
    set N₁ : Matrix (Fin n) (Fin n) K := (s a • ρ a).val * (s b • ρ b).val with hN₁
    set N₂ : Matrix (Fin n) (Fin n) K := (s (a * b) • ρ (a * b)).val with hN₂
    have f1 : C.Fix p N₁ := fix_mul_of_fix fa fb
    have dN1 : N₁.det = 1 := by rw [hN₁, Matrix.det_mul, da, db, one_mul]
    set t : K := ((s a * s b : Kˣ) : K) * ((s (a * b))⁻¹ : Kˣ) with ht
    have t0 : t ≠ 0 := mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)
    have eN : N₁ = t • N₂ := by
      have : N₁ = ((s a * s b : Kˣ) : K) • (ρ (a * b)).val := by
        rw [hN₁, hom a ha b hb]
        ext i j
        simp [Units.smul_def, Matrix.mul_apply, Finset.mul_sum, mul_comm, mul_assoc, mul_left_comm]
      rw [this, hN₂, ht]
      ext i j
      simp [Units.smul_def, mul_assoc]
    have tn : t ^ n = 1 := by
      have := congrArg Matrix.det eN
      rw [Matrix.det_smul, cd, dN1, dc, mul_one] at this
      exact this.symm
    obtain ⟨i, j, hij⟩ : ∃ i j, N₂ i j ≠ 0 := by
      by_contra! z
      have : N₂ = 0 := by
        ext i j
        exact z i j
      rw [this] at dc
      have : Nonempty (Fin n) := ⟨⟨0, n0⟩⟩
      simp at dc
    have tp : t ^ p = t := by
      have e1 : N₁ i j = t * N₂ i j := by rw [eN]; simp
      have e2 := f1 i j
      rw [e1, mul_pow, fc i j] at e2
      exact mul_right_cancel₀ hij e2
    have t1 : t ^ (p - 1) = 1 := by
      have : t ^ (p - 1) * t = 1 * t := by rw [← pow_succ, Nat.sub_add_cancel pp.one_le, tp, one_mul]
      exact mul_right_cancel₀ t0 this
    have := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one tn) (orderOf_dvd_of_pow_eq_one t1)
    rw [hc] at this
    have te : t = 1 := orderOf_eq_one_iff.1 (Nat.dvd_one.1 this)
    rw [te, one_smul] at eN
    exact Units.ext eN.symm
  · ext i j
    simp [Units.smul_def]

end fix
end DworkFamily.F.ChoiceOfFields
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.F.ChoiceOfFields
open PolarisedDeformation DworkFamily DworkFamily.InitialDataFieldChoice

lemma seed_place (hCh : TotallyRealModularity.ChebotarevDegreeOne₂) {L₀ : Fld} (fL : Fd L₀) {e n u : ℕ} (par : Par e n u) (ep : e.Prime)
    {t : G} (ht : t ∈ Gal L₀) (h1 : ∀ z : Qb, z ^ e = 1 → t z = z ^ u) (B : Finset ℕ) :
    ∃ P : Ideal Zb, P.IsMaximal ∧ Off B P ∧ (e : Zb) ∉ P ∧ Spl L₀ P ∧ orderOf (GaloisComparison.qq L₀ P : ZMod e) = n := by
  have cm := fL.1
  have fdk : FiniteDimensional ℚ (kp L₀) := cm.tr.1
  have fL₀ : FiniteDimensional ℚ L₀ := cm.fd
  have nk : NumberField (kp L₀) := { to_charZero := inferInstance, to_finiteDimensional := fdk }
  have nL : NumberField L₀ := { to_charZero := inferInstance, to_finiteDimensional := fL₀ }
  have fc : FiniteDimensional ℚ (cyc e) := AutomorphyLiftingStatement.fd_cyc ep.pos
  have fN : FiniteDimensional ℚ (L₀ ⊔ cyc e : Fld) := AutomorphyLiftingStatement.fd_sup fL₀ fc
  obtain ⟨P, hP, oB, -, iP, φ, hφ, m⟩ := hCh (kp L₀) (L₀ ⊔ cyc e) (cm.le.trans le_sup_left) fN t (Gal_anti cm.le ht)
    (insert e B)
  have := hP
  have eP : (e : Zb) ∉ P := oB e (Finset.mem_insert_self _ _) ep
  obtain ⟨m1, m2⟩ := mem_Gal_sup.1 m
  have φL : φ ∈ Gal L₀ := by simpa using mul_mem ht (inv_mem m1)
  have spl : Spl L₀ P := fun g hg => by
    obtain ⟨j, i, hi, n', hn, rfl⟩ := CharactersWithLocalConditions.cyc L₀ cm.le hφ hg.2 hg.1
    exact mul_mem (mul_mem (pow_mem φL j) (Gal_anti le_sup_left (iP hi.1))) hn
  refine ⟨P, hP, fun x hx => oB x (Finset.mem_insert_of_mem hx), eP, spl, ?_⟩
  obtain ⟨ζ, hζ⟩ := SolubleExtensionTower.ex_prim ep
  have hq : GaloisComparison.qq L₀ P = GaloisComparison.qq (kp L₀) P := mh1.residueCard_eq_of_split₂ cm.le hP spl
  have a1 := frob_root hφ eP hζ.pow_eq_one
  have a2 : (φ⁻¹ * t) ζ = ζ := mem_Gal.1 m2 ζ (IntermediateField.subset_adjoin ℚ _ hζ.pow_eq_one)
  have a3 : t ζ = φ ζ := by
    have : t ζ = (φ * (φ⁻¹ * t)) ζ := by simp
    rw [this, AlgEquiv.mul_apply, a2]
  rw [h1 ζ hζ.pow_eq_one, a1] at a3
  have a4 : ζ ^ (u % e) = ζ ^ (GaloisComparison.qq (kp L₀) P % e) := by
    rw [← pow_eq_pow_mod _ hζ.pow_eq_one, ← pow_eq_pow_mod _ hζ.pow_eq_one]
    exact a3
  have a5 := hζ.pow_inj (Nat.mod_lt _ ep.pos) (Nat.mod_lt _ ep.pos) a4
  have a6 : (u : ZMod e) = (GaloisComparison.qq (kp L₀) P : ZMod e) := (ZMod.natCast_eq_natCast_iff' _ _ _).2 a5
  rw [hq, ← a6]
  exact par.ord

lemma exists_inertia_kummer_ne_one {L₀ : Fld} (fL : Fd L₀) [NumberField (kp L₀)] {P : Ideal Zb} (hP : P.IsMaximal) (c : 𝓞 (kp L₀)) (c0 : c ≠ 0)
    (h1 : c ∈ (P.under (𝓞 (kp L₀))) ^ 1) (h2 : c ∉ (P.under (𝓞 (kp L₀))) ^ (1 + 1))
    {e : ℕ} (ep : e.Prime) (eP : (e : Zb) ∉ P) {γ : Qb} (hγ : γ ^ e = ((c : kp L₀) : Qb)) :
    ∃ s ∈ Ine P ⊓ Gal L₀, PolarisedTypeConjugation.rho γ s ≠ 1 := by
  have := hP
  have cm := fL.1
  have fdk : FiniteDimensional ℚ (kp L₀) := cm.tr.1
  obtain ⟨s, sp, sP⟩ := exists_prime_under P
  have hc : e.Coprime s := (Nat.coprime_primes ep sp).2 fun z => eP (z ▸ sP)
  have ck0 : (c : kp L₀) ≠ 0 := by exact_mod_cast c0
  let w : (kp L₀)ˣ := Units.mk0 (c : kp L₀) ck0
  have ow : ord (placeUnderMaximalIdeal₃ (kp L₀) P) w = 1 := by
    have := PolarisedTypeConjugation.ord_eq (P := P) (a := 1) w rfl h1 h2
    simpa using this
  have ho : ¬ (e : ℤ) ∣ ord (placeUnderMaximalIdeal₃ (kp L₀) P) w := fun d => by
    rw [ow] at d
    have : e ∣ 1 := by exact_mod_cast d
    exact ep.one_lt.ne' (Nat.dvd_one.1 this)
  obtain ⟨g, hg, m⟩ := PolarisedTypeConjugation.exists_inertia_moves_kummer_root hP sp sP ep hc w ho (y := γ) hγ
  refine ⟨g, ⟨hg.1, cm.unr P hP hg⟩, fun z => m ?_⟩
  have y0 : γ ≠ 0 := fun z' => by
    rw [z', zero_pow ep.ne_zero] at hγ
    exact ck0 (Subtype.ext hγ.symm)
  have := (div_eq_one_iff_eq (map_ne_zero_iff _ (g : Qb ≃ₐ[ℚ] Qb).injective |>.2 y0)).1 z
  exact this.symm

theorem seed_ex (hCh : TotallyRealModularity.ChebotarevDegreeOne₂) {L₀ : Fld} (fL : Fd L₀) {e n u : ℕ} (par : Par e n u) (ep : e.Prime)
    {t : G} (ht : t ∈ Gal L₀) (h1 : ∀ z : Qb, z ^ e = 1 → t z = z ^ u) [NumberField (kp L₀)] :
    ∃ (P₁ P₂ : Ideal Zb) (c : 𝓞 (kp L₀)), c ≠ 0 ∧ (∀ P ∈ ConjugatePlacesOfPair L₀ P₁ P₂, P.IsMaximal) ∧
      (∀ P ∈ ConjugatePlacesOfPair L₀ P₁ P₂, Spl L₀ P) ∧ (∀ P ∈ ConjugatePlacesOfPair L₀ P₁ P₂, (e : Zb) ∉ P) ∧
      (∃ B : Finset ℕ, ∀ P ∈ ConjugatePlacesOfPair L₀ P₁ P₂, ¬ Off B P) ∧
      (∀ P ∈ ConjugatePlacesOfPair L₀ P₁ P₂, orderOf (GaloisComparison.qq L₀ P : ZMod e) = n) ∧ Two (ConjugatePlacesOfPair L₀ P₁ P₂) ∅ ∧
      ∀ P ∈ ConjugatePlacesOfPair L₀ P₁ P₂, ∀ γ : Qb, γ ^ e = ((c : kp L₀) : Qb) → ∃ s ∈ Ine P ⊓ Gal L₀, PolarisedTypeConjugation.rho γ s ≠ 1 := by
  have cm := fL.1
  have fL₀ : FiniteDimensional ℚ L₀ := cm.fd
  have nL : NumberField L₀ := { to_charZero := inferInstance, to_finiteDimensional := fL₀ }
  obtain ⟨P₁, m₁, -, e₁, s₁, o₁⟩ := seed_place hCh fL par ep ht h1 ∅
  have := m₁
  obtain ⟨t₁, tp₁, tP₁⟩ := exists_prime_under P₁
  obtain ⟨P₂, m₂, oB, e₂, s₂, o₂⟩ := seed_place hCh fL par ep ht h1 {t₁}
  have := m₂
  obtain ⟨t₂, tp₂, tP₂⟩ := exists_prime_under P₂
  have n₂ : (t₁ : Zb) ∉ P₂ := oB t₁ (by simp) tp₁
  have hm : ∀ P ∈ ConjugatePlacesOfPair L₀ P₁ P₂, P.IsMaximal := by
    rintro P ⟨g, -, rfl | rfl⟩
    · exact smul_max m₁ g
    · exact smul_max m₂ g
  obtain ⟨c, c0, hc⟩ := PolarisedTypeConjugation.ex_pow (k := kp L₀) ({P₁, P₂} : Finset (Ideal Zb)) (by
    intro P hP
    rcases Finset.mem_insert.1 hP with rfl | h
    · exact m₁
    · rw [Finset.mem_singleton.1 h]; exact m₂) (by
    have key : P₁.under (𝓞 (kp L₀)) ≠ P₂.under (𝓞 (kp L₀)) := fun z => n₂ (by
      have : ((t₁ : ℕ) : 𝓞 (kp L₀)) ∈ P₁.under (𝓞 (kp L₀)) := by
        show algebraMap (𝓞 (kp L₀)) Zb _ ∈ P₁
        rw [map_natCast]
        exact tP₁
      rw [z] at this
      have e' : algebraMap (𝓞 (kp L₀)) Zb ((t₁ : ℕ) : 𝓞 (kp L₀)) ∈ P₂ := this
      rwa [map_natCast] at e')
    intro P hP P' hP' z
    rcases Finset.mem_insert.1 hP with rfl | h <;> rcases Finset.mem_insert.1 hP' with rfl | h'
    · rfl
    · rw [Finset.mem_singleton.1 h'] at z ⊢
      exact absurd z key
    · rw [Finset.mem_singleton.1 h] at z ⊢
      exact absurd z.symm key
    · rw [Finset.mem_singleton.1 h, Finset.mem_singleton.1 h']) (fun _ => 1)
  have hDq : ∀ {g : G} {P : Ideal Zb} [P.IsMaximal], g ∈ Gal (kp L₀) → GaloisComparison.qq L₀ (g • P) = GaloisComparison.qq L₀ P := fun hg =>
    residueCard_smul_eq (fun x hx => kb.conj_mem_gal_of_fd fL hg hx) fun x hx => by simpa using kb.conj_mem_gal_of_fd fL (inv_mem hg) hx
  have hDe : ∀ P ∈ ConjugatePlacesOfPair L₀ P₁ P₂, (e : Zb) ∉ P := by
    rintro P ⟨g, -, rfl | rfl⟩
    · exact fun z => e₁ (nat_mem.1 z)
    · exact fun z => e₂ (nat_mem.1 z)
  refine ⟨P₁, P₂, c, c0, hm, ?_, hDe, ⟨{t₁, t₂}, ?_⟩, ?_, ⟨P₁, left_mem_Dset, P₂, right_mem_Dset, ?_, by simp, by simp⟩, ?_⟩
  · rintro P ⟨g, hg, rfl | rfl⟩
    · exact kb.split_smul_of_mem_gal_maximalReal fL hg s₁
    · exact kb.split_smul_of_mem_gal_maximalReal fL hg s₂
  · rintro P ⟨g, -, rfl | rfl⟩ o
    · exact o t₁ (by simp) tp₁ (nat_mem.2 tP₁)
    · exact o t₂ (by simp) tp₂ (nat_mem.2 tP₂)
  · rintro P ⟨g, hg, rfl | rfl⟩
    · rw [hDq hg]; exact o₁
    · rw [hDq hg]; exact o₂
  · intro s sp sP sP'
    have : s = t₁ := CharactersWithLocalConditions.prime_unique m₁.ne_top sp tp₁ sP tP₁
    exact n₂ (this ▸ sP')
  · rintro P ⟨g, hg, rfl | rfl⟩ γ hγ
    · have u1 := BaseChangeAndInduction.Q.under_smul (k := kp L₀) hg P₁
      obtain ⟨a, b⟩ := hc P₁ (by simp)
      exact exists_inertia_kummer_ne_one fL (smul_max m₁ g) c c0 (by rw [u1]; exact a) (by rw [u1]; exact b) ep (hDe _ ⟨g, hg, Or.inl rfl⟩) hγ
    · have u1 := BaseChangeAndInduction.Q.under_smul (k := kp L₀) hg P₂
      obtain ⟨a, b⟩ := hc P₂ (by simp)
      exact exists_inertia_kummer_ne_one fL (smul_max m₂ g) c c0 (by rw [u1]; exact a) (by rw [u1]; exact b) ep (hDe _ ⟨g, hg, Or.inr rfl⟩) hγ

end DworkFamily.F.ChoiceOfFields
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.F.ChoiceOfFields
open PolarisedDeformation DworkFamily DworkFamily.InitialDataFieldChoice

variable {p n : ℕ} [Fact p.Prime]

lemma auxiliary_fact₃ {K : Type} [Field K] (μ : Kˣ) (M : GL (Fin n) K) : (μ • M).val = (μ : K) • M.val := rfl

lemma irreducible_conj_rep {K : Type} [Field K] {H : Subgroup G} {ρ : Rep n K} (Z : GL (Fin n) K) (h : Irr H ρ) : Irr H (cj Z ρ) := fun V hV => by
  have st : ∀ g ∈ H, ∀ v ∈ V.comap (Matrix.toLin' Z.val), (ρ g).val *ᵥ v ∈ V.comap (Matrix.toLin' Z.val) := fun g hg v hv => by
    have a := hV g hg (Z.val *ᵥ v) (by simpa [Matrix.toLin'_apply] using Submodule.mem_comap.1 hv)
    have e : cj Z ρ g * Z = Z * ρ g := by simp [cj]
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, e, Units.val_mul, ← Matrix.mulVec_mulVec] at a
    rw [Submodule.mem_comap, Matrix.toLin'_apply]
    exact a
  have inv : ∀ w, Z.val *ᵥ ((Z⁻¹).val *ᵥ w) = w := fun w => by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul]
    simp
  rcases h _ st with e | e
  · left
    refine (Submodule.eq_bot_iff _).2 fun w hw => ?_
    have m : (Z⁻¹).val *ᵥ w ∈ V.comap (Matrix.toLin' Z.val) := by
      rw [Submodule.mem_comap, Matrix.toLin'_apply, inv]
      exact hw
    rw [e, Submodule.mem_bot] at m
    rw [← inv w, m, Matrix.mulVec_zero]
  · right
    refine (Submodule.eq_top_iff').2 fun w => ?_
    have m : (Z⁻¹).val *ᵥ w ∈ V.comap (Matrix.toLin' Z.val) := by rw [e]; trivial
    rw [Submodule.mem_comap, Matrix.toLin'_apply, inv] at m
    exact m

lemma big_conj_rep {K : Fld} {ρ : Rep n (kl p)} (Z : GL (Fin n) (kl p)) (h : Big K ρ) : Big K (cj Z ρ) := by
  obtain ⟨a, b, c⟩ := h
  refine ⟨irreducible_conj_rep Z a, ?_, c⟩
  have := TameTaylorWilesSystems.Ad.adequate_conj _ Z b
  rwa [Set.image_image] at this

lemma lift_gl (X : GL (Fin n) (kl p)) :
    ∃ Y : GL (Fin n) (Ol p), Matrix.GeneralLinearGroup.map (residue (Ol p)) Y = X := by
  choose s hs using residue_surjective (R := Ol p)
  have e : (residue (Ol p)).mapMatrix (X.val.map s) = X.val := by ext i j; simp [hs]
  obtain ⟨Y, hY⟩ : IsUnit (X.val.map s) := (Matrix.isUnit_iff_isUnit_det _).2 (by
    rw [← residue_ne_zero_iff_isUnit, RingHom.map_det, e]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 X.isUnit).ne_zero)
  exact ⟨Y, Units.ext (by rw [← e, ← hY]; rfl)⟩

theorem rat_F {K : Fld} {r : Rep n (Ol p)} (n0 : 0 < n) (hc : Nat.Coprime n (p - 1)) (hr : IsHom (Gal K) (red r))
    (hB : HasBigProjectiveRationalImage p K (red r)) : ∃ X : GL (Fin n) (Ol p),
      (∃ (ρ₀ : Rep n (kl p)) (χ : G → (kl p)ˣ), IsHom (Gal K) ρ₀ ∧ (∀ g ∈ Gal K, C.Fix p (ρ₀ g).val) ∧
        ∀ g ∈ Gal K, (red (cj X r) g).val = (χ g : kl p) • (ρ₀ g).val) ∧
      (∀ g ∈ Gal K, ∃ μ : (kl p)ˣ, C.Fix p (μ • red (cj X r) g).val) ∧
      (Big K (red r) → Big K (red (cj X r))) ∧
      ∀ A : GL (Fin n) (kl p), C.Fix p A.val → A.val.det = 1 →
        ∃ g ∈ Gal K ⊓ Gal (cyc p), ∃ μ : (kl p)ˣ, (red (cj X r) g).val = (μ : kl p) • A.val := by
  obtain ⟨Y, h1, h2⟩ := hB
  obtain ⟨X, hX⟩ := lift_gl (p := p) Y⁻¹
  have hg : ∀ g, red (cj X r) g = Y⁻¹ * red r g * Y := fun g => by
    rw [red_conjRep₂, hX]
    simp [cj]
  have : CharP (kl p) p := AutomorphicRepresentationsGL.LB.char_kl
  have hom : IsHom (Gal K) (red (cj X r)) := fun a ha b hb => by
    rw [hg, hg, hg, hr a ha b hb]
    group
  have fx : ∀ g ∈ Gal K, ∃ μ : (kl p)ˣ, C.Fix p (μ • red (cj X r) g).val := fun g hm => by
    obtain ⟨μ, hμ⟩ := h1 g hm
    exact ⟨μ, by rwa [hg]⟩
  obtain ⟨ρ₀, χ, a, b, c⟩ := split_fix n0 hc hom fx
  refine ⟨X, ⟨ρ₀, χ, a, b, c⟩, fx, fun hb => ?_, fun A fA dA => ?_⟩
  · have := big_conj_rep Y⁻¹ hb
    have e : red (cj X r) = cj Y⁻¹ (red r) := by
      funext g
      rw [hg]
      simp [cj]
    rwa [e]
  · obtain ⟨g, hm, μ, e⟩ := h2 A fA dA
    refine ⟨g, hm, μ, ?_⟩
    have e1 : red r g = μ • (Y * A * Y⁻¹) := Units.ext e
    rw [hg, e1, Units.val_mul, Units.val_mul, auxiliary_fact₃, Matrix.mul_smul, Matrix.smul_mul, ← Units.val_mul, ← Units.val_mul]
    congr 2
    group

section up
variable {F L X₁ : Fld} {R : Rep n (Ol p)}

lemma up_img (d : LinearlyDisjointFromGalois F L X₁) (FL : F ≤ L) (hom : IsHom (Gal F) (red R)) (ker : ∀ g ∈ Gal F, g ∈ Gal X₁ → red R g = 1)
    (cX : cyc p ≤ X₁) {g : G} (hg : g ∈ Gal F ⊓ Gal (cyc p)) :
    ∃ h ∈ Gal L ⊓ Gal (cyc p), red R h = red R g := by
  obtain ⟨h, hh, m⟩ := d g hg.1
  have hF : h ∈ Gal F := Gal_anti FL hh
  have mF : h⁻¹ * g ∈ Gal F := mul_mem (inv_mem hF) hg.1
  refine ⟨h, ⟨hh, ?_⟩, ?_⟩
  · have hg2 : g ∈ Gal (cyc p) := hg.2
    have := mul_mem hg2 (inv_mem (Gal_anti cX m))
    simpa using this
  · have e : g = h * (h⁻¹ * g) := by group
    conv_rhs => rw [e]
    rw [hom _ hF _ mF, ker _ mF m, mul_one]

lemma big_L (d : LinearlyDisjointFromGalois F L X₁) (FL : F ≤ L) (hom : IsHom (Gal F) (red R)) (ker : ∀ g ∈ Gal F, g ∈ Gal X₁ → red R g = 1)
    (cX : cyc p ≤ X₁) (h : Big F (red R)) : Big L (red R) := by
  obtain ⟨a, b, c⟩ := h
  have im : red R '' (Gal L ⊓ Gal (cyc p) : Subgroup G) = red R '' (Gal F ⊓ Gal (cyc p) : Subgroup G) := by
    ext x
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g, ⟨Gal_anti FL hg.1, hg.2⟩, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨h, hh, e⟩ := up_img d FL hom ker cX hg
      exact ⟨h, hh, e⟩
  refine ⟨fun V hV => a V fun g hg v hv => ?_, im ▸ b, fun l2 z hz => FL (c l2 z hz)⟩
  obtain ⟨h, hh, e⟩ := up_img d FL hom ker cX hg
  rw [← e]
  exact hV h hh v hv

lemma big_projective_image_twist_extension (ψ : G → (Ol p)ˣ) (d : LinearlyDisjointFromGalois F L X₁) (FL : F ≤ L) (hom : IsHom (Gal F) (red R))
    (ker : ∀ g ∈ Gal F, g ∈ Gal X₁ → red R g = 1) (cX : cyc p ≤ X₁)
    (fx : ∀ g ∈ Gal F, ∃ μ : (kl p)ˣ, C.Fix p (μ • red R g).val)
    (sl : ∀ A : GL (Fin n) (kl p), C.Fix p A.val → A.val.det = 1 →
      ∃ g ∈ Gal F ⊓ Gal (cyc p), ∃ μ : (kl p)ˣ, (red R g).val = (μ : kl p) • A.val) :
    HasBigProjectiveRationalImage p L (red (TensorProductLifting.tw R ψ)) := by
  refine ⟨1, fun g hg => ?_, fun A fA dA => ?_⟩
  · obtain ⟨μ, hμ⟩ := fx g (Gal_anti FL hg)
    refine ⟨μ * (M.TwistedCountIntegrality.rU p (ψ g))⁻¹, ?_⟩
    have e : ((μ * (M.TwistedCountIntegrality.rU p (ψ g))⁻¹) • ((1 : GL (Fin n) (kl p))⁻¹ * red (TensorProductLifting.tw R ψ) g * 1)).val =
        (μ • red R g).val := by
      have u : (residue (Ol p) (ψ g : Ol p)) * (((M.TwistedCountIntegrality.rU p (ψ g))⁻¹ : (kl p)ˣ) : kl p) = 1 := by
        have : residue (Ol p) (ψ g : Ol p) = ((M.TwistedCountIntegrality.rU p (ψ g) : (kl p)ˣ) : kl p) := rfl
        rw [this]
        simp
      rw [inv_one, one_mul, mul_one, auxiliary_fact₃, auxiliary_fact₃, red_tw_val, smul_smul, Units.val_mul, mul_assoc, mul_comm (((M.TwistedCountIntegrality.rU p (ψ g))⁻¹ : (kl p)ˣ) : kl p), u, mul_one]
    rw [e]
    exact hμ
  · obtain ⟨g, hg, μ, e⟩ := sl A fA dA
    obtain ⟨h, hh, e'⟩ := up_img d FL hom ker cX hg
    refine ⟨h, hh, M.TwistedCountIntegrality.rU p (ψ h) * μ, ?_⟩
    have e2 : (1 * A * (1 : GL (Fin n) (kl p))⁻¹ : GL (Fin n) (kl p)) = A := by simp
    rw [red_tw_val, e', e, e2, smul_smul, Units.smul_def, Units.val_mul]
    rfl

end up
end DworkFamily.F.ChoiceOfFields
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.F.ChoiceOfFields
open PolarisedDeformation DworkFamily DworkFamily.InitialDataFieldChoice DworkFamily.GaloisDataAscent DworkFamily.ConjugationInvariance DworkFamily.ClearedFamilyPolarisation
set_option backward.isDefEq.respectTransparency false

structure RestrictedRepProperties (p : ℕ) [Fact p.Prime] {n : ℕ} (L : Fld) (R : Rep n (Ol p)) : Prop where
  rep : IsRep (Gal L) R
  pol : Pol (kp L) L (eps p) (gen R)
  pcr : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ L P R ∧ PadicHodge.D.dR n p L P R (eta p n)
  finI : AutomorphyLifting.HasFiniteInertiaImageAwayFromEll L R
  unrAe : AutomorphyLifting.UnrAe L R

theorem restricted_rep_properties_conj {p n : ℕ} [Fact p.Prime] {F L : Fld} [NumberField F] [IsCMField F] (FL : F ≤ L) (fL : Fd L)
    (X : GL (Fin n) (Ol p)) {r : Rep n (Ol p)} (rep : IsRep (Gal F) r) (pol : PolarisedDeformation.Pol (PolarisedDeformation.kp F) F (eps p) (gen r))
    (ae : ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram F P r)
    (fin : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P →
      ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Ine P ⊓ Gal F ⊓ Gal N, r g = 1)
    (cr : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ F P r ∧ PadicHodge.D.dR n p F P r (PolarisedDeformation.eta p n)) :
    RestrictedRepProperties p L (cj X r) := by
  have fd : FiniteDimensional ℚ L := fL.1.fd
  have fF : FiniteDimensional ℚ F := inferInstance
  refine ⟨isRep_repConj X (rep_mono (Gal_anti FL) rep), polarised_repConj X (pol_up FL fL pol), fun P hP pP => ?_, fun P hP pP => ?_, ?_⟩
  · obtain ⟨k, Fk, fk, ck⟩ := (cr P hP pP).1
    have := fk
    have fs : FiniteDimensional ℚ (k ⊔ L : Fld) := AutomorphyLiftingStatement.fd_sup fk fd
    have le1 : Gal (k ⊔ L : Fld) ≤ Gal F := Gal_anti (Fk.trans le_sup_left)
    refine ⟨⟨k ⊔ L, le_sup_right, fs, ?_⟩, ?_⟩
    · exact (FamilyDeRhamWeights.laws.res n p k (k ⊔ L) P r (cj X r) ⟨fk, hP, pP⟩ ⟨fs, hP, pP⟩
        (fun g hg => ⟨hg.1, Gal_anti le_sup_left hg.2⟩) (rep_mono (show loc k P ≤ Gal F from fun g hg => Gal_anti Fk hg.2) rep)
        (rep_mono (show loc (k ⊔ L) P ≤ Gal F from fun g hg => le1 hg.2) (isRep_repConj X rep)) (FamilyDeRhamWeights.iso_gen X _ _)).1 ck
    · exact (FamilyDeRhamWeights.laws.res n p F L P r (cj X r) ⟨fF, hP, pP⟩ ⟨fd, hP, pP⟩
        (fun g hg => ⟨hg.1, Gal_anti FL hg.2⟩) (rep_mono inf_le_right rep)
        (rep_mono (show loc L P ≤ Gal F from fun g hg => Gal_anti FL hg.2) (isRep_repConj X rep)) (FamilyDeRhamWeights.iso_gen X _ _)).2 _ (cr P hP pP).2
  · obtain ⟨N, fN, hN⟩ := fin P hP pP
    refine ⟨N, fN, fun g hg => ?_⟩
    have : r g = 1 := hN g ⟨⟨hg.1.1, Gal_anti FL hg.1.2⟩, hg.2⟩
    simp [cj, this]
  · obtain ⟨B, hB⟩ := ae
    exact ⟨B, fun P hP o => GaloisDataAscent.unramified_repConj X fun g hg => hB P hP o g ⟨hg.1, Gal_anti FL hg.2⟩⟩

structure Pre (e n u p l : ℕ) [Fact p.Prime] [Fact l.Prime] (jp : Qb →+* Ql p) (jl : Qb →+* Ql l)
    (ιp : Ql p ≃+* ℂ) (ιl : Ql l ≃+* ℂ) (Jp : Jac p jp) (Jl : Jac l jl)
    (Fp : Fam e n u p jp Jp) (Fl : Fam e n u l jl Jl) (L₀ : Fld) (c : Qb) (c₁ : Zb)
    (ψp : G → (Ol p)ˣ) (ψl : G → (Ol l)ˣ) (D₀ : Set (Ideal Zb)) (Bc : Finset ℕ) : Prop where
  par : Par e n u
  ep : e.Prime
  comp : ∀ x : Qb, ιl (jl x) = ιp (jp x)
  fd : Fd L₀
  k0 : K0 e n u ≤ L₀
  c0 : c ≠ 0
  const_mem_plusField : c ∈ kp L₀
  cz : (c₁ : Qb) = c
  cu : ∀ P : Ideal Zb, P.IsMaximal → Off Bc P → UnitAt P c
  cl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → UnitAt P c
  ψrp : IsRep (Gal L₀) (c1 ψp)
  ψrl : IsRep (Gal L₀) (c1 ψl)
  ψcd : ∀ s ∈ Gal (kp L₀), s ∉ Gal L₀ → ∀ g ∈ Gal L₀,
    eps l g ^ (e - n - 1) * (((ψl g : Ol l) : Ql l) * ((ψl (s * g * s⁻¹) : Ol l) : Ql l)) = 1
  psiConjugateDual : ∀ s ∈ Gal (kp L₀), s ∉ Gal L₀ → ∀ g ∈ Gal L₀,
    eps p g ^ (e - n - 1) * (((ψp g : Ol p) : Ql p) * ((ψp (s * g * s⁻¹) : Ol p) : Ql p)) = 1
  ψcmp : ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → (p : Zb) ∉ P → (l : Zb) ∉ P →
    Unram L₀ P (c1 ψp) ∧ Unram L₀ P (c1 ψl) ∧ ∀ φ, IsFrob L₀ P φ →
      ιp ((ψp φ⁻¹ : Ol p) : Ql p) = ιl ((ψl φ⁻¹ : Ol l) : Ql l)
  ψl1 : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris 1 l L₀ P (c1 ψl)
  wtW : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
    PadicHodge.D.dR n l L₀ P (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹) (eta l n)
  pl : p ≠ l
  pn : p ≠ n
  lN : ¬ l ∣ e
  l1N : l ≡ 1 [MOD e]
  pN : ¬ p ∣ e
  lsplit : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal L₀
  dv0 : IsSplitPlaceSetAwayFromEll l L₀ D₀
  two0 : Two D₀ ∅
  tyW : ∀ P ∈ D₀, TyG ιl L₀ P (Fl.R c 0) e
  ψD : ∀ P ∈ D₀, Unram L₀ P (c1 ψl)
  od : ∀ P ∈ D₀, orderOf (GaloisComparison.qq L₀ P : ZMod e) = n
  eD : ∀ P ∈ D₀, (e : Zb) ∉ P

variable {e n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
  {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {Jp : Jac p jp} {Jl : Jac l jl}
  {Fp : Fam e n u p jp Jp} {Fl : Fam e n u l jl Jl} {L₀ : Fld} {c : Qb} {c₁ : Zb}
  {ψp : G → (Ol p)ˣ} {ψl : G → (Ol l)ˣ} {D₀ : Set (Ideal Zb)} {Bc : Finset ℕ}

lemma one_chr {l : ℕ} [Fact l.Prime] {ψ : G → (Ol l)ˣ} {g : G} (h : c1 ψ g = 1) : (ψ g)⁻¹ = 1 := by
  rw [c1_one h, inv_one]

theorem exists_field_primeSwitchHypotheses (hQU : T.GrothendieckQuasiUnipotence) (hFl : PolarisedDeformation.K.Fl) (pre : Pre e n u p l jp jl ιp ιl Jp Jl Fp Fl L₀ c c₁ ψp ψl D₀ Bc)
    {R : Rep n (Ol p)} (hRU : ∀ L, L₀ ≤ L → Fd L → RestrictedRepProperties p L R) {X' : Fld} (fX : FiniteDimensional ℚ X')
    (gX : GalOver (kp L₀) X') {Cc : ℕ} (hC : Cc < l) :
    ∃ (L : Fld) (_ : NumberField L), FieldTower₃ L₀ L ∧ LinearlyDisjointFromGalois L₀ L X' ∧
      PrimeSwitchHypotheses e n u p l jp jl ιp ιl Jp Jl Fp Fl Cc L c R ψp ψl D₀ e := by
  have fL₀ := pre.fd
  have fd₀ : FiniteDimensional ℚ L₀ := fL₀.1.fd
  have nL₀ : NumberField L₀ := { to_charZero := inferInstance, to_finiteDimensional := fd₀ }
  have ep := pre.ep
  have lp : l.Prime := Fact.out
  have pp : p.Prime := Fact.out
  have cL₀ : c ∈ L₀ := fL₀.1.le pre.const_mem_plusField
  have rF₀ : IsRep (Gal L₀) (Fl.R c 0) := Fl.rep L₀ c 0 fd₀ pre.k0 cL₀ (zero_mem _) pre.c0
    (by rw [zero_pow ep.ne_zero]; exact pre.c0.symm)
  have rW₀ : IsRep (Gal L₀) (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹) := QuadraticStepLemmas.isRep_tw_inv rF₀ pre.ψrl
  obtain ⟨B₁, hB₁⟩ := pre.ψcmp
  obtain ⟨BD, hBD⟩ := pre.dv0.fin
  set B : Finset ℕ := insert l (insert e (insert p (Bc ∪ B₁ ∪ BD))) with hB
  have lB : l ∈ B := Finset.mem_insert_self _ _
  have eB : e ∈ B := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have pB : p ∈ B := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have cB : ∀ {x : ℕ}, x ∈ Bc ∪ B₁ ∪ BD → x ∈ B := fun h => Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  obtain ⟨L, tw, fL, dL, kD, kl, kU⟩ := top_d (l := l) hQU hFl (D := D₀) (B := B) fL₀ fX gX rW₀ rW₀ lB
    (fun P hP => ⟨pre.dv0.max P hP, fun o => hBD P hP fun t ht => o t (cB (Finset.mem_union_right _ ht)),
      pre.dv0.ne P hP⟩) pre.dv0.inv (q := e) ep.pos
  have le : L₀ ≤ L := mh1.le_of_fieldTower₃ tw
  have fd : FiniteDimensional ℚ L := fL.1.fd
  have nL : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := fd }
  have lk : kp L₀ ≤ kp L := BrauerDescentCMFields.maximalRealSubfield_mono₂ le
  have k0L : K0 e n u ≤ L := pre.k0.trans le
  have cL : c ∈ L := le cL₀
  have decL : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal L := fun P hm hl g hg => by
    have : g ∈ loc L₀ P := ⟨hg, pre.lsplit P hm hl hg⟩
    rw [← (kl P hm hl).2] at this
    exact this.2
  have eL : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc L P = loc L₀ P := fun P hm hl => (kl P hm hl).2
  have sD : ∀ P ∈ D₀, loc L₀ P ≤ Gal L := fun P hP g hg => by
    rw [← (kD P hP).2] at hg
    exact hg.2
  have ψI : ∀ P ∈ D₀, ∀ g ∈ Ine P ⊓ Gal L, (ψl g)⁻¹ = 1 := fun P hP g hg =>
    one_chr (pre.ψD P hP g ⟨hg.1, Gal_anti le hg.2⟩)
  obtain ⟨P₀, h0, -⟩ := id pre.two0
  have hP₀ := pre.dv0.max P₀ h0
  have := hP₀
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob L P₀
  have od : orderOf (GaloisComparison.qq L P₀ : ZMod e) = n := by
    rw [mh1.residueCard_eq_of_split₂ le hP₀ (sD P₀ h0)]
    exact pre.od P₀ h0
  obtain ⟨W', iW, dW⟩ := fermatFibre_conj_diagonal_on_cyclotomic Fl pre.par ep fd k0L cL pre.c0 (pre.eD P₀ h0) hφ od
  have unrW : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D₀ → (l : Zb) ∉ P →
      Unram L P (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹) := fun P hP nD nl x hx => by
    by_cases o : Off B P
    · have oc : Off Bc P := fun t ht => o t (cB (Finset.mem_union_left _ (Finset.mem_union_left _ ht)))
      have o1 : Off B₁ P := fun t ht => o t (cB (Finset.mem_union_left _ (Finset.mem_union_right _ ht)))
      have nP : (p : Zb) ∉ P := o p pB pp
      have nE : (e : Zb) ∉ P := o e eB ep
      have u1 : c₁ ∉ P := ClearedFamilyPolarisation.not_mem_of_unit (pre.cz ▸ pre.cu P hP oc)
      have e1 : (ψl x)⁻¹ = 1 := one_chr ((hB₁ P hP o1 nP nl).2.1 x ⟨hx.1, Gal_anti le hx.2⟩)
      rw [CharacterTwistImage.tw_one e1]
      exact unr_sc Fl (m := 1) (τ := 0) (τ₁ := 0) (c₁ := c₁) fd k0L cL (zero_mem _) one_pos (by simp [pre.cz]) (by simp) hP
        nl nE u1 (by
          rw [zero_pow ep.ne_zero, zero_sub]
          exact fun z => u1 (by simpa using z)) x hx
    · have hU : P ∈ RemainingBadPlaces l D₀ B := ⟨hP, o, nD, nl⟩
      have xl : x ∈ loc L P := ⟨Ine_le_Dec P hx.1, hx.2⟩
      refine one_of_diag (CharacterTwistImage.iso_tw (fun g => (ψl g)⁻¹) iW) hx.2 (fun a b h => ?_) ((kU P hU).2.2.2 x hx).2
      rw [CharacterTwistImage.tw_val, Matrix.smul_apply, dW x ⟨hx.2, (kU P hU).2.1 xl⟩ a b h, smul_zero]
  have hR := hRU L le fL
  refine ⟨L, nL, tw, dL, ?_⟩
  exact
    { par := pre.par
      comp := pre.comp
      fd := fL
      k0 := k0L
      c0 := pre.c0
      const_mem_plusField := lk pre.const_mem_plusField
      rep := hR.rep
      pol := hR.pol
      pcr := hR.pcr
      finI := hR.finI
      unrAe := hR.unrAe
      ψrp := BrauerDescentCMFields.isRep_mono (Gal_anti le) pre.ψrp
      ψrl := BrauerDescentCMFields.isRep_mono (Gal_anti le) pre.ψrl
      ψcd := fun s hs sn g hg => pre.ψcd s (Gal_anti lk hs) (fun m => sn (BrauerDescentCMFields.cm_key fL₀ fL le ⟨hs, m⟩)) g
        (Gal_anti le hg)
      psiConjugateDual := fun s hs sn g hg => pre.psiConjugateDual s (Gal_anti lk hs) (fun m => sn (BrauerDescentCMFields.cm_key fL₀ fL le ⟨hs, m⟩)) g
        (Gal_anti le hg)
      ψcmp := by
        refine ⟨B₁, fun P hm o hp hl => ?_⟩
        obtain ⟨a, b, e'⟩ := hB₁ P hm o hp hl
        refine ⟨BrauerDescentCMFields.unram_mono le a, BrauerDescentCMFields.unram_mono le b, fun φ hφ => ?_⟩
        have := hm
        obtain ⟨f, -, hf⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ le P
        obtain ⟨φ₀, h₀⟩ := exists_frob L₀ P
        rw [chr_frob le hm hφ h₀ hf pre.ψrp a, chr_frob le hm hφ h₀ hf pre.ψrl b]
        have := e' φ₀ h₀
        push_cast
        rw [map_pow, map_pow, this]
      ψl1 := fun P hm hl => cris_up fd (eL P hm hl) (pre.ψl1 P hm hl)
      wtW := fun P hm hl => deRham_of_loc_eq fd (eL P hm hl) (pre.wtW P hm hl)
      lC := hC
      pl := pre.pl
      pn := pre.pn
      lN := pre.lN
      l1N := pre.l1N
      pN := pre.pN
      lsplit := decL
      cl := pre.cl
      ep := ep
      eN := dvd_rfl
      dv0 := divisionPlaces_of_extension fL₀ fL le pre.dv0
      two0 := pre.two0
      tyW := fun P hP => CharacterTwistImage.galoisType_twist_of_split_extension le (sD P hP) (ψI P hP) (pre.tyW P hP)
      unrW := unrW }

end DworkFamily.F.ChoiceOfFields
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.F.ChoiceOfFields
open PolarisedDeformation DworkFamily DworkFamily.InitialDataFieldChoice DworkFamily.GaloisDataAscent DworkFamily.ConjugationInvariance DworkFamily.ClearedFamilyPolarisation
set_option backward.isDefEq.respectTransparency false

theorem pre_ex (h0 : Z.ExistsSplitPrime) (hPsi : Z.PsiEx) (hCh : TotallyRealModularity.ChebotarevDegreeOne₂) {e n u p : ℕ} [Fact p.Prime] {L₀ : Fld}
    {φ₀ : Qb →+* ℂ} {J : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l), Jac l j}
    {Fm : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (N u : ℕ), Par N n u → ¬ l ∣ N → Fam N n u l j (J l j)}
    {ιp : Ql p ≃+* ℂ} {R : Rep n (Ol p)} (hpar : Par e n u) (hp : ¬ p ∣ e) (ep : e.Prime) (hJ : PrimeOrderBound n < e)
    (pn : p ≠ n) (fL : Fd L₀) (k0 : K0 e n u ≤ L₀) (repL : IsRep (Gal L₀) R)
    {t : G} (ht : t ∈ Gal L₀) (h1 : ∀ z : Qb, z ^ e = 1 → t z = z ^ u) (C' : ℕ) (pC : p ≤ C') :
    ∃ (l : ℕ) (_ : Fact l.Prime) (ιl : Ql l ≃+* ℂ) (hl : ¬ l ∣ e) (c : Qb) (c₁ : Zb) (ψp : G → (Ol p)ˣ)
      (ψl : G → (Ol l)ˣ) (D₀ : Set (Ideal Zb)) (Bc : Finset ℕ), C' < l ∧
      Pre e n u p l (jOf ιp φ₀) (jOf ιl φ₀) ιp ιl (J p (jOf ιp φ₀)) (J l (jOf ιl φ₀))
        (Fm p (jOf ιp φ₀) e u hpar hp) (Fm l (jOf ιl φ₀) e u hpar hl) L₀ c c₁ ψp ψl D₀ Bc ∧
      ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ g ∈ Dec P ⊓ Gal L₀,
        red (TensorProductLifting.tw R ψp) g = 1 ∧ red ((Fm p (jOf ιp φ₀) e u hpar hp).R c 0) g = 1 := by
  have cm := fL.1
  have fd : FiniteDimensional ℚ L₀ := cm.fd
  have fdk : FiniteDimensional ℚ (kp L₀) := cm.tr.1
  have nL : NumberField L₀ := { to_charZero := inferInstance, to_finiteDimensional := fd }
  have nk : NumberField (kp L₀) := { to_charZero := inferInstance, to_finiteDimensional := fdk }
  obtain ⟨P₁, P₂, c', c0, hDm, hspl, hDe, ⟨Bd, hBd⟩, hDo, htwo, hs⟩ := seed_ex hCh fL hpar ep ht h1
  have ck0 : (c' : kp L₀) ≠ 0 := by exact_mod_cast c0
  have cq0 : ((c' : kp L₀) : Qb) ≠ 0 := fun e => ck0 (Subtype.ext e)
  have cm' : ((c' : kp L₀) : Qb) ∈ kp L₀ := (c' : kp L₀).2
  have cL : ((c' : kp L₀) : Qb) ∈ L₀ := cm.le cm'
  obtain ⟨Bc, hBc⟩ := PolarisedTypeConjugation.almost_unit c' c0
  obtain ⟨ψ, Bψ, hψ⟩ := hPsi e n u φ₀ J Fm L₀ ((c' : kp L₀) : Qb) (ConjugatePlacesOfPair L₀ P₁ P₂) hpar ep fL k0 cm' cq0
    (fun P hP => ⟨hDm P hP, hspl P hP⟩) hDe ⟨Bd, hBd⟩
  obtain ⟨ψrep, ψcd, -, ψcmp, -⟩ := hψ p ιp hp
  have sm := smooth_red_twist fd repL ψrep
  have repF : IsRep (Gal L₀) ((Fm p (jOf ιp φ₀) e u hpar hp).R ((c' : kp L₀) : Qb) 0) :=
    (Fm p (jOf ιp φ₀) e u hpar hp).rep L₀ _ 0 fd k0 cL (zero_mem _) cq0
      (by rw [zero_pow ep.ne_zero]; exact cq0.symm)
  obtain ⟨N₁, fN₁, hN₁⟩ := sm
  obtain ⟨N₂, fN₂, hN₂⟩ := th2.sm_red_of_isRep repF
  have fc : FiniteDimensional ℚ (cyc e) := AutomorphyLiftingStatement.fd_cyc ep.pos
  have fW : FiniteDimensional ℚ (L₀ ⊔ N₁ ⊔ N₂ ⊔ cyc e : Fld) := AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup fd fN₁) fN₂) fc
  obtain ⟨X₂, fX₂, leX₂, nX₂⟩ := exists_normal (L₀ ⊔ N₁ ⊔ N₂ ⊔ cyc e : Fld)
  have l1' : L₀ ≤ X₂ := (le_sup_left.trans (le_sup_left.trans le_sup_left)).trans leX₂
  have l2' : N₁ ≤ X₂ := (le_sup_right.trans (le_sup_left.trans le_sup_left)).trans leX₂
  have l3' : N₂ ≤ X₂ := (le_sup_right.trans le_sup_left).trans leX₂
  have l4' : cyc e ≤ X₂ := le_sup_right.trans leX₂
  obtain ⟨l, lp, Cl, hlX⟩ := h0 X₂ (C' + e + Bc.sup id + Bψ.sup id + Bd.sup id) fX₂
    ⟨bot_le, fun g _ h hh => nX₂ g h hh⟩
  have : Fact l.Prime := ⟨lp⟩
  obtain ⟨ιl⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
  have notin : ∀ {B : Finset ℕ}, B.sup id + 0 < l → l ∉ B := fun {B} hb m => by
    have := Finset.le_sup (f := id) m
    simp only [id] at this
    omega
  have lBc : l ∉ Bc := notin (by omega)
  have lBψ : l ∉ Bψ := notin (by omega)
  have lBd : l ∉ Bd := notin (by omega)
  have hl : ¬ l ∣ e := fun d => by
    have := Nat.le_of_dvd ep.pos d
    omega
  have l1 : l ≡ 1 [MOD e] := split_mod lp ep (by omega) fun P hP lP => (hlX P hP lP).trans (Gal_anti l4')
  have dl : ∀ P ∈ ConjugatePlacesOfPair L₀ P₁ P₂, (l : Zb) ∉ P := fun P hP lP => by
    have := hDm P hP
    have o := hBd P hP
    simp only [Off, not_forall, not_not] at o
    obtain ⟨t, tB, tp, tP⟩ := o
    exact lBd (CharactersWithLocalConditions.prime_unique (hDm P hP).ne_top tp lp tP lP ▸ tB)
  have unit : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → UnitAt P ((c' : kp L₀) : Qb) := fun P hP lP =>
    hBc P hP fun t tB tp tP => lBc (CharactersWithLocalConditions.prime_unique hP.ne_top tp lp tP lP ▸ tB)
  have decL : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal L₀ := fun P hP lP =>
    (hlX P hP lP).trans (Gal_anti l1')
  obtain ⟨lrep, lcd, lunr, lcmp, lwt⟩ := hψ l ιl hl
  obtain ⟨B₁, c1'⟩ := ψcmp l ιl hl
  obtain ⟨B₂, c2'⟩ := lcmp p ιp hp
  have wt := lwt lBψ hl l1 fun P hP lP => ⟨decL P hP lP, unit P hP lP⟩
  have comp : ∀ x : Qb, ιl (jOf ιl φ₀ x) = ιp (jOf ιp φ₀ x) := fun x => by simp [jOf]
  have npl : p ≠ l := fun e' => by omega
  have dinv : ∀ P ∈ ConjugatePlacesOfPair L₀ P₁ P₂, ∀ g ∈ Gal (kp L₀), g • P ∈ ConjugatePlacesOfPair L₀ P₁ P₂ := fun P hP g hg => smul_mem_Dset hP hg
  refine ⟨l, ‹_›, ιl, hl, ((c' : kp L₀) : Qb), algebraMap (𝓞 (kp L₀)) Zb c', ψ p ιp, ψ l ιl, ConjugatePlacesOfPair L₀ P₁ P₂, Bc, by omega, ?_,
    fun P hP lP g hg => ⟨hN₁ g hg.2 (Gal_anti l2' (hlX P hP lP hg.1)), hN₂ g hg.2 (Gal_anti l3' (hlX P hP lP hg.1))⟩⟩
  exact
    { par := hpar, ep := ep, comp := comp, fd := fL, k0 := k0, c0 := cq0, const_mem_plusField := cm', cz := rfl, cu := hBc, cl := unit
      ψrp := ψrep, ψrl := lrep, ψcd := lcd, psiConjugateDual := ψcd
      ψcmp := ⟨B₁ ∪ B₂, fun P hP o pP lP => by
        have a := c1' P hP (fun t ht => o t (Finset.mem_union_left _ ht)) pP lP
        have b := c2' P hP (fun t ht => o t (Finset.mem_union_right _ ht)) lP pP
        exact ⟨a.1, b.1, a.2⟩⟩
      ψl1 := fun P hP lP => (wt P hP lP).1, wtW := fun P hP lP => (wt P hP lP).2
      pl := npl, pn := pn, lN := hl, l1N := l1, pN := hp, lsplit := decL
      dv0 := ⟨hDm, hspl, dl, ⟨Bd, hBd⟩, dinv⟩, two0 := htwo
      tyW := fun P hP => by
        have := hDm P hP
        obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq ((c' : kp L₀) : Qb) ep.pos
        exact PolarisedTypeConjugation.galoisType_fermatFibre ep hpar _ ιl fd k0 (hDm P hP) (dl P hP) (hDe P hP) (fun z => hl (z ▸ dvd_rfl)) hJ cL cq0 hγ
          (coprime_residueCard ep (hDe P hP)) (hDo P hP) (hs P hP γ hγ)
      ψD := fun P hP => lunr P hP (dl P hP)
      od := hDo, eD := hDe }

end DworkFamily.F.ChoiceOfFields
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.F.ChoiceOfFields
open PolarisedDeformation DworkFamily DworkFamily.InitialDataFieldChoice DworkFamily.GaloisDataAscent DworkFamily.ConjugationInvariance DworkFamily.ClearedFamilyPolarisation
set_option backward.isDefEq.respectTransparency false

variable {e n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
  {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {Jp : Jac p jp} {Jl : Jac l jl}
  {Fp : Fam e n u p jp Jp} {Fl : Fam e n u l jl Jl} {L₀ L : Fld} {c : Qb}
  {ψp : G → (Ol p)ˣ} {ψl : G → (Ol l)ˣ} {D₀ : Set (Ideal Zb)}

theorem res_of (hOm : Z.ConjActsByNeg) (hPolM : Z.MatrixPolarisationOfTraces) {Cc f : ℕ} [NumberField L] {R : Rep n (Ol p)}
    (sw : PrimeSwitchHypotheses e n u p l jp jl ιp ιl Jp Jl Fp Fl Cc L c R ψp ψl D₀ e) (le : L₀ ≤ L)
    (pf : p ^ f ≡ 1 [MOD e]) (pfn : ¬ p ^ f ≡ 1 [MOD n]) (p2 : p ≠ 2) (np : n < p) (ne1 : n + 1 ≤ e)
    (fix : ∃ (ρ₀ : Rep n (kl p)) (χ : G → (kl p)ˣ), IsHom (Gal L) ρ₀ ∧ (∀ g ∈ Gal L, C.Fix p (ρ₀ g).val) ∧
      ∀ g ∈ Gal L, (red R g).val = (χ g : kl p) • (ρ₀ g).val)
    (irr : Irr (Gal L) (red R)) (big : HasBigProjectiveRationalImage p L (red (TensorProductLifting.tw R ψp))) (exists_not_fix_cyclotomic : ∃ g ∈ Gal L, g ∉ Gal (cyc e))
    (atl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ g ∈ Dec P ⊓ Gal L₀,
      red (TensorProductLifting.tw R ψp) g = 1 ∧ red (Fp.R c 0) g = 1)
    {Y : Fld} (fY : FiniteDimensional ℚ Y) (gY : GalOver ⊥ Y) (lY : L ≤ Y) :
    ResidualMatchFqHypotheses e n u p f l Fp Fl L c (red (TensorProductLifting.tw R ψp)) Y := by
  have fL := sw.fd
  have fd : FiniteDimensional ℚ L := fL.1.fd
  have ψhom := hf.c1_hom sw.ψrp
  have hom : IsHom (Gal L) (red (TensorProductLifting.tw R ψp)) := hom_tw sw.rep.1 ψhom
  have irrρ : Irr (Gal L) (red (TensorProductLifting.tw R ψp)) := irr_tw _ irr
  have n1 : 1 ≤ n := sw.par.np.pos
  obtain ⟨ρ₀, χ, a, b, c'⟩ := fix
  have rho : ResidualRepHypotheses e n p L (red (TensorProductLifting.tw R ψp)) := ⟨hom, smooth_red_twist fd sw.rep sw.ψrp,
    ⟨ρ₀, fun g => M.TwistedCountIntegrality.rU p (ψp g) * χ g, a, b, fun g hg => by
      rw [red_tw_val, c' g hg, smul_smul]
      rfl⟩, irrρ,
    hPolM p n e L _ fL hom irrρ (pol_tr ne1 n1 ψhom sw.pol sw.psiConjugateDual)⟩
  exact { par := sw.par, pl := sw.pl, pN := sw.pN, lN := sw.lN, pf := pf, l1 := sw.l1N, pfn := pfn, p2 := p2
          fd := fL, k0 := sw.k0, om := hOm L e n u fL sw.par sw.ep sw.k0, const_mem_plusField := sw.const_mem_plusField, c0 := sw.c0
          rho := rho, big := big, exists_not_fix_cyclotomic := exists_not_fix_cyclotomic, np := np
          atl := fun P hP lP => ⟨sw.cl P hP lP, fun x hx => sw.lsplit P hP lP hx.1, fun g hg => by
            have m : g ∈ Dec P ⊓ Gal L₀ := ⟨hg.1, Gal_anti le hg.2⟩
            exact ⟨⟨1, by rw [(atl P hP lP g m).1]; simp⟩, ⟨1, by rw [(atl P hP lP g m).2]; simp⟩⟩⟩
          fY := fY, gY := gY, lY := lY }

lemma not_cyc {e n u : ℕ} (ep : e.Prime) (hu : orderOf (u : ZMod e) = n) (np : n.Prime) {t : G}
    (h1 : ∀ z : Qb, z ^ e = 1 → t z = z ^ u) : t ∉ Gal (cyc e) := fun m => by
  obtain ⟨ζ, hζ⟩ := SolubleExtensionTower.ex_prim ep
  have a : t ζ = ζ := mem_Gal.1 m ζ (IntermediateField.subset_adjoin ℚ _ hζ.pow_eq_one)
  rw [h1 ζ hζ.pow_eq_one] at a
  have a4 : ζ ^ (u % e) = ζ ^ (1 % e) := by
    rw [← pow_eq_pow_mod _ hζ.pow_eq_one, ← pow_eq_pow_mod _ hζ.pow_eq_one, pow_one]
    exact a
  have a5 := hζ.pow_inj (Nat.mod_lt _ ep.pos) (Nat.mod_lt _ ep.pos) a4
  have a6 : (u : ZMod e) = ((1 : ℕ) : ZMod e) := (ZMod.natCast_eq_natCast_iff' _ _ _).2 a5
  rw [a6, Nat.cast_one, orderOf_one] at hu
  exact np.one_lt.ne hu

lemma sup_gal {A B : Fld} (a : GalOver ⊥ A) (b : GalOver ⊥ B) : GalOver ⊥ (A ⊔ B) :=
  ⟨bot_le, fun g hg h hh => by
    obtain ⟨h1, h2⟩ := mem_Gal_sup.1 hh
    exact mem_Gal_sup.2 ⟨a.2 g hg h h1, b.2 g hg h h2⟩⟩

theorem after_L0 (h0 : Z.ExistsSplitPrime) (hPsi : Z.PsiEx) (hCh : TotallyRealModularity.ChebotarevDegreeOne₂) (hOm : Z.ConjActsByNeg) (hPolM : Z.MatrixPolarisationOfTraces) (hQU : T.GrothendieckQuasiUnipotence)
    (hFl : PolarisedDeformation.K.Fl) (hBigImageDisjointExtension : BigImageDisjointExtension) (hBW : T.InducedRepIrreducibleAdequate) {f : ℕ} {F X₁ : Fld}
    {φ₀ : Qb →+* ℂ} {J : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l), Jac l j}
    {Fm : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (N u : ℕ), Par N n u → ¬ l ∣ N → Fam N n u l j (J l j)}
    {R : Rep n (Ol p)} (hpar : Par e n u) (hp : ¬ p ∣ e) (ep : e.Prime) (hJ : PrimeOrderBound n < e) (ne1 : n + 1 ≤ e)
    (pn : p ≠ n) (fL : Fd L₀) (k0 : K0 e n u ≤ L₀)
    (hRU : ∀ L, L₀ ≤ L → Fd L → RestrictedRepProperties p L R)
    (FL₀ : F ≤ L₀) (dF : LinearlyDisjointFromGalois F L₀ X₁) (fX₁ : FiniteDimensional ℚ X₁)
    (hom : IsHom (Gal F) (red R)) (ker : ∀ g ∈ Gal F, g ∈ Gal X₁ → red R g = 1) (cX : cyc p ≤ X₁)
    (fx : ∀ g ∈ Gal F, ∃ μ : (kl p)ˣ, C.Fix p (μ • red R g).val)
    (sl : ∀ A : GL (Fin n) (kl p), C.Fix p A.val → A.val.det = 1 →
      ∃ g ∈ Gal F ⊓ Gal (cyc p), ∃ μ : (kl p)ˣ, (red R g).val = (μ : kl p) • A.val)
    (fix : ∃ (ρ₀ : Rep n (kl p)) (χ : G → (kl p)ˣ), IsHom (Gal F) ρ₀ ∧ (∀ g ∈ Gal F, C.Fix p (ρ₀ g).val) ∧
      ∀ g ∈ Gal F, (red R g).val = (χ g : kl p) • (ρ₀ g).val)
    (bigF : Big F (red R))
    {t : G} (ht : t ∈ Gal L₀) (h1 : ∀ z : Qb, z ^ e = 1 → t z = z ^ u)
    (pf : p ^ f ≡ 1 [MOD e]) (pfn : ¬ p ^ f ≡ 1 [MOD n]) (p2 : p ≠ 2) (np : n < p)
    {Cc : ℕ} (C' : ℕ) (pC : p ≤ C') (CC : Cc ≤ C') (nC : 2 * n + 1 ≤ C') :
    ∃ (L : Fld) (_ : NumberField L) (l : ℕ) (_ : Fact l.Prime) (ιl : Ql l ≃+* ℂ) (hl : ¬ l ∣ e) (c : Qb)
      (ψp : G → (Ol p)ˣ) (ψl : G → (Ol l)ˣ) (D₀ : Set (Ideal Zb)) (Y : Fld), FieldTower₃ L₀ L ∧ C' < l ∧
      ResidualMatchFqHypotheses e n u p f l (Fm p (jOf ιp φ₀) e u hpar hp) (Fm l (jOf ιl φ₀) e u hpar hl) L c
        (red (TensorProductLifting.tw R ψp)) Y ∧
      PrimeSwitchHypotheses e n u p l (jOf ιp φ₀) (jOf ιl φ₀) ιp ιl (J p (jOf ιp φ₀)) (J l (jOf ιl φ₀))
        (Fm p (jOf ιp φ₀) e u hpar hp) (Fm l (jOf ιl φ₀) e u hpar hl) Cc L c R ψp ψl D₀ e ∧
      ∀ K', L ≤ K' → LinearlyDisjointFromGalois L K' Y → Big K' (red R) ∧
        Big K' (red (TensorProductLifting.tw ((Fm l (jOf ιl φ₀) e u hpar hl).R c 0) fun g => (ψl g)⁻¹)) := by
  have cm := fL.1
  have fd₀ : FiniteDimensional ℚ L₀ := cm.fd
  have repL₀ := (hRU L₀ le_rfl fL).rep
  obtain ⟨l, fl, ιl, hl, c, c₁, ψp, ψl, D₀, Bc, lC, pre, atl⟩ := pre_ex (J := J) (Fm := Fm) (ιp := ιp) (φ₀ := φ₀)
    h0 hPsi hCh hpar hp ep hJ pn fL k0 repL₀ ht h1 C' pC
  have fc : FiniteDimensional ℚ (cyc e) := AutomorphyLiftingStatement.fd_cyc ep.pos
  have fS : FiniteDimensional ℚ (X₁ ⊔ L₀ ⊔ cyc e : Fld) := AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup fX₁ fd₀) fc
  obtain ⟨X', fX', leX', nX'⟩ := exists_normal (X₁ ⊔ L₀ ⊔ cyc e : Fld)
  have gX' : GalOver (kp L₀) X' := ⟨cm.le.trans ((le_sup_right.trans le_sup_left).trans leX'),
    fun g _ h hh => nX' g h hh⟩
  obtain ⟨L, nL, tw, dL, sw⟩ := exists_field_primeSwitchHypotheses hQU hFl pre hRU fX' gX' (lt_of_le_of_lt CC lC)
  have le : L₀ ≤ L := mh1.le_of_fieldTower₃ tw
  have fLL := sw.fd
  have fd : FiniteDimensional ℚ L := fLL.1.fd
  have FL : F ≤ L := FL₀.trans le
  have dFL : LinearlyDisjointFromGalois F L X₁ := disj_tr dF fun g hg => by
    obtain ⟨h, hh, m⟩ := dL g hg
    exact ⟨h, hh, Gal_anti (le_sup_left.trans (le_sup_left.trans leX')) m⟩
  have bigL := big_L dFL FL hom ker cX bigF
  have psL := big_projective_image_twist_extension ψp dFL FL hom ker cX fx sl
  have irrL : Irr (Gal L) (red R) := irr_mono inf_le_left bigL.1
  have gc : ∃ g ∈ Gal L, g ∉ Gal (cyc e) := by
    obtain ⟨h, hh, m⟩ := dL t ht
    refine ⟨h, hh, fun z => not_cyc ep hpar.ord hpar.np h1 ?_⟩
    have m' : h⁻¹ * t ∈ Gal (cyc e) := Gal_anti (le_sup_right.trans leX') m
    simpa using mul_mem z m'
  have fixL : ∃ (ρ₀ : Rep n (kl p)) (χ : G → (kl p)ˣ), IsHom (Gal L) ρ₀ ∧ (∀ g ∈ Gal L, C.Fix p (ρ₀ g).val) ∧
      ∀ g ∈ Gal L, (red R g).val = (χ g : kl p) • (ρ₀ g).val := by
    obtain ⟨ρ₀, χ, a, b, c'⟩ := fix
    exact ⟨ρ₀, χ, fun x hx y hy => a x (Gal_anti FL hx) y (Gal_anti FL hy), fun g hg => b g (Gal_anti FL hg),
      fun g hg => c' g (Gal_anti FL hg)⟩
  have cL : c ∈ L := fLL.1.le sw.const_mem_plusField
  have ep' := ep
  have rF : IsRep (Gal L) ((Fm l (jOf ιl φ₀) e u hpar hl).R c 0) := (Fm l (jOf ιl φ₀) e u hpar hl).rep L c 0 fd sw.k0 cL
    (zero_mem _) sw.c0 (by rw [zero_pow ep.ne_zero]; exact sw.c0.symm)
  have rW : IsRep (Gal L) (TensorProductLifting.tw ((Fm l (jOf ιl φ₀) e u hpar hl).R c 0) fun g => (ψl g)⁻¹) := QuadraticStepLemmas.isRep_tw_inv rF sw.ψrl
  obtain ⟨P₀, hP₀, -⟩ := id sw.two0
  have bigW := hBW e n u l _ ιl _ (Fm l (jOf ιl φ₀) e u hpar hl) L c (fun g => (ψl g)⁻¹) D₀ sw.par sw.ep sw.l1N (by omega) fLL
    sw.k0 sw.const_mem_plusField sw.c0 sw.dv0 ⟨P₀, hP₀⟩ sw.tyW (TensorProductLifting.isRep_diagonalCharacters_iff.2 fun _ => WeilDeligneTheory.A.isWeilCharacter_inv (TensorProductLifting.isRep_diagonalCharacters_iff.1 sw.ψrl 0)) sw.lsplit
  obtain ⟨XR, fR, gR, lR, hXR⟩ := hBigImageDisjointExtension p n L R fLL sw.rep bigL
  obtain ⟨XW, fW, gW, lW, hXW⟩ := hBigImageDisjointExtension l n L _ fLL rW bigW
  refine ⟨L, nL, l, fl, ιl, hl, c, ψp, ψl, D₀, XR ⊔ XW, tw, lC, ?_, sw, fun K' a b =>
    ⟨hXR _ K' le_sup_left a b, hXW _ K' le_sup_right a b⟩⟩
  exact res_of hOm hPolM sw le pf pfn p2 np ne1 fixL irrL psL gc atl (AutomorphyLiftingStatement.fd_sup fR fW) (sup_gal gR gW) (lR.trans le_sup_left)

end DworkFamily.F.ChoiceOfFields
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.F.FZ
open PolarisedDeformation DworkFamily DworkFamily.ReductionRationality

section frob
variable {K : Type} [Field K] {n p : ℕ} [ExpChar K p]

lemma frobenius_iterate_val_apply (f : ℕ) (x : GL (Fin n) K) (i j : Fin n) : ((FrobeniusGL₃ K n p)^[f] x).val i j = x.val i j ^ p ^ f := by
  induction f generalizing x with
  | zero => simp
  | succ f ih =>
    rw [Function.iterate_succ_apply', Fz_val, ih, ← pow_mul, pow_succ]

lemma irreducible_frobenius_iterate [IsAlgClosed K] (hp : 0 < p) {H : Subgroup G} {r : Rep n K} (f : ℕ) (h : Irr H r) :
    Irr H (fun g => (FrobeniusGL₃ K n p)^[f] (r g)) := by
  induction f with
  | zero => simpa using h
  | succ f ih =>
    have := irr_fz (p := p) hp ih
    simpa only [Function.iterate_succ_apply'] using this

variable (K n p) in
def QFrobeniusGL (f : ℕ) : GL (Fin n) K →* GL (Fin n) K := Matrix.GeneralLinearGroup.map (iterateFrobenius K p f)

lemma Fq_val_apply (f : ℕ) (x : GL (Fin n) K) (i j : Fin n) : (QFrobeniusGL K n p f x).val i j = x.val i j ^ p ^ f := by
  simp [QFrobeniusGL, iterateFrobenius_def]

lemma Fq_eq_iterate_Fz (f : ℕ) (x : GL (Fin n) K) : QFrobeniusGL K n p f x = (FrobeniusGL₃ K n p)^[f] x := by
  ext i j
  rw [Fq_val_apply, frobenius_iterate_val_apply]

lemma kind_qFrobeniusGL (f : ℕ) : LarsenPink.Kind (p ^ f) (QFrobeniusGL K n p f) := Or.inl fun g => by
  ext i j
  simp [Fq_val_apply]

lemma lang_q [IsAlgClosed K] [CharP K p] {H : Subgroup G} {r : Rep n K} (hp : p.Prime) {f : ℕ} (f0 : 0 < f)
    (ho : ∀ c : Kˣ, IsOfFinOrder c) (W : GL (Fin n) K) (h : ∀ g ∈ H, QFrobeniusGL K n p f (r g) = W * r g * W⁻¹) :
    ∃ Z : GL (Fin n) K, ∀ g ∈ H, QFrobeniusGL K n p f (Z * r g * Z⁻¹) = Z * r g * Z⁻¹ := by
  obtain ⟨Y, hY⟩ := LarsenPink.lang n p f K (QFrobeniusGL K n p f) hp f0 ho (kind_qFrobeniusGL f) W⁻¹
  have hW : W = QFrobeniusGL K n p f Y * Y⁻¹ := by
    rw [← inv_inj, hY]; group
  refine ⟨Y⁻¹, fun g hg => ?_⟩
  simp only [map_mul, map_inv, h g hg, hW]
  group

end frob

variable {n p : ℕ} [Fact p.Prime]

theorem rat_q {K : Fld} {r : Rep n (Ol p)} {f : ℕ} (f0 : 0 < f) (hh : IsHom (Gal K) (red r)) (hi : Irr (Gal K) (red r))
    (tr : ∀ g ∈ Gal K, (red r g).val.trace ^ p ^ f = (red r g).val.trace) :
    ∃ X : GL (Fin n) (Ol p), ∀ g ∈ Gal K, C.Fix (p ^ f) (red (cj X r) g).val := by
  rcases Nat.eq_zero_or_pos n with rfl | hm
  · exact ⟨1, fun g _ i => i.elim0⟩
  have : Nonempty (Fin n) := ⟨⟨0, hm⟩⟩
  have : ExpChar (kl p) p := ExpChar.prime Fact.out
  have : CharP (kl p) p := AutomorphicRepresentationsGL.LB.char_kl
  obtain ⟨W, hW⟩ := brauer_nesbitt (r := red r) (r' := fun g => QFrobeniusGL (kl p) n p f (red r g)) hm hh
    (fun a ha b hb => by simp only [hh a ha b hb, map_mul])
    hi (by simpa only [Fq_eq_iterate_Fz] using irreducible_frobenius_iterate (Fact.out : p.Prime).pos f hi) fun g hg => by
      have e : (QFrobeniusGL (kl p) n p f (red r g)).val.trace = (red r g).val.trace ^ p ^ f := by
        simp only [QFrobeniusGL, tr_map, iterateFrobenius_def]
      simp only [e, tr g hg]
  obtain ⟨Z, hZ⟩ := lang_q (Fact.out : p.Prime) f0 DworkFamily.M.MonodromyDecompositionGroup.fo W hW
  obtain ⟨X, rfl⟩ := PolarisedDeformation.th2.gl_lift Z
  refine ⟨X, fun g hg i j => ?_⟩
  rw [LocalLiftingRing.red_conjRep₂]
  have := congrArg (fun u : GL (Fin n) (kl p) => u.val i j) (hZ g hg)
  simp only [Fq_val_apply] at this
  exact this

section nums
variable {e u : ℕ} [Fact e.Prime]

lemma no_neg (e2 : e ≠ 2) {n p : ℕ} {u : ℕ} (fo : Odd (orderOf (p : ZMod e))) (no : Odd n) (hu : orderOf (u : ZMod e) = n)
    (a b : ℕ) : (p : ZMod e) ^ a * (u : ZMod e) ^ b ≠ -1 := fun h => by
  set f := orderOf (p : ZMod e) with hfd
  have h1 : (p : ZMod e) ^ f = 1 := pow_orderOf_eq_one _
  have h2 : (u : ZMod e) ^ n = 1 := hu ▸ pow_orderOf_eq_one _
  have e1 := congrArg (· ^ (f * n)) h
  simp only [mul_pow] at e1
  have a1 : ((p : ZMod e) ^ a) ^ (f * n) = 1 := by
    rw [← pow_mul, show a * (f * n) = f * (a * n) by ring, pow_mul, h1, one_pow]
  have a2 : ((u : ZMod e) ^ b) ^ (f * n) = 1 := by
    rw [← pow_mul, show b * (f * n) = n * (b * f) by ring, pow_mul, h2, one_pow]
  rw [a1, a2, one_mul, (fo.mul no).neg_one_pow] at e1
  have : Fact (2 < e) := ⟨by
    have := (Fact.out : e.Prime).two_le
    omega⟩
  exact ZMod.neg_one_ne_one e1.symm

lemma no_meet {n p : ℕ} {u : ℕ} (c : Nat.Coprime (orderOf (p : ZMod e)) n) (hu : orderOf (u : ZMod e) = n) (a b : ℕ)
    (h : (p : ZMod e) ^ a = (u : ZMod e) ^ b) : (p : ZMod e) ^ a = 1 := by
  set f := orderOf (p : ZMod e) with hfd
  have h1 : (p : ZMod e) ^ f = 1 := pow_orderOf_eq_one _
  have h2 : (u : ZMod e) ^ n = 1 := hu ▸ pow_orderOf_eq_one _
  have d1 : orderOf ((p : ZMod e) ^ a) ∣ f := orderOf_dvd_of_pow_eq_one (by
    rw [← pow_mul, mul_comm, pow_mul, h1, one_pow])
  have d2 : orderOf ((p : ZMod e) ^ a) ∣ n := orderOf_dvd_of_pow_eq_one (by
    rw [h, ← pow_mul, mul_comm, pow_mul, h2, one_pow])
  have := Nat.dvd_gcd d1 d2
  rw [c] at this
  exact orderOf_eq_one_iff.1 (Nat.dvd_one.1 this)

end nums
end DworkFamily.F.FZ
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.F.FZ
open PolarisedDeformation DworkFamily DworkFamily.InitialDataFieldChoice DworkFamily.GaloisDataAscent DworkFamily.ConjugationInvariance DworkFamily.ClearedFamilyPolarisation DworkFamily.F.ChoiceOfFields
set_option backward.isDefEq.respectTransparency false

variable {e n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
  {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {Jp : Jac p jp} {Jl : Jac l jl}
  {Fp : Fam e n u p jp Jp} {Fl : Fam e n u l jl Jl} {L₀ L : Fld} {c : Qb}
  {ψp : G → (Ol p)ˣ} {ψl : G → (Ol l)ˣ} {D₀ : Set (Ideal Zb)}

theorem res_of (hOm : Z.ConjActsByNeg) (hPolM : Z.MatrixPolarisationOfTraces) {Cc f : ℕ} [NumberField L] {R : Rep n (Ol p)}
    (sw : PrimeSwitchHypotheses e n u p l jp jl ιp ιl Jp Jl Fp Fl Cc L c R ψp ψl D₀ e) (le : L₀ ≤ L)
    (pf : p ^ f ≡ 1 [MOD e]) (pfn : ¬ p ^ f ≡ 1 [MOD n]) (p2 : p ≠ 2) (np : n < p) (ne1 : n + 1 ≤ e)
    (fix : ∀ g ∈ Gal L, C.Fix (p ^ f) (red R g).val)
    (irr : Irr (Gal L) (red R))
    (atl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ g ∈ Dec P ⊓ Gal L₀,
      red (TensorProductLifting.tw R ψp) g = 1 ∧ red (Fp.R c 0) g = 1)
    {Y : Fld} (fY : FiniteDimensional ℚ Y) (gY : GalOver ⊥ Y) (lY : L ≤ Y) :
    ResHg e n u p f l Fp Fl L c (red (TensorProductLifting.tw R ψp)) Y := by
  have fL := sw.fd
  have fd : FiniteDimensional ℚ L := fL.1.fd
  have ψhom := hf.c1_hom sw.ψrp
  have hom : IsHom (Gal L) (red (TensorProductLifting.tw R ψp)) := hom_tw sw.rep.1 ψhom
  have irrρ : Irr (Gal L) (red (TensorProductLifting.tw R ψp)) := irr_tw _ irr
  have n1 : 1 ≤ n := sw.par.np.pos
  have rho : ResidualRepHypothesesFq e n p (p ^ f) L (red (TensorProductLifting.tw R ψp)) := ⟨hom, smooth_red_twist fd sw.rep sw.ψrp,
    ⟨red R, fun g => M.TwistedCountIntegrality.rU p (ψp g), QuadraticStepLemmas.hom_red sw.rep, fix, fun g hg => by
      rw [red_tw_val]
      rfl⟩, irrρ,
    hPolM p n e L _ fL hom irrρ (pol_tr ne1 n1 ψhom sw.pol sw.psiConjugateDual)⟩
  exact { par := sw.par, pl := sw.pl, pN := sw.pN, lN := sw.lN, pf := pf, l1 := sw.l1N, pfn := pfn, p2 := p2
          np := np, fd := fL, k0 := sw.k0, om := hOm L e n u fL sw.par sw.ep sw.k0, const_mem_plusField := sw.const_mem_plusField, c0 := sw.c0
          rho := rho
          atl := fun P hP lP => ⟨sw.cl P hP lP, fun x hx => sw.lsplit P hP lP hx.1, fun g hg => by
            have m : g ∈ Dec P ⊓ Gal L₀ := ⟨hg.1, Gal_anti le hg.2⟩
            exact ⟨⟨1, by rw [(atl P hP lP g m).1]; simp⟩, ⟨1, by rw [(atl P hP lP g m).2]; simp⟩⟩⟩
          fY := fY, gY := gY, lY := lY }

theorem after_L0 (h0 : Z.ExistsSplitPrime) (hPsi : Z.PsiEx) (hCh : TotallyRealModularity.ChebotarevDegreeOne₂) (hOm : Z.ConjActsByNeg) (hPolM : Z.MatrixPolarisationOfTraces) (hQU : T.GrothendieckQuasiUnipotence)
    (hFl : PolarisedDeformation.K.Fl) (hBigImageDisjointExtension : BigImageDisjointExtension) (hBW : T.InducedRepIrreducibleAdequate) {f : ℕ} {F X₁ : Fld}
    {φ₀ : Qb →+* ℂ} {J : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l), Jac l j}
    {Fm : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (N u : ℕ), Par N n u → ¬ l ∣ N → Fam N n u l j (J l j)}
    {R : Rep n (Ol p)} (hpar : Par e n u) (hp : ¬ p ∣ e) (ep : e.Prime) (hJ : PrimeOrderBound n < e) (ne1 : n + 1 ≤ e)
    (pn : p ≠ n) (fL : Fd L₀) (k0 : K0 e n u ≤ L₀)
    (hRU : ∀ L, L₀ ≤ L → Fd L → RestrictedRepProperties p L R)
    (FL₀ : F ≤ L₀) (dF : LinearlyDisjointFromGalois F L₀ X₁) (fX₁ : FiniteDimensional ℚ X₁)
    (hom : IsHom (Gal F) (red R)) (ker : ∀ g ∈ Gal F, g ∈ Gal X₁ → red R g = 1) (cX : cyc p ≤ X₁)
    (fix : ∀ g ∈ Gal F, C.Fix (p ^ f) (red R g).val)
    (bigF : Big F (red R))
    {t : G} (ht : t ∈ Gal L₀) (h1 : ∀ z : Qb, z ^ e = 1 → t z = z ^ u)
    (pf : p ^ f ≡ 1 [MOD e]) (pfn : ¬ p ^ f ≡ 1 [MOD n]) (p2 : p ≠ 2) (np : n < p)
    {Cc : ℕ} (C' : ℕ) (pC : p ≤ C') (CC : Cc ≤ C') (nC : 2 * n + 1 ≤ C') :
    ∃ (L : Fld) (_ : NumberField L) (l : ℕ) (_ : Fact l.Prime) (ιl : Ql l ≃+* ℂ) (hl : ¬ l ∣ e) (c : Qb)
      (ψp : G → (Ol p)ˣ) (ψl : G → (Ol l)ˣ) (D₀ : Set (Ideal Zb)) (Y : Fld), FieldTower₃ L₀ L ∧ C' < l ∧
      ResHg e n u p f l (Fm p (jOf ιp φ₀) e u hpar hp) (Fm l (jOf ιl φ₀) e u hpar hl) L c
        (red (TensorProductLifting.tw R ψp)) Y ∧
      PrimeSwitchHypotheses e n u p l (jOf ιp φ₀) (jOf ιl φ₀) ιp ιl (J p (jOf ιp φ₀)) (J l (jOf ιl φ₀))
        (Fm p (jOf ιp φ₀) e u hpar hp) (Fm l (jOf ιl φ₀) e u hpar hl) Cc L c R ψp ψl D₀ e ∧
      ∀ K', L ≤ K' → LinearlyDisjointFromGalois L K' Y → Big K' (red R) ∧
        Big K' (red (TensorProductLifting.tw ((Fm l (jOf ιl φ₀) e u hpar hl).R c 0) fun g => (ψl g)⁻¹)) := by
  have cm := fL.1
  have fd₀ : FiniteDimensional ℚ L₀ := cm.fd
  have repL₀ := (hRU L₀ le_rfl fL).rep
  obtain ⟨l, fl, ιl, hl, c, c₁, ψp, ψl, D₀, Bc, lC, pre, atl⟩ := pre_ex (J := J) (Fm := Fm) (ιp := ιp) (φ₀ := φ₀)
    h0 hPsi hCh hpar hp ep hJ pn fL k0 repL₀ ht h1 C' pC
  have fc : FiniteDimensional ℚ (cyc e) := AutomorphyLiftingStatement.fd_cyc ep.pos
  have fS : FiniteDimensional ℚ (X₁ ⊔ L₀ ⊔ cyc e : Fld) := AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup fX₁ fd₀) fc
  obtain ⟨X', fX', leX', nX'⟩ := exists_normal (X₁ ⊔ L₀ ⊔ cyc e : Fld)
  have gX' : GalOver (kp L₀) X' := ⟨cm.le.trans ((le_sup_right.trans le_sup_left).trans leX'),
    fun g _ h hh => nX' g h hh⟩
  obtain ⟨L, nL, tw, dL, sw⟩ := exists_field_primeSwitchHypotheses hQU hFl pre hRU fX' gX' (lt_of_le_of_lt CC lC)
  have le : L₀ ≤ L := mh1.le_of_fieldTower₃ tw
  have fLL := sw.fd
  have fd : FiniteDimensional ℚ L := fLL.1.fd
  have FL : F ≤ L := FL₀.trans le
  have dFL : LinearlyDisjointFromGalois F L X₁ := disj_tr dF fun g hg => by
    obtain ⟨h, hh, m⟩ := dL g hg
    exact ⟨h, hh, Gal_anti (le_sup_left.trans (le_sup_left.trans leX')) m⟩
  have bigL := big_L dFL FL hom ker cX bigF
  have irrL : Irr (Gal L) (red R) := irr_mono inf_le_left bigL.1
  have fixL : ∀ g ∈ Gal L, C.Fix (p ^ f) (red R g).val := fun g hg => fix g (Gal_anti FL hg)
  have cL : c ∈ L := fLL.1.le sw.const_mem_plusField
  have ep' := ep
  have rF : IsRep (Gal L) ((Fm l (jOf ιl φ₀) e u hpar hl).R c 0) := (Fm l (jOf ιl φ₀) e u hpar hl).rep L c 0 fd sw.k0 cL
    (zero_mem _) sw.c0 (by rw [zero_pow ep.ne_zero]; exact sw.c0.symm)
  have rW : IsRep (Gal L) (TensorProductLifting.tw ((Fm l (jOf ιl φ₀) e u hpar hl).R c 0) fun g => (ψl g)⁻¹) := QuadraticStepLemmas.isRep_tw_inv rF sw.ψrl
  obtain ⟨P₀, hP₀, -⟩ := id sw.two0
  have bigW := hBW e n u l _ ιl _ (Fm l (jOf ιl φ₀) e u hpar hl) L c (fun g => (ψl g)⁻¹) D₀ sw.par sw.ep sw.l1N (by omega) fLL
    sw.k0 sw.const_mem_plusField sw.c0 sw.dv0 ⟨P₀, hP₀⟩ sw.tyW (TensorProductLifting.isRep_diagonalCharacters_iff.2 fun _ => WeilDeligneTheory.A.isWeilCharacter_inv (TensorProductLifting.isRep_diagonalCharacters_iff.1 sw.ψrl 0)) sw.lsplit
  obtain ⟨XR, fR, gR, lR, hXR⟩ := hBigImageDisjointExtension p n L R fLL sw.rep bigL
  obtain ⟨XW, fW, gW, lW, hXW⟩ := hBigImageDisjointExtension l n L _ fLL rW bigW
  refine ⟨L, nL, l, fl, ιl, hl, c, ψp, ψl, D₀, XR ⊔ XW, tw, lC, ?_, sw, fun K' a b =>
    ⟨hXR _ K' le_sup_left a b, hXW _ K' le_sup_right a b⟩⟩
  exact res_of hOm hPolM sw le pf pfn p2 np ne1 fixL irrL atl (AutomorphyLiftingStatement.fd_sup fR fW) (sup_gal gR gW) (lR.trans le_sup_left)

end DworkFamily.F.FZ
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.F
open PolarisedDeformation DworkFamily DworkFamily.InitialDataFieldChoice

lemma FZ.pow_fix {R : Type} [Monoid R] {t : R} {q a f : ℕ} (d : a ∣ f) (h : t ^ q ^ a = t) : t ^ q ^ f = t := by
  obtain ⟨k, rfl⟩ := d
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul', h, ih]

theorem step0g (h0 : Z.ExistsSplitPrime) (hOm : Z.ConjActsByNeg) (hCyc : Z.CyclotomicTower) (hPsi : Z.PsiEx) (hPolM : Z.MatrixPolarisationOfTraces)
    (hCh : TotallyRealModularity.ChebotarevDegreeOne₂) (hQU : T.GrothendieckQuasiUnipotence) (hFl : PolarisedDeformation.K.Fl) (hCHE : PrimesWithOrderDivisible) (hBigImageDisjointExtension : BigImageDisjointExtension) (hBW : T.InducedRepIrreducibleAdequate) : AuxiliaryChoiceAdequateImage := by
  intro n p _ F _ _ ιp r a J Fm C Cl φ₀ np n2 p2 pnn npl Cp ao ac pa trF rep pol ae fin cr bigF
  have pp : p.Prime := Fact.out
  have n0 := np.pos
  obtain ⟨M', fM, hM⟩ := th2.sm_red_of_isRep rep
  have fF : FiniteDimensional ℚ F := inferInstance
  have fc : FiniteDimensional ℚ (cyc p) := AutomorphyLiftingStatement.fd_cyc pp.pos
  have fS : FiniteDimensional ℚ (F ⊔ M' ⊔ cyc p : Fld) := AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup fF fM) fc
  obtain ⟨X₁, fX₁, leX₁, nX₁⟩ := exists_normal (F ⊔ M' ⊔ cyc p : Fld)
  have gX₁ : GalOver ⊥ X₁ := ⟨bot_le, fun g _ h hh => nX₁ g h hh⟩
  have FX : F ≤ X₁ := (le_sup_left.trans le_sup_left).trans leX₁
  have MX : M' ≤ X₁ := (le_sup_right.trans le_sup_left).trans leX₁
  have cX : cyc p ≤ X₁ := le_sup_right.trans leX₁
  obtain ⟨n₀, hn₀⟩ := AutomorphyLiftingStatement.ram_bound fX₁
  obtain ⟨e, ep, eB, e1, ne', adv, fodd, fcop, pfn⟩ := hCHE n p a (n₀ + PrimeOrderBound n + n + p + 3) np n2 pp pnn ao ac pa
  have : Fact e.Prime := ⟨ep⟩
  obtain ⟨u, hu⟩ := ChoiceOfFields.ex_u ep np e1
  have par : Par e n u := par_of ep (by omega) np n2 hu
  have hp : ¬ p ∣ e := fun d => ne' ((Nat.prime_dvd_prime_iff_eq pp ep).1 d).symm
  have p0 : (p : ZMod e) ≠ 0 := fun z => ne' ((Nat.prime_dvd_prime_iff_eq ep pp).1 ((ZMod.natCast_eq_zero_iff _ _).1 z))
  have f0 : 0 < orderOf (p : ZMod e) :=
    Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one p0)) (Nat.sub_pos_of_lt ep.one_lt)
  have pf : p ^ orderOf (p : ZMod e) ≡ 1 [MOD e] := (ZMod.natCast_eq_natCast_iff _ _ _).1 (by
    rw [Nat.cast_pow, pow_orderOf_eq_one, Nat.cast_one])
  obtain ⟨X, fix⟩ := FZ.rat_q f0 (QuadraticStepLemmas.hom_red rep) (irr_mono inf_le_left bigF.1)
    fun g hg => FZ.pow_fix adv (trF g hg)
  have repR : IsRep (Gal F) (cj X r) := ConjugationInvariance.isRep_repConj X rep
  have homR := QuadraticStepLemmas.hom_red repR
  have bigR : Big F (red (cj X r)) := by
    rw [red_conjRep₂]
    exact ChoiceOfFields.big_conj_rep _ bigF
  have ker : ∀ g ∈ Gal F, g ∈ Gal X₁ → red (cj X r) g = 1 := fun g hg m => by
    rw [red_conjRep₂]
    simp [cj, hM g hg (Gal_anti MX m)]
  obtain ⟨Bae, hBae⟩ := id ae
  set T : Finset ℕ := insert p (insert e Bae) with hT
  have pT : p ∈ T := Finset.mem_insert_self _ _
  have eT : e ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  obtain ⟨B₁, hB₁⟩ := exists_finset_places_over_primes (F := F) T
  obtain ⟨S, hS⟩ := ChoiceOfFields.frob_cosets hCh FX fX₁
  refine ⟨B₁ ∪ S, fun Q hQ => ?_⟩
  have he : ∀ (P : Ideal Zb) (hP : P.IsMaximal), (e : Zb) ∈ P → (pt F P hP).v ∈ B₁ ∪ S := fun P hP eP =>
    Finset.mem_union_left _ (hB₁ P hP fun o => o e eT ep eP)
  have hfro : ∀ g ∈ Gal F, ∃ (P : Ideal Zb) (hP : P.IsMaximal) (φ : G), (pt F P hP).v ∈ B₁ ∪ S ∧
      IsFrob F P φ ∧ φ⁻¹ * g ∈ Gal X₁ := fun g hg => by
    obtain ⟨P, hP, φ, a, b, c⟩ := hS g hg
    exact ⟨P, hP, φ, Finset.mem_union_right _ a, b, c⟩
  obtain ⟨tw0, fL₀, dF, t, ht, h1⟩ := ChoiceOfFields.l0_ex hFl hCyc Q hQ FX gX₁ par ep (hn₀ e ep (by omega))
    (ChoiceOfFields.cop_of_ord n0 hu) he hfro
  have FL₀ : F ≤ Q.k ⊔ K0 e n u := Q.le.trans le_sup_left
  obtain ⟨L, nL, l, fl, ιl, hl, c, ψp, ψl, D₀, Y, tw, lC, res, sw, bigs⟩ := FZ.after_L0 (ιp := ιp) (φ₀ := φ₀) (J := J)
    (Fm := Fm) (f := orderOf (p : ZMod e)) (Cc := Cl e) h0 hPsi hCh hOm hPolM hQU hFl hBigImageDisjointExtension hBW par hp ep (by omega)
    (by omega) pnn fL₀ le_sup_right
    (fun L le fL => ChoiceOfFields.restricted_rep_properties_conj (FL₀.trans le) fL X rep pol ae fin cr) FL₀ dF fX₁ homR ker cX fix bigR ht h1 pf pfn p2 npl
    (C + Cl e + p ^ (orderOf (p : ZMod e) * n ^ 2) + 2 * n + 1 + p) (by omega) (by omega) (by omega)
  refine ⟨L, nL, e, orderOf (p : ZMod e), u, l, fl, ιl, par, hp, hl, c, X, ψp, ψl, D₀, Y, tw0.trans tw, by omega, by omega,
    by omega, f0, rfl, ep, by omega, hu, fun d => ?_, FZ.no_neg (by omega) fodd (np.odd_of_ne_two n2) hu, FZ.no_meet fcop hu,
    res, sw, bigs, fun P hP => ?_⟩
  · have := Nat.le_of_dvd ep.pos d
    rcases (Nat.dvd_prime ep).1 d with a | a
    · exact np.one_lt.ne' a
    · omega
  · by_cases o : Off T P
    · exact Or.inr ⟨o p pT pp, BrauerDescentCMFields.unram_mono Q.le (hBae P hP fun t ht => o t
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht)))⟩
    · exact Or.inl (sq_spl hFl Q hQ hP (Finset.mem_union_left _ (hB₁ P hP o)))

end DworkFamily.F

end
end
