import Gln.ArtinConjecture.AllFieldsProofs.EveryField.CuspidalWeights.GaloisTraces
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.CyclicErrors
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.ClassicalPointWeights.CharpolyValuesRoots
open ArtinAllFields ArtinAllFields.EF.Sh ArtinAllFields.Gal IsLocalRing Filter Topology Polynomial
open ArtinAllFieldsProofs.ClassicalPointWeights.Zero

variable {p : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ}
  {A Λ O : Type} [CommRing A] [CommRing Λ] [IsLocalRing Λ] [Algebra ℤ_[p] Λ] {φ : A →+* Λ} {𝔷 : Ideal A}
  {P : GPt F n Λ} {e : Eig (n + 1) S Λ}
  [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

def chp (rep : IsRep S P) (of : e.BelongsTo₂ P) (g : F.G) : (Rb φ 𝔷 e)[X] :=
  (P.mat g).charpoly.toSubring (Rb φ 𝔷 e) fun x hx => by
    obtain ⟨j, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 (Finset.mem_coe.1 hx)
    exact coeff_mem rep of g j

theorem charpolyLift_coeff (rep : IsRep S P) (of : e.BelongsTo₂ P) (g : F.G) (j : ℕ) :
    (((chp (φ := φ) (𝔷 := 𝔷) rep of g).coeff j : Rb φ 𝔷 e) : Λ) = (P.mat g).charpoly.coeff j :=
  Polynomial.coeff_toSubring _ _ _

theorem charpolyLift_monic (rep : IsRep S P) (of : e.BelongsTo₂ P) (g : F.G) : (chp (φ := φ) (𝔷 := 𝔷) rep of g).Monic :=
  (Polynomial.monic_toSubring _ _ _).2 (Matrix.charpoly_monic _)

theorem charpolyLift_natDegree (rep : IsRep S P) (of : e.BelongsTo₂ P) (g : F.G) : (chp (φ := φ) (𝔷 := 𝔷) rep of g).natDegree = n + 1 := by
  refine (Polynomial.natDegree_toSubring _ _ _).trans ?_
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem coeff_rev_mem (rep : IsRep S P) (of : e.BelongsTo₂ P) (g : F.G) (j : ℕ) : (P.mat g).charpolyRev.coeff j ∈ Rb φ 𝔷 e := by
  have h := charpoly_coeff_eq (P.mat g) (Polynomial.revAt (n + 1) j)
  rw [Polynomial.revAt_invol] at h
  rw [← h]
  exact coeff_mem rep of g _

def R (rep : IsRep S P) (of : e.BelongsTo₂ P) (X : Rb φ 𝔷 e →+* O) (g : F.G) (j : ℕ) : O := X ⟨_, coeff_rev_mem rep of g j⟩

theorem R_eq_charpoly (rep : IsRep S P) (of : e.BelongsTo₂ P) (X : Rb φ 𝔷 e →+* O) (g : F.G) (j : ℕ) :
    R rep of X g j = X ((chp (φ := φ) (𝔷 := 𝔷) rep of g).coeff (Polynomial.revAt (n + 1) j)) := by
  refine congrArg X (Subtype.ext ?_)
  rw [charpolyLift_coeff, charpoly_coeff_eq, Polynomial.revAt_invol]

theorem R_zero (rep : IsRep S P) (of : e.BelongsTo₂ P) (X : Rb φ 𝔷 e →+* O) (g : F.G) : R rep of X g 0 = 1 := by
  rw [R_eq_charpoly, Polynomial.revAt_le (Nat.zero_le _), Nat.sub_zero]
  have := (charpolyLift_monic (φ := φ) (𝔷 := 𝔷) rep of g).coeff_natDegree
  rw [charpolyLift_natDegree] at this
  rw [this, map_one]

theorem R_big (rep : IsRep S P) (of : e.BelongsTo₂ P) (X : Rb φ 𝔷 e →+* O) (g : F.G) {j : ℕ} (hj : n + 1 < j) :
    R rep of X g j = 0 := by
  rw [R_eq_charpoly, Polynomial.revAt_eq_self_of_lt hj,
    Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [charpolyLift_natDegree]; exact hj), map_zero]

theorem R_hecke (rep : IsRep S P) (of : e.BelongsTo₂ P) (X : Rb φ 𝔷 e →+* O) {v : F.Prime} (hv : v ∉ S.primes) {g : F.G}
    (h : (P.mat g).charpolyRev = (P.mat (frob v)).charpolyRev) (j : ℕ) :
    ∃ hm : (e.hecke v).coeff j ∈ Rb φ 𝔷 e, R rep of X g j = X ⟨_, hm⟩ :=
  ⟨Ext.le_clos_of_stable _ (Subring.subset_closure (Or.inl (Or.inr ⟨v, hv, j, rfl⟩))),
    congrArg X (Subtype.ext (show (P.mat g).charpolyRev.coeff j = (e.hecke v).coeff j by rw [h, of.hecke v hv]))⟩

theorem mat_pow (rep : IsRep S P) (g : F.G) (k : ℕ) : P.mat (g ^ k) = P.mat g ^ k := map_pow (rho rep) g k

theorem newton_R (rep : IsRep S P) (of : e.BelongsTo₂ P) (X : Rb φ 𝔷 e →+* O) (g : F.G) (k : ℕ) :
    EisensteinLadder.newton (n + 1) (R rep of X g) k = tr rep of X (g ^ k) := by
  let a : ℕ → Rb φ 𝔷 e := fun i => ⟨_, coeff_rev_mem rep of g i⟩
  have h : EisensteinLadder.newton (n + 1) a k = (⟨_, trace_mem rep of (g ^ k)⟩ : Rb φ 𝔷 e) := Subtype.ext (by
    show (Rb φ 𝔷 e).subtype (EisensteinLadder.newton (n + 1) a k) = (P.mat (g ^ k)).trace
    rw [EisensteinLadder.map_newton, mat_pow rep]
    exact EisensteinLadder.newton_charpolyRev (P.mat g) k)
  show EisensteinLadder.newton (n + 1) (fun i => X (a i)) k = X ⟨_, trace_mem rep of (g ^ k)⟩
  rw [← EisensteinLadder.map_newton, h]

theorem R_eq_of_tr [CharZero O] (rep : IsRep S P) (of : e.BelongsTo₂ P) (X : Rb φ 𝔷 e →+* O) {g g' : F.G}
    (h : ∀ k, tr rep of X (g ^ k) = tr rep of X (g' ^ k)) : R rep of X g = R rep of X g' :=
  EisensteinLadder.eq_of_newton (N := n + 1) (by rw [R_zero, R_zero]) fun k => by rw [newton_R, newton_R]; exact h k

theorem R_conj (rep : IsRep S P) (of : e.BelongsTo₂ P) (X : Rb φ 𝔷 e →+* O) (x g : F.G) :
    R rep of X (x * g * x⁻¹) = R rep of X g := by
  funext j
  refine congrArg X (Subtype.ext ?_)
  show (P.mat (x * g * x⁻¹)).charpolyRev.coeff j = (P.mat g).charpolyRev.coeff j
  rw [mat_mul' rep, mat_mul' rep, ArtinAllFieldsProofs.UnramifiedFrobeniusCharpoly.charpolyRev_conj (P.mat g) (P.mat x) (P.mat x⁻¹)
    (by rw [← mat_mul' rep, inv_mul_cancel, mat_one' rep]) (by rw [← mat_mul' rep, mul_inv_cancel, mat_one' rep])]

theorem pow_stab (rep : IsRep S P) (of : e.BelongsTo₂ P) (X : Rb φ 𝔷 e →+* O) {m : ℕ} (g : F.G) {h : F.G}
    (hh : h ∈ stab rep of X m) (k : ℕ) : (g ^ k)⁻¹ * (g * h) ^ k ∈ stab rep of X m := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e' : (g ^ (k + 1))⁻¹ * (g * h) ^ (k + 1) = g⁻¹ * ((g ^ k)⁻¹ * (g * h) ^ k) * g⁻¹⁻¹ * h := by
      rw [pow_succ, pow_succ]; group
    rw [e']
    exact mul_mem ((stab_normal rep of X m).conj_mem _ ih _) hh

theorem tr_pow_stab (rep : IsRep S P) (of : e.BelongsTo₂ P) (X : Rb φ 𝔷 e →+* O) {m : ℕ} (g : F.G) {h : F.G}
    (hh : h ∈ stab rep of X m) (k : ℕ) : tr rep of X ((g * h) ^ k) - tr rep of X (g ^ k) ∈ maximalIdeal O ^ m := by
  have := pow_stab rep of X g hh k (g ^ k)
  rwa [mul_inv_cancel_left] at this

theorem fixed (D : Num F) : ArtinSoluble.IsFixedField F.K.toSubgroup := fun g hg => by
  show g ∈ (F.K : Subgroup (ArtinSoluble.𝔾 p))
  rw [D.eq]
  show ArtinSoluble.toAbsoluteGalois p g ∈ D.fld.fixingSubgroup
  rw [hg]
  exact one_mem _

theorem mem_stab_of_toGQ_eq_one (D : Num F) (rep : IsRep S P) (dp : S.IsDeep) (of : e.BelongsTo₂ P)
    (η : ∀ v i, e.η v i ∈ φ '' (𝔷 : Set A)) (X : Rb φ 𝔷 e →+* O)
    (hX : ∀ m, ∃ k, ∀ a : Rb φ 𝔷 e, (a : Λ) ∈ Ext.near (zSet φ 𝔷 e) (maximalIdeal Λ) k → X a ∈ maximalIdeal O ^ m)
    (m : ℕ) (h : F.G) (hh : ArtinSoluble.toAbsoluteGalois p h = 1) : h ∈ stab rep of X m := by
  let L : ArtinSoluble.LimitField p :=
    ⟨(stab rep of X m).map F.G.subtype, F.K.isOpen.isOpenMap_subtype_val _ (stab_open rep of X hX m)⟩
  have hun : ArtinSoluble.UnramOutside F.K.toSubgroup L.toSubgroup (ArtinSoluble.pPlaces p) :=
    fun w hw g hg => ⟨⟨g, hg.2⟩, stab_unram rep dp of η X hX m hw hg.1, rfl⟩
  obtain ⟨y, hy, e'⟩ :=
    ArtinSoluble.isFixedField_of_unramOutside (fixed D) (ArtinAllFieldsProofs.UnramifiedFrobeniusCharpoly.B.isPrimeSet_pPlaces F.K) (fun w _ => ⟨p, by assumption⟩) hun h hh
  rwa [Subtype.ext e'] at hy

theorem R_eq_of_toGQ_eq [CharZero O] (D : Num F) (rep : IsRep S P) (dp : S.IsDeep) (of : e.BelongsTo₂ P)
    (η : ∀ v i, e.η v i ∈ φ '' (𝔷 : Set A)) (X : Rb φ 𝔷 e →+* O)
    (hX : ∀ m, ∃ k, ∀ a : Rb φ 𝔷 e, (a : Λ) ∈ Ext.near (zSet φ 𝔷 e) (maximalIdeal Λ) k → X a ∈ maximalIdeal O ^ m)
    {g g' : F.G} (h : ArtinSoluble.toAbsoluteGalois p g = ArtinSoluble.toAbsoluteGalois p g') : R rep of X g = R rep of X g' := by
  refine R_eq_of_tr rep of X fun k => (sub_eq_zero.1 ?_).symm
  have h1 : ArtinSoluble.toAbsoluteGalois p ((g⁻¹ * g' : F.G) : ArtinSoluble.𝔾 p) = 1 := by
    show ArtinSoluble.toAbsoluteGalois p ((g : ArtinSoluble.𝔾 p)⁻¹ * g') = 1
    rw [map_mul, map_inv, h, inv_mul_cancel]
  have h0 : tr rep of X (g' ^ k) - tr rep of X (g ^ k) ∈ ⨅ m : ℕ, maximalIdeal O ^ m :=
    Submodule.mem_iInf _ |>.2 fun m => by
      have := tr_pow_stab rep of X g (mem_stab_of_toGQ_eq_one D rep dp of η X hX m _ h1) k
      rwa [mul_inv_cancel_left] at this
  rwa [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal O).ne_top, Ideal.mem_bot] at h0

theorem ofAbsGaloisRat_mem_iff (D : Num F) (g : ArtinSoluble.GQ) : ArtinSoluble.ofAbsGaloisRat p g ∈ F.G ↔ g ∈ D.fld.fixingSubgroup := by
  show ArtinSoluble.ofAbsGaloisRat p g ∈ (F.K : Subgroup (ArtinSoluble.𝔾 p)) ↔ _
  rw [D.eq]
  show ArtinSoluble.toAbsoluteGalois p (ArtinSoluble.ofAbsGaloisRat p g) ∈ D.fld.fixingSubgroup ↔ _
  rw [ArtinSoluble.toAbsGaloisRat_ofAbsGaloisRat]

theorem toAbsGaloisRat_mem_fixingSubgroup (D : Num F) (x : F.G) : ArtinSoluble.toAbsoluteGalois p x ∈ D.fld.fixingSubgroup := by
  have h : (x : ArtinSoluble.𝔾 p) ∈ (F.K : Subgroup (ArtinSoluble.𝔾 p)) := x.2
  rw [D.eq] at h
  exact h

section point
variable (rep : IsRep S P) (of : e.BelongsTo₂ P) (X : Rb φ 𝔷 e →+* O) (j : O →+* PadicAlgCl p)

def r (g : ArtinSoluble.GQ) (i : ℕ) : PadicAlgCl p :=
  if h : ArtinSoluble.ofAbsGaloisRat p g ∈ F.G then j (R rep of X ⟨_, h⟩ i) else 0

def pw (k : ℕ) (g : ArtinSoluble.GQ) : PadicAlgCl p :=
  if h : ArtinSoluble.ofAbsGaloisRat p g ∈ F.G then j (tr rep of X ((⟨_, h⟩ : F.G) ^ k)) else 0

def pol (g : ArtinSoluble.GQ) : (PadicAlgCl p)[X] :=
  if h : ArtinSoluble.ofAbsGaloisRat p g ∈ F.G then (chp (φ := φ) (𝔷 := 𝔷) rep of ⟨_, h⟩).map (j.comp X) else Polynomial.X ^ (n + 1)

def charpolyRootsAt (g : ArtinSoluble.GQ) : Multiset (PadicAlgCl p) := (pol rep of X j g).roots

theorem pol_monic (g : ArtinSoluble.GQ) : (pol rep of X j g).Monic := by
  unfold pol
  split_ifs
  · exact (charpolyLift_monic rep of _).map _
  · exact Polynomial.monic_X_pow _

theorem pol_natDegree (g : ArtinSoluble.GQ) : (pol rep of X j g).natDegree = n + 1 := by
  unfold pol
  split_ifs
  · rw [(charpolyLift_monic rep of _).natDegree_map, charpolyLift_natDegree]
  · exact Polynomial.natDegree_X_pow _

theorem card_charpolyRootsAt (g : ArtinSoluble.GQ) : Multiset.card (charpolyRootsAt rep of X j g) = n + 1 :=
  (IsAlgClosed.card_roots_eq_natDegree).trans (pol_natDegree rep of X j g)

theorem pol_eq_prod (g : ArtinSoluble.GQ) : pol rep of X j g = ((charpolyRootsAt rep of X j g).map fun a => Polynomial.X - C a).prod :=
  (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (pol_monic rep of X j g)
    ((card_charpolyRootsAt rep of X j g).trans (pol_natDegree rep of X j g).symm)).symm

theorem pol_coeff {g : ArtinSoluble.GQ} (h : ArtinSoluble.ofAbsGaloisRat p g ∈ F.G) (i : ℕ) :
    (pol rep of X j g).coeff (Polynomial.revAt (n + 1) i) = r rep of X j g i := by
  rw [pol, dif_pos h, r, dif_pos h, Polynomial.coeff_map, R_eq_charpoly, RingHom.comp_apply]

theorem prod_rev {L : Type} [Field L] (s : Multiset L) :
    (s.map fun a => 1 - C a * Polynomial.X).prod = ((s.map fun a => Polynomial.X - C a).prod).reverse := by
  induction s using Multiset.induction_on with
  | empty => rw [Multiset.map_zero, Multiset.map_zero, Multiset.prod_zero, ← Polynomial.C_1, Polynomial.reverse_C]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, Polynomial.reverse_mul_of_domain, ih]
    congr 1
    rw [Polynomial.reverse, Polynomial.natDegree_X_sub_C, Polynomial.reflect_sub, Polynomial.reflect_C]
    have e1 : Polynomial.reflect 1 (Polynomial.X : L[X]) = 1 := Polynomial.reflect_one_X
    rw [e1, pow_one]

theorem prod_rev_coeff {L : Type} [Field L] (s : Multiset L) (i : ℕ) :
    ((s.map fun a => 1 - C a * Polynomial.X).prod).coeff i =
      ((s.map fun a => Polynomial.X - C a).prod).coeff (Polynomial.revAt (Multiset.card s) i) := by
  rw [prod_rev, Polynomial.coeff_reverse, Polynomial.natDegree_multiset_prod_X_sub_C_eq_card]

theorem coeff_prod_charpolyRootsAt {g : ArtinSoluble.GQ} (h : ArtinSoluble.ofAbsGaloisRat p g ∈ F.G) (i : ℕ) :
    (((charpolyRootsAt rep of X j g).map fun a => 1 - C a * Polynomial.X).prod).coeff i = r rep of X j g i := by
  rw [prod_rev_coeff, card_charpolyRootsAt, ← pol_eq_prod, pol_coeff rep of X j h]

theorem charpolyRootsAt_eq_of_coeff_prod {g : ArtinSoluble.GQ} (h : ArtinSoluble.ofAbsGaloisRat p g ∈ F.G) {s : Multiset (PadicAlgCl p)} (c : Multiset.card s = n + 1)
    (e' : ∀ i, ((s.map fun a => 1 - C a * Polynomial.X).prod).coeff i = r rep of X j g i) : charpolyRootsAt rep of X j g = s := by
  have hp : pol rep of X j g = (s.map fun a => Polynomial.X - C a).prod := Polynomial.ext fun i => by
    have := e' (Polynomial.revAt (n + 1) i)
    rw [prod_rev_coeff, c, ← pol_coeff rep of X j h, Polynomial.revAt_invol] at this
    exact this.symm
  rw [charpolyRootsAt, hp, Polynomial.roots_multiset_prod_X_sub_C]

theorem newton_r {g : ArtinSoluble.GQ} (h : ArtinSoluble.ofAbsGaloisRat p g ∈ F.G) (k : ℕ) :
    EisensteinLadder.newton (n + 1) (r rep of X j g) k = pw rep of X j k g := by
  have : r rep of X j g = fun i => j (R rep of X ⟨_, h⟩ i) := funext fun i => dif_pos h
  rw [this, ← EisensteinLadder.map_newton, newton_R, pw, dif_pos h]

theorem conj_mem {a g : ArtinSoluble.GQ} (ha : ArtinSoluble.ofAbsGaloisRat p a ∈ F.G) (hg : ArtinSoluble.ofAbsGaloisRat p g ∈ F.G) :
    ArtinSoluble.ofAbsGaloisRat p (a * g * a⁻¹) ∈ F.G := by
  rw [map_mul, map_mul, map_inv]; exact F.G.mul_mem (F.G.mul_mem ha hg) (F.G.inv_mem ha)

theorem pol_conj {a g : ArtinSoluble.GQ} (ha : ArtinSoluble.ofAbsGaloisRat p a ∈ F.G) (hg : ArtinSoluble.ofAbsGaloisRat p g ∈ F.G) :
    pol rep of X j (a * g * a⁻¹) = pol rep of X j g := Polynomial.ext fun i => by
  rw [← Polynomial.revAt_invol (N := n + 1) (i := i), pol_coeff rep of X j (conj_mem ha hg), pol_coeff rep of X j hg, r,
    r, dif_pos (conj_mem ha hg), dif_pos hg, ← R_conj rep of X ⟨_, ha⟩ ⟨_, hg⟩]
  exact congrArg (fun x => j (R rep of X x _)) (Subtype.ext (by simp))

theorem charpolyRootsAt_conj {a g : ArtinSoluble.GQ} (ha : ArtinSoluble.ofAbsGaloisRat p a ∈ F.G) (hg : ArtinSoluble.ofAbsGaloisRat p g ∈ F.G) :
    charpolyRootsAt rep of X j (a * g * a⁻¹) = charpolyRootsAt rep of X j g := by rw [charpolyRootsAt, charpolyRootsAt, pol_conj rep of X j ha hg]

variable (D : Num F) (dp : S.IsDeep) (η : ∀ v i, e.η v i ∈ φ '' (𝔷 : Set A))
  (hX : ∀ m, ∃ k, ∀ a : Rb φ 𝔷 e, (a : Λ) ∈ Ext.near (zSet φ 𝔷 e) (maximalIdeal Λ) k → X a ∈ maximalIdeal O ^ m)

include D dp η hX

theorem r_toGQ_eq_map_R [CharZero O] (x : F.G) (i : ℕ) : r rep of X j (ArtinSoluble.toAbsoluteGalois p x) i = j (R rep of X x i) := by
  have h : ArtinSoluble.ofAbsGaloisRat p (ArtinSoluble.toAbsoluteGalois p x) ∈ F.G := (ofAbsGaloisRat_mem_iff D _).2 (toAbsGaloisRat_mem_fixingSubgroup D x)
  rw [r, dif_pos h, R_eq_of_toGQ_eq D rep dp of η X hX (g := ⟨_, h⟩) (g' := x) (ArtinSoluble.toAbsGaloisRat_ofAbsGaloisRat _)]

theorem continuousOn_powerSum (hj : ∀ ε > 0, ∃ m : ℕ, ∀ x ∈ maximalIdeal O ^ m, ‖j x‖ < ε) (k : ℕ) :
    ContinuousOn (pw rep of X j k) (D.fld.fixingSubgroup : Set ArtinSoluble.GQ) := by
  intro g hg
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm⟩ := hj ε hε
  obtain ⟨M, hMo, hM1, hM⟩ := tr_nhds D rep dp of η X hX m
  have hU : (fun x => g⁻¹ * x) ⁻¹' M ∈ 𝓝 g :=
    (hMo.preimage (continuous_const.mul continuous_id)).mem_nhds (by simpa using hM1)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hU, self_mem_nhdsWithin] with x hx hxK
  have hgG := (ofAbsGaloisRat_mem_iff D g).2 hg
  have hxG := (ofAbsGaloisRat_mem_iff D x).2 hxK
  have hhG : ArtinSoluble.ofAbsGaloisRat p (g⁻¹ * x) ∈ F.G := by rw [map_mul, map_inv]; exact F.G.mul_mem (F.G.inv_mem hgG) hxG
  rw [dist_eq_norm, pw, pw, dif_pos hxG, dif_pos hgG, ← map_sub]
  refine hm _ ?_
  have e' : (⟨_, hxG⟩ : F.G) = ⟨_, hgG⟩ * ⟨_, hhG⟩ := Subtype.ext (by
    show ArtinSoluble.ofAbsGaloisRat p x = ArtinSoluble.ofAbsGaloisRat p g * ArtinSoluble.ofAbsGaloisRat p (g⁻¹ * x)
    rw [← map_mul, mul_inv_cancel_left])
  rw [e']
  exact tr_pow_stab rep of X _ (hM _ hx hhG) k

theorem cont_r (hj : ∀ ε > 0, ∃ m : ℕ, ∀ x ∈ maximalIdeal O ^ m, ‖j x‖ < ε) (i : ℕ) :
    ContinuousOn (fun g => r rep of X j g i) (D.fld.fixingSubgroup : Set ArtinSoluble.GQ) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    cases i with
    | zero =>
      exact continuousOn_const.congr fun g hg => by
        show r rep of X j g 0 = 1
        rw [r, dif_pos ((ofAbsGaloisRat_mem_iff D g).2 hg), R_zero, map_one]
    | succ k =>
      have h1 : ∀ l : Fin k, ContinuousOn (fun g => r rep of X j g (k - (l : ℕ)) * pw rep of X j ((l : ℕ) + 1) g)
          (D.fld.fixingSubgroup : Set ArtinSoluble.GQ) := fun l =>
        (ih (k - (l : ℕ)) (by omega)).mul (continuousOn_powerSum rep of X j D dp η hX hj ((l : ℕ) + 1))
      have h2 : ContinuousOn (fun g => ∑ l : Fin k, r rep of X j g (k - (l : ℕ)) * pw rep of X j ((l : ℕ) + 1) g)
          (D.fld.fixingSubgroup : Set ArtinSoluble.GQ) := continuousOn_finsetSum _ fun l _ => h1 l
      have h3 := (continuousOn_powerSum rep of X j D dp η hX hj (k + 1)).add h2
      have hc : ContinuousOn (fun g => -(pw rep of X j (k + 1) g +
          ∑ l : Fin k, r rep of X j g (k - (l : ℕ)) * pw rep of X j ((l : ℕ) + 1) g) / ((k : PadicAlgCl p) + 1))
          (D.fld.fixingSubgroup : Set ArtinSoluble.GQ) := h3.neg.div_const _
      refine hc.congr fun g hg => ?_
      have hG := (ofAbsGaloisRat_mem_iff D g).2 hg
      have hne : ((k : PadicAlgCl p) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k
      simp only [← newton_r rep of X j hG]
      show r rep of X j g (k + 1) = _
      rw [eq_div_iff hne]
      conv_rhs => rw [EisensteinLadder.newton]
      ring

end point

end ArtinAllFieldsProofs.ClassicalPointWeights.CharpolyValuesRoots
