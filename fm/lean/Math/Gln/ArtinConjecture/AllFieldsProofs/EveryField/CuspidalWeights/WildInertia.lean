import Gln.ArtinConjecture.AllFieldsProofs.EveryField.CuspidalWeights.CharacteristicPolynomials
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.CuspidalWeights.EigenvalueProducts
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Charts.LocalCharacters
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.AlgebraicCharacterExistence
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.ClassicalPointWeights.InertiaRootWeights
open ArtinAllFields ArtinAllFields.EF.Sh ArtinAllFields.Gal Polynomial
open DworkFamily.St (AbsGaloisRat Ql)
open PadicHodge (Γ Qp epsL Deg)

section body

variable {p : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ}

theorem norm_eps (s : Γ p) : ‖(epsL s : Qp p)‖ = 1 :=
  ArtinSoluble.P.PadicPeriodWeights.norm_eq (H := ⊤) ArtinSoluble.P.PadicPeriodWeights.isChar_eps isOpen_univ trivial

theorem norm_zpow_eps (s : Γ p) (z : ℤ) : ‖((epsL s ^ z : (Qp p)ˣ) : Qp p)‖ = 1 := by
  rw [Units.val_zpow_eq_zpow_val, norm_zpow, norm_eps, one_zpow]

theorem padicLog_epsL_zpow (s : Γ p) (z : ℤ) :
    ArtinSoluble.P.padicLogarithm ((epsL s ^ z : (Qp p)ˣ) : Qp p) = (z : Qp p) * ArtinSoluble.P.logOf epsL s := by
  rw [Units.val_zpow_eq_zpow_val, ArtinSoluble.P.padicLogarithm_zpow (norm_eps s)]

section
variable {Λ : Type} [CommRing Λ] {P : GPt F n Λ}

theorem mat_mul (rep : IsRep S P) (g h : F.G) : P.mat (g * h) = P.mat g * P.mat h := by
  show toMat P.t (P.x (g * h)).y = toMat P.t (P.x g).y * toMat P.t (P.x h).y
  rw [rep.repIsFlagged.mul, groupMul_y_eq_algebraMul, toMat_orderMul]

theorem mat_one (rep : IsRep S P) : P.mat 1 = 1 := by
  show toMat P.t (P.x 1).y = 1
  rw [rep.repIsFlagged.one, El.one_y, toMat_one]

theorem charpoly_dec (rep : IsRep S P) {v : F.Prime} (w : Wild v) {g : F.G} (hg : g ∈ Dec v) :
    (P.mat g).charpoly = ∏ i, (X - C (P.δ v i g)) := by
  have hu := (IsUni.uinv P.t (rep.repIsFlagged.uni v)).2.2
  have h1 : toMat P.t (P.k v) * toMat P.t (Gal.uinv P.t (P.k v)) = 1 := by
    rw [← toMat_orderMul, ← groupMul_y_eq_algebraMul P.t ⟨P.k v, 0⟩ ⟨Gal.uinv P.t (P.k v), 0⟩, hu, El.one_y, toMat_one]
  have h2 : toMat P.t (P.loc v g).y =
      toMat P.t (Gal.uinv P.t (P.k v)) * P.mat g * toMat P.t (P.k v) := by
    rw [GPt.loc, unipotentConj, groupMul_y_eq_algebraMul, groupMul_y_eq_algebraMul, toMat_orderMul, toMat_orderMul]
    rfl
  rw [show (∏ i, (X - C (P.δ v i g))) = (toMat P.t (P.loc v g).y).charpoly from
    (charpoly_tri P.t (rep.repIsFlagged.tri v w g hg)).symm, h2, Matrix.charpoly_mul_comm, ← mul_assoc, h1, one_mul]

theorem charpoly_conj (rep : IsRep S P) (a g : F.G) :
    (P.mat (a * g * a⁻¹)).charpoly = (P.mat g).charpoly := by
  rw [mat_mul rep, mat_mul rep, Matrix.charpoly_mul_comm, ← mul_assoc, ← mat_mul rep, inv_mul_cancel, mat_one rep, one_mul]

end

variable {A Λ O : Type} [CommRing A] [CommRing Λ] [IsLocalRing Λ] [Algebra ℤ_[p] Λ] [CommRing O] [IsLocalRing O]
  [Algebra ℤ_[p] O] {φ : A →+* Λ} {𝔷 : Ideal A} {P : GPt F n Λ} {e : Eig (n + 1) S Λ} {e₂ : Eig (n + 1) S O}

theorem map_charpoly (rep : IsRep S P) (of : e.BelongsTo₂ P) {k : F.Prime → Fin (n + 1) → ℤ}
    (wt : ∀ v, Wild v → ∀ g : F.G, g.1 ∈ v.place.I → ∀ i,
      P.δ v i g - algebraMap ℤ_[p] Λ ↑(F.ε g ^ k v i) ∈ φ '' 𝔷)
    (χ : ↥(valRing e) →+* O) (hZ : ∀ c : ℤ_[p], χ ⟨_, mem_valRing e c⟩ = algebraMap ℤ_[p] O c)
    (hA : ∀ (a : A) (ha : φ a ∈ valRing e), χ ⟨φ a, ha⟩ = 0 ↔ a ∈ 𝔷)
    {R : Subring Λ} (hR : valRing e ≤ R) (Xh : ↥R →+* O) (hX : ∀ r, Xh (Subring.inclusion hR r) = χ r)
    {v : F.Prime} (w : Wild v) {g : F.G} (hg : g.1 ∈ v.place.I) (q : Polynomial ↥R)
    (hq : q.map R.subtype = (P.mat g).charpoly) :
    q.map Xh = ∏ i, (X - C (algebraMap ℤ_[p] O ↑(F.ε g ^ k v i))) := by
  have hd : g ∈ Dec v := ArtinSoluble.Place.I_le_D _ hg
  have hl : S.part {u : S.primes | Wild (u : F.Prime)} (S.loc v.place g) = S.loc v.place g := by
    rw [ChartCharacters.part_loc (S := S) {u : S.primes | Wild (u : F.Prime)} ⟨v, ChartCharacters.wild_mem w⟩ g, if_pos (show (⟨v, ChartCharacters.wild_mem w⟩ : S.primes) ∈ {u : S.primes | Wild (u : F.Prime)} from w)]
  have hm : ∀ i, P.δ v i g ∈ valRing e := fun i => by
    rw [← of.δ v w g hd i]
    exact Subring.subset_closure (Or.inl (Or.inl (Or.inr ⟨i, S.loc v.place g, by rw [hl]⟩)))
  have hx : ∀ i, χ ⟨_, hm i⟩ = algebraMap ℤ_[p] O ↑(F.ε g ^ k v i) := fun i => by
    obtain ⟨a, ha, e1⟩ := wt v w g hg i
    have m1 : φ a ∈ valRing e := e1 ▸ sub_mem (hm i) (mem_valRing e _)
    have e2 : (⟨_, hm i⟩ : ↥(valRing e)) = ⟨φ a, m1⟩ + ⟨_, mem_valRing e ↑(F.ε g ^ k v i)⟩ :=
      Subtype.ext (show P.δ v i g = φ a + _ by rw [e1, sub_add_cancel])
    rw [e2, map_add, (hA a m1).2 ha, zero_add, hZ]
  have e3 : q = ∏ i, (X - C (Subring.inclusion hR ⟨_, hm i⟩)) := Polynomial.map_injective R.subtype Subtype.val_injective <| by
    rw [hq, charpoly_dec rep w hd, Polynomial.map_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; rfl
  rw [e3, Polynomial.map_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hX, hx]

variable (D : Num F) (B : ArtinSoluble.Z.Base p)

theorem mem_G_iff {x : ArtinSoluble.GQ} : ArtinSoluble.ofAbsGaloisRat p x ∈ F.G ↔ x ∈ DworkFamily.St.Gal D.fld := by
  show ArtinSoluble.ofAbsGaloisRat p x ∈ F.K.toSubgroup ↔ _
  rw [D.eq]
  show ArtinSoluble.toAbsoluteGalois p (ArtinSoluble.ofAbsGaloisRat p x) ∈ D.fld.fixingSubgroup ↔ _
  rw [ArtinSoluble.toAbsGaloisRat_ofAbsGaloisRat]
  rfl

def vAt (g : ArtinSoluble.GQ) : F.Prime := F.prime (ArtinSoluble.Place.ofQ p (B.inducedPlace g))

theorem wild_iff {Q : ArtinSoluble.QPlace} : Wild (F.prime (ArtinSoluble.Place.ofQ p Q)) ↔ Q.char = p := by
  have h : (F.prime (ArtinSoluble.Place.ofQ p Q)).place.char = (ArtinSoluble.Place.ofQ p Q).char := by
    rw [← F.mover_smul, ArtinSoluble.Place.char_smul]
  show (F.prime (ArtinSoluble.Place.ofQ p Q)).place ∈ ArtinSoluble.pPlaces p ↔ _
  show (F.prime (ArtinSoluble.Place.ofQ p Q)).place.char = _ ↔ _
  rw [h, ArtinSoluble.Place.ofQ, ArtinSoluble.Place.char_ofSeq]
  exact Filter.Germ.const_inj

theorem cyc_loc (g : ArtinSoluble.GQ) (s : Γ p) :
    (algebraMap ℤ_[p] (Qp p) (cyclotomicCharacter ArtinSoluble.Qb p (B.loc g s).toRingEquiv : ℤ_[p]ˣ)) = (epsL s : Qp p) := by
  rw [B.loc_eq_res]
  show _ = algebraMap ℤ_[p] (Qp p) (cyclotomicCharacter (Qp p) p s.toRingEquiv : ℤ_[p]ˣ)
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p), IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p)]
  exact (PadicHodge.trans p).eps (B.emb g) s

theorem hasRootWts (rep : IsRep S P) (of : e.BelongsTo₂ P) {k : F.Prime → Fin (n + 1) → ℤ}
    (wt : ∀ v, Wild v → ∀ g : F.G, g.1 ∈ v.place.I → ∀ i,
      P.δ v i g - algebraMap ℤ_[p] Λ ↑(F.ε g ^ k v i) ∈ φ '' 𝔷)
    (χ : ↥(valRing e) →+* O) (hZ : ∀ c : ℤ_[p], χ ⟨_, mem_valRing e c⟩ = algebraMap ℤ_[p] O c)
    (hA : ∀ (a : A) (ha : φ a ∈ valRing e), χ ⟨φ a, ha⟩ = 0 ↔ a ∈ 𝔷)
    {R : Subring Λ} (hR : valRing e ≤ R) (Xh : ↥R →+* O) (hX : ∀ r, Xh (Subring.inclusion hR r) = χ r)
    (hlift : ∀ g : F.G, ∃ q : Polynomial ↥R, q.map R.subtype = (P.mat g).charpoly)
    (f : O →+* Ql p) (hf : ∀ c : ℤ_[p], f (algebraMap ℤ_[p] O c) = algebraMap ℤ_[p] (Ql p) c)
    (M : AbsGaloisRat → Matrix (Fin (n + 1)) (Fin (n + 1)) (Ql p))
    (hM : ∀ (x : AbsGaloisRat) (hx : ArtinSoluble.ofAbsGaloisRat p x ∈ F.G) (q : Polynomial ↥R),
      q.map R.subtype = (P.mat ⟨ArtinSoluble.ofAbsGaloisRat p x, hx⟩).charpoly → (M x).charpoly = (q.map Xh).map f)
    (g : ArtinSoluble.GQ) : Zero.HasInertiaRootWeights B D.fld M g (k (vAt (F := F) B g)) := by
  refine ⟨(DworkFamily.St.Gal D.fld).comap (B.locHom g).toMonoidHom,
    (D.fld.fixingSubgroup_isOpen).preimage (B.locHom g).continuous, fun s hs => hs, fun s hs hdeg => ?_⟩
  set x : AbsGaloisRat := B.loc g s with hx
  have hG : ArtinSoluble.ofAbsGaloisRat p x ∈ F.G := (mem_G_iff D).2 hs
  set W := ArtinSoluble.Place.ofQ p (B.inducedPlace g) with hW
  set a : F.G := ⟨F.mover W, F.mover_mem W⟩ with ha
  set g' : F.G := a * ⟨ArtinSoluble.ofAbsGaloisRat p x, hG⟩ * a⁻¹ with hg'
  have hI : g'.1 ∈ (vAt (F := F) B g).place.I := by
    show F.mover W * ArtinSoluble.ofAbsGaloisRat p x * (F.mover W)⁻¹ ∈ (F.prime W).place.I
    rw [← F.mover_smul]
    have h0 : ArtinSoluble.ofAbsGaloisRat p x ∈ W.I := ArtinSoluble.Place.ofAbsGaloisRat_mem_I_ofQ.2 ((B.loc_mem_I g s).2 hdeg)
    simpa [ArtinSoluble.Place.mem_I_smul, mul_assoc] using h0
  have w : Wild (vAt (F := F) B g) := wild_iff.2 (B.char_inducedPlace g)
  obtain ⟨q, hq⟩ := hlift g'
  have hcp := hM x hG q (by rw [hq, hg', charpoly_conj rep])
  rw [map_charpoly rep of wt χ hZ hA hR Xh hX w hI q hq, Polynomial.map_prod] at hcp
  have hε : F.ε g' = cyclotomicCharacter ArtinSoluble.Qb p x.toRingEquiv := by
    rw [hg', map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]
    show cyclotomicCharacter ArtinSoluble.Qb p (ArtinSoluble.toAbsoluteGalois p (ArtinSoluble.ofAbsGaloisRat p x)).toRingEquiv = _
    rw [ArtinSoluble.toAbsGaloisRat_ofAbsGaloisRat]
  have hu : ∀ z : ℤ, algebraMap ℤ_[p] (Ql p) ↑(F.ε g' ^ z) = ((epsL s ^ z : (Qp p)ˣ) : Qp p) := fun z => by
    have e1 : Units.map (algebraMap ℤ_[p] (Qp p)).toMonoidHom (F.ε g') = epsL s :=
      Units.ext ((congrArg _ (congrArg Units.val hε)).trans (cyc_loc B g s))
    rw [← e1]
    exact congrArg Units.val (map_zpow (Units.map (algebraMap ℤ_[p] (Qp p)).toMonoidHom) (F.ε g') z)
  refine ⟨fun i => ((epsL s ^ k (vAt (F := F) B g) i : (Qp p)ˣ) : Qp p), ?_, fun i => ?_⟩
  · rw [hcp]
    refine Eq.trans ?_ (Polynomial.roots_multiset_prod_X_sub_C _)
    rw [Multiset.map_map, Finset.prod]
    refine congrArg Polynomial.roots (congrArg Multiset.prod (Multiset.map_congr rfl fun i _ => ?_))
    rw [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hf, hu]
  · exact ⟨norm_zpow_eps s _, padicLog_epsL_zpow s _⟩

theorem conj_fix {a : ArtinSoluble.Qb} (re : ∀ φ : ArtinSoluble.Qb →+* ℂ, (φ a).im = 0) (g : ArtinSoluble.GQ) : ArtinSoluble.Qb.conj (g a) = g a := by
  apply ArtinSoluble.Qb.toC.injective
  rw [ArtinSoluble.Qb.toComplex_conj]
  exact Complex.conj_eq_iff_im.2 (re (ArtinSoluble.Qb.toC.comp (g : ArtinSoluble.Qb →+* ArtinSoluble.Qb)))

theorem mem_inducedPlace_conj {a : ArtinSoluble.AlgebraicIntegers₃} (re : ∀ φ : ArtinSoluble.Qb →+* ℂ, (φ a.1).im = 0) (g : ArtinSoluble.GQ) :
    a ∈ (B.inducedPlace (ArtinSoluble.Qb.conj * g)).ideal ↔ a ∈ (B.inducedPlace g).ideal := by
  have e : B.emb (ArtinSoluble.Qb.conj * g) a.1 = B.emb g a.1 := by
    apply UniformSpace.Completion.coe_injective
    rw [B.coe_emb, B.coe_emb]
    exact congrArg (fun z => B.ι (ArtinSoluble.Qb.toC z)) (conj_fix re g)
  rw [B.ind_inducedPlace _ a, B.ind_inducedPlace _ a]
  exact Iff.of_eq (congrArg (fun z => ‖z‖ < 1) e)

theorem spaced_pairs {N : ℕ} {k : F.Prime → Fin N → ℤ} (sp : D.Spaced k) :
    ∃ c m : ℕ, 2 * F.d * N * c < m ∧ (∃ g, ∀ i, |k (vAt (F := F) B g) i| ≤ c ∧ |k (vAt (F := F) B (ArtinSoluble.Qb.conj * g)) i| ≤ c) ∧
      ∃ g, ∀ i, (m : ℤ) ∣ k (vAt (F := F) B g) i ∧ (m : ℤ) ∣ k (vAt (F := F) B (ArtinSoluble.Qb.conj * g)) i := by
  obtain ⟨a, c, m, -, re, lt, hq, hk⟩ := sp
  have val : ∀ g i, if a ∈ (B.inducedPlace g).ideal then |k (vAt (F := F) B g) i| ≤ c else (m : ℤ) ∣ k (vAt (F := F) B g) i :=
    fun g i => hk _ _ rfl (wild_iff.2 (B.char_inducedPlace g)) i
  have get : ∀ q : Prop, ∃ g, (a ∈ (B.inducedPlace g).ideal ↔ q) := fun q => by
    obtain ⟨Q, w, h⟩ := hq q
    obtain ⟨g, rfl⟩ := B.exists_inducedPlace (wild_iff.1 w)
    exact ⟨g, h⟩
  obtain ⟨g₁, h₁⟩ := get True
  obtain ⟨g₂, h₂⟩ := get False
  refine ⟨c, m, lt, ⟨g₁, fun i => ?_⟩, g₂, fun i => ?_⟩
  · have u := val g₁ i
    have u' := val (ArtinSoluble.Qb.conj * g₁) i
    rw [if_pos (h₁.2 trivial)] at u
    rw [if_pos ((mem_inducedPlace_conj B re g₁).2 (h₁.2 trivial))] at u'
    exact ⟨u, u'⟩
  · have u := val g₂ i
    have u' := val (ArtinSoluble.Qb.conj * g₂) i
    rw [if_neg h₂.1] at u
    rw [if_neg fun h => h₂.1 ((mem_inducedPlace_conj B re g₂).1 h)] at u'
    exact ⟨u, u'⟩

theorem d_pos : 0 < F.d := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero

theorem weight_vanishes (rep : IsRep S P) (of : e.BelongsTo₂ P) {k : F.Prime → Fin (n + 1) → ℤ} (sp : D.Spaced k)
    (wt : ∀ v, Wild v → ∀ g : F.G, g.1 ∈ v.place.I → ∀ i,
      P.δ v i g - algebraMap ℤ_[p] Λ ↑(F.ε g ^ k v i) ∈ φ '' 𝔷)
    (χ : ↥(valRing e) →+* O) (hZ : ∀ c : ℤ_[p], χ ⟨_, mem_valRing e c⟩ = algebraMap ℤ_[p] O c)
    (hA : ∀ (a : A) (ha : φ a ∈ valRing e), χ ⟨φ a, ha⟩ = 0 ↔ a ∈ 𝔷)
    {R : Subring Λ} (hR : valRing e ≤ R) (Xh : ↥R →+* O) (hX : ∀ r, Xh (Subring.inclusion hR r) = χ r)
    (hlift : ∀ g : F.G, ∃ q : Polynomial ↥R, q.map R.subtype = (P.mat g).charpoly)
    (f : O →+* Ql p) (hf : ∀ c : ℤ_[p], f (algebraMap ℤ_[p] O c) = algebraMap ℤ_[p] (Ql p) c)
    (M : AbsGaloisRat → Matrix (Fin (n + 1)) (Fin (n + 1)) (Ql p))
    (hM : ∀ (x : AbsGaloisRat) (hx : ArtinSoluble.ofAbsGaloisRat p x ∈ F.G) (q : Polynomial ↥R),
      q.map R.subtype = (P.mat ⟨ArtinSoluble.ofAbsGaloisRat p x, hx⟩).charpoly → (M x).charpoly = (q.map Xh).map f) :
    ∀ (a : ℕ) (ν : AbsGaloisRat → Ql p) (k' : ArtinSoluble.GQ → ℤ), 0 < a → a ≤ n + 1 →
      ArtinSoluble.Z.IsChar (ArtinSoluble.C.Zeta.grp D.fld) .univ ν → (∀ g ∈ DworkFamily.St.Gal D.fld, Zero.IsProdOfCharpolyRoots M ν a g) →
      ArtinSoluble.Z.PadicHeckeCharacter.HasSenWeights B ν k' → ∀ w : ℤ, (∀ g : ArtinSoluble.GQ, k' g + k' (ArtinSoluble.Qb.conj * g) = w) → w = 0 := by
  intro a ν k' _ ha hν hE W w hw
  obtain ⟨c, m, lt, hc, hm⟩ := spaced_pairs D B sp
  refine Zero.weight_zero hν hE W (fun g => k (vAt (F := F) B g))
    (hasRootWts D B rep of wt χ hZ hA hR Xh hX hlift f hf M hM) hw hc hm ?_
  have : 2 * a * c ≤ 2 * F.d * (n + 1) * c :=
    Nat.mul_le_mul_right _ (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (ha.trans (Nat.le_mul_of_pos_left _ d_pos)))
  exact_mod_cast lt_of_le_of_lt this lt

end body

variable {p : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ}
  {A Λ O : Type} [CommRing A] [CommRing Λ] [IsLocalRing Λ] [Algebra ℤ_[p] Λ] {φ : A →+* Λ} {𝔷 : Ideal A}
  {P : GPt F n Λ} {e : Eig (n + 1) S Λ} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[p] O]

theorem weight_prod_roots_eq_zero_at_point (D : Num F) (B : ArtinSoluble.Z.Base p) (rep : IsRep S P) (of : e.BelongsTo₂ P) {k : F.Prime → Fin (n + 1) → ℤ}
    (sp : D.Spaced k)
    (wt : ∀ v, Wild v → ∀ g : F.G, g.1 ∈ v.place.I → ∀ i,
      P.δ v i g - algebraMap ℤ_[p] Λ ↑(F.ε g ^ k v i) ∈ φ '' 𝔷)
    (χ : ↥(valRing e) →+* O) (hZ : ∀ c : ℤ_[p], χ ⟨_, mem_valRing e c⟩ = algebraMap ℤ_[p] O c)
    (hA : ∀ (a : A) (ha : φ a ∈ valRing e), χ ⟨φ a, ha⟩ = 0 ↔ a ∈ 𝔷)
    (X : Zero.Rb φ 𝔷 e →+* O) (hXχ : ∀ r : ↥(valRing e), X ⟨r, Ext.le_clos_of_stable _ r.2⟩ = χ r)
    (j : O →+* PadicAlgCl p) (hj : ∀ c : ℤ_[p], j (algebraMap ℤ_[p] O c) = algebraMap ℤ_[p] (PadicAlgCl p) c) :
    ∀ (a : ℕ) (ν : ArtinSoluble.GQ → PadicAlgCl p) (k' : ArtinSoluble.GQ → ℤ), 0 < a → a ≤ n + 1 →
      ArtinSoluble.Z.IsChar (ArtinSoluble.C.Zeta.grp D.fld) Set.univ ν →
      (∀ g ∈ D.fld.fixingSubgroup, ∃ T ≤ CharpolyValuesRoots.charpolyRootsAt rep of X j g, Multiset.card T = a ∧ T.prod = ν g) →
      ArtinSoluble.Z.PadicHeckeCharacter.HasSenWeights B ν k' → ∀ (w : ℤ), (∀ g : ArtinSoluble.GQ, k' g + k' (ArtinSoluble.Qb.conj * g) = w) → w = 0 := by
  intro a ν k' ha0 ha hν hE W w hw
  have ex : ∀ g, ∃ M : Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicAlgCl p), M.charpoly = CharpolyValuesRoots.pol rep of X j g := fun g => by
    obtain ⟨r, hr⟩ : ∃ r : Fin (n + 1) → PadicAlgCl p, CharpolyValuesRoots.charpolyRootsAt rep of X j g = Finset.univ.val.map r := by
      have hl : (CharpolyValuesRoots.charpolyRootsAt rep of X j g).toList.length = n + 1 := by rw [Multiset.length_toList, CharpolyValuesRoots.card_charpolyRootsAt]
      refine ⟨fun i => (CharpolyValuesRoots.charpolyRootsAt rep of X j g).toList.get (i.cast hl.symm), ?_⟩
      rw [Fin.univ_val_map, ← List.ofFn_congr hl, List.ofFn_get, Multiset.coe_toList]
    refine ⟨Matrix.diagonal r, ?_⟩
    rw [Matrix.charpoly_diagonal, CharpolyValuesRoots.pol_eq_prod, hr, Multiset.map_map]
    rfl
  choose M hM using ex
  refine weight_vanishes D B rep of sp wt χ hZ hA (R := Zero.Rb φ 𝔷 e) (Ext.le_clos_of_stable _) X hXχ
    (fun g => ⟨CharpolyValuesRoots.chp rep of g, Polynomial.map_toSubring _ _ _⟩) j hj M (fun x hx q hq => ?_)
    a ν k' ha0 ha hν (fun g hg => ?_) W w hw
  · rw [hM, CharpolyValuesRoots.pol, dif_pos hx, Polynomial.map_map]
    exact congrArg (Polynomial.map (j.comp X)) (Polynomial.map_injective _ Subtype.val_injective
      ((Polynomial.map_toSubring _ _ _).trans hq.symm))
  · obtain ⟨T, h1, h2, h3⟩ := hE g hg
    exact ⟨T, by rw [hM]; exact h1, h2, h3⟩

end ArtinAllFieldsProofs.ClassicalPointWeights.InertiaRootWeights
