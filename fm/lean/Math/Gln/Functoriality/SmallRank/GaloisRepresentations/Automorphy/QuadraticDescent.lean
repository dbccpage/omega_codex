import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.LocalGlobalCompatibility
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.CentralCharacter
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.InducedPrime
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.BrauerNesbitt
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.GaussIntegral
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.TypeAndThorneRelation
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World WeilDeligneTheory SymmetricPowerDeduction.Loc
variable {m l : ℕ} [Fact l.Prime]
section
variable {F : Type} [Field F] [NumberField F]
def Hecke.mul (a b : Hecke F) : Hecke F := ⟨a.χ * b.χ, a.cont.mul b.cont, fun x => by simp [a.triv, b.triv]⟩
def Hecke.pow (a : Hecke F) (n : ℤ) : Hecke F := ⟨a.χ ^ n, a.cont.zpow n, fun x => by simp [a.triv]⟩
theorem cc_dual {π : Cusp F (Fin m)} {ω} (h : π.IsCC ω) : π.dual.IsCC (ω.pow (-1)) := fun φ hφ z g => by
  rw [π.dual_val] at hφ
  obtain ⟨ψ, hψ, rfl⟩ := hφ
  simp [LinearMap.funLeft_apply, adelicOuterInvolution_mul, adelicOuterInvolution_adelicScalar, h ψ hψ, Hecke.pow]
theorem cc_tw {π : Cusp F (Fin m)} {ω} (h : π.IsCC ω) (η : Hecke F) : (π.tw η).IsCC (ω.mul (η.pow m)) :=
  fun φ hφ z g => by
  rw [π.tw_val] at hφ
  obtain ⟨ψ, hψ, rfl⟩ := hφ
  simp [mulFn, adelicDet_mul, adelicDet_adelicScalar, h ψ hψ, Hecke.pow, Hecke.mul]; ring
end
theorem omega_eq (π : C9 m) (φ : Qb →+* ℂ) {ω} (h : π.1.π.IsCC ω) : (automorphicGaloisModel m).ω π φ =
    if h : (InfinitePlace.mk (φ.comp (algebraMap π.1.k Qb))).IsReal then ω.re ⟨_, h⟩ else 1 := by
  show dite _ _ _ = _
  split_ifs with h1 h2 h2
  · rw [π.1.π.cc_unique h1.2.choose_spec h]
  · exact (h2 h1.1).elim
  · exact (h1 ⟨h2, _, h⟩).elim
  · rfl
theorem weakBaseChange_of_strongBaseChange {k k' : Fld} {fd fd'} (h : k ≤ k') {π π'}
    (s : @IsStrongBaseChange k k' { to_finiteDimensional := fd } { to_finiteDimensional := fd' } m h π π') :
    WBC (n := m) ⟨k, fd, π⟩ ⟨k', fd', π'⟩ := ⟨h, ∅, fun P hP _ => s.1 P hP⟩
theorem sq_eq_one_iff_of_ne_zero_unit {u : ℂˣ} (h : u ^ 2 = 1) : u = 1 ∨ u = -1 := by
  have : (u : ℂ) ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val, h, Units.val_one]
  exact (sq_eq_one_iff.1 this).imp (fun h => Units.ext h) fun h => Units.ext h
theorem exists_complexConj_of_embedding (j : Qb →+* ℂ) : ∃ c : G, ∀ z, j (c z) = (starRingEnd ℂ) (j z) := by
  let _ := j.toAlgebra
  let c : ℂ ≃ₐ[ℚ] ℂ := Complex.conjAe.restrictScalars ℚ
  exact ⟨c.restrictNormal Qb, fun z => AlgEquiv.restrictNormal_commutes c Qb z⟩
variable (K : GaloisRepresentationFacts)
include K
theorem automorphicGaloisModel_dual_val (π : C9 m) : ((automorphicGaloisModel m).dual π).1 = ⟨π.1.k, π.1.fd, π.1.π.dual⟩ :=
  C9.or_val _ (regularAlgebraic_dual K π.2)
theorem omega_dual (π : C9 m) (φ) : (automorphicGaloisModel m).ω ((automorphicGaloisModel m).dual π) φ = ((automorphicGaloisModel m).ω π φ)⁻¹ := by
  obtain ⟨ω, h⟩ := π.1.π.exists_cc
  have e : (automorphicGaloisModel m).dual π = ⟨⟨π.1.k, π.1.fd, π.1.π.dual⟩, regularAlgebraic_dual K π.2⟩ := Subtype.ext (automorphicGaloisModel_dual_val K π)
  rw [e, omega_eq _ φ (cc_dual h), omega_eq _ φ h]
  split_ifs
  · exact MonoidHom.ext fun x => zpow_neg_one _
  · exact MonoidHom.ext fun x => by simp
theorem weakBaseChange_unique {τ π π' : FC m} (h : WBC τ π) (h' : WBC τ π') (e : π.k = π'.k) : π = π' := by
  obtain ⟨k, fd, π⟩ := π
  obtain ⟨k', fd', π'⟩ := π'
  obtain rfl : k = k' := e
  have S := (K.satOps m τ.k τ.fd τ.π).2.2.2.2.2
  congr 1
  exact K.satSMO m k fd _ _ ((((S _).1 h).2.and ((S _).1 h').2).mono fun _ _ h => h.1.trans h.2.symm)
theorem residueCard_eq_pow_residueDegree₂ (W : WeilDeligneTheory.T.Weil) {k k' : Fld} (fd : FiniteDimensional ℚ k) (fd' : FiniteDimensional ℚ k')
    (h : k ≤ k') {P : Ideal Zb} (hP : P.IsMaximal) : GaloisComparison.qq k' P = GaloisComparison.qq k P ^ relativeResidueDegree₂ k k' P := by
  obtain ⟨-, f, -, e, -⟩ := W.sub (ptP k fd P hP) (ptP k' fd' P hP) ⟨h, rfl⟩
  have e' : GaloisComparison.qq k' P = GaloisComparison.qq k P ^ f := e
  rw [relativeResidueDegree₂, e', Nat.log_pow (show 1 < GaloisComparison.qq k P from (W.phi (ptP k fd P hP)).2.2.1)]
theorem baseChange_dual₂ (W : WeilDeligneTheory.T.Weil) (τ π : C9 m) (h : WBC τ.1 π.1) :
    WBC ((automorphicGaloisModel m).dual τ).1 ((automorphicGaloisModel m).dual π).1 := by
  rw [automorphicGaloisModel_dual_val K, automorphicGaloisModel_dual_val K]
  have S := K.satOps m τ.1.k τ.1.fd τ.1.π
  refine ((K.satOps m τ.1.k τ.1.fd _).2.2.2.2.2 _).2 ⟨h.1, ?_⟩
  refine ((((S.2.2.2.2.2 _).1 h).2.and S.1).and (K.satOps m π.1.k π.1.fd π.1.π).1).mono fun P hP e => ?_
  refine e.2.trans ?_
  rw [e.1.2, e.1.1, Multiset.map_map, Multiset.map_map, residueCard_eq_pow_residueDegree₂ K W τ.1.fd π.1.fd h.1 hP]
  refine Multiset.map_congr rfl fun a _ => ?_
  simp only [Function.comp, mul_pow, inv_pow, Nat.cast_pow, ← pow_mul, mul_comm (m - 1)]
variable (A : T.ArtinFiniteOrderGaloisToHeckeCharacter) (C : T.CycOf)
include A C
theorem quad {F E₀ : Fld} (hF : TR F) (hE : ImaginaryQuadratic E₀) [NumberField F] [NumberField ↥(F ⊔ E₀)]
    [IsCMField ↥(F ⊔ E₀)] : ∃ (s : G) (η : Hecke F) (χ : Gal F →* ℂˣ), s ∉ Gal E₀ ∧
      CycExt F (F ⊔ E₀) 2 s (IsCMField.complexConj ↥(F ⊔ E₀)).toRingEquiv η ∧ IsArt χ η ∧
      (∀ g, χ g = if (g : G) ∈ Gal E₀ then 1 else -1) ∧ (∀ η', IsEta F E₀ η' ↔ η' = η) ∧
      (∀ x, η.χ x ^ 2 = 1) ∧ ∀ w : RP F, η.re w (-1) = -1 := by
  obtain ⟨fd, _, _, h1, -, h2, -, hc⟩ := K.cmf F E₀ hF hE
  obtain ⟨s, hs, hs'⟩ := exists_cc hF hE
  obtain ⟨σ, η, c⟩ := C F (F ⊔ E₀) 2 (fun g => if g ∈ Gal E₀ then 1 else Multiplicative.ofAdd 1) s
    Nat.prime_two le_sup_left (fun a ha b hb => by
      by_cases x : a ∈ Gal E₀ <;> by_cases y : b ∈ Gal E₀
      · simp [x, y, mul_mem]
      · simp [x, y, mul_mem_cancel_left x]
      · simp [x, y, mul_mem_cancel_right y]
      · simp only [x, y, h2 a ha b hb x y, if_true, if_false]; decide)
    (fun g hg => by by_cases x : g ∈ Gal E₀ <;> simp [x, mem_Gal_sup, hg]) hs (by simp [hs'])
  obtain rfl : σ = (IsCMField.complexConj ↥(F ⊔ E₀)).toRingEquiv :=
    RingEquiv.ext fun a => Subtype.ext ((c.res a).trans (hc s hs hs' a).symm)
  obtain ⟨χ, k, a⟩ := c.eta
  have e : ∀ g, χ g = if (g : G) ∈ Gal E₀ then 1 else -1 := fun g => by
    split_ifs with x
    · exact (k g).2 (mem_Gal_sup.2 ⟨g.2, x⟩)
    · have : χ g ^ 2 = 1 := by
        rw [← map_pow, k, pow_two]; exact mem_Gal_sup.2 ⟨(g * g).2, h2 _ g.2 _ g.2 x x⟩
      exact (sq_eq_one_iff_of_ne_zero_unit this).resolve_left fun h => x (mem_Gal_sup.1 ((k g).1 h)).2
  obtain ⟨η', a', -, p, -, r⟩ := A.2 F χ _ fd fun g h => (k g).2 h
  obtain rfl : η = η' := Hecke.ext' fun x => by rw [a, a']
  refine ⟨s, η, χ, hs', c, a, e, fun η' => ⟨fun ⟨χ', e', a'⟩ => Hecke.ext' fun x => by
    rw [a, a', MonoidHom.ext fun g => (e g).trans (e' g).symm], fun h => h ▸ ⟨χ, e, a⟩⟩,
    p 2 fun g => by rw [e]; split_ifs <;> simp, fun w => ?_⟩
  obtain ⟨j, hj⟩ := exists_ext F w.1.embedding
  obtain ⟨x, hx⟩ := exists_complexConj_of_embedding j
  rw [(r w ⟨x, (h1 x ⟨j, hx⟩).1⟩ ⟨j, by rw [hj, InfinitePlace.mk_embedding], hx⟩).1, e,
    if_neg (h1 x ⟨j, hx⟩).2.1]
theorem automorphicGaloisModel_twist_val {F E₀ : Fld} (hF : TR F) (hE : ImaginaryQuadratic E₀) [NumberField F] {fd} {π : Cusp F (Fin m)} {ra} {η} (e : ∀ η', IsEta F E₀ η' ↔ η' = η)
    (h2 : ∀ x, η.χ x ^ 2 = 1) : (automorphicGaloisModel m).tw E₀ ⟨⟨F, fd, π⟩, ra⟩ = ⟨⟨F, fd, π.tw η⟩, regularAlgebraic_twist_finite_order K ra two_pos h2⟩ := by
  have h : ∃ η, IsEta F E₀ η := ⟨η, (e η).2 rfl⟩
  show (dite _ _ _ : C9 m) = _
  rw [dif_pos h, (e _).1 h.choose_spec]
  exact Subtype.ext (C9.or_val _ (regularAlgebraic_twist_finite_order K ra two_pos h2))
theorem omega_tw (F E₀ τ φ) (hF : TR F) (hE : ImaginaryQuadratic E₀) (hk : (automorphicGaloisModel m).fld τ = F) :
    (automorphicGaloisModel m).ω ((automorphicGaloisModel m).tw E₀ τ) φ (-1) = (-1) ^ m * (automorphicGaloisModel m).ω τ φ (-1) := by
  obtain ⟨⟨k, fd, π⟩, ra⟩ := τ
  obtain rfl : k = F := hk
  obtain ⟨_, _, _, -⟩ := K.cmf k E₀ hF hE
  have : NumberField k := { to_finiteDimensional := fd }
  obtain ⟨s, η, χ, -, -, -, -, e, h2, r⟩ := quad K A C hF hE
  obtain ⟨ω, h⟩ := π.exists_cc
  have := hF.2
  have w := IsTotallyReal.isReal (InfinitePlace.mk (φ.comp (algebraMap k Qb)))
  have e1 := (omega_eq ⟨⟨k, fd, π.tw η⟩, regularAlgebraic_twist_finite_order K ra two_pos h2⟩ φ (cc_tw h η)).trans (dif_pos w)
  have e2 := (omega_eq ⟨⟨k, fd, π⟩, ra⟩ φ h).trans (dif_pos w)
  rw [automorphicGaloisModel_twist_val K A C hF hE e h2, e1, e2, ← r ⟨_, w⟩, mul_comm, ← zpow_natCast]
  rfl
theorem ne_tw (hm : Odd m) {F E₀ τ} (hF : TR F) (hE : ImaginaryQuadratic E₀) (hk : (automorphicGaloisModel m).fld τ = F) :
    τ ≠ (automorphicGaloisModel m).tw E₀ τ := fun h => by
  have := omega_tw K A C F E₀ τ (IsAlgClosed.lift (R := ℚ) (S := Qb) (M := ℂ)).toRingHom hF hE hk
  rw [← h, hm.neg_one_pow, eq_comm, mul_eq_right, Units.ext_iff] at this
  norm_num at this
variable (G' : ArthurClozelCyclicBaseChange)
include G'
theorem ac_up (hm : 0 < m) (F E₀ τ) (hF : TR F) (hE : ImaginaryQuadratic E₀) (hk : (automorphicGaloisModel m).fld τ = F)
    (ne : τ ≠ (automorphicGaloisModel m).tw E₀ τ) : ∃ π : C9 m, π.1.k = F ⊔ E₀ ∧ WBC τ.1 π.1 ∧ (automorphicGaloisModel m).cj π = π ∧
      ∀ (_ : NumberField F) (_ : NumberField ↥(F ⊔ E₀)) τ' π', HEq τ' τ.1.π → HEq π' π.1.π →
        IsStrongBaseChange (n := m) (le_sup_left : F ≤ F ⊔ E₀) τ' π' := by
  obtain ⟨⟨k, fd, π⟩, ra⟩ := τ
  obtain rfl : k = F := hk
  obtain ⟨fd', _, cm, -⟩ := K.cmf k E₀ hF hE
  have : NumberField k := { to_finiteDimensional := fd }
  obtain ⟨s, η, χ, -, c, -, -, e, h2, r⟩ := quad K A C hF hE
  obtain ⟨π', s1, s2⟩ := (G' _ _ _ _ _ _ c Nat.prime_two).1 m π hm fun h => ne (by
    rw [automorphicGaloisModel_twist_val K A C hF hE e h2]; simp only [h]; rfl)
  have ra' : π'.IsRegularAlgebraic := ra.elim fun a w => ⟨_, weight_of_embeddingParam_eq K _ (fun τ => congrArg pz (s1.2.1 τ)) w⟩
  exact ⟨⟨⟨_, fd', π'⟩, ra'⟩, rfl, weakBaseChange_of_strongBaseChange _ s1, Subtype.ext ((automorphicGaloisModel_conj_val K _ cm).trans (by rw [s2])),
    fun _ _ _ _ a b => by cases a; cases b; exact s1⟩
theorem ac_down (hm : 0 < m) (F E₀) (π : C9 m) (hF : TR F) (hE : ImaginaryQuadratic E₀) (hk : π.1.k = F ⊔ E₀)
    (h : (automorphicGaloisModel m).cj π = π) : ∃ τ : C9 m, τ.1.k = F ∧ WBC τ.1 π.1 := by
  obtain ⟨⟨k, fd, π⟩, ra⟩ := π
  obtain rfl : k = F ⊔ E₀ := hk
  obtain ⟨-, _, cm, -⟩ := K.cmf F E₀ hF hE
  have : NumberField F := { to_finiteDimensional := hF.1 }
  obtain ⟨s, η, χ, -, c, -⟩ := quad K A C hF hE
  obtain ⟨τ, s1⟩ := ((G' _ _ _ _ _ _ c Nat.prime_two).2.1 m π hm
    (FC.mk_inj ((automorphicGaloisModel_conj_val K ⟨⟨_, fd, π⟩, ra⟩ cm).symm.trans (congrArg Subtype.val h)))).1
  refine ⟨⟨⟨F, hF.1, τ⟩, (K.wtOps F m τ).2.2.2.1.2 fun φ => ?_⟩, rfl, weakBaseChange_of_strongBaseChange _ s1⟩
  obtain ⟨j, hj⟩ := exists_ext F φ
  have := (K.wtOps _ m π).2.2.2.1.1 ra (j.comp (algebraMap ↥(F ⊔ E₀) Qb))
  rw [((K.wtOps _ m π).1 _).1, s1.2.1] at this
  rw [((K.wtOps F m τ).1 _).1, ← hj]; exact this
theorem ac_fibre (hm : Odd m) (F E₀) (τ τ' π : C9 m) (hF : TR F) (hE : ImaginaryQuadratic E₀) (hk : π.1.k = F ⊔ E₀)
    (h1 : τ.1.k = F) (h2 : τ'.1.k = F) (b : WBC τ.1 π.1) (b' : WBC τ'.1 π.1) :
    τ' = τ ∨ τ' = (automorphicGaloisModel m).tw E₀ τ := by
  obtain ⟨π₁, k1, w1, c1, s1⟩ := ac_up K A C G' hm.pos F E₀ τ hF hE h1 (ne_tw K A C hm hF hE h1)
  obtain ⟨π₂, k2, w2, -, s2⟩ := ac_up K A C G' hm.pos F E₀ τ' hF hE h2 (ne_tw K A C hm hF hE h2)
  obtain rfl : π₁ = π := Subtype.ext (weakBaseChange_unique K w1 b (k1.trans hk.symm))
  obtain rfl : π₂ = π₁ := Subtype.ext (weakBaseChange_unique K w2 b' (k2.trans hk.symm))
  obtain ⟨⟨k, fd, π⟩, ra⟩ := π₂
  obtain rfl : k = F ⊔ E₀ := hk
  obtain ⟨⟨k, fd1, τ⟩, ra1⟩ := τ
  obtain rfl : k = F := h1
  obtain ⟨⟨k', fd2, τ'⟩, ra2⟩ := τ'
  obtain rfl : k' = k := h2
  obtain ⟨-, _, cm, -⟩ := K.cmf k' E₀ hF hE
  have : NumberField k' := { to_finiteDimensional := hF.1 }
  obtain ⟨s, η, χ, -, c, -, -, e, h2, -⟩ := quad K A C hF hE
  obtain ⟨i, hi⟩ := ((G' _ _ _ _ _ _ c Nat.prime_two).2.1 m π hm.pos
    (FC.mk_inj ((automorphicGaloisModel_conj_val K ⟨⟨_, fd, π⟩, ra⟩ cm).symm.trans (congrArg Subtype.val c1)))).2 τ τ'
    (s1 _ _ _ _ .rfl .rfl) (s2 _ _ _ _ .rfl .rfl)
  have tt : ∀ x : Cusp k' (Fin m), (x.tw η).tw η = x := fun x => Subtype.ext (by
    rw [Cusp.tw_val, Cusp.tw_val, ← Submodule.map_comp]
    refine (congrArg (fun f => Submodule.map f _) (LinearMap.ext fun f => funext fun g => ?_)).trans
      (Submodule.map_id _)
    simp [mulFn, ← mul_assoc, ← pow_two, ← Units.val_pow_eq_pow_val, h2])
  have : (fun π => π.tw η)^[i] τ = τ ∨ (fun π => π.tw η)^[i] τ = τ.tw η := by
    clear hi
    induction i with
    | zero => exact .inl rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ih.symm.imp (fun h => by rw [h, tt]) fun h => by rw [h]
  rw [automorphicGaloisModel_twist_val K A C hF hE e h2]
  subst hi
  exact this.imp (fun h => by simp [h]) fun h => by simp [h]
end AutomorphicRepresentationsGL
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World WeilDeligneTheory SymmetricPowerDeduction.Loc
theorem aut_ext_aux (A M N : Type) [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A] [Field M] [Field N]
    [IsAlgClosed M] [IsAlgClosed N] [CharZero M] [CharZero N] [Algebra A M] [Algebra A N] (e₀ : M ≃+* N) :
    ∃ σ : M ≃+* N, ∀ a, σ (algebraMap A M a) = algebraMap A N a := by
  obtain ⟨s, hv⟩ := exists_isTranscendenceBasis ℚ M
  have hw := (AlgEquiv.ofRingEquiv (R := ℚ) (f := e₀) (by simp)).isTranscendenceBasis hv
  rw [Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ A] at hv hw
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hv
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hw
  let e := hv.1.aevalEquiv.symm.trans hw.1.aevalEquiv
  refine ⟨IsAlgClosure.equivOfEquiv M N e.toRingEquiv, fun a => ?_⟩
  have := IsAlgClosure.equivOfEquiv_algebraMap M N e.toRingEquiv (algebraMap A _ a)
  rw [← IsScalarTower.algebraMap_apply] at this
  rw [this]
  exact congrArg Subtype.val (e.commutes a)
theorem aut_ext {A : Type} [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A] (i j : A →+* ℂ) :
    ∃ σ : ℂ ≃+* ℂ, ∀ a, σ (i a) = j a :=
  @aut_ext_aux A ℂ ℂ _ _ _ _ _ _ _ _ _ i.toAlgebra j.toAlgebra (RingEquiv.refl ℂ)
theorem fixed_mem (M : IntermediateField ℚ ℂ) [FiniteDimensional ℚ M] {a : ℂ}
    (h : ∀ σ : ℂ ≃+* ℂ, (∀ x ∈ M, σ x = x) → σ a = a) : a ∈ M := by
  by_cases ha : IsAlgebraic M a
  · have hi := ha.isIntegral
    have fd := IntermediateField.adjoin.finiteDimensional hi
    have : FiniteDimensional ℚ (IntermediateField.adjoin M {a}) := Module.Finite.trans M _
    have key : ∀ b ∈ (minpoly M a).aroots ℂ, b = a := fun b hb => by
      let j := (IntermediateField.algHomAdjoinIntegralEquiv M hi).symm ⟨b, hb⟩
      obtain ⟨σ, hσ⟩ := aut_ext (IntermediateField.adjoin M {a}).subtype j.toRingHom
      have e := hσ (IntermediateField.AdjoinSimple.gen M a)
      have e' : j (IntermediateField.AdjoinSimple.gen M a) = b :=
        IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen M hi _
      exact e'.symm.trans (e.symm.trans (h σ fun x hx => (hσ (algebraMap M _ ⟨x, hx⟩)).trans (j.commutes _)))
    have sep := (Algebra.IsSeparable.isSeparable M (IntermediateField.AdjoinSimple.gen M a))
    rw [IsSeparable, IntermediateField.minpoly_gen] at sep
    have c := Polynomial.card_rootSet_eq_natDegree sep (IsAlgClosed.splits ((minpoly M a).map (algebraMap M ℂ)))
    have d : (minpoly M a).natDegree ≤ 1 := by
      rw [← c]
      exact Fintype.card_le_one_iff.2 fun x y => Subtype.ext
        ((key _ (by simpa [Polynomial.rootSet] using x.2)).trans (key _ (by simpa [Polynomial.rootSet] using y.2)).symm)
    obtain ⟨x, hx⟩ := minpoly.natDegree_eq_one_iff.1 (le_antisymm d (minpoly.natDegree_pos hi))
    exact hx ▸ x.2
  · exfalso
    have i : AlgebraicIndepOn M id {a} :=
      (algebraicIndependent_singleton_iff (⟨a, rfl⟩ : ({a} : Set ℂ))).2 ha
    obtain ⟨s, hs, hv⟩ := exists_isTranscendenceBasis_superset i
    have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hv
    let t : MvPolynomial s M ≃ₐ[M] MvPolynomial s M := AlgEquiv.ofAlgHom
      (MvPolynomial.aeval fun x => MvPolynomial.X x + 1) (MvPolynomial.aeval fun x => MvPolynomial.X x - 1)
      (by ext; simp) (by ext; simp)
    let e := (hv.1.aevalEquiv.symm.trans t).trans hv.1.aevalEquiv
    have E := IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ e.toRingEquiv
    have := h (IsAlgClosure.equivOfEquiv ℂ ℂ e.toRingEquiv) fun x hx => by
      have := E (algebraMap M _ ⟨x, hx⟩)
      exact this.trans (congrArg Subtype.val (e.commutes _))
    have e2 := E (hv.1.aevalEquiv (MvPolynomial.X ⟨a, hs rfl⟩))
    have l1 : algebraMap _ ℂ (hv.1.aevalEquiv (MvPolynomial.X ⟨a, hs rfl⟩)) = a := by
      rw [AlgebraicIndependent.algebraMap_aevalEquiv]; simp
    have l2 : algebraMap _ ℂ (e.toRingEquiv (hv.1.aevalEquiv (MvPolynomial.X ⟨a, hs rfl⟩))) = a + 1 := by
      show algebraMap _ ℂ (hv.1.aevalEquiv (t (hv.1.aevalEquiv.symm (hv.1.aevalEquiv _)))) = _
      rw [AlgEquiv.symm_apply_apply, AlgebraicIndependent.algebraMap_aevalEquiv]; simp [t]
    rw [l1, l2, this] at e2
    simp at e2
variable {m : ℕ} (K : GaloisRepresentationFacts) (P : GalP) (D : T.WeilDeligneFacts) (B : Bas)
include K P D B
theorem weaklyCompatible_galoisRep (hm : 0 < m) {π : FC m} (h : π.Pol ∨ ∃ e, π.RegularAlgebraicEssSelfDual e) {a} (w : π.π.Wt a) :
    IsWeaklyCompatibleFamily π.k π.r fun τ => Finset.univ.val.map fun i : Fin m => a τ i + ((m : ℤ) - 1 - i) := by
  obtain ⟨M, fM, hM⟩ := (P.clozel _ m π.π ⟨a, w⟩).2
  obtain ⟨S, hS⟩ := K.satGal.1 m π
  refine ⟨M, S, fun R => if R.IsMaximal ∧ Off S R then polyOf (π.sat R) else 0, fM, fun R i => ?_,
    fun l _ ι => ?_⟩
  · beta_reduce
    split_ifs with c
    · refine fixed_mem M fun σ hσ => ?_
      have := ((B.recX (π.pt R c.1)).2.2.2 m _ _ σ (B.locF _ m π.π _).1.1 (hS R c.1 c.2 c.1).1 (hM σ hσ _)).2.2
      have e : π.sat R = (π.sat R).map σ := by rw [FC.sat, dif_pos c.1]; exact this
      have : (polyOf (π.sat R)).map σ.toRingHom = polyOf (π.sat R) := by
        conv_rhs => rw [e]
        simp [polyOf, Polynomial.map_multiset_prod]
      conv_rhs => rw [← this]
      simp
    · simp
  · have g := isGal P hm h l ι
    refine ⟨g.rep, g.ss, fun R hR => ⟨fun nl o => ?_, fun hl => ⟨g.dR a w R hR hl, fun o => ?_⟩⟩⟩
    · have u := (hS R hR o hR).2.1
      rw [← g.ne R hR nl] at u
      have r := (isRep_genericFibre g.rep).mono (inf_le_right (a := Dec R))
      refine ⟨(D.unr l m (π.pt R hR) ι _ nl r).1 u, fun φ hφ => ?_⟩
      beta_reduce
      rw [if_pos ⟨hR, o⟩, FC.sat, dif_pos hR, ← g.ne R hR nl]
      exact D.frob l m (π.pt R hR) ι _ nl r u φ hφ
    · have s := (hS R hR o hR).1
      exact (g.iw R hR hl (((B.recX (π.pt R hR)).2.1 m _ hm (B.locF _ m π.π _).1.1).2 (.inr s))).2.2 s
omit K P D B in
theorem dens_sdiff (h : WeilDeligneTheory.Cheb) {L : Set ℕ} (hL : HasDirichletDensityOne L) (S : Finset ℕ) : HasDirichletDensityOne (L \ S) := by
  have := nf ⊥
  let e : 𝓞 (⊥ : Fld) ≃+* 𝓞 ℚ := RingOfIntegers.mapRingEquiv (IntermediateField.botEquiv ℚ Qb).toRingEquiv
  have fin : {v : HeightOneSpectrum (𝓞 (⊥ : Fld)) | Ideal.absNorm v.asIdeal ∈ (S : Set ℕ)}.Finite :=
    (S.finite_toSet.biUnion fun n _ => (Ideal.finite_setOfPred_absNorm_eq n).preimage
      (f := HeightOneSpectrum.asIdeal) fun _ _ _ _ h => HeightOneSpectrum.ext h).subset fun v hv =>
      Set.mem_biUnion hv rfl
  have z := den_zero_of_le hL one_pos (den_compl hL) (den_equiv e.symm S (cheb_fin h ⊥ fin))
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub z
  rw [sub_zero] at this
  refine this.congr' ?_
  filter_upwards [ev_sum hL one_pos] with s hs
  rw [primeIdealZetaSum_univ₂, primeIdealZetaSum_eq_tsum_indicator₂, primeIdealZetaSum_eq_tsum_indicator₂, eq_div_iff hs.2.ne', sub_mul, div_mul_cancel₀ _ hs.2.ne', one_mul,
    ← hs.1.tsum_sub (hs.1.indicator _)]
  congr 1; funext v
  by_cases h1 : Ideal.absNorm v.asIdeal ∈ L <;> by_cases h2 : Ideal.absNorm v.asIdeal ∈ S <;> simp [h1, h2]
omit K P D B in
theorem isWeaklyCompatibleFamily_restrict (W : WeilDeligneTheory.T.Weil) (Q : PadicHodgeFacts) (cl : T.Cliff) {k k' : Fld} (fd : FiniteDimensional ℚ k)
    (fd' : FiniteDimensional ℚ k') (le : k ≤ k') {R H} (h : IsWeaklyCompatibleFamily (n := m) k R H) :
    IsWeaklyCompatibleFamily k' R fun τ => H (τ.comp (IntermediateField.inclusion le).toRingHom) := by
  obtain ⟨M, S, q, fM, hq, h⟩ := h
  refine ⟨M, S, fun x => polyOf ((q x).roots.map (· ^ relativeResidueDegree₂ k k' x)), fM, fun x i => ?_, fun l _ ι => ?_⟩
  · refine fixed_mem M fun σ hσ => ?_
    have e1 : (q x).map σ.toRingHom = q x := Polynomial.ext fun i => by simp [hσ _ (hq x i)]
    have e2 : (q x).roots.map σ = (q x).roots := by
      conv_rhs => rw [← e1]
      exact (Polynomial.roots_map_of_injective_of_card_eq_natDegree σ.toRingHom.injective
        (IsAlgClosed.card_roots_eq_natDegree))
    have : (polyOf ((q x).roots.map (· ^ relativeResidueDegree₂ k k' x))).map σ.toRingHom =
        polyOf ((q x).roots.map (· ^ relativeResidueDegree₂ k k' x)) := by
      conv_rhs => rw [← e2]
      simp [polyOf, Polynomial.map_multiset_prod]
    beta_reduce
    conv_rhs => rw [← this]
    simp
  · obtain ⟨r, ss, h⟩ := h l ι
    refine ⟨r.mono (gal_anti le), cl m l k k' _ fd' le (isRep_genericFibre r).1 ss, fun x hx => ⟨fun nl o => ?_, fun hl => ?_⟩⟩
    · obtain ⟨u, c⟩ := (h x hx).1 nl o
      refine ⟨u.mono le, fun φ hφ => ?_⟩
      let X := ptP k fd x hx
      let Y := ptP k' fd' x hx
      obtain ⟨e1, f, -, e2, e3, -⟩ := W.sub X Y ⟨le, rfl⟩
      have hf : relativeResidueDegree₂ k k' x = f := by
        rw [relativeResidueDegree₂, show GaloisComparison.qq k' x = GaloisComparison.qq k x ^ f from e2, Nat.log_pow (show 1 < GaloisComparison.qq k x from (W.phi X).2.2.1)]
      have m1 : φ ∈ Y.W := Subgroup.subset_closure hφ
      have m2 : φ ∈ X.W := (e1 ▸ m1 : φ ∈ X.W ⊓ Gal Y.k).1
      have d1 : deg k x φ = f := by rw [show deg k x φ = _ from e3 φ m1, ((W.ker Y φ m1).2).2 hφ, mul_one]
      have p := W.phi X
      have dp : ∀ j : ℕ, deg X.k X.P (Phi X.k X.P ^ j) = -j := fun j => by
        induction j with
        | zero => simpa using ((W.ker X 1 (one_mem _)).1).2 (one_mem _)
        | succ j ih =>
          rw [pow_succ, W.mul X _ (pow_mem p.1 j) _ p.1, ih, p.2.1]
          push_cast; ring
      have i1 : φ * Phi k x ^ f ∈ LocalInertiaGroup k x := ((W.ker X _ (mul_mem m2 (pow_mem p.1 f))).1).1 (by
        rw [W.mul X _ m2 _ (pow_mem p.1 f), show deg X.k X.P _ = _ from d1, dp f]; ring)
      have g1 : Phi k x ∈ Gal k := ((W.le X).2 p.1).2
      have g2 : φ ∈ Gal k := gal_anti le hφ.1
      have e : gen (R l ι) φ⁻¹ = gen (R l ι) (Phi k x) ^ f := by
        have := u _ i1
        rw [(isRep_genericFibre r).1 _ g2 _ (pow_mem g1 f), (isRep_genericFibre r).1.pow g1] at this
        rw [(isRep_genericFibre r).1.inv g2, eq_inv_of_mul_eq_one_right this]
      have fr : IsFrob k x (Phi k x)⁻¹ := ((W.ker X _ (inv_mem p.1)).2).1 (by
        have := W.mul X _ p.1 _ (inv_mem p.1)
        rw [mul_inv_cancel, ((W.ker X 1 (one_mem _)).1).2 (one_mem _), p.2.1] at this
        omega)
      have c1 := c _ fr
      rw [inv_inv, ← Matrix.charpoly_map] at c1
      beta_reduce
      rw [e, hf, ← Matrix.charpoly_map, Units.val_pow_eq_pow_val, Matrix.map_pow]
      refine GaloisRepresentationBasics.charpoly_pow₂ (M := (q x).roots) ?_ f
      rw [← c1]
      exact (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (Matrix.charpoly_monic _)
        IsAlgClosed.card_roots_eq_natDegree).symm
    · have r' := r.mono ((inf_le_right (a := Dec x)).trans (gal_anti le))
      refine ⟨?_, fun o => Q.cris_res m l k k' x _ _ le fd' r' (.refl _ _) (((h x hx).2 hl).2 o)⟩
      have := Q.deRhamRestrict m l k k' x _ _ _ 0 le fd' r' (by rw [cyclotomicTwist_zero]; exact .refl _ _) ((h x hx).2 hl).1
      simp only [sub_zero, Multiset.map_id'] at this
      exact this
theorem den (W : WeilDeligneTheory.T.Weil) (Q : PadicHodgeFacts) (ch : WeilDeligneTheory.Cheb) (hm : 0 < m) (F E₀) (π : C9 m) (N : Fld)
    (h : (automorphicGaloisModel m).RC F E₀ π) (fN : FiniteDimensional ℚ N) (le : F ⊔ E₀ ≤ N)
    (i : ∃ S : Finset ℕ, ∀ (l : ℕ) [Fact l.Prime], l ∉ S → ∀ ι, Irr (Gal N) (gen (π.1.r l ι))) :
    ∃ 𝓛, HasDirichletDensityOne 𝓛 ∧ ∀ (l : ℕ) [Fact l.Prime], l ∈ 𝓛 → ∀ ι, Irr (Gal N ⊓ Gal (cyc l)) (red (π.1.r l ι)) := by
  obtain ⟨S, i⟩ := i
  obtain ⟨a, w⟩ := π.2
  have hk : π.1.k = F ⊔ E₀ := h.2.2.1
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota 2
  obtain ⟨L, dL, hL⟩ := P.residualIrreducibilityDensityOne₂ m N _ _ fN (isWeaklyCompatibleFamily_restrict W Q K.cliff π.1.fd fN (hk ▸ le)
    (weaklyCompatible_galoisRep K P D B hm (.inl (pol_of K (.inl ⟨_, _, h⟩))) w)) fun τ => by
      obtain ⟨j, hj⟩ := exists_ext π.1.k (ι.symm.toRingHom.comp
        (τ.comp (IntermediateField.inclusion (hk ▸ le : π.1.k ≤ N)).toRingHom))
      have := htOf_reg ι (fun τ => (w τ).1) j
      rw [htOf, hj, ← RingHom.comp_assoc] at this
      simpa using this
  exact ⟨L \ S, dens_sdiff ch dL S, fun l _ hl ι => hL l ι hl.1 (i l hl.2 ι)⟩
end AutomorphicRepresentationsGL
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World WeilDeligneTheory SymmetricPowerDeduction.Loc
variable {m l : ℕ} [Fact l.Prime]
theorem exists_enum {α : Type} (φ : Multiset α) : ∃ f : Fin φ.card → α, φ = Finset.univ.val.map f := by
  refine ⟨fun i => ((Fintype.equivFinOfCardEq (Multiset.card_coe φ)).symm i).1, ?_⟩
  conv_lhs => rw [← Multiset.map_univ_coe φ, ← Multiset.map_univ_val_equiv
    (Fintype.equivFinOfCardEq (Multiset.card_coe φ)).symm, Multiset.map_map]
  rfl
theorem exists_unramified_character_of_unramified {x : Pt} {a : BoundedIrreducibleWeilCharacter x.k x.P} (W : WeilDeligneTheory.T.Weil) (h : IsUnramifiedIrreducible a) : ∃ c : x.W →* ℂ, a.1 = subgroupExtendByZero₃ c ∧
    ∀ g : x.W, (g : G) ∈ LocalInertiaGroup x.k x.P → c g = 1 := by
  obtain ⟨n, ρ, -, -, -, e⟩ := a.2
  have : n = 1 := by
    have := h 1 (one_mem _)
    rw [e, ch, subgroupExtendByZero₃, dif_pos (one_mem _)] at this
    simpa [show (⟨1, one_mem _⟩ : WW x.k x.P) = 1 from rfl] using this
  subst this
  have e' : a.1 = subgroupExtendByZero₃ (Matrix.detMonoidHom.comp ρ) := by
    rw [e, ch]; congr 1; funext g; simp [Matrix.trace, Matrix.det_unique]
  exact ⟨_, e', fun g hg => by have := h g hg; rwa [e', subgroupExtendByZero₃, dif_pos g.2] at this⟩
theorem prod_sat (W : WeilDeligneTheory.T.Weil) (H : LocalLanglandsGL) (x : Pt) {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin m) x.v)} (g : ρ.Good) {ω}
    (c : IsLocalCentralCharacter ρ ω) (u : Unr (rec' x _ ρ)) :
    (sat (rec' x _ ρ)).prod = ω (weilReciprocityMap x ⟨_, (W.phi x).1⟩) := by
  obtain ⟨n, f, hf⟩ : ∃ (n : ℕ) (f : Fin n → _), rec' x _ ρ = Finset.univ.val.map f := ⟨_, exists_enum _⟩
  have u' : ∀ i, (f i).1.2 = 0 ∧ IsUnramifiedIrreducible (f i).1.1 := fun i => u (f i) (by rw [hf]; simp)
  choose a ha hb using fun i => exists_unramified_character_of_unramified W (u' i).2
  have q0 : (x.q : ℂ) ≠ 0 := by have := (W.phi x).2.2.1; exact_mod_cast (by omega : x.q ≠ 0)
  have d1 : deg x.k x.P 1 = 0 := ((W.ker x 1 (one_mem _)).1).2 (one_mem _)
  let σ : x.W →* Mat _ ℂ :=
    { toFun := fun w => diagonal fun i => a i w * nrm x.k x.P (f i).2 w
      map_one' := by simp [nrm, d1]
      map_mul' := fun v w => by
        rw [diagonal_mul_diagonal]; congr 1; funext i
        simp only [nrm, map_mul, Subgroup.coe_mul, W.mul x _ v.2 _ w.2, Int.cast_add, add_mul, Complex.cpow_add _ _ q0]
        ring }
  have := ((Classical.epsilon_spec H).1 x).cc _ ρ ω _ σ g c ⟨⊥, inferInstance, fun w hw _ => by
    simp [σ, hb _ w hw, nrm, ((W.ker x w w.2).1).2 hw]⟩ (by
      funext w
      rw [show Classical.epsilon IsRecs x _ ρ = _ from hf]
      rw [chP, Multiset.map_map, ← Finset.sum_eq_multiset_sum, Finset.sum_apply]
      by_cases h : w ∈ x.W <;> simp [ch, subgroupExtendByZero₃, h, σ, Matrix.trace, seg, (u' _).1, ha])
    ⟨_, (W.phi x).1⟩
  rw [← this, hf]
  rw [sat, Multiset.map_map, ← Finset.prod_eq_multiset_prod]
  simp [σ, locOf, ha, subgroupExtendByZero₃, nrm, (W.phi x).2.1]
  exact Finset.prod_congr rfl fun i _ => congrArg (· * _)
    ((congrFun (ha i) _).trans (dif_pos (W.phi x).1))
section
variable {F : Type} [Field F] [NumberField F]
theorem fin_order (ω : Hecke F) (h : ∀ a, ω.χ (a, 1) = 1) : ∃ n : ℕ, 0 < n ∧ ∀ x, ω.χ x ^ n = 1 := by
  have c : Continuous fun y : IntegralFiniteAdeleUnits F => (ω.χ (1, y.1) : ℂ) := Units.continuous_val.comp (ω.cont.comp (by fun_prop))
  have : CompactSpace (IntegralFiniteAdeleUnits F) := isCompact_iff_compactSpace.1 isCompact_UO
  have td : TotallyDisconnectedSpace (FiniteAdeles₄ F) := ⟨fun s _ hs a ha b hb => ext_ev fun v =>
    (hs.image _ (ev_cont v).continuousOn).subsingleton ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩⟩
  have : TotallyDisconnectedSpace (FiniteAdeles₄ F)ˣ := ⟨fun s _ hs a ha b hb => Units.ext
    ((hs.image _ Units.continuous_val.continuousOn).subsingleton ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)⟩
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (G := IntegralFiniteAdeleUnits F) (U := {y | ‖(ω.χ (1, y.1) : ℂ) - 1‖ < 1})
    (isOpen_lt (c.sub continuous_const).norm continuous_const) (by simp [show ((1, 1) : IdeleGroup₃ F) = 1 from rfl])
  have k1 : ∀ y ∈ U, ω.χ (1, y.1) = 1 := fun y hy => Units.ext (AdelicSymplecticBasics.no_small (ω.unit (by
      simp [abI, mem_integralFiniteAdeleUnits_iff.1 y.2])) fun k => by
    have := hU (pow_mem hy k)
    rwa [Set.mem_ofPred_eq, SubmonoidClass.coe_pow, show ((1, y.1 ^ k) : IdeleGroup₃ F) = (1, y.1) ^ k by simp, map_pow,
      Units.val_pow_eq_pow_val] at this)
  have op : IsOpen (ω.χ.ker : Set (IdeleGroup₃ F)) := by
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (mem_of_superset ((isOpen_univ.prod
      (isOpen_integralFiniteAdeleUnits.isOpenMap_subtype_val _ U.isOpen)).mem_nhds ⟨trivial, 1, one_mem U, rfl⟩) ?_)
    rintro ⟨a, _⟩ ⟨-, y, hy, rfl⟩
    show ω.χ _ = 1
    rw [show ((a, y.1) : IdeleGroup₃ F) = (a, 1) * (1, y.1) by simp, map_mul, h, k1 y hy, one_mul]
  obtain ⟨C, hC, hx⟩ := idele_cpt (K := F)
  have lc : IsLocallyConstant ω.χ := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    filter_upwards [(op.preimage (continuous_const_mul x⁻¹)).mem_nhds (by simp)] with y hy
    have : ω.χ (x⁻¹ * y) = 1 := hy
    rw [map_mul, map_inv, inv_mul_eq_one] at this; exact this.symm
  have fin : (ω.χ.range : Set ℂˣ).Finite := by
    have : CompactSpace C := isCompact_iff_compactSpace.1 hC
    refine ((lc.comp_continuous (continuous_subtype_val (p := (· ∈ C)))).range_finite).subset ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨q, t, e⟩ := hx x
    exact ⟨⟨_, e⟩, by simp [ω.triv, show ω.χ (aI t) = 1 from h _]⟩
  have : Finite ω.χ.range := fin
  exact ⟨Nat.card ω.χ.range, Nat.card_pos, fun x =>
    congrArg Subtype.val (pow_card_eq_one' (x := (⟨_, x, rfl⟩ : ω.χ.range)))⟩
theorem dual_tw (π : Cusp F (Fin m)) (η : Hecke F) : (π.tw η).dual = π.dual.tw (η.pow (-1)) := Subtype.ext (by
  rw [Cusp.dual_val, Cusp.tw_val, Cusp.tw_val, Cusp.dual_val, ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1; ext f g; simp [mulFn, LinearMap.funLeft_apply, adelicDet_adelicOuterInvolution, Hecke.pow])
end
variable (K : GaloisRepresentationFacts)
include K
theorem tw_sd (A : T.ArtinFiniteOrderGaloisToHeckeCharacter) (C : T.CycOf) (F E₀ τ) (hE : ImaginaryQuadratic E₀) (h : (automorphicGaloisModel m).SD F τ) :
    (automorphicGaloisModel m).SD F ((automorphicGaloisModel m).tw E₀ τ) := by
  obtain ⟨hF, hk, t, ra, sd⟩ := (sd_iff K).1 h
  obtain ⟨⟨k, fd, π⟩, ra⟩ := τ
  obtain rfl : k = F := hk
  obtain ⟨_, _, _, -⟩ := K.cmf k E₀ hF hE
  have : NumberField k := { to_finiteDimensional := fd }
  obtain ⟨s, η, χ, -, -, -, -, e, h2, -⟩ := quad K A C hF hE
  rw [automorphicGaloisModel_twist_val K A C hF hE e h2, sd_iff K]
  refine ⟨hF, rfl, t, regularAlgebraic_twist_finite_order K ra two_pos h2, (dual_tw π η).trans ?_⟩
  rw [show π.dual = π from sd, show η.pow (-1) = η from Hecke.ext' fun x => by
    rw [show (η.pow (-1)).χ x = (η.χ x)⁻¹ from zpow_neg_one _, inv_eq_of_mul_eq_one_right ((pow_two _).symm.trans (h2 x))]]
theorem wt_sym {F : Type} [Field F] [NumberField F] [IsCMField F] {π : Cusp F (Fin m)} (h : π.IsRegularAlgebraicConjSelfDual) {a}
    (w : π.Wt a) (τ : F →+* ℂ) (i) :
    a (τ.comp (IsCMField.complexConj F).toRingEquiv.symm.toRingHom) i = -a τ i.rev := by
  have h1 : (π.cj (IsCMField.complexConj F).toRingEquiv).Wt _ := weight_of_embeddingParam_eq K
    (fun τ => τ.comp (IsCMField.complexConj F).toRingEquiv.symm.toRingHom) (fun τ => by
      rw [← ((K.wtOps F m π).1 _).2.2.2.2.2 (IsCMField.complexConj F).toRingEquiv]
      congr 2; ext; simp) w
  rw [h.2] at h1
  exact congrFun (congrFun ((K.wtOps F m _).2.1 _ _ h1 ((K.wtOps F m π).2.2.1 a w)) τ) i
end AutomorphicRepresentationsGL
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World WeilDeligneTheory SymmetricPowerDeduction.Loc
variable {m l : ℕ} [Fact l.Prime]
theorem sat_shift {L : SymmetricPowerDeduction.Loc} (hq : 0 < L.q) (c : ℝ) (φ : L.Par) :
    sat (shift c φ) = (sat φ).map (· * (L.q : ℂ) ^ (-(c : ℂ))) := by
  simp only [sat, shift, Multiset.map_map, Function.comp]
  refine Multiset.map_congr rfl fun a _ => ?_
  rw [mul_assoc, ← Complex.cpow_add _ _ (by exact_mod_cast hq.ne')]; push_cast; ring_nf
theorem sat_shift' (W : WeilDeligneTheory.T.Weil) {x : Pt} (c : ℝ) (φ : Par x) :
    sat (shift c φ) = (sat φ).map (· * (GaloisComparison.qq x.k x.P : ℂ) ^ (-(c : ℂ))) :=
  sat_shift (L := locOf x) (by have := (W.phi x).2.2.1; exact Nat.cast_pos.2 (by omega : 0 < x.q)) c φ
theorem sum_neg_weight_add_rho_eq_zero {a : Fin m → ℤ} (h : ∑ i, a i = 0) :
    (Finset.univ.val.map fun i => -((a i : ℂ) + rhoB m i)).sum = 0 := by
  rw [← Finset.sum_eq_multiset_sum, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Int.cast_sum, h]
  have := Finset.sum_range_id_mul_two m
  simp only [rhoB, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun i => i) m]
  rcases m with _ | m
  · simp
  · have : ((∑ i ∈ Finset.range (m + 1), i : ℕ) : ℂ) * 2 = (m + 1) * m := by exact_mod_cast this
    simp only [nsmul_eq_mul]; push_cast at *; linear_combination this / 2
variable (K : GaloisRepresentationFacts) (P : GalP) (B : Bas)
include K B
theorem cc_fin {π : FC m} (h : π.Pol) {a} (w : π.π.Wt a) (s : ∀ τ, ∑ i, a τ i = 0) {ω} (c : π.π.IsCC ω) :
    ∃ n : ℕ, 0 < n ∧ ∀ x, ω.χ x ^ n = 1 := by
  rcases h with ⟨cm, -⟩ | ⟨-, -, h⟩
  · refine fin_order ω fun a => ?_
    have e : (a, (1 : (FiniteAdeles₄ π.k)ˣ)) = ∏ w, adelicDet (jC w (GeneralLinearGroup.scalar (Fin 1) (a.2 w))) := by
      have : IsEmpty (RP π.k) := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2
        (IsTotallyComplex.isComplex w.1) w.2⟩
      refine Prod.ext (Prod.ext (funext isEmptyElim) (funext fun v => ?_)) ?_
      · simp [Prod.fst_prod, Prod.snd_prod, adelicDet, jC, Pi.mulSingle_apply, apply_ite, det_scalar']
      · simp [Prod.snd_prod, adelicDet, jC]
    rw [e, map_prod]
    refine Finset.prod_eq_one fun v _ => Units.ext ?_
    have W := (K.wtOps _ m π.π).1 v.1.embedding
    have p : π.π.parameterAtEmbedding v.1.embedding = π.π.parC v := by
      simp [Cusp.parameterAtEmbedding, InfinitePlace.not_isReal_iff_isComplex.2 v.2]
    have h1 := congrArg Multiset.sum (w v.1.embedding).2
    have h2 := congrArg Multiset.sum (w ((starRingEnd ℂ).comp v.1.embedding)).2
    rw [sum_neg_weight_add_rho_eq_zero (s _), W.1, p] at h1
    rw [sum_neg_weight_add_rho_eq_zero (s _), ((K.wtOps _ m π.π).1 _).1, W.2.2.2.1, p] at h2
    simp only [pz, Multiset.map_map, Function.comp, Multiset.sum_map_add, Multiset.sum_map_div, Int.cast_neg,
      Multiset.sum_map_neg] at h1 h2
    have k0 : ((π.π.parC v).map (·.1)).sum = 0 := by
      have : ((((π.π.parC v).map (·.1)).sum : ℤ) : ℂ) = 0 := by
        rw [Int.cast_multiset_sum, Multiset.map_map]; simp only [Function.comp]; linear_combination h1 - h2
      exact_mod_cast this
    have u0 : ((π.π.parC v).map (·.2)).sum = 0 := by linear_combination (h1 + h2) / 2
    rw [((B.locInf _ m π.π).2 v).2.2.2 ω c, k0, u0]; simp [chC]
  · have := π.π.cc_unique (h ▸ cc_dual c) c
    refine ⟨2, two_pos, fun x => ?_⟩
    have e : (ω.χ x)⁻¹ = ω.χ x := (_root_.zpow_neg_one _).symm.trans (congrArg (fun η => η.χ x) this)
    rw [pow_two]; nth_rw 1 [← e]; exact inv_mul_cancel _
include P
theorem det_fin (W : WeilDeligneTheory.T.Weil) (H : LocalLanglandsGL) (hm : 0 < m) {π : FC m} (h : π.Pol) {a} (w : π.π.Wt a)
    (s : ∀ τ, ∑ i, a τ i = 0) (l : ℕ) [Fact l.Prime] (ι) : ∃ n : ℕ, 0 < n ∧ ∀ g ∈ Gal π.k,
      ((gen (π.r l ι) g).val.det * eps l g ^ (∑ i : Fin m, i.val)) ^ n = 1 := by
  obtain ⟨ω, c⟩ := π.π.exists_cc
  obtain ⟨n, hn, hω⟩ := cc_fin K B h w s c
  have g := isGal P hm (.inl h) l ι
  let d : Rep 1 (Ql l) := fun x => GeneralLinearGroup.scalar _ (GeneralLinearGroup.det (gen (π.r l ι) x) ^ n)
  have dv : ∀ x, (d x).val = scalar _ ((gen (π.r l ι) x).val.det ^ n) := fun x => by
    simp only [d, GeneralLinearGroup.coe_scalar, Units.val_pow_eq_pow_val, GeneralLinearGroup.val_det_apply]
  have rd : IsRepQ (Gal π.k) d := ⟨fun a ha b hb => by
    simp only [d]; rw [(isRep_genericFibre g.rep).1 a ha b hb, map_mul, mul_pow, map_mul], by
    simp only [dv]
    exact (continuous_pi fun _ => continuous_pi fun _ => by simp; fun_prop : Continuous fun z : Ql l =>
      scalar (Fin 1) z).comp_continuousOn
        ((continuous_id.matrix_det.comp_continuousOn (isRep_genericFibre g.rep).2).pow n)⟩
  have s1 : ∀ R : Rep 1 (Ql l), IsSemisimpleOn₂ (Gal π.k) R := fun R => semisimple_of_irreducible₈ fun V _ =>
    (isSimpleModule_iff_finrank_eq_one.2 (by simp)).eq_bot_or_eq_top V
  have fd : HasFr π.k ι d fun R => {(π.sat R).prod ^ n} := by
    obtain ⟨S, hS⟩ := g.fr K
    refine ⟨S, fun R hR o => ⟨fun x hx => by simp [d, (hS R hR o).1 x hx], fun φ hφ => ?_⟩⟩
    have := congrArg (fun p => (-1) ^ m * p.coeff 0) ((hS R hR o).2 φ hφ)
    have cd := GaloisRepresentationBasics.pol_card (A := (gen (π.r l ι) φ⁻¹).val.map ι.toRingHom) (M := π.sat R)
      (by rw [Matrix.charpoly_map]; exact (hS R hR o).2 φ hφ)
    have e : ι (gen (π.r l ι) φ⁻¹).val.det = (π.sat R).prod := by
      rw [Matrix.det_eq_sign_charpoly_coeff]
      simp only [Polynomial.coeff_map, polyOf, Polynomial.coeff_zero_multiset_prod, Multiset.map_map] at this
      simp only [Fintype.card_fin, map_mul, map_pow, map_neg, map_one]
      refine this.trans ?_
      simp [Function.comp, Multiset.prod_map_neg, cd, ← mul_assoc, ← mul_pow]
    beta_reduce
    rw [dv, ← e]
    simp [polyOf, Matrix.charpoly, Matrix.det_unique, Matrix.charmatrix]
  have tw := (K.fr 1 l _ ι _ _ π.fd rd fd).2.2.2.2.1 ((∑ i : Fin m, i.val) * n : ℕ)
  have one : IsRepQ (Gal π.k) (fun _ => 1 : Rep 1 (Ql l)) := ⟨by simp [IsHom], continuousOn_const⟩
  obtain ⟨X, hX⟩ := K.bn 1 l _ ι _ (fun _ => 1) (fun _ => {1}) π.fd tw.1 one (s1 _) (s1 _)
    ((K.fr 1 l _ ι _ _ π.fd tw.1 tw.2.2).2.1 _ ((K.satGal.1 m π).mono fun R hR u => by
      have q := (W.phi (π.pt R hR)).2.2.1
      have u' := (sph_iff K π R hR).1 (u hR).1
      have L := B.locF _ m π.π (π.pt R hR).v
      have e := prod_sat W H (π.pt R hR) L.1.1 (L.2.2.2.2.2.1 ω c) u'
      have cd := (u hR).2.2.1
      rw [FC.sat, dif_pos hR, twistedParam_eq_shift K, sat_shift' W] at cd ⊢
      rw [Multiset.card_map] at cd
      rw [Multiset.prod_map_mul, Multiset.map_id', Multiset.map_const', Multiset.prod_replicate, cd,
        show (sat (π.par R hR)).prod = _ from e.trans (congrArg Units.val ((((B.abs _).2 ω).2 _).2 _)), mul_pow, ← Units.val_pow_eq_pow_val, hω,
        Multiset.map_singleton]
      have q0 : (GaloisComparison.qq π.k R : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans q).ne'
      congr 1
      rw [Units.val_one, one_mul, ← pow_mul, ← Complex.cpow_nat_mul, ← Complex.cpow_intCast]
      refine (Complex.cpow_add _ _ q0).symm.trans ((congrArg _ ?_).trans (Complex.cpow_zero _))
      have := sum_neg_weight_add_rho_eq_zero (a := fun _ : Fin m => 0) (by simp)
      rw [← Finset.sum_eq_multiset_sum] at this
      simp [rhoB] at this ⊢
      linear_combination (-n : ℂ) * this))
    ⟨∅, fun R _ _ => ⟨fun _ _ => rfl, fun _ _ => by simp [polyOf, Matrix.charpoly_one]⟩⟩
  refine ⟨n, hn, fun x hx => ?_⟩
  have := hX x hx
  rw [eq_comm, mul_inv_eq_one, mul_eq_left] at this
  have := congrFun (congrFun ((cyclotomicTwist_val₃ d _ x).symm.trans (congrArg Units.val this)) 0) 0
  rw [dv, zpow_natCast] at this
  rw [mul_pow, ← pow_mul, mul_comm]; simpa using this
end AutomorphicRepresentationsGL
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World WeilDeligneTheory SymmetricPowerDeduction.Loc
structure Ctx : Prop where
  K : GaloisRepresentationFacts
  P : GalP
  D : T.WeilDeligneFacts
  Q : PadicHodgeFacts
  B : Bas
  W : WeilGroupTheorems
  G : GlobalGLTheorems
  art : T.ArtinFiniteOrderGaloisToHeckeCharacter
  cyc : T.CycOf
  dr : LocalLiftingRing.LiftingRingHypotheses phD
  l41 : LocalLiftingRing.T.LatticesConnectOverExtension phD
  cheb : WeilDeligneTheory.Cheb
  chr : WeilDeligneTheory.T.ChrFin 1
variable {m l : ℕ} [Fact l.Prime]
theorem ht_eta {k : Fld} (ι : Ql l ≃+* ℂ) {a : (k →+* ℂ) → Fin m → ℤ} (h : ∀ τ, Antitone (a τ)) (j) :
    (htOf ι a j = Finset.univ.val.map fun i : Fin m => (i.val : ℤ)) ↔
      a (ι.toRingHom.comp (j.comp (algebraMap k Qb))) = 0 := by
  have e0 : (Finset.univ.val.map fun i : Fin m => (0 : ℤ) + ((m : ℤ) - 1 - i)) =
      Finset.univ.val.map fun i : Fin m => (i.val : ℤ) := by
    conv_rhs => rw [← Multiset.map_univ_val_equiv Fin.revPerm, Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ => ?_
    have := i.2
    simp [Fin.val_rev]; omega
  rw [htOf, ← e0]
  refine ⟨fun u => ?_, fun u => by rw [u]; rfl⟩
  have := anti_ext (fun i i' x => by
    have := h (ι.toRingHom.comp (j.comp (algebraMap k Qb))) x.le; have : (i : ℤ) < i' := by exact_mod_cast x
    omega) (fun i i' h => by
    have : (i : ℤ) < i' := by exact_mod_cast h
    omega) u
  funext i; simpa using congrFun this i
def twF {k : Fld} (ι : Ql l ≃+* ℂ) (R : Rep m (Ql l)) (χ : Gal k →* ℂˣ) : Rep m (Ql l) := fun g =>
  toGL (ι.symm (subgroupExtendByZero₃ (fun g => (χ g : ℂ)) g) • (R g).val)
theorem characterTwist_val {k : Fld} (ι : Ql l ≃+* ℂ) (R : Rep m (Ql l)) (χ : Gal k →* ℂˣ) {g} (hg : g ∈ Gal k) :
    (twF ι R χ g).val = ι.symm (χ ⟨g, hg⟩) • (R g).val := by
  rw [twF, subgroupExtendByZero₃, dif_pos hg]
  refine toGL_val ?_
  rw [Algebra.smul_def]
  exact (((χ _).isUnit.map ι.symm).map _).mul (R g).isUnit
theorem ae_Ine_le_gal {N : Fld} (fN : FiniteDimensional ℚ N) : ForAlmostAllPrimes₂ fun P => Ine P ≤ Gal N := by
  obtain ⟨n, hn⟩ := ram_bound fN
  refine ⟨Finset.range (n + 1), fun R hR o => ?_⟩
  obtain ⟨p, hp, hpR⟩ := exists_prime_under R
  refine hn p hp ?_ R hR hpR
  by_contra h
  exact o p (by simp; omega) hp hpR
theorem characterTwist_spec {k N : Fld} (fN : FiniteDimensional ℚ N) (ι : Ql l ≃+* ℂ) {R : Rep m (Ql l)}
    {χ : Gal k →* ℂˣ} (hχ : ∀ g : Gal k, (g : G) ∈ Gal N → χ g = 1) (hR : IsRepQ (Gal k) R) :
    IsRepQ (Gal k) (twF ι R χ) ∧ (IsSemisimpleOn₂ (Gal k) R → IsSemisimpleOn₂ (Gal k) (twF ι R χ)) ∧
    (Irr (Gal k) R → Irr (Gal k) (twF ι R χ)) ∧ ∀ t t', HasFr k ι R t →
      ForAlmostAllPrimes₂ (fun P => ∀ φ : Gal k, IsFrob k P φ → t' P = (t P).map (· * (χ φ⁻¹ : ℂ))) → HasFr k ι (twF ι R χ) t' := by
  have st : ∀ V : Submodule (Ql l) (Fin m → Ql l), (∀ g ∈ Gal k, ∀ v ∈ V, (twF ι R χ g).val *ᵥ v ∈ V) ↔
      ∀ g ∈ Gal k, ∀ v ∈ V, (R g).val *ᵥ v ∈ V := fun V => forall₂_congr fun g hg => forall₂_congr fun v _ => by
    rw [characterTwist_val _ _ _ hg, Matrix.smul_mulVec, V.smul_mem_iff (by simp)]
  refine ⟨⟨fun a ha b hb => Units.ext ?_, ?_⟩, fun h V hV => ?_, fun h V hV => h V ((st V).1 hV),
    fun t t' h e => ?_⟩
  · rw [Units.val_mul, characterTwist_val _ _ _ ha, characterTwist_val _ _ _ hb, characterTwist_val _ _ _ (mul_mem ha hb), hR.1 a ha b hb,
      show (⟨a * b, mul_mem ha hb⟩ : Gal k) = ⟨a, ha⟩ * ⟨b, hb⟩ from rfl, map_mul, Units.val_mul, map_mul,
      Units.val_mul, smul_mul_smul_comm]
  · rw [continuousOn_iff_continuous_restrict]
    have lc : IsLocallyConstant χ := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
      filter_upwards [((isOpen_Gal N).preimage (continuous_subtype_val.comp (continuous_const_mul x⁻¹))).mem_nhds
        (by simp)] with y hy
      have := hχ (x⁻¹ * y) hy
      rw [map_mul, map_inv, inv_mul_eq_one] at this; exact this.symm
    refine ((lc.comp fun u => ι.symm u).continuous.smul (continuousOn_iff_continuous_restrict.1 hR.2)).congr
      fun g => (characterTwist_val _ _ _ g.2).symm
  · obtain ⟨V', a, b⟩ := h V ((st V).1 hV)
    exact ⟨V', (st V').2 a, b⟩
  · refine ForAlmostAllPrimes₂.mono ((ForAlmostAllPrimes₂.and h e).and (ae_Ine_le_gal fN)) fun P _ h => ⟨fun g hg => Units.ext ?_, fun φ hφ => ?_⟩
    · rw [characterTwist_val _ _ _ hg.2, h.1.1.1 g hg, hχ _ (h.2 hg.1)]; simp
    · rw [characterTwist_val _ _ _ (inv_mem hφ.1), h.1.2 ⟨φ, hφ.1⟩ hφ, ← Matrix.charpoly_map]
      have := GaloisRepresentationBasics.charpoly_smul₂ (A := (R φ⁻¹).val.map ι.toRingHom) (M := t P)
        (by rw [Matrix.charpoly_map]; exact h.1.1.2 φ hφ) (χ (⟨φ, hφ.1⟩ : Gal k)⁻¹)
      refine Eq.trans (congrArg _ ?_) this
      ext i j; simp
      exact .inl (by rw [← Units.val_inv_eq_inv_val, ← map_inv]; rfl)
variable (X : Ctx)
include X
theorem adm_r (hm : 0 < m) {F E₀ π} (h : (automorphicGaloisModel m).RC F E₀ π) (l : ℕ) [Fact l.Prime] (ι) :
    World.Adm F E₀ (π.1.r l ι) := by
  have g := isGaloisRep_of_polarized X.K X.P hm (.inl ⟨_, _, h⟩) l ι
  have hk : π.1.k = F ⊔ E₀ := h.2.2.1
  obtain ⟨S, hS⟩ := g.fr X.K
  exact ⟨hk ▸ g.rep, polar_r X.K X.P hm h l ι, S, fun R hR o => hk ▸ (hS R hR o).1⟩
theorem same_eta (hm : 0 < m) {F E₀ π} (h : (automorphicGaloisModel m).RC F E₀ π) (ι : Ql l ≃+* ℂ) {R R' : Ideal Zb}
    (hl : (l : Zb) ∈ R) (s : Same F R R') (e : PadicHodge.eta m l (F ⊔ E₀) R (π.1.r l ι)) :
    PadicHodge.eta m l (F ⊔ E₀) R' (π.1.r l ι) := by
  obtain ⟨g, hg, rfl⟩ := s
  have ga := isGaloisRep_of_polarized X.K X.P hm (.inl ⟨_, _, h⟩) l ι
  obtain ⟨hF, hE, hk, cm, rc⟩ := (rc_iff X.K).1 h
  obtain ⟨_, _, _, -, -, -, -, hc⟩ := X.K.cmf F E₀ hF hE
  obtain ⟨⟨k, fd, π⟩, a, w⟩ := π
  obtain rfl : k = F ⊔ E₀ := hk
  have hR : R.IsMaximal := e.1.2.1
  have d := ga.dR a w _ (max_smul g hR) (Same.nat (k := ⊥) ⟨g, Gal_bot g, rfl⟩ hl)
  refine ⟨d.1, fun j hj => ⟨(d.2 j hj).1, ?_⟩⟩
  have i : PadicHodge.Ind (j.comp (g : Qb →+* Qb)) R := fun x => by
    rw [← Ideal.smul_mem_pointwise_smul_iff (a := g), hj]; rfl
  have z := (ht_eta ι (fun τ => (w τ).1) _).1
    (X.Q.deRhamWeightsUnique m l _ R _ _ _ (ga.dR a w R hR hl) e _ i).1
  rw [← (ht_eta ι (fun τ => (w τ).1) j).2 ?_]
  · exact (d.2 j hj).2
  by_cases c : g ∈ Gal E₀
  · rw [← z]; congr 2; exact RingHom.ext fun x => congrArg j ((mem_Gal_sup.2 ⟨hg, c⟩) x).symm
  · funext i
    have := wt_sym X.K rc w (ι.toRingHom.comp ((j.comp (g : Qb →+* Qb)).comp (algebraMap _ Qb))) i
    rw [z] at this
    refine Eq.trans (congrFun (congrArg a ?_) i) (this.trans (by simp))
    ext x
    have := hc g hg c ((IsCMField.complexConj ↥(F ⊔ E₀)).symm x)
    rw [AlgEquiv.apply_symm_apply] at this
    exact congrArg (fun y => ι (j y)) this
theorem tw_sd_r (hm : 0 < m) {F E₀ τ} (h : (automorphicGaloisModel m).SD F τ) (hE : ImaginaryQuadratic E₀) (l : ℕ) [Fact l.Prime] (ι) :
    ∃ Y : GL (Fin m) (Ql l), ∀ g ∈ Gal F,
      (g ∈ Gal E₀ → gen ((automorphicGaloisModel m).r ((automorphicGaloisModel m).tw E₀ τ) l ι) g = Y * gen ((automorphicGaloisModel m).r τ l ι) g * Y⁻¹) ∧
      (g ∉ Gal E₀ → gen ((automorphicGaloisModel m).r ((automorphicGaloisModel m).tw E₀ τ) l ι) g = -(Y * gen ((automorphicGaloisModel m).r τ l ι) g * Y⁻¹)) := by
  have h' := pol_of X.K (.inr ⟨_, tw_sd X.K X.art X.cyc F E₀ τ hE h⟩)
  have ga := isGaloisRep_of_polarized X.K X.P hm (.inr ⟨_, h⟩) l ι
  obtain ⟨hF, hk, -⟩ := (sd_iff X.K).1 h
  obtain ⟨⟨k, fd, π⟩, ra⟩ := τ
  obtain rfl : k = F := hk
  obtain ⟨fE, _, _, -⟩ := X.K.cmf k E₀ hF hE
  have : NumberField k := { to_finiteDimensional := fd }
  obtain ⟨s, η, χ, -, -, a, c, e, h2, -⟩ := quad X.K X.art X.cyc hF hE
  rw [automorphicGaloisModel_twist_val X.K X.art X.cyc hF hE e h2] at h' ⊢
  have t : ∀ g : Gal k, (g : G) ∈ Gal (k ⊔ E₀) → χ g = 1 := fun g hg => by rw [c, if_pos (mem_Gal_sup.1 hg).2]
  have S := characterTwist_spec fE ι t (isRep_genericFibre ga.rep)
  obtain ⟨Y, hY⟩ := iso_r X.K X.P hm (.inl h') S.1 (S.2.1 ga.ss)
    (S.2.2.2 _ _ (ga.fr X.K) ((X.K.satOps m k fd π).2.2.2.1 χ η _ fE t a))
  refine ⟨Y, fun g hg => ⟨fun x => (hY g hg).trans ?_, fun x => (hY g hg).trans ?_⟩⟩
  · congr 2; exact Units.ext (by rw [characterTwist_val _ _ _ hg, c, if_pos x]; simp; rfl)
  · rw [← neg_mul, ← mul_neg]; congr 2; exact Units.ext (by rw [characterTwist_val _ _ _ hg, c, if_neg x]; simp; rfl)
theorem compat (hm : Odd m) : (automorphicGaloisModel m).GaloisRepCompatibility where
  rep π h l _ ι := (isGaloisRep_of_polarized X.K X.P hm.pos h l ι).rep
  polar _ _ _ h l _ ι := polar_r X.K X.P hm.pos h l ι
  unr_ae π _ := unr_ae X.K π
  one_all π π' h h' le l _ ι e l' _ ι' := one_all X.K X.P hm.pos π π' h h' le l ι e l' ι'
  unr_ne π h l _ ι R a b := unr_ne X.K X.P X.D hm.pos π h l ι R a b
  unr_eq π h l _ ι R a b := unr_eq X.K X.P X.D X.Q X.B hm π h l ι R a b
  auxiliary_local_property π h l _ ι R a b c := auxiliary_local_property X.K X.P X.D X.Q X.B hm.pos π h l ι R a b c
  typeAwayFromL π h l _ ι R q t θ a b c _ d _ := type_iff_typeAt_away_from_l X.K X.P X.D hm.pos π h l ι R q t θ a b c d
  typeAtL l _ := ⟨1, fun π h ι R q θ a b c d => by
    simp only [Units.val_one, zpow_one]
    exact potCrystallineType_of_type_above_l X.K X.P X.D X.Q hm l π h ι R q θ a b c d⟩
  w0_iff π h l _ ι := w0_iff X.K X.P X.Q hm.pos π h l ι
  w0_wt := w0_wt X.K hm.pos
  det_fin F E₀ π h w l _ ι := (h.2.2.1 : π.1.k = F ⊔ E₀) ▸ det_fin X.K X.P X.B X.W.weil X.G.loc.ht hm.pos
    (pol_of X.K (.inl ⟨_, _, h⟩)) w (by simp) l ι
  unr_same := unr_same X.K X.B X.D
  st_same := st_same X.K X.B X.D hm.pos
  typeConjugate₂ := type_smul_conj X.K X.B X.D
  act_rc := act_rc X.K X.B X.D X.P (fun l _ => CellEstimates.HeckeCongruences.exists_iota l) hm.pos
theorem citedGlobalFacts_of_odd (hm : Odd m) : MaassForm.ExplicitHypotheses.CitedGlobalFacts (automorphicGaloisModel m) where
  bc222 F F' E₀ l _ ι R := automorphic_iff_soluble_baseChange X.K X.P hm F F' E₀ l ι R
  big421 F E₀ l _ ι R π := big421 X.K X.P hm F E₀ l ι R π
  lev F E₀ l _ ι π T ρ a b c _ := lev X.K X.P X.D X.Q (fun _ _ _ _ => X.dr.symm) hm F E₀ ι π T ρ a b c
  same_l F E₀ π l _ ι R R' h s := ⟨X.dr.pd_of_same_place X.l41 h.2.1 (adm_r X hm.pos h l ι) s,
    fun e => same_eta X hm.pos h ι e.1.2.2.1 s e⟩
  sp_st π h l _ ι R a b := (st_ne X.K X.P X.D X.B hm.pos π h l ι R a b).2
  den F E₀ π N a b c d := (den X.K X.P X.D X.B X.W.weil X.Q X.cheb hm.pos F E₀ π N a b c
    (d.imp fun _ h l _ hl ι => h l ι hl)).imp fun _ h => ⟨h.1, fun l _ ι hl => h.2 l hl ι⟩
  ac_up F E₀ τ a b c d := (ac_up X.K X.art X.cyc X.G.ac hm.pos F E₀ τ a b c d).imp fun _ h =>
    ⟨h.1, h.2.1, h.2.2.1⟩
  ac_down F E₀ π := ac_down X.K X.art X.cyc X.G.ac hm.pos F E₀ π
  ac_fibre F E₀ τ τ' π := ac_fibre X.K X.art X.cyc X.G.ac hm F E₀ τ τ' π
  baseChange_dual₂ := baseChange_dual₂ X.K X.W.weil
  baseChange_unique₃ _ _ _ a b e := Subtype.ext (weakBaseChange_unique X.K a b e)
  fld_dual τ := (congrArg FC.k (automorphicGaloisModel_dual_val X.K τ)).trans rfl
  baseChange_galoisRep F E₀ τ π a b c l _ ι := baseChange_galoisRep X.K X.P hm.pos F E₀ τ π a b c l ι
  ω_dual := omega_dual X.K
  ω_tw := omega_tw X.K X.art X.cyc
  tw_sd F E₀ τ h hE := ⟨tw_sd X.K X.art X.cyc F E₀ τ hE h, fun l _ ι => tw_sd_r X hm.pos h hE l ι⟩
  smo F E₀ π l _ ι := conj_eq_of_galois_conj_iso X.K X.P hm.pos F E₀ π l ι
theorem det_mul_cyclotomic_pow_finite_order (hm : 0 < m) (F E₀ π lam) (h : (automorphicGaloisModel m).RC F E₀ π) (w : (ext m).wl π lam) (s : ∑ j, lam j = 0)
    (l : ℕ) [Fact l.Prime] (ι) : ∃ n : ℕ, 0 < n ∧ ∀ g ∈ Gal (F ⊔ E₀),
      ((gen ((automorphicGaloisModel m).r π l ι) g).val.det * eps l g ^ (∑ i : Fin m, i.val)) ^ n = 1 :=
  (h.2.2.1 : π.1.k = F ⊔ E₀) ▸ det_fin X.K X.P X.B X.W.weil X.G.loc.ht hm (pol_of X.K (.inl ⟨_, _, h⟩)) w
    (fun _ => s) l ι
end AutomorphicRepresentationsGL
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
open SymmetricPowerDeduction (TotallyRealSubfield PrimeWithPadicComplexIso MatrixGaloisRep GG TotallyRealFieldFinitePlace TotallyRealFieldInfinitePlace Dv)
variable {ι : PrimeWithPadicComplexIso} {K : TotallyRealSubfield} {n : ℕ}
theorem ofGaloisRep_val_of_mem (r : MatrixGaloisRep ι K) {g : G} (hg : g ∈ Gal K.K) : (ofG r g).val = r.ρ ⟨g, hg⟩ := by
  have e : subgroupExtendByZero₃ (H := GG K) (fun h => r.ρ h) g = r.ρ ⟨g, hg⟩ := dif_pos hg
  rw [ofG, e]
  exact toGL_val ((Group.isUnit _).map r.ρ)
theorem ofGaloisRep_val (r : MatrixGaloisRep ι K) (g : GG K) : (ofG r g).val = r.ρ g := ofGaloisRep_val_of_mem r g.2
theorem isHom_ofGaloisRep (r : MatrixGaloisRep ι K) : IsHom (Gal K.K) (ofG r) := fun a ha b hb => Units.ext (by
  rw [Units.val_mul, ofGaloisRep_val_of_mem r ha, ofGaloisRep_val_of_mem r hb, ofGaloisRep_val_of_mem r (mul_mem ha hb), ← map_mul]; rfl)
theorem cont_iff (r : MatrixGaloisRep ι K) : r.IsContinuousRep ↔ IsRepQ (Gal K.K) (ofG r) := by
  rw [IsRepQ, and_iff_right (isHom_ofGaloisRep r), continuousOn_iff_continuous_restrict]
  exact iff_of_eq (congrArg Continuous (funext fun g => (ofGaloisRep_val r g).symm))
theorem exists_toGaloisRep_eq (ι : PrimeWithPadicComplexIso) {R : Rep n (Ql ι.l)} (h : IsHom (Gal K.K) R) :
    ∃ a : GG K →* Matrix (Fin n) (Fin n) ι.k, toG ι R = ⟨n, a⟩ ∧ ∀ g, a g = (R g).val :=
  ⟨_, dif_pos h, fun _ => rfl⟩
theorem gIso_symm {r r' : MatrixGaloisRep ι K} (h : r.Iso r') : r'.Iso r := by
  obtain ⟨A, B, h1, h2, h3⟩ := h
  refine ⟨B, A, h2, h1, fun g => ?_⟩
  calc r'.ρ g * B = B * (A * r'.ρ g) * B := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
    _ = _ := by rw [← h3, Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one]
theorem gIso_refl (r : MatrixGaloisRep ι K) : r.Iso r := ⟨1, 1, by simp, by simp, by simp⟩
theorem gIso_n {r r' : MatrixGaloisRep ι K} (h : r.Iso r') : r.n = r'.n := by
  obtain ⟨A, B, h1, h2, -⟩ := h
  have := Matrix.trace_mul_comm A B
  rw [h1, h2] at this
  simpa using this
theorem iso_mk {a b : GG K →* Matrix (Fin n) (Fin n) ι.k} {R R' : Rep n (Ql ι.l)}
    (ha : ∀ g, a g = (R g).val) (hb : ∀ g, b g = (R' g).val) :
    MatrixGaloisRep.Iso ⟨n, a⟩ ⟨n, b⟩ ↔ Iso (Gal K.K) R R' := by
  refine ⟨fun ⟨A, B, h1, h2, h3⟩ => ⟨⟨B, A, h2, h1⟩, fun g hg => Units.ext ?_⟩,
    fun ⟨X, h⟩ => ⟨X⁻¹.val, X.val, X.inv_mul, X.mul_inv, fun g => ?_⟩⟩
  · show _ = B * _ * A
    rw [← ha ⟨g, hg⟩, ← hb ⟨g, hg⟩, Matrix.mul_assoc, h3, ← Matrix.mul_assoc, h2, Matrix.one_mul]
  · show a g * _ = _ * b g
    rw [ha, hb, h g g.2, ← Units.val_mul, ← Units.val_mul]; congr 1; group
theorem iso_ofGaloisRep_of_iso_toGaloisRep {r : MatrixGaloisRep ι K} {R : Rep n (Ql ι.l)} (h : IsHom (Gal K.K) R) (i : r.Iso (toG ι R)) :
    ∃ a, r = ⟨n, a⟩ ∧ Iso (Gal K.K) (ofG ⟨n, a⟩) R := by
  obtain ⟨b, e, hb⟩ := exists_toGaloisRep_eq ι h
  rw [e] at i
  obtain ⟨m, a⟩ := r
  obtain rfl : m = n := gIso_n i
  exact ⟨a, rfl, (iso_mk (fun g => (ofGaloisRep_val ⟨m, a⟩ g).symm) hb).1 i⟩
theorem iso_toGaloisRep_of_iso_ofGaloisRep {r : MatrixGaloisRep ι K} {R : Rep r.n (Ql ι.l)} (h : IsHom (Gal K.K) R)
    (i : Iso (Gal K.K) (ofG r) R) : r.Iso (toG ι R) := by
  obtain ⟨b, e, hb⟩ := exists_toGaloisRep_eq ι h
  rw [e]
  exact (iso_mk (fun g => (ofGaloisRep_val r g).symm) hb).2 i
theorem irred_iff (r : MatrixGaloisRep ι K) : r.Irred ↔ 0 < r.n ∧ Irr (Gal K.K) (ofG r) :=
  and_congr_right fun _ => forall_congr' fun _ => imp_congr_left
    ⟨fun h g hg v hv => by rw [ofGaloisRep_val_of_mem r hg]; exact h _ v hv,
     fun h g v hv => by rw [← ofGaloisRep_val r g]; exact h g g.2 v hv⟩
theorem iso_ofGaloisRep_restrict {F : TotallyRealSubfield} (h : F ≤ K) (r : MatrixGaloisRep ι F) : Iso (Gal K.K) (ofG r) (ofG (r.res h)) :=
  ⟨1, fun g hg => Units.ext (by
    rw [one_mul, inv_one, mul_one, ofGaloisRep_val_of_mem _ hg, ofGaloisRep_val_of_mem r (gal_anti h hg)]; rfl)⟩
theorem irr_iso {l : ℕ} [Fact l.Prime] {H : Subgroup G} {R R' : Rep n (Ql l)} (i : Iso H R R') (h : Irr H R) :
    Irr H R' := by
  obtain ⟨X, hX⟩ := i
  intro V hV
  let e : (Fin n → Ql l) ≃ₗ[Ql l] (Fin n → Ql l) := Matrix.toLin'OfInv X.inv_mul X.mul_inv
  have := h (V.comap X.val.mulVecLin) fun g hg v hv => by
    have := hV g hg _ hv
    rw [hX g hg] at this
    simpa [Matrix.mulVec_mulVec, Matrix.mul_assoc] using this
  have s : Function.Surjective X.val.mulVecLin := fun v => ⟨X⁻¹.val *ᵥ v, by simp [Matrix.mulVec_mulVec]⟩
  rw [← Submodule.map_comap_eq_of_surjective s V]
  rcases this with h | h <;> rw [h]
  · simp
  · exact .inr (by rw [Submodule.map_top, LinearMap.range_eq_top.2 s])
theorem complexConj_mem_gal_and_sq {k : Fld} (t : IsTotallyReal k) {c : G} (h : IsCx c) : c ∈ Gal k ∧ c * c = 1 := by
  obtain ⟨φ, h⟩ := h
  refine ⟨fun x => φ.injective ?_, AlgEquiv.ext fun x => φ.injective ?_⟩
  · exact (h x).trans (RingHom.congr_fun
      (IsTotallyReal.complexEmbedding_isReal (φ.comp (algebraMap k Qb))) x)
  · simp [h]
def IsOrthogonalGaloisRep {l : ℕ} [Fact l.Prime] (k : Fld) (R : Rep n (Ql l)) : Prop := ∃ J : Matrix (Fin n) (Fin n) (Ql l),
  J.IsSymm ∧ J.det ≠ 0 ∧ ∀ g ∈ Gal k, (R g).valᵀ * J * (R g).val = J
theorem orth_iff (r : MatrixGaloisRep ι K) : r.Orth ↔ IsOrthogonalGaloisRep K.K (ofG r) :=
  exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h g hg => by rw [ofGaloisRep_val_of_mem r hg]; exact h _, fun h g => by rw [← ofGaloisRep_val r g]; exact h g g.2⟩
theorem IsOrthogonalGaloisRep.iso {l : ℕ} [Fact l.Prime] {k : Fld} {R R' : Rep n (Ql l)} (h : IsOrthogonalGaloisRep k R) (i : Iso (Gal k) R R') :
    IsOrthogonalGaloisRep k R' := by
  obtain ⟨J, s, d, h⟩ := h
  obtain ⟨X, hX⟩ := i
  refine ⟨X⁻¹.valᵀ * J * X⁻¹.val, ?_, ?_, fun g hg => ?_⟩
  · simp only [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose, s.eq, Matrix.mul_assoc]
  · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    have := (GeneralLinearGroup.det_ne_zero X⁻¹)
    exact mul_ne_zero (mul_ne_zero this d) this
  · have e : X⁻¹.val * (R' g).val = (R g).val * X⁻¹.val := by
      rw [hX g hg, ← Units.val_mul, ← Units.val_mul]; congr 1; group
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul, Matrix.mul_assoc _ _ (R' g).val, e,
      Matrix.transpose_mul]
    conv_rhs => rw [← h g hg]
    simp only [Matrix.mul_assoc]
theorem polarizedOdd_iff_isOrthogonalGaloisRep {l : ℕ} [Fact l.Prime] {k : Fld} (t : IsTotallyReal k) {R : Rep n (Ql l)} (h : IsHom (Gal k) R) :
    PolOddE k ((n : ℤ) - 1) R ↔ IsOrthogonalGaloisRep k R := by
  have h1 : R 1 = 1 := by simpa using h 1 (one_mem _) 1 (one_mem _)
  have key : ∀ c, IsCx c → ∀ J : Matrix (Fin n) (Fin n) (Ql l), J.IsSymm → J.det ≠ 0 →
      (R c).valᵀ * J * (R c).val = J → (R c).val * (R c).val = 1 ∧ (J * (R c).val).IsSymm ∧
        (J * (R c).val).det ≠ 0 := fun c hc J s d e => by
    obtain ⟨m, cc⟩ := complexConj_mem_gal_and_sq t hc
    have c2 : (R c).val * (R c).val = 1 := by rw [← Units.val_mul, ← h c m c m, cc, h1, Units.val_one]
    refine ⟨c2, ?_, by rw [Matrix.det_mul]; exact mul_ne_zero d (GeneralLinearGroup.det_ne_zero _)⟩
    rw [Matrix.IsSymm, Matrix.transpose_mul, s.eq]
    conv_rhs => rw [← e, Matrix.mul_assoc, c2, Matrix.mul_one]
  refine ⟨fun p => ?_, fun ⟨J, s, d, e⟩ c hc => ?_⟩
  · obtain ⟨c, hc⟩ := exists_complexConj_of_embedding (IsAlgClosed.lift (R := ℚ) (S := Qb) (M := ℂ)).toRingHom
    obtain ⟨m, cc⟩ := complexConj_mem_gal_and_sq t ⟨_, hc⟩
    obtain ⟨J, s, d, e⟩ := p c ⟨_, hc⟩
    simp only [sub_self, zpow_zero, one_smul] at e
    obtain ⟨c2, s', d'⟩ := key c ⟨_, hc⟩ J s d (by simpa [cc] using e c m)
    refine ⟨_, s', d', fun g hg => ?_⟩
    conv_rhs => rw [← e g hg, h _ (mul_mem m hg) _ m, h _ m _ hg]
    simp only [Units.val_mul, Matrix.mul_assoc, c2, Matrix.mul_one]
  · obtain ⟨m, cc⟩ := complexConj_mem_gal_and_sq t hc
    obtain ⟨c2, s', d'⟩ := key c hc J s d (e c m)
    refine ⟨_, s', d', fun g hg => ?_⟩
    rw [sub_self, zpow_zero, one_smul, h _ (mul_mem m hg) _ m, h _ m _ hg]
    conv_rhs => rw [← e g hg]
    simp only [Units.val_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (R c).val, c2, Matrix.one_mul]
theorem wdPar_congr (W : WeilDeligneTheory.T.Weil) (x : Pt) {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) {r r' : G → Mat n (Ql l)}
    (e : ∀ g ∈ Gal x.k, r g = r' g) : wdPar x ι r = wdPar x ι r' := by
  have : IsAttachedWeilDeligne x.k x.P r = IsAttachedWeilDeligne x.k x.P r' := funext fun V => by
    simp only [IsAttachedWeilDeligne, fun w : WW x.k x.P => e w ((W.le x).2 w.2).2]
  rw [wdPar, wd, this]; rfl
theorem IsGal.ne' {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {r : Rep n (Ol l)} (x : Pt) {π : Cusp x.k (Fin n)}
    (h : IsGal ⟨x.k, x.fd, π⟩ l ι r) : ((l : Zb) ∉ x.P →
      wdPar x ι (fun g => (gen r g).val) = rec' x _ ((π.loc x.v).tw ((1 - (n : ℂ)) / 2))) ∧
    ∃ w : ℤ, (l : Zb) ∉ x.P → ∀ a ∈ rec' x _ ((π.loc x.v).tw ((1 - (n : ℂ)) / 2)), a.2 = -(w : ℝ) / 2 := by
  obtain ⟨k, fd, ⟨v, a, b⟩, P, hP, o⟩ := x
  obtain rfl : P.under _ = v := o
  exact ⟨h.ne P hP, h.pure.imp fun _ h => h P hP⟩
theorem divides_iff_mem_prime (v : TotallyRealFieldFinitePlace K) (p : ℕ) : Dv v p ↔ (p : Zb) ∈ (pt K v).P := by
  rw [Dv, ← show (pt K v).P.under (𝓞 K.K) = v.asIdeal from (exists_over K.K v).choose_spec.2,
    Ideal.mem_under, map_natCast]
end AutomorphicRepresentationsGL
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
open SymmetricPowerDeduction (TotallyRealSubfield PrimeWithPadicComplexIso MatrixGaloisRep GG TotallyRealFieldFinitePlace TotallyRealFieldInfinitePlace Dv)
variable {ι : PrimeWithPadicComplexIso} {K : TotallyRealSubfield} {n : ℕ}
section
variable {F : Type} [Field F] [NumberField F] (π : Cusp F (Fin n))
theorem twAbs_add (z z' : ℂ) : (π.twAbs z).twAbs z' = π.twAbs (z + z') := Subtype.ext (by
  rw [Cusp.twAbs_val, Cusp.twAbs_val, Cusp.twAbs_val, ← Submodule.map_comp]
  congr 1; ext f g; simp [mulFn, Complex.cpow_add _ _ (idelicNorm_ne_zero _)]; ring)
theorem twAbs_zero : π.twAbs 0 = π := Subtype.ext (by
  rw [Cusp.twAbs_val]
  conv_rhs => rw [← Submodule.map_id π.1]
  congr 1; ext f g; simp [mulFn])
theorem twAbs_dual (z : ℂ) : (π.twAbs z).dual = π.dual.twAbs (-z) := Subtype.ext (by
  rw [Cusp.dual_val, Cusp.twAbs_val, Cusp.twAbs_val, Cusp.dual_val, ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1; ext f g
  simp only [mulFn, LinearMap.funLeft_apply, adelicDet_adelicOuterInvolution, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  rw [Complex.cpow_neg]
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← abI_mul_cpow, inv_mul_cancel, ideleNorm_one₂]; simp)
theorem sd_tw (c : ℂ) : (π.twAbs c).dual.twAbs (c + c) = π.twAbs c ↔ π.dual = π := by
  rw [twAbs_dual, twAbs_add, neg_add_cancel_left]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  simpa [twAbs_add, twAbs_zero] using congrArg (·.twAbs (-c)) h
theorem sd_unit (h : π.dual = π) : π.Unitary := by
  obtain ⟨s, hs⟩ := π.2.1
  have := π.cen_unique hs (h ▸ π.cen_dual hs)
  exact ⟨s, by have := congrArg Complex.re this; simp at this; linarith, hs⟩
theorem inf_tw (X : GaloisRepresentationFacts) (z : ℂ) (τ) : (π.twAbs z).inf τ = (π.inf τ).map (· + z) := by
  rw [((X.wtOps F n _).1 τ).1, ((X.wtOps F n π).1 τ).1, ((X.wtOps F n π).1 τ).2.2.2.2.1]
  simp only [pz, Multiset.map_map, Function.comp]
  exact Multiset.map_congr rfl fun _ _ => by ring
theorem inf_dual (X : GaloisRepresentationFacts) (τ) : π.dual.inf τ = (π.inf τ).map (- ·) := by
  rw [((X.wtOps F n _).1 τ).1, ((X.wtOps F n π).1 τ).1, ((X.wtOps F n π).1 τ).2.2.1]
  simp only [pz, Multiset.map_map, Function.comp]
  exact Multiset.map_congr rfl fun _ _ => by push_cast; ring
theorem regularAlgebraic_halfTwist_iff (X : GaloisRepresentationFacts) : (π.twAbs (((n : ℂ) - 1) / 2)).IsRegularAlgebraic ↔
    ∀ τ, ∃ M : Multiset ℤ, M.Nodup ∧ π.inf τ = M.map (↑) := by
  rw [(X.wtOps F n _).2.2.2.1]
  refine forall_congr' fun τ => exists_congr fun M => and_congr_right fun _ => ?_
  rw [inf_tw _ X, ← (Multiset.map_injective (add_left_injective (((n : ℂ) - 1) / 2))).eq_iff (a := π.inf τ),
    Multiset.map_map]
  rfl
theorem regularAlgebraic_halfTwist_iff_of_odd (X : GaloisRepresentationFacts) (hn : Odd n) : (π.twAbs (((n : ℂ) - 1) / 2)).IsRegularAlgebraic ↔ π.IsRegularAlgebraic := by
  obtain ⟨k, rfl⟩ := hn
  rw [regularAlgebraic_halfTwist_iff _ X, (X.wtOps F _ _).2.2.2.1]
  refine forall_congr' fun τ => ⟨fun ⟨M, a, b⟩ => ⟨M.map (· - k), a.map sub_left_injective, ?_⟩,
    fun ⟨M, a, b⟩ => ⟨M.map (· + k), a.map (add_left_injective _), ?_⟩⟩ <;>
  · rw [b, Multiset.map_map]
    exact Multiset.map_congr rfl fun _ _ => by simp
end
theorem pset_toRealWeilRep_eq_pz_resRC (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) : DirichletSeriesPositivity.holomorphicExponents (SymmetricPowerDeduction.toRealWeilRep φ) = pz (restrictRealParameterToComplex φ) := by
  induction φ using Multiset.induction_on with
  | empty => rfl
  | cons a s ih =>
    obtain ⟨c | c, x⟩ := a <;>
    simp only [DirichletSeriesPositivity.holomorphicExponents, SymmetricPowerDeduction.toRealWeilRep, pz, restrictRealParameterToComplex, Multiset.cons_bind, Multiset.map_add, Multiset.filterMap_cons] at ih ⊢ <;>
    rw [← ih] <;> simp
    rw [Multiset.cons_swap, neg_div, ← sub_eq_add_neg]
theorem ps_eq (τ : UC K.K) (φ : K.K →+* ℂ) :
    SymmetricPowerDeduction.AutomorphicData.realPlaceExponents (W0.par τ) (InfinitePlace.mk φ) = τ.1.2.inf φ := by
  rw [Cusp.inf, dif_pos (K.tr.isReal _), ← pset_toRealWeilRep_eq_pz_resRC]
  exact congrArg (fun x => DirichletSeriesPositivity.holomorphicExponents (SymmetricPowerDeduction.toRealWeilRep x)) (Multiset.map_id' _)
theorem ps_eq' (τ : UC K.K) (v : TotallyRealFieldInfinitePlace K) : SymmetricPowerDeduction.AutomorphicData.realPlaceExponents (W0.par τ) v = τ.1.2.inf v.embedding := by
  rw [← ps_eq, InfinitePlace.mk_embedding]
abbrev detHalfTwist (K : TotallyRealSubfield) (π : Cusp K.K (Fin n)) : FC n := ⟨K.K, K.fd, π.twAbs (((n : ℂ) - 1) / 2)⟩
theorem world_regularAlgebraic_iff (X : GaloisRepresentationFacts) (τ : UC K.K) : SymmetricPowerDeduction.AutomorphicData.IsRegularAlgebraicOddRank (W := W0) τ ↔ (detHalfTwist K τ.1.2).π.IsRegularAlgebraic := by
  rw [regularAlgebraic_halfTwist_iff _ X]
  exact ⟨fun h φ => ps_eq τ φ ▸ h _, fun h v => (ps_eq' τ v).symm ▸ h _⟩
theorem world_selfDual_iff (τ : UC K.K) : SymmetricPowerDeduction.AutomorphicData.SD (W := W0) τ ↔ τ.1.2.dual = τ.1.2 := by
  obtain ⟨⟨n, π⟩, h⟩ := τ
  have u : 0 < n ∧ π.dual.Unitary := ⟨h.1, h.2.elim fun s h => ⟨-s, by simp [h.1], π.cen_dual h.2⟩⟩
  refine (Eq.congr_left (show UC.or ⟨⟨n, π⟩, h⟩ π.dual = ⟨⟨n, π.dual⟩, u⟩ from dif_pos u)).trans ?_
  exact ⟨fun e => eq_of_heq (Sigma.mk.inj (congrArg Subtype.val e)).2, fun e => Subtype.ext (congrArg (Sigma.mk n) e)⟩
theorem regularAlgebraicEssSelfDual_detHalfTwist_iff (π : Cusp K.K (Fin n)) : (detHalfTwist K π).RegularAlgebraicEssSelfDual ((n : ℤ) - 1) ↔ (detHalfTwist K π).π.IsRegularAlgebraic ∧ π.dual = π := by
  rw [FC.RegularAlgebraicEssSelfDual, and_iff_right K.tr, ← sd_tw π (((n : ℂ) - 1) / 2)]
  simp
theorem regularAlgebraicEssSelfDual_of_regularAlgebraic (X : GaloisRepresentationFacts) {τ : UC K.K} (ra : SymmetricPowerDeduction.AutomorphicData.IsRegularAlgebraicOddRank (W := W0) τ) (sd : SymmetricPowerDeduction.AutomorphicData.SD (W := W0) τ) :
    (detHalfTwist K τ.1.2).RegularAlgebraicEssSelfDual ((τ.1.1 : ℤ) - 1) := (regularAlgebraicEssSelfDual_detHalfTwist_iff _).2 ⟨(world_regularAlgebraic_iff X τ).1 ra, (world_selfDual_iff τ).1 sd⟩
theorem aut_iff (X : GaloisRepresentationFacts) (P : GalP) (r : MatrixGaloisRep ι K) (hn : Odd r.n) :
    SymmetricPowerDeduction.AutomorphicData.Aut (W := W0) r ↔ IsAutomorphicTotallyReal K.K ((r.n : ℤ) - 1) ι.e (ofG r) := by
  refine ⟨fun ⟨τ, _, ra, sd, i⟩ => ?_, fun ⟨π, hk, p, i⟩ => ?_⟩
  · have p := regularAlgebraicEssSelfDual_of_regularAlgebraic X ra sd
    have g := isGal P τ.2.1 (.inr ⟨_, p⟩) ι.l ι.e
    obtain ⟨a, rfl, h⟩ := iso_ofGaloisRep_of_iso_toGaloisRep (isRep_genericFibre g.rep).1 (gIso_symm i)
    exact ⟨_, rfl, p, h⟩
  · obtain ⟨k, fd, π⟩ := π
    obtain rfl : k = K.K := hk
    obtain ⟨π, rfl⟩ : ∃ π' : Cusp K.K (Fin r.n), π = π'.twAbs (((r.n : ℂ) - 1) / 2) :=
      ⟨π.twAbs (-(((r.n : ℂ) - 1) / 2)), by rw [twAbs_add, neg_add_cancel, twAbs_zero]⟩
    have g := isGal P hn.pos (.inr ⟨_, p⟩) ι.l ι.e
    obtain ⟨ra, sd⟩ := (regularAlgebraicEssSelfDual_detHalfTwist_iff π).1 p
    let τ : UC K.K := ⟨⟨_, π⟩, hn.pos, sd_unit π sd⟩
    exact ⟨τ, hn, (world_regularAlgebraic_iff X τ).2 ra, (world_selfDual_iff τ).2 sd, gIso_symm (iso_toGaloisRep_of_iso_ofGaloisRep (isRep_genericFibre g.rep).1 i)⟩
theorem par_hat (X : GaloisRepresentationFacts) (x : Pt) (π : Cusp x.k (Fin n)) :
    rec' x _ (((π.twAbs (((n : ℂ) - 1) / 2)).loc x.v).tw ((1 - (n : ℂ)) / 2)) = π.par x := by
  rw [(X.parOps n x _).2.2.2.1, show ((n : ℂ) - 1) / 2 = (((n : ℝ) - 1) / 2 : ℝ) by simp,
    (X.parOps n x _).2.2.1, shift, shift, Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id' (π.par x)]
  refine Multiset.map_congr rfl fun a _ => Prod.ext rfl ?_
  simp only [Function.comp]; ring
theorem ht_inf (X : GaloisRepresentationFacts) {F : Type} [Field F] [NumberField F] (π : Cusp F (Fin n)) (sd : π.dual = π) {a}
    (w : (π.twAbs (((n : ℂ) - 1) / 2)).Wt a) (φ φ') (e : φ' = φ) :
    (Finset.univ.val.map fun i : Fin n => a φ' i + ((n : ℤ) - 1 - i)).map (↑) = π.inf φ := by
  rw [← sd, inf_dual _ X, ← twAbs_zero π, ← add_neg_cancel (((n : ℂ) - 1) / 2),
    ← twAbs_add, inf_tw _ X, (w _).2, e]
  simp only [Multiset.map_map, Function.comp, rhoB]
  refine Multiset.map_congr rfl fun i _ => ?_
  push_cast; ring
theorem auxiliaryCompatibilityDatum (X : Ctx) {K} (τ : W0.Cusp K) (_ : Odd (W0.rank τ)) (ra : SymmetricPowerDeduction.AutomorphicData.IsRegularAlgebraicOddRank τ) (sd : SymmetricPowerDeduction.AutomorphicData.SD τ) :
    W0.WCS (fun ι => W0.gal ι τ) ∧ (∀ v : TotallyRealFieldFinitePlace K, SymmetricPowerDeduction.AutomorphicData.IsTemperedAt τ (.inl v)) ∧
    ∀ ι, (W0.gal ι τ).n = W0.rank τ ∧ (W0.gal ι τ).IsContinuousRep ∧ (W0.gal ι τ).Orth ∧ W0.IsHT (W0.gal ι τ) ∧
      (∀ v, (W0.HT (W0.gal ι τ) v).map (↑) = SymmetricPowerDeduction.AutomorphicData.realPlaceExponents (W0.par τ) v) ∧
      ∀ v, ¬ Dv v ι.l → W0.WD (W0.gal ι τ) v = W0.par τ (.inl v) := by
  have p := regularAlgebraicEssSelfDual_of_regularAlgebraic X.K ra sd
  have g := fun (l : ℕ) [Fact l.Prime] ι => isGal X.P τ.2.1 (.inr ⟨_, p⟩) l ι
  obtain ⟨a, w⟩ := p.2.1
  have sd' := (world_selfDual_iff τ).1 sd
  refine ⟨⟨_, _, _, weaklyCompatible_galoisRep X.K X.P X.D X.B τ.2.1 (.inr ⟨_, p⟩) w, by simp, fun ι => gIso_refl _⟩,
    fun v b hb => ?_, fun ι => ?_⟩
  · obtain ⟨l, hl, nl⟩ := other_prime X.K X.B X.D X.P (pt K v).max
    have := Fact.mk hl
    obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota l
    obtain ⟨c, hc⟩ := ((g l ι).ne' (pt K v)).2
    replace hc := (par_hat X.K (pt K v) τ.1.2).subst (motive := fun φ : Par (pt K v) => ∀ a ∈ φ, a.2 = -(c : ℝ) / 2) (hc nl)
    have e := (congrArg (Cusp.par (pt K v)) sd').symm.trans (X.K.parOps _ (pt K v) τ.1.2).1
    have h2 := hc ((locOf _).dual b.1, -b.2) (Multiset.mem_of_le e.ge (Multiset.mem_map_of_mem _ hb))
    have h1 := hc b hb
    simp only at h2; linarith
  · have g := g ι.l ι.e
    obtain ⟨b, e, hb⟩ := exists_toGaloisRep_eq (K := K) ι (isRep_genericFibre g.rep).1
    have i : Iso (Gal K.K) (gen ((detHalfTwist K τ.1.2).r ι.l ι.e)) (ofG ⟨_, b⟩) :=
      ⟨1, fun x hx => Units.ext (by rw [one_mul, inv_one, mul_one, ofGaloisRep_val_of_mem _ hx]; exact hb _)⟩
    have ht := X.Q.ht _ ι.l K.K _ _ (fun t => Finset.univ.val.map fun i : Fin τ.1.1 =>
      a (ι.e.toRingHom.comp t) i + ((τ.1.1 : ℤ) - 1 - i)) i fun Q hQ hl => g.dR a w Q hQ hl
    rw [show W0.gal ι τ = _ from e]
    refine ⟨rfl, ?_, (orth_iff _).2 (((polarizedOdd_iff_isOrthogonalGaloisRep K.tr (isRep_genericFibre g.rep).1).1 (g.pol.2 _ p)).iso i), ht.1,
      fun v => ?_, fun v hv => ?_⟩
    · exact ((continuousOn_iff_continuous_domRestrict.1 (isRep_genericFibre g.rep).2)).congr fun x => (hb x).symm
    · refine (congrArg _ (ht.2 _)).trans ?_
      exact (ht_inf X.K _ sd' w _ _ (by ext; simp)).trans (ps_eq' τ v).symm
    · refine (wdPar_congr X.W.weil (pt K v) ι.e fun x hx => ?_).trans
        (((g.ne' (pt K v)).1 (mt (divides_iff_mem_prime v _).2 hv)).trans (par_hat X.K _ _))
      exact (dif_pos hx).trans (hb _)
end AutomorphicRepresentationsGL
end
end
