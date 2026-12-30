import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.LangTheoremOverTilt
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.Transport
section

open PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement
namespace TameTaylorWilesSystems.FontaineLaffailleLifts
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem isUnit_iff_not_norm_lt_one {E : PadicCoeffField p} {o : OE E} : IsUnit o ↔ ¬ ‖(o : Qp p)‖ < 1 := by
  constructor
  · rintro ⟨u, rfl⟩ h
    have e : ((u : OE E) : Qp p) * (((u⁻¹ : (OE E)ˣ) : OE E) : Qp p) = 1 := by
      rw [← Subalgebra.coe_mul, Units.mul_inv]; rfl
    have := congrArg norm e
    rw [norm_mul, norm_one] at this
    have h2 : ‖(((u⁻¹ : (OE E)ˣ) : OE E) : Qp p)‖ ≤ 1 := ((u⁻¹ : (OE E)ˣ) : OE E).2.2
    nlinarith [norm_nonneg ((u : OE E) : Qp p)]
  · intro h
    have h1 : ‖(o : Qp p)‖ = 1 := le_antisymm o.2.2 (not_lt.1 h)
    have h0 : (o : Qp p) ≠ 0 := by intro e; rw [e, norm_zero] at h1; exact zero_ne_one h1
    exact IsUnit.of_mul_eq_one (b := ⟨(o : Qp p)⁻¹, E.inv_mem o.2.1, by rw [norm_inv, h1, inv_one]⟩)
      (Subtype.ext (mul_inv_cancel₀ h0))

instance locO (E : PadicCoeffField p) : IsLocalRing (OE E) := .of_isUnit_or_isUnit_one_sub_self fun a => by
  rw [isUnit_iff_not_norm_lt_one, isUnit_iff_not_norm_lt_one, ← not_and_or]
  exact fun h => by simpa using LocalLiftingRing.norm_add_lt_of_lt_of_lt₂ h.1 h.2

theorem mem_maximalIdeal_iff_norm_lt_one₂ {E : PadicCoeffField p} {o : OE E} : o ∈ maximalIdeal (OE E) ↔ ‖(o : Qp p)‖ < 1 := by
  rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_not_norm_lt_one, not_not]

theorem finRes (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] : Module.Finite ℤ_[p] (ResidueField (OE E)) :=
  Module.Finite.of_surjective (AinfFrobeniusEquations.res p (OE E)).toLinearMap (AinfFrobeniusEquations.res_surj (p := p))

theorem res_eq {E : PadicCoeffField p} {a b : OE E} (h : ‖(a : Qp p) - b‖ < 1) : AinfFrobeniusEquations.res p (OE E) a = AinfFrobeniusEquations.res p (OE E) b := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker]
  change a - b ∈ RingHom.ker (AinfFrobeniusEquations.res p (OE E)).toRingHom
  rw [show (AinfFrobeniusEquations.res p (OE E)).toRingHom = residue (OE E) from rfl, ker_residue, mem_maximalIdeal_iff_norm_lt_one₂]
  simpa using h

theorem weights_eq_of_congruent_lattices {h : ℕ} (hp : 4 * h + 7 ≤ p) {E1 E2 : PadicCoeffField p} [FiniteDimensional ℚ_[p] E1]
    [FiniteDimensional ℚ_[p] E2] {ρ1 : Γ p → GL (Fin n) (OE E1)} {ρ2 : Γ p → GL (Fin n) (OE E2)}
    {X1 : GL (Fin n) (OE E1)} {X2 : GL (Fin n) (OE E2)} {μ1 μ2 : Fin n → ℕ}
    {Y1 : Matrix (Fin n) (Fin n) (AinfWithCoefficients p (OE E1))} {Y2 : Matrix (Fin n) (Fin n) (AinfWithCoefficients p (OE E2))}
    (F1 : IsFontaineLaffaille (p := p) h X1 μ1 ρ1 Y1) (F2 : IsFontaineLaffaille (p := p) h X2 μ2 ρ2 Y2)
    (e : ∀ γ i j, ‖(((ρ1 γ).val i j : OE E1) : Qp p) - (((ρ2 γ).val i j : OE E2) : Qp p)‖ < 1) :
    Finset.univ.val.map μ1 = Finset.univ.val.map μ2 := by
  have : FiniteDimensional ℚ_[p] (E1 ⊔ E2 : PadicCoeffField p) := IntermediateField.finiteDimensional_sup _ _
  have := finRes (p := p) (E1 ⊔ E2)
  let f1 := (AinfFrobeniusEquations.res p (OE (E1 ⊔ E2))).comp (inc (le_sup_left : E1 ≤ E1 ⊔ E2))
  let f2 := (AinfFrobeniusEquations.res p (OE (E1 ⊔ E2))).comp (inc (le_sup_right : E2 ≤ E1 ⊔ E2))
  have G1 := AinfFrobeniusEquations.IsFontaineLaffaille.map f1 F1
  have G2 := AinfFrobeniusEquations.IsFontaineLaffaille.map f2 F2
  have q : BreuilKisin.psh f1.toRingHom ρ1 = BreuilKisin.psh f2.toRingHom ρ2 := funext fun γ => Units.ext (Matrix.ext fun i j =>
    res_eq (e γ i j))
  rw [q] at G1
  exact wt_eq AinfFrobeniusEquations.res_p hp G1 G2

theorem norm_red {l : ℕ} [Fact l.Prime] {x y : Ol l} (h : residue (Ol l) x = residue (Ol l) y) :
    ‖(x : Ql l) - (y : Ql l)‖ < 1 := by
  have := (LocalLiftingRing.res_iff (x := x - y)).1 (by rw [map_sub, h, sub_self])
  simpa using this

theorem entry_eq_of_eq_pullback {l : ℕ} [Fact l.Prime] {E : PadicCoeffField l} {j : Qb →+* Ql l} {ρ : Γ l → GL (Fin n) (OE E)}
    {σ : Rep n (Ol l)} (e : ∀ g, toL ρ g = localPullbackRep j σ g) (γ : Γ l) (a b : Fin n) :
    (((ρ γ).val a b : OE E) : Ql l) = (((σ (res j γ)).val a b : Ol l) : Ql l) :=
  congrArg (fun M : GL (Fin n) (Ql l) => M.val a b) (e γ)
end
end TameTaylorWilesSystems.FontaineLaffailleLifts
end
section

open PadicHodge PadicHodge.Z TameTaylorWilesSystems.AinfFrobeniusEquations Matrix IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement

namespace TameTaylorWilesSystems.Fr
noncomputable section
variable {l : ℕ} [Fact l.Prime] {n : ℕ}

theorem charpoly_tri {R : Type} [CommRing R] {M : Matrix (Fin n) (Fin n) R} (hM : M.BlockTriangular id) :
    M.charpoly = ∏ a, (Polynomial.X - Polynomial.C (M a a)) := by
  rw [Matrix.charpoly, Matrix.det_of_isUpperTriangular]
  · simp [Matrix.charmatrix_apply_eq]
  · intro a b hab
    have hab' : b < a := hab
    simp [hM hab', (ne_of_gt hab')]

theorem ex_E' (E : PadicCoeffField l) [FiniteDimensional ℚ_[l] E] (X : Matrix (Fin n) (Fin n) (kl l)) :
    ∃ E' : PadicCoeffField l, E ≤ E' ∧ FiniteDimensional ℚ_[l] E' ∧ ∀ a b, ∃ o : OE E', LarsenPink.integersToResidueClosure E' o = X a b := by
  choose o ho using fun ab : Fin n × Fin n => residue_surjective (R := Ol l) (X ab.1 ab.2)
  let Ea : Fin n × Fin n → PadicCoeffField l := fun ab => IntermediateField.adjoin ℚ_[l] {((o ab : Ol l) : Ql l)}
  have : ∀ ab, FiniteDimensional ℚ_[l] (Ea ab) := fun ab =>
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  refine ⟨E ⊔ ⨆ ab, Ea ab, le_sup_left, inferInstance, fun a b => ?_⟩
  have hm : ((o (a, b) : Ol l) : Ql l) ∈ E ⊔ ⨆ ab, Ea ab :=
    (le_sup_right : (⨆ ab, Ea ab) ≤ _) ((le_iSup Ea (a, b)) (IntermediateField.mem_adjoin_simple_self _ _))
  refine ⟨⟨_, hm, mem_padicClosureIntegers_iff_norm_le_one₂.1 (o (a, b)).2⟩, ?_⟩
  rw [← ho (a, b)]
  rfl

def iota (E : PadicCoeffField l) : ResidueField (OE E) →+* kl l :=
  Ideal.Quotient.lift (maximalIdeal (OE E)) (LarsenPink.integersToResidueClosure E) fun _ ha => LocalLiftingRing.res_iff.2 (FontaineLaffailleLifts.mem_maximalIdeal_iff_norm_lt_one₂.1 ha)
theorem iota_res (E : PadicCoeffField l) (o : OE E) : iota E (AinfFrobeniusEquations.res l (OE E) o) = LarsenPink.integersToResidueClosure E o := rfl
theorem fin_res (E : PadicCoeffField l) [FiniteDimensional ℚ_[l] E] : Finite (ResidueField (OE E)) := by
  have := FontaineLaffailleLifts.finRes E
  exact (finite_and_exists_coordinates (p := l) (k := ResidueField (OE E)) AinfFrobeniusEquations.res_p).1
def zO : ℤ_[l] →+* Ol l := (algebraMap ℤ_[l] (Ql l)).codRestrict (Ol l).toSubring fun z =>
  mem_padicClosureIntegers_iff_norm_le_one₂.2 (by rw [IsScalarTower.algebraMap_apply ℤ_[l] ℚ_[l] (Ql l), PadicAlgCl.norm_extends]; exact z.2)
theorem residueEmbedding_algebraMap_padicInt (E : PadicCoeffField l) [FiniteDimensional ℚ_[l] E] (z : ℤ_[l]) :
    iota E (algebraMap ℤ_[l] (ResidueField (OE E)) z) = residue (Ol l) (zO z) :=
  DFunLike.congr_fun (LarsenPink.TameInertiaTriangularForm.padicInt_ringHom_ext_of_charP ((iota E).comp (algebraMap _ _)) ((residue (Ol l)).comp zO)) z

end
end TameTaylorWilesSystems.Fr
end
section

open PadicHodge PadicHodge.Z TameTaylorWilesSystems.AinfFrobeniusEquations Matrix IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement

namespace TameTaylorWilesSystems.Fr
noncomputable section
variable {l : ℕ} [Fact l.Prime] {n h : ℕ}

theorem multiset_map_eq_of_intCast_eq {μ μ' : Fin n → ℕ}
    (e : Finset.univ.val.map (fun i => (μ i : ℤ)) = Finset.univ.val.map (fun i => (μ' i : ℤ))) :
    Finset.univ.val.map μ = Finset.univ.val.map μ' := by
  have e' : (Finset.univ.val.map μ).map (Nat.cast : ℕ → ℤ) = (Finset.univ.val.map μ').map Nat.cast := by
    simpa [Multiset.map_map, Function.comp_def] using e
  exact Multiset.map_injective Nat.cast_injective e'

theorem finL (E : PadicCoeffField l) [FiniteDimensional ℚ_[l] E] : IsFiniteLocalPadicAlgebra l (OE E) := ⟨inferInstance, inferInstance⟩

theorem fontaineLaffaille_tameWeights (hex : ∀ (p : ℕ) [Fact p.Prime], TameTaylorWilesSystems.T.FontaineLaffailleExistence p) (hmor : ∀ (p : ℕ) [Fact p.Prime], TameTaylorWilesSystems.T.FontaineLaffailleFunctorial p)
    (hcr : ∀ (p : ℕ) [Fact p.Prime], TameTaylorWilesSystems.T.FontaineLaffailleCrystalline p) (hsub : ∀ (p : ℕ) [Fact p.Prime], TameTaylorWilesSystems.T.FontaineLaffailleSubobjects p)
    (hess : ∀ (p : ℕ) [Fact p.Prime], TameTaylorWilesSystems.T.FontaineLaffailleEssentialSurjectivity p) : TameTaylorWilesSystems.T.FontaineLaffailleTameWeights := by
  intro n h
  refine ⟨4 * h + 7, fun l _ k P σ μ X hl a hd hμ hc hdr htri g hg ε hε => ?_⟩
  obtain ⟨j, hj⟩ := (trans l).ex P a.2.1 a.2.2
  have hb : Box n h k P σ := ⟨hc, _, hdr, fun _ _ x hx => by
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
    exact ⟨by positivity, by exact_mod_cast hμ i⟩⟩
  obtain ⟨E, ρ, X', μ', Y, fd, e, hf, hdr'⟩ := exists_isFontaineLaffaille (hess l) (hcr l) (by omega) a hd hj hb
  have hw : Finset.univ.val.map μ' = Finset.univ.val.map μ :=
    multiset_map_eq_of_intCast_eq ((deRhamWithHodgeTateWeights.ht hdr' hj 1).uniq (deRhamWithHodgeTateWeights.ht hdr hj 1))
  obtain ⟨E', le, fd', lift⟩ := ex_E' E X.val
  have hf' := ((hex l n h (OE E) X' μ' (finL E) (by omega) hf.le).2.2 (OE E') (inc le)).1 ρ Y hf
  have hF := ((hex l n h (OE E') _ μ' (finL E') (by omega) hf.le).2.2 (ResidueField (OE E'))
    (AinfFrobeniusEquations.res l (OE E'))).1 _ _ hf'
  have := fin_res E'
  choose o ho using lift
  let TF : Matrix (Fin n) (Fin n) (ResidueField (OE E')) := fun a b => AinfFrobeniusEquations.res l (OE E') (o a b)
  have hT : TF.map (iota E') = X.val := by ext a b; exact (iota_res E' (o a b)).trans (ho a b)
  have hdet : TF.det ≠ 0 := fun h0 => by
    have := congrArg (iota E') h0
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hT, map_zero] at this
    exact ((Matrix.isUnit_iff_isUnit_det _).1 X.isUnit).ne_zero this
  let T := Matrix.GeneralLinearGroup.mkOfDetNeZero TF hdet
  have hFT := isFontaineLaffaille_conj hF T
  set ι := iota E'
  set ρF := BreuilKisin.psh (AinfFrobeniusEquations.res l (OE E')).toRingHom (BreuilKisin.psh (inc le).toRingHom ρ)
  have ent : ∀ γ, (ρF γ).val.map ι = (red σ (res j γ)).val := fun γ => by
    ext a b
    show LarsenPink.integersToResidueClosure E' (inc le ((ρ γ).val a b)) = residue (Ol l) ((σ (res j γ)).val a b)
    exact congrArg (residue (Ol l)) (Subtype.ext (FontaineLaffailleLifts.entry_eq_of_eq_pullback e γ a b))
  have hTv : T.val.map ι = X.val := hT
  have hinv : (T⁻¹ : GL (Fin n) _).val.map ι = (X⁻¹ : GL (Fin n) _).val := by
    have h1 : X.val * (T⁻¹ : GL (Fin n) _).val.map ι = 1 := by
      rw [← hTv, ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
    calc _ = ((X⁻¹ : GL (Fin n) _).val * X.val) * (T⁻¹ : GL (Fin n) _).val.map ι := by
          rw [Units.inv_mul, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]
  have cjmap : ∀ γ, (T * ρF γ * T⁻¹).val.map ι = (LocalLiftingRing.cj X (red σ) (res j γ)).val := fun γ => by
    simp only [Units.val_mul, Matrix.map_mul]
    rw [hTv, ent γ, hinv]; rfl
  have mem : ∀ γ, res j γ ∈ loc k P := fun γ => by
    have : γ ∈ localGaloisComap j k P := by rw [localSubgroup_eq_top hd hj]; trivial
    exact this
  have tri : ∀ γ, (T * ρF γ * T⁻¹).val.BlockTriangular id := fun γ a b hab => ι.injective (by
    rw [map_zero]
    have := congrFun (congrFun (cjmap γ) a) b
    rw [Matrix.map_apply] at this
    rw [this]
    exact htri (res j γ) (mem γ) hab)
  obtain ⟨t, ht, hdiag⟩ := flag (hsub l) (hmor l) (by omega) hFT tri
  obtain ⟨γ, rfl⟩ : g ∈ (res j).range := by rw [(trans l).range P j hj]; exact Ine_le_Dec P hg
  have hdeg : Deg γ 0 0 := ((trans l).ine P j γ hj).1 hg
  have hcj : (LocalLiftingRing.cj X (red σ) (res j γ)).val = X.val * (red σ (res j γ)).val * X.val⁻¹ := by
    simp [LocalLiftingRing.cj, Matrix.coe_units_inv]
  have hεO : ε * zO (chi γ) = 1 := Subtype.ext (by
    have e1 := (trans l).eps j γ
    rw [cyclotomicCharacter_val_eq_algebraMap] at e1
    change (ε : Ql l) * algebraMap ℤ_[l] (Ql l) (chi γ) = 1
    rw [← e1, hε])
  have dg : ∀ a, (LocalLiftingRing.cj X (red σ) (res j γ)).val a a = residue (Ol l) ε ^ t a := fun a => by
    have h1 := congrArg ι (hdiag γ hdeg a)
    rw [map_mul, map_pow, map_one, residueEmbedding_algebraMap_padicInt] at h1
    have h2 := congrFun (congrFun (cjmap γ) a) a
    rw [Matrix.map_apply] at h2
    rw [← h2]
    have h3 := congrArg (residue (Ol l)) hεO
    rw [map_mul, map_one] at h3
    have h4 := congrArg (· ^ t a) h3
    simp only [one_pow] at h4
    linear_combination (residue (Ol l) ε ^ t a) * h1 - ι ((T * ρF γ * T⁻¹).val a a) * h4
  rw [← charpoly_units_conj X, ← hcj, charpoly_tri (htri _ (mem γ))]
  simp only [dg]
  have pm : ∀ s : Fin n → ℕ, ∏ a, (Polynomial.X - Polynomial.C (residue (Ol l) ε ^ s a)) =
      ((Finset.univ.val.map s).map fun m => Polynomial.X - Polynomial.C (residue (Ol l) ε ^ m)).prod :=
    fun s => by rw [Multiset.map_map]; rfl
  rw [pm t, pm μ, ht, hw]

end
end TameTaylorWilesSystems.Fr

namespace TameTaylorWilesSystems
theorem fLtame (hex : ∀ (p : ℕ) [Fact p.Prime], T.FontaineLaffailleExistence p) (hmor : ∀ (p : ℕ) [Fact p.Prime], T.FontaineLaffailleFunctorial p)
    (hcr : ∀ (p : ℕ) [Fact p.Prime], T.FontaineLaffailleCrystalline p) (hsub : ∀ (p : ℕ) [Fact p.Prime], T.FontaineLaffailleSubobjects p)
    (hess : ∀ (p : ℕ) [Fact p.Prime], T.FontaineLaffailleEssentialSurjectivity p) : T.FontaineLaffailleTameWeights :=
  Fr.fontaineLaffaille_tameWeights hex hmor hcr hsub hess
end TameTaylorWilesSystems
end
section

open PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace TameTaylorWilesSystems.FontaineLaffailleLifts
variable {l : ℕ} [Fact l.Prime] {n : ℕ}

theorem ex_j {k : Fld} {P : Ideal Zb} (a : At l k P) : ∃ j : Qb →+* Ql l, Ind j P :=
  (trans l).ex P a.2.1 a.2.2

theorem mem_loc {k : Fld} {P : Ideal Zb} {j : Qb →+* Ql l} (hd : Dec P ≤ Gal k) (hj : Ind j P)
    (γ : Γ l) : res j γ ∈ loc k P := by
  have : γ ∈ localGaloisComap j k P := by rw [Fr.localSubgroup_eq_top hd hj]; trivial
  exact this

theorem cong {k : Fld} {P : Ideal Zb} {j : Qb →+* Ql l} (hd : Dec P ≤ Gal k) (hj : Ind j P)
    {ρb : Rep n (kl l)} {σ1 σ2 : Rep n (Ol l)} (h1 : σ1 ∈ Lifts (loc k P) ρb)
    (h2 : σ2 ∈ Lifts (loc k P) ρb) {E1 E2 : PadicHodge.PadicCoeffField l} {ρ1 : Γ l → GL (Fin n) (PadicHodge.OE E1)}
    {ρ2 : Γ l → GL (Fin n) (PadicHodge.OE E2)} (e1 : ∀ g, toL ρ1 g = localPullbackRep j σ1 g)
    (e2 : ∀ g, toL ρ2 g = localPullbackRep j σ2 g) (γ : Γ l) (a b : Fin n) :
    ‖(((ρ1 γ).val a b : PadicHodge.OE E1) : Qp l) - (((ρ2 γ).val a b : PadicHodge.OE E2) : Qp l)‖ < 1 := by
  rw [entry_eq_of_eq_pullback e1, entry_eq_of_eq_pullback e2]
  refine norm_red ?_
  have m := mem_loc hd hj γ
  have := congrArg (fun M : GL (Fin n) (kl l) => M.val a b) ((h1.2 _ m).trans (h2.2 _ m).symm)
  exact this

theorem weights {h : ℕ} (hess : TameTaylorWilesSystems.T.FontaineLaffailleEssentialSurjectivity l) (hl : 4 * h + 7 ≤ l) {E : LocalLiftingRing.Cf l} {k : Fld}
    {P : Ideal Zb} {ρb : Rep n (kl l)} {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R} (a : At l k P) (hd : Dec P ≤ Gal k)
    (fd : FiniteDimensional ℚ_[l] E) (u : IsUniv E (loc k P) ρb R ρ)
    (ne : ∃ (y : PolarisedDeformation.Pt R) (σ : Rep n (Ol l)), IsPt (loc k P) ρ (y : R.R →+* Ql l) σ ∧ Box n h k P σ) :
    ∃ μ : Fin n → ℕ, (∀ i, μ i ≤ h) ∧ ∀ σ ∈ Lifts (loc k P) ρb, Box n h k P σ →
      PadicHodge.D.dR n l k P σ fun _ => Finset.univ.val.map fun i => (μ i : ℤ) := by
  obtain ⟨j, hj⟩ := ex_j a
  obtain ⟨y, σ0, hy, b0⟩ := ne
  have l0 : σ0 ∈ Lifts (loc k P) ρb := ((ptInt l E R y fd).2.2 n _ ρb ρ u.1).2 σ0 hy
  obtain ⟨E0, ρ0, X0, μ0, Y0, fd0, e0, F0, -⟩ := Fr.exists_isFontaineLaffaille hess (fontaineLaffailleCrystalline_holds l) hl a hd hj b0
  refine ⟨μ0, F0.le, fun σ hσ b => ?_⟩
  obtain ⟨E1, ρ1, X1, μ1, Y1, fd1, e1, F1, d1⟩ := Fr.exists_isFontaineLaffaille hess (fontaineLaffailleCrystalline_holds l) hl a hd hj b
  have w := weights_eq_of_congruent_lattices hl F1 F0 (cong hd hj hσ l0 e1 e0)
  have : (Finset.univ.val.map fun i => (μ1 i : ℤ)) = Finset.univ.val.map fun i => (μ0 i : ℤ) := by
    have := congrArg (Multiset.map (fun x : ℕ => (x : ℤ))) w
    rw [Multiset.map_map, Multiset.map_map] at this
    exact this
  rw [this] at d1
  exact d1
end TameTaylorWilesSystems.FontaineLaffailleLifts
end
section

open PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement Filter Topology
namespace TameTaylorWilesSystems.FontaineLaffailleLifts
noncomputable section
variable {l : ℕ} [Fact l.Prime] {n : ℕ} {E : PadicHodge.PadicCoeffField l} [FiniteDimensional ℚ_[l] E]

theorem finite_integers_quotient (J : Ideal (PadicHodge.OE E)) : Module.Finite ℤ_[l] (PadicHodge.OE E ⧸ J) :=
  Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℤ_[l] J).toLinearMap Ideal.Quotient.mk_surjective

theorem prime_mem_maximalIdeal_integers : ((l : PadicHodge.OE E)) ∈ maximalIdeal (PadicHodge.OE E) := mem_maximalIdeal_iff_norm_lt_one₂.2 (by simpa using LocalLiftingRing.norm_l)

theorem norm_le_unif : ∃ r < (1 : ℝ), ∀ o : PadicHodge.OE E, ‖(o : Qp l)‖ < 1 → ‖(o : Qp l)‖ ≤ r := by
  obtain ⟨ϖ, -, h1, h2⟩ := LocalLiftingRing.unif (E := E) inferInstance
  exact ⟨‖(ϖ : Ql l)‖, h1, fun o ho => LocalLiftingRing.norm_of_dvd (h2 ⟨o, LocalLiftingRing.mem_coefficientRing_iff.2 ⟨o.2.1, o.2.2⟩⟩ ho)⟩

theorem coe_mul_apply (M N : Matrix (Fin n) (Fin n) (PadicHodge.OE E)) (i j : Fin n) :
    (((M * N) i j : PadicHodge.OE E) : Qp l) = ∑ k, (M i k : Qp l) * (N k j : Qp l) := by
  simp [Matrix.mul_apply]

theorem spec {h : ℕ} (hh : h + 2 ≤ l) {X : GL (Fin n) (PadicHodge.OE E)} {μ : Fin n → ℕ}
    {ρs : Γ l → GL (Fin n) (PadicHodge.OE E)} {Ys : Matrix (Fin n) (Fin n) (AinfWithCoefficients l (PadicHodge.OE E))}
    (Fs : IsFontaineLaffaille (p := l) h X μ ρs Ys) (τ : Γ l → GL (Fin n) (PadicHodge.OE E)) (J : ℕ → Ideal (PadicHodge.OE E))
    {c : ℝ} (c0 : 0 ≤ c) (c1 : c < 1) (hJ : ∀ N, ∀ a ∈ J N, ‖(a : Qp l)‖ ≤ c ^ N)
    (Jm : ∀ N, J N ≤ maximalIdeal (PadicHodge.OE E))
    (lev : ∀ N, ∃ Y, IsFontaineLaffaille (p := l) h (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mkₐ ℤ_[l] (J N)).toRingHom X) μ
      (BreuilKisin.psh (Ideal.Quotient.mkₐ ℤ_[l] (J N)).toRingHom τ) Y ∧
      Y.map (mx (Ideal.Quotient.factorₐ ℤ_[l] (Jm N))).R =
        Ys.map (mx (Ideal.Quotient.mkₐ ℤ_[l] (maximalIdeal (PadicHodge.OE E)))).R) :
    ∃ e : GL (Fin n) (PadicHodge.OE E), (∀ i j, ‖(((e.val - 1) i j : PadicHodge.OE E) : Qp l)‖ < 1) ∧
      ∀ γ, τ γ = e * ρs γ * e⁻¹ := by
  classical
  letI := Ideal.Quotient.field (maximalIdeal (PadicHodge.OE E))
  have := finite_integers_quotient (E := E) (maximalIdeal _)
  have h0 : (l : PadicHodge.OE E ⧸ maximalIdeal (PadicHodge.OE E)) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (maximalIdeal (PadicHodge.OE E))), Ideal.Quotient.eq_zero_iff_mem]
    exact prime_mem_maximalIdeal_integers
  let m := Ideal.Quotient.mkₐ ℤ_[l] (maximalIdeal (PadicHodge.OE E))
  obtain ⟨Qs, hQs⟩ := (AinfFrobeniusEquations.IsFontaineLaffaille.map m Fs).inv
  have key : ∀ N, ∃ C : Matrix (Fin n) (Fin n) (PadicHodge.OE E), (∀ i j, (C - 1) i j ∈ maximalIdeal (PadicHodge.OE E)) ∧
      ∀ γ i j, ((τ γ).val * C - C * (ρs γ).val) i j ∈ J N := fun N => by
    obtain ⟨Y, F, hY⟩ := lev N
    have := finite_integers_quotient (E := E) (J N)
    let q := Ideal.Quotient.mkₐ ℤ_[l] (J N)
    let f := Ideal.Quotient.factorₐ ℤ_[l] (Jm N)
    obtain ⟨cN, e1, e2⟩ := AinfFrobeniusEquations.IsFontaineLaffaille.uq hh (AinfFrobeniusEquations.IsFontaineLaffaille.map q Fs) F
    have fq : f.comp q = m := AlgHom.ext fun x => Ideal.Quotient.factor_mk (Jm N) x
    have e3 : (cN.val.map f).map (aR l _) * Ys.map (mx m).R = Ys.map (mx m).R := by
      have := congrArg (fun M => M.map (mx f).R) e1
      rw [hY, Matrix.map_mul] at this
      have a1 : (cN.val.map (aR l _)).map (mx f).R = (cN.val.map f).map (aR l _) :=
        Matrix.ext fun _ _ => Mor.morphism_map_coeff _ _
      have a2 : (Ys.map (mx q).R).map (mx f).R = Ys.map (mx m).R :=
        Matrix.ext fun i j => by rw [Matrix.map_apply, Matrix.map_apply, mx_R_mx_R_eq_comp, fq]; rfl
      rw [a1, a2] at this
      exact this.symm
    have e4 := eq_one_of h0 hQs e3
    choose C hC using fun i j => Ideal.Quotient.mk_surjective (I := J N) (cN.val i j)
    refine ⟨Matrix.of C, fun i j => ?_, fun γ i j => ?_⟩
    · have := congrFun (congrFun e4 i) j
      rw [Matrix.map_apply, ← hC] at this
      rw [← Ideal.Quotient.eq_zero_iff_mem, Matrix.sub_apply, map_sub]
      change m (C i j) - _ = 0
      rw [show m (C i j) = f (q (C i j)) from rfl]
      change f (Ideal.Quotient.mk _ (C i j)) - _ = 0
      rw [this, Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
    · rw [← Ideal.Quotient.eq_zero_iff_mem]
      have hm : (Matrix.of C).map (Ideal.Quotient.mk (J N)) = cN.val := Matrix.ext fun a b => hC a b
      have := e2 γ
      have e5 : (BreuilKisin.psh q.toRingHom τ γ).val * cN.val = cN.val * (BreuilKisin.psh q.toRingHom ρs γ).val := by
        rw [this]; simp [mul_assoc]
      have e6 : ((τ γ).val * Matrix.of C - Matrix.of C * (ρs γ).val).map (Ideal.Quotient.mk (J N)) = 0 := by
        rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul, hm, sub_eq_zero]
        exact e5
      exact congrFun (congrFun e6 i) j
  choose C hC1 hC2 using key
  obtain ⟨r, r1, hr⟩ := norm_le_unif (E := E)
  let K : Set (Qp l) := {x | x ∈ E ∧ ‖x‖ ≤ 1}
  have Kc : IsCompact K := by
    have := LocalLiftingRing.isCompact_coefficientRing (E := E) inferInstance
    convert this using 1
    ext x; simp [LocalLiftingRing.mem_coefficientRing_iff, K]
  let u : ℕ → (Fin n → Fin n → Qp l) := fun N i j => (C N i j : Qp l)
  have hu : ∀ N, u N ∈ Set.univ.pi fun _ => Set.univ.pi fun _ => K :=
    fun N i _ j _ => ⟨(C N i j).2.1, (C N i j).2.2⟩
  obtain ⟨a, ha, φ, hφ, lim⟩ := (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => Kc).tendsto_subseq hu
  have lim2 : ∀ G : (Fin n → Fin n → Qp l) → Qp l, Continuous G →
      Tendsto (fun N => G (u (φ N))) atTop (𝓝 (G a)) := fun G hG => (hG.tendsto a).comp lim
  have cij : ∀ i j, Continuous fun M : Fin n → Fin n → Qp l => M i j :=
    fun i j => (continuous_apply j).comp (continuous_apply i)
  let e0 : Matrix (Fin n) (Fin n) (PadicHodge.OE E) := fun i j => ⟨a i j, (ha i trivial j trivial).1, (ha i trivial j trivial).2⟩
  have he0 : ∀ i j, ‖(((e0 - 1) i j : PadicHodge.OE E) : Qp l)‖ ≤ r := fun i j => by
    have t := (lim2 (fun M => M i j - ((1 : Matrix (Fin n) (Fin n) (PadicHodge.OE E)) i j : Qp l))
      ((cij i j).sub continuous_const)).norm
    refine le_of_tendsto t (Eventually.of_forall fun N => ?_)
    have := hr _ (mem_maximalIdeal_iff_norm_lt_one₂.1 (hC1 (φ N) i j))
    simpa [u] using this
  have rel : ∀ γ, (τ γ).val * e0 = e0 * (ρs γ).val := fun γ => by
    ext i j
    rw [coe_mul_apply, coe_mul_apply, ← sub_eq_zero]
    let G : (Fin n → Fin n → Qp l) → Qp l := fun M =>
      ∑ k, ((τ γ).val i k : Qp l) * M k j - ∑ k, M i k * ((ρs γ).val k j : Qp l)
    have Gc : Continuous G := (continuous_finsetSum _ fun k _ => continuous_const.mul (cij k j)).sub
      (continuous_finsetSum _ fun k _ => (cij i k).mul continuous_const)
    have t1 := lim2 G Gc
    have t2 : Tendsto (fun N => G (u (φ N))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun N => ?_) ((tendsto_pow_atTop_nhds_zero_of_lt_one c0 c1).comp
        hφ.tendsto_atTop)
      have := hJ _ _ (hC2 (φ N) γ i j)
      simpa [G, u, coe_mul_apply, Matrix.sub_apply] using this
    exact tendsto_nhds_unique t1 t2
  have unit : IsUnit e0 := by
    rw [Matrix.isUnit_iff_isUnit_det, ← residue_ne_zero_iff_isUnit, RingHom.map_det]
    have : (residue (PadicHodge.OE E)).mapMatrix e0 = 1 := Matrix.ext fun i j => by
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.one_apply]
      have h := he0 i j
      rw [Matrix.sub_apply, Matrix.one_apply] at h
      split_ifs with hij
      · rw [← sub_eq_zero, ← map_one (residue _), ← map_sub, residue_eq_zero_iff, mem_maximalIdeal_iff_norm_lt_one₂]
        simpa [hij] using h.trans_lt r1
      · rw [residue_eq_zero_iff, mem_maximalIdeal_iff_norm_lt_one₂]
        simpa [hij] using h.trans_lt r1
    rw [this, Matrix.det_one]; exact one_ne_zero
  refine ⟨unit.unit, fun i j => (he0 i j).trans_lt r1, fun γ => ?_⟩
  refine eq_mul_inv_of_mul_eq (Units.ext ?_)
  exact rel γ
end
end TameTaylorWilesSystems.FontaineLaffailleLifts
end
section

open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement
namespace TameTaylorWilesSystems.FontaineLaffailleLifts
noncomputable section
variable {l : ℕ} [Fact l.Prime] {n : ℕ} {E : PadicHodge.PadicCoeffField l} [FiniteDimensional ℚ_[l] E]

theorem unit_of_mk {x : PadicHodge.OE E} (h : Ideal.Quotient.mk (maximalIdeal (PadicHodge.OE E)) x ≠ 0) : IsUnit x := by
  by_contra hx
  exact h (Ideal.Quotient.eq_zero_iff_mem.2 ((mem_maximalIdeal _).2 hx))

omit [FiniteDimensional ℚ_[l] E] in
theorem frobeniusMatrix_map₂ {k : Type} [CommRing k] (f : PadicHodge.OE E →+* k) (μ : Fin n → ℕ)
    (U : Matrix (Fin n) (Fin n) (PadicHodge.OE E)) : (weightScaledMatrix l μ μ U).map f = weightScaledMatrix l μ μ (U.map f) := by
  ext i j; simp [weightScaledMatrix]

omit [FiniteDimensional ℚ_[l] E] in
theorem frobeniusMatrix_map_algHom {k : Type} [CommRing k] [Algebra ℤ_[l] k] (f : PadicHodge.OE E →ₐ[ℤ_[l]] k) (μ : Fin n → ℕ)
    (U : Matrix (Fin n) (Fin n) (PadicHodge.OE E)) : (weightScaledMatrix l μ μ U).map f = weightScaledMatrix l μ μ (U.map f) := by
  ext i j; simp [weightScaledMatrix]

theorem map_sub_one_mul {A R : Type} [CommRing A] [CommRing R] (a : A →+* R) (M : Matrix (Fin n) (Fin n) A)
    (Y : Matrix (Fin n) (Fin n) R) : (M - 1).map a * Y = M.map a * Y - Y := by
  rw [Matrix.map_sub _ (map_sub a), Matrix.map_one _ (map_zero a) (map_one a), Matrix.sub_mul, Matrix.one_mul]

theorem cb {k : Type} [CommRing k] [Algebra ℤ_[l] k] (f : PadicHodge.OE E →ₐ[ℤ_[l]] k)
    (M : Matrix (Fin n) (Fin n) (PadicHodge.OE E)) : (M.map (aR l _)).map (mx f).R = (M.map f).map (aR l k) :=
  Matrix.ext fun _ _ => Mor.morphism_map_coeff _ _

theorem fix {h : ℕ} (hp : 4 * h + 7 ≤ l) (X0 : GL (Fin n) (PadicHodge.OE E)) (μ : Fin n → ℕ)
    {ρr : Γ l → GL (Fin n) (PadicHodge.OE E ⧸ maximalIdeal (PadicHodge.OE E))}
    {Yr : Matrix (Fin n) (Fin n) (AinfWithCoefficients l (PadicHodge.OE E ⧸ maximalIdeal (PadicHodge.OE E)))}
    (Fr : IsFontaineLaffaille (p := l) h (GeneralLinearGroup.map (Ideal.Quotient.mkₐ ℤ_[l] (maximalIdeal (PadicHodge.OE E))).toRingHom X0)
      μ ρr Yr)
    {X'' : GL (Fin n) (PadicHodge.OE E)} {ρ'' : Γ l → GL (Fin n) (PadicHodge.OE E)}
    {Y'' : Matrix (Fin n) (Fin n) (AinfWithCoefficients l (PadicHodge.OE E))} (F'' : IsFontaineLaffaille (p := l) h X'' μ ρ'' Y'')
    (r'' : BreuilKisin.psh (Ideal.Quotient.mkₐ ℤ_[l] (maximalIdeal (PadicHodge.OE E))).toRingHom ρ'' = ρr) :
    ∃ X' : GL (Fin n) (PadicHodge.OE E), (∀ i j, X'.val i j - X0.val i j ∈ maximalIdeal (PadicHodge.OE E)) ∧
      ∀ ρs Ys, IsFontaineLaffaille (p := l) h X' μ ρs Ys →
        BreuilKisin.psh (Ideal.Quotient.mkₐ ℤ_[l] (maximalIdeal (PadicHodge.OE E))).toRingHom ρs = ρr →
        Ys.map (mx (Ideal.Quotient.mkₐ ℤ_[l] (maximalIdeal (PadicHodge.OE E)))).R = Yr →
        ∃ c : GL (Fin n) (PadicHodge.OE E), (∀ i j, (c.val - 1) i j ∈ maximalIdeal (PadicHodge.OE E)) ∧
          ∀ γ, ρs γ * c = c * ρ'' γ := by
  classical
  letI := Ideal.Quotient.field (maximalIdeal (PadicHodge.OE E))
  have := finite_integers_quotient (E := E) (maximalIdeal _)
  have h0 : (l : PadicHodge.OE E ⧸ maximalIdeal (PadicHodge.OE E)) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (maximalIdeal (PadicHodge.OE E))), Ideal.Quotient.eq_zero_iff_mem]
    exact prime_mem_maximalIdeal_integers
  set m := Ideal.Quotient.mkₐ ℤ_[l] (maximalIdeal (PadicHodge.OE E))
  have F2 := AinfFrobeniusEquations.IsFontaineLaffaille.map m F''
  rw [r''] at F2
  obtain ⟨U0, U0', f0, -, h1, -, r0, W0, e0⟩ := isFontaineLaffaille_iso h0 hp Fr F2
  choose s hs using fun x : PadicHodge.OE E ⧸ maximalIdeal (PadicHodge.OE E) => Ideal.Quotient.mk_surjective x
  let U : Matrix (Fin n) (Fin n) (PadicHodge.OE E) := Matrix.of fun i j => if μ i < μ j then 0 else s (U0 i j)
  have fU : Fil μ μ U := fun i j hij => by simp [U, hij]
  have mU : U.map m = U0 := Matrix.ext fun i j => by
    by_cases hij : μ i < μ j
    · simp [U, hij, f0 i j hij]
    · simp only [Matrix.map_apply, U, Matrix.of_apply, if_neg hij]; exact hs _
  have mdet : ∀ M : Matrix (Fin n) (Fin n) (PadicHodge.OE E), m M.det = (M.map m).det := fun M =>
    RingHom.map_det m.toRingHom M
  have dU0 : U0.det ≠ 0 := fun e => by
    have := congrArg Matrix.det h1
    rw [det_mul, e, zero_mul, det_one] at this
    exact zero_ne_one this
  have uU : IsUnit U.det := unit_of_mk (by rw [← Ideal.Quotient.mkₐ_eq_mk ℤ_[l]]; change m _ ≠ 0; rw [mdet, mU]; exact dU0)
  have l0 : ((l : PadicHodge.OE E) : Qp l) ≠ 0 := by simpa using LocalLiftingRing.l_ne (l := l)
  have dD : (diagonal fun i => (l : PadicHodge.OE E) ^ μ i).det ≠ 0 := by
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ fun e => l0 (by rw [e]; rfl)
  have dphi : (weightScaledMatrix l μ μ U).det = U.det := by
    have := congrArg Matrix.det (FB.phi_D (p := l) fU)
    rw [det_mul, det_mul, mul_comm] at this
    exact (mul_right_cancel₀ dD this).symm
  let Ug : GL (Fin n) (PadicHodge.OE E) := ((isUnit_iff_isUnit_det U).2 uU).unit
  let Pg : GL (Fin n) (PadicHodge.OE E) := ((isUnit_iff_isUnit_det _).2 (dphi ▸ uU : IsUnit (weightScaledMatrix l μ μ U).det)).unit
  let X' : GL (Fin n) (PadicHodge.OE E) := Ug * X'' * Pg⁻¹
  have hXU : U * X''.val = X'.val * weightScaledMatrix l μ μ U := by
    change U * X''.val = (Ug * X'' * Pg⁻¹).val * Pg.val
    rw [Units.val_mul, Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one,
      Units.val_mul]; rfl
  have hX0 : X'.val.map m = X0.val.map m := by
    have e1 := congrArg (Matrix.map · m) hXU
    simp only [Matrix.map_mul, frobeniusMatrix_map_algHom m, mU] at e1
    have e2 : U0 * X''.val.map m = X0.val.map m * weightScaledMatrix l μ μ U0 := r0
    have up : IsUnit (weightScaledMatrix l μ μ U0) := by
      rw [isUnit_iff_isUnit_det, ← mU, ← frobeniusMatrix_map_algHom m, ← mdet]
      exact ((isUnit_iff_isUnit_det _).1 Pg.isUnit).map m
    exact (up.mul_left_inj).1 (e1.symm.trans e2)
  refine ⟨X', fun i j => Ideal.Quotient.eq.1 (congrFun (congrFun hX0 i) j), fun ρs Ys Fs rs ys => ?_⟩
  obtain ⟨c, W, e1, e2⟩ := fLmor l n n h (PadicHodge.OE E) X' X'' μ μ ρs ρ'' Ys Y'' U ⟨inferInstance, inferInstance⟩
    (by omega) Fs F'' fU hXU
  have K := pkF h0
  obtain ⟨Q, hQ⟩ := F2.inv
  have e3 := congrArg (Matrix.map · (mx m).R) e1
  have hf : (mx m).f (mu l) = mu l := rfl
  simp only [Matrix.map_mul, Matrix.map_add _ (map_add _), FB.map_smul_ringHom, map_pow, Mor.morphism_map_ainf, hf, cb, mU, ys] at e3
  have key : ((c.map m) - 1).map (aR l (PadicHodge.OE E ⧸ maximalIdeal (PadicHodge.OE E))) * Y''.map (mx m).R =
      iR l (PadicHodge.OE E ⧸ maximalIdeal (PadicHodge.OE E)) (mu l) ^ (h + 1) •
      (iR l (PadicHodge.OE E ⧸ maximalIdeal (PadicHodge.OE E)) (mu l) ^ (l - 1 - (h + 1)) • (Yr * (W.map (mx m).R - W0))) := by
    rw [map_sub_one_mul, smul_smul, ← pow_add, show h + 1 + (l - 1 - (h + 1)) = l - 1 by omega, e3]
    conv_lhs => rw [e0]
    rw [← Matrix.mul_sub, add_sub_add_left_eq_sub, ← smul_sub, Matrix.mul_smul]
  have c1 := sub_eq_zero.1 (zero_of_dvd' K.nzd K.am hQ key)
  have uc : IsUnit c.det := unit_of_mk (by
    rw [← Ideal.Quotient.mkₐ_eq_mk ℤ_[l]]; change m _ ≠ 0; rw [mdet, c1, det_one]; exact one_ne_zero)
  refine ⟨((isUnit_iff_isUnit_det c).2 uc).unit, fun i j => ?_, fun γ => Units.ext (e2 γ)⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk ℤ_[l]]
  change m ((c - 1) i j) = 0
  have := congrFun (congrFun c1 i) j
  have e5 : m ((1 : Matrix (Fin n) (Fin n) (PadicHodge.OE E)) i j) = (1 : Matrix (Fin n) (Fin n) _) i j := by
    by_cases hij : i = j
    · subst hij; rw [Matrix.one_apply_eq, Matrix.one_apply_eq, map_one]
    · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne hij, map_zero]
  rw [Matrix.sub_apply, map_sub, e5]
  exact sub_eq_zero.2 this
end
end TameTaylorWilesSystems.FontaineLaffailleLifts
end
