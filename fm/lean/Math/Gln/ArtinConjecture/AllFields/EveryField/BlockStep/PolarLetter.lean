import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.FormalDisc.DiscreteValuationCase
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.TwistRings
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.FreeModel
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField.LiftFromStages
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
open ArtinSoluble Iwasawa Sh
variable {p n M : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {W O O' L : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] {C : Ctx F W} {𝔯 𝔯' : Rings p W}
  [CommRing O] [IsDomain O] [CA.IsCNL O] [PComplete p O] [CommRing O'] [IsDomain O'] [CA.IsCNL O'] [PComplete p O'] [Field L] [CharZero L]

open Dv

theorem Dv.isLocalHom (φ : 𝔯'.Hom 𝔯) : IsLocalHom φ.f := ⟨fun a u => by_contra fun h => by
  obtain ⟨a, n, rfl⟩ := (FixedFieldPlaces.mem_max 𝔯'.lim 𝔯'.st a).1 h
  exact (FixedFieldPlaces.mem_max 𝔯.lim 𝔯.st _).2 ⟨_, fun i => (n i).map (φ.φ i), (φ.comm a).symm⟩ u⟩

theorem Dv.exists_discreteValuationRing_splits (ch : (p : O) = 0) {Q : Polynomial O} (m : Q.Monic) : ∃ (𝔒 : Type) (_ : CommRing 𝔒) (_ : IsDomain 𝔒) (_ : IsDiscreteValuationRing 𝔒) (_ : CA.IsCNL 𝔒) (_ : PComplete p 𝔒)
    (g : O →+* 𝔒), IsLocalHom g ∧ Function.Injective g ∧ (Q.map g).Splits := by
  obtain ⟨𝔒, _, _, _, _, g, j, k, e, s⟩ := exists_trait (p := p) ⊥ ((IsLocalRing.residue O).comp Polynomial.constantCoeff)
    (SetLike.lt_iff_le_and_exists.2 ⟨bot_le, .X, by simp⟩) (by simpa using congrArg (IsLocalRing.residue O) ch) (m.map Polynomial.C)
  refine ⟨𝔒, _, ‹_›, ‹_›, ‹_›, .of_isNilpotent ⟨1, by simpa using congrArg (g.comp Polynomial.C) ch⟩, g.comp Polynomial.C, ⟨fun a => ?_⟩,
    ((RingHom.injective_iff_ker_eq_bot g).2 k).comp Polynomial.C_injective, by rwa [← Polynomial.map_map]⟩
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit, RingHom.comp_apply, e]; simp

omit [CA.IsCNL O] [CA.IsCNL O'] in
theorem Dv.finish {ι₀ ι k k' Λ : Type} [CommRing Λ] [Field k] [Field k'] [Algebra O' k'] [IsFractionRing O' k'] (j : O' →+* O) (J : k' →+* k) (I : O →+* k) (inj : Function.Injective I)
    (sq : ∀ a, J (algebraMap O' k' a) = I (j a)) (f : Λ →+* O) (θ : ι → O) {θ' : ι₀ → k'} {e e₀ : List ι₀ →₀ k'} (one : evalWords id θ' e = 1) (one₀ : evalWords id θ' e₀ = 1) (l : ι₀ → ι)
    (hθ : ∀ ν, I (θ (l ν)) = J (θ' ν)) (m : ℕ) (Po : ι → Prop) (D : (List ι →₀ Λ) → Prop)
    (h : ∀ ℓ : ι →₀ k, (∀ ν ∈ ℓ.support, Po ν) → evalLetters id (fun ν => I (θ ν)) ℓ ≠ 0 → ∀ (𝔅 : Type) [Ring 𝔅] [Algebra k 𝔅] (v : ι → 𝔅), (∀ Q, D Q → evalWords (I.comp f) v Q = 0) →
      IsNilpotent (wordLetterPowerProduct m l (e.mapRange J J.map_zero) (e₀.mapRange J J.map_zero) ℓ id v)) :
    ∃ (a b : List ι →₀ O') (c : O'), c ≠ 0 ∧ evalWords j θ a = j c ∧ evalWords j θ b = j c ∧ ∀ ℓ : ι →₀ O, (∀ ν ∈ ℓ.support, Po ν) → evalLetters id θ ℓ ≠ 0 →
      ∀ (𝔅 : Type) [Ring 𝔅] [Algebra O 𝔅] [Module.IsTorsionFree O 𝔅] (v : ι → 𝔅), (∀ Q, D Q → evalWords f v Q = 0) → IsNilpotent (evalWords j v a * evalLetters id v ℓ ^ m * evalWords j v b) := by
  have den (e : List ι₀ →₀ k') : ∃ c ≠ 0, ∃ a, ∀ {𝔅 𝔅' : Type} [Ring 𝔅] [Algebra O 𝔅] [Ring 𝔅'] [Algebra k 𝔅'] (Ψ : 𝔅 →+* 𝔅'), (∀ c, Ψ (algebraMap O _ c) = algebraMap k _ (I c)) →
      ∀ v : ι → 𝔅, Ψ (evalWords j v a) = I (j c) • evalWords J (fun ν => Ψ (v (l ν))) e := by
    obtain ⟨c, ne, Q, q⟩ := exists_den O' e
    refine ⟨c, ne, Q.mapDomain (List.map l), fun Ψ h v => ?_⟩
    rw [← sq, ← evalWords_smul, ← q, evp_mapRange, evp_mapDomain₂]
    exact ringHom_map_evp _ _ Ψ _ _ (by simp [h, sq])
  choose c ne a ha using den
  have val {e} (one : evalWords id θ' e = 1) : evalWords j θ (a e) = j (c e) := inj (by simp [ha e I fun _ => rfl, hθ, ← ringHom_map_evp θ' e J id J fun _ => rfl, one])
  refine ⟨pmul (a e) (a e₀), c e₀ • a e, c e₀ * c e, by simp [ne], by simp [evalPoly_pmul, val one, val one₀, mul_comm], by simp [evalWords_smul, val one], fun ℓ po ne 𝔅 _ _ _ v z => ?_⟩
  obtain ⟨𝔅', _, _, Ψ, i, k⟩ : ∃ (𝔅' : Type) (_ : Ring 𝔅') (_ : Algebra k 𝔅') (Ψ : 𝔅 →+* 𝔅'), Function.Injective Ψ ∧ ∀ c, Ψ (algebraMap O _ c) = algebraMap k _ (I c) := by
    let := (IsFractionRing.lift (K := FractionRing O) inj).toAlgebra
    have := Module.Free.of_divisionRing (FractionRing O) (TensorProduct O (FractionRing O) 𝔅)
    have : Module.Flat (FractionRing O) (TensorProduct O (FractionRing O) 𝔅) := .of_free
    let a : 𝔅 →ₐ[O] TensorProduct O (FractionRing O) 𝔅 := Algebra.TensorProduct.includeRight
    let b : _ →ₐ[FractionRing O] TensorProduct (FractionRing O) k (TensorProduct O (FractionRing O) 𝔅) := Algebra.TensorProduct.includeRight
    refine ⟨_, inferInstance, inferInstance, b.toRingHom.comp a.toRingHom, (Algebra.TensorProduct.includeRight_injective (RingHom.injective _)).comp fun x y e => ?_, fun c => ?_⟩
    · obtain ⟨c, e⟩ := IsLocalizedModule.exists_of_eq (S := nonZeroDivisors O) (f := TensorProduct.mk O (FractionRing O) 𝔅 1) e
      exact smul_right_injective 𝔅 (nonZeroDivisors.coe_ne_zero c) e
    · exact ((congrArg b (a.commutes c)).trans (b.commutes (algebraMap O _ c))).trans (congrArg (algebraMap k _) (IsFractionRing.lift_algebraMap inj c))
  have := h (ℓ.mapRange I I.map_zero) (fun ν m => po ν (Finsupp.support_mapRange m))
    (((evl_mapRange (.id _) ..).trans (map_evalLetters θ ℓ I id I fun _ => rfl).symm).trans_ne ((map_ne_zero_iff I inj).2 ne)) 𝔅' (fun ν => Ψ (v ν))
    fun Q d => by rw [← ringHom_map_evp v Q Ψ f (I.comp f) fun _ => k _, z Q d, map_zero]
  rw [← RingHom.coe_id, wordLetterPowerProduct, evp_mapRange, evp_mapRange, evl_mapRange] at this
  rw [← IsNilpotent.map_iff i]
  have sm (c : O) (x) : Ψ (c • x) = I c • Ψ x := by simp only [Algebra.smul_def, map_mul, k]
  simp only [map_mul, map_pow, evalPoly_pmul, evalWords_smul, sm, ha _ Ψ k, map_evalLetters v ℓ Ψ id I k, smul_mul_assoc, mul_smul_comm, smul_smul]
  exact this.smul _

theorem Step.divided (P : Step C 𝔯 n M) (f : 𝔯.Λ →+* O) [IsLocalHom f] (clear : P.Clear f) (x : 𝔯.Λ →+* L) (under : RingHom.ker x ≤ RingHom.ker f)
    {y' : Datum n (StageRingProduct 𝔯'.R) C.S} (ok : y'.Ok) (nb : y'.Numbered) (φ : 𝔯'.Hom 𝔯) (trunc : (y'.map φ.sq).δ = Fin.init P.y.δ)
    (f' : 𝔯'.Λ →+* O') (j : O' →+* O) [IsLocalHom j] (inj : Function.Injective j) (comm : j.comp f' = f.comp φ.f)
    {ρ : MatRep F.G (Fin n) O} {χ} (hχ : χ = lastChr (P.at_ f)) (pair : IsPair C.S ρ χ) (reg : ∃ g, IsReg C.S ρ χ g)
    (simple : Simple C.S ρ χ {a | (P.at_ x).δ (.last n) a = 1}) (μ : ∀ T : F.Lev, Iwasawa O' (ClassGroupModTorsion T)) (hμ : ∀ T, IsDeepModulus C.S T → Associated (mapCoeff _ j (μ T)) (xi T ρ)) :
    let θ (ν : DeepModulusLetter C.S 𝔯.Λ) : O := CyclicPatchedModules.integ (mapCoeff _ j (μ ν.T)) (f ∘ C.bd 𝔯 (lastChr (P.y.map 𝔯.x)) ν.l)
    ∃ (a b : List (DeepModulusLetter C.S 𝔯.Λ) →₀ O') (c : O'), c ≠ 0 ∧ evalWords j θ a = j c ∧ evalWords j θ b = j c ∧
      ∀ ℓ : DeepModulusLetter C.S 𝔯.Λ →₀ O, (∀ ν ∈ ℓ.support, ν.Polar (lastChr (P.y.map 𝔯.x))) → evalLetters id θ ℓ ≠ 0 →
      ∀ (𝔅 : Type) [Ring 𝔅] [Algebra O 𝔅] [Module.IsTorsionFree O 𝔅] (v : DeepModulusLetter C.S 𝔯.Λ → 𝔅),
        (∀ Q, P.Drops x (evalWords x (fun ν : DeepModulusLetter C.S 𝔯.Λ => P.op x ⊥ (C.katz 𝔯 _ ν.l)) Q) → evalWords f v Q = 0) →
        IsNilpotent (evalWords j v a * evalLetters id v ℓ ^ (p - 1) * evalWords j v b) := by
  subst hχ
  obtain ⟨g, reg⟩ := reg
  obtain ⟨𝔒, _, _, _, _, _, i, _, ii, sp⟩ := exists_discreteValuationRing_splits pair.char (ρ g).charpoly_monic
  have frac (R : Type) [CommRing R] [IsDomain R] : ∃ (k : Type) (_ : Field k) (_ : Algebra R k), IsFractionRing R k := ⟨FractionRing R, inferInstance, inferInstance, inferInstance⟩
  obtain ⟨k, _, _, _⟩ := frac 𝔒
  obtain ⟨k', _, _, _⟩ := frac O'
  have iI : Function.Injective ((algebraMap 𝔒 k).comp i) := (IsFractionRing.injective 𝔒 k).comp ii
  obtain ⟨J, sq⟩ : ∃ J : k' →+* k, ∀ a, J (algebraMap O' k' a) = algebraMap 𝔒 k (i (j a)) := ⟨_, IsFractionRing.lift_algebraMap (g := ((algebraMap 𝔒 k).comp i).comp j) (iI.comp inj)⟩
  replace comm (a) : j (f' a) = f (φ.f a) := congr($comm a)
  obtain ⟨w⟩ := 𝔯.nonempty_iwasawaLimitData (ClassGroupModTorsion C.S)
  obtain ⟨Φ, hΦ⟩ := exists_forms P w (i.comp f)
  obtain ⟨a, mem, ind, cas⟩ := exists_case pair C.large simple
  have c := cls_kum_of_large C.large mem
  obtain ⟨𝔫, core⟩ := core (k := k) (ρ := ρ.map i) P w (i.comp f) (clear_map P clear iI) x (fun a m => (congrArg i (under m)).trans i.map_zero) hΦ mem ind
    ((cas.map pair ii c).assoc (pair_map pair ii) c (xi_map pair.rep i).symm).1
  have ch : (p : k') = 0 := J.injective (by simpa using (clear_map P clear iI).char)
  obtain ⟨h, Z, c, ne, fib, faith⟩ := C.exists_model ((algebraMap O' k').comp f') 𝔫 P.pos ch ok nb (by
    have d := clear.disc
    have e (i : Fin n) (a) : j (f' (𝔯'.x (y'.δ i a))) = (P.at_ f).δ i.castSucc a := by rw [comm, φ.comm]; exact congr(f (𝔯.x ($trunc i a).1))
    simp only [Datum.disc, Sh.disc, map_prod, map_sub, Finset.prod_ne_zero_iff, sub_ne_zero] at d ⊢
    exact fun v m a ne q => d v m (a.1.castSucc, a.2.castSucc) (by simpa using ne) (by rw [← e, ← e]; exact congrArg j (IsFractionRing.injective O' k' q)))
  choose e idem using exists_idem ch (fun ν : Name C.S => c • Z.at_ ((algebraMap O' k').comp f') ν.l) fun ν => algebraMap O' k' (integral (μ ν.T) ν.l)
  have := Dv.isLocalHom φ
  have key := core ⟨h, fun T => (Z T).map (mapCoeff _ ((i.comp f).comp φ.f)), J c, fun T => mapCoeff _ i (mapCoeff _ j (μ T)), fun 𝒯 => (e 𝒯).mapRange J J.map_zero, pair_map pair ii,
    ⟨g, reg_map ii reg, by rwa [MatRep.map_apply, Matrix.charpoly_map]⟩, (map_ne_zero J).2 ne, fib.map _ (j := J) (by simp [sq, comm]),
    fun T m => ((hμ T m).map (mapCoeff _ i)).trans (xi_map (pair.rep.mono m.le) i).symm,
    fun 𝒯 => idem_map (idem 𝒯) J (fun ν => by ext; simp [ZetaOperators.at_, integral_coeff, sq, comm]) (by simp [integral_coeff, sq])⟩
    ⟨fun T => (Z T).map (mapCoeff _ φ.f), funext fun _ => Matrix.ext fun _ _ => (mapCoeff_mapCoeff ..).symm, fun A R _ _ g π _ j' q => by
      have := faith w.rings ⟨fun i => (w.hom.φ i).comp (φ.φ i), w.hom.f.comp φ.f, fun a => (congrArg w.hom.f (φ.comm a)).trans (w.hom.comm _)⟩ A R g π (j'.comp J) (by simp [q, sq, comm])
      rw [show Fin.init (w.datum P.y).δ = ((y'.map φ.sq).map w.hom.sq).δ from (Fin.init_snoc ..).trans (funext fun i => congrArg (MonoidHom.comp _) (congrFun trunc i).symm)]
      simp only [← mapCoeff_mapCoeff] at this
      exact this⟩
  have th (ν) : theta P (i.comp f) (fun T => mapCoeff _ i (mapCoeff _ j (μ T))) ν = i (theta P f (fun T => mapCoeff _ j (μ T)) ν) :=
    have c := lastChr_sub_one_not_isUnit_and_eq_one P.ok P.tors ν.mdl.le
    ((C.isLetter_bd c.1 c.2 ν.letter).map f).integ_map _ i
  simp only [th] at key
  refine finish j J _ iI sq f (theta P f fun T => mapCoeff _ j (μ T)) (idem _).one (idem _).one _ (fun ν => ?_) _ _ _ key
  rw [RingHom.comp_apply, ← th, Function.comp_apply, ← aug_ap, ← hΦ.ap, Φ.ap_lift]
  simp [integral_coeff, sq]

end ArtinAllFields.EF.BlockStep₂
