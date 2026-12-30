import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.RigidFaces.ZetaOrders
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.RigidFaces.MassesMeasures
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.RigidFaces.DividedLetter
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.ConstantLetters
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PolarLetter
noncomputable section
namespace ArtinAllFields.EF.Rat.LinkedModules.RigidFaces
open ArtinSoluble Iwasawa BlockStep₂ Sh
variable {p n m M : ℕ} [Fact p.Prime] {D : Setting p} {W O O' L 𝔅 N N' ι : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] {C : BlockStep₂.Ctx D.K W} {𝔯 𝔯' : Rings p W}
  [CommRing O] [Field L] [CharZero L] [Ring 𝔅] [Algebra O 𝔅] [AddCommGroup N] [Module O N] [AddCommGroup N'] [Module O N'] {S : D.K.Lev}

theorem map_linearCombination_eq_eval (φ : N →ₗ[O] 𝔅) (v : ι → N) (g : ι →₀ O) : φ (g.linearCombination O v) = evalLetters id (fun i => φ (v i)) g := Finsupp.apply_linearCombination O φ v g

abbrev own (l : LocallyConstant (ClassGroupModTorsion S) ℤ) : Name S := ⟨S, ⟨⟨le_rfl, fun _ a b => (b a).elim⟩, fun _ a b => (b a).elim⟩, l⟩

variable [IsDomain O] [CA.IsCNL O] [PComplete p O] (P : BlockStep₂.Step C 𝔯 n M) (f : 𝔯.Λ →+* O) [IsLocalHom f] (x : 𝔯.Λ →+* L) (𝔮 : Ideal O) [𝔮.IsPrime]
  (Y : ∀ T : D.K.Lev, Iwasawa O (ClassGroupModTorsion T))

def tht (ν : DeepModulusLetter C.S 𝔯.Λ) : O := CyclicPatchedModules.integ (Y ν.T) (f ∘ ν.l)

structure Divides : Prop where
  disc : (P.at_ x).disc ≠ 0
  sides : ∃ a b : List (DeepModulusLetter C.S 𝔯.Λ) →₀ O, evalWords id (tht f Y) a ∉ 𝔮 ∧ evalWords id (tht f Y) b ∉ 𝔮 ∧
    ∀ ℓ : DeepModulusLetter C.S 𝔯.Λ →₀ O, (∀ ν ∈ ℓ.support, ν.Polar (lastChr (P.y.map 𝔯.x))) → evalLetters id (tht f Y) ℓ ≠ 0 →
      ∀ (𝔅 : Type) [Ring 𝔅] [Algebra O 𝔅] [Module.IsTorsionFree O 𝔅] (v : DeepModulusLetter C.S 𝔯.Λ → 𝔅), P.Inner x x f v → IsNilpotent (evalWords id v a * evalLetters id v ℓ ^ (p - 1) * evalWords id v b)
  mid : ∃ e : Iwasawa O (ClassGroupModTorsion C.S) → Iwasawa O (ClassGroupModTorsion C.S), (∀ μ, IsShift (lastChr (P.at_ f)) μ (e μ)) ∧ ∀ {ι : Type} [Finite ι] {Z : ι → Iwasawa O (ClassGroupModTorsion C.S)}, (∀ i, IsRig (Z i) (Y C.S)) →
    ∃ (ℓ g : LocallyConstant (ClassGroupModTorsion C.S) ℤ →₀ O) (c : O), c ≠ 0 ∧ evalLetters id (integral (e (Y C.S))) g ∉ 𝔮 ∧
      (∀ φ ∈ ℓ.support, ∀ (x : ClassGroupModTorsion C.S) (a : C.S.primes → ClassGroupModTorsion C.S), (p : ℤ) ∣ ∑ J : Finset C.S.primes, (-1) ^ J.card * φ (x * ∏ v ∈ J, a v)) ∧
      ∀ μ ∈ insert (e (Y C.S)) (Set.range fun i => e (Z i)), evalLetters id (integral μ) ℓ = c * evalLetters id (integral μ) g

theorem divides [CommRing O'] [CA.IsCNL O'] (clear : P.Clear f) (under : RingHom.ker x ≤ RingHom.ker f)
    {y' : Datum n (StageRingProduct 𝔯'.R) C.S} (ok : y'.Ok) (nb : y'.Numbered) (φ : 𝔯'.Hom 𝔯) (trunc : (y'.map φ.sq).δ = Fin.init P.y.δ)
    (j : O' →+* O) [IsLocalHom j] (inj : 𝔮.comap j = ⊥) (comm : ∀ a, f (φ.f a) ∈ j.range) (rank : m = n)
    {ρ : MatRep D.K.G (Fin m) O} {χ} (hχ : χ = lastChr (P.at_ f)) (pair : BlockStep₂.IsPair C.S ρ χ) (reg : ∃ g, IsReg C.S ρ χ g)
    (simple : BlockStep₂.Simple C.S ρ χ {a | (P.at_ x).δ (.last n) a = 1}) (mov : ∀ L, IsShift χ (xi C.S ρ) L → Moving (mapCoeff _ (algebraMap O 𝔮.ResidueField) L))
    (μ : ∀ T : D.K.Lev, Iwasawa O' (ClassGroupModTorsion T)) (ζ : ∀ T : D.K.Lev, Iwasawa O (ClassGroupModTorsion T)) (hμ : ∀ T, IsDeepModulus C.S T → Associated (mapCoeff _ j (μ T)) (xi T ρ))
    (hζ : ∀ T, IsDeepModulus C.S T → IsShift χ (ζ T) (mapCoeff _ f (C.zeta 𝔯 T))) : Divides P f x 𝔮 fun T => mapCoeff _ j (μ T) * ζ T := by
  subst rank
  have := Dv.charP pair
  refine ⟨?_, ?_, ?_⟩
  · have e {A : Type} [CommRing A] (g : 𝔯.Λ →+* A) : (P.at_ g).disc = g (P.y.map 𝔯.x).disc := by simp only [Datum.disc, Sh.disc, map_prod, map_sub]; rfl
    exact fun z => clear.disc ((e f).trans (under ((e x).symm.trans z)))
  · have i : Function.Injective j := (injective_iff_map_eq_zero j).2 fun a h => inj.le (show j a ∈ 𝔮 from h ▸ zero_mem 𝔮)
    have := i.isDomain
    have := j.charP i p
    choose s hs using comm
    obtain ⟨a, b, c, c0, ea, eb, H⟩ := P.divided f clear x under ok nb φ trunc ⟨⟨⟨s, i (by simp [hs])⟩, fun _ _ => i (by simp [hs])⟩, i (by simp [hs]), fun _ _ => i (by simp [hs])⟩
      j i (RingHom.ext hs) hχ pair reg simple μ hμ
    have e : tht f (fun T => mapCoeff _ j (μ T) * ζ T) = fun ν : DeepModulusLetter C.S 𝔯.Λ => CyclicPatchedModules.integ (mapCoeff _ j (μ ν.T)) (f ∘ C.bd 𝔯 (lastChr (P.y.map 𝔯.x)) ν.l) := funext fun ν => by
      rw [tht, mul_comm, ← (ν.letter.map f).integ_conv]
      refine congrArg _ (funext fun g => ?_)
      have l := (CyclicPatchedModules.LetterLinearForms.left ν.letter g).mul (letter_out (lastChr_sub_one_not_isUnit_and_eq_one P.ok P.tors ν.mdl.le)).1
      refine .trans (.trans (congrArg (CyclicPatchedModules.integ _) (funext fun h => ?_)) (hζ _ ν.mdl _ (l.map f)).symm) (l.integ_map _ f)
      rw [MonoidHom.inv_apply, Units.eq_mul_inv_iff_mul_eq, hχ]; exact (f.map_mul ..).symm
    have k {𝔅 : Type} [Ring 𝔅] [Algebra O 𝔅] (v : DeepModulusLetter C.S 𝔯.Λ → 𝔅) (a : _ →₀ O') : evalWords id v (a.mapRange j j.map_zero) = evalWords j v a := Dv.evp_mapRange (.id O) v j _ a
    refine ⟨a.mapRange j j.map_zero, b.mapRange j j.map_zero, ?_⟩
    rw [e, k, k, ea, eb]
    exact ⟨fun h => c0 (inj.le h), fun h => c0 (inj.le h), fun ℓ s t 𝔅 _ _ _ v h => by rw [k, k]; exact H ℓ s t 𝔅 v h⟩
  · obtain ⟨e, s, -⟩ := pair.exists_shift le_rfl
    have mdl : IsDeepModulus C.S C.S := (own 0).mdl
    refine ⟨e, hχ ▸ s, fun rig => ?_⟩
    obtain ⟨u, hu⟩ := (hμ _ mdl).symm
    have z : e (ζ C.S) = mapCoeff _ f (C.zeta 𝔯 C.S) := Dv.ext_integ fun l h => (s _ l h).trans (hζ _ mdl l h).symm
    have rig (i) := (rig i).shift (letter_out ⟨pair.small, pair.level⟩).2 s
    rw [← hu, mul_assoc, map_mul] at rig ⊢
    have : PComplete p 𝔮.ResidueField := .of_isNilpotent ⟨1, by simpa only [pow_one, map_natCast, map_zero] using congrArg (algebraMap O 𝔮.ResidueField) pair.char⟩
    refine exists_divided 𝔮 (mov _ (s _)) (order_xi C.large pair simple (s _)) (fun h => zeta_order C.large (((algebraMap O 𝔮.ResidueField).comp f).comp (padicIntHom p _)) ?_) rig
    rw [← Iwasawa.mapCoeff_mapCoeff, ← Iwasawa.mapCoeff_mapCoeff, ← Fintype.card_coe]
    refine Ideal.mem_of_dvd _ (map_dvd _ ?_) h
    rw [map_mul, (u.isUnit.map e).mul_left_dvd, z]; exact map_dvd _ (C.zeta_assoc 𝔯 mdl).dvd

variable {P f x 𝔮 Y} (H : Divides P f x 𝔮 Y) (v : Name C.S → 𝔅) (add : ∀ l l', v (own (l + l')) = v (own l) + v (own l'))
  (rig : IsRigid C.S (fun c => v (own (coset c))) fun c => integral (Y C.S) (coset c))
include H add rig

theorem Divides.no_char [Module.IsTorsionFree O 𝔅] (kill : ∀ z ∈ P.dropping x, evalWords f v z = 0) (θ : 𝔅 →ₐ[O] O ⧸ 𝔮)
    (hθ : ∀ ν, θ (v ν) = Algebra.ofId O _ (integral (Y ν.T) ν.l)) : False := by
  classical
  obtain ⟨disc, ⟨a, b, ha, hb, H⟩, e, s, K⟩ := H
  obtain ⟨fg, w, inner, hw⟩ := P.exists_constant_letters x disc f kill
  have mem (l) : v (own l) ∈ Submodule.span O (.range v) := Submodule.subset_span ⟨_, rfl⟩
  generalize Submodule.span O (.range v) = N at fg mem
  have := Module.Finite.iff_fg.2 fg
  obtain ⟨ι, _, ψ, sep⟩ := exists_forms O N
  let u : LocallyConstant (ClassGroupModTorsion C.S) ℤ →+ N := .mk' (fun l => ⟨_, mem l⟩) fun _ _ => Subtype.ext (add ..)
  choose Z hZ using fun i => integral_bijective.2 ((ψ i).toAddMonoidHom.comp u)
  obtain ⟨ℓ, g, c, c0, hg, pol, eq⟩ := K (Z := Z) fun i => (isRigid_iff (hasMass_coset _) (hasMass_coset _)).1 <|
    rig.imp (LinearMap.range (N.subtype.prod (ψ i))).toAddSubgroup (fun _ ⟨z, e⟩ => by
      obtain rfl : z = 0 := Subtype.ext (congrArg Prod.fst e)
      exact (congrArg Prod.snd e).symm.trans (ψ i).map_zero) fun U _ g h => ⟨integral (Y C.S) (coset (U, g)) • u (coset (U, h)), by rw [LinearMap.map_smul, hZ]; rfl⟩
  have ok := lastChr_sub_one_not_isUnit_and_eq_one P.ok P.tors le_rfl
  let t (φ : LocallyConstant (ClassGroupModTorsion C.S) ℤ) : DeepModulusLetter C.S 𝔯.Λ := ⟨C.S, (own 0).mdl, _, (Dv.letter_int φ).1.mul (letter_out ok).2⟩
  have et (μ : Iwasawa O (ClassGroupModTorsion C.S)) (φ) : CyclicPatchedModules.integ μ (f ∘ (t φ).l) = integral (e μ) φ := by
    rw [← (Dv.letter_int φ).2, s _ _ (Dv.letter_int φ).1]
    exact congrArg _ (funext fun _ => (f.map_mul ..).trans (by rw [map_intCast]; rfl))
  have tt : tht f Y ∘ t = integral (e (Y C.S)) := funext fun φ => by rw [Function.comp_apply, tht]; exact et (Y C.S) φ
  have val (g : _ →₀ O) : (g.linearCombination O u).1 = evalLetters id (fun l => v (own l)) g := by
    rw [← Submodule.subtype_apply, map_linearCombination_eq_eval]; exact congrArg (evalLetters id · g) (funext fun _ => rfl)
  have ex (φ) : ∃ z : N, z.1 = w (t φ) := by
    obtain ⟨g : LocallyConstant (ClassGroupModTorsion C.S) ℤ →₀ O, h, -⟩ := hw (t φ) 0
    rw [h]; exact ⟨_, val g⟩
  choose z hz using ex
  have ψz (i φ) : ψ i (z φ) = integral (e (Z i)) φ := by
    obtain ⟨g : LocallyConstant (ClassGroupModTorsion C.S) ℤ →₀ O, a, b⟩ := hw (t φ) (Z i)
    rw [show z φ = g.linearCombination O u from Subtype.ext (((hz φ).trans a).trans (val g).symm), map_linearCombination_eq_eval, ← et]
    exact (b.trans (congrArg (fun m : _ →+ O => evalLetters id m g) (hZ i))).symm
  have key : ℓ.linearCombination O z = c • g.linearCombination O z := sep _ _ fun i => by simp only [LinearMap.map_smul, map_linearCombination_eq_eval, ψz]; exact eq _ (.inr ⟨i, rfl⟩)
  replace key := congrArg N.subtype key
  rw [LinearMap.map_smul, map_linearCombination_eq_eval, map_linearCombination_eq_eval] at key
  simp only [Submodule.subtype_apply, hz] at key
  obtain ⟨k, nil⟩ := H (ℓ.mapDomain t) (fun ν h => by
    obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h)
    exact polar_mul ok.2 (pol φ hφ) _ _) ((Dv.evl_mapDomain (.id O) ℓ t _).trans_ne (by
      rw [tt]; exact (eq _ (.inl rfl)).trans_ne (mul_ne_zero c0 fun z => hg (z ▸ zero_mem 𝔮)))) 𝔅 w inner
  rw [show evalLetters id w (ℓ.mapDomain t) = _ from (Dv.evl_mapDomain (.id O) ℓ t w).trans key, smul_pow, mul_smul_comm, smul_mul_assoc, smul_pow,
    smul_eq_zero_iff_right (pow_ne_zero _ (pow_ne_zero _ c0))] at nil
  have ml {ι : Type} {v : ι → 𝔅} {y : ι → O} (h : ∀ i, θ (v i) = Algebra.ofId O _ (y i)) (g : ι →₀ O) : θ (evalLetters id v g) = Algebra.ofId O _ (evalLetters id y g) := by
    simp only [evalLetters, map_finsuppSum, map_smul, h]
  have θw (ν) : θ (w ν) = Algebra.ofId O _ (tht f Y ν) := by
    obtain ⟨g, a, b⟩ := hw ν (Y ν.T)
    rw [tht, a, b]; exact ml (fun _ => hθ _) g
  have ne {a} (h : a ∉ 𝔮) : Algebra.ofId O (O ⧸ 𝔮) a ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.1 h
  have := (IsNilpotent.map ⟨k, nil⟩ θ).eq_zero
  rw [map_mul, map_mul, map_pow, ConstantLetters.algHom_map_evp, ConstantLetters.algHom_map_evp, funext θw, ← ConstantLetters.algHom_map_evp, ← ConstantLetters.algHom_map_evp, ml fun _ => θw _] at this
  rw [← tt] at hg
  exact mul_ne_zero (mul_ne_zero (ne ha) (pow_ne_zero _ (ne hg))) (ne hb) this

theorem Divides.drops : ∃ z ∈ Algebra.adjoin O (.range fun ν => (v ν, integral (Y ν.T) ν.l)), z.2 ∉ 𝔮 ∧
    ∃ c ≠ (0 : O), c • z.1 ∈ Submodule.span O (evalWords f v '' P.dropping x) := by
  by_contra! no
  have mul : ∀ z ∈ Algebra.adjoin O (.range fun ν => (v ν, integral (Y ν.T) ν.l)), ∀ a ∈ Submodule.span O (evalWords f v '' P.dropping x),
      a * z.1 ∈ Submodule.span O (evalWords f v '' P.dropping x) ∧ z.1 * a ∈ Submodule.span O (evalWords f v '' P.dropping x) := fun z m => by
    refine Algebra.adjoin_induction ?_ (fun r a h => ?_) (fun _ _ _ _ s t a h => ?_) (fun _ _ _ _ s t a h => ?_) m
    · rintro _ ⟨ν, rfl⟩ a h
      refine (Submodule.span_le (p := let J := Submodule.span O (evalWords f v '' P.dropping x); J.comap (.mulRight O (v ν)) ⊓ J.comap (.mulLeft O (v ν)))).2 ?_ h
      rintro _ ⟨a, h, rfl⟩
      rw [show v ν = evalWords f v (.single [ν] 1) by simp [evalWords]]
      refine (P.dropping_mul x H.disc h (.single [ν] 1)).imp ?_ ?_ <;> exact fun h => Submodule.subset_span ⟨_, h, Dv.evalPoly_pmul ..⟩
    · rw [Prod.algebraMap_apply, ← Algebra.commutes, ← Algebra.smul_def, and_self]; exact Submodule.smul_mem _ _ h
    · rw [Prod.fst_add, mul_add, add_mul]; exact ⟨add_mem (s a h).1 (t a h).1, add_mem (s a h).2 (t a h).2⟩
    · rw [Prod.fst_mul, ← mul_assoc, mul_assoc _ _ a]; exact ⟨(t _ (s a h).1).1, (s _ (t a h).2).2⟩
  have mem (ν) := Algebra.subset_adjoin (R := O) (Set.mem_range_self (f := fun ν => (v ν, integral (Y ν.T) ν.l)) ν)
  generalize Algebra.adjoin O (.range fun ν => (v ν, integral (Y ν.T) ν.l)) = R at no mul mem
  let α := (AlgHom.fst O 𝔅 O).comp R.val
  let I : Ideal R := ⟨((Submodule.span O (evalWords f v '' P.dropping x)).comap α.toLinearMap).toAddSubmonoid, fun z _ h => (mul z z.2 _ h).2⟩
  have : I.IsTwoSided := ⟨fun z h => (mul z z.2 _ h).1⟩
  obtain ⟨B, _, _, π, su, ker, tf⟩ := exists_sat (⊥ : Ideal O) I
  have : Module.IsTorsionFree O B := .of_smul_eq_zero fun c b h => or_iff_not_imp_left.2 fun n => tf c n b h
  have zero (z) (h : α z ∈ Submodule.span O (evalWords f v '' P.dropping x)) : π z = 0 := (ker z).2 ⟨1, by simp, by rwa [one_smul]⟩
  let u (ν) : R := ⟨_, mem ν⟩
  obtain ⟨θ, e⟩ : ∃ θ : B →+* O ⧸ 𝔮, ∀ z, θ (π z) = Ideal.Quotient.mk 𝔮 z.1.2 :=
    ⟨_, π.toRingHom.liftOfSurjective_comp_apply su ⟨(Ideal.Quotient.mk 𝔮).comp ((RingHom.snd 𝔅 O).comp R.val.toRingHom), fun z h =>
      have ⟨c, c0, h⟩ := (ker z).1 h; Ideal.Quotient.eq_zero_iff_mem.2 (by_contra fun n => no z z.2 n c c0 h)⟩⟩
  refine H.no_char (fun ν => π (u ν)) (fun l l' => ?_) ?_ (fun z h => ?_) ⟨θ, fun c => (congrArg θ (π.commutes c)).symm.trans (e _)⟩ fun ν => e _
  · rw [← map_add, ← sub_eq_zero, ← map_sub]; exact zero _ (Set.mem_of_eq_of_mem (sub_eq_zero.2 (add l l')) (Submodule.zero_mem _))
  · exact rig.imp (α.prod π).toAddMonoidHom.range (fun _ ⟨z, e⟩ => (congrArg Prod.snd e).symm.trans (zero z (Set.mem_of_eq_of_mem (congrArg Prod.fst e :) (Submodule.zero_mem _))))
      fun U _ g h => ⟨integral (Y C.S) (coset (U, g)) • u (own (coset (U, h))), map_smul (α.prod π) ..⟩
  · rw [← ConstantLetters.algHom_map_evp]; exact zero _ (Submodule.subset_span ⟨z, h, (ConstantLetters.algHom_map_evp α f u z).symm⟩)

end ArtinAllFields.EF.Rat.LinkedModules.RigidFaces
