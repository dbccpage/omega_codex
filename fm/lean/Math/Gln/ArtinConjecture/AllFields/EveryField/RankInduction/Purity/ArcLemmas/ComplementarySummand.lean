import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ArcLemmas.Defs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Product
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.SimplePrimes.UniqueConstituent
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.InitialPoints
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Letters
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.SimplePrimes.Occurrence
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.SimplePrimes.IntegralPoint
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas
open CategoryTheory IsLocalRing Gal Filter Function
open Pat (OO ultraLimitHom StageIndex₂)
open Ex (OrdinaryComplexParts Unital emap)
open ArtinSoluble.CA (IsCNL)
variable {p : ℕ} [Fact p.Prime] {W R B : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing R] [CommRing B] {D : Setting p} {A : D.Cls} {n b : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔦 : Ideal (𝒰 (OO W) D.K n)}

private theorem exists_field [IsLocalRing R] (g : B →+* R) {J : Ideal B} (q : J.IsPrime) (le : J ≤ RingHom.ker g) (ge : ∀ t, residue R (g t) = 0 → t ∈ J) :
    ∃ χ : _ →+* R, χ.comp (gen J) = g := by
  have u (y : nonZeroDivisors (B ⧸ J)) : IsUnit (Ideal.Quotient.lift J g le y) := by
    obtain ⟨t, e⟩ := Ideal.Quotient.mk_surjective y.1
    rw [← e, ← residue_ne_zero_iff_isUnit]
    exact fun z => nonZeroDivisors.coe_ne_zero y (e ▸ Ideal.Quotient.eq_zero_iff_mem.2 (ge t z))
  exact ⟨IsLocalization.lift u, RingHom.ext fun _ => IsLocalization.lift_eq u _⟩

private theorem relWt_le_ker_first_summand {k O : Type} [Field k] [CommRing O] [IsScal p O] [IsCNL O] {C : Cut n} {g : C.𝕋₃ O D.K →+* k} (pr : C.prod ⊥ (.span {(uT _ _ _).w}) ≤ RingHom.ker g)
    (h : relWt O n (blk D (C.c + b)) ≤ RingHom.ker (g.comp (C.in₀ _ _).toRingHom)) : relWt O _ (blk D b) ≤ RingHom.ker (g.comp (C.in₁ _ _).toRingHom) := Ideal.span_le.2 <| by
  rintro _ ⟨v, x, i, m, e, I, rfl⟩
  have sv : (sh C.c i : Fin (n + 1)).1 = C.c + i := Nat.mod_eq_of_lt (by have := Summands₂.cut_le C; omega)
  obtain ⟨⟨a, _, _⟩, e⟩ := FlaggedLoci.blk_wt.1 e
  have := (RingHom.sub_mem_ker_iff _).1 (h (Ideal.subset_span ⟨v, x, sh C.c i, m, FlaggedLoci.blk_wt.2 ⟨⟨a, by omega, by omega⟩, by rw [← e]; congr 1; omega⟩, I, rfl⟩))
  exact (RingHom.sub_mem_ker_iff _).2 ((((SimplePrimes.sides pr).1.δ v x i).symm.trans this).trans (congrArg g (((C.in₀ O D.K).commutes _).trans ((C.in₁ O D.K).commutes _).symm)))

open scoped Fr in
theorem exists_other [Algebra (ArtinSoluble.L.Op.Witt p) W] (𝔷 : ZetaOperatorFamily 𝔱) (C : Cut n) (y : ∀ c k, c + k ≤ n → MC.SimpleBase A (summand 𝔶 c k)) (y' : MC.SimpleBase A 𝔶) (b) :
    ∀ᶠ S in high A, ∀ (ν : NumberedSplittingAlgebra (𝔱.fr n S)) (R k : Type) [CommRing R] [IsCNL R] [Field k] [IsAlgClosed k] (φ : R →+* k) (s : 𝒰 (OO W) D.K n →+* ResidueField R) (G : 𝕋 (OO W) D.K n →+* R)
      (f : OO ν.Λ →+* R) (g : C.𝕋₃ (OO W) D.K →+* k) j, (𝔷.zetaAlphabet true S).Edge A 𝔶 b C (RingHom.ker s) → Injective φ → (∀ r, residue R (G r) = s (data _ _ n r)) →
    rel₀ _ n S ⊔ relWt _ n (blk D (C.c + b)) ≤ RingHom.ker G → f.comp ν.oo = G.comp (𝔱.fr n S).ι → ν.Splits C ((residue R).comp f) (s.comp (C.data₃ _ _).toRingHom) →
    g.comp (C.in₀ _ _).toRingHom = φ.comp G → C.prod ⊥ (.span {(uT _ _ _).w}) ≤ RingHom.ker g → ν.Splits C (φ.comp f) g →
    (𝔱.fr C.k' S).Occurs ((𝔱.fr _ S).ord 𝔱.𝔫) (g.comp (C.in₂ _ _).toRingHom) j →
    ∃ (g₃ : C.𝕋₃ (OO W) D.K →+* R) (val : _), φ.comp g₃ = g ∧ (∀ r, residue R (g₃ r) = s (C.data₃ _ _ r)) ∧
      C.prod (rel₀ _ _ S ⊔ relWt _ _ (blk D b)) (hecke (Cond.locus {} (summand 𝔶 C.c' C.k') S)) ≤ RingHom.ker g₃ ∧
      (𝔱.fr C.k' S).Has ((𝔱.fr _ S).ord 𝔱.𝔫) (g₃.comp (C.in₂ _ _).toRingHom) val ∧
      ∀ 𝔞 : LevelAlphabet 𝔱 S, 𝔞.Only (g.comp (C.in₂ _ _).toRingHom) fun l => φ (val (𝔞.op _ l)) := by
  by_cases hb : b + 2 * D.b ≤ C.k
  swap; exact .of_forall fun S ν R k _ _ _ _ φ s G f g j E => (hb E.ours.fits).elim
  have y₂ := y _ _ (Summands₂.cut_le' C)
  filter_upwards [forced (𝔱 := 𝔱) y y' (.inl hb), atSeeds 𝔷.𝒪 𝔱 y₂.1 (C.k' + 1), seed_locus y₂.1 (C.k' + 1), high_le (far_isLevel (A := A)), y₂.2]
    with S fo at' sd lv si ν R k _ _ _ _ φ s G f g j E inj res ker _ sp e₀ pr sp' oc
  have r := E.other
  replace si := si (𝔱.fr _ S) 𝔱.𝔫
  have kz : (𝔷.zetaAlphabet true S).HasKatz 𝔷.𝒪 S := by
    apply 𝔷.hasKatz <;> first | exact r.large | exact lv.2 | exact ⟨le_rfl, fun _ h k => (k h).elim⟩ | exact fun m => r.large.l2 (Ideal.mem_sup_left m)
  have al := SimplePrimes.alone _ r (at' _ kz r) (sd S lv.1 r.large le_rfl)
  obtain ⟨d₀, -, d₂⟩ := C.data₃_comp (O := OO W) (D := D)
  replace d₀ (z) : s (C.data₃ _ _ (C.in₀ _ _ z)) = s (data _ _ n z) := congrArg s (AlgHom.congr_fun d₀ z)
  replace d₂ : (s.comp (C.data₃ _ _).toRingHom).comp (C.in₂ _ _).toRingHom = (s.comp (C.other _ _).toRingHom).comp (data _ _ _).toRingHom :=
    RingHom.ext fun z => congrArg s (AlgHom.congr_fun d₂ z)
  have hJ : RingHom.ker ((s.comp (C.data₃ _ _).toRingHom).comp (C.in₂ _ _).toRingHom) = hecke (Cond.locus {} (summand 𝔶 C.c' C.k') S) := by rw [d₂, ← E.other_eq]; rfl
  have : CharZero (ResidueField R) := TowerConstituents.charZero ((s.comp (algebraMap _ _)).comp (padicIntHom p (OO W))) fun z => si.char (hJ.le (by rwa [RingHom.mem_ker, map_natCast]))
  have : CharZero k := (RingHom.charZero_iff inj).1 (residue R).charZero
  rw [← RingHom.ker_comp_of_injective G inj, ← e₀, sup_le_iff] at ker
  have rel := HeckePoints₂.rel₀_parts pr ker.1
  obtain ⟨u, ι, su, uι, -, uX⟩ := HeckePoints₂.frame_ser (𝔱.fr C.k' S)
  have fin := (r.line.finite si.deep (TowerConstituents.nice r).prime (TowerConstituents.nice r).ge).comp (.of_surjective u su)
  rw [RingHom.comp_assoc, show (𝔱.fr C.k' S).ι.comp u = ι.toRingHom from RingHom.ext uι] at fin
  obtain ⟨g₃, e₃, res₃, le⟩ := SimplePrimes.descend pr inj (s.comp (C.data₃ _ _).toRingHom) ι e₀ (fun z => (res z).trans (d₀ z).symm) ker.1
    (fun j => ⟨_, by rw [← uι, uX]; exact (𝔱.fr _ S).ι_X j, (𝔱.fr _ S).mem j⟩) hJ fin
    (fun v m => by
      refine ⟨∏ i : Fin (C.k + 1), (.X - .C (f (ultraLimitHom _ fun _ => (ν.y.δ (sh C.c i) (Sh.Tame.φ ⟨⟨v.1, m⟩, v.2⟩)).1) - 1)), (sp' ⟨⟨v.1, m⟩, v.2⟩).trans ?_, (sp ⟨⟨v.1, m⟩, v.2⟩).trans ?_⟩ <;>
        simp only [SimplePrimes.map_roots, RingHom.comp_apply])
    fun κ _ _ _ ψ g' le h₀ ha => by
      obtain ⟨⟨j', oc'⟩, key⟩ := SimplePrimes.special _ r al (g'.comp (C.in₂ _ _).toRingHom) oc rel.2
        (pr (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _))))) fun _ h => le h
      obtain ⟨e, only⟩ := fo κ (ψ.comp s) g' j' ((RingHom.ker_comp_of_injective _ ψ.injective).trans E.eq) (pr.trans le) (fun z => (h₀ z).trans (congrArg ψ (d₀ z))) ha oc'
      exact ⟨e, key ((ψ.comp s).comp (C.other _ _).toRingHom) (by rw [RingHom.comp_assoc, RingHom.ker_comp_of_injective _ ψ.injective]; exact E.other_eq)
        (by rw [e]; exact congrArg ψ.comp d₂) (only _)⟩
  have pr' : C.prod (rel₀ _ _ S ⊔ relWt _ _ (blk D b)) (hecke (Cond.locus {} (summand 𝔶 C.c' C.k') S)) ≤ RingHom.ker g :=
    sup_le (sup_le (Ideal.map_le_iff_le_comap.2 (sup_le rel.1 (relWt_le_ker_first_summand pr ker.2))) (Ideal.map_le_iff_le_comap.2 le)) (sup_le_iff.1 pr).2
  rw [← e₃, RingHom.ker_comp_of_injective _ inj] at pr'
  rw [← e₃, RingHom.comp_assoc, RingHom.ker_comp_of_injective _ inj] at le
  obtain ⟨χ, eχ⟩ := exists_field _ si.prime le fun t z => hJ.le ((res₃ _).symm.trans z)
  obtain ⟨_, -, o⟩ := r.line.line
  refine ⟨g₃, χ ∘ (𝔱.fr _ S).theta _, e₃, res₃, pr', by rw [← eχ]; exact o.has.map χ, fun 𝔞 => ?_⟩
  rw [← e₃, RingHom.comp_assoc, ← eχ, ← RingHom.comp_assoc]
  exact SimplePrimes.only_theta 𝔞 si (φ.comp χ)

end ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas
