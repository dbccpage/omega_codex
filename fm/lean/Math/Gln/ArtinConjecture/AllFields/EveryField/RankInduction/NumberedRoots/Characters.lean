import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.FramePolydisc
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.NumberedRoots
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Function Fr
open Pat (OO ultraLimitHom StageIndex₂)
open Sh (Tame Datum)
variable {p n N : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {W A B σ ι : Type} [CommRing W] [CommRing A] [CommRing B]

def Gens {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] (s : Set Γ) : Prop := ∀ K : Subgroup Γ, IsClosed (K : Set Γ) → s ⊆ K → ∀ g, g ∈ K

theorem closed_eq {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [IsCNL B] (hp : (p : B) ∈ maximalIdeal B) {χ ψ : Γ →* Bˣ}
    (a : ∀ g, (χ g).1 - 1 ∈ maximalIdeal B) (b : ∀ g, (ψ g).1 - 1 ∈ maximalIdeal B) : IsClosed (χ.eqLocus ψ : Set Γ) := by
  let q (r : ℕ) : Bˣ →* B ⧸ maximalIdeal B ^ r := (Ideal.Quotient.mk _).toMonoidHom.comp (Units.coeHom B)
  have : (χ.eqLocus ψ : Set Γ) = ⋂ r, ((q r).comp χ).eqLocus ((q r).comp ψ) := Set.ext fun g => ⟨fun e => Set.mem_iInter.2 fun r => congrArg (q r) e, fun e =>
    Units.ext (sub_eq_zero.1 ((Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal B).ne_top).le (Ideal.mem_iInf.2 fun r => Ideal.Quotient.eq.1 (Set.mem_iInter.1 e r))))⟩
  rw [this]
  refine isClosed_iInter fun r => Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_)
  obtain ⟨U, hU⟩ := Iwasawa.AdicCont.of_sub_one_mem hp a r
  obtain ⟨V, hV⟩ := Iwasawa.AdicCont.of_sub_one_mem hp b r
  filter_upwards [U.mem_nhds_one, V.mem_nhds_one] with g u v
  exact (Ideal.Quotient.eq.2 (hU g u)).trans (Ideal.Quotient.eq.2 (hV g v)).symm

variable (S) in
abbrev wildProjection : S.H →ₜ* S.H := S.part {v | Wild v.1}

def gen (v : Tame S) (s : Bool) : S.H := bif s then v.τ else v.φ

theorem wildProjection_incl (v : S.primes) (a) : wildProjection S (S.incl v a) = if Wild v.1 then S.incl v a else 1 := by
  rw [wildProjection, Fld.Lev.part, S.lift_incl]
  by_cases h : Wild v.1 <;> simp only [Set.mem_setOf_eq, h, if_true, if_false]; rfl

theorem wildProjection_loc (v : WildPrime F) (g) : wildProjection S (S.loc v.1.place g) = S.loc v.1.place g := by
  have m : v.1 ∈ S.primes := S.mem_primes.2 (S.isLevel.2 v.2)
  rw [S.loc_place]; exact (wildProjection_incl (S := S) ⟨v.1, m⟩ _).trans (if_pos v.2)

theorem wildProjection_idem (a) : wildProjection S (wildProjection S a) = wildProjection S a := S.ext_proj fun v => by simp +contextual only [S.proj_part, if_true]

variable (dp : S.IsDeep)
include dp

theorem exists_dual (v : Tame S) : ∃ (g : Bool → v.1.1.H) (l : Bool → v.1.1.H →ₜ* Multiplicative ℤ_[p]), (∀ s, gen v s = S.incl v.1 (g s)) ∧
    (∀ s t, l s (g t) = .ofAdd (if s = t then 1 else 0)) ∧ ∀ a, (∀ s, l s a = 1) → a = 1 := by
  have d := (dp _ (S.mem_primes.1 v.1.2)).resolve_left v.2
  have t := Sh.FixedFieldPlaces.isTau_tau v.2
  have φ := Sh.FixedFieldPlaces.isFrob_frob v.1.1
  obtain ⟨f, fτ, fφ, ker⟩ := Marked.IsDeep.exists_coords (K := F.K) (q := ⟨v.1.1.place, Gal.tau v.1.1, Gal.frob v.1.1⟩) ⟨{ moving := d.1, isTau := t, isFrob := φ }, d⟩
  let f₁ (s : Bool) : v.1.1.D →ₜ* Multiplicative ℤ_[p] := bif s then .comp ⟨(AddMonoidHom.fst ℤ_[p] ℤ_[p]).toMultiplicative, continuous_fst⟩ f
    else .comp ⟨(AddMonoidHom.snd ℤ_[p] ℤ_[p]).toMultiplicative, continuous_snd⟩ f
  have e (s x) : f₁ s x = .ofAdd (bif s then (f x).toAdd.1 else (f x).toAdd.2) := by cases s <;> rfl
  choose l hl using fun s => Cl.exists_lift (S := .univ) (fun a ne => (not_forall.1 (mt IsFiniteZpModule.eq_one ne)).imp fun U h => ⟨h, IsFiniteZpModule.exists_pow_mem U⟩) (f₁ s) (by simp)
  refine ⟨fun s => toCl v.1.1.D _ (bif s then ⟨_, Place.I_le_D _ t.1.1, t.1.2⟩ else ⟨_, φ.mem_D, φ.1⟩), l, fun s => ?_, fun s t => ?_,
    (toCl_surjective _ _).forall.2 fun x h => IsFiniteZpModule.eq_one fun U => ?_⟩
  · simp only [← cl_coe]; cases s <;> exact S.loc_place _
  · refine (hl ..).trans ?_
    cases t
    · rw [e, fφ _ rfl]; cases s <;> rfl
    · rw [e, fτ _ rfl]; cases s <;> rfl
  obtain ⟨V, op, eV⟩ := isOpen_induced_iff.1 (U.isOpen.preimage (map_continuous (toCl v.1.1.D .univ)))
  obtain ⟨M, le⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one op ((Set.ext_iff.1 eV 1).2 (by simp))
  obtain ⟨m, nd, mem⟩ := ker x (Prod.ext ((hl true x).symm.trans (h _)) ((hl false x).symm.trans (h _))) M.toOpenSubgroup
  obtain ⟨k, hk⟩ := IsFiniteZpModule.exists_pow_mem U
  have : toCl v.1.1.D .univ x ^ m ∈ U := by rw [← map_pow]; exact (Set.ext_iff.1 eV (x ^ m)).1 (le mem)
  exact (QuotientGroup.eq_one_iff (N := U.toSubgroup) _).1 <| (pow_eq_one_iff_of_coprime (((Nat.Prime.coprime_iff_not_dvd Fact.out).2 nd).pow_left k)).1
    ⟨(QuotientGroup.eq_one_iff _).2 (hk _), (QuotientGroup.eq_one_iff _).2 this⟩

theorem mem_of_gens (K : Subgroup S.H) (c : IsClosed (K : Set S.H)) (w : ∀ (v : WildPrime F) (g : Dec v.1), S.loc v.1.place g.1 ∈ K) (t : ∀ v s, gen v s ∈ K) (a) : a ∈ K := by
  rw [← S.prod_incl_proj a]
  refine prod_mem fun v _ => ?_
  by_cases h : Wild v.1
  · obtain ⟨g, e⟩ := toCl_surjective _ _ (S.proj v a)
    rw [← e, ← cl_coe, ← S.loc_place]; exact w ⟨v, h⟩ ⟨⟨g, g.2.2⟩, g.2.1⟩
  obtain ⟨g, l, e, d, k⟩ := exists_dual dp ⟨v, h⟩
  exact Det.mem_of_dual l g d (H := K.comap (S.incl v.1).toMonoidHom) (c.preimage (S.incl v.1).continuous) (fun s => show S.incl _ _ ∈ K from e s ▸ t _ s)
    (fun x h => k x h ▸ one_mem _) _

theorem exists_chr [IsCNL B] (hp : (p : B) ∈ maximalIdeal B) (χ : S.H →* Bˣ) (sm : ∀ a, (χ a).1 - 1 ∈ maximalIdeal B) (x : Tame S → Bool → B) (m : ∀ v s, x v s ∈ maximalIdeal B) :
    ∃ δ : S.H →* Bˣ, (∀ a, (δ a).1 - 1 ∈ maximalIdeal B) ∧ (∀ a, δ (wildProjection S a) = χ (wildProjection S a)) ∧ ∀ v s, δ (gen v s) = 1 + x v s := by
  choose g l e d _ using exists_dual dp
  have (v) (s) : ∃ f : Multiplicative ℤ_[p] →* Bˣ, (∀ a, (f a).1 - 1 ∈ maximalIdeal B) ∧ f (.ofAdd 1) = 1 + x v s :=
    let ⟨f, a, b⟩ := exists_char hp (fun _ : Fin 1 => x v s) fun _ => m v s
    ⟨f.comp (AddMonoidHom.single (fun _ => ℤ_[p]) 0).toMultiplicative, fun _ => a _, b 0⟩
  choose f fs f1 using this
  obtain ⟨δ, h⟩ : ∃ δ : S.H →* Bˣ, ∀ a, δ a = χ (wildProjection S a) * ∏ v, ∏ s, f v s (l v s (S.proj v.1 a)) :=
    ⟨.mk' _ fun a b => by simp only [map_mul, Finset.prod_mul_distrib]; exact mul_mul_mul_comm .., fun _ => rfl⟩
  refine ⟨δ, fun a => Ideal.Quotient.eq.1 (by simp [h, Ideal.Quotient.eq.2 (sm _), Ideal.Quotient.eq.2 (fs _ _ _)]), fun a => ?_, fun v s => ?_⟩
  · have (v : Tame S) : S.proj v.1 (wildProjection S a) = 1 := (S.proj_part ..).trans (if_neg v.2)
    simp only [h, wildProjection_idem, this, map_one, Finset.prod_const_one, mul_one]
  rw [h, e, wildProjection_incl, if_neg v.2, Fintype.prod_eq_single v fun u ne => by rw [S.proj_incl_of_ne fun e => ne (Subtype.ext (Subtype.ext e))]; simp, S.proj_incl]
  cases s <;> simp [d, f1]

theorem torsion_wildProjection_of_isOfFinOrder {a : S.H} (h : IsOfFinOrder a) : wildProjection S a = a := S.ext_proj fun v => (S.proj_part ..).trans <| ite_eq_left_iff.2 fun w => by
  obtain ⟨-, l, -, -, k⟩ := exists_dual dp ⟨v, w⟩
  exact (k _ fun s => (((l s).comp (S.proj v)).toMonoidHom.isOfFinOrder h).eq_one').symm

end ArtinAllFields.EF.RankInduction₂.NumberedRoots
