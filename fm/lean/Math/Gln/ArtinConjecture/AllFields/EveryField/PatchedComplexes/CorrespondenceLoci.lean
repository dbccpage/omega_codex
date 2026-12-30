import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Correspondence
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseCase
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Unobstructedness
import Gln.ArtinConjecture.AllFields.RigidSpaces.FFinite
noncomputable section
namespace ArtinAllFields.EF.Sh.SolutionCorrespondence
open ArtinSoluble ArtinSoluble.CA IsLocalRing RankInduction₂ Filter
variable {p n : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {𝔶 : Ideal (𝒰 O D.K n)}

theorem exists_ring {𝔮 : Ideal (𝒰 O D.K n)} (pr : 𝔮.IsPrime) (le : sols O n S ≤ 𝔮) (h0 : (p : 𝒰 O D.K n) ∉ 𝔮) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsCNL R) (_ : IsDomain R) (_ : CharZero R) (_ : Algebra ℤ_[p] R) (_ : Algebra O R) (f : 𝒰 O D.K n →ₐ[O] R),
      IsLocalHom f ∧ Function.Surjective f ∧ RingHom.ker f = 𝔮 := by
  let z := (algebraMap O (𝒰 O D.K n ⧸ 𝔮)).comp (padicIntHom p O)
  have inj : Function.Injective z := (injective_iff_map_eq_zero z).2 fun a e => by_contra fun ne => by
    rw [PadicInt.unitCoeff_spec ne, map_mul, ((Units.isUnit _).map z).mul_right_eq_zero, map_pow, map_natCast] at e
    exact h0 (Ideal.Quotient.eq_zero_iff_mem.1 ((map_natCast _ p).trans (eq_zero_of_pow_eq_zero e)))
  exact ⟨𝒰 O D.K n ⧸ 𝔮, inferInstance, isCNL_of_surjective_of_nontrivial _ (Ideal.Quotient.factor_surjective le), inferInstance, (RingHom.charZero_iff inj).1 inferInstance,
    z.toAlgebra, inferInstance, Ideal.Quotient.mkₐ O 𝔮, ⟨(IsLocalHom.of_surjective (Ideal.Quotient.mk 𝔮) Ideal.Quotient.mk_surjective).1⟩,
    Ideal.Quotient.mk_surjective, Ideal.mk_ker⟩

theorem fFinite {σ R : Type} [CommRing R] [IsCNL R] [Algebra O R] (f : Ser O σ →ₐ[O] R) (su : Function.Surjective f) : FFinite p R := by
  have lf := IsLocalHom.of_surjective f.toRingHom su
  have lo : IsLocalHom (algebraMap O R) := ⟨fun a u => by rw [← f.commutes] at u; simpa using (lf.1 _ u).map (Ser.const O)⟩
  have : IsAlgClosed (ResidueField O) := IsScal.isAlgClosed
  have : IsAlgClosed (ResidueField R) := .of_ringEquiv (ResidueField O) _ (.ofBijective (ResidueField.map (algebraMap O R)) ⟨RingHom.injective _,
    (residue_surjective.comp su).forall.2 fun a => ⟨residue O (Ser.const O a), ((Ideal.Quotient.eq (I := maximalIdeal R) (x := f a) (y := algebraMap O R (Ser.const O a))).2
      (by simpa using map_nonunit f.toRingHom _ (Ser.sub_const_mem_max a))).symm⟩⟩)
  exact .of_completeNoetherianLocal ..

theorem ideal_le {𝔠 𝔠' : RankInduction₂.Cond D.K} (w : ∀ v, ∀ i ≤ n, ∀ h, 𝔠.wt v i = some h → 𝔠'.wt v i = some h) (z : 𝔠.zero ⊆ 𝔠'.zero)
    (e : 𝔠 = { wt := 𝔠.wt, zero := 𝔠.zero }) : 𝔠.ideal O (uS O D.K n).toLoc ≤ 𝔠'.ideal O (uS O D.K n).toLoc := by
  rw [e]; refine Ideal.span_mono fun r (h : Cond.Eqn O _ _ r) => show Cond.Eqn O _ _ r from ?_
  cases h with
  | w => exact .w
  | tri v g i k o => exact .tri v g i k o
  | chr v g i => exact .chr v g i
  | tors v g j t => exact .tors v g j t
  | wt v g i h a b => exact .wt v g i h (w v i i.is_le h a) b
  | zero j h => exact .zero j (z h)
  | cut _ _ _ _ h => exact h.choose_spec.1.elim
  | half _ _ _ _ h | tie _ _ _ _ h | modp _ h => exact h.elim

theorem locus_sheet : Cond.locus {} 𝔶 S = (RankInduction₂.blk D (n + 1)).locus 𝔶 S :=
  locus_congr (le_antisymm (ideal_le (by simp) subset_rfl rfl) (ideal_le (fun v i l h e => by have := (RankInduction₂.FlaggedLoci.blk_wt.1 e).1.2.1; omega) subset_rfl rfl))

theorem std_blk (b : ℕ) (Z) : Cond.Std { RankInduction₂.blk D b with zero := Z } n b := ⟨fun _ _ _ => rfl, fun _ h => h.elim⟩

theorem exists_seed (y : IsBase A 𝔶) (b : ℕ) : ∀ᶠ S in high A, ∀ {R : Type} [CommRing R] (f : 𝒰 O D.K n →+* R), Function.Surjective f →
    RingHom.ker f = (RankInduction₂.blk D b).locus 𝔶 S → ∀ P : Gal.GPt D.K n R, P.t = ((uS O D.K n).map f).t → P.x = ((uS O D.K n).map f).x →
    ∃ 𝔰, IsSeedAt S P 𝔰 ∧ ∀ j, ∃ 𝔯 ≤ 𝔰, 𝔯.IsPrime ∧ ∀ i, P.t i ∈ 𝔯 ↔ i ≠ j := by
  have lev : ∀ᶠ S in high A, S.Large ∧ ∃ T : A.Level, T.1 = S := eventually_inf_principal.2 (eventually_map.2 (.of_forall fun T l => ⟨l, T, rfl⟩))
  filter_upwards [y.isSeedAt b, y.eventually_isUnobstructed.filter_mono (inf_le_left : high A ≤ _), lev] with S seed U lev R _ f su ker P t x
  have a (Z) := U.at_of_std (std_blk b Z)
  have a' := U.at_of_std (𝔠 := .diag { RankInduction₂.blk D b with zero := .univ, modp := True }) (b := b) ⟨fun _ _ _ => rfl, fun _ h => h.elim⟩
  have le (Z) {𝔠 : RankInduction₂.Cond D.K} (h : 𝔠.At 𝔶) (w : 𝔠.wt = (RankInduction₂.blk D b).wt) (z : Z ⊆ 𝔠.zero) : Cond.locus { RankInduction₂.blk D b with zero := Z } 𝔶 S ≤ 𝔠.locus 𝔶 S :=
    locus_mono (ideal_le (fun _ _ _ _ e => by rwa [w]) z rfl) le_rfl U U (a Z).1 h
  have im {𝔠 : RankInduction₂.Cond D.K} (h : 𝔠.At 𝔶) (w : 𝔠.wt = (RankInduction₂.blk D b).wt) : ∃ 𝔯 : Ideal R, 𝔯.IsPrime ∧ 𝔯.comap f = 𝔠.locus 𝔶 S :=
    have l := ker.trans_le (le ∅ h w (Set.empty_subset _))
    have := (U.nice h).prime
    ⟨_, Ideal.map_isPrime_of_surjective su l, by rwa [Ideal.comap_map_of_surjective' f su, sup_eq_left]⟩
  obtain ⟨𝔰, _, e⟩ := im a' rfl
  have s := eventually_principal.1 seed S ⟨le_rfl, lev⟩ 0 0
  rw [← e] at s
  refine ⟨𝔰, isSeedAt_map su s t x, fun j => ?_⟩
  obtain ⟨𝔯, pr, r⟩ := im (a {j.1}ᶜ) rfl
  refine ⟨𝔯, (Ideal.comap_le_comap_iff_of_surjective f su _ _).1 (by rw [e, r]; exact le _ a' rfl (Set.subset_univ _)), pr, fun i => ?_⟩
  have := U.t_mem (a {j.1}ᶜ) i
  rw [← r] at this
  rw [t]; exact this.trans Fin.val_ne_iff
end ArtinAllFields.EF.Sh.SolutionCorrespondence
