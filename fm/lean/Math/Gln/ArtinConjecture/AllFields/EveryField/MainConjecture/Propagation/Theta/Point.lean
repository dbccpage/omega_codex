import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Theta.Defs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta.Dictionary
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Patching.LimitMap
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Stages.Operators
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace ArtinAllFields.EF.MC.MainConjecturePropagation.ThetaPropagation
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter
open Gal (wildLev)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
open ArtinAllFields.Cx (Af Pl IsClassFn IsLev IsChar wild)
open Sh (Oper)
variable {p n : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {𝔫 : Sh.Num F} {B : L.Base p} {𝔨 : GlobalChoices₂ B}
  {A R C : Type} [CommRing A] [Algebra ℤ_[p] A] [Algebra (Witt p) A] [CommRing R] [Algebra ℤ_[p] R] [CommRing C] {V : Set (Pl 𝔫.K)} {U : OpenSubgroup T.LevelClassGroup}

section
variable {W : Type} [CommRing W] {r : ℕ}
open MvPowerSeries (X)

theorem exists_split (s : MvPowerSeries (Fin r) W) : ∃ (c : W) (t : Fin r → _), s = MvPowerSeries.C c + ∑ l, t l * X l := by
  have this (I : Finset (Fin r)) (s : MvPowerSeries (Fin r) W) (h : ∀ m : Fin r →₀ ℕ, (∀ l ∈ I, m l = 0) → s m = 0) : s ∈ Ideal.span (.range X) := by
    induction I using Finset.induction generalizing s with
    | empty => rw [show s = 0 from funext fun m => h m (by simp)]; exact zero_mem _
    | insert l I _ ih =>
      exact (Submodule.sub_mem_iff_left _ (ih (fun m => if m l = 0 then s m else 0) fun m k => ite_eq_right_iff.2 fun z => h m (by simpa [z]))).1
        (Ideal.mem_of_dvd _ (MvPowerSeries.X_dvd_iff.2 fun m z => sub_eq_zero.2 (if_pos z).symm) (Ideal.subset_span ⟨l, rfl⟩))
  obtain ⟨t, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 (this .univ (s - .C s.constantCoeff) fun m z => by
    obtain rfl : m = 0 := Finsupp.ext (by simpa using z)
    show (s - .C s.constantCoeff).constantCoeff = 0; simp)
  exact ⟨_, t, eq_add_of_sub_eq' e.symm⟩

variable [IsCNL C] [IsArtinianRing C]

local instance : IsLocalRing (OO C) := inferInstanceAs (IsLocalRing (UltraRing (UltraRing C)))

theorem lim_mem {a : StageIndex₂ → C} {n : ℕ} : ultraLimitHom C a ∈ maximalIdeal _ ^ n ↔ ∀ᶠ i in StageUltrafilter₃, a i ∈ maximalIdeal C ^ n :=
  UltraRing.mk_mem_pow.trans ((eventually_congr (.of_forall fun _ => UltraRing.mk_mem_pow)).trans (Pat.eventually_stageUltrafilter_iff (P := fun i => a i ∈ maximalIdeal C ^ n)).symm)

theorem lim_eq {a b : StageIndex₂ → C} : ultraLimitHom C a = ultraLimitHom C b ↔ ∀ᶠ i in StageUltrafilter₃, a i = b i := by
  obtain ⟨e, z⟩ := exists_nil C
  rw [← sub_eq_zero, ← map_sub]
  exact ⟨fun h => by simpa [z, sub_eq_zero] using (lim_mem (a := a - b) (n := e)).1 (by rw [h]; exact zero_mem _),
    fun h => UltraRing.eq_zero (A := UltraRing C) fun n => lim_mem.2 (h.mono (by simp +contextual))⟩

theorem exists_pts (f : W →+* C) (G : (StageIndex₂ → MvPowerSeries (Fin r) W) →+* OO C) (hc : ∀ c : StageIndex₂ → W, G (MvPowerSeries.C ∘ c) = ultraLimitHom C (f ∘ c))
    (hX : ∀ l, G (fun _ => X l) ∈ maximalIdeal _) : ∃ ζ : StageIndex₂ → MvPowerSeries (Fin r) W →+* C,
    (∀ i, (∀ c, ζ i (.C c) = f c) ∧ ∀ l, ζ i (X l) ∈ maximalIdeal C) ∧ ∀ s, G s = ultraLimitHom C fun i => ζ i (s i) := by
  have this (l) : ∃ t : StageIndex₂ → C, (∀ i, t i ∈ maximalIdeal C) ∧ G (fun _ => X l) = ultraLimitHom C t := by
    obtain ⟨t, e⟩ : ∃ t, ultraLimitHom C t = G fun _ => X l := by
      obtain ⟨a, e⟩ := UltraRing.mk_surjective (G fun _ => X l)
      obtain ⟨a, rfl⟩ := (UltraRing.mk_surjective (A := C)).comp_left a
      exact ⟨fun i => a i.1 i.2, e⟩
    refine ⟨fun i => if t i ∈ maximalIdeal C then t i else 0, fun i => by dsimp only; split_ifs with h; exacts [h, zero_mem _], e.symm.trans (lim_eq.2 ?_)⟩
    exact ((lim_mem (a := t) (n := 1)).1 (by rw [e, pow_one]; exact hX l)).mono fun i m => (if_pos (by rwa [pow_one] at m)).symm
  choose t m e using this
  have this (i) : ∃ ζ : MvPowerSeries (Fin r) W →+* C, (∀ c, ζ (.C c) = f c) ∧ ∀ l, ζ (X l) = t l i := by
    let _ : UniformSpace W := ⊥; let _ : UniformSpace C := ⊥
    obtain ⟨n, z⟩ := exists_nil C
    exact ⟨MvPowerSeries.eval₂Hom (φ := f) (a := (t · i)) continuous_of_discreteTopology
      ⟨fun l => IsNilpotent.isTopologicallyNilpotent ⟨n, z.le (Ideal.pow_mem_pow (m l i) n)⟩, by simp⟩, by simp [MvPowerSeries.coe_eval₂Hom]⟩
  choose ζ a b using this
  refine ⟨ζ, fun i => ⟨a i, fun l => b i l ▸ m l i⟩, ?_⟩
  obtain ⟨H, k⟩ : ∃ H : (StageIndex₂ → MvPowerSeries (Fin r) W) →+* OO C, ∀ s, H s = ultraLimitHom C fun i => ζ i (s i) := ⟨(ultraLimitHom C).comp (.pi fun i => (ζ i).comp (Pi.evalRingHom _ i)), fun _ => rfl⟩
  replace a (c : StageIndex₂ → W) : H (MvPowerSeries.C ∘ c) = G (MvPowerSeries.C ∘ c) := by rw [k, hc]; exact congrArg _ (funext fun i => a i _)
  replace b (l) : H (fun _ => X l) = G fun _ => X l := by simp only [k, b, e]
  suffices ∀ (n : ℕ) s, G s - H s ∈ maximalIdeal _ ^ n from fun s => (sub_eq_zero.1 (UltraRing.eq_zero (A := UltraRing C) (this · s))).trans (k s)
  intro n
  induction n with intro s
  | zero => simp
  | succ n ih =>
    choose c t e using fun i => exists_split (s i)
    rw [show s = MvPowerSeries.C ∘ c + ∑ l, (t · l) * fun _ => X l from funext (by simpa using e)]
    simp only [map_add, map_sum, map_mul, a, b, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← sub_mul]
    exact sum_mem fun l _ => Ideal.mul_mem_mul (ih _) (hX l)

theorem pt_local {f : W →+* C} [IsLocalHom f] {ζ : MvPowerSeries (Fin r) W →+* C} (a : ∀ c, ζ (.C c) = f c) (b : ∀ l, ζ (X l) ∈ maximalIdeal C) : IsLocalHom ζ := ⟨fun s u => by
  obtain ⟨c, t, rfl⟩ := exists_split s
  simpa [MvPowerSeries.isUnit_iff_constantCoeff, a, (residue_eq_zero_iff _).2 (b _)] using u.map (residue C)⟩
end

theorem diagonal {Q Y : Type} [Finite Q] (q : ℕ → Q) {u : ℕ → StageIndex₂ → Y} (e : ∀ j k, q j = q k → ∀ i, u j i = u k i) {v : StageIndex₂ → Y} (h : ∀ j, ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, u j i = v (j, i.2)) :
    ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, u i.1 i = v i := by
  obtain ⟨x, k⟩ := (NatHyperfilter.eventually_exists_iff (P := fun x j => q j = x)).1 (by simp)
  obtain ⟨j₀, rfl⟩ := k.exists
  have : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, q i.1 = q j₀ ∧ v (j₀, i.2) = v i := Pat.eventually_stageUltrafilter_iff.2 (k.mono fun j k =>
    (Pat.eventually_stageUltrafilter_iff.1 ((h j₀).and (h j))).exists.elim fun _ x => x.mono fun m x => ⟨k, x.1.symm.trans ((e _ _ k.symm _).trans x.2)⟩)
  filter_upwards [this, h j₀] with i a b using (e _ _ a.1 i).trans (b.trans a.2)

open Sh (IsWeil FieldType₂.under)

theorem weil_mem {P : ℕ → QPlace} {g : ℕ → GQ} {a : ℕ → (Af 𝔫.K)ˣ} (h : ∀ m, IsWeil (P m) (g m) (a m)) : ofSeq p g ∈ (Place.ofSeq p P).D ∧ ofSeq p g ∈ F.G := 
  StageFunctoriality.mem_loc ((Sh.FixedFieldPlaces.ae 𝔫).mono fun m e => (Sh.FixedFieldPlaces.sym_up e (h m)).mem)

theorem mem_of_under {P : ℕ → QPlace} (h : ∀ m, FieldType₂.under 𝔫.fld (P m) ∈ 𝔫.lev S m) : Place.ofSeq p P ∈ S := by
  obtain ⟨m, a, b⟩ := ((𝔫.gen_seq P).and (𝔫.mem_lev S (F.prime (.ofSeq p P)))).exists
  simpa using b.1 (by rw [Sh.Num.pl, a]; exact h m)

theorem weil_cl {P : ℕ → QPlace} {g : ℕ → GQ} {a : ℕ → (Af 𝔫.K)ˣ} (h : ∀ m, IsWeil (P m) (g m) (a m)) (mem : ∀ m, FieldType₂.under 𝔫.fld (P m) ∈ 𝔫.lev S m) :
    𝔫.limCl S a = S.toCl ⟨_, (weil_mem h).2⟩ := by
  rw [(𝔫.isLimCl S).unram a (.of_forall fun m => (Sh.FixedFieldPlaces.sunit_iff _).2 fun v n => ?_), 𝔫.lim_weil S P g a h]
  · exact S.artin_loc (mem_of_under mem) ⟨_, _⟩ (weil_mem h).1
  rw [← (h m).1, Sh.FixedFieldPlaces.lg_part_eq_ite, if_neg]
  rintro rfl; exact n (mem m)

variable [IsCNL C] [IsArtinianRing C] [PComplete p C] {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [Algebra ℤ_[p] Λ]

theorem ae_extends {y : Sh.Datum n Λ S} (ok : y.st.Ok) (k) (ζ : StageIndex₂ → Λ →+* C) {e : ℕ} (kill : ∀ i, maximalIdeal Λ ^ (e + 1) ≤ RingHom.ker (ζ i)) {χ : ℕ → F.G →* Cˣ} {S' T : ℕ → F.Lev}
    (stg : Stages S S') (big : ∀ᶠ m in NatHyperfilter, (∀ w ∈ T m, w.IsFixed) ∧ 𝔫.lev S m ⊆ 𝔫.lev (T m) 0)
    (has : ∀ᶠ m in NatHyperfilter, (S' m).Has (χ m) ∧ (∀ g, (χ m g).1 - 1 ∈ maximalIdeal C) ∧ ∀ w ∈ pPlaces p, ∀ g : F.G, ↑g ∈ w.D → χ m g = 1)
    (loc : ∀ w ∈ S, ∀ s, ofSeq p s ∈ w.D → ofSeq p s ∈ F.G → ∀ h : ∀ m, ofAbsGaloisRat p (s m) ∈ F.G, ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ζ i (y.δ k (S.loc w (ofSeq p s))).1 = (χ i.2 ⟨_, h i.2⟩).1) :
    ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ z : Sh.TruncatedStageRing Λ i.1 →+* C, (∀ x, z (algebraMap Λ _ x) = ζ i x) →
      Extends (𝔫.lev S i.2) z (𝔫.stageCharacter₂ y.st i k) ((T i.2).desc (χ i.2)) ∧ ∀ x, z (𝔫.stageCharacter₂ y.st i k (ArtinAllFields.Cx.part (wild p 𝔫.K) x)).1 = 1 := by
  choose P hP using Sh.FieldType₂.under_surjective 𝔫.fld
  choose g we using fun v => Sh.FieldType₂.exists_weil 𝔫.fld (P v)
  simp only [hP] at we
  have mem (v a) : ofAbsGaloisRat p (g v a) ∈ (Place.ofQ p (P v)).D ∧ ofAbsGaloisRat p (g v a) ∈ F.G := weil_mem fun _ => we v a
  have key (v : S.primes) : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ a, ∀ z : Sh.TruncatedStageRing Λ i.1 →+* C, (∀ x, z (algebraMap Λ _ x) = ζ i x) →
      z (𝔫.stageCharacter₂ y.st i k (ArtinAllFields.Cx.part {𝔫.pl v i.2} a)).1 = (χ i.2 ⟨_, (mem (𝔫.pl v i.2) a).2⟩).1 := Pat.los fun a => by
    obtain ⟨N, o⟩ := Sh.FixedFieldPlaces.exists_order ok e
    let δ := (y.st.at_ (e, 0)).δ k
    have : Finite (S.H ⧸ δ.ker) := δ.ker.quotient_finite_of_isOpen (Subgroup.isOpen_mono (by rintro _ ⟨x, rfl⟩; exact (map_pow δ x _).trans (o 0 k x)) (IsFiniteZpModule.isOpen_range_pow (p := p) S.H N))
    let h (j) := 𝔫.lim S fun m => ArtinAllFields.Cx.part {𝔫.pl v m} (a (j, m))
    have d := diagonal (fun j => (h j : S.H ⧸ δ.ker)) (u := fun j i => ζ i (y.δ k (h j)).1) (v := fun i => (χ i.2 ⟨_, (mem (𝔫.pl v i.2) (a i)).2⟩).1)
      (fun _ _ q i => congrArg (fun x => Ideal.Quotient.lift _ (ζ i) (kill i) (QuotientGroup.kerLift δ x).1) q) fun j => by
      have w m := we (𝔫.pl v m) (a (j, m))
      rw [show h j = _ from 𝔫.lim_weil S _ _ _ w]
      exact loc _ (mem_of_under (𝔫 := 𝔫) fun m => ⟨v, v.2, (hP _).symm⟩) _ (weil_mem w).1 (weil_mem w).2 fun _ => (mem _ _).2
    filter_upwards [d, 𝔫.chrs_eq_delta_lim ok fun i => ArtinAllFields.Cx.part {𝔫.pl v i.2} (a i)] with i d c z hz
    rw [c]; exact (hz _).trans d
  filter_upwards [eventually_all.2 key, Pat.StageUltrafilter₃.snd (big.and (has.and (Th.lev_stages 𝔫 stg)))] with i key ⟨⟨fx, le⟩, ⟨has, sm, one⟩, eq⟩ z hz
  replace key (a) : ∀ v ∈ 𝔫.lev S i.2, z (𝔫.stageCharacter₂ y.st i k (ArtinAllFields.Cx.part {v} a)).1 = (χ i.2 ⟨_, (mem v a).2⟩).1 := by rintro _ ⟨v, m, rfl⟩; exact key ⟨v, m⟩ a z hz
  have fx' : ∀ w ∈ S' i.2, w.IsFixed := fun w m => ((stg.bdd.choose_spec i.2).choose_spec.2 w m).imp fun _ h => h.2.symm
  have has' : (T i.2).Has (χ i.2) := has.mono fun w m => by
    replace m : F.prime w ∈ (S' i.2).primes := by simpa
    simpa using (Th.mem_fixed 𝔫 fx (Th.pl_eq_pl_zero_of_isFixed 𝔫 (fx' _ ((S' _).mem_primes.1 m)))).1 (le (eq.le ⟨_, m, rfl⟩))
  have lev := 𝔫.isLev S i.2
  refine ⟨⟨fun x => ?_, ?_, fun a => ?_⟩, fun a => ?_⟩
  · obtain ⟨x, rfl⟩ : ∃ g, (T i.2).toCl g = x := QuotientGroup.mk_surjective x
    rw [(T _).desc_toCl has']; exact sm x
  · have st : Sh.IsSt p C := ⟨inferInstance, inferInstance, (exists_nil C).imp fun n z => z.le (Ideal.pow_mem_pow (PComplete.mem_maximalIdeal p C) n)⟩
    obtain ⟨N, o⟩ := Sh.FixedFieldPlaces.exists_exponent st
    let ψ := (S' i.2).desc (χ i.2)
    have c := Th.cls_fixed 𝔫 fx' ⟨ψ.ker, Subgroup.isOpen_mono (by
      rintro _ ⟨x, rfl⟩
      obtain ⟨x, rfl⟩ : ∃ g, (S' i.2).toCl g = x := QuotientGroup.mk_surjective x
      exact (map_pow ψ _ _).trans (by rw [(S' _).desc_toCl has]; exact Units.ext (o _ ((Sh.FixedFieldPlaces.nil_iff st _).2 (sm x))))) (IsFiniteZpModule.isOpen_range_pow (p := p) (S' i.2).LevelClassGroup N)⟩
    have this (a) : (T i.2).desc (χ i.2) (𝔫.limCl _ a) = ψ (𝔫.limCl _ a) := by
      obtain ⟨g, h, -⟩ := 𝔫.exists_artin a
      rw [h, h, (T _).desc_toCl has', (S' _).desc_toCl has]
    simp only [this, ← eq]
    exact ⟨c.1.comp (QuotientGroup.kerLift ψ), fun x u => congrArg (QuotientGroup.kerLift ψ) (c.2 x u), fun x u m => congrArg (QuotientGroup.kerLift ψ) (c.3 x u m)⟩
  · rw [← Sh.FixedFieldPlaces.prod_part a lev.finite, ← Finset.prod_fn]
    simp only [map_prod, Units.coe_prod]
    refine Finset.prod_congr rfl fun v m => ?_
    rw [Set.Finite.mem_toFinset] at m
    rw [key a v m, weil_cl (fun _ => we v a) fun j => by rw [hP, Th.lev_fixed 𝔫 fx]; exact le m, (T _).desc_toCl has']; rfl
  · rw [← Sh.FixedFieldPlaces.prod_part a (lev.finite.subset lev.wild)]
    simp only [map_prod, Units.coe_prod]
    refine Finset.prod_eq_one fun v m => ?_
    rw [Set.Finite.mem_toFinset] at m
    rw [key a v (lev.wild m), one _ (((Eq.congr_left (Place.char_ofSeq (p := p) fun _ => P v)).trans Germ.const_inj).2 ((Sh.FieldType₂.under_wild 𝔫.fld (P v)).1 (by rwa [hP]))) ⟨_, _⟩ (mem v a).1]; rfl

end ArtinAllFields.EF.MC.MainConjecturePropagation.ThetaPropagation
