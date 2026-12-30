import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.ThetaDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Limit
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Limit.Euler
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField.FixedLevelCharacters
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.Th
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter
open Gal (frob)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
open ArtinAllFields.Cx (Af Pl IsClassFn IsLev unif)
open Sh (Oper)
variable {p n : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev}
  (𝔫 : Sh.Num F) {v : F.Prime}

theorem _root_.ArtinAllFields.EF.MC.ThetaCoefficientIndex.exists_terms (h : IsFixedField F.G) (c : ThetaCoefficientIndex F) : ∃ c', c.Terms c' := by
  obtain ⟨S', st⟩ := exists_stages h c.S
  obtain ⟨f, k⟩ : ∃ f : ∀ m, (S' m).LevelClassGroup →ₜ* c.S.LevelClassGroup ⧸ c.U.toSubgroup, ∀ s, ofSeq p s ∈ F.G →
    ∀ᶠ m in NatHyperfilter, f m (cl F.G (S' m).set (ofAbsGaloisRat p (s m))) = cl F.G c.S.set (ofSeq p s) := (DeterminantLimit.fseq h st).exists_quo c.U
  replace k (s : ℕ → GQ) : ∀ᶠ m in NatHyperfilter, f m (cl F.G (S' m).set (ofAbsGaloisRat p (s m))) = cl F.G c.S.set (ofSeq p s) := by
    by_cases i : ofSeq p s ∈ F.G; · exact k s i
    filter_upwards [Ultrafilter.eventually_not.2 (mt (DeterminantLimit.ofSeq_mem h).2 i)] with m j
    rw [cl, cl, dif_neg i, dif_neg j]; exact map_one _
  obtain ⟨a, e⟩ := c.S.recCl_surjective c.g
  rw [ArtinAllFields.Cx.GlobalReciprocity.recCl_eq, ArtinAllFields.Cx.GlobalReciprocity.rc_apply, ← cl_coe] at e
  obtain ⟨t, e⟩ : ∃ t, cl F.G c.S.set (ofSeq p t) = c.g := ⟨_, e⟩
  refine ⟨fun m => ⟨S' m, ⟨(f m).toMonoidHom.ker, (isOpen_discrete {1}).preimage (f m).continuous⟩, cl _ _ (ofAbsGaloisRat p (t m)), c.k⟩, st, fun _ => rfl,
    fun s => (eventually_const (f := (NatHyperfilter : Filter ℕ))).symm.trans (eventually_congr ?_)⟩
  filter_upwards [k s, k t] with m a b
  exact ((MonoidHom.div_mem_ker_iff (f m).toMonoidHom).trans ((a.congr (e ▸ b)).trans QuotientGroup.eq_iff_div_mem)).symm

open ArtinAllFields.Cx.GlobalReciprocity in
theorem exists_artinSymbol : ∃ σ : (Af 𝔫.K)ˣ → GQ, ∀ (S : F.Lev) a, 𝔫.limCl S a = cl F.G S.set (ofSeq p fun m => σ (a m)) := by
  obtain ⟨σ, h⟩ : ∃ σ : ∀ (k : IntermediateField ℚ Qb) [NumberField k], (Af (Sh.FieldType₂ k))ˣ → GQ, ∀ m x, σ (F.field m) x = ArtinAllFields.Cx.GlobalReciprocity.art F m x :=
    ⟨fun k _ x => if h : ∃ r, Rec p k.fixingSubgroup (C.Zeta.pl k) (fun u x => (ArtinSymbolMap.sym u x).1) r then (h.choose x).1 else 1, fun m _ => dif_pos (exists_rec F m)⟩
  have tr (K L : IntermediateField ℚ Qb) [NumberField K] [NumberField L] (e : L = K) (x) : σ L (Sh.FieldType₂.ideleTransport K L x) = σ K x := by subst e; simp
  refine ⟨σ 𝔫.fld, fun S a => ?_⟩
  rw [𝔫.limCl_eq, recCl_eq, rc_apply, ← cl_coe]
  exact congrArg (cl F.G S.set) (ofSeq_congr ((Sh.FixedFieldPlaces.ae 𝔫).mono fun m e => (h m _).symm.trans (tr _ _ e _)))

theorem limCl_unif (h : v ∉ S.primes) : 𝔫.limCl S (fun m => unif (𝔫.pl v m)) = S.toCl (frob v) := by
  simpa only [F.prime_place] using (𝔫.isLimCl S).frob v.place (mt S.mem_primes.2 h) _ (Sh.FixedFieldPlaces.isFrob_frob v)

theorem tendsto_eps (h : v ∉ S.primes) : Tendsto (fun m => ArtinAllFields.Cx.eps p .univ ℤ_[p] (unif (𝔫.pl v m))) NatHyperfilter (nhds (F.ε (frob v))) := by
  obtain ⟨g, e, t⟩ := 𝔫.exists_artin fun m => unif (𝔫.pl v m)
  have := (e S).symm.trans (limCl_unif 𝔫 h)
  rwa [← S.desc_toCl S.has_ε, ← this, S.desc_toCl S.has_ε]

def cls (U : OpenSubgroup S.LevelClassGroup) : ℕ → (Af 𝔫.K)ˣ →* S.LevelClassGroup ⧸ U.toSubgroup := (𝔫.exists_chrCl S (ArtinAllFields.Cx.GlobalReciprocity.smooth_mk U.isOpen')).choose

theorem cls_fn (U : OpenSubgroup S.LevelClassGroup) (m) : IsClassFn (𝔫.lev S m) (cls 𝔫 U m) := (𝔫.exists_chrCl S (ArtinAllFields.Cx.GlobalReciprocity.smooth_mk U.isOpen')).choose_spec.1 m
theorem cls_lim (U : OpenSubgroup S.LevelClassGroup) (a) : ∀ᶠ m in NatHyperfilter, cls 𝔫 U m (a m) = 𝔫.limCl S a := (𝔫.exists_chrCl S (ArtinAllFields.Cx.GlobalReciprocity.smooth_mk U.isOpen')).choose_spec.2 a

include 𝔫 in
theorem fixedField : IsFixedField F.G := by
  change IsFixedField F.K.toSubgroup
  rw [𝔫.eq]; exact fun g e => show toAbsoluteGalois p g ∈ 𝔫.fld.fixingSubgroup from e ▸ one_mem _

include 𝔫 in
theorem exists_ofQ (h : v.place.IsFixed) : ∃ P, v = F.prime (.ofQ p P) :=
  (DeterminantLimit.EulerFactorLimit.exists_ofQ (fixedField 𝔫) h.choose_spec.symm).imp fun _ e => (e.trans (F.prime_place v)).symm

theorem pl_eq_pl_zero_of_isFixed (h : v.place.IsFixed) (m) : 𝔫.pl v m = 𝔫.pl v 0 := by
  obtain ⟨P, rfl⟩ := exists_ofQ 𝔫 h; exact (𝔫.gen_const P m).trans (𝔫.gen_const P 0).symm

theorem smooth_hom {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H] (f : G →* H) (h : ∀ᶠ x in nhds 1, f x = 1) : IsLocallyConstant f :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun x => by rw [← map_mul_left_nhds_one, eventually_map]; simpa using h

section
variable (fx : ∀ w ∈ S, w.IsFixed)
include fx

theorem lev_fixed (m) : 𝔫.lev S m = 𝔫.lev S 0 := Set.image_congr fun _ i => pl_eq_pl_zero_of_isFixed 𝔫 (fx _ (S.mem_primes.1 i)) m

theorem mem_fixed {w} (h : ∀ m, 𝔫.pl v m = w) : w ∈ 𝔫.lev S 0 ↔ v ∈ S.primes := by
  obtain ⟨m, e⟩ := (𝔫.mem_lev S v).exists; rwa [h, lev_fixed 𝔫 fx] at e

theorem pow_near (j : ℕ) : ∀ᶠ x in nhds 1, ∃ h, h ^ p ^ j = 𝔫.lim S fun _ => x :=
  (Sh.FixedFieldPlaces.pows_nhds (𝔫.isLev S 0).finite (p ^ j)).mono fun _ h => (Sh.FixedFieldPlaces.lim_pow 𝔫 S j _).2 (.of_forall fun m => by rwa [lev_fixed 𝔫 fx])

theorem cls_fixed (U : OpenSubgroup S.LevelClassGroup) : IsClassFn (𝔫.lev S 0) fun a => (𝔫.limCl S (fun _ => a) : S.LevelClassGroup ⧸ U.toSubgroup) := by
  have eq (a b) (h : ∀ m, cls 𝔫 U m a = cls 𝔫 U m b) : (𝔫.limCl S (fun _ => a) : S.LevelClassGroup ⧸ U.toSubgroup) = 𝔫.limCl S fun _ => b :=
    let ⟨m, x, y⟩ := ((cls_lim 𝔫 U fun _ => a).and (cls_lim 𝔫 U fun _ => b)).exists; (x.congr y).1 (h m)
  have c (m) : IsClassFn (𝔫.lev S 0) (cls 𝔫 U m) := lev_fixed 𝔫 fx m ▸ cls_fn 𝔫 U m
  refine ⟨smooth_hom ((QuotientGroup.mk' U.toSubgroup).comp ((𝔫.limCl S).comp (Pi.constMonoidHom ℕ _))) ?_, fun x u => eq _ _ fun m => (c m).2 x u,
    fun x u h => eq _ _ fun m => (c m).3 x u h⟩
  obtain ⟨j, h⟩ := IsFiniteZpModule.exists_pow_mem U
  filter_upwards [pow_near 𝔫 fx j, (ArtinAllFields.Cx.GlobalReciprocity.isOpen_sUnits (𝔫.lev S 0)).mem_nhds (one_mem _)] with x ⟨y, e⟩ u
  refine (QuotientGroup.eq_one_iff (𝔫.limCl S fun _ => x)).2 ?_
  rw [(𝔫.isLimCl S).unram _ (.of_forall fun m => by rwa [lev_fixed 𝔫 fx]), ← e, map_pow]; exact h _
end

theorem lev_stages {S'} (st : Stages S S') : ∀ᶠ m in NatHyperfilter, 𝔫.lev (S' m) 0 = 𝔫.lev S m := by
  simp only [Set.ext_iff, (Sh.FieldType₂.under_surjective 𝔫.fld).forall]
  refine Fld.eventually_forall fun P => ?_
  have : ∀ᶠ m in NatHyperfilter, Place.ofQ p (P m) ∈ S' m ↔ Place.ofSeq p P ∈ S := by
    by_cases h : Place.ofSeq p P ∈ S
    exacts [((st.set P).1 h).mono fun _ k => iff_of_true k h, (Ultrafilter.eventually_not.2 (mt (st.set P).2 h)).mono fun _ k => iff_of_false k h]
  filter_upwards [this, st.mod (fixedField 𝔫) st le_rfl, 𝔫.gen_seq P, 𝔫.mem_lev S (F.prime (.ofSeq p P))] with m a b c d
  rw [mem_fixed 𝔫 b.fixed (𝔫.gen_const (P m)), ← c, d, DeterminantLimit.EulerFactorLimit.mem_primes, DeterminantLimit.EulerFactorLimit.mem_primes, a]

theorem cls_terms {c : ThetaCoefficientIndex F} {c'} (h : c.Terms c') : ∀ᶠ m in NatHyperfilter, ∀ a, 𝔫.limCl (c' m).S (fun _ => a) / (c' m).g ∈ (c' m).U ↔ cls 𝔫 c.U m a = c.g := by
  refine Fld.eventually_forall fun a => ?_
  obtain ⟨σ, e⟩ := exists_artinSymbol 𝔫
  have (s : ℕ → GQ) : ∀ᶠ m in NatHyperfilter, (c' m).Mem (ofAbsGaloisRat p (s m)) ↔ c.Mem (ofSeq p s) := by
    by_cases i : c.Mem (ofSeq p s)
    exacts [((h.mem s).1 i).mono fun _ k => iff_of_true k i, (Ultrafilter.eventually_not.2 (mt (h.mem s).2 i)).mono fun _ k => iff_of_false k i]
  filter_upwards [this fun m => σ (a m), cls_lim 𝔫 c.U a] with m x y
  rw [y, e, e, QuotientGroup.eq_iff_div_mem]; exact x

end ArtinAllFields.EF.MC.Th
