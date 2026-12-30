import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Finiteness.Line.Measure
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Finiteness.Line.Level
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Value.Fibre
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
noncomputable section
open scoped Classical Matrix
namespace ArtinAllFields.EF.MC.TupleFiniteness.FinitenessOnLine
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter
open Gal (frob wildLev)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
open Sh (Oper TruncatedStageRing StageRingProduct)
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {𝔫 : Sh.Num F} {𝔅 : L.Base p} {𝔨 : GlobalChoices₂ 𝔅} (𝔬 : FieldChoices 𝔨 𝔫) {O k : Type} [CommRing O] [Field k]

instance no_tame : IsEmpty (Sh.Tame (wildLev F)) := ⟨fun v => v.2 (Gal.mem_wildLev.1 v.1.2)⟩

theorem numbered {N} (z : Sh.Datum N O (wildLev F)) : z.Numbered ∧ z.disc = 1 := ⟨⟨isEmptyElim, isEmptyElim⟩, Finset.prod_of_isEmpty _⟩

theorem lev_wild (m) : 𝔫.lev (wildLev F) m = ArtinAllFields.Cx.wild p _ := Set.ext fun w =>
  ⟨fun ⟨v, h, e⟩ => e ▸ (𝔫.stagePlace_wild v m).1.2 (Gal.mem_wildLev.1 h), fun h => (Sh.FixedFieldPlaces.exists_wild 𝔫 _ h).imp fun _ h => ⟨h.1, h.2 m⟩⟩

variable (𝔫) in
theorem exists_term {v} (h : v ∉ (wildLev F).primes) (m) : ∃ u : {v : F.Prime // v.place.IsFixed ∧ v ∉ (wildLev F).primes}, 𝔫.pl u 0 = 𝔫.pl v m := by
  obtain ⟨P, e⟩ := Sh.FieldType₂.under_surjective 𝔫.fld (𝔫.pl v m)
  replace e : 𝔫.pl _ 0 = _ := (𝔫.gen_const P 0).trans e
  exact ⟨⟨F.prime (.ofQ p P), LValueAlgebra.fixed_le ⟨P, rfl⟩, by rwa [Gal.mem_wildLev, ← (𝔫.stagePlace_wild _ 0).1, e, (𝔫.stagePlace_wild _ _).1, ← Gal.mem_wildLev]⟩, e⟩

variable [IsScal p O] {z : Sh.Datum (n + 1) O (wildLev F)}

theorem characters_wild_eq_chi (i) : 𝔫.stageCharacter₂ z.st i = chi 𝔫 z.δ i.1 := funext fun k => MonoidHom.ext fun a => by
  have e : 𝔫.toH (wildLev F) a = 𝔫.lim _ fun _ => a := Sh.FixedFieldPlaces.lim_congr 𝔫 _ (.of_forall fun m => by simp [lev_wild, ArtinAllFields.Cx.part_part])
  refine .trans ?_ (congrArg ((z.st.at_ i).δ k) e)
  unfold Sh.Num.stageCharacter₂ Sh.Num.chr
  split_ifs with h
  · rw [← h.choose_spec.at_, lev_wild, h.choose_spec.wild]
  · rfl

variable [Algebra ℤ_[p] O] [Algebra (Witt p) O] (ok : z.st.Ok) {x : StageRingProduct (TruncatedStageRing O) →+* k} (ae : Sh.FactorsThroughGerm x) (inj : ∀ c, x (algebraMap O _ c) = 0 → c = 0)
  {A B : Set (𝔫.Ops (n + 1) (wildLev F) (TruncatedStageRing O) × k)} {d : ℤ} (h : Last A B (fun T => 𝔫.patchedOperatorEnd x ⊥ T z.st) d)
include ok ae inj h

attribute [local irreducible] Sh.patchingFunctor in
theorem Last.exists_sys (hd : |d| ≤ F.d * (n + 1) ^ 2) (ρ : MatRep F.G (Fin (n + 1)) O)
    (hA : ∀ a ∈ A, ∃ v ∉ (wildLev F).primes, ∃ l, ∀ᶠ i in StageUltrafilter₃, a.1 i = 𝔫.hecke _ _ _ v l i)
    (all : ∀ b : HeckeIndex₂ (wildLev F), ∃ a ∈ A, (∀ᶠ i in StageUltrafilter₃, a.1 i = 𝔫.hecke _ _ _ b.1 b.2 i) ∧ a.2 = x (algebraMap O _ ((ρ (frob b.1.1)).charpolyRev.coeff b.2))) :
    ∃ Θ, 𝔬.patchedTheta.IsEig z.δ ρ Θ ∧ ∀ a ∈ B, ∀ c : StageIndex₂ → ThetaCoefficientIndex F, (∀ᶠ i in StageUltrafilter₃, IsCoeffUpToHomotopy 𝔬 (c i) (a.1 i)) → a.2 = x (Sh.red O fun i => (c i).of Θ) := by
  obtain ⟨ϖ, φ, t⟩ := exists_tow O
  obtain ⟨H, Z, hH, hZ⟩ := t.exists_ops n (wildLev F) 𝔬
  have st := ok.ring
  have be := (𝔫.betti_and_perf_ocx ok Sh.PatchedBaseChange.isAE_ultra (.inl rfl) (numbered _).1).1
  rw [(numbered _).2] at be
  delta Sh.Num.patchedOperatorEnd at h
  delta Sh.Num.patchedFlagComplex at be h
  obtain ⟨r, M, μ, M', m, row, lim⟩ := t.model_functionChainComplex_flagged (X := 𝔫.X) (L := 𝔫.lev (wildLev F) 0) ae (χ := chi 𝔫 z.δ) (fun j i a => (t.comp j _).symm) (𝔫.lev (wildLev F)) (𝔫.stageCharacter₂ z.st) ⊥
    (funext fun m => by rw [lev_wild, lev_wild]) (funext characters_wild_eq_chi) rfl (𝔫.isChar ok) be inj h
  clear h be
  have hk {T : 𝔫.Ops (n + 1) (wildLev F) (TruncatedStageRing O)} {v l} (e : ∀ᶠ i in StageUltrafilter₃, T i = 𝔫.hecke _ _ _ v l i) (u : ℕ → Subtype _) (hu : ∀ m, 𝔫.pl (u m).1 0 = 𝔫.pl v m) :
      M' T = lm (x.comp (Sh.red O)) fun i => μ (H (u i.2, l)) :=
    lim T (fun i L => Sh.Oper.hecke _ L (𝔫.pl v i.2) l) (fun i => H (u i.2, l)) (e.mono fun i e => ⟨null_eq e, by rw [hH, hu]⟩)
  obtain ⟨ℓ, v, one, eig, val⟩ := row.descend (x.comp (Sh.red O)) inj (fun b => μ (H b)) (fun b => (ρ (frob b.1.1)).charpolyRev.coeff b.2) (fun a m => by
    obtain ⟨v, n, l, e⟩ := hA a m
    choose u hu using exists_term 𝔫 n
    exact ⟨_, hk e u hu⟩) fun b => (all b).imp fun a h => ⟨h.1, hk h.2.1 (fun _ => b.1) fun m => (Th.pl_eq_pl_zero_of_isFixed 𝔫 b.1.2.1 m).symm, h.2.2⟩
  obtain ⟨Θ, eig, co⟩ := m.exists_sys 𝔬 hd (fun j => by simpa only [characters_wild_eq_chi] using 𝔫.isChar ok (j, 0)) hH hZ one eig
  rw [sup_of_le_left (Gal.wildLev_le _)] at co hZ
  refine ⟨Θ, eig, fun a m c e => (val a m (fun i => μ (Z (c i))) ?_).trans ((RingHom.sub_mem_ker_iff x).1 (ae _ (e.mono fun i e => ?_)))⟩
  · exact lim a.1 (fun i L => 𝔬.patchedTheta.op _ n L (c i)) (fun i => Z (c i)) (e.mono fun i e => ⟨e.sub (isCf_zet_op_of_isNilpotent e.mod e.lev e.le e.nil), hZ _ e.mod _⟩)
  · exact sub_eq_zero.2 (congrArg (algebraMap O (TruncatedStageRing O i.1)) (co _ e.mod).symm)

end ArtinAllFields.EF.MC.TupleFiniteness.FinitenessOnLine
