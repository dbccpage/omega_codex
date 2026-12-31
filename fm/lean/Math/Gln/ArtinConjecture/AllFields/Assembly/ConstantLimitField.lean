import Gln.ArtinConjecture.AllFields.Assembly.UniformAnnihilator
import Gln.ArtinConjecture.AllFields.Assembly.PrincipalSeries.ToOrdinaryChains
import Gln.ArtinConjecture.AllFields.Assembly.StageAnnihilator.LocalUnits
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Stages.LocalReciprocity
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.GlobalReciprocity.ClassFieldTheory
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
import Gln.ArtinConjecture.AllFields.Assembly.Statement
noncomputable section
open scoped Classical
namespace ArtinAllFields.Top.Const
open ArtinSoluble NumberField Filter
open ArtinAllFields.Cx (Af Pl part)
open ArtinAllFields.Cx.Lc (evU)
open ArtinSoluble.C.Zeta (pl)
open ArtinSoluble.C.Zeta.ArtinReciprocity (pt place_surjective₂)

section
variable {K : Type} [Field K] [NumberField K] (v : Pl K)
theorem localComponent_idele (a) : evU v (idele v a) = a := Units.ext (ev_idele_self v a)

theorem idele_localComponent (x) : idele v (evU v x) = part {v} x := Units.ext <| Z.K.Ad.ev_ext fun w => by
  rw [Cx.Lc.ev_part]
  by_cases h : w = v
  · subst h; rw [ev_idele_self, if_pos (Set.mem_singleton _)]; rfl
  · rw [ev_idele_of_ne h, if_neg (by exact h)]

theorem mem_units {a : (v.adicCompletion K)ˣ} : a ∈ Loc.units _ ↔ Valued.v a.1 = 1 := by
  rw [Loc.IwahoriCompletions.mem_units, eq_iff_le_not_lt, eq_iff_le_not_lt]
  exact Valued.toNormedField.norm_le_one_iff.and Valued.toNormedField.norm_lt_one_iff.not

theorem uniform {A : Type} [CommGroup A] {C : Set (v.adicCompletion K)ˣ} (hC : IsCompact C) {n : ℕ} (hn : 0 < n)
    {f : ℕ → (v.adicCompletion K)ˣ →* A} {g : (v.adicCompletion K)ˣ →* A} (hf : ∀ᶠ m in NatHyperfilter, ∀ a, f m a ^ n = 1)
    (h : ∀ a, ∀ᶠ m in NatHyperfilter, f m a = g a) : ∀ᶠ m in NatHyperfilter, ∀ a ∈ C, f m a = g a := by
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun a => (a⁻¹ * ·) ⁻¹' (powMonoidHom n : (v.adicCompletion K)ˣ →* _).range)
    (fun a => (PolarisedDeformation.GreenbergWilesCohomology.IsPerfectModEll.pow_open v hn).preimage (continuous_const_mul _)) fun a _ => Set.mem_iUnion.2 ⟨a, 1, by simp⟩
  filter_upwards [hf, t.eventually_all.2 fun a _ => h a] with m h1 h2 a ha
  obtain ⟨b, hb, y, e⟩ := Set.mem_iUnion₂.1 (ht ha)
  obtain rfl : b * y ^ n = a := eq_inv_mul_iff_mul_eq.1 e
  obtain ⟨k, k1, k2⟩ := (hf.and (h y)).exists
  rw [map_mul, map_mul, map_pow, map_pow, h1, h2 b hb, ← k2, k1]
end

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} (S : F.Lev) (K L : IntermediateField ℚ Qb) [NumberField K] [NumberField L]

def cast : (Af K)ˣ →* (Af L)ˣ := if h : K = L then by subst h; exact .id _ else 1

@[simp] theorem cast_self : cast K K = .id _ := dif_pos rfl

def ideleSequenceArtinMap : (ℕ → (Af K)ˣ) →* S.H := S.localArtinSymbol.comp <| .mk' (fun x m => cast K (F.field m) (x m)) fun x y =>
  funext fun m => (cast K (F.field m)).map_mul (x m) (y m)

variable {K}

def pick (v : Pl K) : QPlace := Function.surjInv (f := pl K) (by apply place_surjective₂) v

@[simp] theorem pl_pick_eq_self (v : Pl K) : pl K (pick v) = v := Function.surjInv_eq _ v

variable (F) in
def prime (v : Pl K) : F.Prime := F.prime (.ofQ p (pick v))

def recAt (v : Pl K) : (v.adicCompletion K)ˣ →* S.H := (ideleSequenceArtinMap S K).comp ((Pi.constMonoidHom ℕ _).comp (idele v))

theorem not_pow {w : F.Prime} (hw : w ∈ S.primes) (d : w.place.IsDeep F.G) (h : S.H) : h ^ p ≠ S.loc w.place (Gal.tau w) := fun e => by
  obtain ⟨f, hf, -⟩ := (Gal.Deep.marked d).exists_coords
  let f₁ : w.D →ₜ* Multiplicative ℤ_[p] := .comp ⟨(AddMonoidHom.fst ℤ_[p] ℤ_[p]).toMultiplicative, continuous_fst⟩ f
  obtain ⟨g, hg⟩ := Cl.exists_lift (S := .univ) (fun a ne => (not_forall.1 (mt IsFiniteZpModule.eq_one ne)).imp fun U h =>
    ⟨h, IsFiniteZpModule.exists_pow_mem U⟩) f₁ (by simp)
  let τ : w.D := ⟨Gal.tau w, Gal.tau_mem fun h => d.1 ⟨p, h⟩, (Gal.tau w).2⟩
  have e := congr(g (S.proj ⟨w, hw⟩ $e))
  rw [S.loc_place, S.proj_incl ⟨w, hw⟩, show cl w.D .univ (Gal.tau w) = toCl _ _ τ from dif_pos τ.2, hg, map_pow, map_pow] at e
  have : p • (g (S.proj ⟨w, hw⟩ h)).toAdd = 1 := congr(($e).toAdd).trans congr(($(hf τ rfl)).toAdd.1)
  exact PadicInt.irreducible_p.1 (.of_mul_eq_one _ ((nsmul_eq_mul _ _).symm.trans this))

variable (hK : F.K = .ofField p K)
include hK

theorem ev {P : ℕ → ∀ (L : IntermediateField ℚ Qb) [NumberField L], Prop} (h : ∀ m, P m K) : ∀ᶠ m in NatHyperfilter, P m (F.field m) :=
  (F.field_const hK).mono fun m e => by subst e; exact h m

theorem prime_eq (u : ℕ → QPlace) (w : F.Prime) : F.prime (.ofSeq p u) = w ↔ ∀ᶠ m in NatHyperfilter, pl K (u m) = pl K (w.seq m) :=
  (Fld.prime_ofSeq w u).trans (eventually_congr ((F.field_const hK).mono fun m e => by subst e; rfl))

theorem eventually_pl_prime_seq_eq (v : Pl K) : ∀ᶠ m in NatHyperfilter, pl K ((prime F v).seq m) = v :=
  ((prime_eq hK _ (prime F v)).1 rfl).mono fun _ h => h.symm.trans (pl_pick_eq_self v)

theorem prime_ofQ_eq_prime_place (P : QPlace) : F.prime (.ofQ p P) = prime F (pl K P) := (prime_eq hK _ _).2 ((eventually_pl_prime_seq_eq hK _).mono fun _ => Eq.symm)

theorem exists_of_fixed {w : F.Prime} (h : w.place.IsFixed) : ∃ v : Pl K, prime F v = w := by
  obtain ⟨P, -, ⟨g, g1, e⟩, -⟩ := h.exists_qPlace
  refine ⟨pl K P, (prime_ofQ_eq_prime_place hK P).symm.trans ((F.prime_eq_iff.2 ⟨g, ?_, e.symm⟩).symm.trans (F.prime_place w))⟩
  change g ∈ F.K
  rw [hK]
  change toAbsoluteGalois p g ∈ K.fixingSubgroup
  exact g1 ▸ one_mem _

theorem mem_D {P : QPlace} (g : (pt K P).W) : ofAbsGaloisRat p g.1 ∈ (Place.ofQ p P).D ⊓ F.G :=
  StageFunctoriality.mem_loc ((F.field_const hK).mono fun m e => by subst e; exact (StageFunctoriality.exists_sym (F := F) g.2).choose_spec.mem)

theorem recAt_localReciprocity {P : QPlace} (g : (pt K P).W) : recAt S (pl K P) (WeilDeligneTheory.weilReciprocityMap _ g) = S.loc (.ofQ p P) (ofAbsGaloisRat p g.1) := by
  let x := idele (pl K P) (WeilDeligneTheory.weilReciprocityMap _ g)
  refine (StageFunctoriality.localArtinSymbol_congr S ?_).trans ((StageFunctoriality.localArtinSymbol_part_singleton S (w := fun m => F.under m P)
    (((Fld.prime_ofSeq _ fun _ => P).1 rfl).mono fun _ => Eq.symm) fun m => cast K (F.field m) x).trans (StageFunctoriality.recAt_eq S ?_))
  · exact ev hK (P := fun _ L _ => cast K L x = part {pl L P} (cast K L x)) fun _ => by
      rw [cast_self, MonoidHom.id_apply, ← idele_localComponent]; exact congrArg (idele (pl K P)) (localComponent_idele (pl K P) _).symm
  · exact ev hK (P := fun _ L _ => ∃ w : (pt L P).W, w.1 = g.1 ∧ WeilDeligneTheory.weilReciprocityMap _ w = evU (pl L P) (cast K L x)) fun _ =>
      ⟨g, rfl, by rw [cast_self]; exact (localComponent_idele _ _).symm⟩

theorem exists_local (w : F.Prime) (x : F.IdeleSequence) : ∃ y : ∀ m, ((pl K (w.seq m)).adicCompletion K)ˣ,
    ideleSequenceArtinMap S K (fun m => idele _ (y m)) = S.localArtinSymbol (fun m => part {w.st m} (x m)) ∧ ∀ᶠ m in NatHyperfilter, Valued.v (y m).1 = Z.K.Ad.val (w.st m) (x m).1 := by
  have := (ev hK (P := fun m L _ => ∀ x : (Af L)ˣ, ∃ y, cast K L (idele (pl K (w.seq m)) y) = part {pl L (w.seq m)} x ∧
    Valued.v y.1 = Z.K.Ad.val (pl L (w.seq m)) x.1) fun m x => ⟨evU _ x, by rw [cast_self]; exact idele_localComponent _ x, rfl⟩).mono fun m h => h (x m)
  obtain ⟨y, h⟩ := skolem.1 this
  exact ⟨y, StageFunctoriality.localArtinSymbol_congr S (h.mono fun _ => And.left), h.mono fun _ => And.right⟩

theorem exists_aux (J : Finset F.Prime) (hJ : ∀ w ∈ J, w ∈ S.primes ∧ w.place.IsDeep F.G) : ∃ Q : ℕ → Aux K p J, ∀ j : J,
    (∀ᶠ m in NatHyperfilter, (Q m).w j = pl K (j.1.seq m)) ∧ ideleSequenceArtinMap S K (fun m => idele _ ((Q m).ϖ j)) = S.loc j.1.place (Gal.frob j.1) ∧
      ideleSequenceArtinMap S K (fun m => idele _ ((Q m).τ j).1) = S.loc j.1.place (Gal.tau j.1) := by
  have un (w : F.Prime) {g} (h : g ∈ w.place.I ⊓ F.G) : ∃ y : ∀ m, ((pl K (w.seq m)).adicCompletion K)ˣ,
      ideleSequenceArtinMap S K (fun m => idele _ (y m)) = S.loc w.place g ∧ ∀ᶠ m in NatHyperfilter, Valued.v (y m).1 = 1 := by
    obtain ⟨x, u, e⟩ := (S.image_inertia w.place).le ⟨g, h, rfl⟩
    rw [Fld.prime_place] at e
    obtain ⟨y, a, b⟩ := exists_local S hK w x
    exact ⟨y, a.trans e, b.mono fun m h => h.trans (u m _ id)⟩
  have fr (w : F.Prime) : ∃ y : ∀ m, ((pl K (w.seq m)).adicCompletion K)ˣ,
      ideleSequenceArtinMap S K (fun m => idele _ (y m)) = S.loc w.place (Gal.frob w) ∧ ∀ᶠ m in NatHyperfilter, Loc.IsUniformizer (y m) := by
    obtain ⟨φ, hφ, e⟩ := S.exists_frobenius_localArtinSymbol_uniformiser w.place
    have m : φ⁻¹ * Gal.frob w ∈ w.place.I ⊓ F.G := hφ.isFrob_iff.1 (Gal.isFrob_frob w)
    obtain ⟨y, a, b⟩ := exists_local S hK w fun m => Cx.unif (w.st m)
    obtain ⟨z, c, d⟩ := un w m
    refine ⟨fun m => y m * z m, ?_, (b.and d).mono fun m h => Loc.isUniformizer_of_valued _ ?_⟩
    · simp only [Cx.unif, Cx.part_part, Set.inter_self, Fld.prime_place] at a e
      rw [← mul_inv_cancel_left φ (Gal.frob w), S.loc_mul ⟨hφ.mem_D, hφ.1⟩ ⟨w.place.I_le_D m.1, m.2⟩, e, ← a, ← c, ← MonoidHom.map_mul]
      exact congrArg _ (funext fun m => MonoidHom.map_mul _ _ _)
    · rw [Units.val_mul, map_mul, h.1, h.2, mul_one, Cx.Lc.valuation_unif, if_pos rfl]
  choose ϖ ϖ1 ϖ2 using fr
  choose τ τ1 τ2 using fun j : J => un j (Gal.isTau_tau fun h => (hJ j j.2).2.1 ⟨p, h⟩).1.1
  have τ3 (j : J) : ∀ᶠ m in NatHyperfilter, ¬ ∃ u, u ^ p = τ j m := NatHyperfilter.eventually_not.2 fun h => by
    obtain ⟨u, h⟩ := skolem.1 h
    refine not_pow S (hJ j j.2).1 (hJ j j.2).2 (ideleSequenceArtinMap S K fun m => idele _ (u m)) ?_
    rw [← τ1, ← MonoidHom.map_pow]
    exact StageFunctoriality.localArtinSymbol_congr S (h.mono fun m e => congrArg (cast K _) (((idele _).map_pow _ _).symm.trans (congrArg _ e)))
  have inj : ∀ᶠ m in NatHyperfilter, Function.Injective fun j : J => pl K (j.1.seq m) := by
    filter_upwards [F.field_const hK, S.bijOn_st] with m e b i j h
    subst e; exact Subtype.ext (b.injOn (hJ i i.2).1 (hJ j j.2).1 h)
  have : ∀ᶠ m in NatHyperfilter, ∃ Q : Aux K p J, ∀ j : J, Q.w j = pl K (j.1.seq m) ∧ idele _ (Q.ϖ j) = idele _ (ϖ j m) ∧
      idele _ (Q.τ j).1 = idele _ (τ j m) := by
    filter_upwards [inj, eventually_all.2 fun j : J => ϖ2 j, eventually_all.2 τ2, eventually_all.2 τ3] with m i a b c
    exact ⟨⟨⟨_, i⟩, fun j => ϖ j m, fun j => ⟨τ j m, (mem_units _).2 (b j)⟩, a, fun j u e => c j ⟨u, congrArg Subtype.val e⟩⟩,
      fun _ => ⟨rfl, rfl, rfl⟩⟩
  obtain ⟨Q, h⟩ := this.choice
  exact ⟨Q, fun j => ⟨h.mono fun _ h => (h j).1,
    Eq.trans (StageFunctoriality.localArtinSymbol_congr S (h.mono fun _ h => by exact congrArg (cast K _) (h j).2.1)) (ϖ1 j),
    Eq.trans (StageFunctoriality.localArtinSymbol_congr S (h.mono fun _ h => by exact congrArg (cast K _) (h j).2.2)) (τ1 j)⟩⟩

theorem exists_inertia (P : QPlace) {a : ((pl K P).adicCompletion K)ˣ} (ha : a ∈ Loc.units _) :
    ∃ g : (pt K P).W, g.1 ∈ P.I ∧ WeilDeligneTheory.weilReciprocityMap _ g = a ∧ Cx.eps p .univ ℤ_[p] (idele _ a) = eps p (ofAbsGaloisRat p g.1) := by
  have : IsTotallyComplex K := by
    obtain ⟨m, rfl⟩ := (F.field_const hK).exists
    obtain ⟨ζ, h⟩ := (F.side m).mu
    exact nrRealPlaces_eq_zero_iff.1 (InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt
      ((Fact.out : p.Prime).two_le.lt_of_ne' F.odd) h)
  have e : WeilDeligneTheory.weilReciprocityMap _ (Cx.GlobalReciprocity.ArtinSymbolMap.sym P (idele _ a)) = a := (Function.invFun_eq (WeilDeligneTheory.F.rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity _ _)).trans (localComponent_idele _ a)
  refine ⟨_, ?_, e, ?_⟩
  · obtain ⟨m, rfl⟩ := (F.field_const hK).exists
    exact ((StageFunctoriality.sym_symbol (F := F) P (idele _ a)).inertia.2 ((congrArg Valued.v (ev_idele_self _ a)).trans ((mem_units _).1 ha))).1
  · have c : Continuous ((Cheb.padicCyclotomicCharacter₂ p).toMonoidHom.comp K.fixingSubgroup.subtype) := (Cheb.padicCyclotomicCharacter₂ p).continuous.comp continuous_subtype_val
    have := Cx.GlobalReciprocity.ArtinSymbolMap.heckeCharacter_part_singleton c P (idele _ a)
    rw [← idele_localComponent, localComponent_idele, Cx.GlobalReciprocity.ArtinSymbolMap.heckeCharacter_apply c] at this
    exact (Cx.GlobalReciprocity.ArtinSymbolMap.eps_eq_epsQ_artin _).trans (this.trans (congrArg (Cheb.padicCyclotomicCharacter₂ p) (toAbsGaloisRat_ofAbsGaloisRat _).symm))

theorem exists_frob (P : QPlace) : ∃ g : GQ, (Place.ofQ p P).IsFrob F.G (ofAbsGaloisRat p g) ∧ DworkFamily.St.IsFrob K P.ideal g⁻¹ := by
  obtain ⟨g, hg⟩ : ∃ g, WeilDeligneTheory.IsDeg K P.ideal g (-1) := ⟨_, (WeilDeligneTheory.weil.phi (pt K P)).2.1 ▸ WeilDeligneTheory.isDeg_deg (WeilDeligneTheory.weil.phi (pt K P)).1⟩
  refine ⟨g, StageFunctoriality.isFrob_seq ((F.field_const hK).mono fun m e => by subst e; exact C.Zeta.ArtinReciprocity.isFrob hg), ?_⟩
  have : WeilDeligneTheory.IsDeg K P.ideal g⁻¹ 1 := hg.inv
  exact WeilDeligneTheory.frob_iff.2 this
end ArtinAllFields.Top.Const
