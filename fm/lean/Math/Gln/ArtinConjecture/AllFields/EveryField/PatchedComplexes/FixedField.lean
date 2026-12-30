import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField.LiftFromStages
import Gln.ArtinConjecture.AllFields.BaseChange.Units.FullLevel
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Measures.Support
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh
open CategoryTheory MonoidalCategory _root_.ArtinAllFields.Cx
open ArtinSoluble (NatHyperfilter)
variable {p N M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Num F) {S : F.Lev} {A : Type} [CommRing A]
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]

theorem exists_num (K : IntermediateField ℚ ArtinSoluble.Qb) [NumberField K] (h : F.K = .ofField p K) : ∃ D : Num F, D.fld = K := FixedFieldPlaces.exists_num K h

def Num.of (K : IntermediateField ℚ ArtinSoluble.Qb) [NumberField K] (h : F.K = .ofField p K) : Num F :=
  have e : ∃ (z : _ × _ × _), ∃ a b c d e f g k, ∃ D : Num F, D = ⟨K, h, z.1, a, z.2.1, b, c, d, z.2.2, e, f, g, k⟩ := by
    obtain ⟨D, rfl⟩ := exists_num K h
    exact ⟨(D.X, D.gen, D.lim), D.mem_P, D.gen_seq, D.gen_const, D.valid, D.lim_one, D.lim_weil, D.lim_ϖ, D.lim_τ, D, rfl⟩
  have s := e.choose_spec
  ⟨K, h, e.choose.1, s.1, e.choose.2.1, s.2.1, s.2.2.1, s.2.2.2.1, e.choose.2.2, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.1⟩

theorem Datum.Small.ok [IsLocalRing A] [IsNoetherianRing A] {y : Datum N A S} (h : y.Small) (dp : S.IsDeep) (hp : ¬ IsUnit (p : A)) : y.st.Ok := FixedFieldPlaces.ok_of_small_of_isDeep h dp hp

theorem Datum.Small.lift [IsLocalRing A] [IsNoetherianRing A] {x : StageRingProduct R →+* A} (l : Pat.IsLim StageUltrafilter₃ x) (st : ∀ j, IsSt p (R j)) (dp : S.IsDeep) {y : Datum N A S}
    (h : y.Small) (tors : ∀ i a, IsOfFinOrder a → y.δ i a = 1) :
    ∃ z : Datum N (StageRingProduct R) S, z.Ok ∧ z.map x = y ∧ (∀ i a, IsOfFinOrder a → z.δ i a = 1) ∧ (y.Numbered → z.Numbered) := FixedFieldPlaces.lift l st dp h tors

namespace Num
variable (S) in
structure IsLimCl (r : (ℕ → (Af D.K)ˣ) →* S.LevelClassGroup) : Prop where
  princ : ∀ u : ℕ → D.Kˣ, r (fun m => princ (u m)) = 1
  unram : ∀ a, (∀ᶠ m in NatHyperfilter, IsSUnit (D.lev S m) (a m)) → r a = S.art (D.lim S a)
  frob : ∀ w ∉ S, ∀ φ : F.G, w.IsFrob F.G φ → r (fun m => unif (D.pl (F.prime w) m)) = S.toCl φ

variable (S) in
def limCl : (ℕ → (Af D.K)ˣ) →* S.LevelClassGroup := Classical.epsilon (D.IsLimCl S)

variable (S N) in
def fam (m : ℕ) (I : Pos D.K) : S.Fam N := fun v => {i | i.1 ∈ I (D.pl v m)}

def supp (𝒮 : Set (S.Fam N)) (m : ℕ) : Set (Pos D.K) :=
  {I | ∃ J ∈ 𝒮, ∃ I₀ : Pos D.K, (∀ v : S.primes, I₀ (D.pl v m) = (J v).map Fin.valEmbedding) ∧ D.X.Spec (D.lev S m) I₀ I}

theorem deg_eq : deg D.K = F.d := FixedFieldPlaces.back D (fun L _ _ => deg L = F.d) F.deg_st
theorem roots (j) : (∃ ζ : D.K, IsPrimitiveRoot ζ (p ^ j)) ↔ p ^ j ∣ F.q := FixedFieldPlaces.back D (fun L _ _ => ∀ j, (∃ ζ : L, IsPrimitiveRoot ζ (p ^ j)) ↔ p ^ j ∣ F.q) F.roots_st j
theorem stagePlace_wild (v m) : (D.pl v m ∈ wild p _ ↔ Gal.Wild v) ∧ (D.pl v m ∈ D.X.P ↔ v.place ∈ E.P) ∧ (Gal.Wild v → D.pl v m = D.pl v 0) := FixedFieldPlaces.stagePlace_mem_wild_iff D v m
theorem existsUnique_prime (u : ℕ → Pl D.K) : ∃! v, ∀ᶠ m in NatHyperfilter, D.pl v m = u m := FixedFieldPlaces.existsUnique_prime D u

variable (S)
theorem isLev (m) : IsLev p (D.lev S m) := FixedFieldPlaces.isLev D S m
theorem lev_mono {T} (h : S ≤ T) (m) : D.lev S m ⊆ D.lev T m := Set.image_mono fun _ k => T.mem_primes.2 (h (S.mem_primes.1 k))
theorem lev_diff (m) : D.lev S m \ wild p _ = Set.range fun v : Tame S => D.pl v m := FixedFieldPlaces.lev_diff D S m
theorem injOn : ∀ᶠ m in NatHyperfilter, Set.InjOn (D.pl · m) S.primes := FixedFieldPlaces.injOn D S
theorem mem_lev (v) : ∀ᶠ m in NatHyperfilter, D.pl v m ∈ D.lev S m ↔ v ∈ S.primes := by
  filter_upwards [FixedFieldPlaces.eventually_stagePlace_mem_iff D v, FixedFieldPlaces.placeToStage_lev D S, S.mem_st v] with m a b c; rw [← a, b, c]
theorem lim_surjective : Function.Surjective (D.lim S) := S.localArtinSymbol_surjective.forall.2 fun x => ⟨_, FixedFieldPlaces.lim_down D S x⟩
theorem continuous_wildPartLimit : Continuous (D.toH S) := FixedFieldPlaces.wildPartLimit_continuous D S
theorem lim_part (V : ℕ → Set (Pl D.K)) (a) : D.lim S (fun m => part (V m) (a m)) = S.part {v | ∀ᶠ m in NatHyperfilter, D.pl v m ∈ V m} (D.lim S a) := FixedFieldPlaces.lim_part D S V a
theorem map_lim_eq_lim_part (T : F.Lev) (a) : S.mapH T le_rfl (D.lim S a) = D.lim T fun m => part (D.lev S m) (a m) := by
  rw [FixedFieldPlaces.lim_eq, S.map_localArtinSymbol_eq_part, FixedFieldPlaces.lim_eq_of D T ((FixedFieldPlaces.up_lev D S).mono fun m h => h (a m))]
theorem isLimCl : D.IsLimCl S (D.limCl S) := Classical.epsilon_spec (p := D.IsLimCl S) ⟨FixedFieldPlaces.rc D S, FixedFieldPlaces.rc_princ D S, FixedFieldPlaces.rc_unram D S, FixedFieldPlaces.rc_frob D S⟩

theorem limCl_eq (a) : D.limCl S a = S.recCl fun m => FixedFieldPlaces.up F D.fld m (a m) := FixedFieldPlaces.eq_rc D S (D.isLimCl S).1 (D.isLimCl S).2 (D.isLimCl S).3 a

theorem exists_artin (a : ℕ → (Af D.K)ˣ) :
    ∃ g : F.G, (∀ S : F.Lev, D.limCl S a = S.toCl g) ∧ Filter.Tendsto (fun m => eps p .univ ℤ_[p] (a m)) NatHyperfilter (nhds (F.ε g)) := 
  (Fld.exists_artin fun m => FixedFieldPlaces.up F D.fld m (a m)).imp fun _ h => ⟨fun S => (D.limCl_eq S a).trans (h.1 S), h.2.congr' ((FixedFieldPlaces.ae_same D).mono fun m s => s.map_eps (a m))⟩

theorem exists_chrCl {G : Type} [CommGroup G] {f : S.LevelClassGroup →* G} (h : IsLocallyConstant f) :
    ∃ χ : ℕ → (Af D.K)ˣ →* G, (∀ m, IsClassFn (D.lev S m) (χ m)) ∧ ∀ a, ∀ᶠ m in NatHyperfilter, χ m (a m) = f (D.limCl S a) := by
  simp only [limCl_eq]; exact FixedFieldPlaces.exists_chrCl D S h

variable {S}

def IsUnitAt (V : Set (Pl D.K)) (a : S.H) : Prop :=
  ∀ v : S.primes, D.pl v 0 ∈ V → S.part {v} a ∈ S.loc v.1.place '' (v.1.place.I ⊓ F.G : Subgroup _)

theorem exists_units (full : S.Full) {V} (le : V ⊆ wild p D.K) {a} (h : a ∈ S.U) (un : D.IsUnitAt V a) :
    ∃ u : ℕ → D.Kˣ, (∀ m, IsSUnit (D.lev S m \ V) (princ (u m))) ∧ D.lim S (fun m => princ (u m)) = a := FixedFieldPlaces.exists_units D S (BaseChange₃.UnitsAndCharacters.surj_of_full full) le h un

variable {y : Datum N (StageRingProduct R) S} (h : y.Ok)
include h

theorem isChar (i : StageIndex₂) : IsChar p (D.lev S i.2) (D.stageCharacter₂ y i) := ⟨D.isLev S _, (h.ring _).nil, fun k => (FixedFieldPlaces.exists_chrs_pow_prime_pow_eq_one D h i k).elim fun _ => FixedFieldPlaces.smooth_part (D.isLev S _).finite⟩
theorem isNilpotent_chrs_sub_one (i k a) : IsNilpotent ((D.stageCharacter₂ y i k a : R i.1) - 1) := (FixedFieldPlaces.exists_chrs_pow_prime_pow_eq_one D h i k).elim fun n o => FixedFieldPlaces.nil_of_pow (h.ring _) (k := n) (congrArg Units.val (o a))
theorem stageCharacter_part_wild (i k a) : D.stageCharacter₂ y i k (part (wild p D.K) a) = (y.at_ i).δ k (D.toH S a) := by
  unfold stageCharacter₂ chr; split_ifs with e
  · exact e.choose_spec.wild a
  · rw [MonoidHom.comp_apply, FixedFieldPlaces.wildPartLimit_part]
theorem isChr : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ k, D.IsChr ((y.at_ i).δ k) i.2 (D.stageCharacter₂ y i k) := (FixedFieldPlaces.eventually_isChr_and_chrs_eq_delta_lim D h 1).mono fun _ s k => (s k).1

theorem chrs_eq_delta_lim (a : StageIndex₂ → (Af D.K)ˣ) : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ k, D.stageCharacter₂ y i k (a i) = (y.at_ i).δ k (D.lim S fun m => a (i.1, m)) := 
  (FixedFieldPlaces.eventually_isChr_and_chrs_eq_delta_lim D h a).mono fun _ s k => (s k).2

theorem isChart : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, IsChart p (fun v : Tame S => D.gen v i.2) (y.at_ i).poly (nilradical _) := FixedFieldPlaces.isChart D h

end ArtinAllFields.EF.Sh.Num
