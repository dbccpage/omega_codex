import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.NegligibleStrata
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Patching
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Stages.Basic
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Words.Supports
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Patching.Transfer
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Stages.Supports
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh
open CategoryTheory MonoidalCategory _root_.ArtinAllFields.Cx
variable {p N n n' : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Num F) {S : F.Lev} {A : Type} [CommRing A]
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  {x : StageRingProduct R →+* A} {y : Datum N (StageRingProduct R) S} {𝒜 𝒜' : ℕ → Set (Pos D.K)} {u u' : A}

theorem OperatorProjectors.isog_dvd {Y Z : ArtinAllFields.OperatorCalculus.Cx A} {f : Y ⟶ Z} (h : Isog u f) (d : u ∣ u') : Isog u' f := by
  obtain ⟨k, ⟨a⟩, ⟨b⟩⟩ := h
  obtain ⟨c, rfl⟩ := d
  refine ⟨c • k, ?_, ?_⟩ <;> simp only [mul_comm u, mul_smul, Linear.comp_smul, Linear.smul_comp]
  exacts [⟨a.smul c⟩, ⟨b.smul c⟩]

theorem OperatorProjectors.isog_patF_map_of_eventually [IsLocalRing A] [IsNoetherianRing A] (l : Pat.IsLim StageUltrafilter₃ x) {Y Z : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)} (f : Y ⟶ Z) (r : StageRingProduct R)
    (h : ∀ᶠ i in StageUltrafilter₃, Isog (r i) (f i)) : Isog (x r) ((patchingFunctor x).map f) := by
  have (i : StageIndex₂) : Nonempty (Z i ⟶ Y i) := ⟨0⟩
  obtain ⟨g, h⟩ := Filter.skolem.1 h
  have a := l.htpy (h.mono fun _ => And.left)
  have b := l.htpy (h.mono fun _ => And.right)
  rw [Pat.patchedMap_smul, Pat.patchedMap_id, Pat.patchedMap_comp₂] at a b
  exact ⟨Pat.patchedMap x g, a, b⟩

variable (N) in
theorem OperatorProjectors.isog_stage [NeZero N] {K : Type} [Field K] [NumberField K] (X : Side p K) (s : ℕ) : ∃ e : ℕ, ∀ {R : Type} [CommRing R] [Algebra ℤ_[p] R] {S}
    {δ : Fin N → (Af K)ˣ →* Rˣ} {A A₀} {r : R}, IsChar p S δ → S.ncard ≤ s → X.IsSupp S A → X.IsSupp S A₀ → A₀ ⊆ A → (∀ I ∈ A \ A₀, IsFamily N I → r ∈ contributionIdeal S δ I) →
    ∀ f : functionChainComplex X S (X.principalSeriesAt R S δ) A ⟶ functionChainComplex X S (X.principalSeriesAt R S δ) A₀, f = Ch.IsDifferentialGraded.toHom _ _ (Ch.Sys.map _ _ id id) → Isog (r ^ e) f := by
  refine (ArtinAllFields.Cx.strata N s (deg K)).imp ?_
  rintro e H R _ _ S δ A A₀ r h card hA h₀ le mem _ rfl
  obtain ⟨hf, hg, inj, ex, su⟩ := X.exact_rel (S := S) (U := cong p K N) (π := X.principalSeriesAt R S δ) le
  have : Module.Projective R (X.ord S δ A₀ R).Ch := X.valid_sys.projective fun s _ => have := (X.free_stalk h h₀ h₀ s).1; .of_free
  obtain ⟨s, b, c⟩ := CyclicPatchedModules.PolarWords.exists_inv (c := r ^ e) (Pat.isSplit_toHom X.valid_rel.isDifferentialGraded₂ (Pat.isDG_ordinaryChains X S δ A) (Pat.isDG_ordinaryChains X S δ A₀) hf hg inj ex su)
    (Pat.htpy_scalar _ (H p K R R X S δ h card le_rfl _ _ h₀ hA r mem)).some
  exact ⟨s, c, ⟨.ofEq b⟩⟩

variable (x y u) in
def Datum.IsNegligibleFamily (J : S.Fam N) : Prop := ∃ a ∈ S.U, x (∏ i, (y.δ i (S.torusElementOfFamily J a i) : StageRingProduct R)) - 1 ∣ u

namespace Num

theorem fam_spec {I : Pos D.K} (h : IsFamily N I) (m) (v : S.primes) : I (D.pl v m) = (D.fam N S m I v).map Fin.valEmbedding := by
  obtain ⟨_, -, -, h⟩ := h
  ext i; simp only [fam, Finset.mem_map, Finset.mem_filter_univ]
  exact ⟨fun k => ⟨⟨i, Finset.mem_range.1 ((h _).1 k)⟩, k, rfl⟩, by rintro ⟨_, k, rfl⟩; exact k⟩

theorem isFamily_fam {I : Pos D.K} (h : IsFamily N I) (m) : S.IsFamily (D.fam N S m I) :=
  h.imp fun _ k => ⟨k.1, k.2.1, fun v => by rw [← (k.2.2 (D.pl v m)).2, D.fam_spec h, Finset.card_map]⟩

theorem mem_supp_iff {I : Pos D.K} (h : IsFamily N I) (m) {𝒮 : Set (S.Fam N)} (su : S.IsSupport 𝒮) : I ∈ D.supp 𝒮 m ↔ D.fam N S m I ∈ 𝒮 := by
  refine ⟨fun ⟨J, k, I₀, e, sp⟩ => su _ J (fun v => ?_) k, fun k => ⟨_, k, I, D.fam_spec h m, fun _ _ => ⟨rfl, fun _ => le_rfl⟩⟩⟩
  have := sp (D.pl v m) ⟨v, v.2, rfl⟩
  rw [e, D.fam_spec h, Finset.card_map, Finset.card_map] at this
  rw [← (D.stagePlace_wild v m).2.1]
  exact ⟨this.1.symm, (Pat.cnt_le_iff _ this.1.symm).1 this.2⟩

variable (ok : y.Ok) (full : S.Full)
include ok full

theorem mem_contributionIdeal (J : S.Fam N) {a} (ha : a ∈ S.U) : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ I, D.fam N S i.2 I = J →
    (∏ k, (y.δ k (S.torusElementOfFamily J a k) : StageRingProduct R) - 1) i ∈ contributionIdeal (D.lev S i.2) (D.stageCharacter₂ y i) I := by
  obtain ⟨w, un, rfl⟩ := D.exists_units full (Set.empty_subset _) ha nofun
  let V (k : Fin N) (m : ℕ) : Set (Pl D.K) := {q | ∃ v : S.primes, k ∈ J v ∧ D.pl v m = q}
  filter_upwards [Filter.eventually_all.2 fun k => D.chrs_eq_delta_lim ok fun i => part (V k i.2) (princ (w i.2))] with i h I e
  refine Ideal.subset_span ⟨w i.2, by simpa using un i.2, ?_⟩
  rw [Pi.sub_apply, Finset.prod_apply, Pi.one_apply, sub_left_inj]
  refine Finset.prod_congr rfl fun k _ => ?_
  have a : {v ∈ D.lev S i.2 | k.1 ∈ I v} = V k i.2 := by
    subst e; ext q; simp [V, fam, lev]; grind
  have b : {v : S.primes | ∀ᶠ m in ArtinSoluble.NatHyperfilter, D.pl v m ∈ V k m} = {v | k ∈ J v} := by
    refine Set.ext fun v => ⟨fun h => ?_, fun h => .of_forall fun _ => ⟨v, h, rfl⟩⟩
    obtain ⟨m, inj, v', k, e⟩ := ((D.injOn S).and h).exists
    exact Subtype.ext (inj v'.2 v.2 e) ▸ k
  rw [a, h k k]
  have := D.lim_part S (V k) fun m => princ (w m)
  rw [b] at this
  exact congr(((y.at_ i).δ k $this).1).symm

theorem exists_isog_pow_ores_of_idle [NeZero N] [IsLocalRing A] [IsNoetherianRing A] (l : Pat.IsLim StageUltrafilter₃ x) (le : 𝒜' ≤ 𝒜) (su : ∀ m, D.X.IsSupp (D.lev S m) (𝒜 m) ∧ D.X.IsSupp (D.lev S m) (𝒜' m))
    (ng : ∀ m, ∀ I ∈ 𝒜 m \ 𝒜' m, IsFamily N I → y.IsNegligibleFamily x u (D.fam N S m I)) : ∃ k : ℕ, Isog (u ^ k) (D.ordinaryRestriction x y 𝒜 𝒜') := by
  obtain ⟨e, H⟩ := OperatorProjectors.isog_stage N D.X S.primes.card
  choose a ha dv using fun J : {J // y.IsNegligibleFamily x u J} => J.2
  let r (J) : StageRingProduct R := ∏ k, (y.δ k (S.torusElementOfFamily (Subtype.val J) (a J) k) : StageRingProduct R) - 1
  have : Isog (x ((∏ J, r J) ^ e)) (D.ordinaryRestriction x y 𝒜 𝒜') := by
    refine OperatorProjectors.isog_patF_map_of_eventually l _ _ ?_
    filter_upwards [Filter.eventually_all.2 fun J : {J // y.IsNegligibleFamily x u J} => D.mem_contributionIdeal ok full J.1 (ha J)] with i mem
    refine H (r := (∏ J, r J) i) (D.isChar ok i) ((Set.ncard_image_le S.primes.finite_toSet).trans (by simp)) (su _).1 (su _).2 (le _) (fun I m fa => ?_) _ rfl
    rw [Finset.prod_apply]
    exact Ideal.prod_mem _ (Finset.mem_univ ⟨_, ng _ I m fa⟩) (mem _ I rfl)
  refine ⟨Fintype.card {J // y.IsNegligibleFamily x u J} * e, OperatorProjectors.isog_dvd this ?_⟩
  rw [map_pow, pow_mul, map_prod, ← Finset.card_univ, ← Finset.prod_const]
  exact pow_dvd_pow_of_dvd (Finset.prod_dvd_prod_of_dvd _ _ fun J _ => by rw [map_sub, map_one]; exact dv J) _

end ArtinAllFields.EF.Sh.Num
