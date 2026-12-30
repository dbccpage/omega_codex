import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.SimpleZeros.RootNumberings
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.SimpleZeros.SelmerDeterminantMoments
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Boundary
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Sums
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Block.Existence
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.OpenConditions
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Function Filter
open RingHom (ker)
variable {p : ℕ} [Fact p.Prime] {W B : Type} [CommRing W] [IsScal p W] [CommRing B] {D : Setting p} {A : D.Cls} {n b : ℕ} {S : D.K.Lev} {C : Cut n} {𝔫 : Sh.Num D.K}
  {𝔶 𝔵 : Ideal (𝒰 W D.K n)}

theorem mem_V (V : An.Block D 𝔫) {v} (h : 𝔫.pl v 0 ∈ V.set) : v.place ∈ D.V := by
  have w := (𝔫.stagePlace_wild v 0).1.1 (V.set_le h)
  obtain ⟨u, e⟩ := h
  obtain ⟨m, inj⟩ := (Sh.FixedFieldPlaces.injOn 𝔫 (wildLev D.K)).exists
  exact inj ((V.idx u).1.2.mem _) (w.mem _) (((V.pl_eq u m).trans e).trans ((𝔫.stagePlace_wild v m).2.2 w).symm) ▸ (V.idx u).2

def onH (ψ : Fin (n + 1) → S.LevelClassGroup →* Bˣ) (i : Fin (n + 1)) : S.H →* Bˣ := (ψ i).comp S.art.toMonoidHom

theorem onH_loc (ψ : Fin (n + 1) → S.LevelClassGroup →* Bˣ) {v a} (m : v ∈ S.primes) (h : a ∈ Dec v) (i) : onH ψ i (S.loc v.place a) = ψ i (S.toCl a) :=
  congrArg (ψ i) (S.artin_loc (S.mem_primes.1 m) a h)

structure Spot (V : An.Block D 𝔫) (b : ℕ) (i : Fin (n + 1)) (s : 𝒰 W D.K n →+* B) (ψ : Fin (n + 1) → S.LevelClassGroup →* Bˣ) : Prop where
  val : ∀ i a, s (((uS W D.K n).x a).y i i) = ψ i (S.toCl a)
  small : ∀ i a, ¬ IsUnit ((ψ i a).1 - 1)
  nums : Nums (ld S ((uT W D.K n).map (s.comp (data W D.K n).toRingHom))) (onH ψ)
  sep : ∀ v : Sh.Tame S, Injective (onH ψ · v.φ)
  reg : ∃ a, D.K.ε a = 1 ∧ Injective (ψ · (S.toCl a))
  ne : ∀ v ∈ S.primes, ∀ k ≠ i, ∃ a : Dec v, ψ k (S.toCl a) ≠ ψ i (S.toCl a)
  all : ∀ I, S.IsFamily I → (∀ a ∈ S.U, fam (onH ψ) I a = 1) → ∀ u v, i ∈ I u → i ∈ I v
  blk : ¬ (b ≤ i ∧ i < b + D.N) → ∀ h I, S.IsFamily I → (∀ a ∈ S.U, 𝔫.IsUnitAt V.set a →
    fam (onH ψ) (fun v => (I v).filter fun k => ¬ (⟨V.set, fun _ => b, h⟩ : Sh.Blk (n + 1) D.N _).Has (𝔫.pl v 0) k.1) a = 1) → ∀ u v, i ∈ I u → i ∈ I v

theorem exists_spot (V : An.Block D 𝔫) (y : IsBase A 𝔶) (b i) : ∀ᶠ S in high A, ∀ 𝔰, Btw ((zeroSetCondition D b .univ).diag.all W n S) 𝔰 𝔶 →
    (∀ v I J, SameOn 𝔰 v {g | g.1 ∈ v.1.place.I ∧ D.K.ε g = 1} I J → (i ∈ I ↔ i ∈ J)) ∨ Clear b 𝔶 S 𝔰 →
    ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : IsCNL B) (_ : CharP B p) (s : 𝒰 W D.K n →+* B) (ψ : _), IsLocalHom s ∧ ker s = 𝔰 ∧ Spot (S := S) V b i s ψ := by
  filter_upwards [same_of_contributes y, far_isLevel.filter_mono high_le] with S same ⟨lv, _⟩ 𝔰 h alt
  obtain ⟨B, _, _, _, s, ψ, lo, rfl, val, nb⟩ : ∃ (B : Type) (_ : CommRing B) (_ : IsCNL B) (_ : IsDomain B) (s : 𝒰 W D.K n →+* B) (ψ : Fin (n + 1) → S.LevelClassGroup →* Bˣ), IsLocalHom s ∧
      ker s = 𝔰 ∧ (∀ i a, (ψ i (S.toCl a)).1 = s (((uS W D.K n).x a).y i i)) ∧ Numbers S ((uT W D.K n).map (s.comp (data W D.K n).toRingHom)) (onH ψ) := by
    have q := h.prime
    obtain ⟨c, -, χ, val, nb, -⟩ := EndLemmas.exists_diag q.ne_top h.ge fun _ => trivial
    exact ⟨_, _, c, inferInstance, Ideal.Quotient.mk 𝔰, χ, .of_surjective _ Ideal.Quotient.mk_surjective, Ideal.mk_ker, val, nb⟩
  have eq {r} (e : (zeroSetCondition D b .univ).diag.Eqn W (uS W D.K n).toLoc r) : r ∈ ker s := h.ge (Ideal.mem_sup_right e.mem)
  have hp : (p : B) = 0 := by simpa only [RingHom.mem_ker, map_natCast] using eq (.modp (p : W) trivial IsScal.p_mem)
  have δ (v : WildPrime D.K) (g : Dec v.1) (i) : s ((uS W D.K n).δ v g i) = onH ψ i (S.loc v.1.place g.1) :=
    ((nb.wild v g i).trans (congrArg (fun P => s (P.δ v g i)) (map_data (O := W) (F := D.K) (n := n)))).symm
  have sep {v : D.K.Prime} (a : v.place ∈ A.set) : Injective (ψ · (S.toCl (frob v))) := fun k l e => not_not.1 fun ne => y.sep a ne
    (h.le ((RingHom.sub_mem_ker_iff s).2 (by rw [← val, ← val]; exact congrArg _ e)))
  have cls {v} (m : v ∈ S.primes) (w : ¬ Wild v) := (lv.mem _ (S.mem_primes.1 m)).resolve_left w
  have dg {I a} (e : fam (onH ψ) I a = 1) : diagChr S (ker s) (S.torusElementOfFamily I a) = 1 := by
    refine (Ideal.Quotient.mk_eq_one_iff_sub_mem _).2 ((RingHom.sub_mem_ker_iff s).2 ?_)
    simp only [map_prod, ← val, S.toCl_out, map_one, ← Units.coe_prod]
    exact congrArg Units.val ((fam_eq I).symm.trans e)
  replace same := same _ ⟨h.1, sup_le (le_sup_left.trans h.ge) (Ideal.span_le.2 fun r k => eq (by
    cases k with
    | w => exact .w
    | tri v g i k o => exact .tri v g i k o
    | chr => exact .chr ..
    | tors v g j t => exact .tors v g j t
    | zero j z => exact .zero j z
    | modp a m u => exact .modp a m u
    | wt _ _ _ _ e => cases e
    | cut _ _ _ _ a => exact a.choose_spec.1.elim
    | half _ _ _ _ t => exact t.elim
    | tie _ _ _ _ t => exact t.elim)), h.3⟩
  have fin {I : S.primes → Finset (Fin (n + 1))} {J : Finset _} (a : ∀ v, ¬ Wild v.1 → I v = J) (b : ∀ v, Wild v.1 → (i ∈ I v ↔ i ∈ J)) (u v) : i ∈ I u → i ∈ I v := by
    have this (v) : i ∈ I v ↔ i ∈ J := (em _).elim (b v) fun w => by rw [a v w]
    exact (this v).2 ∘ (this u).1
  refine ⟨B, _, ‹_›, ‹_›, (CharP.charP_iff_prime_eq_zero Fact.out).2 hp, s, ψ, lo, rfl, fun _ _ => (val ..).symm, fun k a => ?_, nums_of nb, fun v => ?_, ?_,
    fun v m k ne => ?_, fun I f one => ?_, fun off _ I f one => ?_⟩
  · rw [← S.toCl_out a, val]
    simpa [Sol.co, ElementCoordinate.val, -isUnit_map_iff] using map_nonunit s _ (Summands₂.universalSolution_coord_mem (O := W) (.x (S.out a) (.y k k)))
  · simpa only [Sh.Tame.φ, onH_loc ψ v.1.2 (frob_mem _)] using sep (cls v.1.2 v.2)
  · obtain ⟨w, a, -⟩ := StableLevel.exists_frob A S (map_one _)
    exact ⟨_, (deep_of_mem a).2 ⟨frob_mem w, (frob w).2⟩, sep a⟩
  · obtain w | w := em' (Wild v)
    · exact ⟨⟨frob v, frob_mem _⟩, (sep (cls m w)).ne ne⟩
    by_contra! e
    have e (g) : (uS W D.K n).δ ⟨v, w⟩ g k - (uS W D.K n).δ ⟨v, w⟩ g i ∈ ker s := by rw [RingHom.sub_mem_ker_iff, δ, δ, onH_loc ψ m g.2, onH_loc ψ m g.2, e]
    obtain a | c := alt
    · exact ne (Finset.mem_singleton.1 ((a ⟨v, w⟩ {k} {i} ⟨rfl, fun g _ => by simpa only [Finset.prod_singleton] using e g⟩).2 (Finset.mem_singleton_self i))).symm
    · simpa only [epow, zpow_zero, Units.val_one, map_one, one_mul, e, not_true, exists_false] using c.avoids 0 ⟨v, w⟩ ne
  · obtain ⟨J, d, w, c⟩ := same I f fun a u _ => dg (one a u)
    exact fin d fun v k => alt.elim (· _ _ _ (w v k)) fun k => by rw [c b k fun a u => dg (one a u)]
  refine (same I f fun a u un => dg (.trans ?_ (one a u fun v m => un v (mem_V V m)))).elim fun J ⟨d, w, _⟩ =>
    fin d fun v k => alt.elim (· _ _ _ (w v k)) (·.free _ _ _ (w v k) i (if_neg (off ·.2)))
  rw [fam_apply, fam_apply]
  refine Fintype.prod_congr _ _ fun v => (Finset.prod_filter_of_ne ?_).symm
  refine fun k _ ne has => ne (Units.ext ?_)
  have m := mem_V V has.1
  obtain ⟨g, ⟨gI, gG⟩, e⟩ := un v m
  rw [show S.part {v} a = S.incl v (S.proj v a) by
    simp only [Fld.Lev.part, S.lift_eq_prod]; exact (Fintype.prod_eq_single v fun _ ne => by simp [ne]).trans (by simp)] at e
  let v' : WildPrime D.K := ⟨v, ClearPoints.wild_of_V m⟩
  let g' : Dec v'.1 := ⟨⟨g, gG⟩, v.1.place.I_le_D gI⟩
  let _ := (s.comp (algebraMap W _)).toAlgebra
  rw [← e]
  exact (δ v' g' k).symm.trans (((RingHom.sub_mem_ker_iff s).1 (eq (.wt v' g' k _ (if_pos ⟨m, has.2⟩) gI))).trans (Rep.epow_eq_one (O := W) D.K hp _ _))

theorem edge_le {𝔠 : Cond D.K} (z : C.edge ∈ 𝔠.zero) : tIdeal W D n {C.edge} ≤ 𝔠.all W n S :=
  Ideal.span_le.2 (Set.image_subset_iff.2 fun j (e : j.1 = _) => Ideal.mem_sup_right (Cond.Eqn.mem (.zero j (e ▸ z))))

theorem simple_at (e : C.k' = 0) (hS : S.Large) (q : 𝔵.IsPrime) (l : (zer D b {C.edge}).all W n S ≤ 𝔵) (h : Easy C S 𝔵 ∨ Simple C S 𝔵) : ∃ α, (∃ a ∈ S.U, S.kummerClass a = α) ∧
    ∀ (O : Type) [CommRing O] [IsDomain O] [IsCNL O] [PComplete p O] (g : 𝒰 W D.K n →+* O) [IsLocalHom g] ρ χ, ker g = 𝔵 → BlockStep₂.IsPair S ρ χ →
      (∀ a i k, g (quot W C a i k) = (χ a)⁻¹.1 * ρ a i k) → ∀ V, (Easy C S 𝔵 ∨ ∃ a ∈ S.U, S.kummerClass a = α ∧ a ∈ V) → BlockStep₂.Simple S ρ χ V := by
  have := Smo.isCompleteNoetherianLocal_quotient_of_le (le_sup_left.trans l) le_rfl q
  have lo := IsLocalHom.of_surjective (Ideal.Quotient.mk 𝔵) Ideal.Quotient.mk_surjective
  have : PComplete p (𝒰 W D.K n ⧸ 𝔵) := .of_mem _ (EndLemmas.p_mem _ lo)
  have le : sols W n S ⊔ tIdeal W D n {C.edge} ≤ ker (Ideal.Quotient.mk 𝔵) := (sup_le le_sup_left (edge_le (𝔠 := zer D b {C.edge}) rfl)).trans (l.trans Ideal.mk_ker.ge)
  have tw {B : Type} [CommRing B] {π : 𝒰 W D.K n →+* B} (le : sols W n S ⊔ tIdeal W D n {C.edge} ≤ ker π) : (∀ a i k, quotRep C π 1 a i k = π (quot W C a i k)) ∧
      (quotRep C ((algebraMap _ (Iwasawa B S.LevelClassGroup)).comp π) fun g => Iwasawa.of _ (S.toCl g)) = (quotRep C π 1).twistBy S.toCl := by
    have o (a i k) : quotRep C π 1 a i k = π (quot W C a i k) := (congrFun₂ (DirectSums.quotRep_eq e le 1 a) i k).trans (one_mul _)
    refine ⟨o, MonoidHom.ext fun a => (DirectSums.quotRep_eq e (f := (algebraMap _ (Iwasawa B S.LevelClassGroup)).comp π) (le.trans fun _ z => (congrArg (algebraMap _ (Iwasawa B S.LevelClassGroup)) z).trans (map_zero _))
      ((Iwasawa.of B).comp S.toCl.toMonoidHom) a).trans (Matrix.ext fun _ _ => ?_)⟩
    rw [MatRep.twistBy_apply, o]; rfl
  have key {Ξ} (x : IsXi C S 𝔵 Ξ) {O : Type} [CommRing O] [IsCNL O] [PComplete p O] {g : 𝒰 W D.K n →+* O} [IsLocalHom g] {ρ χ} (k : ker g = 𝔵) (pair : BlockStep₂.IsPair S ρ χ)
      (eq : ∀ a i k, g (quot W C a i k) = (χ a)⁻¹.1 * ρ a i k) :
      ∃ j : _ →+* O, Injective j ∧ ∃ μ, Associated μ (BlockStep₂.xi S ρ) ∧ ∀ {f α}, Red S f α → BlockStep₂.der χ μ α = j (S.int Ξ f) := by
    have : IsLocalHom (Ideal.Quotient.lift 𝔵 g k.ge) := ⟨Ideal.Quotient.mk_surjective.forall.2 fun r u => (IsUnit.of_map g r u).map _⟩
    rw [IsXi, (tw le).2] at x
    exact ⟨_, RingHom.lift_injective_of_ker_le_ideal 𝔵 k.ge k.le, exists_meas pair (DirectSums.quotRep_isRep e le) x (Ideal.Quotient.lift 𝔵 g k.ge) fun a i l => by
      rw [(tw le).1]; exact eq a i l⟩
  by_cases ea : Easy C S 𝔵
  · obtain ⟨-, Ξ, x, ne⟩ := ea
    exact ⟨_, ⟨1, one_mem _, rfl⟩, fun O _ _ _ _ g _ ρ χ k pair eq V _ => (key x k pair eq).elim fun j h => simple_easy pair h.1 h.2 ne⟩
  obtain ⟨-, Ξ, x, -, -, h⟩ := h.resolve_left ea
  obtain ⟨η, m, ξ, m', ne, d⟩ : ∃ η ∈ S.homs ℤ_[p], ∃ ξ ∈ S.homs ℤ_[p], S.int Ξ η ≠ 0 ∧ S.int Ξ η * S.int Ξ (D.K.dε * ξ) ≠ S.int Ξ ξ * S.int Ξ (D.K.dε * η) := by
    obtain ⟨η, m, ξ, m', d⟩ := h
    obtain z | z := d.ne_or_ne 0
    exacts [⟨η, m, ξ, m', left_ne_zero_of_mul z, d⟩, ⟨ξ, m', η, m, left_ne_zero_of_mul z, d.symm⟩]
  exact ⟨_, ((cls_hom m).exists_kummer_eq hS).imp fun _ h => ⟨h.1.1, h.2⟩, fun O _ _ _ _ g _ ρ χ k pair eq V v => (key x k pair eq).elim fun j h =>
    (v.resolve_left ea).elim fun a v => simple_hard pair h.1 h.2 hS m m' ne d v.1 v.2.1 v.2.2⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃.OpenConditions
