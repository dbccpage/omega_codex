import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Defs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Charts.RegularPoint
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.ChartCharacters
open _root_.ArtinAllFields.Gal Polynomial IsLocalRing ArtinSoluble.CA
open Fld.Lev
open EisensteinLadder.FlagFilling (ch)
variable {p n : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {S : F.Lev} {Λ Z R O : Type} [CommRing Λ] [CommRing Z] [CommRing R] [CommRing O]
  [IsCoef p O] [IsCNL Λ] {P : GPt F n Λ} {f : Λ →+* R} {x : ArtinAllFields.Pt O (S.Tor (n + 1)) R} [IsCNL R] [IsCNL Z] [Algebra Z R] (a : At Z P f x) {Q : Ideal R} (ne : Q ≠ ⊤)
include a ne

theorem At.mem_of {r} (H : ∀ (B : Type) [CommRing B] (g : R →+* B), Q ≤ RingHom.ker g → (∀ u ∈ S.U, ∏ i, ch (x.map g) i u = 1) →
    (∀ j, g (f (P.t j)) = 0 ↔ ∀ u ∈ S.U, EisensteinLadder.FlagFilling.cut (x.map g) j u = 1) → g r = 0) : r ∈ Q := by
  suffices ∀ {B : Type} [CommRing B] [IsLocalRing B] [IsArtinianRing B] (g : R →+* B), Function.Surjective g → Q ≤ RingHom.ker g → g r = 0 by
    obtain ⟨B, _, _, q, -, rfl, s, -⟩ := exists_quot ne
    refine RingHom.mem_ker.2 (krull fun k => ?_)
    by_cases ne : maximalIdeal B ^ k = ⊤
    · exact ne.ge trivial
    obtain ⟨C, _, _, r, -, e, t, -⟩ := exists_quot ne
    have _ := (isArtinianRing_iff_isNilpotent_maximalIdeal C).2
      ⟨k, by rw [← map_maximalIdeal_of_surjective _ t, ← Ideal.map_pow]; exact (Ideal.map_eq_bot_iff_le_ker _).2 e.ge⟩
    exact e.le (this (r.comp q) (t.comp s) fun _ m => (congrArg r m).trans r.map_zero)
  intro B _ _ _ g su le
  have := IsLocalHom.of_surjective g su
  let _ := (g.comp (algebraMap Z R)).toAlgebra
  obtain ⟨γ, D, d, e⟩ : ∃ γ D, EisensteinLadder.FlagFilling.IsDef Z (x.map g) γ D ∧ ∀ l, D.t l = g (f (P.t l)) :=
    let ⟨γ, _, _, d⟩ := EisensteinLadder.FlagFilling.exists_def (A := Z) (x := x.map g) (by rw [x.centre_map]; exact a.seed)
      (a.top.imp fun y e => ⟨e.1, fun μ u => e.2 μ (.of_map g _ (by rw [map_sub]; exact u))⟩) (a.mapIsFlagged.map (.id Z) le_rfl g fun _ => rfl) (Top.Gen.above_map a.above g su)
    ⟨γ, _, d, fun _ => rfl⟩
  refine H B g le (fun u m => ?_) fun j => ⟨fun z u m => by simpa [e, z] using d.cut_mul j m, fun h => ?_⟩
  · let χ : F.G →* B := ⟨⟨fun g => (toMat D.t (D.x g).y).det, by simp [d.one]⟩, by simp [d.mul, toMat_orderMul]⟩
    rw [← MonoidHom.finset_prod_apply]
    refine (d.global .univ χ _ (ArtinSoluble.IsCont.det fun i l => (ArtinSoluble.IsCont.const _).mul (d.cont.y i l)) (fun g m => by simp [χ, d.unr g m]) (fun g => ?_) (fun v g m => ?_)
      (a := u) (g := 1) m).symm.trans χ.map_one
    · refine ((residue B).map_det _).trans ((Matrix.det_of_upperTriangular fun i l (h : l < i) => ?_).trans (Finset.prod_congr rfl fun i _ => .trans ?_ (d.res_diag g i)))
      · rw [RingHom.mapMatrix_apply, Matrix.map_apply, toMat_apply, map_mul, map_wt, Gal.wt,
          Finset.prod_eq_zero (Finset.mem_univ (⟨l, by omega⟩ : Fin n)) (by simpa [h] using d.t_mem _), zero_mul]
      · simp [toMat_apply]
    have c := (charpoly_conj (unit_uni (d.uni v)) (d.flag_y v g).symm).trans (charpoly_tri _ (d.loc v g m).1)
    refine (Matrix.det_eq_sign_charpoly_coeff _).trans ?_
    rw [c, ← Matrix.charpoly_diagonal, ← Matrix.det_eq_sign_charpoly_coeff]; simp [(d.loc v g m).2]
  obtain ⟨u, -, hu⟩ := d.seed.seed.exists_isT d.seed.large j.succ
  simpa [h u hu.1, e, (d.isUnit_θ hu).mul_left_eq_zero] using d.cut_mul j hu.1

theorem At.first_iff (k : ℕ) : (∀ u ∈ S.U, ∏ i with i.1 ≤ k, ch x i u - 1 ∈ Q) ↔ ∀ h : k < n, f (P.t ⟨k, h⟩) ∈ Q := by
  have sp {B : Type} [CommRing B] (g : R →+* B) (h u) : g (∏ i with i.1 ≤ k, ch x i u) * EisensteinLadder.FlagFilling.cut (x.map g) ⟨k, h⟩ u = ∏ i, ch (x.map g) i u := by
    rw [map_prod, ← Finset.prod_filter_mul_prod_filter_not .univ fun i : Fin (n + 1) => i.1 ≤ k]; simp only [not_le]; rfl
  refine ⟨fun H h => a.mem_of ne fun B _ g le d c => (c _).2 fun u m => ?_, fun H u m => a.mem_of ne fun B _ g le d c => ?_⟩
  · simpa only [(RingHom.sub_mem_ker_iff g).1 (le (H u m)), map_one, one_mul, d u m] using sp g h u
  rw [map_sub, map_one, sub_eq_zero, ← d u m]
  by_cases h : k < n
  · rw [← sp g h, (c _).1 (le (H h)) u m, mul_one]
  · rw [Finset.filter_true_of_mem fun i _ => by omega, map_prod]; rfl
end Sh.ChartCharacters

namespace MC.MainConjecturePropagation.LeadingTerms₂
open Finset ArtinSoluble.CA IsLocalRing
open EisensteinLadder.FlagFilling (ch)

theorem prod_iff {M : ℕ → Type} [∀ m, CommMonoid (M m)] {n : ℕ} (z : ∀ m, Fin (n + 1) → M m) (up : ∀ m J, ∏ i ∈ J, z (m + 1) i = 1 → ∏ i ∈ J, z m i = 1)
    (pre : ∀ m ≤ n, ∀ k, ∏ i with i.1 ≤ k, z m i = 1 ↔ m ≤ k) (J) {m} (l : m ≤ n) : ∏ i ∈ J, z m i = 1 ↔ ∀ i, i.1 ≤ m → (i ∈ J ↔ 0 ∈ J) := by
  have eq {m} (l : m ≤ n) (I : Finset _) (h : ∀ i, i.1 ≤ m → (i ∈ J ↔ i ∈ I)) : ∏ i ∈ J, z m i = ∏ i ∈ I, z m i := by
    have one (i : Fin (n + 1)) (h : m < i) : z m i = 1 := by
      have := (pre m l i).2 h.le
      rwa [show univ.filter (fun k : Fin (n + 1) => k.1 ≤ i.1) = insert i (univ.filter (·.1 ≤ i.1 - 1)) by ext; simp only [mem_insert, mem_filter_univ]; omega,
        prod_insert (by rw [mem_filter_univ]; omega), (pre m l _).2 (by omega), mul_one] at this
    exact prod_congr_of_eq_on_inter (fun i a b => one i (not_le.1 fun l => b ((h i l).1 a))) (fun i a b => one i (not_le.1 fun l => b ((h i l).2 a))) fun _ _ _ => rfl
  have all {m} (l : m ≤ n) : ∏ i, z m i = 1 := by simpa [Fin.is_le] using (pre m l n).2 l
  refine ⟨fun e => ?_, fun h => ?_⟩; swap
  · by_cases o : 0 ∈ J
    exacts [(eq l univ fun i l => by simp [h i l, o]).trans (all l), eq l ∅ fun i l => by simp [h i l, o]]
  induction m with
  | zero => exact fun i l => by rw [show i = 0 from Fin.ext (Nat.le_zero.1 l)]
  | succ m ih =>
    replace ih := ih (by omega) (up _ _ e)
    refine fun i li => by_contra fun ne => m.not_succ_le_self ((pre _ l m).1 ?_)
    have h (k : Fin (n + 1)) (lk : k.1 ≤ m + 1) : k.1 ≤ m ↔ (k ∈ J ↔ 0 ∈ J) := ⟨ih k, fun e => by_contra fun _ => ne (by have := mt (ih i) ne; rwa [show i = k by omega])⟩
    by_cases o : 0 ∈ J
    · rwa [← eq l _ fun k l => by simp only [mem_filter_univ, h k l, o, iff_true]]
    rw [eq l (univ.filter (·.1 ≤ m))ᶜ fun k l => by simp only [mem_compl, mem_filter_univ, h k l, o, iff_false, not_not]] at e
    rw [← all l, ← prod_mul_prod_compl (univ.filter (·.1 ≤ m)), e, mul_one]

open Pat (OO)
variable {p n : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {S : F.Lev} {W A C R Z : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  [CommRing A] [IsCNL A] [CommRing C] [IsCNL C] [Algebra A C] {δ : ArtinAllFields.Pt (OO W) (S.Tor (n + 1)) A} {Q : Ideal C} {𝔦 : ℕ → Ideal C}

theorem mem_iff {I} : I ∈ contributingFamilies δ Q ↔ S.IsFamily I ∧ ∀ u ∈ S.U, algebraMap A C (δ.chr (S.torusElementOfFamily I u)).1 - 1 ∈ Q := and_congr_right' <| by
  have := (δ.map ((Ideal.Quotient.mk Q).comp (algebraMap A C))).augIdeal_le_ker.trans (Set.forall_mem_image (f := S.torusElementOfFamily I) (s := S.U))
  exact (Iff.trans (forall₂_congr fun _ _ => (Ideal.Quotient.eq_zero_iff_mem (I := Q)).symm) this).trans (forall₂_congr fun _ _ => Units.ext_iff.trans (Ideal.Quotient.eq (y := 1)))

theorem chr_const (J u) : (δ.chr (S.torusElementOfFamily (fun _ => J) u)).1 = ∏ i ∈ J, ch δ i u := by
  rw [S.torusElementOfFamily_const, Sh.ChartCharacters.chr_prod]; simp [apply_ite]

theorem chr_trunc (δ : ArtinAllFields.Pt (OO W) (S.Tor (n + 1 + 1)) A) (I : S.Fam (n + 1)) (u) : (δ.pull (S.trunc _)).chr (S.torusElementOfFamily I u) = δ.chr (S.torusElementOfFamily (fun v => (I v).map Fin.castSuccEmb) u) := by
  rw [ArtinAllFields.Pt.chr_pull]
  refine congrArg _ (funext fun i => (?_ : Fin.snoc (α := fun _ => S.H) (fun i => S.part {v | i ∈ I v} u) 1 i = S.part {v | i ∈ (I v).map Fin.castSuccEmb} u))
  have : S.part {v | (0 : Fin 1) ∈ (∅ : Finset _)} u = 1 := congrFun (show S.torusElementOfFamily (fun _ => (∅ : Finset (Fin 1))) u = 1 by rw [S.torusElementOfFamily_const]; rfl) 0
  induction i using Fin.lastCases <;> simp_all

variable (δ 𝔦) in
structure Chain : Prop where
  anti : Antitone 𝔦
  reg : ∀ m, ∀ I ∈ contributingFamilies δ (𝔦 m), ∀ u v, I u = I v
  pre : ∀ m ≤ n, ∀ k, (∀ u ∈ S.U, algebraMap A C (δ.chr (S.torusElementOfFamily (fun _ => {i | i.1 ≤ k}) u)).1 - 1 ∈ 𝔦 m) ↔ m ≤ k

theorem Chain.mem (h : Chain δ 𝔦) {m} (l : m ≤ n) {I} : I ∈ contributingFamilies δ (𝔦 m) ↔ ∃ J, I = (fun _ => J) ∧ (∃ i, i ∈ J) ∧ (∃ i, i ∉ J) ∧ ∀ i, i.1 ≤ m → (i ∈ J ↔ 0 ∈ J) := by
  obtain ⟨v⟩ : Nonempty S.primes := E.P_nonempty.elim fun _ h => ⟨⟨_, S.prime_mem_primes.2 (S.isLevel.pPlaces_subset (E.P_subset h))⟩⟩
  let z (m i) (u : S.U) := Ideal.Quotient.mk (𝔦 m) (algebraMap A C (ch δ i u))
  have e (m J) : ∏ i ∈ J, z m i = 1 ↔ ∀ u ∈ S.U, algebraMap A C (δ.chr (S.torusElementOfFamily (fun _ => J) u)).1 - 1 ∈ 𝔦 m := by
    simp only [funext_iff, Subtype.forall, z, Finset.prod_apply, ← Ideal.Quotient.eq, chr_const, map_prod, map_one, Pi.one_apply]
  have key (J) : (fun _ => J) ∈ contributingFamilies δ (𝔦 m) ↔ (∃ i, i ∈ J) ∧ (∃ i, i ∉ J) ∧ ∀ i, i.1 ≤ m → (i ∈ J ↔ 0 ∈ J) := by
    rw [mem_iff, ← e, prod_iff z (fun m J k => (e _ _).2 fun u a => h.anti m.le_succ ((e _ _).1 k u a)) (fun m l k => (e _ _).trans (h.pre m l k)) J l, ← and_assoc,
      ← not_forall, ← eq_univ_iff_forall, ← ne_eq, ← card_lt_iff_ne_univ, Fintype.card_fin]
    exact and_congr_left' ⟨fun ⟨r, a, b, c⟩ => ⟨card_pos.1 (a.trans_eq (c v).symm), (c v).trans_lt b⟩, fun k => ⟨_, card_pos.2 k.1, k.2, fun _ => rfl⟩⟩
  exact ⟨fun k => have c : I = fun _ => I v := funext (h.reg m I k · v); ⟨_, c, (key _).1 (by rwa [← c])⟩, fun ⟨J, c, k⟩ => c ▸ (key J).2 k⟩

theorem Chain.leads (h : Chain δ 𝔦) (pr : ∀ m, (𝔦 m).IsPrime) (p0 : (p : C) ∉ 𝔦 0) {𝔯} (top : 𝔦 0 ≤ 𝔯) (le : Q ≤ 𝔦 n) : Leads 𝔯 n δ Q := by
  induction n generalizing Q with
  | zero => exact le.trans top
  | succ n ih =>
    refine ⟨Set.eq_empty_of_forall_notMem fun I m => ?_, 𝔦 n, le.trans (h.anti n.le_succ), pr n, fun m => p0 (h.anti n.zero_le m), Set.ext fun I => (h.mem n.le_succ).trans ⟨?_, ?_⟩,
      ih ⟨h.anti, fun m I k u v => map_injective Fin.castSuccEmb (h.reg m (fun v => (I v).map Fin.castSuccEmb) ?_ u v), fun m l k => ?_⟩ le_rfl⟩
    · obtain ⟨J, -, ⟨a, x⟩, ⟨b, y⟩, e⟩ := (h.mem le_rfl).1 ⟨m.1, fun _ k => le (m.2 k)⟩
      exact y ((e b b.is_le).2 ((e a a.is_le).1 x))
    · rintro ⟨J, rfl, ⟨a, x⟩, ⟨b, y⟩, e⟩
      refine ⟨decide (0 ∈ J), funext fun _ => Finset.ext fun i => ?_⟩
      have : i.1 < n + 1 ↔ (i ∈ J ↔ 0 ∈ J) := ⟨fun l => e i (by omega), fun k => by_contra fun l =>
        have e (a : Fin (n + 1 + 1)) : a ∈ J ↔ 0 ∈ J := if c : a = i then c ▸ k else e a (by omega)
        y ((e b).2 ((e a).1 x))⟩
      simp only [Sh.faceFam, mem_filter_univ, decide_eq_true_eq, this]
      by_cases o : 0 ∈ J <;> simp [o]
    · rintro ⟨b, rfl⟩
      refine ⟨_, rfl, ⟨cond b 0 (.last _), ?_⟩, ⟨cond b (.last _) 0, ?_⟩, ?_⟩ <;> cases b <;> simp
    · obtain ⟨⟨r, a, b, c⟩, k⟩ := mem_iff.1 k
      exact mem_iff.2 ⟨⟨r, a, by omega, fun v => (card_map _).trans (c v)⟩, by simpa only [chr_trunc] using k⟩
    have : (univ.filter fun i : Fin (n + 1) => i.1 ≤ k).map Fin.castSuccEmb = univ.filter (·.1 ≤ min k n) := by
      ext i; induction i using Fin.lastCases <;> simp [Fin.is_le]
    simp only [chr_trunc, this, h.pre m (by omega)]; omega

theorem exists_leads [CommRing R] [IsCNL R] [IsDomain R] [CommRing Z] [IsCNL Z] [Algebra Z C] {P : Gal.GPt F n R} {f : R →+* C} (a : Sh.ChartCharacters.At Z P f (δ.map (algebraMap A C)))
    (fl : f.Flat) (𝔯 : Ideal C) [hr : 𝔯.IsPrime] (chain : ∃ 𝔮 : ℕ → Ideal R, Antitone 𝔮 ∧ 𝔮 0 ≤ 𝔯.comap f ∧ (p : R) ∉ 𝔮 0 ∧ ∀ j, (𝔮 j).IsPrime ∧ ∀ i, P.t i ∈ 𝔮 j ↔ j ≤ i.1) :
    ∃ Q : Ideal C, Q.IsPrime ∧ Q.comap f = ⊥ ∧ Leads 𝔯 n δ Q := by
  obtain ⟨𝔮, anti, top, p0, h⟩ := chain
  choose! d le k using fun j (Q : Ideal C) (_ : Q.IsPrime) => haveI := (h j).1; Sh.ChartCharacters.below fl Q (𝔮 j)
  let 𝔦 (j : ℕ) : Ideal C := j.rec (d 0 𝔯) fun j => d (j + 1)
  have ov (j) : (𝔦 j).IsPrime ∧ (𝔦 j).comap f = 𝔮 j := by
    induction j with
    | zero => exact k 0 𝔯 hr top
    | succ j ih => exact k _ _ ih.1 ((anti j.le_succ).trans ih.2.ge)
  obtain ⟨Q, l, pr, e⟩ := (fun (Q : Ideal C) (_ : Q.IsPrime) => Sh.ChartCharacters.below fl Q ⊥ bot_le) _ (ov n).1
  refine ⟨Q, pr, e, Chain.leads (𝔦 := 𝔦) ⟨antitone_nat_of_succ_le fun j => le _ _ (ov j).1 ((anti j.le_succ).trans (ov j).2.ge),
    fun m I k => a.reg I k.1 fun _ x => le_maximalIdeal (ov m).1.ne_top (k.2 x), fun m l k => ?_⟩ (fun j => (ov j).1) (fun m => p0 ((ov 0).2.le (by rwa [Ideal.mem_comap, map_natCast]))) (le 0 𝔯 hr top) l⟩
  simp only [chr_const, map_prod]
  refine (a.first_iff (ov m).1.ne_top k).trans ?_
  simp only [← Ideal.mem_comap, (ov m).2, (h m).2]; omega

end ArtinAllFields.EF.MC.MainConjecturePropagation.LeadingTerms₂
