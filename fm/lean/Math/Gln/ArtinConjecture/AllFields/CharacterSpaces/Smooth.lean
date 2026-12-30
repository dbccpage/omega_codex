import Gln.ArtinConjecture.AllFields.CharacterSpaces.Step
import Gln.ArtinConjecture.AllFields.CharacterSpaces.InitialPoints
noncomputable section
namespace ArtinAllFields
open ArtinSoluble Iwasawa IsLocalRing Fld.Lev Sheet
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {N n : ℕ} {O R R' : Type}
  [CommRing O] [IsCoef p O] [CommRing R] [CommRing R'] [IsLocalRing R] [IsLocalRing R']

namespace Sheet

theorem exists_gens [IsNoetherianRing R] {T X : Ideal R} (le : T ≤ X) (ne : X ≠ ⊤) {t : R} (ht : t ∈ maximalIdeal R) (reg : ∀ r, t * r ∈ X → r ∈ X)
    {κ : Type} [Fintype κ] (g : κ → R) (e : X ⊔ .span {t} = T ⊔ .span (.range g)) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → R), Fintype.card ι = Fintype.card κ - 1 ∧ X = T ⊔ .span (.range f) := by
  classical
  choose c s hs hg using fun i => Ideal.mem_span_singleton_sup.1 (((sup_comm ..).trans e).ge (Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩)))
  obtain ⟨k, hk⟩ : ∃ k, IsUnit (c k) := by
    by_contra! h
    have : X ⊔ .span {t} ≤ maximalIdeal R * .span {t} ⊔ X := e.trans_le <| sup_le (le.trans le_sup_right) <| Ideal.span_le.2 <| Set.range_subset_iff.2 fun i =>
      Submodule.mem_sup.2 ⟨_, Ideal.mul_mem_mul (h i) (Ideal.mem_span_singleton_self t), _, hs i, hg i⟩
    refine ne ((Ideal.eq_top_iff_one _).2 (reg 1 ?_))
    exact Submodule.le_of_le_smul_of_le_jacobson_bot (N' := Ideal.span {t}) (IsNoetherian.noetherian _) (maximalIdeal_le_jacobson _)
      ((le_sup_right.trans this).trans (sup_comm ..).le) (Ideal.mem_span_singleton.2 (dvd_mul_right _ _))
  let f (i : {i // i ≠ k}) := c k * s i - c i * s k
  have ge : T ⊔ .span (.range f) ≤ X :=
    sup_le le (Ideal.span_le.2 (Set.range_subset_iff.2 fun i => X.sub_mem (X.mul_mem_left _ (hs _)) (X.mul_mem_left _ (hs _))))
  refine ⟨_, inferInstance, f, by simp, ge.antisymm' <|
    Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _) (maximalIdeal_le_jacobson _) fun z hz => ?_⟩
  have : T ⊔ .span (.range g) ≤ .span {g k} ⊔ (T ⊔ .span (.range f)) :=
    sup_le (le_sup_left.trans le_sup_right) <| Ideal.span_le.2 <| Set.range_subset_iff.2 fun i => by
      obtain rfl | h := eq_or_ne i k
      · exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
      · exact (Ideal.unit_mul_mem_iff_mem _ hk).1 <| Ideal.mem_span_singleton_sup.2
          ⟨c i, _, Ideal.mem_sup_right (Ideal.subset_span ⟨⟨i, h⟩, rfl⟩), by simp only [f, ← hg]; ring⟩
  obtain ⟨r, y, hy, rfl⟩ := Ideal.mem_span_singleton_sup.1 (this (e.le (Ideal.mem_sup_left hz)))
  refine add_mem (Ideal.mem_sup_right (Ideal.mul_mem_mul_rev ?_ (reg _ ((X.unit_mul_mem_iff_mem hk).1 ?_)))) (Ideal.mem_sup_left hy)
  · rw [← hg]; exact add_mem (Ideal.mul_mem_left _ _ ht) (le_maximalIdeal ne (hs k))
  · convert X.sub_mem (X.sub_mem hz (ge hy)) (X.mul_mem_left r (hs k)) using 1
    rw [← hg]; ring

theorem indep_subset {ι : Type} [Fintype ι] {t : ι → R} (h : RegularLocalRings.Indep t) (reg : IsRegularLocalRing R) (s : Set ι) :
    IsRegularLocalRing (R ⧸ Ideal.span (t '' s)) ∧ ∀ i ∉ s, t i ∉ Ideal.span (t '' s) ⊔ maximalIdeal R ^ 2 := by
  classical
  have sum (c : s → R) : ∑ i, (if h : i ∈ s then c ⟨i, h⟩ else 0) * t i = ∑ i, c i * t i :=
    (Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (by simp +contextual) (by simp +contextual)).symm
  rw [Set.image_eq_range]
  refine ⟨RegularLocalRings.Indep.quotient ⟨fun i => h.mem i, fun c hc i => by convert h.indep _ ((sum c).symm ▸ hc) i using 1; rw [dif_pos i.2]⟩, fun i hi m => ?_⟩
  obtain ⟨_, hy, z, hz, e⟩ := Submodule.mem_sup.1 m
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hy
  have := h.indep (fun j => (if j = i then 1 else 0) - if h : j ∈ s then c ⟨j, h⟩ else 0) (by
    simp only [sub_mul, Finset.sum_sub_distrib, sum]; simpa [← e] using hz) i
  simp [hi] at this

theorem IsCoord.regular_sup [IsNoetherianRing R] [FFinite p R] {X : Ideal R} {u : Fin n → R} {m : ℕ} {y : Fin m → R ⧸ X}
    (h : IsCoord p (Sum.elim (fun j => Ideal.Quotient.mk X (u j)) y)) (ne : X ≠ ⊤) (hp : (p : R) ∈ maximalIdeal R) (hu : ∀ j, u j ∈ maximalIdeal R)
    (s : Set (Fin (n + 1))) : letI t : Fin (n + 1) → R := Fin.cons (p : R) u
    IsRegularLocalRing (R ⧸ X ⊔ Ideal.span (t '' s)) ∧ ∀ i ∉ s, t i ∉ X ⊔ Ideal.span (t '' s) ⊔ maximalIdeal R ^ 2 := by
  have := Ideal.Quotient.nontrivial_iff.2 ne
  have su := Ideal.Quotient.mk_surjective (I := X)
  have := IsLocalRing.of_surjective' _ su
  have := IsLocalHom.of_surjective _ su
  have hp' : (p : R ⧸ X) ∈ maximalIdeal _ := map_nonunit (Ideal.Quotient.mk X) _ hp
  have k := indep_subset (t := Ideal.Quotient.mk X ∘ Fin.cons (p : R) u)
    (by rw [Fin.comp_cons]; exact h.indep hp' fun j => map_nonunit _ _ (hu j)) (h.regular hp') s
  rw [Set.image_comp, ← Ideal.map_span, ← map_maximalIdeal_of_surjective _ su, ← Ideal.map_pow, ← Ideal.map_sup] at k
  have := k.1
  exact ⟨.of_ringEquiv (DoubleQuot.quotQuotEquivQuotSup X _), fun i hi m => k.2 i hi (Ideal.mem_quotient_iff_mem_sup.2 (by rwa [sup_comm, ← sup_assoc]))⟩

theorem IsCoord.exists_series [CA.IsCNL R] [Algebra O R] {ι κ K : Type} [Finite ι] [Finite κ] [Field K] [CharP K p] {t : ι → R} {y : κ → R}
    (h : IsCoord p (Sum.elim t y)) (r : R →+* K) (su : Function.Surjective (r.comp (algebraMap O R))) (ht : ∀ i, r (t i) = 0) :
    ∃ e : R ≃ₐ[O] MvPowerSeries (ι ⊕ κ) O, ∀ i, e (t i) = .X (.inl i) := by
  choose c hc using fun i => su (r (y i))
  have : CA.IsCNL (MvPowerSeries (ι ⊕ κ) O) := {}
  have su' : Function.Surjective ((r.comp (algebraMap O R)).comp (MvPowerSeries.constantCoeff (σ := ι ⊕ κ))) := su.comp fun a => ⟨.C a, by simp⟩
  obtain ⟨e, h₁, h₂⟩ := Stalk.unique (r := r) h.out (isCoord_series (Sum.elim 0 c)).out (.of_comp (g := algebraMap O R) su) su'
    (by rw [comp_ev, comp_ev, ev_inj]; simp [ht, ← hc])
  rw [comp_ev, ev_inj] at h₁
  have := (Stalk.lift (etale_coef O) su' (Int.castRingHom _) (r.comp (algebraMap O R)) (RingHom.ext_int _ _)).unique
    (y₁ := RingHom.comp e (algebraMap O R)) (y₂ := MvPowerSeries.C) ⟨RingHom.ext_int _ _, by rw [← RingHom.comp_assoc, h₂]⟩
    ⟨RingHom.ext_int _ _, RingHom.ext (by simp)⟩
  exact ⟨.ofRingEquiv (f := e) fun a => congr($this a), fun i => (h₁ (.inl i)).trans (by simp)⟩

end Sheet

namespace Theory.UpTo
variable {Th : Theory E O} (P : Th.UpTo S) {x : Pt O (S.Tor (n + 1)) R}
include P

theorem exists_gens {s : ℕ} {b : Fin s → S.H} (hb : IsUBasis S b) (h : S.Near x) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → R), Fintype.card ι = (n + 1) * s + n ∧ Th.sheet x = (tors O _).map x ⊔ .span (.range f) := by
  induction n generalizing R with
  | zero => exact ⟨Fin s, inferInstance, _, by simp, (P.one x h).2.1.trans (hb.map_globalCharacterIdeal_sup_torsion x 0)⟩
  | succ n ih =>
    obtain ⟨B, _, _, y, g, rfl, -, c, -⟩ := h.exists_along
    have := c.noetherian
    obtain ⟨κ, _, f, card, e⟩ := ih c.near.trunc
    obtain ⟨θ, hθ⟩ := (P.atLevel n).exists_katz _ c.near.trunc.seed
    obtain ⟨a, -, ha⟩ := exists_isT P.hasSplitArtinAndInjectiveUnits₂ c.near.seed (Fin.last _)
    obtain ⟨ι, _, f', card', e'⟩ := Sheet.exists_gens (le_sup_right.trans (P.le_sheet c.near)) (P.sheet_ne_top c.near)
      (map_globalCharacterIdeal_le_iff.1 (c.near.map_globalCharacterIdeal_le_of_near _) a ha.1) (P.mem_of_last_mul_mem c.near c.flat ha)
      (Sum.elim f (Sum.elim (fun k => (y.chr (S.emb (Fin.last _) (b k)) : B) - 1) ![aug B _ (θ.L y), S.int (θ.L y) F.dε])) (by
        refine .trans (le_antisymm (sup_le_sup_left ((Ideal.span_singleton_le_iff_mem _).2 (map_globalCharacterIdeal_le_iff.1 le_rfl a ha.1)) _)
          (sup_le le_sup_left (P.map_IU_last_le_sup_span c.near ha))) ?_
        rw [P.sheet_sup_globalCharacterIdeal_eq c.near hθ le_rfl, e, hb.map_globalCharacterIdeal_sup_torsion, Set.Sum.elim_range, Set.Sum.elim_range, Ideal.span_union, Ideal.span_union,
          Matrix.range_cons_cons_empty]
        have key {a b c d e : Ideal B} (h : a ≤ c) : a ⊔ b ⊔ (c ⊔ d) ⊔ e = c ⊔ (b ⊔ (d ⊔ e)) := by
          rw [sup_sup_sup_comm, sup_of_le_right h, sup_assoc, sup_assoc]
        exact key (map_tors_trunc y))
    refine ⟨ι, ‹_›, g ∘ f', ?_, by rw [P.sheet_map c.near h, e', Ideal.map_sup, map_pt, Ideal.map_span, Set.range_comp]⟩
    simp only [card', card, Fintype.card_sum, Fintype.card_fin, add_mul]; omega

variable {a : Fin n → S.H}

theorem exists_coord (h : S.IsChart x) (ha : ∀ j, S.IsChartUnit x.centre j.succ (a j)) :
    ∃ (m : ℕ) (y : Fin m → R ⧸ Th.sheet x), m + 2 * n = (n + 1) * Module.finrank ℤ_[p] (S.homs ℤ_[p]) ∧
      IsCoord p (Sum.elim (fun j => Ideal.Quotient.mk _ ((x.chr (S.emb j.succ (a j)) : R) - 1)) y) := by
  obtain ⟨s, b, hb⟩ := exists_uBasis P.hasSplitArtinAndInjectiveUnits₂
  obtain ⟨ι, _, f, card, e⟩ := P.exists_gens hb h.near
  obtain ⟨m, y, hm, hy⟩ := hb.exists_coord P.hasSplitArtinAndInjectiveUnits₂ h (f := Sum.elim f fun j => (x.chr (S.emb j.succ (a j)) : R) - 1)
    (Sum.rec (fun i => le_maximalIdeal (P.sheet_ne_top h.near) (e.ge (Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩))))
      fun j => map_globalCharacterIdeal_le_iff.1 (h.near.map_globalCharacterIdeal_le_of_near _) _ (ha j).1) (by simp [card]; omega) (by
      rw [Set.Sum.elim_range, Ideal.span_union, ← sup_assoc, ← e, Ideal.map_sup, Ideal.map_iSup]
      have k (i) := (P.map_globalCharacterIdeal_le_sheet_sup h.near ha i).trans (sup_le_sup_left (Ideal.span_mono (Set.image_subset_range _ _)) _)
      exact sup_le (iSup_le k) ((P.sheet_le_iff h.near k).1 le_sup_left).2)
  have key {T X : Ideal R} (e : X = T ⊔ .span (.range f)) {t : Fin n → R} {y : Fin m → R ⧸ T}
      (h : IsCoord p (Sum.elim (Ideal.Quotient.mk T ∘ Sum.elim f t) y)) : ∃ y : Fin m → R ⧸ X, IsCoord p (Sum.elim (fun j => Ideal.Quotient.mk X (t j)) y) := by
    subst e
    have := (h.reindex (Equiv.sumAssoc ..).symm (v := Sum.elim (Ideal.Quotient.mk T ∘ f) (Sum.elim (Ideal.Quotient.mk T ∘ t) y))
      (by rintro (_ | _ | _) <;> rfl)).quotient (q := DoubleQuot.quotLeftToQuotSup T (.span (.range f))) (Ideal.Quotient.factor_surjective le_sup_left)
      (by rw [DoubleQuot.ker_quotLeftToQuotSup, Ideal.map_span, Set.range_comp])
    exact ⟨DoubleQuot.quotLeftToQuotSup T _ ∘ y, this.reindex (.refl _) (by rintro (_ | _) <;> rfl)⟩
  obtain ⟨y, hy⟩ := key e hy
  exact ⟨m, y, hm, hy⟩

theorem regular (h : S.IsChart x) (ha : ∀ j, S.IsChartUnit x.centre j.succ (a j)) (s : Set (Fin (n + 1))) :
    letI t : Fin (n + 1) → R := Fin.cons (p : R) fun j => (x.chr (S.emb j.succ (a j)) : R) - 1
    IsRegularLocalRing (R ⧸ Th.sheet x ⊔ Ideal.span (t '' s)) ∧ ∀ i ∉ s, t i ∉ Th.sheet x ⊔ Ideal.span (t '' s) ⊔ maximalIdeal R ^ 2 := by
  obtain ⟨m, y, -, hy⟩ := P.exists_coord h ha
  have := h.noetherian
  have := h.isFFinite
  have := h.near.pComplete
  exact hy.regular_sup (P.sheet_ne_top h.near) (PComplete.mem_maximalIdeal p R) (fun j => map_globalCharacterIdeal_le_iff.1 (h.near.map_globalCharacterIdeal_le_of_near _) _ (ha j).1) s

theorem isPrime_sup (h : S.IsChart x) (ha : ∀ j, S.IsChartUnit x.centre j.succ (a j)) (s : Set (Fin (n + 1))) :
    letI t : Fin (n + 1) → R := Fin.cons (p : R) fun j => (x.chr (S.emb j.succ (a j)) : R) - 1
    (Th.sheet x ⊔ Ideal.span (t '' s)).IsPrime ∧ ∀ i ∉ s, t i ∉ Th.sheet x ⊔ Ideal.span (t '' s) :=
  have ⟨_, k⟩ := P.regular h ha s
  ⟨(Ideal.Quotient.isDomain_iff_prime _).1 (RegularLocalRings.isDomain _), fun i hi m => k i hi (Ideal.mem_sup_left m)⟩

theorem mem_of_mul_mem [IsNoetherianRing R] (h : S.Near x) (hf : x.Flat) (ha : ∀ j, S.IsChartUnit x.centre j.succ (a j)) (s : Set (Fin (n + 1))) :
    letI t : Fin (n + 1) → R := Fin.cons (p : R) fun j => (x.chr (S.emb j.succ (a j)) : R) - 1
    ∀ i ∉ s, ∀ r, t i * r ∈ Th.sheet x ⊔ Ideal.span (t '' s) → r ∈ Th.sheet x ⊔ Ideal.span (t '' s) := by
  obtain ⟨t, ht⟩ : ∃ t : Fin (n + 1) → S.𝔸 O (n + 1), ∀ {R : Type} [CommRing R] (x : Pt O (S.Tor (n + 1)) R),
      (Fin.cons (p : R) fun j => (x.chr (S.emb j.succ (a j)) : R) - 1) = fun i => x (t i) :=
    ⟨Fin.cons p fun j => of O (S.emb j.succ (a j)) - 1, fun x => funext <| Fin.cases (map_natCast x p).symm fun j => by
      rw [Fin.cons_succ, Fin.cons_succ, x.map_sub, x.map_one]; rfl⟩
  obtain ⟨B, _, _, y, g, rfl, e, c, al⟩ := h.exists_along
  have k := P.isPrime_sup (a := a) c (by rwa [← e]) s
  rw [ht] at k ⊢
  simp only [Pt.map_apply]
  rw [P.sheet_map c.near h, ← Set.image_image g, ← Ideal.map_span, ← Ideal.map_sup]
  exact fun i hi r => al.mem_of_mul_mem hf
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top ((map_pt ..).ge.trans (Ideal.map_le_iff_le_comap.2 h.seed.eis_le)))
    fun b hb => (k.1.mem_or_mem hb).resolve_left (k.2 i hi)

theorem isPrime (h : S.IsChart x) : (Th.sheet x).IsPrime ∧ (p : R) ∉ Th.sheet x ∧ (Th.sheet x ⊔ Ideal.span {(p : R)}).IsPrime := by
  choose a _ ha using fun j : Fin n => exists_isT P.hasSplitArtinAndInjectiveUnits₂ h.near.seed j.succ
  have k := P.isPrime_sup h ha ∅
  rw [Set.image_empty, Ideal.span_empty, sup_bot_eq] at k
  exact ⟨k.1, k.2 0 id, by simpa only [Set.image_singleton, Fin.cons_zero] using (P.isPrime_sup h ha {0}).1⟩

theorem comap_sheet (h : S.IsChart x) {g : R →+* R'} (hg : g.Flat) (h' : S.Near (x.map g)) : (Th.sheet (x.map g)).comap g = Th.sheet x := by
  have := P.sheet_ne_top h'
  rw [P.sheet_map h.near h'] at this ⊢
  exact comap_map_of_flat hg (P.isPrime h).1 this

theorem not_famIdeal_le (h : S.IsChart x) {𝔱} (ht : S.IsSeedPt 𝔱) (le : 𝔱 ≤ x.centre) (hr : S.IsRegularPt 𝔱) {I} (hI : S.IsFamily I) :
    ¬ (S.famIdeal O I).map x ≤ Th.sheet x ⊔ Ideal.span {(p : R)} := fun k => by
  have const := hr I hI <| (Ideal.map_le_iff_le_comap.1 (k.trans (sup_le (P.sheet_le_seed h.near ht le)
    ((Ideal.span_singleton_le_iff_mem _).2 (map_natCast x p ▸ Ideal.mem_map_of_mem x (ht.eis_le p_mem_eis)))))).trans
    (comap_map_of_flat h.flat ht.prime (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top (Ideal.map_le_iff_le_comap.2 le))).le
  obtain ⟨w, hw, -⟩ := P.large.witness
  have v : S.primes := ⟨F.prime w, S.prime_mem_primes.2 (S.isLevel.pPlaces_subset (E.P_subset hw))⟩
  obtain ⟨I, rfl⟩ : ∃ J, I = fun _ => J := ⟨_, funext (const · v)⟩
  choose a _ ha using fun j : Fin n => exists_isT P.hasSplitArtinAndInjectiveUnits₂ h.near.seed j.succ
  have key (J : Finset (Fin (n + 1))) (ne : J.Nonempty) (z : 0 ∉ J)
      (m : ∀ b ∈ S.U, (x.chr fun i => if i ∈ J then b else 1 : R) - 1 ∈ Th.sheet x ⊔ Ideal.span {(p : R)}) : False := by
    obtain ⟨j, hj, min⟩ := J.exists_min_image id ne
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (ne_of_mem_of_not_mem hj z)
    suffices ∀ K : Ideal R, Th.sheet x ≤ K → (p : R) ∈ K → (∀ l ≠ j, (x.chr (S.emb l.succ (a l)) : R) - 1 ∈ K) → (x.chr (S.emb j.succ (a j)) : R) - 1 ∈ K from
      (P.isPrime_sup h ha {j.succ}ᶜ).2 j.succ (fun h => h rfl) (this _ le_sup_left (Ideal.mem_sup_right (Ideal.subset_span ⟨0, j.succ_ne_zero.symm, rfl⟩))
        fun l hl => Ideal.mem_sup_right (Ideal.subset_span ⟨l.succ, (Fin.succ_injective _).ne hl, rfl⟩))
    intro K h₁ h₂ h₃
    have e := Ideal.Quotient.eq.2 (sup_le h₁ ((Ideal.span_singleton_le_iff_mem _).2 h₂) (m _ (ha j).1))
    have pr : (fun i => if i ∈ J then a j else 1) = ∏ i ∈ J, S.emb i (a j) := funext fun i => by simp [emb_apply]
    rw [pr, map_prod, Units.coe_prod, map_prod, Finset.prod_eq_single_of_mem _ hj] at e
    · exact Ideal.Quotient.eq.1 e
    · exact fun i hi ne => Ideal.Quotient.eq.2 <| map_globalCharacterIdeal_le_iff.1 (P.map_IU_le_of_chr_sub_one_mem h.near ha i h₁ fun l hl => h₃ l fun e => ne (le_antisymm (e ▸ hl) (min i hi))) _ (ha j).1
  have m : ∀ b ∈ S.U, (x.chr fun i => if i ∈ I then b else 1 : R) - 1 ∈ Th.sheet x ⊔ Ideal.span {(p : R)} := fun b hb =>
    k ((x.map_augIdeal _).ge (Ideal.subset_span ⟨_, ⟨b, hb, S.torusElementOfFamily_const I b⟩, rfl⟩))
  obtain ⟨r, h₀, h₁, c⟩ := hI
  obtain rfl : I.card = r := c v
  refine key I (Finset.card_pos.1 h₀) (fun z => key Iᶜ (Finset.card_pos.1 (by simpa [Finset.card_compl] using h₁)) (by simpa) fun b hb => ?_) m
  have e := Ideal.Quotient.eq.2 (Ideal.mem_sup_left (T := .span {(p : R)}) (P.le_sheet h.near (Ideal.mem_sup_left ((P.atLevel n).central x h.near b hb))))
  have pr : (fun _ => b : S.Tor (n + 1)) = (fun i => if i ∈ I then b else 1) * fun i => if i ∈ Iᶜ then b else 1 :=
    funext fun i => by by_cases h : i ∈ I <;> simp [h]
  rw [pr, map_mul, Units.val_mul, map_mul, Ideal.Quotient.eq.2 (m b hb), ← map_mul, one_mul] at e
  exact Ideal.Quotient.eq.1 e

theorem exists_lift (h : Th.IsPointOfSheet x) (ha : ∀ j, S.IsChartUnit x.centre j.succ (a j)) [CA.IsCNL R'] {g : R' →+* R} (hg : Function.Surjective g)
    (t : Fin n → R') (ht : ∀ j, g (t j) = x.chr (S.emb j.succ (a j)) - 1) :
    ∃ x' : Pt O (S.Tor (n + 1)) R', Th.IsPointOfSheet x' ∧ x'.map g = x ∧ ∀ j, t j = x'.chr (S.emb j.succ (a j)) - 1 := by
  have := CA.isCNL_of_surjective_of_nontrivial g hg
  have := IsLocalHom.of_surjective g hg
  have := h.near.pComplete
  have := IsCoord.charP_residue (PComplete.mem_maximalIdeal p R)
  obtain ⟨B, _, _, y, φ, rfl, e, c, -⟩ := h.near.exists_along
  obtain ⟨m, u, -, hu⟩ := P.exists_coord (a := a) c (by rwa [← e])
  have key {A : Type} [CommRing A] {τ : Fin n → A} {u : Fin m → A} (hu : IsCoord p (Sum.elim τ u)) (φ : A →+* R) (ht : ∀ j, g (t j) = φ (τ j)) :
      ∃ ψ : A →+* R', g.comp ψ = φ ∧ ∀ j, ψ (τ j) = t j := by
    choose v hv using fun i => hg (φ (u i))
    have k : ∀ i, g (Sum.elim t v i) = φ (Sum.elim τ u i) := Sum.rec ht hv
    obtain ⟨ψ, ⟨h₁, h₂⟩, -⟩ := hu.lift (π := (residue R).comp g) (residue_surjective.comp hg) (Sum.elim t v) ((residue R).comp φ)
      fun i => congrArg (residue R) (k i).symm
    exact ⟨ψ, (hu.lift residue_surjective (φ ∘ Sum.elim τ u) ((residue R).comp φ) fun _ => rfl).unique ⟨fun i => (congrArg g (h₁ i)).trans (k i), h₂⟩
      ⟨fun _ => rfl, rfl⟩, fun j => h₁ (.inl j)⟩
  obtain ⟨ψ, h₁, h₂⟩ := key hu (Ideal.Quotient.lift _ φ ((Ideal.map_eq_bot_iff_le_ker φ).1 ((P.sheet_map c.near h.near).symm.trans h.eq_bot)))
    fun j => (ht j).trans (((φ.map_sub _ 1).trans (by rw [map_one]; rfl)).symm)
  have eq : (y.map (ψ.comp (Ideal.Quotient.mk _))).map g = y.map φ := RingHom.ext fun μ => congr($h₁ (Ideal.Quotient.mk _ (y μ)))
  have near : S.Near (y.map (ψ.comp (Ideal.Quotient.mk _))) := .of_complete (by rw [← Pt.centre_map _ g, eq]; exact h.near.seed)
  exact ⟨_, ⟨near, by rw [P.sheet_map c.near near, ← Ideal.map_map, Ideal.map_quotient_self, Ideal.map_bot]⟩, eq,
    fun j => by rw [← h₂, map_sub, map_sub, map_one, map_one]; rfl⟩

theorem tanDim_eq (h : S.IsChart x) {K : Type} [Field K] [CharP K p] (z : R ⧸ Th.sheet x →+* K) :
    tanDim z + n = (n + 1) * Module.finrank ℤ_[p] (S.homs ℤ_[p]) := by
  choose a _ ha using fun j : Fin n => exists_isT P.hasSplitArtinAndInjectiveUnits₂ h.near.seed j.succ
  obtain ⟨m, y, hm, hy⟩ := P.exists_coord h ha
  rw [hy.tanDim_eq, ← hm, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega

theorem exists_powerSeries (h : S.IsChart x) [CA.IsCNL R] (ha : ∀ j, S.IsChartUnit x.centre j.succ (a j)) (W : Type) [CommRing W] [IsCoef p W]
    [Algebra W R] (hW : Function.Surjective ((residue R).comp (algebraMap W R))) :
    ∃ (m : ℕ) (e : (R ⧸ Th.sheet x) ≃ₐ[W] MvPowerSeries (Fin n ⊕ Fin m) W), m + 2 * n = (n + 1) * Module.finrank ℤ_[p] (S.homs ℤ_[p]) ∧
      ∀ j, e (Ideal.Quotient.mk _ (x.chr (S.emb j.succ (a j)) - 1)) = .X (.inl j) := by
  obtain ⟨m, y, hm, hy⟩ := P.exists_coord h ha
  have ne := P.sheet_ne_top h.near
  have := Ideal.Quotient.nontrivial_iff.2 ne
  have := CA.isCNL_of_surjective_of_nontrivial _ (Ideal.Quotient.mk_surjective (I := Th.sheet x))
  have := this.isLocalRing
  have := h.near.pComplete
  have := IsCoord.charP_residue (PComplete.mem_maximalIdeal p R)
  obtain ⟨e, he⟩ := hy.exists_series (O := W) (Ideal.Quotient.lift _ (residue R) fun r hr => (residue_eq_zero_iff r).2 (le_maximalIdeal ne hr)) hW
    fun j => (residue_eq_zero_iff _).2 (map_globalCharacterIdeal_le_iff.1 (h.near.map_globalCharacterIdeal_le_of_near _) _ (ha j).1)
  exact ⟨m, e, hm, he⟩

end Theory.UpTo
end ArtinAllFields
