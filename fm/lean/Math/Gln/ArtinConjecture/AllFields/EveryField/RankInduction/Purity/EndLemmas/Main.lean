import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.EndLemmas.WeierstrassDivision
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.EndLemmas.Numberings
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
noncomputable section
open scoped Classical ArtinAllFields.EF.RankInduction₂.Rep
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.EndLemmas
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Function Polynomial
open Ideal.Quotient (mkₐ)
variable {p : ℕ} [Fact p.Prime] {O B σ τ : Type} [CommRing O] [IsScal p O] [CommRing B] {D : Setting p} {n m : ℕ} {S : D.K.Lev} {C : Cut n}

variable (O m S) in
def lev : Ser O (PCo D.K m ⊕ TamePrimeOfLevel S ⊕ TamePrimeOfLevel S) →ₐ[O] 𝕋 O D.K m := seriesRename O (Sum.elim .par (Sum.elim (fun v => .η v.1 0) fun v => .a v.1 0))

theorem one_range (dp : S.IsDeep) [IsCNL B] [Algebra O B] (f : 𝕋 O D.K m →ₐ[O] B) [IsLocalHom f] {χ} (h : IsOne S ((uT O D.K m).map f) χ) (a) :
    (χ a).1 ∈ (f.comp (lev O m S)).range := by
  have := Rep.local_comp f (lev O m S)
  obtain ⟨g, mem, rfl⟩ := S.exists_prod_loc a
  rw [map_prod, Units.coe_prod]
  refine prod_mem fun v _ => ?_
  by_cases w : Wild v.1
  · let x : Dec v.1 := ⟨⟨g v, (mem v).2⟩, (mem v).1⟩
    exact ⟨1 + Ser.X O (.inl (.δ ⟨v, w⟩ x 0)), .trans (by simp [lev, uT, Dat.of, Par.of]) (h.wild ⟨v, w⟩ x).symm⟩
  let u : TamePrimeOfLevel S := ⟨⟨v, w⟩, v.2⟩
  exact deep_range (u.deep dp) _ h.small ⟨1 - Ser.X O (.inr (.inr u)), .trans (by simp [lev, uT, Dat.of]) (h.φ u).symm⟩
    ⟨1 + Ser.X O (.inr (.inl u)), .trans (by simp [lev, uT, Dat.of]) (h.τ u).symm⟩ _

theorem one_univ (e : m = 0) (ne : hecke (Cond.all O m {} S) ≠ ⊤) : ∃ (L : Type) (_ : CommRing L) (_ : Algebra O L) (_ : IsCNL L) (d : 𝕋 O D.K m →ₐ[O] L) (χ : _),
    IsLocalHom d ∧ (∀ {x y}, d x = d y → x - y ∈ hecke (Cond.all O m {} S)) ∧ IsOne S ((uT O D.K m).map d) χ ∧
    (Surjective S.art → ∀ v i, (∃ a, (χ a).1 = 1 - d (Ser.X O (.a v i))) ∧ ∃ a, (χ a).1 = 1 + d (Ser.X O (.η v i))) := by
  subst e
  have ne : Cond.all O 0 {} S ≠ ⊤ := fun h => ne (by rw [h]; rfl)
  obtain ⟨c, l, χ, -, nb, q, t⟩ := exists_diag ne le_rfl (·.elim0)
  refine ⟨_, _, _, c, _, _, l, fun h => Ideal.mem_comap.2 (by rw [map_sub]; exact Ideal.Quotient.eq.1 h), isOne nb, fun su v i => ?_⟩
  obtain rfl := Fin.eq_zero i
  have k := one_val (x := fun i => (χ i (S.toCl (frob v.1))).1) (q v) (t v 0)
  exact ⟨(su _).imp fun _ h => (congrArg (fun c => (χ 0 c).1) h).trans k.1, (su _).imp fun _ h => (congrArg (fun c => (χ 0 c).1) h).trans k.2⟩

theorem exists_one (e : m = 0) (dp : S.IsDeep) [Nontrivial B] (f : 𝕋 O D.K m →+* B) (l : IsLocalHom f) (le : hecke (Cond.all O m {} S) ≤ RingHom.ker f) :
    ∃ χ, IsOne S ((uT O D.K m).map f) χ := by
  obtain ⟨L, _, _, _, d, χ, _, eq, o, -⟩ := one_univ e (ne_top_of_le_ne_top (RingHom.ker_ne_top f) le)
  have (a : S.H) : ∃ z, d z = χ a := let ⟨_, h⟩ := one_range dp d o a; ⟨_, h⟩
  choose z hz using this
  have k {a} (y) (h : (χ a).1 = d y) : f (z a) = f y := (RingHom.sub_mem_ker_iff f).1 (le (eq ((hz a).trans h)))
  have one {a} (h : χ a = 1) : f (z a) = 1 := (k 1 (by simp [h])).trans f.map_one
  refine ⟨MonoidHom.toHomUnits ⟨⟨fun a => f (z a), one χ.map_one⟩, fun a b => (k (z a * z b) (by simp [hz])).trans (f.map_mul ..)⟩, fun a u => o.small a ?_,
    fun a h => Units.ext (one (o.glob a h)), fun v g => k _ (o.wild v g), fun v => (k (1 - (uT O D.K m).a v.1 0) (by simpa using o.φ v)).trans (by simp),
    fun v => (k (1 + (uT O D.K m).η v.1 0) (by simpa using o.τ v)).trans (by simp)⟩
  simpa [hz] using (l.1 (z a - 1) (by rw [map_sub, map_one]; exact u)).map d

theorem lev_onto (e : m = 0) (dp : S.IsDeep) (hS : S.Large) (a) : ∃ z, lev O m S z - Ser.X O a ∈ hecke (Cond.all O m {} S) := by
  by_cases ne : hecke (Cond.all O m {} S) = ⊤
  · exact ⟨0, ne.ge trivial⟩
  obtain ⟨L, _, _, _, d, χ, _, eq, o, k⟩ := one_univ e ne
  specialize k ((BaseChange₃.hypU_of_full hS.toFull).split.elim fun s e c => ⟨s c, e c⟩)
  suffices d (Ser.X O a) ∈ (d.comp (lev O m S)).range from this.imp fun _ => eq
  obtain a | ⟨v, i⟩ | ⟨v, i⟩ := a
  · exact ⟨Ser.X O (.inl a), by simp [lev]⟩
  · obtain ⟨a, h⟩ := (k v i).2
    simpa only [h, add_sub_cancel_left] using sub_mem (one_range dp d o a) (one_mem _)
  · obtain ⟨a, h⟩ := (k v i).1
    simpa only [h, sub_sub_cancel] using sub_mem (one_mem _) (one_range dp d o a)

section
variable (f : C.𝕋₃ O D.K →+* B) (le : ends₃ O C S ≤ RingHom.ker f)
include le

theorem isSum : IsSum C ((uT O D.K n).map (f.comp (C.in₀ O _).toRingHom)) ((uT O D.K _).map (f.comp (C.in₁ O _).toRingHom))
    ((uT O D.K _).map (f.comp (C.in₂ O _).toRingHom)) := fun r h => by
  obtain ⟨s, k, rfl⟩ := Summands₂.eqn_lift C f (P := (uT O D.K n).map (C.in₀ O _)) (A := (uT O D.K _).map (C.in₁ O _)) (B := (uT O D.K _).map (C.in₂ O _)) h
  exact le (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span k)))

theorem ker₂ : hecke (Cond.all O C.k' {} S) ≤ RingHom.ker (f.comp (C.in₂ O _).toRingHom) :=
  fun _ h => le (Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_map_of_mem (C.in₂ O D.K) h))))
end

theorem coord_map_universalHeckeData (f : 𝕋 O D.K m →+* B) (a) : ((uT O D.K m).map f).co a = f (Ser.X O a) := by rw [Rep.dat_co_map, uT, Rep.dat_co_of]

include p in
theorem local_comp (f : Ser O τ →+* B) (l : IsLocalHom f) (g : Ser O σ →ₐ[O] Ser O τ) : IsLocalHom (f.comp g.toRingHom) := ⟨fun _ u => (l.1 _ u).of_map g _⟩

variable (O C) in
def root (v : TamePrimeOfLevel S) : C.𝕋₃ O D.K := -C.in₂ O _ (Ser.X O (.a v.1 0))

variable (e : C.k' = 0) (dp : S.IsDeep) (hS : S.Large)
include e

theorem is_root (f : C.𝕋₃ O D.K →+* B) (le : ends₃ O C S ≤ RingHom.ker f) (v : TamePrimeOfLevel S) :
    ((uT O D.K n).Q v.1).eval₂ (f.comp (C.in₀ O _).toRingHom) (f (root O C v)) = 0 := by
  rw [← eval_map, ← Summands₂.Q_map, root, map_neg]; exact (isSum f le).root e v.1

include dp hS

theorem generate [Algebra O B] (π : C.𝕋₃ O D.K →ₐ[O] B) (le : ends₃ O C S ≤ RingHom.ker π.toRingHom) (M : Subring B) (h₀ : ∀ z, π (C.in₀ O _ z) ∈ M)
    (hr : ∀ v : TamePrimeOfLevel S, π (root O C v) ∈ M) (y) : π y ∈ M := by
  obtain ⟨Φ, hΦ⟩ := AnalyticLocalRing.ex (O := O) (Sum.elim (fun a => C.in₀ O D.K (Ser.X O a)) (root O C (S := S))) (by
    rintro (a | v); exacts [Rep.X_mem (C.in₀ O D.K) a, neg_mem (Rep.X_mem (C.in₂ O D.K) _)])
  have c (z) : Φ (seriesRename O .inl z) = C.in₀ O _ z := AlgHom.congr_fun (Ser.hom_ext (Φ.comp (seriesRename O .inl)) (C.in₀ O D.K) (by simp [hΦ])) z
  have s := isSum _ le
  have m₀ (z) : π (C.in₀ O _ z) ∈ (π.comp Φ).range := ⟨_, congrArg π (c z)⟩
  have mr (v : TamePrimeOfLevel S) : -π (C.in₂ O _ (Ser.X O (.a v.1 0))) ∈ (π.comp Φ).range := ⟨Ser.X O (.inr v), by simp [hΦ, root]⟩
  have eq {x y} (h : x = y) (m : x ∈ (π.comp Φ).range) : y ∈ (π.comp Φ).range := h ▸ m
  have m₂ (a) : π (C.in₂ O _ (Ser.X O a)) ∈ (π.comp Φ).range := by
    obtain ⟨z, h⟩ := lev_onto (O := O) e dp hS a
    refine eq ((RingHom.sub_mem_ker_iff (π.toRingHom.comp (C.in₂ O D.K).toRingHom)).1 (ker₂ _ le h)) (mem_range π Φ ((C.in₂ O _).comp (lev O _ S)) (fun a => ?_) z)
    rw [AlgHom.comp_apply, lev, seriesRename_X]
    obtain (_ | ⟨v, g, i⟩) | v | v := a
    · refine eq (Eq.symm (ker₂ _ le (x := Ser.X O (.par .w)) (Ideal.mem_comap.2 ?_))) (zero_mem _)
      rw [show data O D.K C.k' (Ser.X O (.par .w)) = (uS O D.K C.k').w from congrArg (fun P : Dat D.K C.k' (𝒰 O D.K C.k') => P.w) (map_data (O := O))]
      exact Ideal.mem_sup_right (Ideal.subset_span Cond.Eqn.w)
    · have : π (C.in₂ O _ (1 + Ser.X O (.par (.δ v g i)))) ∈ (π.comp Φ).range := eq (sub_eq_zero.1 (s _ (.δ' v g i))) (m₀ _)
      exact eq (by simp) (sub_mem this (one_mem _))
    · refine eq (s.η e v.1) ?_
      simp only [poly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      exact sum_mem fun i _ => mul_mem (m₀ _) (pow_mem (mr v) _)
    · exact neg_mem_iff.1 (mr v)
  have m₁ (a) : π (C.in₁ O _ (Ser.X O a)) ∈ (π.comp Φ).range := by
    have := s.mem (π.comp Φ).range.toSubring
    simp only [coord_map_universalHeckeData] at this
    exact this (fun _ => m₀ _) m₂ a
  obtain ⟨z, (h : π (Φ z) = π y)⟩ := mem_range π Φ (.id O _) (by
    have k {σ : Type} (j : σ → TCo D.K n ⊕ TCo D.K C.k ⊕ TCo D.K C.k') (a) := eq (congrArg π (seriesRename_X j a))
    rintro (a | a | a)
    exacts [k .inl a (m₀ _), k (fun a => .inr (.inl a)) a (m₁ _), k (fun a => .inr (.inr a)) a (m₂ _)]) y
  rw [← h]
  refine weier M (π.comp Φ).toRingHom (fun v => TCo.a v.1) (by simpa [c] using h₀) (fun v => by simpa [hΦ] using hr v) (fun v => ?_) z
  simpa [hΦ, Dat.Q, poly, eval₂_finsetSum, uT, Dat.of] using is_root e _ le v

theorem adjoin_root [Algebra (𝕋 O D.K n) B] (π : C.𝕋₃ O D.K →+* B) (le : ends₃ O C S ≤ RingHom.ker π) (su : Surjective π)
    (al : algebraMap _ B = π.comp (C.in₀ O _).toRingHom) : Algebra.adjoin (𝕋 O D.K n) (.range fun v : TamePrimeOfLevel S => π (root O C v)) = ⊤ :=
  letI := (π.comp (algebraMap O _)).toAlgebra
  let M := Algebra.adjoin (𝕋 O D.K n) (.range fun v : TamePrimeOfLevel S => π (root O C v))
  Algebra.eq_top_iff.2 (su.forall.2 (generate e dp hS (⟨π, fun _ => rfl⟩ : _ →ₐ[O] B) le M.toSubring (fun z => by have := M.algebraMap_mem z; rwa [al] at this)
    fun v => Algebra.subset_adjoin ⟨v, rfl⟩))

theorem finite (π : C.𝕋₃ O D.K →+* B) (le : ends₃ O C S ≤ RingHom.ker π) (su : Surjective π) : (π.comp (C.in₀ O _).toRingHom).Finite := by
  let _ := (π.comp (C.in₀ O _).toRingHom).toAlgebra
  have := fg_adjoin_of_finite (R := 𝕋 O D.K n) (Set.finite_range fun v : TamePrimeOfLevel S => π (root O C v))
    (Set.forall_mem_range.2 fun v => ⟨_, (Summands₂.mon_Q (uT O D.K n) v.1).monic, is_root e π le v⟩)
  rw [adjoin_root e dp hS π le su rfl] at this
  exact ⟨this⟩

theorem not_interior {𝔯 : Ideal (C.𝕋₃ O D.K)} (q : 𝔯.IsPrime) (l : ends₃ O C S ≤ 𝔯) (N : IsNoetherianRing (𝕋 O D.K n ⧸ 𝔯.comap (C.in₀ O _))) :
    ¬ Interior S (𝔯.comap (C.in₀ O _)) := fun int => by
  let π := Ideal.Quotient.mk 𝔯
  have : IsNoetherianRing (_ ⧸ 𝔯) := by
    let i : 𝕋 O D.K n ⧸ 𝔯.comap (C.in₀ O _) →+* _ ⧸ 𝔯 := Ideal.quotientMap 𝔯 (C.in₀ O D.K).toRingHom le_rfl
    have : i.Finite := .of_comp_finite (f := Ideal.Quotient.mk _) (finite e dp hS π (l.trans Ideal.mk_ker.ge) Ideal.Quotient.mk_surjective)
    algebraize [i]
    exact .of_finite (𝕋 O D.K n ⧸ 𝔯.comap (C.in₀ O _)) _
  have := Ser.isCompleteNoetherianLocal_series_quotient q.ne_top
  have := Fact.mk q.ne_top
  obtain ⟨L, _, _, _, j, x, lj, inj, sp⟩ := exists_split (fun v : TamePrimeOfLevel S => ((uT O D.K n).map (π.comp (C.in₀ O _).toRingHom)).Q v.1) (fun _ => (Summands₂.mon_Q ..).monic)
    fun _ => natDegree_eq_of_degree_eq_some (Summands₂.mon_Q ..).degree
  obtain ⟨f, lf, ker, sp⟩ : ∃ f : C.𝕋₃ O D.K →+* L, IsLocalHom f ∧ RingHom.ker f = 𝔯 ∧
      ∀ v : TamePrimeOfLevel S, ((uT O D.K n).map (f.comp (C.in₀ O _).toRingHom)).Q v.1 = ∏ i, (X - Polynomial.C (x v i)) :=
    ⟨j.comp π, inferInstance, (RingHom.ker_comp_of_injective π inj).trans Ideal.mk_ker, fun v => by rw [← sp, ← Summands₂.Q_map]; rfl⟩
  have le := l.trans ker.ge
  obtain ⟨δ, nb, hx⟩ := exists_numbers dp _ (local_comp f lf (C.in₀ O D.K)) (fun _ h => le (Ideal.mem_sup_right (Ideal.mem_map_of_mem (C.in₀ O D.K) h))) x sp
  obtain ⟨χ, o⟩ := exists_one e dp _ (local_comp f lf _) (ker₂ f le)
  have r (v : TamePrimeOfLevel S) := (isSum f le).root e v.1
  simp only [sp, eval_prod, Finset.prod_eq_zero_iff, eval_sub, eval_X, eval_C, sub_eq_zero] at r
  choose i _ hi using r
  obtain ⟨I, h, -⟩ := (isSum f le).contributes e dp (p_mem f lf) nb o i fun v => (hi v).trans (hx v _).symm
  exact int L _ δ (local_comp f lf _) (fun _ h => ker.le h) nb I h

theorem onto {𝔰 : Ideal (𝒰 O D.K n)} (q : 𝔰.IsPrime) {𝔠 : Cond D.K} (l : 𝔠.all O n S ≤ 𝔰) (t : ∀ j : Fin n, j.1 ∈ 𝔠.zero)
    (H : ∀ I, S.IsFamily I → (∀ a ∈ S.U, diagChr S 𝔰 (S.torusElementOfFamily I a) = 1) → ∃ J, ∀ v, I v = J) :
    ∃ u ∉ hecke 𝔰, ∀ r, ∃ a, C.in₀ O D.K u * r - C.in₀ O D.K a ∈ ends₃ O C S := by
  obtain ⟨L, _, _, _, _, d, δ, ld, res, ker, nb, H⟩ : ∃ (L : Type) (_ : CommRing L) (_ : Algebra O L) (_ : IsCNL L) (_ : IsDomain L) (d : 𝕋 O D.K n →ₐ[O] L) (δ : _),
      IsLocalHom d ∧ (∀ b, ∃ c, b - algebraMap O L c ∈ maximalIdeal L) ∧ (∀ u ∈ hecke 𝔰, d u = 0) ∧ Numbers S ((uT O D.K n).map d) δ ∧
      ∀ I, S.Contributes (fun a => ∏ i, δ i (a i)) I → ∃ J, ∀ v, I v = J := by
    obtain ⟨c, ld, χ, val, nb, -⟩ := exists_diag q.ne_top l t
    have := Fact.mk q.ne_top
    refine ⟨_, _, _, c, inferInstance, _, _, ld, Ideal.Quotient.mk_surjective.forall.2 fun r => ⟨_, map_nonunit (Ideal.Quotient.mk 𝔰) _ (Ser.sub_const_mem_max r)⟩,
      fun _ h => Ideal.Quotient.eq_zero_iff_mem.2 h, nb, fun I h => H I h.1 fun a u => .trans ?_ (congrArg Units.val (h.2 a u))⟩
    simp only [diagChr, map_prod, ← val, S.toCl_out, Units.coe_prod]; rfl
  obtain ⟨Q, _, π, su, k⟩ : ∃ (Q : Type) (_ : CommRing Q) (π : C.𝕋₃ O D.K →+* Q), Surjective π ∧ RingHom.ker π = ends₃ O C S :=
    ⟨_, inferInstance, Ideal.Quotient.mk (ends₃ O C S), Ideal.Quotient.mk_surjective, Ideal.mk_ker⟩
  let _ := (π.comp (C.in₀ O _).toRingHom).toAlgebra
  let _ := d.toRingHom.toAlgebra
  have : Module.Finite (𝕋 O D.K n) Q := finite e dp hS π k.ge su
  refine (exists_onto (B := L) _ (adjoin_root e dp hS π k.ge su rfl) (fun v => (uT O D.K n).Q v.1) _ (is_root e π k.ge)
    (fun v => (Summands₂.Q_map ..).symm.trans (nb.roots v.1 v.2)) (sh C.c' (0 : Fin (C.k' + 1))) fun ψ i hi v => ?_).imp fun u h =>
      ⟨mt (ker u) h.1, fun r => (h.2 (π r)).imp fun a h => k.le ((RingHom.sub_mem_ker_iff π).2 ((map_mul ..).trans h.symm))⟩
  let f : C.𝕋₃ O D.K →ₐ[O] L := ⟨ψ.toRingHom.comp π, fun c => by rw [← (C.in₀ O D.K).commutes]; exact (ψ.commutes _).trans (d.commutes c)⟩
  have : IsLocalHom (algebraMap O L) := ⟨fun c u => (AnalyticLocalRing.loc (B := 𝕋 O D.K n)).1 c (ld.1 _ (by rwa [d.commutes]))⟩
  have lf : IsLocalHom f.toRingHom := ⟨(Ser.isLocalHom_of_res f res).1⟩
  have le : ends₃ O C S ≤ RingHom.ker f.toRingHom := fun x h => (congrArg ψ (k.ge h)).trans (map_zero ψ)
  obtain ⟨χ, o⟩ := exists_one e dp _ (local_comp _ lf _) (ker₂ _ le)
  have s := isSum _ le
  rw [show f.toRingHom.comp (C.in₀ O D.K).toRingHom = d.toRingHom from RingHom.ext ψ.commutes] at s
  obtain ⟨I, h, a, b⟩ := s.contributes e dp (p_mem _ lf) nb o i fun v => (map_neg f _).symm.trans (hi v)
  obtain ⟨J, c⟩ := H I h
  obtain ⟨w, m, -⟩ := hS.witness
  have w : Wild (D.K.prime w) := mem_wildLev.1 ((wildLev D.K).prime_mem_primes.2 (D.E.P_subset m))
  exact Finset.singleton_injective (by rw [← b v, ← a ⟨_, w.mem S⟩ w, c, c])

end ArtinAllFields.EF.RankInduction₂.Purity₃.EndLemmas
