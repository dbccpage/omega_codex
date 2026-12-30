import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.EdgeLemmas.SiteDefs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Clear
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CorrespondenceLoci
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SummandsAndTwists
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.Diagonal
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Word
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.EdgeLemmas
open CategoryTheory IsLocalRing Gal Filter ArtinSoluble.CA
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W W₀ R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing W₀] [Algebra ℤ_[p] W₀] [IsCoef p W₀] [Algebra W₀ W] [CommRing R]
  {D : Setting p} {A : D.Cls} {n b : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D} {𝒪 : OrdTh D.E W₀} {𝔶 𝔰 𝔦 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n} {ν : NumberedSplittingAlgebra (𝔱.fr n S)}

theorem stalk_map {G : Type} [CommRing G] [IsCNL G] [FFinite p G] {I J : Ideal R} [IsNoetherianRing (R ⧸ I)] [FFinite p (R ⧸ I)] {f : R ⧸ I →+* G} (et : PEtale p f)
    (hp : (p : G) ∈ maximalIdeal G) (l : I ≤ J) {u} (e : f.comp (Ideal.Quotient.mk I) = u) (r : RegAt J ((maximalIdeal G).comap u)) (le : J ≤ (maximalIdeal G).comap u) :
    IsRegularLocalRing (G ⧸ J.map u) ∧ (J.map u).comap u = EF.sat J ((maximalIdeal G).comap u) := by
  obtain ⟨Λ, _, _, _, _, φ, ψ, g, et, rfl⟩ : ∃ (Λ : Type) (_ : CommRing Λ) (_ : IsLocalRing Λ) (_ : IsNoetherianRing Λ) (_ : FFinite p Λ) (φ : R →+* Λ) (ψ : Λ →+* G),
      LocalRingUniversalProperty.IsGerm I ((maximalIdeal G).comap u) φ ∧ PEtale p ψ ∧ ψ.comp φ = u := by
    subst e
    let P := (maximalIdeal G).comap f
    obtain ⟨ψ, e⟩ : ∃ ψ : Localization.AtPrime P →+* G, ψ.comp (algebraMap _ _) = f := ⟨IsLocalization.lift (M := P.primeCompl) (g := f) fun y => not_not.1 y.2, IsLocalization.lift_comp _⟩
    refine ⟨Localization.AtPrime P, _, inferInstance, inferInstance, inferInstance, (algebraMap (R ⧸ I) _).comp (Ideal.Quotient.mk I), ψ,
      ⟨inferInstance, IsLocalization.AtPrime.isUnit_to_map_iff _ P _, fun x => ?_, fun {r} => ?_⟩, .of_comp (e.symm ▸ et) (Stalk.etale_loc P.primeCompl), by rw [← RingHom.comp_assoc, e]⟩
    · obtain ⟨⟨⟨a⟩, ⟨c⟩, m⟩, h⟩ := IsLocalization.surj P.primeCompl x
      exact ⟨a, c, m, (mul_comm ..).trans h⟩
    · rw [LocalRingUniversalProperty.sat_iff inferInstance, RingHom.comp_apply, IsLocalization.map_eq_zero_iff P.primeCompl, Subtype.exists, Ideal.Quotient.mk_surjective.exists]
      simp only [← map_mul, Ideal.Quotient.eq_zero_iff_mem, exists_prop]; rfl
  have : IsLocalHom ψ := ((local_hom_TFAE ψ).out 4 1).1 (by rw [← g.max]; exact Ideal.map_le_of_le_comap le_rfl)
  rw [← Ideal.map_map]
  constructor
  · have : Nontrivial (G ⧸ (J.map φ).map ψ) := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal G).ne_top (Ideal.map_le_of_le_comap (Ideal.map_le_of_le_comap le)))
    let q := Ideal.quotientMap ((J.map φ).map ψ) ψ Ideal.le_comap_map
    have := q.domain_nontrivial
    have := (g.quot l).regAt.1 r
    have := IsLocalRing.of_surjective' _ (Ideal.Quotient.mk_surjective (I := (J.map φ).map ψ))
    have k := IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := (J.map φ).map ψ))
    have : IsLocalHom q := ⟨Ideal.Quotient.mk_surjective.forall.2 fun a h => (IsUnit.of_map ψ a (k.1 _ h)).map _⟩
    exact (PEtale.regular_iff (f := q) (et.quotient _) fun h => hp (k.1 _ h)).2 ‹_›
  · let _ := ψ.toAlgebra
    have : Module.Flat Λ G := et.flat (maximalIdeal_le_jacobson _ hp)
    have : Module.FaithfullyFlat Λ G := .of_flat_of_isLocalHom
    exact (congrArg (Ideal.comap φ) (Ideal.comap_map_eq_self_of_faithfullyFlat (B := G) (J.map φ))).trans (Ideal.ext fun _ => g.mem_map l)

theorem of_jumps {J : Finset (Fin (n + 1))} {m} (a : J.Nonempty) (c : J ≠ .univ) (h : ∀ j : Fin n, j.1 ≠ m → (j.castSucc ∈ J ↔ j.succ ∈ J)) : m < n ∧ ∀ i, i ∈ J ↔ (i.1 < m + 1 ↔ 0 ∈ J) := by
  have lo (i : Fin (n + 1)) : i.1 ≤ m → (i ∈ J ↔ 0 ∈ J) := Fin.induction (by simp) (fun j ih (l : j.1 + 1 ≤ m) => (h j (by omega)).symm.trans (ih (Nat.le_of_succ_le l))) i
  have hi (i : Fin (n + 1)) : m < i.1 → (i ∈ J ↔ .last n ∈ J) := Fin.reverseInduction (by simp) (fun j ih (l : m < j.1) => (h j l.ne').trans (ih (Nat.lt_succ_of_lt l))) i
  obtain ⟨⟨i, a⟩, k, c⟩ := And.intro a (not_forall.1 (mt Finset.eq_univ_iff_forall.2 c))
  have := lo i; have := lo k; have := hi i; have := hi k; have := i.2; have := k.2
  clear h
  exact ⟨by grind, fun l => by have := lo l; have := hi l; grind⟩

open Polynomial in
theorem Q_zero [Nontrivial R] {P : Sol D.K n R} (t : P.t = 0) (v) : P.dat.Q v = ∏ i, (X - .C ((P.x (frob v.1)).y i i - 1)) := by
  rw [Sh.AutomorphicLocus.sol_Q, Sol.mat, t, Matrix.charpoly_of_upperTriangular]
  · simp [toMat]
  · intro i k (l : k < i)
    have : Gal.wt (0 : Fin n → R) i k = 0 := Finset.prod_eq_zero (Finset.mem_univ ⟨k, by omega⟩) (if_pos ⟨le_rfl, l⟩)
    simp [toMat, l.ne', this]

open Polynomial in
theorem Q_roots {L : Type} [Field L] (P : Dat D.K n L) (v) {r : Fin (n + 1) → L} (inj : Function.Injective r) (z : ∀ i, (P.Q v).eval (r i) = 0) : P.Q v = ∏ i, (X - .C (r i)) := by
  have d : (poly (P.a v)).degree < (n + 1 : ℕ) := degree_sum_fin_lt _
  refine eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C ..) (monic_X_pow_add d) (Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C inj) fun i => dvd_iff_isRoot.2 (z i)) ?_
  rw [natDegree_finset_prod_X_sub_C_eq_card, Finset.card_fin]
  exact natDegree_add_le_of_degree_le (natDegree_X_pow_le _) (natDegree_le_of_degree_le d.le)

variable (C) in
theorem cut_cases : C.k + C.k' + 1 = n ∧ (C.c = 0 ∧ C.c' = C.k + 1 ∧ C.edge = C.k ∨ C.c = C.k' + 1 ∧ C.c' = 0 ∧ C.edge = C.k') := by
  obtain ⟨k, k', _ | _, h⟩ := C
  exacts [⟨h, .inr ⟨rfl, rfl, rfl⟩⟩, ⟨h, .inl ⟨rfl, rfl, rfl⟩⟩]
theorem zero_condition_std (Z) : (zer D b Z).Std n b := ⟨fun _ _ _ => rfl, fun _ h => h.elim⟩
theorem nil_std : ({} : Cond D.K).Std n (n + 1) := ⟨fun _ _ _ => (if_neg fun h => by omega).symm, fun _ h => h.elim⟩

namespace Site
variable (σ : Site 𝒪 𝔰 ν) {m : ℕ} {K : Ideal σ.G}
theorem gamma_ultrapowerMap (a) : σ.γ (σ.f (ν.oo a)) = σ.u (data _ _ n ((𝔱.fr n S).ι a)) := by rw [σ.γ_eq, σ.z_eq, ← σ.u_eq]; rfl
theorem ι_w : (𝔱.fr n S).ι (ultraLimitHom _ fun _ => .X (𝔱.fr n S).w) = (uT _ _ n).w := by rw [Frame.ι_X, Frame.var_w]; rfl
theorem γ_w : σ.γ (σ.f (wOf ν)) = 0 := by
  rw [wOf, σ.gamma_ultrapowerMap, ι_w, show data _ _ n (uT _ _ n).w = (uS (OO W) D.K n).w from congrArg (·.w) (map_data (O := OO W) (F := D.K) (n := n))]
  exact σ.ker (Ideal.mem_sup_right (Ideal.subset_span Cond.Eqn.w))
theorem unit (a) (h : a ∉ 𝔰) : IsUnit (σ.u a) := not_not.1 fun m => h (σ.centre.le m)
theorem near : S.Near σ.x := .of_complete σ.chain.seed

theorem const_le {J : Finset (Fin (n + 1))} : (S.famIdeal (OO W₀) fun _ => J).map σ.x ≤ K.comap σ.γ ↔ ∀ j : Fin n, ¬ (j.castSucc ∈ J ↔ j.succ ∈ J) → σ.u ((uS _ _ n).t j) ∈ K := by
  rw [← Ideal.map_le_iff_le_comap, σ.jump, Ideal.span_le, Set.image_subset_iff]; rfl
theorem fam_le {J} : Sh.PatchedCrossing.fam σ.x J ≤ K.comap σ.γ ↔ ∀ j : Fin n, J j ≠ J (j + 1) → σ.u ((uS _ _ n).t j) ∈ K :=
  σ.const_le.trans (forall_congr' fun j => imp_congr_left (by simp))
theorem edge_le (lt : m < n) (h : σ.u ((uS _ _ n).t ⟨m, lt⟩) ∈ K) : Sh.PatchedCrossing.edge σ.x m ≤ K.comap σ.γ := σ.fam_le.2 fun j ne => by
  obtain rfl : j.1 = m := by simp only [ne_eq, decide_eq_decide] at ne; omega
  exact h

theorem lt_and_eq_faceFam_of_mem_fams (ne : K ≠ ⊤) (t : ∀ j, σ.u ((uS _ _ n).t j) ∈ K → j.1 = m) {I} (h : I ∈ MC.MainConjecturePropagation.contributingFamilies σ.δ (K.comap σ.γ)) : m < n ∧ ∃ c, I = Sh.faceFam S _ (m + 1) c := by
  obtain ⟨J, rfl⟩ := σ.const I h.1 fun _ a u => le_maximalIdeal ne (h.2 a) (u.map σ.γ)
  obtain ⟨v⟩ : Nonempty S.primes := D.E.P_nonempty.elim fun _ h => ⟨⟨_, S.prime_mem_primes.2 (S.isLevel.pPlaces_subset (D.E.P_subset h))⟩⟩
  obtain ⟨r, a, c, e⟩ := h.1
  obtain rfl : J.card = r := e v
  refine (of_jumps (Finset.card_pos.1 a) (fun e => by simp [e] at c) fun j n => not_not.1 fun k => n (t j (σ.const_le.1 (Ideal.map_le_of_le_comap h.2) j k))).imp_right
    fun k => ⟨decide (0 ∈ J), funext fun _ => Finset.ext fun i => (k i).trans ?_⟩
  simp only [Sh.faceFam, Finset.mem_filter_univ, decide_eq_true_eq]

theorem I_mono : Monotone (σ.I b) := fun _ _ h => Ideal.map_mono (zero_condition_all_le_iff.2 ((zero_condition_all_le_iff.1 le_rfl).imp_right fun k j m => k j (h m)))

variable (s : Seed b 𝔶 S 𝔰)
include s
open Polynomial in
theorem splits {L : Type} [Field L] (q : σ.G →+* L) (le : σ.I b {C.edge} ≤ RingHom.ker q) : ν.Splits C ((q.comp σ.γ).comp σ.f) ((q.comp σ.u).comp (C.data₃ _ _).toRingHom) := fun v => by
  obtain ⟨r, hr⟩ : ∃ r : Fin (n + 1) → σ.G, ∀ i, σ.γ (σ.f (ultraLimitHom _ fun _ => (ν.y.δ i v.φ).1)) = r i := ⟨_, fun _ => rfl⟩
  have un {i k : Fin (n + 1)} (ne : i.1 ≠ k.1) : IsUnit (r i - r k) := by
    have e (i) : σ.γ (σ.f (Sh.lim _ (ν.y.st.δ i v.φ).1)) = r i := (congrArg (fun a => σ.γ (σ.f a)) (Sh.lim_red ν.Λ fun _ => (ν.y.δ i v.φ).1)).trans (hr i)
    have := σ.disc.map σ.γ
    simp only [Sh.Datum.disc, Sh.disc, map_prod, map_sub, IsUnit.prod_iff] at this
    rw [← e, ← e]; exact this v (Finset.mem_univ _) (i, k) (by simpa using Fin.ne_of_val_ne ne)
  have cc := cut_cases C
  have l₁ : C.c + C.k ≤ n := by omega
  have l₂ : C.c' + C.k' ≤ n := by omega
  let w : TamePrime D.K := ⟨v.1.1, v.2⟩
  obtain ⟨g, eg⟩ : ∃ g, (q.comp σ.u).comp (C.data₃ (OO W) D.K).toRingHom = g := ⟨_, rfl⟩
  have mul : (((uT _ _ n).map (C.in₀ (OO W) D.K)).Q w - ((uT _ _ _).map (C.in₁ (OO W) D.K)).Q w * ((uT _ _ _).map (C.in₂ (OO W) D.K)).Q w).map g = 0 := Polynomial.ext fun i => by
    rw [coeff_map, ← eg]
    exact le (Ideal.mem_map_of_mem σ.u (C.prod_le (Ideal.span_le.2 (Set.image_subset_iff.2 (zero_condition_all_le_iff.1 le_rfl).2)) (Ideal.mem_sup_right (Ideal.subset_span (Cut.Eqn.Q w i)))))
  have e₀ : ((uT _ _ n).map (C.in₀ (OO W) D.K)).map g = ((uS (OO W) D.K n).dat.map σ.j).map (q.comp (algebraMap σ.Z σ.G)) := by
    rw [← map_data, ← C.data₃_comp.1, ← eg, ← σ.u_eq]; rfl
  have e₂ : ((uT _ _ _).map (C.in₂ (OO W) D.K)).map g = ((uS (OO W) D.K C.k').map (σ.u.comp (C.other _ _).toRingHom)).dat.map q := by
    rw [Sol.dat_map, ← map_data, ← eg]; exact congrArg (fun f : _ →ₐ[OO W] _ => (uT (OO W) D.K C.k').map fun a => q (σ.u (f a))) (C.data₃_comp (O := OO W) (D := D)).2.2
  rw [Polynomial.map_sub, Polynomial.map_mul, sub_eq_zero, ← Summands₂.Q_map, ← Summands₂.Q_map, ← Summands₂.Q_map, e₀, e₂] at mul
  rw [eg, ← Summands₂.Q_map]
  simp only [RingHom.comp_apply, hr]
  refine Q_roots _ _ (fun i k e => Fin.ext <| not_not.1 fun ne => ((un (i := sh C.c i) (k := sh C.c k) ?_).map q).ne_zero (by rw [map_sub, sub_left_inj.1 e, sub_self])) fun i => ?_
  · rw [Summands₂.sh_val l₁, Summands₂.sh_val l₁]; omega
  refine (mul_eq_zero.1 (eval_mul.symm.trans ((congrArg (eval (q (r (sh C.c i)) - 1)) mul).symm.trans ?_))).resolve_right ?_
  · obtain ⟨ψ, nb, e⟩ := σ.numbers
    rw [Summands₂.Q_map, nb.roots w v.1.2, Polynomial.eval_map, eval₂_finset_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ (sh C.c i)) ?_
    rw [eval₂_sub, eval₂_X, eval₂_C, ← hr, σ.γ_eq, e, map_sub, map_one]; exact sub_self _
  rw [Summands₂.Q_map, ← q.map_one, ← q.map_sub, Polynomial.eval_map, eval₂_hom]
  refine ((IsUnit.of_map (residue σ.G) _ (Ne.isUnit ?_)).map q).ne_zero
  have e : (uS (OO W) D.K C.k').map (σ.u.comp (C.other _ _).toRingHom) = _ := congrArg (fun P : Sol D.K C.k' _ => P.map σ.u) (C.map_other (O := OO W) (D := D))
  rw [← eval₂_hom, ← Polynomial.eval_map, ← Summands₂.Q_map, ← Sol.dat_map, e, Q_zero, eval_prod]
  · refine Finset.prod_ne_zero_iff.2 fun k _ => ne_of_eq_of_ne ?_ ((un (i := sh C.c i) (k := sh C.c' k) (by rw [Summands₂.sh_val l₁, Summands₂.sh_val l₂]; omega)).map (residue σ.G)).ne_zero
    rw [eval_sub, eval_X, eval_C, map_sub, map_sub, map_one, sub_sub_sub_cancel_right, sub_right_inj, ← hr]
    exact (Ideal.Quotient.eq.2 (σ.diag v _)).symm
  · refine funext fun j => (residue_eq_zero_iff _).2 (σ.centre.ge (show blockParameter₂ C.c' C.k' (uS (OO W) D.K n).t j ∈ 𝔰 from ?_))
    unfold blockParameter₂; split_ifs
    exacts [(zero_condition_all_le_iff.1 (s.zero_condition_all_le .univ)).2 _ trivial, zero_mem _]

variable (U : IsUnobstructed₃ 𝔶 S)
include U
theorem nice {𝔠 : Cond D.K} {c} (st : 𝔠.Std n c) (le : 𝔠.all _ n S ≤ 𝔰) : Nice (𝔠.locus 𝔶 S) 𝔰 𝔶 := s.nice ⟨s.prime, s.locus_le U st.valid ⟨s.prime, le, le_rfl⟩, le_rfl⟩

theorem regular {𝔠 : Cond D.K} {c} (st : 𝔠.Std n c) (le : 𝔠.all _ n S ≤ 𝔰) :
    IsRegularLocalRing (σ.G ⧸ (𝔠.all _ n S).map σ.u) ∧ ((𝔠.all _ n S).map σ.u).comap σ.u = 𝔠.locus 𝔶 S := by
  have : IsCNL (_ ⧸ Cond.all (OO W) n {} S) := Smo.isCompleteNoetherianLocal_quotient_of_le (𝔠 := sols (OO W) n S) le_sup_left ((sheet_le_all _).trans le) s.prime
  have : FFinite p _ := Sh.SolutionCorrespondence.fFinite (Ideal.Quotient.mkₐ (OO W) (Cond.all (OO W) n {} S)) Ideal.Quotient.mk_surjective
  have : FFinite p σ.G := .of_completeNoetherianLocal _ _
  have := stalk_map σ.stalkG.etale (map_natCast σ.u p ▸ σ.centre.ge s.p_mem) (sheet_le_all 𝔠) (u := σ.u) rfl
  rw [σ.centre, U.sat_eq (U.at_of_std st) (nice s U st le)] at this
  exact this (U.regAt_all (U.at_of_std st) (s.nice ⟨s.prime, le, le_rfl⟩)) le

theorem prime (Z) : (σ.I b Z).IsPrime :=
  have : IsRegularLocalRing (σ.G ⧸ σ.I b Z) := (σ.regular s U (zero_condition_std Z) (s.zero_condition_all_le Z)).1
  (Ideal.Quotient.isDomain_iff_prime _).1 (RegularLocalRings.isDomain _)
theorem comap_I (Z) : (σ.I b Z).comap σ.u = (zer D b Z).locus 𝔶 S := (σ.regular s U (zero_condition_std Z) (s.zero_condition_all_le Z)).2
theorem domain : IsDomain σ.G ∧ RingHom.ker σ.u = Cond.locus {} 𝔶 S := by
  have := σ.regular s U nil_std ((sheet_le_all _).trans (s.zero_condition_all_le ∅))
  rw [(Ideal.map_eq_bot_iff_le_ker _).2 σ.ker] at this
  refine ⟨?_, this.2⟩
  have := this.1
  have : IsDomain (σ.G ⧸ (⊥ : Ideal σ.G)) := (RegularLocalRings.isDomain _)
  exact (RingEquiv.quotientBot σ.G).symm.isDomain
theorem t_mem {Z} (j) : σ.u ((uS _ _ n).t j) ∈ σ.I b Z ↔ j.1 ∈ Z := by rw [← Ideal.mem_comap, σ.comap_I s U]; exact U.t_mem (U.at_of_std (zero_condition_std Z)) j
theorem p_notMem (Z) : (p : σ.G) ∉ σ.I b Z := by rw [← map_natCast σ.u, ← Ideal.mem_comap, σ.comap_I s U]; exact (U.p_mem (U.at_of_std (zero_condition_std Z))).1

theorem interior : MC.MainConjecturePropagation.contributingFamilies σ.δ (RingHom.ker σ.γ) = ∅ := Set.eq_empty_of_forall_notMem fun _ h =>
  (σ.lt_and_eq_faceFam_of_mem_fams (K := ⊥) (m := n) bot_ne_top (fun j e => ((σ.t_mem s U (Z := ∅) j).1 (bot_le (a := σ.I b ∅) e)).elim) h).1.false
theorem faces {I} (h : I ∈ MC.MainConjecturePropagation.contributingFamilies σ.δ ((σ.I b {m}).comap σ.γ)) : ∃ c, I = Sh.faceFam S _ (m + 1) c := (σ.lt_and_eq_faceFam_of_mem_fams (σ.prime s U _).ne_top (fun j => (σ.t_mem s U j).1) h).2

theorem meet (lt : m < n) : Sh.PatchedCrossing.Meet ((σ.I b {m}).comap σ.γ) (𝒪.Th.sheet σ.x) fun c => (Pat.real 𝒪.κ).toEnds.hat₀ (Sh.endsAt (m + 1) c) σ.x := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have M := Sh.PatchedCrossing.meet 𝒪.real σ.chain.large σ.near (fun _ => true) (Nat.le_of_lt_succ lt) (𝔮 := fun k => (σ.I b {j | j = m ∨ k ≤ j}).comap σ.γ)
    (fun _ _ l => Ideal.comap_mono (σ.I_mono fun _ => Or.imp_right l.trans)) (fun _ => (σ.prime s U _).comap _) (σ.on.trans (Ideal.ker_le_comap _))
    fun k _ le => ⟨fun h => σ.p_notMem s U _ (map_natCast σ.γ p ▸ Ideal.mem_comap.1 h), fun j lt h => σ.edge_le lt ((σ.t_mem s U _).2 h),
      fun J l j lt ne => not_not.1 fun e => Or.elim ((σ.t_mem s U _).1 (σ.fam_le.1 l ⟨j, lt.trans_le le⟩ (Ne.symm e))) ne lt.not_ge⟩
  have l := Ideal.comap_mono (f := σ.γ) (σ.I_mono (b := b) (show {m} ≤ {j | j = m ∨ N + 1 ≤ j} from fun _ => .inl))
  exact ⟨M.sum.anti l, fun c => (M.cyc c).imp fun _ => .imp_right (·.anti l)⟩
end Site

end ArtinAllFields.EF.RankInduction₂.Purity₃.EdgeLemmas
