import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.EndLemmas.Numberings
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.NumberedRoots.FrameVariables
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Weights.Nakayama
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.OpenConditions
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Function Filter
open RingHom (ker)
variable {p : ℕ} [Fact p.Prime] {R R' B O : Type} [CommRing R] [CommRing R'] [CommRing B] [CommRing O] {D : Setting p} {n : ℕ} {S : D.K.Lev}

theorem exists_quot [IsLocalRing R] {𝔭 : Ideal R} (_ : 𝔭.IsPrime) : ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (π : R →+* B), IsLocalHom π ∧ Surjective π ∧ ker π = 𝔭 :=
  ⟨_, inferInstance, inferInstance, Ideal.Quotient.mk 𝔭, .of_surjective _ Ideal.Quotient.mk_surjective, Ideal.Quotient.mk_surjective, Ideal.mk_ker⟩

variable (B) in
theorem exists_closed [IsDomain B] : ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (j : B →+* K), Injective j :=
  ⟨AlgebraicClosure (FractionRing B), inferInstance, inferInstance, .comp (algebraMap (FractionRing B) _) (algebraMap B _),
    (algebraMap (FractionRing B) _).injective.comp (IsFractionRing.injective B (FractionRing B))⟩

theorem exists_lift {K : Type} [Field K] [IsAlgClosed K] [Algebra R R'] [Module.Finite R R'] [Algebra R K] {I : Ideal R'} (le : I.under R ≤ ker (algebraMap R K)) :
    ∃ f : R' →ₐ[R] K, ∀ x ∈ I, f x = 0 := by
  have := RingHom.ker_isPrime (algebraMap R K)
  obtain ⟨Q, l, _, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral _ I le
  have : Q.LiesOver (ker (algebraMap R K)) := ⟨e.symm⟩
  let _ := (algebraMap R K).kerLift.toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective (R ⧸ ker (algebraMap R K)) K).2 (RingHom.kerLift_injective _)
  have lift (A C : Type) [CommRing A] [IsDomain A] [CommRing C] [IsDomain C] [Algebra A C] [Algebra A K] [FaithfulSMul A C] [FaithfulSMul A K]
    (_ : Algebra.IsIntegral A C) : C →ₐ[A] K := IsAlgClosed.lift
  have f := lift (R ⧸ ker (algebraMap R K)) (R' ⧸ Q) (.tower_top R)
  exact ⟨⟨f.toRingHom.comp (Ideal.Quotient.mk Q), fun r => f.commutes (Ideal.Quotient.mk _ r)⟩, fun x m => (congrArg f (Ideal.Quotient.eq_zero_iff_mem.2 (l m))).trans (map_zero f)⟩

theorem exists_over [IsLocalRing R] [IsLocalRing R'] [IsCNL B] [IsDomain B] {o : R →+* R'} (fin : o.Finite) (d : R →+* B) [IsLocalHom d] {I : Ideal R'} (le : I.comap o ≤ ker d) :
    ∃ (L : Type) (_ : CommRing L) (_ : IsDomain L) (_ : IsCNL L) (j : B →+* L) (f : R' →+* L), IsLocalHom j ∧ IsLocalHom f ∧ Injective j ∧ f.comp o = j.comp d ∧ I ≤ ker f := by
  obtain ⟨L, _, _, j, f, fj, inj, e, l⟩ : ∃ (L : Type) (_ : CommRing L) (_ : IsDomain L) (j : B →+* L) (f : R' →+* L), j.Finite ∧ Injective j ∧ f.comp o = j.comp d ∧ I ≤ ker f := by
    obtain ⟨K, _, _, j, inj⟩ := exists_closed B
    algebraize [o, d, j, j.comp d]
    obtain ⟨f, z⟩ := exists_lift (R := R) (K := K) (I := I) fun x m => (congrArg j (le m)).trans j.map_zero
    let φ : B ⊗[R] R' →ₐ[B] K := Algebra.TensorProduct.lift (Algebra.ofId B K) f fun _ _ => .all ..
    exact ⟨φ.range, inferInstance, inferInstance, algebraMap _ _, f.toRingHom.codRestrict φ.range fun x => ⟨1 ⊗ₜ x, by simp [φ]⟩,
      RingHom.finite_algebraMap.2 (.of_surjective φ.rangeRestrict.toLinearMap φ.rangeRestrict_surjective), fun _ _ e => inj (congrArg Subtype.val e),
      RingHom.ext fun r => Subtype.ext (f.commutes r), fun x m => Subtype.ext (z x m)⟩
  have := isCNL_of_finite_of_isDomain j fj
  have lj : IsLocalHom j := ((local_hom_TFAE j).out 1 5).2 (eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' j fj.to_isIntegral _))
  refine ⟨L, _, ‹_›, this, j, f, lj, ((local_hom_TFAE f).out 1 5).2 (eq_maximalIdeal (Ideal.isMaximal_of_isIntegral_of_isMaximal_comap' o fin.to_isIntegral _ ?_)), inj, e, l⟩
  rw [Ideal.comap_comap, e, maximalIdeal_comap]; infer_instance

variable (p) in
theorem avoid [IsLocalRing B] [IsDomain B] [CharP B p] {G ι : Type} [Group G] [Fintype ι] (ψ : ι → G →* Bˣ) (sm : ∀ j a, ¬ IsUnit ((ψ j a).1 - 1)) (ne : ∀ j, ∃ u, ψ j u ≠ 1)
    (P : G → Prop) (cl : ∀ a u, P a → P (a * u ^ p)) (ex : ∃ a, P a) : ∃ a, P a ∧ ∀ j, ψ j a ≠ 1 := by
  suffices ∀ s : Finset ι, ∃ a, P a ∧ ∀ j ∈ s, ψ j a ≠ 1 by simpa using this .univ
  refine Finset.induction (by simpa) fun i s _ ⟨a, h, k⟩ => (ne i).elim fun u n => ?_
  suffices ∀ᶠ m : ℕ in cofinite, ∀ j ∈ insert i s, ψ j (a * (u ^ m) ^ p) ≠ 1 from this.exists.elim fun _ k => ⟨_, cl _ _ h, k⟩
  refine (Finset.eventually_all _).2 fun j m => ?_
  simp only [map_mul, ← pow_mul, map_pow]
  by_cases e : ψ j u = 1
  · exact .of_forall fun _ => by simpa [e] using k j (Finset.mem_of_mem_insert_of_ne m fun x => n (x ▸ e))
  exact ((mul_right_injective _).comp ((injective_pow_iff_not_isOfFinOrder.2 fun o => e (Units.ext (Sh.WeightEigenvalues.eq_one_of_order p ((Units.coeHom B).isOfFinOrder o) (sm j u)))).comp
    (mul_left_injective₀ (NeZero.ne p)))).tendsto_cofinite.eventually (eventually_cofinite_ne 1)

@[ext] structure LevelHeckeData (S : D.K.Lev) (n : ℕ) (R : Type) where
  δ : ∀ v : WildPrime D.K, Dec v.1 → Fin (n + 1) → R
  η : Sh.Tame S → Fin (n + 1) → R
  a : Sh.Tame S → Fin (n + 1) → R

variable (S) in
def ld (P : Dat D.K n R) : LevelHeckeData S n R := ⟨P.δ, fun v => P.η ⟨v.1.1, v.2⟩, fun v => P.a ⟨v.1.1, v.2⟩⟩
def mp (f : R →+* B) (δ : Fin (n + 1) → S.H →* Rˣ) (i : Fin (n + 1)) : S.H →* Bˣ := (Units.map f.toMonoidHom).comp (δ i)

variable (P : LevelHeckeData S n R) (δ : Fin (n + 1) → S.H →* Rˣ)
def LevelHeckeData.map (f : R →+* B) : LevelHeckeData S n B := ⟨fun v g i => f (P.δ v g i), fun v i => f (P.η v i), fun v i => f (P.a v i)⟩
theorem LevelHeckeData.map_map (f : R →+* B) (g : B →+* O) : (P.map f).map g = P.map (g.comp f) := rfl

structure Nums : Prop where
  small : ∀ i a, ¬ IsUnit ((δ i a).1 - 1)
  wild : ∀ (v : WildPrime D.K) (g : Dec v.1) i, δ i (S.loc v.1.place g.1) = P.δ v g i
  roots : ∀ v, NumberedRoots.qOf (P.a v) = NumberedRoots.rt fun i => (δ i v.φ).1
  chart : ∀ v i, (δ i v.τ).1 = 1 + (poly (P.η v)).eval ((δ i v.φ).1 - 1)

structure Root (i : Fin (n + 1)) (ψ : S.H →* Rˣ) : Prop where
  small : ∀ a, ¬ IsUnit ((ψ a).1 - 1)
  wild : ∀ (v : WildPrime D.K) (g : Dec v.1), ψ (S.loc v.1.place g.1) = P.δ v g i
  root : ∀ v, (NumberedRoots.qOf (P.a v)).eval ((ψ v.φ).1 - 1) = 0
  chart : ∀ v, (ψ v.τ).1 = 1 + (poly (P.η v)).eval ((ψ v.φ).1 - 1)

def fam (I : S.primes → Finset (Fin (n + 1))) : S.H →* Rˣ := ∏ v, ∏ k ∈ I v, (δ k).comp ((S.incl v).toMonoidHom.comp (S.proj v).toMonoidHom)

def VanishesWhereTrivial (i : Fin (n + 1)) (a : S.H) (t : R) : Prop :=
  ∀ (B : Type) [CommRing B] [IsDomain B] [IsCNL B] (d : R →+* B) ψ, IsLocalHom d → Root (P.map d) i ψ → ψ a = 1 → d t = 0

variable {P δ} {i : Fin (n + 1)} {a : S.H}

theorem fam_apply (I) : fam δ I a = ∏ v, ∏ k ∈ I v, δ k (S.incl v (S.proj v a)) := by simp only [fam, MonoidHom.finsetProd_apply]; rfl
theorem fam_mp (f : R →+* B) (I) : (fam (mp f δ) I a).1 = f (fam δ I a) := by simp only [fam_apply, Units.coe_prod, map_prod]; rfl
theorem fam_const : fam δ (fun _ => {i}) a = δ i a := by simp only [fam_apply, Finset.prod_singleton, ← map_prod, S.prod_incl_proj]

theorem fam_eq (I) : fam δ I a = ∏ k, δ k (S.part {v | k ∈ I v} a) := by
  simp only [fam_apply, Fld.Lev.part, S.lift_eq_prod, map_prod]
  rw [Finset.prod_comm]
  exact Fintype.prod_congr _ _ fun v => (Fintype.prod_ite_mem ..).symm.trans (Fintype.prod_congr _ _ fun k => by by_cases h : k ∈ I v <;> simp [h])

theorem nums_of {P : Dat D.K n R} (h : Numbers S P δ) : Nums (ld S P) δ := ⟨h.small, h.wild, fun v => h.roots ⟨v.1.1, v.2⟩ v.1.2, fun v => h.chart ⟨v.1.1, v.2⟩ v.1.2⟩

theorem VanishesWhereTrivial.of_range [IsDomain B] [IsCNL O] {t} (h : VanishesWhereTrivial P i a t) (φ : O →+* B) {d : R →+* B} [IsLocalHom d] {ψ} (r : Root (P.map d) i ψ) (one : ψ a = 1)
    (md : ∀ x, d x ∈ φ.range) (m : ∀ a, (ψ a).1 ∈ φ.range) : d t = 0 := by
  obtain ⟨L, _, _, _, j, d, ψ, inj, rfl, rfl⟩ : ∃ (L : Type) (_ : CommRing L) (_ : IsDomain L) (_ : IsCNL L) (j : L →+* B) (d' : R →+* L) (ψ' : S.H →* Lˣ),
      Injective j ∧ j.comp d' = d ∧ (Units.map j.toMonoidHom).comp ψ' = ψ :=
    ⟨φ.range, inferInstance, inferInstance, isCNL_of_surjective_of_nontrivial _ φ.rangeRestrict_surjective, φ.range.subtype, d.codRestrict _ md,
      (((Units.coeHom B).comp ψ).codRestrict φ.range m).toHomUnits, Subtype.val_injective, rfl, MonoidHom.ext fun _ => Units.ext rfl⟩
  refine (congrArg j (h L d ψ (isLocalHom_of_comp d j) ⟨fun a u => r.small a (by simpa using u.map j), fun v g => inj (r.wild v g), fun v => inj ?_, fun v => inj ?_⟩
    (Units.ext (inj ((congrArg Units.val one).trans j.map_one.symm))))).trans j.map_zero
  exacts [by simpa [LevelHeckeData.map, NumberedRoots.qOf, poly, Polynomial.eval_finsetSum] using r.root v, by simpa [LevelHeckeData.map, poly, Polynomial.eval_finsetSum] using r.chart v]

namespace Nums
variable (h : Nums P δ)
include h

theorem map (f : R →+* B) [IsLocalHom f] : Nums (P.map f) (mp f δ) :=
  ⟨fun i a u => h.small i a (.of_map f _ (by rw [map_sub, map_one]; exact u)), fun v g i => congrArg f (h.wild v g i),
    fun v => (NumberedRoots.map_qOf f _).symm.trans ((congrArg _ (h.roots v)).trans (NumberedRoots.map_rootPolynomial ..)), fun v i => by
    simpa [mp, LevelHeckeData.map, poly, Polynomial.eval_finsetSum] using congrArg f (h.chart v i)⟩

theorem fam_small [IsLocalRing R] (I a) : ¬ IsUnit ((fam δ I a).1 - 1) := (Ideal.Quotient.mk_eq_one_iff_sub_mem (I := maximalIdeal R) _).1 <| by
  rw [fam_eq, Units.coe_prod, map_prod]; exact Finset.prod_eq_one fun _ _ => (Ideal.Quotient.mk_eq_one_iff_sub_mem _).2 (h.small _ _)

theorem root (i) : Root P i (δ i) := ⟨h.small i, fun v g => h.wild v g i,
  fun v => by rw [h.roots, NumberedRoots.rt, Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp), fun v => h.chart v i⟩

theorem find [IsCNL R] [IsDomain R] (dp : S.IsDeep) (hp : ¬ IsUnit (p : R)) {ψ} (r : Root P i ψ) (v : S.primes) : ∃ j, (Wild v.1 → j = i) ∧ ∀ x, ψ (S.incl v x) = δ j (S.incl v x) := by
  by_cases w : Wild v.1
  · refine ⟨i, fun _ => rfl, fun x => Units.ext ?_⟩
    obtain ⟨g, rfl⟩ : ∃ g : Dec v.1, cl _ _ g.1.1 = x := let ⟨g, e⟩ := toCl_surjective _ _ x; ⟨⟨⟨g, g.2.2⟩, g.2.1⟩, (cl_of_mem g.2).trans e⟩
    rw [← S.loc_place, h.wild ⟨v, w⟩, r.wild ⟨v, w⟩]
  obtain ⟨v, rfl⟩ : ∃ u : Sh.Tame S, u.1 = v := ⟨⟨v, w⟩, rfl⟩
  obtain ⟨j, a⟩ : ∃ j, (ψ v.φ).1 = δ j v.φ := by simpa [h.roots, NumberedRoots.rt, Polynomial.eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero] using r.root v
  have b := r.chart v
  rw [a, ← h.chart] at b
  simp only [Sh.Tame.φ, Sh.Tame.τ, S.loc_place] at a b
  exact ⟨j, (absurd · w), fun x => Units.ext (EndLemmas.deep_ext (EndLemmas.TamePrimeOfLevel.deep (S := S) ⟨⟨v.1.1, v.2⟩, v.1.2⟩ dp) hp (ψ.comp (S.incl v.1).toMonoidHom) ((δ j).comp (S.incl v.1).toMonoidHom)
    (fun _ => r.small _) (fun _ => h.small _ _) a b x)⟩
end Nums

structure Cover (o : R →+* R') (P : LevelHeckeData S n R) (δ : Fin (n + 1) → S.H →* R'ˣ) : Prop where
  dp : S.IsDeep
  loc : IsLocalHom o
  fin : o.Finite
  flat : o.Flat
  hp : ¬ IsUnit (p : R)
  nums : Nums (P.map o) δ

namespace Cover
variable [IsCNL R] [IsCNL R'] {o : R →+* R'} {δ : Fin (n + 1) → S.H →* R'ˣ} (h : Cover o P δ)
include h

theorem up [IsCNL B] [IsDomain B] (d : R →+* B) [IsLocalHom d] {I : Ideal R'} (le : I.comap o ≤ ker d) :
    ∃ (L : Type) (_ : CommRing L) (_ : IsDomain L) (_ : IsCNL L) (j : B →+* L) (f : R' →+* L), IsLocalHom j ∧ Injective j ∧ f.comp o = j.comp d ∧ I ≤ ker f ∧
      ¬ IsUnit (p : L) ∧ Nums ((P.map d).map j) (mp f δ) := by
  obtain ⟨L, _, _, _, j, f, l, _, inj, e, k⟩ := exists_over h.fin d le
  exact ⟨L, _, ‹_›, ‹_›, j, f, l, inj, e, k, fun u => h.hp (.of_map (j.comp d) _ (by rwa [map_natCast])), by rw [LevelHeckeData.map_map, ← e]; exact h.nums.map f⟩

theorem special [IsCNL B] [IsDomain B] {d : R →+* B} [IsLocalHom d] {χ} (nb : Nums (P.map d) χ) (sep : ∀ v : Sh.Tame S, Injective (χ · v.φ)) (f : R' →+* O)
    (le : (ker f).comap o ≤ ker d) : (∀ v : Sh.Tame S, Injective fun k => f (δ k v.φ)) ∧ ∃ σ : S.primes → Fin (n + 1) ↪ Fin (n + 1), (∀ v k, Wild v.1 → σ v k = k) ∧
      ∀ I a, f (fam δ I a) = 1 → fam χ (fun v => (I v).map (σ v)) a = 1 := by
  obtain ⟨L, _, _, _, j, g, _, inj, -, l, hp, nb'⟩ := h.up d le
  have tr {x y} (e : f x = f y) : g x = g y := (RingHom.sub_mem_ker_iff g).1 (l ((RingHom.sub_mem_ker_iff f).2 e))
  choose σ w e using fun v k => (nb.map j).find h.dp hp (nb'.root k) v
  simp only [Sh.Tame.φ, S.loc_place] at sep ⊢
  have ij (v) : Injective (σ v) := Finite.injective_iff_surjective.2 fun k => (em (Wild v.1)).elim (fun a => ⟨k, w v k a⟩) fun a =>
    (nb'.find h.dp hp ((nb.map j).root k) v).imp fun l b => sep ⟨v, a⟩ (Units.ext (inj (congrArg Units.val ((b.2 _).trans (e v l _)).symm)))
  refine ⟨fun v k l a => ij v.1 (sep v (Units.ext (inj (congrArg Units.val ((e v.1 k _).symm.trans ((Units.ext (tr a)).trans (e v.1 l _))))))),
    fun v => ⟨_, ij v⟩, w, fun I a one => Units.ext (inj ?_)⟩
  rw [Units.val_one, j.map_one, ← g.map_one, ← tr (one.trans f.map_one.symm), ← fam_mp, ← fam_mp]
  simp only [fam_apply, Finset.prod_map, e]; rfl

theorem exists_norm (i a) : ∃ t, VanishesWhereTrivial P i a t ∧ ∀ 𝔭 : Ideal R', 𝔭.IsPrime → o t ∈ 𝔭 → ∃ j : S.primes → Fin (n + 1), (∀ v, Wild v.1 → j v = i) ∧ (fam δ (fun v => {j v}) a).1 - 1 ∈ 𝔭 := by
  obtain ⟨T, hT⟩ : ∃ T, ∀ 𝔭 : Ideal R', 𝔭.IsPrime → (T ∈ 𝔭 ↔ ∃ j : S.primes → Fin (n + 1), (∀ v, Wild v.1 → j v = i) ∧ (fam δ (fun v => {j v}) a).1 - 1 ∈ 𝔭) :=
    ⟨∏ j : S.primes → Fin (n + 1) with ∀ v, Wild v.1 → j v = i, ((fam δ (fun v => {j v}) a).1 - 1), fun _ _ => by
      simp only [Ideal.IsPrime.prod_mem_iff, Finset.mem_filter_univ]⟩
  have ⟨_, _, fin, flat, _, _⟩ := h
  algebraize [o]
  have : Module.Free R R' := Module.free_of_flat_of_isLocalRing
  refine ⟨Algebra.norm R T, fun B _ _ _ d ψ _ r one => ?_, fun 𝔭 q m => ?_⟩
  · have dv : T ∣ o (Algebra.norm R T) := by
      rw [Algebra.norm_apply, LinearMap.det_eq_sign_charpoly_coeff, map_mul]
      have := map_dvd (Polynomial.aeval T) (Polynomial.X_dvd_sub_C (p := (Algebra.lmul R R' T).charpoly))
      rw [map_sub, Algebra.aeval_self_charpoly_lmul, Polynomial.aeval_X, Polynomial.aeval_C, zero_sub, dvd_neg] at this
      exact this.mul_left _
    obtain ⟨L, _, _, _, j, f, _, inj, e, -, hp, nb⟩ := h.up d (Ideal.comap_bot_le_of_injective o (FaithfulSMul.algebraMap_injective R R'))
    choose k w eq using nb.find (i := i) (ψ := (Units.map j.toMonoidHom).comp ψ) h.dp hp ⟨fun a u => r.small a (.of_map j _ (by rw [map_sub, map_one]; exact u)),
      fun v g => congrArg j (r.wild v g), fun v => by simpa [LevelHeckeData.map, NumberedRoots.qOf, poly, Polynomial.eval_finsetSum] using congrArg j (r.root v),
      fun v => by simpa [LevelHeckeData.map, poly, Polynomial.eval_finsetSum] using congrArg j (r.chart v)⟩
    refine (map_eq_zero_iff j inj).1 ((RingHom.congr_fun e _).symm.trans ((ker f).mem_of_dvd dv ((hT _ (RingHom.ker_isPrime f)).2 ⟨k, w, ?_⟩)))
    rw [RingHom.sub_mem_ker_iff, ← fam_mp, fam_apply]
    simp only [Finset.prod_singleton, ← eq, ← map_prod, S.prod_incl_proj]; simp [one]
  obtain ⟨B, _, _, π, _, su, rfl⟩ := exists_quot q
  have := isCNL_of_surjective_of_nontrivial π su
  obtain ⟨L, _, _, _, j, f, _, inj, -, l, hp, nb⟩ := h.up (π.comp o) (I := .span {T}) fun r k => by
    obtain ⟨c, (e : algebraMap R R' r = _)⟩ := Ideal.mem_span_singleton.1 k
    refine (RingHom.ker_isPrime _).mem_of_pow_mem (Module.finrank R R') ?_
    rw [← Algebra.norm_algebraMap, e, map_mul]; exact (ker (π.comp o)).mul_mem_right _ m
  obtain ⟨k, w, z⟩ := (hT _ (RingHom.ker_isPrime f)).1 (l (Ideal.mem_span_singleton_self T))
  choose k' w' e using fun v => ((h.nums.map π).map j).find h.dp hp (nb.root (k v)) v
  refine ⟨k', fun v a => (w' v a).trans (w v a), (RingHom.sub_mem_ker_iff π).2 (inj ?_)⟩
  simp only [RingHom.sub_mem_ker_iff, ← fam_mp, map_one] at z ⊢
  simpa only [fam_apply, Finset.prod_singleton, e] using z

end ArtinAllFields.EF.RankInduction₂.Purity₃.OpenConditions.Cover
