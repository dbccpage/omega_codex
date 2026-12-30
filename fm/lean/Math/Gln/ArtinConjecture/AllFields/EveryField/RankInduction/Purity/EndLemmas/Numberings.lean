import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.GeometryDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.LocalCharacterPolydisc
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SummandsAndTwists
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
import Gln.ArtinConjecture.AllFields.GaloisPoints.InitialPointDefs
noncomputable section
open scoped Classical ArtinAllFields.EF.RankInduction₂.Rep
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.EndLemmas
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Function Polynomial
open Ideal.Quotient (mkₐ)
variable {p : ℕ} [Fact p.Prime] {O B σ : Type} [CommRing O] [IsScal p O] [CommRing B] {D : Setting p} {n m : ℕ} {S : D.K.Lev} {v : D.K.Prime} {C : Cut n}

variable (S) in
structure TamePrimeOfLevel : Type where
  v : TamePrime D.K
  mem : v.1 ∈ S.primes

instance : Finite (TamePrimeOfLevel S) := .of_surjective (fun v : {v : S.primes // ¬ Wild v.1} => ⟨⟨v.1.1, v.2⟩, v.1.2⟩) fun v => ⟨⟨⟨_, v.2⟩, v.1.2⟩, rfl⟩

theorem TamePrimeOfLevel.deep (v : TamePrimeOfLevel S) (dp : S.IsDeep) : Deep v.1.1 := (dp _ (S.mem_primes.1 v.2)).resolve_left v.1.2

omit [Fact p.Prime] in
theorem p_mem [IsLocalRing B] (f : Ser O σ →+* B) (l : IsLocalHom f) : (p : B) ∈ maximalIdeal B :=
  map_natCast f p ▸ map_nonunit f _ (Ser.mem_max_iff.2 (by rw [map_natCast]; exact IsScal.p_mem))

section
variable [IsCNL B] (d : Deep v) (hp : (p : B) ∈ maximalIdeal B)
include d hp

theorem deep_ex {a b : B} (ha : a ∈ maximalIdeal B) (hb : b ∈ maximalIdeal B) : ∃ χ : v.H →* Bˣ, (∀ x, (χ x).1 - 1 ∈ maximalIdeal B) ∧
    (χ (cl _ _ (frob v).1)).1 = 1 + a ∧ (χ (cl _ _ (tau v).1)).1 = 1 + b := by
  obtain ⟨f, fτ, fφ, -⟩ := Marked.IsDeep.exists_coords (K := D.K.K) d.marked
  have : IsFiniteZpModule p (Multiplicative (ℤ_[p] × ℤ_[p])) := inferInstanceAs (IsFiniteZpModule p (Multiplicative ℤ_[p] × Multiplicative ℤ_[p]))
  obtain ⟨g, e⟩ : ∃ g : v.H →* Multiplicative (ℤ_[p] × ℤ_[p]), ∀ x : v.D, g (cl _ _ x.1) = f x := by
    obtain ⟨g, e⟩ := Cl.exists_lift (S := .univ) (fun _ n => (not_forall.1 (mt IsFiniteZpModule.eq_one n)).imp fun U h => ⟨h, IsFiniteZpModule.exists_pow_mem U⟩) f (by simp)
    exact ⟨g.toMonoidHom, fun x => (congrArg g (cl_of_mem x.2)).trans (e x)⟩
  obtain ⟨χ, sm, val⟩ := Fr.exists_char hp ![b, a] (Fin.forall_fin_two.2 ⟨hb, ha⟩)
  refine ⟨(χ.comp (LinearEquiv.finTwoArrow ℤ ℤ_[p]).symm.toAddMonoidHom.toMultiplicative).comp g, fun _ => sm _, ?_, ?_⟩ <;> rw [MonoidHom.comp_apply]
  · rw [e ⟨(frob v).1, frob_mem v, (frob v).2⟩, fφ _ rfl]
    exact (congrArg (fun x => (χ (.ofAdd x)).1) (show ![0, 1] = Pi.single 1 1 by ext i : 1; fin_cases i <;> simp)).trans (val 1)
  · rw [e ⟨(tau v).1, tau_mem d.not_wild, (tau v).2⟩, fτ _ rfl]
    exact (congrArg (fun x => (χ (.ofAdd x)).1) (show ![1, 0] = Pi.single 0 1 by ext i : 1; fin_cases i <;> simp)).trans (val 0)

theorem deep_ext (χ χ' : v.H →* Bˣ) (s : ∀ x, (χ x).1 - 1 ∈ maximalIdeal B) (s' : ∀ x, (χ' x).1 - 1 ∈ maximalIdeal B)
    (φ : (χ (cl _ _ (frob v).1)).1 = χ' (cl _ _ (frob v).1)) (τ : (χ (cl _ _ (tau v).1)).1 = χ' (cl _ _ (tau v).1)) (x) : (χ x).1 = χ' x := by
  have c {χ : v.H →* Bˣ} (s : ∀ x, (χ x).1 - 1 ∈ maximalIdeal B) : IsCont B fun x => (χ x).1 := isCont_char_iff.2 fun r =>
    let ⟨U, h⟩ := Iwasawa.AdicCont.of_sub_one_mem hp s r; Filter.mem_of_superset U.mem_nhds_one h
  let H := (((Units.coeHom B).comp χ).eqLocus ((Units.coeHom B).comp χ')).comap (toCl v.D .univ).toMonoidHom
  have k : IsClosed (H : Set v.D) := ((c s).isClosed_eq (c s')).preimage (map_continuous (toCl v.D .univ))
  have mem {g : D.K.G} (m : g ∈ Dec v) (h : (χ (cl _ _ g.1)).1 = χ' (cl _ _ g.1)) : g.1 ∈ H.map v.D.subtype :=
    ⟨⟨g, m, g.2⟩, by rwa [cl_of_mem (show g.1 ∈ v.D from ⟨m, g.2⟩)] at h, rfl⟩
  obtain ⟨x, rfl⟩ := toCl_surjective _ _ x
  obtain ⟨y, hy, e⟩ := d.marked.toIsOver.D_le (show IsClosed (H.map v.D.subtype : Set (𝔾 p)) from (k.isCompact.image continuous_subtype_val).isClosed)
    (mem (tau_mem d.not_wild) τ) (mem (frob_mem v) φ) x.2
  obtain rfl : y = x := Subtype.ext e
  exact hy

omit hp in
theorem deep_range [Algebra O B] (f : Ser O σ →ₐ[O] B) [l : IsLocalHom f] {χ : S.H →* Bˣ} (s : ∀ x, ¬ IsUnit ((χ x).1 - 1))
    (φ : (χ (S.loc v.place (frob v))).1 ∈ f.range) (τ : (χ (S.loc v.place (tau v))).1 ∈ f.range) (g) : (χ (S.loc v.place g)).1 ∈ f.range := by
  have (b : Bool) : ∃ z, f z = (χ (S.loc v.place (bif b then (frob v).1 else (tau v).1))).1 - 1 := f.range.sub_mem (by cases b <;> assumption) (one_mem _)
  choose z e using this
  obtain ⟨j, hj⟩ := AnalyticLocalRing.ex (O := O) z fun b u => s _ (e b ▸ u.map f)
  have := Rep.isCompleteNoetherianLocal_series_of_finite (O := O) (σ := Bool)
  obtain ⟨ψ, sm, a, b⟩ := deep_ex d (p_mem (.id (Ser O Bool)) inferInstance) (Ser.X_mem true) (Ser.X_mem false)
  rw [S.loc_place]
  exact ⟨j (ψ (cl _ _ g)), deep_ext d (p_mem f.toRingHom ⟨l.1⟩) ((Units.map (f.comp j).toMonoidHom).comp ψ) (χ.comp (S.incl v).toMonoidHom)
    (fun x u => sm x ((Rep.local_comp f j).1 _ (by rw [map_sub, map_one]; exact u))) (fun _ => s _) (by simp [a, hj, e, S.loc_place])
    (by simp [b, hj, e, S.loc_place]) _⟩
end

theorem eval_mem {I : Ideal B} {a : Fin (n + 1) → B} (h : ∀ i, a i ∈ I) (x) : (poly a).eval x ∈ I := by
  simp only [poly, eval_finsetSum, eval_mul, eval_C]
  exact sum_mem fun i _ => I.mul_mem_right _ (h i)

theorem exists_numbers [IsCNL B] (dp : S.IsDeep) (f : 𝕋 O D.K n →+* B) (l : IsLocalHom f) (le : rel₀ O n S ≤ RingHom.ker f) (x : TamePrimeOfLevel S → Fin (n + 1) → B)
    (sp : ∀ v : TamePrimeOfLevel S, ((uT O D.K n).map f).Q v.1 = ∏ i, (X - Polynomial.C (x v i))) :
    ∃ δ, Numbers S ((uT O D.K n).map f) δ ∧ ∀ (v : TamePrimeOfLevel S) i, (δ i (S.loc v.1.1.place (frob v.1.1))).1 - 1 = x v i := by
  have sm (a) : ((uT O D.K n).map f).co a ∈ maximalIdeal B := by rw [Rep.dat_co_map, uT, Rep.dat_co_of]; exact map_nonunit f _ (Ser.X_mem a)
  have ch : ∀ v i, IsChar fun g => ((uT O D.K n).map f).δ v g i := by
    let _ := (f.comp (algebraMap O _)).toAlgebra
    let g : 𝕋 O D.K n →ₐ[O] B := ⟨f, fun _ => rfl⟩
    have : IsLocalHom g := ⟨l.1⟩
    exact ((rel₀_le_ker g).1 le).1
  generalize (uT O D.K n).map f = P at *
  have (v : S.primes) (i : Fin (n + 1)) : ∃ χ : v.1.H →* Bˣ, (∀ x, (χ x).1 - 1 ∈ maximalIdeal B) ∧
      (∀ (w : Wild v.1) (g : Dec v.1), (χ (cl _ _ g.1.1)).1 = P.δ ⟨v, w⟩ g i) ∧ ∀ w : ¬ Wild v.1, (χ (cl _ _ (frob v.1).1)).1 = 1 + x ⟨⟨v, w⟩, v.2⟩ i ∧
      (χ (cl _ _ (tau v.1).1)).1 = 1 + (poly (P.η ⟨v, w⟩)).eval (x ⟨⟨v, w⟩, v.2⟩ i) := by
    by_cases w : Wild v.1
    · obtain ⟨m, g, b⟩ := Fr.exists_basis v.1
      obtain ⟨χ, s, c, e⟩ := b.ex (p_mem f l) (fun k => P.δ ⟨v, w⟩ (g k) i - 1) fun k => sm (.par (.δ ⟨v, w⟩ (g k) i))
      exact ⟨χ, s, fun _ => b.ext c (ch ⟨v, w⟩ i) fun k => (e k).trans (add_sub_cancel ..), (absurd w ·)⟩
    have (u : TamePrimeOfLevel S) : x u i ∈ maximalIdeal B := by
      have := congrArg (Polynomial.eval (x u i)) (sp u)
      rw [eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp), Dat.Q, eval_add, eval_pow, eval_X] at this
      exact Ideal.IsPrime.mem_of_pow_mem inferInstance (n + 1) (eq_neg_of_add_eq_zero_left this ▸ neg_mem (eval_mem (fun k => sm (.a u.1 k)) _))
    obtain ⟨χ, s, e⟩ := deep_ex (TamePrimeOfLevel.deep ⟨⟨v, w⟩, v.2⟩ dp) (p_mem f l) (this ⟨⟨v, w⟩, v.2⟩) (eval_mem (fun k => sm (.η ⟨v, w⟩ k)) (x ⟨⟨v, w⟩, v.2⟩ i))
    exact ⟨χ, s, (absurd · w), fun _ => e⟩
  choose χ s w t using this
  have val (i) {v} (m : v ∈ S.primes) (g) : (∏ u, (χ u i).comp (S.proj u).toMonoidHom) (S.loc v.place g) = χ ⟨v, m⟩ i (cl _ _ g) := by
    rw [MonoidHom.finsetProd_apply, S.loc_place, Fintype.prod_eq_single ⟨v, m⟩]
    exacts [congrArg (χ ⟨v, m⟩ i) (S.proj_incl ⟨v, m⟩ _), fun u ne => (congrArg (χ u i) (S.proj_incl_of_ne (fun h => ne (Subtype.ext h)) _)).trans (map_one _)]
  have φ (v : TamePrimeOfLevel S) (i) : ((∏ u, (χ u i).comp (S.proj u).toMonoidHom) (S.loc v.1.1.place (frob v.1.1))).1 - 1 = x v i := by
    rw [val i v.2]; exact sub_eq_of_eq_add' (t ⟨_, v.2⟩ i v.1.2).1
  refine ⟨fun i => ∏ u, (χ u i).comp (S.proj u).toMonoidHom, ⟨fun i a => (Ideal.Quotient.eq (I := maximalIdeal B)).1 ?_, fun v g i => ?_,
    fun v m => (sp ⟨v, m⟩).trans (Finset.prod_congr rfl fun i _ => by rw [← φ]), fun v m i => ?_⟩, φ⟩
  · rw [MonoidHom.finsetProd_apply, Units.coe_prod, map_prod]
    exact Finset.prod_eq_one fun u _ => Ideal.Quotient.eq.2 (s u i _)
  · rw [val i (v.2.mem S)]; exact w ⟨_, v.2.mem S⟩ i v.2 g
  · rw [φ ⟨v, m⟩, val i m]; exact (t ⟨_, m⟩ i v.2).2

theorem diag_sol [IsCNL B] (hp : (p : B) ∈ maximalIdeal B) {P : Sol D.K n B} (h : IsSol S P) (sm : ∀ a, P.co a ∈ maximalIdeal B) (t : P.t = 0)
    (ch : ∀ v g i, (P.c v g).y i i = P.δ v g i) : ∃ χ : Fin (n + 1) → S.LevelClassGroup →* Bˣ, (∀ i g, (χ i (S.toCl g)).1 = (P.x g).y i i) ∧
    Numbers S P.dat (fun i => (χ i).comp S.art.toMonoidHom) ∧ (∀ v : TamePrime D.K, P.dat.Q v = ∏ i, (X - Polynomial.C ((χ i (S.toCl (frob v.1))).1 - 1))) ∧
    ∀ (v : TamePrime D.K) i, (χ i (S.toCl (tau v.1))).1 = 1 + (poly (P.dat.η v)).eval ((χ i (S.toCl (frob v.1))).1 - 1) := by
  have dv (g : El n B) (i) : (ElementCoordinate.y i i).val g = g.y i i - 1 := by simp [ElementCoordinate.val]
  have s (g i) : (P.x g).y i i - 1 ∈ maximalIdeal B := dv .. ▸ sm (.x g (.y i i))
  have (i : Fin (n + 1)) : ∃ χ : S.LevelClassGroup →* Bˣ, ∀ g, (χ (S.toCl g)).1 = (P.x g).y i i := by
    have one {g} (e : P.x g = 1) : (P.x g).y i i = 1 := by rw [e]; exact Matrix.one_apply_eq i
    let ψ : D.K.G →* Bˣ := MonoidHom.toHomUnits ⟨⟨fun g => (P.x g).y i i, one h.rep.one⟩, fun a b => by simp only [h.rep.mul, groupMul_y_eq_algebraMul, t, triangularAlgebraMul_zero_diag]⟩
    have c : IsCont B fun g => (P.x g).y i i := by simpa only [dv, sub_add_cancel] using (h.rep.cont (.y i i)).add (IsCont.const (1 : B))
    exact ⟨S.desc ψ, fun g => congrArg Units.val (S.desc_toCl (S.has_of_adic _ hp (χ := ψ) (s · i) ((isCont_char_iff (χ := ψ)).1 c)
      fun w o g m => Units.ext (one (h.unr g ⟨w, o, m⟩))) g)⟩
  choose χ e using this
  have q (v : TamePrime D.K) : P.dat.Q v = ∏ i, (X - Polynomial.C ((χ i (S.toCl (frob v.1))).1 - 1)) := by
    rw [Summands₂.Q_dat, Matrix.charpoly_of_upperTriangular]
    · have (i : Fin (n + 1)) : Gal.wt P.t i i = 1 := Finset.prod_eq_one fun j _ => if_neg (by omega)
      simp only [Sol.mat, Matrix.sub_apply, Matrix.one_apply_eq, toMat_apply, this, one_mul, e]
    · intro i k (l : k < i)
      have : Gal.wt P.t i k = 0 := Finset.prod_eq_zero (Finset.mem_univ ⟨k, by omega⟩) ((if_pos ⟨le_rfl, l⟩).trans (congrFun t _))
      simp [Sol.mat, toMat_apply, this, l.ne']
  have τ (v : TamePrime D.K) (i) : (χ i (S.toCl (tau v.1))).1 = 1 + (poly (P.dat.η v)).eval ((χ i (S.toCl (frob v.1))).1 - 1) := by
    have (y : Mat n B) (Q : B[X]) : Summands₂.orderPolyEval 0 y Q i i = Q.eval (y i i) := Q.induction_on (by simp [Summands₂.orderEval_C]) (by simp +contextual [Summands₂.orderPolyEval_add]) fun k a h => by
      rw [pow_succ, ← mul_assoc, Summands₂.orderPolyEval_mul, triangularAlgebraMul_zero_diag, h, Summands₂.orderEval_X, eval_mul_X]
    simp [e, h.chart v, t, Summands₂.orderPolyShift_eq, this, Sol.dat]
  have art {v} (m : v ∈ S.primes) {g} (k : g ∈ Dec v) (i) : (χ i).comp S.art.toMonoidHom (S.loc v.place g) = χ i (S.toCl g) :=
    congrArg (χ i) (S.artin_loc (S.mem_primes.1 m) g k)
  refine ⟨χ, e, ⟨fun i a => ?_, fun v g i => ?_, fun v m => by simp only [art m (frob_mem _), q], fun v m i => by rw [art m (frob_mem _), art m (tau_mem v.2), τ]⟩, q, τ⟩
  · have := s (S.out (S.art a)) i
    rwa [← e, S.toCl_out] at this
  · have k := congrArg (·.y i i) (h.frame v g)
    simp only [groupMul_y_eq_algebraMul, t, triangularAlgebraMul_zero_diag, ch] at k
    have u : (P.j v).y i i - 1 ∈ maximalIdeal B := dv .. ▸ sm (.j v (.y i i))
    rw [art (v.2.mem S) g.2, e]
    exact (isUnit_of_mem_nonunits_one_sub_self _ (sub_mem_comm_iff.1 u)).mul_left_cancel ((mul_comm ..).trans k)

theorem exists_diag {𝔰 : Ideal (𝒰 O D.K n)} (ne : 𝔰 ≠ ⊤) {𝔠 : Cond D.K} (l : 𝔠.all O n S ≤ 𝔰) (t : ∀ j : Fin n, j.1 ∈ 𝔠.zero) :
    letI P := (uT O D.K n).map ((mkₐ O 𝔰).comp (data O D.K n))
    IsCNL (𝒰 O D.K n ⧸ 𝔰) ∧ IsLocalHom ((mkₐ O 𝔰).comp (data O D.K n)) ∧
    ∃ χ : Fin (n + 1) → S.LevelClassGroup →* (𝒰 O D.K n ⧸ 𝔰)ˣ, (∀ i g, (χ i (S.toCl g)).1 = Ideal.Quotient.mk 𝔰 (((uS O D.K n).x g).y i i)) ∧
    Numbers S P (fun i => (χ i).comp S.art.toMonoidHom) ∧ (∀ v : TamePrime D.K, P.Q v = ∏ i, (X - Polynomial.C ((χ i (S.toCl (frob v.1))).1 - 1))) ∧
    ∀ (v : TamePrime D.K) i, (χ i (S.toCl (tau v.1))).1 = 1 + (poly (P.η v)).eval ((χ i (S.toCl (frob v.1))).1 - 1) := by
  have := Fact.mk ne
  have le : sols O n S ≤ 𝔰 := le_sup_left.trans l
  have c := isCNL_of_surjective_of_nontrivial _ (Ideal.Quotient.factor_surjective le)
  have z {r} (h : 𝔠.Eqn O (uS O D.K n).toLoc r) : r ∈ 𝔰 := l (Ideal.mem_sup_right (Ideal.subset_span h))
  rw [show (uT O D.K n).map ((mkₐ O 𝔰).comp (data O D.K n)) = ((uS O D.K n).map (Ideal.Quotient.mk 𝔰)).dat by rw [Sol.dat_map, ← map_data]; rfl]
  exact ⟨c, Rep.local_comp .., diag_sol (P := (uS O D.K n).map (Ideal.Quotient.mk 𝔰)) (p_mem (Ideal.Quotient.mk 𝔰) inferInstance)
    ((sols_le_ker (mkₐ O 𝔰)).1 fun _ h => Ideal.Quotient.eq_zero_iff_mem.2 (le h))
    (fun a => by rw [Rep.sol_co_map]; exact map_nonunit _ _ (Rep.universalSolution_coord_mem_maximalIdeal a)) (funext fun j => Ideal.Quotient.eq_zero_iff_mem.2 (z (.zero j (t j))))
    fun v g i => Ideal.Quotient.eq.2 (z (.chr v g i))⟩

variable (S) in
structure IsOne (P : Dat D.K m B) (χ : S.H →* Bˣ) : Prop where
  small : ∀ a, ¬ IsUnit ((χ a).1 - 1)
  glob : ∀ a ∈ S.U, χ a = 1
  wild : ∀ (v : WildPrime D.K) (g : Dec v.1), χ (S.loc v.1.place g.1) = P.δ v g 0
  φ : ∀ v : TamePrimeOfLevel S, χ (S.loc v.1.1.place (frob v.1.1)) = 1 - P.a v.1 0
  τ : ∀ v : TamePrimeOfLevel S, χ (S.loc v.1.1.place (tau v.1.1)) = 1 + P.η v.1 0

theorem Q_one (e : m = 0) (P : Dat D.K m B) (v) : P.Q v = X - Polynomial.C (-P.a v 0) := by subst e; simp [Dat.Q, poly]

theorem one_val {P : Dat D.K 0 B} {v y z} {x : Fin 1 → B} (q : P.Q v = ∏ i, (X - Polynomial.C (x i - 1))) (t : y = 1 + (poly (P.η v)).eval z) :
    x 0 = 1 - P.a v 0 ∧ y = 1 + P.η v 0 := by
  rw [Q_one rfl, Fin.prod_univ_one, sub_right_inj, C_inj] at q
  exact ⟨by linear_combination -q, by simpa [poly] using t⟩

theorem isOne {P : Dat D.K 0 B} {χ : Fin 1 → S.LevelClassGroup →* Bˣ} (h : Numbers S P fun i => (χ i).comp S.art.toMonoidHom) : IsOne S P ((χ 0).comp S.art.toMonoidHom) :=
  have k (v : TamePrimeOfLevel S) := one_val (h.roots v.1 v.2) (h.chart v.1 v.2 0)
  ⟨h.small 0, fun _ u => (congrArg (χ 0) u).trans (map_one _), fun v g => h.wild v g 0, fun v => (k v).1, fun v => (k v).2⟩

variable (C) in
def IsSum (P : Dat D.K n B) (P₁ : Dat D.K C.k B) (P₂ : Dat D.K C.k' B) : Prop := ∀ r, C.Eqn P P₁ P₂ r → r = 0

namespace IsSum
variable {P : Dat D.K n B} {P₁ : Dat D.K C.k B} {P₂ : Dat D.K C.k' B} (h : IsSum C P P₁ P₂) (e : C.k' = 0)
include h

theorem Q (v) : P.Q v = P₁.Q v * P₂.Q v := sub_eq_zero.1 (Polynomial.ext fun i => h _ (.Q v i))

theorem mem (M : Subring B) (m : ∀ a, P.co a ∈ M) (m₂ : ∀ a, P₂.co a ∈ M) (a) : P₁.co a ∈ M := by
  have lift {k} {P : Dat D.K k B} (m : ∀ a, P.co a ∈ M) : ∃ P' : Dat D.K k M, P'.map M.subtype = P :=
    ⟨.of fun a => ⟨_, m a⟩, (Rep.dat_map_of ..).trans (Rep.dat_of_co P)⟩
  obtain ⟨⟨P, rfl⟩, P₂, rfl⟩ := And.intro (lift m) (lift m₂)
  have q (v) : (P.Q v /ₘ P₂.Q v).map M.subtype = P₁.Q v := by
    rw [map_divByMonic _ (Summands₂.mon_Q ..).monic, ← Summands₂.Q_map, ← Summands₂.Q_map, h.Q, mul_comm, mul_divByMonic_cancel_left _ (Summands₂.mon_Q ..).monic]
  have eq {x y : B} (h : x - y = 0) (m : x ∈ M) : y ∈ M := sub_eq_zero.1 h ▸ m
  obtain (_ | ⟨v, g, i⟩) | ⟨v, i⟩ | ⟨v, i⟩ := a
  · exact eq (h _ .w) P.w.2
  · exact M.sub_mem (eq (h _ (.δ v g i)) (P.δ ..).2) M.one_mem
  · refine eq (h _ (.η v i)) ?_
    rw [← q, Summands₂.η_map, ← map_modByMonic _ (monic_of_injective M.subtype_injective (by rw [q]; exact (Summands₂.mon_Q ..).monic)), coeff_map]
    exact Subtype.prop _
  · refine eq (x := (P₁.Q v).coeff i) (by simp [Dat.Q, Dat.co, Summands₂.coeff_poly, i.2.ne]) ?_
    rw [← q, coeff_map]; exact Subtype.prop _

include e

theorem root (v) : (P.Q v).eval (-P₂.a v 0) = 0 := by simp [h.Q, Q_one e]

theorem η (v) : (poly (P.η v)).eval (-P₂.a v 0) = P₂.η v 0 := by
  rw [← sub_eq_zero.1 (h _ (.η' v 0)), Q_one e, modByMonic_X_sub_C_eq_C_eval]; simp

theorem contributes [IsCNL B] (dp : S.IsDeep) (hp : (p : B) ∈ maximalIdeal B) {δ χ} (nb : Numbers S P δ) (o : IsOne S P₂ χ) (i : TamePrimeOfLevel S → Fin (n + 1))
    (hi : ∀ v : TamePrimeOfLevel S, -P₂.a v.1 0 = (δ (i v) (S.loc v.1.1.place (frob v.1.1))).1 - 1) : ∃ I, S.Contributes (fun a => ∏ k, δ k (a k)) I ∧
      (∀ v, Wild v.1 → I v = {sh C.c' (0 : Fin (C.k' + 1))}) ∧ ∀ v : TamePrimeOfLevel S, I ⟨_, v.2⟩ = {i v} := by
  obtain ⟨j, jw, jt⟩ : ∃ j : S.primes → Fin (n + 1), (∀ v, Wild v.1 → j v = sh C.c' (0 : Fin (C.k' + 1))) ∧ ∀ v : TamePrimeOfLevel S, j ⟨_, v.2⟩ = i v :=
    ⟨fun v => if w : Wild v.1 then sh C.c' (0 : Fin (C.k' + 1)) else i ⟨⟨v, w⟩, v.2⟩, fun _ w => dif_pos w, fun v => dif_neg v.1.2⟩
  have key (v : S.primes) (x) : δ (j v) (S.incl v x) = χ (S.incl v x) := Units.ext <| by
    by_cases w : Wild v.1
    · obtain ⟨g, rfl⟩ : ∃ g : Dec v.1, cl _ _ g.1.1 = x := let ⟨g, e⟩ := toCl_surjective _ _ x; ⟨⟨⟨g, g.2.2⟩, g.2.1⟩, (cl_of_mem g.2).trans e⟩
      rw [jw v w, ← S.loc_place, nb.wild ⟨v, w⟩, o.wild ⟨v, w⟩]
      exact sub_eq_zero.1 (h _ (.δ' ..))
    obtain ⟨v, rfl⟩ : ∃ u : TamePrimeOfLevel S, v = ⟨_, u.2⟩ := ⟨⟨⟨v, w⟩, v.2⟩, rfl⟩
    have a : (δ (i v) (S.loc v.1.1.place (frob v.1.1))).1 = χ (S.loc v.1.1.place (frob v.1.1)) := by linear_combination -hi v - o.φ v
    have b := nb.chart v.1 v.2 (i v)
    rw [← hi, h.η e, ← o.τ] at b
    rw [S.loc_place] at a b
    rw [jt]
    exact deep_ext (v.deep dp) hp ((δ (i v)).comp (S.incl _).toMonoidHom) (χ.comp (S.incl _).toMonoidHom) (fun _ => nb.small _ _) (fun _ => o.small _) a b x
  refine ⟨fun v => {j v}, ⟨⟨1, one_pos, by have := C.sum; omega, fun _ => rfl⟩, fun a u => .trans ?_ ((congrArg χ (S.prod_incl_proj a)).trans (o.glob a u))⟩,
    fun v w => congrArg _ (jw v w), fun v => congrArg _ (jt v)⟩
  change ∏ k, δ k (S.part {v | k ∈ ({j v} : Finset _)} a) = _
  simp only [Fld.Lev.part, S.lift_eq_prod, map_prod]
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun v _ => (Fintype.prod_eq_single (j v) fun k ne => by simp [ne]).trans (by simp [key])

end ArtinAllFields.EF.RankInduction₂.Purity₃.EndLemmas.IsSum
