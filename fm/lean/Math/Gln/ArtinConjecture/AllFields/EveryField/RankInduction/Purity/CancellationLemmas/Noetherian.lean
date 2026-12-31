import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.GeometryDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.GaloisDerivations
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.CancellationLemmas₂
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Filter Function
section
variable {O σ τ B : Type} [CommRing O] [IsCNL O] [CommRing B]

theorem noeth_le {I J : Ideal B} (l : I ≤ J) (_ : IsNoetherianRing (B ⧸ I)) : IsNoetherianRing (B ⧸ J) :=
  isNoetherianRing_of_surjective _ _ _ (Ideal.Quotient.factor_surjective l)

theorem noeth_inf {I J : Ideal B} (i : IsNoetherianRing (B ⧸ I)) (j : IsNoetherianRing (B ⧸ J)) : IsNoetherianRing (B ⧸ I ⊓ J) := by
  have k (I : Ideal B) : IsNoetherian B (B ⧸ I) ↔ IsNoetherianRing (B ⧸ I) :=
    LinearMap.isNoetherian_iff_of_bijective (σ := Ideal.Quotient.mk I) ⟨⟨id, fun _ _ => rfl⟩, fun _ _ => rfl⟩ bijective_id
  rw [← k] at i j ⊢
  have e : LinearMap.ker (I.mkQ.prod J.mkQ) = I ⊓ J := by rw [LinearMap.ker_prod, Submodule.ker_mkQ, Submodule.ker_mkQ]
  rw [← e]
  exact isNoetherian_of_linearEquiv (LinearMap.quotKerEquivRange _).symm

theorem exists_congr [Algebra O B] [IsLocalRing B] [AnalyticLocalRing O B] (J : Ideal B) (f : Ser O σ →ₐ[O] B) [IsLocalHom f] (g : Ser O τ →ₐ[O] B)
    (h : ∀ i, ∃ x, f (Ser.X O i) - g x ∈ J) (r) : ∃ x, f r - g x ∈ J := by
  obtain rfl | ne := eq_or_ne J ⊤
  · exact ⟨0, trivial⟩
  choose x hx using h
  obtain ⟨e, he⟩ := AnalyticLocalRing.ex (O := O) x fun i (u : IsUnit _) =>
    (Submodule.sub_mem_iff_right _ ((Ser.isLocalHom_iff f).1 ‹_› i)).1 (le_maximalIdeal ne (hx i)) (u.map g)
  exact ⟨e r, Ser.sub_mem f (g.comp e) (fun i => by rw [AlgHom.comp_apply, he]; exact hx i) r⟩

theorem exists_onto [IsNoetherianRing B] (π : Ser O σ →+* B) (su : Surjective π) :
    ∃ (τ : Type) (_ : Finite τ) (e : Ser O τ →ₐ[O] Ser O σ), Surjective (π.comp e.toRingHom) := by
  cases subsingleton_or_nontrivial B
  · exact ⟨Empty, inferInstance, Ser.ev O 0, fun _ => ⟨0, Subsingleton.elim ..⟩⟩
  have := IsLocalRing.of_surjective' π su
  have := su.isLocalHom
  have m {r} : π r ∈ maximalIdeal B ↔ r ∈ maximalIdeal _ := (isUnit_map_iff π r).not
  obtain ⟨n, t, ht⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (maximalIdeal B))
  obtain ⟨t, rfl⟩ := su.comp_left t
  obtain ⟨e, he⟩ := AnalyticLocalRing.ex (O := O) t fun i => m.1 (ht.le (Submodule.subset_span ⟨i, rfl⟩))
  obtain ⟨q, -⟩ := Ser.exists_equiv (O := O) (σ := Fin n)
  have : IsCNL (Ser O (Fin n)) := isCNL_of_surjective_of_nontrivial q.symm.toAlgHom.toRingHom q.symm.surjective
  have eq : (maximalIdeal _).map (π.comp e.toRingHom) = maximalIdeal B := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun x hx => m.2 fun u => hx (IsUnit.of_map e _ u)) (ht.ge.trans (Submodule.span_le.2 ?_))
    rintro _ ⟨i, rfl⟩
    simpa [he] using Ideal.mem_map_of_mem (π.comp e.toRingHom) (Ser.X_mem (O := O) i)
  have : IsHausdorff ((maximalIdeal _).map (π.comp e.toRingHom)) B := by rw [eq]; infer_instance
  refine ⟨_, inferInstance, e, surjective_of_mk_map_comp_surjective (I := maximalIdeal _) _ fun y => ?_⟩
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective.comp su y
  exact ⟨algebraMap O _ (Ser.const O r), (Ideal.Quotient.eq.2 (eq.ge (by simpa using m.2 (Ser.sub_const_mem_max r)))).symm⟩

def upTo (J : Ideal (Ser O σ)) (s : Finset σ) : Subring (Ser O σ) :=
  ((Ideal.Quotient.mk J).comp ((SerAux.inc O s).comp (SerAux.res O s)).toRingHom).range.comap (Ideal.Quotient.mk J)

variable {J : Ideal (Ser O σ)} {s : Finset σ}

theorem mem_upTo {r} : r ∈ upTo J s ↔ ∃ x, r - (SerAux.inc O s).comp (SerAux.res O s) x ∈ J := _root_.exists_congr fun _ => eq_comm.trans Ideal.Quotient.eq

theorem upTo_sub {a b} (h : a - b ∈ J) (m : b ∈ upTo J s) : a ∈ upTo J s := by
  rw [upTo, Subring.mem_comap] at m ⊢; rwa [Ideal.Quotient.eq.2 h]

variable (J) in
theorem ev_upTo (r) : ∀ᶠ s in atTop, r ∈ upTo J s := (SerAux.inc_res r).mono fun _ e => ⟨r, congrArg _ e⟩

theorem ev_range (f : Ser O τ →ₐ[O] Ser O σ) (_ : IsNoetherianRing (_ ⧸ J.comap f)) : ∀ᶠ s in atTop, ∀ r, f r ∈ upTo J s := by
  obtain ⟨ι, _, e, su⟩ := exists_onto (Ideal.Quotient.mk (J.comap f)) Ideal.Quotient.mk_surjective
  filter_upwards [eventually_all.2 fun i => ev_upTo J (f.comp e (Ser.X O i))] with s h r
  obtain ⟨x, hx⟩ := su (Ideal.Quotient.mk _ r)
  refine upTo_sub ?_ (mem_upTo.2 (exists_congr J (f.comp e) _ (fun i => mem_upTo.1 (h i)) x))
  rw [AlgHom.comp_apply, ← map_sub]; exact Ideal.mem_comap.1 (Ideal.Quotient.eq.1 hx.symm)

theorem noeth_of_upTo (h : ∀ i, Ser.X O i ∈ upTo J s) : IsNoetherianRing (_ ⧸ J) := by
  refine isNoetherianRing_of_surjective _ _ ((Ideal.Quotient.mk J).comp (SerAux.inc O s).toRingHom) (Ideal.Quotient.mk_surjective.forall.2 fun r => ?_)
  obtain ⟨x, e⟩ := exists_congr J (.id O _) _ (fun i => mem_upTo.1 (h i)) r
  exact ⟨SerAux.res O s x, (Ideal.Quotient.eq.2 e).symm⟩
end

variable {p : ℕ} [Fact p.Prime] {O B : Type} [CommRing O] [IsScal p O] [CommRing B] {D : Setting p} {n : ℕ} {S : D.K.Lev} {C : Cut n}

theorem sh_cases (C : Cut n) (i : Fin (n + 1)) : (∃ j : Fin (C.k + 1), sh C.c j = i) ∨ ∃ j : Fin (C.k' + 1), sh C.c' j = i := by
  have k (c k : ℕ) (h : c ≤ i.1 ∧ i.1 ≤ c + k) : ∃ j : Fin (k + 1), sh c j = i :=
    ⟨⟨i - c, by omega⟩, Fin.ext (by rw [sh, Fin.val_ofNat, Nat.add_sub_cancel' h.1, Nat.mod_eq_of_lt i.2])⟩
  refine Or.imp (k _ _) (k _ _) ?_
  have := C.sum
  unfold Cut.c Cut.c'
  cases C.first <;> simp only [cond_true, cond_false] <;> omega

theorem noeth_prod {J : Ideal (C.𝕋₃ O D.K)} {I I'} (l : C.prod I I' ≤ J) (l₀ : rel₀ O n S ≤ J.comap (C.in₀ O D.K))
    (a : IsNoetherianRing (_ ⧸ J.comap (C.in₁ O D.K))) (b : IsNoetherianRing (_ ⧸ J.comap (C.in₂ O D.K))) : IsNoetherianRing (_ ⧸ J) := by
  obtain ⟨s, h₁, h₂, h₀⟩ := ((ev_range _ a).and ((ev_range _ b).and ((S.primes.subtype (¬ Wild ·)).eventually_all.2 fun v _ =>
    eventually_all.2 fun i => ev_upTo J (C.in₀ O D.K (Ser.X O (.η v i)))))).exists
  refine noeth_of_upTo (s := s) ?_
  have sub := @upTo_sub O _ _ _ J s
  generalize upTo J s = A at *
  have eqn {x y} (h : C.Eqn ((uT O D.K n).map (C.in₀ O D.K)) ((uT O D.K _).map (C.in₁ O D.K)) ((uT O D.K _).map (C.in₂ O D.K)) (x - y)) : y ∈ A → x ∈ A :=
    sub (l (Ideal.mem_sup_right (Ideal.subset_span h)))
  have var {τ : Type} (f : τ → _) (i) (h : Ser.ev O (fun a => Ser.X O (f a)) (Ser.X O i) ∈ A) : Ser.X O (f i) ∈ A := by
    rwa [Ser.ev_X fun _ => Ser.X_mem _] at h
  refine Sum.rec (fun i => var .inl i ?_) (Sum.rec (fun i => var (fun a => .inr (.inl a)) i (h₁ _)) fun i => var (fun a => .inr (.inr a)) i (h₂ _))
  change C.in₀ O D.K _ ∈ A
  rcases i with (_ | ⟨v, g, i⟩) | ⟨v, i⟩ | ⟨v, i⟩
  · exact eqn .w (h₁ _)
  · suffices C.in₀ O D.K (1 + Ser.X O (.par (.δ v g i))) ∈ A by simpa using A.sub_mem this A.one_mem
    obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := sh_cases C i
    exacts [eqn (.δ v g j) (h₁ _), eqn (.δ' v g j) (h₂ _)]
  · by_cases m : v.1 ∈ S.primes
    · exact h₀ v (Finset.mem_subtype.2 m) i
    refine sub ?_ A.zero_mem
    rw [sub_zero]
    refine l₀ ?_
    simp only [rel₀, Ser.cut, Ideal.mem_iInf]
    exact fun _ _ _ _ _ _ h => congrFun (h.2 v m) i
  have co {m} (P : Dat D.K m (C.𝕋₃ O D.K)) (h : ∀ i, P.a v i ∈ A) (k) : (P.Q v).coeff k ∈ A := by
    have x (j : ℕ) : (Polynomial.X ^ j).coeff k ∈ A := by rw [Polynomial.coeff_X_pow]; split_ifs; exacts [A.one_mem, A.zero_mem]
    simp only [Dat.Q, poly, Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    exact A.add_mem (x _) (A.sum_mem fun i _ => A.mul_mem (h i) (x _))
  have e (P : Dat D.K n (C.𝕋₃ O D.K)) : (P.Q v).coeff i = P.a v i := by simp [Dat.Q, poly, Polynomial.coeff_X_pow, i.2.ne, Fin.val_inj]
  have q (P A A') := Cut.Eqn.Q (R := C.𝕋₃ O D.K) (C := C) (P := P) (A := A) (B := A') v i
  simp only [Polynomial.coeff_sub] at q
  have := eqn (q _ _ _)
  rw [e, Polynomial.coeff_mul] at this
  exact this (A.sum_mem fun _ _ => A.mul_mem (co _ (fun _ => h₁ _) _) (co _ (fun _ => h₂ _) _))

theorem rankOne_element_ext₂ {x y : El 0 B} (h : x.y 0 0 = y.y 0 0) : x = y :=
  El.ext (Matrix.ext fun i k => by rwa [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero k]) (Subsingleton.elim ..)

theorem noeth_ker [IsCNL B] [Algebra O B] (π : 𝒰 O D.K 0 →ₐ[O] B) [IsLocalHom π] (l : sols O 0 S ≤ RingHom.ker π) :
    IsNoetherianRing (_ ⧸ RingHom.ker (π.comp (data O D.K 0))) := by
  have : IsLocalHom (algebraMap O B) := ⟨fun a u => (AnalyticLocalRing.loc (O := O) (B := 𝒰 O D.K 0)).1 a (IsUnit.of_map π _ (by rwa [π.commutes]))⟩
  have dat (f : 𝒰 O D.K 0 →ₐ[O] B) : (uT O D.K 0).map (f.comp (data O D.K 0)) = ((uS O D.K 0).map f).dat :=
    (congrArg (Dat.map f) map_data).trans (Sol.dat_map _ f.toRingHom).symm
  have s := (sols_le_ker π).1 l
  have m (a) : ((uS O D.K 0).map π).co a ∈ maximalIdeal B := by rw [Rep.sol_co_map]; exact fun u => Rep.universalSolution_coord_mem_maximalIdeal a (IsUnit.of_map π _ u)
  have tr (g) : (((uS O D.K 0).map π).x g).y 0 0 ∈ (π.comp (data O D.K 0)).range :=
    ⟨_, ((RingHom.sub_mem_ker_iff _).1 (l (data_T S g))).trans (congrArg π (by simp [Sol.mat, Matrix.trace, toMat_apply, wt]))⟩
  have d := dat π
  have lo := Rep.local_comp π (data O D.K 0)
  generalize (uS O D.K 0).map π = P at s m tr d
  generalize π.comp (data O D.K 0) = h at tr d lo
  have mul (x y : El 0 B) : (groupLaw₂ P.t x y).y 0 0 = x.y 0 0 * y.y 0 0 := by simp [orderMul_apply, cst]
  have c (v : WildPrime D.K) (g : Dec v.1) : P.c v g = P.x g := rankOne_element_ext₂ <| by
    have u : IsUnit ((P.j v).y 0 0) := isUnit_of_mem_nonunits_one_sub_self _ (by simpa [Sol.co, ElementCoordinate.val] using neg_mem (m (.j v (.y 0 0))))
    refine u.mul_left_cancel ?_
    rw [← mul, ← s.frame, mul, mul_comm]
  obtain ⟨P', s', m', d', r⟩ : ∃ P' : Sol D.K 0 B, IsSol S P' ∧ (∀ a, P'.co a ∈ maximalIdeal B) ∧ P'.dat = P.dat ∧ ∀ a, P'.co a ∈ h.range := by
    refine ⟨{ P with j := fun _ => 1 }, ⟨s.1, s.rep, s.unr, s.chart, s.η_zero, fun v g => rankOne_element_ext₂ ?_⟩, ?_, rfl, ?_⟩
    · simp only [mul, c]; exact mul_comm ..
    · rintro (a | ⟨g, a⟩ | ⟨v, i⟩ | ⟨v, a⟩)
      exacts [m (.loc a), m (.x g a), m (.η v i), by simp only [Sol.co, Rep.val_one, zero_mem]]
    have k (a) : P.dat.co a ∈ h.range := by rw [← d, Rep.dat_co_map]; exact ⟨_, rfl⟩
    have x (g) (a : ElementCoordinate 0) : a.val (P.x g) ∈ h.range := by
      rcases a with ⟨i, k⟩ | j
      · rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero k]; exact h.range.sub_mem (tr g) h.range.one_mem
      · exact j.elim0
    rintro ((a | j | ⟨v, g, a⟩) | ⟨g, a⟩ | ⟨v, i⟩ | ⟨v, a⟩)
    exacts [k (.par a), j.elim0, by simp only [Sol.co, Loc.co, c, x], x g a, k (.η v i), by simp only [Sol.co, Rep.val_one, zero_mem]]
  obtain ⟨e, rfl⟩ : ∃ e : 𝒰 O D.K 0 →ₐ[O] B, (uS O D.K 0).map e = P' := ⟨_, Sol.map_hom m'⟩
  simp only [Rep.sol_co_map, uS, Rep.sol_co_of] at m' r
  have := (Ser.isLocalHom_iff e).2 m'
  have := Rep.local_comp e (data O D.K 0)
  have eq : e.comp (data O D.K 0) = h := by rw [← Dat.hom_map (e.comp _), dat, d', ← d, Dat.hom_map]
  have ra : e.range = h.range := le_antisymm (by
    rintro _ ⟨a, rfl⟩
    exact (exists_congr ⊥ e h (fun i => (r i).imp fun _ e => sub_eq_zero.2 e.symm) a).imp fun _ e => (sub_eq_zero.1 e).symm) (eq ▸ AlgHom.range_comp_le_range ..)
  have := noeth_le ((sols_le_ker e).2 s') inferInstance
  exact isNoetherianRing_of_ringEquiv _ (((Ideal.quotientKerEquivRange e).trans (Subalgebra.equivOfEq _ _ ra)).trans (Ideal.quotientKerEquivRange h).symm).toRingEquiv

theorem noeth_one (e : n = 0) {I : Ideal (𝒰 O D.K n)} (l : sols O n S ≤ I) : IsNoetherianRing (_ ⧸ hecke I) := by
  subst e
  have : IsLocalHom (Ideal.Quotient.mkₐ O (sols O 0 S)) := ⟨(IsLocalHom.of_surjective (Ideal.Quotient.mk (sols O 0 S)) Ideal.Quotient.mk_surjective).1⟩
  exact noeth_le (fun _ h => l (Ideal.Quotient.eq_zero_iff_mem.1 h)) (noeth_ker (Ideal.Quotient.mkₐ O (sols O 0 S)) Ideal.mk_ker.ge)

theorem ends_le {J : Ideal (C.𝕋₃ O D.K)} (l : ends₃ O C S ≤ J) : hecke (Cond.all O C.k' {} S) ≤ J.comap (C.in₂ O D.K) :=
  Ideal.map_le_iff_le_comap.1 (le_trans (le_sup_of_le_left (le_sup_of_le_left le_sup_right)) l)

theorem noeth_ends (e : C.k' = 0) {J : Ideal (C.𝕋₃ O D.K)} (l : ends₃ O C S ≤ J) (a : IsNoetherianRing (_ ⧸ J.comap (C.in₁ O D.K))) : IsNoetherianRing (_ ⧸ J) :=
  noeth_prod (le_sup_left.trans l) (Ideal.map_le_iff_le_comap.1 (le_sup_right.trans l)) a (noeth_le (ends_le l) (noeth_one (S := S) e le_sup_left))

end ArtinAllFields.EF.RankInduction₂.Purity₃.CancellationLemmas₂
