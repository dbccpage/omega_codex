import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Unobstructedness
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Summands.Twist
namespace ArtinAllFields.EF.RankInduction₂
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing Ideal.Quotient
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev} {c k c' k' : ℕ} {𝔶 𝔶' : Ideal (𝒰 O D.K n)} {𝔠 : Cond D.K} {B : Type} [CommRing B]

variable (O D n) in
noncomputable def tIdeal (Z : Set ℕ) : Ideal (𝒰 O D.K n) := .span ((uS O D.K n).t '' {j | j.1 ∈ Z})

namespace Summands₂
theorem universalSolution_coord_eq_X (a) : (uS O D.K n).co a = Ser.X O a := co_of ..
theorem universalSolution_coord_mem (a) : (uS O D.K n).co a ∈ maximalIdeal _ := by rw [universalSolution_coord_eq_X]; exact Ser.X_mem a
theorem t_zero {Z} {I : Ideal (𝒰 O D.K n)} (t : tIdeal O D n Z ≤ I) (j : Fin n) (h : j.1 ∈ Z) : ((uS O D.K n).map (mkₐ O I)).t j = 0 :=
  eq_zero_iff_mem.2 (t (Ideal.subset_span ⟨j, h, rfl⟩))
theorem mk_local {I : Ideal (𝒰 O D.K n)} (h : I ≠ ⊤) : IsLocalHom (mkₐ O I) :=
  have := Ideal.Quotient.nontrivial_iff.2 h; ⟨(IsLocalHom.of_surjective (Ideal.Quotient.mk I) mk_surjective).1⟩
end Summands₂

theorem map_subMap (h : c + k ≤ n) : (uS O D.K k).map (subMap O D.K n c k) = (uS O D.K n).sub c k :=
  Sol.map_hom (Summands₂.sub_mem Summands₂.universalSolution_coord_mem h)
theorem Cut.map_other (C : Cut n) : (uS O D.K C.k').map (C.other O D.K) = { (uS O D.K n).sub C.c' C.k' with w := 0 } := by
  refine Sol.map_hom fun a => ?_
  have := Summands₂.sub_mem (Summands₂.universalSolution_coord_mem (O := O)) (Summands₂.cut_le' C) a
  rcases a with ((_ | _) | _ | _) | _ | _ | _
  · exact zero_mem _
  all_goals exact this
theorem Cut.other_sub (C : Cut n) (r) : (uS O D.K n).w ∣ C.other O D.K r - subMap O D.K n C.c' C.k' r := by
  refine Ideal.mem_span_singleton.1 (Ser.sub_mem _ _ (fun a => ?_) r)
  rw [← Summands₂.universalSolution_coord_eq_X, ← Summands₂.co_map, ← Summands₂.co_map, C.map_other, map_subMap (Summands₂.cut_le' C)]
  rcases a with ((_ | _) | _ | _) | _ | _ | _ <;> simp only [Sol.co, Loc.co, Par.co, sub_self, zero_mem]
  exact sub_mem (zero_mem _) (Ideal.mem_span_singleton_self _)
theorem IsSol.sub [IsLocalRing B] {P : Sol D.K n B} (s : IsSol S P) (m : ∀ a, P.co a ∈ maximalIdeal B) (h : c + k ≤ n)
    (t : ∀ j : Fin n, j.1 ∈ ends c k → P.t j = 0) : IsSol S (P.sub c k) := Summands₂.isSol_sub s m h t
theorem sols_le_summand (h : c + k ≤ n) : sols O k S ≤ summand (sols O n S ⊔ tIdeal O D n (ends c k)) c k := by
  suffices ∀ I, sols O n S ≤ I → tIdeal O D n (ends c k) ≤ I → sols O k S ≤ summand I c k from this _ le_sup_left le_sup_right
  intro I s t r hr
  rcases eq_or_ne I ⊤ with rfl | ne
  · trivial
  have := isNoetherianRing_of_surjective _ _ _ (factor_surjective s)
  have := Ser.isCompleteNoetherianLocal_series_quotient ne
  have := Summands₂.mk_local ne
  have : IsLocalHom ((mkₐ O I).comp (subMap O D.K n c k)) := ⟨fun _ u => .of_map (subMap O D.K n c k) _ (.of_map (mkₐ O I) _ u)⟩
  have H := ((sols_le_ker (mkₐ O I)).1 fun r a => eq_zero_iff_mem.2 (s a)).sub
    (fun a => by rw [Summands₂.co_map]; exact fun u => Summands₂.universalSolution_coord_mem a (.of_map (mkₐ O I) _ u)) h (Summands₂.t_zero t)
  rw [← Summands₂.sub_map, ← map_subMap h] at H
  exact Ideal.mem_comap.2 (eq_zero_iff_mem.1 ((sols_le_ker ((mkₐ O I).comp (subMap O D.K n c k))).2 H hr))
theorem subMap_subMap (h : c + k ≤ n) (h' : c' + k' ≤ k) (r) :
    subMap O D.K n c k (subMap O D.K k c' k' r) - subMap O D.K n (c + c') k' r ∈ tIdeal O D n (ends c k ∪ ends (c + c') k') := by
  generalize e : tIdeal O D n _ = I
  rcases eq_or_ne I ⊤ with rfl | ne
  · trivial
  have := Summands₂.mk_local ne
  refine Ser.sub_mem ((subMap O D.K n c k).comp (subMap O D.K k c' k')) _ (fun a => Ideal.Quotient.eq.1 ?_) r
  rw [← mkₐ_eq_mk O, AlgHom.comp_apply, ← Summands₂.universalSolution_coord_eq_X]
  simp only [← Summands₂.co_map, map_subMap h, map_subMap h', map_subMap (show c + c' + k' ≤ n by omega), Summands₂.sub_map]
  rw [Summands₂.sub_sub h h' (fun j a => Summands₂.t_zero e.le j (.inl a)) fun j a => Summands₂.t_zero e.le j (.inr a)]
theorem Cut.data₃_comp (C : Cut n) : (C.data₃ O D.K).comp (C.in₀ O _) = data O _ n ∧
    (C.data₃ O D.K).comp (C.in₁ O _) = (C.constituentSubMap O _).comp (data O _ _) ∧ (C.data₃ O D.K).comp (C.in₂ O _) = (C.other O _).comp (data O _ _) := by
  have m {σ τ : Type} (f : Ser O σ →ₐ[O] Ser O τ) {r} (h : r ∈ maximalIdeal _) : f r ∈ maximalIdeal _ := fun u => h (.of_map f _ u)
  refine ⟨?_, ?_, ?_⟩ <;> refine Ser.hom_ext _ _ fun a => (congrArg (C.data₃ O D.K) (Ser.ev_X (fun _ => Ser.X_mem _) a)).trans (Ser.ev_X ?_ _)
  all_goals
    rintro (a | a | a)
    exacts [m _ (Ser.X_mem a), m _ (m _ (Ser.X_mem a)), m _ (m _ (Ser.X_mem a))]
theorem Cut.prod_le (C : Cut n) {I : Ideal (𝒰 O D.K n)} (t : tIdeal O D n {C.edge} ≤ I) :
    C.prod (hecke (I.comap (C.constituentSubMap O _))) (hecke (I.comap (C.other O _))) ≤ I.comap (C.data₃ O _) := by
  obtain ⟨e₀, e₁, e₂⟩ := C.data₃_comp (O := O) (D := D)
  refine sup_le (sup_le (Ideal.map_le_iff_le_comap.2 fun r h => ?_) (Ideal.map_le_iff_le_comap.2 fun r h => ?_)) (Ideal.span_le.2 fun r h => ?_)
  · rwa [Ideal.comap_comapₐ, e₁]
  · rwa [Ideal.comap_comapₐ, e₂]
  have key {k} {i : 𝕋 O D.K k →ₐ[O] _} {g : 𝒰 O D.K k →ₐ[O] 𝒰 O D.K n} (e : (C.data₃ O D.K).comp i = g.comp (data O _ _)) :
      (((uT O _ k).map i).map (C.data₃ O D.K)).map (mkₐ O I) = (((uS O _ k).map g).map (mkₐ O I)).dat := by
    refine .trans ?_ ((uS O _ k).dat_map ((mkₐ O I).comp g).toRingHom).symm
    rw [← map_data]
    exact congrArg (fun f : _ →ₐ[O] _ => ((uT O D.K k).map f).map (mkₐ O I)) e
  rcases eq_or_ne I ⊤ with rfl | ne
  · trivial
  have := Summands₂.mk_local ne
  have H := Summands₂.eqn_map (mkₐ O I) C (Summands₂.eqn_map (C.data₃ O D.K) C h)
  rw [key (g := .id O _) e₀, key e₁, key e₂, C.map_other, map_subMap (Summands₂.cut_le C)] at H
  refine Ideal.mem_comap.2 (eq_zero_iff_mem.1 (Summands₂.eqn_zero C (Summands₂.t_zero t) (w := mkₐ O I 0) ?_))
  rw [← Summands₂.sub_map, ← Summands₂.sub_map]
  exact H
theorem Cut.tr_add (C : Cut n) (μ : Mark D.K) :
    C.in₀ O _ (μ.tr (uT O _ _)) - C.in₁ O _ (μ.tr (uT O _ _)) - C.in₂ O _ (μ.tr (uT O _ _)) ∈ C.prod (O := O) (F := D.K) ⊥ ⊥ := by
  rw [← eq_zero_iff_mem, map_sub, map_sub, sub_sub, sub_eq_zero]
  simp only [Summands₂.map_tr]
  refine Summands₂.tr_add C (fun r h => ?_) μ
  obtain ⟨r, e, rfl⟩ := Summands₂.eqn_lift C _ h
  exact eq_zero_iff_mem.2 (Ideal.mem_sup_right (Ideal.subset_span e))
theorem Cond.all_le_summand (h : c + k ≤ n) (t : ∀ j < n, j ∈ ends c k → j ∈ 𝔠.zero) : (𝔠.shift c).all O k S ≤ summand (𝔠.all O n S) c k := by
  have m {r} (e : 𝔠.Eqn O (uS O D.K n).toLoc r) : r ∈ 𝔠.all O n S := Ideal.mem_sup_right (Ideal.subset_span e)
  refine sup_le ((sols_le_summand h).trans (Ideal.comap_mono (sup_le le_sup_left (Ideal.span_le.2 ?_)))) (Ideal.map_le_iff_le_comap.1 ?_)
  · rintro _ ⟨j, a, rfl⟩; exact m (.zero j (t j j.2 a))
  rw [Cond.map_ideal, ← Sol.map_toLoc, map_subMap h]
  refine Ideal.span_le.2 fun r e => ?_
  induction e with
  | w => exact m .w
  | tri v g i l o => exact m (.tri v g (sh c i) (sh c l) (by simpa only [Out, Fin.lt_def, Summands₂.sh_val h, add_lt_add_iff_left] using o))
  | chr v g i => exact m (.chr v g (sh c i))
  | tors v g j a => exact Ideal.mul_mem_right _ _ (by rw [Summands₂.blockParameter_eq h]; exact m (.tors v g _ a))
  | wt v g i x a b => exact m (.wt v g (sh c i) x (by rwa [Summands₂.sh_val h]) b)
  | zero j a => exact Set.mem_of_eq_of_mem (Summands₂.blockParameter_eq h ..) (m (.zero _ a))
  | cut v g i l a => obtain ⟨j, a, b⟩ := a; exact m (.cut v g (sh c i) (sh c l) ⟨c + j, a, by simp only [Summands₂.sh_val h]; omega⟩)
  | half _ _ _ _ a | tie _ _ _ _ a => exact a.elim
  | modp x a b => exact m (.modp x a b)
theorem Summands₂.core_le (h : c + k ≤ n) (l : core O n D S ≤ 𝔶) : core O k D S ≤ summand 𝔶 c k := by
  refine sup_le ((Cond.all_le_summand (𝔠 := .diag { zero := .univ, modp := True }) h fun _ _ _ => trivial).trans
    (Ideal.comap_mono (le_sup_left.trans l))) (Ideal.span_le.2 ?_)
  rintro _ ⟨v, hv, g, i, rfl⟩
  refine l (Ideal.mem_sup_right (Ideal.subset_span ⟨v, hv, g, sh c i, ?_⟩))
  rw [map_sub, map_one]
  exact congrArg (·.δ v g i - 1) (map_subMap (O := O) h)
theorem IsBase.summand (b : IsBase A 𝔶) (h : c + k ≤ n) : IsBase A (summand 𝔶 c k) := by
  have := b.prime
  have e (g i l) : subMap O D.K n c k (((uS O D.K k).x g).y i l) = ((uS O D.K n).x g).y (sh c i) (sh c l) :=
    congrArg (fun P => (P.x g).y i l) (map_subMap (O := O) h)
  refine ⟨inferInstance, b.level.imp fun _ => Summands₂.core_le h,
    Summands₂.spansAt_sub (subMap O D.K n c k).toRingHom h (fun g => e g.1) b.spans, fun v hv x y ne => ?_⟩
  have P (g) (x : Fin (k + 1) → ℕ) : subMap O D.K n c k (∏ i, ((uS O D.K k).x g).y i i ^ x i) =
      ∏ i, ((uS O D.K n).x g).y i i ^ Function.extend (sh c) x 0 i := by
    rw [map_prod]
    exact Fintype.prod_of_injective _ (Summands₂.sh_inj h) _ _ (fun i a => by rw [Function.extend_apply' _ _ _ a]; exact pow_zero _)
      fun i => by rw [map_pow, e, (Summands₂.sh_inj h).extend_apply]
  simp only [Ideal.mem_comap, map_sub, P]
  exact b.indep v hv ((Function.extend_injective (Summands₂.sh_inj h) 0).ne ne)
theorem Akin.summand (a : Akin A 𝔶 𝔶') (h : c + k ≤ n) : Akin A (summand 𝔶 c k) (summand 𝔶' c k) :=
  let ⟨S, 𝔭, _, l, l'⟩ := a; ⟨S, RankInduction₂.summand 𝔭 c k, inferInstance, Summands₂.core_le h l, fun _ m => l' m⟩

variable [Algebra O B] {ψ : D.K.G → B}
theorem dat_tw {f : 𝒰 O D.K n →ₐ[O] B} {s d} (hd : d ∈ Tan f s) (h : (uS O _ n).map d = ((uS O _ n).map f).tw ψ) :
    (uS O _ n).dat.map d = ((uS O _ n).dat.map f).tw ψ := Summands₂.IsTwistDerivation.dat (δ := Summands₂.dv hd) h
theorem Mark.tr_tw {f : 𝕋 O D.K n →ₐ[O] B} {s d} (hd : d ∈ Tan f s) (h : (uT O _ n).map d = ((uT O _ n).map f).tw ψ) (μ : Mark D.K)
    (m : ∀ g h, ψ (g * h) = ψ g + ψ h) :
    d (μ.tr (uT O _ n)) = ψ μ.el * f (μ.tr (uT O _ n)) := (Summands₂.wt_tr (δ := Summands₂.dv hd) h m μ).1

namespace Summands₂
theorem tw_sols [IsCNL B] {f : 𝒰 O D.K n →ₐ[O] B} [IsLocalHom f] (l : sols O n S ≤ RingHom.ker f) {s d} (hd : d ∈ Tan f s) {ψ} (m : ψ ∈ S.homs O)
    (h : IsTwistDerivation (dv hd) (algebraMap O B ∘ ψ) (uS O _ n)) {r} (hr : r ∈ sols O n S) : d r = 0 := by
  have o : d 1 = 0 := (dv hd).one
  let g : 𝒰 O D.K n →ₐ[O] DualNumber B := ⟨(dv hd).lift, fun a => by ext <;> simp [DerivationAlong.lift, dv, Algebra.algebraMap_eq_smul_one, o]⟩
  have : IsLocalHom g := ⟨fun a u => .of_map f _ (by simpa [g, DerivationAlong.lift, dv] using TrivSqZeroExt.isUnit_iff_isUnit_fst.1 u)⟩
  have hp : (p : B) ∈ maximalIdeal B := fun u => IsScal.p_mem (O := O) (by
    simpa only [map_natCast] using (IsUnit.of_map f (p : 𝒰 O D.K n) (by rwa [map_natCast])).map (Ser.const O))
  have : g r = 0 := (sols_le_ker g).2 (h.isSol hp ⟨fun a b => by simp [m.1], fun a b => by simp [m.2 a b]⟩
    (fun v g a => by simp [homs_tors m a]) ((sols_le_ker f).1 l)) hr
  simpa [g, DerivationAlong.lift, dv] using congrArg TrivSqZeroExt.snd this
end Summands₂

theorem exists_twist {ψ} (h : ψ ∈ S.homs O) : ∃ d ∈ Tan (.id O (𝒰 O D.K n)) ∅, (uS O _ n).map d = (uS O _ n).tw (algebraMap O _ ∘ ψ) ∧
    (∀ r ∈ sols O n S, d r ∈ sols O n S) ∧ (∀ b, ∀ r ∈ blockTriangularIdeal O D n b S, d r ∈ blockTriangularIdeal O D n b S) ∧
    ∀ 𝔠 : Cond D.K, (∀ v, ∀ i ≤ n, 𝔠.wt v i ≠ none → ∀ g ∈ Dec v.1, g.1 ∈ v.1.place.I → ψ g = 0) →
      (∀ r ∈ 𝔠.all O n S, d r ∈ 𝔠.all O n S) ∧ ∀ 𝔶, IsUnobstructed₃ 𝔶 S → 𝔠.At 𝔶 → ∀ r ∈ 𝔠.locus 𝔶 S, d r ∈ 𝔠.locus 𝔶 S := by
  obtain ⟨y, hy⟩ := Summands₂.exists_map_derivation_eq (R := 𝒰 O D.K n) ((uS O _ n).tw (algebraMap O _ ∘ ψ))
  obtain ⟨d, hd, e⟩ := Ser.exists_tan (.id O (𝒰 O D.K n)) y
  replace e : (uS O _ n).map d = (uS O _ n).tw (algebraMap O _ ∘ ψ) := hy (Summands₂.dv hd) _ e
  have T : Summands₂.IsTwistDerivation (Summands₂.dv hd) (algebraMap O _ ∘ ψ) (uS O _ n) := e
  have s (r) (hr : r ∈ sols O n S) : d r ∈ sols O n S := by
    have := Summands₂.mk_local (I := sols O n S) (Ideal.Quotient.nontrivial_iff.1 inferInstance)
    have hd' : (mkₐ O (sols O n S)).toLinearMap ∘ₗ d ∈ Tan (mkₐ O (sols O n S)) ∅ := ⟨fun a b => by simp [hd.1], nofun⟩
    exact eq_zero_iff_mem.1 (Summands₂.tw_sols (fun _ => eq_zero_iff_mem.2) hd' h
      ((congrArg (Sol.map (Ideal.Quotient.mk (sols O n S))) e).trans (Summands₂.tw_map ..)) hr)
  have k (a : O) : Summands₂.HasDerivationWeight (Summands₂.dv hd) 0 (algebraMap O _ a) := .of_zero (show d _ = 0 by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, show d 1 = 0 from (Summands₂.dv hd).one, smul_zero])
  refine ⟨d, hd, e, s, fun b => Summands₂.stable_sup hd s fun r e => ?_, fun 𝔠 z => ?_⟩
  · induction e with
    | tri v g i l => exact ⟨_, (T.c v g).y i l⟩
    | chr v g i => exact ⟨_, ((T.c v g).y i i).sub (T.chr v g i)⟩
    | tors v g j => exact ⟨_, (T.c v g).e j⟩
  have a : ∀ r ∈ 𝔠.all O n S, d r ∈ 𝔠.all O n S := Summands₂.stable_sup hd s fun r e => by
    induction e with
    | w => exact ⟨_, T.w⟩
    | tri v g i l | cut v g i l | half v g i l => exact ⟨_, (T.c v g).y i l⟩
    | chr v g i => exact ⟨_, ((T.c v g).y i i).sub (T.chr v g i)⟩
    | tors v g j => exact ⟨_, (T.c v g).e j⟩
    | wt v g i x a b => exact ⟨0, ((T.chr v g i).cast (by simp [z v i i.is_le (by simp [a]) g g.2 b])).sub (k _)⟩
    | zero j => exact ⟨_, T.t j⟩
    | tie v g => exact ⟨_, ((T.c v g).y _ _).sub ((T.c v g).y _ _)⟩
    | modp a => exact ⟨_, k a⟩
  refine ⟨a, fun 𝔶 U t r hr => ?_⟩
  have N := U.nice t
  obtain ⟨u, hu, m⟩ := (mem_sat N.prime).1 ((U.sat_eq t ⟨N.prime, le_rfl, N.le, N.avoids⟩).ge hr)
  have := N.ge (a _ m)
  rw [hd.1] at this
  exact (N.prime.mem_or_mem ((Ideal.add_mem_iff_left _ (Ideal.mul_mem_right _ _ hr)).1 this)).resolve_left hu

end ArtinAllFields.EF.RankInduction₂
