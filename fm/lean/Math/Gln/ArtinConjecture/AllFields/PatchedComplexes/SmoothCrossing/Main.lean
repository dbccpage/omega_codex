import Gln.ArtinConjecture.AllFields.PatchedComplexes.SmoothCrossing.TorsionQuotient
import Gln.ArtinConjecture.AllFields.PatchedComplexes.SmoothCrossing.Coordinates
import Gln.ArtinConjecture.AllFields.PatchedComplexes.SmoothCrossing.Components
import Gln.ArtinConjecture.AllFields.PatchedComplexes.SmoothCrossing.ReflectedModules
import Gln.ArtinConjecture.AllFields.PatchedComplexes.SmoothCrossing.Lemmas
import Gln.ArtinConjecture.AllFields.PatchedComplexes.SmoothCrossing.Measures
import Gln.ArtinConjecture.AllFields.PatchedComplexes.SmoothCrossing.SubsequentRank
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.SectionFive.SpecialPoint
namespace ArtinAllFields.CyclicPatchedModules.SmoothCrossing
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n m : ℕ} {O : Type} [CommRing O] [IsCoef p O]
  {Pa : Patched E O} {Th : Theory E O} {j : Fin (n + 1)} {σ : Spot Th S j} {𝔤 : Ideal σ.Λ} {c : S.LevelClassGroup →ₜ* S.H}
  {v : S.primes} {i : Fin (n + 2)} {ρ : σ.B →+* σ.B} {e : ℕ → Bool} (H : IsReal Pa Th) {a : At Pa σ 𝔤 c} {r : a.R →+* a.R} {Y g : σ.B}
open Ideal (span mem_sup_left mem_sup_right)

theorem coord_mk {R ι : Type} [CommRing R] [IsLocalRing R] [Fintype ι] {X : Ideal R} {τ : ι → R} (reg : IsRegularLocalRing (R ⧸ X)) (m : ∀ i, τ i ∈ maximalIdeal R)
    (h : ∀ c : ι → R, ∑ i, c i * τ i ∈ X ⊔ maximalIdeal R ^ 2 → ∀ i, c i ∈ maximalIdeal R) : IsCoord (Ideal.Quotient.mk X ∘ τ) := by
  have := IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := X))
  refine ⟨reg, fun i => map_nonunit _ _ (m i), Ideal.Quotient.mk_surjective.comp_left.forall.2 fun c k i => map_nonunit _ _ (h c ?_ i)⟩
  rw [sup_comm, ← Ideal.mem_quotient_iff_mem_sup, Ideal.map_pow, map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]
  simpa using k

theorem coord_pair (co : CoordAt 𝔤 ![(p : σ.Λ), σ.eis.L, σ.π Y, σ.π g]) {W} (hW : W = up a (span {(p : σ.Λ), σ.eis.L})) :
    W.IsPrime ∧ Common.IsPair W (a.f Y) (a.f g) ∧ span {(p : σ.Λ), σ.eis.L} ≤ 𝔤 := by
  have := co.1
  have m (i) := (IsLocalization.AtPrime.to_map_mem_maximal_iff _ 𝔤 _).1 (co.2.2.1 i)
  have pr := Common.isPrime_of_regular (coord_up a co {0, 1}).1
  have k1 := coord_not a co {3, 0, 1} 2 (by simp) (x := Y) rfl
  have k2 := coord_not a co {2, 0, 1} 3 (by simp) (x := g) rfl
  simp only [Set.image_insert_eq, Set.image_singleton, Matrix.cons_val, up_insert, ← hW] at pr k1 k2
  rw [sup_right_comm] at k1 k2
  exact ⟨pr, ⟨a.centre.ge (m 2), a.centre.ge (m 3), fun x y h => ⟨fun u => k1 ((Ideal.unit_mul_mem_iff_mem _ u).1 (comb (mem_sup_left h) self_mem 1 (-y))),
    fun u => k2 ((Ideal.unit_mul_mem_iff_mem _ u).1 (comb (mem_sup_left h) self_mem 1 (-x)))⟩⟩, Sh.pair_le.2 ⟨m 0, m 1⟩⟩

theorem Refl.coll_le_sup (h : Refl a v i ρ r) {J : Ideal a.R} {t} (fix : ∀ x ∈ J, r x ∈ J) (le : σ.I.map a.f ≤ J ⊔ span {t}) :
    (σ.coll v i).map a.f ≤ J ⊔ span {t} ⊔ span {r t} := by
  refine Ideal.map_le_iff_le_comap.2 (h.coll_le.trans (sup_le (Ideal.map_le_iff_le_comap.1 (le_sup_of_le_left le)) (Ideal.map_le_iff_le_comap.2 fun x k => ?_)))
  rw [Ideal.mem_comap, Ideal.mem_comap, ← h.comm]
  exact sup_le' (W := Ideal.comap r (J ⊔ span {t} ⊔ span {r t})) (fun x k => mem_sup_left (mem_sup_left (fix x k))) self_mem (le (Ideal.mem_map_of_mem _ k))

include H
theorem low_le (I) : a.X (j + 1) ⊔ σ.I.map a.f ≤ up a I := by
  obtain ⟨k1, k2, k3, -⟩ := Sh.low_le.1 σ.ker.ge
  rw [a.X_low H, ← Ideal.map_sup]
  exact Ideal.map_mono ((sup_le (sup_le k1 k2) (k3 _ le_rfl)).trans (Ideal.ker_le_comap _))

theorem Refl.rung (h : Refl a v i ρ r) (le : span {(p : σ.Λ), σ.eis.L} ≤ 𝔤) {b : S.U₀} (hb : σ.eis.dL b ∉ 𝔤) :
    ∃ (L L' : σ.B) (x y : σ.Λˣ), σ.π L = x * σ.eis.L ∧ σ.eis.L ∣ σ.π L' - y * σ.eis.L' ∧
    ∀ d J, J = a.T₀ (Function.update (fun _ => true) (j + 1) d) (j + 2) →
      J ⊔ span {a.f (σ.u j.succ b)} = a.X (j + 1) ⊔ σ.I.map a.f ⊔ span {a.f L + if d then F.q * a.f L' else 0} ∧
      ∃ γ, Ann J (a.f (σ.u j.succ b)) γ ∧ J ⊔ span {a.f (σ.u j.succ b), γ} = J ⊔ span {a.f (σ.u j.succ b), a.f L'} := by
  have := (Sh.spot_near σ).pComplete
  obtain ⟨μ, u, cg, -, ru⟩ := a.exists_isRankStep_first_rank H fun _ => true
  obtain ⟨x, y, hx, hy, hd⟩ := first_moments H cg
  refine ⟨_, _, x, y, hx, hy, ?_⟩
  rintro d _ rfl
  have un : IsUnit (S.der (mapCoeff _ a.f μ) (S.kummerClass b)) := by
    rw [Fld.Lev.der, ← map_int _ (isFn_val (BaseChange₃.isKummer_kummerClass_of_hypU (BaseChange₃.hypU_of_full σ.large.toFull) b.2.1).1), ← notMem_maximalIdeal]
    exact fun k => hb ((Ideal.unit_mul_mem_iff_mem _ x.isUnit).1 ((Submodule.sub_mem_iff_right 𝔤 (a.centre.le k)).1 (le (hd b))))
  have ht (b) : a.f (σ.u j.succ b) = a.f (σ.δ.chr (S.emb j.succ b)) - 1 := by rw [Spot.u, map_sub, map_one]
  constructor
  · obtain ⟨_, -, -, -, st⟩ := ru d
    have q := st.quot ⟨b, b.2.1⟩ un
    have I : σ.I.map a.f = span (Set.range fun b : S.U => a.f (σ.δ.chr (S.emb j.succ b)) - 1) := eq_of_forall_ge_iff fun K => by
      rw [Ideal.map_le_iff_le_comap, Spot.I, Sheet.map_globalCharacterIdeal_le_iff, Ideal.span_le, Set.range_subset_iff, Subtype.forall]
      simp only [Ideal.mem_comap, map_sub, map_one, SetLike.mem_coe]
    have X : a.X (j + 1) = a.T₀ (fun _ => true) (j + 1) := by simp [At.X, CyclicPatchedModules.sat, h.bdry_low, Ideal.top_pow]
    rw [X, At.T₀, At.T₀, sup_right_comm, ht, I, map_int _ isFn_one, map_int _ isFn_dε]
    exact (congrArg (· ⊔ _) q).trans (by rw [sup_right_comm, sup_right_comm (a.T _ _)])
  rw [map_int _ isFn_dε]
  exact (circ_all H a le_rfl (ru d)).2 b b.2.1 un

set_option maxHeartbeats 800000 in
theorem Refl.first (h : Refl a v i ρ r) {b : S.U₀} (hb : σ.eis.dL b ∉ 𝔤) (hY : Y ∈ σ.coll v i) {u} (hu : u ∉ 𝔤)
    (rel : u * σ.eis.L' - σ.π Y * σ.π g ∈ span {(p : σ.Λ), σ.eis.L}) (co : CoordAt 𝔤 ![(p : σ.Λ), σ.eis.L, σ.π Y, σ.π g]) {W}
    (hW : W = up a (span {(p : σ.Λ), σ.eis.L})) :
    (∃ d, Inv a r (Function.update (fun _ => true) (j + 1) d) (j + 2) (a.X (j + 2))) ∧ (p : a.R) ∉ a.X (j + 2) ∧ ¬ σ.I.map a.f ≤ a.X (j + 2) ∧
    a.X (j + 1) ≤ a.X (j + 2) ⊔ σ.I.map a.f ∧ a.X (j + 2) ⊔ span {(p : a.R)} ⊔ (RingHom.ker σ.π).map a.f = W ⊔ span {a.f g} ∧
    (σ.coll v i).map a.f ≤ W ⊔ span {a.f Y} ∧ IsCoord (Ideal.Quotient.mk (a.X (j + 2)) ∘ a.f ∘ ![(p : σ.B), σ.u j.succ b, ρ (σ.u j.succ b)]) ∧
    a.X (j + 2) ⊔ (span {σ.u j.succ b, ρ (σ.u j.succ b)}).map a.f = a.X (j + 2) ⊔ (σ.I ⊔ σ.coll v i).map a.f := by
  obtain ⟨pr, pair, le⟩ := coord_pair co hW
  obtain ⟨L, L', x, y, hL, hL', ru⟩ := h.rung H le hb
  have pW : (p : a.R) ∈ W := map_natCast a.f p ▸ hW ▸ mem_up a (Ideal.subset_span (by simp))
  have Lu {s} (k : σ.eis.L ∈ s) : a.f L ∈ up a (span s) := mem_up a (hL ▸ Ideal.mul_mem_left _ _ (Ideal.subset_span k))
  have Wm := le_maximalIdeal pr.1
  have eW : W = up a (span {(p : σ.Λ)}) ⊔ span {a.f L} := by
    rw [hW, ← up_insert, Set.pair_comm, Ideal.span_insert, Ideal.span_insert, hL, Ideal.span_singleton_mul_left_unit x.isUnit]
  have eL' : W ⊔ span {a.f L'} = W ⊔ span {a.f Y * a.f g} := by
    obtain ⟨w, hw⟩ := σ.onto (u * y⁻¹.val)
    have un : IsUnit (a.f w) := not_not.1 fun k => hu ((Ideal.mul_unit_mem_iff_mem _ y⁻¹.isUnit).1 (hw ▸ a.centre.le k))
    have k : a.f (w * L' - Y * g) ∈ W := hW ▸ mem_up a (comb rel (Ideal.mem_of_dvd _ hL' (Ideal.subset_span (.inr rfl))) 1 (u * y⁻¹.val)
      (by simp only [map_sub, map_mul, hw]; linear_combination u * σ.eis.L' * y.inv_mul))
    simp only [map_sub, map_mul] at k
    rw [← Ideal.span_singleton_mul_left_unit un]
    exact le_antisymm (sup_le' le_sup_left (comb (mem_sup_left k) self_mem 1 1)) (sup_le' le_sup_left (comb (mem_sup_left k) self_mem (-1) 1))
  have low := low_le (a := a) H
  obtain ⟨d, hd⟩ : ∃ d : Bool, d ↔ v.1.place ∉ E.P := by by_cases k : v.1.place ∈ E.P <;> simp [k]
  obtain ⟨z, zm, hz⟩ : ∃ z ∈ maximalIdeal a.R, (if d then F.q * a.f L' else 0) = p * z := by
    obtain ⟨k, hk⟩ := σ.eis.pow
    split_ifs
    exacts [⟨p ^ k * a.f L', Ideal.mul_mem_left _ _ (sup_le' Wm (Ideal.mul_mem_left _ _ pair.2) (eL'.le self_mem)),
      by rw [← σ.q_eq, hk, σ.p_eq]; push_cast; ring⟩, ⟨0, zero_mem _, by simp⟩]
  obtain ⟨cut, γ, ann, hγ⟩ := ru d _ rfl
  rw [hz] at cut
  have fix := h.fixed (e := Function.update (fun _ => true) (j + 1) d) H (by rwa [Function.update_self])
  have ag := h.agree (m := j + 2) H (Function.update (fun _ => true) (j + 1) d) le_rfl (by omega)
  have QW := cut.le.trans (sup_le' (W := W) (hW ▸ low _) (comb (eW.ge self_mem) pW 1 z))
  have tI : a.f (σ.u j.succ b) ∈ σ.I.map a.f := Ideal.mem_map_of_mem _ (Sh.u_mem _ b.2.1)
  have np := coord_not a co {1} 0 (by simp) (map_natCast σ.π p).symm
  rw [map_natCast, Set.image_singleton, Matrix.cons_val_one, Matrix.cons_val_zero] at np
  replace np := mt (fun k : (p : a.R) ∈ _ => sup_le (cut.le.trans (sup_le' (le_sup_of_le_left (low _)) (add_mem (mem_sup_left (Lu (Set.mem_singleton _))) (mul_sq (Wm pW) zm)))) le_sup_right k) np
  have reg := Common.regular_cut (regular_low H a).2 (Wm (QW (cut.ge self_mem))) fun k => by
    obtain ⟨L₀, h₀⟩ := σ.onto σ.eis.L
    refine coord_not a co {0} 1 (by simp) h₀.symm ?_
    rw [Set.image_singleton]
    exact sup_le' le_sup_left (comb (sup_le_sup_right (low (span {(p : σ.Λ)})) _ k) (mul_sq (Wm pW) zm) 1 (-1))
      (eW.le (hW ▸ mem_up a (Ideal.subset_span (.inr h₀))))
  rw [← cut] at reg
  obtain ⟨X, JX, rX, ap, fX, XW, tY, pX, tX, ind⟩ := cross (K := all a r (j + 2)) h.invol fix reg ann pr QW pair
    (sup_le_sup_right QW _ (h.coll_le_sup fix (le_sup_right.trans (le_sup_left.trans cut.ge)) (Ideal.mem_map_of_mem _ hY)))
    (by rw [← eL', ← sup_of_le_left QW]; simp only [sup_assoc, ← Ideal.span_insert, hγ]) pW np
    (fun _ k => iSup_le (a := (all a r _).comap r) (fun e => sup_le (fun x k => Ideal.mem_iSup_of_mem e (mem_sup_right (Ideal.mem_map_of_mem r k)))
      (Ideal.map_le_iff_le_comap.2 fun x k => Ideal.mem_iSup_of_mem e (mem_sup_left ((h.invol x).symm ▸ k)))) k) fun k => by
      have m (d) := sup_le_sup_right (le_sup_left.trans (iSup_le_iff.1 k _)) _ ((ru d _ rfl).1.ge self_mem)
      have m := sub_mem (m true) (m false)
      obtain ⟨k, hk⟩ := σ.eis.pow
      have Q := Common.isPrime_of_regular reg
      rw [if_pos rfl, if_neg (by simp), add_zero, add_sub_cancel_left, ← σ.q_eq, hk, σ.p_eq, Nat.cast_pow, sup_right_idem] at m
      exact (pr.2 (sup_le' le_rfl (QW ((Q.2 m).resolve_left fun k => np (mem_sup_left (Q.mem_of_pow_mem _ k)))) (eL'.ge self_mem))).elim
        (mt mem_sup_left (pair_not pair)) (mt mem_sup_left (pair_not (pair_symm pair)))
  have P := Common.isPrime_of_regular rX
  have inv : Inv a r _ _ X := ⟨JX, rX, ag,
    fun k => tX (h.bdry_first P fX (fun u hu => JX (mem_sup_left (central (m := j + 1) H a _ (by omega) (by omega) u hu))) k tI), ap⟩
  have cX := cut.ge.trans (sup_le_sup_right JX _)
  have IX := le_sup_right.trans (le_sup_left.trans cX)
  rw [inv.eq H a (by omega) (by omega)]
  refine ⟨⟨d, inv⟩, pX, fun k => tX (k tI), le_sup_left.trans (le_sup_left.trans (cX.trans (sup_le' le_sup_left (mem_sup_right tI)))), ?_,
    (h.coll_le_sup fix (le_sup_right.trans (le_sup_left.trans cut.ge))).trans (sup_le' (le_sup_of_le_left QW) tY), ?_, ?_⟩
  · have : up a (span {(p : σ.Λ)}) = span {(p : a.R)} ⊔ (RingHom.ker σ.π).map a.f := by
      rw [sup_comm]; simpa [up, RingHom.ker_eq_comap_bot] using up_insert a ∅ p
    rw [← XW, sup_assoc, ← this, eW, ← sup_assoc]
    exact le_antisymm le_sup_left (sup_le' le_rfl (comb (sup_le' le_sup_left (mem_sup_right (low _ (mem_sup_right tI))) (cX self_mem))
      (mem_sup_right (this.ge (mem_sup_left (Ideal.mem_span_singleton_self _)))) 1 (-z)))
  · have tm := Wm (QW self_mem)
    refine coord_mk rX ?_ fun c k => ?_
    · simp only [Fin.forall_fin_succ, Function.comp, Matrix.cons_val_zero, Matrix.cons_val_succ, map_natCast, ← h.comm]
      exact ⟨Wm pW, tm, fun u => tm (h.invol (a.f _) ▸ u.map r), (·.elim0)⟩
    obtain ⟨k0, k1, k2⟩ := ind (c 0) (c 1) (c 2) (by simpa [Fin.sum_univ_three, h.comm] using k)
    intro i; fin_cases i; exacts [k0, k1, k2]
  rw [Ideal.map_span, Set.image_pair, ← h.comm, Ideal.span_insert, Ideal.map_sup, ← sup_assoc]
  exact le_antisymm (sup_le' (sup_le' le_sup_left (mem_sup_right (mem_sup_left tI))) (mem_sup_right (comb (mem_sup_left tI) (mem_sup_right (h.congr (a.f (σ.u j.succ b)))) 1 1)))
    (sup_le (le_sup_of_le_left le_sup_left) (sup_le (le_sup_of_le_left IX) (h.coll_le_sup fX IX)))

theorem up_seed (s : σ.Seed) (lt : i < j.succ) (le : s.𝔢 ≤ 𝔤) {u} (hu : u ∉ 𝔤) (rel : u * σ.eis.L' - σ.π Y * σ.π g ∈ span {(p : σ.Λ), σ.eis.L})
    (co : CoordAt 𝔤 ![(p : σ.Λ), σ.eis.L, σ.π Y, σ.π g]) (coll : (σ.coll v i).map a.f ≤ up a (span {σ.π Y, (p : σ.Λ), σ.eis.L})) :
    IsRegularLocalRing (a.R ⧸ up a (span {σ.π g, (p : σ.Λ), σ.eis.L})) ∧ up a (span {σ.π g, (p : σ.Λ), σ.eis.L}) = up a s.𝔢 := by
  have ls : s.𝔢 ≤ (maximalIdeal s.D).comap s.ψ := Ideal.comap_mono ((Ideal.span_singleton_le_iff_mem _).2 ((s.smooth H.partI).2.1 0))
  have si := s.site H.partI (.inr (s.good H.partI)) ls
  have pp := (Sh.smooth_prime (s.smooth H.partI)).2
  have pr : s.𝔢.IsPrime := ((Ideal.span_singleton_prime pp.1).2 pp).comap _
  have two : span {(p : σ.Λ), σ.eis.L} ≤ s.𝔢 := Sh.pair_le.2 (by simp [Spot.Seed.𝔢, si.mapL])
  have dn {x y} (h : y ∈ s.𝔢) (k : MemAt 𝔤 (span {y, (p : σ.Λ), σ.eis.L}) x) : x ∈ s.𝔢 :=
    k.elim fun _ k => (pr.2 (Ideal.span_le.2 (Set.insert_subset h (Ideal.span_le.1 two)) k.2)).resolve_left (k.1 <| le ·)
  have cY := coord_up a co {2, 0, 1}
  have cg := coord_up a co {3, 0, 1}
  rw [Set.image_insert_eq, Set.image_pair] at cY cg
  have ge := (pr.2 ((Submodule.sub_mem_iff_right _ (by simp [Spot.Seed.𝔢, si.mapL'])).1 (two rel))).resolve_left fun k =>
    ContinuationLifting.not_coll_seed s lt fun x h => ls (dn k (cY.2 x (coll (Ideal.mem_map_of_mem _ h))))
  refine ⟨cg.1, le_antisymm (up_mono a (Ideal.span_le.2 (Set.insert_subset ge (Ideal.span_le.1 two)))) (Ideal.map_le_iff_le_comap.2 fun x hx => ?_)⟩
  obtain ⟨w, hw, k⟩ := si.generic (σ.π x) (by rw [σ.p_eq]; exact Ideal.mem_span_singleton.1 hx)
  obtain ⟨z, hz⟩ := σ.onto (u * w)
  refine ((Common.isPrime_of_regular cg.1).2 (map_mul a.f z x ▸ mem_up a ?_)).resolve_left fun k => (pr.2 (hz ▸ dn ge (cg.2 z k))).elim (hu <| le ·) (hw <| ls ·)
  obtain ⟨a1, a2, a3, k⟩ := Submodule.mem_span_triple.1 k
  obtain ⟨b1, b2, rel⟩ := Ideal.mem_span_pair.1 rel
  refine (Submodule.mem_span_triple (x := σ.π g) (y := (p : σ.Λ)) (z := σ.eis.L)).2 ⟨a3 * σ.π Y, u * a1 + a3 * b1, u * a2 + a3 * b2, ?_⟩
  simp only [smul_eq_mul, σ.p_eq, map_mul, hz] at k ⊢
  linear_combination u * k + a3 * rel

theorem Refl.prime_cut (h : Refl a v i ρ r) {l : Fin (n + 1)} (lt : j < l) {X} (inv : Inv a r e (l + 1) X) (hp : (p : a.R) ∉ X) :
    (a.X (l + 2) ⊔ (S.GlobalCharacterIdeal O l.succ).map (σ.δ.map a.f)).IsPrime := by
  obtain ⟨X', -, x, -, -, -, -, reg⟩ := SuccessiveStalks.subsequent_rank_step_regular H h lt inv (h.agree H e (by omega) (by omega))
  rw [Inv.eq H a x (by omega) (by omega)]; exact Common.isPrime_of_regular reg

theorem crossing {Y} (a : At Pa σ 𝔤 c) (av : ∀ g, S.proj v (c g) = 1) (s : σ.Seed) (sp : σ.IsReflectionTransition v i ρ)
    (deep : v.1.place.IsDeep F.G) (cr : σ.Crossing v i 𝔤 Y) (le : s.𝔢 ≤ 𝔤) :
    (a.Smooth s ∧ (j ≠ Fin.last n → (a.X (n + 2) ⊔ (S.GlobalCharacterIdeal O (Fin.last _)).map (σ.δ.map a.f)).IsPrime) ∧
      ∀ y, σ.π y = Y → (σ.coll v i).map a.f ≤ a.X (n + 2) ⊔ a.𝔧 ⊔ span {a.f y}) ∧ ∀ b, σ.eis.dL b ∉ 𝔤 →
      IsCoord (Ideal.Quotient.mk (a.X (j + 2)) ∘ a.f ∘ ![(p : σ.B), σ.u j.succ b, ρ (σ.u j.succ b)]) ∧
      a.X (j + 2) ⊔ (Ideal.span {σ.u j.succ b, ρ (σ.u j.succ b)}).map a.f = a.X (j + 2) ⊔ (σ.I ⊔ σ.coll v i).map a.f := by
  obtain ⟨r, h⟩ := exists_refl a sp deep av cr.off (Ideal.map_le_iff_le_comap.1 cr.le)
  obtain ⟨Y, hY, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ σ.onto).1 (cr.mem (Ideal.subset_span (.inr (.inr rfl))))
  obtain ⟨u, hu, g, rel, co, -⟩ := cr.coord
  obtain ⟨g, rfl⟩ := σ.onto g
  refine ⟨?_, fun b hb => (h.first H hb hY hu rel co rfl).2.2.2.2.2.2⟩
  obtain ⟨b, hb⟩ := cr.dL
  obtain ⟨⟨d, inv⟩, pX, off, low, eis, coll, -⟩ := h.first H hb hY hu rel co rfl
  rw [← up_insert] at eis coll
  obtain ⟨reg, eq⟩ := up_seed H s sp.lt le hu rel co coll
  have tower (m) (lo : j.1 + 1 ≤ m) : m ≤ n + 1 → Inv a r (Function.update (fun _ => true) (j + 1) d) (m + 1) (a.X (m + 1)) ∧ (p : a.R) ∉ a.X (m + 1) := by
    induction m, lo using Nat.le_induction with
    | base => exact fun _ => ⟨inv, pX⟩
    | succ m lo ih =>
      intro hi
      obtain ⟨X, -, k1, k2, -⟩ := h.subsequent_rank_step (l := ⟨m, hi⟩) H lo (ih (by omega)).1 (ih (by omega)).2
      rw [Inv.eq (m := m + 1 + 1) H a k1 (by omega) (by omega)]
      exact ⟨k1, k2⟩
  have st (l : Fin (n + 1)) (lt : j < l) := h.subsequent_rank_step H lt (tower l lt l.2.le).1 (tower l lt l.2.le).2
  have later : ∀ l > j, ∃ ν, a.IsNextZetaMeasure (fun _ => true) l ν ∧ a.X (l + 2) ⊔ (S.GlobalCharacterIdeal O l.succ).map (σ.δ.map a.f) =
      a.X (l + 1) ⊔ (S.GlobalCharacterIdeal O l.succ).map (σ.δ.map a.f) ⊔ Ideal.span {S.int ν 1, S.int ν F.dε} := fun l lt => by
    obtain ⟨X, ν, k1, -, -, k2, k3⟩ := st l lt
    exact ⟨ν, subsequentRankMeasure_of_update H a lt k2, by rwa [k1.eq H a (by omega) (by omega)]⟩
  have pr (l : Fin (n + 1)) (lt : j < l) := h.prime_cut H lt (tower l lt l.2.le).1 (tower l lt l.2.le).2
  have top := (eis_top H a low later).trans eis
  refine ⟨⟨fun m lo hi => ?_, fun l le => ?_, later, top.trans eq, by rw [top]; exact reg⟩,
    fun ne => by have := pr _ (Fin.lt_last_iff_ne_last.2 ne); rwa [Fin.val_last, Fin.succ_last] at this, fun y hy => by
    rw [top, ← up_insert, hy]; exact coll.trans (up_mono a (Ideal.span_mono (Set.insert_subset_insert (Set.subset_insert ..))))⟩
  · obtain rfl | lt := lo.eq_or_lt
    · refine ⟨(regular_low H a).1, fun k => coord_not a co ∅ 0 (by simp) (map_natCast σ.π p).symm (mem_sup_left ?_)⟩
      rw [map_natCast]; exact low_le H _ (mem_sup_left k)
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact (tower m (by omega) (by omega)).imp_left (·.regular)
  obtain rfl | lt := (show j ≤ l from le).eq_or_lt
  · rwa [Sheet.map_pt]
  obtain ⟨X, -, k1, -, k2, -⟩ := st l lt
  rwa [k1.eq H a (by omega) (by omega)]

end ArtinAllFields.CyclicPatchedModules.SmoothCrossing
