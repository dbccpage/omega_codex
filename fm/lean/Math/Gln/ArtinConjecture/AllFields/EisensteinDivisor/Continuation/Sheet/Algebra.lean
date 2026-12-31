import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Flag.Parameters
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Cone.Main
import Gln.ArtinConjecture.AllFields.CharacterSpaces.InitialPoints
import Gln.ArtinConjecture.AllFields.CharacterSpaces.AdicCompletion
namespace ArtinAllFields.EisensteinContinuation₃.Sh
open ArtinSoluble CA IsLocalRing Matrix Function
open Sheet hiding IsCoord ev
variable {p : ℕ} [Fact p.Prime] {B R Λ D U ι κ κ' ν : Type} [CommRing B] [CommRing R] [CommRing Λ] [CommRing D]
  [Fintype ι] [Fintype κ] [Fintype κ'] [Fintype ν]

theorem exists_completeNoetherianLocal_quotient [IsCNL B] {I : Ideal B} (h : I ≤ maximalIdeal B) :
    ∃ (Λ : Type) (_ : CommRing Λ) (_ : IsCNL Λ) (π : B →+* Λ), Surjective π ∧ RingHom.ker π = I := by
  obtain ⟨Λ, _, _, _, π, _, su, k⟩ := AdicCompletionLimits.exists_quot h
  have := complete_of_surjective (I := maximalIdeal B) inferInstance su
  rw [map_maximalIdeal_of_surjective π su] at this
  exact ⟨Λ, _, {}, π, su, k⟩

theorem coord_of_etale [IsLocalRing R] [IsNoetherianRing R] [FFinite p R] {t : ι → R} {y : κ → R} (h : Sheet.IsCoord p (Sum.elim t y))
    (hp : (p : R) ∈ maximalIdeal R) (ht : ∀ i, t i ∈ maximalIdeal R) : IsCoord (Sum.elim ![(p : R)] t) := by
  have e := Fintype.equivFin ι
  have i := (h.reindex (e.symm.sumCongr (.refl _)) (v := Sum.elim (t ∘ e.symm) y) (by rintro (_ | _) <;> rfl)).indep hp fun _ => ht _
  have c : IsCoord _ := ⟨h.regular hp, i.1, i.2⟩
  convert c.comp (f := Sum.elim (fun _ : Fin 1 => 0) (Fin.succ ∘ e))
    ((injective_of_subsingleton _).sumElim ((Fin.succ_injective _).comp e.injective) fun _ _ => (Fin.succ_ne_zero _).symm)
  ext (_ | _) <;> simp

theorem coord_cut [IsCNL R] [FFinite p R] [IsLocalRing Λ] (hp : (p : R) ∈ maximalIdeal R) {T : Ideal R} {u : ν → R ⧸ T} (hu : Sheet.IsCoord p u)
    {π : R →+* Λ} (onto : Surjective π) {f : ι → R} (ker : RingHom.ker π = T ⊔ ideal f) {t : κ → R} (ht : ∀ i, t i ∈ maximalIdeal R)
    (e : κ' → R) (mem : ∀ i, e i ∈ RingHom.ker π ⊔ ideal t) (card : Fintype.card ι + Fintype.card κ = Fintype.card κ')
    (ind : ∀ (K : Type) [Field K] [CharP K p] (g : R →+* K) [IsLocalHom g], T ≤ RingHom.ker g → ∀ c : κ' → K,
      (∀ D, IsDer g D → (∀ r ∈ T, D r = 0) → ∑ i, c i * D (e i) = 0) → ∀ i, c i = 0) : IsCoord (Sum.elim ![(p : Λ)] fun i => π (t i)) := by
  have le : T ≤ RingHom.ker π := le_sup_left.trans ker.ge
  have := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (RingHom.ker_ne_top π) le)
  have su := Ideal.Quotient.mk_surjective (I := T)
  have := IsLocalRing.of_surjective' _ su
  have := IsLocalHom.of_surjective _ su
  have := IsLocalHom.of_surjective _ onto
  have := complete_of_surjective (I := maximalIdeal R) inferInstance su
  have : PComplete p (R ⧸ T) := .of_mem _ (map_natCast (Ideal.Quotient.mk T) p ▸ Ideal.mem_map_of_mem (Ideal.Quotient.mk T) hp)
  have := Sheet.IsCoord.charP_residue (PComplete.mem_maximalIdeal p (R ⧸ T))
  obtain ⟨m, y, -, hy⟩ := hu.exists_extend (f := Ideal.Quotient.mk T ∘ Sum.elim f t) (e := fun i => Ideal.Quotient.mk T (e i))
    (fun i => map_nonunit _ _ (by
      obtain i | i := i
      exacts [le_maximalIdeal (RingHom.ker_ne_top π) (ker.ge (Ideal.mem_sup_right (FlagBlowupChart.mem_ideal f i))), ht i]))
    (fun i => by
      rw [Set.range_comp, ← Ideal.map_span, Ideal.mem_quotient_iff_mem_sup, sup_comm, Set.Sum.elim_range, Ideal.span_union, ← sup_assoc]
      exact sup_le_sup_right ker.le _ (mem i))
    (by rwa [Fintype.card_sum]) fun c hc => ind _ ((residue (R ⧸ T)).comp (Ideal.Quotient.mk T))
      (fun r h => (congrArg (residue _) (Ideal.Quotient.eq_zero_iff_mem.2 h)).trans (map_zero _)) c fun D hD z => by
      obtain ⟨D', hD', e⟩ := hD.descend su (T.mk_ker.trans T.span_eq.symm) z
      simpa only [e] using hc D' hD'
  have h := (hy.reindex (Equiv.sumAssoc ..).symm (v := Sum.elim (Ideal.Quotient.mk T ∘ f) (Sum.elim (Ideal.Quotient.mk T ∘ t) y))
    (by rintro (_ | _ | _) <;> rfl)).quotient (q := Ideal.Quotient.lift T π le) (Ideal.Quotient.lift_surjective_of_surjective _ _ onto)
    (by rw [Ideal.ker_quotient_lift, ker, Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, FlagBlowupChart.map_ideal])
  have := isNoetherianRing_of_surjective _ _ π onto
  have := FFinite.of_surjective (p := p) π onto
  exact coord_of_etale (y := Ideal.Quotient.lift T π le ∘ y) (h.reindex (.refl _) (by rintro (_ | _) <;> rfl))
    (map_natCast π p ▸ map_nonunit π _ hp) fun i => map_nonunit π _ (ht i)

theorem coord_cons {a : R} {t : ι → R} (h : IsCoord (Sum.elim ![a] t)) {r : ℕ} {e : Fin r → ι} (inj : Injective e) : IsCoord (vecCons a (t ∘ e)) := by
  convert h.comp (f := (Fin.cons (.inl 0) (.inr ∘ e) : Fin (r + 1) → _)) (Fin.cons_injective_iff.2 ⟨by simp, Sum.inr_injective.comp inj⟩)
  exact funext (Fin.cases rfl fun _ => rfl)

theorem smooth_at {a : R} (h : IsCoord ![a]) {𝔶 : Ideal R} [𝔶.IsPrime] (m : a ∈ 𝔶) : CoordAt 𝔶 ![a] := by
  have := h.1
  have b : Bijective (algebraMap R (Localization.AtPrime (maximalIdeal R))) :=
    (IsLocalization.atUnits R (maximalIdeal R).primeCompl (S := Localization.AtPrime (maximalIdeal R)) fun _ => not_not.1).bijective
  refine ConeAux.smooth_mono (𝔶 := maximalIdeal R) ⟨inferInstance, FlagBlowupChart.coord_quot (τ := Empty.elim) (σ := ![a]) ?_ _ b.2 ?_⟩
    (le_maximalIdeal_of_isPrime _) m
  · convert h.comp (Equiv.emptySum Empty (Fin 1)).injective
    exact funext (Sum.rec nofun fun _ => rfl)
  · rw [(RingHom.injective_iff_ker_eq_bot _).1 b.1, ideal, Set.range_eq_empty, Ideal.span_empty]

theorem smooth_prime {a : R} (h : IsCoord ![a]) : IsDomain R ∧ Prime a := by
  have b := ConeAux.coord_prime (h.comp (injective_of_subsingleton (Empty.elim : _ → Fin 1)))
  rw [ideal, Set.range_eq_empty, Ideal.span_empty] at b
  exact ⟨.of_bot_isPrime _, (Ideal.span_singleton_prime fun z => h.2.2 1 (by simp [z]) 0 isUnit_one).1 (by simpa [ideal] using ConeAux.coord_prime h)⟩

theorem flat_base {f : B →+* R} (h : f.Flat) {q : B →+* Λ} {r : R →+* D} (hq : Surjective q) (hr : Surjective r)
    (k : (RingHom.ker q).map f = RingHom.ker r) : ∃ g : Λ →+* D, (∀ b, g (q b) = r (f b)) ∧ g.Flat := by
  let a := RingHom.quotientKerEquivOfSurjective hq
  let c := (Ideal.quotEquivOfEq k).trans (RingHom.quotientKerEquivOfSurjective hr)
  refine ⟨_, fun b => ?_, ((RingHom.Flat.of_bijective (f := a.symm.toRingHom) a.symm.bijective).comp (Stalk.flat_quotient h _)).comp
    (.of_bijective (f := c.toRingHom) c.bijective)⟩
  rw [RingHom.comp_apply, RingHom.comp_apply, show a.symm.toRingHom (q b) = Ideal.Quotient.mk _ b from a.symm_apply_eq.2 rfl]; rfl

theorem site_of_flat {S : Eis Λ U} {𝔶 : Ideal Λ} (sm : IsCoord ![(S.p : Λ)]) (h : S.Nodal 𝔶 ∨ S.Good 𝔶) {ψ : Λ →+* D}
    (flat : ∃ g : Λ ⧸ Ideal.span {S.L, S.L'} →+* D, g.comp (Ideal.Quotient.mk _) = ψ ∧ g.Flat) (smD : IsCoord ![(S.p : D)])
    (le : (Ideal.span {(S.p : D)}).comap ψ ≤ 𝔶) : S.Site 𝔶 ψ := by
  obtain ⟨dom, pr⟩ := smooth_prime smD
  obtain ⟨g, hg, flat⟩ := flat
  have z (x) (m : x ∈ ({S.L, S.L'} : Set Λ)) : ψ x = 0 := by
    rw [← hg, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span m), map_zero]
  have J : S.J ≤ (Ideal.span {(S.p : D)}).comap ψ :=
    Ideal.span_le.2 (Set.insert_subset (by simp [Ideal.mem_span_singleton_self]) fun x m => by simp [z x m])
  have : 𝔶.IsPrime := h.elim (·.isPrime) (·.prime)
  have at𝔶 : PrimeAt 𝔶 S.J := h.elim (·.primeAt) fun h => by
    have := ConeAux.primeAt_of_loc (ConeAux.coordAt_prime (ConeAux.good_coordAt h (smooth_at sm (h.le (Ideal.subset_span (.inl rfl))))))
    simpa only [ConeAux.ideal_cons, ConeAux.ideal_nil, sup_bot_eq, Eis.J, Ideal.span_insert] using this
  refine ⟨this, dom, pr, z _ (.inl rfl), z _ (.inr rfl), J.trans le, fun x d => by_contra fun no => pr.not_dvd_one ?_⟩
  subst hg
  algebraize [g]
  refine Ideal.mem_span_singleton.1 (Ideal.map_comap_le (f := g) (FlatColon.mem (I := (Ideal.span {(S.p : Λ)}).map (Ideal.Quotient.mk _))
    (a := Ideal.Quotient.mk _ x) (Ideal.Quotient.mk_surjective.forall.2 fun y m => ?_) ?_))
  · rw [← map_mul, Ideal.mem_quotient_iff_mem_sup, ← Ideal.span_insert] at m
    obtain ⟨s, hs, e⟩ := (at𝔶.2 x y m).resolve_left no
    exact ((((Ideal.span_singleton_prime pr.1).2 pr).comap _).mem_or_mem (J e)).resolve_left fun k => hs (le k)
  · simp only [Ideal.map_span, Set.image_singleton, map_natCast, mul_one]
    exact Ideal.mem_span_singleton.2 d

theorem frame_div {r : ℕ} {a t z : R} {w : Fin r → R} (h : IsFrame (vecCons a (vecCons t w))) (m : t * z ∈ ideal w) :
    z ∈ ideal (vecCons a (vecCons t w)) := by
  obtain ⟨c, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 m
  exact FlagBlowupChart.frame_rel h (vecCons 0 (vecCons z (-c))) (by simp [Fin.sum_univ_succ, ← e, mul_comm (w _)]) (Fin.succ 0)

end ArtinAllFields.EisensteinContinuation₃.Sh
