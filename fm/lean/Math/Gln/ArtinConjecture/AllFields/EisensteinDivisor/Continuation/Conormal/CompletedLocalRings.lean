import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Twist.Main
import Gln.ArtinConjecture.AllFields.CharacterSpaces.CompletionAlongIdeal
import Gln.ArtinConjecture.AllFields.RigidSpaces.Stalk
import Gln.ArtinConjecture.AllFields.Monodromy.PointsAndMoments
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Germ.Frames
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Regularity
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.ConormalRestriction
open ArtinSoluble ArtinSoluble.CA IsLocalRing TrivialisationTwist
open ConeAux (loc mem_loc le_loc loc_le)
variable {p : ℕ} {A Λ Λ' Z R U U' : Type} [CommRing A] [CommRing Λ] [CommRing Λ'] [CommRing Z] [CommRing R] [IsLocalRing Z]
  {𝔰 𝔶 : Ideal Λ} {χ : Λ →+* Z} {𝓔 : Eis Λ U}

theorem unit_iff (h : (maximalIdeal Z).comap χ = 𝔰) {x} : IsUnit (χ x) ↔ x ∉ 𝔰 := h ▸ not_not.symm

theorem comap_local [IsLocalRing R] (g : Z →+* R) [IsLocalHom g] : (maximalIdeal R).comap g = maximalIdeal Z :=
  Ideal.ext fun x => not_congr (isUnit_map_iff g x)

theorem exists_quot {I : Ideal Z} (le : I ≤ maximalIdeal Z) : ∃ (Q : Type) (_ : CommRing Q) (_ : IsLocalRing Q) (q : Z →+* Q),
    IsLocalHom q ∧ Function.Surjective q ∧ (∀ x, q x = 0 ↔ x ∈ I) ∧ (∀ a x, q a ∣ q x ↔ x ∈ Ideal.span {a} ⊔ I) ∧
    ∀ (R : Type) [CommRing R] (f : Z →+* R), I ≤ RingHom.ker f → ∃ g : Q →+* R, ∀ x, g (q x) = f x := by
  have := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal Z).ne_top le)
  have su := Ideal.Quotient.mk_surjective (I := I)
  have := IsLocalRing.of_surjective' _ su
  refine ⟨_, _, this, _, .of_surjective _ su, su, fun _ => Ideal.Quotient.eq_zero_iff_mem, fun a x => ?_,
    fun R _ f h => ⟨Ideal.Quotient.lift I f h, fun _ => rfl⟩⟩
  rw [← Ideal.mem_quotient_iff_mem_sup, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]

theorem dom_quot {q : A →+* R} [Nontrivial R] (su : Function.Surjective q) {I J : Ideal A} (hI : I.IsPrime) (hJ : J.IsPrime)
    (ker : ∀ x, q x = 0 ↔ x ∈ I) (dvd : ∀ x, (p : R) ∣ q x ↔ x ∈ J) (hp : (p : A) ∉ I) : IsDomain R ∧ Prime (p : R) := by
  have : NoZeroDivisors R := ⟨fun {a b} => by
    obtain ⟨a, rfl⟩ := su a
    obtain ⟨b, rfl⟩ := su b
    simpa only [← map_mul, ker] using hI.mem_or_mem⟩
  refine ⟨NoZeroDivisors.to_isDomain R, by rwa [← map_natCast q, Ne, ker], fun u => hJ.one_notMem ((dvd 1).1 u.dvd), su.forall₂.2 fun a b => ?_⟩
  simpa only [← map_mul, dvd] using hJ.mem_or_mem

section hat
variable (h : Sheet.IsAlong p 𝔰 𝔰 χ)
include h

theorem isCompleteNoetherianLocal_completion : IsCNL Z :=
  have := h.noetherian
  have : IsAdicComplete (maximalIdeal Z) Z := h.map ▸ h.complete
  by constructor

theorem hat_lift [IsCNL R] (f : Λ →+* R) (e : (maximalIdeal R).comap f = 𝔰) : ∃ g : Z →+* R, IsLocalHom g ∧ ∀ x, g (χ x) = f x := by
  obtain ⟨g, rfl, -⟩ := h.lift R f (complete_of_le (J := maximalIdeal R) inferInstance (IsNoetherian.noetherian _)
    ((Ideal.map_le_iff_le_comap.2 e.ge).trans Ideal.le_radical)) fun _ => (unit_iff e).2
  have : maximalIdeal Z ≤ (maximalIdeal R).comap g := h.map ▸ Ideal.map_le_iff_le_comap.2 e.ge
  exact ⟨g, ⟨fun a u => not_not.1 fun k => this k u⟩, fun _ => rfl⟩

theorem hat_ext [IsCNL R] (g g' : Z →+* R) [IsLocalHom g] (e : ∀ x, g (χ x) = g' (χ x)) : g = g' := by
  have c : (maximalIdeal R).comap (g.comp χ) = 𝔰 := by rw [← Ideal.comap_comap, comap_local, h.comap]
  exact (h.lift R _ (complete_of_le (J := maximalIdeal R) inferInstance (IsNoetherian.noetherian _)
    ((Ideal.map_le_iff_le_comap.2 c.ge).trans Ideal.le_radical)) fun _ => (unit_iff c).2).unique rfl (RingHom.ext e)

variable [Fact p.Prime] [IsNoetherianRing Λ] [FFinite p Λ]

theorem hat_coord {ι : Type} [Fintype ι] {τ : ι → Λ} (c : CoordAt 𝔰 τ) (hp : (p : Λ) ∈ 𝔰) : IsCoord fun i => χ (τ i) := by
  have := h.noetherian
  have := h.isFFinite
  have pm : (p : Z) ∈ maximalIdeal Z := map_natCast χ p ▸ h.comap.ge hp
  obtain ⟨_, reg, mem, ind⟩ := c
  obtain ⟨k, rfl⟩ : ∃ k : Localization.AtPrime 𝔰 →+* Z, k.comp (algebraMap Λ _) = χ :=
    ⟨_, IsLocalization.lift_comp (M := 𝔰.primeCompl) fun s => (unit_iff h.comap).2 s.2⟩
  have m : (maximalIdeal _).map k = maximalIdeal Z := by rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, h.map]
  have tm {x} (hx : x ∈ maximalIdeal _) := m.le (Ideal.mem_map_of_mem k hx)
  have : IsLocalHom k := ⟨fun a u => not_not.1 fun n => tm n u⟩
  have et := h.etale.of_comp (Stalk.etale_loc _)
  refine ⟨(et.regular_iff pm).2 reg, fun i => tm (mem i), fun c hc i => ?_⟩
  have (i : ι) : ∃ a, c i - k a ∈ maximalIdeal Z := by
    obtain ⟨s, hs, a, e⟩ := h.dense (c i) 1
    obtain ⟨v, hv⟩ := (IsLocalization.map_units (M := 𝔰.primeCompl) (Localization.AtPrime 𝔰) ⟨s, hs⟩).exists_left_inv
    rw [pow_one, h.map] at e
    refine ⟨v * algebraMap Λ _ a, mem1 e (k v) ?_⟩
    have := congrArg k hv
    simp only [map_mul, map_one, RingHom.comp_apply] at this ⊢
    linear_combination -c i * this
  choose a ha using this
  obtain ⟨s, hs, e⟩ := memAt_of_flat (et.flat (maximalIdeal_le_jacobson _ pm)) (I := maximalIdeal _ ^ 2) (x := ∑ i, a i * algebraMap Λ _ (τ i)) (by
    rw [Ideal.map_pow, m, ← Submodule.sub_mem_iff_right _ hc, map_sum, ← Finset.sum_sub_distrib, sq]
    exact sum_mem fun i _ => mem1 (Ideal.mul_mem_mul (ha i) (tm (mem i))) 1 (by simp [sub_mul]))
  rw [comap_local] at hs
  exact (Submodule.sub_mem_iff_left _ (tm (ind a ((Ideal.unit_mul_mem_iff_mem _ (not_not.1 hs)).1 e) i))).1 (ha i)

theorem hat_site (pe : 𝓔.p = p) (sm : CoordAt 𝔰 ![(p : Λ)]) (nodal : 𝓔.Nodal 𝔶) (good : 𝓔.Good 𝔰) {𝔢 : Ideal Λ} [𝔢.IsPrime]
    (hJ : 𝓔.J ≤ 𝔢) (le : 𝔢 ≤ 𝔶) (le' : 𝔢 ≤ 𝔰) (k : Z →+* R) (hL : k (χ 𝓔.L) = 0) (hL' : k (χ 𝓔.L') = 0) :
    ∃ (D : Type) (_ : CommRing D) (_ : IsLocalRing D) (ρ : Z →+* D) (g : D →+* R), IsLocalHom ρ ∧ 𝓔.Site 𝔶 (ρ.comp χ) ∧ ∀ x, g (ρ x) = k x := by
  subst pe
  have := good.prime
  have := nodal.isPrime
  have := h.noetherian
  obtain ⟨m₀, m₁, m₂⟩ := J_le.1 good.le
  have fr := (hat_coord h (((ConeAux.ind_pair m₁ m₂).2 good.indep).coordAt sm) m₀).isFrame
  have hI := Box.frame_prime fr {1, 2}
  have hK := Box.frame_prime fr {0, 1, 2}
  have np := Box.frame_notMem fr (V := {1, 2}) (i := 0) (by simp)
  simp only [Set.image_insert_eq, Set.image_singleton, Matrix.cons_val, map_natCast] at hI hK np
  obtain ⟨D, _, _, ρ, l, su, ker, dvd, lift⟩ := exists_quot (le_maximalIdeal hI.ne_top)
  specialize dvd 𝓔.p
  rw [map_natCast, ← Ideal.span_insert] at dvd
  obtain ⟨dom, pr⟩ := dom_quot su hI hK ker dvd np
  obtain ⟨g, hg⟩ := lift R k (Ideal.span_le.2 (Set.pair_subset hL hL'))
  refine ⟨D, _, ‹_›, ρ, g, l, ⟨‹_›, dom, pr, (ker _).2 (Ideal.subset_span (.inl rfl)), (ker _).2 (Ideal.subset_span (.inr rfl)),
    hJ.trans le, fun x hx => ?_⟩, hg⟩
  obtain ⟨s, hs, e⟩ := memAt_of_flat h.flat (I := 𝓔.J) (x := x) (by simpa [Eis.J, Ideal.map_span, Set.image_insert_eq] using (dvd _).1 hx)
  exact mem_loc.1 ((nodal.loc_isPrime.2.mem_or_mem (le_loc e)).resolve_left fun k => hs (h.comap.ge (le' (loc_le le hJ k))))
end hat

theorem exists_dom [𝔶.IsPrime] (nodal : 𝓔.Nodal 𝔶) : 𝓔.L' ∉ loc 𝔶 (.span {(𝓔.p : Λ), 𝓔.L}) ∧
    ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (π : Λ →+* D), Prime (𝓔.p : D) ∧ π 𝓔.L = 0 ∧
    (∀ x, (𝓔.p : D) ∣ π x ↔ x ∈ loc 𝔶 (.span {(𝓔.p : Λ), 𝓔.L})) ∧ ∀ z, ∃ s ∉ 𝔶, ∃ r, z * π s = π r := by
  obtain ⟨r₁, r₂, r₃⟩ := regular_three nodal.isRegular.toIsWeaklyRegular
  have hQ := ConeAux.map_prime nodal.loc_isPrime.1
  simp only [loc, Ideal.mem_comap, Ideal.map_span, Set.image_pair, map_natCast] at hQ r₁ r₂ r₃ ⊢
  refine ⟨fun k => ?_, ?_⟩
  · obtain ⟨a, b, e⟩ := Ideal.mem_span_pair.1 k
    exact hQ.one_notMem (Ideal.mem_span_pair.2 (r₃ 1 a b (by rw [e, mul_one])))
  obtain ⟨P, min, le⟩ := @Ideal.exists_minimalPrimes_le _ _ _ _ hQ (Ideal.span_mono (Set.subset_insert ..))
  obtain ⟨D, _, _, ρ, -, su, ker, dvd, -⟩ := exists_quot (le_maximalIdeal min.1.1.ne_top)
  specialize dvd 𝓔.p
  rw [Ideal.span_insert] at le
  rw [map_natCast, (sup_le le_sup_left le).antisymm (sup_le_sup_left min.1.2 _), ← Ideal.span_insert] at dvd
  obtain ⟨dom, pr⟩ := dom_quot su min.1.1 hQ ker dvd fun k => by
    obtain ⟨x, hx, e⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes min k
    obtain ⟨w, e⟩ := Ideal.mem_span_singleton.1 e
    obtain ⟨v, rfl⟩ := r₂ _ _ e.symm
    exact hx (Ideal.mem_span_singleton.2 ⟨v, sub_eq_zero.1 (r₁ _ (by linear_combination e))⟩)
  refine ⟨D, _, dom, ρ.comp (algebraMap Λ _), pr, (ker _).2 (min.1.2 (Ideal.mem_span_singleton_self _)), fun x => dvd _, su.forall.2 fun z => ?_⟩
  obtain ⟨⟨r, s⟩, e⟩ := IsLocalization.surj 𝔶.primeCompl z
  exact ⟨s, s.2, r, (map_mul ..).symm.trans (congrArg ρ e)⟩

theorem exists_fixed {𝓔' : Eis Λ' U'} {ret : Λ' →+* Λ} {χ : Λ' →+* Z} (W : 𝓔'.Twist (𝔶.comap ret) χ) (pe : 𝓔'.p = 𝓔.p)
    (nodal : 𝓔.Nodal 𝔶) (fix : ∀ x, ret (W.gΛ x) = ret x) (dvd : 𝓔.L ∣ ret 𝓔'.L) (cen : (maximalIdeal Z).comap χ = 𝔰.comap ret)
    (good : 𝓔'.Good (𝔰.comap ret)) {𝔢 : Ideal Λ} [𝔢.IsPrime] (hJ : 𝓔.J ≤ 𝔢) (le : 𝔢 ≤ 𝔶) (le' : 𝔢 ≤ 𝔰) (d : U' → Λ)
    (prop : ∀ a b, MemAt 𝔰 (.span {(𝓔.p : Λ), 𝓔.L}) (d a * ret (𝓔'.dL b) - d b * ret (𝓔'.dL a))) (hσ : (𝓔.p : Λ) ∣ d W.σ)
    (hu : ∃ c : Λˣ, d W.u - c * 𝓔.L' ∈ Ideal.span {(𝓔.p : Λ), 𝓔.L}) (he : d W.e ∉ 𝔰) (he' : d W.e ∈ 𝔶) :
    ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (π : Λ' →+* D), W.IsFixed π := by
  have Y := nodal.isPrime
  obtain ⟨nl, D, _, dom, π, pr, hL, dv, surj⟩ := exists_dom nodal
  obtain ⟨P, P'⟩ := nodal.loc_isPrime
  have sub := le_loc (𝔶 := 𝔶) (I := .span {(𝓔.p : Λ), 𝓔.L})
  have l₁ : loc 𝔶 (.span {(𝓔.p : Λ), 𝓔.L}) ≤ loc 𝔶 𝓔.J := ConeAux.loc_mono (Ideal.span_mono (by grind))
  generalize loc 𝔶 (.span {(𝓔.p : Λ), 𝓔.L}) = 𝔡 at *
  have l₂ := l₁.trans (loc_le le hJ)
  have c : (Ideal.span {(𝓔'.p : D)}).comap (π.comp ret) = 𝔡.comap ret := Ideal.ext fun x => by simp [Ideal.mem_span_singleton, pe, dv]
  obtain ⟨K, _, q, hq⟩ : ∃ (K : Type) (_ : Field K) (q : Λ →+* K), ∀ {x}, q x = 0 ↔ x ∈ 𝔡 :=
    ⟨_, _, algebraMap Λ 𝔡.ResidueField, Ideal.algebraMap_residueField_eq_zero⟩
  have nz {x} (hx : x ∉ 𝔰) : q x ≠ 0 := fun k => hx (le' (l₂ (hq.1 k)))
  replace prop (a b : U') : q (d a) * q (ret (𝓔'.dL b)) = q (d b) * q (ret (𝓔'.dL a)) := by
    obtain ⟨s, hs, e⟩ := prop a b
    simpa [nz hs, sub_eq_zero] using hq.2 (sub e)
  obtain ⟨m₀, m₁⟩ := Set.pair_subset_iff.1 (Ideal.span_le.1 sub)
  have n₀ : (𝓔'.p : Λ') ∈ 𝔡.comap ret := by simpa [pe] using m₀
  have n₁ : 𝓔'.L ∈ 𝔡.comap ret := 𝔡.mem_of_dvd dvd m₁
  refine ⟨D, _, dom, π.comp ret, pe ▸ pr, fun x => congrArg π (fix x), zero_dvd_iff.1 (hL ▸ map_dvd π dvd), ?_, ?_, fun s hs k => ?_⟩
  · rw [c]
    obtain ⟨a, b, ind⟩ := good.indep
    obtain ⟨v, hv⟩ := W.derσ
    refine ⟨inferInstance, J_le.2 ⟨n₀, n₁, ?_⟩, a, b, fun k => ind (le' (l₂ k))⟩
    refine (Ideal.unit_mul_mem_iff_mem _ v.isUnit).1 ((Submodule.sub_mem_iff_right _ ?_).1 (Ideal.span_le.2 (Set.pair_subset n₀ n₁) hv))
    exact hq.1 (by simpa [hq.2 (𝔡.mem_of_dvd hσ m₀), nz he] using prop W.e W.σ)
  · rw [c, cen]; exact fun x hx => ⟨le (l₂ hx), le' (l₂ hx)⟩
  obtain ⟨a, z, e⟩ := Ideal.mem_span_pair.1 k
  obtain ⟨t, ht, r, e'⟩ := surj z
  have e₁ := hq.2 ((dv (t * ret s * ret (𝓔'.dL W.u) - r * ret (𝓔'.dL W.e))).1 ⟨a * π t, by
    simp only [map_sub, map_mul, RingHom.comp_apply, pe] at e ⊢; linear_combination π (ret (𝓔'.dL W.e)) * e' - π t * e⟩)
  obtain ⟨a₀, h₀⟩ := exists_dL_notMem_of_eis_good good
  have ne := right_ne_zero_of_mul (prop W.e a₀ ▸ mul_ne_zero (nz he) (nz h₀))
  obtain ⟨v, hv⟩ := hu
  replace hv := hq.2 (sub hv)
  have e₂ : q (r * d W.e - t * ret s * v * 𝓔.L') = 0 := mul_left_cancel₀ ne (by
    simp only [map_sub, map_mul] at e₁ hv ⊢
    linear_combination q t * q (ret s) * (prop W.e W.u + q (ret (𝓔'.dL W.e)) * hv) - q (d W.e) * e₁)
  obtain ⟨w, hw, e₃⟩ := mem_loc.1 ((P'.mem_or_mem ((Submodule.sub_mem_iff_left _ (Ideal.mul_mem_left _ _ (J_le.1 le_loc).2.2)).1
    (l₁ (hq.1 e₂)))).resolve_right fun k => he (le' (loc_le le hJ k)))
  obtain ⟨x, y, z, e₃⟩ := Submodule.mem_span_triple.1 e₃
  replace e₃ := congrArg q e₃
  have e₄ : q (v * (w * t * ret s) - z * d W.e) = 0 := mul_left_cancel₀ (mt hq.1 nl) (by
    simp only [map_sub, map_mul, map_add, smul_eq_mul, hq.2 m₀, hq.2 m₁] at e₂ e₃ ⊢
    linear_combination -q w * e₂ - q (d W.e) * e₃)
  exact Y.mul_notMem (Y.mul_notMem hw ht) hs ((Ideal.unit_mul_mem_iff_mem _ v.isUnit).1
    ((Submodule.sub_mem_iff_left _ (Ideal.mul_mem_left _ _ he')).1 (le (l₂ (hq.1 e₄)))))

end ArtinAllFields.EisensteinContinuation₃.ConormalRestriction
