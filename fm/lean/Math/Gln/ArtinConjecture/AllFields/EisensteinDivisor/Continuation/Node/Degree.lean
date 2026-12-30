import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Node.TransitionFunctions
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Law.Main
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.Node
open IsLocalRing Matrix Eis
variable {Λ A D U : Type} [CommRing Λ] [CommRing A] [CommRing D] {S : Eis Λ U} {𝔶 : Ideal Λ} {ψ : Λ →+* D} {γ γ' : U → D}

section localised
variable [P : 𝔶.IsPrime] [Algebra Λ A] [IsLocalization.AtPrime A 𝔶] [IsLocalRing A] [Algebra A D] [IsDomain D]

theorem memAt_iff_map (I : Ideal Λ) (x : Λ) : MemAt 𝔶 I x ↔ algebraMap Λ A x ∈ I.map (algebraMap Λ A) :=
  (IsLocalization.algebraMap_mem_map_algebraMap_iff 𝔶.primeCompl A I x).symm

theorem not_good (node : 𝔶 ∈ S.sing.minimalPrimes) : ¬ S.Good 𝔶 := fun ⟨_, _, a, b, h⟩ =>
  h (sub_mem (𝔶.mul_mem_right _ (dL_mem_of_mem_minimalPrimes_sing node a)) (𝔶.mul_mem_right _ (dL_mem_of_mem_minimalPrimes_sing node b)))

theorem memAt_sing (nodal : S.Nodal 𝔶) (node : 𝔶 ∈ S.sing.minimalPrimes) : ∀ x ∈ 𝔶, MemAt 𝔶 S.sing x := by
  obtain ⟨𝔫, le, m, -, h, -⟩ := nodal.exists_node (not_good node)
  exact fun x hx => h x (node.2 m.1 le hx)

theorem max_le {I : Ideal Λ} (h : ∀ x ∈ 𝔶, MemAt 𝔶 I x) {G : Ideal A} (le : I ≤ G.comap (algebraMap Λ A)) : maximalIdeal A ≤ G := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal 𝔶 A]
  exact Ideal.map_le_iff_le_comap.2 fun x hx => Ideal.map_le_iff_le_comap.2 le ((memAt_iff_map _ _).1 (h x hx))

variable (site : S.Site 𝔶 ψ) (comm : ∀ r, algebraMap A D (algebraMap Λ A r) = ψ r)
include site comm

theorem ker_le {r : A} (h : (S.p : D) ∣ algebraMap A D r) : r ∈ S.J.map (algebraMap Λ A) := by
  obtain ⟨⟨x, s⟩, e⟩ := IsLocalization.surj 𝔶.primeCompl r
  rw [← Ideal.mul_unit_mem_iff_mem _ (IsLocalization.map_units A s), e]
  exact (memAt_iff_map _ _).1 (site.generic _ (by rw [← comm, ← e, map_mul]; exact h.mul_right _))

variable (nodal : S.Nodal 𝔶) (node : 𝔶 ∈ S.sing.minimalPrimes)
include nodal node

theorem exists_isNode : ∃ (h : A) (ξ : M₂ Λ), IsNode D (S.p : A) h (ξ.map (algebraMap Λ A)) := by
  have sing := memAt_sing nodal node
  obtain ⟨_, _, _, pr⟩ := id nodal
  obtain ⟨C, C', -, -, -, pr, mem, -⟩ := pr.two (not_good node)
  have hu : IsUnit (algebraMap Λ A C'.det) := (IsLocalization.AtPrime.isUnit_to_map_iff A 𝔶 _).2 fun h => pr.node mem (sing _ h)
  obtain ⟨e, hq⟩ := S.pow
  have eis := pr.memAt_eis mem
  simp only [memAt_iff_map (A := A)] at eis
  refine ⟨algebraMap Λ A (S.q * C'.det), C'.adjugate * C - (C'.adjugate * C).adjugate, ?_⟩
  rw [← RingHom.mapMatrix_apply, map_sub, RingHom.map_adjugate]
  have hd : ((algebraMap Λ A).mapMatrix (C'.adjugate * C)).det = algebraMap Λ A C'.det * algebraMap Λ A C.det := by
    rw [← RingHom.map_det]; simp [det_adjugate]
  have ht : ((algebraMap Λ A).mapMatrix (C'.adjugate * C)).trace = algebraMap Λ A (C.adjugate * C').trace := by
    rw [RingHom.mapMatrix_apply, ← AddMonoidHom.map_trace]
    congr 1
    simp only [trace_fin_two, mul_apply]; simp [adjugate_fin_two]; ring
  generalize (C.adjugate * C').trace = T at eis ht
  have zero (x : Λ) (hx : x ∈ ({C.det, T + S.q * C'.det} : Set Λ)) : ψ x = 0 := by
    rw [← comm]
    refine (Ideal.map_le_iff_le_comap (K := RingHom.ker (algebraMap A D))).2 ?_ ((eis x).2 (Ideal.mem_map_of_mem _ (Ideal.subset_span hx)))
    simp [Ideal.span_le, Set.insert_subset_iff, comm, site.mapL, site.mapL']
  have hpq : (S.p : Λ) ∣ S.q * C'.det := ⟨S.p ^ e * C'.det, by rw [hq]; push_cast; ring⟩
  have hJ : S.J.map (algebraMap Λ A) ≤ (Ideal.span {C.det, (S.p : Λ), T}).map (algebraMap Λ A) := by
    have hp : (S.p : Λ) ∈ Ideal.span {C.det, (S.p : Λ), T} := Ideal.subset_span (by simp)
    refine Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 (Set.insert_subset (Ideal.mem_map_of_mem _ hp) fun x hx => ?_))
    refine Ideal.map_mono (Ideal.span_le.2 ?_) ((eis x).1 (Ideal.mem_map_of_mem _ (Ideal.subset_span hx)))
    exact Set.pair_subset (Ideal.subset_span (by simp)) (Ideal.add_mem _ (Ideal.subset_span (by simp)) (Ideal.mem_of_dvd _ hpq hp))
  rw [Ideal.map_span _ {C.det, (S.p : Λ), T}, Set.image_insert_eq, Set.image_pair, map_natCast, Ideal.span_insert] at hJ
  refine isNode_of _ ?_ (by simpa using site.prime) ⟨e, _, hu, by simp [hq]⟩ (fun i j => ?_) (fun G hp hG => ?_) ?_ ?_ (fun r hr => ?_) fun r hr => ?_
  · rw [← map_ofNat (algebraMap Λ A) 2, IsLocalization.AtPrime.isUnit_to_map_iff A 𝔶]
    obtain ⟨n, hn⟩ := S.prime.odd_of_ne_two S.odd
    exact fun h => P.one_notMem (by simpa [hn] using sub_mem (site.le p_mem) (𝔶.mul_mem_right (n : Λ) h))
  · exact (IsLocalization.AtPrime.to_map_mem_maximal_iff A 𝔶 _).2 (by rw [mul_apply]; exact 𝔶.sum_mem fun k _ => 𝔶.mul_mem_left _ (mem _ _))
  · refine max_le (fun x hx => (pr.memAt_sing mem x).1 (sing x hx)) (Ideal.span_le.2 (Set.range_subset_iff.2 ?_))
    have (i j : Fin 2) : algebraMap Λ A (C i j) ∈ G := by
      have : C'.det * C i j = (C' * (C'.adjugate * C)) i j := by rw [← mul_assoc, mul_adjugate]; simp
      rw [← Ideal.unit_mul_mem_iff_mem _ hu, ← map_mul, this, mul_apply]
      exact (G.comap (algebraMap Λ A)).sum_mem fun k _ => Ideal.mul_mem_left _ _ (hG k j)
    simp [Fin.forall_fin_succ, this, hp]
  · rw [hd, map_mul, comm, comm, zero C.det (by simp), mul_zero]
  · rw [ht, ← map_add, comm, zero _ (by simp)]
  · rw [hd, ht, Ideal.span_singleton_mul_left_unit hu]
    exact hJ (ker_le site comm (by simpa using hr))
  rw [hd, ht, mul_left_comm, Ideal.unit_mul_mem_iff_mem _ hu] at hr
  obtain ⟨⟨x, s⟩, ex⟩ := IsLocalization.surj 𝔶.primeCompl r
  dsimp only at ex
  have key (L : Λ) (hL : L ∈ S.J) : MemAt 𝔶 (Ideal.span {(S.p : Λ), T}) (x * L) := by
    obtain ⟨a, b, hb, e⟩ := Ideal.mem_span_singleton_sup.1 (hJ (Ideal.mem_map_of_mem _ hL))
    rw [memAt_iff_map (A := A), Ideal.map_span, Set.image_pair, map_natCast, map_mul, ← ex, ← e]
    convert Ideal.mul_mem_left _ (algebraMap Λ A s) (add_mem (Ideal.mul_mem_left _ a hr) (Ideal.mul_mem_left _ r hb)) using 1
    ring
  obtain ⟨t, ht, h⟩ := key S.L (Ideal.subset_span (by simp))
  obtain ⟨t', ht', h'⟩ := key S.L' (Ideal.subset_span (by simp))
  rw [← mul_assoc] at h h'
  have := not_principal site nodal (by
    rw [← map_natCast ψ, ← dvd_add_left (map_dvd ψ hpq), ← map_add, zero (T + _) (by simp)]; exact dvd_zero _) h h'
  have nd {s : Λ} (hs : s ∉ 𝔶) := mt (mem_of_dvd site le_rfl site.le) hs
  have ex : ψ x = algebraMap A D r * ψ s := by rw [← comm, ← ex, map_mul, comm]
  simpa [site.prime.dvd_mul, ex, nd ht, nd ht', nd s.2] using this

theorem exists_module {μ : Dˣ} (hμ : ∀ a, (S.p : D) ∣ γ a - μ * ψ (S.dL a)) (law : S.IsLaw 𝔶 ψ γ) :
    ∃ M : Submodule A D, (∀ x ∈ M, ∀ k, S.Sec 𝔶 ψ k γ (μ * x)) ∧ (∀ x : D, S.p * x ∈ M → x ∈ M) ∧
      ∀ r ∈ maximalIdeal A, ∃ x ∈ M, (S.p : D) ∣ x - algebraMap A D r := by
  let M : Submodule A D :=
    { carrier := {x | ∀ k, S.Sec 𝔶 ψ k γ (μ * x)}
      zero_mem' := fun k 𝔤 le g a ha => ⟨1, g.prime.one_notMem, 0, by simp⟩
      add_mem' := fun h h' k 𝔤 le g a ha => by
        obtain ⟨s, hs, r, e⟩ := h k 𝔤 le g a ha
        obtain ⟨s', hs', r', e'⟩ := h' k 𝔤 le g a ha
        refine ⟨_, g.prime.mul_notMem hs hs', s' * r + s * r', ?_⟩
        convert (e.mul_left (ψ s')).add (e'.mul_left (ψ s)) using 1
        simp only [map_mul, map_add]; ring
      smul_mem' := fun c x h k 𝔤 le g a ha => by
        obtain ⟨s, hs, r, e⟩ := h k 𝔤 le g a ha
        obtain ⟨⟨u, t⟩, ex⟩ := IsLocalization.surj 𝔶.primeCompl c
        have ex := congrArg (algebraMap A D) ex
        refine ⟨_, g.prime.mul_notMem hs fun h => t.2 (le h), u * r, ?_⟩
        convert e.mul_left (ψ u) using 1
        simp only [map_mul, comm, Algebra.smul_def] at ex ⊢
        rw [← ex]; ring }
  refine ⟨M, fun _ h => h, fun x h k 𝔤 le g a ha => ?_, fun r hr => ?_⟩
  · have := g.prime
    obtain ⟨s, hs, r, w, e⟩ := h (k + 1) 𝔤 le g a ha
    have hγ : ¬ (S.p : D) ∣ γ a := by rw [dvd_iff_dvd_of_dvd_sub (hμ a), Units.dvd_mul_left]; exact mt (mem_of_dvd site le g.le) ha
    obtain ⟨t, ht, hJ⟩ := site.generic r ((site.prime.dvd_or_dvd ⟨ψ s * μ * x - S.p ^ k * w, by linear_combination -e⟩).resolve_right hγ)
    obtain ⟨u, v, v', e'⟩ := Submodule.mem_span_triple.1 hJ
    have e' : ψ u * S.p = ψ t * ψ r := by simpa [site.mapL, site.mapL'] using congrArg ψ e'
    refine ⟨_, g.prime.mul_notMem hs fun h => ht (le h), u, ψ t * w, mul_left_cancel₀ site.prime.ne_zero ?_⟩
    rw [map_mul]; linear_combination ψ t * e - γ a * e'
  · have := max_le (memAt_sing nodal node) (G := Submodule.comap (Algebra.linearMap A D) (M ⊔ (Ideal.span {(S.p : D)}).restrictScalars A))
      (sup_le (Ideal.span_le.2 fun x hx => ?_) (Ideal.span_le.2 (Set.range_subset_iff.2 fun a => ?_))) hr
    · obtain ⟨x, hx, v, hv, e : _ = algebraMap A D r⟩ := Submodule.mem_sup.1 this
      exact ⟨x, hx, by simpa [← e, Ideal.mem_span_singleton] using hv⟩
    · refine Submodule.mem_sup_right (S := M) ?_
      rcases hx with rfl | rfl | rfl <;> simp [comm, site.mapL, site.mapL']
    · refine (Submodule.mem_sup (p := M)).2 ⟨(μ⁻¹ : Dˣ).1 * γ a, fun k => by simpa using law.sec k a, _, ?_, add_sub_cancel _ _⟩
      simpa [Ideal.mem_span_singleton, comm, mul_sub] using (dvd_sub_comm.1 (hμ a)).mul_left (μ⁻¹ : Dˣ).1

theorem exists_glued [IsDomain A] (loc : ∀ x, ¬ (S.p : D) ∣ x → IsUnit x) :
    ∃ (y z : Λ) (θ : Dˣ), (∀ 𝔤 ≤ 𝔶, S.Good 𝔤 → y ∉ 𝔤 ∨ z ∉ 𝔤) ∧ ∀ γ, S.IsLaw 𝔶 ψ γ → ∀ k,
      Glued S 𝔶 ψ y z k γ 1 ∨ Glued S 𝔶 ψ y z k γ θ ∨ Glued S 𝔶 ψ y z k γ θ⁻¹ := by
  obtain ⟨h, ξ, H⟩ := exists_isNode site comm nodal node
  have hx := H.not_dvd
  have hq := H.dvd_quad
  have hh := H.dvd
  have ap := H.approx
  simp only [map_natCast, Matrix.map_apply, comm] at hx hq hh ap
  have hy : ¬ (S.p : D) ∣ ψ (ξ 0 1) := fun h => hx (site.prime.dvd_of_dvd_pow ((dvd_add_left (h.mul_right _)).1 hq))
  obtain ⟨u, hu⟩ := loc (ψ (ξ 0 0) + algebraMap A D h) (by rwa [dvd_add_left hh])
  obtain ⟨v, hv⟩ := loc (ψ (ξ 0 0) - algebraMap A D h) (by rwa [dvd_sub_left hh])
  refine ⟨ξ 0 1, ξ 1 0, u⁻¹ * v, fun 𝔤 le g => ?_, fun γ law k => ?_⟩
  · have G := g.prime
    by_contra! hyz
    have hx : ξ 0 0 ∈ 𝔤 := G.mem_of_pow_mem 2
      ((Ideal.add_mem_iff_left _ (𝔤.mul_mem_left (ξ 0 1) hyz.2)).1 (mem_of_dvd site le g.le (by simpa using hq)))
    have hm : ∀ i j, ξ.map (algebraMap Λ A) i j ∈ 𝔤.map (algebraMap Λ A) := by
      simp only [Fin.forall_fin_two, last_eq H.tr, neg_mem_iff]
      simp [Ideal.mem_map_of_mem, hx, hyz]
    refine not_good node (le.antisymm (fun r hr => ?_) ▸ g)
    obtain ⟨c, hc⟩ := H.gen _ ((IsLocalization.AtPrime.to_map_mem_maximal_iff A 𝔶 r).2 hr)
    rw [map_natCast] at hc
    obtain ⟨s, hs, e⟩ := (memAt_iff_map (𝔶 := 𝔶) 𝔤 r).2 ((Submodule.sub_mem_iff_left _
      (by exact Ideal.sum_mem _ fun i _ => Ideal.sum_mem _ (t := .univ) fun j _ => Ideal.mul_mem_right (c j i) _ (hm i j))).1
      (Ideal.map_mono g.le (ker_le site comm hc)))
    exact (G.mem_or_mem e).resolve_left fun h => hs (le h)
  obtain ⟨μ, hμ⟩ := exists_factor site nodal loc law.toModP
  obtain ⟨M, sec, sat, lift⟩ := exists_module site comm nodal node hμ law
  refine or_iff_not_imp_left.2 fun nt => ?_
  have red (x : D) (hx : x ∈ M) : ∃ r ∈ maximalIdeal A, (S.p : D) ∣ x - algebraMap A D r := by
    obtain ⟨s, hs, r, e⟩ := nodal.hartogs site (k := 1) (f := x) site.prime.not_dvd_one fun 𝔤 le g a ha => by
      obtain ⟨s, hs, r, e⟩ := sec x hx 1 𝔤 le g a ha
      rw [pow_one] at e ⊢
      refine ⟨s, hs, r * S.dL a, (Units.dvd_mul_left (u := μ)).1 ?_⟩
      convert e.add ((hμ a).mul_left (ψ r)) using 1
      rw [map_mul]; ring
    rw [pow_one, mul_one] at e
    have hr : r ∈ 𝔶 := by
      by_contra hr
      obtain ⟨x, rfl⟩ := loc x fun h => hr (mem_of_dvd site le_rfl site.le ((dvd_iff_dvd_of_dvd_sub e).1 (h.mul_left _)))
      refine nt ⟨μ * x, fun 𝔤 le g a ha => ?_⟩
      simp [rel_of_sec site hμ (sec _ hx (k + 1)) e le g ha fun h => hr (le h)]
    obtain ⟨w, hw⟩ := ((IsLocalization.AtPrime.isUnit_to_map_iff A 𝔶 s).2 hs).exists_left_inv
    have hw := congrArg (algebraMap A D) hw
    refine ⟨_, Ideal.mul_mem_left _ w ((IsLocalization.AtPrime.to_map_mem_maximal_iff A 𝔶 r).2 hr), ?_⟩
    simp only [map_mul, comm, map_one] at hw ⊢
    simpa [mul_sub, ← mul_assoc, hw] using e.mul_left (algebraMap A D w)
  obtain ⟨f, hf, g, hg, ef, eg, E⟩ := ap M sat red lift k
  have gl {θ : Dˣ} {s : Λ} (hs : s ∉ 𝔶) := glued_of_sec (θ := θ) site hμ (sec f hf (k + 1)) (sec g hg _) ef eg loc hy hs
  have key (u v : Dˣ) (e : (S.p : D) ^ (k + 1) ∣ ψ (ξ 0 1) * u * g - ψ (ξ 1 0) * v * f) : Glued S 𝔶 ψ (ξ 0 1) (ξ 1 0) k γ (u⁻¹ * v) := by
    refine gl P.one_notMem 0 0 ?_
    convert e.mul_left (u⁻¹ : Dˣ).1 using 1
    simp only [one_mul, mul_zero, add_zero, Units.val_mul]
    linear_combination -(ψ (ξ 0 1) * g) * u.inv_mul
  obtain ⟨a, b, e⟩ | ⟨t, rfl | rfl, e⟩ := E
  · obtain ⟨a', b', s, ea, eb⟩ := IsLocalization.surj₂ 𝔶.primeCompl A a b
    have ea := congrArg (algebraMap A D) ea
    have eb := congrArg (algebraMap A D) eb
    refine (nt (gl s.2 a' b' ?_)).elim
    convert e.mul_left (ψ s) using 1
    simp only [map_mul, map_add, map_natCast, comm] at ea eb ⊢
    rw [← ea, ← eb, Units.val_one]; ring
  · exact .inl (key u v (by rwa [hu, hv]))
  · rw [map_neg, sub_neg_eq_add, ← sub_eq_add_neg, ← hu, ← hv] at e
    exact .inr (by simpa using key v u e)
end localised

theorem trichotomy_local (site : S.Site 𝔶 ψ) (loc : ∀ x, ¬ (S.p : D) ∣ x → IsUnit x) (law : S.IsLaw 𝔶 ψ γ) (pos : S.Positive 𝔶 ψ γ')
    (node : 𝔶 ∈ S.sing.minimalPrimes) : S.Iso 𝔶 ψ γ γ' ∨ S.Iso 𝔶 ψ γ 1 ∨ S.Iso 𝔶 ψ (γ * γ') 1 := by
  have := site.dom
  obtain ⟨_, _, _, pr⟩ := pos.nodal
  obtain ⟨_, _, -⟩ := pr.smooth
  have := RegularLocalRings.isDomain (Localization.AtPrime 𝔶)
  obtain ⟨_, comm⟩ : ∃ _ : Algebra (Localization.AtPrime 𝔶) D, ∀ r, algebraMap _ D (algebraMap Λ (Localization.AtPrime 𝔶) r) = ψ r :=
    have hu (s : 𝔶.primeCompl) : IsUnit (ψ s) := loc _ (mt (mem_of_dvd site le_rfl site.le) s.2)
    ⟨(IsLocalization.lift hu).toAlgebra, IsLocalization.lift_eq hu⟩
  obtain ⟨y, z, θ, cover, H⟩ := exists_glued site comm pos.nodal node loc
  have H {γ} (law : S.IsLaw 𝔶 ψ γ) : (∀ k, Glued S 𝔶 ψ y z k γ 1) ∨ (∀ k, Glued S 𝔶 ψ y z k γ θ) ∨ ∀ k, Glued S 𝔶 ψ y z k γ θ⁻¹ := by
    by_contra! h
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, c, hc⟩ := h
    rcases H γ law (a + b + c) with h | h | h
    exacts [ha (h.mono (by omega)), hb (h.mono (by omega)), hc (h.mono (by omega))]
  obtain ⟨μ, hμ⟩ := exists_factor site pos.nodal loc (pos.isLaw site).toModP
  have h' := (H (pos.isLaw site)).resolve_left fun h =>
    not_iso_one site hμ pos.nodal (dL_mem_of_mem_minimalPrimes_sing node) (pos.ample_node site node) (iso_of_glued site cover h fun _ => .one)
  rcases H law with h | h
  · exact .inr (.inl (iso_of_glued site cover h fun _ => .one))
  rcases h with h | h <;> rcases h' with h' | h'
  · exact .inl (iso_of_glued site cover h h')
  · exact .inr (.inr (iso_of_glued site cover (fun k => by simpa using (h k).mul (h' k)) fun _ => .one))
  · exact .inr (.inr (iso_of_glued site cover (fun k => by simpa using (h k).mul (h' k)) fun _ => .one))
  · exact .inl (iso_of_glued site cover h h')

theorem exists_local [IsDomain D] {p : D} (hp : Prime p) : ∃ (E : Type) (_ : CommRing E) (_ : IsDomain E) (f : D →+* E), Prime (f p) ∧
    (∀ x, ¬ f p ∣ x → IsUnit x) ∧ (∀ (k : ℕ) x, f p ^ k ∣ f x → p ^ k ∣ x) ∧ ∀ x y, ∃ a b s, ¬ p ∣ s ∧ f a = x * f s ∧ f b = y * f s := by
  have := (Ideal.span_singleton_prime hp.ne_zero).2 hp
  let E := Localization.AtPrime (Ideal.span {p})
  have inj := IsLocalization.injective E (Ideal.span {p}).primeCompl_le_nonZeroDivisors
  have hm : maximalIdeal E = Ideal.span {algebraMap D E p} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Ideal.span {p}) E, Ideal.map_span, Set.image_singleton]
  refine ⟨E, _, inferInstance, algebraMap D E, ?_, fun x hx => ?_, fun k x hx => ?_, fun x y => ?_⟩
  · rw [← Ideal.span_singleton_prime ((map_ne_zero_iff _ inj).2 hp.ne_zero), ← hm]; infer_instance
  · rwa [← notMem_maximalIdeal, hm, Ideal.mem_span_singleton]
  · obtain ⟨s, hs, e⟩ := (memAt_iff_map (𝔶 := Ideal.span {p}) (A := E) (Ideal.span {p ^ k}) x).2
      (by simpa [Ideal.map_span, Ideal.mem_span_singleton] using hx)
    rw [Ideal.mem_span_singleton] at hs e
    exact hp.pow_dvd_of_dvd_mul_left k hs e
  · obtain ⟨a, b, s, ea, eb⟩ := IsLocalization.surj₂ (Ideal.span {p}).primeCompl E x y
    exact ⟨a, b, s, fun h => s.2 (Ideal.mem_span_singleton.2 h), ea.symm, eb.symm⟩

theorem trichotomy (site : S.Site 𝔶 ψ) (law : S.IsLaw 𝔶 ψ γ) (pos : S.Positive 𝔶 ψ γ')
    (node : 𝔶 ∈ S.sing.minimalPrimes) : S.Iso 𝔶 ψ γ γ' ∨ S.Iso 𝔶 ψ γ 1 ∨ S.Iso 𝔶 ψ (γ * γ') 1 := by
  have := site.dom
  obtain ⟨E, _, _, f, hp, loc, down, surj⟩ := exists_local site.prime
  rw [map_natCast] at hp loc down
  have d1 (x : D) : (S.p : E) ∣ f x ↔ (S.p : D) ∣ x := ⟨by simpa using down 1 x, fun h => by simpa using map_dvd f h⟩
  have site' : S.Site 𝔶 (f.comp ψ) :=
    ⟨site.isPrime, ‹_›, hp, by simp [site.mapL], by simp [site.mapL'], site.le, fun x hx => site.generic x ((d1 _).1 hx)⟩
  have modP {γ} (h : S.ModP ψ γ) : S.ModP (f.comp ψ) (f ∘ γ) :=
    ⟨fun a b => by simpa using map_dvd f (h.prop a b), by simpa [d1] using h.ne⟩
  have law' : S.IsLaw 𝔶 (f.comp ψ) (f ∘ γ) := ⟨modP law.toModP, fun k b 𝔤 le g a ha =>
    let ⟨s, hs, r, e⟩ := law.sec k b 𝔤 le g a ha; ⟨s, hs, r, by simpa using map_dvd f e⟩⟩
  have pos' : S.Positive 𝔶 (f.comp ψ) (f ∘ γ') := by
    obtain ⟨m, B, B', h, pr, b, c, P, hb, hc, hP, free⟩ := pos
    have e (X : Matrix (Fin m) (Fin m) Λ) : X.map (f.comp ψ) *ᵥ (f ∘ b) = f ∘ (X.map ψ *ᵥ b) :=
      funext fun i => (f.map_mulVec (X.map ψ) b i).symm
    refine ⟨m, B, B', modP h, pr, f ∘ b, f ∘ c, P, by rw [e, hb]; ext; simp, funext fun i => ?_, fun a => ?_, free⟩
    · exact (f.map_vecMul ((B + S.q • B').map ψ) c i).symm.trans (by rw [hc]; simp)
    · obtain ⟨s, hs, h⟩ := hP a
      exact ⟨s, hs, by rw [e, ← RingHom.map_dotProduct, ← h]; simp⟩
  have iso {x x' : U → D} {X X' : U → E} (e : ∀ a, f (x a) = X a) (e' : ∀ a, f (x' a) = X' a) (h : S.Iso 𝔶 (f.comp ψ) X X') :
      S.Iso 𝔶 ψ x x' := fun k => by
    obtain ⟨c, c', hc, hc', h⟩ := h k
    obtain ⟨b, b', d, hd, eb, eb'⟩ := surj c c'
    rw [← d1] at hd
    refine ⟨b, b', by rw [← d1, eb]; exact hp.not_dvd_mul hc hd, by rw [← d1, eb']; exact hp.not_dvd_mul hc' hd, fun 𝔤 le g a ha => ?_⟩
    obtain ⟨s, hs, t, ht, h⟩ := h 𝔤 le g a ha
    refine ⟨s, hs, t, ht, down _ _ ?_⟩
    convert h.mul_left (f d) using 1
    simp only [map_mul, map_sub, e, e', eb, eb', RingHom.comp_apply]; ring
  exact (trichotomy_local site' loc law' pos' node).imp (iso (by simp) (by simp)) (.imp (iso (by simp) (by simp)) (iso (by simp) (by simp)))

end ArtinAllFields.EisensteinContinuation₃.Node
