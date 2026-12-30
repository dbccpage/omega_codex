import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.Poles
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.LocalCohomology.Gaga
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.CauchyFantappieSymbol
noncomputable section
open Matrix Filter Topology
open scoped ComplexOrder BigOperators
namespace ArtinSoluble.C.Zeta.EisensteinKronecker.Val
open Z.K
variable {J : Type} [Fintype J] [DecidableEq J] {d : ℕ} {G G' : (J → ℂ) → ℂ} {x z : J → ℂ}
  {I K : Type} (U : I → Set (J → ℂ)) {c c' : List I → (J → ℂ) → ℂ}

variable (x) in
def hol (s : List I) : Subalgebra ℂ ((J → ℂ) → ℂ) where
  carrier := {f | ∀ᶠ z in 𝓝[meet U s] x, AnalyticAt ℂ f z}
  add_mem' a b := by simp only [Set.mem_setOf_eq] at *; exact (a.and b).mono fun _ h => h.1.add h.2
  mul_mem' a b := by simp only [Set.mem_setOf_eq] at *; exact (a.and b).mono fun _ h => h.1.mul h.2
  algebraMap_mem' _ := Set.mem_setOf.2 (.of_forall fun _ => analyticAt_const)

variable {U} in
theorem mem_hol {s} (h : ∀ z, AnalyticAt ℂ G z) : G ∈ hol x U s := (Eventually.of_forall h : ∀ᶠ z in 𝓝[meet U s] x, AnalyticAt ℂ G z)

theorem analyticAt_sub_coord (j : J) (z) : AnalyticAt ℂ (fun z : J → ℂ => (z - x) j) z :=
  ((ContinuousLinearMap.proj j : (J → ℂ) →L[ℂ] ℂ).analyticAt z).sub analyticAt_const

variable (d x) in
def triv : Submodule ℂ (List I → (J → ℂ) → ℂ) where
  carrier := {c | ∃ e : List I → (J → ℂ) → ℂ, (∀ s, e s ∈ hol x U s) ∧ ∀ s, s.length = d → ∀ᶠ z in 𝓝[meet U s] x, c s z = cob e s z}
  zero_mem' := ⟨fun _ => 0, fun _ => zero_mem _, by simp⟩
  add_mem' := fun ⟨e, h, k⟩ ⟨e', h', k'⟩ => ⟨_, fun s => add_mem (h s) (h' s), fun s l => by
    filter_upwards [k s l, k' s l] with z a b; simp [cob_add, a, b]⟩
  smul_mem' r _ := fun ⟨e, h, k⟩ => ⟨_, fun s => Subalgebra.smul_mem _ (h s) r, fun s l => by
    filter_upwards [k s l] with z a; simp [cob_smul, a]⟩

variable (x) in
structure Part (a : Fin d → (J → ℂ) → ℂ) (t : I → Fin d → (J → ℂ) → ℂ) : Prop where
  mem : ∀ i j, t i j ∈ hol x U [i]
  sum : ∀ i, ∀ᶠ z in 𝓝[meet U [i]] x, ∑ j, t i j z * a j z = 1

variable (o : Fin d ≃ J)

def Simple (x : J → ℂ) (c : List I → (J → ℂ) → ℂ) (r : ℂ) : Prop :=
  ∃ t, Part x U (fun j z => (z - x) (o j)) t ∧ c - r • cf t ∈ triv d x U

variable {U o}

theorem hol_mono {s t} (h : s ⊆ t) : hol x U s ≤ hol x U t := fun _ k => nhdsWithin_mono x (meet_anti h) k

theorem Part.all {a t} (h : Part (d := d) x U a t) (s) : ∀ᶠ z in 𝓝[meet U s] x, ∀ i ∈ s, ∑ j, t i j z * a j z = 1 :=
  s.finite_toSet.eventually_all.2 fun i hi => nhdsWithin_mono x (meet_anti (by simpa using hi)) (h.2 i)

theorem Part.change {a t t'} (h : Part (d := d) x U a t) (h' : Part x U a t') : cf t' - cf t ∈ triv d x U := by
  refine ⟨prism .inl .inr (cf (Sum.elim t t')), fun s => prism_mem fun u k _ => cauchyFantappie_mem fun i hi j => ?_, fun s l => ?_⟩
  · obtain ⟨i, m, rfl | rfl⟩ := k i hi
    exacts [hol_mono (by simpa) (h.1 i j), hol_mono (by simpa) (h'.1 i j)]
  filter_upwards [h.all s, h'.all s] with z a b
  simp only [Pi.sub_apply, cauchyFantappie_apply, ← coboundary_prism_cauchyFantappie l a b, cob_apply]
  refine cob_congr fun u _ _ => Eq.trans ?_ (map_prism (Pi.evalAddMonoidHom (fun _ => ℂ) z) _ _ _ u).symm
  congr 1; ext w; rw [Pi.evalAddMonoidHom_apply, cauchyFantappie_apply]; congr 1; ext (i | i) <;> rfl

theorem triv_congr (h : c ∈ triv d x U) (e : ∀ s, s.length = d → c' s = c s) : c' ∈ triv d x U :=
  h.imp fun _ h => ⟨h.1, fun s l => e s l ▸ h.2 s l⟩

theorem Simple.shift {a r} (h : Simple U o (x + a) c r) (per : ∀ i, ∀ z ∈ U i, z + a ∈ U i) :
    Simple U o x (fun s z => c s (z + a)) r := by
  obtain ⟨t, ht, e, he, q⟩ := h
  have T (s) : Tendsto (· + a) (𝓝[meet U s] x) (𝓝[meet U s] (x + a)) :=
    ContinuousWithinAt.tendsto_nhdsWithin (by fun_prop) fun z h i m => per i z (h i m)
  have M {s f} (h : f ∈ hol (x + a) U s) : (fun z => f (z + a)) ∈ hol x U s :=
    ((T s).eventually h).mono fun z h => h.comp (f := (· + a)) (by fun_prop)
  exact ⟨fun i j z => t i j (z + a), ⟨fun i j => M (ht.1 i j), fun i => by simpa only [add_sub_add_right_eq_sub] using (T _).eventually (ht.2 i)⟩,
    fun s z => e s (z + a), fun s => M (he s), fun s l => by
      simpa only [Pi.sub_apply, Pi.smul_apply, cauchyFantappie_apply, cob_apply] using (T s).eventually (q s l)⟩

def dom (f : I → ChartCandidate J) (i : I) : Set (J → ℂ) := {z | (f i).2 z ≠ 0}

theorem den_ne {f : I → ChartCandidate J} {s} (h : z ∈ meet (dom f) s) : den (s.map f) z ≠ 0 := by
  induction s with
  | nil => exact one_ne_zero
  | cons i s ih => rw [meet_cons] at h; exact mul_ne_zero h.1 (ih h.2)

theorem of_near {s} (h : G ∈ hol x U s) (h' : G' ∈ hol x U s) (e : EqNear x G G') : ∀ᶠ z in 𝓝[meet U s] x, G z = G' z := by
  obtain ⟨W, hW, T, hT, e⟩ := eventually_inf.1 (CechFormalProperties.coe_mem_near.1 (CechFormalProperties.eqNear_iff.1 e))
  filter_upwards [h, h', nhdsWithin_le_nhds (eventually_mem_nhds_iff.2 hW)] with z a b w
  exact CechLocalCohomology.eq_of_ae a.continuousAt b.continuousAt (eventually_inf.2 ⟨W, w, T, hT, fun z h => sub_eq_zero.1 (e z h)⟩)

theorem simple_of {S C r} (h : PoleAt o S C x r) (r0 : r ≠ 0) (f : I → ChartCandidate J) (hf : ∀ i, f i ∈ S) (ok : ∀ i, CechFormalProperties.Ok (f i).2)
    (an : ∀ s, ∀ z ∈ meet (dom f) s, AnalyticAt ℂ (c s) z) (eq : ∀ s, C (s.map f) = c s) : Simple (dom f) o x c r := by
  obtain ⟨T, E, hT, hE, one, q⟩ := h
  let co := Germ.coeRingHom (R := ℂ) (residual (J → ℂ))
  have M (s : List I) {F} : IsMeromorphicWithPolesAlong x (s.map f) F → ∃ G ∈ hol x (dom f) s, F = co G := fun ⟨m, G, h, e⟩ => ⟨_, by
    filter_upwards [nhdsWithin_le_nhds h.eventually_analyticAt, self_mem_nhdsWithin] with z (a : AnalyticAt ℂ G z) b
    exact a.div (((CechFormalProperties.ok_den_of_forall (List.forall_mem_map.2 fun i _ => ok i)).an z).pow m) (pow_ne_zero m (den_ne b)), e⟩
  choose t ht et using fun i j => M [i] (hT _ j)
  choose e he ee using fun s => M s (hE _)
  refine ⟨t, ⟨ht, fun i => ?_⟩, e, he, fun s l => ?_⟩
  · have := of_near (G := ∑ j, t i j * fun z => (z - x) (o j)) (Subalgebra.sum_mem _ fun j _ => mul_mem (ht i j)
      (mem_hol (analyticAt_sub_coord _))) (one_mem _) (by
        change EqNear x (co _) 1
        simp only [map_sum, map_mul, ← et]; exact one r0 _ (hf i))
    simpa using this
  have := of_near (G := c s) (G' := r • cf t s + cob e s) (eventually_nhdsWithin_of_forall (a := x) (an s))
    (add_mem (Subalgebra.smul_mem _ (cauchyFantappie_mem fun i m j => hol_mono (by simpa) (ht i j)) r) (cob_mem fun u k _ => hol_mono k (he u))) (by
      change EqNear x _ (r • co _ + co _)
      obtain ⟨v, rfl⟩ := exists_ofFn l
      rw [map_cauchyFantappie, map_cob, ← eq]; simp only [← et, ← ee]
      rw [← cob_map, List.map_ofFn, cauchyFantappie_ofFn_eq_det]; exact q _ fun _ => hf _)
  filter_upwards [this] with z h; simp [h]

variable (L : Submodule ℤ (J → ℂ))

def IsMean (f : (J → ℂ) → ℂ) (μ : ℂ) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (_ : Nonempty Q) (a : Q → J → ℂ), (∀ q, a q ∈ L) ∧ ∀ b ∈ L, 𝔼 q, f (b + a q) = μ

def av (χ G : (J → ℂ) → ℂ) (z : J → ℂ) : ℂ := Classical.epsilon (IsMean L fun a => G (z + a) / χ a)

def Per (G : (J → ℂ) → ℂ) : Prop := ∃ m : ℕ, m ≠ 0 ∧ ∀ z, ∀ a ∈ L, G (z + m • a) = G z

structure IsChar (χ : (J → ℂ) → ℂ) : Prop where
  lat : IsLat L
  ne : ∀ a ∈ L, χ a ≠ 0
  add : ∀ a ∈ L, ∀ z, χ (z + a) = χ a * χ z
  per : Per L χ

variable {L} {χ φ : (J → ℂ) → ℂ}

theorem IsMean.eq {μ} (h : IsMean L G μ) : Classical.epsilon (IsMean L G) = μ := by
  obtain ⟨Q', _, _, a', m', e'⟩ := Classical.epsilon_spec ⟨μ, h⟩
  obtain ⟨Q, _, _, a, m, e⟩ := h
  have := Finset.expect_comm .univ .univ fun q q' => G (a q + a' q')
  simp only [e' _ (m _)] at this
  simpa only [add_comm (a _), e _ (m' _), Fintype.expect_const] using this

theorem IsChar.spec (h : IsChar L χ) {S : Set ((J → ℂ) → ℂ)} (fin : S.Finite) (per : ∀ G ∈ S, Per L G) :
    ∃ (Q : Type) (_ : Fintype Q) (_ : Nonempty Q) (a : Q → J → ℂ), (∀ q, a q ∈ L) ∧
      (∀ G ∈ S, av L χ G = fun z => 𝔼 q, G (z + a q) / χ (a q)) ∧
      ∀ G ∈ S, ∀ z, ∀ b ∈ L, 𝔼 q, G (z + (b + a q)) / χ (b + a q) = av L χ G z := by
  obtain ⟨m, m0, per⟩ : ∃ m : ℕ, m ≠ 0 ∧ ∀ G ∈ insert χ S, ∀ z, ∀ a ∈ L, G (z + m • a) = G z := by
    choose! m m0 e using Set.forall_mem_insert.2 ⟨h.per, per⟩
    refine ⟨∏ G ∈ (fin.insert χ).toFinset, m G, Finset.prod_ne_zero_iff.2 (by simpa using m0), fun G hG z a ha => ?_⟩
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem m ((fin.insert χ).mem_toFinset.2 hG)
    rw [hc, mul_smul, e G hG _ _ (nsmul_mem ha _)]
  have : AddGroup.FG L := Module.Finite.iff_addGroup_fg.1 (Module.Finite.iff_fg.2 h.lat.fg)
  have := AddSubgroup.finiteIndex_range_nsmulAddMonoidHom_of_fg L m0
  let Q := L ⧸ (nsmulAddMonoidHom (α := L) m).range
  have i := Fintype.ofFinite Q
  have k (G) (hG : G ∈ S) (z b) (hb : b ∈ L) :
      𝔼 q : Q, G (z + (b + q.out.1)) / χ (b + q.out.1) = 𝔼 q : Q, G (z + q.out.1) / χ q.out.1 := by
    refine Fintype.expect_equiv (.addLeft ((⟨b, hb⟩ : L) : Q)) _ _ fun q => ?_
    obtain ⟨⟨_, c, rfl⟩, e⟩ := QuotientAddGroup.mk_out_eq_mul (nsmulAddMonoidHom (α := L) m).range (⟨b, hb⟩ + q.out)
    rw [QuotientAddGroup.mk_add, QuotientAddGroup.out_eq'] at e
    simp only [Equiv.coe_addLeft, e]
    rw [← per G (.inr hG) _ c c.2, ← per χ (.inl rfl) _ c c.2, add_assoc z]; rfl
  have e (G hG z) : av L χ G z = _ := IsMean.eq ⟨Q, i, inferInstance, fun q => q.out.1, fun q => q.out.2, k G hG z⟩
  exact ⟨Q, i, inferInstance, fun q => q.out.1, fun q => q.out.2, fun G hG => funext (e G hG), fun G hG z b hb => by rw [e G hG, k G hG z b hb]⟩

theorem IsChar.latticeMean_add_period (h : IsChar L χ) (per : Per L G) {b} (hb : b ∈ L) (z) : av L χ G (z + b) = χ b * av L χ G z := by
  obtain ⟨Q, _, _, a, m, e, k⟩ := h.spec (Set.finite_singleton G) (by simpa)
  rw [← k G rfl z b hb, e G rfl, Finset.mul_expect]
  exact Finset.expect_congr rfl fun q _ => by rw [h.add _ (m q), add_assoc]; field_simp [h.ne b hb]

theorem IsChar.latticeMean_eq_self (h : IsChar L χ) (per : Per L G) (k : ∀ a ∈ L, ∀ z, G (z + a) = χ a * G z) : av L χ G = G := by
  obtain ⟨Q, _, _, a, m, e, -⟩ := h.spec (Set.finite_singleton G) (by simpa)
  simp [e G rfl, k _ (m _), h.ne _ (m _)]

variable {Γ : Type} [Group Γ] [MulAction Γ I] {ρ : Γ →* GL J ℂ}

structure IsSimple (o : Fin d ≃ J) (ρ : Γ →* GL J ℂ) (U : I → Set (J → ℂ)) (φ : (J → ℂ) → ℂ) (c : List I → (J → ℂ) → ℂ) : Prop where
  an : ∀ s, ∀ z ∈ meet U s, AnalyticAt ℂ (c s) z
  smul : ∀ (γ : Γ) s, ∀ z ∈ meet U s, (ρ γ).val.det * c (s.map (γ • ·)) ((ρ γ).val *ᵥ z) = c s z
  cyc : ∀ s, ∀ z ∈ meet U s, cob c s z = 0
  pole : ∀ x, φ x ≠ 0 → ∀ (K : Type) [Finite K] (f : K → I), Simple (U ∘ f) o x (fun s => c (s.map f)) (φ x)

theorem IsSimple.av (h : IsSimple o ρ U φ c) (hχ : IsChar L χ) (st : ∀ γ, ∀ a ∈ L, (ρ γ).val *ᵥ a ∈ L ∧ χ ((ρ γ).val *ᵥ a) = χ a)
    (aff : ∀ i, IsAff L (U i)) (hφ : ∀ a ∈ L, ∀ z, φ (z + a) = χ a * φ z) (per : ∀ s, Per L (c s)) :
    IsSimple o ρ U φ fun s => av L χ (c s) := by
  have mem {s z a} (hz : z ∈ meet U s) (ha : a ∈ L) : z + a ∈ meet U s := fun i m => ((aff i).add_mem_iff ha).2 (hz i m)
  have fam (K : Type) [Finite K] (f : K → I) (r : ℕ) : ∃ (Q : Type) (_ : Fintype Q) (a : Q → J → ℂ) (w : Q → ℂ), (∀ q, a q ∈ L) ∧
      ∑ q, w q * χ (a q) = 1 ∧ ∀ s : List K, s.length ≤ r → Val.av L χ (c (s.map f)) = fun z => ∑ q, w q * c (s.map f) (z + a q) := by
    obtain ⟨Q, i, _, a, m, e, -⟩ := hχ.spec ((List.finite_length_le K r).image fun s => c (s.map f)) (Set.forall_mem_image.2 fun _ _ => per _)
    refine ⟨Q, i, a, fun q => (Fintype.card Q : ℂ)⁻¹ / χ (a q), m, by simp [hχ.ne _ (m _)], fun s l => ?_⟩
    simp only [e _ ⟨s, l, rfl⟩, Fintype.expect_eq_sum_div_card, Finset.sum_div]; congr! 2; ring
  have fin (s : List I) : ∃ (r : ℕ) (f : Fin r → I) (t : List _), t.map f = s := ⟨_, s.get, .finRange _, by simp⟩
  refine ⟨fun s z hz => ?_, fun γ s z hz => ?_, fun s z hz => ?_, fun x hx K _ f => ?_⟩
  · obtain ⟨r, f, t, rfl⟩ := fin s; obtain ⟨Q, _, a, w, m, -, e⟩ := fam _ f t.length
    rw [e t le_rfl]
    exact Finset.analyticAt_fun_sum _ fun q _ => analyticAt_const.mul ((h.an _ _ (mem hz (m q))).comp (f := (· + a q)) (by fun_prop))
  · obtain ⟨Q, i, j, a, m, -, e⟩ := hχ.spec (Set.finite_singleton (c (s.map (γ • ·)))) (by simpa using per _)
    refine (IsMean.eq ⟨Q, i, j, _, fun q => (st γ⁻¹ _ (m q)).1, fun b hb => ?_⟩).symm
    rw [← e _ rfl _ _ (st γ b hb).1, Finset.mul_expect]
    refine Finset.expect_congr rfl fun q _ => ?_
    have k := add_mem hb (st γ⁻¹ _ (m q)).1
    beta_reduce; rw [← h.smul γ s _ (mem hz k), ← (st γ _ k).2]
    simp only [mulVec_add, mulVec_mulVec, map_inv, Units.mul_inv, one_mulVec, mul_div_assoc]
  · obtain ⟨r, f, t, rfl⟩ := fin s; obtain ⟨Q, _, a, w, m, -, e⟩ := fam _ f t.length
    rw [cob_map, cob_congr fun u _ l => e u (by omega), cob_apply, cob_sum]
    exact Finset.sum_eq_zero fun q _ => by rw [cob_mul, ← cob_apply fun t => c (t.map f), ← cob_map, h.cyc _ _ (mem hz (m q)), mul_zero]
  · obtain ⟨Q, _, a, w, m, one, e⟩ := fam K f d
    obtain ⟨t, ht, -⟩ := h.pole x hx K f
    have k (q) : (fun s z => c (s.map f) (z + a q)) - φ (x + a q) • cf t ∈ triv d x (U ∘ f) := by
      obtain ⟨t', ht', k⟩ := (h.pole (x + a q) (by simp [hφ _ (m q), hx, hχ.ne _ (m q)]) K f).shift fun i z => ((aff _).add_mem_iff (m q)).2
      simpa only [smul_sub, sub_add_sub_cancel] using add_mem k (Submodule.smul_mem _ (φ (x + a q)) (ht.change ht'))
    refine ⟨t, ht, triv_congr (Submodule.sum_smul_mem _ (t := .univ) w fun q _ => k q) fun s l => funext fun z => ?_⟩
    simp [e s l.le, hφ _ (m _), mul_sub, ← mul_assoc, ← Finset.sum_mul, one]

end ArtinSoluble.C.Zeta.EisensteinKronecker.Val
