import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Twist.EqualUpToUnit
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Law.Main
namespace ArtinAllFields.EisensteinContinuation₃.TrivialisationTwist
open RingTheory.Sequence
variable {Λ D U A K : Type} [CommRing Λ] [CommRing D] [CommRing A] [CommRing K]

theorem exists_three [IsNoetherianRing A] [IsCM A] {l : List A} (reg : IsWeaklyRegular A l) (len : l.length = 3)
    (α : A →+* K) [Nontrivial K] (ker : ∀ x, α x = 0 ↔ x ∈ Ideal.ofList l) (I : Ideal A)
    (h : ∀ P : Ideal A, P.IsPrime → Ideal.ofList l ≤ P → I ≤ P → 6 ≤ P.height) :
    ∃ a ∈ I, ∃ b ∈ I, ∃ c ∈ I, α a ≠ 0 ∧ (∀ x y, α b * α x = α a * α y → ∃ z, α x = α a * α z) ∧
      ∀ x y z, α y * α a + α z * α b = α c * α x → ∃ y z, α y * α a + α z * α b = α x := by
  classical
  have := IsCM.quotient_regular reg
  have onto := Ideal.Quotient.mk_surjective (I := Ideal.ofList l)
  obtain ⟨l', mem, reg', len'⟩ := IsCM.exists_regular (I.map (Ideal.Quotient.mk (Ideal.ofList l))) (n := 3) (by
    rw [Ideal.height_eq_inf_minimalPrimes]
    refine le_iInf₂ fun Q hQ => ?_
    have := hQ.1.1
    have le : Ideal.ofList l ≤ Q.comap (Ideal.Quotient.mk _) := Ideal.mk_ker.ge.trans (Ideal.ker_le_comap _)
    have h1 := (h _ inferInstance le (Ideal.map_le_iff_le_comap.1 hQ.1.2)).trans
      (Ideal.height_le_height_add_encard_of_subset {r | r ∈ l} (Ideal.span_le.1 le))
    have h2 : {r | r ∈ l}.encard ≤ 3 := by
      rw [← List.coe_toFinset, Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast l.toFinset_card_le.trans len.le
    rw [Ideal.map_comap_of_surjective _ onto] at h1
    exact (ENat.add_le_add_iff_right (k := 3) (by simp)).1 (h1.trans (add_le_add le_rfl h2)))
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 len'
  simp only [List.forall_mem_cons, Ideal.mem_map_iff_of_surjective _ onto] at mem
  obtain ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, ⟨c, hc, rfl⟩, -⟩ := mem
  obtain ⟨r1, r2, r3⟩ := regular_three reg'
  have eq (x y) : α x = α y ↔ Ideal.Quotient.mk (Ideal.ofList l) x = Ideal.Quotient.mk _ y := by
    rw [Ideal.Quotient.eq, ← ker, map_sub, sub_eq_zero]
  refine ⟨a, ha, b, hb, c, hc, fun e => ?_, ?_⟩
  · simpa using (eq 1 0).2 (r1 _ (by rw [(eq a 0).1 (by simpa using e)]; simp))
  simp only [← α.map_mul, ← α.map_add, eq]
  exact ⟨fun x y e => onto.exists.1 (r2 _ (Ideal.Quotient.mk _ y) e),
    fun x y z e => onto.exists₂.1 (r3 (Ideal.Quotient.mk _ x) (Ideal.Quotient.mk _ y) (Ideal.Quotient.mk _ z) e)⟩

theorem koszul [IsNoetherianRing A] [IsCM A] {l : List A} (reg : IsWeaklyRegular A l) (len : l.length = 3)
    (f : A →+* D) (m : D →+* K) [IsDomain K] (ker : ∀ x, m (f x) = 0 ↔ x ∈ Ideal.ofList l)
    (unit : ∀ z, m z ≠ 0 → IsUnit z) (M : D → Prop)
    (comb : ∀ {x y z}, M x → M y → ∀ a b, z = f a * x + f b * y → M z) (π F : D)
    (key : ∀ W, M (π * W) ↔ ∃ a, m (f a) = m W)
    (h : ∀ P : Ideal A, P.IsPrime → Ideal.ofList l ≤ P → P.height < 6 → ∃ s ∉ P, ∃ V, M (f s * F - π * V)) :
    ∃ W, ∀ s V, M (f s * F - π * V) → M (f s * (F - π * W)) := by
  let I : Ideal A :=
    { carrier := {s | ∃ V, M (f s * F - π * V)}
      zero_mem' := ⟨0, by simpa using (key 0).2 ⟨0, by simp⟩⟩
      add_mem' := fun ⟨V, h⟩ ⟨V', h'⟩ => ⟨V + V', comb h h' 1 1 (by simp; ring)⟩
      smul_mem' := fun c _ ⟨V, h⟩ => ⟨f c * V, comb h h c 0 (by simp; ring)⟩ }
  obtain ⟨a, ⟨Va, ha⟩, b, ⟨Vb, hb⟩, c, ⟨Vc, hc⟩, r1, r2, r3⟩ := exists_three reg len (m.comp f) ker I
    fun P hP le le' => not_lt.1 fun lt => let ⟨s, hs, e⟩ := h P hP le lt; hs (le' e)
  simp only [RingHom.comp_apply] at r1 r2 r3
  have pair {s V s' V'} (h : M (f s * F - π * V)) (h' : M (f s' * F - π * V')) :
      ∃ a, m (f a) = m (f s) * m V' - m (f s') * m V := by
    simpa using (key (f s * V' - f s' * V)).1 (comb h h' s' (-s) (by rw [map_neg]; ring))
  obtain ⟨ab, hab⟩ := pair ha hb
  obtain ⟨cb, hcb⟩ := pair hc hb
  obtain ⟨ac, hac⟩ := pair ha hc
  obtain ⟨y, z, e⟩ := r3 ab cb ac (by rw [hab, hcb, hac]; ring)
  obtain ⟨W, hW⟩ : _ ∣ Va + f z := (unit _ r1).dvd
  have ea : m Va = m (f a) * m W - m (f z) := by rw [← map_mul, ← hW]; simp
  have eb : m Vb = m (f b) * m W + m (f y) := mul_left_cancel₀ r1 (by linear_combination m (f b) * ea - e - hab)
  refine ⟨W, fun s V hs => ?_⟩
  obtain ⟨c1, h1⟩ := pair ha hs
  obtain ⟨c2, h2⟩ := pair hb hs
  have := r2 (c1 - s * z) (c2 + s * y)
  simp only [map_sub, map_add, map_mul, h1, h2, ea, eb] at this
  obtain ⟨w, hw⟩ := this (by ring)
  exact comb hs ((key (V - f s * W)).2 ⟨w, mul_left_cancel₀ r1 (by
    rw [map_sub, map_mul]; linear_combination -hw)⟩) 1 1 (by simp; ring)

theorem dvd2 {m x y z : D} (h : m ∣ x) (h' : m ∣ y) (a b : D) (e : z = a * x + b * y) : m ∣ z :=
  e ▸ (h.mul_left a).add (h'.mul_left b)

variable (S : Eis Λ U) (𝔶 : Ideal Λ) (ψ : Λ →+* D)

def Gen (k : ℕ) (z : U → D) (G : D) : Prop :=
  ¬ (S.p : D) ∣ G ∧ ∀ 𝔤 ≤ 𝔶, S.Good 𝔤 → ∀ a, S.dL a ∉ 𝔤 → Rel ψ (.span {(S.p : D) ^ k}) 𝔤 (z a) G

def IsoToPrecision (k : ℕ) (x y : U → D) : Prop := ∃ c c' : D, ¬ (S.p : D) ∣ c ∧ ¬ (S.p : D) ∣ c' ∧
  ∀ 𝔤 ≤ 𝔶, S.Good 𝔤 → ∀ a, S.dL a ∉ 𝔤 → Rel ψ (.span {(S.p : D) ^ k}) 𝔤 (c * x a) (c' * y a)

variable {S 𝔶 ψ} {𝔤 𝔫 : Ideal Λ} {k : ℕ} {x y z z' : U → D} {F G : D}

theorem iso_iff : S.Iso 𝔶 ψ x y ↔ ∀ k, IsoToPrecision S 𝔶 ψ k x y := by
  simp only [Eis.Iso, IsoToPrecision, Rel, Ideal.mem_span_singleton, mul_assoc]

theorem sec_rel (h : S.Sec 𝔶 ψ k z F)
    (rel : ∀ 𝔤 ≤ 𝔶, S.Good 𝔤 → ∀ a, S.dL a ∉ 𝔤 → Rel ψ (.span {(S.p : D) ^ k}) 𝔤 (z a) (z' a)) :
    S.Sec 𝔶 ψ k z' F := fun 𝔤 le g a ha => by
  obtain ⟨s, hs, r, e⟩ := h 𝔤 le g a ha
  obtain ⟨t, ht, t', -, e'⟩ := rel 𝔤 le g a ha
  exact ⟨_, g.prime.mul_notMem hs ht, r * t', dvd2 e (Ideal.mem_span_singleton.1 e') (ψ t) (ψ r) (by simp; ring)⟩

variable (site : S.Site 𝔶 ψ)
include site

theorem J_dvd {r : Λ} (h : r ∈ S.J) : (S.p : D) ∣ ψ r := by
  obtain ⟨a, b, c, rfl⟩ := Submodule.mem_span_triple.1 h
  simp [site.mapL, site.mapL']

theorem rel_not_dvd (le : 𝔤 ≤ 𝔶) (g : S.Good 𝔤) (h : Rel ψ (.span {(S.p : D) ^ 1}) 𝔤 F G) (hG : ¬ (S.p : D) ∣ G) :
    ¬ (S.p : D) ∣ F := fun d => by
  have := g.prime
  obtain ⟨s, -, t, ht, e⟩ := h
  rw [pow_one, Ideal.mem_span_singleton] at e
  exact site.prime.not_dvd_mul (site.not_dvd le g.le ht) hG (dvd2 d e (ψ s) (-1) (by ring))

theorem rel_lift (le : 𝔤 ≤ 𝔶) (g : S.Good 𝔤) (h : Rel ψ (.span {(S.p : D) ^ 1}) 𝔤 F G) (hG : ¬ (S.p : D) ∣ G)
    (sec : ∃ s ∉ 𝔤, ∃ r, (S.p : D) ^ (k + 1) ∣ ψ s * F - ψ r * G) : Rel ψ (.span {(S.p : D) ^ k}) 𝔤 F G := by
  have P := g.prime
  obtain ⟨t, -, t', ht, e⟩ := h
  obtain ⟨s, hs, r, e'⟩ := sec
  rw [pow_one, Ideal.mem_span_singleton] at e
  rw [pow_succ] at e'
  refine ⟨s, hs, r, fun hr => ?_, Ideal.mem_span_singleton.2 (dvd_of_mul_right_dvd e')⟩
  exact site.prime.not_dvd_mul (site.not_dvd le g.le (s := s * t' - r * t) fun m =>
    P.mul_notMem hs ht (mem2 m hr 1 t (by ring))) hG (dvd2 e (dvd_of_mul_left_dvd e') (-ψ s) (ψ t) (by simp; ring))

theorem sec_spread [IsNoetherianRing Λ] [𝔫.IsPrime] (nodal : S.Nodal 𝔶) (le : 𝔫 ≤ 𝔶)
    (loc : ∀ 𝔤 ≤ 𝔶, S.Good 𝔤 → ∃ G, Gen S 𝔤 ψ k z G) (h : S.Sec 𝔫 ψ k z F) :
    ∃ s ∉ 𝔫, S.Sec 𝔶 ψ k z (ψ s * F) := by
  classical
  have (a : U) : ∃ s ∈ 𝔫.primeCompl, ∃ (n : ℕ) (r : Λ), (S.p : D) ^ k ∣ ψ (s * S.dL a ^ n) * F - ψ r * z a := by
    let I : Ideal Λ :=
      { carrier := {s | ∃ r, (S.p : D) ^ k ∣ ψ s * F - ψ r * z a}
        zero_mem' := ⟨0, by simp⟩
        add_mem' := fun ⟨V, h⟩ ⟨V', h'⟩ => ⟨V + V', dvd2 h h' 1 1 (by simp; ring)⟩
        smul_mem' := fun c _ ⟨V, h⟩ => ⟨c * V, dvd2 h h (ψ c) 0 (by simp; ring)⟩ }
    by_contra H
    obtain ⟨𝔤, P, hI, dis⟩ := I.exists_le_prime_disjoint (𝔫.primeCompl ⊔ .powers (S.dL a)) <|
      Set.disjoint_left.2 fun x hx m => by
        obtain ⟨s, hs, _, ⟨n, rfl⟩, rfl⟩ := Submonoid.mem_sup.1 m
        exact H ⟨s, hs, n, hx⟩
    rw [Set.disjoint_left] at dis
    have le' : 𝔤 ≤ 𝔫 := fun x hx => not_not.1 fun e => dis hx (Submonoid.mem_sup_left e)
    have ha : S.dL a ∉ 𝔤 := fun e => dis e (Submonoid.mem_sup_right (Submonoid.mem_powers _))
    have hJ : S.J ≤ 𝔤 := fun x hx => P.mem_of_pow_mem k <|
      hI ⟨0, by simpa using (pow_dvd_pow_of_dvd (J_dvd site hx) k).mul_right F⟩
    obtain ⟨s, hs, e⟩ := h 𝔤 le' ((nodal.mono (le'.trans le) hJ).good_iff.2 ⟨a, ha⟩) a ha
    exact hs (hI e)
  choose s hs n r e using this
  obtain ⟨t, ht⟩ := CompleteLattice.IsCompactElement.exists_finset_of_le_iSup _
    ((Submodule.fg_iff_compact (⨆ a, Ideal.span {S.dL a})).1 (IsNoetherian.noetherian _))
    (fun a => Ideal.span {S.dL a}) le_rfl
  refine ⟨∏ a ∈ t, s a, 𝔫.primeCompl.prod_mem fun a _ => hs a, fun 𝔤 le g b hb => ?_⟩
  have P := g.prime
  obtain ⟨a, mem, ha⟩ : ∃ a ∈ t, S.dL a ∉ 𝔤 := by
    by_contra! H
    simp only [← Ideal.span_singleton_le_iff_mem] at H hb
    exact hb (iSup_le_iff.1 (ht.trans (iSup₂_le H)) b)
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem s mem
  obtain ⟨G, -, hG⟩ := loc 𝔤 le g
  obtain ⟨u, hu, u', -, e'⟩ := (hG 𝔤 le_rfl g a ha).trans (hG 𝔤 le_rfl g b hb).symm
  exact ⟨_, P.mul_notMem hu fun e => ha (P.mem_of_pow_mem (n a) e), c * r a * u',
    dvd2 (e a) (Ideal.mem_span_singleton.1 e') (ψ c * ψ u) (ψ c * ψ (r a)) (by rw [hc]; simp; ring)⟩

theorem sec_shift (one : Gen S 𝔶 ψ 1 z G) : S.Sec 𝔶 ψ (k + 1) z (S.p ^ k * F) ↔ S.Sec 𝔶 ψ 1 z F := by
  have := site.dom
  refine forall₅_congr fun 𝔤 le g a ha => ⟨fun ⟨s, hs, r, w, e⟩ => ?_, fun ⟨s, hs, r, w, e⟩ =>
    ⟨s, hs, S.p ^ k * r, w, by simp only [map_mul, map_pow, map_natCast]; linear_combination (S.p : D) ^ k * e⟩⟩
  obtain ⟨t, ht, h⟩ := (site.pow_dvd_iff k r).1 (site.prime.pow_dvd_of_dvd_mul_right k
    (rel_not_dvd site le g (one.2 𝔤 le g a ha) one.1) ⟨ψ s * F - S.p * w, by linear_combination -e⟩)
  obtain ⟨r', b, c, h⟩ := Submodule.mem_span_triple.1 h
  have h : ψ r' * S.p ^ k = ψ t * ψ r := by simpa [site.mapL, site.mapL'] using congrArg ψ h
  exact ⟨s * t, g.prime.mul_notMem hs fun e => ht (le e), r', ψ t * w,
    mul_left_cancel₀ (pow_ne_zero k site.prime.ne_zero) (by rw [map_mul]; linear_combination ψ t * e - z a * h)⟩

theorem sec_lift (nodal : S.Nodal 𝔶) (unit : ∀ z : D, ¬ (S.p : D) ∣ z → IsUnit z) (one : Gen S 𝔶 ψ 1 z G)
    (loc : ∀ 𝔫 ≤ 𝔶, S.Good 𝔫 ∨ 𝔫 ∈ S.sing.minimalPrimes → ∃ G, Gen S 𝔫 ψ (k + 1) z G)
    (h : S.Sec 𝔶 ψ k z F) : ∃ W, S.Sec 𝔶 ψ (k + 1) z (F - S.p ^ k * G * W) := by
  have := site.dom
  have := site.isPrime
  let A := Localization.AtPrime 𝔶
  have : IsNoetherianRing Λ := let ⟨_, _, _, h⟩ := nodal; h.noeth
  have : IsCM A := let ⟨_, _, _, h⟩ := nodal; have := h.smooth.2.1; ArtinAllFields.RegularLocalRings.isCohenMacaulay_of_isRegularLocalRing₂ A
  have un {s} (hs : s ∉ 𝔶) : IsUnit (ψ s) := unit _ (site.not_dvd le_rfl site.le hs)
  obtain ⟨f, hf⟩ : ∃ f : A →+* D, ∀ r, f (algebraMap Λ A r) = ψ r :=
    ⟨IsLocalization.lift (M := 𝔶.primeCompl) (g := ψ) fun y => un y.2, IsLocalization.lift_eq _⟩
  have spec (r : Λ) (s : 𝔶.primeCompl) : ψ r = f (IsLocalization.mk' A r s) * ψ s := by
    rw [← hf s, ← map_mul, IsLocalization.mk'_spec, hf]
  have surj (a : A) : ∃ s ∉ 𝔶, ∃ r, ψ r = f a * ψ s := by
    obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq 𝔶.primeCompl a
    exact ⟨s, s.2, r, spec r s⟩
  have near (𝔫 : Ideal Λ) [P : 𝔫.IsPrime] (le : 𝔫 ≤ 𝔶) (hJ : S.J ≤ 𝔫) (c : S.Good 𝔫 ∨ 𝔫 ∈ S.sing.minimalPrimes) :
      ∃ s ∉ 𝔫, ∃ V, S.Sec 𝔶 ψ (k + 1) z (f (algebraMap Λ A s) * F - S.p ^ k * G * V) := by
    obtain ⟨E, hE, rel⟩ := loc 𝔫 le c
    obtain ⟨s, hs, r, V, e⟩ := (nodal.mono le hJ).hartogs (site.mono le hJ) (k := k) (f := F) hE
      (sec_rel (z := z) (fun 𝔤 l => h 𝔤 (l.trans le)) fun 𝔤 l g a ha => (rel 𝔤 l g a ha).mono le_rfl
        (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ k.le_succ)))
    obtain ⟨t, ht, sec⟩ := sec_spread site (F := ψ r * E) nodal le (fun 𝔤 l g => loc 𝔤 l (.inl g))
      (sec_rel (z := fun _ => E) (fun 𝔤 _ g _ _ => ⟨1, g.prime.one_notMem, r, by simp⟩)
        fun 𝔤 l g a ha => (rel 𝔤 l g a ha).symm)
    obtain ⟨V, rfl⟩ : G ∣ V := (unit _ one.1).dvd
    refine ⟨_, P.mul_notMem hs ht, ψ t * V, ?_⟩
    convert sec using 1
    rw [hf, map_mul]; linear_combination ψ t * e
  have : (Ideal.span {(S.p : D)}).IsPrime := (Ideal.span_singleton_prime site.prime.ne_zero).2 site.prime
  have hl : Ideal.ofList ([(S.p : Λ), S.L, S.L'].map (algebraMap Λ A)) = S.J.map (algebraMap Λ A) := by
    rw [← Ideal.map_ofList]; congr 1; simp [Eis.J, Ideal.span_insert]
  refine (koszul (A := A) nodal.isRegular.toIsWeaklyRegular rfl f (Ideal.Quotient.mk (.span {(S.p : D)})) (fun a => ?_)
    (fun z hz => unit z (mt (Ideal.Quotient.eq_zero_iff_dvd _ _).2 hz)) (S.Sec 𝔶 ψ (k + 1) z) ?_ (S.p ^ k * G) F
    (fun W => ?_) fun P hP le lt => ?_).imp fun W hW 𝔤 le g a ha => ?_
  · obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq 𝔶.primeCompl a
    have := site.pow_dvd_iff 1 r
    rw [pow_one, pow_one] at this
    rw [hl, IsLocalization.mk'_mem_map_algebraMap_iff, Ideal.Quotient.eq_zero_iff_dvd, ← (un s.2).dvd_mul_right, ← spec]
    exact this
  · rintro x y _ hx hy α β rfl 𝔤 le g a ha
    obtain ⟨s, hs, r, e⟩ := hx 𝔤 le g a ha
    obtain ⟨s', hs', r', e'⟩ := hy 𝔤 le g a ha
    obtain ⟨t, ht, u, eu⟩ := surj α
    obtain ⟨t', ht', u', eu'⟩ := surj β
    exact ⟨_, g.prime.mul_notMem (g.prime.mul_notMem hs hs') fun e => site.isPrime.mul_notMem ht ht' (le e),
      s' * t' * u * r + s * t * u' * r', dvd2 e e' (ψ (s' * t' * u)) (ψ (s * t * u')) (by
        simp only [map_mul, map_add, eu, eu']; ring)⟩
  · simp only [mul_assoc, sec_shift site one, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    refine ⟨fun h => ?_, fun ⟨α, e⟩ => ?_⟩
    · obtain ⟨s, hs, r, e⟩ := nodal.hartogs site one.1 (sec_rel h one.2)
      obtain ⟨α, hα⟩ : ∃ α, ψ r = f α * ψ s := ⟨_, spec r ⟨s, hs⟩⟩
      rw [pow_one, hα] at e
      exact ⟨α, ((un hs).mul (unit _ one.1)).dvd_mul_left.1 (e.trans ⟨-1, by ring⟩)⟩
    · obtain ⟨s, hs, r, er⟩ := surj α
      exact sec_rel (z := fun _ => G) (fun 𝔤 le _ _ _ => ⟨s, fun e => hs (le e), r, by
        rw [pow_one, er]; exact e.trans ⟨-ψ s * G, by ring⟩⟩) fun 𝔤 l g a ha => (one.2 𝔤 l g a ha).symm
  · have hJ : S.J ≤ P.under Λ := Ideal.map_le_iff_le_comap.1 (hl ▸ le)
    have le : P.under Λ ≤ 𝔶 := fun x hx =>
      (IsLocalization.AtPrime.to_map_mem_maximal_iff A 𝔶 x).1 (IsLocalRing.le_maximalIdeal hP.ne_top hx)
    obtain ⟨s, hs, e⟩ := near _ le hJ <| or_iff_not_imp_left.2 fun bad => by
      obtain ⟨𝔫, l, min, ht, -⟩ := (nodal.mono le hJ).exists_node bad
      have := min.1.1
      rcases l.eq_or_lt with e | l
      · exact e ▸ min
      have := Ideal.height_add_one_le_of_lt_of_isPrime l
      rw [ht, IsLocalization.height_under 𝔶.primeCompl] at this
      exact (lt.not_ge this).elim
    exact ⟨_, hs, e⟩
  · have P := g.prime
    obtain ⟨s, hs, V, e⟩ := near 𝔤 le g.le (.inl g)
    obtain ⟨t, ht, r, e⟩ := hW _ V e 𝔤 le g a ha
    exact ⟨_, P.mul_notMem ht hs, r, by rwa [hf, ← mul_assoc, ← map_mul] at e⟩

theorem iso_of_local (nodal : S.Nodal 𝔶) (hy : ∀ 𝔤 ≤ 𝔶, S.Good 𝔤 → ∀ a, S.dL a ∉ 𝔤 → ¬ (S.p : D) ∣ y a)
    (one : IsoToPrecision S 𝔶 ψ 1 x y) (loc : ∀ 𝔫 ≤ 𝔶, S.Good 𝔫 ∨ 𝔫 ∈ S.sing.minimalPrimes → S.Iso 𝔫 ψ x y) :
    S.Iso 𝔶 ψ x y := by
  have := site.dom
  obtain ⟨O, _, _, j, pO, uO, dO, surj⟩ := exists_local site.prime
  have d1 := dO 1
  simp only [pow_one] at d1
  have un {c} (hc : ¬ (S.p : D) ∣ c) : IsUnit (j c) := uO _ (by rwa [d1])
  have site' : S.Site 𝔶 (j.comp ψ) := ⟨site.isPrime, ‹_›, pO, by simp [site.mapL], by simp [site.mapL'], site.le,
    fun x hx => site.generic x ((d1 _).1 hx)⟩
  have (a) (h : ¬ (S.p : D) ∣ y a) : ∃ z, j (x a) = j (y a) * z := (un h).dvd
  choose! z hz using this
  have iff (k) {𝔫} (le : 𝔫 ≤ 𝔶) : IsoToPrecision S 𝔫 ψ k x y ↔ ∃ G, Gen S 𝔫 (j.comp ψ) k z G := by
    have key {c c' G} (hc : ¬ (S.p : D) ∣ c) (e : j c' = j c * G) : Gen S 𝔫 (j.comp ψ) k z G ↔ ¬ (S.p : D) ∣ c' ∧
        ∀ 𝔤 ≤ 𝔫, S.Good 𝔤 → ∀ a, S.dL a ∉ 𝔤 → Rel ψ (.span {(S.p : D) ^ k}) 𝔤 (c * x a) (c' * y a) := by
      refine and_congr (by rw [← d1, e, (un hc).dvd_mul_left]) (forall₅_congr fun 𝔤 l g a ha =>
        exists_congr fun s => and_congr_right' (exists_congr fun t => and_congr_right' ?_))
      have h := hy 𝔤 (l.trans le) g a ha
      rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton, ← ((un hc).mul (un h)).dvd_mul_left, ← dO]
      exact iff_of_eq (congrArg _ (by simp [e, hz a h]; ring))
    refine ⟨fun ⟨c, c', hc, h⟩ => ?_, fun ⟨G, h⟩ => ?_⟩
    · obtain ⟨G, e⟩ : _ ∣ j c' := (un hc).dvd
      exact ⟨G, (key hc e).2 h⟩
    · obtain ⟨c, c', hc, e⟩ := surj G
      exact ⟨c, c', hc, (key hc (by rw [← e, mul_comm])).1 h⟩
  obtain ⟨G, one⟩ := (iff 1 le_rfl).1 one
  refine iso_iff.2 fun k => (iff k le_rfl).2 ?_
  obtain ⟨F, d, h⟩ : ∃ F, (S.p : O) ∣ F - G ∧ S.Sec 𝔶 (j.comp ψ) (k + 1) z F := by
    induction k with
    | zero => exact ⟨G, by simp, fun 𝔤 l g a ha =>
        let ⟨s, hs, t, _, e⟩ := (one.2 𝔤 l g a ha).symm; ⟨s, hs, t, Ideal.mem_span_singleton.1 e⟩⟩
    | succ k ih =>
      obtain ⟨F, d, h⟩ := ih
      obtain ⟨W, h⟩ := sec_lift site' nodal uO one (fun 𝔫 l c => (iff _ l).1 (iso_iff.1 (loc 𝔫 l c) _)) h
      exact ⟨_, dvd2 d dvd_rfl 1 (-S.p ^ k * G * W) (by ring), h⟩
  refine ⟨F, fun e => one.1 (by simpa using e.sub d), fun 𝔤 l g a ha => ?_⟩
  have := g.prime
  have r := one.2 𝔤 l g a ha
  exact (rel_lift site' l g ((Rel.of_sub (by rwa [pow_one, Ideal.mem_span_singleton])).trans r.symm)
    (rel_not_dvd site' l g r one.1) (h 𝔤 l g a ha)).symm

theorem IsoToPrecision.mul (h : IsoToPrecision S 𝔫 ψ k x y) (h' : IsoToPrecision S 𝔫 ψ k z z') : IsoToPrecision S 𝔫 ψ k (x * z) (y * z') := by
  obtain ⟨c, c', hc, hc', h⟩ := h
  obtain ⟨d, d', hd, hd', h'⟩ := h'
  refine ⟨_, _, site.prime.not_dvd_mul hc hd, site.prime.not_dvd_mul hc' hd', fun 𝔤 l g a ha => ?_⟩
  have := g.prime
  refine ((h 𝔤 l g a ha).mul (h' 𝔤 l g a ha)).scale 1 ?_ ?_ <;> rw [Pi.mul_apply] <;> ring

theorem IsoToPrecision.monomial (h : IsoToPrecision S 𝔫 ψ k x 1) (h' : IsoToPrecision S 𝔫 ψ k y 1) (i j : ℕ) :
    IsoToPrecision S 𝔫 ψ k (x * y ^ i) (y ^ j) := by
  induction i with
  | succ i ih => simpa [pow_succ, mul_assoc] using ih.mul site h'
  | zero => induction j with
    | zero => simpa using h
    | succ j ih =>
      obtain ⟨c, c', hc, hc', h'⟩ := h'
      simpa [pow_succ] using ih.mul site (z := 1) (z' := y) ⟨c', c, hc', hc, fun 𝔤 l g a ha => (h' 𝔤 l g a ha).symm⟩

theorem not_dvd_of_modP (h : S.ModP ψ x) (le : 𝔤 ≤ 𝔶) (g : S.Good 𝔤) {a : U} (ha : S.dL a ∉ 𝔤) :
    ¬ (S.p : D) ∣ x a := fun d => by
  have := g.prime
  obtain ⟨b, hb⟩ := h.ne
  exact site.prime.not_dvd_mul hb (site.not_dvd le g.le ha) (dvd2 d (h.prop b a) (ψ (S.dL b)) 1 (by ring))

theorem isoToPrecision_one_of_modP (nodal : S.Nodal 𝔶) (h : S.ModP ψ x) : IsoToPrecision S 𝔶 ψ 1 x 1 := by
  obtain ⟨𝔢, le, g, -⟩ := nodal.exists_good
  obtain ⟨b, hb⟩ := exists_dL_notMem_of_eis_good g
  have := g.prime
  exact ⟨_, _, site.not_dvd le g.le hb, not_dvd_of_modP site h le g hb, fun 𝔤 _ g a ha =>
    ⟨1, g.prime.one_notMem, _, ha, by simpa [Ideal.mem_span_singleton, mul_comm] using h.prop a b⟩⟩

theorem isoToPrecision_of_isLaw (h : S.IsLaw 𝔶 ψ x) (le : 𝔫 ≤ 𝔶) (g : S.Good 𝔫) : IsoToPrecision S 𝔫 ψ k x 1 := by
  obtain ⟨b, hb⟩ := exists_dL_notMem_of_eis_good g
  have nd := not_dvd_of_modP site h.toModP le g hb
  refine ⟨1, _, site.prime.not_dvd_one, nd, fun 𝔤 l g a ha => ?_⟩
  have hb : S.dL b ∉ 𝔤 := fun e => hb (l e)
  simpa using rel_lift site (l.trans le) g ⟨_, hb, _, ha, by
    simpa [Ideal.mem_span_singleton, mul_comm] using h.prop a b⟩ nd (h.sec (k + 1) a 𝔤 (l.trans le) g b hb)

end ArtinAllFields.EisensteinContinuation₃.TrivialisationTwist
