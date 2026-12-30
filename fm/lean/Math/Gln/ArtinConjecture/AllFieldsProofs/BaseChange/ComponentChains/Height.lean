import Gln.ArtinConjecture.SolubleLayers.Algebra.Measures.TorusHeight
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.Dimension
import Gln.ArtinConjecture.AllFields.BaseChange.IntersectionLength.RegularIwasawaAlgebra
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GoodComponentLevelChain
open ArtinSoluble Iwasawa IsLocalRing

theorem height_add_one_le_height_comap {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (hf : Function.Surjective f)
    {R0 : Ideal R} [R0.IsPrime] (h0 : R0 < RingHom.ker f) (J : Ideal S) [J.IsPrime] : J.height + 1 ≤ (J.comap f).height := by
  rw [PrimeSpectrum.height_eq_orderHeight ⟨J, ‹_›⟩, PrimeSpectrum.height_eq_orderHeight ⟨J.comap f, inferInstance⟩]
  have mono : StrictMono (PrimeSpectrum.comap f) := fun P Q h => lt_of_le_of_ne (Ideal.comap_mono h.le) fun e =>
    h.ne (PrimeSpectrum.comap_injective_of_surjective f hf e)
  have : Nonempty {l : LTSeries (PrimeSpectrum S) // l.last = ⟨J, ‹_›⟩} := ⟨⟨RelSeries.singleton _ _, rfl⟩⟩
  rw [Order.height_eq_iSup_last_eq, iSup_subtype', ENat.iSup_add]
  refine iSup_le fun ⟨l, hl⟩ => ?_
  have hh : PrimeSpectrum.comap f l.head ≠ ⟨R0, ‹_›⟩ ∧ (⟨R0, ‹_›⟩ : PrimeSpectrum R) < (l.map (PrimeSpectrum.comap f) mono).head := by
    have : R0 < (PrimeSpectrum.comap f l.head).asIdeal := lt_of_lt_of_le h0 (Ideal.comap_mono bot_le)
    exact ⟨fun e => this.ne (congrArg PrimeSpectrum.asIdeal e).symm, this⟩
  have := Order.length_le_height_last (p := (l.map (PrimeSpectrum.comap f) mono).cons ⟨R0, ‹_›⟩ hh.2)
  rw [RelSeries.last_cons, LTSeries.last_map, hl] at this
  exact (le_of_eq (by simp)).trans this

theorem padic_hom_eq {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p] (f g : ℤ_[p] →+* k) : f = g :=
  RingHom.ext fun x => by
    obtain ⟨y, hy⟩ : (p : ℤ_[p]) ∣ x - ((PadicInt.toZMod x).val : ℕ) := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_natCast,
        ZMod.natCast_zmod_val, sub_self]
    rw [← sub_add_cancel x ((PadicInt.toZMod x).val : ℕ), hy]
    simp

theorem mem_of_pow_sub_one_mem {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {P : Ideal R} [P.IsPrime] (hp : (p : R) ∈ P) {x : R} {n : ℕ}
    (h : x ^ p ^ n - 1 ∈ P) : x - 1 ∈ P := by
  have : CharP (R ⧸ P) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by rwa [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem])
  rw [← Ideal.Quotient.eq_zero_iff_mem] at h ⊢
  rw [map_sub, map_pow, map_one, ← one_pow (p ^ n), ← sub_pow_char_pow] at h
  rw [map_sub, map_one]
  exact eq_zero_of_pow_eq_zero h

theorem of_sub_one_mem_of_pow_eq_one {p : ℕ} [Fact p.Prime] {A G : Type} [CommRing A] [CommGroup G] [TopologicalSpace G]
    {P : Ideal (Iwasawa A G)} [P.IsPrime] (hp : (p : Iwasawa A G) ∈ P) {g : G} {n : ℕ} (h : g ^ p ^ n = 1) : of A g - 1 ∈ P :=
  mem_of_pow_sub_one_mem (n := n) hp (by rw [← map_pow, h, map_one, sub_self]; exact zero_mem P)

def red {p : ℕ} [Fact p.Prime] {G T : Type} [CommGroup G] [TopologicalSpace G] [CommGroup T] [TopologicalSpace T] (q : G →ₜ* T) :
    Iwasawa ℤ_[p] G →+* Iwasawa (ZMod p) T := (mapCoeff T PadicInt.toZMod).comp (push ℤ_[p] q).toRingHom

section
variable {p : ℕ} [Fact p.Prime] {G T : Type} [CommGroup G] [TopologicalSpace G] [CommGroup T] [TopologicalSpace T]
  [IsFiniteZpModule p G] [IsFiniteZpModule p T] {q : G →ₜ* T} {s : T →ₜ* G}

theorem red_surjective (hs : ∀ x, q (s x) = x) : Function.Surjective (red (p := p) q) :=
  (mapCoeff_surjective (p := p) (ZMod.ringHom_surjective PadicInt.toZMod)).comp (push_surjective fun x => ⟨_, hs x⟩)

theorem ker_red_le (hs : ∀ x, q (s x) = x) (hq : ∀ g, IsOfFinOrder g ↔ q g = 1) {P : Ideal (Iwasawa ℤ_[p] G)} [P.IsPrime]
    (hp : (p : Iwasawa ℤ_[p] G) ∈ P) : RingHom.ker (red q) ≤ P := by
  intro x hx
  have h1 : x - push ℤ_[p] s (push ℤ_[p] q x) ∈ P := by
    have : RingHom.ker (push ℤ_[p] q) ≤ P := by
      rw [ker_push, augIdeal_le]
      intro g hg
      obtain ⟨n, hn⟩ := IsFiniteZpModule.exists_pow_eq_one (p := p) ((hq g).2 hg)
      exact of_sub_one_mem_of_pow_eq_one hp hn
    refine this ?_
    rw [RingHom.mem_ker, map_sub, push_push, show q.comp s = ContinuousMonoidHom.id T from DFunLike.ext _ _ hs, push_id, sub_self]
  have h2 : push ℤ_[p] q x ∈ (RingHom.ker (PadicInt.toZMod (p := p))).map (algebraMap ℤ_[p] (Iwasawa ℤ_[p] T)) := by
    rw [← ker_mapCoeff _ (IsNoetherian.noetherian _)]
    exact hx
  have h3 : push ℤ_[p] s (push ℤ_[p] q x) ∈ P := by
    have := Ideal.mem_map_of_mem (push ℤ_[p] s).toRingHom h2
    rw [Ideal.map_map, show (push ℤ_[p] s).toRingHom.comp (algebraMap ℤ_[p] _) = algebraMap ℤ_[p] _ from (push ℤ_[p] s).comp_algebraMap, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.map_span,
      Set.image_singleton, map_natCast] at this
    exact (Ideal.span_singleton_le_iff_mem _).2 hp this
  simpa using add_mem h1 h3

omit [IsFiniteZpModule p G] [IsFiniteZpModule p T] in
theorem natCast_mem_ker_red : (p : Iwasawa ℤ_[p] G) ∈ RingHom.ker (red q) := by
  rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]

theorem height_red_add_one_le [IsMulTorsionFree T] (hs : ∀ x, q (s x) = x) (J : Ideal (Iwasawa (ZMod p) T)) [J.IsPrime] :
    J.height + 1 ≤ (J.comap (red q)).height := by
  have : (RingHom.ker (push ℤ_[p] q).toRingHom).IsPrime := RingHom.ker_isPrime _
  refine height_add_one_le_height_comap (red q) (red_surjective hs) (lt_of_le_not_ge (fun x hx => ?_) fun h => ?_ : RingHom.ker (push ℤ_[p] q).toRingHom < _) J
  · have hx : push ℤ_[p] q x = 0 := hx
    simp [red, RingHom.mem_ker, hx]
  · have : push ℤ_[p] q (p : Iwasawa ℤ_[p] G) = 0 := h natCast_mem_ker_red
    rw [map_natCast, Nat.cast_eq_zero] at this
    exact (NeZero.ne p) this

theorem height_le_red_add_one (hs : ∀ x, q (s x) = x) (hq : ∀ g, IsOfFinOrder g ↔ q g = 1) (J : Ideal (Iwasawa (ZMod p) T)) [J.IsPrime] :
    (J.comap (red q)).height ≤ J.height + 1 := by
  set I : Ideal (Iwasawa ℤ_[p] G) := Ideal.span {(p : Iwasawa ℤ_[p] G)} with hI
  have hIJ : I ≤ J.comap (red q) := (Ideal.span_singleton_le_iff_mem _).2 (Ideal.comap_mono bot_le natCast_mem_ker_red)
  refine (Ideal.height_le_height_add_spanFinrank_of_le hIJ).trans (add_le_add ?_ ?_)
  · obtain ⟨g, hg⟩ : ∃ g : Iwasawa ℤ_[p] G ⧸ I →+* Iwasawa (ZMod p) T, ∀ x, g (Ideal.Quotient.mk I x) = red q x :=
      ⟨Ideal.Quotient.lift I (red q) ((Ideal.span_singleton_le_iff_mem _).2 natCast_mem_ker_red), fun _ => rfl⟩
    have surj : Function.Surjective g := fun y => (red_surjective hs y).imp' (Ideal.Quotient.mk I) fun x hx => (hg x).trans hx
    have bij : Function.Bijective (PrimeSpectrum.comap g) := by
      refine ⟨PrimeSpectrum.comap_injective_of_surjective g surj, fun P => ?_⟩
      have le : RingHom.ker g ≤ P.asIdeal := fun y hy => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
        have : (P.asIdeal.comap (Ideal.Quotient.mk I)).IsPrime := inferInstance
        exact ker_red_le hs hq (P := P.asIdeal.comap (Ideal.Quotient.mk I))
          (by simp [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), I]) ((hg x).symm.trans hy)
      exact ⟨⟨P.asIdeal.map g, Ideal.map_isPrime_of_surjective surj le⟩,
        PrimeSpectrum.ext ((Ideal.comap_map_of_surjective g surj _).trans (sup_eq_left.2 le))⟩
    let e : PrimeSpectrum (Iwasawa (ZMod p) T) ≃o PrimeSpectrum (Iwasawa ℤ_[p] G ⧸ I) :=
      { Equiv.ofBijective _ bij with
        map_rel_iff' := fun {P Q} => ⟨fun h x hx => by
            obtain ⟨y, rfl⟩ := surj x
            exact h (show y ∈ P.asIdeal.comap g from hx),
          fun h => Ideal.comap_mono h⟩ }
    have : (J.comap (red q)).map (Ideal.Quotient.mk I) = J.comap g := by
      have : J.comap (red q) = (J.comap g).comap (Ideal.Quotient.mk I) := by ext x; simp [hg]
      rw [this, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
    rw [this]
    exact le_of_eq ((PrimeSpectrum.height_eq_orderHeight (e ⟨J, ‹_›⟩)).trans
      ((Order.height_orderIso e _).trans (PrimeSpectrum.height_eq_orderHeight _).symm))
  · exact_mod_cast (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_singleton _)).trans (Set.ncard_singleton _).le

end

section
variable {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]

theorem lt_height_of_det {P : Ideal (Iwasawa ℤ_[p] G)} [P.IsPrime] (hp : (p : Iwasawa ℤ_[p] G) ∈ P) {r : ℕ} {g : Fin r → G}
    {f : Fin r → G →* Multiplicative ℤ_[p]} (hd : (Matrix.of fun i j => (f i (g j)).toAdd).det ≠ 0)
    (hg : ∀ i, of ℤ_[p] (g i) - 1 ∈ P) : (r : ℕ∞) < P.height := by
  obtain ⟨m, q, s, hs, hq⟩ := IsFiniteZpModule.exists_torus (p := p) G
  have hfs : ∀ i x, f i x = f i (s (q x)) := fun i x => by
    have : IsOfFinOrder (x / s (q x)) := (hq _).2 (by simp [hs])
    have := ((f i).isOfFinOrder this).eq_one'
    rwa [map_div, div_eq_one] at this
  have lin : ∀ i, ∃ L : (Fin m → ℤ_[p]) →ₗ[ℤ_[p]] ℤ_[p], ∀ v, L v = (f i (s (.ofAdd v))).toAdd := fun i => by
    have hc : Continuous fun v : Fin m → ℤ_[p] => (f i (s (.ofAdd v))).toAdd :=
      continuous_toAdd.comp ((IsFiniteZpModule.continuous (f i)).comp ((map_continuous s).comp continuous_ofAdd))
    refine ⟨⟨⟨_, fun u v => by simp⟩, fun a v => ?_⟩, fun _ => rfl⟩
    refine PadicInt.denseRange_natCast.induction_on (p := fun a : ℤ_[p] => (f i (s (.ofAdd (a • v)))).toAdd = a • (f i (s (.ofAdd v))).toAdd) a
      (isClosed_eq (hc.comp (continuous_id.smul continuous_const)) (continuous_id.smul continuous_const)) fun n => ?_
    simp only [Nat.cast_smul_eq_nsmul, ofAdd_nsmul, map_pow, toAdd_pow]
  choose L hL using lin
  let v : Fin r → Fin m → ℤ_[p] := fun j => (q (g j)).toAdd
  have hv : LinearIndependent ℤ_[p] v := by
    refine Fintype.linearIndependent_iff.2 fun a ha => congrFun (Matrix.eq_zero_of_mulVec_eq_zero hd (funext fun i => ?_))
    have := congrArg (L i) ha
    simp only [map_sum, map_smul, map_zero] at this
    simp only [hL, v, ofAdd_toAdd, ← hfs] at this
    simpa [Matrix.mulVec, dotProduct, mul_comm] using this
  let J := P.map (red q)
  have le := ker_red_le hs hq hp
  have hJ : J.IsPrime := Ideal.map_isPrime_of_surjective (red_surjective hs) le
  have hPJ : J.comap (red q) = P := (Ideal.comap_map_of_surjective _ (red_surjective hs) _).trans (sup_eq_left.2 le)
  have hvJ : ∀ j, of (ZMod p) (q (g j)) - 1 ∈ J := fun j => by
    have := Ideal.mem_map_of_mem (red q) (hg j)
    rwa [show red q (of ℤ_[p] (g j) - 1) = of (ZMod p) (q (g j)) - 1 by simp [red]] at this
  have hidl : Transversal.subtorusIdeal (ZMod p) (.refl (Multiplicative (Fin m → ℤ_[p]))) (Submodule.span ℤ_[p] (Set.range v)) ≤ J := by
    set C := (Subgroup.closure (Set.range fun j => q (g j))).topologicalClosure with hC
    have hCJ : ∀ x ∈ C, of (ZMod p) x - 1 ∈ J := augIdeal_le.1 (by
      rw [hC, augIdeal_topologicalClosure, augIdeal_le]
      rintro _ ⟨j, rfl⟩
      exact hvJ j)
    obtain ⟨M, hM⟩ := IsFiniteZpModule.exists_submodule (ContinuousMonoidHom.id (Multiplicative (Fin m → ℤ_[p]))) C
      (Subgroup.isClosed_topologicalClosure _)
    have hvM : Submodule.span ℤ_[p] (Set.range v) ≤ M := Submodule.span_le.2 (Set.range_subset_iff.2 fun j =>
      (hM _).2 (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨j, rfl⟩)))
    refine augIdeal_le.2 fun x hx => ?_
    have hx : Multiplicative.toAdd x ∈ Transversal.sat (Submodule.span ℤ_[p] (Set.range v)) := hx
    obtain ⟨a, ha, hax⟩ := Transversal.mem_sat.1 hx
    have h1 : a • Multiplicative.toAdd x ∈ M := hvM hax
    rw [PadicInt.unitCoeff_spec ha, mul_smul, M.smul_mem_iff_of_isUnit (Units.isUnit _), hM, ← Nat.cast_pow,
      Nat.cast_smul_eq_nsmul, ofAdd_nsmul, ofAdd_toAdd] at h1
    refine mem_of_pow_sub_one_mem (p := p) (n := a.valuation) (by rw [CharP.cast_eq_zero]; exact zero_mem _) ?_
    rw [← map_pow]
    exact hCJ _ h1
  have h1 : (r : ℕ∞) ≤ J.height := (Transversal.le_height_ideal_of_linearIndependent (ZMod p) _ v hv).trans (Ideal.height_mono hidl)
  refine (ENat.add_one_le_iff (ENat.coe_ne_top r)).1 ((add_le_add h1 le_rfl).trans ?_)
  rw [← hPJ]
  exact height_red_add_one_le hs J

end

section
variable {p : ℕ} [Fact p.Prime] {T : Type} [CommGroup T] [TopologicalSpace T] [IsFiniteZpModule p T] [IsMulTorsionFree T]

theorem height_comap_field_le (k : Type) [Field k] [CharP k p] (Q : Ideal (Iwasawa k T)) [Q.IsPrime] :
    (Q.comap (mapCoeff T (ZMod.castHom dvd_rfl k))).height ≤ Q.height := by
  set φ := mapCoeff T (ZMod.castHom dvd_rfl k) with hφ
  set P := Q.comap φ with hP
  obtain ⟨m, ⟨e⟩⟩ := IsFiniteZpModule.exists_basis (p := p) T
  obtain ⟨d, y, hd, hy, hrad⟩ := CA.exists_system_of_parameters (le_maximalIdeal (Ideal.IsPrime.ne_top (I := P) inferInstance))
  have hm : (maximalIdeal (Iwasawa (ZMod p) T)).map φ = maximalIdeal (Iwasawa k T) := by
    rw [maximalIdeal_eq, maximalIdeal_eq, maximalIdeal_eq_bot, maximalIdeal_eq_bot, adicIdeal, adicIdeal, Ideal.map_sup, Ideal.map_bot,
      Ideal.map_bot, Ideal.map_bot, bot_sup_eq, bot_sup_eq, augIdeal, augIdeal, Ideal.map_span, ← Set.image_comp]
    exact congrArg Ideal.span (Set.image_congr' fun g => by simp [hφ])
  have hle : ringKrullDim (Iwasawa k T ⧸ Q) ≤ d := by
    refine (CA.dim_quot_le_card (y := φ ∘ y) (fun i => hm.le (Ideal.mem_map_of_mem _ (hy i))) ?_).trans_eq (by simp)
    rw [← hm]
    refine (Ideal.map_mono hrad).trans ((Ideal.map_radical_le φ).trans (Ideal.radical_mono ?_))
    rw [Ideal.map_sup, Ideal.map_span, Set.range_comp]
    exact sup_le_sup_right Ideal.map_comap_le _
  have h1 := ArtinAllFields.IsCM.height_add_dim (I := P) Ideal.IsPrime.ne_top'
  have h2 := ArtinAllFields.IsCM.height_add_dim (I := Q) Ideal.IsPrime.ne_top'
  rw [hd, ArtinAllFields.BaseChange₃.ringKrullDim_iwasawa _ e, ringKrullDim_eq_zero_of_field, zero_add] at h1
  rw [ArtinAllFields.BaseChange₃.ringKrullDim_iwasawa _ e, ringKrullDim_eq_zero_of_field, zero_add] at h2
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 (Ideal.height_ne_top (I := P) Ideal.IsPrime.ne_top')
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.1 (Ideal.height_ne_top (I := Q) Ideal.IsPrime.ne_top')
  have h3 : ((a + d : ℕ) : WithBot ℕ∞) ≤ ((b + d : ℕ) : WithBot ℕ∞) := by
    rw [← ha] at h1
    rw [← hb] at h2
    push_cast
    calc _ = ((Fintype.card (Fin m) : ℕ) : WithBot ℕ∞) := h1
      _ = _ := h2.symm
      _ ≤ _ := add_le_add le_rfl hle
  rw [← ha, ← hb]
  have : a + d ≤ b + d := by exact_mod_cast h3
  exact_mod_cast (by omega : a ≤ b)

end

theorem height_comap_coef_le {p : ℕ} [Fact p.Prime] {A G : Type} [CommRing A] [CA.IsCNL A] [PComplete p A] [CommGroup G]
    [TopologicalSpace G] [IsFiniteZpModule p G] (c : ℤ_[p] →+* A) {r : ℕ} {f : Fin r → Iwasawa A G} {P : Ideal (Iwasawa A G)}
    (h : P ∈ (((maximalIdeal A).map (algebraMap A _) ⊔ augIdeal A (CommGroup.torsion G : Set G)) ⊔ Ideal.span (Set.range f)).minimalPrimes) :
    (P.comap (mapCoeff G c)).height ≤ (r + 1 : ℕ) := by
  classical
  have := h.1.1
  obtain ⟨m, q, s, hs, hq⟩ := IsFiniteZpModule.exists_torus (p := p) G
  have := charP_residueField (A := A) (p := p) Fact.out
  let π : Iwasawa A G →+* Iwasawa (ResidueField A) (Multiplicative (Fin m → ℤ_[p])) := (mapCoeff (Multiplicative (Fin m → ℤ_[p])) (residue A)).comp (push A q).toRingHom
  have surj : Function.Surjective π := (mapCoeff_surjective (p := p) residue_surjective).comp (push_surjective fun x => ⟨_, hs x⟩)
  have hker : RingHom.ker π ≤ (maximalIdeal A).map (algebraMap A _) ⊔ augIdeal A (CommGroup.torsion G : Set G) := fun x hx => by
    have h2 : push A q x ∈ (maximalIdeal A).map (algebraMap A (Iwasawa A (Multiplicative (Fin m → ℤ_[p])))) := by
      rw [← ker_residue, ← ker_mapCoeff _ (IsNoetherian.noetherian _)]
      exact hx
    have h3 : push A s (push A q x) ∈ (maximalIdeal A).map (algebraMap A (Iwasawa A G)) := by
      have := Ideal.mem_map_of_mem (push A s).toRingHom h2
      rwa [Ideal.map_map, show (push A s).toRingHom.comp (algebraMap A _) = algebraMap A _ from (push A s).comp_algebraMap] at this
    have h1 : x - push A s (push A q x) ∈ augIdeal A (CommGroup.torsion G : Set G) := by
      have : RingHom.ker (push A q) = augIdeal A (CommGroup.torsion G : Set G) := by
        rw [ker_push]; exact congrArg (augIdeal A) (Set.ext fun g => (hq g).symm)
      rw [← this, RingHom.mem_ker, map_sub, push_push, show q.comp s = ContinuousMonoidHom.id (Multiplicative (Fin m → ℤ_[p])) from DFunLike.ext _ _ hs, push_id, sub_self]
    simpa using add_mem (Ideal.mem_sup_right (S := (maximalIdeal A).map (algebraMap A (Iwasawa A G))) h1) (Ideal.mem_sup_left h3)
  have le : RingHom.ker π ≤ P := hker.trans (le_sup_left.trans h.1.2)
  let Q := P.map π
  have hQ : Q.IsPrime := Ideal.map_isPrime_of_surjective surj le
  have hPQ : Q.comap π = P := (Ideal.comap_map_of_surjective _ surj _).trans (sup_eq_left.2 le)
  have hQr : Q.height ≤ (r : ℕ∞) := by
    refine (Ideal.height_le_card_of_mem_minimalPrimes_span_finset (s := Finset.univ.image (π ∘ f)) ?_).trans ?_
    · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
      refine ⟨⟨hQ, Ideal.span_le.2 (Set.range_subset_iff.2 fun i => Ideal.mem_map_of_mem π (h.1.2 (Ideal.mem_sup_right
        (Ideal.subset_span ⟨i, rfl⟩))))⟩, fun Q' hQ' hle => ?_⟩
      have := hQ'.1
      have h' : P ≤ Q'.comap π := h.2 ⟨inferInstance, sup_le (sup_le (Ideal.map_le_iff_le_comap.2 fun a ha => ?_)
        (augIdeal_le.2 fun g hg => ?_)) (Ideal.span_le.2 (Set.range_subset_iff.2 fun i => hQ'.2 (Ideal.subset_span ⟨i, rfl⟩)))⟩
        (hPQ ▸ Ideal.comap_mono hle)
      · exact (Ideal.map_mono h').trans Ideal.map_comap_le
      · simp [π, mapCoeff_algebraMap, (residue_eq_zero_iff a).2 ha]
      · simp [π, (hq g).1 hg]
    · exact_mod_cast Finset.card_image_le.trans (by simp)
  let φ := mapCoeff (Multiplicative (Fin m → ℤ_[p])) (ZMod.castHom dvd_rfl (ResidueField A) : ZMod p →+* ResidueField A)
  have comm : π.comp (mapCoeff G c) = φ.comp (red q) := RingHom.ext fun x => by
    simp only [π, φ, red, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, push_mapCoeff, mapCoeff_mapCoeff]
    rw [padic_hom_eq ((residue A).comp c) ((ZMod.castHom dvd_rfl (ResidueField A) : ZMod p →+* ResidueField A).comp PadicInt.toZMod)]
  calc (P.comap (mapCoeff G c)).height = ((Q.comap φ).comap (red q)).height := by
        rw [← hPQ, Ideal.comap_comap, comm, ← Ideal.comap_comap]
    _ ≤ (Q.comap φ).height + 1 := height_le_red_add_one hs hq _
    _ ≤ (r : ℕ∞) + 1 := add_le_add ((height_comap_field_le _ Q).trans hQr) le_rfl
    _ = _ := by push_cast; rfl

end ArtinAllFieldsProofs.GoodComponentLevelChain
