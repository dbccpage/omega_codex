import Gln.Functoriality.SmallRank.Statements.CuspForms.SatakeForm
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RamanujanSelberg
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicComparison (Rp GLv)
namespace ClauseTransportFieldIso
section
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K]
structure Rel (σ : k ≃+* K) (a : Pl K ≃ Pl k) (x : UC k) (y : UC K) : Prop where
  hn : x.1.1 = y.1.1
  hinf : ∀ τ : K →+* ℂ, inf x (τ.comp (σ : k →+* K)) = inf y τ
  hsph : ∀ v, sph x (a v) ↔ sph y v
  hsat : ∀ v, sph y v → sat x (a v) = sat y v
  hsc : ∀ v, AutomorphicRepresentationsGL.SCusp (x.1.2.loc (a v)) ↔ AutomorphicRepresentationsGL.SCusp (y.1.2.loc v)
  hjb : ∀ v, CasselmanExponentBound₂ (x.1.2.loc (a v)) ↔ CasselmanExponentBound₂ (y.1.2.loc v)
theorem q_eq (σ : k ≃+* K) (v : Pl K) (w : Pl k)
    (h : ∀ x, x ∈ w.asIdeal ↔ RingOfIntegers.mapRingHom (σ : k →+* K) x ∈ v.asIdeal) : q w = q v := by
  let φ : 𝓞 k ≃+* 𝓞 K := RingOfIntegers.mapRingEquiv σ
  have hm : v.asIdeal = w.asIdeal.map (φ : 𝓞 k →+* 𝓞 K) := by
    ext y
    refine Iff.trans ?_ (Ideal.mem_map_of_equiv φ y).symm
    constructor
    · intro hy
      exact ⟨φ.symm y, (h _).2 (by
        have : RingOfIntegers.mapRingHom (σ : k →+* K) (φ.symm y) = y := φ.apply_symm_apply y
        rwa [this]), φ.apply_symm_apply y⟩
    · rintro ⟨z, hz, rfl⟩
      exact (h z).1 hz
  unfold q
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply,
    Nat.card_congr (Ideal.quotientEquiv w.asIdeal v.asIdeal φ hm).toEquiv]
theorem setup (T : Tr) (σ : k ≃+* K) : ∃ a : Pl K ≃ Pl k, (∀ v, q (a v) = q v) ∧
    (∀ y : UC K, ∃ x, Rel σ a x y) ∧ ∀ x : UC k, ∃ y, Rel σ a x y := by
  obtain ⟨pl, h1, h2⟩ := T k K σ
  obtain ⟨pl', h1', h2'⟩ := T K k σ.symm
  have inv : ∀ v, pl' (pl v) = v := fun v => by
    apply HeightOneSpectrum.ext
    ext x
    rw [h1', h1]
    have : RingOfIntegers.mapRingHom (σ : k →+* K) (RingOfIntegers.mapRingHom (σ.symm : K →+* k) x) = x :=
      RingOfIntegers.ext (σ.apply_symm_apply _)
    rw [this]
  refine ⟨pl, fun v => q_eq σ v _ (h1 v), fun y => ?_, fun x => ?_⟩
  · obtain ⟨x, e1, e2, e3⟩ := h2 y
    exact ⟨x, e1, e2, fun v => (e3 v).1, fun v => (e3 v).2.1, fun v => (e3 v).2.2.1, fun v => (e3 v).2.2.2⟩
  · obtain ⟨y, e1, e2, e3⟩ := h2' x
    refine ⟨y, e1.symm, fun τ => ?_, fun v => ?_, fun v hs => ?_, fun v => ?_, fun v => ?_⟩
    · have := e2 (τ.comp (σ : k →+* K))
      have c : (τ.comp (σ : k →+* K)).comp (σ.symm : K →+* k) = τ := by ext z; simp
      rw [c] at this
      exact this.symm
    · have := (e3 (pl v)).1
      rw [inv] at this
      exact this.symm
    · have h := (e3 (pl v))
      rw [inv] at h
      exact (h.2.1 (h.1.1 hs)).symm
    · have h := (e3 (pl v)).2.2.1
      rw [inv] at h
      exact h.symm
    · have h := (e3 (pl v)).2.2.2
      rw [inv] at h
      exact h.symm
variable {σ : k ≃+* K} {a : Pl K ≃ Pl k}
def up (u : UC k → UC K) (S : IsobaricMultiset k) : IsobaricMultiset K := S.map fun p => (u p.1, p.2)
theorem uni_up (u : UC k → UC K) {S : IsobaricMultiset k} (h : IsUnitaryIsobaric S) : IsUnitaryIsobaric (up u S) := fun p hp => by
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hp
  exact h r hr
theorem sat_up (hq : ∀ v, q (a v) = q v) {u : UC k → UC K} (hu : ∀ x, Rel σ a x (u x)) {S : IsobaricMultiset k} {v : Pl K}
    {b : Multiset ℂ} (h : HasIsobaricSatake S (a v) b) : HasIsobaricSatake (up u S) v b := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hp
    exact ((hu r.1).hsph v).1 (h1 r hr)
  · rw [h2]
    simp only [up, Multiset.bind, Multiset.map_map, Function.comp_def]
    congr 1
    refine Multiset.map_congr rfl fun r hr => ?_
    have hs := ((hu r.1).hsph v).1 (h1 r hr)
    rw [(hu r.1).hsat v hs, hq]
theorem inf_up {u : UC k → UC K} (hu : ∀ x, Rel σ a x (u x)) (S : IsobaricMultiset k) (τ : K →+* ℂ) :
    isobaricInfChar (up u S) τ = isobaricInfChar S (τ.comp (σ : k →+* K)) := by
  simp only [isobaricInfChar, up, Multiset.bind, Multiset.map_map, Function.comp_def]
  congr 1
  refine Multiset.map_congr rfl fun r hr => ?_
  rw [(hu r.1).hinf τ]
theorem localTemperedCondition_iff_of_rel {x : UC k} {y : UC K} (r : Rel σ a x y) (v : Pl K) : TpV x (a v) ↔ TpV y v := by
  constructor
  · rintro ⟨h, hz⟩
    have hs := (r.hsph v).1 h
    exact ⟨hs, by rw [← r.hsat v hs]; exact hz⟩
  · rintro ⟨h, hz⟩
    exact ⟨(r.hsph v).2 h, by rw [r.hsat v h]; exact hz⟩
theorem temperedCondition_of_rel {x : UC k} {y : UC K} (r : Rel σ a x y) (h : TpR x) : TpR y := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun v hs => (localTemperedCondition_iff_of_rel r v).1 (h1 _ ((r.hsph v).2 hs)), fun v => (r.hjb v).1 (h2 _), fun τ z hz => ?_⟩
  rw [← r.hinf] at hz
  exact h3 _ z hz
theorem isTemperedAlmostEverywhere_of_rel {x : UC k} {y : UC K} (r : Rel σ a x y) (h : IsTemperedAlmostEverywhere₄ y) : IsTemperedAlmostEverywhere₄ x :=
  (a.symm.injective.tendsto_cofinite.eventually h).mono fun w hw => by
    have := (localTemperedCondition_iff_of_rel r (a.symm w)).2 hw
    simpa using this
theorem r2 (hq : ∀ v, q (a v) = q v) {d : UC K → UC k} (hd : ∀ y, Rel σ a (d y) y) {u : UC k → UC K}
    (hu : ∀ x, Rel σ a x (u x)) (H : R2 k) : R2 K := fun y y' => by
  obtain ⟨S, h1, h2⟩ := H (d y) (d y')
  refine ⟨up u S, fun v s s' => sat_up hq hu ?_, fun h => ?_⟩
  · have := h1 (a v) (((hd y).hsph v).2 s) (((hd y').hsph v).2 s')
    rwa [(hd y).hsat v s, (hd y').hsat v s'] at this
  · obtain ⟨u1, u2⟩ := h2 (h.imp (isTemperedAlmostEverywhere_of_rel (hd y)) (isTemperedAlmostEverywhere_of_rel (hd y')))
    refine ⟨uni_up u u1, fun τ => ?_⟩
    rw [inf_up hu, u2, (hd y).hinf, (hd y').hinf]
theorem r3 {d : UC K → UC k} (hd : ∀ y, Rel σ a (d y) y) (H : R3 k) : R3 K := fun y h =>
  temperedCondition_of_rel (hd y) (H _ ((hd y).hn.trans_le h))
theorem r3' {d : UC K → UC k} (hd : ∀ y, Rel σ a (d y) y) (H : R3' k) : R3' K := fun y h => by
  refine temperedCondition_of_rel (hd y) (H _ ?_)
  rcases h with ⟨v, h⟩ | ⟨v, h⟩ | ⟨τ, h⟩
  · exact .inl ⟨a v, (localTemperedCondition_iff_of_rel (hd y) v).2 h⟩
  · exact .inr (.inl ⟨a v, ((hd y).hsc v).2 h⟩)
  · exact .inr (.inr ⟨τ.comp (σ : k →+* K), by rwa [(hd y).hinf]⟩)
theorem r4 (hq : ∀ v, q (a v) = q v) {d : UC K → UC k} (hd : ∀ y, Rel σ a (d y) y) {u : UC k → UC K}
    (hu : ∀ x, Rel σ a x (u x)) (H : R4 k) : R4 K := fun y hy n => by
  obtain ⟨S, h0, h1, h2⟩ := H (d y) ((hd y).hn.trans hy) n
  refine ⟨up u S, uni_up u h0, fun v α β s e => sat_up hq hu ?_, fun τ s t e => ?_⟩
  · exact h1 (a v) α β (((hd y).hsph v).2 s) (by rw [(hd y).hsat v s]; exact e)
  · rw [inf_up hu]
    exact h2 _ s t (by rw [(hd y).hinf]; exact e)
end
end ClauseTransportFieldIso
end RamanujanSelberg
