import Gln.AutomorphicForms.GeneralLinear.BridgeTransfers.IsobaricSums

open NumberField IsDedekindDomain Filter Topology RamanujanSelberg RamanujanBound.Statement
open scoped Classical

noncomputable section
namespace GeneralLinearForms.AdelicTransferComparison
open GeneralLinearForms.RamanujanBridge GeneralLinearForms.RamanujanBridge.Top

section
variable (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
def UnramifiedProductTransfer : Prop := ∀ f g : RamanujanSelberg.Form k, ∃ Y : RamanujanSelberg.RealIsobaricSum k, ∀ v a a', Sat v f.φ a → Sat v g.φ a' → Y.HasIsobaricSatakeParameters v (a.bind fun z => a'.map (z * ·))
def UnramifiedBaseChangeTransfer : Prop := ∀ f : RamanujanSelberg.Form k, ∃ Y : RamanujanSelberg.RealIsobaricSum K, ∀ (w : Pl K) a, Sat (w.under (𝓞 k)) f.φ a → Y.HasIsobaricSatakeParameters w (a.map (· ^ w.asIdeal.inertiaDeg (𝓞 k)))
def AlmostEverywhereInductionTransfer : Prop := ∀ f : RamanujanSelberg.Form K, ∃ Y : RamanujanSelberg.RealIsobaricSum k, ∀ᶠ v in cofinite, ∀ b : Pl K → Multiset ℂ, (∀ w : Pl K, w.under (𝓞 k) = v → Sat w f.φ (b w)) →
  Y.HasIsobaricSatakeParameters v (∑ᶠ w ∈ {w : Pl K | w.under (𝓞 k) = v}, (b w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 k))))
end
def AllThreeTransfers : Prop := ∀ (k : Type) [Field k] [NumberField k], UnramifiedProductTransfer k ∧
  ∀ (K : Type) [Field K] [NumberField K] [Algebra k K], AlmostEverywhereInductionTransfer k K ∧ UnramifiedBaseChangeTransfer k K

section
variable {E E' T T' C : Type} [Field E] [NumberField E] [Field E'] [NumberField E'] [CommRing T] [CommRing T'] [CommRing C]
  [TopologicalSpace T] [TopologicalSpace T'] [TopologicalSpace C] {ι : E → T} {ε : T} {Φ : T ≃+* Ad E} {ι' : E' → T'} {ε' : T'} {Φ' : T' ≃+* Ad E'} {Ψ : C ≃+* ℂ}

theorem map_prod_prod_eq_ch_bind_mul {m n : ℕ} (α : Fin m → C) (β : Fin n → C) (X : C) :
    Ψ (prod fun i => prod fun j => X + -(α i * β j)) = ch ((ms Ψ α).bind fun z => (ms Ψ β).map (z * ·)) (Ψ X) := by
  simp only [ms, ch_bind_eq_prod, charPolyValue_map, prod_eq, map_prod, map_add, map_neg, map_mul, sub_eq_add_neg]
theorem ch_pow {n : ℕ} (α : Fin n → C) (m : ℕ) (X : C) : Ψ (prod fun i => X + -pow (α i) m) = ch ((ms Ψ α).map (· ^ m)) (Ψ X) := by
  simp only [ms, charPolyValue_map, prod_eq, pow_eq, map_prod, map_add, map_neg, map_pow, sub_eq_add_neg]

theorem products_iff (c : Cusps) (H : Frame ι ε Φ) (k : Iso Ψ) : Products C ι ε ↔ UnramifiedProductTransfer E := by
  constructor
  · intro h f g
    obtain ⟨f, rfl⟩ := toForm_surj c H k f
    obtain ⟨g, rfl⟩ := toForm_surj c H k g
    obtain ⟨Y, hY⟩ := h f g
    obtain ⟨y, hy⟩ := same_left c H k Y
    refine ⟨y, fun v a a' p p' => ?_⟩
    obtain ⟨α, rfl⟩ := exists_eq_ms Ψ p.1
    obtain ⟨β, rfl⟩ := exists_eq_ms Ψ p'.1
    exact (hy v _ _ (map_prod_prod_eq_ch_bind_mul α β)).1 (hY _ _ α β (H.place.2 ⟨v, rfl, rfl⟩) ((toForm_sat c H k f v α).2 p) ((toForm_sat c H k g v β).2 p'))
  · intro h f g
    obtain ⟨y, hy⟩ := h (toForm c H k f) (toForm c H k g)
    obtain ⟨Y, hY⟩ := same_right c H k y
    refine ⟨Y, fun e q α β r p p' => ?_⟩
    obtain ⟨v, rfl, rfl⟩ := H.place.1 r
    exact (hY v _ _ (map_prod_prod_eq_ch_bind_mul α β)).2 (hy v _ _ ((toForm_sat c H k f v α).1 p) ((toForm_sat c H k g v β).1 p'))

variable [Algebra E E']
theorem above_iff (H : Frame ι ε Φ) (H' : Frame ι' ε' Φ') {v : Pl E} {w : Pl E'} : Above (algebraMap E E') ι ι' (pe Φ v) (pe Φ' w) ↔ w.under (𝓞 E) = v :=
  (forall_congr' fun x => imp_congr (H.small v x) (H'.small w _)).trans (under_iff v w)

theorem baseChange_iff (c : Cusps) (H : Frame ι ε Φ) (H' : Frame ι' ε' Φ') (k : Iso Ψ) : BaseChange C (algebraMap E E') ι ε ι' ε' ↔ UnramifiedBaseChangeTransfer E E' := by
  constructor
  · intro h f
    obtain ⟨f, rfl⟩ := toForm_surj c H k f
    obtain ⟨Y, hY⟩ := h f
    obtain ⟨y, hy⟩ := same_left c H' k Y
    refine ⟨y, fun w a p => ?_⟩
    obtain ⟨α, rfl⟩ := exists_eq_ms Ψ p.1
    exact (hy w _ _ (ch_pow α _)).1 (norm_pow (k := E) w ▸ hY _ _ _ _ α (H.place.2 ⟨_, rfl, rfl⟩) (H'.place.2 ⟨w, rfl, norm_pow w⟩) ((above_iff H H').2 rfl)
      ((toForm_sat c H k f _ α).2 p))
  · intro h f
    obtain ⟨y, hy⟩ := h (toForm c H k f)
    obtain ⟨Y, hY⟩ := same_right c H' k y
    refine ⟨Y, fun e q e' m α r r' a p => ?_⟩
    obtain ⟨v, rfl, rfl⟩ := H.place.1 r
    obtain ⟨w, rfl, s⟩ := H'.place.1 r'
    obtain rfl := (above_iff H H').1 a
    obtain rfl := deg_eq s
    exact s ▸ (hY w _ _ (ch_pow α _)).2 (hy w _ ((toForm_sat c H k f _ α).1 p))

theorem prod_eq_ch_induction {r n : ℕ} {v : Pl E} {w : Fin r → Pl E'} (hi : Function.Injective w) (hw : {u : Pl E' | u.under (𝓞 E) = v} = Set.range w)
    (β : Fin r → Fin n → C) {b : Pl E' → Multiset ℂ} (hb : ∀ i, b (w i) = ms Ψ (β i)) (X : C) :
    Ψ (prod fun i => prod fun j => pow X ((w i).asIdeal.inertiaDeg (𝓞 E)) + -β i j) =
      ch (∑ᶠ u ∈ {u : Pl E' | u.under (𝓞 E) = v}, (b u).bind (Polynomial.nthRoots (u.asIdeal.inertiaDeg (𝓞 E)))) (Ψ X) := by
  rw [hw, finsum_mem_range hi, finsum_eq_sum_of_fintype, charPolyValue_sum]
  simp only [hb, ms, ch_bind_eq_prod, ch_nthRoots_eq_pow_sub (deg_pos _), prod_eq, pow_eq, map_prod, map_add, map_neg, map_pow, sub_eq_add_neg]

theorem induction_iff (c : Cusps) (H : Frame ι ε Φ) (H' : Frame ι' ε' Φ') (k : Iso Ψ) : Induction C (algebraMap E E') ι ε ι' ε' ↔ AlmostEverywhereInductionTransfer E E' := by
  constructor
  · intro h f
    obtain ⟨f, rfl⟩ := toForm_surj c H' k f
    obtain ⟨Y, l, s, hY⟩ := h f
    obtain ⟨y, hy⟩ := same_left c H k Y
    have fs : (pe Φ ⁻¹' Set.range s).Finite := (Set.finite_range s).preimage fun _ _ _ _ => pe_injective₃
    refine ⟨y, mem_of_superset fs.compl_mem_cofinite fun v hv b p => ?_⟩
    obtain ⟨r, w, hi, hw⟩ := (finite_above (K := E') v).fin_param
    have a (i : Fin r) : (w i).under (𝓞 E) = v := hw.subset ⟨i, rfl⟩
    have e (i : Fin r) : Nat.pow v.asIdeal.absNorm ((w i).asIdeal.inertiaDeg (𝓞 E)) = (w i).asIdeal.absNorm := a i ▸ norm_pow (w i)
    choose β hβ using fun i => exists_eq_ms Ψ (p _ (a i)).1
    refine (hy v _ _ (prod_eq_ch_induction hi hw.symm β hβ)).1 (hY _ _ r (fun i => pe Φ' (w i)) _ β (H.place.2 ⟨v, rfl, rfl⟩) (fun i q => hv ⟨i, q.symm⟩)
      (fun i => ⟨H'.place.2 ⟨_, rfl, e i⟩, (above_iff H H').2 (a i), ?_⟩) (fun i j q => hi (pe_injective₃ q)) fun u q t t' => ?_)
    · rw [e]
      exact (toForm_sat c H' k f _ _).2 (hβ i ▸ p _ (a i))
    · obtain ⟨x, rfl, -⟩ := H'.place.1 t
      obtain ⟨i, rfl⟩ := hw.superset ((above_iff H H').1 t')
      exact ⟨i, rfl⟩
  · intro h f
    obtain ⟨y, hy⟩ := h (toForm c H' k f)
    obtain ⟨Y, hY⟩ := same_right c H k y
    obtain ⟨l, s, -, hs⟩ := (eventually_cofinite.1 hy).fin_param
    refine ⟨Y, l, fun i => pe Φ (s i), fun e q r e' m β t hv p hi ho => ?_⟩
    obtain ⟨v, rfl, rfl⟩ := H.place.1 t
    choose w w1 w2 using fun i => H'.place.1 (p i).1
    obtain rfl : e' = fun i => pe Φ' (w i) := funext w1
    have a (i : Fin r) : (w i).under (𝓞 E) = v := (above_iff H H').1 (p i).2.1
    obtain rfl : m = fun i => (w i).asIdeal.inertiaDeg (𝓞 E) := funext fun i => deg_eq ((a i).symm ▸ w2 i)
    have wi : Function.Injective w := fun i j q => hi i j (congrArg _ q)
    have hw : {u : Pl E' | u.under (𝓞 E) = v} = Set.range w := Set.Subset.antisymm
      (fun u q => (ho _ _ (H'.place.2 ⟨u, rfl, rfl⟩) ((above_iff H H').2 q)).imp fun _ q => (pe_injective₃ q).symm) (Set.range_subset_iff.2 a)
    have hb := wi.extend_apply (fun i => ms Ψ (β i)) 0
    refine (hY v _ _ (prod_eq_ch_induction wi hw β hb)).2 (by_contra fun q => ?_)
    refine (hs.superset fun z => q (z _ fun u hu => ?_)).elim fun i z => hv i (congrArg _ z.symm)
    obtain ⟨i, rfl⟩ := hw.subset hu
    rw [hb]
    exact (toForm_sat c H' k f _ _).1 (w2 i ▸ (p i).2.2)
end

theorem ofTransfers (c : Cusps) (h : Transfers) : AllThreeTransfers := by
  have fr (E : Type) [Field E] [NumberField E] : Frame (algebraMap E (Ad E)) (eps E) (.refl _) := ⟨⟨continuous_id, continuous_id⟩, fun _ => rfl, rfl⟩
  have k : Iso (RingEquiv.refl ℂ) := ⟨continuous_id, continuous_id⟩
  intro E _ _
  obtain ⟨d, b, hb⟩ := (ad_holds E).1
  obtain ⟨p, r⟩ := h ℂ _ cx_holds₃.1 E (Ad E) d b _ _ ((ad_holds E).2 d b hb)
  refine ⟨(products_iff c (fr E) k).1 p, fun E' _ _ _ => ?_⟩
  obtain ⟨d', b', hb'⟩ := (ad_holds E').1
  exact (r E' (Ad E') d' b' _ _ (algebraMap E E') ((ad_holds E').2 d' b' hb') ⟨map_one _, map_add _, map_mul _⟩).imp
    (induction_iff c (fr E) (fr E') k).1 (baseChange_iff c (fr E) (fr E') k).1

theorem toProducts (c : Cusps) (h : AllThreeTransfers) {E T C : Type} [Field E] [CommRing T] [CommRing C] [TopologicalSpace T] [TopologicalSpace C]
    {d : ℕ} {b : Fin d → E} {ι : E → T} {ε : T} {x : Fin 2 → C} (hC : IsComplex x) (hA : IsAdeles b ι ε) : Products C ι ε := by
  obtain ⟨_, Φ, p, q, r⟩ := adU_holds₂ E T d b ι ε hA
  obtain ⟨Ψ, k⟩ := cxU_holds C x hC
  exact (products_iff c ⟨p, q, r⟩ k).2 (h E).1

theorem toLifts (c : Cusps) (h : AllThreeTransfers) {E E' T T' C : Type} [Field E] [Field E'] [CommRing T] [CommRing T'] [CommRing C]
    [TopologicalSpace T] [TopologicalSpace T'] [TopologicalSpace C] {d d' : ℕ} {b : Fin d → E} {b' : Fin d' → E'} {ι : E → T} {ε : T} {ι' : E' → T'} {ε' : T'}
    {x : Fin 2 → C} {σ : E → E'} (hC : IsComplex x) (hA : IsAdeles b ι ε) (hA' : IsAdeles b' ι' ε') (hσ : IsHom σ) :
    Induction C σ ι ε ι' ε' ∧ BaseChange C σ ι ε ι' ε' := by
  obtain ⟨_, Φ, p, q, r⟩ := adU_holds₂ E T d b ι ε hA
  obtain ⟨_, Φ', p', q', r'⟩ := adU_holds₂ E' T' d' b' ι' ε' hA'
  obtain ⟨Ψ, k⟩ := cxU_holds C x hC
  let _ : Algebra E E' := (RingHom.mk' ⟨⟨σ, hσ.1⟩, hσ.3⟩ hσ.2).toAlgebra
  exact ((h E).2 E').imp (induction_iff c ⟨p, q, r⟩ ⟨p', q', r'⟩ k).2 (baseChange_iff c ⟨p, q, r⟩ ⟨p', q', r'⟩ k).2

theorem toTransfers (c : Cusps) (h : AllThreeTransfers) : Transfers := by
  intro C _ _ x hC E T _ _ _ d b ι ε hA
  let _ := hA.ring.toCommRing
  let F : Field E := IsField.toField ⟨⟨1, 0, hA.ne⟩, hA.ring.mul_comm, fun h => hA.inv _ h⟩
  refine ⟨@toProducts c h E T C F hA.toIsRing.toCommRing hC.toIsRing.toCommRing _ _ d b ι ε x hC hA, ?_⟩
  intro E' T' _ _ _ d' b' ι' ε' σ hA' hσ
  let _ := hA'.ring.toCommRing
  let F' : Field E' := IsField.toField ⟨⟨1, 0, hA'.ne⟩, hA'.ring.mul_comm, fun h => hA'.inv _ h⟩
  exact @toLifts c h E E' T T' C F F' hA.toIsRing.toCommRing hA'.toIsRing.toCommRing hC.toIsRing.toCommRing _ _ _ d d' b b' ι ε ι' ε' x σ hC hA hA' hσ

theorem equiv (c : Cusps) : Transfers ↔ AllThreeTransfers := ⟨ofTransfers c, toTransfers c⟩

end GeneralLinearForms.AdelicTransferComparison
