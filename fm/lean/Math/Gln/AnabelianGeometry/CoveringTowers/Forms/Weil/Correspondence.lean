import Gln.AnabelianGeometry.CoveringTowers.Forms.Weil.Germs
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Chebotarev
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Density
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.CuspForms
import Gln.AnabelianGeometry.ReciprocityLaw.Motives.WeilTrace

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Forms.Weil

open NumberField Filter Polynomial Matrix AnabelianReciprocityLaw.Galois

open AnabelianReciprocityLaw (GaloisGroup)

variable {K : Type} [Field K] [NumberField K] {p n : ℕ} [Fact p.Prime] (ι : PadicAlgCl p ≃+* ℂ)

theorem dense_isFrobenius (h : IntegralRep.Main) {P : AnabelianReciprocityLaw.Place K → Prop}
    (hP : ∀ᶠ v in cofinite, P v) : Dense {σ : GaloisGroup K | ∃ v, P v ∧ AnabelianReciprocityLaw.IsFrobenius v σ} :=
  chebotarev h K {v | P v} <| (density h).dirichlet_of_natural K _ <|
    (density h).natural K K _ _ ((density h).univ K) (hP.mono fun _ hv _ => hv)

structure MatchesSum (r : AbelianCuspForms.Rep K p n) (π : List (AbelianCuspForms.WeightForm K)) : Prop where
  dim : (π.map (·.f.n)).sum = n
  charpoly : ∀ᶠ v in cofinite, ∀ σ, AnabelianReciprocityLaw.IsFrobenius v σ →
    (r σ).val.charpoly.map ι.toRingHom = (π.map fun f => AbelianCuspForms.polynomial f.α 1 v).prod

theorem exists_rep (h : AbelianCuspForms.CorrespondenceFinite K) (π : AbelianCuspForms.WeightForm K) :
    ∃ r : AbelianCuspForms.Rep K p π.f.n, IsAbelianRep r ∧ ∀ᶠ v in cofinite, ∀ σ, AnabelianReciprocityLaw.IsFrobenius v σ →
      (r σ).val.charpoly.map ι.toRingHom = AbelianCuspForms.polynomial π.α 1 v := by
  obtain ⟨P, hP⟩ := AnabelianReciprocityLaw.Galois.Forms.exists_pair h π
  obtain ⟨n, d, r, hr, hv⟩ := AnabelianReciprocityLaw.Galois.Forms.exists_constituent hP ι
  obtain ⟨d', hd⟩ := h.index P
  obtain rfl := (h.rank P π d' hP hd p (ι.symm.toRingHom.comp P.E.subtype) n d r hr).1
  exact ⟨r, ⟨1, fun _ => AnabelianReciprocityLaw.Galois.Forms.mapPair P ι.symm.toRingHom, fun _ => _, fun _ => d,
    fun _ => r, fun _ => hr, by simp⟩, hv⟩

theorem exists_rep_sum (h : AbelianCuspForms.CorrespondenceFinite K) :
    ∃ t : AbelianCuspForms.WeightForm K → GaloisGroup K → PadicAlgCl p, ∀ π : List (AbelianCuspForms.WeightForm K),
      ∃ r : AbelianCuspForms.Rep K p (π.map (·.f.n)).sum, IsAbelianRep r ∧ MatchesSum ι r π ∧
        ∀ σ, (r σ).val.trace = (π.map (t · σ)).sum := by
  choose s ha hs using exists_rep ι h
  refine ⟨fun f σ => (s f σ).val.trace, fun π => ?_⟩
  obtain ⟨r, hc, ht, hr⟩ := exists_directSum (fun i : Fin π.length => s π[i.1])
    (Fin.sum_univ_fun_getElem π (·.f.n))
  refine ⟨r, hr.2 fun _ => ha _, ⟨rfl, ?_⟩,
    fun σ => (ht σ).trans (Fin.sum_univ_fun_getElem π fun f => (s f σ).val.trace)⟩
  filter_upwards [eventually_all.2 fun i : Fin π.length => hs π[i.1]] with v hv σ hσ
  rw [hc, Polynomial.map_prod, ← Fin.prod_univ_fun_getElem]
  exact Finset.prod_congr rfl fun i _ => hv i σ hσ

theorem exists_sum (h4 : IntegralRep.Main) (h : AbelianCuspForms.CorrespondenceFinite K)
    {r : AbelianCuspForms.Rep K p n} (hr : IsAbelianRep r) : ∃ π, MatchesSum ι r π := by
  obtain ⟨a, P, b, d, s, hs, hr⟩ := hr
  choose π hπ using fun i => AnabelianReciprocityLaw.Galois.Forms.exists_form h ι (P i) (hs i)
  refine ⟨.ofFn π, ?_, ?_⟩
  · rw [List.map_ofFn, List.sum_ofFn, ← Abelian.sum_dimension hr]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨t, -, ht⟩ := exists_rep ι h (π i)
    obtain ⟨σ, v, hv, hσ⟩ := (dense_isFrobenius h4 (ht.and (hπ i))).nonempty
    simpa using congrArg natDegree ((hv.1 σ hσ).trans (hv.2 σ hσ).symm)
  · filter_upwards [eventually_all.2 hπ] with v hv σ hσ
    rw [hr, Polynomial.map_prod, List.map_ofFn, List.prod_ofFn]
    exact Finset.prod_congr rfl fun i _ => hv i σ hσ

variable {ι}

theorem MatchesSum.trace_det {r : AbelianCuspForms.Rep K p n} {π : List (AbelianCuspForms.WeightForm K)}
    (h : MatchesSum ι r π) : ∀ᶠ v : AnabelianReciprocityLaw.Place K in cofinite, ∀ σ, AnabelianReciprocityLaw.IsFrobenius v σ →
      ι (r σ).val.trace = √(v.asIdeal.absNorm : ℝ) * (π.map fun f => (f.α v).sum).sum ∧
      ι (r σ).val.det = (√(v.asIdeal.absNorm : ℝ) : ℂ) ^ n * (π.map fun f => (f.α v).prod).prod := by
  filter_upwards [h.charpoly] with v hv σ hσ
  obtain ⟨s, hs, hsum, hprod⟩ : ∃ s : Multiset ℂ,
      (π.map fun f => AbelianCuspForms.polynomial f.α 1 v).prod =
        ((s.map ((√(v.asIdeal.absNorm : ℝ) : ℂ) * ·)).map (X - C ·)).prod ∧
      (π.map fun f => (f.α v).sum).sum = s.sum ∧ (π.map fun f => (f.α v).prod).prod = s.prod := by
    clear h hv
    induction π with
    | nil => exact ⟨0, by simp⟩
    | cons f π ih =>
      obtain ⟨s, h₁, h₂, h₃⟩ := ih
      refine ⟨f.α v + s, ?_, by simp [h₂], by simp [h₃]⟩
      rw [List.map_cons, List.prod_cons, h₁]
      simp [AbelianCuspForms.polynomial]
  have hroots : ((r σ).val.map ι.toRingHom).charpoly.roots =
      s.map ((√(v.asIdeal.absNorm : ℝ) : ℂ) * ·) := by
    rw [charpoly_map, hv σ hσ, hs, roots_multiset_prod_X_sub_C]
  have hcard := InductionTraces.card_roots_charpoly ((r σ).val.map ι.toRingHom)
  have htrace := trace_eq_sum_roots_charpoly ((r σ).val.map ι.toRingHom)
  have hdet := det_eq_prod_roots_charpoly ((r σ).val.map ι.toRingHom)
  rw [hroots] at hcard htrace hdet
  rw [Multiset.card_map, Fintype.card_fin] at hcard
  refine ⟨(AddMonoidHom.map_trace ι.toRingHom _).trans (htrace.trans ?_),
    (ι.toRingHom.map_det _).trans (hdet.trans ?_)⟩
  · rw [hsum, Multiset.sum_map_mul_left (f := fun x => x), Multiset.map_id']
  · rw [hprod, Multiset.prod_map_mul (g := fun x => x)]
    simp [hcard]

variable {H : OpenSubgroup (galoisGroup K)} {π : List (AbelianCuspForms.WeightForm (fieldOf H))}

theorem heckeEigenvalue_eq {𝔓 : Ideal (𝓞 (AlgebraicClosure K))} {w : AnabelianReciprocityLaw.Place (fieldOf H)}
    (h : 𝔓.LiesOver w.asIdeal) :
    heckeEigenvalue π 𝔓 = √(w.asIdeal.absNorm : ℝ) * (π.map fun f => (f.α w).sum).sum := by
  have (w' : AnabelianReciprocityLaw.Place (fieldOf H)) : 𝔓.LiesOver w'.asIdeal ↔ w' = w :=
    ⟨fun h' => IsDedekindDomain.HeightOneSpectrum.ext (h'.over.trans h.over.symm), fun h' => h' ▸ h⟩
  simp only [heckeEigenvalue, this, finsum_cond_eq_left]

variable (p H) in
theorem cyclotomicCharacter_embedding : ∀ᶠ w : AnabelianReciprocityLaw.Place (fieldOf H) in cofinite,
    ∀ σ, AnabelianReciprocityLaw.IsFrobenius w σ →
      (cyclotomicCharacter (AlgebraicClosure K) p (embedding H σ).toRingEquiv : ℤ_[p]) =
        w.asIdeal.absNorm := by
  filter_upwards [AnabelianReciprocityLaw.eventually_natCast_notMem (fieldOf H) p] with w hw σ hσ
  rw [← AnabelianReciprocityLaw.Motives.cyclotomicCharacter_frobenius (closureEquiv H).toRingEquiv hw hσ]
  congr 2
  refine RingEquiv.ext ((closureEquiv H).toRingEquiv.surjective.forall.2 fun x => ?_)
  rw [RingEquiv.trans_apply, RingEquiv.symm_apply_apply]
  exact embedding_apply H σ x

theorem MatchesSum.corresponds (h4 : IntegralRep.Main) {R : OpenRep p H}
    (h : MatchesSum ι (toRep R le_rfl) π) : Corresponds ι R π where
  dim := h.dim
  trace := by
    filter_upwards [eventually_isFrobenius H h.trace_det] with v hv 𝔓 h₁ h₂ σ hH hσ
    obtain ⟨τ, rfl⟩ := (range_embedding H).ge hH
    obtain ⟨w, hw, h₃, hτ⟩ := hv 𝔓 h₁ h₂ τ hσ
    rw [heckeEigenvalue_eq h₃, ← (hw τ hτ).1, ι.symm_apply_apply]
    exact character_embedding R le_rfl τ
  det d hd := by
    let c (σ : GaloisGroup (fieldOf H)) : PadicAlgCl p := algebraMap ℚ_[p] _
      ((cyclotomicCharacter (AlgebraicClosure K) p (embedding H σ).toRingEquiv : ℤ_[p]) : ℚ_[p]) ^ d
    have hc : Continuous c := ((continuous_algebraMap _ _).comp (continuous_subtype_val.comp
      ((Units.continuous_val (M := ℤ_[p])).comp
        ((cyclotomicCharacter.continuous p K (AlgebraicClosure K)).comp (embedding H).continuous)))).pow d
    have key : ∀ᶠ w in cofinite, ∀ σ, AnabelianReciprocityLaw.IsFrobenius w σ →
        ((toRep R le_rfl σ).val.det = c σ ↔ (π.map fun f => (f.α w).prod).prod = 1) := by
      filter_upwards [h.trace_det, cyclotomicCharacter_embedding p H] with w hw hq σ hσ
      have h₁ : ι (c σ) = (w.asIdeal.absNorm : ℂ) ^ d := by
        simp only [c, hq σ hσ, PadicInt.coe_natCast, map_natCast, map_pow]
      rw [← ι.injective.eq_iff, (hw σ hσ).2, h₁, hd, pow_mul, ← Complex.ofReal_pow,
        Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
      exact mul_eq_left₀ (pow_ne_zero _ (Nat.cast_ne_zero.2
        (NumberField.HeightOneSpectrum.one_lt_absNorm w).ne_bot))
    rw [(groupEquiv H).surjective.forall]
    change _ ↔ ∀ σ, (toRep R le_rfl σ).val.det = c σ
    refine ⟨fun hπ => congrFun (Continuous.ext_on (dense_isFrobenius h4 (key.and hπ))
      (Units.continuous_val.comp (toRep R le_rfl).continuous).matrix_det hc
        fun σ ⟨w, hw, hσ⟩ => (hw.1 σ hσ).2 hw.2), fun hR => key.mono fun w hw => ?_⟩
    obtain ⟨σ, hσ⟩ := exists_isFrobenius w
    exact (hw σ hσ).1 (hR σ)

variable (ι π) in
theorem exists_openRep (h4 : IntegralRep.Main) (h14 : AbelianCuspForms.WeightsZeroOneIffAbelianVarieties) : ∃ R : OpenRep p H,
    Corresponds ι R π ∧ IsWeilGerm R.character ∧ (2 ≤ π.length → R.IsReducible) := by
  obtain ⟨t, h⟩ := exists_rep_sum ι (h14.2 (fieldOf H)).toCorrespondenceFinite
  choose r ha hm ht using h
  refine ⟨ofRep (r π), MatchesSum.corresponds h4 ?_, (isWeilGerm_character h14.1 _ le_rfl).2 ?_,
    fun hπ => ?_⟩
  · rw [toRep_ofRep]
    exact hm π
  · rw [toRep_ofRep]
    exact ha π
  obtain _ | ⟨a, _ | ⟨b, l⟩⟩ := π
  · simp at hπ
  · simp at hπ
  refine ⟨ofRep (r [a]), ofRep (r (b :: l)), Nat.add_pos_left a.f.pos _, Nat.add_pos_left b.f.pos _,
    funext fun σ => ?_⟩
  by_cases hσ : ∃ τ : H.toSubgroup, τ.1 = σ
  · obtain ⟨τ, rfl⟩ := hσ
    have key (l) : (ofRep (r l)).character τ = (l.map (t · ((groupEquiv H).symm τ))).sum :=
      (character_apply (ofRep (r l)) τ).trans (ht l _)
    rw [Pi.add_apply, key, key, key]
    simp
  · simp only [OpenRep.character, Pi.add_apply, Function.extend_apply' _ _ _ hσ, Pi.zero_apply, add_zero]

end MainClauses.AnabelianReciprocity.Tower.Forms.Weil
