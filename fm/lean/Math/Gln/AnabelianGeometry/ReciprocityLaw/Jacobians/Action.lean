import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Words.Words

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Jacobians
open ProPGrothendieck.FW

namespace Action
variable {k F : Type} [Field k] [Field F] [Algebra k F] {g : RingAut k} {s : RingAut F}
  (hs : ∀ c, s (algebraMap k F c) = algebraMap k F (g c))

include hs in
theorem symm_algebraMap (c : k) : s.symm (algebraMap k F c) = algebraMap k F (g.symm c) := by
  rw [s.symm_apply_eq, hs, g.apply_symm_apply]

def mapPlace (V : Pl k F) : Pl k F :=
  ⟨V.1.comap s.symm.toRingHom, fun c => by simpa [symm_algebraMap hs] using V.2.1 _,
    fun h => V.2.2 (top_unique fun x _ => by simpa using SetLike.ext_iff.1 h (s x))⟩

theorem mem_mapPlace (V : Pl k F) (x : F) : x ∈ (mapPlace hs V).1 ↔ s.symm x ∈ V.1 := Iff.rfl

theorem mapPlace_bijective : Function.Bijective (mapPlace hs) := by
  refine Function.bijective_iff_has_inverse.2 ⟨mapPlace (symm_algebraMap hs), ?_, ?_⟩ <;>
    exact fun V => Subtype.ext (SetLike.ext fun x => by simp [mem_mapPlace])

def mapPic : Pic k F →+ Pic k F :=
  QuotientAddGroup.map _ _ (Finsupp.mapDomain.addMonoidHom (mapPlace hs)) <| by
    rw [AddSubgroup.closure_le]
    rintro D ⟨f, hf, hD⟩
    refine AddSubgroup.subset_closure ⟨s f, by simpa using hf, fun V t ht => ?_⟩
    obtain ⟨V, rfl⟩ := (mapPlace_bijective hs).2 V
    obtain ⟨t, rfl⟩ := s.surjective t
    have e : V.1.valuation.IsEquiv ((mapPlace hs V).1.valuation.comap s.toRingHom) :=
      Valuation.isEquiv_of_val_le_one fun x => by
        simp [ValuationSubring.valuation_le_one_iff, mem_mapPlace]
    have h := hD V t ⟨e.lt_one_iff_lt_one.2 ht.1,
      fun a ha => (e a t).2 (ht.2 (s a) (e.lt_one_iff_lt_one.1 ha))⟩
    rw [← map_zpow₀, e.eq_iff, map_zpow₀] at h
    rwa [Finsupp.mapDomain.addMonoidHom_apply,
      Finsupp.mapDomain_apply_of_injective (mapPlace_bijective hs).1]

def mapTorsion : To k F →+ To k F :=
  .mk' (fun x => ⟨mapPic hs x, (mapPic hs).isOfFinAddOrder x.2⟩)
    fun _ _ => Subtype.ext (map_add _ _ _)

theorem coe_mapTorsion {x : To k F} {E : Pl k F →₀ ℤ} (h : x.1 = E) :
    (mapTorsion hs x).1 = E.mapDomain (mapPlace hs) :=
  congrArg (mapPic hs) h

theorem pushforwardRel_symm_iff_mapTorsion {x y : To k F} : Ph s.symm.toRingHom x y ↔ y = mapTorsion hs x := by
  constructor
  · rintro ⟨E, r, hr, hx, hy⟩
    obtain rfl : r = mapPlace hs := funext fun V => Subtype.ext (hr V)
    exact Subtype.ext (hy.trans (coe_mapTorsion hs hx).symm)
  · rintro rfl
    obtain ⟨E, hE⟩ := QuotientAddGroup.mk_surjective x.1
    exact ⟨E, mapPlace hs, fun _ => rfl, hE.symm, coe_mapTorsion hs hE.symm⟩

end Action

section galois
variable {k : Type} [Field k] {X : Fam k} {g g' : RingAut k} {u u' : X.T →+ X.T}

theorem automorphism_over_unique {i : Fin X.r} {s s' : RingAut (X.F i)} (h : X.Ov i g s) (h' : X.Ov i g s') :
    s = s' := by
  ext x
  have hx : x ∈ IntermediateField.adjoin k (X.J i : Set (X.F i)) := by simp [(X.gen i).1]
  refine RingHom.eqOn_field_closure (f := s.toRingHom) (g := s'.toRingHom) ?_ hx
  rintro z (⟨c, rfl⟩ | hz)
  exacts [(h.1 c).trans (h'.1 c).symm, (h.2 z hz).trans (h'.2 z hz).symm]

theorem ph_symm_of_galoisAction (h : X.Ga g u) {i : Fin X.r} {s : RingAut (X.F i)} (hs : X.Ov i g s) (x : X.T) :
    Ph s.symm.toRingHom (x i) (u x i) := by
  obtain ⟨s', hk, hJ, hu⟩ := h.2 i
  obtain rfl : s = s' := automorphism_over_unique hs ⟨hk, hJ⟩
  exact hu x

theorem galoisAction_torsion_unique (h : X.Ga g u) (h' : X.Ga g u') : u = u' := by
  refine AddMonoidHom.ext fun x => funext fun i => ?_
  obtain ⟨s, hk, hJ, hu⟩ := h.2 i
  rw [(Action.pushforwardRel_symm_iff_mapTorsion hk).1 (hu x), (Action.pushforwardRel_symm_iff_mapTorsion hk).1 (ph_symm_of_galoisAction h' ⟨hk, hJ⟩ x)]

theorem exists_galoisAction_torsion (hA : ∀ c ∈ X.A, g c = c) (h : ∀ i, ∃ s, X.Ov i g s) : ∃ u, X.Ga g u := by
  choose s hs using h
  exact ⟨.mk' (fun x i => Action.mapTorsion (hs i).1 (x i))
      fun _ _ => funext fun _ => map_add _ _ _,
    hA, fun i => ⟨s i, (hs i).1, (hs i).2, fun _ => (Action.pushforwardRel_symm_iff_mapTorsion (hs i).1).2 rfl⟩⟩

theorem galoisAction_one₂ (X : Fam k) : X.Ga 1 (.id _) := by
  refine ⟨fun _ _ => rfl, fun i => ⟨1, fun _ => rfl, fun _ _ => rfl, fun x => ?_⟩⟩
  obtain ⟨E, hE⟩ := QuotientAddGroup.mk_surjective (x i).1
  exact ⟨E, id, fun _ => rfl, hE.symm, by rw [Finsupp.mapDomain_id]; exact hE.symm⟩

theorem galoisAction_mul₂ (h : X.Ga g u) (h' : X.Ga g' u') : X.Ga (g * g') (u.comp u') := by
  refine ⟨fun c hc => (congrArg g (h'.1 c hc)).trans (h.1 c hc), fun i => ?_⟩
  obtain ⟨s, hk, hJ, hu⟩ := h.2 i
  obtain ⟨s', hk', hJ', hu'⟩ := h'.2 i
  refine ⟨s * s', fun c => (congrArg s (hk' c)).trans (hk _),
    fun z hz => (congrArg s (hJ' z hz)).trans (hJ z hz), fun x => ?_⟩
  obtain ⟨E, r, hr, hx, hy⟩ := hu' x
  refine ⟨E, Action.mapPlace hk ∘ r,
    fun V => congrArg (ValuationSubring.comap · s.symm.toRingHom) (hr V), hx, ?_⟩
  rw [AddMonoidHom.comp_apply, (Action.pushforwardRel_symm_iff_mapTorsion hk).1 (hu _), Action.coe_mapTorsion hk hy,
    Finsupp.mapDomain_comp]

theorem exists_galoisAction_inv (h : X.Ga g u) : ∃ u', X.Ga g⁻¹ u' := by
  refine exists_galoisAction_torsion (fun c hc => g.symm_apply_eq.2 (h.1 c hc).symm) fun i => ?_
  obtain ⟨s, hk, hJ, -⟩ := h.2 i
  exact ⟨s.symm, Action.symm_algebraMap hk, fun z hz => s.symm_apply_eq.2 (hJ z hz).symm⟩

end galois

variable {l : ℕ} [Fact l.Prime] {w w' w'' : ℕ}

theorem Action.exists_fraction (c : ℚ_[l]) : ∃ n m : ℕ, ‖c - m • ((l : ℚ_[l]) ^ n)⁻¹‖ ≤ 1 := by
  have hl : l.Prime := Fact.out
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖c‖ (Nat.one_lt_cast.2 hl.one_lt)
  have h0 : (l : ℚ_[l]) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hl.ne_zero)
  obtain ⟨z, hz⟩ : ∃ z : ℤ_[l], (z : ℚ_[l]) = l ^ n * c :=
    ⟨⟨_, by simpa using inv_mul_le_one_of_le₀ hn.le (by positivity)⟩, rfl⟩
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.1 (z.appr_spec n)
  have hd' : (l : ℚ_[l]) ^ n * c - z.appr n = l ^ n * d := by
    simpa [hz] using congrArg ((↑) : ℤ_[l] → ℚ_[l]) hd
  refine ⟨n, z.appr n, le_trans (congrArg norm ?_).le d.2⟩
  rw [nsmul_eq_mul]
  field_simp
  linear_combination hd'

section lift
variable {T : Type*} [AddCommGroup T] {b : (Fin w' → ℚ_[l]) →+ T}

theorem Action.eq_iff_norm (hker : ∀ v, b v = 0 ↔ ∀ i, ‖v i‖ ≤ 1) {x y : Fin w' → ℚ_[l]} :
    b x = b y ↔ ‖x - y‖ ≤ 1 := by
  rw [← sub_eq_zero, ← map_sub, hker, pi_norm_le_iff_of_nonneg zero_le_one]

theorem linear_lift_unique (hker : ∀ v, b v = 0 ↔ ∀ i, ‖v i‖ ≤ 1)
    {M M' : (Fin w → ℚ_[l]) →ₗ[ℚ_[l]] Fin w' → ℚ_[l]} (h : ∀ v, b (M v) = b (M' v)) : M = M' := by
  refine LinearMap.ext fun v => by_contra fun hv => ?_
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm ℚ_[l] (1 / ‖M v - M' v‖)
  have hle := (Action.eq_iff_norm hker).1 (h (c • v))
  rw [map_smul, map_smul, ← smul_sub, norm_smul] at hle
  exact hle.not_gt ((div_lt_iff₀ (norm_sub_pos_iff.2 hv)).1 hc)

theorem Action.exists_vector (hker : ∀ v, b v = 0 ↔ ∀ i, ‖v i‖ ≤ 1)
    (hrange : ∀ x (n : ℕ), l ^ n • x = 0 → x ∈ b.range) (f : ℚ_[l] →+ T)
    (hf : ∀ c, ‖c‖ ≤ 1 → f c = 0) : ∃ y, ∀ c, b (c • y) = f c := by
  have hl : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have hb (y) : b y = 0 ↔ ‖y‖ ≤ 1 := by rw [hker, pi_norm_le_iff_of_nonneg zero_le_one]
  let C (n : ℕ) := {y | b (((l : ℚ_[l]) ^ n)⁻¹ • y) = f ((l : ℚ_[l]) ^ n)⁻¹}
  have hC : C 0 = Metric.closedBall 0 1 := by ext; simp [C, hf 1 norm_one.le, hb]
  have hex (n : ℕ) : ∃ z, b z = f ((l : ℚ_[l]) ^ n)⁻¹ :=
    hrange _ n (by rw [← map_nsmul, hf]; rw [nsmul_eq_mul, Nat.cast_pow,
      mul_inv_cancel₀ (pow_ne_zero n hl), norm_one])
  choose z hz using hex
  have hmul {n y} (hy : y ∈ C n) (m : ℕ) :
      b ((m • ((l : ℚ_[l]) ^ n)⁻¹) • y) = f (m • ((l : ℚ_[l]) ^ n)⁻¹) := by
    rw [smul_assoc, map_nsmul, map_nsmul]
    exact congrArg _ hy
  obtain ⟨y, hy⟩ : (⋂ n, C n).Nonempty := by
    refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C (fun n y hy => ?_)
      (fun n => ⟨(l : ℚ_[l]) ^ n • z n, ?_⟩) (hC ▸ isCompact_closedBall _ _) fun n => ?_
    · have h := hmul hy l
      rwa [nsmul_eq_mul, pow_succ', mul_inv, mul_inv_cancel_left₀ hl] at h
    · exact (congrArg b (inv_smul_smul₀ (pow_ne_zero n hl) _)).trans (hz n)
    · simp only [C, ← hz, Action.eq_iff_norm hker]
      exact isClosed_le (by fun_prop) continuous_const
  rw [Set.mem_iInter] at hy
  refine ⟨y, fun c => ?_⟩
  obtain ⟨n, m, hc⟩ := Action.exists_fraction c
  have hy0 : ‖y‖ ≤ 1 := by simpa [hC] using hy 0
  rw [sub_eq_zero.1 ((map_sub f _ _).symm.trans (hf _ hc)), ← hmul (hy n), Action.eq_iff_norm hker,
    ← sub_smul, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans hy0

theorem exists_linear_lift (hker : ∀ v, b v = 0 ↔ ∀ i, ‖v i‖ ≤ 1)
    (hrange : ∀ x (n : ℕ), l ^ n • x = 0 → x ∈ b.range) (f : (Fin w → ℚ_[l]) →+ T)
    (hf : ∀ v, (∀ i, ‖v i‖ ≤ 1) → f v = 0) :
    ∃ M : (Fin w → ℚ_[l]) →ₗ[ℚ_[l]] Fin w' → ℚ_[l], ∀ v, b (M v) = f v := by
  have h (j : Fin w) : ∃ y, ∀ c : ℚ_[l], b (c • y) = f (Pi.single j c) :=
    Action.exists_vector hker hrange (f.comp (AddMonoidHom.single (fun _ => ℚ_[l]) j))
      fun c hc => hf _ fun i => by by_cases h : i = j <;> simp [h, hc]
  choose y hy using h
  refine ⟨Fintype.linearCombination ℚ_[l] y, fun v => ?_⟩
  simp only [Fintype.linearCombination_apply, map_sum, hy]
  rw [← map_sum, Finset.univ_sum_single]

end lift

variable {k : Type} [Field k] {X Y Z : Fam k} {b : (Fin w → ℚ_[l]) →+ X.T}
  {b' : (Fin w' → ℚ_[l]) →+ Y.T} {b'' : (Fin w'' → ℚ_[l]) →+ Z.T} {φ φ' : X.T →+ Y.T}
  {M M' : (Fin w → ℚ_[l]) →ₗ[ℚ_[l]] Fin w' → ℚ_[l]}

theorem exists_on (hb : Fam.Bs b) (hb' : Fam.Bs b') (φ : X.T →+ Y.T) : ∃ M, Fam.On b b' φ M :=
  exists_linear_lift hb'.1 hb'.2 (φ.comp b) fun v hv => by
    rw [AddMonoidHom.comp_apply, (hb.1 v).2 hv, map_zero]

theorem on_unique (hb' : Fam.Bs b') (h : Fam.On b b' φ M) (h' : Fam.On b b' φ M') : M = M' :=
  linear_lift_unique hb'.1 fun v => (h v).trans (h' v).symm

theorem on_zero : Fam.On b b' 0 0 := fun _ => map_zero b'

theorem on_add (h : Fam.On b b' φ M) (h' : Fam.On b b' φ' M') : Fam.On b b' (φ + φ') (M + M') :=
  fun v => by rw [LinearMap.add_apply, map_add, h, h', AddMonoidHom.add_apply]

theorem on_id : Fam.On b b (.id _) .id := fun _ => rfl

theorem on_comp {ψ : Y.T →+ Z.T} {N : (Fin w' → ℚ_[l]) →ₗ[ℚ_[l]] Fin w'' → ℚ_[l]}
    (h' : Fam.On b' b'' ψ N) (h : Fam.On b b' φ M) : Fam.On b b'' (ψ.comp φ) (N ∘ₗ M) :=
  fun v => (h' (M v)).trans (congrArg ψ (h v))

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Jacobians
