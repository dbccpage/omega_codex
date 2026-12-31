import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part14

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion Finset
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord Dv LL dm IsRiemannGenus)
section
variable {k E : Type} [Field k] [Field E] [Algebra k E] (γ : E ≃ₐ[k] E) (l : ℕ)
def ouP (c : k) : E →ₗ[k] E := ∑ j ∈ range l, c ^ j • (γ ^ j).toLinearMap
theorem twistedTrace_apply₂ (c : k) (h : E) : ouP γ l c h = ∑ j ∈ range l, c ^ j • (γ ^ j) h := by simp [ouP, LinearMap.sum_apply]
theorem weight_one_eq_sum_range_pow_apply (h : E) : ouP γ l 1 h = ∑ j ∈ range l, (γ ^ j) h := by simp [twistedTrace_apply₂]
variable {γ l}
theorem smul_map_twistedTrace (e : γ ^ l = 1) {c : k} (hc : c ^ l = 1) (h : E) : c • γ (ouP γ l c h) = ouP γ l c h := by
  have := (sum_range_succ' (fun j => c ^ j • (γ ^ j) h) l).symm.trans (sum_range_succ _ l)
  simp only [e, hc, pow_zero] at this
  rw [twistedTrace_apply₂, map_sum, smul_sum]
  refine (sum_congr rfl fun j _ => ?_).trans (add_right_cancel this)
  rw [map_smul, smul_smul, ← pow_succ', pow_succ' γ, AlgEquiv.mul_apply]
theorem pred_pow_apply_of_stable {U : E → Prop} (s : ∀ h, U h → U (γ h)) (j : ℕ) {h : E} (u : U h) : U ((γ ^ j) h) := by
  induction j with
  | zero => exact u
  | succ j ih => rw [pow_succ', AlgEquiv.mul_apply]; exact s _ ih
theorem pow_apply_eq_pow_smul_of_eigenvector {c : k} {h : E} (e : γ h = c • h) (j : ℕ) : (γ ^ j) h = c ^ j • h := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_smul, e, smul_smul, pow_succ]
theorem geom_sum_eq_zero_of_pow_eq_one_of_ne_one {c : k} (hc : c ^ l = 1) (n : c ≠ 1) : ∑ j ∈ range l, c ^ j = 0 := by rw [geom_sum_eq n, hc, sub_self, zero_div]
theorem eq_zero_of_forall_twistedTrace_eq_zero {ω : k} (w : IsPrimitiveRoot ω l) (l0 : (l : k) ≠ 0) {h : E} (z : ∀ i ∈ range l, ouP γ l (ω ^ i) h = 0) : h = 0 := by
  have := sum_eq_zero z
  simp only [twistedTrace_apply₂] at this
  rw [sum_comm, sum_eq_single 0] at this
  · simpa [← Nat.cast_smul_eq_nsmul k, l0] using this
  · intro j hj n
    rw [← sum_smul, sum_congr rfl fun i _ => pow_right_comm ω i j, geom_sum_eq_zero_of_pow_eq_one_of_ne_one (by rw [pow_right_comm, w.pow_eq_one, one_pow]) (w.pow_ne_one_of_pos_of_lt n (mem_range.1 hj)), zero_smul]
  · intro n
    exact absurd (mem_range.2 (Nat.pos_of_ne_zero fun q => l0 (by rw [q, Nat.cast_zero]))) n
end
section
variable {k : Type} [Field k] [IsAlgClosed k] {Y T : Fn k}
theorem pullback_of_ord_preserving_of_pb (pb : CurvePullbackStatement) (m : CurveMapWithPlaces k Y.F T.F) (un : ∀ τ a, ord τ (m.ψ a) = ord (m.π τ) a) {d : Derivation k Y.F Y.F} {K d' K'} (kn : IsDivisorOfDualForm d K) (ex : DerivationExtends (d := d) m.ψ d' K') (h : Y.F) : m.ψ h ∈ LL K' ↔ h ∈ LL K := by
  choose u hu using fun V : Place k Y.F => C.exists_isUnif_thm V
  have e : ∀ τ, K' τ = K (m.π τ) := fun τ => by
    rw [(ex.2 τ _ (C.isUnif_of_ord τ ((un τ _).trans (C.ord_unif _ (hu _))))).2, (kn _ _ (hu _)).2, ex.1, un]
  refine or_congr (map_eq_zero _) ⟨fun q V => ?_, fun q τ => by rw [e, un]; exact q _⟩
  obtain ⟨τ, rfl⟩ := ((pb k Y T).2 m u hu).1 V
  rw [← e, ← un]; exact q τ
theorem ord_preserving_of_comp_ord_preserving (pb : CurvePullbackStatement) {Z : Fn k} (m : CurveMapWithPlaces k Y.F Z.F) (n : CurveMapWithPlaces k Z.F T.F) (un : ∀ τ a, ord τ (n.ψ (m.ψ a)) = ord (m.π (n.π τ)) a) :
    (∀ τ a, ord τ (m.ψ a) = ord (m.π τ) a) ∧ ∀ τ a, ord τ (n.ψ a) = ord (n.π τ) a := by
  choose u hu using fun V : Place k Y.F => C.exists_isUnif_thm V
  choose w hw using fun V : Place k Z.F => C.exists_isUnif_thm V
  obtain ⟨s, -, pe, -⟩ := (pb k Z T).2 n w hw
  have b : ∀ τ a, ord τ (n.ψ a) = ord (n.π τ) a := fun τ a => by
    have := (un τ _).trans (C.ord_unif _ (hu _))
    rw [(pe τ _).2] at this
    rw [(pe τ a).2, Int.eq_one_of_mul_eq_one_left (pe τ a).1.le this, mul_one]
  refine ⟨fun σ a => ?_, b⟩
  obtain ⟨τ, rfl⟩ := s σ
  rw [← b, un]
end
theorem ou_of_hs_rk_pb_km (hs : HS) (rk : RiemannRochWithForms) (pb : CurvePullbackStatement) (km : LevelCoveringStatement) : OrdinaryRootCyclicCovering := by
  intro p _ k _ _ _ Y d x dx g t K hg ty kn Z T φ ψ d' K' d'' K'' γ l g' y hl l0 hg' e1 e2 fu gl fx oy
  obtain ⟨m, rfl⟩ := (pb k Y Z).1 φ
  obtain ⟨n, rfl⟩ := (pb k Z T).1 ψ
  obtain ⟨c, hc⟩ := (pb k Z Z).1 γ
  obtain ⟨u1, u2⟩ := ord_preserving_of_comp_ord_preserving pb m n (km k Y T ⟨n.ψ.comp m.ψ, fun τ => m.π (n.π τ), fun τ a => (n.ov τ _).trans (m.ov _ a)⟩ l l0 fu).2.2.1
  have dx' : d' (m.ψ x) = 1 := by rw [e1.1, dx, map_one]
  obtain ⟨⟨t', ty'⟩, -, -, H, -⟩ := hs p k Z d' _ dx'
  have f0 : ∀ a, γ (m.ψ a) = m.ψ a := fun a => (fx _).2 ⟨a, rfl⟩
  have dγ : ∀ a, d' (γ a) = γ (d' a) := fun a => by simpa [f0, dx'] using (H Z.F).2 γ d' a
  have dj : ∀ (j : ℕ) a, d' ((γ ^ j) a) = (γ ^ j) (d' a) := fun j a => by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', AlgEquiv.mul_apply, dγ, ih, AlgEquiv.mul_apply]
  have cγ : ∀ a, c.ψ a = γ a := fun a => by rw [hc]; rfl
  have sγ : ∀ h, h ∈ C.RiemannRochSubmodule₅ K' → γ h ∈ C.RiemannRochSubmodule₅ K' := fun h q => (C.mem_riemannRochSpace _ _).2 (cγ h ▸ (pullback_of_ord_preserving_of_pb pb c (fun τ a => by
    rw [cγ]; exact ord_apply_eq_of_mem_iff γ.toRingEquiv _ _ (fun b => (cγ b ▸ c.ov τ b :)) a) e1.2 ⟨fun a => by rw [cγ, cγ, dγ], e1.2⟩ h).2 ((C.mem_riemannRochSpace _ _).1 q))
  have sP : ∀ (e : k) h, h ∈ C.RiemannRochSubmodule₅ K' → ouP γ l e h ∈ C.RiemannRochSubmodule₅ K' := fun e h q => by
    rw [twistedTrace_apply₂]; exact sum_mem fun j _ => Submodule.smul_mem _ _ (pred_pow_apply_of_stable (U := (· ∈ C.RiemannRochSubmodule₅ K')) sγ j q)
  have p1 := pullback_of_ord_preserving_of_pb pb m u1 kn e1
  have p2 := pullback_of_ord_preserving_of_pb pb n u2 e1.2 e2
  have ny : γ y ≠ y := fun q => ((fx y).1 q).elim fun a e => oy.1 ⟨a, congrArg n.ψ e⟩
  have y0 : y ≠ 0 := fun q => ny (by rw [q, map_zero])
  have yl : (γ y / y) ^ l = 1 := by
    obtain ⟨a, e⟩ := oy.2.1
    have : m.ψ a = y ^ l := n.ψ.injective (e.trans (map_pow n.ψ y l).symm)
    rw [div_pow, ← map_pow, ← this, f0, this, div_self (pow_ne_zero _ y0)]
  obtain ⟨ζ, hζ⟩ := C.const_of_regular (k := k) (f := γ y / y) fun V => by
    have h := C.ord_pow V (γ y / y) l
    rw [yl, C.ord_one] at h
    exact ((mul_eq_zero.1 h.symm).resolve_left (by exact_mod_cast hl.ne_zero)).ge
  have gy : γ y = ζ • y := by rw [Algebra.smul_def, ← hζ, div_mul_cancel₀ _ y0]
  have z1 : ζ ≠ 1 := fun q => ny (by rw [gy, q, one_smul])
  have zl : ζ ^ l = 1 := (algebraMap k Z.F).injective (by rw [map_pow, ← hζ, yl, map_one])
  have := Fact.mk hl
  have pr : IsPrimitiveRoot ζ l := orderOf_eq_prime zl z1 ▸ IsPrimitiveRoot.orderOf ζ
  refine ⟨?_, fun f hf => eq_zero_of_forall_twistedTrace_eq_zero (γ := γ) pr.inv l0 fun i hi => ?_, fun h hh ⟨a, e⟩ => ⟨m.ψ a * y, ?_⟩⟩
  · have r1 := rk p k Y d x dx g t K hg ty kn 0
    have r2 := rk p k Z d' _ dx' g' t' K' hg' ty' e1.2 0
    rw [sub_zero, C.riemannRochDim_zero, C.deg_zero, C.riemannRochDim_eq_finrank] at r1 r2
    have := C.finiteDimensional_riemannRochSpace₂ K'
    have r := LinearMap.finrank_range_add_finrank_ker ((ouP γ l (1 : k)).domRestrict (C.RiemannRochSubmodule₅ K'))
    have a1 : (C.RiemannRochSubmodule₅ K').map (ouP γ l (1 : k)) = (C.RiemannRochSubmodule₅ K).map m.ψ.toLinearMap := le_antisymm (by
      rintro _ ⟨h, q, rfl⟩
      obtain ⟨a, e⟩ := (fx _).1 ((one_smul k _).symm.trans (smul_map_twistedTrace gl (one_pow l) h))
      exact ⟨a, (C.mem_riemannRochSpace _ _).2 ((p1 a).1 ((C.mem_riemannRochSpace _ _).1 ((show m.ψ a = _ from e) ▸ sP 1 h q))), e⟩) (by
      rintro _ ⟨a, q, rfl⟩
      refine ⟨(l : k)⁻¹ • m.ψ a, Submodule.smul_mem _ _ ((C.mem_riemannRochSpace _ _).2 ((p1 a).2 ((C.mem_riemannRochSpace _ _).1 q))), ?_⟩
      rw [map_smul, weight_one_eq_sum_range_pow_apply, sum_congr rfl fun j _ => pow_apply_eq_pow_smul_of_eigenvector ((f0 a).trans (one_smul k _).symm) j]
      simp [← Nat.cast_smul_eq_nsmul k, l0])
    have a2 : TraceZeroRegularForms K' γ l = (C.RiemannRochSubmodule₅ K' ⊓ LinearMap.ker (ouP γ l (1 : k)) : Submodule k Z.F) := Set.ext fun h => and_congr (C.mem_riemannRochSpace _ _).symm (by rw [← weight_one_eq_sum_range_pow_apply]; rfl)
    rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, a1,
      ← (Submodule.equivMapOfInjective _ m.ψ.injective _).finrank_eq] at r
    rw [dm, a2, Submodule.span_eq]
    omega
  · rcases Nat.eq_zero_or_pos i with rfl | i0
    · rw [pow_zero, weight_one_eq_sum_range_pow_apply]; exact hf.2
    have dP : d' (ouP γ l (ζ⁻¹ ^ i) f) = ouP γ l (ζ⁻¹ ^ i) (d' f) := by
      rw [twistedTrace_apply₂, twistedTrace_apply₂, map_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [Derivation.map_smul, dj]
    have q := smul_map_twistedTrace gl (c := ζ⁻¹ ^ i) (by rw [pow_right_comm, inv_pow, zl, inv_one, one_pow]) (d' f)
    obtain ⟨a, e⟩ := (fx (ouP γ l (ζ⁻¹ ^ i) (d' f) / y ^ i)).1 (by
      rw [map_div₀, map_pow, gy, smul_pow]
      conv_rhs => rw [← q]
      rw [Algebra.smul_def, Algebra.smul_def, inv_pow, map_inv₀]
      ring)
    have := oy.2.2 i (n.ψ (ouP γ l (ζ⁻¹ ^ i) f)) (Nat.not_dvd_of_pos_of_lt i0 (mem_range.1 hi))
    rw [e2.1, dP] at this
    exact (map_eq_zero _).1 (this ((p2 _).2 ((C.mem_riemannRochSpace _ _).1 (sP _ _ ((C.mem_riemannRochSpace _ _).2 hf.1)))) ⟨a, (congrArg n.ψ e).trans (by rw [map_div₀, map_pow])⟩)
  · have e' : n.ψ (m.ψ a * y) = h := by rw [map_mul, show n.ψ (m.ψ a) = _ from e, div_mul_cancel₀ _ ((map_ne_zero _).2 y0)]
    refine ⟨⟨(p2 _).1 (e' ▸ hh), ?_⟩, e'⟩
    rw [sum_congr rfl fun j _ => pow_apply_eq_pow_smul_of_eigenvector (c := ζ) (by rw [map_mul, f0, gy, mul_smul_comm]) j, ← sum_smul, geom_sum_eq_zero_of_pow_eq_one_of_ne_one zl z1, zero_smul]
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
