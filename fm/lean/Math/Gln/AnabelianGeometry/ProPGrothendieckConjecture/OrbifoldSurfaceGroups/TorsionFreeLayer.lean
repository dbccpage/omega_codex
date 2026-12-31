import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.StatementsOrderKernel
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.Reflexivity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.FunctionFields

noncomputable section
namespace ProPGrothendieck.OrbifoldSurfaceGroup
open Multiplicative ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MeasureValuedCocycles (Pf ArithmeticCharacterCondition map_apply_ofAdd_eq_conj_of_one)
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {B D E W : Type} [Group B] [TopologicalSpace B] [Pf B] [Group D] [TopologicalSpace D] [Pf D] [Group E] [TopologicalSpace E] [Pf E]
  [Nonempty W] {χ : B →* ℤ_[p]ˣ} {j : D →ₜ* E} {π : E →ₜ* B} {m : Fin n → Multiplicative ℤ_[p] →ₜ* D} {a : Fin n → ℤ_[p]} {L : W → Lo p n} {f : ∀ w, (L w).E →ₜ* E}
set_option linter.unusedSectionVars false
theorem isProfiniteGroup_of_isOpen (O : Subgroup D) (o : IsOpen (O : Set D)) : Pf O := by
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen o).isCompact
  exact {}
theorem padicHom_mem_of_isClosed_of_one_mem (c : Multiplicative ℤ_[p] →ₜ* D) (K : Subgroup D) (k : IsClosed (K : Set D)) (h : c (ofAdd 1) ∈ K) (t : ℤ_[p]) : c (ofAdd t) ∈ K :=
  PadicInt.denseRange_natCast.induction_on (p := fun t => c (ofAdd t) ∈ K) t (k.preimage (c.continuous_toFun.comp continuous_ofAdd)) fun r => by
    rw [← nsmul_one, ofAdd_nsmul, map_pow]; exact pow_mem h r
theorem isOfFinOrder_padicHom_of_forall_dvd (c : Multiplicative ℤ_[p] →ₜ* D) {s : ℤ_[p]} (s0 : s ≠ 0) (h : ∀ t, s ∣ t → c (ofAdd t) = 1) (t : ℤ_[p]) : IsOfFinOrder (c (ofAdd t)) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ s.valuation, pow_pos (Fact.out : p.Prime).pos _, by
    rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, Nat.cast_pow]
    refine h _ (Dvd.dvd.mul_right ?_ _)
    conv_lhs => rw [PadicInt.unitCoeff_spec s0]
    exact Units.mul_left_dvd.2 dvd_rfl⟩
theorem exists_fin_embedding_mem_range_iff {k : ℕ} (P : Fin k → Prop) : ∃ (l : ℕ) (s : Fin l ↪ Fin k), ∀ b, b ∈ Set.range s ↔ P b := by
  classical
  exact ⟨_, ((Finset.univ.filter P).orderEmbOfFin rfl).toEmbedding, fun b => (Set.ext_iff.1 (Finset.range_orderEmbOfFin _ rfl) b).trans (by simp)⟩
theorem isCuspPowerQuotient_zero_of_bijective {g k : ℕ} (S : ProPSurfaceGroup p g k D) (β : D →ₜ* E) (h : Function.Bijective β) : IsCuspPowerQuotient S β 0 := ⟨h.2, by
  have : Subgroup.normalClosure (Set.range fun i => S.c i (ofAdd ((0 : Fin k → ℤ_[p]) i))) = ⊥ := eq_bot_iff.2 (Subgroup.normalClosure_le_normal (by rintro _ ⟨i, rfl⟩; simp))
  rw [this, (MonoidHom.ker_eq_bot_iff _).2 h.1]; simp⟩
theorem cuspExponent_of_isConj_units (fl : OrbifoldQuotientLemma1) (eu : SurfaceMarkingGenusComparison) (eo : TwoSurfaceGroupsLemma) (cu : HyperbolicSurfaceCuspLemma) {g k : ℕ} (S : ProPSurfaceGroup p g k D) (hy : 2 < 2 * g + k) (β : D →ₜ* D) (h : Function.Bijective β) (τ : Fin k → Fin k) (u : Fin k → ℤ_[p]ˣ)
    (c : ∀ b, IsConj (S.c (τ b) (ofAdd (u b : ℤ_[p]))) (β (S.c b (ofAdd 1)))) (b₀ : Fin k) : S.HasCuspExponent β (u b₀) := by
  have ti : τ.Injective := fun b b' e => by
    obtain ⟨q, hq⟩ := isConj_iff.1 (c b)
    obtain ⟨r, hr⟩ := isConj_iff.1 (c b')
    have := map_apply_ofAdd_eq_conj_of_one _ _ β.toMonoidHom β.continuous_toFun _ q hq.symm ((u b)⁻¹ * u b' : ℤ_[p]ˣ)
    rw [← Units.val_mul, mul_inv_cancel_left, e] at this
    obtain ⟨y, hy'⟩ := h.2 (r * q⁻¹)
    refine (((cu p g k D S hy).2.2 b').2.2 b ((u b)⁻¹ * u b') (isConj_iff.2 ⟨y, h.1 ?_⟩)).1
    rw [map_mul β, map_mul β, map_inv β, hy', show β (S.c b _) = _ from this, ← hr]; group
  let σ := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 ti)
  have c' : ∀ i, IsConj (S.c i (ofAdd (u (σ.symm i) : ℤ_[p]))) (β (S.c (σ.symm i) (ofAdd 1))) := fun i => by
    have := c (σ.symm i)
    rwa [show τ (σ.symm i) = i from σ.apply_symm_apply i] at this
  have no : ∀ i, i ∉ Set.range σ.symm.toEmbedding → β (S.c i (ofAdd 1)) = 1 := fun i n => absurd (σ.symm.surjective i) n
  obtain ⟨T, -, -, hT⟩ := fl p g k D D S β 0 k σ.symm.toEmbedding (isCuspPowerQuotient_zero_of_bijective S β h) (fun _ => rfl) no
  have e : ∀ b, (u b : ℤ_[p]) = u b₀ := fun b => by simpa using (eu p g g k D T S).2 _ (fun i => (c' i).trans (hT i).symm) (σ b) (σ b₀)
  refine ⟨fun b => ⟨τ b, e b ▸ c b⟩, fun l l' h1 h2 => ?_⟩
  obtain rfl | g0 := g.eq_zero_or_pos
  · simp [ProPSurfaceGroup.om]
  obtain ⟨v, hv⟩ := eo p g k k D D S S β
  obtain ⟨v1, -, v2⟩ := hv fun b => by
    obtain ⟨q, hq⟩ := isConj_iff.1 (c b)
    rw [← hq]
    exact (Subgroup.is_normal_topologicalClosure _).conj_mem _ (padicHom_mem_of_isClosed_of_one_mem _ _ (Subgroup.isClosed_topologicalClosure _) (subset_closure (Subgroup.subset_normalClosure (Set.mem_range_self (f := fun i' => S.c i' (ofAdd 1)) (τ b)))) _) q
  rw [v1 l l' h1 h2, v2 _ σ.symm.toEmbedding b₀.pos g0 (fun i => e _ ▸ c' i) no]
theorem exists_Pr_layer_hom {w} (h : MapsCuspsToMarks χ j π m a (L w).N (f w)) : ∃ (φ : (L w).P →ₜ* D) (r : Fin n → D) (u : Fin n → ℤ_[p]ˣ), IsCuspPowerQuotient (L w).N.S φ a ∧ (∀ q, f w ((L w).N.j q) = j (φ q)) ∧
    ∀ i t, φ ((L w).N.S.c i (ofAdd t)) = r i * m i (ofAdd (u i * t)) * (r i)⁻¹ := by
  obtain ⟨φ, h1, h3, -, -, h2⟩ := h
  choose u hu using h2
  choose r hr using fun i => isConj_iff.1 (hu i)
  exact ⟨φ, r, u, h1, h3, fun i => map_apply_ofAdd_eq_conj_of_one _ _ φ.toMonoidHom φ.continuous_toFun _ _ (hr i).symm⟩
theorem eq_of_conj_m_eq_m (hT : OrbifoldQuotientLemma2) (h : HasEnoughLocalCurves χ j π m a L f) {i i' : Fin n} {y : D} {t t' : ℤ_[p]} (e : y * m i (ofAdd t) * y⁻¹ = m i' (ofAdd t')) (n1 : m i' (ofAdd t') ≠ 1) : i = i' ∧ ∃ s, y = m i s := by
  obtain ⟨w⟩ := ‹Nonempty W›
  obtain ⟨φ, r, u, h1, -, h2⟩ := exists_Pr_layer_hom (h.2.2.2.1 w)
  obtain ⟨q, hq⟩ := h1.1 (r i' * y * (r i)⁻¹)
  obtain ⟨rfl, s, hs⟩ := (hT p _ n _ D _ φ a h1 h.2.1 i.pos).2.2.2.1 i i' q (ofAdd (((u i)⁻¹ : ℤ_[p]ˣ) * t)) (ofAdd (((u i')⁻¹ : ℤ_[p]ˣ) * t')) (by
    rw [map_mul φ, map_mul φ, map_inv φ, hq, h2, h2, Units.mul_inv_cancel_left, Units.mul_inv_cancel_left, ← e]; group) (by
    rw [h2, Units.mul_inv_cancel_left]; simpa using n1)
  exact ⟨rfl, _, mul_left_cancel (mul_right_cancel (hq.symm.trans (hs.trans (h2 i s.toAdd))))⟩
theorem torsionFree_layer_surfaceGroup (sh : ProPSurfaceSubgroupLemma) (fl : OrbifoldQuotientLemma1) (hT : OrbifoldQuotientLemma2) (h : HasEnoughLocalCurves χ j π m a L f) (hn : 0 < n) (O : Subgroup D) [hO : O.Normal] [Pf O] (o : IsOpen (O : Set D)) (tf : IsTorsionFreeSubgroup O) :
    ∃ (g k : ℕ) (T : ProPSurfaceGroup p g k O) (I : Fin k → Fin n) (x : Fin k → D) (v : Fin k → ℤ_[p]), (∀ b, a (I b) = 0 ∧ v b ≠ 0 ∧ ∀ t, (T.c b (ofAdd t) : D) = x b * m (I b) (ofAdd (v b * t)) * (x b)⁻¹ ∧
      (m (I b) (ofAdd t) ∈ O ↔ v b ∣ t)) ∧ ∀ i y, a i = 0 → ∃ b, I b = i ∧ ∃ z ∈ O, ∃ s, y = z * x b * m i s := by
  classical
  obtain ⟨w⟩ := ‹Nonempty W›
  obtain ⟨φ, r, u, h1, -, h2⟩ := exists_Pr_layer_hom (h.2.2.2.1 w)
  have oV : IsOpen (O.comap φ.toMonoidHom : Set (L w).P) := o.preimage φ.continuous_toFun
  have := isProfiniteGroup_of_isOpen _ oV
  obtain ⟨⟨K, I, q, e, cs⟩, H⟩ := sh p _ n _ (L w).N.S _ (hT p _ n _ D _ φ a h1 h.2.1 hn).1 hn oV
  obtain ⟨⟨g, T, -, H1⟩, H2⟩ := H K I q e cs
  choose u' v' H1 using H1
  let ψ : O.comap φ.toMonoidHom →ₜ* O := ⟨φ.toMonoidHom.subgroupComap O, (φ.continuous_toFun.comp continuous_subtype_val).subtype_mk _⟩
  have H3 : ∀ b t, (T.c b (ofAdd t)).1 = ((v' b).1⁻¹ * q b) * (L w).N.S.c (I b) (ofAdd (p ^ e b * ((u' b)⁻¹ : ℤ_[p]ˣ) * t)) * ((v' b).1⁻¹ * q b)⁻¹ := fun b t => by
    let c : Multiplicative ℤ_[p] →ₜ* _ := (T.c b).comp ⟨(AddMonoidHom.mulLeft (u' b : ℤ_[p])).toMultiplicative, continuous_ofAdd.comp (continuous_const.mul continuous_toAdd)⟩
    have := map_apply_ofAdd_eq_conj_of_one c ((L w).N.S.c (I b)) (Subgroup.subtype _) continuous_subtype_val (p ^ e b) ((v' b).1⁻¹ * q b) (by
      show (T.c b (ofAdd (u' b * 1))).1 = _
      rw [mul_one, mul_inv_rev, mul_assoc _ (q b), mul_assoc _⁻¹, ← mul_assoc _ (q b)⁻¹, ← H1 b, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]; group) (((u' b)⁻¹ : ℤ_[p]ˣ) * t)
    rw [mul_assoc ((p : ℤ_[p]) ^ e b), ← this]
    exact congrArg (fun s => (T.c b (ofAdd s)).1) (Units.mul_inv_cancel_left _ _).symm
  have H4 : ∀ b t, (ψ (T.c b (ofAdd t))).1 = (φ ((v' b).1⁻¹ * q b) * r (I b)) * m (I b) (ofAdd (u (I b) * (p ^ e b * ((u' b)⁻¹ : ℤ_[p]ˣ)) * t)) * (φ ((v' b).1⁻¹ * q b) * r (I b))⁻¹ := fun b t => by
    show φ (T.c b _).1 = _
    rw [H3, map_mul φ, map_mul φ _ (_ : (L w).P), map_inv φ, h2, mul_assoc (u (I b) : ℤ_[p])]; group
  have k1 : ∀ b, a (I b) ≠ 0 → ψ (T.c b (ofAdd 1)) = 1 := fun b n => Subtype.ext (tf _ (ψ _).2 (by
    rw [H4]; exact (MulAut.conj _).toMonoidHom.isOfFinOrder (isOfFinOrder_padicHom_of_forall_dvd _ n (fun t => (h.2.2.1 _ t).2) _)))
  have mm : ∀ b t, m (I b) (ofAdd (u (I b) * t)) ∈ O ↔ (p : ℤ_[p]) ^ e b ∣ t := fun b t => by
    rw [← cs.1]
    show _ ↔ φ _ ∈ O
    rw [map_mul φ, map_mul φ, map_inv φ, h2, hO.mem_comm_iff, inv_mul_cancel_left, hO.mem_comm_iff, inv_mul_cancel_left]
  have dv : ∀ b, (p : ℤ_[p]) ^ e b ∣ a (I b) := fun b => (mm b _).1 ((h.2.2.1 _ _).2 (dvd_mul_left _ _) ▸ one_mem _)
  obtain ⟨k, s, hs⟩ := exists_fin_embedding_mem_range_iff fun b => a (I b) = 0
  refine (fl p g K _ O T ψ (fun b => if a (I b) = 0 then 0 else 1) k s ⟨φ.toMonoidHom.subgroupComap_surjective_of_surjective O h1.1, Set.Subset.antisymm (fun x hx => ?_)
    (closure_minimal (Subgroup.normalClosure_le_normal (N := ψ.toMonoidHom.ker) ?_) (isClosed_singleton.preimage ψ.continuous_toFun))⟩ (fun i => if_pos ((hs _).1 ⟨i, rfl⟩)) fun b n => k1 b (mt (hs b).2 n)).elim fun T' ⟨_, _, hT'⟩ => ?_
  rotate_right
  · choose y hy using fun b => isConj_iff.1 (hT' b).symm
    refine ⟨g, k, T', I ∘ s, fun b => y b * (φ ((v' (s b)).1⁻¹ * q (s b)) * r (I (s b))), fun b => u (I (s b)) * (p ^ e (s b) * ((u' (s b))⁻¹ : ℤ_[p]ˣ)), fun b => ⟨(hs _).1 ⟨b, rfl⟩,
      by simp [(Fact.out : p.Prime).ne_zero], fun t => ⟨?_, ?_⟩⟩, fun i z a0 => ?_⟩
    · refine map_apply_ofAdd_eq_conj_of_one _ _ O.subtype continuous_subtype_val _ _ ?_ t
      rw [← hy, Subgroup.coe_subtype, Subgroup.coe_mul, Subgroup.coe_mul, H4, mul_one]; simp [mul_assoc]
    · simpa using mm (s b) (((u (I (s b)))⁻¹ : ℤ_[p]ˣ) * t)
    · obtain ⟨z', hz⟩ := h1.1 (z * (r i)⁻¹)
      obtain ⟨b, ⟨rfl, v, hv, t, rfl⟩, -⟩ := cs.2 i z'
      obtain ⟨b, rfl⟩ := (hs b).2 a0
      refine ⟨b, rfl, φ (v * v' (s b)) * (y b).1⁻¹, mul_mem (mul_mem hv (v' _).2 : _ ∈ O.comap φ.toMonoidHom) (inv_mem (y b).2), ofAdd (u (I (s b)) * t.toAdd), ?_⟩
      rw [map_mul φ, show φ ((L w).N.S.c _ t) = _ from h2 _ t.toAdd, eq_mul_inv_iff_mul_eq] at hz
      simp only [← hz, map_mul φ, map_inv φ]; group
  · let N := (Subgroup.normalClosure (Set.range fun b => T.c b (ofAdd (if a (I b) = 0 then 0 else 1)))).topologicalClosure
    have : N.Normal := Subgroup.is_normal_topologicalClosure _
    refine (Subgroup.mem_map.1 (closure_minimal (t := N.map (Subgroup.subtype _)) (fun z hz => Subgroup.map_mono (Subgroup.normalClosure_le_normal ?_) (H2 a dv z hz))
      (continuous_subtype_val.isClosedMap _ (Subgroup.isClosed_topologicalClosure _)) (h1.2.le (show φ x.1 = 1 from congrArg Subtype.val hx)))).elim fun x' q => (Subtype.ext q.2 : x' = x) ▸ q.1
    rintro z ⟨b, hb⟩
    by_cases a0 : a (I b) = 0
    · rw [show z = 1 from Subtype.ext (by simp [hb, a0])]; exact one_mem _
    obtain ⟨c, hc⟩ := dv b
    rw [show z = v' b * T.c b (ofAdd (u' b * c)) * (v' b)⁻¹ from Subtype.ext (by
      rw [hb, hc, Subgroup.coe_mul, Subgroup.coe_mul, H3, mul_assoc ((p : ℤ_[p]) ^ e b), Units.inv_mul_cancel_left, Subgroup.coe_inv]; group)]
    exact this.conj_mem _ (padicHom_mem_of_isClosed_of_one_mem _ N (Subgroup.isClosed_topologicalClosure _) (subset_closure (Subgroup.subset_normalClosure ⟨b, by simp [a0]⟩)) _) _
  · rintro _ ⟨b, rfl⟩
    by_cases a0 : a (I b) = 0
    · show ψ (T.c b (ofAdd (if a (I b) = 0 then 0 else 1))) = 1
      rw [if_pos a0, ofAdd_zero, map_one, map_one]
    · show ψ (T.c b (ofAdd (if a (I b) = 0 then 0 else 1))) = 1
      rw [if_neg a0, k1 b a0]
theorem two_lt_two_mul_genus_add_of_notVirtuallyCommutative (hT : OrbifoldQuotientLemma2) (cu : HyperbolicSurfaceCuspLemma) {P F : Type} [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F] {g k l : ℕ} (S : ProPSurfaceGroup p g k P) (hy : 2 < 2 * g + k) (T : ProPSurfaceGroup p g l F) (φ : P →ₜ* F)
    (su : Function.Surjective φ) (ea : T.a = φ ∘ S.a) (eb : T.b = φ ∘ S.b) (ec : l = 0 → ∀ b, φ (S.c b (ofAdd 1)) = 1) (nv : NotVirtuallyCommutative F) : 2 < 2 * g + l := by
  obtain rfl | l0 := l.eq_zero_or_pos
  swap
  · exact (hT p g l F F T (.id F) 0 (isCuspPowerQuotient_zero_of_bijective T _ Function.bijective_id) nv l0).1
  by_contra no
  obtain ⟨x, -, y, -, n⟩ := nv ⊤
  have ce : ∀ z : F, (∀ s ∈ Set.range S.a ∪ Set.range S.b ∪ Set.range fun i => S.c i (ofAdd 1), Commute z (φ s)) → ∀ y, Commute z y := fun z h y => by
    obtain ⟨y, rfl⟩ := su y
    exact Dense.induction (P := fun y => Commute z (φ y)) (cu p g k P S hy).2.1 (fun y hy => by
      induction hy using Subgroup.closure_induction with
      | mem s m => exact h s m
      | one => simp
      | mul a b _ _ c d => rw [map_mul]; exact c.mul_right d
      | inv a _ c => rw [map_inv]; exact c.inv_right) (isClosed_eq (by fun_prop) (by fun_prop)) y
  have ab : ∀ i i', i = i' ∧ Commute (φ (S.a i)) (φ (S.b i)) := fun i i' => by
    obtain rfl : g = 1 := by have := i.2; omega
    have := T.one
    rw [ea, eb] at this
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact ⟨Subsingleton.elim _ _, commutatorElement_eq_one_iff_commute.1 (by simpa [rel, commutatorElement_def] using this)⟩
  refine n (ce x (fun s hs => (ce _ (fun s' hs' => ?_) x).symm) y)
  obtain (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩ := hs <;> obtain (⟨i', rfl⟩ | ⟨i', rfl⟩) | ⟨i', rfl⟩ := hs' <;> first | (simp [ec rfl]; done) | (obtain ⟨rfl, c⟩ := ab i i'; first | exact c | exact c.symm | rfl)
theorem Nv_of_isOpen_subgroup (h : NotVirtuallyCommutative D) (O : Subgroup D) (o : IsOpen (O : Set D)) : NotVirtuallyCommutative O := fun U => by
  obtain ⟨_, ⟨x, a, rfl⟩, _, ⟨y, b, rfl⟩, c⟩ := h ⟨U.toSubgroup.map O.subtype, o.isOpenMap_subtype_val _ U.isOpen⟩
  exact ⟨x, a, y, b, fun e => c (e.map O.subtype)⟩
theorem exists_conj_equiv_of_normal_range {F : Type} [Group F] [TopologicalSpace F] [Pf F] (ι : F →ₜ* E) (i : Function.Injective ι) (no : ι.toMonoidHom.range.Normal) (e : E) : ∃ σ : F ≃ₜ* F, ∀ q, ι (σ q) = e * ι q * e⁻¹ := by
  choose σ hσ using fun e q => no.conj_mem (ι q) ⟨q, rfl⟩ e
  replace hσ : ∀ e q, ι (σ e q) = e * ι q * e⁻¹ := hσ
  have c : ∀ e, Continuous (σ e) := fun e => (ι.continuous_toFun.isClosedEmbedding i).isEmbedding.continuous_iff.2 (by
    rw [show ι.toFun ∘ σ e = fun q => e * ι q * e⁻¹ from funext (hσ e)]; fun_prop)
  exact ⟨⟨⟨⟨σ e, σ e⁻¹, fun q => i (by rw [hσ, hσ]; group), fun q => i (by rw [hσ, hσ]; group)⟩, fun x y => i (by rw [map_mul, hσ, hσ, hσ, map_mul]; group)⟩, c e, c e⁻¹⟩, hσ e⟩
theorem Ob_conj_conjugate_mark_eq_scaled_mark (h : IsMarkedOrbifoldExtension χ j π m) (e : E) (x : D) (i : Fin n) : ∃ y, ∀ t, e * j (x * m i (ofAdd t) * x⁻¹) * e⁻¹ = j (y * m i (ofAdd (χ (π e) * t)) * y⁻¹) := by
  obtain ⟨y, hy⟩ := h.2.2.2 (e * j x) i
  rw [map_mul π, (h.2.2.1 _).2 ⟨x, rfl⟩, mul_one, map_mul j, map_mul j, map_inv j] at hy
  refine ⟨y, fun t => ?_⟩
  have := map_apply_ofAdd_eq_conj_of_one (m i) (j.comp (m i)) ((MulAut.conj (e * j x)).toMonoidHom.comp j.toMonoidHom) (show Continuous fun z => e * j x * j z * (e * j x)⁻¹ by fun_prop) _ _ hy t
  simp only [map_mul j, map_inv j]
  exact (by group : _ = e * j x * j (m i (ofAdd t)) * (e * j x)⁻¹).trans this
theorem exists_commute_pow_of_mem_Nm_of_isOfFinOrder {x e : E} (o : IsOfFinOrder x) (h : e ∈ ZpowersConjugatingElements x) : ∃ r > 0, Commute (e ^ r) x := by
  have : ∀ r : ℕ, e ^ r * x * (e ^ r)⁻¹ ∈ Subgroup.zpowers x := fun r => by
    induction r with
    | zero => simp
    | succ r i =>
      obtain ⟨z, hz⟩ := i
      rw [show e ^ (r + 1) * x * (e ^ (r + 1))⁻¹ = e * (e ^ r * x * (e ^ r)⁻¹) * e⁻¹ by group, ← hz, ← conj_zpow]
      exact zpow_mem h z
  obtain ⟨r, s, l, q⟩ := (show (Subgroup.zpowers x : Set E).Finite from o.finite_zpowers).exists_lt_map_eq_of_forall_mem this
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt l
  refine ⟨d + 1, d.succ_pos, mul_inv_eq_iff_eq_mul.1 (mul_left_cancel (a := e ^ r) (mul_right_cancel (b := (e ^ r)⁻¹) (Eq.trans ?_ q.symm)))⟩
  group
theorem conj_mul_padicHom_eq_conj (c : Multiplicative ℤ_[p] →ₜ* D) (x : D) (s t) : x * c s * c t * (x * c s)⁻¹ = x * c t * x⁻¹ := by
  rw [mul_assoc x, ← map_mul, mul_comm s, map_mul]; group
end ProPGrothendieck.OrbifoldSurfaceGroup
