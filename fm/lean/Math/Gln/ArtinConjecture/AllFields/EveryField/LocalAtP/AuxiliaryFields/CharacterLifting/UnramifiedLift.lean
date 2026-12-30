import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.StableLevel.OrderLines
import Gln.ArtinConjecture.AllFields.Monodromy.AmpleLevels
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.AuxiliaryFields.CharacterLifting
open ArtinSoluble Fld BaseChange₃ BaseChange₃.LocalLines RankInduction₂.StableLevel PadicInt
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {𝒬 : Set (Place p)} {M : ℕ}

theorem red_eq_zero {x : ℤ_[p]} : toZMod x = 0 ↔ ↑p ∣ x := by
  rw [← Ideal.mem_span_singleton, ← maximalIdeal_eq_span_p, ← ker_toZMod]; rfl
theorem redPow_eq_zero {x : ℤ_[p]} : toZModPow M x = 0 ↔ (p : ℤ_[p]) ^ M ∣ x := by
  rw [← Ideal.mem_span_singleton, ← ker_toZModPow]; rfl

theorem continuous_red : Continuous (toZMod (p := p)) := IsLocallyConstant.continuous <| (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
  filter_upwards [Metric.ball_mem_nhds x one_pos] with y h
  rw [← sub_eq_zero, ← map_sub, red_eq_zero, ← norm_lt_one_iff_dvd]; exact mem_ball_iff_norm.1 h

theorem exists_all {n : ℕ} (l : n < p) (c : Fin n → F.G → ZMod p) (h : ∀ i, c i ∈ S.homs (ZMod p) ∧ ∃ g, F.ε g = 1 ∧ c i g ≠ 0) :
    ∃ g, F.ε g = 1 ∧ ∀ i, c i g ≠ 0 := by
  induction n with
  | zero => exact ⟨1, map_one _, (·.elim0)⟩
  | succ n ih =>
    obtain ⟨g, e, hg⟩ := ih (by omega) (c ·.succ) (h ·.succ)
    obtain ⟨x, e', hx⟩ := (h 0).2
    obtain ⟨t, ht⟩ := not_forall.1 fun s : Function.Surjective (fun i => -c i x / c i g) => l.not_ge (by simpa using Fintype.card_le_of_surjective _ s)
    refine ⟨x * g ^ t.val, by rw [map_mul, map_pow, e, e', one_pow, one_mul], fun i z => ?_⟩
    rw [(h i).1.1, hom_pow (h i).1, ZMod.natCast_zmod_val] at z
    have : c i g = 0 := by_contra fun ne => ht ⟨i, (div_eq_iff ne).2 (by linear_combination -z)⟩
    cases i using Fin.cases with
    | zero => exact hx (by simpa [this] using z)
    | succ i => exact hg i this

theorem exists_near (hS : S.Ample) (d : S.IsDeep) {x : F.G → ℤ_[p]} (cont : Continuous x) (unr : ∀ (w : Place p) (g : F.G), ↑g ∈ w.I → x g = 0)
    (triv : ∀ w ∈ pPlaces p, Van x w) (add : ∀ g h, (p : ℤ_[p]) ^ M ∣ x (g * h) - (x g + x h)) :
    ∃ ψ ∈ S.homs ℤ_[p], ∀ g, (p : ℤ_[p]) ^ M ∣ x g - ψ g := by
  induction M with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ M ih =>
    obtain ⟨ψ, m, H⟩ := ih fun g h => (pow_dvd_pow _ M.le_succ).trans (add g h)
    choose δ e using H
    have k := S.mem_homs_padic.1 m
    have ne : (p : ℤ_[p]) ^ M ≠ 0 := NeZero.ne _
    have z {g} (a : x g = 0) (b : ψ g = 0) : bar δ g = 0 := by
      rw [bar, show δ g = 0 from mul_left_cancel₀ ne (by simp [← e, a, b]), map_zero]
    have c : Continuous δ := ((continuous_const_mul _).isClosedEmbedding (mul_right_injective₀ ne)).continuous_iff.2 ((cont.sub k.2.1).congr e)
    obtain ⟨η, n, E⟩ := hS.exists_lift (ψ := bar δ) (S.mem_homs_zmod.2 ⟨fun g h => by
        rw [← sub_eq_zero, bar, bar, bar, ← map_add, ← map_sub, red_eq_zero, ← mul_dvd_mul_iff_left ne, ← pow_succ]
        exact (add g h).trans (dvd_of_eq (by linear_combination e (g * h) - e g - e h + k.1 g h)),
      continuous_red.comp c, fun w n g i => z (unr w g i) (k.2.2 w n g i)⟩) fun w s n g i o => z (triv w ((d w s).resolve_right n) g i) (by
        obtain ⟨f, e⟩ := exists_factor ⟨_, loc_mem_Lc m w⟩
        exact (e ⟨g, i, g.2⟩).symm.trans (congrArg Multiplicative.toAdd (f.toMonoidHom.isOfFinOrder o).eq_one'))
    refine ⟨ψ + (p : ℤ_[p]) ^ M • η, add_mem m (Submodule.smul_mem _ _ n), fun g => ?_⟩
    obtain ⟨y, h⟩ := (red_eq_zero (x := δ g - η g)).1 (by rw [map_sub, sub_eq_zero]; exact (congrFun E g).symm)
    exact ⟨y, by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination e g + (p : ℤ_[p]) ^ M * h⟩

theorem exists_lift (f1 : F.F1) (h𝒬 : AdmitsPrimeExtension F 𝒬) {n : ℕ} (l : n + 1 < p) (c : Fin n → F.G → ZMod p)
    (hc : ∀ i, (∀ S : F.Lev, c i ∈ S.homs (ZMod p)) ∧ ∃ g, F.ε g = 1 ∧ c i g ≠ 0)
    {χ : F.G → ZMod (p ^ M)} (add : ∀ g h, χ (g * h) = χ g + χ h) (cont : IsLocallyConstant χ) (unr : ∀ (w : Place p) (g : F.G), ↑g ∈ w.I → χ g = 0)
    (triv : ∀ w ∈ pPlaces p, Van χ w) :
    ∃ T : F.Lev, IsSupportedOnAllowedPlaces {w ∈ 𝒬 | w.IsDeep F.G ∧ ∀ i, ¬ Van (c i) w} T ∧ ∃ ψ ∈ T.homs ℤ_[p], (∀ w ∈ pPlaces p, Van ψ w) ∧ ∀ g, toZModPow M (ψ g) = χ g := by
  classical
  have hX (S : F.Lev) (a) (m : a ∈ S.homs (ZMod p)) (g) (e : F.ε g = 1) (ne : a g ≠ 0) : ∃ g, F.ε g = 1 ∧ a g ≠ 0 ∧ ∀ i, c i g ≠ 0 :=
    (exists_all (S := S) l (Fin.cons a c) (Fin.cases ⟨m, g, e, ne⟩ fun i => ⟨(hc i).1 S, (hc i).2⟩)).imp fun g h => ⟨h.1, h.2 0, (h.2 ·.succ)⟩
  let W : F.Lev := ⟨_, isLevel_pPlaces _⟩
  have key (s : Finset (W.homs (ZMod p))) : ∃ S : F.Lev, IsSupportedOnAllowedPlaces {w ∈ 𝒬 | w.IsDeep F.G ∧ ∀ i, ¬ Van (c i) w} S ∧
      ∀ a ∈ s, (∀ w ∈ S, w.IsDeep F.G → Van a.1 w) → ∀ g, F.ε g = 1 → a.1 g = 0 := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨W, fun _ => .inl, by simp⟩
    | cons a s _ ih =>
      obtain ⟨S, h1, h2⟩ := ih
      simp only [Finset.forall_mem_cons]
      by_cases! h : ∀ g, F.ε g = 1 → a.1 g = 0
      · exact ⟨S, h1, fun _ => h, h2⟩
      obtain ⟨g, e, ne, x⟩ := h.elim fun g h => hX W a a.2 g h.1 h.2
      obtain ⟨T, v, -, -, t, n, H⟩ := h𝒬 W e
      refine ⟨S ⊔ T, h1.add fun w t n => ?_, fun V => (ne (((H _ t n).2.2.2 a a.2).1 (V _ (.inr t) (H _ t n).2.2.1))).elim,
        fun b m V => h2 b m fun w t => V w (.inl t)⟩
      obtain ⟨-, q, d, k⟩ := H w (Or.resolve_left t n) fun m => n (S.isLevel.2 m)
      exact ⟨q, d, fun i => mt (k _ ((hc i).1 W)).1 (x i)⟩
  let _ := Fintype.ofFinite (W.homs (ZMod p))
  obtain ⟨S, h1, h2⟩ := key .univ
  have d : S.IsDeep := fun w m => (h1 w m).imp_right (·.2.1)
  have full : S.Full := ⟨E.P_nonempty.imp fun w h => ⟨h, f1 w (E.P_subset h)⟩, E.nonempty_Pbar.imp fun w h => ⟨h, f1 w (E.Pbar_subset_pPlaces h)⟩, fun a m V =>
    LocalLines.eq_smul_σ m (h2 ⟨a, mem_of_van m fun w t n => ⟨0, zero_mem _, by rw [sub_zero]; exact V w t ((d w t).resolve_left n)⟩⟩ (Finset.mem_univ _) V)⟩
  obtain ⟨ψ, m, e⟩ := exists_near (M := M) full.ample d (x := fun g => (χ g).val) (cont.comp fun a => (a.val : ℤ_[p])).continuous
    (fun w g i => by simp [unr w g i]) (fun w m g i => by simp [triv w m g i])
    fun g h => by simp only [← redPow_eq_zero, map_sub, map_add, map_natCast, ZMod.natCast_zmod_val, add, sub_self]
  simp only [← redPow_eq_zero, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_eq_zero] at e
  obtain ⟨T, le, q, H⟩ := RankInduction₂.StableLevel.prescribe S h𝒬 _ (hX S)
  have (v : F.Prime) : ∃ d : LocalContinuousHom F v.place ℤ_[p], Van χ v.place → ∀ g, ψ (Tate.toK g) = p ^ M * d.1 g := by
    by_cases h : Van χ v.place
    swap; · exact ⟨0, (absurd · h)⟩
    exact (LocalLines.exists_div ⟨_, loc_mem_Lc m v.place⟩ (NeZero.ne ((p : ℤ_[p]) ^ M)) fun g =>
      redPow_eq_zero.1 ((e _).symm.trans (h (Tate.toK g) g.2.1))).imp fun d e _ => e
  choose f hf using this
  obtain ⟨η, n, k⟩ := H f
  have m' := sub_mem (S.homs_mono le m) (Submodule.smul_mem _ ((p : ℤ_[p]) ^ M) n)
  refine ⟨T, h1.add fun w t n => ?_, _, m', fun w h => (van_place m' w).1 fun g i => ?_, fun g => ?_⟩
  · obtain ⟨q, d, g, x, k⟩ := q w t n
    exact ⟨q, d, fun i => mt (k _ ((hc i).1 S)).1 (x i)⟩
  · have := hf (F.prime w) (triv _ (W.mem_primes.1 (W.prime_mem_primes.2 h))) ⟨g, i, g.2⟩
    rw [← k _ (S.prime_mem_primes.2 (S.isLevel.2 h))] at this
    exact sub_eq_zero.2 this
  · rw [e, Pi.sub_apply, map_sub, sub_eq_self, redPow_eq_zero]; exact ⟨_, rfl⟩

theorem exists_cores {k : LimitField p} (st : IsStable k T.set) {ψ} (hψ : ψ ∈ T.homs ℤ_[p]) (wild : ∀ w ∈ pPlaces p, Van ψ w)
    {χ : 𝔾 p → ZMod (p ^ M)} (hχ : ∀ g ∈ k, ∀ h ∈ k, χ (g * h) = χ g + χ h) (le : F.K ≤ k) (eq : ∀ g, toZModPow M (ψ g) = χ g) :
    ∃ τ : k.toSubgroup → ℤ_[p], (∀ g h, τ (g * h) = τ g + τ h) ∧ Continuous τ ∧ (∀ w ∉ T, ∀ g, g.1 ∈ w.I → τ g = 0) ∧
      (∀ w ∈ pPlaces p, ∀ g, g.1 ∈ w.D → τ g = 0) ∧ ∀ g, toZModPow M (τ g) = F.G.relIndex k * χ g := by
  let H := F.G.subgroupOf k.toSubgroup
  have : DiscreteTopology (_ ⧸ H) := QuotientGroup.discreteTopology (F.K.isOpen.preimage continuous_subtype_val)
  let _ := H.fintypeQuotientOfFiniteIndex
  obtain ⟨c, hc⟩ : ∃ c : _ ⧸ H → k.toSubgroup → F.G, ∀ q g, (c q g).1 = (g • q).out.1⁻¹ * (g.1 * q.out.1) :=
    ⟨fun q g => ⟨_, (QuotientGroup.eq (s := H) (a := (g • q).out) (b := g • q.out)).1 (by rw [MulAction.Quotient.mk_smul_out, QuotientGroup.out_eq'])⟩, fun _ _ => rfl⟩
  let τ (g) := ∑ q, ψ (c q g)
  have add (g h) : τ (g * h) = τ g + τ h := by
    simp only [τ]
    rw [← (MulAction.bijective h).sum_comp fun q => ψ (c q g), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => (congrArg ψ (Subtype.ext (by simp [hc, mul_smul, mul_assoc]))).trans (hψ.1 _ _)
  have zero (g : k.toSubgroup) (h : ∀ x ∈ k, ∀ (n : ℕ) (y : F.G), ↑y = x * g.1 ^ n * x⁻¹ → ψ y = 0) : τ g = 0 := by
    obtain ⟨n, pos, e⟩ := (isOfFinOrder_of_finite (MulAction.toPermHom _ (_ ⧸ H) g)).exists_pow_eq_one
    rw [← map_pow] at e
    have e (q : _ ⧸ H) : g ^ n • q = q := DFunLike.congr_fun e q
    have : n • τ g = 0 := (map_pow (MonoidHom.mk' (fun g => Multiplicative.ofAdd (τ g)) add) _ n).symm.trans
      (Finset.sum_eq_zero (M := ℤ_[p]) fun q _ => h _ (k.inv_mem q.out.2) n _ (by rw [hc, e, inv_inv, mul_assoc]; rfl))
    simpa [pos.ne'] using this
  refine ⟨τ, add, ?_, fun w n g i => zero g fun x m n' y e => ?_,
    fun w n g i => zero g fun x m _ y e => wild (x • w) (by simpa) y (e ▸ Place.conj_mem_D_smul.2 (pow_mem i _)), fun g => ?_⟩
  · refine continuous_finset_sum _ fun q _ => (T.mem_homs_padic.1 hψ).2.1.comp (continuous_induced_rng.2 ?_)
    simp only [Function.comp_def, hc]
    exact ((continuous_of_discreteTopology (f := fun q : _ ⧸ H => q.out.1⁻¹)).comp
      (continuous_id.smul continuous_const)).mul (continuous_subtype_val.mul continuous_const)
  · exact (T.mem_homs_padic.1 hψ).2.2 (x • w) (fun h => n (inv_smul_smul x w ▸ st _ (k.inv_mem m) _ h)) y (e ▸ Place.conj_mem_I_smul.2 (pow_mem i _))
  · have sub (q : _ ⧸ H) : χ (c q g) = χ g + χ q.out.1 - χ (g • q).out.1 := by
      rw [eq_sub_iff_add_eq', ← hχ _ g.2 _ q.out.2, ← hχ _ (g • q).out.2 _ (le (c q g).2), hc, mul_inv_cancel_left]
    simp only [τ, map_sum, eq, sub, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [(MulAction.bijective g).sum_comp fun q : _ ⧸ H => χ q.out.1, add_sub_cancel_right, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      ← Nat.card_eq_fintype_card]
    rfl

end ArtinAllFields.EF.LocalAtP.AuxiliaryFields.CharacterLifting
