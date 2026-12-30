import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Tower
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes
namespace ArtinSoluble.R.Exponent
open Setting
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {T : D.Tower} {B : D.Layer}

structure Absorbed (T : D.Tower) (B L : D.Layer) (χ : 𝔾 p → ZMod (p ^ 1)) : Prop where
  mul : ∀ a ∈ L.U, ∀ b ∈ L.U, χ (a * b) = χ a + χ b
  ker : ∃ U : LimitField p, ∀ x ∈ U, χ x = 0
  level : ∃ B', T.Ext (pPlaces p) B B' ∧ ∀ w ∉ pPlaces p, ∀ x ∈ w.I, x ∈ B'.U → χ x = 0

theorem Absorbed.sub {L : D.Layer} {χ ψ} (h : Absorbed T B L χ) (k : Absorbed T B L ψ) :
    Absorbed T B L (χ - ψ) := by
  obtain ⟨a, ⟨U, hU⟩, B', e, l⟩ := h
  obtain ⟨a', ⟨U', hU'⟩, B'', e', l'⟩ := k
  exact ⟨fun x hx y hy => by simp only [Pi.sub_apply, a x hx y hy, a' x hx y hy]; ring,
    ⟨U ⊓ U', fun x hx => by simp [hU x hx.1, hU' x hx.2]⟩, _, e.inf e',
    fun w hw x hx h => by simp [l w hw x hx h.1, l' w hw x hx h.2]⟩

theorem exists_ramified (hB : T.Bot B) (L : D.Layer) (U : LimitField p) :
    ∃ χ, Absorbed T B L χ ∧ ∃ τ ∈ U, χ τ = 1 ∧ ∀ d ∉ L.U, χ (d * τ * d⁻¹) = 0 := by
  classical
  obtain ⟨g, hg, -, g1, good⟩ := D.exists_goodElt (one_mem _) L.U
  rw [one_mul] at good
  have hS : IsLevel L.U (pPlaces p ∪ T.Φ) := ((isLevel_pPlaces _).union T.primeSet).mono L.le_K
  obtain ⟨M, hM⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (D.isOpen_goodElt.preimage (continuous_const_mul g)) (by simpa using good)
  obtain ⟨q, ov, qD, -, av, -, qe, -, qM⟩ := chebotarev hS.toIsPrimeSet hg
    (𝓜 := {U, M.toOpenSubgroup}) (Set.toFinite _).countable
  have qp := ov.moving.not_mem_pPlaces
  have deep : q.IsDeep L.U := ⟨ov, ov.moving, ov.D_le
    (isClosed_singleton.preimage (eps p).continuous)
    (mem_epsKer.2 (Place.eps_eq_one_of_mem_I qp ov.isTau.1.1)) (mem_epsKer.2 (qe.trans g1))⟩
  have qg : D.Good q.w := ⟨qp, q.φ, ov.isFrob.mem_D, by
    simpa using hM (qM M.toOpenSubgroup (by simp)).2⟩
  obtain ⟨f, fτ, -⟩ := deep.exists_coords
  obtain ⟨Q, aux, onto⟩ := Aux.grunwald_wang (K := L.U) D.p_ne_two (D.K_complex.mono L.le_K)
    (hS.union ((q.w.isPrimeSet_prime ⊤).mono le_top)) 1 (𝒜 := {g | D.IsNontrivialInGamma g}) (by
      refine (Aux.Generates.compl (M := D.toΓ.toMonoidHom.ker.map (Subgroup.subtype _)) ?_).mono ?_
      · intro H
        obtain ⟨y, hy, rfl⟩ := H (x := g) ⟨hg, by simp [Aux.epsMod, g1]⟩
        exact good.2 hy
      · exact fun x hx h => ⟨L.le_K h.1, fun e => hx ⟨_, e, rfl⟩⟩)
  let π : Multiplicative (ℤ_[p] × ℤ_[p]) →ₜ* Multiplicative (ZMod (p ^ 1)) :=
    ⟨((PadicInt.toZModPow 1).toAddMonoidHom.comp (AddMonoidHom.fst _ _)).toMultiplicative, by
      have : Continuous (PadicInt.toZModPow 1 : ℤ_[p] → _) := by
        refine continuous_of_continuousAt_zero _ ?_
        rw [ContinuousAt, map_zero, nhds_discrete (ZMod _), Filter.tendsto_pure]
        filter_upwards [Metric.ball_mem_nhds 0 one_pos] with x hx
        rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, pow_one, Ideal.mem_span_singleton,
          ← PadicInt.norm_lt_one_iff_dvd]
        simpa using hx
      exact this.comp continuous_fst⟩
  obtain ⟨F, F1, F2, F3⟩ := onto (fun _ : Unit => q.w) (fun _ => .inr (q.w.mem_prime_self _))
    (fun _ _ _ _ _ => rfl) fun _ => π.comp f
  obtain ⟨χ, hχ, hχ'⟩ : ∃ χ : 𝔾 p → ZMod (p ^ 1), (∀ x (h : x ∈ L.U), χ x = (F ⟨x, h⟩).toAdd) ∧
      ∀ x, (∀ h : x ∈ L.U, F ⟨x, h⟩ = 1) → χ x = 0 :=
    ⟨fun x => if h : x ∈ L.U then (F ⟨x, h⟩).toAdd else 0, fun x h => dif_pos h,
      fun x H => by by_cases h : x ∈ L.U <;> simp [h, H]⟩
  have orb : ∀ v : Place p, D.Good v → v.IsMoving → v.D ≤ L.U → ∀ w ∈ v.prime L.U,
      D.Good w ∧ w.IsMoving ∧ w.I ≤ L.U := by
    rintro v a b c _ ⟨k, hk, rfl⟩
    refine ⟨(D.good_smul (D.K_le_F (L.le_K hk))).2 a, by simpa, fun x hx => ?_⟩
    simpa [mul_assoc] using mul_mem (mul_mem hk (c (v.I_le_D (Place.mem_I_smul.1 hx)))) (inv_mem hk)
  have new : ∀ w ∈ Q ∪ q.w.prime L.U, (D.Good w ∧ w.IsMoving ∧ w.I ≤ L.U) ∧ w ∉ pPlaces p ∪ T.Φ := by
    rintro w (hw | hw)
    · obtain ⟨r, -, m, o, d, -, k⟩ := aux.frob w hw
      exact ⟨orb _ ⟨o.moving.not_mem_pPlaces, _, o.isFrob.mem_D, k D.isOpen_goodElt⟩ o.moving d w m,
        fun H => aux.avoid w hw 1 (.inl (by rwa [one_smul]))⟩
    · exact ⟨orb _ qg ov.moving qD w hw, by obtain ⟨k, -, rfl⟩ := hw; exact av k⟩
  obtain ⟨B', e, ab⟩ := hB.absorb (isLevel_pPlaces _).toIsPrimeSet (fun w hw => by simpa)
    (aux.primeSet.union (q.w.isPrimeSet_prime _)).finite fun w hw =>
      let ⟨a, b⟩ := new w hw; ⟨a.1, a.2.1, fun h => b (.inr h), fun h => b (.inl h)⟩
  have τD := q.w.I_le_D ov.isTau.1.1
  refine ⟨χ, ⟨fun a ha b hb => ?_, ⟨⟨F.toMonoidHom.ker.map (Subgroup.subtype _), ?_⟩, ?_⟩, B', e,
    fun w hw x hx hb => hχ' _ fun h => ?_⟩, q.τ, ?_, ?_, fun d hd => hχ' _ fun h => ?_⟩
  · rw [hχ a ha, hχ b hb, hχ _ (mul_mem ha hb), ← toAdd_mul, ← map_mul]; rfl
  · exact L.U.isOpen.isOpenMap_subtype_val _ ((isOpen_discrete {1}).preimage F.continuous)
  · rintro _ ⟨y, hy, rfl⟩; exact hχ' _ fun _ => hy
  · by_cases m : w ∈ Q ∪ q.w.prime L.U
    · obtain ⟨y, hy, rfl⟩ := ab w m x hx hb
      refine (map_pow F ⟨y, (new w m).1.2.2 hy⟩ p).trans (Multiplicative.toAdd.injective ?_)
      rw [toAdd_pow, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff _ _).2 (by simp), zero_mul]; rfl
    by_cases t : w ∈ pPlaces p ∪ T.Φ ∪ q.w.prime ⊤
    · exact F2 w t (fun _ h => m (.inr h)) _ (w.I_le_D hx)
    · exact F3 w (fun h => h.elim t fun h => m (.inl h)) _ hx
  · exact (qM U (by simp)).1 1 (by simpa using ov.isTau.1.1)
  · rw [hχ _ ov.isTau.1.2, F1 () _ τD]
    change (π (f _)).toAdd = 1
    rw [fτ _ rfl]; exact map_one (PadicInt.toZModPow 1)
  · refine F2 (d • q.w) (.inr ⟨d, trivial, rfl⟩) (fun _ ⟨k, hk, e⟩ => hd ?_) _ (by simpa)
    simpa using mul_mem hk (qD (Place.mem_D.2 (show (k⁻¹ * d) • q.w = q.w by
      rw [mul_smul, ← e, inv_smul_smul])))

theorem exists_ramified_killing (hB : T.Bot B) (L : D.Layer) (U : LimitField p) {ι : Type} [Finite ι]
    (x : ι → 𝔾 p) (hx : ∀ i, x i ∈ L.U) :
    ∃ χ, Absorbed T B L χ ∧ (∀ i, ∀ d ∈ D.Kc, χ (d * x i * d⁻¹) = 0) ∧
      ∃ τ ∈ U, χ τ = 1 ∧ ∀ d ∉ L.U, χ (d * τ * d⁻¹) = 0 := by
  let N := L.U.toSubgroup.subgroupOf D.Kc.toSubgroup
  let val (χ : {χ // Absorbed T B L χ}) (i : ι) (q : _ ⧸ N) := χ.1 (q.out.1 * x i * q.out.1⁻¹)
  choose r hr using fun v : Set.range val => v.2
  choose W hW using fun v => (r v).2.ker
  obtain ⟨W₁, h₁⟩ := Finite.exists_ge W
  obtain ⟨W₂, h₂, n⟩ := LimitField.exists_normal_le (W₁ ⊓ U)
  obtain ⟨χ, a, τ, hτ, one, zero⟩ := exists_ramified hB L W₂
  let v : Set.range val := ⟨_, ⟨χ, a⟩, rfl⟩
  have z : ∀ y ∈ W₂, (r v).1 y = 0 := fun y hy => hW v y (h₁ v (h₂ hy).1)
  have s := a.sub (r v).2
  refine ⟨_, s, fun i d hd => ?_, τ, (h₂ hτ).2, by simp [one, z τ hτ],
    fun d hd => by simp [zero d hd, z _ (n.conj_mem τ hτ d)]⟩
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul N ⟨d, hd⟩
  have e := congrFun₂ (hr v) i (QuotientGroup.mk ⟨d, hd⟩)
  have e : (χ - (r v).1) (d * k.1 * x i * (d * k.1)⁻¹) = 0 := by
    change (r v).1 _ = χ _ at e
    rw [hk] at e; exact sub_eq_zero.2 e.symm
  have m := L.conj_mem d hd k.1 k.2
  have b := s.mul _ (L.conj_mem (d * k.1) (mul_mem hd k.1.2) _ (hx i)) _ m
  rw [e, show d * k.1 * x i * (d * k.1)⁻¹ * (d * k.1 * d⁻¹) = d * k.1 * d⁻¹ * (d * x i * d⁻¹) by group,
    s.mul _ m _ (L.conj_mem d hd _ (hx i))] at b
  linear_combination b

end ArtinSoluble.R.Exponent
