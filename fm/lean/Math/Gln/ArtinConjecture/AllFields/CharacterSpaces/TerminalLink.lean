import Gln.ArtinConjecture.AllFields.CharacterSpaces.Chart
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
noncomputable section
namespace ArtinAllFields.Sheet
open ArtinSoluble Iwasawa IsLocalRing Fld.Lev Sheet
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {N n : ℕ} {O R R' : Type}
  [CommRing O] [IsCoef p O] [CommRing R] [CommRing R']

theorem exists_isT (hU : S.HasSplitArtinAndInjectiveUnits) {𝔰 : Ideal (S.𝔸 O N)} (h : S.IsSeedPt 𝔰) (j) : ∃ a ∈ S.U₀, S.IsChartUnit 𝔰 j a := by
  obtain ⟨η, hη, k⟩ : ∃ η ∈ S.homs ℤ_[p], ∀ i < j, S.zeta ∈ S.ratios 𝔰 i j → S.zetaMul η ∉ S.ratios 𝔰 i j := by
    by_cases hj : 0 < j.1
    · obtain ⟨i, -, l, u⟩ := h.seed j hj
      obtain ⟨η, hη, η', hη', m⟩ := l.exists_minor
      by_cases e : S.zetaMul η ∈ S.ratios 𝔰 i j
      · exact ⟨η', hη', fun k a b => u k a b ▸ fun e' => m (Ideal.sub_mem _ (Ideal.mul_mem_right _ _ e) (Ideal.mul_mem_right _ _ e'))⟩
      · exact ⟨η, hη, fun k a b => u k a b ▸ e⟩
    · exact ⟨0, zero_mem _, fun i hi => by omega⟩
  obtain ⟨a, ha, e⟩ := BaseChange₃.kummerClass_surjective_of_hypU hU (η := PadicInt.toZMod ∘ η) ⟨fun g g' => by simp only [Function.comp_apply, hη.1, map_add],
    fun g hg => by simp only [Function.comp_apply, hη.2 g hg, map_zero]⟩
  refine ⟨a, ⟨ha, fun g hg => ?_⟩, ha, fun i hi hz m => k i hi hz ?_⟩
  · obtain ⟨f, hf⟩ := S.mem_homs_iff.1 hη
    rw [e, Function.comp_apply, hf, (f.isOfFinOrder hg).eq_one']; exact map_zero _
  · rw [e] at m
    refine (Submodule.sub_mem_iff_right _ m).1 (Ideal.mem_of_dvd _ (der_toZMod _ hη) ?_)
    rw [Ideal.mem_comap, map_natCast]; exact h.eis_le p_mem_eis

section
variable [PComplete p R] {K : Ideal R} {μ ν : Iwasawa R S.LevelClassGroup}

theorem int_congr (h : μ - ν ∈ K.map (algebraMap R _)) {f} (hf : S.IsFn f) : Ideal.Quotient.mk K (S.int μ f) = Ideal.Quotient.mk K (S.int ν f) := by
  let L : Iwasawa R S.LevelClassGroup →ₗ[R] R := ⟨⟨fun μ => S.int μ f, fun μ ν => moment_add_left μ ν hf.continuous⟩, fun r μ => moment_smul_left μ hf.continuous r⟩
  have := Submodule.smul_top_le_comap_smul_top K L (x := μ - ν) (by rwa [Ideal.smul_top_eq_map])
  rw [Submodule.mem_comap, L.map_sub, smul_eq_mul, Ideal.mul_top] at this
  exact Ideal.Quotient.eq.2 this

theorem aug_congr (h : μ - ν ∈ K.map (algebraMap R _)) : Ideal.Quotient.mk K (aug R _ μ) = Ideal.Quotient.mk K (aug R _ ν) := by
  rw [← measureIntegral_one, ← measureIntegral_one]; exact int_congr h (f := 1) ⟨1, rfl⟩

variable {c : (Iwasawa R S.LevelClassGroup)ˣ} {ℓ : Pt ℤ_[p] S.LevelClassGroup R}

theorem pair_mem_iff (h : μ - c * ℓ.taylor S.zeta ∈ K.map (algebraMap R _)) :
    aug R _ μ ∈ K ∧ S.int μ F.dε ∈ K ↔ ℓ S.zeta ∈ K ∧ ℓ S.zeta' ∈ K := by
  have u := c.isUnit.map (aug R S.LevelClassGroup)
  have v : IsUnit (aug R S.LevelClassGroup c + F.q * S.int (c : Iwasawa R S.LevelClassGroup) F.dε) := by
    obtain ⟨m, hm, e⟩ := F.q_spec
    have := (‹PComplete p R›).out
    have := isLocalHom_of_le_jacobson_bot _ (IsAdicComplete.le_jacobson_bot (Ideal.span {(p : R)}))
    refine isUnit_of_map_unit (Ideal.Quotient.mk (Ideal.span {(p : R)})) _ ?_
    rw [e, Nat.cast_pow, map_add, map_mul, map_pow, Ideal.Quotient.mk_singleton_self, zero_pow hm.ne', zero_mul, add_zero]
    exact u.map _
  simp only [← Ideal.Quotient.eq_zero_iff_mem]
  rw [aug_congr h, int_congr h isFn_dε, int_dε_mul, map_mul, Pt.aug_taylor, map_mul, (u.map _).mul_right_eq_zero, ← apply_zetaMul isFn_dε]
  exact and_congr_right fun e => by rw [map_add, map_mul, e, mul_zero, zero_add, map_mul, (v.map _).mul_right_eq_zero]

theorem der_congr (h : μ - c * ℓ.taylor S.zeta ∈ K.map (algebraMap R _)) (hp : (p : R) ∈ K) (hz : ℓ S.zeta ∈ K) {η} (hη : η ∈ S.homs (ZMod p)) :
    Ideal.Quotient.mk K (S.der μ η) = Ideal.Quotient.mk K (aug R S.LevelClassGroup c) * Ideal.Quotient.mk K (ℓ (S.zetaDifferential η)) := by
  refine (int_congr h (isFn_val hη)).trans ((Ideal.Quotient.eq.2 (K.mem_of_dvd (der_mul _ _ hη) hp)).trans ?_)
  rw [Pt.aug_taylor, map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.2 hz, mul_zero, zero_add, map_mul, apply_zetaMul (isFn_val hη)]; rfl
end

theorem divTw_apply (t : S.Tor N) (c : S.LevelClassGroup) : S.divTw S N (t, c) = (S.trunc N t * (S.glob (Fin.last N) c)⁻¹, c) := by
  rw [divTw, toTor_self]; rfl

theorem divTw_fst (x : Pt O (S.Tor (N + 1)) R) : ((x.germ S.LevelClassGroup).pull (S.divTw S N)).fst = (x.pull (S.trunc N)).map (algebraMap R _) := by
  rw [← Pt.map_pull, ← Pt.germ_fst, Pt.fst, Pt.fst, Pt.pull_pull, Pt.pull_pull]
  refine congrArg _ (ContinuousMonoidHom.ext fun t => (divTw_apply t 1).trans ?_)
  rw [map_one, inv_one, mul_one]; rfl

theorem divTw_mulTw (x : Pt O (S.Tor (N + 1)) R) (i : Fin N) :
    (((x.germ S.LevelClassGroup).pull (S.divTw S N)).pull (mulTw le_rfl i)).zp = (rat x i.castSucc (Fin.last N)).taylor := by
  rw [rat, ← taylor_padicIntPoint, ← Pt.germ_pull_prod, Pt.pull_pull]
  refine congrArg (fun φ => ((x.germ S.LevelClassGroup).pull φ).zp) (ContinuousMonoidHom.ext fun c => ?_)
  have e : lower (le_refl S) c = c := by obtain ⟨g, rfl⟩ := toCl_surjective _ _ c; exact Sd.lower_toCl _ g
  change S.divTw S N (S.emb i (S.sec (lower (le_refl S) c)), c) = ((S.glob i.castSucc / S.glob (Fin.last N)) c, c)
  rw [divTw_apply, glob_div, e, trunc_emb]; rfl

variable [IsLocalRing R] [IsLocalRing R'] {Th : Theory E O} {x : Pt O (S.Tor (N + 1)) R} {𝔰 : Ideal (S.𝔸 O N)} {θ : S.BoundedMeasures 𝔰} {a b : S.H}

theorem over_divTw (h : S.Near x) (le : (x.pull (S.trunc N)).centre ≤ 𝔰) : S.Over 𝔰 ((x.germ S.LevelClassGroup).pull (S.divTw S N)).fst := by
  have := h.pComplete
  rw [divTw_fst]
  exact (h.trunc.iwasawa S.LevelClassGroup).over ((Pt.centre_map_le _ _).trans le)

theorem L_map (h : S.Near x) (le : (x.pull (S.trunc N)).centre ≤ 𝔰) {g : R →+* R'} (h' : S.Near (x.map g)) :
    θ.L (x.map g) = mapCoeff S.LevelClassGroup g (θ.L x) := by
  have := over_divTw h' ((Pt.centre_map_le (x.pull (S.trunc N)) g).trans le)
  rw [BoundedMeasures.L]
  rw [Pt.germ_map, Pt.map_pull] at this ⊢
  exact θ.val_map S _ _ (over_divTw h le) this

theorem exists_L_eq (hθ : Th.IsKatz θ) (h : S.Near x) (le : (x.pull (S.trunc N)).centre ≤ 𝔰) {i} (hi : i < Fin.last N)
    (hz : S.zeta ∈ S.ratios x.centre i (Fin.last N)) {K : Ideal R} (hK : ∀ j : Fin N, (S.GlobalCharacterIdeal O j.castSucc).map x ≤ K) :
    ∃ c : (Iwasawa R S.LevelClassGroup)ˣ, θ.L x - c * (rat x i (Fin.last N)).taylor S.zeta ∈ K.map (algebraMap R _) := by
  have := h.pComplete
  obtain ⟨_, -, -, uq⟩ := h.seed.seed (Fin.last N) (by omega)
  obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hi.ne
  obtain ⟨c, hc⟩ := hθ.reduce S (.refl S)
  have e := hc _ (over_divTw h le)
  simp only [divTw_mulTw] at e
  rw [divTw_fst, map_pt, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), ← mul_assoc] at e
  have u : IsUnit (∏ j ∈ Finset.univ.erase i, (rat x j.castSucc (Fin.last N)).taylor S.zeta) := IsUnit.prod_iff.2 fun j hj => by
    rw [Iwasawa.isUnit_iff, Pt.aug_taylor]
    exact not_not.1 fun m => Finset.ne_of_mem_erase hj (Fin.castSucc_injective _ ((uq _ j.castSucc_lt_last m).trans (uq _ hi hz).symm))
  refine ⟨((c.isUnit.map ((x.germ S.LevelClassGroup).pull (S.divTw S N))).mul u).unit, Ideal.map_mono ?_ e⟩
  simpa only [Ideal.map_iSup, iSup_le_iff, map_globalCharacterIdeal_trunc] using hK

variable [NeZero N]

theorem isUnit_der_iff (hU : S.HasSplitArtinAndInjectiveUnits) (h : S.Near x) (hθ : Th.IsKatz θ) (le : (x.pull (S.trunc N)).centre ≤ 𝔰) (ha : a ∈ S.U) :
    IsUnit (S.der (θ.L x) (S.kummerClass a)) ↔ S.IsChartUnit x.centre (Fin.last N) a := by
  have := h.pComplete
  have key (i) (hi : i < Fin.last N) (hz : S.zeta ∈ S.ratios x.centre i (Fin.last N)) :
      IsUnit (S.der (θ.L x) (S.kummerClass a)) ↔ S.zetaDifferential (S.kummerClass a) ∉ S.ratios x.centre i (Fin.last N) := by
    obtain ⟨c, e⟩ := exists_L_eq hθ h le hi hz fun _ => h.map_globalCharacterIdeal_le_of_near _
    rw [mem_ratios, ← notMem_maximalIdeal, ← Ideal.Quotient.eq_zero_iff_mem, der_congr e (PComplete.mem_maximalIdeal p R) hz (BaseChange₃.isKummer_kummerClass_of_hypU hU ha).1,
      ((c.isUnit.map (aug R S.LevelClassGroup)).map _).mul_right_eq_zero, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨i, hi, l, -⟩ := h.seed.seed (Fin.last N) (NeZero.pos N)
  exact ⟨fun u => ⟨ha, fun i hi hz => (key i hi hz).1 u⟩, fun t => (key i hi l.zeta_mem).2 (t.2 i hi l.zeta_mem)⟩

theorem map_globalCharacterIdeal_last_eq_span (hU : S.HasSplitArtinAndInjectiveUnits) (h : Th.IsPointOfSheet x) (hθ : Th.IsKatz θ) (le : (x.pull (S.trunc N)).centre ≤ 𝔰) (ha : S.IsChartUnit x.centre (Fin.last N) a) :
    (S.GlobalCharacterIdeal O (Fin.last N)).map x = Ideal.span {x (S.u O N a)} := by
  have := h.near.pComplete
  refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).2 (apply_u x a ▸ map_globalCharacterIdeal_le_iff.1 le_rfl a ha.1))
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := Ideal.span {(p : R)} ⊔ (S.GlobalCharacterIdeal O (Fin.last N)).map x) (Ideal.FG.map (augIdeal_fg _) x)
    ((sup_le ((Ideal.span_singleton_le_iff_mem _).2 (PComplete.mem_maximalIdeal p R)) (h.near.map_globalCharacterIdeal_le_of_near _)).trans (maximalIdeal_le_jacobson _))
    (map_globalCharacterIdeal_le_iff.2 fun b hb => ?_)
  rw [← apply_u, ← Ideal.mul_unit_mem_iff_mem _ ((isUnit_der_iff hU h.near hθ le ha.1).2 ha)]
  exact (Submodule.sub_mem_iff_right _ (Ideal.mem_sup_left (Ideal.mem_span_singleton.2 (dvd_mul_right _ _)))).1
    (Ideal.mem_sup_right (hθ.law x h le a ha.1 b hb))

theorem exists_gamma (hU : S.HasSplitArtinAndInjectiveUnits) (h : Th.IsPointOfSheet x) (hθ : Th.IsKatz θ) (le : (x.pull (S.trunc N)).centre ≤ 𝔰) (ha : S.IsChartUnit x.centre (Fin.last N) a)
    (hb : b ∈ S.U) : ∃ γ, x (S.u O N b) = x (S.u O N a) * γ ∧
      γ * S.der (θ.L x) (S.kummerClass a) - S.der (θ.L x) (S.kummerClass b) ∈ Ideal.span {(p : R), x (S.u O N a)} := by
  have l := hθ.law x h le a ha.1 b hb
  rw [map_globalCharacterIdeal_last_eq_span hU h hθ le ha, Ideal.mem_mul_span_singleton, ← Ideal.span_insert] at l
  obtain ⟨z, hz, e⟩ := l
  obtain ⟨v, hv⟩ := ((isUnit_der_iff hU h.near hθ le ha.1).2 ha).exists_left_inv
  refine ⟨(S.der (θ.L x) (S.kummerClass b) - z) * v, by linear_combination v * e - x (S.u O N b) * hv, ?_⟩
  rw [mul_assoc, hv, mul_one, sub_sub_cancel_left]; exact neg_mem hz

end ArtinAllFields.Sheet
