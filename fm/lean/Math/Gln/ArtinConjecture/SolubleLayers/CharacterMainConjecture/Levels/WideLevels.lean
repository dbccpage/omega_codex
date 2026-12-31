import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Levels.RigidHomomorphism
noncomputable section
namespace ArtinSoluble.C
open Module Lev

variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {K : LimitField p} {S T : Set (Place p)} {v w : Place p}

namespace Lev

theorem pow_mem_closure (h2 : p ≠ 2) (u : ℤ_[p]ˣ) :
    (u : ℤ_[p]) ^ (p - 1) ∈ closure (Set.range fun j : ℕ => (1 + p : ℤ_[p]) ^ j) := by
  refine Metric.mem_closure_range_iff.2 fun δ hδ => ?_
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hδ
  suffices ∃ j : ℕ, PadicInt.toZModPow n ((u : ℤ_[p]) ^ (p - 1)) = PadicInt.toZModPow n ((1 + p : ℤ_[p]) ^ j) from
    this.imp fun j e => (Aux.toZModPow_eq_iff.1 e).trans_lt hn
  rcases n with _ | n
  · exact ⟨0, Subsingleton.elim (α := ZMod 1) _ _⟩
  let g := ZMod.unitOfCoprime (n := p ^ (n + 1)) (1 + p) (by simp)
  have hg : (g : ZMod (p ^ (n + 1))) = 1 + p := by simp [g]
  have := (Subgroup.zpowers g).card_mul_index
  rw [Nat.card_zpowers, ← orderOf_units, hg, ZMod.orderOf_one_add_prime hp.out h2, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ hp.out, mul_right_inj' (NeZero.ne _)] at this
  obtain ⟨j, hj⟩ := mem_powers_iff_mem_zpowers.2 ((Subgroup.zpowers g).pow_index_mem
    (Units.map (PadicInt.toZModPow (n + 1)).toMonoidHom u))
  exact ⟨j, by simpa [this, hg] using congr(($hj).1).symm⟩

theorem exists_cyclotomic (h2 : p ≠ 2) (K : LimitField p) : ∃ z, ∀ S (h : K.toSubgroup → ℚ_[p]), IsHom S h →
    Lev.Zero h (epsKer p) → h z = 0 → h = 0 := by
  have hu : IsUnit ((1 + p : ℕ) : ℤ_[p]) := PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 (by simp))
  obtain ⟨z, hz⟩ := eps_surjective hu.unit
  obtain ⟨k, k0, hk⟩ := exists_pow_mem K z
  refine ⟨⟨_, hk⟩, fun S h a h0 e => funext fun g => ?_⟩
  obtain ⟨x, hx : h x = 0, hxg⟩ := closure_minimal (Set.range_subset_iff.2 fun j => by
      exact ⟨⟨_, hk⟩ ^ j, (a.pow _ j).trans (by rw [e, smul_zero]), by simp [hz, pow_right_comm _ k]⟩)
    ((((isClosed_eq a.cont (continuous_const (y := 0))).isCompact.image Aux.AuxiliaryPrimeExistence₃.continuous_eps).isClosed).preimage
      (continuous_pow k)) (pow_mem_closure h2 (eps p g))
  replace hxg : eps p x = (eps p g ^ (p - 1)) ^ k := Units.ext (by simpa using hxg)
  simpa only [a.mul, a.inv, a.pow, hx, neg_zero, zero_add, smul_eq_zero, k0, Nat.sub_ne_zero_of_lt hp.out.one_lt, false_or,
    Pi.zero_apply] using h0 (x⁻¹ * (g ^ (p - 1)) ^ k) (by simp [hxg])

theorem exists_dir_epsKer (h2 : p ≠ 2) (hK : K ≤ E.E) (hS : IsLevel K S) :
    ∃ (l : Cl K S →ₜ* Multiplicative ℤ_[p]) (g : K.toSubgroup), eps p g = 1 ∧ l (toCl K.toSubgroup S g) ≠ 1 := by
  obtain ⟨z, hz⟩ := exists_cyclotomic h2 K
  have := finite_homs hK hS.toIsPrimeSet
  obtain ⟨h, e, h0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt
    (f := (LinearMap.proj z).domRestrict (homs K ℚ_[p] S)) (by simpa using one_lt_finrank hK hS))
  obtain ⟨d, -, l, hl⟩ := IsHom.scale h.2
  by_contra! H
  exact h0 (Subtype.ext (hz S _ h.2 (fun g hg => by simp [hl, H l g hg]) e))

theorem exists_local_pair (hw : w ∈ pPlaces p ∨ w.IsDeep K) : ∃ (l m : ↥(w.D ⊓ K) →ₜ* Multiplicative ℤ_[p]) (g h : _),
    l g = .ofAdd 1 ∧ m g = 1 ∧ l h = 1 ∧ m h = .ofAdd 1 := by
  obtain ⟨u, -, hu⟩ := w.exists_unramChar K
  suffices ∃ (l : ↥(w.D ⊓ K) →ₜ* Multiplicative ℤ_[p]) (g h : ↥(w.D ⊓ K)), l g = .ofAdd 1 ∧ l h = 1 ∧ w.IsFrob K h by
    obtain ⟨l, g, h, e1, e2, e3⟩ := this
    let m (x) : ℤ_[p] := (u x).toAdd - (u g).toAdd * (l x).toAdd
    have a (x y) : m (x * y) = m x + m y := by simp only [m, map_mul, toAdd_mul]; ring
    have c : Continuous m := (continuous_toAdd.comp u.continuous).sub (continuous_const.mul l.continuous)
    exact ⟨l, ⟨.mk' (fun x => .ofAdd (m x)) a, c⟩, g, h, e1, show m g = 0 by simp [m, e1], e2,
      show m h = 1 by simp [m, e2, hu h e3]⟩
  rcases hw with hw | hw
  swap
  · obtain ⟨q, rfl, hq⟩ := hw.1.exists_marked K
    obtain ⟨f, h1, h2, -⟩ := Marked.IsDeep.exists_coords ⟨hq, hw⟩
    let π := Aux.mulHom (AddMonoidHom.fst ℤ_[p] ℤ_[p]) continuous_fst
    exact ⟨π.comp f, ⟨q.τ, q.w.I_le_D hq.isTau.1.1, hq.isTau.1.2⟩, ⟨q.φ, hq.isFrob.mem_D, hq.isFrob.mem⟩,
      congrArg π (h1 _ rfl), congrArg π (h2 _ rfl), hq.isFrob⟩
  obtain ⟨φ, hφ⟩ := w.exists_isFrob K
  lift φ to ↥(w.D ⊓ K.toSubgroup) using ⟨hφ.mem_D, hφ.mem⟩
  have : CompactSpace ↥(w.D ⊓ K) := isCompact_iff_compactSpace.1 (w.isClosed_D.inter K.isClosed).isCompact
  obtain ⟨m, n, D, _, -, P, -, e⟩ := (isRep_one (K := K) (S := ∅)).exists_presents_local w
  let V := ((one K).res (inf_le_right : w.D ⊓ K.toSubgroup ≤ _)).cocycleFam ℤ_[p] ∅ ℚ_[p]
  have big : 1 < finrank ℚ_[p] V := by
    have : D.rank + finrank ℚ_[p] V = n := Selmer.finrank_of_presents P
    have := D.rank_le_height
    have : w.locDeg K ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
    simp only [Fintype.card_unique, Dual.pDeg, if_pos hw] at e; omega
  have : FiniteDimensional ℚ_[p] V := Module.finite_of_finrank_pos (by omega)
  obtain ⟨h, e : h.1 φ = 0, h0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt
    (f := (LinearMap.proj φ).domRestrict V) (by simpa using big))
  have c := continuous_of_isCont (h.2.cont.apply ())
  obtain ⟨g, -, hg⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty c.norm.continuousOn
  rw [isMaxOn_univ_iff] at hg
  have g0 : h.1 g () ≠ 0 := fun e => h0 (by ext x; simpa [e] using hg x)
  let l (x) : ℤ_[p] := ⟨h.1 x () / h.1 g (), by rw [norm_div]; exact div_le_one_of_le₀ (hg x) (norm_nonneg _)⟩
  have hl (x) : (l x : ℚ_[p]) = h.1 x () / h.1 g () := rfl
  have a (x y) : l (x * y) = l x + l y := PadicInt.ext (by simp [hl, h.2.mul, one, add_div])
  have cl : Continuous l := (c.div_const _).subtype_mk _
  exact ⟨⟨.mk' (fun x => .ofAdd (l x)) a, cl⟩, g, φ, show l g = 1 from PadicInt.ext (div_self g0),
    show l φ = 0 from PadicInt.ext (by simp [hl, e]), hφ⟩

theorem exists_conj (hw : w ∈ v.prime K) (g : ↥(v.D ⊓ K)) (T) :
    ∃ x : K.toSubgroup, ↑x ∈ w.D ∧ toCl _ T x = cl K.toSubgroup T g := by
  obtain ⟨k, hk, rfl⟩ := hw
  lift k to K.toSubgroup using hk
  have hg : ↑g ∈ K.toSubgroup := g.2.2
  exact ⟨k * ⟨g, hg⟩ * k⁻¹, Place.conj_mem_D_smul.2 g.2.1, by
    rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm, cl_of_mem hg]⟩

theorem exists_pair {Q} (hS : IsPrimeSet K S) (ho : Aux.Onto K ℤ_[p] S Q) (hST : S ⊆ T) (hQT : Q ⊆ T) :
    ∃ l m : Cl K.toSubgroup T →ₜ* Multiplicative ℤ_[p], ∀ w ∈ S,
      (∃ h : K.toSubgroup, ↑h ∈ w.D ∧ l (toCl _ T h) = 1 ∧ m (toCl _ T h) = .ofAdd 1) ∧
      (w ∈ pPlaces p ∨ w.IsDeep K → ∃ g : K.toSubgroup, ↑g ∈ w.D ∧ l (toCl _ T g) = .ofAdd 1 ∧ m (toCl _ T g) = 1) := by
  have loc (w : Place p) : ∃ l m : ↥(w.D ⊓ K) →ₜ* Multiplicative ℤ_[p], (∃ h, l h = 1 ∧ m h = .ofAdd 1) ∧
      (w ∈ pPlaces p ∨ w.IsDeep K → ∃ g, l g = .ofAdd 1 ∧ m g = 1) := by
    by_cases hw : w ∈ pPlaces p ∨ w.IsDeep K
    · obtain ⟨l, m, g, h, a, b, c⟩ := exists_local_pair hw
      exact ⟨l, m, ⟨h, c⟩, fun _ => ⟨g, a, b⟩⟩
    · obtain ⟨u, -, hu⟩ := w.exists_unramChar K
      obtain ⟨φ, hφ⟩ := w.exists_isFrob K
      exact ⟨1, u, ⟨⟨φ, hφ.mem_D, hφ.mem⟩, rfl, hu _ hφ⟩, fun e => (hw e).elim⟩
  choose l m h1 h2 using loc
  obtain ⟨n, v, hv⟩ := hS.exists_reps
  choose F hF using fun f => ho.exists_cl v hv.mem hv.inj f hQT fun i =>
    .inl fun w ⟨g, hg, e⟩ => hST (e ▸ hS.stable g hg _ (hv.mem i))
  refine ⟨F fun i => l _, F fun i => m _, fun w hw => ?_⟩
  obtain ⟨i, hi⟩ := hv.surj w hw
  refine ⟨(h1 (v i)).elim fun g e => ?_, fun b => (h2 (v i) ?_).elim fun g e => ?_⟩
  swap
  · obtain ⟨k, hk, rfl⟩ := hi
    exact b.imp Place.smul_mem_pPlaces.1 fun e => by simpa using e.smul (inv_mem hk)
  all_goals
    obtain ⟨x, hx, ex⟩ := exists_conj hi g T
    exact ⟨x, hx, by rwa [ex, hF _ i g g.2, hF _ i g g.2]⟩

theorem IsHom.unram {h : K.toSubgroup → ℤ_[p]} (a : IsHom T h) (hw : w ∉ pPlaces p) (hd : ¬ w.IsDeep K) :
    Lev.Zero h w.I := by
  obtain ⟨u, hI, hu⟩ := w.exists_unramChar K
  obtain ⟨φ, hφ⟩ := w.exists_isFrob K
  obtain ⟨m, n, D, _, u', P, B, e⟩ := (isRep_one (K := K) (S := ∅)).exists_presents_local w
  let V := ((one K).res (inf_le_right : w.D ⊓ K.toSubgroup ≤ _)).cocycleFam ℤ_[p] ∅ ℚ_[p]
  have z : ∀ x ∈ localInv ((one K).tate ℤ_[p]).lin w, x = 0 := fun x hx => by_contra fun x0 =>
    hd ((hφ.isDeep_iff hw).2 (Units.ext (PadicInt.ext (smul_left_injective _ x0
      (((tate_lin ⟨φ, hφ.mem⟩ x).symm.trans (hx ⟨φ, hφ.mem⟩ hφ.mem_D)).trans (one_smul ℚ_[p] x).symm)))))
  have dim : finrank ℚ_[p] V = 1 := by
    have : D.rank + finrank ℚ_[p] V = n := Selmer.finrank_of_presents P
    rw [← D.rank_transpose, Matrix.rank, LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun y hy =>
      (B ℚ_[p]).injOn hy (Matrix.mulVec_zero _) ((z _ ((B ℚ_[p]).mapsTo hy)).trans (Matrix.mulVec_zero _).symm)),
      finrank_fin_fun] at this
    simp only [Fintype.card_unique, Dual.pDeg, if_neg hw] at e; omega
  let c (f : ↥(w.D ⊓ K) →ₜ* Multiplicative ℤ_[p]) : V := ⟨fun g _ => ((f g).toAdd : ℤ_[p]), fun a b => by ext; simp [one],
    .pi fun _ => (IsCont.padic PadicInt.p_nonunit (.id _) (continuous_toAdd.comp f.continuous)).algebraMap ℚ_[p], by simp⟩
  have hc (f g) : (c f).1 g () = ((f g).toAdd : ℤ_[p]) := rfl
  lift φ to ↥(w.D ⊓ K.toSubgroup) using ⟨hφ.mem_D, hφ.mem⟩
  obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_nonzero' (c u) fun e => by simpa [hc, hu φ hφ] using congr(($e).1 φ ())).1 dim
    (c (a.hom.comp ⟨Subgroup.inclusion inf_le_right, continuous_subtype_val.subtype_mk _⟩))
  intro g hg
  have := congr(($ht).1 ⟨g, Subgroup.mem_inf.2 ⟨w.I_le_D hg, g.2⟩⟩ ())
  rw [Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply, hc, hI _ hg] at this
  exact PadicInt.ext (this.symm.trans (mul_zero t))

theorem IsHom.exists_dir {h : K.toSubgroup → ℤ_[p]} (a : IsHom S h) :
    ∃ l : Cl K.toSubgroup S →ₜ* Multiplicative ℤ_[p], ∀ g, l (toCl _ S g) = .ofAdd (h g) :=
  (Aux.exists_cl a.hom a.unr).imp fun _ e g => cl_coe (S := S) g ▸ e g g.2

theorem descend (l : Cl K.toSubgroup T →ₜ* Multiplicative ℤ_[p]) (h : ∀ w ∈ T, w ∈ pPlaces p ∨ w.IsDeep K → w ∈ S) :
    ∃ m : Cl K.toSubgroup S →ₜ* Multiplicative ℤ_[p], ∀ g, m (toCl _ S g) = l (toCl _ T g) :=
  ((isHom_dir l).shrink fun w a b => (isHom_dir l).unram (b <| h w a <| .inl ·) (b <| h w a <| .inr ·)).exists_dir

theorem not_mem_prime (hw : w ∉ pPlaces p) (hd : ¬ w.IsDeep K) (h : v ∈ pPlaces p ∨ v.IsDeep K) : v ∉ w.prime K := by
  rintro ⟨k, hk, rfl⟩
  exact h.elim (hw ∘ Place.smul_mem_pPlaces.1) fun e => hd (by simpa using e.smul (inv_mem hk))

theorem exists_torus (h2 : p ≠ 2) (hK : K ≤ E.E) (hS : IsLevel K S) :
    ∃ (T : Set (Place p)) (l m : Cl K.toSubgroup T →ₜ* Multiplicative ℤ_[p]), IsLevel K T ∧
      (∀ w ∈ T \ pPlaces p, w.IsDeep K) ∧ (∀ w ∈ T, ∃ g : K.toSubgroup, ↑g ∈ w.D ∧ l.prod m (toCl _ T g) ≠ 1) ∧
      (∀ w ∈ S, ∃ g : K.toSubgroup, ↑g ∈ w.D ∧ m (toCl _ T g) = .ofAdd 1) ∧
      ∀ D ∈ insert (epsKer p) (Place.D '' pPlaces p), ∃ g h : K.toSubgroup, ↑g ∈ D ∧ ↑h ∈ D ∧
        l (toCl _ T g) = .ofAdd 1 ∧ m (toCl _ T g) = 1 ∧ l (toCl _ T h) = 1 ∧ m (toCl _ T h) = .ofAdd 1 := by
  obtain ⟨q, hq, -, -, -, -, he, -⟩ := chebotarev hS.toIsPrimeSet (one_mem K) Set.countable_empty
  have hd := (hq.isFrob.isDeep_iff hq.moving.not_mem_pPlaces).2 (he.trans (map_one _))
  have h1 := hS.union (q.w.isPrimeSet_prime _)
  obtain ⟨Q, hQ, -, ho⟩ := Aux.exists_onto (𝒜 := .univ) h2 (E.complex.mono hK) h1 (.of_mul fun g hg => ⟨g, hg, trivial, trivial⟩)
  obtain ⟨l, m, H⟩ := exists_pair h1.toIsPrimeSet ho Set.subset_union_left Set.subset_union_right
  have a := isHom_dir l
  have b := isHom_dir m
  let U : Set (Place p) := {w | w ∉ pPlaces p ∧ Lev.Zero (fun g => (l (toCl _ _ g)).toAdd) w.I ∧ Lev.Zero (fun g => (m (toCl _ _ g)).toAdd) w.I}
  have hU : IsStable K U := fun g hg w h => ⟨by simpa using h.1, a.prime_I ⟨g, hg, rfl⟩ h.2.1, b.prime_I ⟨g, hg, rfl⟩ h.2.2⟩
  obtain ⟨l', hl⟩ := (a.shrink (T := _ \ U) fun w x y => (of_not_not fun e => y ⟨x, e⟩).2.1).exists_dir
  obtain ⟨m', hm⟩ := (b.shrink (T := _ \ U) fun w x y => (of_not_not fun e => y ⟨x, e⟩).2.2).exists_dir
  simp only [ofAdd_toAdd] at hl hm
  simp only [← hl, ← hm] at H
  refine ⟨_, l', m', ⟨(h1.union hQ.primeSet).toIsPrimeSet.diff hU, fun w h => ⟨.inl (h1.pPlaces_subset h), (·.1 h)⟩⟩,
    fun w h => by_contra fun e => h.1.2 ⟨h.2, a.unram h.2 e, b.unram h.2 e⟩, fun w hw => ?_,
    fun w h => (H w (.inl h)).1.imp fun _ e => ⟨e.1, e.2.2⟩, fun D hD => ?_⟩
  · by_contra! e
    refine hw.2 ⟨fun h => ?_, fun g hg => (hl g).symm.trans (congrArg Prod.fst (e g (w.I_le_D hg))),
      fun g hg => (hm g).symm.trans (congrArg Prod.snd (e g (w.I_le_D hg)))⟩
    obtain ⟨g, hg, -, e'⟩ := (H w (h1.pPlaces_subset h)).1
    exact one_ne_zero (α := ℤ_[p]) (e'.symm.trans (congrArg Prod.snd (e g hg)))
  · obtain ⟨w, hw, big, le⟩ : ∃ w ∈ S ∪ q.w.prime K, (w ∈ pPlaces p ∨ w.IsDeep K) ∧ w.D ⊓ K ≤ D := by
      rcases hD with rfl | ⟨w, hw, rfl⟩
      exacts [⟨q.w, .inr (q.w.mem_prime_self _), .inr hd, hd.2⟩, ⟨w, h1.pPlaces_subset hw, .inl hw, inf_le_left⟩]
    obtain ⟨h, hh, e⟩ := (H w hw).1
    obtain ⟨g, hg, e1, e2⟩ := (H w hw).2 big
    exact ⟨g, h, le ⟨hg, g.2⟩, le ⟨hh, h.2⟩, e1, e2, e⟩

end Lev
end ArtinSoluble.C
