import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.TatePairingLocalDuality
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.LocalTatePairing
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.LimitFields

namespace ArtinAllFields.AppS
open ArtinSoluble Matrix DiscreteCohomology Dual
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {w : Place p}

namespace RamifiedPrimes₂
variable {τ φ : K.toSubgroup} {R R' M M' : Type} [Ring R] [Ring R'] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R' M']
  {α : Representation R K.toSubgroup M} {β : Representation R' K.toSubgroup M'} {c c' : K.toSubgroup → K.toSubgroup → M}

theorem z2_map (hα : IsTwist α) (hβ : IsTwist β) (f : M →+ M') (hc : c ∈ Z2 α w.D) : (fun a b => f (c a b)) ∈ Z2 β w.D :=
  ⟨hc.1.comp₂ hc.1 fun x _ => f x, fun a b d ha hb hd => by
    simpa only [map_add, hα.2, hβ.2, map_pmul hα.1 hβ.1] using congrArg f (hc.2 a b d ha hb hd)⟩

theorem triv (hw : w.IsDeep K) (hα : IsTwist α) {g : K.toSubgroup} (hg : ↑g ∈ w.D) (m : M) : α g m = m := by
  have : eps p g = 1 := hw.2 ⟨hg, g.2⟩
  rw [hα.2, this]; exact pmul_one hα.1 m

theorem comm_eq (hq : Marked.IsDeep ⟨w, τ, φ⟩ K) (hα : IsTwist α) (hc : c ∈ Z2 α w.D) (hc' : c' ∈ Z2 α w.D)
    (e : Dual.inv w c = Dual.inv w c') : c τ φ - c φ τ = c' τ φ - c' φ τ := by
  have a : ↑τ ∈ w.D := w.I_le_D hq.isTau.1.1
  have b : ↑φ ∈ w.D := hq.isFrob.mem_D
  have k := Dual.inv_add hα (sub_mem hc hc') hc'
  rw [sub_add_cancel, e, right_eq_add, Dual.inv_eq_zero_iff hα (sub_mem hc hc')] at k
  obtain ⟨u, -, hu⟩ := k
  have m : τ * φ = φ * τ := Subtype.ext (hq.deep.commute ⟨a, τ.2⟩ ⟨b, φ.2⟩)
  refine sub_eq_sub_iff_sub_eq_sub.1 ((hu τ φ a b).trans (.trans ?_ (hu φ τ b a).symm))
  rw [triv hq.deep hα a, triv hq.deep hα b, m]; abel

omit [Fact p.Prime] in
theorem tors (n : ℕ) : IsTorsionKilledByPow p (ZMod (p ^ n)) := ⟨n, fun a => by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩

open LocalPair in
theorem exists_cup (hq : Marked.IsDeep ⟨w, τ, φ⟩ K) : ∃ e : K.toSubgroup → K.toSubgroup → ℤ_[p], e τ φ - e φ τ = 1 ∧
    ∀ n, (fun a b => PadicInt.toZModPow n (e a b)) ∈ Z2 (twist K.toSubgroup (tors n)) w.D := by
  obtain ⟨f : LG K w →ₜ* _, f1, f2, -⟩ := hq.exists_coords
  refine ⟨fun a b => (f (toLoc w a)).toAdd.1 * (f (toLoc w b)).toAdd.2, ?_, fun n => ⟨?_, fun a b d ha hb hd => ?_⟩⟩
  · obtain ⟨τ, rfl⟩ := exists_incl (g := τ) (w.I_le_D hq.isTau.1.1)
    obtain ⟨φ, rfl⟩ := exists_incl (g := φ) (w := w) hq.isFrob.mem_D
    have a : f τ = _ := f1 τ rfl
    have b : f φ = _ := f2 φ rfl
    simp [a, b]
  · have l : IsLocallyConstant (PadicInt.toZModPow (p := p) n) := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
      filter_upwards [Metric.closedBall_mem_nhds x (zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) (-n))] with y h
      rwa [← RingHom.sub_mem_ker_iff, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow, ← dist_eq_norm]
    have k := continuous_toAdd.comp (map_continuous f)
    obtain ⟨U, hU⟩ := smoothOn_toLoc (l.comp_continuous k.fst)
    obtain ⟨V, hV⟩ := smoothOn_toLoc (l.comp_continuous k.snd)
    refine ⟨U ⊓ V, fun a b u v ha hb hu hv h1 h2 => ?_⟩
    simp only [map_mul]
    exact congrArg₂ (· * ·) (hU a u ha hu h1.1) (hV b v hb hv h2.2)
  · rw [triv hq.deep (isTwist_twist _ _) ha]
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩, d, rfl⟩ := And.intro (exists_incl ha) (And.intro (exists_incl hb) (exists_incl hd))
    simp only [← map_mul, toLoc_incl]
    simp only [map_mul, toAdd_mul, Prod.fst_add, Prod.snd_add, map_add]; ring

theorem exists_padic (a : ∀ n, ZMod (p ^ n)) (h : ∀ m n (le : m ≤ n), ZMod.castHom (pow_dvd_pow p le) _ (a n) = a m) :
    ∃ u : ℤ_[p], ∀ n, PadicInt.toZModPow n u = a n :=
  have k (m n) (le : m ≤ n) : (ZMod.castHom (pow_dvd_pow p le) _).comp (Polynomial.eval₂RingHom (Int.castRingHom _) (a n)) =
      Polynomial.eval₂RingHom (Int.castRingHom _) (a m) := Polynomial.ringHom_ext' (Subsingleton.elim _ _) (by simpa using h m n le)
  ⟨PadicInt.lift k .X, fun n => by simpa using RingHom.congr_fun (PadicInt.lift_spec k n) .X⟩

theorem exists_unit (hq : Marked.IsDeep ⟨w, τ, φ⟩ K) : ∃ u : ℤ_[p]ˣ, ∀ (R M : Type) [Ring R] [AddCommGroup M] [Module R M]
    (α : Representation R K.toSubgroup M), IsTwist α → ∀ c ∈ Z2 α w.D, Dual.inv w c = pmul (u : ℤ_[p]) (c τ φ - c φ τ) := by
  have t (n) := isTwist_twist K.toSubgroup (tors n)
  obtain ⟨e, e1, he⟩ := exists_cup hq
  obtain ⟨u, hu⟩ := exists_padic (fun n => Dual.inv w fun a b => PadicInt.toZModPow n (e a b)) fun m n le =>
    (Dual.inv_map (t n) (tors m) (ZMod.castHom (pow_dvd_pow p le) _).toAddMonoidHom (he n)).symm.trans
      (Dual.inv_congr fun a b _ _ => RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow _ _ le) _)
  choose d hd d1 using fun n => Dual.inv_surj (t n) w 1
  have key {R M : Type} [Ring R] [AddCommGroup M] [Module R M] {α : Representation R K.toSubgroup M} (hα : IsTwist α) {c}
      (hc : c ∈ Z2 α w.D) {n} (f : ZMod (p ^ n) →+ M) (h : f 1 = Dual.inv w c) : c τ φ - c φ τ = f (d n τ φ - d n φ τ) := by
    rw [comm_eq hq hα hc (z2_map (t n) hα f (hd n)) (by rw [Dual.inv_map (t n) hα.1 f (hd n), d1, h]), map_sub]
  have one (n) : PadicInt.toZModPow n u * (d n τ φ - d n φ τ) = 1 :=
    (key (t n) (he n) (.mulLeft (PadicInt.toZModPow n u)) ((mul_one _).trans (hu n))).symm.trans (by rw [← map_sub, e1, map_one])
  have : Fact (1 < p ^ 1) := ⟨by simpa using (Fact.out : p.Prime).one_lt⟩
  have := IsLocalHom.of_surjective _ (ZMod.ringHom_surjective (PadicInt.toZModPow (p := p) 1))
  lift u to ℤ_[p]ˣ using this.1 u (.of_mul_eq_one _ (one 1))
  refine ⟨u, fun R M _ _ _ α hα c hc => ?_⟩
  obtain ⟨n, hn⟩ := hα.1
  obtain ⟨f, h⟩ : ∃ f : ZMod (p ^ n) →+ M, f 1 = Dual.inv w c :=
    ⟨ZMod.lift _ ⟨zmultiplesHom M (Dual.inv w c), (natCast_zsmul _ _).trans (hn _)⟩, by
      rw [← Int.cast_one, ZMod.lift_coe]; exact one_zsmul _⟩
  rw [key hα hc f h, ← map_pmul (tors n) hα.1, pmul_zmod, one, h]

end RamifiedPrimes₂

noncomputable def deepUnit (K : LimitField p) (q : Marked p) : ℤ_[p]ˣ :=
  Classical.epsilon fun u => ∀ τ φ : K.toSubgroup, ↑τ = q.τ → ↑φ = q.φ → ∀ (R M : Type) [Ring R] [AddCommGroup M] [Module R M]
    (α : Representation R K.toSubgroup M), IsTwist α → ∀ c ∈ Z2 α q.w.D, Dual.inv q.w c = pmul (u : ℤ_[p]) (c τ φ - c φ τ)

section Finite
variable {q : Marked p} {τ φ : K.toSubgroup} {R R' M M' A : Type} [Ring R] [Ring R'] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R' M'] [AddCommGroup A] {α ρ : Representation R K.toSubgroup M} {ρ' : Representation R' K.toSubgroup M'}

theorem dual_inv_deep (hα : IsTwist α) (hq : q.IsDeep K) {c} (hc : c ∈ Z2 α q.w.D) (hτ : ↑τ = q.τ) (hφ : ↑φ = q.φ) :
    Dual.inv q.w c = pmul (deepUnit K q : ℤ_[p]) (c τ φ - c φ τ) := by
  refine Classical.epsilon_spec (p := fun u : ℤ_[p]ˣ => ∀ τ φ : K.toSubgroup, ↑τ = q.τ → ↑φ = q.φ →
    ∀ (R M : Type) [Ring R] [AddCommGroup M] [Module R M] (α : Representation R K.toSubgroup M), IsTwist α →
      ∀ c ∈ Z2 α q.w.D, Dual.inv q.w c = pmul (u : ℤ_[p]) (c τ φ - c φ τ)) ?_ τ φ hτ hφ R M α hα c hc
  refine (RamifiedPrimes₂.exists_unit (w := q.w) (τ := τ) (φ := φ) (by rwa [hτ, hφ])).imp fun u h τ' φ' a b => ?_
  rwa [Subtype.ext (a.trans hτ.symm), Subtype.ext (b.trans hφ.symm)]

theorem deepUnit_mul_tame (hq : q.IsDeep K) (hu : q.w.I ≤ K) : deepUnit K q * q.w.tame q.τ = 1 := by
  refine PadicInt.ext_of_toZModPow.1 fun n => ?_
  have t := isTwist_twist K.toSubgroup (RamifiedPrimes₂.tors n)
  obtain ⟨c, hc, e⟩ := Dual.inv_surj t q.w 1
  have := dual_inv_deep (τ := ⟨_, hq.isTau.1.2⟩) (φ := ⟨_, hq.isFrob.mem⟩) t hq hc rfl rfl
  rw [← Dual.inv_deep t hq hu hc rfl rfl] at this
  simpa [e, pmul_zmod] using this.symm

theorem dual_pair_deep {B : M →+ M' →+ A} (hB : IsPairing ρ ρ' B) (hq : q.IsDeep K) {h h'} (hh : h ∈ Z1 ρ q.w.D)
    (hh' : h' ∈ Z1 ρ' q.w.D) (hτ : ↑τ = q.τ) (hφ : ↑φ = q.φ) :
    Dual.pair q.w B h h' = pmul (deepUnit K q : ℤ_[p]) (B (h τ) (ρ' τ (h' φ)) - B (h φ) (ρ' φ (h' τ))) := by
  have a : ↑τ ∈ q.w.D := hτ ▸ q.w.I_le_D hq.isTau.1.1
  have b : ↑φ ∈ q.w.D := hφ ▸ hq.isFrob.mem_D
  rw [Dual.pair, dual_inv_deep (isTwist_twist _ _) hq (cupOneOne_mem_Z2 hB hh hh') hτ hφ, cupOneOne, cupOneOne, hh'.2 τ φ a b, hh'.2 φ τ b a,
    add_sub_cancel_left, add_sub_cancel_left]

end Finite

variable {A R X ι : Type} [CommRing A] [CommRing R] [Algebra A R] [AddCommGroup X] [Module A X] [Fintype ι] [DecidableEq ι]

section
open LocalPair
variable [IsNoetherianRing A] [IsLocalRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A] {τ φ : LG K w}

theorem localInv_deep {c : LG K w → LG K w → X} (h : IsTwo A c) (hq : Marked.IsDeep ⟨w, τ, φ⟩ K) (ψ : ℤ_[p] →+* A) :
    LocalPair.inv A c = ψ (deepUnit K ⟨w, τ, φ⟩) • (c τ φ - c φ τ) := by
  obtain ⟨P, _, _, _, f, c, hc, rfl⟩ := h.exists_finite
  rw [hc.inv_map, ← map_sub, ← map_smul]
  refine congrArg f (eq_of_killed A fun Y _ _ k g => ?_)
  rw [map_smul, ← hc.inv_map, (hc.map g).inv_disc k, ← k.pmul h.p_mem]
  exact (dual_inv_deep (isTwist_twist _ _) hq ((hc.map g).mem_Z2 k) (τ := incl w τ) (φ := incl w φ) rfl rfl).trans
    (by simp only [toLoc_incl, map_sub])

theorem localPair_deep (hp : (p : A) ∈ nonunits A) {r : MatRep (LG K w) ι R} {h h'} (hh : IsContCocycle A r.lin ∅ h)
    (hh' : IsContCocycle A (r.tate A).lin ∅ h') (hq : Marked.IsDeep ⟨w, τ, φ⟩ K) (ψ : ℤ_[p] →+* A) :
    LocalPair.pair A h h' = ψ (deepUnit K ⟨w, τ, φ⟩) • (h τ ⬝ᵥ r.tate A τ *ᵥ h' φ - h φ ⬝ᵥ r.tate A φ *ᵥ h' τ) :=
  (localInv_deep (isTwo_cup hp hh hh') hq ψ).trans (by simp [hh'.mul])

end

open Tate
variable [CA.IsCNL A] {τ φ : Loc K.toSubgroup w}

theorem cocycleInvariant_eq_commutator_of_isDeep {c : Loc K.toSubgroup w → Loc K.toSubgroup w → X} (h : IsTateTwistTwoCocycle A c) (hq : Marked.IsDeep ⟨w, τ, φ⟩ K)
    (ψ : ℤ_[p] →+* A) : localInvariantCoeff A c = ψ (deepUnit K ⟨w, τ, φ⟩) • (c τ φ - c φ τ) := by
  obtain ⟨N, c, _, hc, rfl⟩ := h.exists_finite
  rw [hc.localInvariant_map, ← map_sub, ← map_smul]
  refine congrArg _ (eq_of_discrete A fun Y _ _ f n hY => ?_)
  obtain ⟨α, hα, e⟩ := hY.twist K h.p_mem
  let _ := Module.compHom Y ψ
  have := dual_inv_deep hα hq ((hc.map f).mem_Z2 hY e) (τ := toK τ) (φ := toK φ) rfl rfl
  rw [pmul_eq_smul hα.tors, toD_toK, toD_toK] at this
  rwa [map_smul, ← hc.hasInv Y f n hY, map_sub]

theorem tate_pair_deep [Module R X] [IsScalarTower A R X] {r r' : MatRep (Loc K.toSubgroup w) ι R} (t : IsTate A r r') {h h'}
    (hh : IsContCocycle A (r.tensor X) ∅ h) (hh' : IsContCocycle A r'.lin ∅ h') (hq : Marked.IsDeep ⟨w, τ, φ⟩ K) (ψ : ℤ_[p] →+* A) :
    Tate.pair A h h' = ψ (deepUnit K ⟨w, τ, φ⟩) • (md A (h τ) (r'.lin τ (h' φ)) - md A (h φ) (r'.lin φ (h' τ))) := by
  rw [Tate.pair, cocycleInvariant_eq_commutator_of_isDeep (t.isC2_cup hh hh') hq ψ, cup_eq hh', cup_eq hh']

end ArtinAllFields.AppS
