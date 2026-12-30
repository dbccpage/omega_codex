import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.HeckeFamily.Defs
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.HeckeFamily.Gluing
import Gln.ArtinConjecture.SolubleLayers.Algebra.Determinants.AbsolutelyIrreducible
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Basic

namespace ArtinSoluble.R.HeckeFamilyGluing

open Topology Matrix

variable {p : ℕ} [Fact p.Prime] (D : Setting p) {A B R : Type} [CommRing A] [CommRing B] [CommRing R] {S : Set (Place p)}

theorem cyclotomicCharacterK_apply (g : D.GK) : D.cyclotomicCharacterK g = eps p g := rfl

theorem cyc : Rigid.Cyc D.cyclotomicCharacterK D.cK := by
  refine ⟨fun g => by simp only [cyclotomicCharacterK_apply, D.coe_conj_complexConjugation, _root_.map_mul, map_inv, mul_inv_cancel_comm], fun g => ?_⟩
  have hc : Continuous fun x : D.GK => (eps p x : ℤ_[p]) :=
    Units.continuous_val.comp ((eps p).continuous.comp continuous_subtype_val)
  obtain ⟨x, hx⟩ : (eps p g : ℤ_[p]) ∈ Set.range fun x : D.GK => (eps p x : ℤ_[p]) * eps p x := by
    refine (isCompact_range (hc.mul hc)).isClosed.closure_subset (Metric.mem_closure_range_iff.2 fun e he => ?_)
    obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p he
    obtain ⟨m, hm⟩ := (D.p_odd.pow (n := k)).add_one
    refine ⟨g ^ m, lt_of_le_of_lt ?_ hk⟩
    have h1 : (p : ℤ_[p]) ∣ eps p g - 1 := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]
      simp [D.eps_K g g.2]
    have h2 := ((pow_dvd_pow _ k.le_succ).trans (dvd_sub_pow_of_dvd_sub h1 k)).mul_right (eps p g : ℤ_[p])
    rw [dist_comm, dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
    rw [sub_mul, ← pow_succ, hm, pow_add] at h2
    simpa using h2
  exact ⟨x, Units.ext hx.symm⟩

theorem exists_field {U : Set (𝔾 p)} (hU : IsOpen U) {g : 𝔾 p} (hg : g ∈ U) : ∃ M : LimitField p, ∀ x ∈ M, g * x ∈ U := by
  obtain ⟨M, hM⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hU.preimage (f := (g * ·)) (by fun_prop)) (by simpa using hg)
  exact ⟨M.toOpenSubgroup, fun x hx => hM hx⟩

theorem exists_good {U : Set (𝔾 p)} (hU : IsOpen U) {g : 𝔾 p} (hg : g ∈ U) (hK : g ∈ D.K) (he : eps p g = 1) :
    ∃ x ∈ U, D.IsNontrivialInGamma x ∧ eps p x = 1 := by
  obtain ⟨M, hM⟩ := exists_field hU hg
  obtain ⟨x, h1, -, h2, h3⟩ := D.exists_goodElt hK M
  exact ⟨_, hM x h1, h3, by simp [he, h2]⟩

structure GoodFrob (w : Place p) (φ : D.GK) : Prop where
  notMem : w ∉ D.pR
  good : D.Good w
  deep : w.IsDeep D.K
  frob : w.IsFrob D.K φ
  le : w.D ≤ D.K
  eps : eps p φ = 1

theorem exists_frob (hS : IsPrimeSet D.K S) {U : Set D.GK} (hU : IsOpen U) {g : D.GK} (hg : g ∈ U) (he : eps p g = 1) :
    ∃ φ ∈ U, ∃ w ∉ S, GoodFrob D w φ := by
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hU
  obtain ⟨x, h1, h2, h3⟩ := exists_good D hO hg g.2 he
  obtain ⟨M, hM⟩ := exists_field (hO.inter D.isOpen_goodElt) ⟨h1, h2⟩
  obtain ⟨q, hq, hD, -, hn, -, e, -, h⟩ :=
    chebotarev (hS.union D.isGoodModulus_basePlaces.toIsPrimeSet) h2.1 (Set.countable_singleton M)
  have h := hM _ (h M rfl).2
  rw [mul_inv_cancel_left] at h
  have hn := hn 1
  rw [one_smul] at hn
  have hp : q.w ∉ pPlaces p := fun h => hn (.inr (.inl h))
  exact ⟨⟨q.φ, hq.isFrob.1⟩, h.1, q.w, fun h => hn (.inl h), fun h => hn (.inr h), (D.good_iff hp hq.isFrob).2 h.2,
    (hq.isFrob.isDeep_iff hp).2 (e.trans h3), hq.isFrob, hD, e.trans h3⟩

theorem mem_closure {C : Set D.GK} (h : ∀ w φ, GoodFrob D w φ → φ ∈ C) {g : D.GK} (he : eps p g = 1) : g ∈ closure C :=
  mem_closure_iff.2 fun _ hU hg =>
    let ⟨φ, h1, w, _, h2⟩ := exists_frob D D.isGoodModulus_basePlaces.toIsPrimeSet hU hg he; ⟨φ, h1, h w φ h2⟩

theorem eq_of_frob [IsNoetherianRing A] {a b : D.GK → A} (ha : IsCont A a) (hb : IsCont A b)
    (h : ∀ w φ, GoodFrob D w φ → a φ = b φ) (g : D.GK) (he : D.cyclotomicCharacterK g = 1) : a g = b g :=
  (ha.isClosed_eq hb).closure_subset (mem_closure D h he)

theorem N_le_levelKer : D.N ≤ D.levelKer S := le_sup_left.trans (Subgroup.le_topologicalClosure _)

theorem mem_levelKer {g : D.GK} (h : g ∈ inertiaOff D.K.toSubgroup S) : (g : 𝔾 p) ∈ D.levelKer S :=
  let ⟨_, hw, h⟩ := h; Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_right (I_le_ramKer _ hw ⟨h, g.2⟩))

theorem eq_one_of_levelKer [IsNoetherianRing A] [Algebra A R] {r : MatRep D.GK (ZMod p) R} (h : r.IsRep A S)
    (hS : IsStable D.K S) (hN : ∀ x : D.GK, (x : 𝔾 p) ∈ D.N → r x = 1) (x : D.GK) (hx : (x : 𝔾 p) ∈ D.levelKer S) :
    r x = 1 := by
  have : D.levelKer S ≤ (MonoidHom.ker r).map D.K.toSubgroup.subtype := Subgroup.topologicalClosure_minimal _
    (sup_le (fun x hx => ⟨⟨x, D.N_le_K hx⟩, hN _ hx, rfl⟩) fun x hx => ⟨⟨x, ramKer_le _ _ hx⟩, h.ramKer hS hx, rfl⟩)
    (isClosed_map_subtype (h.cont.isCont.isClosed_eq (.const 1)))
  obtain ⟨y, hy, e⟩ := this hx
  exact Subtype.ext e ▸ hy

theorem exists_mul_c {γ : 𝔾 p} (h : γ ∈ D.F) (hE : γ ∉ D.E.E) : ∃ k ∈ D.kF, γ = k * D.c :=
  ⟨γ * D.c⁻¹, ⟨mul_mem h (D.F.toSubgroup.inv_mem D.c_mem_F), (Subgroup.mul_mem_iff_of_index_two D.E.index_eq).2
    (iff_of_false hE (inv_mem_iff.not.2 D.c_notMem_E))⟩, by simp⟩

theorem conj_mem_kF {γ g : 𝔾 p} (h : γ ∈ D.F) (hg : g ∈ D.kF) : γ * g * γ⁻¹ ∈ D.kF :=
  ⟨mul_mem (mul_mem h hg.1) (D.F.toSubgroup.inv_mem h), (Subgroup.normal_of_index_eq_two D.E.index_eq).conj_mem _ hg.2 _⟩

theorem subalgebra_eq_top {κ n : Type} [Field κ] [Fintype n] [DecidableEq n] (Y : Subalgebra κ (Matrix n n κ))
    (h1 : ∀ i j, i ≠ j → ∃ d, diagonal d ∈ Y ∧ d i ≠ d j) (h2 : ∀ i j, ∃ y ∈ Y, y i j ≠ 0) (x : Matrix n n κ) : x ∈ Y := by
  have h3 (i : n) : single i i (1 : κ) ∈ Y := by
    let Z := Y.comap (diagonalAlgHom κ)
    choose! d hd hne using h1 i
    have : ∏ j ∈ Finset.univ.erase i, (d j i - d j j)⁻¹ • (d j - d j j • 1) ∈ Z := prod_mem fun j hj =>
      Z.smul_mem (sub_mem (hd j (Finset.ne_of_mem_erase hj).symm) (Z.smul_mem Z.one_mem _)) _
    rw [← diagonal_single]
    show Pi.single i 1 ∈ Z
    convert this using 1
    ext k
    rw [Finset.prod_apply]
    by_cases e : k = i
    · rw [e, Finset.prod_eq_one fun j hj => by
        simpa using inv_mul_cancel₀ (sub_ne_zero.2 (hne j (Finset.ne_of_mem_erase hj).symm)), Pi.single_eq_same]
    · rw [Finset.prod_eq_zero (i := k) (by simpa using e) (by simp), Pi.single_eq_of_ne e]
  rw [matrix_eq_sum_single x]
  refine sum_mem fun i _ => sum_mem fun j _ => ?_
  obtain ⟨y, hy, h⟩ := h2 i j
  simpa [h] using Y.smul_mem (mul_mem (mul_mem (h3 i) hy) (h3 j)) (x i j / y i j)

variable {U : Subgroup (𝔾 p)} {r : MatRep U (ZMod p) A} (a : ZMod p → 𝔾 p → A)
  (hr : ∀ g i j, r g i j = if i = D.act g j then a j g else 0)

include hr in
theorem irreducibleAt_monomial [IsDomain B] (f : A →+* B) (G₀ : Subgroup U) (ha : ∀ j g, IsUnit (a j g))
    (h1 : ∀ i j, i ≠ j → ∃ g ∈ G₀, (g : 𝔾 p) ∈ D.K1 ∧ f (a i g) ≠ f (a j g))
    (h2 : ∀ i j, ∃ g ∈ G₀, i = D.act g j) : (Det.of r).IrreducibleAt G₀ (RingHom.ker f) := by
  let F := (algebraMap B (FractionRing B)).comp f
  refine (Det.irreducibleAt_of_span (f := F) (r := r.map F) (Det.map_of _ _) (eq_top_iff.2 fun x _ => ?_)).mono le_rfl
    fun x hx => by simpa [F] using hx
  have := Algebra.adjoin_eq_span (FractionRing B) (G₀.toSubmonoid.map (r.map F) : Set (Matrix (ZMod p) (ZMod p) (FractionRing B)))
  rw [Submonoid.closure_eq] at this
  refine this.le (subalgebra_eq_top _ (fun i j h => ?_) (fun i j => ?_) x)
  · obtain ⟨g, hg, hK, h⟩ := h1 i j h
    refine ⟨fun k => F (a k g), Algebra.subset_adjoin ⟨g, hg, ?_⟩, by simpa [F] using h⟩
    ext k l
    by_cases e : k = l <;> simp [hr, D.act_K1 hK, e]
  · obtain ⟨g, hg, h⟩ := h2 i j
    exact ⟨_, Algebra.subset_adjoin ⟨g, hg, rfl⟩, by simpa [hr, h] using ((ha j g).map F).ne_zero⟩

include hr in
theorem trace_monomial (hU : U ≤ D.F) {g g' : U} (e : (g' : 𝔾 p) = D.c * g * D.c⁻¹)
    (h : ∀ j, D.act g j = j → a (-j) g' * a j g = 1) : (r g').trace = (r g⁻¹).trace := by
  refine (Fintype.sum_equiv (Equiv.neg _) _ _ fun j => ?_).symm
  have h1 : D.act g' (-j) = -D.act g j := by
    rw [← D.act_c, ← D.act_mul (hU g'.2) D.c_mem_F, e, inv_mul_cancel_right, D.act_mul D.c_mem_F (hU g.2), D.act_c]
  have h2 (x : U) (h : j = D.act x j) : j = D.act (x⁻¹ : U) j := by
    simpa [← h] using D.act_mul (hU x⁻¹.2) (hU x.2) j
  simp only [diag, Equiv.neg_apply]
  by_cases k : j = D.act g j
  · have := congr_fun₂ (_root_.map_mul r g⁻¹ g) j j
    simp [mul_apply, hr g, ← k] at this
    rw [hr g', h1, ← k, if_pos rfl]
    linear_combination -a (-j) g' * this - r g⁻¹ j j * h j k.symm
  · rw [hr, hr, h1, if_neg fun h => k (by simpa using h2 _ h), if_neg (by simpa using k)]

theorem exists_ξ_ne (M : LimitField p) {i j : ZMod p} (h : i ≠ j) :
    ∃ g ∈ M, g ∈ D.K1 ∧ eps p g = 1 ∧ D.ξ i g ≠ D.ξ j g := by
  obtain ⟨m, hm⟩ := D.ξ_open
  obtain ⟨g, hg, he, hx⟩ := hm (Pi.mulSingle i (.ofAdd 1))
  obtain ⟨k, hk, -, hM⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := M.toSubgroup) Subgroup.FiniteIndex.index_ne_zero g
  have hp (l) : D.ξ l (g ^ k) = D.ξ l g ^ k := map_pow (D.ξHom l) ⟨g, hg⟩ k
  refine ⟨_, hM, pow_mem hg k, by simp [he], fun e => ?_⟩
  have := congr_fun (congrArg Multiplicative.toAdd e) ⟨0, by have := D.le_d; have := D.seven_le; omega⟩
  simp [hp, hx, h.symm, hk.ne', (Fact.out : p.Prime).ne_zero] at this

theorem exists_act (i j : ZMod p) : ∃ g ∈ D.cyclotomicCharacterK.ker, i = D.act g j := by
  obtain ⟨g, hg, h1, h2⟩ := (Setting.Layer.isAnticyclotomic_top (D := D)).abelian.exists_rot (i - j)
  exact ⟨⟨g, D.Kω_le_K hg⟩, h2, by simp [D.act_Kω hg, h1]⟩

theorem irreducibleAt_V : (Det.of D.V₀).IrreducibleAt D.cyclotomicCharacterK.ker ⊥ :=
  have : IsDomain (MvPowerSeries (Fin D.d) (ZMod p)) := NoZeroDivisors.to_isDomain _
  irreducibleAt_monomial D (fun j g => (D.θ₀ (D.ξ j g)).1) (D.V_apply _) (.id _) _ (fun _ _ => Units.isUnit _)
    (fun _ _ h => let ⟨g, h0, h1, h2, h3⟩ := exists_ξ_ne D D.K h
      ⟨⟨g, h0⟩, h2, h1, fun e => h3 (D.θ₀_injective (Units.ext e))⟩) (exists_act D)

end ArtinSoluble.R.HeckeFamilyGluing
