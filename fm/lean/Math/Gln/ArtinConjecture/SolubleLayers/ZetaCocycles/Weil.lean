import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.FormCusp
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ArtinReciprocityProof
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.LocalGroups
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists

noncomputable section
namespace ArtinSoluble.Z
open Filter Topology
open LocalCorrespondence.LF (deg)
variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_tauSeq {L : LimitField p} {G} (h : IsFieldSeq L.toSubgroup G) (v : ℕ → QPlace) :
    ∃ τ : ℕ → GQ, (∀ m, τ m ∈ (v m).I ⊓ G m) ∧ (Place.ofSeq p v).IsTau L (ofSeq p τ) := by
  classical
  obtain ⟨t, ⟨tI, tL⟩, d⟩ := ArtinSoluble.Cheb.exists_isTau L (Place.ofSeq p v)
  have near : ∀ a : ℤ_[p], ∀ᶠ b in 𝓝 a, b ∣ a := fun a => by
    rcases eq_or_ne a 0 with rfl | ne
    · simp
    filter_upwards [(IsUltrametricDist.isOpen_sphere (0 : ℤ_[p]) (norm_ne_zero_iff.2 ne)).mem_nhds (x := a) (by simp),
      eventually_ne_nhds ne] with b e b0
    exact ⟨⟨a / b, by simp [mem_sphere_zero_iff_norm.1 e, ne]⟩, Subtype.ext (mul_div_cancel₀ _ (PadicInt.coe_ne_zero.2 b0)).symm⟩
  obtain ⟨_, ⟨s, hs, rfl⟩, a, b⟩ := ((mem_closure_iff_frequently.1 ((Place.I_ofSeq v).le tI)).and_eventually
    ((((Place.ofSeq p v).continuous_tame.tendsto t).eventually (near _)).and (L.isOpen.eventually_mem tL))).exists
  refine ⟨fun m => if s m ∈ (v m).I ⊓ G m then s m else 1, fun m => by dsimp only; split_ifs with h; exacts [h, one_mem _], ?_⟩
  rw [show ofSeq p _ = ofSeq p s from ofSeq_congr ((Eventually.and hs ((h s).1 b)).mono fun m k => if_pos (c := s m ∈ (v m).I ⊓ G m) (e := 1) k)]
  exact ⟨⟨(Place.I_ofSeq v).ge (ofSeq_mem_limSub hs), b⟩, fun σ h => a.trans (d σ h)⟩

structure Weil (k : IntermediateField ℚ Qb) [NumberField k] (v : QPlace) (w : RamanujanSelberg.Pl k) where
  i : Qb →+* (LocalCorrespondence.lf w).Kb
  θ : (LocalCorrespondence.lf w).W →* GQ
  isOver : RegularReciprocity.St.Over w i
  img : ∀ u, RegularReciprocity.St.IsWeilGroupImage i u (θ u)
  mem : ∀ u, θ u ∈ v.D ⊓ k.fixingSubgroup
  dense : ∀ g ∈ v.D ⊓ k.fixingSubgroup, g ∈ closure (Set.range θ)
  inertia : ∀ s ∈ v.I ⊓ k.fixingSubgroup, ∃ u, deg u = 0 ∧ θ u = s
  frob : ∀ u, deg u = -1 → IsFrob k.fixingSubgroup v (θ u)
  smooth : ∀ U : LocalCorrespondence.WD (LocalCorrespondence.lf w) 1, ∃ O : OpenSubgroup GQ, ∀ u, deg u = 0 → θ u ∈ O → U.ρ u = 1

namespace Weil

set_option maxHeartbeats 600000 in
theorem nonempty (k : IntermediateField ℚ Qb) [NumberField k] (v : QPlace) : Nonempty (Weil k v (WeilDeligneTheory.ptP k inferInstance v.ideal v.isMaximal).v) := by
  let x := WeilDeligneTheory.ptP k inferInstance v.ideal v.isMaximal
  obtain ⟨⟨_, _, _, i, alg, _, θ, eq, dg, _, sm⟩, h, hc⟩ := LocalCorrespondence.Fin0.modelExistsAtPoint_holds (LocalCorrespondence.lf x.v) x (.refl _) ⟨fun _ => rfl, rfl⟩
  dsimp only at h; subst h
  dsimp only at hc; subst hc
  have d : ∀ u, WeilDeligneTheory.IsDeg k v.ideal (θ u) (deg u) := fun u => dg u ▸ WeilDeligneTheory.isDeg_deg (k := k) (P := v.ideal) (θ u).2
  refine ⟨i, (Subgroup.subtype _).comp θ.toMonoidHom, alg, eq, fun u => (ArtinSoluble.C.Zeta.ArtinReciprocity.D_eq k v).ge (WeilDeligneTheory.weilGroup_le_loc (k := k) (P := v.ideal) (θ u).2), fun g hg => ?_, fun s hs => ?_,
    fun u h => ArtinSoluble.C.Zeta.ArtinReciprocity.isFrob (h ▸ d u), fun U => ?_⟩
  · exact map_mem_closure continuous_subtype_val (ArtinSoluble.C.Zeta.ArtinReciprocity.dense_W x ⟨g, (ArtinSoluble.C.Zeta.ArtinReciprocity.D_eq k v).le hg⟩)
      (Set.forall_mem_range.2 (θ.surjective.forall.2 fun u => ⟨u, rfl⟩))
  · obtain ⟨u, hu⟩ := θ.surjective ⟨s, WeilDeligneTheory.localInertiaGroup_le_weilGroup (k := k) (P := v.ideal) hs⟩
    exact ⟨u, (dg u).symm.trans (by rw [hu]; exact WeilDeligneTheory.deg_eq_zero_of_mem_localInertiaGroup (k := k) (P := v.ideal) hs), congrArg Subtype.val hu⟩
  · obtain ⟨N, _, h⟩ := (sm 1 U.ρ).1 U.smooth
    exact ⟨⟨_, N.fixingSubgroup_isOpen⟩, fun u a b => (congrArg U.ρ (θ.symm_apply_apply u)).symm.trans <|
      h (θ u) ((WeilDeligneTheory.isDeg_zero (k := k) (P := v.ideal)).1 (a ▸ d u)) b⟩

theorem exists_diagonal {x n} {U : Fin n → LocalCorrespondence.WD x 1} {V : LocalCorrespondence.WD x n} (h : LocalCorrespondence.WD.IsSum U 0 V) :
    ∃ V', V.Iso V' ∧ V'.N = 0 ∧ ∀ u, V'.ρ u = .diagonal fun j => (U j).ρ u 0 0 := by
  obtain ⟨-, j, top, h⟩ := h
  obtain ⟨X, eX⟩ : IsUnit (Matrix.of fun a i => j i a 0) := Matrix.mulVec_surjective_iff_isUnit.1 <|
    (LinearMap.range_eq_top (f := Matrix.mulVecLin _)).1 <| top_unique <| top.ge.trans <| iSup_le fun i _ ⟨y, e⟩ =>
      ⟨Pi.single i (y 0), e ▸ funext fun a => by simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩
  let ρ : x.W →* Matrix (Fin n) (Fin n) ℂ := ⟨⟨fun u => .diagonal fun j => (U j).ρ u 0 0, by simp⟩, by simp [Matrix.mul_apply]⟩
  have e : ∀ u, V.ρ u * X = X * ρ u := fun u => by
    ext a i
    refine Eq.trans ?_ (Matrix.mul_diagonal ..).symm
    simpa [eX, Matrix.mul_apply, LocalCorrespondence.LF.nrm] using congrFun₂ ((h i).2 u) a 0
  refine ⟨⟨ρ, 0, ?_, .zero, by simp, fun u => ?_⟩, Form.FC.iso_symm ⟨X, ?_, e⟩, rfl, fun _ => rfl⟩
  · exact Subgroup.isOpen_mono (H₁ := V.ρ.ker) (H₂ := ρ.ker) (fun u (k : _ = _) => X.mul_right_inj.1 (by rw [← e, k]; simp)) V.smooth
  · exact (LinearEquiv.isSemisimple_iff _ _ (Matrix.toLin'OfInv X.inv_mul X.mul_inv)
      ((Matrix.mulVecLin_mul X.val (ρ u)).symm.trans (e u ▸ Matrix.mulVecLin_mul (V.ρ u) X.val))).2 (V.ss u)
  · ext a i
    have : (U i).N 0 0 = 0 := by simpa [Matrix.trace] using Matrix.isNilpotent_trace_of_isNilpotent (U i).nil
    simpa [eX, Matrix.mul_apply, this] using congrFun₂ (h i).1 a 0

section
variable {z : ℂ_[p]} (h : ‖z - 1‖ < 1)

theorem norm_nat {m : ℕ} : ‖(m : ℂ_[p])‖ < 1 ↔ p ∣ m := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_natCast_lt_one_iff]

include h

theorem norm_eq : ‖z‖ = 1 := by
  simpa [h.le] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := z - 1) (y := 1) (by simpa using h.ne)

theorem norm_pow_sub (n : ℕ) : ‖z ^ n - 1‖ ≤ ‖z - 1‖ := by
  rw [← geom_sum_mul, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one (by simp [norm_eq h]))

theorem norm_zpow_sub (n : ℤ) : ‖z ^ n - 1‖ ≤ ‖z - 1‖ := by
  have z0 : z ≠ 0 := by rintro rfl; simp at h
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using norm_pow_sub h n
  · rw [zpow_neg, zpow_natCast, ← one_div, div_sub_one (pow_ne_zero n z0), norm_div, norm_sub_rev]
    simpa [norm_eq h] using norm_pow_sub h n

theorem norm_geom (n : ℕ) : ‖∑ i ∈ .range n, z ^ i - n‖ ≤ ‖z - 1‖ := by
  simpa using IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (s := .range n) (norm_nonneg _) fun i _ => norm_pow_sub h i

theorem exists_pow_near {r : ℝ} (hr : 0 < r) : ∃ n > 0, ‖z ^ n - 1‖ < r := by
  obtain ⟨j, lt⟩ := exists_pow_lt_of_lt_one hr (max_lt h (norm_nat.2 (dvd_refl p)))
  refine ⟨p ^ j, NeZero.pos _, lt.trans_le' ?_⟩
  clear lt
  induction j with
  | zero => simpa using h.le
  | succ j ih =>
    rw [pow_succ, pow_mul, ← geom_sum_mul, norm_mul, pow_succ', ← sub_add_cancel (∑ _ ∈ _, _) (p : ℂ_[p])]
    exact mul_le_mul ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max_right _
      ((norm_geom ((norm_pow_sub h _).trans_lt h) p).trans (norm_pow_sub h _)))) ih (norm_nonneg _) (by positivity)

theorem eq_one {m : ℕ} (d : ¬ p ∣ m) (e : z ^ m = 1) : z = 1 := by
  rw [← sub_eq_zero, ← geom_sum_mul, mul_eq_zero, sub_eq_zero] at e
  exact e.resolve_left fun e => d (norm_nat.1 (by simpa [e] using (norm_geom h m).trans_lt h))
end

theorem extend {W : Type} [Group W] {H : Subgroup GQ} (θ : W →* GQ) (m : ∀ u, θ u ∈ H) (d : ∀ g ∈ H, g ∈ closure (Set.range θ))
    (f : W →* ℂ_[p]) (b : ∀ u, ‖f u‖ = 1) (h : ∀ r > 0, ∃ O : OpenSubgroup GQ, ∀ u, θ u ∈ O → ‖f u - 1‖ < r) :
    ∃ γ, IsChar H .univ γ ∧ ∀ u, γ (θ u) = f u := by
  let t := θ.codRestrict H m
  let _ : TopologicalSpace W := .induced t inferInstance
  have i : IsDenseInducing t := ⟨⟨rfl⟩, fun g => closure_subtype.2 (by rw [← Set.range_comp]; exact d g g.2)⟩
  have c : Continuous (i.extend f) := i.continuous_extend_of_cauchy fun g => Metric.cauchy_iff.2 ⟨(i.comap_nhds_neBot g).map _, fun r hr => by
    obtain ⟨O, h⟩ := h r hr
    refine ⟨_, image_mem_map (preimage_mem_comap ((O.isOpen.preimage (f := fun x : H => g.1⁻¹ * x) (by fun_prop)).mem_nhds (by simp))), ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨x, rfl⟩ := mul_left_surjective y x
    rw [dist_eq_norm, map_mul, ← mul_sub_one, norm_mul, b, one_mul]
    exact h x (by simpa [t, mul_assoc] using O.mul_mem (O.inv_mem hy) hx)⟩
  have e : ∀ u, i.extend f (t u) = f u := by
    have := i.isInducing.topologicalGroup t
    refine i.extend_eq (continuous_of_continuousAt_one f (Metric.continuousAt_iff'.2 fun r hr => (h r hr).elim fun O h => ?_))
    exact ((O.isOpen.preimage i.continuous.subtype_val).eventually_mem (by simp)).mono fun u k => by simpa [dist_eq_norm] using h u k
  obtain ⟨γ, eγ⟩ := Subtype.val_injective.surjective_comp_right (i.extend f)
  rw [← eγ] at c e
  refine ⟨γ, ⟨continuousOn_iff_continuous_restrict.2 c, by simpa using e 1, fun x hx y hy => ?_, by simp⟩, e⟩
  exact i.dense.induction_on₂ (p := fun x y : H => γ (x * y).1 = γ x * γ y) (isClosed_eq (c.comp continuous_mul) (c.fst'.mul c.snd'))
    (fun x y => by rw [← map_mul]; exact (e _).trans ((f.map_mul x y).trans (congrArg₂ _ (e x) (e y)).symm)) ⟨x, hx⟩ ⟨y, hy⟩

theorem exists_pow_mem (O : OpenSubgroup GQ) : ∃ e > 0, ∀ g : GQ, g ^ e ∈ O :=
  have := O.toSubgroup.finiteIndex_of_finite_quotient
  ⟨_, Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero, fun g => O.normalCore_le (O.normalCore.pow_index_mem g)⟩

variable {k : IntermediateField ℚ Qb} [NumberField k] {v : QPlace} {w : RamanujanSelberg.Pl k} (W : Weil k v w) {Φ : (LocalCorrespondence.lf w).W}

theorem eq_θ {u g} (h : RegularReciprocity.St.IsWeilGroupImage W.i u g) : g = W.θ u := AlgEquiv.ext fun z => W.i.injective ((h z).trans (W.img u z).symm)

theorem deg_mul {x : LocalCorrespondence.LF} (a b : x.W) : deg (a * b) = deg a + deg b := rfl

theorem deg_zpow {x : LocalCorrespondence.LF} (u : x.W) (n : ℤ) : deg (u ^ n) = n * deg u :=
  (MonoidHom.mk' (fun u : x.W => Multiplicative.ofAdd (deg u)) deg_mul).map_zpow u n

theorem decomp {x : LocalCorrespondence.LF} {Φ : x.W} (hΦ : deg Φ = -1) (u) : ∃ (i : _) (n : ℤ), deg i = 0 ∧ u = i * Φ ^ n :=
  ⟨u * Φ ^ deg u, -deg u, by simp [deg_mul, deg_zpow, hΦ]⟩

theorem exists_dvd (hΦ : deg Φ = -1) {N : ℕ} (N0 : N ≠ 0) : ∃ O : OpenSubgroup GQ, ∀ i (n : ℤ), deg i = 0 → W.θ (i * Φ ^ n) ∈ O → (N : ℤ) ∣ n := by
  have : k.fixingSubgroup.FiniteIndex := @Subgroup.finiteIndex_of_finite_quotient _ _ _ (Subgroup.quotient_finite_of_isOpen _ k.fixingSubgroup_isOpen)
  have f0 : resDeg k.fixingSubgroup v ≠ 0 := mt (Subgroup.relIndex_eq_zero_of_le_left le_sup_left)
    (by rw [Subgroup.inf_relIndex_left]; exact Subgroup.FiniteIndex.index_ne_zero)
  obtain ⟨q, eq⟩ : ∃ q, q = v.char ^ resDeg k.fixingSubgroup v := ⟨_, rfl⟩
  have q1 : 1 < q := eq ▸ Nat.one_lt_pow f0 v.char_prime.one_lt
  have lt := Nat.one_lt_pow N0 q1
  have : NeZero (q ^ N - 1) := ⟨by omega⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (q ^ N - 1)
  have cop : (q ^ N - 1).Coprime v.char := .coprime_dvd_right (dvd_pow (eq ▸ dvd_pow_self _ f0) N0)
    ((Nat.coprime_self_sub_left lt.le).2 (by simp))
  have pw : ∀ {g : GQ} {a : ℕ}, g ζ = ζ ^ a → ∀ n : ℕ, (g ^ n) ζ = ζ ^ a ^ n := fun e n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, AlgEquiv.mul_apply, e, map_pow, ih, pow_succ, pow_mul]
  have fr : ∀ u, deg u = -1 → (W.θ u)⁻¹ ζ = ζ ^ q := fun u h => by
    obtain ⟨φ, hφ, m⟩ := (W.frob u h).2
    have a := pw (hφ.inv_apply_root cop hζ.1) (resDeg k.fixingSubgroup v)
    have b : ((φ ^ resDeg k.fixingSubgroup v)⁻¹ * W.θ u)⁻¹ ζ = ζ := QPlace.apply_root_of_mem_I (inv_mem m) cop hζ.1
    rw [← b, ← map_pow, b, eq, ← a, ← AlgEquiv.mul_apply]; congr 1; group
  let S := MulAction.stabilizer GQ ζ
  refine ⟨⟨S, stabilizer_isOpen_of_isIntegral ζ⟩, fun i n hi (h : _ ∈ S) => ?_⟩
  have mi : W.θ i ∈ S := inv_mem_iff.1 <| (W.θ Φ)⁻¹.injective <| by
    rw [fr Φ hΦ, ← fr (i * Φ) (by simp [deg_mul, hi, hΦ]), map_mul]; rfl
  rw [map_mul, mul_mem_cancel_left mi, map_zpow] at h
  have m : (W.θ Φ)⁻¹ ^ n.natAbs ∈ S := by obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg <;> simpa using h
  have e := (pw (fr Φ hΦ) _).symm.trans m
  rw [← pow_sub_one_mul (by positivity), mul_eq_right₀ (hζ.ne_zero this.1), hζ.pow_eq_one_iff_dvd, Nat.dvd_iff_mod_eq_zero,
    Nat.pow_sub_one_mod_pow_sub_one] at e
  exact Int.natCast_dvd.2 (Nat.dvd_of_mod_eq_zero (of_not_not fun c => by have := Nat.one_lt_pow c q1; omega))

theorem char_aux {x : LocalCorrespondence.LF} {Φ : x.W} {H I : Subgroup GQ} (θ : x.W →* GQ) (mem : ∀ u, θ u ∈ H) (dense : ∀ g ∈ H, g ∈ closure (Set.range θ))
    (inertia : ∀ s ∈ I, ∃ u, deg u = 0 ∧ θ u = s)
    (dvd : ∀ N : ℕ, N ≠ 0 → ∃ O : OpenSubgroup GQ, ∀ i (n : ℤ), deg i = 0 → θ (i * Φ ^ n) ∈ O → (N : ℤ) ∣ n)
    (ι : ℂ →+* ℂ_[p]) (U : LocalCorrespondence.WD x 1) (sm : ∃ O : OpenSubgroup GQ, ∀ u, deg u = 0 → θ u ∈ O → U.ρ u = 1)
    (hΦ : deg Φ = -1) {a : ℕ} (a0 : 0 < a) (h : ‖ι (U.ρ Φ 0 0) ^ a - 1‖ < 1) :
    ∃ γ, (IsChar H .univ γ ∧ ∀ u, γ (θ u) = ι (U.ρ u 0 0)) ∧
      ((∀ u, deg u = 0 → ‖ι (U.ρ u 0 0) - 1‖ < 1) → ∀ᶠ n : ℕ in atTop, ∀ g ∈ I, γ g ^ p ^ n = 1) := by
  obtain ⟨O, sm⟩ := sm
  obtain ⟨f, ef⟩ : ∃ f : x.W →* ℂ_[p], ∀ u, ι (U.ρ u 0 0) = f u := ⟨ι.toMonoidHom.comp (Matrix.detMonoidHom.comp U.ρ), by simp⟩
  replace sm : ∀ u, deg u = 0 → θ u ∈ O → f u = 1 := fun u a b => by simp [← ef, sm u a b]
  simp only [ef] at h ⊢
  obtain ⟨e, e0, he⟩ := exists_pow_mem O
  have fin : ∀ u, deg u = 0 → f u ^ e = 1 := fun u d => map_pow f u e ▸ sm _ (by rw [← zpow_natCast, deg_zpow, d, mul_zero]) (by simp [he])
  refine (extend θ mem dense f (fun u => ?_) fun r hr => ?_).imp fun γ hγ => ⟨hγ, fun s => ?_⟩
  · obtain ⟨i, n, d, rfl⟩ := decomp hΦ u
    have r : ∀ {z : ℂ_[p]} {n : ℕ}, 0 < n → ‖z ^ n‖ = 1 → ‖z‖ = 1 := fun n h => (pow_eq_one_iff_of_nonneg (norm_nonneg _) n.ne').1 (by rwa [← norm_pow])
    simp only [f.map_mul, f.map_zpow, norm_mul, norm_zpow, one_zpow, mul_one, r a0 (norm_eq h), r (z := f i) e0 (by rw [fin i d, norm_one])]
  · obtain ⟨b, b0, lt⟩ := exists_pow_near h hr
    obtain ⟨O', dv⟩ := dvd (a * b * e) (by positivity)
    refine ⟨O ⊓ O', fun u ⟨(m : _ ∈ O), m'⟩ => ?_⟩
    obtain ⟨i, n, d, rfl⟩ := decomp hΦ u
    obtain ⟨n, rfl⟩ := dv i n d m'
    simp only [map_mul, map_zpow, zpow_mul, zpow_natCast, pow_mul, map_pow] at m ⊢
    rw [sm i d ((mul_mem_cancel_right (zpow_mem (he _) n)).1 m), one_mul, ← zpow_natCast _ e, ← zpow_mul]
    exact (norm_zpow_sub ((norm_pow_sub h b).trans_lt h) _).trans_lt lt
  · obtain ⟨j, m, nd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd e0.ne' p hp.1.ne_one
    filter_upwards [eventually_ge_atTop j] with n le g hg
    obtain ⟨u, d, rfl⟩ := inertia g hg
    rw [hγ.2, ← pow_mul_pow_sub p le, pow_mul, eq_one ((norm_pow_sub (s u d) (p ^ j)).trans_lt (s u d)) nd (by rw [← pow_mul, fin u d]), one_pow]

theorem exists_char_pro (ι : ℂ →+* ℂ_[p]) (U : LocalCorrespondence.WD (LocalCorrespondence.lf w) 1) (hΦ : deg Φ = -1) {a : ℕ} (a0 : 0 < a) (h : ‖ι (U.ρ Φ 0 0) ^ a - 1‖ < 1) :
    ∃ γ, (IsChar (v.D ⊓ k.fixingSubgroup) .univ γ ∧ ∀ u, γ (W.θ u) = ι (U.ρ u 0 0)) ∧
      ((∀ u, deg u = 0 → ‖ι (U.ρ u 0 0) - 1‖ < 1) → ∀ᶠ n : ℕ in atTop, ∀ g ∈ v.I ⊓ k.fixingSubgroup, γ g ^ p ^ n = 1) :=
  char_aux W.θ W.mem W.dense W.inertia (fun _ => W.exists_dvd hΦ) ι U (W.smooth U) hΦ a0 h

end Weil
end ArtinSoluble.Z
