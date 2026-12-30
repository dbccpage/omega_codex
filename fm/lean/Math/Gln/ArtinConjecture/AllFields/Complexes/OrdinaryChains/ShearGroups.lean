import Gln.ArtinConjecture.AllFields.Chains.Corestriction
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Trace
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Tori.Main
noncomputable section
open scoped Classical
open Function Filter Topology
namespace ArtinAllFields.Cx.Shear
open Ch Sys Corestriction₄ Lc
open Kron (IsTest IsDist Site kuhn)
attribute [-simp] Subgroup.coe_subtype
variable {p g : ℕ} [Fact p.Prime] {R W Δ I Y Y₀ Q : Type} [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W] [Group Δ] [IsMulCommutative Δ]
  [AddCommGroup Q] [TopologicalSpace Q] [TopologicalSpace Y₀] {e : Q →+ Fin g → ℚ_[p]}

theorem lc_algebraMap (nil : IsNilpotent (p : R)) : IsLocallyConstant (algebraMap ℤ_[p] R) := by
  obtain ⟨m, hm⟩ := nil
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  filter_upwards [Metric.closedBall_mem_nhds x (zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) (-m))] with y hy
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 (mem_closedBall_iff_norm.1 hy))
  rw [← sub_eq_zero, ← map_sub, hz]; simp [hm]

theorem exists_tr (ad : IsAdic p e) (nil : IsNilpotent (p : R)) : ∃ c : List Q → Set Q → R, (transSite R (fun x y : Q => x + y) id).IsCocycle g c ∧
    (∀ U, IsTest .univ U → IsLocallyConstant fun v : Fin (g + 1) → Q => c (.ofFn v) U) ∧
    ∃ (t₀ : Fin g → Q) (U : _), IsTest .univ U ∧ ∀ᶠ t in 𝓝 t₀, (∀ i, (t i + ·) '' U = U) ∧ kuhn (c · U) (fun T => ∑ i ∈ T, t i) = 1 := by
  have := ad.group; have := ad.t2
  have : ContinuousSMul Unit Q := ⟨continuous_snd⟩
  obtain ⟨L, hL, -⟩ := Tori.exists_lat ad univ_mem
  obtain ⟨tr, ⟨co, ct, t₀, U, hU, fix, one⟩, -⟩ := ad.exists_trace (H := Unit) 1 fun γ => by
    rw [show DistribSMul.toAddMonoidHom Q γ = .id Q from rfl]; exact ⟨1, L, by simp, hL, by simp⟩
  refine ⟨fun s U => algebraMap ℤ_[p] R (tr (s.map (·, 1)) U), ⟨⟨by ext; simp [co.nil], fun s _ U V a b c => by simp [co.dist _ trivial U V a b c],
    fun s U _ a b => by simp [co.supp _ U trivial a b], ?_⟩, fun s l => by ext; rw [co.deg _ (by simpa)]; simp, fun s U _ a => ?_⟩, fun U a => ?_,
    t₀, U, hU, .and (eventually_all.2 fun i => ?_) ?_⟩
  · rintro _ ⟨x, rfl⟩ s U _ a
    simpa [comp_def] using congrArg (algebraMap _ R) (co.sym _ ⟨(x, 1), rfl⟩ (s.map (·, 1)) U trivial a)
  · simpa [ArtinSoluble.Z.K.map_cob, ArtinSoluble.Z.K.cob_map] using congrArg (algebraMap _ R) (co.closed (s.map (·, 1)) U trivial a)
  · simp only [List.map_ofFn]
    exact (lc_algebraMap nil).comp_continuous ((ct U a).comp (f := fun (v : Fin (g + 1) → Q) i => (v i, (1 : Unit))) (by fun_prop))
  · have pe := Tori.periodic (Tori.box_mem (R := ℤ) (𝒮 := ⊤) hU (f := (1 : Unit → ℤ)) trivial)
    filter_upwards [(Continuous.tendsto' (f := fun t : Fin g → Q => -t i + t₀ i) (by fun_prop) t₀ 0 (by simp)).eventually pe] with t h
    refine .trans (Set.ext fun x => ?_) (fix i)
    simpa [add_assoc] using congrArg (· = 1) (h () (-t₀ i + x))
  · have : Continuous fun t : Fin g → Q => kuhn (tr · U) fun T => (∑ i ∈ T, t i, 1) :=
      continuous_finset_sum _ fun π _ => ((ct U hU).comp (by fun_prop)).const_smul (π.sign : ℤ)
    filter_upwards [((lc_algebraMap nil).comp_continuous this).eventually_eq t₀] with t h
    simp only [comp_apply, one, map_one] at h
    simpa only [kuhn, map_sum, map_zsmul, List.map_ofFn, comp_def] using h

theorem quasiIso_corestriction_of_isDense [Nonempty I] {Φ : Sys R Δ I (Y × Q → W)} {𝒮 Z} {b : Y → Y₀} {τ} (k : IsAffSys p Φ 𝒮 Z b τ) (ad : IsAdic p e) (H : Subgroup Δ)
    (de : ∀ y, IsDense p fun γ : H => τ γ y) : IsQuasiIsomorphism (cor Φ H) := by
  obtain ⟨c, co, sm, t₀, U, hU, ev⟩ := exists_tr ad k.nil
  obtain ⟨pos, o, p0, pc, pe⟩ : ∃ (pos : I → Y₀ → Q) (o : I), (∀ y, pos o y = 0) ∧ (∀ i, Continuous (pos i)) ∧ ∀ γ i y, pos (Φ.act γ i) y = τ γ y + pos i y := by
    obtain ⟨fr, h⟩ := k.valid.exists_coord
    obtain ⟨i⟩ := ‹Nonempty I›
    exact ⟨fun i => τ (fr i), Φ.act (fr i)⁻¹ i, fun y => by simpa [h] using (k.dense y).mul 1 1, fun _ => k.cont _, fun γ i y => by simp [h, (k.dense y).mul]⟩
  have key {Δ : Type} [Group Δ] [IsMulCommutative Δ] {Φ : Sys R Δ I (Y × Q → W)} {τ} (k : IsAffSys p Φ 𝒮 Z b τ)
      (pe : ∀ γ i y, pos (Φ.act γ i) y = τ γ y + pos i y) := k.isTrace ad (fun y s => c (s.map (pos · y)))
    (fun y => ⟨⟨co.nil, fun _ => co.dist _, fun _ => co.supp _, by
      rintro _ ⟨γ, rfl⟩ s U _ a
      simpa [comp_def, pe] using co.sym _ ⟨τ γ y, rfl⟩ (s.map (pos · y)) U trivial a⟩, fun s l => co.deg _ (by simpa),
      fun s U _ a => (ArtinSoluble.Z.K.cob_map _ _ _).symm.trans (co.closed _ U trivial a)⟩)
    (fun s U a => by
      by_cases l : s.length = g + 1
      · obtain ⟨v, rfl⟩ := ArtinSoluble.Z.K.exists_ofFn l
        simp only [List.map_ofFn]; exact (sm U a).comp_continuous (continuous_pi fun i => pc (v i))
      · exact .of_constant _ fun _ _ => by simp [co.deg, l])
    fun y => by
      obtain ⟨t, t1, t2⟩ := (DenseRange.piMap fun _ : Fin g => (k.dense y).dense).mem_nhds ev
      have (l : List (Fin g)) : pos (Φ.act (l.map t).prod o) y = (l.map fun j => τ (t j) y).sum := by
        induction l with
        | nil => simp [k.valid.act_one, p0]
        | cons _ _ ih => rw [List.map_cons, List.prod_cons, k.valid.act_mul, pe, ih]; simp
      refine ⟨o, t, U, hU, t1, (congrArg IsUnit (Eq.trans ?_ t2)).mpr isUnit_one⟩
      simp only [torus, kuhn, List.map_ofFn, comp_def, this, Finset.sum_map_toList, Pi.map_apply]
  have : IsMulCommutative H := ⟨⟨fun _ _ => Subtype.ext (IsMulCommutative.is_comm.comm _ _)⟩⟩
  have fin {M : Type} [AddCommGroup M] [Module R M] {c} {S : Submodule R M} (A : Φ.IsTrace g c S) (B : (Φ.res H.subtype).IsTrace g c S) : IsQuasiIsomorphism (cor Φ H) := by
    have e (x) : Φ.desc c (cor Φ H x) = Sys.desc _ c x :=
      Ch.ind (fun s a m => by rw [cor_of, A.desc_of m, B.desc_of m]) (fun _ _ a b => by simp only [map_add, a, b]) x
    have z (x) : Φ.desc c (d x) = 0 := Ch.ind (fun s a m => (A.desc_d k.valid m).trans (A.closed s a m)) (fun _ _ a b => by simp [a, b]) x
    have m (x) : Φ.desc c x ∈ S := Ch.ind (fun s a m => A.desc_of m ▸ A.mem s a m) (fun _ _ a b => by simpa using add_mem a b) x
    refine ⟨fun x y a b => B.inj x a (by rw [← e, ← b, z]), fun y a => ?_⟩
    obtain ⟨x, x1, x2⟩ := B.surj _ (m y)
    obtain ⟨t, ht⟩ := A.inj (cor Φ H x - y) (by simp [(isHom_cor k.valid H).comm, x1, a]) (by simp [e, x2])
    exact ⟨x, t, x1, by simp [ht]⟩
  exact fin (key k pe) (key (Φ := Φ.res H.subtype) (τ := fun γ => τ γ)
    ⟨k.nil, k.valid.res _ Subtype.val_injective, fun _ => k.ρ _, k.sub, k.null, k.basis, k.cut, k.compact, fun _ => k.cont _, de⟩ fun _ => pe _)

variable [TopologicalSpace Y] [T2Space Y] {O : Set Y} {𝒮 : Submodule R (Y → W)}

omit [AddCommGroup Q] in
theorem mem_schwartzTensor_iff_isSchwartz [T2Space Q] (hS : ∀ f, f ∈ 𝒮 ↔ IsSch O f) {h : Y × Q → W} : h ∈ schwartzTensor Q 𝒮 ↔ IsSch {z : Y × Q | z.1 ∈ O} h := by
  refine ⟨fun m => ?_, fun s => mem_schwartzTensor.2 ⟨⟨?_, ?_, Set.subset_univ _⟩, fun x => (hS _).2
    (s.precomp (e := (·, x)) (LeftInverse.isClosedEmbedding (f := Prod.fst) (fun _ => rfl) continuous_fst (by fun_prop)))⟩⟩
  · induction m using Submodule.span_induction with
    | mem _ m =>
      obtain ⟨f, hf, U, hU, rfl⟩ := m
      rw [hS] at hf
      refine ⟨?_, .intro (hf.compact.isCompact.prod hU.compact) fun z n => ite_eq_right_iff.2 fun u => image_eq_zero_of_notMem_tsupport fun t => n ⟨t, u⟩,
        fun z n => hf.sub (ite_ne_right_iff.1 n).2⟩
      simpa using ((IsSch.ite hU (1 : ℤ)).smooth.comp_continuous continuous_snd).comp₂ (hf.smooth.comp_continuous continuous_fst) (fun (n : ℤ) (w : W) => n • w)
    | zero => exact .zero
    | add _ _ _ _ a b => exact a.add b
    | smul r _ _ a => exact a.const_smul r
  · refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
    filter_upwards [(s.compact.isCompact.image continuous_fst).eventually_forall_of_forall_eventually (x₀ := x) (P := fun x' y => h (y, x') = h (y, x))
      fun y _ => (((s.smooth.comp_continuous continuous_swap).eventually_eq (x, y)).and
        ((s.smooth.comp_continuous (continuous_snd.prodMk (continuous_const (y := x)))).eventually_eq (x, y))).mono fun _ h => h.1.trans h.2.symm] with x' k
    ext y
    by_cases m : y ∈ Prod.fst '' tsupport h
    · exact k y m
    · have this (x) : h (y, x) = 0 := image_eq_zero_of_notMem_tsupport fun t => m ⟨_, t, rfl⟩
      simp [this]
  · exact .intro (s.compact.isCompact.image continuous_snd) fun x m => funext fun y => image_eq_zero_of_notMem_tsupport (f := h) fun t => m ⟨_, t, rfl⟩

variable {A X : Type} [AddCommGroup A] [TopologicalSpace A] [T2Space A] [LocallyCompactSpace A] [TotallyDisconnectedSpace A] [TopologicalSpace X]

omit [AddCommGroup A] in
theorem exists_test {C V : Set A} (c : IsCompact C) (o : IsOpen V) (l : C ⊆ V) : ∃ U, IsTest V U ∧ C ⊆ U := by
  refine c.induction_on ⟨∅, ⟨isCompact_empty, isOpen_empty, by simp⟩, le_rfl⟩ (fun _ _ l ⟨U, a, b⟩ => ⟨U, a, l.trans b⟩)
    (fun _ _ ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, ⟨a.1.union c.1, a.2.union c.2, Set.union_subset a.3 c.3⟩, Set.union_subset_union b d⟩) fun x m => ?_
  obtain ⟨D, a, b, c⟩ := exists_compact_subset o (l m)
  obtain ⟨U, u, m, l⟩ := loc_compact_Haus_tot_disc_of_zero_dim.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 b)
  exact ⟨U, mem_nhdsWithin_of_mem_nhds (u.2.mem_nhds m), U, ⟨a.of_isClosed_subset u.1 l, u.2, l.trans c⟩, le_rfl⟩

theorem qis_cor_schwartz_of_isDense [Nonempty I] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y] (ad : IsAdic p e) (nil : IsNilpotent (p : R)) (j : Q →+ A)
    (cl : IsClosedEmbedding j) (E : Y × A ≃ₜ X) {Φ : Sys R Δ I (X → W)} (v : Φ.Valid) (τ : Δ → Y → Q) (H : Subgroup Δ)
    (ρ : ∀ γ h y a, Φ.ρ γ h (E (y, a)) = h (E (y, a - j (τ γ y)))) (sub : ∀ s h, h ∈ Φ.sub s ↔ IsSch {x | (E.symm x).1 ∈ O} h)
    (null : ∀ s h, h ∈ Φ.null s ↔ ∀ y x, h (E (y, j x)) = 0) (cont : ∀ γ, Continuous (τ γ)) (de : ∀ y, IsDense p (τ · y))
    (de' : ∀ y, IsDense p fun γ : H => τ γ y) : IsQuasiIsomorphism (cor Φ H) := by
  have := ad.group; have := ad.t2
  let 𝒮 : Submodule R (Y → W) := ⟨⟨⟨{h | IsSch O h}, IsSch.add⟩, IsSch.zero⟩, fun r _ h => h.const_smul r⟩
  have hS (f) : f ∈ 𝒮 ↔ IsSch O f := .rfl
  let Ψ : Sys R Δ I (Y × Q → W) := ⟨Φ.act, fun γ h z => h (z.1, z.2 - τ γ z.1), fun _ => schwartzTensor Q 𝒮, fun _ => vanish R W .univ⟩
  have one (y) : τ 1 y = 0 := by simpa using (de y).mul 1 1
  have w : Ψ.Valid := ⟨v.act_one, v.act_mul, v.free, fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩, by simp [Ψ, one], by simp [Ψ, (de _).mul, sub_sub],
    fun _ _ _ _ => le_rfl, fun _ _ _ _ => le_rfl, fun γ _ h m => (mem_schwartzTensor_iff_isSchwartz hS).2 (((mem_schwartzTensor_iff_isSchwartz hS).1 m).precomp (e := fun z : Y × Q => (z.1, z.2 - τ γ z.1))
      (LeftInverse.isClosedEmbedding (f := fun z : Y × Q => (z.1, z.2 + τ γ z.1)) (fun _ => by simp) (by fun_prop) (by fun_prop))), fun _ _ _ m _ _ => m _ trivial⟩
  refine of_stalks (Ψ := Ψ) (f := fun (h : X → W) (z : Y × Q) => h (E (z.1, j z.2))) ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, by simp [ρ, Ψ],
    fun s _ h m => (mem_schwartzTensor_iff_isSchwartz hS).2 ?_, fun s _ h _ n _ _ => (null s h).1 n _ _⟩ v w (fun s h _ n => (null s h).2 fun y x => n (y, x) trivial) (fun s => ?_)
    (quasiIso_corestriction_of_isDense (𝒮 := 𝒮) (Z := .univ) (b := id) ⟨nil, w, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, loc_compact_Haus_tot_disc_of_zero_dim,
      fun f (m : IsSch O f) U u => m.of_le (LocallyConstant.indicator ⟨f, m.smooth⟩ u).2 (by simp +contextual),
      fun f (m : IsSch O f) => ⟨_, m.compact, subset_tsupport f⟩, cont, de⟩ ad H de')
  · simpa using ((sub s h).1 m).precomp (e := fun z : Y × Q => E (z.1, j z.2)) (E.isClosedEmbedding.comp (f := Prod.map id j)
      ⟨IsEmbedding.id.prodMap cl.1, by rw [Set.range_prodMap, Set.range_id]; exact isClosed_univ.prod cl.2⟩)
  · refine (Submodule.span_le (p := (Φ.sub s).map (LinearMap.funLeft R W fun z : Y × Q => E (z.1, j z.2)))).2 ?_
    rintro _ ⟨f, hf, U, hU, rfl⟩
    obtain ⟨V, o, rfl⟩ := cl.isOpen_iff.1 hU.isOpen
    obtain ⟨U, u, l⟩ := exists_test (hU.compact.image cl.continuous) o (Set.image_preimage_subset _ _)
    refine ⟨_, (sub s _).2 (((mem_schwartzTensor_iff_isSchwartz hS).1 (Submodule.subset_span ⟨f, hf, U, ⟨u.1, u.2, Set.subset_univ _⟩, rfl⟩)).precomp E.symm.isClosedEmbedding), ?_⟩
    have this (x) : j x ∈ U ↔ j x ∈ V := ⟨fun m => u.3 m, fun m => l ⟨x, m, rfl⟩⟩
    ext z; simp [this]

end ArtinAllFields.Cx.Shear
