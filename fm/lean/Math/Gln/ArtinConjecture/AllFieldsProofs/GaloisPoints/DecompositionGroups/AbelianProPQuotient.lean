import Gln.ArtinConjecture.AllFields.GaloisPoints.LocalGenerators
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.AllFields.Monodromy.LocalFiniteGeneration
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.LocalEulerCharacteristic.CocycleCount
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.DecompositionGroups.EulerCharacteristic
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.YLocal
open ArtinSoluble Filter Topology ArtinAllFields ArtinAllFields.Gal
open Multiplicative (ofAdd toAdd)
variable {p : ℕ} [Fact p.Prime]

theorem closure_eq_top {P : Type} [Group P] [Finite P] (hP : IsPGroup p P) (C : Subgroup P)
    (h : ∀ f : P →* Multiplicative (ZMod p), (∀ x ∈ C, f x = 1) → f = 1) : C = ⊤ := by
  by_contra hC
  obtain ⟨M, hM, hCM⟩ := (eq_top_or_exists_le_coatom C).resolve_left hC
  have : Group.IsNilpotent P := hP.isNilpotent
  have : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hM
  have : Nontrivial (P ⧸ M) := QuotientGroup.nontrivial_iff.2 hM.1
  obtain ⟨a, ha⟩ := exists_ne (1 : P ⧸ M)
  have top : Subgroup.zpowers a = ⊤ := by
    refine Subgroup.comap_injective (QuotientGroup.mk'_surjective M) (hM.2 _ ?_ |>.trans (Subgroup.comap_top _).symm)
    refine lt_of_le_of_ne (fun x hx => ?_) fun e => ?_
    · simp [(QuotientGroup.eq_one_iff x).2 hx]
    · obtain ⟨b, hb⟩ := QuotientGroup.mk'_surjective M a
      have : b ∈ (Subgroup.zpowers a).comap (QuotientGroup.mk' M) := by simp [hb]
      exact ha (hb ▸ (QuotientGroup.eq_one_iff b).2 (e ▸ this))
  let _ : CommGroup (P ⧸ M) := { (inferInstance : Group (P ⧸ M)) with
    mul_comm := fun x y => by
      obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 (top ▸ Subgroup.mem_top x)
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 (top ▸ Subgroup.mem_top y)
      exact (Commute.zpow_zpow_self a i j).eq }
  obtain ⟨f, hf⟩ := ArtinAllFields.LocalFinite.exists_char (p := p) (G := P ⧸ M) (hP.to_quotient M)
  obtain ⟨x, hx⟩ := hf (ofAdd 1)
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective M x
  have := DFunLike.congr_fun (h (f.comp (QuotientGroup.mk' M)) fun y hy => by
    simp [(QuotientGroup.eq_one_iff y).2 (hCM hy)]) b
  exact one_ne_zero (α := ZMod p) (hx.symm.trans this)

theorem continuous_toZModPow (a : ℕ) : Continuous (PadicInt.toZModPow a : ℤ_[p] → ZMod (p ^ a)) := by
  refine continuous_of_continuousAt_zero (PadicInt.toZModPow a).toAddMonoidHom ?_
  rw [ContinuousAt, nhds_discrete (ZMod (p ^ a)), tendsto_pure]
  filter_upwards [(IsUltrametricDist.isOpen_closedBall (0 : ℤ_[p]) (r := (p : ℝ) ^ (-(a : ℤ)))
    (zpow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne p)))).mem_nhds (Metric.mem_closedBall_self (by positivity))] with x hx
  rw [Metric.mem_closedBall, dist_zero_right, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
    RingHom.mem_ker] at hx
  simpa using hx

variable {E : ImagQuad p} {F : Fld E} {v : F.Prime}

def proj (v : F.Prime) : Dec v →ₜ* v.H :=
  (toCl v.D Set.univ).comp ⟨{ toFun := fun g => ⟨g.1.1, g.2, g.1.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl },
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

theorem proj_surjective : Function.Surjective (proj v) := fun x => by
  obtain ⟨g, rfl⟩ := toCl_surjective v.D Set.univ x
  exact ⟨⟨⟨g, g.2.2⟩, g.2.1⟩, rfl⟩

theorem mem_Tors {h : Dec v} : ↑h ∈ Tors v ↔ IsOfFinOrder (proj v h) := by
  have : cl v.D Set.univ (h.1 : 𝔾 p) = proj v h := dif_pos (show h.1.1 ∈ v.D from ⟨h.2, h.1.2⟩)
  show _ ∧ _ ↔ _
  rw [this]
  exact and_iff_right h.2

theorem exists_factor {A : Type} [CommGroup A] [TopologicalSpace A] (f : Dec v →ₜ* A)
    (sep : ∀ a, (∀ U : OpenSubgroup A, (∃ n : ℕ, ∀ b : A, b ^ p ^ n ∈ U) → a ∈ U) → a = 1) :
    ∃ f' : v.H →ₜ* A, ∀ g, f' (proj v g) = f g := by
  let f1 : v.D →ₜ* A := f.comp ⟨{ toFun := fun g => ⟨⟨g.1, g.2.2⟩, g.2.1⟩, map_one' := rfl, map_mul' := fun _ _ => rfl },
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  have k : clKer v.D Set.univ ≤ f1.toMonoidHom.ker := fun x hx =>
    sep _ fun U hU => clKer_le_comap_open f1 U hU (fun _ h => (h trivial).elim) hx
  exact ⟨⟨QuotientGroup.lift _ f1.toMonoidHom k, continuous_quot_lift _ f1.continuous⟩, fun g => rfl⟩

theorem sep_zmod (a : ℕ) (x : Multiplicative (ZMod (p ^ a)))
    (h : ∀ U : OpenSubgroup (Multiplicative (ZMod (p ^ a))), (∃ n : ℕ, ∀ b, b ^ p ^ n ∈ U) → x ∈ U) : x = 1 :=
  h ⟨⊥, isOpen_discrete _⟩ ⟨a, fun b => Subgroup.mem_bot.2 (Multiplicative.toAdd.injective (by simp))⟩

theorem exists_basis (hF : F.F1) (hv : Wild v) :
    ∃ (s : Dec v) (g : Fin (v.place.locDeg F.G + 1) → Dec v)
      (l : Fin (v.place.locDeg F.G + 1) → Dec v →ₜ* Multiplicative ℤ_[p]),
    (∀ i j, l i (g j) = .ofAdd (if i = j then 1 else 0)) ∧ (∀ h : Dec v, ↑h ∈ Tors v ↔ ∀ i, l i h = 1) ∧
    ↑s ∈ Tors v ∧ (∃ c : Dec v →ₜ* Multiplicative (ZMod p), c s = .ofAdd 1 ∧ ∀ i, c (g i) = 1) ∧
    F.σ (g 0) ≠ 0 ∧ (∀ i ≠ 0, F.ε (g i) = 1) ∧
    ∀ (H : Type) [Group H] (f : Dec v →* H), IsLocallyConstant f → IsPGroup p f.range →
      f.range = Subgroup.closure (insert (f s) (Set.range (f ∘ g))) := by
  classical
  have : IsFiniteZpModule p v.H := ArtinAllFields.LocalFinite.zpFinite F.K v.place Set.univ
  obtain ⟨n, e, he⟩ := IsFiniteZpModule.exists_equiv (p := p) v.H
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℕ, ∀ t : CommGroup.torsion v.H, t ^ p ^ a₀ = 1 := by
    have := IsFiniteZpModule.subgroup (p := p) (CommGroup.torsion v.H) IsFiniteZpModule.isClosed_torsion
    exact IsFiniteZpModule.exists_pow_mem (⟨⊥, isOpen_discrete _⟩ : OpenSubgroup (CommGroup.torsion v.H))
  let T := CommGroup.torsion v.H
  let bas (i : Fin n) : v.H := e.symm (1, ofAdd (Pi.single i 1))
  have split : ∀ x : v.H, x = e.symm ((e x).1, 1) * e.symm (1, (e x).2) := fun x => by
    rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul, Prod.mk.eta, e.symm_apply_apply]
  have ext : ∀ {A : Type} [CommGroup A] [TopologicalSpace A] [T2Space A] (f f' : v.H →ₜ* A),
      (∀ t : T, f t = f' t) → (∀ i, f (bas i) = f' (bas i)) → ∀ x, f x = f' x := fun {A} _ _ _ f f' h1 h2 x => by
    let j : Multiplicative (Fin n → ℤ_[p]) →ₜ* v.H := (e.symm : T × Multiplicative (Fin n → ℤ_[p]) →ₜ* v.H).comp (.inr _ _)
    have := IsFiniteZpModule.pi_ext (f := f.comp j) (f' := f'.comp j) h2
    rw [split x, map_mul, map_mul, he, h1, show f (e.symm (1, (e x).2)) = f' (e.symm (1, (e x).2)) from DFunLike.congr_fun this _]
  have count : ∀ a, Nat.card (Additive T →+ ZMod (p ^ a)) * (p ^ a) ^ n = Nat.card (ZMod (p ^ a)) ^ (v.place.locDeg F.G + 1) *
      (letI := Module.compHom (ZMod (p ^ a)) (PadicInt.toZModPow a (p := p));
       (Demushkin.rel (Λ := ℤ_[p]) (ZMod (p ^ a)) (fun _ : v.place.D.subgroupOf F.K.toSubgroup => 1)
        fun g => (eps p g.1.1 : ℤ_[p])).index) := fun a => by
    letI := Module.compHom (ZMod (p ^ a)) (PadicInt.toZModPow a (p := p))
    have : Finite (IsLocalRing.ResidueField ℤ_[p]) := Finite.of_equiv _ PadicInt.residueField.symm.toEquiv
    have hp : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.mem_span_singleton_self _
    have hEu := euler hv hp (1 : v.place.D.subgroupOf F.K.toSubgroup →* ℤ_[p])
      (fun j => .of_forall fun _ => by simp) (fun g => (eps p g.1.1 : ℤ_[p]))
      (fun M _ _ _ g m => ((pmul_eq_smul ((Demushkin.exists_pow_le ℤ_[p] M).imp fun j hj m => by
        rw [← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow]
        exact Module.mem_annihilator.1 (hj (Ideal.pow_mem_pow hp j)) m) _ m).symm))
    refine Eq.trans ?_ (hEu (ZMod (p ^ a)))
    rw [show (p ^ a) ^ n = Nat.card (Fin n → ZMod (p ^ a)) by simp [Nat.card_fun], ← Nat.card_prod]
    let mkH (y : (Additive T →+ ZMod (p ^ a)) × (Fin n → ZMod (p ^ a))) (x : v.H) : ZMod (p ^ a) :=
      y.1 (.ofMul (e x).1) + ∑ i, PadicInt.toZModPow a ((e x).2.toAdd i) * y.2 i
    have mkc : ∀ y, Continuous (mkH y) := fun y =>
      ((continuous_of_discreteTopology (f := fun t : T => y.1 (.ofMul t))).comp (continuous_fst.comp e.continuous)).add
        (continuous_finset_sum _ fun i _ => ((continuous_toZModPow a).comp
          ((continuous_apply i).comp (continuous_toAdd.comp (continuous_snd.comp e.continuous)))).mul continuous_const)
    have mkm : ∀ y x x', mkH y (x * x') = mkH y x + mkH y x' := fun y x x' => by
      simp [mkH, add_mul, Finset.sum_add_distrib]; abel
    refine Nat.card_eq_of_bijective (fun y => ⟨fun g => mkH y (proj v g), fun g g' => ?_, ?_⟩) ⟨fun y y' h => ?_, ?_⟩
    · exact ((congrArg (mkH y) (map_mul (proj v) g g')).trans (mkm y _ _)).trans (congrArg (_ + ·) (one_smul ℤ_[p] _).symm)
    · exact (IsLocallyConstant.iff_continuous _).2 ((mkc y).comp (proj v).continuous)
    · have h : ∀ x, mkH y x = mkH y' x := proj_surjective.forall.2 fun g => congrFun (congrArg Subtype.val h) g
      refine Prod.ext (AddMonoidHom.ext fun t => ?_) (funext fun i => ?_)
      · have := h (e.symm (t.toMul, 1))
        simpa [mkH] using this
      · have := h (e.symm (1, ofAdd (Pi.single i 1)))
        simpa [mkH, Pi.single_apply, apply_ite] using this
    · rintro ⟨f, c, lc⟩
      let f0 : Dec v →ₜ* Multiplicative (ZMod (p ^ a)) :=
        ⟨MonoidHom.mk' (fun g => ofAdd (f g)) fun g g' => congrArg ofAdd ((c g g').trans (congrArg (_ + ·) (one_smul ℤ_[p] _))),
          continuous_ofAdd.comp lc.continuous⟩
      obtain ⟨f', hf'⟩ := exists_factor f0 (sep_zmod a)
      let y : (Additive T →+ ZMod (p ^ a)) × (Fin n → ZMod (p ^ a)) :=
        (AddMonoidHom.mk' (fun t => (f' t.toMul).toAdd) fun t t' => by simp, fun i => (f' (bas i)).toAdd)
      refine ⟨y, Subtype.ext (funext fun g => ?_)⟩
      let fy : v.H →ₜ* Multiplicative (ZMod (p ^ a)) :=
        ⟨MonoidHom.mk' (fun x => ofAdd (mkH y x)) fun x x' => congrArg ofAdd (mkm y x x'), continuous_ofAdd.comp (mkc y)⟩
      refine congrArg toAdd ((ext fy f' (fun t => ?_) (fun i => ?_) (proj v g)).trans (hf' g))
      · have et : e (t : v.H) = (t, 1) := by rw [← he t, e.apply_symm_apply]
        show ofAdd (mkH y _) = _
        simp [mkH, y, et]
      · show ofAdd (mkH y _) = _
        simp [mkH, y, bas, Pi.single_apply, apply_ite]
  have hT : IsPGroup p T := fun t => ⟨a₀, ha₀ t⟩
  obtain ⟨w0, hw0, hσ⟩ := hF v.place hv
  let d0 : Dec v := ⟨w0, hw0⟩
  have hd0 : IsUnit (F.dε w0) := by
    rwa [Fld.σ, Ne, ← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.notMem_maximalIdeal] at hσ
  have hn : n = v.place.locDeg F.G + 1 := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hT
    obtain ⟨n₀, hn₀, -⟩ := F.q_spec'
    have le_q : ∀ a, (letI := Module.compHom (ZMod (p ^ a)) (PadicInt.toZModPow a (p := p));
       (Demushkin.rel (Λ := ℤ_[p]) (ZMod (p ^ a)) (fun _ : v.place.D.subgroupOf F.K.toSubgroup => 1)
        fun g => (eps p g.1.1 : ℤ_[p])).index) ∈ Set.Icc 1 F.q := fun a => by
      letI := Module.compHom (ZMod (p ^ a)) (PadicInt.toZModPow a (p := p))
      refine ⟨Nat.one_le_iff_ne_zero.2 AddSubgroup.index_ne_zero_of_finite, ?_⟩
      rw [AddSubgroup.index_eq_card]
      refine (Nat.card_le_card_of_surjective (fun i : Fin F.q => QuotientAddGroup.mk ((i : ℕ) : ZMod (p ^ a))) ?_).trans_eq
        (Nat.card_fin _)
      refine QuotientAddGroup.mk_surjective.forall.2 fun m => ⟨⟨m.val % F.q, Nat.mod_lt _ (by rw [hn₀]; exact pow_pos (NeZero.pos p) _)⟩, ?_⟩
      refine QuotientAddGroup.eq.2 ?_
      let u : ℤ_[p] := hd0.unit⁻¹.1
      refine AddSubgroup.subset_closure ⟨(d0, -(PadicInt.toZModPow a u * ((m.val / F.q : ℕ) : ZMod (p ^ a)))), ?_⟩
      show (1 : ℤ_[p]) • _ - (eps p w0 : ℤ_[p]) • _ = _
      rw [show (eps p w0 : ℤ_[p]) = 1 + (F.q : ℤ_[p]) * F.dε w0 from F.ε_eq w0]
      show PadicInt.toZModPow a (1 : ℤ_[p]) * _ - PadicInt.toZModPow a (1 + (F.q : ℤ_[p]) * F.dε w0) * _ = _
      have hu : PadicInt.toZModPow a (F.dε w0) * PadicInt.toZModPow a u = 1 := by
        rw [← map_mul, IsUnit.mul_val_inv, map_one]
      have hm : ((m.val % F.q : ℕ) : ZMod (p ^ a)) + F.q * ((m.val / F.q : ℕ) : ZMod (p ^ a)) = m := by
        rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div, ZMod.natCast_zmod_val]
      simp only [map_add, map_one, map_mul, map_natCast]
      linear_combination (F.q : ZMod (p ^ a)) * ((m.val / F.q : ℕ) : ZMod (p ^ a)) * hu + hm
    let a := k + a₀ + F.q + 1
    have h := count a
    obtain ⟨h1, h2⟩ := le_q a
    rw [LocEuler.card_hom_zmod (M := Additive T) (fun t => Additive.toMul.injective (by
      rw [toMul_nsmul, toMul_zero, ← Nat.add_sub_cancel' (show a₀ ≤ a by omega), pow_add, pow_mul, ha₀, one_pow])),
      show Nat.card (Additive T) = p ^ k from hk, Nat.card_zmod] at h
    have hp := (Fact.out : p.Prime).one_lt
    have big : F.q < p ^ a := (show F.q < a by omega).trans (Nat.lt_pow_self hp)
    have big' : p ^ k < p ^ a := Nat.pow_lt_pow_right hp (by omega)
    have pos : 0 < p ^ a := pow_pos (by omega) _
    rcases lt_trichotomy n (v.place.locDeg F.G + 1) with lt | eq | gt
    · have : p ^ a * (p ^ a) ^ n ≤ p ^ k * (p ^ a) ^ n := by
        rw [h, ← pow_succ']; exact (Nat.pow_le_pow_right pos lt).trans (Nat.le_mul_of_pos_right _ h1)
      exact absurd (Nat.le_of_mul_le_mul_right this (pow_pos pos _)) (by omega)
    · exact eq
    · have : (p ^ a) ^ (v.place.locDeg F.G + 1) * p ^ a ≤ (p ^ a) ^ (v.place.locDeg F.G + 1) * F.q :=
        calc _ ≤ (p ^ a) ^ n := by rw [← pow_succ]; exact Nat.pow_le_pow_right pos gt
          _ ≤ p ^ k * (p ^ a) ^ n := Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
          _ = _ := h
          _ ≤ _ := Nat.mul_le_mul_left _ h2
      exact absurd (Nat.le_of_mul_le_mul_left this (pow_pos pos _)) (by omega)
  subst hn
  obtain ⟨φ, t0, ht0, hφ⟩ : ∃ (φ : T →* Multiplicative (ZMod p)) (t0 : T), φ t0 = ofAdd 1 ∧ Subgroup.zpowers t0 = ⊤ := by
    have h := count 1
    letI := Module.compHom (ZMod (p ^ 1)) (PadicInt.toZModPow 1 (p := p))
    have r0 : Demushkin.rel (Λ := ℤ_[p]) (ZMod (p ^ 1)) (fun _ : v.place.D.subgroupOf F.K.toSubgroup => 1)
        (fun g => (eps p g.1.1 : ℤ_[p])) = ⊥ := Demushkin.rel_eq_bot.2 fun g => Module.mem_annihilator.2 fun m => by
      obtain ⟨b, hb⟩ := F.mu g.1.1 g.1.2
      show PadicInt.toZModPow 1 _ * m = 0
      rw [← neg_sub, hb, map_neg, map_mul, map_natCast]
      have : ((p : ℕ) : ZMod (p ^ 1)) = 0 := by rw [ZMod.natCast_eq_zero_iff]; simp
      simp [this]
    rw [r0, AddSubgroup.index_bot, ← pow_succ, Nat.card_zmod, pow_succ _ (v.place.locDeg F.G + 1), mul_comm,
      Nat.mul_right_inj (pow_pos (pow_pos (Fact.out : p.Prime).pos _) _).ne'] at h
    let eq1 : ZMod (p ^ 1) ≃+ ZMod p := (ZMod.ringEquivCongr (pow_one p)).toAddEquiv
    let tr : (T →* Multiplicative (ZMod p)) ≃ (Additive T →+ ZMod (p ^ 1)) :=
      MonoidHom.toAdditiveLeft.trans
        ⟨fun f => eq1.symm.toAddMonoidHom.comp f, fun f => eq1.toAddMonoidHom.comp f, fun f => by ext; simp, fun f => by ext; simp⟩
    have hc : Nat.card (T →* Multiplicative (ZMod p)) = p := by rw [Nat.card_congr tr, h, pow_one]
    have : Finite (T →* Multiplicative (ZMod p)) := Nat.finite_of_card_ne_zero (by rw [hc]; exact NeZero.ne p)
    have : Nontrivial (T →* Multiplicative (ZMod p)) := Finite.one_lt_card_iff_nontrivial.1 (by rw [hc]; exact (Fact.out : p.Prime).one_lt)
    obtain ⟨φ, hφ⟩ := exists_ne (1 : T →* Multiplicative (ZMod p))
    obtain ⟨t1, ht1⟩ : ∃ t, φ t ≠ 1 := not_forall.1 fun h => hφ (MonoidHom.ext h)
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ZMod p) * (φ t1).toAdd = 1 := ⟨((φ t1).toAdd⁻¹).val, by
      rw [ZMod.natCast_zmod_val, inv_mul_cancel₀ fun h => ht1 (Multiplicative.toAdd.injective h)]⟩
    have ht : φ (t1 ^ m) = ofAdd 1 := Multiplicative.toAdd.injective (by simpa using hm)
    refine ⟨φ, _, ht, closure_eq_top hT _ fun f hf => ?_⟩
    have inj : Function.Injective fun i : ZMod p => φ ^ i.val := fun i i' h => by
      have := congrArg toAdd (DFunLike.congr_fun h (t1 ^ m))
      simpa [ht] using this
    obtain ⟨i, hi⟩ := (inj.bijective_of_nat_card_le (by simp [hc])).2 f
    have := congrArg toAdd ((DFunLike.congr_fun hi (t1 ^ m)).trans (hf _ (Subgroup.mem_zpowers _)))
    rw [MonoidHom.pow_apply, ht] at this
    simp at this
    simp [← hi, this]
  obtain ⟨c, hc, -, hcσ, hcε, -⟩ := F.exists_cyc
  have cadd := (hc (wildLev F)).1
  have cclK := (hc (wildLev F)).2
  have c0 : c 1 = 0 := by simpa using cadd 1 1
  have ccont : Continuous fun g : Dec v => c g := by
    have : IsFiniteZpModule p (Cl F.G (wildLev F).set) := inferInstanceAs (IsFiniteZpModule p (wildLev F).LevelClassGroup)
    let cf : Cl F.G (wildLev F).set →* Multiplicative ℤ_[p] :=
      QuotientGroup.lift _ (MonoidHom.mk' (fun g : F.G => ofAdd (c g)) cadd) fun g hg => congrArg ofAdd (cclK g hg)
    exact continuous_toAdd.comp (((IsFiniteZpModule.continuous (p := p) cf).comp (toCl F.G (wildLev F).set).continuous).comp continuous_subtype_val)
  obtain ⟨C, hC⟩ := exists_factor
    (⟨MonoidHom.mk' (fun g : Dec v => ofAdd (c g)) fun g h => cadd g h, continuous_ofAdd.comp ccont⟩ : Dec v →ₜ* Multiplicative ℤ_[p])
    fun a h => IsFiniteZpModule.eq_one fun U => h U (IsFiniteZpModule.exists_pow_mem U)
  let cb (i) : ℤ_[p] := (C (bas i)).toAdd
  have Clin : ∀ x : v.H, (C x).toAdd = ∑ i, (e x).2.toAdd i * cb i := by
    let C' : v.H →ₜ* Multiplicative ℤ_[p] := ⟨MonoidHom.mk' (fun x => ofAdd (∑ i, (e x).2.toAdd i * cb i))
        fun x y => by simp [add_mul, Finset.sum_add_distrib],
      continuous_ofAdd.comp (continuous_finset_sum _ fun i _ =>
        ((continuous_apply i).comp (continuous_toAdd.comp (continuous_snd.comp e.continuous))).mul continuous_const)⟩
    refine fun x => congrArg toAdd (ext C C' (fun t => ?_) (fun i => ?_) x)
    · have h1 : C (t : v.H) = 1 := (C.toMonoidHom.isOfFinOrder t.2).eq_one'
      rw [h1]; show 1 = ofAdd _
      rw [← he t, e.apply_symm_apply]; simp
    · show _ = ofAdd _
      simp [bas, cb, Pi.single_apply]
  obtain ⟨j, hj⟩ : ∃ j, IsUnit (cb j) := by
    by_contra! h
    refine hσ ((hcσ w0).symm.trans ?_)
    rw [show c w0 = (C (proj v d0)).toAdd from (congrArg toAdd (hC d0)).symm, Clin, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod]
    exact Ideal.mul_mem_left _ _ (h i)
  obtain ⟨uj, huj⟩ := hj
  let π := Equiv.swap 0 j
  let vec : Fin (v.place.locDeg F.G + 1) → Fin (v.place.locDeg F.G + 1) → ℤ_[p] := fun k =>
    if k = 0 then Pi.single j 1 else Pi.single (π k) 1 - (cb (π k) * ↑uj⁻¹) • Pi.single j 1
  choose g hg using fun k => proj_surjective (v := v) (e.symm (1, ofAdd (vec k)))
  obtain ⟨s, hs⟩ := proj_surjective (v := v) (t0 : v.H)
  let l : Fin (v.place.locDeg F.G + 1) → Dec v →ₜ* Multiplicative ℤ_[p] := fun i =>
    if i = 0 then ⟨MonoidHom.mk' (fun g : Dec v => ofAdd (c g * ↑uj⁻¹)) fun g h => by simp [cadd, add_mul],
      continuous_ofAdd.comp (show Continuous fun g : Dec v => c g * (↑uj⁻¹ : ℤ_[p]) from Continuous.mul ccont continuous_const)⟩
    else ⟨MonoidHom.mk' (fun g : Dec v => ofAdd ((e (proj v g)).2.toAdd (π i))) fun g h => by simp,
      continuous_ofAdd.comp ((continuous_apply _).comp (continuous_toAdd.comp (continuous_snd.comp (e.continuous.comp (proj v).continuous))))⟩
  have hcg : ∀ k, c (g k) = if k = 0 then (uj : ℤ_[p]) else 0 := fun k => by
    rw [show c (g k) = (C (proj v (g k))).toAdd from (congrArg toAdd (hC _)).symm, hg, Clin, e.apply_symm_apply]
    simp only [vec, toAdd_ofAdd]
    split_ifs with hk
    · simp [Pi.single_apply, huj]
    · simp [Pi.single_apply, sub_mul, Finset.sum_sub_distrib, huj.symm, mul_assoc]
  have πne : ∀ {i}, i ≠ 0 → π i ≠ j := fun {i} hi h => hi (π.injective (h.trans (Equiv.swap_apply_left 0 j).symm))
  refine ⟨s, g, l, fun i k => ?_, fun h => ⟨fun hh i => ?_, fun hh => ?_⟩, ?_, ?_, ?_, fun i hi => ?_, ?_⟩
  · by_cases hi : i = 0
    · subst hi
      simp only [l, if_pos rfl]
      show ofAdd _ = _
      rw [hcg]; by_cases hk : k = 0 <;> simp [hk, eq_comm]
    · simp only [l, if_neg hi]
      show ofAdd _ = _
      rw [hg, e.apply_symm_apply]
      by_cases hk : k = 0
      · simp [vec, hk, hi, Pi.single_apply, πne hi]
      · simp [vec, hk, Pi.single_apply, πne hi, π.injective.eq_iff]
  · have fin := mem_Tors.1 hh
    have h2 : (e (proj v h)).2 = 1 :=
      (((MonoidHom.snd T (Multiplicative (Fin (v.place.locDeg F.G + 1) → ℤ_[p]))).comp e.toMonoidHom).isOfFinOrder fin).eq_one'
    by_cases hi : i = 0
    · subst hi
      have h0 : c h = 0 := by
        rw [show c h = (C (proj v h)).toAdd from (congrArg toAdd (hC h)).symm, Clin, h2]; simp
      simp only [l, if_pos rfl]
      show ofAdd _ = _
      rw [h0, zero_mul]; rfl
    · simp only [l, if_neg hi]
      show ofAdd _ = _
      rw [h2]; rfl
  · refine mem_Tors.2 ?_
    have x0 : ∀ i, i ≠ j → (e (proj v h)).2.toAdd i = 0 := fun i hi => by
      have := hh (π i)
      simp only [l, if_neg (show π i ≠ 0 from fun q => hi (π.injective (q.trans (Equiv.swap_apply_right 0 j).symm)))] at this
      have : ofAdd ((e (proj v h)).2.toAdd (π (π i))) = ofAdd 0 := this
      simpa [π] using this
    have C0 : (C (proj v h)).toAdd = 0 := by
      have := hh 0
      simp only [l, if_pos rfl] at this
      have : ofAdd (c h * ↑uj⁻¹) = ofAdd 0 := this
      rw [show (C (proj v h)).toAdd = c h from congrArg toAdd (hC h)]
      simpa using this
    rw [Clin, Finset.sum_eq_single j (fun i _ hi => by rw [x0 i hi, zero_mul]) (by simp), ← huj, Units.mul_left_eq_zero] at C0
    have : (e (proj v h)).2 = 1 := Multiplicative.toAdd.injective (funext fun i => by
      by_cases hi : i = j
      · subst hi; exact C0
      · exact x0 i hi)
    rw [split (proj v h), this, he, show (((1 : T), (1 : Multiplicative (Fin _ → ℤ_[p])))) = 1 from rfl, map_one, mul_one]
    exact (e (proj v h)).1.2
  · exact mem_Tors.2 (hs ▸ t0.2)
  · refine ⟨(⟨φ.comp (MonoidHom.fst _ _ |>.comp e.toMonoidHom), (continuous_of_discreteTopology (f := φ)).comp
      (continuous_fst.comp e.continuous)⟩ : v.H →ₜ* _).comp (proj v), ?_, fun i => ?_⟩
    · show φ (e (proj v s)).1 = _
      rw [hs, ← he t0, e.apply_symm_apply, ht0]
    · show φ (e (proj v (g i))).1 = _
      rw [hg, e.apply_symm_apply, map_one]
  · rw [← hcσ, hcg, if_pos rfl, Ne, ← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.notMem_maximalIdeal]
    exact uj.isUnit
  · exact (hcε _).1 (by rw [hcg, if_neg hi])
  · intro H _ f hf hP
    have : Finite f.range := by
      have : CompactSpace (Dec v) := (v.place.isClosed_D.preimage continuous_subtype_val).isClosedEmbedding_subtypeVal.compactSpace
      exact hf.range_finite.to_subtype
    refine le_antisymm ?_ ((Subgroup.closure_le _).2 (Set.insert_subset ⟨s, rfl⟩ (by rintro _ ⟨i, rfl⟩; exact ⟨g i, rfl⟩)))
    suffices ((Subgroup.closure (insert (f s) (Set.range (f ∘ g)))).subgroupOf f.range) = ⊤ from Subgroup.subgroupOf_eq_top.1 this
    refine closure_eq_top hP _ fun χ hχ => ?_
    let f0 : Dec v →ₜ* Multiplicative (ZMod p) :=
      ⟨χ.comp f.rangeRestrict, (IsLocallyConstant.desc f.rangeRestrict Subtype.val hf Subtype.val_injective |>.comp χ).continuous⟩
    obtain ⟨f', hf'⟩ := exists_factor f0 fun x h => h ⟨⊥, isOpen_discrete _⟩
      ⟨1, fun b => Subgroup.mem_bot.2 (Multiplicative.toAdd.injective (by simp))⟩
    have z : ∀ x ∈ ({s} : Set (Dec v)) ∪ Set.range g, f' (proj v x) = 1 := fun x hx => by
      rw [hf']; refine hχ _ (Subgroup.mem_subgroupOf.2 (Subgroup.subset_closure ?_))
      rcases hx with rfl | ⟨i, rfl⟩
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨i, rfl⟩
    have b0 : ∀ i, f' (bas i) = 1 := by
      have bj : f' (bas j) = 1 := by
        have := z (g 0) (.inr ⟨0, rfl⟩); rwa [hg] at this
      let L : Multiplicative ℤ_[p] →ₜ* Multiplicative (ZMod p) :=
        (f'.comp ((e.symm : T × Multiplicative (Fin (v.place.locDeg F.G + 1) → ℤ_[p]) →ₜ* v.H).comp (.inr _ _))).comp
          ⟨AddMonoidHom.toMultiplicative (AddMonoidHom.single (fun _ : Fin (v.place.locDeg F.G + 1) => ℤ_[p]) j),
            continuous_ofAdd.comp ((continuous_single j).comp continuous_toAdd)⟩
      have L0 : ∀ x, L x = 1 := by
        intro x
        refine PadicInt.denseRange_natCast.induction_on (p := fun x => L (ofAdd x) = 1) x.toAdd
          (isClosed_eq (L.continuous.comp continuous_ofAdd) continuous_const) fun m => ?_
        rw [show ofAdd (m : ℤ_[p]) = ofAdd (1 : ℤ_[p]) ^ m by rw [← ofAdd_nsmul, nsmul_one], map_pow, show L (ofAdd 1) = 1 from bj, one_pow]
      intro i
      by_cases hi : i = j
      · exact hi ▸ bj
      have hk : π i ≠ 0 := fun q => hi (π.injective (q.trans (Equiv.swap_apply_right 0 j).symm))
      have := z (g (π i)) (.inr ⟨_, rfl⟩)
      rw [hg] at this
      simp only [vec, if_neg hk, π, Equiv.swap_apply_self] at this
      have sp : e.symm ((1 : T), ofAdd (Pi.single i 1 : _ → ℤ_[p])) = e.symm (1, ofAdd (Pi.single i 1 - (cb i * ↑uj⁻¹) • Pi.single j 1)) *
          e.symm (1, ofAdd (Pi.single j (cb i * ↑uj⁻¹))) := by
        rw [← map_mul, Prod.mk_mul_mk, one_mul, ← ofAdd_add]; congr 3; ext k; simp [Pi.single_apply]
      show f' (e.symm _) = 1
      rw [sp, map_mul, this, one_mul]
      exact L0 (ofAdd (cb i * ↑uj⁻¹))
    refine MonoidHom.ext fun ⟨_, d, rfl⟩ => ?_
    refine (hf' d).symm.trans (ext f' 1 (fun t => ?_) b0 _)
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hφ ▸ Subgroup.mem_top t)
    rw [← hk, SubgroupClass.coe_zpow, map_zpow, ← hs, z s (.inl rfl), one_zpow]; rfl

end ArtinAllFieldsProofs.YLocal
