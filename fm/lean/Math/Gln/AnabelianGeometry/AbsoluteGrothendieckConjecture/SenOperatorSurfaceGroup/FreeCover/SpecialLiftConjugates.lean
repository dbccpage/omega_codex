import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.FreeCover.ColumnGroupStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.OpenSubgroups

namespace AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorClosedSurface Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem crossedHom_map_one {Ph : Type} [Group Ph] [TopologicalSpace Ph] (S : Subgroup Ph)
    (χ' : S →* ℂ_[p]ˣ) {φ : S → ℂ_[p]} (hφ : φ ∈ crossedHomSubmodule p S χ') : φ 1 = 0 := by
  have h := hφ.2 1 1
  rw [mul_one, map_one, Units.val_one, one_mul] at h
  have h2 : φ 1 + φ 1 = φ 1 + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel h2

theorem crossedHom_mul_of_char_eq_one {Ph : Type} [Group Ph] [TopologicalSpace Ph] (S : Subgroup Ph)
    (χ' : S →* ℂ_[p]ˣ) {φ : S → ℂ_[p]} (hφ : φ ∈ crossedHomSubmodule p S χ') {a : S} (b : S)
    (ha : χ' a = 1) : φ (a * b) = φ a + φ b := by
  rw [hφ.2, ha, Units.val_one, one_mul]

theorem crossedHom_conj_of_char_eq_one₂ {Ph : Type} [Group Ph] [TopologicalSpace Ph] (S : Subgroup Ph)
    (χ' : S →* ℂ_[p]ˣ) {φ : S → ℂ_[p]} (hφ : φ ∈ crossedHomSubmodule p S χ') (u y : S)
    (hu : χ' u = 1) (hy : χ' y = 1) : φ (u * y * u⁻¹) = φ y := by
  have huy : χ' (u * y) = 1 := by rw [map_mul, hu, hy, one_mul]
  have h1 := crossedHom_mul_of_char_eq_one p S χ' hφ u⁻¹ huy
  rw [crossedHom_mul_of_char_eq_one p S χ' hφ y hu] at h1
  have h2 := crossedHom_mul_of_char_eq_one p S χ' hφ u⁻¹ hu
  rw [mul_inv_cancel, crossedHom_map_one p S χ' hφ] at h2
  linear_combination h1 - h2

theorem apply_subgroup_mk_congr {Ph : Type} [Group Ph] (S : Subgroup Ph) (φ : S → ℂ_[p]) {a b : Ph}
    (ha : a ∈ S) (hb : b ∈ S) (h : a = b) : φ ⟨a, ha⟩ = φ ⟨b, hb⟩ := by
  subst h; rfl

theorem map_conj_mul_eq_add {Ph : Type} [Group Ph] [TopologicalSpace Ph] (S R : Subgroup Ph)
    (hRn : R.Normal) (χ' : S →* ℂ_[p]ˣ) (hRS : R ≤ S)
    (hχR : ∀ r (hr : r ∈ R), χ' ⟨r, hRS hr⟩ = 1) {φ : S → ℂ_[p]} (hφ : φ ∈ crossedHomSubmodule p S χ')
    (T a b : Ph) (ha : a ∈ R) (h : T * (a * b) * T⁻¹ ∈ S) (h1 : T * a * T⁻¹ ∈ S)
    (h2 : T * b * T⁻¹ ∈ S) :
    φ ⟨T * (a * b) * T⁻¹, h⟩ = φ ⟨T * a * T⁻¹, h1⟩ + φ ⟨T * b * T⁻¹, h2⟩ := by
  have hχ1 : χ' ⟨T * a * T⁻¹, h1⟩ = 1 := hχR _ (hRn.conj_mem a ha T)
  rw [← crossedHom_mul_of_char_eq_one p S χ' hφ _ hχ1]
  apply congrArg φ
  apply Subtype.ext
  simp only [Subgroup.coe_mul]
  group

theorem crossedHom_conj_closure_commutator_eq_zero {Ph : Type} [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph]
    (S R : Subgroup Ph) (hRn : R.Normal) (hRc : IsClosed (R : Set Ph)) (χ' : S →* ℂ_[p]ˣ)
    (hRS : R ≤ S) (hχR : ∀ r (hr : r ∈ R), χ' ⟨r, hRS hr⟩ = 1) {φ : S → ℂ_[p]}
    (hφ : φ ∈ crossedHomSubmodule p S χ') (T c : Ph)
    (hc : c ∈ (⁅R, R⁆ : Subgroup Ph).topologicalClosure) (hcS : T * c * T⁻¹ ∈ S) :
    φ ⟨T * c * T⁻¹, hcS⟩ = 0 := by
  set Ψ : R → ℂ_[p] := fun r => φ ⟨T * r * T⁻¹, hRS (hRn.conj_mem _ r.2 T)⟩ with hΨ
  have hΨc : Continuous Ψ :=
    hφ.1.comp (Continuous.subtype_mk
      ((continuous_const.mul continuous_subtype_val).mul continuous_const) _)
  have hΨm : ∀ a b : R, Ψ (a * b) = Ψ a + Ψ b := by
    intro a b
    exact map_conj_mul_eq_add p S R hRn χ' hRS hχR hφ T a b a.2 _ _ _
  have hΨ1 : Ψ 1 = 0 := by
    have h := hΨm 1 1
    rw [mul_one] at h
    have h2 : Ψ 1 + Ψ 1 = Ψ 1 + 0 := by rw [add_zero]; exact h.symm
    exact add_left_cancel h2
  let Hm : R →* Multiplicative ℂ_[p] :=
    { toFun := fun r => Multiplicative.ofAdd (Ψ r)
      map_one' := by simp only [hΨ1, ofAdd_zero]
      map_mul' := fun a b => by simp only [hΨm, ofAdd_add] }
  have hK : (⁅R, R⁆ : Subgroup Ph) ≤ Hm.ker.map R.subtype := by
    rw [Subgroup.commutator_le]
    intro a ha b hb
    refine ⟨(⟨a, ha⟩ : R) * ⟨b, hb⟩ * (⟨a, ha⟩ : R)⁻¹ * (⟨b, hb⟩ : R)⁻¹, ?_, ?_⟩
    · rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv,
        mul_right_comm (Hm _) (Hm _) (Hm _)⁻¹, mul_inv_cancel, one_mul, mul_inv_cancel]
    · simp [commutatorElement_def]
  have hk : ((Hm.ker : Subgroup R) : Set R) = Ψ ⁻¹' {0} := by
    ext r
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_preimage, Set.mem_singleton_iff]
    exact ofAdd_eq_one
  have hKc : IsClosed ((Hm.ker.map R.subtype : Subgroup Ph) : Set Ph) := by
    rw [Subgroup.coe_map, Subgroup.coe_subtype, hk]
    exact hRc.isClosedMap_subtype_val _ (isClosed_singleton.preimage hΨc)
  obtain ⟨r, hr, rfl⟩ := Subgroup.topologicalClosure_minimal _ hK hKc hc
  have hr' : Ψ r = 0 := by
    have := (Set.ext_iff.mp hk r).mp hr
    exact this
  exact hr'

theorem crossedHom_conj_padicInt_linear {Ph : Type} [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph]
    (S R : Subgroup Ph) (hRn : R.Normal) (hRc : IsClosed (R : Set Ph)) (χ' : S →* ℂ_[p]ˣ)
    (hRS : R ≤ S) (hχR : ∀ r (hr : r ∈ R), χ' ⟨r, hRS hr⟩ = 1) {φ : S → ℂ_[p]}
    (hφ : φ ∈ crossedHomSubmodule p S χ') (e : Multiplicative ℤ_[p] →* Ph) (he : Continuous e)
    (he1 : e (Multiplicative.ofAdd 1) ∈ R) :
    (∀ a : ℤ_[p], e (Multiplicative.ofAdd a) ∈ R) ∧
      ∀ (T : Ph) (a : ℤ_[p]) (h : T * e (Multiplicative.ofAdd a) * T⁻¹ ∈ S)
        (h1 : T * e (Multiplicative.ofAdd 1) * T⁻¹ ∈ S),
        φ ⟨T * e (Multiplicative.ofAdd a) * T⁻¹, h⟩ =
          algebraMap ℚ_[p] ℂ_[p] ((a : ℤ_[p]) : ℚ_[p]) *
            φ ⟨T * e (Multiplicative.ofAdd 1) * T⁻¹, h1⟩ := by
  have hpow : ∀ n : ℕ, e (Multiplicative.ofAdd (n : ℤ_[p])) = e (Multiplicative.ofAdd 1) ^ n := by
    intro n
    rw [← map_pow, ← ofAdd_nsmul, nsmul_one]
  have hec : Continuous fun a : ℤ_[p] => e (Multiplicative.ofAdd a) := he.comp continuous_ofAdd
  have heR : ∀ a : ℤ_[p], e (Multiplicative.ofAdd a) ∈ R := by
    intro a
    refine PadicInt.denseRange_natCast.induction_on a (hRc.preimage hec) (fun n => ?_)
    show e (Multiplicative.ofAdd (n : ℤ_[p])) ∈ R
    rw [hpow]
    exact R.pow_mem he1 n
  refine ⟨heR, fun T a h h1 => ?_⟩
  set Θ : ℤ_[p] → ℂ_[p] := fun a =>
    φ ⟨T * e (Multiplicative.ofAdd a) * T⁻¹, hRS (hRn.conj_mem _ (heR a) T)⟩ with hΘ
  have hΘc : Continuous Θ :=
    hφ.1.comp (Continuous.subtype_mk
      ((continuous_const.mul hec).mul continuous_const) _)
  have hιc : Continuous fun a : ℤ_[p] => algebraMap ℚ_[p] ℂ_[p] ((a : ℤ_[p]) : ℚ_[p]) :=
    (continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val
  have hΘadd : ∀ a b : ℤ_[p], Θ (a + b) = Θ a + Θ b := by
    intro a b
    have e1 : e (Multiplicative.ofAdd (a + b)) =
        e (Multiplicative.ofAdd a) * e (Multiplicative.ofAdd b) := by
      rw [ofAdd_add, map_mul]
    have := map_conj_mul_eq_add p S R hRn χ' hRS hχR hφ T (e (Multiplicative.ofAdd a))
      (e (Multiplicative.ofAdd b)) (heR a) (by rw [← e1]; exact hRS (hRn.conj_mem _ (heR _) T))
      (hRS (hRn.conj_mem _ (heR a) T)) (hRS (hRn.conj_mem _ (heR b) T))
    rw [← this]
    exact apply_subgroup_mk_congr p S φ _ _ (by rw [e1])
  have hΘ0 : Θ 0 = 0 := by
    have h := hΘadd 0 0
    rw [add_zero] at h
    have h2 : Θ 0 + Θ 0 = Θ 0 + 0 := by rw [add_zero]; exact h.symm
    exact add_left_cancel h2
  have hnat : ∀ n : ℕ, Θ (n : ℤ_[p]) =
      algebraMap ℚ_[p] ℂ_[p] (((n : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) * Θ 1 := by
    intro n
    induction n with
    | zero => simp [hΘ0]
    | succ k ih =>
      rw [Nat.cast_succ, hΘadd, ih]
      simp only [PadicInt.coe_natCast, PadicInt.coe_add, PadicInt.coe_one, map_natCast, map_add,
        map_one]
      ring
  have hall : Θ a = algebraMap ℚ_[p] ℂ_[p] ((a : ℤ_[p]) : ℚ_[p]) * Θ 1 :=
    PadicInt.denseRange_natCast.induction_on a
      (isClosed_eq hΘc (hιc.mul continuous_const)) hnat
  exact hall

theorem specialLift_conj_cyclotomic_scaling : ColLift_Cut p := by
  intro H0 F _ _ _ _ _ _ ρ hG Ph _ _ _ _ _ _ g gen pr ρt e V d gt H a U n Th hU ψ hψ _hψn m ts
    xs hxs
  obtain ⟨_, _, _hprc, _, _, hker, hAct, _, hec, he1, hlift⟩ := hU.1
  have hV : IsOpen (V : Set F) := hU.2.1
  have hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p)) := hG.2.1
  set R : Subgroup Ph := AbsoluteGrothendieck.DepthThreeHigherOrderDivision.surfaceRelatorClosure gen with hRdef
  have hRS : R ≤ (V.comap pr) := fun r hr => by
    show pr r ∈ V
    rw [(hker r).2 hr]
    exact V.one_mem
  have hRn : R.Normal := Subgroup.is_normal_topologicalClosure _
  have hRc : IsClosed (R : Set Ph) := Subgroup.isClosed_topologicalClosure _
  set χ' : (V.comap pr) →* ℂ_[p]ˣ := ψ.comp (comapProjection pr V) with hχ'
  have hχR : ∀ r (hr : r ∈ R), χ' ⟨r, hRS hr⟩ = 1 := by
    intro r hr
    have : comapProjection pr V ⟨r, hRS hr⟩ = 1 := Subtype.ext ((hker r).2 hr)
    show ψ (comapProjection pr V ⟨r, hRS hr⟩) = 1
    rw [this, map_one]
  have hxR : AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x gen ∈ R :=
    Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure (Set.mem_singleton _))
  set KF : Set F := Subtype.val '' (ψ ⁻¹' {1}) with hKF
  have hKFo : IsOpen KF := hV.isOpenMap_subtype_val _ (hψ.isOpen_fiber 1)
  set W : Set Ph := pr ⁻¹' KF with hW
  have hWo : IsOpen W := hKFo.preimage _hprc
  set O : Set H0 := ⋂ t, {σ : H0 | ρt σ (ts t) * (ts t)⁻¹ ∈ W} with hO
  have hOo : IsOpen O := isOpen_iInter_of_finite fun t =>
    hWo.preimage ((hAct.comp (continuous_id.prodMk continuous_const)).mul continuous_const)
  have h1O : (1 : H0) ∈ O := by
    rw [hO, Set.mem_iInter]
    intro t
    show pr (ρt 1 (ts t) * (ts t)⁻¹) ∈ KF
    rw [map_one, MulAut.one_apply, mul_inv_cancel, map_one]
    exact ⟨1, by simp, rfl⟩
  have hSo : IsOpen (Subtype.val '' O : Set (padicInertiaSubgroup p)) := hH0.isOpenMap_subtype_val _ hOo
  obtain ⟨N, hNo, -, hNs⟩ := AbsoluteGrothendieck.SenDataFromTilt.CharP.exists_open_normal_subgroup_subset_baseGaloisGroup p hSo ⟨1, h1O, rfl⟩
  refine ⟨N, hNo, fun σ hσN φ hφ t h => ?_⟩
  have hσO : σ ∈ O := by
    obtain ⟨σ', hσ'O, hσσ'⟩ := hNs hσN
    rw [← Subtype.ext hσσ']
    exact hσ'O
  rw [hO, Set.mem_iInter] at hσO
  set T : Ph := ts t with hT
  set u : Ph := ρt σ T * T⁻¹ with hu
  obtain ⟨v, hv1, hvu⟩ := hσO t
  have huS : u ∈ (V.comap pr) := by
    show pr u ∈ V
    rw [← hvu]
    exact v.2
  have hχu : χ' ⟨u, huS⟩ = 1 := by
    have : comapProjection pr V ⟨u, huS⟩ = v := Subtype.ext hvu.symm
    show ψ (comapProjection pr V ⟨u, huS⟩) = 1
    rw [this]
    exact hv1
  set E : Ph := e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))) with hE
  set c : Ph := ρt σ (AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x gen) * E⁻¹ with hc
  have hcl : c ∈ (⁅R, R⁆ : Subgroup Ph).topologicalClosure := (hlift σ).2
  have hρx : ρt σ (AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x gen) = c * E := by rw [hc, inv_mul_cancel_right]
  have hρxR : ρt σ (AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x gen) ∈ R := ((hlift σ).1 _).2 hxR
  set y : Ph := T * ρt σ (AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x gen) * T⁻¹ with hy
  have hyR : y ∈ R := hRn.conj_mem _ hρxR T
  have hyS : y ∈ (V.comap pr) := hRS hyR
  have hcR : c ∈ R :=
    Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le_left R R) hRc hcl
  obtain ⟨_, hlin⟩ := crossedHom_conj_padicInt_linear p (V.comap pr) R hRn hRc χ' hRS hχR hφ e hec (he1 ▸ hxR)
  have hE1 : e (Multiplicative.ofAdd 1) = AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x gen := he1
  have hxsS : T * AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x gen * T⁻¹ ∈ (V.comap pr) := by
    rw [← hxs t]; exact (xs t).2
  have hxsS' : T * e (Multiplicative.ofAdd 1) * T⁻¹ ∈ (V.comap pr) := by rw [hE1]; exact hxsS
  have hcS : T * c * T⁻¹ ∈ (V.comap pr) := hRS (hRn.conj_mem _ hcR T)
  have hER : E ∈ R := (crossedHom_conj_padicInt_linear p (V.comap pr) R hRn hRc χ' hRS hχR hφ e hec (he1 ▸ hxR)).1 _
  have hES : T * E * T⁻¹ ∈ (V.comap pr) := hRS (hRn.conj_mem _ hER T)
  have hyS' : T * (c * E) * T⁻¹ ∈ (V.comap pr) := by rw [← hρx]; exact hyS
  calc φ ⟨ρt σ (xs t : Ph), h⟩ = φ (⟨u, huS⟩ * ⟨y, hyS⟩ * ⟨u, huS⟩⁻¹) := by
        apply congrArg φ
        apply Subtype.ext
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, hu, hy, hT, hxs t, map_mul, map_inv]
        group
    _ = φ ⟨y, hyS⟩ := crossedHom_conj_of_char_eq_one₂ p (V.comap pr) χ' hφ _ _ hχu (hχR _ hyR)
    _ = φ ⟨T * (c * E) * T⁻¹, hyS'⟩ := apply_subgroup_mk_congr p (V.comap pr) φ _ _ (by rw [hy, hρx])
    _ = φ ⟨T * c * T⁻¹, hcS⟩ + φ ⟨T * E * T⁻¹, hES⟩ :=
        map_conj_mul_eq_add p (V.comap pr) R hRn χ' hRS hχR hφ T c E hcR _ _ _
    _ = 0 + algebraMap ℚ_[p] ℂ_[p] ((inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p) : ℤ_[p]) : ℚ_[p]) *
          φ ⟨T * e (Multiplicative.ofAdd 1) * T⁻¹, hxsS'⟩ := by
        rw [crossedHom_conj_closure_commutator_eq_zero p (V.comap pr) R hRn hRc χ' hRS hχR hφ T c hcl hcS, hlin T _ hES hxsS']
    _ = cyclotomicCharCp p σ * φ (xs t) := by
        rw [zero_add]
        congr 1
        exact apply_subgroup_mk_congr p (V.comap pr) φ _ _ (by rw [hE1, hxs t])

end

end AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces
