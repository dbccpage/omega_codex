import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalProperties.TrivialUnipotentPart
set_option autoImplicit false
open scoped NumberField Classical Matrix Topology
open NumberField DworkFamily.St
noncomputable section
namespace ArtinGaloisProofs.FormLocalProperties
variable {p n : ℕ} [Fact p.Prime]

theorem irr_loc {F : Fld} {ι : Ql p ≃+* ℂ} {ρ : Rep p n} {P : Ideal Zb} [FiniteDimensional ℚ F] [P.IsMaximal]
    {x : LocalCorrespondence.LF} {V : LocalCorrespondence.WD x n} (hV : V.Irr) (f : AbsGaloisRat → x.W) (X : GL (Fin n) ℂ)
    (hsurj : ∀ w, ∃ g ∈ WeilDeligneTheory.WW F P, f g = w)
    (hrel : ∀ g ∈ WeilDeligneTheory.WW F P, (ρ g).val.map ι * X.val = X.val * V.ρ (f g)) :
    AutomorphyLiftingStatement.Irr (AutomorphyLiftingStatement.loc F P) ρ := by
  intro S hS
  let T : Submodule ℂ (Fin n → ℂ) :=
    { carrier := {y | ∃ s ∈ S, X.val *ᵥ y = fun j => ι (s j)}
      add_mem' := by
        rintro y y' ⟨s, hs, e⟩ ⟨s', hs', e'⟩
        exact ⟨s + s', S.add_mem hs hs', by rw [Matrix.mulVec_add, e, e']; funext j; simp⟩
      zero_mem' := ⟨0, S.zero_mem, by funext j; simp⟩
      smul_mem' := by
        rintro c y ⟨s, hs, e⟩
        exact ⟨ι.symm c • s, S.smul_mem _ hs, by rw [Matrix.mulVec_smul, e]; funext j; simp⟩ }
  have key : ∀ s : Fin n → Ql p, X.val *ᵥ (X⁻¹.val *ᵥ fun j => ι (s j)) = fun j => ι (s j) := fun s => by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  have hT : ∀ w, ∀ y ∈ T, V.ρ w *ᵥ y ∈ T := by
    rintro w y ⟨s, hs, e⟩
    obtain ⟨g, hg, rfl⟩ := hsurj w
    refine ⟨(ρ g).val *ᵥ s, hS g (WeilDeligneTheory.weilGroup_le_loc hg) s hs, ?_⟩
    rw [Matrix.mulVec_mulVec, ← hrel g hg, ← Matrix.mulVec_mulVec, e]
    funext j
    exact (RingHom.map_mulVec ι.toRingHom _ _ j).symm
  rcases hV.2 T hT with h | h
  · left
    rw [eq_bot_iff]
    intro s hs
    have hy : X⁻¹.val *ᵥ (fun j => ι (s j)) ∈ T := ⟨s, hs, key s⟩
    rw [h, Submodule.mem_bot] at hy
    have := key s
    rw [hy, Matrix.mulVec_zero] at this
    rw [Submodule.mem_bot]
    funext j
    have := congrFun this j
    simpa using this.symm
  · right
    rw [eq_top_iff]
    intro s _
    have hy : X⁻¹.val *ᵥ (fun j => ι (s j)) ∈ T := h ▸ Submodule.mem_top
    obtain ⟨s', hs', e⟩ := hy
    rw [key s] at e
    have : s = s' := funext fun j => ι.injective (congrFun e j)
    rw [this]; exact hs'

theorem line_closed (s : Matrix (Fin n) (Fin n) (Ql p)) : IsClosed {A | ∃ c : Ql p, A = c • s} := by
  by_cases hs : s = 0
  · have : {A : Matrix (Fin n) (Fin n) (Ql p) | ∃ c : Ql p, A = c • s} = {0} := by
      ext A; simp [hs]
    rw [this]; exact isClosed_singleton
  · obtain ⟨a0, b0, hab⟩ : ∃ a b, s a b ≠ 0 := by
      by_contra h; push_neg at h; exact hs (Matrix.ext h)
    have : {A : Matrix (Fin n) (Fin n) (Ql p) | ∃ c : Ql p, A = c • s} =
        ⋂ a, ⋂ b, {A | A a b * s a0 b0 = A a0 b0 * s a b} := by
      ext A
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
      constructor
      · rintro ⟨c, rfl⟩ a b
        simp only [Matrix.smul_apply, smul_eq_mul]; ring
      · intro h
        refine ⟨A a0 b0 / s a0 b0, Matrix.ext fun a b => ?_⟩
        simp only [Matrix.smul_apply, smul_eq_mul]
        rw [div_mul_eq_mul_div, eq_div_iff hab, h a b]
    rw [this]
    refine isClosed_iInter fun a => isClosed_iInter fun b => isClosed_eq ?_ ?_
    · exact (continuous_id.matrix_elem a b).mul continuous_const
    · exact (continuous_id.matrix_elem a0 b0).mul continuous_const

theorem scal_closure {F : Fld} {ρ : Rep p n} {P : Ideal Zb} [FiniteDimensional ℚ F] [P.IsMaximal]
    (hrep : IsRep F ρ) (S : Finset (Matrix (Fin n) (Fin n) (Ql p)))
    (hW : ∀ g ∈ WeilDeligneTheory.WW F P, ∃ s ∈ S, ∃ c : Ql p, (ρ g).val = c • s) :
    ∀ g ∈ AutomorphyLiftingStatement.loc F P, ∃ s ∈ S, ∃ c : Ql p, (ρ g).val = c • s := by
  intro g hg
  let C : Set (Matrix (Fin n) (Fin n) (Ql p)) := ⋃ s ∈ S, {A | ∃ c : Ql p, A = c • s}
  have hC : IsClosed C := isClosed_biUnion_finset fun s _ => line_closed s
  suffices h : (ρ g).val ∈ C by
    obtain ⟨s, hs, c, e⟩ := Set.mem_iUnion₂.1 h
    exact ⟨s, hs, c, e⟩
  rw [← hC.closure_eq, mem_closure_iff_nhds]
  intro U hU
  have hgF : g ∈ Gal F := hg.2
  have hc := hrep.2 g hgF hU
  obtain ⟨O, hOo, hgO, hOU⟩ := mem_nhdsWithin.1 hc
  have h1 : (fun y => g * y) ⁻¹' O ∈ 𝓝 (1 : AbsGaloisRat) :=
    (continuous_const_mul g).continuousAt.preimage_mem_nhds (by simpa using hOo.mem_nhds hgO)
  obtain ⟨E, fE, hE⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 h1
  obtain ⟨w, hw, hwg⟩ := WeilDeligneTheory.exists_mem_weilGroup_inv_mul_mem_gal E hg
  have hwO : w ∈ O := by
    have := hE (inv_mem hwg : (w⁻¹ * g)⁻¹ ∈ Gal E)
    simpa using this
  have hwF : w ∈ Gal F := (WeilDeligneTheory.weilGroup_le_loc hw).2
  obtain ⟨s, hs, c, e⟩ := hW w hw
  exact ⟨(ρ w).val, hOU ⟨hwO, hwF⟩, Set.mem_iUnion₂.2 ⟨s, hs, c, e⟩⟩

theorem exists_finite_mod_scalars_weilGroup {F : Fld} {P : Ideal Zb} [FiniteDimensional ℚ F] [P.IsMaximal]
    {x : LocalCorrespondence.LF} {V : LocalCorrespondence.WD x n} (hV : V.Irr) (f : AbsGaloisRat → x.W)
    (hmul : ∀ g ∈ WeilDeligneTheory.WW F P, ∀ h ∈ WeilDeligneTheory.WW F P, f (g * h) = f g * f h)
    (hsurj : ∀ w, ∃ g ∈ WeilDeligneTheory.WW F P, f g = w)
    (hsm : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ WeilDeligneTheory.LocalInertiaGroup F P, g ∈ Gal N → V.ρ (f g) = 1) :
    ∃ S0 : Set (LocalCorrespondence.Mat n), S0.Finite ∧ ∀ g ∈ WeilDeligneTheory.WW F P, ∃ s ∈ S0, ∃ c : ℂ, V.ρ (f g) = c • s := by
  haveI : NeZero n := ⟨hV.1.ne'⟩
  obtain ⟨N, fN, hN⟩ := hsm
  haveI : (Gal N).FiniteIndex := by
    first | exact TB9.gal_fi fN | exact TC9.gal_fi fN | exact WeilDeligneTheory.gal_fi fN
  let r : AbsGaloisRat → (LocalCorrespondence.Mat n)ˣ := fun g => V.ρ.toHomUnits (f g)
  have f1 : f 1 = 1 := by
    have h := hmul 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at h
    simpa using h
  let Rh : WeilDeligneTheory.WW F P →* (LocalCorrespondence.Mat n)ˣ :=
    { toFun := fun g => r g.1
      map_one' := by simp [r, f1]
      map_mul' := fun a b => by
        simp only [r, Subgroup.coe_mul]
        rw [hmul a.1 a.2 b.1 b.2, map_mul] }
  have hRh : ∀ y : WeilDeligneTheory.WW F P, Rh y = r y.1 := fun _ => rfl
  let T0 := r '' (WeilDeligneTheory.LocalInertiaGroup F P : Set AbsGaloisRat)
  have hT0 : T0.Finite := by
    refine TotallyRealModularity.ConstantTraceCosets.fin_img (WeilDeligneTheory.LocalInertiaGroup F P) (Gal N) r (fun a ha b hb => ?_) (fun g hg hgN => ?_)
    · simp only [r]
      rw [hmul a (WeilDeligneTheory.localInertiaGroup_le_weilGroup ha) b (WeilDeligneTheory.localInertiaGroup_le_weilGroup hb), map_mul]
    · exact Units.ext (hN g hg hgN)
  obtain ⟨φ0, hφ0⟩ := WeilDeligneTheory.ex_frob F P
  have hφW : φ0 ∈ WeilDeligneTheory.WW F P := WeilDeligneTheory.mem_weilGroup_of_isFrob hφ0
  set y0 : WeilDeligneTheory.WW F P := ⟨φ0, hφW⟩ with hy0
  set Φ := Rh y0 with hΦ
  have hconj : ∀ t ∈ T0, ∀ k : ℕ, Φ ^ k * t * (Φ ^ k)⁻¹ ∈ T0 := by
    rintro _ ⟨σ, hσ, rfl⟩ k
    have hσW : σ ∈ WeilDeligneTheory.WW F P := WeilDeligneTheory.localInertiaGroup_le_weilGroup hσ
    refine ⟨φ0 ^ k * σ * (φ0 ^ k)⁻¹, WeilDeligneTheory.conj_II' (pow_mem (WeilDeligneTheory.weilGroup_le_loc hφW) k) hσ, ?_⟩
    have e : (⟨φ0 ^ k * σ * (φ0 ^ k)⁻¹, mul_mem (mul_mem (pow_mem hφW k) hσW) (inv_mem (pow_mem hφW k))⟩ :
        WeilDeligneTheory.WW F P) = y0 ^ k * ⟨σ, hσW⟩ * (y0 ^ k)⁻¹ := Subtype.ext (by simp [hy0])
    exact (congrArg Rh e).trans (by rw [map_mul, map_mul, map_inv, map_pow]; rfl)
  haveI : Finite T0 := hT0.to_subtype
  let c : ℕ → (T0 → T0) := fun k t => ⟨Φ ^ k * t.1 * (Φ ^ k)⁻¹, hconj t.1 t.2 k⟩
  obtain ⟨a, b, hab, hcab⟩ := Finite.exists_ne_map_eq_of_infinite c
  have key : ∀ a b : ℕ, a < b → c a = c b → ∃ e : ℕ, 0 < e ∧ ∀ t ∈ T0, Φ ^ e * t = t * Φ ^ e := by
    intro a b hlt hc
    refine ⟨b - a, by omega, fun t ht => ?_⟩
    have h := congrArg (fun z : T0 → T0 => (z ⟨t, ht⟩).1) hc
    simp only [c] at h
    have hb : b = a + (b - a) := by omega
    rw [hb, pow_add] at h
    have h2 : MulAut.conj (Φ ^ a) t = MulAut.conj (Φ ^ a) (MulAut.conj (Φ ^ (b - a)) t) := by
      simp only [MulAut.conj_apply]
      rw [h]; group
    have h3 := (MulAut.conj (Φ ^ a)).injective h2
    rw [MulAut.conj_apply] at h3
    calc Φ ^ (b - a) * t = Φ ^ (b - a) * t * (Φ ^ (b - a))⁻¹ * Φ ^ (b - a) := by group
      _ = t * Φ ^ (b - a) := by rw [← h3]
  obtain ⟨e, he, hcomm⟩ : ∃ e : ℕ, 0 < e ∧ ∀ t ∈ T0, Φ ^ e * t = t * Φ ^ e := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact key a b h hcab
    · exact key b a h hcab.symm
  set Z := Φ ^ e with hZ
  have hZc : ∀ y : WeilDeligneTheory.WW F P, Commute Z (Rh y) := by
    intro y
    have hσ : (φ0 ^ WeilDeligneTheory.deg F P y.1)⁻¹ * y.1 ∈ WeilDeligneTheory.LocalInertiaGroup F P := WeilDeligneTheory.frob_dec hφ0 y.2
    have hy : y = y0 ^ WeilDeligneTheory.deg F P y.1 * ⟨(φ0 ^ WeilDeligneTheory.deg F P y.1)⁻¹ * y.1, WeilDeligneTheory.localInertiaGroup_le_weilGroup hσ⟩ :=
      Subtype.ext (by simp [hy0])
    rw [hy, map_mul, map_zpow]
    refine Commute.mul_right (((Commute.refl Φ).pow_left e).zpow_right _) ?_
    exact hcomm _ ⟨_, hσ, rfl⟩
  have hZV : ∀ w, Commute Z.val (V.ρ w) := by
    intro w
    obtain ⟨g, hg, rfl⟩ := hsurj w
    have e2 := congrArg Units.val (hZc ⟨g, hg⟩).eq
    rw [Units.val_mul, Units.val_mul] at e2
    exact e2
  obtain ⟨l, hl⟩ := schur_C hV hZV
  have hl0 : l ≠ 0 := by
    rintro rfl
    have : Z.val = 0 := by rw [hl, zero_smul]
    exact Z.ne_zero this
  let μ : ℂˣ := Units.mk0 l hl0
  have hZμ : Z = Units.map (algebraMap ℂ (LocalCorrespondence.Mat n)).toMonoidHom μ := Units.ext (by
    simp [μ, hl, Algebra.algebraMap_eq_smul_one])
  refine ⟨{s | ∃ k < e, ∃ t ∈ T0, s = (Φ ^ k * t).val}, ?_, fun g hg => ?_⟩
  · refine (((Set.finite_Iio e).prod hT0).image fun kt : ℕ × (LocalCorrespondence.Mat n)ˣ => (Φ ^ kt.1 * kt.2).val).subset ?_
    rintro s ⟨k, hk, t, ht, rfl⟩
    exact ⟨(k, t), ⟨hk, ht⟩, rfl⟩
  · have hσ : (φ0 ^ WeilDeligneTheory.deg F P g)⁻¹ * g ∈ WeilDeligneTheory.LocalInertiaGroup F P := WeilDeligneTheory.frob_dec hφ0 hg
    have hy : (⟨g, hg⟩ : WeilDeligneTheory.WW F P) = y0 ^ WeilDeligneTheory.deg F P g * ⟨(φ0 ^ WeilDeligneTheory.deg F P g)⁻¹ * g, WeilDeligneTheory.localInertiaGroup_le_weilGroup hσ⟩ :=
      Subtype.ext (by simp [hy0])
    set d := WeilDeligneTheory.deg F P g with hd
    have he' : (0 : ℤ) < e := by exact_mod_cast he
    have hdm : d = e * (d / e) + (d % e) := by
      first
        | (rw [Int.emod_def]; ring)
        | (have := Int.mul_ediv_add_emod d e; linarith)
        | (have := Int.ediv_add_emod d e; linarith)
        | (have := Int.emod_add_mul_ediv d e; linarith)
    have hr0 : 0 ≤ d % e := Int.emod_nonneg d he'.ne'
    have hre : d % e < e := Int.emod_lt_of_pos d he'
    set t := Rh ⟨(φ0 ^ d)⁻¹ * g, WeilDeligneTheory.localInertiaGroup_le_weilGroup hσ⟩ with ht
    have hΦd : Φ ^ d = Z ^ (d / e) * Φ ^ (d % e).toNat := by
      rw [hZ, ← zpow_natCast, ← zpow_mul, ← zpow_natCast Φ (d % e).toNat, Int.toNat_of_nonneg hr0,
        ← zpow_add, ← hdm]
    refine ⟨(Φ ^ (d % e).toNat * t).val, ⟨(d % e).toNat, by omega, t, ⟨_, hσ, rfl⟩, rfl⟩, ((μ ^ (d / e) : ℂˣ) : ℂ), ?_⟩
    have h1 : V.ρ (f g) = (Rh ⟨g, hg⟩).val := rfl
    rw [h1, hy, map_mul, map_zpow, ← hΦ, hΦd, hZμ, ← map_zpow, mul_assoc, Units.val_mul, Units.coe_map]
    show algebraMap ℂ (LocalCorrespondence.Mat n) ((μ ^ (d / e) : ℂˣ) : ℂ) * _ = _
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

theorem sc_place {F : Fld} [NumberField F] {ι : Ql p ≃+* ℂ} {ρ : Rep p n} (hrep : IsRep F ρ) {v : RamanujanSelberg.Pl F}
    {V : LocalCorrespondence.WD (LocalCorrespondence.lf v) n} (hWD : ∀ i, RegularReciprocity.St.Over v i → RegularReciprocity.St.IsWeilDeligneAwayFromP ι ρ i V 0) (hN : V.N = 0) (hV : V.Irr)
    {P : Ideal Zb} (hP : P.IsMaximal) (hv : v.asIdeal = P.under (𝓞 F)) :
    AutomorphyLiftingStatement.Irr (AutomorphyLiftingStatement.loc F P) ρ ∧ ∃ S : Finset (Matrix (Fin n) (Fin n) (Ql p)),
      ∀ g ∈ AutomorphyLiftingStatement.loc F P, ∃ s ∈ S, ∃ c : Ql p, (ρ g).val = c • s := by
  haveI := hP
  obtain ⟨f, X, hmul, hsurj, -, hsm, hrel⟩ := exists_conj_weilGroup_of_irreducible hWD hN hV hP hv
  refine ⟨irr_loc hV f X hsurj hrel, ?_⟩
  obtain ⟨S0, hS0, h0⟩ := exists_finite_mod_scalars_weilGroup hV f hmul hsurj hsm
  let tr : LocalCorrespondence.Mat n → Matrix (Fin n) (Fin n) (Ql p) := fun s => (X.val * s * X⁻¹.val).map ι.symm
  refine ⟨(hS0.image tr).toFinset, scal_closure hrep _ fun g hg => ?_⟩
  obtain ⟨s, hs, c, e⟩ := h0 g hg
  refine ⟨tr s, (hS0.image tr).mem_toFinset.2 ⟨s, hs, rfl⟩, ι.symm c, ?_⟩
  have h1 : (ρ g).val.map ι = X.val * V.ρ (f g) * X⁻¹.val := by
    rw [← hrel g hg, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  have h2 : (ρ g).val = ((ρ g).val.map ι).map ι.symm := by
    ext a b; simp
  rw [h2, h1, e, Matrix.mul_smul, Matrix.smul_mul]
  ext a b
  simp only [tr, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]

end ArtinGaloisProofs.FormLocalProperties
