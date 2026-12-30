import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.Places
import Gln.ArtinConjecture.GaloisFields.Families.ModelHeckeData.InducedEntries
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinGaloisProofs.HeckeAxisLocal
open ArtinSoluble ArtinSoluble.Main Polynomial Filter Topology

variable {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : ArtinGalois.Fam.Coef B} {G : Ground Δ c} {Bz : ArtinSoluble.Z.Base B.p}

theorem T_le_Γ : DworkFamily.St.Gal G.D.K ⊓ DworkFamily.St.Gal G.A.Mt ≤ DworkFamily.St.Gal (G.D.kF ⊔ G.A.M) := fun g hg => by
  obtain ⟨hK, hMt⟩ := hg
  have hMt' := (G.A.hMt g).1 hMt
  exact R.Construct.mem_sup.2 ⟨R.Construct.mem_sup.2 ⟨FrobeniusInertiaGalois₂.Gal_anti G.D.hEK hK, FrobeniusInertiaGalois₂.Gal_anti G.D.hFK hK⟩,
    (G.A.hM g).2 ⟨hMt'.1, hMt'.2.1⟩⟩

theorem inertia_mem_gal_and_psi_eq_one (M : G.Model Bz) {w : Place B.p} (hw : w ∉ pPlaces B.p) {x : 𝔾 B.p} (hx : x ∈ w.I)
    (hxK : x ∈ M.S.K) : toAbsoluteGalois B.p x ∈ DworkFamily.St.Gal G.D.K ⊓ DworkFamily.St.Gal G.A.Mt ∧
      ((G.A.ψ (toAbsoluteGalois B.p x) : Matrix (Fin 1) (Fin 1) (DworkFamily.St.Ql B.p))) = 1 := by
  classical
  obtain ⟨g, v, rfl⟩ := w.exists_eq_smul_ofSeq
  rw [Place.mem_I_smul, Place.I_ofSeq] at hx
  have hp : ∀ᶠ m in (NatHyperfilter : Filter ℕ), (v m).char ≠ B.p := by
    refine Ultrafilter.eventually_not.2 fun h => hw ?_
    show (g • Place.ofSeq B.p v).char = _
    rw [Place.Aux.char_eq]
    exact Filter.Germ.coe_eq.2 h
  have := G.A.finiteDimensional_Mt
  set T : Subgroup GQ := DworkFamily.St.Gal G.D.K ⊓ DworkFamily.St.Gal G.A.Mt with hT
  have hTo : IsOpen (T : Set GQ) := (FrobeniusInertiaGalois₂.isOpen_Gal _).inter (FrobeniusInertiaGalois₂.isOpen_Gal _)
  have hTc : IsClosed (T : Set GQ) := Subgroup.isClosed_of_isOpen _ hTo
  set Z : Set GQ := (T : Set GQ) ∩ (fun h => (G.A.ψ h : Matrix (Fin 1) (Fin 1) (DworkFamily.St.Ql B.p))) ⁻¹' {1} with hZ'
  have hZ : IsClosed Z := (G.A.rep.2.mono T_le_Γ).preimage_isClosed_of_isClosed hTc isClosed_singleton
  set f : 𝔾 B.p → 𝔾 B.p := fun y => g * y * g⁻¹ with hf'
  have hf : Continuous f := (continuous_const.mul continuous_id).mul continuous_const
  set C : Set (𝔾 B.p) := (f ⁻¹' (M.S.K : Set (𝔾 B.p)))ᶜ ∪ f ⁻¹' ((toAbsoluteGalois B.p) ⁻¹' Z) with hC'
  have hC : IsClosed C :=
    (M.S.K.isOpen.preimage hf).isClosed_compl.union (hZ.preimage ((toAbsoluteGalois B.p).continuous.comp hf))
  have key := limSub_subset hC (fun s hs => ?_) hx
  · have e : f (g⁻¹ * x * g) = x := by simp [f, mul_assoc]
    rcases key with k | k
    · exact absurd (show f (g⁻¹ * x * g) ∈ (M.S.K : Set (𝔾 B.p)) by rw [e]; exact hxK) k
    · have k' : toAbsoluteGalois B.p (f (g⁻¹ * x * g)) ∈ Z := k
      rw [e] at k'
      exact ⟨k'.1, k'.2⟩
  · by_cases hK : f (ofSeq B.p s) ∈ M.S.K
    · right
      set h := toAbsoluteGalois B.p g with hh
      set s' : ℕ → GQ := fun m => h * s m * h⁻¹ with hs'
      set u := toAbsoluteGalois B.p (f (ofSeq B.p s)) with hu
      have tu : Tendsto s' (NatHyperfilter : Filter ℕ) (𝓝 u) := by
        have e : u = h * ulim s * h⁻¹ := by simp [hu, f, map_mul, map_inv, toAbsGaloisRat_ofSeq, hh]
        rw [e]
        exact ((continuous_const.mul continuous_id).mul continuous_const).continuousAt.tendsto.comp (tendsto_ultralimit s)
      have uK : u ∈ DworkFamily.St.Gal G.D.K := (M.fits.K _).1 hK
      have ev1 : ∀ᶠ m in (NatHyperfilter : Filter ℕ), s' m ∈ DworkFamily.St.Gal G.D.K := tu.eventually ((FrobeniusInertiaGalois₂.isOpen_Gal _).mem_nhds uK)
      have inI : ∀ m, s' m ∈ DworkFamily.St.Ine (h • v m).ideal := fun m =>
        QPlace.mem_I_smul.2 (by simpa [s', mul_assoc] using hs m)
      have ev2 : ∀ᶠ m in (NatHyperfilter : Filter ℕ), s' m ∈ T := ev1.mono fun m hm => by
        have := G.A.unr _ (h • v m).isMaximal (Subgroup.mem_inf.2 ⟨inI m, FrobeniusInertiaGalois₂.Gal_anti G.D.hFK hm⟩)
        exact ⟨(R.Construct.mem_sup.1 this).1, (R.Construct.mem_sup.1 this).2⟩
      have uT : u ∈ T := hTc.mem_of_tendsto tu ev2
      have ev3 : ∀ᶠ m in (NatHyperfilter : Filter ℕ), (G.A.ψ (s' m) : Matrix (Fin 1) (Fin 1) (DworkFamily.St.Ql B.p)) = 1 :=
        (ev2.and hp).mono fun m hm => by
          have np : (B.p : DworkFamily.St.Zb) ∉ (h • v m).ideal := fun k =>
            hm.2 ((QPlace.char_smul h (v m)).symm.trans (QPlace.char_eq_of_mem B.fp.out k))
          rw [G.A.unrψ _ (h • v m).isMaximal np _ ⟨inI m, T_le_Γ hm.1⟩]
          rfl
      have cψ : ContinuousAt (fun h => (G.A.ψ h : Matrix (Fin 1) (Fin 1) (DworkFamily.St.Ql B.p))) u :=
        G.A.rep.2.continuousAt ((isOpen_Γ (G := G)).mem_nhds (T_le_Γ uT))
      have e1 : (G.A.ψ u : Matrix (Fin 1) (Fin 1) (DworkFamily.St.Ql B.p)) = 1 :=
        tendsto_nhds_unique (cψ.tendsto.comp tu) (tendsto_const_nhds.congr' (ev3.mono fun m hm => hm.symm))
      exact ⟨uT, e1⟩
    · left; exact hK


theorem inertia_basic (M : G.Model Bz) {w : Place B.p} (hw : w ∉ pPlaces B.p) {y : 𝔾 B.p} (hy : y ∈ w.I)
    (hyK : y ∈ M.S.K) : M.S.rot y = 0 ∧ M.S.ω y = 1 ∧ M.Y.ψ 0 y = 1 := by
  obtain ⟨hT, hψ⟩ := inertia_mem_gal_and_psi_eq_one M hw hy hyK
  have hMt := (G.A.hMt _).1 hT.2
  have hF := M.S.K_le_F hyK
  have rot0 : M.S.rot y = 0 := by rw [M.fits.rot _ hF]; exact hMt.2.1
  have ω1 : M.S.ω y = 1 := by
    have := M.fits.ω y
    rw [hMt.2.2] at this
    exact Units.ext (by simpa using this)
  refine ⟨rot0, ω1, ?_⟩
  have e := M.ψ y (M.S.K_le_kF hyK) rot0
  have vi := G.seed.2.2.1
  have hΓ := T_le_Γ (G := G) hT
  have e2 : G.A.psiIntegral c (toAbsoluteGalois B.p y) = 1 := by
    unfold ArtinGalois.Fam.F0.psiIntegral
    rw [dif_pos (vi _ hΓ)]
    apply Subtype.ext
    simp [hψ]
  rw [e2] at e
  exact Units.ext (M.eO.injective (by rw [e]; simp))

theorem ind_inertia (M : G.Model Bz) {w : Place B.p} (hw : w ∉ M.S.pR) (ι : M.S.GK) (hι : (ι : 𝔾 B.p) ∈ w.I) :
    M.Y.ind ι = 1 := by
  classical
  have hwp : w ∉ pPlaces B.p := fun h => hw (.inl h)
  obtain ⟨rot0, ω1, -⟩ := inertia_basic M hwp hι ι.2
  have act_ι : ∀ j, M.S.act ι j = j := fun j => by simp [R.Setting.act, rot0, ω1]
  have ψj : ∀ j, M.Y.ψ j ι = 1 := fun j => by
    obtain ⟨t, ht, rt⟩ := M.S.rot_surj j
    have tK := M.S.Kω_le_K ht
    have hy : t⁻¹ * ι * t ∈ (t⁻¹ • w).I := by simpa using (Place.conj_mem_I_smul (g := t⁻¹) (w := w)).2 hι
    have hyK : t⁻¹ * ι * t ∈ M.S.K := mul_mem (mul_mem (inv_mem tK) ι.2) tK
    have hwp' : t⁻¹ • w ∉ pPlaces B.p := by simpa using hwp
    obtain ⟨r', -, ψ0⟩ := inertia_basic M hwp' hy hyK
    have a0 : M.S.act t 0 = j := by simp [R.Setting.act, rt]
    have a1 : M.S.act (t⁻¹ * ι * t) 0 = 0 := by simp [R.Setting.act, r']
    have m1 := M.Y.ψ_mul 0 ι (M.S.K_le_kF ι.2) t (M.S.K_le_kF tK)
    have m2 := M.Y.ψ_mul 0 t (M.S.K_le_kF tK) (t⁻¹ * ι * t) (M.S.K_le_kF hyK)
    rw [a0] at m1
    rw [a1, ψ0, mul_one, show t * (t⁻¹ * ι * t) = ι * t by group] at m2
    rw [m2] at m1
    exact mul_eq_right.1 m1.symm
  ext i j
  simp only [R.Family.ind, R.Setting.monomial, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply, act_ι, Matrix.one_apply]
  split_ifs
  · simp [ψj, M.S.ξ_unram j w hwp ι hι ι.2]
  · rfl

end ArtinGaloisProofs.HeckeAxisLocal
