import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystem
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
import Gln.ArtinConjecture.AllFields.Monodromy.PointsAndMoments
namespace ArtinAllFields.EF.MC.CoreGluing.MemberSystems
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa Function
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {B : Base p} {t : Bool} {K : Fld E} {ι R R' R'' G : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [IsCNL R]
  [CommRing R'] [IsCNL R'] [CommRing R''] [IsCNL R''] [CommGroup G] [TopologicalSpace G] (f : R →+* R') [IsLocalHom f] {j : Blk.Unr p →+* R}
  {x : MatRep K.G ι R} {X S₀ S T : K.Lev} {θ : Sys K R}

theorem measureRingMap_measureRingMap (g : R' →+* R'') [IsLocalHom g] (a : 𝔸 R G) : measureRingMap g (measureRingMap f a) = measureRingMap (g.comp f) a :=
  (mapCoeff_mapCoeff ..).trans (congrArg (mapCoeff G · a) (RingHom.ext (𝕆.map_map f g)))

theorem measureRingMap_inc (u) : measureRingMap f (inc R G u) = inc R' G (mapCoeff G (PowerSeries.map f) u) := by
  simp only [measureRingMap, inc, mapCoeff_mapCoeff]
  exact congrArg (mapCoeff G · u) (RingHom.ext (𝕆.map_of f))

theorem amap_glob_comm (b) : measureRingMap f (glob X S b) = glob X S (measureRingMap f b) := (push_mapCoeff ..).symm
theorem amap_down_comm (h : S ≤ T) (b) : measureRingMap f (down h b) = down h (measureRingMap f b) := (push_mapCoeff ..).symm

theorem pole_map {N} {a : 𝔸 R G} (h : HasPole N a) : HasPole N (measureRingMap f a) := fun e U u g k l => by
  have := charP_of_injective_ringHom (ResidueField.map f).injective (ringChar (ResidueField R))
  rw [ringChar.eq (ResidueField R') (ringChar (ResidueField R))] at u
  rw [co, measureRingMap, coeff_proj_mapCoeff, 𝕆.coeff_map]
  exact Ideal.pow_right_mono (map_maximalIdeal_le f) e (Ideal.map_pow f _ e ▸ Ideal.mem_map_of_mem f (h e U u g k l))

theorem desc_map {M N : Type} [CommGroup M] [CommGroup N] {φ : M →* N} (i : Injective φ) (χ : K.G →* M) : S.desc (φ.comp χ) = φ.comp (S.desc χ) := by
  have e : S.Has (φ.comp χ) ↔ S.Has χ := forall₂_congr fun _ _ => map_eq_one_iff φ i
  by_cases h : S.Has χ
  · rw [show S.desc χ = _ from dif_pos h, show S.desc (φ.comp χ) = _ from dif_pos (e.2 h)]; exact MonoidHom.ext (by rintro ⟨g⟩; rfl)
  · rw [show S.desc χ = 1 from dif_neg h, show S.desc (φ.comp χ) = 1 from dif_neg (mt e.1 h), MonoidHom.comp_one]

theorem values_map [Ints p R] [Ints p R'] (he : (Ints.e (p := p)).comp f = Ints.e) (inj : Injective f) {ψ Y} (h : HasValues B ψ Y S₀ x θ) :
    HasValues B ((Units.map f.toMonoidHom).comp ψ) Y S₀ (x.map f) fun S => measureRingMap f (θ S) := fun S m => (h S m).imp fun _ h =>
  ⟨h.1, h.2.mono fun a h O _ _ _ _ i _ e z χ o => by
    rw [measureRingMap_measureRingMap, desc_map (Units.map_injective inj)]
    exact h O (i.comp f) (by rw [← RingHom.comp_assoc, e, he]) z χ o⟩

variable [PComplete p R] [PComplete p R']

theorem mapMatrix_utw {Γ : Type} [Group Γ] (ε : Γ →* ℤ_[p]ˣ) (π : Γ →* G) (x : MatRep Γ ι R) (g) :
    (mapCoeff G (PowerSeries.map f)).mapMatrix (universalTwist ε π x g) = universalTwist ε π (x.map f) g := by
  have e (a : Multiplicative ℤ_[p]) : (onePow R a).1.map f = onePow R' a := by ext; simp [onePow]
  exact Matrix.ext fun i k => by simp [universalTwist, e]

theorem amap_euler_eq_euler_map : measureRingMap f (euler x S T) = euler (x.map f) S T := by
  have k {A C : Type} [CommRing A] [CommRing C] (φ : A →+* C) (m : Matrix ι ι A) : φ (1 - m).det = (1 - φ.mapMatrix m).det := by rw [φ.map_det, map_sub, map_one]
  rw [euler, measureRingMap_inc, eul, map_prod, euler, eul]
  simp only [k, mapMatrix_utw]

theorem norms_map (h : HasNorms S₀ x θ) : HasNorms S₀ (x.map f) fun S => measureRingMap f (θ S) := fun S T l a b => by
  rw [← amap_down_comm, h S T l a b, RingHom.map_mul, amap_euler_eq_euler_map]

variable [B.Over K.G] (hx : Small S₀ x) (l : X ≤ S₀)
include hx l

theorem selmer_map (h : IsSelmer B t j X S₀ x θ) : IsSelmer B t (f.comp j) X S₀ (x.map f) fun S => measureRingMap f (θ S) := by
  obtain ⟨b, ub, h⟩ := h
  obtain ⟨c, uc, k⟩ := Xi_map B t j hx l f
  refine ⟨_, (ub.map (measureRingMap f)).mul uc, fun S m => ?_⟩
  obtain ⟨u, uu, h⟩ := h S m
  obtain ⟨v, uv, k⟩ := k S m.le
  refine ⟨_, (uu.map (mapCoeff _ (PowerSeries.map f))).mul uv, ?_⟩
  simp only [h, RingHom.map_mul, k, measureRingMap_inc, amap_glob_comm]; ring

theorem selmerMod_map (su : Surjective ((residue R').comp f)) (h : SelmerMod B t j X S₀ x θ (maximalIdeal R)) :
    SelmerMod B t (f.comp j) X S₀ (x.map f) (fun S => measureRingMap f (θ S)) (maximalIdeal R') := by
  obtain ⟨A, _, _, _, _, _, s, one, h⟩ := h
  obtain ⟨C, _, c, _, g, _, loc, σ, one, e⟩ : ∃ (C : Type) (_ : CommRing C) (_ : IsCNL C) (_ : Algebra R' C) (g : A →+* C) (_ : IsLocalHom g)
      (_ : IsLocalHom (algebraMap R' C)) (σ : C →ₗ[R'] ResidueField R'), σ 1 = 1 ∧ (algebraMap R' C).comp f = g.comp (algebraMap R A) := by
    let e := RingEquiv.ofBijective (ResidueField.map f) ⟨RingHom.injective _, .of_comp (g := residue R) su⟩
    let k := (ResidueField.map (algebraMap R A)).comp e.symm.toRingHom
    let := k.toAlgebra
    let := (k.comp (residue R')).toAlgebra
    have : IsScalarTower R' (ResidueField R') (ResidueField A) := .of_algebraMap_eq' rfl
    obtain ⟨σ, one⟩ := Module.Projective.exists_dual_eq_one (ResidueField R') (one_ne_zero' (ResidueField A))
    exact ⟨ResidueField A, _, isCNL_of_surjective_of_nontrivial _ residue_surjective, inferInstance, residue A, inferInstance, RingHom.isLocalHom_comp k (residue R'),
      σ.restrictScalars R', one, RingHom.ext fun a => congrArg (ResidueField.map (algebraMap R A)) (e.symm_apply_apply (residue R a))⟩
  have pc : PComplete p C := .of_mem (maximalIdeal _) (by simpa using map_nonunit g _ (PComplete.mem_maximalIdeal p A))
  have h := selmer_map g (hx.map (algebraMap R A)) l h
  refine ⟨C, _, c, pc, _, loc, σ, one, ?_⟩
  rw [show (x.map f).base C = (x.map (algebraMap R A)).map g from congrArg x.map e]
  simpa only [measureRingMap_measureRingMap, ← RingHom.comp_assoc, e] using h

end ArtinAllFields.EF.MC.CoreGluing.MemberSystems
