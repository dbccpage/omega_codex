import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.ProPGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles

@[ext] structure czH (R : Type) where
  x : R
  y : R
  z : R

instance unitriangularMul {R : Type} [CommRing R] : Mul (czH R) := ⟨fun a b => ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.x * b.y⟩⟩
instance czOne {R : Type} [CommRing R] : One (czH R) := ⟨⟨0, 0, 0⟩⟩
instance czInv {R : Type} [CommRing R] : Inv (czH R) := ⟨fun a => ⟨-a.x, -a.y, a.x * a.y - a.z⟩⟩
theorem unitriangular_mul_def {R : Type} [CommRing R] (a b : czH R) : a * b = ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.x * b.y⟩ := rfl
theorem unitriangular_one_def {R : Type} [CommRing R] : (1 : czH R) = ⟨0, 0, 0⟩ := rfl
theorem unitriangular_inv_def {R : Type} [CommRing R] (a : czH R) : a⁻¹ = ⟨-a.x, -a.y, a.x * a.y - a.z⟩ := rfl
instance czGroup {R : Type} [CommRing R] : Group (czH R) := Group.ofLeftAxioms
  (fun a b c => by ext <;> simp only [unitriangular_mul_def] <;> ring)
  (fun a => by ext <;> simp only [unitriangular_mul_def, unitriangular_one_def] <;> ring)
  (fun a => by ext <;> simp only [unitriangular_mul_def, unitriangular_one_def, unitriangular_inv_def] <;> ring)
def tripleCoordinateEquiv (R : Type) : czH R ≃ R × R × R where
  toFun a := (a.x, a.y, a.z)
  invFun a := ⟨a.1, a.2.1, a.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {p : ℕ} [Fact p.Prime]

theorem padicHom_mem_openSubgroup_of_one_mem {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] (O : OpenSubgroup Q)
    (w : Multiplicative ℤ_[p] →ₜ* Q) (h : w (ofAdd 1) ∈ O) (s : Multiplicative ℤ_[p]) : w s ∈ O := by
  have hc : IsClosed {t : ℤ_[p] | w (ofAdd t) ∈ O} := O.isClosed.preimage (w.continuous.comp continuous_ofAdd)
  refine (PadicInt.denseRange_natCast (p := p)).induction_on (p := fun t => w (ofAdd t) ∈ O) (toAdd s) hc fun n => ?_
  have : ofAdd (n : ℤ_[p]) = ofAdd (1 : ℤ_[p]) ^ n := by rw [← ofAdd_nsmul]; simp
  rw [this, map_pow]
  exact pow_mem h n

theorem proPGroup_free {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] (y : Q) (w : Multiplicative ℤ_[p] →ₜ* Q)
    (s t : Multiplicative ℤ_[p]) (e : y * w s * y⁻¹ = w t)
    (H : ∀ (D : Type) [Group D] [Finite D], IsPGroup p D → ∀ u v : D, ∃ (O : OpenSubgroup Q) (hy : y ∈ O) (hz : w (ofAdd 1) ∈ O) (t : O →* D),
      IsLocallyConstant t ∧ t ⟨y, hy⟩ = u ∧ t ⟨_, hz⟩ = v) : s = 1 := by
  have key : ∀ r, PadicInt.toZModPow r (toAdd s) = PadicInt.toZModPow r 0 := by
    intro r
    haveI : NeZero (p ^ r) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    haveI : Finite (czH (ZMod (p ^ r))) := Finite.of_equiv _ (tripleCoordinateEquiv _).symm
    have hP : IsPGroup p (czH (ZMod (p ^ r))) := IsPGroup.of_card (n := r + (r + r)) (by
      rw [Nat.card_congr (tripleCoordinateEquiv _), Nat.card_prod, Nat.card_prod, Nat.card_zmod, pow_add, pow_add])
    obtain ⟨O, hy, hz, f, hf, fy, fz⟩ := H _ hP ⟨1, 0, 0⟩ ⟨0, 1, 0⟩
    letI : TopologicalSpace (czH (ZMod (p ^ r))) := ⊥
    haveI : DiscreteTopology (czH (ZMod (p ^ r))) := ⟨rfl⟩
    let w' : Multiplicative ℤ_[p] →* O := w.toMonoidHom.codRestrict O.toSubgroup (padicHom_mem_openSubgroup_of_one_mem O w hz)
    have hw' : Continuous w' := w.continuous.subtype_mk _
    let g : Multiplicative ℤ_[p] →* czH (ZMod (p ^ r)) :=
      { toFun := fun a => ⟨0, PadicInt.toZModPow r (toAdd a), 0⟩
        map_one' := by simp [unitriangular_one_def]
        map_mul' := fun a b => by simp [unitriangular_mul_def] }
    have hg : Continuous g :=
      (((isLocallyConstant_toZModPow₉ r).comp_continuous continuous_toAdd).comp fun c : ZMod (p ^ r) => (⟨0, c, 0⟩ : czH _)).continuous
    have E : f.comp w' = g := continuous_hom_padicInt_ext_one _ _ (hf.continuous.comp hw') hg (by
      have : g (ofAdd 1) = ⟨0, 1, 0⟩ := by simp [g]
      rw [this, ← fz]; rfl)
    have e' : (⟨y, hy⟩ : O) * w' s = w' t * ⟨y, hy⟩ := Subtype.ext (by
      change y * w s = w t * y
      rw [← e]; simp)
    have e2 := congrArg f e'
    rw [map_mul, map_mul, fy] at e2
    have a1 : f (w' s) = g s := DFunLike.congr_fun E s
    have a2 : f (w' t) = g t := DFunLike.congr_fun E t
    rw [a1, a2] at e2
    have := congrArg czH.z e2
    simpa [g, unitriangular_mul_def] using this
  have : toAdd s = 0 := PadicInt.ext_of_toZModPow.1 key
  exact this

theorem exists_injective_closed_proPSurfaceGroup (hD : SurfaceGroupDoubling) (g n : ℕ) (F : Type) [Group F] [TopologicalSpace F] [Pf F] (S : ProPSurfaceGroup p g n F) (h : 2 < 2 * g + n) :
    ∃ (k : ℕ) (Q : Type) (_ : Group Q) (_ : TopologicalSpace Q) (_ : Pf Q) (_ : ProPSurfaceGroup p (k + 2) 0 Q) (i : F →ₜ* Q), Function.Injective i := by
  cases n with
  | zero =>
    obtain ⟨k, rfl⟩ : ∃ k, g = k + 2 := ⟨g - 2, by omega⟩
    exact ⟨k, F, _, _, inferInstance, S, ContinuousMonoidHom.id F, fun _ _ h => h⟩
  | succ n =>
    obtain ⟨Q, _, _, _, T, i, -, hi, -⟩ := hD p g n F S (ContinuousMulEquiv.refl F) 1 (by omega)
      ⟨fun i => ⟨i, IsConj.refl _⟩, fun l m _ _ => by rw [Units.val_one, one_mul]; rfl⟩ (fun i => IsConj.refl _)
    obtain ⟨k, hk⟩ : ∃ k, 2 * g + n = k + 2 := ⟨2 * g + n - 2, by omega⟩
    exact ⟨k, Q, _, _, inferInstance, hk ▸ T, i, hi⟩

theorem exists_root_not_pth_power {F : Type} [Group F] [TopologicalSpace F] [Pf F] (hF : IsProPGroup₃ p F) (d : F) (hd : d ≠ 1) :
    ∃ (r : ℕ) (z : F), z ^ p ^ r = d ∧ ∀ z', z' ^ p ≠ z := by
  by_contra hc
  push Not at hc
  have all : ∀ r, ∃ z : F, z ^ p ^ r = d := by
    intro r
    induction r with
    | zero => exact ⟨d, by simp⟩
    | succ r ih =>
      obtain ⟨z, hz⟩ := ih
      obtain ⟨z', hz'⟩ := hc r z hz
      exact ⟨z', by rw [pow_succ', pow_mul, hz', hz]⟩
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := F) (isOpen_compl_singleton (x := d)) hd.symm
  obtain ⟨e, he⟩ := hF N.toOpenSubgroup
  obtain ⟨z, hz⟩ := all e
  haveI : N.toOpenSubgroup.toSubgroup.Normal := N.isNormal'
  have := Subgroup.pow_index_mem N.toOpenSubgroup.toSubgroup z
  rw [he, hz] at this
  exact hN this rfl

theorem centralisersProcyclicMalnormal_of_doubling (hK : SurfaceGroupBasicProperties) (hD : SurfaceGroupDoubling) (h2 : F2) (hT : ClosedSurfaceGroupTorsionFree) : CentralisersProcyclicMalnormal := by
  intro p _ g n F _ _ _ S d hg hd
  obtain ⟨k, Q, _, _, _, T, i, hi⟩ := exists_injective_closed_proPSurfaceGroup hD g n F S hg
  have hZ := (hK.2.2.1 p).2.2 F S.pro
  obtain ⟨r, z, hz, hmax⟩ := exists_root_not_pth_power (p := p) S.pro d hd
  obtain ⟨x, hx, -⟩ := hZ z
  have hz1 : z ≠ 1 := by rintro rfl; exact hd (by simpa using hz.symm)
  have hinj : Function.Injective x := by
    have := hT p k Q T (i.comp x) (by
      change i (x _) ≠ 1
      rw [hx]; exact fun h => hz1 (hi (h.trans (map_one i).symm)))
    exact Function.Injective.of_comp (f := i) this
  have ML : ∀ y s t, s ≠ 1 → y * x s * y⁻¹ = x t → ∃ t', y = x t' := by
    intro y s t hs e
    rcases h2 p k Q T (i y) ((i.comp x) (ofAdd 1)) with ⟨w, a, b, h1, ha, hb⟩ | H
    · rcases h1 with h1 | h1
      · obtain ⟨v, hv, -⟩ := hZ y
        have E : w.toMonoidHom = (i.comp v).toMonoidHom := continuous_hom_padicInt_ext_one _ _ w.continuous (i.comp v).continuous (by
          change w _ = i (v _)
          rw [h1, hv])
        have hb' : x (ofAdd 1) = v b := hi (hb.trans (DFunLike.congr_fun E b))
        by_cases hu : IsUnit (toAdd b)
        · obtain ⟨c, hc⟩ := hu.exists_right_inv
          have := map_apply_ofAdd_eq_conj_of_one x v (MonoidHom.id F) continuous_id (toAdd b) 1 (by simpa using hb') c
          refine ⟨ofAdd c, ?_⟩
          rw [hc, hv] at this
          simpa using this.symm
        · have hm : toAdd b ∈ IsLocalRing.maximalIdeal ℤ_[p] := hu
          rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hm
          obtain ⟨c, hc⟩ := hm
          refine (hmax (v (ofAdd c)) ?_).elim
          rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, ← hc, ← hx, hb']; rfl
      · have E : w.toMonoidHom = (i.comp x).toMonoidHom := continuous_hom_padicInt_ext_one _ _ w.continuous (i.comp x).continuous h1
        exact ⟨a, hi (ha.trans (DFunLike.congr_fun E a))⟩
    · refine (hs (proPGroup_free (i y) (i.comp x) s t ?_ H)).elim
      change i y * i (x s) * (i y)⁻¹ = i (x t)
      rw [← e, map_mul, map_mul, map_inv]
  have hdx : d = x (ofAdd 1 ^ p ^ r) := by rw [map_pow, hx, hz]
  refine ⟨x, hinj, fun y => ⟨fun hy => ML y (ofAdd 1 ^ p ^ r) (ofAdd 1 ^ p ^ r) ?_ ?_, ?_⟩, ML⟩
  · intro h; rw [h, map_one] at hdx; exact hd hdx
  · rw [← hdx, hy.eq]; simp
  · rintro ⟨t, rfl⟩
    rw [hdx]
    exact (Commute.all _ _).map x
end ProPGrothendieck.CuspidalExtension
