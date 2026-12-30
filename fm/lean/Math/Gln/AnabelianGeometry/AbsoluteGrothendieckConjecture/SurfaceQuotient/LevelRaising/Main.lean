import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.LevelRaising.GroupDeterminant
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.LevelRaising.Valuation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.LevelRaising.Pushforward
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.LevelRaising.TransitionMatrix
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.LevelRaising.FormComparison

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.UniformWeightSurfaceGroups
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem up_chain {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    {ρ : H0 →* MulAut F} {W W' : Subgroup F} (L' : SurfaceTowerFloor p ρ W') (A : Act L' W) (z : W') :
    ∃ c : L'.P, L'.IsCrossedHomChain z c := by
  obtain ⟨c, hc⟩ := Submodule.mkQ_surjective _ (A.D z)
  exact ⟨c, (A.Related_iff_class_eq z c).2 hc⟩

theorem up_up : Up_Cut p := by
  intro hShap H0 F _ _ _ _ _ _ ρ W W' N L L' A n v hP hWo hW'o hh hW' hker hNW hNn hN' hGr
  classical
  obtain ⟨k, v0, u0, hk, hv0, hu0, hdet⟩ := hGr
  have hsub : W' ≤ W := fun y hy => ((hW' y).1 hy).1
  have hdiv : ∀ y ∈ W', ∀ j, (p : ℤ_[p]) ∣ L.ab y j := fun y hy => ((hW' y).1 hy).2
  have hnorm : ∀ w ∈ W, ∀ y ∈ W', w * y * w⁻¹ ∈ W' := by
    intro w hw y hy
    refine (hW' _).2 ⟨W.mul_mem (W.mul_mem hw (hsub hy)) (W.inv_mem hw), fun j => ?_⟩
    rw [up_ab_conj p L.hom hw (hsub hy)]
    exact hdiv y hy j
  obtain ⟨Bm, hBm⟩ := up_lin p L.ab L'.ab L.hom L'.hom L'.onto
    (Subgroup.isClosed_of_isOpen _ hW'o) hsub hdiv hker
  set π : padicIntMvPowerSeries p L'.h →+* padicIntMvPowerSeries p L.h := up_push p ((p : ℤ_[p]) • Bm) with hπdef
  have hπc : Continuous π := up_push_cont p _
  have hπ : ∀ y ∈ W', π (th p (L'.ab y)) = th p (L.ab y) := fun y hy => by
    rw [hπdef, up_push_th, ← hBm y hy]
  have hπθ : ∀ (g : W) (s : padicIntMvPowerSeries p L'.h), π (A.θ g s) = π s := by
    intro g s
    have e := up_ext p (π.comp (A.θ g).toRingHom) π (hπc.comp (A.θ_cont g)) hπc (fun a => by
      obtain ⟨y, hy, rfl⟩ := L'.onto a
      have h1 : A.θ g (th p (L'.ab y)) = th p (L'.ab ((g : F) * y * (g : F)⁻¹)) := A.θ_th g ⟨y, hy⟩
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
      rw [h1, hπ _ (hnorm _ g.2 _ hy), hπ _ hy, up_ab_conj p L.hom g.2 (hsub hy)])
    exact RingHom.congr_fun e s
  choose t ht using fun q : up_Q p L.h => L.onto (fun j => ((q j).val : ℤ_[p]))
  have htW : ∀ q, t q ∈ W := fun q => (ht q).1
  have hbar : ∀ q, up_bar p (L.ab (t q)) = q := fun q => by rw [(ht q).2, up_bar_nat]
  choose yN hyN using hk
  have hX : ∀ (a : Fin n) (q : up_Q p L.h), t q * (yN a : F) * (t q)⁻¹ ∈ W' := fun a q =>
    hNW (hNn _ (htW q) _ (hyN a).1)
  let X : Fin n × up_Q p L.h → W' := fun x => ⟨t x.2 * (yN x.1 : F) * (t x.2)⁻¹, hX x.1 x.2⟩
  let Y : Fin n → W' := fun a => ⟨yN a, hNW (hyN a).1⟩
  choose c hc using fun x => up_chain p L' A (X x)
  choose c' hc' using fun a => up_chain p L' A (Y a)
  set m := Fintype.card (up_Q p L.h) with hm
  let eQ : up_Q p L.h ≃ Fin m := Fintype.equivFin _
  have hinW : ∀ y ∈ W, L.ab y = 0 → y ∈ W' := fun y hy h0 =>
    (hW' y).2 ⟨hy, fun j => by rw [h0]; exact dvd_zero _⟩
  have huniq : ∀ w ∈ W, ∃! i : Fin m, (t (eQ.symm i))⁻¹ * w ∈ W' := by
    intro w hw
    refine ⟨eQ (up_bar p (L.ab w)), ?_, ?_⟩
    · simp only [Equiv.symm_apply_apply]
      rw [up_mem p L.hom hW' (htW _) hw, hbar]
    · intro i hi
      rw [up_mem p L.hom hW' (htW _) hw, hbar] at hi
      rw [← hi, Equiv.apply_symm_apply]
  obtain ⟨u, hu⟩ := hShap H0 F ρ W W' L L' π m (fun i => t (eQ.symm i)) hP hWo hW'o hsub hnorm hh
    hinW hπc hπ (fun i => htW _) huniq
  let Fq : up_Q p L.h → Matrix (Fin n) (Fin n) (padicIntMvPowerSeries p L.h) := fun q => Matrix.of fun a b =>
    th p (-L.ab (t q)) * π (L'.b (c (a, q)) (c' b))
  have hG : ∀ a b, L.b (k a) (k b) = MvPowerSeries.C (u : ℤ_[p]) * (∑ q, Fq q) a b := by
    intro a b
    have := hu (yN a) (yN b) (Y a) (Y b) (fun i => X (a, eQ.symm i)) (k a) (k b) (c' b)
      (fun i => c (a, eQ.symm i)) rfl rfl (hN' _ (hyN a).1) (hN' _ (hyN b).1)
      (fun i => hN' _ (hNn _ (htW _) _ (hyN a).1)) (fun i => rfl) (hyN a).2 (hyN b).2 (hc' b) (fun i => hc _)
    rw [this, Matrix.sum_apply, MvPowerSeries.smul_eq_C_mul]
    congr 1
    exact Equiv.sum_comp eQ.symm (fun q => Fq q a b)
  have hGm : (Matrix.of fun i j => L.b (k i) (k j)) =
      (MvPowerSeries.C (u : ℤ_[p]) : padicIntMvPowerSeries p L.h) • ∑ q, Fq q := by
    refine Matrix.ext fun a b => ?_
    rw [Matrix.of_apply, hG, Matrix.smul_apply, smul_eq_mul]
  have hCu : MvPowerSeries.C ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ n * MvPowerSeries.C (u : ℤ_[p]) ^ n =
      (1 : padicIntMvPowerSeries p L.h) := by
    rw [← mul_pow, ← map_mul, Units.inv_mul, map_one, one_pow]
  have hdF : (∑ q, Fq q).det =
      (p : padicIntMvPowerSeries p L.h) ^ v0 * (MvPowerSeries.C ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ n * u0) := by
    have h1 := hdet
    rw [hGm, Matrix.det_smul, Fintype.card_fin] at h1
    linear_combination (MvPowerSeries.C ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) ^ n * h1 - (∑ q, Fq q).det * hCu
  have hy : ¬ (p : padicIntMvPowerSeries p L.h) ∣ MvPowerSeries.C ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ n * u0 := by
    rintro ⟨r, hr⟩
    apply hu0
    refine ⟨MvPowerSeries.C (u : ℤ_[p]) ^ n * r, ?_⟩
    linear_combination (MvPowerSeries.C (u : ℤ_[p]) ^ n) * hr - u0 * hCu
  have hdeg : ∀ q a b, Fq q a b ∈ up_Deg p L.h q := by
    intro q a b
    have h1 := up_deg_th p (-L.ab (t q))
    rw [up_bar_neg, neg_neg, hbar] at h1
    have h2 : π (L'.b (c (a, q)) (c' b)) ∈ up_Deg p L.h 0 := by
      rw [hπdef, up_push_apply]
      exact up_deg_push p Bm _
    have := up_deg_mul p h1 h2
    rwa [add_zero] at this
  obtain ⟨w, hw, hH⟩ := up_det p Fq hdeg v0 _ hy hdF
  let M' : Matrix (Fin n × up_Q p L.h) (Fin n × up_Q p L.h) (padicIntMvPowerSeries p L'.h) :=
    Matrix.of fun x z => L'.b (c x) (c z)
  have hM : π.mapMatrix M' = Matrix.diagonal (fun x : Fin n × up_Q p L.h => th p (L.ab (t x.2))) *
      (Matrix.of fun x z : Fin n × up_Q p L.h => Fq (x.2 - z.2) x.1 z.1) *
      Matrix.diagonal (fun x : Fin n × up_Q p L.h => th p (-L.ab (t x.2))) := by
    refine Matrix.ext fun x z => ?_
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, RingHom.mapMatrix_apply, Matrix.map_apply]
    simp only [M', Fq, Matrix.of_apply]
    have hw3 : ((t (x.2 - z.2) : F))⁻¹ * (t z.2 : F)⁻¹ * t x.2 ∈ W' := by
      rw [← mul_inv_rev, up_mem p L.hom hW' (W.mul_mem (htW _) (htW _)) (htW _),
        up_ab_mul p L.hom (htW _) (htW _), up_bar_add, hbar, hbar, hbar]
      abel
    rw [up_form p L L' A π hπθ hπ hsub hNW hNn hN' ⟨t x.2, htW _⟩ ⟨t z.2, htW _⟩ ⟨t (x.2 - z.2), htW _⟩
      (yN x.1) (yN z.1) (hyN _).1 (hyN _).1 hw3 (X x) (X z) (X (x.1, x.2 - z.2)) (Y z.1) rfl rfl rfl rfl
      _ _ _ _ (hc x) (hc z) (hc _) (hc' _)]
    ring
  have hdetM : π M'.det = (p : padicIntMvPowerSeries p L.h) ^ (v0 * m) * w := by
    rw [RingHom.map_det, hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, hH]
    have h1 : (∏ x : Fin n × up_Q p L.h, th p (L.ab (t x.2))) *
        (∏ x : Fin n × up_Q p L.h, th p (-L.ab (t x.2))) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun x _ => up_th_neg p _
    linear_combination ((p : padicIntMvPowerSeries p L.h) ^ (v0 * m) * w) * h1
  have hne : M'.det ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hdetM
    exact up_ne p hw hdetM.symm
  obtain ⟨e, u'', hM'e, hu''⟩ := up_val p _ hne
  have hle : e ≤ v0 * m := by
    have := hdetM
    rw [hM'e, map_mul, map_pow, map_natCast] at this
    exact up_cmp p hw this
  have hidx : W'.relIndex W = m := up_idx p L.hom L.onto hW'
  rw [hidx]
  let E : Fin n × up_Q p L.h ≃ Fin (n * m) := (Equiv.prodCongr (Equiv.refl _) eQ).trans finProdFinEquiv
  refine ⟨fun i => c (E.symm i), e, u'', fun i => ⟨X (E.symm i), ?_, hc _⟩, ?_, hu'', ?_⟩
  · exact hNn _ (htW _) _ (hyN _).1
  · exact le_trans hle (Nat.mul_le_mul_right _ hv0)
  · rw [← hM'e]
    have : (Matrix.of fun i j : Fin (n * m) => L'.b (c (E.symm i)) (c (E.symm j))) =
        M'.submatrix E.symm E.symm := rfl
    rw [this, Matrix.det_submatrix_equiv_self]

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
