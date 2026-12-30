import Gln.ArtinConjecture.SolubleLayers.LinearMethod.KuriharaNumbers.Main
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Plucker.Vector
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.GaloisNumbers
noncomputable section
namespace ArtinSoluble.L.KuriharaNumbers
open Expansion IsLocalRing Lines Matrix Rep
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {A A₀ R R₀ P ι ν σ : Type} [CommRing A] [CA.IsCNL A] [CommRing A₀] [CA.IsCNL A₀]
  [CommRing R] [CommRing R₀] [CommRing P] [Algebra A R] [Algebra A₀ R₀] [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι]
  {S T : Set (Place p)} {Q : ι → Marked p} {W : MatRep K.toSubgroup ν R} {ℓ : ι → ν → R}

namespace Gal
theorem chain_map (F : R₀ →+* P) (f : P →+* R) (c : Chain K R₀ ν) : (c.map F).map f = c.map (f.comp F) := Finsupp.ext fun _ => rfl

open MvPowerSeries in
theorem deform {φ : Matrix ν ν R} {ℓ : ν → R} (h : IsLineMat 1 φ ℓ 0 0) (x y : σ) :
    IsLineMat ((1 + X x : MvPowerSeries σ R) • 1) ((1 + X y : MvPowerSeries σ R) • φ.map (MvPowerSeries.C (σ := σ)))
      (MvPowerSeries.C ∘ ℓ) (X x) (-X y) := by
  obtain ⟨e, he, hu⟩ := h.exists_unit
  refine ⟨by rw [vecMul_smul, vecMul_one], by rw [vecMul_smul, (h.map (MvPowerSeries.C (σ := σ))).vecMul_φ]; simp, MvPowerSeries.C ∘ e,
    by rw [← RingHom.map_dotProduct, he, map_one], ?_⟩
  rw [isUnit_iff_isUnit_det, isUnit_iff_constantCoeff, RingHom.map_det, ← isUnit_iff_isUnit_det]
  convert hu using 1
  ext a b; simp [vecMulVec_apply, Matrix.one_apply]

theorem exists_top [Algebra A₀ R] {Z} (hT : IsLevel K T) (hZ : IsStable K Z) (hZT : Z ⊆ T) (hW : W.IsRep A₀ T) (M : GModel A₀ W T Z ι)
    (j : A₀ →+* A) [IsLocalHom j] (h : ∀ a, algebraMap A₀ R a = algebraMap A R (j a)) : ∃ M' : GModel A W T Z ι, ∀ c, M'.det c = M.det c := by
  have := M.exists_map hT hZ hZT hW j (.id R) h
  rwa [show Chain.map (K := K) (ν := ν) (.id R) = id from funext fun _ => Finsupp.ext fun _ => rfl] at this

theorem expand [IsLocalRing R] [IsLocalRing P] (hS : Tame K S) (hQ : IsNew K S Q) (hW : W.IsRep A S)
    (hℓ : ∀ i, IsLineMat 1 (W (inK K (Q i).φ)) (ℓ i) 0 0) {n} {Z : Fin n → Marked p} (hZ : IsNew K (S ∪ primes K Q) Z)
    (hT : T = S ∪ primes K Z ∪ primes K Q) {W₀ : MatRep K.toSubgroup ν R₀} (h₀ : W₀.IsRep A₀ T)
    (F : R₀ →+* P) (f : P →+* R) (j : A₀ →+* A) [IsLocalHom j] (hj : ∀ a, f (F (algebraMap A₀ R₀ a)) = algebraMap A R (j a))
    (e : (W₀.map F).map f = W) {l : ι → ν → P} {X Y : ι → P} (el : (fun i => f ∘ l i) = ℓ)
    (hl : ∀ i, IsLineMat (W₀.map F (inK K (Q i).τ)) (W₀.map F (inK K (Q i).φ)) (l i) (X i) (Y i)) (hf : ∀ i, f (X i) = 0 ∧ f (Y i) = 0)
    (M : GModel A₀ W₀ T (T \ pPlaces p) (Fin (half K ν))) (N : LModel A W S Q) : ∃ u : Rˣ, ∀ c, (∀ k, c k ∈ cycles W₀) →
      HasExpansion f (F (M.det c)) X Y (((u : R) * ∏ i, (1 - W (inK K (Z i).φ)).det) • N.num Q ℓ fun k => Chain.map (f.comp F) (c k)) := by
  subst hT el
  obtain ⟨_, hF⟩ : ∃ _ : Algebra A₀ P, ∀ a, F (algebraMap A₀ R₀ a) = algebraMap A₀ P a := ⟨(F.comp (algebraMap A₀ R₀)).toAlgebra, fun _ => rfl⟩
  obtain ⟨_, f, rfl⟩ : ∃ (_ : Algebra A₀ R) (g : P →ₐ[A₀] R), g.toRingHom = f :=
    let i := (f.comp (algebraMap A₀ P)).toAlgebra; ⟨i, ⟨f, fun _ => rfl⟩, rfl⟩
  subst e
  have l1 := Bundle.level hS.level Z
  have l2 := Bundle.level l1 Q
  have st {T} (h : IsLevel K.toSubgroup T) := (h.toIsPrimeSet.diff (isLevel_pPlaces (p := p) K.toSubgroup).stable).stable
  have h₁ : (W₀.map F).IsRep A₀ _ := h₀.map (⟨F, hF⟩ : R₀ →ₐ[A₀] P)
  obtain ⟨M₁, e₁⟩ := M.exists_map l2 (st l2) Set.diff_subset h₀ (.id A₀) F hF
  obtain ⟨M₂, e₂⟩ := M₁.hasExpansion ⟨hS.odd, hS.complex, l1, hS.tame.mono (Set.diff_subset_diff_left Set.subset_union_left)⟩
    ⟨hQ.deep, fun i a => a.elim (hQ.not_mem i) fun a =>
      Bundle.not_mem_of_primes hZ (Bundle.level hS.level Q).stable a (.inr (Bundle.mem_primes _ Q i)), hQ.inj⟩ h₁ hl f hf
  obtain ⟨M₃, e₃⟩ := exists_top l2 (st l1) (Set.diff_subset.trans Set.subset_union_left) (h₁.map f) M₂ j fun a => by
    rw [← hj, hF]; exact (f.commutes a).symm
  obtain ⟨u, hu⟩ := GModel.num_level (Q := Q) (ℓ := fun i => f.toRingHom ∘ l i) hS hQ hW hℓ hZ N M₃
  refine ⟨u, fun c hc => ?_⟩
  rw [← hu (fun k => Chain.map (f.toRingHom.comp F) (c k)) fun k => chain_map F f.toRingHom (c k) ▸ map_mem_cycles (map_mem_cycles (hc k) F) f.toRingHom, ← e₁]
  have := e₂ (Chain.map F ∘ c) fun k => map_mem_cycles (hc k) F
  rw [show M₃.num = M₂.num by funext Q ℓ c J; unfold GModel.num; exact e₃ _]
  rw [show Chain.map f.toRingHom ∘ Chain.map F ∘ c = fun k => Chain.map (f.toRingHom.comp F) (c k) from funext fun k => chain_map F _ (c k)] at this
  exact this
end Gal

variable {B : Base p} [B.Over K.toSubgroup] {Λ Λ' : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ]
  [IsAdicComplete (maximalIdeal Λ) Λ] [CommRing Λ'] [CA.IsCNL Λ'] [PComplete p Λ'] {θ : Sys B K Λ}

variable (Q) in
structure IsChart {T : KuriharaLevel K} (f : Rg B Λ T →+* R) (F : Rg B Λ T →+* MvPowerSeries (ι ⊕ ι) R) : Prop where
  const : ∀ r, (F r).constantCoeff = f r
  alg : ∀ a, letI r := algebraMap _ (Rg B Λ T) (algebraMap Λ (Iwasawa Λ (Cl K.toSubgroup T.S)) a); F r = .C (f r)
  line : ∀ i, letI τ := algebraMap _ (Rg B Λ T) (Iwasawa.of Λ (cl K T.S (Q i).τ))
    letI φ := algebraMap _ (Rg B Λ T) (Iwasawa.of Λ (cl K T.S (Q i).φ))
    F τ = .C (f τ) * (1 + .X (.inl i)) ∧ F φ = .C (f φ) * (1 + .X (.inr i))

theorem IsTame.exists_chart {T : KuriharaLevel K} (t : IsTame T Q) (f : Rg B Λ T →+* R) : ∃ F, IsChart Q f F := by
  obtain ⟨F, F1, F2, F3⟩ := Lead.exists_deformation (g := fun j : ι ⊕ ι => cl K T.S (j.elim (Q · |>.τ) (Q · |>.φ)))
    (fun k => (t.coord k).imp fun _ e => ⟨e.1, e.2.1⟩) f MvPowerSeries.X MvPowerSeries.constantCoeff_X
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Edge.coe_univ] at F3
  simp only [IsScalarTower.algebraMap_apply Λ (Iwasawa Λ (Cl K.toSubgroup T.S)) (Rg B Λ T)] at F2
  exact ⟨F, F1, F2, fun i => ⟨F3.1 i, F3.2 i⟩⟩

theorem Sys.Through.of_chart [IsLocalRing R] {x : BoundaryTwist B K Λ R} (h : θ.Through x Q) {T : KuriharaLevel K} (le : x.T ≤ T) (mem : ∀ i, (Q i).w ∈ T.S) {F}
    (hF : IsChart Q (x.f.comp (KuriharaNumbers.lower le)) F) {d}
    (e : HasExpansion MvPowerSeries.constantCoeff (F (θ.meas T)) (fun i => .X (.inl i)) (fun i => -.X (.inr i)) d) :
    d = (θ.eul x (T.S \ (x.T.S ∪ primes K Q)) * ∏ i, θ.cof x (Q i)) • θ.kurihara₂ x Q := by
  refine form_injective fun a b => ?_
  obtain ⟨s, s1, s2, s3, -⟩ := System.exists_ray a (-b)
  obtain ⟨F1, F2, F3⟩ := hF
  have k : x.IsArc ⟨T, s.comp F⟩ Q a b := ⟨le, mem, by simp [s1, F1], by simp [BoundaryTwist.iwasawaTwist, s1, F1], by simp [BoundaryTwist.iwasawaTwist, s2, F2],
    by simp [BoundaryTwist.iwasawaTwist, s2, s3, F3], by simp [BoundaryTwist.iwasawaTwist, s2, s3, F3]⟩
  refine ((e.lead (x := a) (y := b) s s1 (fun i => ⟨.C (a i), by simp [s3], by simp⟩) fun i => ⟨.C (b i), by simp [s3], by simp⟩).unique
    (h.val_arc k)).trans ?_
  simp only [form, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem Sys.Through.kuriharaNumber_eq_unit_mul_num [IsLocalRing R] {x : BoundaryTwist B K Λ R} (h : θ.Through x Q) (tame : (x.T.S \ pPlaces p).Nonempty)
    (a : Λ →+* Λ') [IsLocalHom a] (y : Rg B Λ' x.T →+* R) (hy : ∀ r, y (Edge.spec _ a r) = x.f r)
    (j : Iwasawa Λ' (Cl K.toSubgroup x.T.S) →+* A) [IsLocalHom j] (hj : ∀ r, y (algebraMap _ _ r) = algebraMap A R (j r))
    {V : MatRep K.toSubgroup ν Λ'} (hV : V.IsRep Λ' x.T.S) (hW : (System.univRep V x.T.S).map ((algebraMap A R).comp j) = W)
    (hH : ∀ w ∉ x.T.S, ∀ φ : K.toSubgroup, w.IsFrob K φ → (θ.H w).map a = (V φ).charpolyRev)
    (hℓ : ∀ i, IsLineMat 1 (W (inK K (Q i).φ)) (ℓ i) 0 0) {c : Fin (half K ν) → Chain K R ν}
    (tr : ∀ (T : KuriharaLevel K) (le : x.T ≤ T), ∃ (M : GModel (Iwasawa Λ' (Cl K.toSubgroup T.S)) ((System.univRep V T.S).base (Rg B Λ' T))
        T.S (T.S \ pPlaces p) (Fin (half K ν))) (c' : _), Associated (Edge.spec _ a (θ.meas T)) (M.det c') ∧
      ∀ k, c' k ∈ cycles ((System.univRep V T.S).base (Rg B Λ' T)) ∧ Chain.map (y.comp (KuriharaNumbers.lower le)) (c' k) = c k)
    (N : LModel A W x.T.S Q) : ∃ u : Rˣ, ∀ J, θ.kurihara₂ x Q J = u * N.num Q ℓ c J := by
  obtain ⟨T, k, t, un, deep⟩ := BoundaryExpansions.exists_tame h (BoundaryExpansions.le_add (Q := Q)) BoundaryExpansions.mem_add x.T
  have le := BoundaryExpansions.le_add.trans k
  have hQ : IsNew K x.T.S Q := ⟨h.base.deep, h.base.notMem, h.base.inj⟩
  have rep : W.IsRep A x.T.S := hW ▸ ((System.isRep_univRep hV x.T.level).localHom j).base R
  obtain ⟨n, v, hv⟩ := (BoundaryExpansions.ps T (BoundaryExpansions.add x.T Q)).exists_reps
  choose Z eZ oZ using fun i => (deep _ (hv.mem i)).1.1.exists_marked K
  obtain rfl := funext eZ
  have hZ : IsNew K (x.T.S ∪ primes K Q) Z := ⟨fun i => ⟨oZ i, (deep _ (hv.mem i)).1⟩, fun i => (hv.mem i).2, hv.inj⟩
  have sub (i) : (Z i).w.prime K ⊆ T.S \ (BoundaryExpansions.add x.T Q).S := by rintro _ ⟨g, hg, rfl⟩; exact (BoundaryExpansions.ps _ _).stable g hg _ (hv.mem i)
  have eT : T.S = x.T.S ∪ primes K Z ∪ primes K Q := by
    rw [Set.union_right_comm, show primes K Z = _ from (Set.iUnion_subset sub).antisymm fun w hw => Set.mem_iUnion.2 (hv.surj w hw)]
    exact (Set.union_diff_cancel k).symm
  have u1 : IsUnit (∏ i, (1 - W (inK K (Z i).φ)).det) := IsUnit.prod_univ_iff.2 fun i => by
    have := un _ (sub i)
    have n : (Z i).w ∉ x.T.S := fun a => (hv.mem i).2 (.inl a)
    have f := (oZ i).isFrob
    have e (r) : x.iwasawaTwist r = algebraMap A R (j (Iwasawa.mapCoeff _ a r)) := by rw [← hj, ← (Edge.extends_spec _ a).eq, hy]; rfl
    rw [Sys.eul, h.norm.base.eul_prime n f, System.apply_euler] at this
    rw [← hW, inK_of_mem f.1, ← System.euler_eq_det (θ := ⟨0, fun w => (θ.H w).map a⟩) (hH _ n ⟨_, f.1⟩ f), System.apply_euler,
      Polynomial.map_map]
    exact (congrArg IsUnit (congrArg₂ _ (by simp [e]) (congrArg (Polynomial.map · (θ.H (Z i).w)) (RingHom.ext fun r => by simp [e])))).mp this
  obtain ⟨M, c', ass, hc⟩ := tr T le
  obtain ⟨F, F1, F2, F3⟩ := t.exists_chart (y.comp (KuriharaNumbers.lower le))
  have ap (g u v) : ((System.univRep V T.S).base (Rg B Λ' T)).map F g u v = _ :=
    System.univRep_map_apply (T := T.S) V (F.comp (algebraMap _ _)) g u v
  have ap' (g u v) := hW ▸ System.univRep_map_apply V ((algebraMap A R).comp j) g u v
  have key {g} (hg : g ∈ K.toSubgroup) {b} (e : F (algebraMap _ _ (Iwasawa.of Λ' (cl K T.S g))) =
      .C (y.comp (KuriharaNumbers.lower le) (algebraMap _ _ (Iwasawa.of Λ' (cl K T.S g)))) * b) :
      ((System.univRep V T.S).base (Rg B Λ' T)).map F (inK K g) = b • (W (inK K g)).map MvPowerSeries.C := by
    refine Matrix.ext fun u v => ?_
    rw [Matrix.smul_apply, Matrix.map_apply, ap, ap', inK_of_mem hg]
    simp only [RingHom.comp_apply, e, F2, BoundaryExpansions.lower_alg, System.lower_of, AlgHom.commutes, hj, map_mul, smul_eq_mul]
    ring
  have : IsLocalHom (j.comp (System.lower K.toSubgroup Λ' (BoundaryExpansions.sub le)).toRingHom) :=
    ⟨fun r h => (Iwasawa.isLocalHom_push (A := Λ') (Cl.map (le_refl K.toSubgroup) (BoundaryExpansions.sub le))).1 r (IsLocalHom.map_nonunit (f := j) _ h)⟩
  have : CA.IsCNL (Iwasawa Λ' (Cl K.toSubgroup T.S)) := {}
  obtain ⟨u, ex⟩ := Gal.expand (l := fun i => MvPowerSeries.C ∘ ℓ i) (X := fun i => MvPowerSeries.X (.inl i)) (Y := fun i => -MvPowerSeries.X (.inr i))
    ⟨h.base.odd, h.base.complex, x.T.level, tame⟩ hQ rep hℓ hZ eT
    ((System.isRep_univRep (hV.mono le) T.level).base (Rg B Λ' T)) F MvPowerSeries.constantCoeff
    (j.comp (System.lower K.toSubgroup Λ' (BoundaryExpansions.sub le)).toRingHom) (fun r => by rw [F1, RingHom.comp_apply, BoundaryExpansions.lower_alg, hj]; rfl)
    (MonoidHom.ext fun g => Matrix.ext fun u v => by
      rw [MatRep.map_apply, Matrix.map_apply, ap, ap']
      simp only [RingHom.comp_apply, F1, BoundaryExpansions.lower_alg, System.lower_of, AlgHom.commutes, hj, map_mul])
    (by ext; simp) (fun i => by
      rw [key (hQ.deep i).isTau.1.2 (F3 i).1, key (hQ.deep i).isFrob.1 (F3 i).2, rep.unr _ (Bundle.τ_mem (hQ.deep i) (hQ.not_mem i)),
        Matrix.map_one _ (map_zero _) (map_one _)]
      exact Gal.deform (hℓ i) _ _) (by simp) M N
  obtain ⟨w, hw⟩ := ass.symm
  replace ex := (ex c' fun k => (hc k).1).mul_left (F w)
  rw [← map_mul, mul_comm, hw, show MvPowerSeries.constantCoeff.comp F = _ from RingHom.ext F1, funext fun k => (hc k).2] at ex
  have sp (r) : x.f.comp (KuriharaNumbers.lower le) r = y.comp (KuriharaNumbers.lower le) (Edge.spec _ a r) := (hy _).symm.trans (congrArg y (Edge.spec_map ..))
  have E := h.of_chart le (fun i => k (BoundaryExpansions.mem_add i)) (F := F.comp (Edge.spec _ a)) (by
    constructor <;> simp only [sp, RingHom.comp_apply F, (Edge.extends_spec _ a).eq, Iwasawa.mapCoeff_of, Iwasawa.mapCoeff_algebraMap]
    exacts [fun _ => F1 _, fun _ => F2 _, F3]) ex
  obtain ⟨u2, e2⟩ := (un _ le_rfl).mul (BoundaryExpansions.cof_unit h .univ)
  obtain ⟨u3, e3⟩ := ((w.isUnit.map F).map MvPowerSeries.constantCoeff).mul (u.isUnit.mul u1)
  refine ⟨u2⁻¹ * u3, fun J => ?_⟩
  rw [Units.val_mul, mul_assoc, Units.eq_inv_mul_iff_mul_eq, e2, e3]
  exact (congrFun E J).symm.trans (mul_assoc ..).symm

end ArtinSoluble.L.KuriharaNumbers
