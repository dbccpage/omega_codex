import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.NormRelations.DeepPrimes
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.ThetaNorm
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Fam.NormRelations
open IsLocalRing Filter Ultra Topology
open Z (Form)
variable {p : ℕ} [hp : Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {L : LimitField p} [B.Over L.toSubgroup] {S T S₀ : Set (Place p)}
  {A G H : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A] [IsAdicComplete (maximalIdeal A) A]
  [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H]
  {ν χ : Ch L} {w : Place p} {τ φ : L.toSubgroup} {P : Polynomial A} {π π' : ℕ → Form} {C : Coef p} {x : A →+* Ultra ℂ_[p]} {δ : A}

theorem near_H {π π' : Form} {χ κ k} (hG : π.G ≤ B.E) (a : HasWt B π.G χ k) (t : π.IsTwist B.ι κ π') {v : QPlace} (hv : v.char ≠ p)
    (near : ∀ g ∈ π.G, ‖χ g * (κ g)⁻¹ - 1‖ < ‖(p : PadicHodge.Qp p)‖) {φ} (hφ : Z.IsFrob π.G v φ) :
    (twist B π χ).H B.ι v = (π'.H B.ι v).comp (.C (χ φ * (κ φ)⁻¹) * .X) := by
  obtain ⟨α, eG, av⟩ := t.alg
  choose l hl using fun g => Finset.card_eq_one.1 ((ArtinSoluble.Z.PartialLFunctionIdentity.card_wt α g).trans av.rank)
  have b : HasWt B π.G κ l := ⟨α, eG, av, hl⟩
  have c := a.mul hG (b.zpow hG (-1))
  rw [zpow_neg_one] at c
  have t' := ArtinSoluble.Z.PartialLFunctionIdentity.cancel t (ψ := χ * κ⁻¹) (Z.PartialLFunctionIdentity.congr (isTwist_twist hG a) fun g h => by
    have : κ g ≠ 0 := left_ne_zero_of_mul_eq_one (by rw [← b.isChar.mul g h _ (inv_mem h), mul_inv_cancel, b.isChar.one])
    simp only [Pi.mul_apply, Pi.inv_apply]; field_simp) (c.imp fun _ h => ⟨h.1, h.2.1⟩)
  rw [← t.field] at c hG hφ near
  refine isTwist_H t' c hG hv (fun i m I => ?_) hφ
  obtain ⟨-, μ, ch, wt, e⟩ := (Z.PadicHeckeCharacter.isAlg_iff (B := B.toZ)).1 c
  have e : algebraMap _ ℂ_[p] (μ i) = (χ * κ⁻¹) i := e i m
  rw [← e, ArtinSoluble.P.eq_one_of_padicLog_eq_zero (x := μ i) (by rw [← norm_algebraMap' ℂ_[p] (μ i - 1), map_sub, map_one, e]; exact near i m)
    (wt.padicLog_inertia_eq_zero (K := π'.K) ch hv m I), map_one]

theorem eulerLim_of_dvd {X : Z.Family B.toZ L A} (hP : X.EulerDvd w τ φ δ P) (hx : x ∈ X.pts) (hπ : IsLim B W L (X.π x) S₀ C)
    (hw : w ∉ pPlaces p) (hφ : w.IsFrob L φ) (hχ : IsFix χ) (eτ : x δ * algebraMap ℂ_[p] _ (χ τ) = 1) (eφ : (χ φ).1 = 1)
    (hν : IsFix ν) (u : Z.UnrOut (pPlaces p) ν) {a} (ha : x a = algebraMap ℂ_[p] _ (ν φ)) :
    ∃ Q, EulerLim B (X.π x) (χ * ν) w ((P.comp (.C a * .X)).map x * Q) := by
  obtain ⟨S, hS, un⟩ := hχ.unr
  obtain ⟨χ', l⟩ := exists_isLift B hχ.fin
  obtain ⟨ν', n⟩ := exists_isLift B hν.fin
  obtain ⟨N, N0, pw⟩ := pow_eq hχ.fin
  have : DiscreteTopology (Polynomial.nthRootsFinset N (1 : ℂ_[p])) := Finite.instDiscreteTopology
  have lc := (IsLocallyConstant.iff_continuous _).2
    ((Units.continuous_val.comp χ.continuous).subtype_mk (p := (· ∈ Polynomial.nthRootsFinset N 1)) fun g => (Polynomial.mem_nthRootsFinset N0 _).2 (pw g))
  obtain ⟨_, κ, π', v, Q, -, sq, t, hv, -, lim⟩ := hP x hx S ((algebraMap ℂ_[p] (Ultra ℂ_[p])).toMonoidHom.comp ((Units.coeHom _).comp χ.toMonoidHom)) hS
    (lc.comp fun z => algebraMap _ (Ultra ℂ_[p]) z.1) (fun w h g i => by simp [un w h g i]) eτ
  replace lim : ∀ i, HasLim (fun m => ((π' m).H B.ι (v m)).coeff i) ((P.map x * Q).coeff i) := by simpa [eφ] using lim
  have one : ∀ s, ofSeq p s ∈ L.toSubgroup → Tendsto (fun m => χ' m (s m) * (κ m (s m))⁻¹) NatHyperfilter (𝓝 1) := fun s h => by
    have : HasLim _ (algebraMap _ _ (χ ⟨_, h⟩).1 - _) := (sq s h).sub (.const (χ ⟨_, h⟩).1)
    rw [sub_self, hasLim_zero_iff, tendsto_sub_nhds_zero_iff] at this
    simpa using (l.lim s h).mul (this.inv₀ (Units.ne_zero _))
  refine ⟨Q.comp (.C (x a) * .X), χ' * ν', v, by simpa only [add_zero] using l.mul n, hv, ?_⟩
  rw [Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, ← Polynomial.mul_comp, ha]
  refine lim_twist hπ (π₁ := fun m => twist B (X.π x m) (χ' m)) n ?_ (isLevel_pPlaces _) hw u hφ hv fun i => ?_
  · filter_upwards [hπ.basic, n.alg _ hπ.field, l.alg _ hπ.field] with m b n l
    exact ⟨(isTwist_twist b.le_E l).field, twist_twist b.le_E l n⟩
  obtain ⟨f, hf, fr⟩ := hπ.field.exists_frob v
  have lv := isLevel_pPlaces L.toSubgroup
  obtain ⟨U, s⟩ := hπ.field.exists_setSeq lv.1
  obtain ⟨g, hg, e⟩ := hv
  have := (lim i).mul ((hasLim_of (one f fr.1)).pow i)
  rw [map_one, one_pow, mul_one] at this
  refine this.congr ?_
  have near : ∀ᶠ m in NatHyperfilter, ∀ g ∈ (X.π x m).G, ‖χ' m g * (κ m g)⁻¹ - 1‖ < ‖(p : PadicHodge.Qp p)‖ := Z.los_eventually_forall fun s h =>
    (tendsto_iff_norm_sub_tendsto_zero.1 (one s ((hπ.field s).2 h))).eventually_lt_const (norm_pos_iff.2 (NeZero.ne _))
  filter_upwards [t, hf, near, hπ.basic, l.alg _ hπ.field, isLev_seq lv hπ.field s,
    (s.not_mem v).1 (by rwa [← e, lv.stable.smul_mem_iff hg])] with m t hf near b a lv nm
  rw [near_H b.le_E a t.2.1 (mt (lv.2 _) nm) near hf, Polynomial.comp_C_mul_X_coeff]

end ArtinSoluble.L.Fam.NormRelations
