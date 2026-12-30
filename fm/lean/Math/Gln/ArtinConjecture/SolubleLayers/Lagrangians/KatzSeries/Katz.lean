import Gln.ArtinConjecture.SolubleLayers.Lagrangians.KatzSeries.TorusData
import Gln.ArtinConjecture.SolubleLayers.Lagrangians.KatzSeries.Measures
import Gln.ArtinConjecture.SolubleLayers.Lagrangians.KuriharaNumbers.LeadingTerms
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.Congruences
noncomputable section
namespace ArtinSoluble.T.KatzSeriesTwists
open ArtinSoluble.D Z Iwasawa Expansion
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [PComplete p A]

section
variable {G G₀ H : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup G₀] [TopologicalSpace G₀] [IsFiniteZpModule p G₀]
  [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H]
include p

variable (A) in
theorem exists_two (u : G →ₜ* G₀) (v : G →ₜ* H) : ∃ Φ : Iwasawa A G →+* Iwasawa (Iwasawa A G₀) H,
    (∀ a, Φ (algebraMap A _ a) = algebraMap (Iwasawa A G₀) _ (algebraMap A _ a)) ∧
    (∀ g, Φ (of A g) = algebraMap (Iwasawa A G₀) _ (of A (u g)) * of _ (v g)) ∧ ∀ r, aug _ _ (Φ r) = push A u r := by
  let Φ := (prodEquiv A G₀ H).toAlgHom.comp (push A (u.prod v))
  have a : ∀ a, Φ (algebraMap A _ a) = algebraMap (Iwasawa A G₀) _ (algebraMap A _ a) := Φ.commutes
  have b : ∀ g, Φ (of A g) = algebraMap (Iwasawa A G₀) _ (of A (u g)) * of _ (v g) := fun g =>
    (congrArg (prodEquiv A G₀ H) (push_of _ _)).trans (prodEquiv_of _)
  clear_value Φ
  refine ⟨Φ.toRingHom, a, b, fun r => Iwasawa.ext fun U => ?_⟩
  let V := U.comap u.toMonoidHom u.continuous
  let f := (proj U).toRingHom.comp ((aug _ _).toRingHom.comp Φ.toRingHom)
  let g := (proj U).toRingHom.comp (push A u).toRingHom
  have e : ∀ x, f (of A x) = g (of A x) := by simp [f, g, b]
  have e' : ∀ x, f (algebraMap A _ x) = g (algebraMap A _ x) := by simp [f, g, a, -AlgHom.commutes, AlgHom.commutes (aug (Iwasawa A G₀) H), AlgHom.commutes (push A u)]
  have le : RingHom.ker (proj (A := A) V) ≤ RingHom.ker f ⊓ RingHom.ker g := by
    rw [ker_proj]; refine Ideal.span_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    have : g (of A x) = 1 := by simp [g, show (u x : G₀ ⧸ U.toSubgroup) = 1 from (QuotientGroup.eq_one_iff _).2 hx, MonoidAlgebra.one_def]
    simp [e, this]
  classical
  have := Fintype.ofFinite (G ⧸ V.toSubgroup)
  have := Ideal.mem_inf.1 (le ((RingHom.sub_mem_ker_iff _).2 (show proj V r = proj V (∑ c, (proj V r).coeff c • of A c.out) by
    ext; simp [Finsupp.single_apply])))
  simp only [RingHom.sub_mem_ker_iff, map_sum, Algebra.smul_def, RingHom.map_mul, e, e'] at this
  exact this.1.trans this.2.symm

variable (A) in
def ser (l : H →ₜ* Multiplicative (Unit → ℤ_[p])) : Iwasawa A H →ₐ[A] PowerSeries A :=
  (coords A (ContinuousMulEquiv.refl _)).toAlgHom.comp (push A l)

variable {l : H →ₜ* Multiplicative (Unit → ℤ_[p])}

theorem ser_const (r) : PowerSeries.constantCoeff (ser A l r) = aug A H r := (constantCoeff_coords _ _).trans (aug_push _ _)

theorem ser_of {g} (h : (l g).toAdd () = 1) : ser A l (of A g) = 1 + PowerSeries.X := by
  rw [ser, AlgHom.comp_apply, push_of, show l g = .ofAdd (Pi.single () 1) from funext fun _ => h]
  have e := coords_of_basis (A := A) (ContinuousMulEquiv.refl (Multiplicative (Unit → ℤ_[p]))) ()
  generalize coords A (ContinuousMulEquiv.refl (Multiplicative (Unit → ℤ_[p]))) = c at e ⊢
  exact e

theorem ser_lead {O ι : Type} [CommRing O] [PComplete p O] (f : A →+* O) {J : Finset ι} {τ : ι → H} (h : ∀ i ∈ J, (l (τ i)).toAdd () = 1)
    {r r'} (e : mapCoeff H f r = r' * ∏ i ∈ J, (of O (τ i) - 1)) : aug O H r' = f ((ser A l r).coeff J.card) := by
  have : PowerSeries.map f (ser A l r) = ser O l (mapCoeff H f r) := by
    simp only [ser, AlgHom.comp_apply, push_mapCoeff]; exact (coords_mapCoeff _ _ _).symm
  rw [← PowerSeries.coeff_map, this, e, map_mul, map_prod, Finset.prod_eq_pow_card (b := PowerSeries.X) fun i hi => by simp [ser_of (h i hi)]]
  simp [PowerSeries.coeff_mul_X_pow', ser_const]

variable (l) in
theorem exists_arc {R A' : Type} [CommRing R] [CommRing A'] (Φ : A' →+* Iwasawa A H) (f : A →+* R) : ∃ F : A' →+* PowerSeries R,
    (∀ r n, (F r).coeff n = f ((ser A l (Φ r)).coeff n)) ∧ (∀ r, PowerSeries.constantCoeff (F r) = f (aug A H (Φ r))) ∧
    (∀ r a, Φ r = algebraMap A _ a → F r = PowerSeries.C (f a)) ∧ ∀ r a g, Φ r = algebraMap A _ a * of A g →
      (g = 1 → (F r).coeff 1 = -(f a * 0)) ∧ ((l g).toAdd () = 1 → (F r).coeff 1 = f a * 1) :=
  ⟨(PowerSeries.map f).comp ((ser A l).toRingHom.comp Φ), fun _ _ => rfl, fun _ => congrArg f (ser_const _), fun r a e => by simp [e],
    fun r a g e => ⟨fun h => by simp [e, h], fun h => by simp [e, ser_of h]⟩⟩

theorem isMeas_twist {A' : Type} [CommRing A'] {B : Base p} {L : LimitField p} {π S star η} {γ : L.toSubgroup →ₜ* G} {x : A →+* Ultra ℂ_[p]} {Θ}
    (h : Z.Seq B L π S) (hη : IsLimFn S η) (bd : ∀ g, ‖η g‖ ≤ 1) (hγ : UnrOut S γ) (k : B.IsMeas star π S x η γ Θ)
    {Φ : Iwasawa A G →+* Iwasawa A' H} {j : A → A'} {u : G → A'} {v : G →ₜ* H} (a : ∀ a, Φ (algebraMap A _ a) = algebraMap A' _ (j a))
    (b : ∀ g, Φ (of A g) = algebraMap A' _ (u g) * of _ (v g)) (f : A' →+* UltrapowerIntegers p) (hf : ∀ a, (f (j a)).1 = x a) (c : Continuous fun g => (f (u g)).1) :
    B.IsMeas star π S (Ball _).subtype (fun g => η g * (f (u (γ g))).1) (v.comp γ) (mapCoeff H f (Φ Θ)) := by
  refine (h.isMeas_iff (hη.mul (hγ.isLimFn.comp c)) fun w a g b => by simp [hγ w a g b]).2 fun ψ => ?_
  have e : ∀ g, ((ψ.ev (Ball _).subtype).comp ((mapCoeff H f).comp Φ)) (of A g) = (f (u g)).1 * ψ.u (v g) := by simp [b]
  refine (hom_eq_lim h hη bd hγ k ((ψ.ev (Ball _).subtype).comp ((mapCoeff H f).comp Φ)) (fun _ => norm_ev_le ψ _) (by simp [a, hf]) ?_).trans ?_
  · simp only [e]
    exact c.mul (((isLocallyConstant_of_ker (adicCont_bot.1 ψ.adicCont)).comp Units.val).continuous.comp v.continuous)
  · simp only [e, mul_assoc]; rfl
end

variable {B : Base p} {F : Flip B} {D : Fields p} {Y : Data D} {L : D.TotallyRealLayer} {𝒯 : Torus Y L} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem unr_half {S} (h : IsLevel L.K.toSubgroup S) : UnrOut S (half L) := fun _ a g b =>
  D.sqrtEps_eq_one (g := Subgroup.inclusion L.le g) (Place.eps_eq_one_of_mem_I (fun k => a (h.pPlaces_subset k)) b)

theorem Chart.exists_katz (c : Chart F 𝒯 ι) (θ : System L.K.toSubgroup A) (J : Finset ι) : ∃ κ : Iwasawa A (Cl L.K.toSubgroup 𝒯.S),
    (∀ {R : Type} [CommRing R] (f : _ →+* R), θ.Through 𝒯.S c.Q f → f κ = (∏ i ∈ J, f (θ.cofactor 𝒯.S (c.Q i))) * θ.kurihara 𝒯.S c.Q f J) ∧
    ∀ f : _ →+* UltrapowerIntegers p, ∃ Θ : Iwasawa (UltrapowerIntegers p) (c.X.Tor J),
      (∀ Θ', Θ = Θ' * ∏ i ∈ J, (of _ (c.X.τ i : c.X.Tor J) - 1) → aug _ _ Θ' = f κ) ∧
      ∀ {star π} {x : A →+* Ultra ℂ_[p]}, Z.Seq B L.K π (c.X.modulus J) →
        B.IsMeas star π (c.X.modulus J) x (fun g => ofZp p (half L g)) (toCl _ _) (θ.meas (c.X.modulus J)) →
        (∀ a, (f (algebraMap A _ a)).1 = x a) → (Continuous fun g => (f (of A g)).1) →
        B.IsMeas star π (c.X.modulus J) (Ball _).subtype (fun g => ofZp p (half L g) * (f (of A (toCl _ _ g))).1) (c.X.tautologicalCharacter J) Θ := by
  have := System.zpFinite (c.level J)
  have := System.zpFinite 𝒯.modulus.level
  have sub : 𝒯.S ⊆ c.X.modulus J := Set.subset_union_left
  have lo : ∀ g, Cl.map (le_refl L.K.toSubgroup) sub (toCl _ _ g) = toCl _ _ g := fun g => by rw [← cl_coe, Cl.map_cl, cl_coe]; exact g.2
  obtain ⟨l, hl⟩ : ∃ l : c.X.Tor J →ₜ* Multiplicative (Unit → ℤ_[p]), ∀ i ∈ J, (l (c.X.τ i)).toAdd () = 1 := by
    obtain ⟨x, hx⟩ := c.exists_coord J
    refine ⟨.comp ⟨.mk' (fun v : Multiplicative (J → ℤ_[p]) => .ofAdd fun _ => ∑ i, v.toAdd i) fun a b => funext fun _ => Finset.sum_add_distrib,
      continuous_pi fun _ => continuous_finset_sum _ fun i _ => continuous_apply (A := fun _ => ℤ_[p]) i⟩ x, fun i hi => ?_⟩
    refine (Finset.sum_congr rfl fun j _ => hx _ j).trans ?_
    rw [Finset.sum_coe_sort, c.τ_eq]; simp [hi]
  obtain ⟨Φ, a, b, low⟩ := exists_two A (Cl.map (le_refl L.K.toSubgroup) sub) (c.X.ofCl J)
  refine ⟨(ser _ l (Φ (θ.meas _))).coeff J.card, fun f t => ?_, fun f => ⟨mapCoeff _ f (Φ (θ.meas _)), fun _ e => ser_lead f hl e, fun h k hf ct => ?_⟩⟩
  · obtain ⟨G, g1, g2, g3, g4⟩ := exists_arc l Φ f
    have t' := t.comp (Function.Embedding.subtype (· ∈ J)).injective
    have b' : ∀ g : L.G, Φ (of A (cl L.K.toSubgroup _ g)) = algebraMap _ _ (of A (cl L.K.toSubgroup 𝒯.S g)) * of _ (c.X.tautologicalCharacter J g) := fun g => by
      rw [b, cl_coe, cl_coe, c.X.ofCl_toCl J g, lo]
    have e : c.X.modulus J \ (𝒯.S ∪ ⋃ i, ((c.Q ∘ Function.Embedding.subtype (· ∈ J)) i).w.prime L.K) = ∅ := by
      rw [Set.diff_eq_empty, Set.iUnion_subtype]; exact subset_rfl
    rw [← g1, ← Fintype.card_coe, (t'.isKurihara.lead t' (k := sub) (c.level J) (fun i => .inr (Set.mem_biUnion i.2 (Place.mem_prime_self _ _)))
      (F := G) (x := fun _ => 1) (y := fun _ => 0) ⟨fun r => by rw [g2, low], fun _ => g3 _ _ (a _), fun i => (g4 _ _ _ (b' ⟨_, (c.std i).isTau.1.2⟩)).2 (hl i i.2),
        fun i => (g4 _ _ _ (b' ⟨_, (c.std i).isFrob.1⟩)).1 (c.taut_one fun j _ => by
          rw [← Lines.inK_of_mem]; exact c.dual.φ _ (by simp) _ (by simp))⟩).coeff,
      e, System.eul_empty, f.map_one, mul_one, ← J.prod_coe_sort, form, Fintype.sum_eq_single .univ, t.kurihara_comp]
    · rw [mono, Finset.compl_univ]; simp [Finset.attach_map_val]
    · intro I h
      obtain ⟨i, hi⟩ := not_forall.1 (mt Finset.eq_univ_iff_forall.2 h)
      rw [mono, Finset.prod_eq_zero (f := fun _ => 0) (Finset.mem_compl.2 hi) rfl, mul_zero, mul_zero]
  · have := isMeas_twist h (unr_half (c.level J)).isLimFn_padicInt_char (fun g => by simp [← qu_zq_eq_ofZp]) unrOut_toCl k a b f hf (ct.comp (Cl.map (le_refl L.K.toSubgroup) sub).continuous)
    simp only [lo] at this
    rwa [show (c.X.ofCl J).comp (toCl _ _) = c.X.tautologicalCharacter J from DFunLike.ext _ _ (c.X.ofCl_toCl J)] at this

end ArtinSoluble.T.KatzSeriesTwists
