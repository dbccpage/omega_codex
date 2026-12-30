import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.GroupRingTwist
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.KuriharaHypotheses
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.AnnihilatingRows
namespace ArtinSoluble.R.Divides
open Setting Iwasawa Charts
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : Slice D} [X.Principal] {S S' : Set (Place p)}
  [IsFiniteZpModule p (Cl D.K.toSubgroup S)] {O O' : Type} [CommRing O] [CommRing O'] {L : D.Layer} {Q : Finset D.Probe}
  (t b : Bool) (U : OpenSubgroup (Cl D.K.toSubgroup S))

variable (O) in
noncomputable def eta : D.GK →* Level O U :=
  (Units.coeHom _).comp ((levelChar O U).comp (toCl _ S).toMonoidHom * D.branch _ b)

theorem eta_apply (g : D.GK) : eta O b U g = levelChar O U (toCl _ S g) * D.branch (Level O U) b g := rfl

theorem map_eta (f : O →+* O') (g : D.GK) : MonoidAlgebra.mapRingHom _ f (eta O b U g) = eta O' b U g := by
  rw [eta_apply, eta_apply, map_mul, map_branch, coe_levelChar, coe_levelChar]; simp

noncomputable def minor (Y : Matrix Q (L.Places Q ⊕ L.Places Q) O) (I : Finset Q) : Level O U :=
  complementaryMinor (rowBlock (algebraMap O _) (fun g => eta O b U (L.lift g)) Y) (sel I)

theorem map_minor (f : O →+* O') (Y : Matrix Q (L.Places Q ⊕ L.Places Q) O) (I : Finset Q) :
    MonoidAlgebra.mapRingHom _ f (minor b U Y I) = minor b U (Y.map f) I := by
  rw [minor, minor, map_complementaryMinor]
  congr 1
  funext i k
  simp only [rowBlock, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul, map_eta]
  simp

variable {U} (hU : ∀ g : D.GK, ↑g ∈ L.U → toCl _ S g ∈ U) (hL : L.Safe) (ha : L.Abelian) (hQ : L.Splits Q)
include hU hL ha hQ

theorem kurihara_mul_minor_eq_theta_mul_minor {S₀ : Set (Place p)} [IsFiniteZpModule p (Cl D.K.toSubgroup S')] [IsFiniteZpModule p (D.T S₀)]
    {e : Iwasawa X.Λ (D.T S₀) →+* O} (M : Matrices X S₀ e) (hlam : M.lam = 1) (hS' : D.IsGoodModulus S')
    (hp : pPlaces p ⊆ S₀) (h0 : S₀ ⊆ S') (h : S ⊆ S') {J A} (hA : graph ∅ (L.on Q (M.G t L)) = graph J A)
    {Y : Matrix Q (L.Places Q ⊕ L.Places Q) O} (hY : Y * Charts.frame J A = 0) :
    ∃ K, (X.sys t b).IsKurihara S' (fun q : Q => q.1.toMarked) (tw (D.toTorus le_rfl h0) (Cl.map le_rfl h) U e) K ∧
      ∀ I, K I * minor b U Y ∅ = tw (D.toTorus le_rfl h0) (Cl.map le_rfl h) U e (X.Θ t b S') * minor b U Y I := by
  obtain ⟨η, hη⟩ : ∃ η : L.Gal →* (Level O U)ˣ, ∀ g, η (L.toGal g) = levelChar O U (toCl _ S g) :=
    ⟨QuotientGroup.lift L.sub ((levelChar O U).comp (toCl _ S).toMonoidHom)
      fun g hg => levelChar_eq_one U (hU g hg), fun _ => rfl⟩
  obtain ⟨k, hk⟩ := Cl.exists_pow_mem U
  have h6 := M.G6 t b L Q hL ha hQ S' h0 hS'.toIsLevel (fun w hw => hS'.good w hw.1 fun h => hw.2 (hp h))
    (Level O U) (algebraMap O _) η k 1
    (L.toGal_surjective.forall.2 fun g => by rw [hη, ← map_pow, levelChar_eq_one U (hk _)]) (by simp [hlam])
    ((levelChar O U).comp (Cl.map le_rfl h).toMonoidHom)
    (U.comap (Cl.map le_rfl h).toMonoidHom (Cl.map le_rfl h).continuous) (fun _ h => levelChar_eq_one U h)
    fun g => by rw [zpow_one, hη, ← cl_coe, ← cl_coe, ← System.map_cl h]; rfl
  rw [twistAt_eq_tw] at h6
  refine ⟨_, h6, fun I => ?_⟩
  let η' : L.Gal →* Level O U :=
    (Units.coeHom _).comp (η * (Units.map (Int.castRingHom _).toMonoidHom).comp (L.branchGal b))
  have : (fun g => eta O b U (L.lift g)) = η' := funext fun g => by
    conv_rhs => rw [← L.toGal_lift g]
    generalize L.lift g = g
    cases b <;> simp [η', eta_apply, hη, Layer.branchGal]
  simp only [minor, this]
  rw [complementaryMinor_rowBlock _ η' hA hY (fun q q' h g => by
    simpa using M.G2_inv t L Q hL hQ q q.2 q' q'.2 h 1 g) I, mul_assoc, mul_comm (pminor _ _)]
  rfl

theorem minor_specialise (hX : X.Laws) {S₀ : Set (Place p)} [IsFiniteZpModule p (D.T S₀)] {𝔬 : Type} [CommRing 𝔬]
    [PComplete p O] [PComplete p O'] {e : Iwasawa X.Λ (D.T S₀) →+* 𝔬} (M : Matrices X S₀ e) (hlam : M.lam = 1)
    (h0 : D.IsGoodModulus S₀) (hS : D.IsGoodModulus S) (hcl : ∀ q ∈ Q, toCl _ S q.φK = 1)
    {e' : Iwasawa X.Λ (D.T S₀) →+* O'} {ψ : Iwasawa X.Λ D.Γ →+* O} {i : O' →+* 𝔬} {π : O' →+* O}
    (hi : Function.Injective i) (hπ : Function.Surjective π) [IsLocalHom π] (ie : i.comp e' = e)
    (πe : π.comp e' = ψ.comp (push X.Λ (D.TorusToGamma h0.pPlaces_subset)).toRingHom)
    (hψ : ∀ r, mapCoeff _ (Ideal.Quotient.mk X.𝔓) r ≠ 0 → IsUnit (ψ r))
    {J} {A : Matrix (L.Places Q) (L.Places Q) O'} (hA : graph ∅ (L.on Q (M.G t L)) = graph J (A.map i))
    {Y : Matrix Q (L.Places Q ⊕ L.Places Q) O} (hY : Y * Charts.frame J (A.map π) = 0) {K}
    (hK : (X.sys t b).IsKurihara S (fun q : Q => q.1.toMarked) (tw (D.clToΓ hS.pPlaces_subset) (.id _) U ψ) K)
    (I : Finset Q) :
    K I * minor b U Y ∅ = tw (D.clToΓ hS.pPlaces_subset) (.id _) U ψ (X.Θ t b S) * minor b U Y I := by
  obtain ⟨S', hS', k0, k⟩ : ∃ S', D.IsGoodModulus S' ∧ S₀ ⊆ S' ∧ S ⊆ S' :=
    ⟨S₀ ∪ S, ⟨⟨h0.toIsLevel.union hS.toIsPrimeSet, fun _ h => .inl (h0.R_subset h)⟩,
      fun w h => h.elim (h0.good w) (hS.good w), fun w h => h.elim (h0.deep w) (hS.deep w)⟩,
      Set.subset_union_left, Set.subset_union_right⟩
  have : IsFiniteZpModule p (Cl D.K.toSubgroup S') := Moduli.zpFinite_proPClassGroup₂ hS'.toIsPrimeSet
  have hmap : ∀ g : D.GK, Cl.map le_rfl k (toCl _ S' g) = toCl _ S g := fun g => by
    rw [← cl_coe, ← cl_coe, System.map_cl]
  obtain ⟨Y, hY', rfl⟩ := exists_lift_chart hπ hY
  obtain ⟨K', hK', h1⟩ := kurihara_mul_minor_eq_theta_mul_minor t b hU hL ha hQ M hlam hS' h0.pPlaces_subset k0 k hA (Y := Y.map i)
    (by rw [← frame_map, ← Matrix.map_mul, hY']; simp)
  have th : (X.sys t b).Through S' (fun q : Q => q.1.toMarked) (tw (D.toTorus le_rfl k0) (Cl.map le_rfl k) U e') := by
    refine through hX t b hS' memOpenSet_bot hQ (fun q _ => simple_bot q) (fun r hr => isUnit_tw _ _ _ _ ?_)
      fun q hq => tw_of _ _ _ _ ?_ ((hmap _).trans (hcl q hq))
    · have : (D.TorusToGamma h0.pPlaces_subset).comp (D.toTorus le_rfl k0) = D.clToΓ hS'.pPlaces_subset :=
        ContinuousMonoidHom.ext ((toCl_surjective _ S').forall.2 fun g => by simp)
      rw [← this, ← push_push] at hr
      rw [← isUnit_map_iff π, ← RingHom.comp_apply, πe]
      exact hψ _ hr
    · rw [toTorus_toCl]
      exact q.toT_eq_one_of_mem_decomposition (q.notMem h0) q.isDeep.isFrob.mem_D
  obtain ⟨K₀, hK₀⟩ := th.exists_isKurihara
  rw [← ie, ← map_tw] at hK' h1
  obtain rfl := (th.map _).unique hK' (hK₀.map _)
  have h2 : K₀ I * minor b U Y ∅ = tw (D.toTorus le_rfl k0) (Cl.map le_rfl k) U e' (X.Θ t b S') * minor b U Y I := by
    have : Function.Injective (MonoidAlgebra.mapRingHom (Cl D.K.toSubgroup S ⧸ U.toSubgroup) i) :=
      fun x y h => by ext g; exact hi (by simpa using congr(($h).coeff g))
    apply this
    rw [map_mul, map_mul, map_minor, map_minor]
    exact h1 I
  have h3 := map_tw (D.toTorus le_rfl k0) (Cl.map le_rfl k) U e' π
  rw [πe, tw_restrict _ _ _ _ (D.clToΓ hS.pPlaces_subset)
    ((toCl_surjective _ S').forall.2 fun g => by simp [hmap])] at h3
  have h4 := hK.level hS.toIsLevel hS'.toIsLevel k fun q => q.1.notMem hS'
  rw [System.lower, ← h3] at h4
  have h5 := congrFun ((th.map _).unique (hK₀.map _) h4) I
  have h6 := ((hX.Z1 t b).mono hS.toIsLevel (Set.union_subset hS.pPlaces_subset hS.R_subset)).lower_meas
    hS'.toIsLevel k
  replace h2 := congrArg (MonoidAlgebra.mapRingHom _ π) h2
  rw [map_mul, map_mul, map_minor, map_minor, h5, ← RingHom.comp_apply (MonoidAlgebra.mapRingHom _ π), h3,
    RingHom.comp_apply, show (push X.Λ (Cl.map le_rfl k)).toRingHom (X.Θ t b S') = _ from h6, map_mul,
    mul_assoc, mul_assoc] at h2
  refine IsUnit.mul_left_cancel (System.isUnit_eul _ _ fun w hw φ hφ => isUnit_tw _ _ _ _ (hψ _ ?_)) h2
  exact euler_notMem (y := ⊥) hX t b hS hw.2
    (harmless_bot.2 (hS'.good w hw.1 fun h => hw.2 (hS.pPlaces_subset h))) hφ

end ArtinSoluble.R.Divides
