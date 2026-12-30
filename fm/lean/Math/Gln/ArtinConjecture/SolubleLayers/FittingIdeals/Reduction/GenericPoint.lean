import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Reduction.PrincipalMinors
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Reduction.Defs
noncomputable section
namespace ArtinSoluble.R.Red
open Setting Lines Charts KernelRigid
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {R κ : Type} [CommRing R] [Field κ] {S S₀ : Set (Place p)} {L : D.Layer}
  {Q : Finset D.Probe}

variable (κ) in
theorem exists_univ [CharP κ p] {Δ : Type} [CommGroup Δ] [DecidableEq Δ] {k : ℕ} (hk : ∀ a : Δ, a ^ (2 * p ^ k) = 1) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra κ R) (π₀ : R →ₐ[κ] κ) (η : Δ →* Rˣ), (∀ x, π₀ x ≠ 0 → IsUnit x) ∧
      (∀ g, η g ^ p ^ k = 1) ∧ (∀ g, π₀ (η g) = 1) ∧ ∀ g, ∃ θ : R →ₗ[κ] κ, ∀ h, θ (η h) = if h ^ 2 = g ^ 2 then 1 else 0 := by
  let s := (powMonoidHom 2 : Δ →* Δ).rangeRestrict
  have hs : ∀ g, s g ^ p ^ k = 1 := fun g => Subtype.ext ((pow_mul g _ _).symm.trans (hk g))
  refine ⟨MonoidAlgebra κ (powMonoidHom 2 : Δ →* Δ).range, inferInstance, inferInstance, MonoidAlgebra.lift κ κ _ 1,
    (MonoidAlgebra.of κ _).toHomUnits.comp s, isUnit_of_aug (p := p) (by rintro ⟨_, g, rfl⟩; exact ⟨k, hs g⟩),
    fun g => by rw [MonoidHom.comp_apply, ← map_pow, hs, map_one], fun g => by simp,
    fun g => ⟨⟨⟨fun x => x.coeff (s g), fun _ _ => by simp⟩, fun _ _ => by simp⟩, fun h => ?_⟩⟩
  change (MonoidAlgebra.single (s h) (1 : κ)).coeff (s g) = _
  simp [Finsupp.single_apply, Subtype.ext_iff, s]

theorem odd_pow {G : Type} [Monoid G] {a : G} (h : a ^ 2 = 1) {m : ℕ} (o : Odd m) : a ^ m = a := by
  obtain ⟨n, rfl⟩ := o; rw [pow_succ, pow_mul, h, one_pow, one_mul]

theorem eq_one_of_sq {a : L.Gal} (h : a ^ 2 = 1) (hω : L.ωGal a = 1) : a = 1 := by
  obtain ⟨n, hn⟩ := Layer.isPGroup_ker (le_top : L ≤ ⊤) ⟨a, by
    obtain ⟨g, rfl⟩ := L.toGal_surjective a
    rw [MonoidHom.mem_ker, Layer.res_toGal, Layer.toGal_eq_one]; exact D.mem_Kω.2 ⟨g.2, hω⟩⟩
  exact (odd_pow h D.p_odd.pow).symm.trans (congrArg Subtype.val hn)

variable (R L) in
def br (b : Bool) : L.Gal →* Rˣ := (Units.map (Int.castRingHom R).toMonoidHom).comp (L.branchGal b)

@[simp] theorem coe_br_eq_branchGal (b g) : (br R L b g : R) = (L.branchGal b g : ℤ) := rfl

theorem br_comp_toGal_eq_branch (b : Bool) : (br R L b).comp L.toGal = D.branch R b := by ext g; exact (coe_branch L R b g).symm

variable {X : Slice D} [IsFiniteZpModule p (D.T S₀)] {𝔬 : Type} [CommRing 𝔬] {e : Iwasawa X.Λ (D.T S₀) →+* 𝔬}
  [Algebra (IwasawaAlgebraOfT X S₀) κ] {π : 𝔬 →+* κ}

theorem isKernel (M : Matrices X S₀ e) (π : 𝔬 →+* κ) (t : Bool) (hL : L.IsAnticyclotomic₂) :
    IsKernel L.Splits fun z w => π (M.G t L z w) :=
  ⟨fun Q hQ q hq r hr a g h => congrArg π (M.G2_inv t L Q hL.safe hQ q hq r hr a g h), fun Q hQ q hq r hr g h => by
    simpa [hL.cGal_eq] using congrArg π (M.G2_skew t L Q hL.safe hQ (⟨q, hq⟩, g) (⟨r, hr⟩, h))⟩

theorem isUnit_Xi {A : Type} [CommRing A] [CA.IsCNL A] [Algebra A R] {U : LimitField p} {ρ : MatRep U.toSubgroup (ZMod p) A}
    {E : ImagQuad p} (hρ : ρ.IsRep A S) (hb : IsBalanced E U S (S \ E.P)) {a : A}
    (h : ρ.selmerDetIdeal A S (S \ E.P) = Ideal.span {a}) (ha : IsUnit (algebraMap A R a)) : IsUnit ((ρ.base R).SelmerDeterminant A E S) := by
  rwa [← Ideal.span_singleton_eq_top, (hρ.base R).span_selDet hb, hρ.selmerDetIdeal_base R hb, h, Ideal.map_span,
    Set.image_singleton, Ideal.span_singleton_eq_top]

theorem branch_base {A : Type} [CommRing A] [Algebra A R] (ρ : MatRep D.GK (ZMod p) A) (b : Bool) :
    (ρ.twist (D.branch A b)).base R = (ρ.base R).twist (D.branch R b) := by ext; simp

theorem up_map {A : Type} [CommRing A] (f : A →+* R) (ρ : MatRep D.GK (ZMod p) A) : (up L ρ).map f = up L (ρ.map f) := rfl

namespace Gauss
variable (H : Gauss e π) (M : Matrices X S₀ e) (t : Bool) (hL : L.IsAnticyclotomic₂)
include H M hL

theorem isUnit_Xi_layer : IsUnit ((up L ((TwistedRepOverT X S₀).base κ)).SelmerDeterminant (IwasawaAlgebraOfT X S₀) (D.side t) S₀) := by
  have u := (M.G1_unit t L hL.safe).map π
  rw [H.comm] at u
  rw [← up_map]
  exact isUnit_Xi ((isRep_VT_of_pPlaces_subset X H.good.pPlaces_subset).res _) (bal t L.le_K H.good.toIsLevel)
    (span_ev_ΘL H.laws t hL.safe H.good.toIsModulus) u

theorem block_branch (b : Bool) :
    AltRigid.HasNonvanishingRows L.Splits (block (fun g => (br κ L b g : κ)) (kernel (IwasawaAlgebraOfT X S₀) S₀ L t ((TwistedRepOverT X S₀).base κ))) ∧
    ∀ Q, L.Splits Q → ∀ q ∈ Q, ∀ r ∈ Q, block (fun g => (br κ L b g : κ)) (fun z w => π (M.G t L z w)) q r =
      (M.sign b : ℤ) * (M.gauge b q : ℤ) * (M.gauge b r : ℤ) *
        block (fun g => (br κ L b g : κ)) (kernel (IwasawaAlgebraOfT X S₀) S₀ L t ((TwistedRepOverT X S₀).base κ)) q r := by
  have tw := (H.isTw κ).twist hL (br κ L b) subset_rfl H.good.toIsLevel (by simp) fun g ⟨_, _, hg⟩ =>
    (DFunLike.congr_fun (br_comp_toGal_eq_branch b) g).trans (D.branch_Kω b (D.inertia_mem_Kω hg))
  have hΞ := isUnit_Xi (isRep_branch (isRep_VT_of_pPlaces_subset X H.good.pPlaces_subset) b) (bal t le_rfl H.good.toIsLevel)
    (span_ev_Θ H.laws t b H.good.toIsModulus subset_rfl) (H.isUnit_Θ M t b subset_rfl H.good.toIsLevel (by simp))
  rw [branch_base, ← br_comp_toGal_eq_branch (L := L)] at hΞ
  have sh := fun Q hQ q r => (H.isTw κ).shapiro (Q := Q) (R := κ) (ρ' := (TwistedRepOverT X S₀).base κ) (by ext; rfl) tw subset_rfl hQ (H.simple κ Q) (H.simple κ Q)
    (H.isUnit_Xi_layer M t hL) hΞ q r 1
  simp only [one_mul] at sh
  rw [br_comp_toGal_eq_branch] at sh tw hΞ
  refine ⟨tw.rich_greenKernel (H.simple κ) hΞ (X := X.toSliceRing) (Near.twist_ω ?_ fun g => D.branch_Kω b) sh, fun Q hQ q hq r hr => ?_⟩
  · exact near_map H.good.toIsPrimeSet (D.toT S₀) (fun g hg => (congrArg (D.classGroupToMinusQuotient S₀) hg).trans (map_one _))
      (D.TorusToGamma H.good.pPlaces_subset) (fun _ => rfl) _ fun a ha => by_contra fun h => (H.isUnit h).ne_zero ha
  have G5 := M.G5 κ π H.comm t b Q (hQ.mono le_top) ⟨q, hq⟩ ⟨r, hr⟩
  rw [twistBy_eq, branch_base, Units.val_mul, Units.val_mul, Int.cast_mul, Int.cast_mul] at G5
  rw [block, block, sh Q hQ ⟨q, hq⟩ ⟨r, hr⟩]
  refine Eq.trans ?_ G5
  rw [Layer.block, Matrix.of_apply, map_sum, ← Finset.sum_fiberwise _ (Layer.res (le_top : L ≤ ⊤))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← (Layer.res (le_top : L ≤ ⊤)).map_one, M.G3 t L ⊤ le_top Q hL.safe hQ q hq r hr, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [← (Finset.mem_filter.1 hg).2]
  cases b <;> simp [Layer.branchGal]

theorem block_eq [Algebra κ R] (b : Bool) (π₀ : R →ₐ[κ] κ) (loc : ∀ x, π₀ x ≠ 0 → IsUnit x) (η : L.Gal →* Rˣ) {k m : ℕ}
    (hk : ∀ g, η g ^ p ^ k = 1) (hm : (p : ℤ_[p]) ^ k ∣ (M.lam : ℤ_[p]) - m) (h1 : ∀ g, π₀ (η g) = 1)
    (hQ : L.Splits Q) (q r : Q) (a : L.Gal) :
    ∑ g, π (M.G t L (q, 1) (r, g)) • ((η * br R L b) g : R) = (M.sign b : ℤ) * (M.gauge b q : ℤ) * (M.gauge b r : ℤ) *
      ∑ g, kernel (IwasawaAlgebraOfT X S₀) S₀ L t ((TwistedRepOverT X S₀).base κ) (q, a) (r, a * g) • ((η ^ m * br R L b) g : R) := by
  obtain ⟨_, _⟩ : ∃ _ : Algebra (IwasawaAlgebraOfT X S₀) R, IsScalarTower (IwasawaAlgebraOfT X S₀) κ R :=
    let _ := ((algebraMap κ R).comp (algebraMap (IwasawaAlgebraOfT X S₀) κ)).toAlgebra; ⟨inferInstance, .of_algebraMap_eq' rfl⟩
  have : IsLocalHom π₀.toRingHom := ⟨fun x hx => loc x hx.ne_zero⟩
  have : IsLocalRing R := π₀.toRingHom.domain_isLocalRing
  have : CharP κ p := charP_of_injective_algebraMap H.inj p
  obtain ⟨S, sub, hS, good, hu, hc⟩ := exists_level L H.good.toIsLevel
  have tw := (H.isTw R).twist hL (η ^ m * br R L b) sub hS good fun g ⟨w, hw, hg⟩ => by
    rw [L.toGal_eq_one.2 (hu w hw ⟨hg, g.2⟩), MonoidHom.map_one]
  have mi := fun Q hQ => H.minors (Q := Q) M t b hL hQ sub good hu π₀ loc η (η ^ m * br R L b) hk hm h1 (fun _ => rfl) rfl tw
  have sh := fun Q hQ => (H.isTw κ).shapiro (Q := Q) (R := R) (ρ' := (TwistedRepOverT X S₀).base R)
    (by ext; exact (IsScalarTower.algebraMap_apply _ _ _ _).symm) tw sub hQ (H.simple κ Q) (H.simple R Q)
    (H.isUnit_Xi_layer M t hL) (mi Q hQ).1
  have alt := fun Q (hQ : L.Splits Q) => tw.green_alt (by rw [← map_natCast (algebraMap κ R), CharP.cast_eq_zero, map_zero])
    (hc H.cStable) t hQ (H.simple R Q)
  obtain ⟨rich, red⟩ := H.block_branch M t hL b
  generalize kernel (IwasawaAlgebraOfT X S₀) S₀ L t ((TwistedRepOverT X S₀).base κ) = G at *
  generalize ((TwistedRepOverT X S₀).base R).twist ((η ^ m * br R L b).comp L.toGal) = ρ at *
  have sh1 : ∀ Q, L.Splits Q → ∀ q r : Q, block (fun g => ((η ^ m * br R L b) g : R)) G q r = greenK (IwasawaAlgebraOfT X S₀) S Q t ρ q r :=
    fun Q hQ q r => by simpa only [one_mul, block] using sh Q hQ q r 1
  rw [sh Q hQ, ← sh1 Q hQ]
  refine AltRigid.rigid_signs π₀.toRingHom loc (Ring.two_ne_zero (by rw [ringChar.eq κ p]; exact D.p_ne_two)) (M.sign b) (M.gauge b)
    (by simpa [map_block, h1] using rich) ((isKernel M π t hL).block_alt fun g => ((η * br R L b) g : R))
    (fun Q hQ q hq r hr => ?_) (by simpa [map_block, h1] using red) (fun Q hQ J hJ => ?_) Q hQ q q.2 r r.2
  · rw [sh1 Q hQ ⟨q, hq⟩ ⟨r, hr⟩, sh1 Q hQ ⟨r, hr⟩ ⟨q, hq⟩]; exact alt Q hQ _ _
  have := (mi J (hQ.subset hJ)).2 Finset.univ
  rw [principalMinor_eq_det_submatrix _ id Function.injective_id (by simp), principalMinor_eq_det_submatrix _ id Function.injective_id (by simp)] at this
  refine (congrArg Matrix.det ?_).trans (this.trans (congrArg Matrix.det ?_))
  · ext q r; exact Finset.sum_congr rfl fun g _ => Algebra.smul_def _ _
  · ext q r; exact (sh1 J (hQ.subset hJ) q r).symm

theorem green_eq (hQ : L.Splits Q) (q r : Q) (a a' : L.Gal) :
    greenL (IwasawaAlgebraOfT X S₀) S₀ L Q t ((TwistedRepOverT X S₀).base κ) (q, a) (r, a') = (M.relabel.sgn (.inr q) : ℤ) * (M.relabel.sgn (.inl r) : ℤ) *
      π (M.G t L (q, M.relabel.fibre L (.inr q) a) (r, M.relabel.fibre L (.inl r) a')) := by
  have : CharP κ p := charP_of_injective_algebraMap H.inj p
  have two : (2 : κ) ≠ 0 := Ring.two_ne_zero (by rw [ringChar.eq κ p]; exact D.p_ne_two)
  obtain ⟨k, hk, o, hm, -⟩ := M.relabel.exp_spec L
  obtain ⟨g, rfl⟩ := mul_left_surjective a a'
  rw [← (H.isTw κ).kernel_eq hQ (H.simple κ Q) (H.isUnit_Xi_layer M t hL)]
  let _ : CommGroup L.Gal := { mul_comm := hL.abelian.mul_comm }
  obtain ⟨R, _, _, π₀, η, loc, hη, h1, sep⟩ := exists_univ κ hk
  have be := fun b => H.block_eq M t hL b π₀ loc η hη hm h1 hQ q r a
  generalize kernel (IwasawaAlgebraOfT X S₀) S₀ L t ((TwistedRepOverT X S₀).base κ) = G at *
  have σσ : L.toGal D.σK * L.toGal D.σK = 1 := by rw [← map_mul]; exact L.toGal_eq_one.2 (L.N_le D.σ_sq)
  have ησ : η (L.toGal D.σK) = 1 := (odd_pow (by rw [sq, ← map_mul, σσ, map_one]) D.p_odd.pow).symm.trans (hη _)
  refine (eq_of_blocks (L.toGal D.σK) σσ (fun b => (Units.coeHom R).comp (η * br R L b))
    (fun b => by cases b <;> simp [ησ, Layer.branchGal]) (fun c hc => funext fun g => ?_)
    (Equiv.ofBijective _ (M.relabel.bijective_pow L)) (fun g => π (M.G t L (q, 1) (r, g))) (fun g => G (q, a) (r, a * g))
    (M.delta (.inr q)) (M.delta (.inl r)) (fun b => (be b).trans ?_) g).trans ?_
  · obtain ⟨θ, hθ⟩ := sep g
    have z : ∀ b, ∑ h, c h * ((L.branchGal b h : ℤ) * if h ^ 2 = g ^ 2 then 1 else 0) = 0 := fun b => by
      refine Eq.trans ?_ ((congrArg θ (hc b)).trans θ.map_zero)
      rw [map_sum]; refine Finset.sum_congr rfl fun h _ => ?_
      change _ = θ (c h • ((η h : R) * (L.branchGal b h : ℤ)))
      rw [map_smul, ← zsmul_eq_mul', map_zsmul, hθ, zsmul_eq_mul, smul_eq_mul]
    have s := congrArg₂ (fun x y : κ => (L.ωGal g : ℤ) * x + y) (z false) (z true)
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib] at s
    rw [Finset.sum_eq_single g (fun h _ ne => ?_) (by simp)] at s
    · rcases Int.units_eq_one_or (L.ωGal g) with e | e <;> simpa [Layer.branchGal, e, ← two_mul, two] using s
    · by_cases e : h ^ 2 = g ^ 2
      · have : L.ωGal h = -L.ωGal g := Int.units_ne_iff_eq_neg.1 fun w => ne (div_eq_one.1
          (eq_one_of_sq (by rw [div_pow, e, div_self']) (by rw [map_div, w, div_self'])))
        simp [e, Layer.branchGal, this, mul_comm]
      · simp [e]
  · congr 1
    · simp [Matrices.delta]
    · refine Finset.sum_congr rfl fun g _ => congrArg _ ?_
      change ((η g ^ M.relabel.exp L : Rˣ) : R) * (L.branchGal b g : ℤ) =
        (η (g ^ M.relabel.exp L) : R) * (L.branchGal b (g ^ M.relabel.exp L) : ℤ)
      rw [map_pow, map_pow, odd_pow (Int.units_sq _) o]
  · have sft : ∀ i, L.toGal (M.relabel.shift i) = shift (L.toGal D.σK) (M.delta i) := fun i => by
      simp only [Matrices.relabel, shift, apply_ite L.toGal, map_one]
    refine congrArg _ (congrArg π ?_)
    rw [← M.G2_inv t L Q hL.safe hQ q q.2 r r.2 (M.relabel.fibre L (.inr q) a), mul_one]
    congr 2
    have ss : ∀ δ, shift (L.toGal D.σK) δ * shift (L.toGal D.σK) δ = 1 := fun δ => by unfold shift; split <;> simp [σσ]
    simp only [Relabel.fibre_apply, sft, Equiv.ofBijective_apply]
    rw [mul_mul_mul_comm, ← mul_assoc (shift _ _), ss, one_mul, mul_pow]

end Gauss
end ArtinSoluble.R.Red
