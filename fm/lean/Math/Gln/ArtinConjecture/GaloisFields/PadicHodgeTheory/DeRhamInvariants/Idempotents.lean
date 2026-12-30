import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamInvariants.DimensionBounds
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.FrobeniusDegreeKernel
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open ArtinSoluble.P PadicHodge PadicHodge.W PadicHodge.G Filter Topology TotallyRealModularity.FontaineLaffaille.e ArtinGalois.DeRhamFamilies
open scoped TensorProduct
namespace ArtinGaloisProofs.WeightLogAdditivity
noncomputable section
variable {p : ℕ} [Fact p.Prime]

structure RootOfUnityInTilt (p : ℕ) [Fact p.Prime] (f : ℕ) where
  N : ℕ
  hN : N + 1 = p ^ f
  N0 : 0 < N
  y : Fl p
  hy : IsPrimitiveRoot y N
  hb : IsFrobeniusPeriodic y
  ω : Qp p
  hω : (ω : ℂ_[p]) = (y.untilt : ℂ_[p])

theorem nonempty_rootOfUnityInTilt {f : ℕ} (f0 : 0 < f) : Nonempty (RootOfUnityInTilt p f) := by
  obtain ⟨N, y, hN, N0, hy, hb⟩ := ex_root (p := p) f0
  obtain ⟨ω, hω⟩ := exists_padicAlgClosure_coe_eq_of_isIntegral (a := (y.untilt : ℂ_[p])) (IsIntegral.of_pow N0 (by
    rw [← SubmonoidClass.coe_pow, ← map_pow, hy.pow_eq_one, map_one]; exact isIntegral_one))
  exact ⟨⟨N, hN, N0, y, hy, hb, ω, hω⟩⟩

variable {f : ℕ} (R : RootOfUnityInTilt p f)

theorem RootOfUnityInTilt.pow (i : ℕ) : ((R.ω ^ i : Qp p) : ℂ_[p]) = (R.y ^ i).untilt := by
  rw [PadicComplex.coe_eq, map_pow, ← PadicComplex.coe_eq, R.hω, map_pow]; rfl

theorem RootOfUnityInTilt.inj (i j : ℕ) : R.ω ^ i = R.ω ^ j ↔ R.y ^ i = R.y ^ j := by
  have fb : ∀ i, IsFrobeniusPeriodic (R.y ^ i) := fun i => by
    obtain ⟨n, h1, h2⟩ := R.hb; exact ⟨n, h1, by rw [← pow_mul, mul_comm, pow_mul, h2]⟩
  exact ⟨fun h => IsFrobeniusPeriodic.eq (fb i) (fb j) ((tiltNorm_sub_lt_one_iff_untilt _ _).2 (by rw [← R.pow, ← R.pow, h]; simp)),
    fun h => coe_inj (by rw [R.pow, R.pow, h])⟩

theorem RootOfUnityInTilt.prim : IsPrimitiveRoot R.ω R.N :=
  ⟨by simpa [R.hy.pow_eq_one] using (R.inj R.N 0).2,
    fun l hl => R.hy.dvd_of_pow_eq_one l (by simpa [hl] using (R.inj l 0).1)⟩

theorem RootOfUnityInTilt.gal (g : Γ p) {e : ℕ} (h : σF g R.y = R.y ^ e) : g R.ω = R.ω ^ e := coe_inj (by
  rw [R.pow, ← h, untilt_σF, ← σC_coe, R.hω]; rfl)

theorem RootOfUnityInTilt.y_pow : R.y ^ p ^ f = R.y := by rw [← R.hN, pow_succ, R.hy.pow_eq_one, one_mul]
theorem RootOfUnityInTilt.ω_pow : R.ω ^ p ^ f = R.ω := by rw [← R.hN, pow_succ, R.prim.pow_eq_one, one_mul]

theorem RootOfUnityInTilt.mod (a b : ℕ) (h : a ≡ b [MOD f]) : R.ω ^ p ^ a = R.ω ^ p ^ b := by
  have it : ∀ m, R.ω ^ p ^ (f * m) = R.ω := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, R.ω_pow]
  have : ∀ a, R.ω ^ p ^ a = R.ω ^ p ^ (a % f) := fun a => by
    conv_lhs => rw [← Nat.div_add_mod a f, pow_add, pow_mul, it]
  rw [this a, this b, show a % f = b % f from h]

theorem RootOfUnityInTilt.mod' (f0 : 0 < f) (a : ℕ) : R.ω ^ p ^ a = R.ω ↔ a ≡ 0 [MOD f] := by
  refine ⟨fun h => ?_, fun h => by rw [R.mod a 0 h]; simp⟩
  have hlt := Nat.mod_lt a f0
  by_contra hc
  have h1 : R.ω ^ p ^ (a % f) = R.ω := by rw [← R.mod a (a % f) (Nat.mod_modEq a f).symm, h]
  have hp := (Fact.out : p.Prime)
  have h2 : 1 < p ^ (a % f) := Nat.one_lt_pow hc hp.one_lt
  have h3 : p ^ (a % f) < p ^ f := Nat.pow_lt_pow_right hp.one_lt hlt
  have h4 : R.ω ^ (p ^ (a % f) - 1) = 1 :=
    mul_right_cancel₀ (R.prim.ne_zero R.N0.ne') (by rw [← pow_succ, Nat.sub_add_cancel h2.le, h1, one_mul])
  have h5 := Nat.le_of_dvd (by omega) (R.prim.dvd_of_pow_eq_one _ h4)
  have := R.hN
  omega

theorem ex_deg (f0 : 0 < f) : ∃ d : Γ p → ZMod f, (∀ a b, d (a * b) = d a + d b) ∧ Function.Surjective d ∧
    (∀ g, g R.ω = R.ω ^ p ^ (d g).val) := by
  have : NeZero f := ⟨f0.ne'⟩
  choose e he using fun g => frob_pow f0 R.y_pow g
  have hd : ∀ g, g R.ω = R.ω ^ p ^ ((e g : ZMod f)).val := fun g => by
    rw [R.gal g (he g), R.mod (e g) (e g : ZMod f).val (by rw [ZMod.val_natCast]; exact (Nat.mod_modEq _ _).symm)]
  have un : ∀ (g : Γ p) (a : ZMod f), g R.ω = R.ω ^ p ^ a.val → (e g : ZMod f) = a := fun g a h => by
    have h0 := hd g
    rw [h] at h0
    have key : R.ω ^ p ^ (a.val + (f - ((e g : ZMod f)).val)) = R.ω := by
      rw [pow_add, pow_mul, h0, ← pow_mul, ← pow_add, Nat.add_sub_cancel' (ZMod.val_lt _).le, R.ω_pow]
    have k1 := (ZMod.natCast_eq_natCast_iff _ _ _).2 ((R.mod' f0 _).1 key)
    rw [Nat.cast_add, Nat.cast_sub (ZMod.val_lt _).le, ZMod.natCast_self, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, Nat.cast_zero] at k1
    linear_combination -k1
  refine ⟨fun g => e g, fun a b => un _ _ ?_, fun a => ?_, hd⟩
  · rw [show (a * b) R.ω = a (b R.ω) from rfl, hd b, map_pow, hd a, ← pow_mul, ← pow_add]
    exact R.mod _ _ (by rw [ZMod.val_add]; exact (Nat.mod_modEq _ _).symm)
  · obtain ⟨w, F, G, pw, hFG, hF, hg, hc, hr⟩ := core R.N0 R.hy R.hb
    obtain ⟨Fr, hFr⟩ := hc (w ^ p) (hr p (by
      have : tm (R.y ^ p) = φA (tm R.y) := (frobenius_teichmuller_ainf₂ R.y).symm
      rw [this, Polynomial.aeval_algHom_apply, hF, map_zero]))
    exact ⟨Fr ^ a.val, un _ a (R.gal _ (frob_iter ((hg Fr p).2 hFr) _))⟩

theorem dvd_index (f0 : 0 < f) {H : Subgroup (Γ p)} (hH : IsExt f H) : f ∣ H.index ∧
    ∀ d : Γ p → ZMod f, (∀ g, g R.ω = R.ω ^ p ^ (d g).val) → ∀ g ∈ H, d g = 0 := by
  have : NeZero f := ⟨f0.ne'⟩
  have z : ∀ d : Γ p → ZMod f, (∀ g, g R.ω = R.ω ^ p ^ (d g).val) → ∀ g ∈ H, d g = 0 := fun d hd g hg => by
    have h := hH.2 g hg R.ω R.ω_pow
    rw [hd g, ZMod.val_zero, pow_zero, pow_one] at h
    have := (ZMod.natCast_eq_natCast_iff _ _ _).2 ((R.mod' f0 _).1 h)
    simpa [ZMod.natCast_zmod_val] using this
  obtain ⟨d, hadd, hs, hd⟩ := ex_deg R f0
  refine ⟨?_, z⟩
  let D : Γ p →* Multiplicative (ZMod f) := MonoidHom.mk' (fun g => .ofAdd (d g)) fun a b => by simp [hadd]
  have e : D.ker.index = f := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 fun a => ⟨(hs a.toAdd).choose, congrArg Multiplicative.ofAdd (hs a.toAdd).choose_spec⟩]
    simp
  have le : H ≤ D.ker := fun g hg => MonoidHom.mem_ker.2 (congrArg Multiplicative.ofAdd (z d hd g hg))
  exact e ▸ Subgroup.index_dvd_of_le le

theorem dD_aD_tm_root_pow (j : ℕ) : dD p (aD p (tm (R.y ^ j))) = fZ p (R.ω ^ j) := by
  have : NeZero R.N := ⟨R.N0.ne'⟩
  have hp : IsPrimitiveRoot (fD p R.ω) R.N := R.prim.map_of_injective (fD p).injective
  have h1 : (aD p (tm (R.y ^ j))) ^ R.N = 1 := by
    rw [← map_pow, ← tiltTeichmuller_pow, ← pow_mul, mul_comm, pow_mul, R.hy.pow_eq_one, one_pow]
    exact (congrArg (aD p) (map_one (WittVector.teichmuller p))).trans (map_one _)
  obtain ⟨i, -, hi⟩ := hp.eq_pow_of_pow_eq_one h1
  have h2 := congrArg (thD p) hi
  rw [← map_pow, thetaBdR_algClosureToBdRPlus, thetaBdR_ainfToBdRPlus, theta_teichmuller_eq_untilt₂, ← R.pow j] at h2
  change dD p (aD p (tm (R.y ^ j))) = dD p (fD p (R.ω ^ j))
  rw [← hi, ← map_pow, coe_inj h2]

theorem roots_set : {z : Qp p × Fl p | z.2 ^ (p ^ f - 1) = 1 ∧ (z.2.untilt : ℂ_[p]) = z.1}
    = (fun j => (R.ω ^ j, R.y ^ j)) '' (Finset.range R.N : Set ℕ) := by
  have : NeZero R.N := ⟨R.N0.ne'⟩
  have e : p ^ f - 1 = R.N := by have := R.hN; omega
  ext ⟨a, x⟩
  simp only [Set.mem_ofPred_eq, e, Set.mem_image, Finset.coe_range, Set.mem_Iio, Prod.mk.injEq]
  refine ⟨fun ⟨h1, h2⟩ => ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := R.hy.eq_pow_of_pow_eq_one h1
    exact ⟨i, hi, coe_inj (by rw [R.pow, h2]), rfl⟩
  · rintro ⟨j, -, rfl, rfl⟩
    exact ⟨by rw [← pow_mul, mul_comm, pow_mul, R.hy.pow_eq_one, one_pow], (R.pow j).symm⟩

theorem component_idem (f0 : 0 < f) (d : Γ p → ZMod f) (hd : ∀ g, g R.ω = R.ω ^ p ^ (d g).val) (τ : ZMod f) (δ : Γ p) :
    cp δ (idem p f τ) = if d δ + τ = 0 then 1 else 0 := by
  have : NeZero f := ⟨f0.ne'⟩
  have hinj : Set.InjOn (fun j => (R.ω ^ j, R.y ^ j)) (Finset.range R.N : Set ℕ) := fun a ha b hb h =>
    R.prim.pow_inj (by simpa using ha) (by simpa using hb) (Prod.ext_iff.1 h).1
  have hs : ∀ j, cp δ (((R.ω ^ j) ^ p ^ τ.val)⁻¹ ⊗ₜ[ℤ_[p]] dD p (aD p (tm (R.y ^ j)))) =
      fZ p ((((R.ω ^ p ^ ((d δ).val + τ.val))⁻¹ * R.ω)) ^ j) := fun j => by
    rw [cp, nz_tmul, dD_aD_tm_root_pow, ← map_mul]
    congr 1
    rw [map_inv₀, map_pow, map_pow, hd δ, mul_pow, inv_pow]
    simp only [← pow_mul, pow_add, mul_comm, mul_left_comm]
  have hc : ((p : Qp p) ^ f - 1) = R.N := by
    have := congrArg (Nat.cast (R := Qp p)) R.hN
    push_cast at this
    linear_combination -this
  rw [idem, roots_set R, finsum_mem_image hinj, finsum_mem_coe_finset, component_smul₂, map_sum, hc, map_inv₀, map_natCast]
  refine (congrArg _ (Finset.sum_congr rfl fun j _ => hs j)).trans ?_
  rw [← map_sum, ← map_mul]
  have hN0 : (R.N : Qp p) ≠ 0 := Nat.cast_ne_zero.2 R.N0.ne'
  have hz : (R.ω ^ p ^ ((d δ).val + τ.val))⁻¹ * R.ω = 1 ↔ d δ + τ = 0 := by
    rw [inv_mul_eq_one₀ (pow_ne_zero _ (R.prim.ne_zero R.N0.ne')), R.mod' f0, ← ZMod.natCast_eq_natCast_iff,
      Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Nat.cast_zero]
  split_ifs with h
  · rw [hz.2 h]
    simp [hN0]
  · set z := (R.ω ^ p ^ ((d δ).val + τ.val))⁻¹ * R.ω
    have z1 : z ^ R.N = 1 := by
      rw [mul_pow, inv_pow, ← pow_mul, mul_comm _ R.N, pow_mul, R.prim.pow_eq_one, one_pow, inv_one, one_mul]
    have := geom_sum_mul z R.N
    rw [z1, sub_self, mul_eq_zero] at this
    rw [this.resolve_right (sub_ne_zero.2 (mt hz.1 h)), mul_zero, map_zero]

section
variable {U : Type} [AddCommGroup U] [Module (Qp p) U] {m : ℕ}

def tensorCoordinates (b : Module.Basis (Fin m) (Qp p) U) : BdRScalarExtension p ⊗[Qp p] U ≃ₗ[Qp p] (Fin m → BdRScalarExtension p) :=
  TensorProduct.equivFinsuppOfBasisRight b ≪≫ₗ Finsupp.linearEquivFunOnFinite (Qp p) (BdRScalarExtension p) (Fin m)

theorem coord_tmul₂ (b : Module.Basis (Fin m) (Qp p) U) (a : BdRScalarExtension p) (u : U) (i : Fin m) :
    tensorCoordinates b (a ⊗ₜ u) i = b.repr u i • a := by
  simp [tensorCoordinates]

theorem coord_smul₂ (b : Module.Basis (Fin m) (Qp p) U) (e : BdRScalarExtension p) (z : BdRScalarExtension p ⊗[Qp p] U) (i : Fin m) :
    tensorCoordinates b (e • z) i = e * tensorCoordinates b z i := by
  induction z with
  | zero => simp
  | tmul a u => rw [TensorProduct.smul_tmul', coord_tmul₂, coord_tmul₂, smul_eq_mul, mul_smul_comm]
  | add x y hx hy => simp only [smul_add, map_add, Pi.add_apply, hx, hy, mul_add]

theorem crd_dR_eq_sum (b : Module.Basis (Fin m) (Qp p) U) (ρ : Γ p → Module.End (Qp p) U) (g : Γ p)
    (z : BdRScalarExtension p ⊗[Qp p] U) (i : Fin m) :
    tensorCoordinates b (ArtinSoluble.P.deRhamTensorRep ρ g z) i = ∑ j, LinearMap.toMatrix b b (ρ g) i j • act g (tensorCoordinates b z j) := by
  induction z with
  | zero => simp
  | tmul a u =>
    rw [ArtinSoluble.P.deRhamTensorRep, TensorProduct.map_tmul, coord_tmul₂]
    simp only [coord_tmul₂, map_smul, smul_smul, ← Finset.sum_smul, AlgHom.toLinearMap_apply]
    rw [← LinearMap.toMatrix_mulVec_repr b b (ρ g) u]
    rfl
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy, smul_add, Finset.sum_add_distrib]

theorem deRham_full (f0 : 0 < f) {H : Subgroup (Γ p)} (hH : IsExt f H) (ρ : Γ p → Module.End (Qp p) U)
    (b : Module.Basis (Fin m) (Qp p) U) (η : Fin m → Γ p → (Qp p)ˣ)
    (ht : IsTri H (fun g => LinearMap.toMatrix b b (ρ g)) η) (hd : IsDeRham f H ρ) :
    Module.finrank (Qp p) (MatrixInvariantVectors H fun g => LinearMap.toMatrix b b (ρ g)) = H.index * m := by
  obtain ⟨R⟩ := nonempty_rootOfUnityInTilt (p := p) f0
  obtain ⟨d, -, -, hdg⟩ := ex_deg R f0
  have : NeZero f := ⟨f0.ne'⟩
  obtain ⟨hfin, hle⟩ := finrank_WM_le_index_mul hH.1 _ η ht
  have := Module.Finite.of_basis b
  let L : ((τ : ZMod f) → deRhamInvariants f H ρ τ) →ₗ[Qp p] (Fin m → BdRScalarExtension p) :=
    ∑ τ, (tensorCoordinates b).toLinearMap.comp ((deRhamInvariants f H ρ τ).subtype.comp (LinearMap.proj τ))
  have key : ∀ τ (z : deRhamInvariants f H ρ τ), tensorCoordinates b z.1 ∈ MatrixInvariantVectors H (fun g => LinearMap.toMatrix b b (ρ g)) ∧
      ∀ i, idem p f τ * tensorCoordinates b z.1 i = tensorCoordinates b z.1 i := fun τ z => by
    obtain ⟨z, hz⟩ := z
    induction hz using Submodule.span_induction with
    | mem x hx =>
      refine ⟨fun g hg i => ?_, fun i => ?_⟩
      · rw [← crd_dR_eq_sum, hx.2 g hg]
      · rw [← coord_smul₂, hx.1]
    | zero => exact ⟨by simp, fun i => by simp⟩
    | add x y _ _ hx hy => exact ⟨by rw [map_add]; exact add_mem hx.1 hy.1, fun i => by simp [mul_add, hx.2, hy.2]⟩
    | smul a x _ hx => exact ⟨by rw [map_smul]; exact Submodule.smul_mem _ a hx.1, fun i => by simp [hx.2]⟩
  let L' := L.codRestrict (MatrixInvariantVectors H fun g => LinearMap.toMatrix b b (ρ g)) fun x => by
    simp only [L, LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun τ _ => (key τ (x τ)).1
  have inj : Function.Injective L' := (injective_iff_map_eq_zero _).2 fun x hx => funext fun τ => Subtype.ext
    ((tensorCoordinates b).injective (funext fun i => ext_of_component_eq fun δ => by
      rw [Pi.zero_apply, Submodule.coe_zero, map_zero, Pi.zero_apply, map_zero]
      have e : ∀ σ, cp δ (tensorCoordinates b (x σ).1 i) = cp δ (idem p f σ) * cp δ (tensorCoordinates b (x σ).1 i) := fun σ => by
        rw [← map_mul, (key σ (x σ)).2 i]
      rw [e]
      by_cases h : d δ + τ = 0
      · have h0 := congrArg (cp δ) (congrFun (congrArg Subtype.val hx) i)
        simp only [L', L, LinearMap.codRestrict_apply, LinearMap.sum_apply, Finset.sum_apply, map_sum] at h0
        rw [Finset.sum_eq_single τ (fun σ _ hσ => ?_) (fun h => absurd (Finset.mem_univ τ) h)] at h0
        · rw [← e]; simpa using h0
        · refine (e σ).trans ?_
          rw [component_idem R f0 d hdg, if_neg fun h' => hσ (add_left_cancel (h'.trans h.symm)), zero_mul]
      · rw [component_idem R f0 d hdg, if_neg h, zero_mul]))
  have := LinearMap.finrank_le_finrank_of_injective inj
  have hfd : ∀ τ, Module.Finite (Qp p) (deRhamInvariants f H ρ τ) := fun τ => by
    let k : deRhamInvariants f H ρ τ →ₗ[Qp p] MatrixInvariantVectors H (fun g => LinearMap.toMatrix b b (ρ g)) :=
      ((tensorCoordinates b).toLinearMap.comp (deRhamInvariants f H ρ τ).subtype).codRestrict _ fun z => (key τ z).1
    have hk : Function.Injective k := fun u v h => Subtype.ext ((tensorCoordinates b).injective (congrArg Subtype.val h))
    exact Module.Finite.of_injective k hk
  have hfr : ∀ τ, Module.Free (Qp p) (deRhamInvariants f H ρ τ) := fun τ =>
    @Module.Free.of_divisionRing (Qp p) (deRhamInvariants f H ρ τ) _ (deRhamInvariants f H ρ τ).addCommGroup _
  rw [Module.finrank_pi_fintype, Finset.sum_congr rfl fun τ _ => hd τ, Finset.sum_const, Finset.card_univ,
    ZMod.card, smul_eq_mul, ← mul_assoc, Nat.mul_div_cancel' (dvd_index R f0 hH).1,
    Module.finrank_eq_card_basis b, Fintype.card_fin] at this
  omega

end
end
end ArtinGaloisProofs.WeightLogAdditivity
