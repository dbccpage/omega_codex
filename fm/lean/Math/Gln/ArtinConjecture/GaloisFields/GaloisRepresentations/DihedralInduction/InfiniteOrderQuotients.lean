import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DihedralInduction.DihedralCosets

set_option autoImplicit false
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Rep)
noncomputable section
namespace ArtinGaloisProofs.F8E_8a
variable {B : Base} {D : Datum B} (A : F0 D)

def ps (g : AbsGaloisRat) : Ql B.p := (A.ψ g).val 0 0

def ev (η : A.Wax →* (Ql B.p)ˣ) (g : AbsGaloisRat) : Ql B.p := (A.psiEta η g).val 0 0

theorem ev_eq (η : A.Wax →* (Ql B.p)ˣ) (g : AbsGaloisRat) : ev A η g = ps A g * (η (A.xi g) : Ql B.p) := by
  simp [ev, ps, F0.psiEta, Units.val_mul, Matrix.mul_apply]

theorem ps_mul {u v : AbsGaloisRat} (hu : u ∈ Gal (D.kF ⊔ A.M)) (hv : v ∈ Gal (D.kF ⊔ A.M)) :
    ps A (u * v) = ps A u * ps A v := by
  simp [ps, A.rep.1 u hu v hv, Units.val_mul, Matrix.mul_apply]

theorem ps_ne (u : AbsGaloisRat) : ps A u ≠ 0 := by
  have h := Matrix.GeneralLinearGroup.det_ne_zero (A.ψ u)
  simpa [ps, Matrix.det_fin_one] using h

theorem ev_ne (η : A.Wax →* (Ql B.p)ˣ) (u : AbsGaloisRat) : ev A η u ≠ 0 := by
  rw [ev_eq]
  exact mul_ne_zero (ps_ne A u) (Units.ne_zero _)

theorem ev_mul (η : A.Wax →* (Ql B.p)ˣ) {u v : AbsGaloisRat} (hu : u ∈ Gal (D.kF ⊔ A.M)) (hv : v ∈ Gal (D.kF ⊔ A.M)) :
    ev A η (u * v) = ev A η u * ev A η v := by
  rw [ev_eq, ev_eq, ev_eq, ps_mul A hu hv, show A.xi (u * v) = A.xi u * A.xi v from
    congrArg Multiplicative.ofAdd (A.isW.hom u hu v hv), map_mul, Units.val_mul]
  ring

theorem eta_cont (η : A.Wax →* (Ql B.p)ˣ) (hη : IsOfFinOrder η) :
    Continuous fun y : Fin A.dW → ℤ_[B.p] => (η (Multiplicative.ofAdd y) : Ql B.p) := by
  obtain ⟨m, m0, hm⟩ := hη.exists_pow_eq_one
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_exists_open _).2 fun y => ?_)
  have mne : (m : ℤ_[B.p]) ≠ 0 := Nat.cast_ne_zero.2 m0.ne'
  refine ⟨{z | ∀ i, ‖z i - y i‖ < ‖(m : ℤ_[B.p])‖}, ?_, fun i => by simpa using mne, fun z hz => ?_⟩
  · rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt ((continuous_apply i).sub continuous_const).norm continuous_const
  have hu : ∀ i, ∃ u : ℤ_[B.p], z i - y i = (m : ℤ_[B.p]) * u := fun i => by
    refine ⟨⟨((z i - y i : ℤ_[B.p]) : ℚ_[B.p]) / ((m : ℤ_[B.p]) : ℚ_[B.p]), ?_⟩, PadicInt.ext ?_⟩
    · rw [norm_div]
      exact div_le_one_of_le₀ (hz i).le (norm_nonneg _)
    · have : ((m : ℤ_[B.p]) : ℚ_[B.p]) ≠ 0 := PadicInt.coe_ne_zero.2 mne
      change _ = ((m : ℤ_[B.p]) : ℚ_[B.p]) * _
      exact (mul_div_cancel₀ _ this).symm
  choose u hu using hu
  have : Multiplicative.ofAdd z = Multiplicative.ofAdd y * Multiplicative.ofAdd u ^ m := by
    rw [← ofAdd_nsmul, ← ofAdd_add]
    congr 1
    funext i
    rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, ← hu]
    ring
  simp only [this, map_mul, map_pow, ← MonoidHom.pow_apply, hm, MonoidHom.one_apply, mul_one]

theorem ev_cont (η : A.Wax →* (Ql B.p)ˣ) (hη : IsOfFinOrder η) :
    ContinuousOn (ev A η) (Gal (D.kF ⊔ A.M) : Set AbsGaloisRat) := by
  have h1 : ContinuousOn (ps A) (Gal (D.kF ⊔ A.M) : Set AbsGaloisRat) :=
    ((continuous_apply_apply (0 : Fin 1) (0 : Fin 1)).comp_continuousOn A.rep.2)
  have h2 := (eta_cont A η hη).comp_continuousOn A.isW.cont
  exact (h1.mul h2).congr fun g _ => ev_eq A η g

def emb (x : ZMod B.p) : Qb →+* Ql B.p := B.jp.comp (A.t ((ix A).symm x) : Qb →+* Qb)

def wv (x : ZMod B.p) : ℤ := -(A.w (emb A x))

theorem emb_E (x : ZMod B.p) {y : Qb} (hy : y ∈ B.E) : emb A x y = B.jp y :=
  congrArg B.jp ((IntermediateField.mem_fixingSubgroup_iff _ _).1 (A.cos.1 _) y (D.hEK hy))

theorem weight_conjugateCharacter (x : ZMod B.p) : HasHodgeTateWeight₂ (fun γ => cj A (ps A) x (DworkFamily.St.res B.jp γ)) (wv A x) := by
  refine wt_conj (k := D.kF ⊔ A.M) (ψ := A.ψ) B.jp (A.t ((ix A).symm x)) fun P hP hi => ⟨(A.crys P hP _ hi).1, ?_⟩
  have e := A.ht P hP _ hi (fun y hy => emb_E A x hy) 1
  exact e

theorem conjugateWeight_injective : Function.Injective (wv A) := by
  have hκ : (B.κ : ℤ) ≠ 0 := by have := B.hκ; omega
  have nd : (ArtinGalois.Data.stepWeights B.b B.κ).Nodup :=
    Multiset.Nodup.map (fun a b e => mul_right_cancel₀ hκ e) (Finset.nodup _)
  rw [← A.dist B.jp fun _ _ => rfl] at nd
  exact fun x y e => (ix A).symm.injective
    (Multiset.inj_on_of_nodup_map nd _ (Finset.mem_univ_val _) _ (Finset.mem_univ_val _) (neg_inj.1 e))

theorem not_torsion (η : A.Wax →* (Ql B.p)ˣ) (hη : IsOfFinOrder η) {K1 : Fld} [FiniteDimensional ℚ K1]
    (hK : D.kF ≤ K1) {σ : AbsGaloisRat} (hσ : σ ∈ Gal K1) (hc : A.cc σ = 1) (hω : A.ω σ = 1)
    (J : Finset (ZMod B.p)) (h0 : J.Nonempty) (h1 : J ≠ Finset.univ) (M : ℕ) (hM : 0 < M)
    (h : ∀ g ∈ G0 A K1, (∏ x ∈ J, cj A (ev A η) (x - 1) g) ^ M = (∏ x ∈ J, cj A (ev A η) x g) ^ M) : False := by
  have := A.finiteDimensional_Mt
  obtain ⟨m, m0, hm⟩ := hη.exists_pow_eq_one
  have hk : ∀ k : ℕ, ∀ g ∈ G0 A K1,
      (∏ x ∈ J, cj A (ev A η) (x - k) g) ^ M = (∏ x ∈ J, cj A (ev A η) x g) ^ M := by
    intro k
    induction k with
    | zero => intro g _; simp
    | succ k ih =>
      intro g hg
      have := ih _ (rot_mem A hK hσ hc hω hg)
      simp only [conjugateCharacter_conj_rotation A hK hσ hc hω (fun u hu v hv => ev_mul A η hu hv) (fun u _ => ev_ne A η u) hg] at this
      rw [h g hg] at this
      simpa [Nat.cast_succ, sub_sub] using this
  have hp : ∀ k : ℕ, ∀ g ∈ G0 A K1,
      (∏ x ∈ J, cj A (ps A) (x - k) g) ^ (M * m) = (∏ x ∈ J, cj A (ps A) x g) ^ (M * m) := by
    intro k g hg
    have := congrArg (· ^ m) (hk k g hg)
    simp only [← pow_mul, ← Finset.prod_pow] at this ⊢
    have e : ∀ u, ev A η u ^ (M * m) = ps A u ^ (M * m) := fun u => by
      rw [ev_eq, mul_pow, mul_comm M m, pow_mul (η (A.xi u) : Ql B.p), ← Units.val_pow_eq_pow_val,
        ← MonoidHom.pow_apply, hm]
      simp
    simpa only [cj, e] using this
  have eqw : ∀ k : ℕ, ∑ x ∈ J, wv A (x - k) = ∑ x ∈ J, wv A x := by
    intro k
    have a := (HasHodgeTateWeight₂.prod J fun x _ => weight_conjugateCharacter A (x - (k : ZMod B.p))).pow (M * m)
    have b := (HasHodgeTateWeight₂.prod J fun x _ => weight_conjugateCharacter A x).pow (M * m)
    refine mul_left_cancel₀ (Int.natCast_ne_zero.2 (Nat.mul_ne_zero hM.ne' m0.ne'))
      (HasHodgeTateWeight₂.unique a b (res_open B.jp (K1 ⊔ A.Mt)) (fun γ hγ => hp k _ hγ) fun γ _ =>
        pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun x _ => ps_ne A _))
  refine absurd (conjugateWeight_injective A (shift_sum (wv A) J h0 h1 _ (fun k => by
    simpa using eqw k.val) 0 1)) zero_ne_one

end ArtinGaloisProofs.F8E_8a
