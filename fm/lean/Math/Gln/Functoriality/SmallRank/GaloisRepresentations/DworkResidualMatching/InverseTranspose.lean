import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.BrauerNesbittIrreducible
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.DecompositionAndGeometricGroups
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.Statement
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.ValuationExtensions.ResidueFieldAlgebraicallyClosed
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
noncomputable section
namespace DworkFamily.R
open PolarisedDeformation
namespace P
open DworkFamily.M.MonodromyDecompositionGroup
open DworkFamily.M.DworkMonodromyPermutation (tt_ne root_const)

def tI {n : ℕ} {K : Type} [Field K] : GL (Fin n) K →* GL (Fin n) K :=
  MonoidHom.mk' (fun A => ⟨A⁻¹.valᵀ, A.valᵀ, by rw [← Matrix.transpose_mul, ← Units.val_mul]; simp,
    by rw [← Matrix.transpose_mul, ← Units.val_mul]; simp⟩) (fun A B => by
    apply Units.ext
    show (A * B)⁻¹.valᵀ = A⁻¹.valᵀ * B⁻¹.valᵀ
    rw [mul_inv_rev, Units.val_mul, Matrix.transpose_mul])

def sm {n : ℕ} {K : Type} [Field K] (c : Kˣ) (A : GL (Fin n) K) : GL (Fin n) K where
  val := (c : K) • A.val
  inv := ((c⁻¹ : Kˣ) : K) • A⁻¹.val
  val_inv := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Units.val_mul]; simp
  inv_val := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Units.val_mul]; simp

lemma scalarMul_mul {n : ℕ} {K : Type} [Field K] (c d : Kˣ) (A B : GL (Fin n) K) :
    sm (c * d) (A * B) = sm c A * sm d B := by
  apply Units.ext
  show ((c * d : Kˣ) : K) • (A * B).val = ((c : K) • A.val) * ((d : K) • B.val)
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.val_mul, Units.val_mul]

lemma orth_or {n : ℕ} {K : Type} [Field K] (S : Set (Matrix (Fin n) (Fin n) K))
    (hI : ∀ W : Submodule K (Fin n → K), (∀ A ∈ S, ∀ v ∈ W, A *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (V : Submodule K (Fin n → K)) (hV : ∀ A ∈ S, ∀ v ∈ V, Aᵀ *ᵥ v ∈ V) : V = ⊥ ∨ V = ⊤ := by
  let W : Submodule K (Fin n → K) :=
    { carrier := {x | ∀ v ∈ V, x ⬝ᵥ v = 0}
      add_mem' := fun {a b} ha hb v hv => by rw [add_dotProduct, ha v hv, hb v hv, add_zero]
      zero_mem' := fun v _ => zero_dotProduct v
      smul_mem' := fun c x hx v hv => by rw [smul_dotProduct, hx v hv, smul_zero] }
  have hW : ∀ A ∈ S, ∀ x ∈ W, A *ᵥ x ∈ W := fun A hA x hx v hv => by
    have e : (A *ᵥ x) ⬝ᵥ v = x ⬝ᵥ (Aᵀ *ᵥ v) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [e]
    exact hx _ (hV A hA v hv)
  rcases hI W hW with h | h
  · right
    by_contra hne
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top V (lt_top_iff_ne_top.2 hne)
    let x : Fin n → K := fun i => f (Pi.single i 1)
    have hfx : ∀ v, f v = x ⬝ᵥ v := fun v => by
      rw [LinearMap.pi_apply_eq_sum_univ f v]
      simp only [dotProduct, smul_eq_mul, x]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm]
      congr 2
      funext j
      simp [Pi.single_apply, eq_comm]
    have hx : x ∈ W := fun v hv => by
      rw [← hfx]
      exact hf hv
    rw [h] at hx
    apply hf0
    ext v
    simp [hfx, (Submodule.mem_bot K).1 hx]
  · left
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    apply dotProduct_eq_zero_iff.1 ?_ 
    intro x
    have : x ∈ W := by rw [h]; trivial
    exact (dotProduct_comm _ _).trans (this v hv)

section
variable {N n u : ℕ}

lemma conj_g0 (hP : Par N n u) {h : GK} {σ : G} (ho : Over h σ) (hN : h tt ^ N = tt ^ N) {g : GK}
    (hg : ScalesParameterByRootOfUnity N n u g) : ScalesParameterByRootOfUnity N n u (h * g * h⁻¹) := by
  have hN0 : 0 < N := by have := hP.three; omega
  obtain ⟨σ', a, z, hσ', ha, hO, hz, ht⟩ := hg
  have h3 : (h tt / tt) ^ N = 1 := by rw [div_pow, hN, div_self (pow_ne_zero _ tt_ne)]
  obtain ⟨w, hw, hc⟩ := root_const hN0 h3
  have hw' : h tt = kc w * tt := by rw [← hc, div_mul_cancel₀ _ tt_ne]
  have hoi : Over h⁻¹ σ⁻¹ := fun x => by
    have e : σ (σ⁻¹ x) = x := σ.apply_symm_apply x
    conv_lhs => rw [← e, ← ho]
    exact inv_ap h _
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp [hN0.ne'] at hw
  obtain ⟨v, hvd⟩ : ∃ v, v = σ⁻¹ w⁻¹ := ⟨_, rfl⟩
  have hσv : σ v = w⁻¹ := hvd ▸ σ.apply_symm_apply _
  have hv : h⁻¹ tt = kc v * tt := by
    apply h.injective
    rw [ap_inv, map_mul, ho, hw', hσv, ← mul_assoc, ← constant_mul₂, inv_mul_cancel₀ hw0, constant_one₂, one_mul]
  have hvN : v ^ N = 1 := by rw [hvd, ← map_pow, inv_pow, hw, inv_one, map_one]
  refine ⟨σ * σ' * σ⁻¹, a, σ (σ' v * z * v⁻¹), fun x => ?_, ha, fun x hx => ?_, ?_, ?_⟩
  · show h (g (h⁻¹ (kc x))) = _
    rw [hoi, hσ', ho]
    rfl
  · have hy : (σ⁻¹ x) ^ N = 1 := by rw [← map_pow, hx, map_one]
    show σ (σ' (σ⁻¹ x)) = _
    rw [hO _ hy, map_pow]
    have e : σ (σ⁻¹ x) = x := σ.apply_symm_apply x
    rw [e]
  · rw [← map_pow, mul_pow, mul_pow, inv_pow, hvN, ← map_pow, hvN, hz]
    simp
  · show h (g (h⁻¹ tt)) = _
    rw [hv, map_mul, hσ', ht, map_mul, map_mul, ho, ho, hw', map_mul, map_mul, map_inv₀ σ v, hσv, inv_inv,
      constant_mul₂, constant_mul₂]
    ring

lemma n_le (hP : Par N n u) : n ≤ N := by
  have hN0 : 0 < N := by have := hP.three; omega
  have : NeZero N := ⟨hN0.ne'⟩
  have h1 : (u : ZMod N) ^ n = 1 := u_pow hP
  let v : (ZMod N)ˣ := Units.ofPowEqOne _ n h1 hP.np.ne_zero
  have h2 : orderOf v = n := by
    rw [← orderOf_units, Units.val_ofPowEqOne, hP.ord]
  rw [← h2]
  calc orderOf v ≤ Fintype.card (ZMod N)ˣ := orderOf_le_card_univ
    _ = N.totient := ZMod.card_units_eq_totient N
    _ ≤ N := Nat.totient_le N

end

theorem polarisation_matrix_of_irreducible (brauerNesbittIrreducibleCase_holds : C.BrauerNesbittIrreducibleCase) {N n u q : ℕ} [Fact q.Prime] {j : Qb →+* Ql q} {J : Jac q j}
    (F : Fam N n u q j J) (hP : Par N n u) (hq : q ≡ 1 [MOD N]) (hI : IrG F) : MatrixPolarisation F := by
  intro h σ a ho ha hO hN
  obtain ⟨lam, l1, l2, l3, l4⟩ := F.polG h σ a ho ha hO hN
  have hc : ∀ g, g ∈ G0 N n u hP → h * g * h⁻¹ ∈ G0 N n u hP := fun g hg => conj_g0 hP ho hN hg
  let R : ↥(G0 N n u hP) →* GL (Fin n) (kl q) := MonoidHom.mk' (fun g => F.rhob g.1)
    (fun a b => F.mul _ _ a.2 b.2)
  let ρ₂ : ↥(G0 N n u hP) →* GL (Fin n) (kl q) := MonoidHom.mk' (fun g => F.rhob (h * g.1 * h⁻¹))
    (fun a b => by
      have := F.mul _ _ (hc _ a.2) (hc _ b.2)
      rw [← this]
      congr 1
      show h * (a.1 * b.1) * h⁻¹ = _
      group)
  let ρ₁ : ↥(G0 N n u hP) →* GL (Fin n) (kl q) := MonoidHom.mk' (fun g => sm (lam g.1) (tI (R g)))
    (fun a b => by
      show sm (lam (a.1 * b.1)) (tI (R (a * b))) = _
      rw [l1 _ _ a.2 b.2, map_mul, map_mul, scalarMul_mul])
  have hAC : IsAlgClosed (kl q) := ValuationSubring.isAlgClosed_residueField _
  have hch : ringChar (kl q) = q := by
    have : CharP (kl q) q := AutomorphicRepresentationsGL.LB.char_kl
    exact ringChar.eq _ _
  have hqN : N < q := by
    have h2 := (Fact.out : q.Prime).two_le
    have hd : N ∣ q - 1 := (Nat.modEq_iff_dvd' (by omega)).1 hq.symm
    have := Nat.le_of_dvd (by omega) hd
    omega
  have h1v : ∀ x : ↥(G0 N n u hP), (ρ₁ x).val = ((lam x.1 : (kl q)ˣ) : kl q) • ((F.rhob x.1)⁻¹.val)ᵀ :=
    fun x => rfl
  obtain ⟨X, hX⟩ := brauerNesbittIrreducibleCase_holds (kl q) n _ ρ₁ ρ₂ (by rw [hch]; exact Or.inr (lt_of_le_of_lt (n_le hP) hqN))
    (fun x => by
      rw [h1v, Matrix.trace_smul, Matrix.trace_transpose, smul_eq_mul]
      exact (l4 x.1 x.2).symm)
    (fun V hV => by
      refine orth_or {A | ∃ g, Geo g ∧ A = (F.rhob g).val} ?_ V ?_
      · intro W hW
        exact hI W (fun g hg v hv => hW _ ⟨g, hg, rfl⟩ v hv)
      · rintro _ ⟨g, hg, rfl⟩ v hv
        let x : ↥(G0 N n u hP) := ⟨g, geo_g0 hP hg⟩
        have hR : (F.rhob (x⁻¹).1)⁻¹ = F.rhob g := by
          have := map_inv R x
          show (R x⁻¹)⁻¹ = R x
          rw [this, inv_inv]
        have e := hV x⁻¹ v hv
        rw [h1v, hR, Matrix.smul_mulVec] at e
        have := V.smul_mem (((lam (x⁻¹).1)⁻¹ : (kl q)ˣ) : kl q) e
        rwa [smul_smul, Units.inv_mul, one_smul] at this)
  refine ⟨lam, X, l1, l2, l3, fun g hg => ?_⟩
  have := congrArg Units.val (hX ⟨g, hg⟩)
  rw [Units.val_mul, Units.val_mul, h1v] at this
  show (ρ₂ ⟨g, hg⟩).val = _ 
  rw [this, Matrix.mul_smul, Matrix.smul_mul]

lemma irr_conj {n : ℕ} {K : Type} [Field K] (H : Subgroup G) (r : Rep n K) (Z : GL (Fin n) K) (hi : Irr H r) :
    Irr H (fun g => Z * r g * Z⁻¹) := by
  intro V hV
  have e1 : ∀ v, Z.val *ᵥ (Z⁻¹.val *ᵥ v) = v := fun v => by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul]; simp
  have e2 : ∀ v, Z⁻¹.val *ᵥ (Z.val *ᵥ v) = v := fun v => by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul]; simp
  have hinv : ∀ h ∈ H, ∀ v ∈ V.comap (Matrix.mulVecLin Z.val),
      (r h).val *ᵥ v ∈ V.comap (Matrix.mulVecLin Z.val) := fun h hh v hv => by
    have h2 : Z.val *ᵥ v ∈ V := hv
    have := hV h hh _ h2
    show Z.val *ᵥ ((r h).val *ᵥ v) ∈ V
    rw [Units.val_mul, Units.val_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Units.val_mul Z⁻¹ Z] at this
    simp only [inv_mul_cancel, Units.val_one, mul_one] at this
    rwa [Matrix.mulVec_mulVec]
  rcases hi _ hinv with h | h
  · left
    rw [eq_bot_iff]
    intro v hv
    have : Z⁻¹.val *ᵥ v ∈ V.comap (Matrix.mulVecLin Z.val) := by
      show Z.val *ᵥ (Z⁻¹.val *ᵥ v) ∈ V
      rwa [e1]
    rw [h, Submodule.mem_bot] at this
    rw [Submodule.mem_bot, ← e1 v, this, Matrix.mulVec_zero]
  · right
    rw [eq_top_iff]
    intro v _
    have : Z⁻¹.val *ᵥ v ∈ V.comap (Matrix.mulVecLin Z.val) := by rw [h]; trivial
    have h2 : Z.val *ᵥ (Z⁻¹.val *ᵥ v) ∈ V := this
    rwa [e1] at h2

lemma gl_aux {n : ℕ} {K : Type} [Field K] (Y Z B : GL (Fin n) K) (m : K) :
    Y.val * (m • B.val) * Y⁻¹.val =
      (Y * Z⁻¹).val * (m • (Z * B * Z⁻¹).val) * (Y * Z⁻¹)⁻¹.val := by
  have e : Y * Z⁻¹ * (Z * B * Z⁻¹) * (Y * Z⁻¹)⁻¹ = Y * B * Y⁻¹ := by group
  have e' := congrArg Units.val e
  simp only [Units.val_mul] at e'
  rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
  simp only [Units.val_mul]
  rw [e']

lemma sc_conj {n : ℕ} {K : Type} [Field K] (Z B : GL (Fin n) K) (a : K) (h : B.val = a • 1) :
    (Z * B * Z⁻¹).val = a • 1 := by
  rw [Units.val_mul, Units.val_mul, h, Matrix.mul_smul, Matrix.smul_mul, mul_one, ← Units.val_mul]
  simp

lemma commute_scalar_diagonal {n : ℕ} {K : Type} [Field K] (Z : GL (Fin n) K) (η : G → Kˣ) (g : G) :
    Z * TensorProductLifting.dg (fun _ => η) g = TensorProductLifting.dg (fun _ => η) g * Z := by
  apply Units.ext
  have : (TensorProductLifting.dg (fun _ : Fin n => η) g).val = (η g : K) • 1 := by
    ext i j
    simp [TensorProductLifting.dg, Matrix.diagonal_apply, Matrix.one_apply]
  rw [Units.val_mul, Units.val_mul, this, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]

lemma tw_conj {n : ℕ} {K : Type} [Field K] (Z : GL (Fin n) K) (r : Rep n K) (η : G → Kˣ) (g : G) :
    TensorProductLifting.tw (fun g => Z * r g * Z⁻¹) η g = Z * TensorProductLifting.tw r η g * Z⁻¹ := by
  show TensorProductLifting.dg (fun _ => η) g * (Z * r g * Z⁻¹) = Z * (TensorProductLifting.dg (fun _ => η) g * r g) * Z⁻¹
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← commute_scalar_diagonal]

end P

theorem prx : PolarisedRepConstruction := by
  intro L S n K _ ρ lam J cm hm hl hc hp hs
  let Γ₀ : Subgroup (FunctionFieldGaloisGroup (kp L)) := (Gal L).comap S.σ
  let f : FunctionFieldGaloisGroup (kp L) → Mat n K → Mat n K := fun h =>
    if h ∈ Γ₀ then C.inn (ρ h).val else C.out (J h).val
  have hf : ∀ a b, f (a * b) = f a ∘ f b := C.ad n K _ Γ₀ ρ lam J
    (fun a ha b hb => by
      have := cm.two _ (S.mem a) _ (S.mem b) ha hb
      rw [← map_mul] at this
      exact this)
    (fun a ha b hb => hm a b ha hb) (fun a ha b hb => hl a b ha hb)
    (fun s g hg => hc s g hg) (fun M hM => hs M (fun g hg => hM g hg)) (fun s hs g hg => hp s g hs hg)
  have h1 : (1 : FunctionFieldGaloisGroup (kp L)) ∈ Γ₀ := Γ₀.one_mem
  have hr1 : ρ 1 = 1 := by
    have := hm 1 1 h1 h1
    rw [mul_one] at this
    exact left_eq_mul.mp this
  have hf1 : f 1 = id := by
    funext M
    simp only [f, if_pos h1, hr1]
    simp [C.inn]
  have hinv : ∀ h x, f h⁻¹ (f h x) = x := fun h x => by
    have := congrFun (hf h⁻¹ h) x
    rw [inv_mul_cancel, hf1] at this
    exact this.symm
  have hinv' : ∀ h x, f h (f h⁻¹ x) = x := fun h x => by
    have := congrFun (hf h h⁻¹) x
    rw [mul_inv_cancel, hf1] at this
    exact this.symm
  let Ad : FunctionFieldGaloisGroup (kp L) →* Equiv.Perm (Mat n K) :=
    { toFun := fun h => ⟨f h, f h⁻¹, hinv h, hinv' h⟩
      map_one' := Equiv.ext (fun x => congrFun hf1 x)
      map_mul' := fun a b => Equiv.ext (fun x => congrFun (hf a b) x) }
  refine ⟨⟨ρ, lam, J, Ad, hm, hl, hc, hp, fun h hh => ?_, fun h hh => ?_⟩, rfl, rfl, rfl⟩
  · show f h = _
    exact if_pos hh
  · show f h = _
    exact if_neg hh

theorem polarisation_matrix_form : PolarisationMatrixForm := fun brauerNesbittIrreducibleCase_holds _ _ _ _ _ _ _ F hP hq hI => P.polarisation_matrix_of_irreducible brauerNesbittIrreducibleCase_holds F hP hq hI

theorem reductionToRationalPolarisation_holds₂ : ReductionToRationalPolarisation := by
  intro rat om res2 N n u p l _ _ jp jl Jp Jl Fp Fl L D c ρb hPar hpl hpN hlN hp1 hl1 hpn hp2 hG hFd hK0 hA
    hcm hc0 hDv hDl hRho hIrr hE hLoc hPl
  obtain ⟨Z, hOk, hJ⟩ := rat om N n p L ρb hPar.np hPar.n2 hpn hFd.1 hRho
  obtain ⟨Lp, τ, η, η', O⟩ := res2 N n u p l jp jl Jp Jl Fp Fl L D c (fun g => Z * ρb g * Z⁻¹) hJ hPar hpl hpN hlN
    hp1 hl1 hpn hp2 hG hFd hK0 hA hcm hc0 hDv hDl hOk (fun Q hQ => P.irr_conj _ _ Z (hIrr Q hQ))
    (fun Q hQ => by
      obtain ⟨e, he, h⟩ := hE Q hQ
      refine ⟨e, he, fun g hg => ?_⟩
      show (Z * ρb g * Z⁻¹) ^ e = 1
      rw [conj_pow, h g hg]
      simp)
    (fun Q hQ => by
      obtain ⟨Y, μ, h1, h2⟩ := hLoc Q hQ
      refine ⟨Y * Z⁻¹, μ, h1, fun g hg => ?_⟩
      rw [h2 g hg]
      exact P.gl_aux Y Z (ρb g) _)
    (fun Q hQ hl => by
      obtain ⟨h1, h2, h3⟩ := hPl Q hQ hl
      refine ⟨h1, h2, fun g hg => ?_⟩
      obtain ⟨⟨a, ha⟩, hb⟩ := h3 g hg
      exact ⟨⟨a, P.sc_conj Z _ a ha⟩, hb⟩)
  refine ⟨Lp, τ, η, η', { O with isoP := ?_ }⟩
  obtain ⟨X, hX⟩ := O.isoP
  refine ⟨X * Z, fun h hh => ?_⟩
  rw [hX h hh, P.tw_conj]
  group
end DworkFamily.R
