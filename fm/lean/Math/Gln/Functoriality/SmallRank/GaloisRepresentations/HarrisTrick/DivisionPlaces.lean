import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.TameCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.TensorIrreducible

open scoped Matrix Pointwise Classical
open Matrix CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

noncomputable section
namespace PolarisedDeformation
namespace hp
lemma kroneckerGLUnequalRank_mul₂ {A : Type} [CommRing A] {m m' : ℕ} (a a' : GL (Fin m) A) (b b' : GL (Fin m') A) :
    TameTaylorWilesSystems.kroneckerGLUnequalRank (a * a') (b * b') = TameTaylorWilesSystems.kroneckerGLUnequalRank a b * TameTaylorWilesSystems.kroneckerGLUnequalRank a' b' := by
  have : Matrix.GeneralLinearGroup.kronecker (a * a') (b * b') =
      Matrix.GeneralLinearGroup.kronecker a b * Matrix.GeneralLinearGroup.kronecker a' b' :=
    Units.ext (by simp [Matrix.GeneralLinearGroup.kronecker, Matrix.mul_kronecker_mul])
  simp only [TameTaylorWilesSystems.kroneckerGLUnequalRank, this, map_mul]

lemma kroneckerGLUnequalRank_one₂ {A : Type} [CommRing A] {m m' : ℕ} : TameTaylorWilesSystems.kroneckerGLUnequalRank (1 : GL (Fin m) A) (1 : GL (Fin m') A) = 1 := by
  have : Matrix.GeneralLinearGroup.kronecker (1 : GL (Fin m) A) (1 : GL (Fin m') A) = 1 :=
    Units.ext (by simp [Matrix.GeneralLinearGroup.kronecker, Matrix.one_kronecker_one])
  simp only [TameTaylorWilesSystems.kroneckerGLUnequalRank, this, map_one]

lemma kroneckerGLUnequalRank_pow₂ {A : Type} [CommRing A] {m m' : ℕ} (a : GL (Fin m) A) (b : GL (Fin m') A) (N : ℕ) :
    TameTaylorWilesSystems.kroneckerGLUnequalRank a b ^ N = TameTaylorWilesSystems.kroneckerGLUnequalRank (a ^ N) (b ^ N) := by
  induction N with
  | zero => simpa using kroneckerGLUnequalRank_one₂.symm
  | succ N ih => rw [pow_succ, pow_succ, pow_succ, kroneckerGLUnequalRank_mul₂, ih]
end hp

theorem H.shp : H.TensorShapeAtDivisionPlaces := by
  intro l n c e₀ _ L M Mt L₂ _ σ ι e w D θ W χ ρ P ϑ har fil dv hPD rρ nle tL tM cop oL oM hI
  have hP := dv.max P hPD
  haveI := hP
  have hl := dv.ne P hPD
  have fL : FiniteDimensional ℚ L := har.fdL.1.fd
  have finiteDimensional_Mt : Fd Mt := by
    rcases har.two with ⟨-, h⟩ | ⟨-, h⟩
    · rw [h]; exact har.fdM
    · exact h.2.1
  have fMt : FiniteDimensional ℚ Mt := finiteDimensional_Mt.1.fd
  have LMt : L ≤ Mt := by
    rcases har.two with ⟨-, h⟩ | ⟨-, h⟩
    · rw [h]; exact har.le
    · exact har.le.trans h.2.2.2.1
  obtain ⟨copM, inM⟩ := hp.coprime_and_inertialType_orbit_extension fL fMt hP LMt tL cop oL oM hI
  have MtL : loc Mt P ≤ loc L P := loc_mono LMt
  obtain ⟨irrρ, m, _, hm, ⟨-, fdk, -, ridx, X, ψ, dgψ, sepψ, -⟩, tor⟩ :=
    hp.tyC fMt hP (rρ.mono MtL) tM copM oM inM nle
  obtain ⟨p, hpp, hpP, Wd, tHom, tTor, tSep, col, tr, rix⟩ := hp.wd har fil hPD
  have hn : n ≠ 0 := by
    rintro rfl
    have : m = 0 := by simpa using hm
    exact NeZero.ne m this
  have ineq : Ine P ⊓ Gal Mt = Ine P ⊓ Gal (Mt ⊔ cyc m) := le_antisymm
    (fun g hg => ⟨hg.1, kf.inertia_le_gal_sup_cyclotomic fMt hP hn hm hg⟩) (fun g hg => ⟨hg.1, Gal_anti le_sup_left hg.2⟩)
  have kMt : loc (Mt ⊔ cyc m) P ≤ loc Mt P := loc_mono le_sup_left
  have rb : IsHom (loc L P) (red ρ) := rρ.1.red
  have Wh : IsHom (Gal L) (red W) := fil.rep.1.red
  have kpL : Gal L ≤ Gal (kp L) := Gal_anti inf_le_left
  have pl : p ≠ l := fun e => hl (by rw [← e]; exact hpP)
  have cp : e₀.Coprime p :=
    Nat.Coprime.coprime_dvd_right (kf.prime_dvd_residueCard fL hP hpp hpP) cop
  let t := hp.tO σ θ
  let u : Fin c → G → (kl l)ˣ := fun j g => Units.map (residue (Ol l)).toMonoidHom (t j g)
  have uval : ∀ j g, ((u j g : (kl l)ˣ) : kl l) = residue (Ol l) (t j g : Ol l) := fun _ _ => rfl
  have redD : ∀ g ∈ Gal Mt, (red W g).val = diagonal fun j => ((u j g : (kl l)ˣ) : kl l) := fun g hg => by
    show (W g).val.map _ = _
    rw [Wd g hg, TensorProductLifting.diagonalCharacters_val₂, diagonal_map (map_zero _)]
    rfl
  have upow : ∀ j, ∀ x ∈ Gal Mt, ∀ N : ℕ, u j (x ^ N) = u j x ^ N := fun j x hx N => by
    simp only [u, t]
    rw [(tHom j).pow hx N, map_pow]
  have uTor : ∀ j, ∀ x ∈ Ine P ⊓ Gal Mt, u j (x ^ p) = 1 := fun j x hx => by
    rw [upow j x hx.2]
    simp only [u, t]
    rw [← map_pow, tTor j x hx, map_one]
  have rbN : ∀ x ∈ Ine P ⊓ Gal Mt, red ρ (x ^ e₀) = 1 := fun x hx => by
    rw [rb.pow (MtL (LocalLiftingRing.mem_loc_of_mem_inertia_inf_gal hx)) e₀]
    show (Matrix.GeneralLinearGroup.map (residue (Ol l)) (ρ x)) ^ e₀ = 1
    rw [← map_pow, tor x hx, map_one]
  have sepN : ∀ i j, ∀ x ∈ Ine P ⊓ Gal Mt, t i x ≠ t j x → u i (x ^ e₀) ≠ u j (x ^ e₀) := fun i j x hx ne h => by
    rw [upow i x hx.2, upow j x hx.2] at h
    have a1 : (t i x ^ e₀) ^ p = 1 := by rw [← pow_mul, mul_comm, pow_mul, tTor i x hx, one_pow]
    have a2 : (t j x ^ e₀) ^ p = 1 := by rw [← pow_mul, mul_comm, pow_mul, tTor j x hx, one_pow]
    have ne2 : t i x ^ e₀ ≠ t j x ^ e₀ := fun e => ne (by
      have q1 : (t i x * (t j x)⁻¹) ^ e₀ = 1 := by rw [mul_pow, e, inv_pow, mul_inv_cancel]
      have q2 : (t i x * (t j x)⁻¹) ^ p = 1 := by rw [mul_pow, tTor i x hx, inv_pow, tTor j x hx, inv_one, mul_one]
      have q3 := pow_gcd_eq_one.2 ⟨q1, q2⟩
      rwa [cp.gcd_eq_one, pow_one, mul_inv_eq_one] at q3)
    refine ha.res_ne hpp pl a1 a2 ne2 ?_
    have := congrArg Units.val h
    simpa [u, map_pow] using this
  have mp : ∀ x ∈ Ine P ⊓ Gal Mt, ∀ N : ℕ, x ^ N ∈ Ine P ⊓ Gal Mt := fun x hx N => pow_mem hx N
  have irrW : Irr (loc L P) (red W) := hp.irr_sep (fun i j hij => by
      obtain ⟨x, hx, hne⟩ := tSep i j hij
      refine ⟨x, MtL (LocalLiftingRing.mem_loc_of_mem_inertia_inf_gal hx), fun b => ((u b x : (kl l)ˣ) : kl l), ?_, redD x hx.2⟩
      exact ha.res_ne hpp pl (tTor i x hx) (tTor j x hx) hne) tr
  have eqT : red (tn ρ W) = fun g => TameTaylorWilesSystems.kroneckerGLUnequalRank (red ρ g) (red W g) := funext (ha.red_tensor_eq_kroneckerGLUnequalRank ρ W)
  have irrT : Irr (loc L P) (red (tn ρ W)) := by
    rw [eqT]
    refine ha.irr_ind irrW (fun g hg j => col g hg.2 j) MtL
      (fun h hh i j hij => by rw [redD h hh.2, diagonal_apply_ne _ hij]) irrρ fun i j hij => ?_
    obtain ⟨x, hx, hne⟩ := tSep i j hij
    refine ⟨x ^ e₀, MtL (LocalLiftingRing.mem_loc_of_mem_inertia_inf_gal (mp x hx e₀)), rbN x hx, fun a b hab => ?_, ?_⟩
    · rw [redD _ (mp x hx e₀).2, diagonal_apply_ne _ hab]
    · rw [redD _ (mp x hx e₀).2, diagonal_apply_eq, diagonal_apply_eq]
      exact fun e => sepN i j x hx hne (Units.ext e)
  have lk : ∀ g ∈ loc (Mt ⊔ cyc m) P, g ∈ loc L P := fun g hg => MtL (kMt hg)
  have cjH : IsHom (loc L P) (LocalLiftingRing.cj X (red ρ)) := fun a a1 b b1 => by
    simp only [LocalLiftingRing.cj, rb a a1 b b1]; group
  have ψhom : ∀ i, IsHom (loc (Mt ⊔ cyc m) P) (ψ i) := fun i a a1 b b1 => by
    have h : TensorProductLifting.dg ψ (a * b) = TensorProductLifting.dg ψ a * TensorProductLifting.dg ψ b := by
      rw [← dgψ _ (mul_mem a1 b1), ← dgψ _ a1, ← dgψ _ b1]
      exact cjH a (lk a a1) b (lk b b1)
    have := congrArg (fun Z : GL (Fin n) (kl l) => Z.val i i) h
    simp only [Units.val_mul, TensorProductLifting.diagonalCharacters_val₂, diagonal_mul_diagonal, diagonal_apply_eq] at this
    exact Units.ext (by simpa using this)
  have ψone : ∀ i, ∀ x ∈ Ine P ⊓ Gal Mt, ψ i (x ^ e₀) = 1 := fun i x hx => by
    have hx' : x ^ e₀ ∈ loc (Mt ⊔ cyc m) P := LocalLiftingRing.mem_loc_of_mem_inertia_inf_gal (ineq.le (mp x hx e₀))
    have h : TensorProductLifting.dg ψ (x ^ e₀) = 1 := by
      rw [← dgψ _ hx']; simp [LocalLiftingRing.cj, rbN x hx]
    exact TensorProductLifting.diagonalCharacters_eq_one_iff.1 h i
  refine ⟨irrρ, irrT, Mt ⊔ cyc m, ⟨LMt.trans le_sup_left, fdk, ?_, ?_, TameTaylorWilesSystems.kroneckerGLUnequalRank X 1,
    fun x g => ψ ((ha.ee n c).symm x).1 g * u ((ha.ee n c).symm x).2 g, ?_, ?_, ?_⟩, ineq,
    kf.qv_sup_cyc_eq_qq_pow fMt hP hm, p, hpp, hpP, ?_⟩
  · intro g hg h hh
    obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hh
    obtain ⟨g1, g2⟩ := Subgroup.mem_inf.1 hg
    obtain ⟨h2a, h2b⟩ := mem_Gal_sup.1 h2
    refine Subgroup.mem_inf.2 ⟨mul_mem (mul_mem g1 h1) (inv_mem g1), mem_Gal_sup.2
      ⟨har.nor g (kpL g2) h h2a, ClassFieldsTheory.R.modCyclotomicChar_eq_one_iff.1 ?_⟩⟩
    rw [map_mul, map_mul, ClassFieldsTheory.R.modCyclotomicChar_eq_one_iff.2 h2b, mul_one, map_inv, mul_inv_cancel]
  · rw [← Subgroup.relIndex_mul_relIndex _ _ _ kMt MtL, ridx, rix]
  · intro g hg
    have gMt : g ∈ Gal Mt := (kMt hg).2
    have e1 : LocalLiftingRing.cj (TameTaylorWilesSystems.kroneckerGLUnequalRank X 1) (red (tn ρ W)) g = TameTaylorWilesSystems.kroneckerGLUnequalRank (LocalLiftingRing.cj X (red ρ) g) (red W g) := by
      show TameTaylorWilesSystems.kroneckerGLUnequalRank X 1 * red (tn ρ W) g * (TameTaylorWilesSystems.kroneckerGLUnequalRank X 1)⁻¹ = _
      rw [ha.red_tensor_eq_kroneckerGLUnequalRank, ha.kroneckerGLUnequalRank_conj, one_mul, inv_one, mul_one]
      rfl
    refine Units.ext ?_
    rw [e1, ha.kroneckerGLUnequalRank_diagonal (c := fun a => ((ψ a g : (kl l)ˣ) : kl l)) (by rw [dgψ g hg, TensorProductLifting.diagonalCharacters_val₂]) (redD g gMt),
      TensorProductLifting.diagonalCharacters_val₂]
    congr 1
  · intro x y hxy
    by_cases hb : ((ha.ee n c).symm x).2 = ((ha.ee n c).symm y).2
    · have hab : ((ha.ee n c).symm x).1 ≠ ((ha.ee n c).symm y).1 := fun h =>
        hxy ((ha.ee n c).symm.injective (Prod.ext h hb))
      obtain ⟨g, hg, hne⟩ := sepψ _ _ hab
      have gM := ineq.ge hg
      refine ⟨g ^ p, pow_mem hg p, ?_⟩
      simp only []
      rw [uTor _ g gM, uTor _ g gM, mul_one, mul_one, (ψhom _).pow (LocalLiftingRing.mem_loc_of_mem_inertia_inf_gal hg) p,
        (ψhom _).pow (LocalLiftingRing.mem_loc_of_mem_inertia_inf_gal hg) p]
      intro e
      have te : ∀ i, ψ i g ^ e₀ = 1 := fun i => by
        rw [← (ψhom i).pow (LocalLiftingRing.mem_loc_of_mem_inertia_inf_gal hg) e₀]; exact ψone i g gM
      have q1 : (ψ ((ha.ee n c).symm x).1 g * (ψ ((ha.ee n c).symm y).1 g)⁻¹) ^ p = 1 := by
        rw [mul_pow, e, inv_pow, mul_inv_cancel]
      have q2 : (ψ ((ha.ee n c).symm x).1 g * (ψ ((ha.ee n c).symm y).1 g)⁻¹) ^ e₀ = 1 := by
        rw [mul_pow, te, inv_pow, te, inv_one, mul_one]
      have q3 := pow_gcd_eq_one.2 ⟨q2, q1⟩
      rw [cp.gcd_eq_one, pow_one, mul_inv_eq_one] at q3
      exact hne q3
    · obtain ⟨x0, hx0, hne⟩ := tSep _ _ hb
      refine ⟨x0 ^ e₀, ineq.le (mp x0 hx0 e₀), ?_⟩
      simp only []
      rw [ψone _ x0 hx0, ψone _ x0 hx0, one_mul, one_mul]
      exact sepN _ _ x0 hx0 hne
  · intro i j
    have hT : IsHom (loc L P) (LocalLiftingRing.cj (TameTaylorWilesSystems.kroneckerGLUnequalRank X 1) (red (tn ρ W))) := fun a a1 b b1 => by
      have : red (tn ρ W) (a * b) = red (tn ρ W) a * red (tn ρ W) b := by
        rw [ha.red_tensor_eq_kroneckerGLUnequalRank, ha.red_tensor_eq_kroneckerGLUnequalRank, ha.red_tensor_eq_kroneckerGLUnequalRank, rb a a1 b b1, Wh a a1.2 b b1.2, ha.kroneckerGLUnequalRank_mul]
      simp only [LocalLiftingRing.cj, this]; group
    exact hp.irr_ent hT (irrT.iso ⟨TameTaylorWilesSystems.kroneckerGLUnequalRank X 1, fun g _ => rfl⟩) i j
  · intro g hg
    have gM := ineq.ge hg
    show TameTaylorWilesSystems.kroneckerGLUnequalRank (ρ g) (W g) ^ (e₀ * p) = 1
    have a1 : ρ g ^ (e₀ * p) = 1 := by rw [pow_mul, tor g gM, one_pow]
    have a2 : W g ^ (e₀ * p) = 1 := by
      have : W g ^ p = 1 := by
        rw [Wd g gM.2]
        refine Units.ext ?_
        rw [Units.val_pow_eq_pow_val, TensorProductLifting.diagonalCharacters_val₂, diagonal_pow, Units.val_one, ← diagonal_one]
        congr 1
        funext j
        rw [Pi.pow_apply, ← Units.val_pow_eq_pow_val, tTor j g gM, Units.val_one]
      rw [mul_comm, pow_mul, this, one_pow]
    rw [hp.kroneckerGLUnequalRank_pow₂, a1, a2, hp.kroneckerGLUnequalRank_one₂]
end PolarisedDeformation
