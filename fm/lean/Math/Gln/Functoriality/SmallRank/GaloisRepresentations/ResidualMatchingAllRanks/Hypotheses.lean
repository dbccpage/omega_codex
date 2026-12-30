import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.Hypotheses
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.CurveStepStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.Statement
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.JacobiAndGaussSums
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Statement
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.ResidualMatchingAllRanks
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.Q

def DworkFamilySquareClass : Prop := ∀ (N n u p f l : ℕ) [Fact p.Prime] [Fact l.Prime] (jp : Qb →+* Ql p) (jl : Qb →+* Ql l)
  (Jp : Jac p jp) (Jl : Jac l jl) (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (L : Fld),
  IsDworkParameterAnyRank N n u → ¬ p ∣ N → ¬ n ∣ N → 0 < f → p ^ f ≡ 1 [MOD N] → n < p → BigMonodromyGoursatFq Fp Fl (p ^ f) →
  FiniteDimensional ℚ L → K0 N n u ≤ L → PolarisedDeformation.CM (PolarisedDeformation.kp L) L →
  (∀ s ∈ Gal (PolarisedDeformation.kp L), s ∉ Gal L → ∃ a, MemPowersMod N n u a ∧ ActsOnRootsOfUnityByPow N s (-a)) → FamSq Fp (p ^ f) L

def FermatFibreFormSquareDet {N n u p : ℕ} [Fact p.Prime] {jp : Qb →+* Ql p} {Jp : Jac p jp} (Fp : Fam N n u p jp Jp) (L : Fld)
    (c : Qb) (q : ℕ) : Prop :=
  ∀ s ∈ Gal (kp L), s ∉ Gal L → PolarisedDeformation.GreenbergWilesCohomology.Conj s → ∀ (Jm : GL (Fin n) (kl p)) (lam : G → (kl p)ˣ),
    (∀ g ∈ Gal L, (red (Fp.R c 0) (s * g * s⁻¹)).val =
      (lam g : kl p) • (Jm.val * ((red (Fp.R c 0) g)⁻¹.val)ᵀ * Jm⁻¹.val)) →
    Jm.valᵀ = Jm.val ∧ ∀ Z : GL (Fin n) (kl p),
      (∀ g ∈ Gal L, ∃ ν : (kl p)ˣ, C.Fix q ((ν : kl p) • (Z * red (Fp.R c 0) g * Z⁻¹).val)) →
      ∀ μ : (kl p)ˣ, C.Fix q ((μ : kl p) • (Z.val * Jm.val * Z.valᵀ)) →
        ∃ x : kl p, x ^ q = x ∧ x ^ 2 = ((μ : kl p) • (Z.val * Jm.val * Z.valᵀ)).det

def FermatFibreSquareDiscriminant : Prop := ∀ (N n u p f a : ℕ) [Fact p.Prime] (jp : Qb →+* Ql p) (Jp : Jac p jp)
  (Fp : Fam N n u p jp Jp) (L : Fld) (c : Qb), DworkFamily.FontaineMazurAllRanks.DworkParameterChoices N n u p f a → Even n → Fd L → K0 N n u ≤ L →
  (∀ s ∈ Gal (kp L), s ∉ Gal L → ∃ a, MemPowersMod N n u a ∧ ActsOnRootsOfUnityByPow N s (-a)) → c ∈ kp L → c ≠ 0 →
  FermatFibreFormSquareDet Fp L c (p ^ f)

def CMCyclotomicAbelianLemma : Prop := ∀ (N n u : ℕ) (L : Fld), IsDworkParameterAnyRank N n u → Fd L → K0 N n u ≤ L →
  ∀ s ∈ Gal (kp L), ∀ g ∈ Gal (kp L), s * g * s⁻¹ * g⁻¹ ∈ Gal (L ⊔ cyc N)

def CliffordCentralExtension : Prop := ∀ (l n c : ℕ) [Fact l.Prime] (L M : Fld) (R₁ R₂ : Rep n (Ol l)), 0 < n →
  GalOver (kp L) M → L ≤ M → FiniteDimensional ℚ M →
  (∀ s ∈ Gal (kp L), ∀ g ∈ Gal L, s * g * s⁻¹ * g⁻¹ ∈ Gal M) → (∃ s ∈ Gal (kp L), s ∉ Gal L) →
  IsRep (Gal L) R₁ → IsRep (Gal L) R₂ → Irr (Gal M) (gen R₁) → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal L) (gen R₂) →
  IsPolarisedOnTraces₂ c (kp L) L (eps l) (gen R₁) → IsPolarisedOnTraces₂ c (kp L) L (eps l) (gen R₂) →
  (∀ g ∈ Gal M, (gen R₁ g).val.charpoly = (gen R₂ g).val.charpoly) →
  ∃ η : G → (Ql l)ˣ, (∀ g ∈ Gal L, ∀ h ∈ Gal L, η (g * h) = η g * η h) ∧ (∀ g ∈ Gal M, η g = 1) ∧
    (∀ g ∈ Gal L, η g ^ 2 = 1) ∧
    ∀ g ∈ Gal L, (gen R₂ g).val.charpoly = ((η g : Ql l) • (gen R₁ g).val).charpoly

end DworkFamily.ResidualMatchingAllRanks
end
end
section

noncomputable section
namespace DworkFamily
def DworkPicardLefschetzHypothesis : Prop := DworkFamily.DworkPicardLefschetz.DworkFamilyPicardLefschetzUnipotent
def DiscHyp : Prop := DworkFamily.ResidualMatchingAllRanks.FermatFibreSquareDiscriminant
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DworkFamily.ResidualMatchingAllRanks.IrreducibleTwist
open AutomorphicRepresentationsGL.GaloisRepresentationBasics DworkFamily.BrauerNesbittSubgroup

variable {E : Type} [Field E] {n : ℕ} {S N : Subgroup G} {R₁ R₂ : Rep n E}

lemma schur [IsAlgClosed E] (hn : 0 < n) (irr : Irr N R₁) {A : Matrix (Fin n) (Fin n) E}
    (hA : ∀ m ∈ N, A * (R₁ m).val = (R₁ m).val * A) : ∃ a : E, A = a • (1 : Matrix (Fin n) (Fin n) E) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue A.mulVecLin
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have mem : ∀ w, w ∈ LinearMap.ker (A - μ • (1 : Matrix (Fin n) (Fin n) E)).mulVecLin ↔ A *ᵥ w = μ • w := by
    intro w
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      sub_eq_zero]
  refine ⟨μ, ?_⟩
  rcases irr (LinearMap.ker (A - μ • (1 : Matrix (Fin n) (Fin n) E)).mulVecLin) (fun m hm w hw => by
    rw [mem] at hw ⊢
    rw [Matrix.mulVec_mulVec, hA m hm, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_smul]) with e | e
  · refine absurd ?_ hv.2
    have : v ∈ LinearMap.ker (A - μ • (1 : Matrix (Fin n) (Fin n) E)).mulVecLin :=
      (mem v).2 (by simpa using hv.apply_eq_smul)
    rw [e] at this
    simpa using this
  · refine sub_eq_zero.1 (mat_eq_zero fun w => ?_)
    have : w ∈ LinearMap.ker (A - μ • (1 : Matrix (Fin n) (Fin n) E)).mulVecLin := e ▸ Submodule.mem_top
    simpa only [LinearMap.mem_ker, Matrix.mulVecLin_apply] using this

lemma irr_mono (hN : N ≤ S) (irr : Irr N R₁) : Irr S R₁ := fun V hV =>
  irr V fun m hm v hv => hV m (hN hm) v hv

def tw (χ : G → Eˣ) (R : Rep n E) : Rep n E := fun g =>
  ⟨(χ g : E) • (R g).val, ((χ g)⁻¹ : Eˣ).val • ((R g)⁻¹).val, by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; simp, by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; simp⟩

lemma tw_hom {χ : G → Eˣ} (h : IsHom S R₁) (hχ : ∀ a ∈ S, ∀ b ∈ S, χ (a * b) = χ a * χ b) :
    IsHom S (tw χ R₁) := fun a ha b hb => by
  apply Units.ext
  show (χ (a * b) : E) • (R₁ (a * b)).val = ((χ a : E) • (R₁ a).val) * ((χ b : E) • (R₁ b).val)
  rw [hχ a ha b hb, h a ha b hb, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.val_mul, Units.val_mul]

lemma tw_irr {χ : G → Eˣ} (irr : Irr S R₁) : Irr S (tw χ R₁) := fun V hV =>
  irr V fun g hg v hv => by
    have := V.smul_mem ((χ g)⁻¹ : Eˣ).val (hV g hg v hv)
    have e : (tw χ R₁ g).val = (χ g : E) • (R₁ g).val := rfl
    rw [e, Matrix.smul_mulVec, smul_smul] at this
    simpa using this

lemma self_twist [IsAlgClosed E] [CharZero E] (hn : 0 < n) (h₁ : IsHom S R₁) (hN : N ≤ S) (irr : Irr N R₁)
    {χ : G → Eˣ} (hχ : ∀ a ∈ S, ∀ b ∈ S, χ (a * b) = χ a * χ b) (χN : ∀ g ∈ N, χ g = 1)
    (tr : ∀ g ∈ S, (χ g : E) * (R₁ g).val.trace = (R₁ g).val.trace) : ∀ g ∈ S, χ g = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have iS := irr_mono hN irr
  obtain ⟨Y, hY⟩ := bn h₁ (tw_hom h₁ hχ) (complemented_of_irr iS) (complemented_of_irr (tw_irr iS)) fun g hg => by
    show _ = ((χ g : E) • (R₁ g).val).trace
    rw [Matrix.trace_smul, smul_eq_mul, tr g hg]
  obtain ⟨a, ha⟩ := schur hn irr (A := Y.val) fun m hm => by
    have := hY m (hN hm)
    have e : (tw χ R₁ m).val = (χ m : E) • (R₁ m).val := rfl
    rw [e, χN m hm] at this
    simpa using this
  have a0 : a ≠ 0 := fun e => Y.ne_zero (by rw [ha, e, zero_smul])
  intro g hg
  have := hY g hg
  have e : (tw χ R₁ g).val = (χ g : E) • (R₁ g).val := rfl
  rw [e, ha] at this
  simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul] at this
  have z : (a - (χ g : E) * a) • (R₁ g).val = 0 := by rw [sub_smul, this, mul_comm a, sub_self]
  rcases smul_eq_zero.1 z with z | z
  · apply Units.ext
    have : (1 - (χ g : E)) * a = 0 := by rw [sub_mul, one_mul]; exact z
    rcases mul_eq_zero.1 this with w | w
    · exact (sub_eq_zero.1 w).symm
    · exact absurd w a0
  · exact absurd z (R₁ g).ne_zero

theorem core [IsAlgClosed E] [CharZero E] (hn : 0 < n) (h₁ : IsHom S R₁) (h₂ : IsHom S R₂)
    (hN : N ≤ S) (nm : ∀ g ∈ S, ∀ u ∈ N, g * u * g⁻¹ ∈ N) (irr : Irr N R₁)
    (c₂ : IsCompletelyReducibleOn S R₂) (eN : ∀ g ∈ N, (R₁ g).val.trace = (R₂ g).val.trace) (s : G)
    (hs : ∀ g ∈ S, s * g * s⁻¹ * g⁻¹ ∈ N) (a : G → E)
    (p₁ : ∀ g ∈ S, a g * (R₁ (s * g * s⁻¹)).val.trace = (R₁ g⁻¹).val.trace)
    (p₂ : ∀ g ∈ S, a g * (R₂ (s * g * s⁻¹)).val.trace = (R₂ g⁻¹).val.trace) :
    ∃ η : G → Eˣ, (∀ g ∈ S, ∀ h ∈ S, η (g * h) = η g * η h) ∧ (∀ g ∈ N, η g = 1) ∧
      (∀ g ∈ S, η g ^ 2 = 1) ∧
      ∀ g ∈ S, (R₂ g).val.charpoly = ((η g : E) • (R₁ g).val).charpoly := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have k₁ : IsHom N R₁ := fun a ha b hb => h₁ a (hN ha) b (hN hb)
  have k₂ : IsHom N R₂ := fun a ha b hb => h₂ a (hN ha) b (hN hb)
  have iS := irr_mono hN irr
  obtain ⟨X, hX⟩ := bn k₁ k₂ (complemented_of_irr irr) (completelyReducible_of_normal h₂ hN nm c₂) eN
  have Xi : X.val * (X⁻¹).val = 1 := by simp
  have iX : (X⁻¹).val * X.val = 1 := by simp
  have XT : X.val ∈ Tw N R₁ R₂ := fun m hm => hX m hm
  have P : ∀ g, ∃ z : Eˣ, g ∈ S → IntertwinesUpToScalar₂ R₁ R₂ X.val g z := fun g => by
    by_cases hg : g ∈ S
    swap
    · exact ⟨1, fun h => absurd h hg⟩
    have T := tw_conj h₁ h₂ hN nm hg XT
    set Y := cj R₁ R₂ g X.val with hY
    have hYv : Y = (R₂ g).val * X.val * ((R₁ g)⁻¹).val := rfl
    obtain ⟨z, hz⟩ := schur hn irr (A := (X⁻¹).val * Y) fun m hm => by
      have x : (X⁻¹).val * (R₂ m).val = (R₁ m).val * (X⁻¹).val := by
        have := hX m hm
        calc (X⁻¹).val * (R₂ m).val = (X⁻¹).val * ((R₂ m).val * X.val) * (X⁻¹).val := by
              simp only [mul_assoc, Xi, mul_one]
          _ = _ := by rw [← this, ← mul_assoc, iX, one_mul]
      rw [mul_assoc, T m hm, ← mul_assoc, x, mul_assoc]
    have hz' : Y = z • X.val := by
      calc Y = X.val * ((X⁻¹).val * Y) := by rw [← mul_assoc, Xi, one_mul]
        _ = _ := by rw [hz]; simp
    have i₁ : ((R₁ g)⁻¹).val * (R₁ g).val = 1 := by simp
    have p : IntertwinesUpToScalar₂ R₁ R₂ X.val g z := by
      unfold IntertwinesUpToScalar₂
      rw [← Matrix.smul_mul, ← hz', hYv, mul_assoc _ _ (R₁ g).val, i₁, mul_one]
    have z0 : z ≠ 0 := fun e => by
      unfold IntertwinesUpToScalar₂ at p
      rw [e, zero_smul] at p
      have : X.val = 0 := by
        have i₂ : ((R₂ g)⁻¹).val * (R₂ g).val = 1 := by simp
        rw [← one_mul X.val, ← i₂, mul_assoc, p, mul_zero]
      exact X.ne_zero this
    exact ⟨Units.mk0 z z0, fun _ => p⟩
  choose η hη using P
  have mul : ∀ g ∈ S, ∀ h ∈ S, η (g * h) = η g * η h := fun g hg h hh => by
    apply Units.ext
    rw [Units.val_mul]
    exact (hη _ (S.mul_mem hg hh)).uniq X.ne_zero ((hη g hg).mul h₁ h₂ hg hh (hη h hh))
  have PN : ∀ m ∈ N, IntertwinesUpToScalar₂ R₁ R₂ X.val m 1 := fun m hm => by
    rw [IntertwinesUpToScalar₂, one_smul]; exact (hX m hm).symm
  have ηN : ∀ g ∈ N, η g = 1 := fun g hg => by
    apply Units.ext
    exact (hη g (hN hg)).uniq X.ne_zero (PN g hg)
  have inv : ∀ g ∈ S, η g⁻¹ = (η g)⁻¹ := fun g hg => by
    rw [eq_inv_iff_mul_eq_one, ← mul _ (inv_mem hg) _ hg, inv_mul_cancel]
    exact ηN 1 N.one_mem
  have ηs : ∀ g ∈ S, s * g * s⁻¹ ∈ S ∧ η (s * g * s⁻¹) = η g := fun g hg => by
    have hm := hs g hg
    have e : s * g * s⁻¹ = s * g * s⁻¹ * g⁻¹ * g := by group
    refine ⟨e ▸ S.mul_mem (hN hm) hg, ?_⟩
    rw [e, mul _ (hN hm) _ hg, ηN _ hm, one_mul]
  have sq : ∀ g ∈ S, ((η g ^ 2 : Eˣ) : E) * (R₁ g).val.trace = (R₁ g).val.trace := fun g hg => by
    have hi := inv_mem hg
    obtain ⟨m, e⟩ := ηs _ hi
    have T₁ := tr_of_P (u := X) (hη _ m)
    have T₂ := tr_of_P (u := X) (hη g hg)
    have A₁ := p₁ _ hi
    have A₂ := p₂ _ hi
    rw [inv_inv] at A₁ A₂
    rw [T₁, T₂, e, inv _ hg] at A₂
    have z0 : ((η g : Eˣ) : E) ≠ 0 := (η g).ne_zero
    have i : (((η g)⁻¹ : Eˣ) : E) * (η g : E) = 1 := by simp
    calc ((η g ^ 2 : Eˣ) : E) * (R₁ g).val.trace = (η g : E) * ((η g : E) * (R₁ g).val.trace) := by
          rw [Units.val_pow_eq_pow_val]; ring
      _ = (η g : E) * ((((η g)⁻¹ : Eˣ) : E) * (a g⁻¹ * (R₁ (s * g⁻¹ * s⁻¹)).val.trace)) := by
          rw [← A₂]; ring
      _ = (R₁ g).val.trace := by rw [A₁, ← mul_assoc, mul_comm (η g : E), i, one_mul]
  refine ⟨η, mul, ηN, self_twist hn h₁ hN irr (χ := fun g => η g ^ 2)
    (fun a ha b hb => by simp only [mul a ha b hb, mul_pow]) (fun g hg => by simp only [ηN g hg, one_pow]) sq,
    fun g hg => ?_⟩
  have e : (R₂ g).val = X.val * ((η g : E) • (R₁ g).val) * (X⁻¹).val := by
    have := hη g hg
    unfold IntertwinesUpToScalar₂ at this
    rw [Matrix.mul_smul, ← this, mul_assoc, Xi, mul_one]
  rw [e, Matrix.coe_units_inv, Matrix.charpoly_units_conj]

end DworkFamily.ResidualMatchingAllRanks.IrreducibleTwist
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DworkFamily.ResidualMatchingAllRanks
open PolarisedDeformation

theorem cliffordCentralExtension_holds : CliffordCentralExtension := by
  intro l n c _ L M R₁ R₂ hn gal hLM _ comm ⟨s, hs, hsL⟩ r₁ r₂ irr ss e₁ e₂ cp
  have hN : Gal M ≤ Gal L := Gal_anti hLM
  have hK : Gal L ≤ Gal (kp L) := Gal_anti inf_le_left
  exact IrreducibleTwist.core (E := Ql l) hn r₁.1.gen r₂.1.gen hN (fun g hg u hu => gal.2 g (hK hg) u hu) irr ss
    (fun g hg => by simp only [Matrix.trace_eq_neg_charpoly_nextCoeff, cp g hg]) s (comm s hs)
    (fun g => eps l g ^ c) (fun g hg => e₁ s hs hsL g hg) (fun g hg => e₂ s hs hsL g hg)

end DworkFamily.ResidualMatchingAllRanks

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.FontaineMazurAllRanks
open PolarisedDeformation DworkFamily DworkFamily.F

def SeedX : Prop := ∀ (N n u l : ℕ) [Fact l.Prime] (jl : Qb →+* Ql l) (ιl : Ql l ≃+* ℂ) (Jl : Jac l jl)
  (Fl : Fam N n u l jl Jl) (K : Fld) [NumberField K] (c : Qb) (χ : G → (Ol l)ˣ) (σ : Fin n → G),
  IsDworkParameterAnyRank N n u → ¬ l ∣ N → Fd K → K0 N n u ≤ K → c ∈ kp K → c ≠ 0 → IsRep (Gal K) (c1 χ) →
  (∀ s ∈ Gal (kp K), s ∉ Gal K → ∀ g ∈ Gal K,
    ((χ g : Ol l) : Ql l) * ((χ (s * g * s⁻¹) : Ol l) : Ql l) = eps l g ^ (N - n - 1)) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris n l K P (TensorProductLifting.tw (Fl.R c 0) χ) ∧
    PadicHodge.D.dR n l K P (TensorProductLifting.tw (Fl.R c 0) χ) (eta l n)) →
  (∀ i, σ i ∈ Gal K ∧ ActsOnRootsOfUnityByPow N (σ i) ((u : ZMod N) ^ i.val)) → (∀ i : Fin n, i.val = 0 → σ i = 1) →
  (∀ P : Ideal Zb, P.IsMaximal → Spl K P ∨ Ine P ⊓ Gal K ≤ Gal (K ⊔ cyc N)) →
  (∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram K P (TensorProductLifting.tw (Fl.R c 0) χ)) →
  Irr (Gal K) (gen (TensorProductLifting.tw (Fl.R c 0) χ)) →
  ∃ π : Cusp K (Fin n), W0 π ∧ AutomorphyLifting.E.IsAttachedHalfExponent π ιl (AutomorphyLifting.E.hf n) (TensorProductLifting.tw (Fl.R c 0) χ) ∧
    ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Sph π P

def TwistX : Prop := ∀ (l n : ℕ) [Fact l.Prime] (K M : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (π : Cusp K (Fin n))
  (R V : Rep n (Ol l)), 0 < n → Fd K → GalOver (kp K) M → K ≤ M → FiniteDimensional ℚ M →
  (∀ s ∈ Gal (kp K), ∀ g ∈ Gal K, s * g * s⁻¹ * g⁻¹ ∈ Gal M) → IsUnitaryConjSelfDual π → π.IsRegularAlgebraic → AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf n) R →
  AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R) → Pol (kp K) K (eps l) (gen R) → IsRep (Gal K) V → AutomorphyLifting.UnrAe K V → Irr (Gal K) (gen V) →
  Pol (kp K) K (eps l) (gen V) → (∀ g ∈ Gal M, (gen R g).val.charpoly = (gen V g).val.charpoly) →
  ∃ π' : Cusp K (Fin n), IsUnitaryConjSelfDual π' ∧ π'.IsRegularAlgebraic ∧ (∀ τ, π'.inf τ = π.inf τ) ∧ AutomorphyLifting.E.IsAttachedHalfExponent π' ι (AutomorphyLifting.E.hf n) V

def TwistM : Prop := ∀ (l n : ℕ) [Fact l.Prime] (K M : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (π : Cusp K (Fin n))
  (R V : Rep n (Ol l)), 0 < n → Fd K → GalOver (kp K) M → K ≤ M → FiniteDimensional ℚ M →
  (∀ s ∈ Gal (kp K), ∀ g ∈ Gal K, s * g * s⁻¹ * g⁻¹ ∈ Gal M) → IsUnitaryConjSelfDual π → π.IsRegularAlgebraic → AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf n) R →
  AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R) → Pol (kp K) K (eps l) (gen R) → IsRep (Gal K) V → AutomorphyLifting.UnrAe K V → Irr (Gal M) (gen V) →
  Pol (kp K) K (eps l) (gen V) → (∀ g ∈ Gal M, (gen R g).val.charpoly = (gen V g).val.charpoly) →
  ∃ π' : Cusp K (Fin n), IsUnitaryConjSelfDual π' ∧ π'.IsRegularAlgebraic ∧ (∀ τ, π'.inf τ = π.inf τ) ∧ AutomorphyLifting.E.IsAttachedHalfExponent π' ι (AutomorphyLifting.E.hf n) V

def PrimeSwitchWithHyp (X : ∀ (N n p : ℕ) [Fact p.Prime], Fld → Rep n (Ol p) → (G → (kl p)ˣ) → Prop) : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ Cp : ℕ, ∀ N : ℕ, ∃ C : ℕ, ∀ (u p l : ℕ) [Fact p.Prime] [Fact l.Prime]
  (jp : Qb →+* Ql p) (jl : Qb →+* Ql l) (ιp : Ql p ≃+* ℂ) (ιl : Ql l ≃+* ℂ) (Jp : Jac p jp) (Jl : Jac l jl)
  (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (L : Fld) [NumberField L] (c : Qb)
  (r : Rep n (Ol p)) (ψp : G → (Ol p)ˣ) (ψl : G → (Ol l)ˣ) (Lp : Fld) (τ : Qb)
  (η : G → (kl p)ˣ) (η' : G → (kl l)ˣ) (D₀ : Set (Ideal Zb)) (e : ℕ) (μ : HodgeTateWeightFamily p),
  Cp < p → PrimeSwitchInput N n u p l jp jl ιp ιl Jp Jl Fp Fl C L c r ψp ψl D₀ e μ →
  ResOut N L ∅ p l c Fp.R Fl.R (red (TensorProductLifting.tw r ψp)) Lp τ η η' →
  BigOut p l (Lp ⊔ L) r (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹) η η' →
  4 * (n * n) < (Gal (cyc p)).relIndex (Gal (Lp ⊔ L : Fld)) → X N n p (Lp ⊔ L) r η →
  ∃ (_ : NumberField (Lp ⊔ L : Fld)) (π : Cusp (Lp ⊔ L : Fld) (Fin n)), IsAutomorphicOfWeightAllRanks p n (Lp ⊔ L) ιp r μ π

def IrreducibleTwistOverCyclotomic (N n p : ℕ) [Fact p.Prime] (K : Fld) (r : Rep n (Ol p)) (η : G → (kl p)ˣ) : Prop :=
  Irr (Gal (K ⊔ cyc N)) (TensorProductLifting.tw (red r) η)

def PrimeSwitchIrreducibleOnCyclotomic : Prop := PrimeSwitchWithHyp IrreducibleTwistOverCyclotomic

end DworkFamily.FontaineMazurAllRanks
end
end
section

namespace DworkFamily.FontaineMazurAllRanks

theorem primeSwitchIrreducible_of_onCyclotomic (h : PrimeSwitchIrreducibleOnCyclotomic) : PrimeSwitchIrreducible := h

end DworkFamily.FontaineMazurAllRanks

end
