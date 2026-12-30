import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonLemma.Defs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.UniformPrimes.FrobeniusDensity
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.UniformPrimes.LargerLevel
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.UniformPrimes.FiniteForcing
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.UniformPrimes.ConjugationInvariance
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.NewtonLifting
open ArtinSoluble ArtinSoluble.L ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {R : Type} [CommRing R]

def lvl (J : Ideal R) (N : ℕ) : Ideal R := J ⊔ Ring.jacobson R ^ N

def slB (n : ℕ) (𝔟 I : Ideal R) : Submodule R (Mat n (R ⧸ I)) where
  carrier := {m | (∀ i k, m i k ∈ 𝔟.map (Ideal.Quotient.mk I)) ∧ m.trace = 0}
  add_mem' := fun ha hb => ⟨fun i k => by simpa using add_mem (ha.1 i k) (hb.1 i k), by simp [Matrix.trace_add, ha.2, hb.2]⟩
  zero_mem' := ⟨fun i k => by simp, by simp⟩
  smul_mem' := fun c m hm => ⟨fun i k => by
      simpa [Algebra.smul_def] using Ideal.mul_mem_left _ (algebraMap R (R ⧸ I) c) (hm.1 i k),
    by simp [Matrix.trace_smul, hm.2]⟩

structure IsAdm {G : Type} [Group G] (I₁ 𝔟 J : Ideal R) (ρ : G → Mat n R) : Prop where
  le : I₁ * 𝔟 ≤ J
  one : MatrixCongruent I₁ (ρ 1) 1
  mul : ∀ g h, MatrixCongruent I₁ (ρ (g * h)) (ρ g * ρ h)

theorem red_mul_eq_zero {I₁ 𝔟 I : Ideal R} (hle : I₁ * 𝔟 ≤ I) {a : Mat n R} (ha : MIn I₁ a) {m : Mat n (R ⧸ I)}
    (hm : ∀ i k, m i k ∈ 𝔟.map (Ideal.Quotient.mk I)) : red I a * m = 0 := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.zero_apply, red, Matrix.map_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  obtain ⟨b, hb, e⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 (hm j k)
  rw [← e, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact hle (Ideal.mul_mem_mul (ha i j) hb)

theorem mul_red_eq_zero {I₁ 𝔟 I : Ideal R} (hle : I₁ * 𝔟 ≤ I) {a : Mat n R} (ha : MIn I₁ a) {m : Mat n (R ⧸ I)}
    (hm : ∀ i k, m i k ∈ 𝔟.map (Ideal.Quotient.mk I)) : m * red I a = 0 := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.zero_apply, red, Matrix.map_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  obtain ⟨b, hb, e⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 (hm i j)
  rw [← e, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, mul_comm]
  exact hle (Ideal.mul_mem_mul (ha j k) hb)

def EntriesInIdealImage (𝔟 : Ideal R) {I : Ideal R} (m : Mat n (R ⧸ I)) : Prop := ∀ i k, m i k ∈ 𝔟.map (Ideal.Quotient.mk I)

theorem EntriesInIdealImage.mul_left {𝔟 I : Ideal R} {m : Mat n (R ⧸ I)} (hm : EntriesInIdealImage 𝔟 m) (a : Mat n (R ⧸ I)) : EntriesInIdealImage 𝔟 (a * m) :=
  fun i k => by rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hm j k)

theorem EntriesInIdealImage.mul_right {𝔟 I : Ideal R} {m : Mat n (R ⧸ I)} (hm : EntriesInIdealImage 𝔟 m) (a : Mat n (R ⧸ I)) : EntriesInIdealImage 𝔟 (m * a) :=
  fun i k => by rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (hm i j)

theorem red_sub (I : Ideal R) (x y : Mat n R) : red I (x - y) = red I x - red I y := by
  ext i k; simp [red]

theorem red_mul (I : Ideal R) (x y : Mat n R) : red I (x * y) = red I x * red I y := by
  simp only [red]; exact (Matrix.map_mul (f := Ideal.Quotient.mk I)).trans rfl

theorem red_one (I : Ideal R) : red I (1 : Mat n R) = 1 := by
  simp only [red]; exact Matrix.map_one _ (map_zero _) (map_one _)

theorem MatrixCongruent.red_mul {I₁ 𝔟 I : Ideal R} (hle : I₁ * 𝔟 ≤ I) {x y : Mat n R} (h : MatrixCongruent I₁ x y) {m : Mat n (R ⧸ I)}
    (hm : EntriesInIdealImage 𝔟 m) : red I x * m = red I y * m := by
  have : red I (x - y) * m = 0 := red_mul_eq_zero hle (fun i k => by simpa using h i k) hm
  rwa [red_sub, sub_mul, sub_eq_zero] at this

theorem MatrixCongruent.mul_red {I₁ 𝔟 I : Ideal R} (hle : I₁ * 𝔟 ≤ I) {x y : Mat n R} (h : MatrixCongruent I₁ x y) {m : Mat n (R ⧸ I)}
    (hm : EntriesInIdealImage 𝔟 m) : m * red I x = m * red I y := by
  have : m * red I (x - y) = 0 := mul_red_eq_zero hle (fun i k => by simpa using h i k) hm
  rwa [red_sub, mul_sub, sub_eq_zero] at this

def twoSidedMulLinearMap (I : Ideal R) (a b : Mat n (R ⧸ I)) : Mat n (R ⧸ I) →ₗ[R] Mat n (R ⧸ I) where
  toFun m := a * m * b
  map_add' x y := by simp [mul_add, add_mul]
  map_smul' c m := by simp

section
variable {G : Type} [Group G] {I₁ 𝔟 J : Ideal R} {ρ : G → Mat n R}

theorem IsAdm.le_lvl (h : IsAdm I₁ 𝔟 J ρ) (N : ℕ) : I₁ * 𝔟 ≤ lvl J N := h.le.trans le_sup_left

theorem IsAdm.inv_mul (h : IsAdm I₁ 𝔟 J ρ) (g : G) : MatrixCongruent I₁ (ρ g⁻¹ * ρ g) 1 := fun i k => by
  have := sub_mem (h.one i k) (by simpa [inv_mul_cancel] using h.mul g⁻¹ g i k)
  simpa using this

theorem IsAdm.maps (h : IsAdm I₁ 𝔟 J ρ) (N : ℕ) (g : G) {m : Mat n (R ⧸ lvl J N)} (hm : m ∈ slB n 𝔟 (lvl J N)) :
    twoSidedMulLinearMap (lvl J N) (red _ (ρ g)) (red _ (ρ g⁻¹)) m ∈ slB n 𝔟 (lvl J N) := by
  have hb : EntriesInIdealImage 𝔟 m := hm.1
  refine ⟨(hb.mul_left _).mul_right _, ?_⟩
  show (red _ (ρ g) * m * red _ (ρ g⁻¹)).trace = 0
  rw [Matrix.trace_mul_cycle, ← red_mul, (h.inv_mul g).red_mul (h.le_lvl N) hb, red_one, one_mul]
  exact hm.2

def adL (h : IsAdm I₁ 𝔟 J ρ) (N : ℕ) (g : G) : slB n 𝔟 (lvl J N) →ₗ[R] slB n 𝔟 (lvl J N) :=
  LinearMap.restrict (twoSidedMulLinearMap (lvl J N) (red _ (ρ g)) (red _ (ρ g⁻¹))) fun _ hm => h.maps N g hm

theorem adjointLinear_val (h : IsAdm I₁ 𝔟 J ρ) (N : ℕ) (g : G) (m : slB n 𝔟 (lvl J N)) :
    ((adL h N g m : slB n 𝔟 (lvl J N)) : Mat n (R ⧸ lvl J N)) =
      red _ (ρ g) * (m : Mat n (R ⧸ lvl J N)) * red _ (ρ g⁻¹) := rfl

theorem adjointLinear_one (h : IsAdm I₁ 𝔟 J ρ) (N : ℕ) : adL h N 1 = 1 := by
  refine LinearMap.ext fun m => Subtype.ext ?_
  have hm : EntriesInIdealImage 𝔟 (m : Mat n (R ⧸ lvl J N)) := m.2.1
  rw [adjointLinear_val, inv_one, h.one.red_mul (h.le_lvl N) hm, red_one, one_mul,
    h.one.mul_red (h.le_lvl N) hm, red_one, mul_one]
  rfl

theorem adjointLinear_mul (h : IsAdm I₁ 𝔟 J ρ) (N : ℕ) (g g' : G) : adL h N (g * g') = adL h N g * adL h N g' := by
  refine LinearMap.ext fun m => Subtype.ext ?_
  have hm : EntriesInIdealImage 𝔟 (m : Mat n (R ⧸ lvl J N)) := m.2.1
  rw [Module.End.mul_apply, adjointLinear_val, adjointLinear_val, adjointLinear_val, (h.mul g g').red_mul (h.le_lvl N) hm, red_mul, mul_inv_rev,
    (h.mul g'⁻¹ g⁻¹).mul_red (h.le_lvl N) (hm.mul_left _), red_mul]
  simp only [mul_assoc]

def adB (h : IsAdm I₁ 𝔟 J ρ) (N : ℕ) : Representation R G (slB n 𝔟 (lvl J N)) where
  toFun := adL h N
  map_one' := adjointLinear_one h N
  map_mul' := adjointLinear_mul h N

theorem adjointAction_apply (h : IsAdm I₁ 𝔟 J ρ) (N : ℕ) (g : G) (m : slB n 𝔟 (lvl J N)) :
    ((adB h N g m : slB n 𝔟 (lvl J N)) : Mat n (R ⧸ lvl J N)) =
      red _ (ρ g) * (m : Mat n (R ⧸ lvl J N)) * red _ (ρ g⁻¹) := rfl
end

def Mult (𝔟 I : Ideal R) (x : Mat n R) (m : Mat n (R ⧸ I)) : Prop :=
  ∃ l ∈ 𝔟, ∃ s : R ⧸ I, m = red I (l • x) + s • (1 : Mat n (R ⧸ I))

theorem uniform_primes {D : Setting p} (A : D.Cls) [CA.IsCNL R]
    [Finite (IsLocalRing.ResidueField R)] (hp : ¬ IsUnit (p : R)) (hN : ¬ p ∣ n + 1) {I₁ 𝔟 J : Ideal R} (S : A.Level)
    {ρ : D.K.G → Mat n R} (hρ : IsAdm I₁ 𝔟 J ρ) (cont : IsCont R ρ)
    (unr : ∀ g ∈ inertiaOff D.K.G S.1.set, MatrixCongruent I₁ (ρ g) 1) :
    ∃ T : A.Level, S ≤ T ∧ (∀ w ∈ T.1.primes \ S.1.primes, Fresh w S.1) ∧
      ∀ (N a : ℕ) (ρ' : Representation ℤ D.K.G (slB n 𝔟 (lvl J N) →+ ZMod (p ^ a))),
        Dual.IsDual (adB hρ N) ρ' AddMonoidHom.eval → ∀ y ∈ Dual.Z1S ρ' S.1.set,
        (∀ w ∈ T.1.primes \ S.1.primes, ∀ m : slB n 𝔟 (lvl J N),
          Mult 𝔟 (lvl J N) (ρ (frob w)) (m : Mat n (R ⧸ lvl J N)) → y (frob w) m = 0) →
        ∀ g : D.K.G, (g : 𝔾 p) ∈ D.Γ → ∀ m : slB n 𝔟 (lvl J N),
          Mult 𝔟 (lvl J N) (ρ g) (m : Mat n (R ⧸ lvl J N)) → y g m = 0 := by
  classical
  have hρ' : ArtinAllFieldsProofs.UniformLevel.IsAdm I₁ 𝔟 J ρ := ⟨hρ.le, hρ.one, hρ.mul⟩
  obtain ⟨W, hWf, hWA, hforce⟩ := ArtinAllFieldsProofs.UniformLevel.exists_forcing A hp hN S hρ' cont unr
  obtain ⟨T, hST, hfresh, hWT⟩ := ArtinAllFieldsProofs.UniformLevel.exists_level S W hWf hWA
  refine ⟨T, hST, hfresh, ?_⟩
  intro N a ρ' hd y hy hyT
  have hd' : Dual.IsDual (ArtinAllFieldsProofs.UniformLevel.adB hρ' N) ρ' AddMonoidHom.eval := hd
  have hZ1 : y ∈ DiscreteCohomology.Z1 ρ' ⊤ := hy.1
  have hW : ∀ w ∈ W, ∀ φ : D.K.G, Place.IsFrob D.K.G w φ → ArtinAllFieldsProofs.UniformLevel.Good 𝔟 J N a ρ y φ := by
    intro w hw φ hφ
    obtain ⟨v, hv, h, hvh⟩ := hWT w hw
    have hwS : w ∉ S.1.set := (hWA hw).2
    have hvS : v.place ∉ S.1.set := by
      intro hmem
      exact (Finset.mem_sdiff.1 hv).2 ((Fld.Lev.mem_primes _).2 ((Fld.Lev.mem_set _).1 hmem))
    have hfv : Place.IsFrob D.K.G v.place (frob v) := by
      obtain ⟨φ₀, hφ₀⟩ := Place.exists_isFrob D.K.K v.place
      exact Classical.epsilon_spec (p := fun g : D.K.G => Place.IsFrob D.K.G v.place (g : 𝔾 p)) ⟨⟨φ₀, hφ₀.1⟩, hφ₀⟩
    have h2 : Place.IsFrob D.K.G v.place ((h * φ * h⁻¹ : D.K.G) : 𝔾 p) := by
      rw [hvh]; simpa using hφ.smul h.2
    have hi := (h2.isFrob_iff).1 hfv
    set i : D.K.G := (h * φ * h⁻¹)⁻¹ * frob v with hi_def
    have hfi : frob v = (h * φ * h⁻¹) * i := by rw [hi_def]; group
    have hiI : ((i : D.K.G) : 𝔾 p) ∈ v.place.I := by simpa [hi_def] using hi.1
    have hρi : MatrixCongruent I₁ (ρ i) 1 := unr i ⟨v.place, hvS, hiI⟩
    have hgv : ArtinAllFieldsProofs.UniformLevel.Good 𝔟 J N a ρ y (frob v) := fun m hm => hyT v hv m hm
    rw [hfi, ArtinAllFieldsProofs.UniformLevel.good_mul_inertia hρ' hy hvS _ i hiI hρi] at hgv
    have hφΓ : (φ : 𝔾 p) ∈ D.Γ := (A.split w (hWA hw).1) hφ.mem_D
    have heps : eps p (φ : 𝔾 p) = 1 := (Subgroup.mem_inf.1 hφΓ).2
    exact (ArtinAllFieldsProofs.UniformLevel.good_conj hρ' hd' hZ1 h φ heps).1 hgv
  have hall := hforce N a ρ' hd' y hy hW
  have hchar : (Place.char '' S.1.set).Finite := S.1.isLevel.toIsPrimeSet.finite
  intro g hg m hm
  exact ArtinAllFieldsProofs.UniformLevel.dense_frob A hchar (ArtinAllFieldsProofs.UniformLevel.Good 𝔟 J N a ρ y) (ArtinAllFieldsProofs.UniformLevel.good_locConst hρ' cont hZ1)
    (fun w hw hwS φ hφ => hall w ⟨hw, hwS⟩ φ hφ) g hg m hm

end ArtinAllFieldsProofs.NewtonLifting
