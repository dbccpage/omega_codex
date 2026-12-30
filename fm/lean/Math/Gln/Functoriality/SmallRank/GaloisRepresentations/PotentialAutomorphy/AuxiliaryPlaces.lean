import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.SolubleField
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.Statement
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open EllipticTateModule (IsOpenKernelHom IsComplexConjugation₄ IsValuationRingOf SplC)
open DworkFamily (K0 Jac ActsOnRootsOfUnityByPow)
open DworkFamily.M (HasFrobeniusFixedEntries)
set_option linter.unusedSectionVars false
noncomputable section
open TotallyRealModularity.G (HasLargeImage₂ LargeResidualData ek em)
open TotallyRealModularity.D.p
open EllipticTateModule.TeichmullerQuadraticTwisting (nat_smul_mem off_smul)
open TotallyRealModularity.SolubleFieldChebotarev (max_smul cc_conj dec_smul inertia_smul_le_of_galois)
namespace TotallyRealModularity.D.q
variable {N : ℕ}

theorem nC (N : ℕ) : (Gal (cyc N)).Normal := ⟨fun n hn x => PolarisedDeformation.hf.normal_cyclotomicField N x n hn⟩

theorem discr_cyc {Z : Fld} [NumberField Z] (h0 : 0 < N) (h : Z ≤ cyc N) : (discr Z).natAbs ∣ N ^ N.totient := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb N
  have hc : IsCyclotomicExtension {N} ℚ (IntermediateField.adjoin ℚ {ζ} : Fld) :=
    hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have le : Z ≤ IntermediateField.adjoin ℚ {ζ} := h.trans (IntermediateField.adjoin_le_iff.2 fun z hz => by
    obtain ⟨m, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
    exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ ζ) m)
  have := IsCyclotomicExtension.numberField {N} ℚ (IntermediateField.adjoin ℚ {ζ})
  let _ := (IntermediateField.inclusion le).toAlgebra
  refine (Int.natAbs_dvd_natAbs.2 (discr_dvd_discr Z (IntermediateField.adjoin ℚ {ζ}))).trans ?_
  rw [IsCyclotomicExtension.Rat.natAbs_discr N]
  exact Nat.div_dvd_of_dvd (Nat.prod_primeFactors_pow_totient_ediv_dvd h0)

theorem disj {Y : Fld} (fY : FiniteDimensional ℚ Y) : ∃ M, 0 < M ∧ ∀ N, 0 < N → N.Coprime M →
    ∀ g, ∃ h ∈ Gal Y, h⁻¹ * g ∈ Gal (cyc N) := by
  have : NumberField Y := { to_finiteDimensional := fY }
  refine ⟨(discr Y).natAbs, Int.natAbs_pos.2 (discr_ne_zero Y), fun N h0 c g => ?_⟩
  have := nC N
  obtain ⟨Z, fZ, e⟩ := fld_of_sub (Gal Y ⊔ Gal (cyc N)) fY le_sup_left
  have : NumberField Z := { to_finiteDimensional := fZ }
  have a : Z ≤ Y := PotentialModularityFields₂.le_of_gal (e ▸ le_sup_left)
  have b := discr_cyc h0 (PotentialModularityFields₂.le_of_gal (e ▸ le_sup_right : Gal (cyc N) ≤ Gal Z))
  let _ := (IntermediateField.inclusion a).toAlgebra
  have d := Int.natAbs_dvd_natAbs.2 (discr_dvd_discr Z Y)
  have u : (discr Z).natAbs = 1 := Nat.eq_one_of_dvd_coprimes (c.pow_left _) b d
  have z : Z = ⊥ := by
    by_contra n
    have f : 1 < Module.finrank ℚ Z := by
      have := Module.finrank_pos (R := ℚ) (M := Z)
      have := mt IntermediateField.finrank_eq_one_iff.1 n
      omega
    have := abs_discr_gt_two f
    rw [Int.abs_eq_natAbs, u] at this
    omega
  have m : g ∈ Gal Y ⊔ Gal (cyc N) := e ▸ z ▸ Gal_bot g
  obtain ⟨y, hy, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 m
  exact ⟨y, hy, by simpa using hn⟩

theorem rel_eq {F L : Fld} (hFL : F ≤ L) (h : ∀ g ∈ Gal F, ∃ x ∈ Gal L, x⁻¹ * g ∈ Gal (cyc N)) :
    (Gal (cyc N)).relIndex (Gal L) = (Gal (cyc N)).relIndex (Gal F) := by
  have := nC N
  rw [← Subgroup.relIndex_sup_right (Gal L) (Gal (cyc N)), ← Subgroup.relIndex_sup_right (Gal F) (Gal (cyc N))]
  congr 1
  refine le_antisymm (sup_le_sup_right (Gal_anti hFL) _) (sup_le ?_ le_sup_right)
  intro g hg
  obtain ⟨x, hx, m⟩ := h g hg
  simpa using Subgroup.mul_mem_sup hx m

theorem trace_red_weightZeroOneTwistedFibre_eq_zero {l : ℕ} [Fact l.Prime] {j : Qb →+* Ql l} {J : Jac l j} (F : RankTwoDworkFamily N l j J) (h0 : 3 ≤ N) {k : Fld} (tk : TR k)
    (hk : K0 N 2 (N - 1) ≤ k) : ∀ g ∈ Gal k, g ∉ Gal (cyc N) → (red (WeightZeroOneTwistedFibre F 0) g).val.trace = 0 := by
  have : Fact (1 < N) := ⟨by omega⟩
  obtain ⟨c, hc⟩ : ∃ c, IsComplexConjugation₄ c := AutomorphicRepresentationsGL.La.exists_complexConjugation₂
  obtain ⟨θ, b, e, -, -, -, -, h⟩ := F.fer k 1 tk.1 hk (one_mem _) one_ne_zero
  obtain ⟨W, hW, X, hX⟩ := h ![1, c] fun i => by
    fin_cases i
    · exact ⟨one_mem _, fun z _ => by simp [ZMod.val_one]⟩
    · refine ⟨PolarisedDeformation.hf.tr_conj tk hc, fun z hz => ?_⟩
      have : (((N - 1 : ℕ) : ZMod N) ^ 1).val = N - 1 := by rw [pow_one, ZMod.val_cast_of_lt (by omega)]
      exact (cc_root (by omega) hc hz).trans (congrArg (z ^ ·) this.symm)
  intro g hg o
  have d : ∀ i, (W g).val i i = 0 := fun i => by
    rw [hW g hg, if_neg fun m => o (by simpa [mul_assoc] using (nC N).conj_mem _ (mem_Gal_sup.1 m).2 (![1, c] i))]
  have r : (F.R 1 0 g).val.trace = 0 := by
    rw [hX g hg, Units.val_mul, Units.val_mul, Matrix.trace_units_conj, Matrix.trace_fin_two, d, d, add_zero]
  have v : (WeightZeroOneTwistedFibre F 0 g).val = ((eu l g ^ ((N - 3) / 2) : (Ol l)ˣ) : Ol l) • (F.R 1 0 g).val := by
    simp only [WeightZeroOneTwistedFibre, TensorProductLifting.tw, TensorProductLifting.dg, Units.val_mul]
    rw [Matrix.smul_eq_diagonal_mul]
  have t : (WeightZeroOneTwistedFibre F 0 g).val.trace = 0 := by rw [v, Matrix.trace_smul, r, smul_zero]
  have := congrArg (residue (Ol l)) t
  rw [Matrix.trace_fin_two, map_add, map_zero] at this
  rw [Matrix.trace_fin_two]
  exact this

variable {l : ℕ} [Fact l.Prime] {ρb : Rep 2 (kl l)}
theorem cc_tr {F : Fld} (l2 : l ≠ 2) (hm : IsHom (Gal F) ρb) {c : G} (hc : IsComplexConjugation₄ c) (cF : c ∈ Gal F)
    (d : ek l c * (ρb c).val.det = 1) : (ρb c).val.trace = 0 := by
  have e2 : ρb c * ρb c = 1 := by rw [← hm c cF c cF, SmoothingRotationAverages.cc_sq hc]; exact SmoothingRotationAverages.hom_one hm
  have e : ∀ i j, ((ρb c).val * (ρb c).val) i j = (1 : Matrix _ _ _) i j := fun i j => by
    rw [← Units.val_mul, e2, Units.val_one]
  by_contra n
  refine PrimeFieldRepresentation.not_scalar l2 hm hc cF d ((ρb c).val 0 0) ?_
  have a := e 0 0
  have b := e 0 1
  have a' := e 1 1
  have b' := e 1 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Matrix.trace_fin_two] at a b a' b' n
  simp only [if_true, zero_ne_one, one_ne_zero, if_false] at a b a' b'
  have x : (ρb c).val 0 1 = 0 := mul_left_cancel₀ n (by linear_combination b)
  have y : (ρb c).val 1 0 = 0 := mul_left_cancel₀ n (by linear_combination b')
  have w : (ρb c).val 1 1 = (ρb c).val 0 0 := mul_left_cancel₀ n (by linear_combination a' - a)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [x, y, w]

theorem ex_sl {k : Type} [Field k] (s : GL (Fin 2) k) : ∃ σ : GL (Fin 2) k, σ.val.det = 1 ∧ (s * σ).val.trace = 0 := by
  have d : (!![0, -s.val.det; 1, 0] : Matrix (Fin 2) (Fin 2) k).det = s.val.det := by simp
  refine ⟨s⁻¹ * Matrix.GeneralLinearGroup.mkOfDetNeZero _ (d ▸ s.det_ne_zero), ?_, ?_⟩
  · rw [Units.val_mul, Matrix.det_mul, Matrix.GeneralLinearGroup.val_mkOfDetNeZero, d, ← Matrix.det_mul, ← Units.val_mul]
    simp
  · rw [mul_inv_cancel_left, Matrix.GeneralLinearGroup.val_mkOfDetNeZero]; simp [Matrix.trace_fin_two]

theorem ex_tr {H H' : Subgroup G} {k₀ Y} (hm : IsHom H ρb) (a : HasLargeImage₂ H ρb k₀ Y) (b : HasLargeImage₂ H' ρb k₀ Y) (le : H' ≤ H) {g : G}
    (hg : g ∈ H) : ∃ h ∈ H', (ρb (g * h)).val.trace = 0 := by
  obtain ⟨c, s, e⟩ := a.pr g hg
  obtain ⟨σ, d, t⟩ := ex_sl s
  obtain ⟨h, hh, e'⟩ := b.sl σ d
  refine ⟨h, hh, ?_⟩
  have m : G.em k₀ Y s * G.em k₀ Y σ = Y * Matrix.GeneralLinearGroup.map k₀.subtype (s * σ) * Y⁻¹ := by
    simp only [G.em, map_mul]; group
  have z : (Matrix.GeneralLinearGroup.map k₀.subtype (s * σ)).val.trace = 0 := by
    have := congrArg k₀.subtype t
    rw [Matrix.trace_fin_two, map_add, map_zero] at this
    rw [Matrix.trace_fin_two]
    exact this
  rw [hm g hg h (le hh), Units.val_mul, e, e', Matrix.smul_mul, ← Units.val_mul, m, Matrix.trace_smul, Units.val_mul,
    Units.val_mul, Matrix.trace_units_conj, z, smul_zero]

structure IsAuxiliaryPlaceWithFrobenius (F E Y : Fld) (B : Finset ℕ) (Q : G → Prop) (P : Ideal Zb) : Prop where
  max : P.IsMaximal
  off : Off B P
  dec : Dec P ≤ Gal E
  ine : Ine P ≤ Gal Y
  fr : ∃ φ, IsFrob F P φ ∧ Q φ

variable {F E T Y : Fld} {B : Finset ℕ} {Q : G → Prop} {P : Ideal Zb}
theorem IsAuxiliaryPlaceWithFrobenius.smul (hQ : ∀ x ∈ Gal F, ∀ g ∈ Gal F, Q g → Q (x * g * x⁻¹))
    (gE : GalOver F E) (gY : GalOver F Y) (h : IsAuxiliaryPlaceWithFrobenius F E Y B Q P) {x : G} (hx : x ∈ Gal F) : IsAuxiliaryPlaceWithFrobenius F E Y B Q (x • P) := by
  obtain ⟨φ, f, q⟩ := h.fr
  exact ⟨max_smul h.max x, (off_smul x).2 h.off, dec_smul gE hx h.dec, inertia_smul_le_of_galois gY hx h.ine, _,
    EllipticTateModule.TeichmullerQuadraticTwisting.frob_conj hx f, hQ x hx φ f.1 q⟩

theorem exS (hc : ChebotarevDegreeOne₂) (B : Finset ℕ) (hE : F ≤ E) (hY : E ≤ Y) (fY : FiniteDimensional ℚ Y)
    (hQ : ∀ g ∈ Gal E, ∀ y ∈ Gal Y, Q g → Q (g * y)) :
    ∃ B₁ : Finset ℕ, ∀ g ∈ Gal E, Q g → ∃ P, (IsAuxiliaryPlaceWithFrobenius F E Y B Q P ∧ ¬ Off B₁ P) ∧ ∃ φ ∈ Dec P, φ⁻¹ * g ∈ Gal Y := by
  have : Finite (G ⧸ Gal Y) := Subgroup.quotient_finite_of_isOpen _ (isOpen_Gal Y)
  have := PolarisedDeformation.hf.fd_le hY
  have := PolarisedDeformation.hf.fd_le hE
  have : NumberField E := { to_finiteDimensional := inferInstance }
  have ex : ∀ g ∈ Gal E, Q g → ∃ P, IsAuxiliaryPlaceWithFrobenius F E Y B Q P ∧ ∃ φ ∈ Dec P, φ⁻¹ * g ∈ Gal Y := by
    intro g hg h1
    obtain ⟨P, m, o, d, i, φ, f, e⟩ := hc E Y hY fY g hg B
    have q := EllipticTateModule.TeichmullerQuadraticTwisting.qe (P := P) hE (inf_le_left.trans d)
    have f' : IsFrob F P φ := ⟨Gal_anti hE f.1, fun x => by
      have := f.2 x
      rwa [show Nat.card (𝓞 E ⧸ P.under (𝓞 E)) = Nat.card (𝓞 F ⧸ P.under (𝓞 F)) from q] at this⟩
    exact ⟨P, ⟨m, o, d, i, φ, f', by simpa using hQ g hg _ (inv_mem e) h1⟩, φ, frob_Dec f, e⟩
  let I := {q : G ⧸ Gal Y // ∃ g ∈ Gal E, Q g ∧ (g : G ⧸ Gal Y) = q}
  have ex' : ∀ q : I, ∃ (P : Ideal Zb) (p : ℕ), p.Prime ∧ (p : Zb) ∈ P ∧ IsAuxiliaryPlaceWithFrobenius F E Y B Q P ∧
      ∃ φ ∈ Dec P, (φ : G ⧸ Gal Y) = q.1 := fun ⟨_, g, a, b, e⟩ => by
    obtain ⟨P, h, φ, d, m⟩ := ex g a b
    have := h.max
    obtain ⟨p, hp, a⟩ := exists_prime_under P
    exact ⟨P, p, hp, a, h, φ, d, (QuotientGroup.eq.2 m).trans e⟩
  choose f p hp hP hf hf' using ex'
  have := Fintype.ofFinite I
  refine ⟨Finset.univ.image p, fun g a b => ?_⟩
  obtain ⟨φ, d, e⟩ := hf' ⟨g, g, a, b, rfl⟩
  exact ⟨_, ⟨hf _, fun o => o _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (hp _) (hP _)⟩, φ, d,
    QuotientGroup.eq.1 e⟩

theorem IsAuxiliaryPlaceWithFrobenius.loc {A A' : Type} [Group A] [Group A'] {r : G → A} {r' : G → A'} (h : IsAuxiliaryPlaceWithFrobenius F E Y B Q P) (hE : F ≤ E)
    (hY : E ≤ Y) (fY : FiniteDimensional ℚ Y) (hr : IsHom (Gal E) r) (hr' : IsHom (Gal E) r')
    (kY : ∀ g ∈ Gal Y, r g = 1) (kT : ∀ g ∈ Gal Y, r' g = 1) :
    ∃ c ∈ Gal E, Q c ∧ ∀ σ ∈ AutomorphyLiftingStatement.loc E P, ∃ n : ℕ, r σ = r c ^ n ∧ r' σ = r' c ^ n := by
  obtain ⟨φ, f, q⟩ := h.fr
  have := PolarisedDeformation.hf.fd_le hY
  have := PolarisedDeformation.hf.fd_le hE
  have := nf F
  have := h.max
  have φE := h.dec (frob_Dec f)
  refine ⟨φ, φE, q, fun σ hσ => ?_⟩
  obtain ⟨j, i, hi, n, hn, rfl⟩ := CharactersWithLocalConditions.cyc Y (hE.trans hY) f (Gal_anti hE hσ.2) hσ.1
  have m := mul_mem (h.ine hi.1) hn
  have mE := Gal_anti hY m
  refine ⟨j, ?_⟩
  rw [mul_assoc, hr _ (pow_mem φE j) _ mE, hr' _ (pow_mem φE j) _ mE, kY _ m, kT _ m,
    mul_one, mul_one, EllipticTateModule.InertPlaceTraceZero.hom_pow hr φE, EllipticTateModule.InertPlaceTraceZero.hom_pow hr' φE]
  exact ⟨rfl, rfl⟩

def IsTrivialOrTraceZero (N : ℕ) (T : Fld) (ρb : Rep 2 (kl l)) (g : G) : Prop :=
  (g ∈ Gal T ∧ ρb g = 1) ∨ (g ∉ Gal (cyc N) ∧ (ρb g).val.trace = 0)

theorem IsTrivialOrTraceZero.conj (hr : IsHom (Gal F) ρb) (gT : GalOver F T) :
    ∀ x ∈ Gal F, ∀ g ∈ Gal F, IsTrivialOrTraceZero N T ρb g → IsTrivialOrTraceZero N T ρb (x * g * x⁻¹) := fun x hx g hg h => by
  have e : ρb (x * g * x⁻¹) = ρb x * ρb g * (ρb x)⁻¹ := by
    rw [hr _ (mul_mem hx hg) _ (inv_mem hx), hr _ hx _ hg, SmoothingRotationAverages.hom_inv hr hx]
  refine h.imp (fun h => ⟨gT.2 x hx g h.1, by simp [e, h.2]⟩) fun h =>
    ⟨fun m => h.1 (by simpa [mul_assoc] using (nC N).conj_mem _ m x⁻¹), ?_⟩
  rw [e, Units.val_mul, Units.val_mul, Matrix.trace_units_conj, h.2]

theorem IsTrivialOrTraceZero.mul (hr : IsHom (Gal E) ρb) (hY : E ≤ Y) (hT : T ≤ Y) (hN : cyc N ≤ Y) (kY : ∀ g ∈ Gal Y, ρb g = 1) :
    ∀ g ∈ Gal E, ∀ y ∈ Gal Y, IsTrivialOrTraceZero N T ρb g → IsTrivialOrTraceZero N T ρb (g * y) := fun g hg y hy h => by
  have e : ρb (g * y) = ρb g := by rw [hr _ hg _ (Gal_anti hY hy), kY y hy, mul_one]
  exact h.imp (fun h => ⟨mul_mem h.1 (Gal_anti hT hy), e ▸ h.2⟩) fun h =>
    ⟨fun m => h.1 (by simpa using mul_mem m (inv_mem (Gal_anti hN hy))), e ▸ h.2⟩

theorem ex_cls (kp : G.LgK) (l7 : 7 ≤ l) (h0 : 3 ≤ N) (tF : TR F) {k₀ Y} (fz : IsOpenKernelHom (Gal F) ρb) (lg : HasLargeImage₂ (Gal F) ρb k₀ Y)
    (dj : ∀ g, ∃ h ∈ Gal (F ⊔ cyc l), h⁻¹ * g ∈ Gal (cyc N)) {g : G} (hg : g ∈ Gal F) :
    ∃ x ∈ Gal (F ⊔ K0 N 2 (N - 1)), IsTrivialOrTraceZero N T ρb x ∧ x⁻¹ * g ∈ Gal (cyc l) := by
  obtain ⟨c, hc⟩ : ∃ c, IsComplexConjugation₄ c := AutomorphicRepresentationsGL.La.exists_complexConjugation₂
  obtain ⟨-, k2, -, k4⟩ := kp l F ρb k₀ Y l7 tF.1 fz lg
  have gFF : GalOver F F := ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩
  have ab : ∀ n, 0 < n → GalOver F (F ⊔ cyc n) ∧ HasLargeImage₂ (Gal (F ⊔ cyc n)) ρb k₀ Y := fun n hn => by
    have g := Pg.go_sup gFF fun g _ => PolarisedDeformation.hf.normal_cyclotomicField n g
    have nm : ((Gal (F ⊔ cyc n)).subgroupOf (Gal F)).Normal := ⟨fun a ha x => g.2 x x.2 a ha⟩
    have m : ∀ a b : Gal F, a * b * a⁻¹ * b⁻¹ ∈ (Gal (F ⊔ cyc n)).subgroupOf (Gal F) := fun a b =>
      mem_Gal_sup.2 ⟨(a * b * a⁻¹ * b⁻¹).2, cyc_ab hn a b⟩
    exact ⟨g, k2 _ ⟨le_sup_left, fd_sup tF.1 (fd_cyc hn), nm, sol2 _ ⊤ (fun _ _ => trivial) fun a _ b _ => m a b⟩⟩
  have a := ab l (by omega)
  have b := ab N (by omega)
  obtain ⟨h, hh, m⟩ := dj (g⁻¹ * c)
  obtain ⟨h1, h2⟩ := mem_Gal_sup.1 hh
  obtain ⟨y, hy, t⟩ := ex_tr fz.1 lg (k4 _ _ a.1 b.1 a.2 b.2) (Gal_anti (le_sup_left.trans le_sup_left)) (mul_mem hg h1)
  obtain ⟨y1, y2⟩ := mem_Gal_sup.1 hy
  have n : c⁻¹ * (g * h * y) ∈ Gal (cyc N) := by simpa [mul_assoc] using mul_mem (inv_mem m) (mem_Gal_sup.1 y2).2
  refine ⟨g * h * y, mem_Gal_sup.2 ⟨mul_mem (mul_mem hg h1) (mem_Gal_sup.1 y1).1, ?_⟩, .inr ⟨fun e => ?_, t⟩, ?_⟩
  · simpa using mul_mem (cc_K0 (by omega) hc) (Gal_anti K0_le n)
  · exact cc_out h0 hc (by simpa [mul_assoc] using mul_mem e (inv_mem n))
  · simpa [mul_assoc] using inv_mem (mul_mem h2 (mem_Gal_sup.1 y1).2)
end TotallyRealModularity.D.q
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open EllipticTateModule (IsOpenKernelHom IsComplexConjugation₄ IsValuationRingOf SplC)
open DworkFamily (K0 Jac ActsOnRootsOfUnityByPow)
open DworkFamily.M (HasFrobeniusFixedEntries)
set_option linter.unusedSectionVars false
noncomputable section
open TotallyRealModularity.G (HasLargeImage₂ LargeResidualData ek)
open TotallyRealModularity.D.p hiding ActsAsOneOrComplexConj IsAuxiliaryPlaceForSolubleField exS
open TotallyRealModularity.D.q
namespace TotallyRealModularity.D
theorem top2Of : PotentialAutomorphyFqImplication := by
  intro fam che mon dv cur wt seed swp ⟨C, lft⟩ kp sk ch p _ F X ιp ρb k₀ Y hp tF fX gX rs dt
  have pp : p.Prime := Fact.out
  have p2 : p ≠ 2 := by omega
  have fF := tF.1
  obtain ⟨a₀, a0, ha⟩ := exists_rational_over_finite_field rs.fz
  obtain ⟨M, M0, dj⟩ := disj (fd_sup fF (fd_cyc pp.pos))
  obtain ⟨N, f, pr, pN, cM, af, ord⟩ := che p a₀ M pp p2 a0 M0
  have N7 := pr.2
  have N0 : 0 < N := by omega
  obtain ⟨c₀, φ₀, hφ₀⟩ : ∃ c, IsComplexConjugation₄ c := AutomorphicRepresentationsGL.La.exists_complexConjugation₂
  have hc₀ : IsComplexConjugation₄ c₀ := ⟨φ₀, hφ₀⟩
  obtain ⟨Jp, hJp⟩ := fam p (DworkFamily.jOf ιp φ₀)
  obtain ⟨Fp⟩ := hJp N 2 (N - 1) pr.1 pN
  obtain ⟨Yp, mp⟩ := mon N p f _ Jp Fp pr pN hp ord
  obtain ⟨E, hE⟩ : ∃ E, E = F ⊔ K0 N 2 (N - 1) := ⟨_, rfl⟩
  have gFF : GalOver F F := ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩
  have tE : TR E := hE ▸ tr_F1 N0 tF
  have gE : GalOver F E := hE ▸ Pg.go_sup gFF fun g _ => normal_K0 g
  have KE : K0 N 2 (N - 1) ≤ E := hE ▸ le_sup_right
  have z1 : (0 : Qb) ^ N ≠ 1 := by rw [zero_pow N0.ne']; exact zero_ne_one
  have z0 := hom_red (dv N p _ _ Jp Fp Yp E 0 pr p2 mp tE KE (zero_mem _) z1 pN).1
  obtain ⟨T, sT, MT, kT⟩ := exSol (F := F) (M := E ⊔ cyc N) (r := red (WeightZeroOneTwistedFibre Fp 0)) (fd_sup tE.1 (fd_cyc N0))
    (Pg.go_sup gE fun g _ => PolarisedDeformation.hf.normal_cyclotomicField N g)
    (fun a ha b hb => by
      have := cyc_ab N0 a b
      exact mem_Gal_sup.2 ⟨hE ▸ mem_Gal_sup.2 ⟨mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb),
        Gal_anti K0_le this⟩, this⟩)
    (fz_mono z0 (Gal_anti le_sup_left)) fun a ha b hb => by
      simp only [red, ← map_mul, weightZeroOneTwistedFibre_zero_comm Fp (by omega) tE KE a ha b hb]
  have ET : E ≤ T := le_sup_left.trans MT
  have CT : cyc N ≤ T := le_sup_right.trans MT
  have gT := WeilDeligneTheory.SolStep.galOver sT
  obtain ⟨hr, Nr, fNr, kr⟩ := id rs.fz
  obtain ⟨V, fV, le, nV, -⟩ := exists_normal' (fd_sup (fd_sup fX (fd_cyc pp.pos)) (fd_sup sT.2.1 fNr))
  have XV : X ≤ V := (le_sup_left.trans le_sup_left).trans le
  have pV : cyc p ≤ V := (le_sup_right.trans le_sup_left).trans le
  have TV : T ≤ V := (le_sup_left.trans le_sup_right).trans le
  have EV := ET.trans TV
  have kV : ∀ g ∈ Gal V, ρb g = 1 := fun g hg =>
    kr g ⟨Gal_anti (gE.1.trans EV) hg, Gal_anti ((le_sup_right.trans le_sup_right).trans le) hg⟩
  obtain ⟨l, lp, hl, sl, l1⟩ := exL ch fV nV N0 (CT.trans TV) ((p ^ f) ^ 2 + (4 * N + 7) + C + 24)
  have := Fact.mk lp
  have lN : ¬ l ∣ N := fun d => by have := Nat.le_of_dvd N0 d; omega
  have l2 : l ≠ 2 := by omega
  obtain ⟨ιl⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
  obtain ⟨Jl, hJl⟩ := fam l (DworkFamily.jOf ιl φ₀)
  obtain ⟨Fl⟩ := hJl N 2 (N - 1) pr.1 lN
  obtain ⟨Yl, ml⟩ := mon N l 1 _ Jl Fl pr lN (by omega) (ord_one (by omega) l1)
  rw [pow_one] at ml
  obtain ⟨B₁, cS⟩ := exS (F := F) ch (insert l (Finset.range (N + 1))) gE.1 EV fV
    (IsTrivialOrTraceZero.mul (hr.mono (Gal_anti gE.1)) EV TV (CT.trans TV) kV)
  obtain ⟨S, hS⟩ : ∃ S : Set (Ideal Zb), ∀ P, P ∈ S ↔
    IsAuxiliaryPlaceWithFrobenius F E V (insert l (Finset.range (N + 1))) (IsTrivialOrTraceZero N T ρb) P ∧ ¬ Off B₁ P := ⟨Set.ofPred _, fun _ => Iff.rfl⟩
  simp only [← hS] at cS
  have sS : ∀ P ∈ S, ∀ g ∈ Gal F, g • P ∈ S := fun P h g hg => (hS _).2
    ⟨((hS P).1 h).1.smul (IsTrivialOrTraceZero.conj hr gT) gE (nV.over (gE.1.trans EV)) hg, by rw [EllipticTateModule.TeichmullerQuadraticTwisting.off_smul]; exact ((hS P).1 h).2⟩
  let D : Ideal Zb → Prop := fun P => P ∈ S ∨ (P.IsMaximal ∧ (l : Zb) ∈ P)
  have sD : ∀ P, D P → ∀ g ∈ Gal F, D (g • P) := fun P h g hg => h.imp (sS P · g hg)
    fun h => ⟨SolubleFieldChebotarev.max_smul h.1 g, (EllipticTateModule.TeichmullerQuadraticTwisting.nat_smul_mem _ _).2 h.2⟩
  have dD : ∀ P, D P → Dec P ≤ Gal E := fun P h => h.elim (fun h => ((hS P).1 h).1.dec)
    fun h => (sl P h.1 h.2).trans (Gal_anti EV)
  obtain ⟨S₁, a1, -, b1⟩ := AutomorphyLiftingStatement.reps tE.1 D (insert l B₁) fun P h => h.elim
    (fun h => ⟨((hS P).1 h).1.max, fun o => ((hS P).1 h).2 (ModularityQuadraticParameters.not_mem_and_off_of_off_insert lp o).2⟩)
    fun h => ⟨h.1, fun o => (ModularityQuadraticParameters.not_mem_and_off_of_off_insert lp o).1 h.2⟩
  obtain ⟨F', a, gF', tF', aF, aN, ip, il, hP'⟩ := cur N p (p ^ f) l _ _ Jp Jl Fp Fl Yp Yl E ρb 1 S₁ pr p2 pN lN
    ⟨f, ord.2.1, rfl⟩ (by omega) mp ml tE KE (fz_mono rs.fz (Gal_anti gE.1))
    (fun g hg => ⟨by simpa using ha f af g (Gal_anti gE.1 hg), dt g (Gal_anti gE.1 hg)⟩)
    fun P h => (a1 P h).elim
      (fun h => ⟨((hS P).1 h).1.max, by
        obtain ⟨c, hc, q, e⟩ := ((hS P).1 h).1.loc gE.1 EV fV (hr.mono (Gal_anti gE.1)) z0.1 kV
          fun g hg => kT g (Gal_anti TV hg)
        rcases q with q | q
        · refine ⟨1, one_mem _, .inl rfl, fun σ hσ => ⟨0, ?_⟩⟩
          obtain ⟨n, x, y⟩ := e σ hσ
          rw [x, y, q.2, kT c q.1]
          simp
        · exact ⟨c, hc, .inr ⟨q.2, trace_red_weightZeroOneTwistedFibre_eq_zero Fp (by omega) tE KE c hc q.1⟩, e⟩⟩)
      fun h => ⟨h.1, 1, one_mem _, .inl rfl, fun σ hσ => ⟨0, by
        rw [kV σ (sl P h.1 h.2 hσ.1), kT σ (Gal_anti TV (sl P h.1 h.2 hσ.1))]; simp⟩⟩
  have hD : ∀ P, D P → Dec P ≤ Gal F' ∧ ∀ O, IsValuationRingOf O P → O.valuation a < 1 := fun P h => by
    obtain ⟨P', m, g, hg, rfl⟩ := b1 P h
    exact ⟨fun y hy => (hP' P' m g hg).1 ⟨hy, dD _ h hy⟩, (hP' P' m g hg).2⟩
  obtain ⟨K', gK', lK', tK', -, dK'⟩ := SolubleFieldChebotarev.core (l := l) (gE.1.trans gF'.1) tF'
  have dK : ∀ P, D P → Dec P ≤ Gal K' := fun P h => dK' P fun x hx => (hD _ (sD P h x hx)).1
  have spl : SplC l K' := fun P m h => dK P (.inr ⟨m, h⟩)
  have nK' : NumberField K' := { to_finiteDimensional := tK'.1 }
  have KK : K0 N 2 (N - 1) ≤ K' := KE.trans (gF'.1.trans lK')
  obtain ⟨r0, -, d0, -⟩ := dv N l l _ Jl Fl Yl K' 0 pr l2 ml tK' KK (zero_mem _) z1 lN
  obtain ⟨ra, ua, da, na⟩ := dv N l l _ Jl Fl Yl K' a pr l2 ml tK' KK (lK' aF) aN lN
  obtain ⟨s1, s2⟩ := seed N l _ Jl Fl ιl pr l1 (by omega)
  obtain ⟨π₀, w₀, sp₀, fr₀⟩ := s1 K' tK' KK spl d0
  have il' := il.mono (Gal_anti lK')
  have cE : ∀ {c}, IsComplexConjugation₄ c → c ∈ Gal E := fun hc => PolarisedDeformation.hf.tr_conj tE hc
  have lk : ∀ {c}, IsComplexConjugation₄ c → IsTrivialOrTraceZero N T ρb c := fun {c} hc => .inr ⟨cc_out (by omega) hc,
    cc_tr p2 hr hc (PolarisedDeformation.hf.tr_conj tF hc) (dt c (PolarisedDeformation.hf.tr_conj tF hc))⟩
  obtain ⟨K, E₀, nK, π, gK, lK, tK, iq, dL, w, at'⟩ := lft l F K' ιl π₀ (WeightZeroOneTwistedFibre Fl 0) (WeightZeroOneTwistedFibre Fl a) S B₁ (by omega) gK' tK'
    (Pg.unramIn_of_SplC spl) w₀
    (fun P m h => ⟨sp₀ P m fun b => lN (dvd_of m lp h b), wt N l _ Jl Fl K' P a pr l1 (by omega) tK'.1 KK m h
      (spl P m h) (lK' aF) (hD P (.inr ⟨m, h⟩)).2 (il'.mono inf_le_right)⟩) r0 ra fr₀ ua da il'
    (fun P h => by
      obtain ⟨x, o⟩ := (hS P).1 h
      obtain ⟨o1, o2⟩ := ModularityQuadraticParameters.not_mem_and_off_of_off_insert lp x.off
      have o3 := natCast_notMem_of_off_range x.max N0 o2
      exact ⟨x.max, o1, o, dK P (.inl h), sp₀ P x.max o3, na P x.max o1 o3 (hD P (.inl h)).2, sS P h⟩)
    fun L fL le uL dL => s2 L fL (KK.trans le) uL (by
      obtain ⟨P, h, φ, d, m⟩ := cS c₀ (cE hc₀) (lk hc₀)
      exact ⟨φ, dL P h d, fun e => cc_out (N := N) (by omega) hc₀
        (by simpa using mul_mem e (Gal_anti (CT.trans TV) m))⟩)
  have fL : FiniteDimensional ℚ ↥(K ⊔ E₀) := fd_sup tK.1 iq.fd
  have nL : NumberField (K ⊔ E₀ : Fld) := { to_finiteDimensional := fL }
  have cL : IsCMField (K ⊔ E₀ : Fld) := (AutomorphicRepresentationsGL.La.plus_sup tK iq).2
  have gL : GalOver F (K ⊔ E₀) := Pg.go_sup gK fun g _ h hh => Pg.conj_mem_galois_imaginaryQuadratic iq g hh
  have cl : ∀ g ∈ Gal E, IsTrivialOrTraceZero N T ρb g → ∃ h ∈ Gal (K ⊔ E₀), h⁻¹ * g ∈ Gal V := fun g a b => by
    obtain ⟨P, hP, φ, d, m⟩ := cS g a b
    exact ⟨φ, dL P hP d, m⟩
  have cF : c₀ ∈ Gal F := PolarisedDeformation.hf.tr_conj tF hc₀
  obtain ⟨-, k2, k3, k4⟩ := kp p F ρb k₀ Y (by omega) fF rs.fz rs.lg
  have lgL : HasLargeImage₂ (Gal (K ⊔ E₀)) ρb k₀ Y := k3 _ gL (by
    obtain ⟨φ, h, m⟩ := cl c₀ (cE hc₀) (lk hc₀)
    have := hr φ (Gal_anti gL.1 h) _ (Gal_anti (gE.1.trans EV) m)
    rw [mul_inv_cancel_left, kV _ m, mul_one] at this
    exact ⟨φ, h, fun z => this ▸ PrimeFieldRepresentation.not_scalar p2 hr hc₀ cF (dt c₀ cF) z⟩)
  have irr : Irr (Gal (K ⊔ E₀ ⊔ cyc N)) ρb := Pg.irr_mono
    (kp p _ ρb k₀ Y (by omega) (fd_sup fL sT.2.1) (fz_mono rs.fz (Gal_anti (gL.1.trans le_sup_left)))
      (k4 _ _ gL gT lgL (k2 T sT))).1.1 (Gal_anti (sup_le_sup_left CT _))
  obtain ⟨B, b1, b2, b3, b4, b5⟩ := sk p F T (K ⊔ E₀) X ρb k₀ Y (by omega) tF sT fL fX gL gX rs.fz rs.lg lgL
    (fun g hg e => (cl g (Gal_anti ET hg) (.inl ⟨hg, e⟩)).imp
      fun _ h => ⟨h.1, Gal_anti XV h.2⟩)
    fun c hc => (cl c (cE hc) (lk hc)).imp fun _ h => ⟨h.1, Gal_anti XV h.2⟩
  have ix : ∀ g ∈ Gal F, ∃ x ∈ Gal (K ⊔ E₀), x⁻¹ * g ∈ Gal (cyc p) := fun g hg => by
    obtain ⟨x, hx, q, m⟩ := ex_cls (T := T) kp (by omega) (by omega) tF rs.fz rs.lg (dj N N0 cM) hg
    obtain ⟨h, hh, e⟩ := cl x (hE ▸ hx) q
    exact ⟨h, hh, by simpa [mul_assoc] using mul_mem (Gal_anti pV e) m⟩
  have FK : F' ≤ K := lK'.trans lK
  exact ⟨K, E₀, _, nL, cL, rfl, gK, tK, iq, lgL, swp N p l _ _ Jp Jl Fp Fl ιp ιl K E₀ _ π a ρb pr p2 pN lN
    (fun x => by simp [DworkFamily.jOf]) rfl tK iq (KK.trans lK) (FK aF) aN w at' (ip.mono (Gal_anti FK)) irr,
    rel_eq gL.1 ix, B, b1, b2, Pg.le_real b2 tK iq b3, b4, b5⟩
end TotallyRealModularity.D
end
end
