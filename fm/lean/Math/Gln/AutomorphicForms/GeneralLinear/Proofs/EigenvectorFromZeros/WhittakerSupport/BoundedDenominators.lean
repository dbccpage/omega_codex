import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.WhittakerSupport.RootIntegrality
import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.WhittakerCoefficient

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerSupportGauge
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem lev_tr (hc : AdelicGLComponentProperties k n) {M : (Ad k)ˣ} {F : G k n → ℂ} (lev : Lev Set.univ M F) (g : G k n) :
    ∃ M' : (Ad k)ˣ, IsIntegralAdele₂ M'.val ∧ Lev Set.univ M' (fun x => F (x * g)) := by
  have cm : Continuous fun y : G k n => g⁻¹ * y * g := by fun_prop
  have hU : {y : G k n | Near Set.univ 1 M (g⁻¹ * y * g)} ∈ 𝓝 (1 : G k n) := by
    show (fun y : G k n => g⁻¹ * y * g) ⁻¹' {z | Near Set.univ 1 M z} ∈ 𝓝 (1 : G k n)
    refine cm.continuousAt.preimage_mem_nhds ?_
    simpa using hc.opn 1 M one_pos
  obtain ⟨ε, M', e0, hM', h⟩ := hc.nhd' _ hU
  refine ⟨M', hM'.2.1, fun y x hy => ?_⟩
  have z : Near Set.univ 1 M (g⁻¹ * y * g) := h y ⟨hy.1.trans e0.le, hy.2⟩
  have y1 : glInfiniteComponent y = 1 := Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 hy.1))
  have := lev (g⁻¹ * y * g) (x * g) ⟨by simp [y1], z.2⟩
  show F (x * y * g) = F (x * g)
  rw [← this]; congr 1; group

def ex1 {R : Type} [CommRing R] (t : Fin m → Rˣ) : Fin (m + 1) → Rˣ := fun j => if h : j.val < m then t ⟨j, h⟩ else 1

theorem blockEmbed_succ_diagonal_eq_extension {R : Type} [CommRing R] (M : MatApi R (m + 1)) (t : Fin m → Rˣ) : up m.le_succ (dg t) = dg (ex1 t) := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [(M.up m m.le_succ _).2.2.2.2]
  simp only [dg, ex1, diagonal_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

theorem rt_ex1_castSucc {R : Type} [CommRing R] (t : Fin m → Rˣ) (i : Fin m) : rt (ex1 t) i.castSucc = rt t i := by
  have := i.2
  simp only [rt, ex1, Fin.val_castSucc, this, dite_true, Nat.add_lt_add_iff_right]

theorem io_uh_of_io (M : MatApi (Ad k) (m + 1)) {o : G k m} (hO : IO o) : IO (uh o) := by
  have h : ∀ (x : G k m), (∀ a b, IsIntegralAdele₂ (x.val a b)) → ∀ a b, IsIntegralAdele₂ ((uh x).val a b) := fun x hx a b => by
    rw [(M.up m m.le_succ _).2.2.2.2]
    split_ifs
    · exact hx _ _
    · intro v; simp
    · intro v; simp
  refine fun a b => ⟨h o (fun a b => (hO a b).1) a b, ?_⟩
  have := h o⁻¹ (fun a b => (hO a b).2) a b
  rwa [map_inv] at this

section
variable [AdeleTopologyProperties k]
def TranslatedWhittakerRestriction (c : k) (F : G k (m + 1) → ℂ) (g : G k (m + 1)) (h : G k m) : ℂ := co c 0 F (uh h * g)
theorem co_tr {c : k} (h1 : CoefficientOperatorProperties k n c) (F : G k n → ℂ) (g x : G k n) : co c 0 (fun x => F (x * g)) x = co c 0 F (x * g) := h1.rt 0 F g x

theorem co_lev {c : k} (h1 : CoefficientOperatorProperties k n c) {F : G k n → ℂ} {M : (Ad k)ˣ} (l : Lev Set.univ M F) : Lev Set.univ M (co c 0 F) := fun y g hy => by
  rw [← h1.rt 0 F y g]; congr 1; exact funext fun x => l y x hy

theorem co_ne (hC : EisensteinSums.MirabolicCoefficientProperties) (M : MatApi (Ad k) n) (c : k) {F : G k n → ℂ} (cF : Continuous F) (iF : IsInvariantRationalUnipotentFromRow n F) (y g : G k n) (hy : Uni y) :
    co c 0 F (y * g) = psi (algebraMap k _ c * sup 0 y) * co c 0 F g :=
  (hC k n c F n cF iF 0 (Nat.zero_le _)).2.2.1 y g ((M.z0 y).2.2.1.1 hy)

theorem continuous_translatedWhittakerRestriction (hC : EisensteinSums.MirabolicCoefficientProperties) (c : k) {F : G k (m + 1) → ℂ} (cF : Continuous F) (iF : IsInvariantRationalUnipotentFromRow (m + 1) F) (g) : Continuous (TranslatedWhittakerRestriction c F g) :=
  (hC k _ c F _ cF iF 0 (Nat.zero_le _)).1.comp (continuous_adelicBlockEmbed.mul continuous_const)

theorem unipotent_adelicBlockEmbed (M : MatApi (Ad k) (m + 1)) (M' : MatApi (Ad k) m) {y : G k m} (hy : Uni y) : Uni (uh y) :=
  (M.z0 _).2.1.2 ((M.up m m.le_succ y).2.2.1 0 ((M'.z0 _).2.1.1 hy))

theorem NE_Ah_of_continuous_of_invQ (hC : EisensteinSums.MirabolicCoefficientProperties) (M : MatApi (Ad k) (m + 1)) (M' : MatApi (Ad k) m) (c : k) {F : G k (m + 1) → ℂ} (cF : Continuous F) (iF : IsInvariantRationalUnipotentFromRow (m + 1) F) (g) :
    IsUnipotentEquivariant₃ c (TranslatedWhittakerRestriction c F g) := fun y h hy => by
  show co c 0 F (uh (y * h) * g) = _ * co c 0 F (uh h * g)
  rw [map_mul, mul_assoc, co_ne hC M c cF iF _ _ (unipotent_adelicBlockEmbed M M' hy), (M.up m m.le_succ y).2.2.2.1]

theorem supp (A : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k (m + 1)) (hp : St_psi) (hd : St_dif) (hC : EisensteinSums.MirabolicCoefficientProperties) (M : MatApi (Ad k) (m + 1)) (M' : MatApi (Ad k) m) {c : k} (c0 : c ≠ 0)
    (h1 : CoefficientOperatorProperties k (m + 1) c) {F : G k (m + 1) → ℂ} (cF : Continuous F) (iF : IsInvariantRationalUnipotentFromRow (m + 1) F) {M₁ : (Ad k)ˣ} (l : Lev Set.univ M₁ F) (g) :
    ∃ M₀ : (Ad k)ˣ, ∀ (y o : G k m) t, Uni y → IO o → TranslatedWhittakerRestriction c F g (y * dg t * o) ≠ 0 → ∀ i, IsIntegralAdele₂ (M₀.val * (rt t i).val) := by
  obtain ⟨D, hD⟩ := hd k
  obtain ⟨W₀, iW, lW⟩ := lev_tr hc l g
  refine ⟨Units.map (algebraMap k (Ad k)).toMonoidHom (Units.mk0 c c0) * (W₀ * D⁻¹), fun y o t hy hO ne i v => ?_⟩
  have := itg (W := fun x => co c 0 F (x * g)) A hc hp M (c := c) hD iW (fun y x hy => by simp only [mul_assoc]; exact co_ne hC M c cF iF _ _ hy)
    (fun y x hy => by
      have := co_lev h1 lW y x hy
      rwa [co_tr h1, co_tr h1] at this) (y := uh y) (o := uh o) (t := ex1 t) (unipotent_adelicBlockEmbed M M' hy) (io_uh_of_io M hO)
    (by rw [← blockEmbed_succ_diagonal_eq_extension M, ← map_mul, ← map_mul]; exact ne) i.castSucc (by simp) v
  rw [rt_ex1_castSucc] at this
  convert this using 3
  simp [mul_assoc]
end

end GeneralLinearForms.Proofs₂.WhittakerSupportGauge
