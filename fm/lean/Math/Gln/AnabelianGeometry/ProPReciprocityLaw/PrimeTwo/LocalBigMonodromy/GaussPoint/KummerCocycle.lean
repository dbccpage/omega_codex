import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.KummerCocycle
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Gauss
open Filter Topology Forms.Rigidity.MochizukiProPIsomorphism
open AnabelianReciprocityLaw.DeRham (LocalGroup cyclotomic)

variable (p : ℕ) [hp : Fact p.Prime] {K G : Type} [Field K]

theorem exists_roots [IsAlgClosed K] (t : K) : ∃ z : ℕ → K, (∀ n, z (n + 1) ^ p = z n) ∧ ∀ n, z n ^ p ^ n = t := by
  choose r hr using fun x : K => IsAlgClosed.exists_pow_nat_eq x hp.out.pos
  refine ⟨(r^[·] t), fun n => by simp only [Function.iterate_succ_apply', hr], fun n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih => simpa only [Function.iterate_succ_apply', pow_succ', pow_mul, hr] using ih

variable [Algebra ℚ_[p] K] [Algebra (PadicAlgCl p) K] [IsScalarTower ℚ_[p] (PadicAlgCl p) K] [Group G]
  [MulSemiringAction G K] [SMulCommClass G ℚ_[p] K]

variable (K) in
def res : G →* LocalGroup p :=
  (AlgEquiv.restrictNormalHom (PadicAlgCl p)).comp (MulSemiringAction.toAlgAut G ℚ_[p] K)

variable {p}

theorem smul_const (g : G) (c : PadicAlgCl p) : g • algebraMap _ K c = algebraMap _ K (res p K g c) :=
  ((MulSemiringAction.toAlgAut G ℚ_[p] K g).restrictNormal_commutes _ c).symm

theorem smul_const_smul (g : G) (c : PadicAlgCl p) (x : K) : g • c • x = res p K g c • g • x := by
  simp only [Algebra.smul_def, smul_mul', smul_const]

variable [TopologicalSpace G] (R : RootSystem p (PadicAlgCl p))

structure IsKummerCocycle (t : K) (η : G → ℤ_[p]) : Prop where
  continuous : Continuous η
  map_mul (g h : G) : (η (g * h) : ℚ_[p]) = η g + cyclotomic (res p K g) * η h
  smul_root {g : G} {n : ℕ} {y : K} : res p K g = 1 → y ^ p ^ n = t → g • y = R.pow n (η g) • y

theorem exists_isKummerCocycle [IsAlgClosed K] {t : K} (h0 : t ≠ 0) (ht : ∀ g : G, g • t = t)
    (constant : ∀ n y, y ^ p ^ n = t → IsLocallyConstant fun g : G => g • y) :
    ∃ η : G → ℤ_[p], IsKummerCocycle R t η := by
  obtain ⟨z, succ, hz⟩ := exists_roots p t
  have z0 (n) : z n ≠ 0 := ne_zero_pow (NeZero.ne (p ^ n)) ((hz n).trans_ne h0)
  have root {n y} (hy : y ^ p ^ n = t) : ∃ a, y = R.pow n a • z n := by
    obtain ⟨m, -, hm⟩ := ((R.isPrimitiveRoot n).map_of_injective (algebraMap _ K).injective).eq_pow_of_pow_eq_one
      (ξ := y / z n) (by rw [div_pow, hy, hz, div_self h0])
    exact ⟨m, by rw [R.pow_eq_pow_iff.2 (map_natCast _ m), Algebra.smul_def, map_pow, hm, div_mul_cancel₀ _ (z0 n)]⟩
  have (g : G) : ∃ a, ∀ n, g • z n = R.pow n a • z n := by
    let A (n) := {a | g • z n = R.pow n a • z n}
    have closed (n) : IsClosed (A n) := isOpen_compl_iff.1 <|
      isLocallyConstant_toZModPow n {m | g • z n = R.ζ n ^ m.val • z n}ᶜ
    refine Set.nonempty_iInter.1 <| IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed A
      (fun n a (ha : _ = _) => show _ = _ from ?_) (fun n => root (by rw [← smul_pow', hz, ht])) (closed 0).isCompact closed
    rw [← succ, smul_pow', ha, smul_pow, R.pow_succ]
  choose η hη using this
  have unique {g n a} (h : g • z n = R.pow n a • z n) : (η g).toZModPow n = a.toZModPow n :=
    R.pow_eq_iff.1 (smul_left_injective _ (z0 n) ((hη g n).symm.trans h))
  refine ⟨η, Metric.continuous_iff'.2 fun g ε hε => ?_, fun g h => ?_, fun {g n y} hg hy => ?_⟩
  · obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hε
    filter_upwards [(constant n _ (hz n)).eventually_eq g] with h hh
    exact (dist_eq_norm _ _).trans_lt ((toZModPow_eq_iff.1 (unique (hh.trans (hη g n)))).trans_lt (by simpa using hn))
  · suffices η (g * h) = η h * cyclotomicCharacter (PadicAlgCl p) p (res p K g).toRingEquiv + η g by
      rw [this, cyclotomic]; push_cast; ring
    refine PadicInt.ext_of_toZModPow.1 fun n => unique ?_
    rw [mul_smul, hη, smul_const_smul, hη, R.pow_add, mul_smul, R.pow_mul, ← cyclotomicCharacter.spec p _ _ R.pow_pow]
    rfl
  · obtain ⟨a, rfl⟩ := root hy
    rw [smul_const_smul, hg, hη, AlgEquiv.one_apply, smul_comm]

end MainClauses.AnabelianReciprocity.ProP.Two.Gauss
