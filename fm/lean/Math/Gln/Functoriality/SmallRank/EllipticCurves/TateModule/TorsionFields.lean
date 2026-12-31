import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Defs
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.Statement
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.ParallelogramLaw
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace EllipticTateModule
namespace TorsionGaloisAction
variable {k : Fld} {W : WeierstrassCurve Qb} {g h : G}

theorem mem_Gal {K : Fld} : g ∈ Gal K ↔ ∀ x ∈ K, g x = x :=
  IntermediateField.mem_fixingSubgroup_iff K g

theorem map_eq (hO : IsEllipticCurveOver k W) (hg : g ∈ Gal k) : W.map (g : Qb →+* Qb) = W := by
  have fx := mem_Gal.1 hg
  ext
  · exact fx _ hO.a₁
  · exact fx _ hO.a₂
  · exact fx _ hO.a₃
  · exact fx _ hO.a₄
  · exact fx _ hO.a₆

theorem act_add (hP : T.PointMapAdditive) (hO : IsEllipticCurveOver k W) (hg : g ∈ Gal k) (P Q : Pt W) :
    act W g (P + Q) = act W g P + act W g Q :=
  ((hP Qb Qb W).1 g W (map_eq hO hg).symm).2.1 P Q

theorem act_some (hP : T.PointMapAdditive) (hO : IsEllipticCurveOver k W) (hg : g ∈ Gal k) {x y : Qb}
    (h : W.toAffine.Nonsingular x y) :
    ∃ h', act W g (.some x y h) = .some (g x) (g y) h' := by
  have inj := ((hP Qb Qb W).1 g W (map_eq hO hg).symm).1
  by_cases hn : W.toAffine.Nonsingular (g x) (g y)
  · exact ⟨hn, dif_pos hn⟩
  · exfalso
    have e : pm W W g (.some x y h) = pm W W g .zero := dif_neg hn
    exact absurd (inj e) (by simp)

theorem act_zero : act W g 0 = 0 := rfl

theorem act_mul (hP : T.PointMapAdditive) (hO : IsEllipticCurveOver k W) (hg : g ∈ Gal k) (hh : h ∈ Gal k) (P : Pt W) :
    act W (g * h) P = act W g (act W h P) := by
  cases P with
  | zero => rfl
  | some x y s =>
    obtain ⟨a, ea⟩ := act_some hP hO (mul_mem hg hh) s
    obtain ⟨b, eb⟩ := act_some hP hO hh s
    obtain ⟨c, ec⟩ := act_some hP hO hg b
    rw [ea, eb, ec]
    rfl

theorem act_one (hP : T.PointMapAdditive) (hO : IsEllipticCurveOver k W) (P : Pt W) : act W 1 P = P := by
  cases P with
  | zero => rfl
  | some x y s =>
    obtain ⟨a, ea⟩ := act_some hP hO (one_mem (Gal k)) s
    rw [ea]
    rfl

theorem mem_fix (hx : g x = x) : x ∈ IntermediateField.fixedField (Subgroup.zpowers g) := by
  rw [IntermediateField.mem_fixedField_iff]
  intro f hf
  exact (Subgroup.zpowers_le.2 (show g ∈ MulAction.stabilizer G x from hx)) hf

theorem mem_gal_torsionField_iff (hP : T.PointMapAdditive) (hO : IsEllipticCurveOver k W) (n : ℕ) :
    g ∈ Gal (tf k W n) ↔ g ∈ Gal k ∧ ∀ P : Pt W, n • P = 0 → act W g P = P := by
  constructor
  · intro hg
    have hk : g ∈ Gal k := mem_Gal.2 fun x hx => mem_Gal.1 hg x (le_sup_left (a := k) hx)
    refine ⟨hk, fun P hn => ?_⟩
    cases P with
    | zero => rfl
    | some x y s =>
      obtain ⟨a, ea⟩ := act_some hP hO hk s
      have hx : g x = x := mem_Gal.1 hg x (le_sup_right (a := k)
        (IntermediateField.subset_adjoin _ _ ⟨x, y, s, hn, Or.inl rfl⟩))
      have hy : g y = y := mem_Gal.1 hg y (le_sup_right (a := k)
        (IntermediateField.subset_adjoin _ _ ⟨x, y, s, hn, Or.inr rfl⟩))
      rw [ea]
      simp only [hx, hy]
  · rintro ⟨hk, ha⟩
    have hl : tf k W n ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
      refine sup_le ((IntermediateField.le_iff_le _ _).2 (Subgroup.zpowers_le.2 hk))
        (IntermediateField.adjoin_le_iff.2 ?_)
      rintro z ⟨x, y, s, hn, rfl | rfl⟩ <;>
      · obtain ⟨a, ea⟩ := act_some hP hO hk s
        have e := ha _ hn
        rw [ea] at e
        simp only [Affine.Point.some.injEq] at e
        first | exact mem_fix e.1 | exact mem_fix e.2
    exact (IntermediateField.le_iff_le _ _).1 hl (Subgroup.mem_zpowers g)

def yc : Pt W → Qb
  | .zero => 0
  | .some _ y _ => y

theorem finiteDimensional_torsionField₂ (h1 : T.N1) (hO : IsEllipticCurveOver k W) {n : ℕ} (hn : n ≠ 0) :
    FiniteDimensional ℚ (tf k W n) := by
  have hf : Finite {P : Pt W // n • P = 0} := (h1 Qb W n hO.ne hn).2.1
  have := hO.fd
  have : IsAlgClosure ℚ Qb := AlgebraicClosure.instIsAlgClosure ℚ
  have : Algebra.IsAlgebraic ℚ Qb := IsAlgClosure.isAlgebraic
  let S : Set Qb := {z | ∃ x y h, n • (.some x y h : Pt W) = 0 ∧ (z = x ∨ z = y)}
  have hS : S.Finite := by
    refine ((Set.finite_range fun P : {P : Pt W // n • P = 0} => xc P.1).union
      (Set.finite_range fun P : {P : Pt W // n • P = 0} => yc P.1)).subset ?_
    rintro z ⟨x, y, s, e, rfl | rfl⟩
    · exact Or.inl ⟨⟨_, e⟩, rfl⟩
    · exact Or.inr ⟨⟨_, e⟩, rfl⟩
  have : Finite S := hS
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := S)
    fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  exact IntermediateField.finiteDimensional_sup k _

theorem galOver_torsionField (hP : T.PointMapAdditive) (hO : IsEllipticCurveOver k W) (n : ℕ) : GalOver k (tf k W n) := by
  refine ⟨le_sup_left, fun g hg h hh => ?_⟩
  obtain ⟨hk, ha⟩ := (mem_gal_torsionField_iff hP hO n).1 hh
  refine (mem_gal_torsionField_iff hP hO n).2 ⟨mul_mem (mul_mem hg hk) (inv_mem hg), fun P hn => ?_⟩
  have hi := inv_mem hg
  have hs : ∀ (c : ℕ) (Q : Pt W), act W g⁻¹ (c • Q) = c • act W g⁻¹ Q := fun c Q => by
    induction c with
    | zero => simp [act_zero]
    | succ c ih => rw [succ_nsmul, act_add hP hO hi, ih, succ_nsmul]
  rw [act_mul hP hO (mul_mem hg hk) hi, act_mul hP hO hg hk, ha _ (by rw [← hs, hn]; rfl),
    ← act_mul hP hO hg hi, mul_inv_cancel, act_one hP hO]

end TorsionGaloisAction
end EllipticTateModule
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical Matrix
noncomputable section
namespace EllipticTateModule
namespace TorsionGaloisAction
variable {l : ℕ} [Fact l.Prime] {k : Fld} {W : WeierstrassCurve Qb} {g : G}
  {e : ℕ → Fin 2 → Pt W} {ρ : Rep 2 ℤ_[l]}

def aH (hP : T.PointMapAdditive) (hO : IsEllipticCurveOver k W) (hg : g ∈ Gal k) : Pt W →+ Pt W :=
  AddMonoidHom.mk' (act W g) (act_add hP hO hg)

theorem tateMatrix_congr {A : Type} [AddCommGroup A] {e : ℕ → Fin 2 → A} {f f' : A → A}
    {M : Matrix (Fin 2) (Fin 2) ℤ_[l]} (h : ∀ P, f P = f' P) (hM : Mx l e f M) : Mx l e f' M := by
  rwa [← funext h]

theorem tateMatrix_act_mul (hA : T.TA) (hP : T.PointMapAdditive) (hO : IsEllipticCurveOver k W) (he : Bas l e) {a b : G}
    (ha : a ∈ Gal k) (hb : b ∈ Gal k) {M M' : Matrix (Fin 2) (Fin 2) ℤ_[l]}
    (hM : Mx l e (act W a) M) (hM' : Mx l e (act W b) M') : Mx l e (act W (a * b)) (M * M') :=
  tateMatrix_congr (fun P => (act_mul hP hO ha hb P).symm)
    (((hA l (Pt W)).2 e he).2.2.1 (aH hP hO ha) (aH hP hO hb) M M' hM hM').1

theorem tateMatrix_act_unique (hA : T.TA) (hP : T.PointMapAdditive) (hO : IsEllipticCurveOver k W) (he : Bas l e) (hg : g ∈ Gal k)
    {M M' : Matrix (Fin 2) (Fin 2) ℤ_[l]} (hM : Mx l e (act W g) M) (hM' : Mx l e (act W g) M') :
    M = M' :=
  (((hA l (Pt W)).2 e he).1 (aH hP hO hg)).unique hM hM'

theorem tateMatrix_act_one (hA : T.TA) (hP : T.PointMapAdditive) (hO : IsEllipticCurveOver k W) (he : Bas l e) :
    Mx l e (act W 1) (1 : Matrix (Fin 2) (Fin 2) ℤ_[l]) :=
  tateMatrix_congr (fun P => (act_one hP hO P).symm) ((hA l (Pt W)).2 e he).2.1

theorem exists_rep (hA : T.TA) (hP : T.PointMapAdditive) (h1 : T.N1) (hO : IsEllipticCurveOver k W) (l : ℕ) [Fact l.Prime] :
    ∃ (e : ℕ → Fin 2 → Pt W) (ρ : Rep 2 ℤ_[l]), Tate k W e ρ := by
  have hl : l ≠ 0 := (Fact.out : l.Prime).ne_zero
  have hN := h1 Qb W l hO.ne hl
  obtain ⟨e, he⟩ := (hA l (Pt W)).1 hN.1 (hN.2.2 (Nat.cast_ne_zero.2 hl))
  have ex : ∀ g : G, ∃ R : GL (Fin 2) ℤ_[l], g ∈ Gal k → Mx l e (act W g) R.val := fun g => by
    by_cases hg : g ∈ Gal k
    · obtain ⟨M, hM, -⟩ := ((hA l (Pt W)).2 e he).1 (aH hP hO hg)
      obtain ⟨M', hM', -⟩ := ((hA l (Pt W)).2 e he).1 (aH hP hO (inv_mem hg))
      have hM₁ : Mx l e (act W g) M := hM
      have hM₂ : Mx l e (act W g⁻¹) M' := hM'
      have a := tateMatrix_act_mul hA hP hO he hg (inv_mem hg) hM₁ hM₂
      have b := tateMatrix_act_mul hA hP hO he (inv_mem hg) hg hM₂ hM₁
      rw [mul_inv_cancel] at a
      rw [inv_mul_cancel] at b
      have o := tateMatrix_act_one hA hP hO he
      exact ⟨⟨M, M', tateMatrix_act_unique hA hP hO he (one_mem _) a o, tateMatrix_act_unique hA hP hO he (one_mem _) b o⟩,
        fun _ => hM⟩
    · exact ⟨1, fun h => absurd h hg⟩
  choose ρ hρ using ex
  exact ⟨e, ρ, he, hρ⟩

theorem rho_mul (hA : T.TA) (hP : T.PointMapAdditive) (hO : IsEllipticCurveOver k W) (ht : Tate k W e ρ) :
    IsHom (Gal k) ρ := fun a ha b hb => Units.ext
  (tateMatrix_act_unique hA hP hO ht.1 (mul_mem ha hb) (ht.2 _ (mul_mem ha hb))
    (tateMatrix_act_mul hA hP hO ht.1 ha hb (ht.2 a ha) (ht.2 b hb)))

theorem tor (hA : T.TA) (hP : T.PointMapAdditive) (hO : IsEllipticCurveOver k W) (ht : Tate k W e ρ) (n : ℕ) (hg : g ∈ Gal k) :
    g ∈ Gal (tf k W (l ^ n)) ↔ ∀ i j, (l : ℤ_[l]) ^ n ∣ ((ρ g).val - 1) i j := by
  have c := ((hA l (Pt W)).2 e ht.1).2.2.2.1 (aH hP hO hg) _ n 1 (ht.2 g hg)
  simp only [Int.cast_one, one_smul] at c
  rw [mem_gal_torsionField_iff hP hO, ← c]
  exact ⟨fun h => h.2, fun h => ⟨hg, h⟩⟩

theorem iso (hA : T.TA) (hP : T.PointMapAdditive) (hO : IsEllipticCurveOver k W) (ht : Tate k W e ρ)
    {e' : ℕ → Fin 2 → Pt W} {ρ' : Rep 2 ℤ_[l]} (ht' : Tate k W e' ρ') : Iso (Gal k) ρ ρ' := by
  obtain ⟨X, hX⟩ := ((hA l (Pt W)).2 e ht.1).2.2.2.2.1 e' ht'.1
  refine ⟨X, fun g hg => Units.ext ?_⟩
  have h := hX (aH hP hO hg) _ (ht.2 g hg)
  have := tateMatrix_act_unique hA hP hO ht'.1 hg (ht'.2 g hg) h
  simpa using this

theorem isHom_dualRep (h : IsHom (Gal k) ρ) : IsHom (Gal k) (du ρ) := fun a ha b hb => by
  unfold du
  rw [← map_mul]
  congr 1
  apply Units.ext
  simp [h a ha b hb, Matrix.transpose_mul, mul_inv_rev]

theorem dvd_mid {d : ℤ_[l]} {A : Matrix (Fin 2) (Fin 2) ℤ_[l]} (hA : ∀ i j, d ∣ A i j)
    (B C : Matrix (Fin 2) (Fin 2) ℤ_[l]) (i j) : d ∣ (B * A * C) i j := by
  choose A' hA' using hA
  have : A = d • Matrix.of A' := by
    ext i j
    simp [hA']
  rw [this, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply]
  exact dvd_mul_right _ _

theorem nrm {x : ℤ_[l]} {n : ℕ} (h : (l : ℤ_[l]) ^ n ∣ x) : ‖x‖ ≤ ((l : ℝ)⁻¹) ^ n := by
  obtain ⟨c, rfl⟩ := h
  rw [norm_mul, norm_pow, PadicInt.norm_p]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one c)

theorem inv_sub (r s : GL (Fin 2) ℤ_[l]) :
    (s * r)⁻¹.val - s⁻¹.val = (-r⁻¹.val) * (r.val - 1) * s⁻¹.val := by
  have : r⁻¹.val * r.val = 1 := Units.inv_mul r
  simp only [mul_inv_rev, Units.val_mul, neg_mul, mul_sub, mul_one, this, sub_mul, one_mul]
  abel

theorem cont_entry (hA : T.TA) (hP : T.PointMapAdditive) (h1 : T.N1) (hO : IsEllipticCurveOver k W) (ht : Tate k W e ρ) (i j) :
    ContinuousOn (fun g => (ρ g)⁻¹.val i j) (Gal k : Set G) := by
  intro g₀ hg₀
  have hl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hl)
  have hn0 : l ^ n ≠ 0 := pow_ne_zero _ (Fact.out : l.Prime).ne_zero
  have := finiteDimensional_torsionField₂ h1 hO hn0
  have hU : IsOpen (Gal (tf k W (l ^ n)) : Set G) :=
    IntermediateField.fixingSubgroup_isOpen (tf k W (l ^ n))
  have hV := (hU.preimage (continuous_const_mul g₀⁻¹)).mem_nhds
    (show g₀⁻¹ * g₀ ∈ (Gal (tf k W (l ^ n)) : Set G) by
      rw [inv_mul_cancel]; exact one_mem (Gal (tf k W (l ^ n))))
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hV] with x hx hxk
  have hu : g₀⁻¹ * x ∈ Gal (tf k W (l ^ n)) := hx
  have huk : g₀⁻¹ * x ∈ Gal k := mul_mem (inv_mem hg₀) hxk
  have e1 : ρ x = ρ g₀ * ρ (g₀⁻¹ * x) := by
    rw [← rho_mul hA hP hO ht _ hg₀ _ huk, mul_inv_cancel_left]
  have d := dvd_mid ((tor hA hP hO ht n huk).1 hu) (-(ρ (g₀⁻¹ * x))⁻¹.val) (ρ g₀)⁻¹.val i j
  rw [← inv_sub, ← e1] at d
  rw [dist_eq_norm]
  exact (nrm (by simpa using d)).trans_lt hn

theorem cont (hA : T.TA) (hP : T.PointMapAdditive) (h1 : T.N1) (hO : IsEllipticCurveOver k W) (ht : Tate k W e ρ) :
    ContinuousOn (fun g => ((gen (du ρ) g).val : Matrix (Fin 2) (Fin 2) (Ql l))) (Gal k : Set G) := by
  have hφ : Continuous fun x : ℤ_[l] => algebraMap ℚ_[l] (Ql l) (x : ℚ_[l]) :=
    (Isometry.of_dist_eq fun a b => by
      simp only [dist_eq_norm, ← map_sub, ← PadicInt.coe_sub, norm_algebraMap']
      rfl).continuous
  refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
  exact hφ.comp_continuousOn (cont_entry hA hP h1 hO ht j i)

end TorsionGaloisAction
end EllipticTateModule
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical Matrix Pointwise
noncomputable section
namespace EllipticTateModule
variable {l : ℕ} [Fact l.Prime]
def ez (l : ℕ) [Fact l.Prime] (g : G) : ℤ_[l]ˣ := cyclotomicCharacter Qb l g.toRingEquiv
def um (l : ℕ) [Fact l.Prime] : ℤ_[l]ˣ →* (ZMod l)ˣ := Units.map PadicInt.toZMod.toMonoidHom
def IsOpenKernelHom {A : Type} [Monoid A] (H : Subgroup G) (r : G → A) : Prop :=
  IsHom H r ∧ ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ H ⊓ Gal N, r g = 1
def IsContinuousPadicChar (H : Subgroup G) (θ : G → ℤ_[l]ˣ) : Prop := IsHom H θ ∧
  ∀ n : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ H ⊓ Gal N, (l : ℤ_[l]) ^ n ∣ (θ g : ℤ_[l]) - 1
structure IsQuadraticExtensionFld (F M : Fld) : Prop where
  le : F ≤ M
  fd : FiniteDimensional ℚ M
  two : ∀ g ∈ Gal F, ∀ h ∈ Gal F, g ∉ Gal M → h ∉ Gal M → g * h ∈ Gal M
  ne : ∃ s ∈ Gal F, s ∉ Gal M
def IsComplexConjugation₄ (c : G) : Prop := ∃ φ : Qb →+* ℂ, ∀ z, φ (c z) = star (φ z)
structure IsCMTypeCharacter (F M : Fld) (θ : G → ℤ_[l]ˣ) : Prop where
  cz : IsContinuousPadicChar (Gal M) θ
  nrm : ∀ s ∈ Gal F, s ∉ Gal M → ∀ g ∈ Gal M, θ g * θ (s * g * s⁻¹) = ez l g
  ell : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → (∀ g ∈ Ine P, θ g = ez l g) ∨ ∀ g ∈ Ine P, θ g = 1
  fin : ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ g ∈ Ine P ⊓ Gal M, θ g = 1
def Mon {A : Type} [CommRing A] (F M : Fld) (θ : G → Aˣ) (r : Rep 2 A) : Prop :=
  ∃ X : GL (Fin 2) A, ∃ s ∈ Gal F, s ∉ Gal M ∧ ∀ g ∈ Gal F,
    (g ∈ Gal M → (X * r g * X⁻¹).val = !![(θ g : A), 0; 0, θ (s * g * s⁻¹)]) ∧
    (g ∉ Gal M → (X * r g * X⁻¹).val 0 0 = 0 ∧ (X * r g * X⁻¹).val 1 1 = 0)
def Cen (H : Subgroup G) (r : Rep 2 (ZMod l)) : Prop :=
  ∀ d : (ZMod l)ˣ, ∃ X : GL (Fin 2) (ZMod l), X.val.det = d ∧ ∀ g ∈ H, X * r g = r g * X
def TorIso (k : Fld) (H : Subgroup G) (A : WeierstrassCurve Qb) (r : Rep 2 (ZMod l)) : Prop :=
  ∀ e (ρ : Rep 2 ℤ_[l]), Tate k A e ρ → Iso H (md ρ) r
def E₁ : WeierstrassCurve Qb := ⟨0, 0, 0, -1, 0⟩

namespace T
def TwistedModularCurvePoint : Prop := ∀ (l l' : ℕ) [Fact l.Prime] [Fact l'.Prime] (F : Fld) (W : WeierstrassCurve Qb) e (ρ : Rep 2 ℤ_[l])
  (r : Rep 2 (ZMod l')) (S : Finset (Ideal Zb)) (A : Ideal Zb → WeierstrassCurve Qb), TR F → IsEllipticCurveOver F W → 5 < l → 5 < l' →
  l ≠ l' → Tate F W e ρ → IsOpenKernelHom (Gal F) r → (∀ g ∈ Gal F, (r g).val.det = um l' (ez l' g)) →
  (∀ P ∈ S, P.IsMaximal ∧ IsEllipticCurveOver F (A P) ∧ (∃ a, GoodAt F (A P) P a) ∧
    (A P = W ∨ loc F P ≤ Gal (tf F W l) ⊓ Gal (tf F (A P) l)) ∧ TorIso F (loc F P) (A P) r ∧ Cen (loc F P) r) →
  ∃ (F' : Fld) (A' : WeierstrassCurve Qb), F ≤ F' ∧ TR F' ∧ IsEllipticCurveOver F' A' ∧
    (∀ P ∈ S, ∀ g ∈ Gal F, loc F (g • P) ≤ Gal F' ∧ ∃ a, GoodAt F' A' (g • P) a) ∧
    TorIso F' (Gal F') A' (md ρ) ∧ TorIso F' (Gal F') A' r
def CyclotomicPowerReciprocity : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (A : Type) [CommGroup A] (e : ℤ_[l]ˣ →* A) (χ : G → A)
  (n : (k →+* ℚ_[l]) → ℤ) (N h : ℕ) (π : 𝓞 k) (P₀ : Ideal Zb) (φ : G), FiniteDimensional ℚ k → SplC l k →
  IsOpenKernelHom (Gal k) χ → (∀ (τ : k →+* ℚ_[l]) (P : Ideal Zb), P.IsMaximal → (l : Zb) ∈ P →
    (∀ x : 𝓞 k, x ∈ P.under (𝓞 k) ↔ ‖τ x‖ < 1) → ∀ g ∈ Ine P, χ g = e (ez l g) ^ n τ) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal k, χ g ^ N = 1) →
  P₀.IsMaximal → (l : Zb) ∉ P₀ → IsFrob k P₀ φ → Ideal.span {π} = P₀.under (𝓞 k) ^ h →
  ∃ u : (k →+* ℚ_[l]) → ℤ_[l]ˣ, (∀ τ, ((u τ : ℤ_[l]) : ℚ_[l]) = τ π) ∧
    χ φ ^ (2 * N * h) = ∏ᶠ τ, e (u τ) ^ (2 * N * n τ)
def AbelianInertiaImages : Prop := (∀ (k : Fld) (A : Type) [CommGroup A] (χ : G → A) (p : ℕ) (P : Ideal Zb), FiniteDimensional ℚ k →
    p.Prime → P.IsMaximal → (p : Zb) ∈ P → IsOpenKernelHom (loc k P) χ → ∀ g ∈ Ine P ⊓ Gal k, ∃ b : ℕ, χ g ^ ((normOfPlaceUnder k P - 1) * p ^ b) = 1) ∧
  (∀ (l : ℕ) [Fact l.Prime] (P : Ideal Zb), P.IsMaximal → (l : Zb) ∈ P → ∀ u, ∃ g ∈ Ine P, ez l g = u) ∧
  (∀ (k : Fld) (P : Ideal Zb), FiniteDimensional ℚ k → P.IsMaximal → ∃ φ, IsFrob k P φ) ∧
  ∀ (k N : Fld) (P : Ideal Zb) (φ : G), FiniteDimensional ℚ k → FiniteDimensional ℚ N → P.IsMaximal → IsFrob k P φ →
    φ ∈ loc k P ∧ ∀ g ∈ loc k P, ∃ (m : ℕ) (i h : G), i ∈ Ine P ⊓ Gal k ∧ h ∈ Gal N ∧ g = φ ^ m * i * h
def SplitPrimesBoundedPPart : Prop := (∀ (N : Fld) (B : Finset ℕ), FiniteDimensional ℚ N → ∃ c : ℕ, ∀ b : ℕ, ∃ l : ℕ, l.Prime ∧ b < l ∧
    SplC l N ∧ ∀ p ∈ B, p.Prime → ¬ p ^ c ∣ l - 1) ∧
  ∀ (N : Fld) (B : Finset ℕ) (b : ℕ) (s : ℤˣ), FiniteDimensional ℚ N → ∃ (d : ℕ) (δ : Qb), d.Prime ∧ b < d ∧
    (s * d : ℤ) % 8 = 1 ∧ δ ^ 2 = ((s * d : ℤ) : Qb) ∧ (∀ p ∈ B, p.Prime → SplC p (IntermediateField.adjoin ℚ {δ})) ∧
    (∃ g ∈ Gal N, g ∉ Gal (IntermediateField.adjoin ℚ {δ})) ∧
    ∀ P : Ideal Zb, P.IsMaximal → (d : Zb) ∉ P → Ine P ≤ Gal (IntermediateField.adjoin ℚ {δ})
def HalfCartanSubgroups : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (H : Subgroup (GL (Fin 2) (ZMod l))), C < l →
  ((∀ a : (ZMod l)ˣ, ∃ h ∈ H, h.val 1 0 = 0 ∧ h.val 1 1 = 1 ∧ h.val 0 0 = a) →
    (∀ s : GL (Fin 2) (ZMod l), s.val.det = 1 → s ∈ H) ∨ ∃ X : GL (Fin 2) (ZMod l),
      (∀ h ∈ H, (X * h * X⁻¹).val 1 0 = 0) ∨ ∀ h ∈ H, ((X * h * X⁻¹).val 1 0 = 0 ∧ (X * h * X⁻¹).val 0 1 = 0) ∨
        ((X * h * X⁻¹).val 0 0 = 0 ∧ (X * h * X⁻¹).val 1 1 = 0)) ∧
  ((∀ s : GL (Fin 2) (ZMod l), s.val.det = 1 → ∀ h ∈ H, s * h * s⁻¹ ∈ H) → (∃ h ∈ H, ∀ c : ZMod l, h.val ≠ c • 1) →
    ∀ s : GL (Fin 2) (ZMod l), s.val.det = 1 → s ∈ H)
def ImaginaryQuadraticCMCharExists : Prop := ∀ (r : ℕ) (δ : Qb) (B : Finset ℕ), r.Prime → 3 < r → r % 4 = 3 → δ ^ 2 = -(r : Qb) →
  ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ (l : ℕ) [Fact l.Prime], SplC l N → l ≠ r → l ≠ 2 → l ∉ B →
    ∃ ψ : G → ℤ_[l]ˣ, IsCMTypeCharacter ⊥ (IntermediateField.adjoin ℚ {δ}) ψ ∧
      ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → (r : Zb) ∉ P →
        (∀ g ∈ Ine P ⊓ Gal (IntermediateField.adjoin ℚ {δ}), ψ g = 1) ∧
        (¬ Off B P → ∀ g ∈ loc (IntermediateField.adjoin ℚ {δ}) P, IsSquare (ψ g))
def GrunwaldWangUnramified : Prop := ∀ (k : Fld) (A : Type) [CommGroup A] [Finite A] [IsCyclic A] (S : Finset (Ideal Zb))
  (c : Ideal Zb → A) (B : Finset ℕ), FiniteDimensional ℚ k → (∀ c, IsComplexConjugation₄ c → c ∉ Gal k) →
  (∀ z ∈ k, z ^ Nat.card A = 1 → z ^ 2 = 1) → (∀ P ∈ S, P.IsMaximal ∧ ¬ Off B P ∧
    (IsSquare (c P) ∨ (Nat.card A : Zb) ∉ P) ∧ ∀ P' ∈ S, Same k P P' → P = P') →
  ∃ χ : G → A, IsOpenKernelHom (Gal k) χ ∧ (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → ∀ g ∈ Ine P ⊓ Gal k, χ g = 1) ∧
    ∀ P ∈ S, ∀ φ, IsFrob k P φ → χ φ = c P
def TwistToPrescribedValues : Prop := ∀ (l : ℕ) [Fact l.Prime] (F M : Fld) (ψ : G → ℤ_[l]ˣ) (S : Finset (Ideal Zb)) (φ : Ideal Zb → G)
  (α : Ideal Zb → (ZMod l)ˣ) (B : Finset ℕ), TR F → IsQuadraticExtensionFld F M → (∀ c, IsComplexConjugation₄ c → c ∉ Gal M) →
  (∀ z ∈ M, z ^ (l - 1) = 1 → z ^ 2 = 1) → SplC l M → l ∈ B → IsCMTypeCharacter F M ψ →
  (∀ P ∈ S, P.IsMaximal ∧ ¬ Off B P ∧ loc F P ≤ Gal M ∧ IsFrob F P (φ P) ∧
    (IsSquare (α P / um l (ψ (φ P))) ∨ (l : Zb) ∈ P) ∧ ∀ P' ∈ S, Same F P P' → P = P') →
  ∃ (θ : G → ℤ_[l]ˣ) (r : Rep 2 (ZMod l)), IsCMTypeCharacter F M θ ∧
    (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → ∀ g ∈ Ine P ⊓ Gal M, θ g = ψ g) ∧ (∀ P ∈ S, um l (θ (φ P)) = α P) ∧
    IsOpenKernelHom (Gal F) r ∧ (∀ g ∈ Gal F, (r g).val.det = um l (ez l g)) ∧ Mon F M (fun g => um l (θ g)) r
def E1S : Prop := IsEllipticCurveOver ⊥ E₁ ∧ (∀ P : Ideal Zb, P.IsMaximal → (2 : Zb) ∉ P → ∃ a, GoodAt ⊥ E₁ P a) ∧
  ∃ (C : ℕ) (N : Fld), FiniteDimensional ℚ N ∧ ∀ (l : ℕ) [Fact l.Prime] (k : Fld)
  (P : Ideal Zb), C < l → SplC l N → SplC l k → FiniteDimensional ℚ k → P.IsMaximal → (l : Zb) ∈ P →
  ∃ (χ χ' : G → (ZMod l)ˣ) (r : Rep 2 (ZMod l)), IsOpenKernelHom (Dec P) χ ∧ IsOpenKernelHom (Dec P) χ' ∧
    (∀ g ∈ Dec P, χ g * χ' g = um l (ez l g)) ∧ (∀ g ∈ Ine P, χ' g = 1) ∧
    (∀ g, (r g).val = !![(χ g : ZMod l), 0; 0, χ' g]) ∧ TorIso k (Dec P) E₁ r
def DihedralTateInducedCM : Prop := ∀ (F : Fld) (W : WeierstrassCurve Qb), TR F → IsEllipticCurveOver F W → IsDihedralCurve F W → ∃ M : Fld, IsQuadraticExtensionFld F M ∧
  (∀ c, IsComplexConjugation₄ c → c ∉ Gal M) ∧ (∀ P a, P.IsMaximal → GoodAt F W P a → Ine P ⊓ Gal F ≤ Gal M) ∧
  ∃ (C : ℕ) (N : Fld), FiniteDimensional ℚ N ∧ ∀ (l : ℕ) [Fact l.Prime] e (ρ : Rep 2 ℤ_[l]), C < l → SplC l N →
    Tate F W e ρ → ∃ θ : G → ℤ_[l]ˣ, IsCMTypeCharacter F M θ ∧ Mon F M (fun g => um l (θ g)) (md ρ) ∧
      ∀ g ∈ Gal M, ρ g = 1 → θ g = 1
end T
end EllipticTateModule
end
end
section
open scoped Matrix
namespace EllipticTateModule.Se
variable {l : ℕ} [Fact l.Prime] {H : Subgroup (GL (Fin 2) (ZMod l))} {M M' : Matrix (Fin 2) (Fin 2) (ZMod l)}
  {p q r s : ZMod l}
def In (H : Subgroup (GL (Fin 2) (ZMod l))) (M : Matrix (Fin 2) (Fin 2) (ZMod l)) : Prop := ∃ h ∈ H, h.val = M
def SL (H : Subgroup (GL (Fin 2) (ZMod l))) : Prop := ∀ s : GL (Fin 2) (ZMod l), s.val.det = 1 → s ∈ H
def Con (H : Subgroup (GL (Fin 2) (ZMod l))) : Prop := SL H ∨ ∃ X : GL (Fin 2) (ZMod l),
  (∀ h ∈ H, (X * h * X⁻¹).val 1 0 = 0) ∨ ∀ h ∈ H, ((X * h * X⁻¹).val 1 0 = 0 ∧ (X * h * X⁻¹).val 0 1 = 0) ∨
    ((X * h * X⁻¹).val 0 0 = 0 ∧ (X * h * X⁻¹).val 1 1 = 0)
lemma In.mul (a : In H M) (b : In H M') : In H (M * M') := by
  obtain ⟨g, a, rfl⟩ := a; obtain ⟨h, b, rfl⟩ := b; exact ⟨_, mul_mem a b, rfl⟩
lemma In.pow (a : In H M) (n : ℕ) : In H (M ^ n) := by
  obtain ⟨g, a, rfl⟩ := a; exact ⟨_, pow_mem a n, rfl⟩
lemma In.inv (a : In H M) (e : M * M' = 1) : In H M' := by
  obtain ⟨g, a, rfl⟩ := a; exact ⟨_, inv_mem a, Units.inv_eq_of_mul_eq_one_right e⟩
lemma In.of (a : In H M) (e : ∀ i j, M i j = M' i j) : In H M' := Matrix.ext e ▸ a
lemma In.det (a : In H !![p, q; r, s]) : p * s - q * r ≠ 0 := by
  obtain ⟨g, -, e⟩ := a; simpa [e] using (Matrix.isUnits_det_units g).ne_zero
lemma In.eta {h} (a : h ∈ H) : In H !![h.val 0 0, h.val 0 1; h.val 1 0, h.val 1 1] := ⟨h, a, Matrix.eta_fin_two _⟩
lemma nz (hl : 120 < l) (n : ℕ) [n.AtLeastTwo] (h : OfNat.ofNat n ≤ 120 := by norm_num) : (OfNat.ofNat n : ZMod l) ≠ 0 := fun e =>
  absurd (Nat.le_of_dvd (Nat.AtLeastTwo.one_lt.trans' one_pos) ((ZMod.natCast_eq_zero_iff n l).1 e)) (by
    change n ≤ 120 at h; omega)

lemma gen (U : ∀ t, In H !![1, t; 0, 1]) (L : ∀ t, In H !![1, 0; t, 1]) : SL H := fun s hs => by
  obtain ⟨g, a, e⟩ := Matrix.SL2.transvection_induction (fun A => In H A.val) (fun i j h c => by
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | skip
    · exact (U c).of (by simp [Fin.forall_fin_two, Matrix.SpecialLinearGroup.transvection_coe])
    · exact (L c).of (by simp [Fin.forall_fin_two, Matrix.SpecialLinearGroup.transvection_coe]))
    (fun _ _ => In.mul) ⟨s.val, hs⟩
  exact Units.ext e ▸ a

lemma Con.cj {X Y : Matrix (Fin 2) (Fin 2) (ZMod l)} (e : X * Y = 1)
    (h : ∀ H', (∀ M, In H M → In H' (X * M * Y)) → Con H') : Con H := by
  let Z : GL (Fin 2) (ZMod l) := ⟨X, Y, e, mul_eq_one_comm.1 e⟩
  have m : ∀ g, Z * g * Z⁻¹ ∈ H.map (MulAut.conj Z).toMonoidHom ↔ g ∈ H := fun g =>
    Subgroup.mem_map_iff_mem (f := (MulAut.conj Z).toMonoidHom) (MulAut.conj Z).injective
  rcases h _ (fun M ⟨g, a, b⟩ => ⟨_, (m g).2 a, b ▸ rfl⟩) with h | ⟨W, h⟩
  · exact .inl fun s hs => (m s).1 (h _ (by rw [Units.val_mul, Units.val_mul, Matrix.det_units_conj, hs]))
  · have k : ∀ g, W * Z * g * (W * Z)⁻¹ = W * (Z * g * Z⁻¹) * W⁻¹ := fun g => by group
    exact .inr ⟨W * Z, by simp only [k]; exact h.imp (fun h g a => h _ ((m g).2 a)) fun h g a => h _ ((m g).2 a)⟩

lemma up_pow (c q : ZMod l) (n : ℕ) : !![c, c * q; 0, c] ^ n = !![c ^ n, c ^ n * n * q; 0, c ^ n] := by
  induction n with
  | zero => simp [Matrix.one_fin_two]
  | succ n ih => rw [pow_succ, ih]; simp [pow_succ]; ring_nf

lemma conU (c : ZMod l) (hq : q ≠ 0) (a : In H !![c, q; 0, c]) : Con H := by
  have c0 : c ≠ 0 := by simpa using a.det
  have U : ∀ t, In H !![1, t; 0, 1] := fun t => by
    have := (a.of (M' := !![c, c * (q / c); 0, c]) (by simp [mul_div_cancel₀ _ c0])).pow ((l - 1) * (-t * c / q).val)
    rw [up_pow, pow_mul, ZMod.pow_card_sub_one_eq_one c0] at this
    exact this.of (by simp [Fin.forall_fin_two, Nat.cast_pred (Fact.out : l.Prime).pos]; field_simp)
  by_cases h : ∀ h ∈ H, h.val 1 0 = 0
  · exact .inr ⟨1, .inl (by simpa using h)⟩
  push Not at h; obtain ⟨h, b, r0⟩ := h
  have b := In.eta b
  generalize h.val 0 0 = p, h.val 0 1 = q, h.val 1 0 = r, h.val 1 1 = s at b r0
  have w : In H !![0, q - p * s / r; r, 0] := (((U (-p / r)).mul b).mul (U (-s / r))).of (by
    simp [Fin.forall_fin_two]; field_simp; refine ⟨⟨?_, ?_⟩, ?_⟩ <;> ring)
  generalize q - p * s / r = u at w
  have u0 : u ≠ 0 := fun e => by simpa [e] using w.det
  exact .inl (gen U fun t => ((w.mul (U (t * u / r))).mul (w.inv (M' := !![0, r⁻¹; u⁻¹, 0])
    (by simp [u0, r0, Matrix.one_fin_two]))).of (by simp [Fin.forall_fin_two, u0, r0]; field_simp))

lemma conT (hl : 120 < l) (a : In H !![p, q; r, s]) (h : q ≠ 0 ∨ r ≠ 0) (e : (p - s) ^ 2 + 4 * q * r = 0) : Con H := by
  have := nz hl 2
  wlog hq : q ≠ 0 generalizing H p q r s
  · exact Con.cj (X := !![0, 1; 1, 0]) (Y := !![0, 1; 1, 0]) (by simp [Matrix.one_fin_two]) fun H' k =>
      this (p := s) (q := r) (r := q) (s := p) ((k _ a).of (by simp)) h.symm (by linear_combination e) (h.resolve_left hq)
  refine Con.cj (X := !![1, 0; -((s - p) / (2 * q)), 1]) (Y := !![1, 0; (s - p) / (2 * q), 1])
    (by simp [Matrix.one_fin_two]) fun H' k => conU ((p + s) / 2) hq ((k _ a).of ?_)
  simp [Fin.forall_fin_two]; field_simp
  refine ⟨by ring, by linear_combination e, by ring⟩

lemma quad (hl : 120 < l) {D w : ZMod l} (hD : D ≠ 0) (h : p ≠ 0 ∨ s ≠ 0) (e : w * w = D * (D - p * s)) :
    ∃ a, a ≠ 0 ∧ (a * p + s) ^ 2 = 4 * a * D := by
  have := nz hl 4
  by_cases hp : p = 0
  · have := h.resolve_left (not_not.2 hp)
    exact ⟨s ^ 2 / (4 * D), by positivity, by simp [hp]; field_simp⟩
  wlog k : 2 * D - p * s + 2 * w ≠ 0 generalizing w
  · refine this (w := -w) (by simpa using e) fun k' => hD (pow_eq_zero_iff two_ne_zero |>.1 (mul_left_cancel₀ (nz hl 16) ?_))
    push Not at k
    linear_combination 16 * e + 8 * D * (k + k') - 4 * w * (k - k')
  exact ⟨(2 * D - p * s + 2 * w) / p ^ 2, by positivity, by field_simp; linear_combination 4 * e⟩

lemma conS (hl : 120 < l) (T : ∀ a, a ≠ 0 → In H !![a, 0; 0, 1]) (a : In H !![p, q; r, s]) (h : q ≠ 0 ∨ r ≠ 0)
    (h' : p ≠ 0 ∨ s ≠ 0) (w : ZMod l) (e : w * w = -(p * s - q * r) * (q * r)) : Con H := by
  obtain ⟨c, c0, k⟩ := quad hl a.det h' (w := w) (by linear_combination e)
  exact conT hl (p := c * p) (q := c * q) (r := r) (s := s) (((T c c0).mul a).of (by simp))
    (h.imp_left (mul_ne_zero c0)) (by linear_combination k)

lemma conD (hl : 120 < l) (T : ∀ a, a ≠ 0 → In H !![a, 0; 0, 1]) : Con H := by
  by_contra n
  refine n (.inr ⟨1, .inr fun h b => by_contra fun k => n ?_⟩)
  have b := In.eta b
  simp only [one_mul, inv_one, mul_one, not_or, not_and_or] at k
  generalize h.val 0 0 = p, h.val 0 1 = q, h.val 1 0 = r, h.val 1 1 = s at b k
  by_cases z : q * r = 0
  · exact conS hl T b k.1.symm k.2 0 (by simp [z])
  by_cases hp : p = 0
  · exact conS hl T b k.1.symm k.2 (q * r) (by simp [hp])
  obtain ⟨c, c0, f⟩ : ∃ c : ZMod l, c ≠ 0 ∧ (p ^ 2 * c ^ 2 - 1) * (s - p * q * r * c ^ 2) ≠ 0 := by
    by_contra! f
    refine mul_ne_zero (nz hl 120) (mul_ne_zero (pow_ne_zero 3 hp) z) ?_
    linear_combination -5 * f 1 one_ne_zero + 8 * f 2 (nz hl 2) - 3 * f 3 (nz hl 3)
  obtain ⟨f, f'⟩ := mul_ne_zero_iff.1 f
  exact conS hl T (p := -(q * r) * (p ^ 2 * c ^ 2 - 1)) (q := q * (s - p * q * r * c ^ 2)) (r := r * (s - p * q * r * c ^ 2))
    (s := s ^ 2 - (q * r * c) ^ 2) (((b.mul (T (-(q * r) * c ^ 2) (by simp only [ne_eq, mul_eq_zero, neg_eq_zero] at z ⊢; simp [z, c0]))).mul b).of (by
      simp [Fin.forall_fin_two]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> ring))
    (.inl (mul_ne_zero (left_ne_zero_of_mul z) f')) (.inl (mul_ne_zero (neg_ne_zero.2 z) f))
    (q * r * c * (p * s - q * r) * (s - p * q * r * c ^ 2)) (by ring)
end EllipticTateModule.Se
end
section
open scoped Matrix
namespace EllipticTateModule.Se
variable {l : ℕ} [Fact l.Prime] {H : Subgroup (GL (Fin 2) (ZMod l))} {M : Matrix (Fin 2) (Fin 2) (ZMod l)}
  {p q r s : ZMod l}

lemma diag_one_pow (c : ZMod l) (n : ℕ) : !![c, 0; 0, 1] ^ n = !![c ^ n, 0; 0, 1] := by
  induction n with
  | zero => simp [Matrix.one_fin_two]
  | succ n ih => rw [pow_succ, ih]; simp [pow_succ]

lemma conH (hl : 120 < l) (h : ∀ a : (ZMod l)ˣ, ∃ h ∈ H, h.val 1 0 = 0 ∧ h.val 1 1 = 1 ∧ h.val 0 0 = a) : Con H := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod l)ˣ)
  have pw : ∀ u : (ZMod l)ˣ, ∃ n : ℕ, g ^ n = u := fun u => mem_powers_iff_mem_zpowers.2 (hg u)
  obtain ⟨x, a, k0, k1, k2⟩ := h g
  have b := In.eta a
  rw [k0, k1, k2] at b
  generalize x.val 0 1 = q at b
  have g1 : (g : ZMod l) - 1 ≠ 0 := fun e => by
    have e1 : g = 1 := Units.ext (by simpa using sub_eq_zero.1 e)
    obtain ⟨n, hn⟩ := pw (Units.mk0 2 (nz hl 2))
    have := congrArg Units.val hn
    simp only [e1, one_pow, Units.val_one, Units.val_mk0] at this
    exact one_ne_zero (by linear_combination -this)
  refine Con.cj (X := !![1, q / ((g : ZMod l) - 1); 0, 1]) (Y := !![1, -(q / ((g : ZMod l) - 1)); 0, 1])
    (by simp [Matrix.one_fin_two]) fun H' k => conD hl fun a a0 => ?_
  have t : In H' !![(g : ZMod l), 0; 0, 1] := (k _ b).of (by simp [Fin.forall_fin_two]; field_simp; ring)
  obtain ⟨n, hn⟩ := pw (Units.mk0 a a0)
  have := t.pow n
  rw [diag_one_pow] at this
  have e := congrArg Units.val hn
  simp only [Units.val_pow_eq_pow_val, Units.val_mk0] at e
  rwa [e] at this

lemma conN (hl : 120 < l) (hN : ∀ s : GL (Fin 2) (ZMod l), s.val.det = 1 → ∀ h ∈ H, s * h * s⁻¹ ∈ H)
    {h} (a : h ∈ H) (b : ∀ c : ZMod l, h.val ≠ c • 1) : SL H := by
  have N : ∀ {M S S' : Matrix (Fin 2) (Fin 2) (ZMod l)}, In H M → S * S' = 1 → S.det = 1 → In H (S * M * S') := by
    rintro M S S' ⟨g, a, rfl⟩ e d
    exact ⟨_, hN ⟨S, S', e, mul_eq_one_comm.1 e⟩ d g a, rfl⟩
  have := nz hl 2; have := nz hl 4; have := nz hl 15; have := nz hl 16
  have A : ∃ p q r s : ZMod l, r ≠ 0 ∧ In H !![p, q; r, s] := by
    have c := In.eta a
    by_cases r0 : h.val 1 0 = 0
    · by_cases q0 : h.val 0 1 = 0
      · have : h.val 0 0 - h.val 1 1 ≠ 0 := fun e => b (h.val 0 0) (by
          rw [← Matrix.ext_iff]; simp [Fin.forall_fin_two, r0, q0, sub_eq_zero.1 e |>.symm])
        exact ⟨h.val 0 0, 0, h.val 0 0 - h.val 1 1, h.val 1 1, this, (N (S := !![1, 0; 1, 1]) (S' := !![1, 0; -1, 1]) c (by simp [Matrix.one_fin_two])
          (by simp [Matrix.det_fin_two])).of (by simp [r0, q0, sub_eq_add_neg])⟩
      · exact ⟨h.val 1 1, 0, -h.val 0 1, h.val 0 0, neg_ne_zero.2 q0, (N (S := !![0, 1; -1, 0]) (S' := !![0, -1; 1, 0]) c (by simp [Matrix.one_fin_two])
          (by simp [Matrix.det_fin_two])).of (by simp [r0])⟩
    · exact ⟨_, _, _, _, r0, c⟩
  obtain ⟨p, q, r, s, r0, c⟩ := A
  have B : In H !![0, q - p * s / r; r, s + p] := (N (S := !![1, -p / r; 0, 1]) (S' := !![1, p / r; 0, 1]) c
    (by simp [Matrix.one_fin_two]; field_simp; simp) (by simp [Matrix.det_fin_two])).of (by
      simp [Fin.forall_fin_two]; field_simp; refine ⟨⟨?_, ?_⟩, ?_⟩ <;> ring)
  generalize q - p * s / r = u, s + p = v at B
  have u0 : u ≠ 0 := fun e => by simpa [e] using B.det
  have C : In H !![0, 4 * u; r / 4, v] := (N (S := !![2, 0; 0, 2⁻¹]) (S' := !![2⁻¹, 0; 0, 2]) B
    (by simp [Matrix.one_fin_two, *]) (by simp [Matrix.det_fin_two, *])).of (by
      simp [Fin.forall_fin_two]; field_simp; norm_num)
  have D := C.mul (B.inv (M' := !![-v / (u * r), r⁻¹; u⁻¹, 0]) (by
    simp [Matrix.one_fin_two, *]; field_simp; simp))
  have D' : In H !![4, 0; 3 * v / (4 * u), 4⁻¹] := D.of (by simp [Fin.forall_fin_two]; field_simp; norm_num)
  generalize 3 * v / (4 * u) = x at D'
  have L : ∀ t, In H !![1, 0; t, 1] := fun t => by
    have E := (N (S := !![1, 0; 16 * t / 15, 1]) (S' := !![1, 0; -(16 * t / 15), 1]) D' (by simp [Matrix.one_fin_two])
      (by simp [Matrix.det_fin_two])).mul (D'.inv (M' := !![4⁻¹, 0; -x, 4]) (by simp [Matrix.one_fin_two, *]; try ring))
    exact E.of (by simp [Fin.forall_fin_two, *]; field_simp; ring)
  exact gen (fun t => (N (S := !![0, 1; -1, 0]) (S' := !![0, -1; 1, 0]) (L (-t)) (by simp [Matrix.one_fin_two])
    (by simp [Matrix.det_fin_two])).of (by simp)) L
end EllipticTateModule.Se
namespace EllipticTateModule
theorem Se.halfCartanSubgroups_holds : T.HalfCartanSubgroups := ⟨120, fun _ _ _ hl => ⟨fun h => Se.conH hl h, fun hN ⟨_, a, b⟩ => Se.conN hl hN a b⟩⟩
end EllipticTateModule
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Matrix
noncomputable section
namespace EllipticTateModule.DihedralCaseInduction
variable {l : ℕ} [Fact l.Prime]

abbrev GLz (l : ℕ) [Fact l.Prime] := GL (Fin 2) ℤ_[l]

def cj (Z : GLz l) (r : Rep 2 ℤ_[l]) (g : G) : Matrix (Fin 2) (Fin 2) ℤ_[l] := (Z * r g * Z⁻¹).val

lemma trace_conjMatrix_rep (Z : GLz l) (r : Rep 2 ℤ_[l]) (g : G) : (cj Z r g).trace = (r g).val.trace := by
  have e : Z⁻¹.val * Z.val = 1 := by rw [← Units.val_mul]; simp
  simp only [cj, Units.val_mul]
  rw [Matrix.trace_mul_comm, ← mul_assoc, e, one_mul]

lemma det_conjMatrix_rep (Z : GLz l) (r : Rep 2 ℤ_[l]) (g : G) : (cj Z r g).det = (r g).val.det := by
  have e : Z.val.det * Z⁻¹.val.det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul]; simp
  simp only [cj, Units.val_mul, Matrix.det_mul]
  linear_combination (r g).val.det * e

lemma conjMatrix_rep_mul {H : Subgroup G} {r : Rep 2 ℤ_[l]} (Z : GLz l) (h : IsHom H r) {a b : G} (ha : a ∈ H)
    (hb : b ∈ H) : cj Z r (a * b) = cj Z r a * cj Z r b := by
  simp only [cj, ← Units.val_mul, h a ha b hb]
  congr 1; group

lemma diag_of (A : GLz l) (h10 : A.val 1 0 = 0) (h11 : A.val 1 1 = 1) (h00 : A.val 0 0 = -1)
    {t : ℤ_[l]} (ht : 2 * t = 1) : ∃ Y : GLz l, (Y * A * Y⁻¹).val = !![-1, 0; 0, 1] := by
  set c := - A.val 0 1 * t
  let Y : GLz l := ⟨!![1, c; 0, 1], !![1, -c; 0, 1], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
  refine ⟨Y, ?_⟩
  have hA : A.val = !![-1, A.val 0 1; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h10, h11, h00]
  have e : (Y * A).val = (!![-1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ_[l]) * Y.val := by
    rw [Units.val_mul, hA]
    have : A.val 0 1 + c * 2 = 0 := by simp only [c]; linear_combination (- A.val 0 1) * ht
    ext i j; fin_cases i <;> fin_cases j <;> simp [Y] <;> linear_combination this
  rw [Units.val_mul, e, mul_assoc, ← Units.val_mul]; simp

lemma anti {A : Matrix (Fin 2) (Fin 2) ℤ_[l]} (h1 : A.trace = 0)
    (h2 : ((!![-1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ_[l]) * A).trace = 0) :
    A 0 0 = 0 ∧ A 1 1 = 0 := by
  simp [Matrix.trace_fin_two, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h1 h2
  have h : (2 : ℤ_[l]) * A 1 1 = 0 := by linear_combination h1 + h2
  have h' : A 1 1 = 0 := (mul_eq_zero.1 h).resolve_left two_ne_zero
  exact ⟨by simpa [h'] using h1, h'⟩

variable {H Γ : Subgroup G} {r : Rep 2 ℤ_[l]} {Z : GLz l}

structure Dg (H Γ : Subgroup G) (r : Rep 2 ℤ_[l]) (Z : GLz l) : Prop where
  hom : IsHom Γ r
  le : H ≤ Γ
  in0 : ∀ g ∈ H, cj Z r g 0 1 = 0
  in1 : ∀ g ∈ H, cj Z r g 1 0 = 0
  out0 : ∀ g ∈ Γ, g ∉ H → cj Z r g 0 0 = 0
  out1 : ∀ g ∈ Γ, g ∉ H → cj Z r g 1 1 = 0

lemma diagonalisesMonomial_of_trace_eq_zero (hr : IsHom Γ r) (hle : H ≤ Γ) {s : G} (hs : s ∈ Γ) (hs' : s ∉ H)
    (tr : ∀ g ∈ Γ, g ∉ H → (r g).val.trace = 0) {h : G} (hh : h ∈ H)
    (hZ : cj Z r h = !![-1, 0; 0, 1]) : Dg H Γ r Z := by
  have out : ∀ g ∈ Γ, g ∉ H → cj Z r g 0 0 = 0 ∧ cj Z r g 1 1 = 0 := fun g hg hg' => by
    refine anti ((trace_conjMatrix_rep Z r g).trans (tr g hg hg')) ?_
    rw [← hZ, ← conjMatrix_rep_mul Z hr (hle hh) hg, trace_conjMatrix_rep]
    exact tr _ (Γ.mul_mem (hle hh) hg) fun c => hg' (by simpa using H.mul_mem (H.inv_mem hh) c)
  have off : ∀ g ∈ H, cj Z r g 0 1 = 0 ∧ cj Z r g 1 0 = 0 := fun g hg => by
    have h1 : g * s ∈ Γ := Γ.mul_mem (hle hg) hs
    have h1' : g * s ∉ H := fun c => hs' (by simpa using H.mul_mem (H.inv_mem hg) c)
    have h2 : s⁻¹ ∈ Γ := Γ.inv_mem hs
    have h2' : s⁻¹ ∉ H := fun c => hs' (by simpa using H.inv_mem c)
    have e : cj Z r g = cj Z r (g * s) * cj Z r s⁻¹ := by
      rw [← conjMatrix_rep_mul Z hr h1 h2]; simp
    rw [e]
    simp [Matrix.mul_apply, Fin.sum_univ_two, (out _ h1 h1').1, (out _ h1 h1').2, (out _ h2 h2').1,
      (out _ h2 h2').2]
  exact ⟨hr, hle, fun g hg => (off g hg).1, fun g hg => (off g hg).2, fun g a b => (out g a b).1,
    fun g a b => (out g a b).2⟩

lemma Dg.mat (d : Dg H Γ r Z) {g : G} (hg : g ∈ H) :
    cj Z r g = !![cj Z r g 0 0, 0; 0, cj Z r g 1 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [d.in0 g hg, d.in1 g hg]

lemma Dg.conj_mul_apply_zero_zero (d : Dg H Γ r Z) {a b : G} (ha : a ∈ H) (hb : b ∈ H) :
    cj Z r (a * b) 0 0 = cj Z r a 0 0 * cj Z r b 0 0 := by
  rw [conjMatrix_rep_mul Z d.hom (d.le ha) (d.le hb)]
  simp [Matrix.mul_apply, Fin.sum_univ_two, d.in0 a ha]

lemma Dg.conj_mul_apply_one_one (d : Dg H Γ r Z) {a b : G} (ha : a ∈ H) (hb : b ∈ H) :
    cj Z r (a * b) 1 1 = cj Z r a 1 1 * cj Z r b 1 1 := by
  rw [conjMatrix_rep_mul Z d.hom (d.le ha) (d.le hb)]
  simp [Matrix.mul_apply, Fin.sum_univ_two, d.in1 a ha]

lemma Dg.det (d : Dg H Γ r Z) {g : G} (hg : g ∈ H) :
    cj Z r g 0 0 * cj Z r g 1 1 = (r g).val.det := by
  rw [← det_conjMatrix_rep Z r g, Matrix.det_fin_two, d.in0 g hg]; ring

lemma conjMatrix_rep_eq_one (Z : GLz l) {g : G} (h : r g = 1) : cj Z r g = 1 := by simp [cj, h]

lemma Dg.swap (d : Dg H Γ r Z) {s g : G} (hs : s ∈ Γ) (hs' : s ∉ H) (hg : g ∈ H) :
    cj Z r (s * g * s⁻¹) 0 0 = cj Z r g 1 1 := by
  have h2 : s⁻¹ ∈ Γ := Γ.inv_mem hs
  have hr1 : r 1 = 1 := by
    have := d.hom 1 Γ.one_mem 1 Γ.one_mem
    simpa using this
  have e1 : cj Z r s * cj Z r s⁻¹ = 1 := by
    rw [← conjMatrix_rep_mul Z d.hom hs h2, mul_inv_cancel]; exact conjMatrix_rep_eq_one Z hr1
  have e : (cj Z r s * cj Z r s⁻¹) 0 0 = 1 := by rw [e1]; simp
  rw [conjMatrix_rep_mul Z d.hom (Γ.mul_mem hs (d.le hg)) h2, conjMatrix_rep_mul Z d.hom hs (d.le hg)]
  simp [Matrix.mul_apply, Fin.sum_univ_two, d.out0 s hs hs', d.in1 g hg] at e ⊢
  linear_combination (cj Z r g 1 1) * e

end EllipticTateModule.DihedralCaseInduction
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
namespace EllipticTateModule.T
def MinimalModelComparison : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : F →+* Qb) (k : Fld) (W : WeierstrassCurve F)
  (v : HeightOneSpectrum (𝓞 F)) (P : Ideal Zb), (∀ x, x ∈ k ↔ ∃ y, σ y = x) → W.Δ ≠ 0 → P.IsMaximal →
  (∀ (x : 𝓞 F) (z : Zb), (z : Qb) = σ x → (z ∈ P ↔ x ∈ v.asIdeal)) → IsEllipticCurveOver k (W.map σ) ∧ normOfPlaceUnder k P = TotallyRealModularity.q v ∧
    (TotallyRealModularity.Good W v → GoodAt k (W.map σ) P (TotallyRealModularity.a W v)) ∧ ∀ a, GoodAt k (W.map σ) P a → TotallyRealModularity.Good W v
end EllipticTateModule.T
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain IsLocalRing Polynomial Filter Topology
open scoped Classical
noncomputable section
namespace EllipticTateModule.LocalGoodReductionComparison
section dvr
variable (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type} [Field K] [Algebra R K]
  [IsFractionRing R K] (W : WeierstrassCurve K)
theorem good1 (h : (W.minimal R).HasGoodReduction R) : ∃ (C : VariableChange K) (V : WeierstrassCurve R),
    C • W = V.map (algebraMap R K) ∧ IsUnit V.Δ ∧ (W.minimal R).reduction R = V.map (residue R) := by
  refine ⟨_, integralModel R (W.minimal R), (baseChange_integralModel_eq R (W.minimal R)).symm, ?_, rfl⟩
  have := ((hasGoodReduction_iff_isElliptic_reduction R).1 h).isUnit
  rw [reduction, map_Δ] at this
  exact (isUnit_map_iff _ _).1 this
theorem hasGoodReduction_minimal_of_isUnit_discriminant (C : VariableChange K) (V : WeierstrassCurve R) (h : C • W = V.map (algebraMap R K))
    (hV : IsUnit V.Δ) : (W.minimal R).HasGoodReduction R := by
  have hm : IsMinimal R (W.minimal R) := inferInstance
  have e : (C * (W.exists_isMinimal R).choose⁻¹) • W.minimal R = V.map (algebraMap R K) := by
    rw [minimal, mul_smul, inv_smul_smul, h]
  have i : IsIntegral R (V.map (algebraMap R K)) := ⟨V, rfl⟩
  have e1 : (valuation_Δ_aux R (V.map (algebraMap R K))).1 = 1 := by
    rw [valuation_Δ_aux_eq_of_isIntegral, map_Δ, HeightOneSpectrum.valuation_eq_one_iff_notMem]
    exact fun h => h hV
  have := hm.val_Δ_maximal.2 (j := C * (W.exists_isMinimal R).choose⁻¹) (by simp only [e]; exact i)
  simp only [e, one_smul, ← Subtype.coe_le_coe, e1] at this
  refine ⟨?_⟩
  rw [← valuation_Δ_aux_eq_of_isIntegral]
  exact le_antisymm (valuation_Δ_aux ..).2 (this (valuation_Δ_aux ..).2)
end dvr

theorem cnt {k L : Type} [Field k] [Field L] (j : k →+* L) (W : WeierstrassCurve k) (f : L → L)
    (hf : ∀ x, f x = x ↔ x ∈ j.range) :
    Nat.card {P : Pt (W.map j) // pm _ _ f P = P} = Nat.card (Pt W) := by
  have n := fun x y => Affine.map_nonsingular W j.injective x y
  have m : ∀ x y h, pm W (W.map j) j (.some x y h) = .some _ _ ((n x y).2 h) := fun x y h => dif_pos _
  have fx : ∀ P, pm _ (W.map j) f (pm W (W.map j) j P) = pm W _ j P := by
    rintro (_ | ⟨x, y, h⟩)
    · rfl
    · rw [m]
      simp only [pm, (hf _).2 ⟨x, rfl⟩, (hf _).2 ⟨y, rfl⟩]
      exact dif_pos ((n x y).2 h)
  refine (Nat.card_congr (Equiv.ofBijective (fun P => ⟨pm W _ j P, fx P⟩) ⟨?_, ?_⟩)).symm
  · rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) e <;> simp only [Subtype.mk.injEq, m] at e
    · rfl
    · cases e
    · cases e
    · simpa [j.injective.eq_iff] using e
  · rintro ⟨_ | ⟨x, y, h⟩, e⟩
    · exact ⟨0, rfl⟩
    · have e' := e
      simp only [pm] at e'
      split_ifs at e' with h1
      obtain ⟨⟨a, rfl⟩, b, rfl⟩ := ((Affine.Point.some.injEq ..).mp e').imp (hf _).1 (hf _).1
      exact ⟨.some a b ((n a b).1 h), Subtype.ext (m a b ((n a b).1 h))⟩

theorem frob {k L : Type} [Field k] [Field L] [Finite k] (j : k →+* L) (x : L) :
    x ^ Nat.card k = x ↔ x ∈ j.range := by
  have := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card]
  refine ⟨fun h => Splits.mem_range_of_isRoot (f := X ^ Fintype.card k - X) ?_
    (FiniteField.X_pow_card_sub_X_ne_zero k Fintype.one_lt_card) (by simp [h]), ?_⟩
  · rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X,
      FiniteField.X_pow_card_sub_X_natDegree_eq k Fintype.one_lt_card]; rfl
  · rintro ⟨a, rfl⟩
    rw [← map_pow, FiniteField.pow_card]

theorem exO (P : Ideal Zb) (hP : P.IsMaximal) : ∃ O, IsValuationRingOf O P := by
  obtain ⟨O, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring (A := (integralClosure ℤ Qb).toSubring) P hP.ne_top
  have a : ∀ x : Zb, O.valuation x ≤ 1 := fun x => (O.valuation_le_one_iff _).2 (h1 x.2)
  have b : ∀ x ∈ P, O.valuation (x : Qb) < 1 := fun x hx => O.mem_nonunits_iff.1 (h2 ⟨x, hx, rfl⟩)
  refine ⟨O, fun x => ⟨h1 x.2, b x, fun h => by_contra fun hx => ?_⟩⟩
  obtain ⟨y, p, hp, e⟩ := hP.exists_inv hx
  have : O.valuation ((y : Qb) * x + p) < 1 := Valuation.map_add_lt _
    (by rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right (a y) zero_le h) (b p hp)
  rw [show (y : Qb) * x + p = 1 by simpa using congrArg (algebraMap Zb Qb) e] at this
  simp at this

theorem rd {O : ValuationSubring Qb} : IsResidueEmbedding O.valuation (rs O) where
  one := by simp [rs, O.one_mem, show (⟨1, O.one_mem⟩ : O) = 1 from rfl]
  add x y hx hy := by
    rw [O.valuation_le_one_iff] at hx hy
    simp only [rs, hx, hy, O.add_mem _ _ hx hy, dif_pos, ← map_add]; rfl
  mul x y hx hy := by
    rw [O.valuation_le_one_iff] at hx hy
    simp only [rs, hx, hy, O.mul_mem _ _ hx hy, dif_pos, ← map_mul]; rfl
  ker x hx := by
    rw [O.valuation_le_one_iff] at hx
    simp only [rs, hx, dif_pos, residue_eq_zero_iff, O.valuation_lt_one_iff]

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
theorem exists_residueField_hom_of_place {L : Type} [Field L] (O : ValuationSubring L) (φ : F →+* L)
    (h : (O.valuation.comap φ).IsEquiv (v.valuation F)) : ∃ j : (𝓞 F ⧸ v.asIdeal) →+* ResidueField O,
    ∀ (a : 𝓞 F) (y : O), O.valuation (φ a - y) < 1 → j (Ideal.Quotient.mk _ a) = residue O y := by
  let s : 𝓞 F →+* O := (φ.comp (algebraMap _ F)).codRestrict O fun a =>
    (O.valuation_le_one_iff _).1 (h.le_one_iff_le_one.2 (v.valuation_le_one a))
  refine ⟨Ideal.Quotient.lift _ ((residue O).comp s) fun a ha => ?_, fun a y e => ?_⟩
  · exact (residue_eq_zero_iff _).2 ((O.valuation_lt_one_iff _).2
      (h.lt_one_iff_lt_one.2 ((v.valuation_lt_one_iff_mem a).2 ha)))
  · exact Ideal.Quotient.eq.2 ((O.valuation_lt_one_iff _).2 e)

theorem eqv (σ : F →+* Qb) {P : Ideal Zb} {O} (hO : IsValuationRingOf O P)
    (h : ∀ (x : 𝓞 F) (z : Zb), (z : Qb) = σ x → (z ∈ P ↔ x ∈ v.asIdeal)) :
    (O.valuation.comap σ).IsEquiv (v.valuation F) := by
  have a : ∀ x : 𝓞 F, O.valuation (σ x) ≤ 1 ∧ (O.valuation (σ x) < 1 ↔ x ∈ v.asIdeal) := fun x =>
    have := hO (RingOfIntegers.mapRingHom σ x)
    ⟨(O.valuation_le_one_iff _).2 this.1, this.2.symm.trans (h x _ rfl)⟩
  have b : ∀ x : F, v.valuation F x ≤ 1 → O.valuation (σ x) ≤ 1 ∧
      (v.valuation F x < 1 → O.valuation (σ x) < 1) := fun x hx => by
    obtain ⟨n, ⟨d, hd⟩, e⟩ := v.exists_primeCompl_mul_eq_of_integer x hx
    have e1 := congrArg (fun x => O.valuation (σ x)) e
    have e2 := congrArg (v.valuation F) e
    simp only [map_mul, (a d).1.antisymm (not_lt.1 fun h => hd ((a d).2.1 h)), mul_one,
      (v.valuation_eq_one_iff_notMem (K := F)).2 hd] at e1 e2
    rw [e1, e2]
    exact ⟨(a n).1, fun h => (a n).2.2 ((v.valuation_lt_one_iff_mem n).1 h)⟩
  refine Valuation.isEquiv_iff_val_le_one.2 fun {x} => ⟨fun hx => by_contra fun h' => ?_, fun hx => (b x hx).1⟩
  have h1 : v.valuation F x⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ (not_le.1 h')
  have h2 := (b _ h1.le).2 h1
  have h0 : x ≠ 0 := by rintro rfl; simp at h'
  rw [map_inv₀, map_inv₀, inv_lt_one₀ (by simpa [pos_iff_ne_zero] using h0)] at h2
  exact h2.not_ge hx
end EllipticTateModule.LocalGoodReductionComparison
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain IsLocalRing Filter Topology
open scoped Classical
noncomputable section
namespace EllipticTateModule.LocalGoodReductionComparison
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
abbrev io : F →+* v.adicCompletion F := algebraMap _ _
abbrev CompletedIntegersAt := v.adicCompletionIntegers F
theorem eqK : ((CompletedIntegersAt v).valuation.comap (io v)).IsEquiv (v.valuation F) := by
  have := (Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := v.adicCompletion F))).symm.comap (io v)
  rwa [show (Valued.v (R := v.adicCompletion F)).comap (io v) = v.valuation F from
    Valuation.ext fun x => v.valuedAdicCompletion_eq_valuation' x] at this
theorem ev {X : Type} [TopologicalSpace X] {f : X → v.adicCompletion F} (hf : Continuous f) (p : X) :
    ∀ᶠ q in 𝓝 p, (CompletedIntegersAt v).valuation (f q - f p) < 1 := by
  have := ((Valued.isOpen_ball (v.adicCompletion F) 1).preimage (hf.sub (continuous_const (y := f p)))).mem_nhds
    (x := p) (by simp)
  filter_upwards [this] with q hq
  exact (Valuation.isEquiv_valuation_valuationSubring _).lt_one_iff_lt_one.1 ((Valuation.restrict_lt_one_iff _).1 hq)
def gg {K : Type} [Field K] (W : WeierstrassCurve K) (p : Fin 4 → K) : WeierstrassCurve K :=
  ⟨p 0 * (W.a₁ + 2 * p 2), p 0 ^ 2 * (W.a₂ - p 2 * W.a₁ + 3 * p 1 - p 2 ^ 2), p 0 ^ 3 * (W.a₃ + p 1 * W.a₁ + 2 * p 3),
    p 0 ^ 4 * (W.a₄ - p 2 * W.a₃ + 2 * p 1 * W.a₂ - (p 3 + p 1 * p 2) * W.a₁ + 3 * p 1 ^ 2 - 2 * p 2 * p 3),
    p 0 ^ 6 * (W.a₆ + p 1 * W.a₄ + p 1 ^ 2 * W.a₂ + p 1 ^ 3 - p 3 * W.a₃ - p 3 ^ 2 - p 1 * p 3 * W.a₁)⟩
def cf {K : Type} [CommRing K] (W : WeierstrassCurve K) : Fin 6 → K := ![W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, W.Δ]
theorem weierstrassCoeff_map {K L : Type} [CommRing K] [CommRing L] (W : WeierstrassCurve K) (f : K →+* L) (i) :
    cf (W.map f) i = f (cf W i) := by fin_cases i <;> simp [cf]
theorem cg {K : Type} [Field K] [TopologicalSpace K] [IsTopologicalRing K] (W : WeierstrassCurve K) (i) :
    Continuous fun p => cf (gg W p) i := by
  have h1 : Continuous fun p => (gg W p).a₁ := by simp only [gg]; fun_prop
  have h2 : Continuous fun p => (gg W p).a₂ := by simp only [gg]; fun_prop
  have h3 : Continuous fun p => (gg W p).a₃ := by simp only [gg]; fun_prop
  have h4 : Continuous fun p => (gg W p).a₄ := by simp only [gg]; fun_prop
  have h6 : Continuous fun p => (gg W p).a₆ := by simp only [gg]; fun_prop
  have h5 : Continuous fun p => (gg W p).Δ := by simp only [Δ, b₂, b₄, b₆, b₈]; fun_prop
  fin_cases i <;> assumption
theorem approx (W : WeierstrassCurve F) (C₀ : VariableChange (v.adicCompletion F)) : ∃ C : VariableChange F,
    ∀ i, (CompletedIntegersAt v).valuation (io v (cf (C • W) i) - cf (C₀ • W.map (io v)) i) < 1 := by
  let p : Fin 4 → v.adicCompletion F := ![↑C₀.u⁻¹, C₀.r, C₀.s, C₀.t]
  have h1 := eventually_all.2 fun i => ev v (f := fun q => cf (gg (W.map (io v)) q) i)
    (cg _ i) p
  have h2 : ∀ᶠ q in 𝓝 p, q 0 ≠ 0 := (continuous_apply (0 : Fin 4)).continuousAt.eventually_ne C₀.u⁻¹.ne_zero
  obtain ⟨_, ⟨q, rfl⟩, h, h0⟩ := ((mem_closure_iff_frequently.1
    (DenseRange.piMap (fun _ : Fin 4 => v.denseRange_algebraMap F) p)).and_eventually (h1.and h2)).exists
  have h3 : q 0 ≠ 0 := fun e => h0 (by simp [e])
  refine ⟨⟨(Units.mk0 _ h3)⁻¹, q 1, q 2, q 3⟩, fun i => ?_⟩
  rw [← weierstrassCoeff_map]
  convert h i using 3
  · congr 1
    change (gg W q).map _ = _
    ext <;> simp [gg, map_ofNat]
  · rfl

theorem co {L : Type} [Field L] {O : ValuationSubring L} {φ : F →+* L}
    (h : (O.valuation.comap φ).IsEquiv (v.valuation F)) {c : F} {y : O} (e : O.valuation (φ c - y) < 1) :
    v.valuation F c ≤ 1 ∧ ∀ a : F, v.valuation F (a - c) < 1 → O.valuation (φ a - y) < 1 := by
  refine ⟨h.le_one_iff_le_one.1 ?_, fun a ha => ?_⟩
  · simpa using O.valuation.map_add_le e.le (O.valuation_le_one y)
  · simpa using O.valuation.map_add_lt (h.lt_one_iff_lt_one.2 ha) e

theorem dl {L : Type} [Field L] {O : ValuationSubring L} {φ : F →+* L}
    (h : (O.valuation.comap φ).IsEquiv (v.valuation F)) {c : F} {y : O} (e : O.valuation (φ c - y) < 1)
    (u : O.valuation (y : L) = 1) : v.valuation F c = 1 := by
  rw [← u] at e
  exact h.eq_one_iff_eq_one.1 ((Valuation.map_eq_of_sub_lt _ e).trans u)

theorem qp (σ : F →+* Qb) (k : Fld) (P : Ideal Zb) (hk : ∀ x, x ∈ k ↔ ∃ y, σ y = x)
    (h : ∀ (x : 𝓞 F) (z : Zb), (z : Qb) = σ x → (z ∈ P ↔ x ∈ v.asIdeal)) :
    FiniteDimensional ℚ k ∧ normOfPlaceUnder k P = Nat.card (𝓞 F ⧸ v.asIdeal) := by
  let e : F ≃+* k := RingEquiv.ofBijective (σ.codRestrict k fun y => (hk _).2 ⟨y, rfl⟩)
    ⟨fun a b h => σ.injective (congrArg Subtype.val h), fun ⟨x, hx⟩ => ((hk x).1 hx).imp fun _ => Subtype.ext⟩
  refine ⟨Module.Finite.of_surjective e.toRingHom.toRatAlgHom.toLinearMap e.surjective, ?_⟩
  have : v.asIdeal = (P.under (𝓞 k)).comap (RingOfIntegers.mapRingEquiv e : 𝓞 F →+* 𝓞 k) :=
    Ideal.ext fun x => (h x _ rfl).symm
  refine (Nat.card_congr (Ideal.quotientEquiv _ _ (RingOfIntegers.mapRingEquiv e) ?_).toEquiv).symm
  rw [this]
  exact (Ideal.map_comap_of_surjective ((RingOfIntegers.mapRingEquiv e : 𝓞 F ≃+* 𝓞 k) : 𝓞 F →+* 𝓞 k) (RingOfIntegers.mapRingEquiv e).surjective _).symm
theorem gdI {k : Type} [Field k] {O : ValuationSubring Qb} (σ : F →+* Qb) (W₁ : WeierstrassCurve F) (a : Fin 6 → k)
    (j : k →+* IsLocalRing.ResidueField O) (hi : ∀ i, O.valuation (σ (cf W₁ i)) ≤ 1)
    (hd : O.valuation (σ W₁.Δ) = 1) (ha : ∀ i, j (a i) = rs O (σ (cf W₁ i))) :
    Gd O.valuation (rs O) (W₁.map σ) ((⟨a 0, a 1, a 2, a 3, a 4⟩ : WeierstrassCurve k).map j) :=
  ⟨rd, ⟨hi 0, hi 1, hi 2, hi 3, hi 4, by rw [map_Δ]; exact hd⟩, WeierstrassCurve.ext (ha 0) (ha 1) (ha 2) (ha 3) (ha 4)⟩
theorem card_points_eq_card_frobenius_fixed {k L₁ L₂ : Type} [Field k] [Finite k] [Field L₁] [Field L₂] (j₁ : k →+* L₁) (j₂ : k →+* L₂)
    (hj : Function.Surjective j₁) (W₀ : WeierstrassCurve k) :
    Nat.card (Pt (W₀.map j₁)) = Nat.card {P : Pt (W₀.map j₂) // pm _ _ (· ^ Nat.card k) P = P} := by
  have c1 := cnt j₁ W₀ id fun x => iff_of_true rfl (hj x)
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv (by rintro (_ | ⟨x, y, h⟩); exacts [rfl, dif_pos h]))] at c1
  rw [c1, cnt j₂ W₀ _ (frob j₂)]
theorem fwd (σ : F →+* Qb) (k : Fld) (W : WeierstrassCurve F) (P : Ideal Zb) (hP : P.IsMaximal)
    (hk : ∀ x, x ∈ k ↔ ∃ y, σ y = x) (h : ∀ (x : 𝓞 F) (z : Zb), (z : Qb) = σ x → (z ∈ P ↔ x ∈ v.asIdeal))
    (hg : TotallyRealModularity.Good W v) (hq : normOfPlaceUnder k P = Nat.card (𝓞 F ⧸ v.asIdeal)) (hq' : normOfPlaceUnder k P = TotallyRealModularity.q v) :
    GoodAt k (W.map σ) P (TotallyRealModularity.a W v) := by
  obtain ⟨O, hO⟩ := exO P hP
  have e2 := eqv v σ hO h
  have e1 := eqK v
  obtain ⟨j1, h1⟩ := exists_residueField_hom_of_place v _ _ e1
  obtain ⟨j2, h2⟩ := exists_residueField_hom_of_place v _ _ e2
  obtain ⟨C₀, V, hC, hV, hr⟩ := good1 _ _ hg
  obtain ⟨C, ha⟩ := approx v W C₀
  generalize hW₁ : C • W = W₁ at ha
  have ha' : ∀ i, (CompletedIntegersAt v).valuation (io v (cf W₁ i) - (cf V i : CompletedIntegersAt v)) < 1 := fun i => by
    have := ha i
    rwa [show C₀ • W.map (io v) = _ from hC, weierstrassCoeff_map] at this
  have key : ∀ (c : F) (y : CompletedIntegersAt v), (CompletedIntegersAt v).valuation (io v c - y) < 1 → O.valuation (σ c) ≤ 1 ∧
      ∃ a, j1 a = residue _ y ∧ j2 a = rs O (σ c) := fun c y e => by
    obtain ⟨b1, b2⟩ := co v e1 e
    have b3 : O.valuation (σ c) ≤ 1 := e2.le_one_iff_le_one.2 b1
    obtain ⟨a, b4⟩ := v.exists_valuation_sub_lt_of_integer b1 1
    have b5 := (O.valuation_le_one_iff _).1 b3
    refine ⟨b3, _, h1 a y (b2 _ b4), (h2 a ⟨_, b5⟩ ?_).trans (by rw [rs, dif_pos b5])⟩
    simpa using e2.lt_one_iff_lt_one.2 b4
  choose i1 a a1 a2 using fun i => key _ _ (ha' i)
  have := v.isMaximal
  let _ := Ideal.Quotient.field v.asIdeal
  have : Finite (𝓞 F ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  have s : Function.Surjective j1 := fun x => by
    obtain ⟨y, rfl⟩ := residue_surjective x
    obtain ⟨_, ⟨c, rfl⟩, e⟩ := ((mem_closure_iff_frequently.1 (v.denseRange_algebraMap F y)).and_eventually
      (ev v continuous_id _)).exists
    exact (key c y e).2.imp fun _ h => h.1
  have u : (CompletedIntegersAt v).valuation (cf V 5 : CompletedIntegersAt v) = 1 := ((CompletedIntegersAt v).valuation_eq_one_iff _).1 hV
  refine ⟨O, C.map σ, (⟨a 0, a 1, a 2, a 3, a 4⟩ : WeierstrassCurve _).map j2, hO, ⟨(hk _).2 ⟨_, rfl⟩, (hk _).2 ⟨_, rfl⟩, (hk _).2 ⟨_, rfl⟩, (hk _).2 ⟨_, rfl⟩⟩, ?_, ?_⟩
  · rw [map_variableChange, hW₁]
    have d : v.valuation F (cf W₁ 5) = 1 := dl v e1 (ha' 5) u
    exact gdI σ W₁ a j2 i1 (e2.eq_one_iff_eq_one.2 d) a2
  · have : V.map (residue _) = (⟨a 0, a 1, a 2, a 3, a 4⟩ : WeierstrassCurve _).map j1 :=
      (WeierstrassCurve.ext (a1 0) (a1 1) (a1 2) (a1 3) (a1 4)).symm
    rw [T.trF, TotallyRealModularity.a, hr, this, card_points_eq_card_frobenius_fixed j1 j2 s, ← hq', hq]
theorem bwd (σ : F →+* Qb) (k : Fld) (W : WeierstrassCurve F) (P : Ideal Zb)
    (hk : ∀ x, x ∈ k ↔ ∃ y, σ y = x) (h : ∀ (x : 𝓞 F) (z : Zb), (z : Qb) = σ x → (z ∈ P ↔ x ∈ v.asIdeal))
    (a : ℤ) (hg : GoodAt k (W.map σ) P a) : TotallyRealModularity.Good W v := by
  obtain ⟨O, C, W', hO, ⟨hu, hr, hs, ht⟩, ⟨-, i, -⟩, -⟩ := hg
  obtain ⟨u, hu⟩ := (hk _).1 hu
  obtain ⟨r, hr⟩ := (hk _).1 hr
  obtain ⟨s, hs⟩ := (hk _).1 hs
  obtain ⟨t, ht⟩ := (hk _).1 ht
  have u0 : u ≠ 0 := fun e => C.u.ne_zero (by rw [← hu, e, map_zero])
  let D : VariableChange F := ⟨Units.mk0 u u0, r, s, t⟩
  rw [show C = D.map σ from VariableChange.ext (Units.ext hu.symm) hr.symm hs.symm ht.symm,
    map_variableChange] at i
  generalize hW₁ : D • W = W₁ at i
  have e := (eqv v σ hO h).trans (eqK v).symm
  have n : ∀ x, O.valuation (σ x) ≤ 1 → io v x ∈ CompletedIntegersAt v := fun x hx =>
    ((CompletedIntegersAt v).valuation_le_one_iff _).1 (e.le_one_iff_le_one.1 hx)
  let V : WeierstrassCurve (CompletedIntegersAt v) := ⟨⟨_, n _ i.a₁⟩, ⟨_, n _ i.a₂⟩, ⟨_, n _ i.a₃⟩, ⟨_, n _ i.a₄⟩, ⟨_, n _ i.a₆⟩⟩
  have hV : W₁.map (io v) = V.map (algebraMap _ _) := rfl
  refine hasGoodReduction_minimal_of_isUnit_discriminant _ _ (D.map (io v)) V ((map_variableChange ..).trans (hW₁ ▸ hV)) (((CompletedIntegersAt v).valuation_eq_one_iff _).2 ?_)
  have := congrArg Δ hV
  rw [map_Δ, map_Δ] at this
  have d : O.valuation (σ W₁.Δ) = 1 := by simpa using i.Δ
  exact (congrArg _ this.symm).trans (e.eq_one_iff_eq_one.1 d)
end EllipticTateModule.LocalGoodReductionComparison
namespace EllipticTateModule
open LocalGoodReductionComparison
theorem br : T.MinimalModelComparison := by
  intro F _ _ σ k W v P hk hΔ hP h
  obtain ⟨fd, hq⟩ := qp v σ k P hk h
  have m := fun y => (hk _).2 ⟨y, rfl⟩
  have hq' : normOfPlaceUnder k P = TotallyRealModularity.q v := by rw [hq, TotallyRealModularity.q, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact ⟨⟨fd, m _, m _, m _, m _, m _, by simpa using hΔ⟩, hq', fun g => fwd v σ k W P hP hk h g hq hq', fun a => bwd v σ k W P hk h a⟩
end EllipticTateModule
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace EllipticTateModule

theorem existenceProperty (hP : T.PointMapAdditive) (h1 : T.N1) (hA : T.TA) : T.TateModuleExistence := fun k W hO =>
  ⟨fun _ hg P Q => TorsionGaloisAction.act_add hP hO hg P Q, fun _ hg _ hh P => TorsionGaloisAction.act_mul hP hO hg hh P,
    TorsionGaloisAction.act_one hP hO, fun _ hn => ⟨TorsionGaloisAction.finiteDimensional_torsionField₂ h1 hO hn, TorsionGaloisAction.galOver_torsionField hP hO _,
      fun _ => TorsionGaloisAction.mem_gal_torsionField_iff hP hO _⟩,
    fun l _ => ⟨TorsionGaloisAction.exists_rep hA hP h1 hO l, fun _ _ ht =>
      ⟨TorsionGaloisAction.rho_mul hA hP hO ht,
        ⟨TorsionGaloisAction.isHom_dualRep (TorsionGaloisAction.rho_mul hA hP hO ht), TorsionGaloisAction.cont hA hP h1 hO ht⟩,
        fun n _ hg => TorsionGaloisAction.tor hA hP hO ht n hg, fun _ _ ht' => TorsionGaloisAction.iso hA hP hO ht ht'⟩⟩⟩

theorem n2s (hP : T.PointMapAdditive) (hG : T.FormalGroupFirstOrder) (hR : T.ReductionIsHom) (hC : T.FunctionFieldPlacesExist) (hD : T.DegreeIsQuadraticForm) : T.N2s := by
  intro K _ _ p f q _ W F m hp hf hq hF hW hΔ h2 hm P
  obtain ⟨D⟩ := hC K W hΔ
  have H := ParallelogramDegreeForm.hy hP hR hD D hΔ
  have : Fact p.Prime := ⟨hp⟩
  have : CharP D.L p := charP_of_injective_ringHom D.j.injective p
  let σ : D.L →+* D.L := iterateFrobenius D.L p f
  have hσ : ∀ x, σ x = x ^ q := fun x => by rw [hq]; exact iterateFrobenius_def _ _ _
  have h1 : 1 < q := by
    rw [hq]
    exact Nat.one_lt_pow hf.ne' hp.one_lt
  obtain ⟨G, G₀, e, hc, ht, hi, hd⟩ := ParallelogramDegreeForm.frob hP H σ F q hσ hF h1 hW
  have hFf : (⇑F : K → K) = (· ^ q) := funext hF
  have ha : 2 * m = q + 1 - Nat.card {P // G₀ P = P} := by
    rw [h2, T.trF, ← hFf]
    simp only [e]
  obtain ⟨-, r2⟩ := ParallelogramDegreeForm.frobenius_charEq_and_degree_eq H hG hc ht hi q hd (2 * m) ha
  have hz : D.dg ((-m) • D.g + (1 : ℤ) • G D.g) = 0 := by
    rw [r2]
    linear_combination (-2 : ℤ) * hm
  have hc' := (ParallelogramDegreeForm.InducedConstantPointHom.id.smul H (-m)).add H (hc.smul H 1)
  obtain ⟨R, hRz⟩ := H.dg0 _ hz
  obtain ⟨i₀, hi₀⟩ := H.bij.2 0
  have hi₀' : D.ev i₀ D.g = 0 := hi₀
  have hR' : R = 0 := by
    rw [← H.evalConst₂ i₀ R, ← hRz]
    refine Eq.trans (hc'.ev i₀ D.g) ?_
    rw [hi₀', map_zero]
  obtain ⟨i, rfl⟩ := H.bij.2 P
  have h' : D.ev i ((-m) • D.g + (1 : ℤ) • G D.g) = 0 := by
    rw [hRz, hR', H.c0, H.e0]
  have h3 := (hc'.ev i D.g).symm.trans h'
  rw [← e]
  have h4 : -(m • D.ev i D.g) + G₀ (D.ev i D.g) = 0 := by simpa using h3
  have := eq_of_sub_eq_zero (show G₀ (D.ev i D.g) - m • D.ev i D.g = 0 by
    rw [← h4]; abel)
  exact this

end EllipticTateModule
end
end
