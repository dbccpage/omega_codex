import Gln.ArtinConjecture.AllFieldsProofs.EveryField.LocalSecondCohomology.FiniteLevel
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TriangularOffDiagonal.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LocalSecondCohomologyAnnihilator
open ArtinSoluble ArtinSoluble.L ArtinSoluble.LocalPair ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF.EveryFieldAutomorphy IsLocalRing Topology
open ArtinAllFields.EF.RankInduction₂ (WildPrime)
set_option linter.unusedSectionVars false

section Alg
variable {A : Type} [CommRing A] [IsLocalRing A]

theorem le_pow_of_smul (n : ℕ) (N : Submodule A A) : Ring.jacobson A ^ n • N ≤ maximalIdeal A ^ n := by
  rw [ringJacobson_eq_maximalIdeal]
  exact Submodule.smul_le.2 fun r hr x _ => by rw [smul_eq_mul]; exact Ideal.mul_mem_right x _ hr

theorem lc_of_isCont {T : Type} [TopologicalSpace T] {f : T → A} (hf : IsCont A f) (n : ℕ) :
    IsLocallyConstant fun t => Ideal.Quotient.mk (maximalIdeal A ^ n) (f t) := by
  obtain ⟨N, -, -, h⟩ := hf
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => (h n t).mono fun t' ht' => ?_
  rw [Ideal.Quotient.eq]
  exact le_pow_of_smul n N ht'

theorem isCont_of_lc {T : Type} [TopologicalSpace T] {f : T → A}
    (hf : ∀ n, IsLocallyConstant fun t => Ideal.Quotient.mk (maximalIdeal A ^ n) (f t)) : IsCont A f := by
  refine ⟨⊤, Module.Finite.fg_top, fun _ => trivial, fun n t => ?_⟩
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).1 (hf n) t] with t' ht'
  have hx := Ideal.Quotient.eq.1 ht'
  rw [ringJacobson_eq_maximalIdeal]
  simpa using Submodule.smul_mem_smul hx (Submodule.mem_top (x := (1 : A)))

end Alg

variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {w : Place p}

theorem core {A : Type} [CommRing A] [IsDomain A] [CA.IsCNL A] [Finite (ResidueField A)]
    (hp : (p : A) ∈ maximalIdeal A) (ψ : ℤ_[p] →+* A) (α β : LG K w → A)
    (hα : ∀ g h, α (g * h) = α g * α h) (hβ : ∀ g h, β (g * h) = β g * β h) (cα : IsCont A α) (cβ : IsCont A β)
    (rα : ∀ g, ¬ IsUnit (α g - 1)) (rβ : ∀ g, ¬ IsUnit (β g - 1)) (g₀ : LG K w)
    (C : LG K w × LG K w → A) (cC : IsCont A C)
    (hC : ∀ g h k, α g * C (h, k) - C (g * h, k) + C (g, h * k) - C (g, h) * β k = 0) :
    ∃ Y : LG K w → A, IsCont A Y ∧ ∀ g h,
      (α g₀ - ψ (eps p (g₀ : 𝔾 p) : ℤ_[p]) * β g₀) * C (g, h) = α g * Y h - Y (g * h) + Y g * β h := by
  classical
  have one_of : ∀ {γ : LG K w → A}, (∀ a b, γ (a * b) = γ a * γ b) → (∀ g, ¬ IsUnit (γ g - 1)) → γ 1 = 1 := by
    intro γ hm hr
    have h := hm 1 1
    rw [mul_one] at h
    have : γ 1 * (γ 1 - 1) = 0 := by rw [mul_sub, mul_one, ← h, sub_self]
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd (by rw [h0, zero_sub]; exact isUnit_one.neg) (hr 1)
    · exact sub_eq_zero.1 h0
  have β1 := one_of hβ rβ
  have α1 := one_of hα rα
  have βinv : ∀ g, β g * β g⁻¹ = 1 := fun g => by rw [← hβ, mul_inv_cancel, β1]
  let χ : LG K w → A := fun g => α g * β g⁻¹
  have χm : ∀ a b, χ (a * b) = χ a * χ b := fun a b => by simp only [χ, mul_inv_rev, hα, hβ]; ring
  have χ1 : χ 1 = 1 := by simp [χ, α1, β1]
  let c : LG K w → LG K w → A := fun a b => C (a, b) * β (a * b)⁻¹
  have ccoc : ∀ a b d, χ a * c b d - c (a * b) d + c a (b * d) - c a b = 0 := fun a b d => by
    have := hC a b d
    simp only [χ, c, mul_inv_rev, hβ]
    linear_combination (β d⁻¹ * β b⁻¹ * β a⁻¹) * this + (C (a, b) * β b⁻¹ * β a⁻¹) * βinv d
  have hp' : (p : A) ∈ nonunits A := hp
  have : Finite (A ⧸ maximalIdeal A) := ‹Finite (ResidueField A)›
  let Q : ℕ → Type := fun n => A ⧸ maximalIdeal A ^ n
  let q : (n : ℕ) → A →+* Q n := fun n => Ideal.Quotient.mk (maximalIdeal A ^ n)
  have fQ : ∀ n, Finite (Q n) := fun n => Ideal.finite_quotient_pow (IsNoetherian.noetherian _) n
  have hQ : ∀ n, ((p : Q n)) ^ n = 0 := fun n => by
    rw [← map_natCast (q n), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.pow_mem_pow hp n
  have hu : ∀ n (m : Q n), pmul (eps p (g₀ : 𝔾 p) : ℤ_[p]) m = q n (ψ (eps p (g₀ : 𝔾 p) : ℤ_[p])) * m := by
    intro n m
    have k : Killed A (Q n) := ⟨n, fun r hr x => by
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      rw [ringJacobson_eq_maximalIdeal] at hr
      exact Ideal.mul_mem_right y _ hr⟩
    rw [k.pmul hp' ψ, Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
  have lcχ : ∀ n, IsLocallyConstant fun g => q n (χ g) := fun n => by
    have := (lc_of_isCont cα n).comp₂ ((lc_of_isCont cβ n).comp_continuous continuous_inv) (· * ·)
    simpa [χ, map_mul] using this
  have lcc : ∀ n, IsLocallyConstant (Function.uncurry fun a b => q n (c a b)) := fun n => by
    have := (lc_of_isCont cC n).comp₂
      ((lc_of_isCont cβ n).comp_continuous (continuous_fst.mul continuous_snd).inv) (· * ·)
    convert this using 1
    funext x
    exact map_mul (q n) (C x) (β (x.1 * x.2)⁻¹)
  let T : ℕ → Type := fun n => {y : LG K w → Q n // IsLocallyConstant y ∧ ∀ a b,
    (q n (χ g₀) - q n (ψ (eps p (g₀ : 𝔾 p) : ℤ_[p]))) * q n (c a b) = q n (χ a) * y b - y (a * b) + y a}
  have neT : ∀ n, Nonempty (T n) := fun n => by
    obtain ⟨y, hy, e⟩ := level (hQ n) (fun g => q n (χ g)) (fun a b => by rw [χm, map_mul]) (by rw [χ1, map_one])
      (lcχ n) (fun a b => q n (c a b)) (lcc n) (fun a b d => by
        simpa only [map_mul, map_sub, map_add, map_zero] using congrArg (q n) (ccoc a b d)) g₀ _ (hu n)
    exact ⟨⟨y, hy, e⟩⟩
  have fiT : ∀ n, Finite (T n) := fun n => by
    obtain ⟨y₀⟩ := neT n
    have := finite_cocycles (hQ n) (fun g => q n (χ g)) (fun a b => by rw [χm, map_mul]) (by rw [χ1, map_one]) (lcχ n)
    refine Finite.of_injective (β := {z : LG K w → Q n // IsLocallyConstant z ∧ ∀ a b, z (a * b) = z a + q n (χ a) * z b})
      (fun y => ⟨fun g => y.1 g - y₀.1 g, y.2.1.comp₂ y₀.2.1 (· - ·), fun a b => ?_⟩) fun y y' e => ?_
    · linear_combination y.2.2 a b - y₀.2.2 a b
    · refine Subtype.ext (funext fun g => ?_)
      simpa using congrFun (congrArg Subtype.val e) g
  let fac : (n : ℕ) → Q (n + 1) →+* Q n := fun n => Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ n))
  have facq : ∀ n x, fac n (q (n + 1) x) = q n x := fun n x => Ideal.Quotient.factor_mk _ x
  let tr : (n : ℕ) → T (n + 1) → T n := fun n y => ⟨fun g => fac n (y.1 g), y.2.1.comp (fac n), fun a b => by
    have := congrArg (fac n) (y.2.2 a b)
    simpa only [map_mul, map_sub, map_add, facq] using this⟩
  let F := CategoryTheory.Functor.ofOpSequence (C := Type) (X := T) fun n => TypeCat.ofHom (tr n)
  have : ∀ j : ℕᵒᵖ, Finite (F.obj j) := fun j => fiT j.unop
  have : ∀ j : ℕᵒᵖ, Nonempty (F.obj j) := fun j => neT j.unop
  obtain ⟨s, hs⟩ := nonempty_sections_of_finite_inverse_system F
  let y : (n : ℕ) → LG K w → Q n := fun n => (s (Opposite.op n) : T n).1
  have ys : ∀ n g, fac n (y (n + 1) g) = y n g := fun n g => by
    have := hs (CategoryTheory.homOfLE (Nat.le_succ n)).op
    rw [CategoryTheory.Functor.ofOpSequence_map_homOfLE_succ] at this
    exact congrFun (congrArg Subtype.val this) g
  choose R hR using fun (g : LG K w) (n : ℕ) => Ideal.Quotient.mk_surjective (I := maximalIdeal A ^ n) (y n g)
  have comp : ∀ g k m, q m (R g (m + k)) = y m g := by
    intro g k
    induction k with
    | zero => intro m; exact hR g m
    | succ k ih =>
      intro m
      rw [show m + (k + 1) = m + 1 + k by omega, ← facq, ih (m + 1), ys]
  have memsm : ∀ {m : ℕ} {x : A}, x ∈ maximalIdeal A ^ m → x ∈ maximalIdeal A ^ m • (⊤ : Submodule A A) :=
    fun hx => by simpa using Submodule.smul_mem_smul hx (Submodule.mem_top (x := (1 : A)))
  have smm : ∀ {m : ℕ} {x : A}, x ∈ maximalIdeal A ^ m • (⊤ : Submodule A A) → x ∈ maximalIdeal A ^ m :=
    fun hx => Submodule.smul_le.2 (fun r hr x _ => by rw [smul_eq_mul]; exact Ideal.mul_mem_right x _ hr) hx
  choose Y hY using fun g => IsPrecomplete.prec (I := maximalIdeal A) (M := A) inferInstance (f := R g)
    fun {m n} hmn => SModEq.sub_mem.2 (memsm (Ideal.Quotient.eq.1 (by
      rw [show n = m + (n - m) by omega, comp g (n - m) m]; exact hR g m)))
  have qY : ∀ n g, q n (Y g) = y n g := fun n g => by
    rw [← hR g n]; exact (Ideal.Quotient.eq.2 (smm (SModEq.sub_mem.1 (hY g n)))).symm
  refine ⟨fun g => β g₀ * Y g * β g, isCont_of_lc fun n => ?_, fun g h => ?_⟩
  · have := (((lc_of_isCont cβ n).comp₂ (show IsLocallyConstant fun g => q n (Y g) by
      simpa only [qY] using (s (Opposite.op n) : T n).2.1) (fun a b => q n (β g₀) * b * a)))
    simpa only [map_mul, mul_comm, mul_assoc, mul_left_comm] using this
  · beta_reduce
    have key : ∀ n, q n ((α g₀ - ψ (eps p (g₀ : 𝔾 p) : ℤ_[p]) * β g₀) * C (g, h)) =
        q n (α g * (β g₀ * Y h * β h) - β g₀ * Y (g * h) * β (g * h) + β g₀ * Y g * β g * β h) := fun n => by
      have hlev := (s (Opposite.op n) : T n).2.2 g h
      have qY' : ∀ x, q n (Y x) = (s (Opposite.op n) : T n).1 x := qY n
      have F1 := congrArg (q n) (βinv g₀)
      have F2 := congrArg (q n) (βinv (g * h))
      have F3 := congrArg (q n) (βinv g)
      have F4 := congrArg (q n) (hβ g h)
      simp only [map_mul, map_one] at F1 F2 F3 F4
      simp only [χ, c, map_mul, map_sub, map_add] at hlev ⊢
      rw [qY', qY', qY']
      linear_combination (q n (β g₀) * q n (β (g * h))) * hlev
        + (-(q n (α g₀) * q n (C (g, h)) * q n (β (g * h)) * q n (β (g * h)⁻¹))) * F1
        + (-(q n (α g₀) * q n (C (g, h))) + q n (ψ (eps p (g₀ : 𝔾 p) : ℤ_[p])) * q n (C (g, h)) * q n (β g₀)) * F2
        + (q n (α g) * q n (β g₀) * (s (Opposite.op n) : T n).1 h * q n (β h)) * F3
        + (q n (β g₀) * (s (Opposite.op n) : T n).1 g
            + q n (α g) * q n (β g₀) * (s (Opposite.op n) : T n).1 h * q n (β g⁻¹)) * F4
    have hb := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal A) (maximalIdeal.isMaximal A).ne_top
    have hmem : (α g₀ - ψ (eps p (g₀ : 𝔾 p) : ℤ_[p]) * β g₀) * C (g, h) -
        (α g * (β g₀ * Y h * β h) - β g₀ * Y (g * h) * β (g * h) + β g₀ * Y g * β g * β h) ∈
          ⨅ i, maximalIdeal A ^ i :=
      (Submodule.mem_iInf _).2 fun n => Ideal.Quotient.eq.1 (key n)
    rw [hb, Submodule.mem_bot, sub_eq_zero] at hmem
    exact hmem

theorem family_local_second_cohomology {E₁ : ImagQuad p} {F : ArtinAllFields.Fld E₁} {E : PField p} [FiniteDimensional ℚ_[p] E] :
    ArtinAllFieldsProofs.TriangularFamilyFilling.FamilyH2Claim F E := by
  intro v α β hα hβ cα cβ rα rβ g₀ u hu C cC hC
  have : Finite (ResidueField (PowerSeries (IntegerSubring₂ E))) := Ultrapatching.finite_residue_ps
  have : CA.IsCNL (PowerSeries (IntegerSubring₂ E)) := ⟨⟩
  let toL : Dec v.1 → LG F.K v.1.place := fun g => ⟨((g : F.G) : 𝔾 p), g.2, (g : F.G).2⟩
  let ofL : LG F.K v.1.place → Dec v.1 := fun d => ⟨⟨d, d.2.2⟩, d.2.1⟩
  have cto : Continuous toL := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have cof : Continuous ofL := (continuous_subtype_val.subtype_mk _).subtype_mk _
  have hA : (p : PowerSeries (IntegerSubring₂ E)) ∈ maximalIdeal (PowerSeries (IntegerSubring₂ E)) :=
    (mem_maximalIdeal _).2 fun h => DomainFamilyAlgebra.p_nonunit (E := E) (by simpa using PowerSeries.isUnit_iff_constantCoeff.1 h)
  obtain ⟨Y, cY, hY⟩ := core hA ((PowerSeries.C (R := IntegerSubring₂ E)).comp (DomainFamilyAlgebra.zp E)) (fun d => α (ofL d))
    (fun d => β (ofL d)) (fun a b => hα (ofL a) (ofL b)) (fun a b => hβ (ofL a) (ofL b)) (cα.comp cof) (cβ.comp cof)
    (fun d => rα (ofL d)) (fun d => rβ (ofL d)) (toL g₀) (fun x => C (ofL x.1, ofL x.2)) (cC.comp (cof.prodMap cof))
    (fun a b d => hC (ofL a) (ofL b) (ofL d))
  have hψ : (PowerSeries.C (R := IntegerSubring₂ E)).comp (DomainFamilyAlgebra.zp E) (eps p ((toL g₀ : LG F.K v.1.place) : 𝔾 p) : ℤ_[p]) =
      PowerSeries.C u := by
    rw [RingHom.comp_apply]
    congr 1
    apply Subtype.ext
    rw [hu]
    show algebraMap ℤ_[p] (PadicAlgCl p) _ = algebraMap ℚ_[p] (PadicAlgCl p) _
    rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (PadicAlgCl p)]
    rfl
  refine ⟨fun g => Y (toL g), cY.comp cto, fun g h => ?_⟩
  have := hY (toL g) (toL h)
  rw [hψ] at this
  exact this

end ArtinAllFieldsProofs.LocalSecondCohomologyAnnihilator
