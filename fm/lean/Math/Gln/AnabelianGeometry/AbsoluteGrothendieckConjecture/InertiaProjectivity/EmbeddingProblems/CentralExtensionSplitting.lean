import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.EmbeddingProblems.RootsOfUnityTrivialisation
namespace AbsoluteGrothendieck.InertiaProjectiveLifting.CentralGaschutzEmbedding
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.InertiaProjectiveLifting
noncomputable section

theorem cen_asm {G P' P : Type} [Group G] [Group P'] [Group P] (q : P' →* P) (z : P')
    (hz1 : q z = 1) (hzc : ∀ x, x * z = z * x) (t : P → P') (ht : ∀ x, q (t x) = x)
    (a : P → P → ℕ) (ha : ∀ x y, t x * t y = z ^ a x y * t (x * y)) (φ : G →* P) (ε : G → ℕ)
    (hε : ∀ g h, z ^ (a (φ g) (φ h) + ε (g * h)) = z ^ (ε g + ε h)) :
    ∃ φ' : G →* P', (∀ g, q (φ' g) = φ g) ∧ ∀ g, φ' g = (z ^ ε g)⁻¹ * t (φ g) := by
  have hcomm : ∀ (x : P') (n : ℕ), x * (z ^ n)⁻¹ = (z ^ n)⁻¹ * x := fun x n =>
    ((show Commute x z from hzc x).pow_right n).inv_right
  have hmul : ∀ g h, (z ^ ε (g * h))⁻¹ * t (φ (g * h)) =
      ((z ^ ε g)⁻¹ * t (φ g)) * ((z ^ ε h)⁻¹ * t (φ h)) := by
    intro g h
    symm
    calc ((z ^ ε g)⁻¹ * t (φ g)) * ((z ^ ε h)⁻¹ * t (φ h))
        = (z ^ ε g)⁻¹ * (t (φ g) * (z ^ ε h)⁻¹) * t (φ h) := by group
      _ = (z ^ ε g)⁻¹ * ((z ^ ε h)⁻¹ * t (φ g)) * t (φ h) := by rw [hcomm]
      _ = (z ^ ε g)⁻¹ * (z ^ ε h)⁻¹ * (t (φ g) * t (φ h)) := by group
      _ = (z ^ ε g)⁻¹ * (z ^ ε h)⁻¹ * (z ^ a (φ g) (φ h) * t (φ (g * h))) := by rw [ha, map_mul]
      _ = ((z ^ ε h * z ^ ε g)⁻¹ * z ^ a (φ g) (φ h)) * t (φ (g * h)) := by group
      _ = (z ^ ε (g * h))⁻¹ * t (φ (g * h)) := by
          congr 1
          rw [← pow_add, add_comm, ← hε, pow_add]
          group
  refine ⟨MonoidHom.mk' (fun g => (z ^ ε g)⁻¹ * t (φ g)) hmul, ?_, fun _ => rfl⟩
  intro g
  show q ((z ^ ε g)⁻¹ * t (φ g)) = φ g
  simp [hz1, ht]

variable (p : ℕ) [Fact p.Prime]

theorem centralKernelLifting_holds : CentralityStatement p := by
  intro hBR h90 hN H ζ P' P _ _ _ q hH hζ hζH hP' hq hc φ hφ
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Finite P := Finite.of_surjective q hq
  obtain ⟨z, hz1, hzo, hzc, hzg⟩ := cen_gen q hP' hc
  obtain ⟨ρ, hρφ⟩ : ∃ ρ : H →* φ.range, ∀ h, (ρ h : P) = φ h := ⟨φ.rangeRestrict, fun _ => rfl⟩
  have hρ : Function.Surjective ρ := by
    rintro ⟨_, h, rfl⟩
    exact ⟨h, Subtype.ext (hρφ h)⟩
  have hK : IsOpen (kerInAmbient ρ : Set (padicInertiaSubgroup p)) := by
    have h1 : IsOpen {h : H | φ h = 1} := hφ.isOpen_fiber 1
    have h2 := hH.isOpenMap_subtype_val _ h1
    convert h2 using 1
    ext σ
    constructor
    · intro hσ
      obtain ⟨n, hn, rfl⟩ := (cen_mem_K ρ _).1 hσ
      exact ⟨n, (hρφ n).symm.trans (congrArg Subtype.val hn), rfl⟩
    · rintro ⟨n, hn, rfl⟩
      exact (cen_mem_K ρ _).2 ⟨n, Subtype.ext ((hρφ n).trans hn), rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : P → P', ∀ x, q (t x) = x :=
    ⟨Function.surjInv hq, Function.surjInv_eq hq⟩
  have hex : ∀ x y, ∃ n : ℕ, z ^ n = t x * t y * (t (x * y))⁻¹ := fun x y =>
    hzg _ (by simp [ht])
  choose a ha using hex
  have ha' : ∀ x y, t x * t y = z ^ a x y * t (x * y) := by
    intro x y
    rw [ha]; group
  have hzc' : ∀ (x : P') (n : ℕ), x * z ^ n = z ^ n * x := fun x n =>
    (show Commute x z from hzc x).pow_right n
  have hcoc : ∀ x y w, z ^ (a x y + a (x * y) w) = z ^ (a y w + a x (y * w)) := by
    intro x y w
    have h1 : t x * t y * t w = z ^ (a x y + a (x * y) w) * t (x * y * w) := by
      rw [ha', mul_assoc, ha', ← mul_assoc, pow_add]
    have h2 : t x * t y * t w = z ^ (a y w + a x (y * w)) * t (x * y * w) := by
      rw [mul_assoc, ha' y w, ← mul_assoc, hzc', mul_assoc, ha', ← mul_assoc, pow_add,
        mul_assoc x y w]
    exact mul_right_cancel (h1.symm.trans h2)
  obtain ⟨ζA, hζA⟩ : ∃ ζA : fixedUnitsSubgroup p (kerInAmbient ρ), ((ζA : (PadicAlgebraicClosure p)ˣ) : PadicAlgebraicClosure p) = ζ :=
    ⟨⟨Units.mk0 ζ (hζ.ne_zero hp.ne_zero), fun σ hσ => hζH σ (by
      obtain ⟨n, _, rfl⟩ := (cen_mem_K ρ _).1 hσ
      exact n.2)⟩, rfl⟩
  have hζv : ∀ n : ℕ, (((ζA ^ n : fixedUnitsSubgroup p (kerInAmbient ρ)) : (PadicAlgebraicClosure p)ˣ) : PadicAlgebraicClosure p) = ζ ^ n := by
    intro n
    simp [hζA]
  have hζo : orderOf ζA = p := by
    rw [← Subgroup.orderOf_coe, ← orderOf_units, hζA]
    exact hζ.eq_orderOf.symm
  have hζp : ζA ^ p = 1 := by
    apply fixedUnitsSubgroup_ext
    rw [hζv, hζ.pow_eq_one]; rfl
  have htr : ∀ m n : ℕ, z ^ m = z ^ n ↔ ζA ^ m = ζA ^ n := by
    intro m n
    rw [pow_eq_pow_iff_modEq, pow_eq_pow_iff_modEq, hzo, hζo]
  have hζfix : ∀ g (n : ℕ), quotientSmulFixedUnits ρ hρ g (ζA ^ n) = ζA ^ n := by
    intro g n
    obtain ⟨g, rfl⟩ := hρ g
    apply fixedUnitsSubgroup_ext
    rw [quotientSmulFixedUnits_val, hζv, map_pow, hζH _ g.2]
  have hΓ : IsPGroup p φ.range := (hP'.of_surjective q hq).to_subgroup _
  obtain ⟨f, hf⟩ := @hBR φ.range (fixedUnitsSubgroup p (kerInAmbient ρ)) _ _ _ (quotientActionFixedUnits ρ hρ) hΓ
    (fun Q f hf => cen_h1 h90 ρ hρ hK Q f hf)
    (fun Q Q' σ h1 h2 h3 h4 h5 b hb =>
      fixedUnits_norm_surjective_of_relIndex_eq hN hζ hζH ρ hρ hK Q Q' σ h1 h2 h3 h4 h5 b hb)
    (fun g h => ζA ^ a g.1 h.1) (by
      intro g h k
      show ζA ^ _ * ζA ^ _ = quotientSmulFixedUnits ρ hρ g (ζA ^ _) * ζA ^ _
      rw [hζfix, ← pow_add, ← pow_add]
      exact (htr _ _).1 (hcoc _ _ _))
  replace hf : ∀ g h, ζA ^ a g.1 h.1 * f (g * h) = f g * quotientSmulFixedUnits ρ hρ g (f h) := hf
  have hsp : ∀ g (u : fixedUnitsSubgroup p (kerInAmbient ρ)) (n : ℕ),
      quotientSmulFixedUnits ρ hρ g (u ^ n) = (quotientSmulFixedUnits ρ hρ g u) ^ n := fun g u n =>
    @smul_pow' _ _ _ _ (quotientActionFixedUnits ρ hρ) g u n
  obtain ⟨γ, hγ⟩ := cen_h1 h90 ρ hρ hK ⊤ (fun g => f g ^ p) (by
    intro g _ h _
    show f (g * h) ^ p = f g ^ p * quotientSmulFixedUnits ρ hρ g (f h ^ p)
    rw [hsp, ← mul_pow, ← hf, mul_pow, ← pow_mul, mul_comm _ p, pow_mul, hζp, one_pow, one_mul])
  obtain ⟨β, e, hep, hemul, hedef⟩ := exists_rootsOfUnity_trivialisation hζ hζH
    (fun h => ((f (ρ h) : (PadicAlgebraicClosure p)ˣ) : PadicAlgebraicClosure p)) (fun g h => a (φ g) (φ h)) (by
      intro g h
      have h1 := congrArg (fun u : fixedUnitsSubgroup p (kerInAmbient ρ) => ((u : (PadicAlgebraicClosure p)ˣ) : PadicAlgebraicClosure p))
        (hf (ρ g) (ρ h))
      simp only [Subgroup.coe_mul, Units.val_mul, hζv] at h1
      rw [quotientSmulFixedUnits_val, ← map_mul, hρφ, hρφ] at h1
      exact h1)
    ((γ : (PadicAlgebraicClosure p)ˣ) : PadicAlgebraicClosure p) (Units.ne_zero _) (by
      intro h
      have h1 := congrArg (fun u : fixedUnitsSubgroup p (kerInAmbient ρ) => ((u : (PadicAlgebraicClosure p)ˣ) : PadicAlgebraicClosure p))
        (hγ (ρ h) trivial)
      simp only [Subgroup.coe_mul, Units.val_mul, Subgroup.coe_pow, Units.val_pow_eq_pow_val] at h1
      rw [quotientSmulFixedUnits_val] at h1
      exact h1)
  have hex2 : ∀ h, ∃ i : ℕ, ζ ^ i = e h := fun h =>
    (hζ.eq_pow_of_pow_eq_one (hep h)).imp (fun i hi => hi.2)
  choose ε hε using hex2
  have htr' : ∀ m n : ℕ, ζ ^ m = ζ ^ n → z ^ m = z ^ n := fun m n h =>
    (htr m n).2 (fixedUnitsSubgroup_ext (by rw [hζv, hζv]; exact h))
  obtain ⟨φ', hφ'q, hφ'd⟩ := cen_asm q z hz1 hzc t ht a ha' φ ε (by
    intro g h
    apply htr'
    rw [pow_add, pow_add, hε, hε, hε]
    exact hemul g h)
  refine ⟨φ', ?_, hφ'q⟩
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨{y | φ y = φ x} ∩ {y : H | ((y : padicInertiaSubgroup p) : padicAbsGaloisGroup p) β = ((x : padicInertiaSubgroup p) : padicAbsGaloisGroup p) β},
    (hφ.isOpen_fiber _).inter ((cen_lc_eval' H β).isOpen_fiber _), ⟨rfl, rfl⟩, ?_⟩
  rintro y ⟨hy1, hy2⟩
  have hy1' : φ y = φ x := hy1
  have hy2' : ((y : padicInertiaSubgroup p) : padicAbsGaloisGroup p) β = ((x : padicInertiaSubgroup p) : padicAbsGaloisGroup p) β := hy2
  have hρy : ρ y = ρ x := Subtype.ext ((hρφ y).trans (hy1'.trans (hρφ x).symm))
  have he : e y = e x := by rw [hedef, hedef, hρy, hy2']
  rw [hφ'd, hφ'd, hy1', htr' (ε y) (ε x) (by rw [hε, hε, he])]

end
end AbsoluteGrothendieck.InertiaProjectiveLifting.CentralGaschutzEmbedding
