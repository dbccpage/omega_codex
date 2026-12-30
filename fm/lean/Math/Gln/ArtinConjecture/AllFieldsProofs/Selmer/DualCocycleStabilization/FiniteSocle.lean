import Gln.ArtinConjecture.AllFieldsProofs.Selmer.DualCocycleStabilization.DualCocycles
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.DualCocycleStabilization.SpanOverLocalRing
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.TorsionSubmoduleDescendingChain
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal ArtinAllFieldsProofs.EventuallyVersal
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {D : Setting p} {j : ℕ} {y : Arc p n} {S₀' : D.K.Lev}

theorem mem_Zmod {z : DualPowerSeriesCochain D n} {S : D.K.Lev} : z ∈ Zmod (D := D) y S ↔ IsTorsionDualCocycle y S z := Iff.rfl

theorem yX (hy : IsFirstOrderSurjectiveSolution D S₀'.set j ⊥ y) {x : 𝔾 p} (hx : x ∈ D.k) :
    ∃ B : Mat n (PowerSeries (ZMod p)), y x = 1 + (PowerSeries.X : PowerSeries (ZMod p)) • B := by
  refine ⟨Matrix.of fun i k => PowerSeries.mk fun d => PowerSeries.coeff (d + 1) ((y x - 1) i k), ?_⟩
  have e : y x - 1 = (PowerSeries.X : PowerSeries (ZMod p)) •
      Matrix.of fun i k => PowerSeries.mk fun d => PowerSeries.coeff (d + 1) ((y x - 1) i k) := by
    refine Matrix.ext fun i k => ?_
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    refine eq_X_mul_shift' ?_
    have h := hy.res x hx i k
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not] at h
    exact h
  rw [← e]; abel

theorem socle_fd {A : D.Cls} (S₀ : A.Level) (hy : IsFirstOrderSurjectiveSolution D S₀.1.set j ⊥ y) :
    FiniteDimensional (ZMod p) (layer muX (Zmod (D := D) y S₀.1) 1) := by
  classical
  obtain ⟨s, hs⟩ := Cl.fg (K := D.K.K) (S := S₀.1.set) S₀.1.isLevel.toIsPrimeSet
  let lift : Cl (D.K.G : Subgroup (𝔾 p)) S₀.1.set → D.K.G := fun c => Quotient.out c
  let Φ : DualPowerSeriesCochain D n →ₗ[ZMod p] (s → Fin (n + 1) → Fin (n + 1) → ZMod p) :=
    { toFun := fun z c a b => z (lift c) (Matrix.single a b 1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : ∀ z ∈ layer muX (Zmod (D := D) y S₀.1) 1, Φ z = 0 → z = 0 := by
    intro z hz hΦ
    have hz' := (mem_layer (muX (D := D) (n := n))).1 hz
    have hZ : IsTorsionDualCocycle y S₀.1 z := mem_Zmod.1 hz'.1
    have hX1 := hz'.2
    have hX : ∀ g M, z g ((PowerSeries.X : PowerSeries (ZMod p)) • M) = 0 := fun g M => by
      have : ((muX ^ 1) z) g M = (0 : DualPowerSeriesCochain D n) g M := by rw [hX1]
      rw [muX_pow_apply, pow_one] at this
      exact this
    have conjX : ∀ (g h : D.K.G) M, z h (y (↑g)⁻¹ * M * y ↑g) = z h M := by
      intro g h M
      obtain ⟨B, hB⟩ := yX (S₀' := S₀.1) hy (K_le_k g.2)
      obtain ⟨B', hB'⟩ := yX (S₀' := S₀.1) hy (K_le_k (inv_mem g.2))
      have e : y (↑g)⁻¹ * M * y ↑g = M + (PowerSeries.X : PowerSeries (ZMod p)) •
          (B' * M + M * B + (PowerSeries.X : PowerSeries (ZMod p)) • (B' * M * B)) := by
        rw [hB, hB']
        simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, mul_assoc]
        abel
      rw [e, map_add, hX, add_zero]
    have z1 : z 1 = 0 := by
      ext M
      have := hZ.co 1 1 M
      simp only [mul_one, inv_one, OneMemClass.coe_one] at this
      rw [y_one hy, one_mul, mul_one] at this
      simpa using this
    have hchi : ∀ a b g, z g (Matrix.single a b 1) = 0 := by
      intro a b
      let f : D.K.G →* Multiplicative (ZMod p) :=
        { toFun := fun g => Multiplicative.ofAdd (z g (Matrix.single a b 1))
          map_one' := by simp [z1]
          map_mul' := fun g h => by
            rw [hZ.co, conjX, ofAdd_add] }
      have kerle : clKer (D.K.G : Subgroup (𝔾 p)) S₀.1.set ≤ f.ker := by
        refine sInf_le ⟨?_, Abelianization.commutator_subset_ker f, ⟨1, fun g => ?_⟩, fun w hw x hx => ?_⟩
        · obtain ⟨V, hVo, hV1, hV⟩ := hZ.lc (Matrix.single a b 1)
          refine Subgroup.isOpen_of_mem_nhds (g := 1) _ (Filter.mem_of_superset (hVo.mem_nhds hV1) fun h hh => ?_)
          show f h = 1
          have := hV 1 h hh
          rw [one_mul, z1] at this
          simp [f, this]
        · show f (g ^ p ^ 1) = 1
          rw [map_pow, pow_one]
          simp only [f, MonoidHom.coe_mk, OneHom.coe_mk, ← ofAdd_nsmul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul,
            ofAdd_zero]
        · show f x = 1
          have hx' : (x : 𝔾 p) ∈ w.I := hx
          simp [f, hZ.un x ⟨w, hw, hx'⟩]
      let fbar := QuotientGroup.lift (clKer (D.K.G : Subgroup (𝔾 p)) S₀.1.set) f kerle
      have hfbar : ∀ x : D.K.G, fbar (QuotientGroup.mk (s := clKer (D.K.G : Subgroup (𝔾 p)) S₀.1.set) x) = f x :=
        fun x => rfl
      let E : Subgroup (Cl (D.K.G : Subgroup (𝔾 p)) S₀.1.set) := fbar.ker
      have hsE : (s : Set (Cl (D.K.G : Subgroup (𝔾 p)) S₀.1.set)) ⊆ E := by
        intro c hc
        show fbar c = 1
        have hc' : fbar c = f (lift c) := by
          conv_lhs => rw [← QuotientGroup.out_eq' c]
          rfl
        rw [hc']
        have := congrFun (congrFun (congrFun hΦ ⟨c, hc⟩) a) b
        simp [f, Φ] at this ⊢
        exact this
      have hEo : IsOpen (E : Set (Cl (D.K.G : Subgroup (𝔾 p)) S₀.1.set)) := by
        have e : (E : Set (Cl (D.K.G : Subgroup (𝔾 p)) S₀.1.set)) = QuotientGroup.mk '' (f.ker : Set D.K.G) := by
          ext c
          obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
          constructor
          · intro h; exact ⟨x, h, rfl⟩
          · rintro ⟨x', hx', hxx⟩
            show fbar _ = 1
            rw [← hxx, hfbar]; exact hx'
        rw [e]
        refine QuotientGroup.isOpenMap_coe _ ?_
        obtain ⟨V, hVo, hV1, hV⟩ := hZ.lc (Matrix.single a b 1)
        refine Subgroup.isOpen_of_mem_nhds (g := 1) _ (Filter.mem_of_superset (hVo.mem_nhds hV1) fun h hh => ?_)
        show f h = 1
        have := hV 1 h hh
        rw [one_mul, z1] at this
        simp [f, this]
      have htop : (⊤ : Subgroup (Cl (D.K.G : Subgroup (𝔾 p)) S₀.1.set)) ≤ E := by
        rw [← hs]
        exact Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 hsE)
          (Subgroup.isClosed_of_isOpen _ hEo)
      intro g
      have : f g = 1 := by rw [← hfbar]; exact htop (Subgroup.mem_top _)
      simpa [f] using this
    funext g
    ext M
    show z g M = 0
    rw [Matrix.matrix_eq_sum_single M, map_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun b _ => ?_
    set c := PowerSeries.constantCoeff (M a b)
    have hM : M a b = PowerSeries.C c + PowerSeries.X * PowerSeries.mk fun d => PowerSeries.coeff (d + 1) (M a b) := by
      rw [← PowerSeries.sub_const_eq_X_mul_shift]; abel
    have hC : Matrix.single a b (PowerSeries.C c) = (c.val : ℕ) • Matrix.single a b (1 : PowerSeries (ZMod p)) := by
      rw [Matrix.smul_single, nsmul_one, ← map_natCast (PowerSeries.C (R := ZMod p)), ZMod.natCast_zmod_val]
    have e : Matrix.single a b (M a b) = (c.val : ℕ) • Matrix.single a b 1 +
        (PowerSeries.X : PowerSeries (ZMod p)) • Matrix.single a b (PowerSeries.mk fun d =>
          PowerSeries.coeff (d + 1) (M a b)) := by
      conv_lhs => rw [hM]
      rw [Matrix.single_add, hC, Matrix.smul_single (PowerSeries.X : PowerSeries (ZMod p)), smul_eq_mul]
    rw [e, map_add, map_nsmul, hchi, nsmul_zero, hX, add_zero]
  have hΨ : Function.Injective ((Φ.domRestrict (layer muX (Zmod (D := D) y S₀.1) 1))) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro w hw
    rw [LinearMap.mem_ker] at hw
    rw [Submodule.mem_bot]
    exact Subtype.ext (inj w.1 w.2 hw)
  exact Module.Finite.of_injective _ hΨ

theorem exists_S₁ {A : D.Cls} (S₀ : A.Level) (hy : IsFirstOrderSurjectiveSolution D S₀.1.set j ⊥ y) :
    ∃ S₁ : A.Level, S₀ ≤ S₁ ∧ ∀ S : A.Level, S₁ ≤ S → DualCocyclesKillingNewPrimes (D := D) y S₀.1 S.1 = DualCocyclesKillingNewPrimes y S₀.1 S₁.1 := by
  haveI : Nonempty {T : A.Level // S₀ ≤ T} := ⟨⟨S₀, le_rfl⟩⟩
  obtain ⟨⟨S₁, h01⟩, hst⟩ := exists_stable_tors (socle_fd S₀ hy) (Zmod_mu y S₀.1)
    (fun T : {T : A.Level // S₀ ≤ T} => DualCocyclesKillingNewPrimes (D := D) y S₀.1 T.1.1)
    (fun T T' h => levelCocycles_antitone y S₀.1 h) (fun T => levelCocycles_le_Zmod y S₀.1 _) (fun T => muX_mem_levelCocycles y S₀.1 _) (Zmod_tors y S₀.1)
  exact ⟨S₁, h01, fun S hS => hst ⟨S, h01.trans hS⟩ hS⟩

end ArtinAllFieldsProofs.TorsionSubmoduleDescendingChain
