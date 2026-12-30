import Gln.Functoriality.SmallRank.PadicGroups.SupercuspidalCongruences.FourierInversion
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
open scoped Matrix Classical Topology
open AutomorphyLiftingStatement UnitarySimilitudeShimura.Cl UnitaryTraceFormula.SmallMatrixCongruences
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace ModularityOverCMFields.RootOfUnityCongruence₂
variable {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {G Γ κ : Type} [Group G] [Group Γ] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace G] [IsTopologicalGroup G] {j : Γ →* G}
theorem sharp {X Y : Type} {f : X → Y → ℂ} {r} (hf : Bd ι f r) (f0 : f ≠ 0) {t : ℂ}
    (h : ∀ r, Bd ι f r → Bd ι (t • f) r) : ι.symm t ∈ Ol l := by
  have bd : BddAbove (Set.range fun p : X × Y => ‖ι.symm (f p.1 p.2)‖) := ⟨r, by rintro _ ⟨p, rfl⟩; exact hf _ _⟩
  obtain ⟨x, hx⟩ := Function.ne_iff.1 f0
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hx
  haveI : Nonempty (X × Y) := ⟨(x, y)⟩
  have b : Bd ι f (⨆ p : X × Y, ‖ι.symm (f p.1 p.2)‖) := fun x y => le_ciSup bd (x, y)
  have p : 0 < ‖ι.symm (f x y)‖ := norm_pos_iff.2 (by simpa using hy)
  have p' := p.trans_le (b x y)
  rw [mem_Ol]
  by_contra! hc
  have : (⨆ p : X × Y, ‖ι.symm (f p.1 p.2)‖) ≤ (⨆ p : X × Y, ‖ι.symm (f p.1 p.2)‖) / ‖ι.symm t‖ := ciSup_le fun p => by
    have := h _ b p.1 p.2
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, norm_mul] at this
    rw [le_div_iff₀ (by linarith)]; linarith
  rw [le_div_iff₀ (by linarith)] at this
  nlinarith
theorem tw1 (F : G → κ → ℂ) : tw (1 : G →* Matrix κ κ ℂ) F = F := funext fun g => by simp [tw_apply]
theorem bd1 (hc : ∃ Q : Set G, IsCompact Q ∧ ∀ g, ∃ γ, ∃ q ∈ Q, g = j γ * q) {F : G → κ → ℂ} (hF : IsEquivariantSmoothForm j (1 : Γ →* Matrix κ κ ℂ) F) :
    ∃ r, Bd ι F r := by
  obtain ⟨r, -, h⟩ := tw_bd (ι := ι) (τ := (1 : G →* Matrix κ κ ℂ)) hc (fun a b => continuous_const (y := ι.symm ((1 : Matrix κ κ ℂ) a b))) (F := F) hF
  exact ⟨r, tw1 F ▸ h⟩
def rt (ι : Ql l ≃+* ℂ) (ψ : AddChar (ZMod l) ℂ) : Ol l := ⟨ι.symm (ψ 1), mem_Ol.2 (by
  have : ι.symm (ψ 1) ^ l = 1 := by rw [← map_pow, ← AddChar.map_nsmul_eq_pow]; simp
  have := congrArg norm this
  rw [norm_pow, norm_one] at this
  exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (Fact.out : l.Prime).ne_zero).1 this).le)⟩
theorem rootOfUnity_pow_eq_addChar (ψ : AddChar (ZMod l) ℂ) (n : ℕ) : ι ((rt ι ψ : Ql l) ^ n) = ψ n := by
  rw [map_pow, show ι (rt ι ψ : Ql l) = ψ 1 from ι.apply_symm_apply _, ← AddChar.map_nsmul_eq_pow]; simp
theorem rootOfUnity_pow_prime_eq_one (ψ : AddChar (ZMod l) ℂ) : rt ι ψ ^ l = 1 := Subtype.ext (ι.injective (by
  push_cast; rw [rootOfUnity_pow_eq_addChar]; simp))
theorem rootOfUnity_ne_one {ψ : AddChar (ZMod l) ℂ} (h : ψ ≠ 1) : rt ι ψ ≠ 1 := fun e => h (by
  ext z
  rw [← ZMod.natCast_zmod_val z, ← rootOfUnity_pow_eq_addChar (ι := ι), e]; simp)
def AddCharTwistExtension (ψ : AddChar (ZMod l) ℂ) : (G → κ → ℂ) →ₗ[ℂ] (G × Multiplicative (ZMod l) → κ → ℂ) where
  toFun f p := ψ (-p.2.toAdd) • f p.1
  map_add' f g := by ext x; simp [mul_add]
  map_smul' c f := by ext x; simp; ring
def J2 {I : Type} (JJ : I → Finset G) (o : Option I) : Finset (G × Multiplicative (ZMod l)) :=
  o.elim {(1, .ofAdd (-1))} fun i => (JJ i).map ⟨fun x => (x, 1), fun _ _ h => congrArg Prod.fst h⟩
theorem TT_J2_EE_eq_smul {I : Type} (JJ : I → Finset G) (ψ : AddChar (ZMod l) ℂ) {f : G → κ → ℂ} {b : I → Ol l}
    (h : ∀ i, TT (JJ i) f = ι (b i) • f) (o : Option I) :
    TT (J2 JJ o) (AddCharTwistExtension ψ f) = ι ((o.elim (rt ι ψ) b : Ol l) : Ql l) • AddCharTwistExtension ψ f := by
  funext p
  cases o with
  | none =>
    show ∑ a ∈ {((1 : G), Multiplicative.ofAdd (-1 : ZMod l))}, AddCharTwistExtension ψ f (p * a) = ι (ι.symm (ψ 1)) • ψ (-p.2.toAdd) • f p.1
    simp [AddCharTwistExtension, smul_smul, ← AddChar.map_add_eq_mul]
  | some i =>
    have : ∑ a ∈ JJ i, f (p.1 * a) = ι (b i) • f p.1 := congrFun (h i) p.1
    show ∑ a ∈ (JJ i).map _, AddCharTwistExtension ψ f (p * a) = ι (b i) • ψ (-p.2.toAdd) • f p.1
    rw [Finset.sum_map, smul_comm, ← this, Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => by
      show ψ (-(p.2 * 1).toAdd) • f (p.1 * a) = _
      rw [mul_one]
theorem core (hc : ∃ Q : Set G, IsCompact Q ∧ ∀ g, ∃ γ, ∃ q ∈ Q, g = j γ * q) {F : G → κ → ℂ} (hF : IsEquivariantSmoothForm j (1 : Γ →* Matrix κ κ ℂ) F) (F0 : F ≠ 0)
    {I : Type} (JJ : I → Finset G) (t : I → ℂ) (ht : ∀ i, TT (JJ i) F = t i • F) {β : Type}
    (P : AddChar (ZMod l) ℂ → β → (I → ℂ) → Prop) (U : Subgroup G) (χ : G → ZMod l) (c : G → ℂ)
    (hU : ∀ u ∈ U, ∀ g, F (g * u) = c u • F g) (fr : ∀ γ g, g⁻¹ * j γ * g ∈ U → γ = 1)
    (χm : ∀ u ∈ U, ∀ v ∈ U, χ (u * v) = χ u + χ v)
    (up : ∀ ψ : AddChar (ZMod l) ℂ, ψ ≠ 1 → ∀ Φ : G → κ → ℂ, (∀ γ g, Φ (j γ * g) = Φ g) →
        (∀ u ∈ U, ∀ g, Φ (g * u) = (c u * ψ (χ u)) • Φ g) → Φ ∈ Submodule.span ℂ {Ψ | IsEquivariantSmoothForm j (1 : Γ →* Matrix κ κ ℂ) Ψ ∧ Ψ ≠ 0 ∧
          ∃ b s, P ψ b s ∧ ∀ i, TT (JJ i) Ψ = s i • Ψ}) :
    ∃ α : I → Ol l, (∀ i, ι (α i) = t i) ∧ ∃ (J : Type) (_ : Finite J) (ψ : J → AddChar (ZMod l) ℂ) (y : J → β) (b : J → I → Ol l),
      (∀ x, ψ x ≠ 1 ∧ P (ψ x) (y x) fun i => ι (b x i)) ∧ ∀ Q : MvPolynomial (Option I) (Ol l),
        (∀ x, MvPolynomial.eval (fun o => o.elim (rt ι (ψ x)) (b x)) Q = 0) →
        (l : Ol l) ∣ MvPolynomial.eval (fun o => o.elim 1 α) Q := by
  obtain ⟨r, hr⟩ := bd1 (ι := ι) hc hF
  let α : I → Ol l := fun i => ⟨ι.symm (t i), int_eig (ctr_one_TT _) hr F0 (ht i)⟩
  have hα : ∀ i, ι (α i) = t i := fun i => ι.apply_symm_apply _
  refine ⟨α, hα, ?_⟩
  have l0 : (l : Ql l) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have l1 : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  obtain ⟨s, sU, hs⟩ := sec j U fr
  let Φ : AddChar (ZMod l) ℂ → G → κ → ℂ := fun ψ g => ψ (χ (s g)) • F g
  let H : G × Multiplicative (ZMod l) → κ → ℂ := fun p => if χ (s p.1) + -p.2.toAdd = 0 then F p.1 else 0
  have e1 : ∑ ψ, AddCharTwistExtension ψ (Φ ψ) = (l : ℂ) • H := funext fun p => by
    have := AddChar.sum_apply_eq_ite (χ (s p.1) + -p.2.toAdd)
    simp only [AddChar.map_add_eq_mul, ZMod.card, mul_comm] at this
    simp only [Finset.sum_apply, AddCharTwistExtension, Φ, H, LinearMap.coe_mk, AddHom.coe_mk, smul_smul, ← Finset.sum_smul, Pi.smul_apply,
      mul_comm, this]
    split_ifs <;> simp
  have sp : ∀ ψ : {ψ : AddChar (ZMod l) ℂ // ψ ≠ 1}, _ := fun ψ => Submodule.mem_span_set'.1 (up ψ.1 ψ.2 (Φ ψ.1)
    (fun γ g => by
      have := hs γ g 1 (one_mem _)
      rw [mul_one, mul_one] at this
      simp only [Φ, this, hF.1, MonoidHom.one_apply, Matrix.one_mulVec])
    fun u hu g => by
      have := hs 1 g u hu
      rw [map_one, one_mul] at this
      simp only [Φ, this, χm _ (sU g) u hu, AddChar.map_add_eq_mul, hU u hu, smul_smul]
      congr 1; ring)
  choose n cf y hy using sp
  choose b s' Pb hb using fun ψ x => (y ψ x).2.2.2
  let c : (Σ ψ, Fin (n ψ)) → I → Ol l := fun x i => ⟨ι.symm (s' x.1 x.2 i),
    (bd1 (ι := ι) hc (y x.1 x.2).2.1).elim fun _ h => int_eig (ctr_one_TT _) h (y x.1 x.2).2.2.1 (hb _ _ i)⟩
  refine ⟨Σ ψ, Fin (n ψ), inferInstance, fun x => x.1.1, fun x => b x.1 x.2, c,
    fun x => ⟨x.1.2, by simpa [c] using Pb x.1 x.2⟩, fun Q hQ => ?_⟩
  obtain ⟨D, d1, d2⟩ := ex_D (ι := ι) (fun o => TT (κ := κ) (J2 (l := l) JJ o)) (fun i => ctr_one_TT _) Q
  have r1 : rt ι (1 : AddChar (ZMod l) ℂ) = 1 := Subtype.ext (by simp [rt])
  have f1 : ι (MvPolynomial.eval (fun o => o.elim 1 α) Q : Ol l) • AddCharTwistExtension 1 F = (l : ℂ) • D H := by
    rw [← map_smul D, ← e1, map_sum, Finset.sum_eq_single 1 (fun ψ _ h1 => ?_) (by simp), ← r1,
      show Φ 1 = F from funext fun g => by simp [Φ]]
    · exact (d2 _ _ (TT_J2_EE_eq_smul JJ 1 fun i => by rw [hα, ht])).symm
    rw [← hy ⟨ψ, h1⟩, map_sum, map_sum]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [map_smul, map_smul, d2 _ _ (TT_J2_EE_eq_smul (b := c ⟨⟨ψ, h1⟩, x⟩) JJ ψ fun i => by simpa [c] using hb _ x i), hQ ⟨⟨ψ, h1⟩, x⟩]
    simp
  have := sharp hr F0 (t := ι (MvPolynomial.eval (fun o => o.elim 1 α) Q : Ol l) / l) fun r hr x a => by
    have b : Bd ι H r := fun p y => by
      simp only [H]
      split_ifs
      · exact hr _ _
      · simpa using (norm_nonneg _).trans (hr x y)
    have e := congrFun (congrFun f1 (x, 1)) a
    simp only [Pi.smul_apply, smul_eq_mul, AddCharTwistExtension, LinearMap.coe_mk, AddHom.coe_mk, AddChar.one_apply, one_mul] at e
    have := d1 _ _ b (x, 1) a
    rw [one_mul] at this
    rwa [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, e, mul_div_cancel_left₀ _ l1]
  refine ⟨⟨_, this⟩, Subtype.ext ?_⟩
  simp; field_simp
end ModularityOverCMFields.RootOfUnityCongruence₂
