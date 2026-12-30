import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.InertHeckeOperators
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.UnlinkedPrincipalSeries
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
noncomputable section
namespace UnitaryBaseChange.SphericalGeneralLinearTransfer
variable {F : Type} [Field F] [NumberField F]
def wt (v : Pl F) (n : ℕ) (α : Fin (2 * n + 1) → ℂ) (a : Fin (2 * n + 1) → ℤ) : ℂ :=
  ∏ i, (α i * (SymplecticTransfer.qv v : ℂ) ^ ((n : ℤ) - (i : ℕ))) ^ a i
def Cov (v : Pl F) (n : ℕ) {X : Type} (Λ : Set X) (t : X → GLv (Fin (2 * n + 1)) v) (χ : X → ℂ)
    (α : Fin (2 * n + 1) → ℂ) : Prop :=
  (∀ x ∈ Λ, ∃ a, StrictAnti a ∧ (∃ i ∈ AutomorphicRepresentationsGL.Iw v _, ∃ j ∈ AutomorphicRepresentationsGL.Iw v _, t x = i * SymplecticTransfer.tμ _ v a * j) ∧ χ x = wt v n α a) ∧
  ∀ a, StrictAnti a → ∃ x ∈ Λ, (∃ i ∈ AutomorphicRepresentationsGL.Iw v _, ∃ j ∈ AutomorphicRepresentationsGL.Iw v _, t x = i * SymplecticTransfer.tμ _ v a * j) ∧ χ x = wt v n α a
def unitaryWeylStabilizerCard {n : ℕ} (α : Fin (2 * n + 1) → ℂ) : ℕ :=
  Nat.card {σ : Equiv.Perm (Fin (2 * n + 1)) // (∀ i, σ i.rev = (σ i).rev) ∧ α ∘ σ = α}
def GenericAntitoneIsPrincipalSeries : Prop := ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (v : Pl F) (n : ℕ) (ρ : Rp (GLv (Fin (2 * n + 1)) v))
  {X : Type} (Λ : Set X) (t : X → GLv (Fin (2 * n + 1)) v) (χ : X → ℂ) (α : Fin (2 * n + 1) → ℂ),
  ρ.Good → Cov v n Λ t χ α → (∃ ψ : AddChar (Fv F v) Circle, Continuous ψ ∧ ψ ≠ 1 ∧ AutomorphicRepresentationsGL.Generic ρ ψ) →
  Antitone (fun i => ‖α i‖) → gen ρ (AutomorphicRepresentationsGL.Iw v _) Λ t χ ≠ ⊥ →
  SimpleTraceFormula.IsUnlinkedParameter (SymplecticTransfer.qv v) α ∧ ∀ β, AutomorphicRepresentationsGL.ms β = AutomorphicRepresentationsGL.ms α → AutomorphicRepresentationsGL.HeckeM ρ β
def GL2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) (n : ℕ) (ρ : Rp (GLv (Fin (2 * n + 1)) v))
  {X : Type} (Λ : Set X) (t : X → GLv (Fin (2 * n + 1)) v) (χ : X → ℂ) (α : Fin (2 * n + 1) → ℂ),
  ρ.Good → Cov v n Λ t χ α → AutomorphicRepresentationsGL.HeckeM ρ α → SimpleTraceFormula.IsUnlinkedParameter (SymplecticTransfer.qv v) α → (∀ i, α i * α i.rev = 1) →
  ∀ (θ : GLv (Fin (2 * n + 1)) v → GLv (Fin (2 * n + 1)) v) (k : Module.End ℂ ρ.Y) (η : ℂ),
  (∀ g ∈ AutomorphicRepresentationsGL.Iw v _, θ g ∈ AutomorphicRepresentationsGL.Iw v _) → (∀ g h, θ (g * h) = θ g * θ h) → (∀ g, θ (θ g) = g) →
  (∀ a, StrictAnti a → ∃ i ∈ AutomorphicRepresentationsGL.Iw v _, ∃ j ∈ AutomorphicRepresentationsGL.Iw v _, θ (SymplecticTransfer.tμ _ v a) = i * SymplecticTransfer.tμ _ v (fun p => -a p.rev) * j) →
  (∀ g, k * ρ.π g = ρ.π (θ g) * k) → (∀ y ∈ fx ρ (SymplecticTransfer.IntegralGLSubgroup v _), k y = η • y) →
  trOn (gen ρ (AutomorphicRepresentationsGL.Iw v _) Λ t χ) k = η * unitaryWeylStabilizerCard α
def Core : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] (v : Pl E) (N : ℕ) (ρ : Rp (GLv (Fin N) v)) (z : Fin N → ℂ),
  0 < N → ρ.Good → (∃ ψ : AddChar (Fv E v) Circle, Continuous ψ ∧ ψ ≠ 1 ∧ AutomorphicRepresentationsGL.Generic ρ ψ) →
  AutomorphicRepresentationsGL.Lc.Emb (SimpleTraceFormula.Iw.PS v z) ρ → Antitone (fun i => ‖SimpleTraceFormula.Iw.al v z i‖) → SimpleTraceFormula.IsUnlinkedParameter (SymplecticTransfer.qv v) (SimpleTraceFormula.Iw.al v z)
end UnitaryBaseChange.SphericalGeneralLinearTransfer
end
end
section
open Module LinearMap
noncomputable section
namespace UnitaryBaseChange.SphericalGeneralLinearTransfer
variable {Λ V : Type} [AddCommGroup V] [Module ℂ V]
theorem dual_pow (θ : End ℂ V) (l : Dual ℂ V) (χ c : ℂ) (hl : ∀ x, l (θ x) = χ * l x) (m : ℕ) (x : V) :
    l (((θ - c • 1) ^ m) x) = (χ - c) ^ m * l x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih => rw [pow_succ, Module.End.mul_apply, ih, LinearMap.sub_apply, map_sub, hl, LinearMap.smul_apply, map_smul, Module.End.one_apply,
      smul_eq_mul, pow_succ]; ring
theorem restr_pow (θ : End ℂ V) (p : Submodule ℂ V) (h : ∀ x ∈ p, θ x ∈ p) (c : ℂ) (m : ℕ) (x : p) :
    ((((θ.restrict h) - c • 1) ^ m) x : V) = ((θ - c • 1) ^ m) (x : V) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih => rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply]; rfl
theorem exists_common_eigenfunctional_of_genEigenvector : ∀ (N : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (θ : Λ → End ℂ V),
    finrank ℂ V = N → (∀ a b, Commute (θ a) (θ b)) → ∀ (lam : Λ → ℂ) (y : V), y ≠ 0 →
    (∀ a, ∃ m : ℕ, ((θ a - lam a • 1) ^ m) y = 0) → ∃ l : Dual ℂ V, l ≠ 0 ∧ ∀ a x, l (θ a x) = lam a * l x := by
  intro N
  induction N with
  | zero =>
    intro V _ _ _ θ e _ lam y y0 _
    exact absurd (finrank_zero_iff.1 e |>.elim y 0) y0
  | succ N ih =>
    intro V _ _ _ θ e h lam y y0 hy
    have := nontrivial_of_finrank_eq_succ e
    obtain ⟨χ, l, l0, hl⟩ := SimpleTraceFormula.Iw.eig (V := Dual ℂ V) (fun a => (θ a).dualMap) fun a b => by
      show (θ a).dualMap ∘ₗ (θ b).dualMap = (θ b).dualMap ∘ₗ (θ a).dualMap
      rw [dualMap_comp_dualMap, dualMap_comp_dualMap]; exact congrArg _ (h b a).eq
    replace hl : ∀ a y, l (θ a y) = χ a * l y := fun a y => LinearMap.congr_fun (hl a) y
    by_cases c : χ = lam
    · exact ⟨l, l0, c ▸ hl⟩
    obtain ⟨a0, c0⟩ := Function.ne_iff.1 c
    have ly : l y = 0 := by
      obtain ⟨m, hm⟩ := hy a0
      have := dual_pow (θ a0) l (χ a0) (lam a0) (hl a0) m y
      rw [hm, map_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ (sub_ne_zero.2 c0))
    have k : ∀ a, ∀ x ∈ ker l, θ a x ∈ ker l := fun a x hx => by simp_all
    have k' : ∀ a x, (θ a - χ a • 1) x ∈ ker l := fun a x => by simp [hl]
    have d : finrank ℂ (ker l) = N := by have := Dual.finrank_ker_add_one_of_ne_zero l0; omega
    obtain ⟨l', a1, a2⟩ := ih (ker l) (fun a => (θ a).restrict (k a)) d (fun a b =>
      LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (h a b).eq x.1)) lam ⟨y, ly⟩
      (fun e => y0 (congrArg Subtype.val e)) fun a => by
        obtain ⟨m, hm⟩ := hy a
        exact ⟨m, Subtype.ext ((restr_pow (θ a) (ker l) (k a) (lam a) m ⟨y, ly⟩).trans hm)⟩
    refine ⟨l' ∘ₗ codRestrict _ _ (k' a0), fun z => a1 (LinearMap.ext fun x => ?_), fun b y => ?_⟩
    · have : l' ((θ a0).restrict (k a0) x - χ a0 • x) = 0 := LinearMap.congr_fun z x.1
      rw [map_sub, a2, map_smul, smul_eq_mul, ← sub_mul] at this
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (Ne.symm c0))
    · refine Eq.trans (congrArg l' (Subtype.ext ?_)) (a2 b _)
      have := LinearMap.congr_fun (h a0 b).eq y
      simp_all

section hkUU
open AdelicSymplecticBasics (Pl)
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {N : ℕ} {ρ : Rp (GLv (Fin N) v)}
theorem fx_eq : UnitaryBaseChange.fx ρ (AutomorphicRepresentationsGL.Iw v N) = SymplecticTransfer.LB.fx ρ.π (AutomorphicRepresentationsGL.Iw v N) :=
  Submodule.ext fun _ => ⟨fun h a ha => h ⟨a, ha⟩, fun h a => h a.1 a.2⟩
theorem iwahoriHecke_eq_zpow_smul (hs : SymplecticTransfer.Smooth ρ.π) {a : Fin N → ℤ} (ha : Antitone a) {y : ρ.Y} (hy : y ∈ SymplecticTransfer.LB.fx ρ.π (AutomorphicRepresentationsGL.Iw v N)) :
    hk ρ (AutomorphicRepresentationsGL.Iw v N) (SymplecticTransfer.tμ N v a) y =
      ((SymplecticTransfer.qv v : ℂ) ^ (LocalHarmonicAnalysis.Jac.SS' 0 (SimpleTraceFormula.Iw.mu N) (SimpleTraceFormula.Iw.mu N) a)) • (SimpleTraceFormula.Iw.IwahoriHeckeOperator₃ hs a ⟨y, hy⟩ : ρ.Y) := by
  classical
  obtain ⟨R, hR⟩ := SimpleTraceFormula.Iw.ex_reps (v := v) a
  have tm : SymplecticTransfer.tμ N v a = LocalHarmonicAnalysis.Jac.tG v a := Units.ext rfl
  rw [tm]
  set t := LocalHarmonicAnalysis.Jac.tG v a
  have inj : Function.Injective fun r : R => ((r.1 * t : GLv (Fin N) v) : GLv (Fin N) v ⧸ AutomorphicRepresentationsGL.Iw v N) := by
    intro r r' e
    have e' := QuotientGroup.eq.1 e
    obtain ⟨s, -, hs⟩ := hR.2 r'.1 (hR.1 r'.1 r'.2)
    have h1 := hs r'.1 ⟨r'.2, by simp [SimpleTraceFormula.Iw.mem_H, (SymplecticTransfer.IntegralGLSubgroup v (Fin N)).one_mem]⟩
    have h2 := hs r.1 ⟨r.2, SimpleTraceFormula.Iw.mem_H.2 (by
      have := SimpleTraceFormula.Iw.I_le e'
      simpa [mul_assoc] using this)⟩
    exact Subtype.ext (h2.trans h1.symm)
  have rng : Set.range (fun r : R => ((r.1 * t : GLv (Fin N) v) : GLv (Fin N) v ⧸ AutomorphicRepresentationsGL.Iw v N)) = UnitaryTraceComparison.dc (AutomorphicRepresentationsGL.Iw v N) t := by
    ext c; constructor
    · rintro ⟨r, rfl⟩; exact ⟨r.1, SimpleTraceFormula.Iw.N_I (hR.1 r.1 r.2), rfl⟩
    · rintro ⟨u, hu, rfl⟩
      have d := SimpleTraceFormula.Iw.doubleCosetIndicator_eq_sum_reps ha hR (u * t)
      rw [SimpleTraceFormula.doubleCosetIndicator₄, if_pos ⟨u, hu, 1, (AutomorphicRepresentationsGL.Iw v N).one_mem, by simp [t]⟩] at d
      obtain ⟨r, hr, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (d ▸ one_ne_zero)
      exact ⟨⟨r, hr⟩, QuotientGroup.eq.2 (by by_contra z; exact hne (if_neg z))⟩
  have hy' : y ∈ UnitaryBaseChange.fx ρ (AutomorphicRepresentationsGL.Iw v N) := by rw [fx_eq]; exact hy
  have hsum : hk ρ (AutomorphicRepresentationsGL.Iw v N) t y = ∑ r ∈ R, ρ.π (r * t) y := by
    rw [UnitaryBaseChange.InertHeckeOperators.hk_eq ρ t (fun r : R => r.1 * t) inj rng hy', finsum_eq_sum_of_fintype]
    exact Finset.sum_coe_sort R (fun r => ρ.π (r * t) y)
  have hfin : (UnitaryTraceComparison.dc (AutomorphicRepresentationsGL.Iw v N) t).Finite := rng ▸ Set.finite_range _
  have hfx : hk ρ (AutomorphicRepresentationsGL.Iw v N) t y ∈ SymplecticTransfer.LB.fx ρ.π (AutomorphicRepresentationsGL.Iw v N) := by rw [← fx_eq]; exact UnitaryBaseChange.InertHeckeOperators.hecke_mem_fx ρ hy' hfin
  have c := SimpleTraceFormula.Iw.cnt ha hR (SimpleTraceFormula.Iw.mu N)
  rw [Finset.filter_true_of_mem fun r hr => ⟨r, hR.1 r hr, LocalHarmonicAnalysis.Jac.rad_le_par (hR.1 r hr).1, by simp [SimpleTraceFormula.Iw.mem_H,
    (SymplecticTransfer.IntegralGLSubgroup v (Fin N)).one_mem]⟩] at c
  rw [← LocalHarmonicAnalysis.Jac.ej_eq_self_of_mem_fx hs SimpleTraceFormula.Iw.I_cpt hfx, hsum, map_sum]
  rw [Finset.sum_congr rfl fun r hr => by rw [map_mul, Module.End.mul_apply, LocalHarmonicAnalysis.Jac.ej_apply_translate hs SimpleTraceFormula.Iw.I_cpt (SimpleTraceFormula.Iw.N_I (hR.1 r hr))],
    Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
  congr 1
  rw [← Complex.ofReal_natCast, c, Complex.ofReal_zpow]
end hkUU
end UnitaryBaseChange.SphericalGeneralLinearTransfer
end
end
section
open Module LinearMap
open AdelicSymplecticBasics (Pl)
open AutomorphicComparison (Rp GLv)
noncomputable section
namespace UnitaryBaseChange.SphericalGeneralLinearTransfer
theorem hecke_mul_mul_of_mem {G : Type} [Group G] (ρ : Rp G) {J : Subgroup G} {i j : G} (hi : i ∈ J) (hj : j ∈ J) (s : G) :
    hk ρ J (i * s * j) = hk ρ J s := by
  have : UnitaryTraceComparison.dc J (i * s * j) = UnitaryTraceComparison.dc J s := by
    ext c; constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u * i, J.mul_mem hu hi, QuotientGroup.eq.2 (by simpa [mul_assoc] using J.inv_mem hj)⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u * i⁻¹, J.mul_mem hu (J.inv_mem hi), QuotientGroup.eq.2 (by simpa [mul_assoc] using hj)⟩
  funext y; simp only [hk, this]
theorem strict_mu (N : ℕ) : StrictAnti (SimpleTraceFormula.Iw.mu N) := fun i k h => by
  simp only [SimpleTraceFormula.Iw.mu]; have : (i : ℕ) < k := h; omega
theorem comp_ext {N : ℕ} {β γ : Fin N → ℂ} (hγ : ∀ i, γ i ≠ 0)
    (h : ∀ a : Fin N → ℤ, StrictAnti a → ∏ i, β i ^ a i = ∏ i, γ i ^ a i) : β = γ := by
  have s2 : StrictAnti fun i => 2 * SimpleTraceFormula.Iw.mu N i := fun i k hik => by
    have := strict_mu N hik; simp only at this ⊢; omega
  have s1 : StrictAnti fun i => 2 * SimpleTraceFormula.Iw.mu N i - 1 := fun i k hik => by
    have := strict_mu N hik; simp only at this ⊢; omega
  have b0 : ∀ i, β i ≠ 0 := fun i e => by
    have := h _ s1
    have hne : ∏ j, γ j ^ (2 * SimpleTraceFormula.Iw.mu N j - 1) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (hγ j)
    rw [← this] at hne
    exact Finset.prod_ne_zero_iff.1 hne i (Finset.mem_univ _) (by
      rw [e]; exact zero_zpow _ (by simp only [SimpleTraceFormula.Iw.mu]; omega))
  funext j
  have sj : StrictAnti fun i => 2 * SimpleTraceFormula.Iw.mu N i + (Pi.single j 1 : Fin N → ℤ) i := fun i k hik => by
    have := strict_mu N hik; simp only [Pi.single_apply] at this ⊢; split_ifs <;> omega
  have e1 := h _ s2
  have e2 := h _ sj
  have sp : ∀ δ : Fin N → ℂ, (∀ i, δ i ≠ 0) →
      ∏ i, δ i ^ (2 * SimpleTraceFormula.Iw.mu N i + (Pi.single j 1 : Fin N → ℤ) i) = (∏ i, δ i ^ (2 * SimpleTraceFormula.Iw.mu N i)) * δ j := fun δ hδ => by
    simp only [zpow_add₀ (hδ _), Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
    simp
  rw [sp β b0, sp γ hγ, e1] at e2
  exact mul_left_cancel₀ (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hγ i)) e2

theorem zpow_finset_sum₃ {x : ℂ} (hx : x ≠ 0) {ι : Type} (s : Finset ι) (f : ι → ℤ) :
    x ^ (∑ i ∈ s, f i) = ∏ i ∈ s, x ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, zpow_add₀ hx, ih]
section main
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
theorem iterate_iwahoriHecke_sub_eq_pow {N : ℕ} {ρ : Rp (GLv (Fin N) v)} (hs : SymplecticTransfer.Smooth ρ.π) {a : Fin N → ℤ} (ha : Antitone a) (w : ℂ) (m : ℕ)
    (y : SymplecticTransfer.LB.fx ρ.π (AutomorphicRepresentationsGL.Iw v N)) :
    (fun x => hk ρ (AutomorphicRepresentationsGL.Iw v N) (SymplecticTransfer.tμ N v a) x - w • x)^[m] (y : ρ.Y) =
      ((((SymplecticTransfer.qv v : ℂ) ^ (LocalHarmonicAnalysis.Jac.SS' 0 (SimpleTraceFormula.Iw.mu N) (SimpleTraceFormula.Iw.mu N) a)) • SimpleTraceFormula.Iw.IwahoriHeckeOperator₃ hs a - w • 1) ^ m) y := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', Module.End.mul_apply, iwahoriHecke_eq_zpow_smul hs ha (Submodule.coe_mem _)]
    simp
theorem exists_principalSeries_embedding_of_ne_bot {n : ℕ} {ρ : Rp (GLv (Fin (2 * n + 1)) v)} {X : Type} {Λ : Set X} {t : X → GLv (Fin (2 * n + 1)) v}
    {χ : X → ℂ} {α : Fin (2 * n + 1) → ℂ} (g : ρ.Good) (hc : Cov v n Λ t χ α)
    (hne : gen ρ (AutomorphicRepresentationsGL.Iw v _) Λ t χ ≠ ⊥) : ∃ z, SimpleTraceFormula.Iw.al v z = α ∧ AutomorphicRepresentationsGL.Lc.Emb (SimpleTraceFormula.Iw.PS v z) ρ := by
  have hs := g.1
  have : FiniteDimensional ℂ (SymplecticTransfer.LB.fx ρ.π (AutomorphicRepresentationsGL.Iw v (2 * n + 1))) :=
    SymplecticTransfer.LB.fd_adm (LocalHarmonicAnalysis.admissible_of_smooth_irreducible_GL v ρ.π g.1 g.2) SimpleTraceFormula.Iw.I_open
  obtain ⟨y, ⟨hy1, hy2⟩, y0⟩ : ∃ y, (y ∈ fx ρ (AutomorphicRepresentationsGL.Iw v _) ∧ ∀ x ∈ Λ, ∃ m : ℕ,
      (fun y => hk ρ (AutomorphicRepresentationsGL.Iw v _) (t x) y - χ x • y)^[m] y = 0) ∧ y ≠ 0 := by
    by_contra h; push Not at h
    exact hne (Submodule.span_eq_bot.2 fun y hy => h y hy)
  have hyV : y ∈ SymplecticTransfer.LB.fx ρ.π (AutomorphicRepresentationsGL.Iw v _) := by rw [← fx_eq]; exact hy1
  let c : (Fin (2 * n + 1) → ℤ) → ℂ := fun a => (SymplecticTransfer.qv v : ℂ) ^ (LocalHarmonicAnalysis.Jac.SS' 0 (SimpleTraceFormula.Iw.mu _) (SimpleTraceFormula.Iw.mu _) a)
  have c0 : ∀ a, c a ≠ 0 := fun a => zpow_ne_zero _ (by exact_mod_cast SymplecticTransfer.residueCard_ne_zero₄ v)
  let lam : {a : Fin (2 * n + 1) → ℤ // StrictAnti a} → ℂ := fun a => wt v n α a.1 / c a.1
  have gen' : ∀ a : {a // StrictAnti a}, ∃ m : ℕ, ((SimpleTraceFormula.Iw.IwahoriHeckeOperator₃ hs a.1 - lam a • 1) ^ m) ⟨y, hyV⟩ = 0 := by
    rintro ⟨a, ha⟩
    obtain ⟨x, hx, ⟨i, hi, j, hj, e⟩, ex⟩ := hc.2 a ha
    obtain ⟨m, hm⟩ := hy2 x hx
    refine ⟨m, ?_⟩
    rw [e, hecke_mul_mul_of_mem ρ hi hj, ex] at hm
    have h3 := iterate_iwahoriHecke_sub_eq_pow hs ha.antitone (wt v n α a) m ⟨y, hyV⟩
    rw [hm] at h3
    have e2 : c a • SimpleTraceFormula.Iw.IwahoriHeckeOperator₃ hs a - wt v n α a • (1 : Module.End ℂ (SymplecticTransfer.LB.fx ρ.π (AutomorphicRepresentationsGL.Iw v _))) =
        c a • (SimpleTraceFormula.Iw.IwahoriHeckeOperator₃ hs a - lam ⟨a, ha⟩ • 1) := by
      simp only [lam, smul_sub, smul_smul, mul_div_cancel₀ _ (c0 a)]
    rw [e2, smul_pow, LinearMap.smul_apply] at h3
    exact (smul_eq_zero.1 (Subtype.ext h3.symm)).resolve_left (pow_ne_zero _ (c0 a))
  obtain ⟨l, l0, hl⟩ := exists_common_eigenfunctional_of_genEigenvector _ _ (fun a : {a : Fin (2 * n + 1) → ℤ // StrictAnti a} => SimpleTraceFormula.Iw.IwahoriHeckeOperator₃ hs a.1) rfl
    (fun a b => by
      show SimpleTraceFormula.Iw.IwahoriHeckeOperator₃ hs a.1 * SimpleTraceFormula.Iw.IwahoriHeckeOperator₃ hs b.1 = SimpleTraceFormula.Iw.IwahoriHeckeOperator₃ hs b.1 * SimpleTraceFormula.Iw.IwahoriHeckeOperator₃ hs a.1
      rw [← SimpleTraceFormula.Iw.iwahoriHeckeOperator_add hs a.2.antitone b.2.antitone, ← SimpleTraceFormula.Iw.iwahoriHeckeOperator_add hs b.2.antitone a.2.antitone, add_comm a.1 b.1])
    lam ⟨y, hyV⟩ (fun e => y0 (congrArg Subtype.val e)) gen'
  have sS := strict_mu (2 * n + 1)
  let s : {a : Fin (2 * n + 1) → ℤ // StrictAnti a} := ⟨SimpleTraceFormula.Iw.mu _, sS⟩
  have ls : lam s ≠ 0 := fun e => l0 (LinearMap.ext fun x => by
    obtain ⟨x, rfl⟩ := LinearMap.surjective_of_injective (SimpleTraceFormula.Iw.UU_injective_of_antitone hs sS.antitone) x
    have := hl s x
    rw [this, e, zero_mul]; rfl)
  let χ' : {a : Fin (2 * n + 1) → ℤ // Antitone a} → ℂ := fun μ => lam ⟨μ.1 + SimpleTraceFormula.Iw.mu _, μ.2.add_strictAnti sS⟩ / lam s
  have key : ∀ (μ : {a : Fin (2 * n + 1) → ℤ // Antitone a}) x, l (SimpleTraceFormula.Iw.IwahoriHeckeOperator₃ hs μ.1 x) = χ' μ * l x := fun μ x => by
    have h1 := hl ⟨μ.1 + SimpleTraceFormula.Iw.mu _, μ.2.add_strictAnti sS⟩ x
    have h2 := hl s (SimpleTraceFormula.Iw.IwahoriHeckeOperator₃ hs μ.1 x)
    simp only at h1 h2
    rw [show SimpleTraceFormula.Iw.IwahoriHeckeOperator₃ hs (μ.1 + SimpleTraceFormula.Iw.mu _) = SimpleTraceFormula.Iw.IwahoriHeckeOperator₃ hs (SimpleTraceFormula.Iw.mu _) * SimpleTraceFormula.Iw.IwahoriHeckeOperator₃ hs μ.1 by
      rw [add_comm μ.1 (SimpleTraceFormula.Iw.mu _), SimpleTraceFormula.Iw.iwahoriHeckeOperator_add hs sS.antitone μ.2], Module.End.mul_apply, h2] at h1
    simp only [χ']
    rw [div_mul_eq_mul_div, eq_div_iff ls]
    linear_combination h1
  obtain ⟨y', hy'⟩ := not_forall.1 fun e => l0 (LinearMap.ext e)
  obtain ⟨w, hw⟩ := SimpleTraceFormula.Iw.ex_w (v := v) χ' (fun a e => l0 (LinearMap.ext fun x => by
      obtain ⟨x, rfl⟩ := LinearMap.surjective_of_injective (SimpleTraceFormula.Iw.UU_injective_of_antitone hs a.2) x
      rw [key, e, zero_mul]; rfl)) fun a b => mul_right_cancel₀ hy' (by
      rw [← key, SimpleTraceFormula.Iw.iwahoriHeckeOperator_add hs a.2 b.2, Module.End.mul_apply, key, key, mul_assoc])
  have borel₂ := SimpleTraceFormula.Iw.borel₂ hs l l0 w (fun μ hμ x => (key ⟨μ, hμ⟩ x).trans (by rw [hw ⟨μ, hμ⟩]))
  refine ⟨fun a => w a - AutomorphicRepresentationsGL.rhoB _ a, ?_, borel₂.emb g AutomorphicRepresentationsGL.Lc.rho_borel⟩
  have hlam : ∀ a (ha : StrictAnti a), wt v n α a / c a = ∏ i, ((SymplecticTransfer.qv v : ℂ) ^ (-w i)) ^ a i := fun a ha => by
    have := (hl ⟨a, ha⟩ y').symm.trans (key ⟨a, ha.antitone⟩ y')
    rw [hw] at this
    exact mul_right_cancel₀ hy' this
  have q0 : (SymplecticTransfer.qv v : ℂ) ≠ 0 := by exact_mod_cast SymplecticTransfer.residueCard_ne_zero₄ v
  have hc : ∀ a, c a = ∏ i : Fin (2 * n + 1), ((SymplecticTransfer.qv v : ℂ) ^ (2 * ((n : ℤ) - (i : ℕ)))) ^ a i := fun a => by
    have hS : LocalHarmonicAnalysis.Jac.SS' 0 (SimpleTraceFormula.Iw.mu _) (SimpleTraceFormula.Iw.mu _) a = ∑ i : Fin (2 * n + 1), 2 * ((n : ℤ) - (i : ℕ)) * a i := by
      have := SimpleTraceFormula.Iw.exponentSum_eq_sum_rho (w := 1) a
      have h2 : ∀ j : Fin (2 * n + 1), AutomorphicRepresentationsGL.rhoB (2 * n + 1) j + AutomorphicRepresentationsGL.rhoB (2 * n + 1) ((1 : Equiv.Perm (Fin (2 * n + 1))) j) =
          ((2 * ((n : ℤ) - (j : ℕ)) : ℤ) : ℂ) := fun j => by simp [AutomorphicRepresentationsGL.rhoB]; ring
      simp only [h2] at this
      simp only [← Int.cast_mul, ← Int.cast_sum] at this
      exact Int.cast_injective this
    simp only [c, hS, zpow_finset_sum₃ q0, zpow_mul]
  have hb : ∀ a : Fin (2 * n + 1) → ℤ, StrictAnti a →
      ∏ i, (α i * (SymplecticTransfer.qv v : ℂ) ^ ((n : ℤ) - (i : ℕ)) / (SymplecticTransfer.qv v : ℂ) ^ (2 * ((n : ℤ) - (i : ℕ)))) ^ a i =
        ∏ i, ((SymplecticTransfer.qv v : ℂ) ^ (-w i)) ^ a i := fun a ha => by
    rw [← hlam a ha, hc, wt, ← Finset.prod_div_distrib]
    simp only [div_zpow]
  have hγ := comp_ext (fun i => SimpleTraceFormula.Iw.al0 (v := v) (z := w) i) hb
  funext i
  have hi := congrFun hγ i
  have hr : AutomorphicRepresentationsGL.rhoB (2 * n + 1) i = (((n : ℤ) - (i : ℕ) : ℤ) : ℂ) := by simp [AutomorphicRepresentationsGL.rhoB]
  show (SymplecticTransfer.qv v : ℂ) ^ (-(w i - AutomorphicRepresentationsGL.rhoB (2 * n + 1) i)) = α i
  rw [hr, neg_sub, sub_eq_add_neg, Complex.cpow_add _ _ q0, Complex.cpow_intCast]
  refine (congrArg (_ * ·) hi.symm).trans ?_
  have := zpow_ne_zero ((n : ℤ) - (i : ℕ)) q0
  rw [two_mul ((n : ℤ) - (i : ℕ)), zpow_add₀ q0]
  field_simp
end main
end UnitaryBaseChange.SphericalGeneralLinearTransfer
end
end
