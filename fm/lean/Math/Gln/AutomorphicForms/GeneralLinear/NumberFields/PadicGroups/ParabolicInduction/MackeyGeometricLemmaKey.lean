import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.ParabolicInduction.LiftTraceFormulaKey

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open scoped Classical TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.GodementJacquet (Mx TsF muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants IsDeligneLanglands)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} {a : Weil t →ₜ* (kv v)ˣ} {ε : Constants} {par : Map v t}

namespace MackeyLc
open LinearMap (trace)
variable {ι : Type} {n : ℕ} {e : Level v}
omit [AdeleTopologyProperties K]
abbrev tw (ρ : ι → Σ d, Irr v d) (s : ι → ℂ) (i : ι) : Σ d, Irr v d := ⟨(ρ i).1, (ρ i).2.twist (absHom (s i)) (continuous_absHom _)⟩
theorem entire [Fintype ι] (T : St_theta par) (P : IsBijection par) {ρ : ι → Σ d, Irr v d} (hρ : ∀ i, (ρ i).2.Supercuspidal) {X : FixedVectorOperatorFamily n e} (hX : Hecke X) (A : Finset ι) (h : ∑ i ∈ A, (ρ i).1 = n) :
    ∃ F : (ι → ℂ) → ℂ, Differentiable ℂ F ∧ (∀ s (Q : Adm v n), Q.Product (A.val.map (tw ρ s)) → trace ℂ _ (X Q) = F s) ∧ ∀ Q : Adm v n, Q.Product (A.val.map ρ) → trace ℂ _ (X Q) = F 0 := by
  obtain ⟨ν, k, a⟩ := hX.trace
  obtain ⟨Θ, b, c⟩ := T.entire n e ν k
  refine ⟨fun s => Θ (∑ i ∈ A, nu (s i) * par (ρ i).2), ?_, fun s Q d => ?_, fun Q d => ?_⟩
  · simp only [← Finset.sum_coe_sort A] at h ⊢
    exact (c A (fun i => ρ i) (fun i => hρ i) h).comp (f := fun (s : ι → ℂ) (i : A) => s i) (by fun_prop)
  · rw [← a, b Q _ d, Multiset.map_map]
    exact congrArg Θ (Finset.sum_congr rfl fun i _ => P.twist _ _ _ ((ρ i).2.twist_twist _ _))
  · rw [← a, b Q _ d, Multiset.map_map]
    exact congrArg Θ (Finset.sum_congr rfl fun i _ => funext fun g => by simp [nu])
theorem separate (D : St_detect v) [Finite ι] (σ : Irr v n) (e : Level v) (Q : ι → Adm v n) : ∃ X : FixedVectorOperatorFamily n e, Hecke X ∧ X σ.toAdm = 1 ∧ ∀ i, ¬ (Q i).Subquotient σ.toAdm → X (Q i) = 0 :=
  have ⟨_, a, b, c⟩ := D.separate n σ e {i // ¬ (Q i).Subquotient σ.toAdm} (fun i => Q i) fun i => i.2
  ⟨_, hecke_of a, LinearMap.ext fun x => Subtype.ext (b x x.2), fun i hi => LinearMap.ext fun x => Subtype.ext (c ⟨i, hi⟩ x x.2)⟩
end MackeyLc
open MackeyLc

theorem c_mackey (H : Ctx L R a ε par) (J : St_induce v) (T : St_theta par) (D : St_detect v) : St_mackey v := by
  intro n m m' h Q S π σ σ' hQ sub ⟨ℓ, h0, jq⟩
  have P := H.built.bijection
  obtain ⟨r, ρ, rfl⟩ : ∃ (r : ℕ) (ρ : Fin r → _), S = Finset.univ.val.map ρ := by
    obtain ⟨l, rfl⟩ := Quot.exists_rep S
    exact ⟨_, l.get, by rw [Fin.univ_val_map, List.ofFn_get]; rfl⟩
  obtain ⟨-, hρ, hn⟩ := (J.product _ n).1 ⟨Q, hQ⟩
  replace hρ i : (ρ i).2.Supercuspidal := hρ _ (Multiset.mem_map_of_mem _ (Finset.mem_univ i))
  replace hn : ∑ i, (ρ i).1 = n := by rwa [Multiset.map_map] at hn
  have hs s i : (tw ρ s i).2.Supercuspidal := (((ρ i).2.twist_twist _ _).supercuspidal (continuous_absHom _)).1 (hρ i)
  have hc (A : {A : Finset (Fin r) // ∑ i ∈ A, (ρ i).1 = m}) : ∑ i ∈ A.1ᶜ, (ρ i).1 = m' := by have := Finset.sum_add_sum_compl A.1 fun i => (ρ i).1; have := A.2; omega
  choose Q₁ q₁ using fun A : {A : Finset (Fin r) // ∑ i ∈ A, (ρ i).1 = m} => exists_prod J hρ A.1 σ.pos A.2
  choose Q₂ q₂ using fun A => exists_prod J hρ _ σ'.pos (hc A)
  by_contra no
  replace no A : ¬ (Q₁ A).Subquotient σ.toAdm ∨ ¬ (Q₂ A).Subquotient σ'.toAdm := not_and_or.1 fun c => no ⟨_, _, _, _, by
    rw [← Multiset.map_add, ← Finset.disjUnion_val _ _ disjoint_compl_right, Finset.disjUnion_eq_union, Finset.union_compl], q₁ A, q₂ A, c⟩
  obtain ⟨e₁, y₁, z₁, f₁⟩ := σ.exists_fixed
  obtain ⟨e₂, y₂, z₂, f₂⟩ := σ'.exists_fixed
  obtain ⟨e, l₁, l₂⟩ := e₁.exists_le e₂
  obtain ⟨X₁, x₁, a₁, b₁⟩ := separate D σ e Q₁
  obtain ⟨X₂, x₂, a₂, b₂⟩ := separate D σ' e Q₂
  obtain ⟨B, N, hB, lB⟩ := exists_lift L h x₁ x₂
  obtain ⟨d, hd⟩ : ∃ d, ∀ s (Q : Adm v n), Q.Product (Finset.univ.val.map (tw ρ s)) → Module.finrank ℂ (Q.fixed e) = d := by
    obtain ⟨F, hF, a, -⟩ := entire T P hρ (Hecke.one (e := e)) _ hn
    simp only [Pi.one_apply, LinearMap.trace_one] at a
    choose Js js using fun s => exists_prod J (hs s) Finset.univ π.pos hn
    exact ⟨_, fun s Q b => (Nat.cast_injective ((a s Q b).trans (a s _ (js s)).symm)).trans (constant hF.continuous _ (fun s => (a s _ (js s)).symm) s 0)⟩
  have lX := lB.mul ((lift_top (L := L)).pow d)
  rw [one_pow, mul_one, mul_assoc, ← pow_add] at lX
  have hX := hB.mul ((hecke_top (L := L) m).pow d)
  obtain ⟨k, hk⟩ := nilpotent ((B * Top n e L m ^ d) Q) fun j => by
    obtain ⟨F, hF, f, g⟩ := entire T P hρ (hX.pow (j + 1)) _ hn
    choose F₁ hF₁ f₁ g₁ using fun A : {A : Finset (Fin r) // ∑ i ∈ A, (ρ i).1 = m} => entire T P hρ ((x₁.mul ((hecke_top (L := L) m).pow (N + d))).pow (j + 1)) A.1 A.2
    choose F₂ hF₂ f₂ g₂ using fun A => entire T P hρ (x₂.pow (j + 1)) _ (hc A)
    have := unique (F := fun s => F s - ∑ A, F₁ A s * F₂ A s) (by fun_prop) (fun i => Real.log ‖(L.ϖ ^ (ρ i).1).val‖)
      (fun i => Real.log_ne_zero_of_pos_of_ne_one (by simp) (by simpa using (pow_lt_one₀ (norm_nonneg _) (norm_unif_lt L.unif) (ρ i).2.pos.ne').ne))
      (fun i => (ρ i).2.central L.ϖ) (fun i => (ρ i).2.central_ne_zero _) fun s u inj => by
        have c i : exp (s i * Real.log ‖(L.ϖ ^ (ρ i).1).val‖) * (ρ i).2.central L.ϖ = (tw ρ s i).2.central L.ϖ := (((ρ i).2.twist_twist (absHom (s i)) (continuous_absHom _)).central L.ϖ).symm
        simp only [c] at u inj
        have ht i := cusp_tempered (hs s i) (u i)
        obtain ⟨π₀, p₀, -, p₁⟩ := exists_unit J T (hs s) ht Finset.univ π.pos hn
        choose τ t₀ t₁ using fun A : {A : Finset (Fin r) // ∑ i ∈ A, (ρ i).1 = m} => exists_unit J T (hs s) ht A.1 σ.pos A.2
        choose τ' t₂ t₃ using fun A => exists_unit J T (hs s) ht _ σ'.pos (hc A)
        have l := lX.pow (j + 1)
        rw [pow_succ (B * _), ← mul_assoc] at l f
        rw [← f s _ p₀, formula J T P (hs s) ht h hn inj π₀ p₁ τ τ' t₁ t₃ (hd s _ p₀) l, sub_eq_zero]
        exact Finset.sum_congr rfl fun A _ => by rw [f₁ A s _ (t₀ A), f₂ A s _ (t₂ A)]
    rw [Finset.sum_eq_zero fun A _ => ?_, sub_zero, ← g Q hQ] at this
    · exact this
    rw [← g₁ A _ (q₁ A), ← g₂ A _ (q₂ A)]
    obtain c | c := no A
    exacts [by simp [b₁ A c], by simp [b₂ A c]]
  obtain ⟨ν, hν⟩ := hX.pow k
  obtain ⟨ℓ', res, onto⟩ := exists_res e L jq h0
  obtain ⟨x, hx⟩ := onto (⟨y₁, σ.fixed_mono l₁ f₁⟩ ⊗ₜ ⟨y₂, σ'.fixed_mono l₂ f₂⟩)
  have := lX.pow k _ _ _ _ _ res x
  rw [Submodule.coe_eq_zero.1 ((hν _ x).trans (D.kill n Q _ e ν sub (fun y hy => by rw [← hν Q ⟨y, hy⟩, Pi.pow_apply, hk]; rfl) x x.2)), hx, map_zero, TensorProduct.map_tmul] at this
  refine tmul_ne_zero ?_ ?_ this.symm <;> simp [a₁, a₂, top_self, smul_pow, z₁, z₂, σ.central_ne_zero]

end GeneralLinearForms.LocalBijection
