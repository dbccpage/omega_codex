import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSums.FrobeniusUnitRoots
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Main02

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

theorem fixes_subfield_closure {K : Type} [Field K] (σ : HE.GK K) (S : Set (HE.Cl K)) (h : ∀ x ∈ S, σ x = x) :
    ∀ x ∈ Subfield.closure S, σ x = x := by
  intro x hx
  have hle : Subfield.closure S ≤ RingHom.eqLocusField (σ : HE.Cl K →+* HE.Cl K) (RingHom.id _) :=
    Subfield.closure_le.2 fun y hy => h y hy
  exact hle hx

theorem mem_kSet_of_pow_eq_one_of_coprime₂ {K : Type} [Field K] (p : ℕ) [Fact p.Prime] (x : HE.Cl K) (n : ℕ) (hn : 0 < n)
    (hx : x ^ n = 1) (hc : Nat.Coprime n p) : x ∈ HE.kSet (K := K) p := by
  refine ⟨Nat.totient n, Nat.totient_pos.2 hn, ?_⟩
  have hmod : p ^ Nat.totient n % n = 1 % n := Nat.ModEq.pow_totient (Nat.Coprime.symm hc)
  rw [pow_eq_pow_mod _ hx, hmod, ← pow_eq_pow_mod _ hx, pow_one]

theorem dvd_of_fixed_frobenius_pow_imp {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] {u v : ℕ} (hu : 1 ≤ u)
    (h : ∀ c : HE.Cl K, c ^ p ^ u = c → c ^ p ^ v = c) : u ∣ v := by
  classical
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  set g := u.gcd v with hgdef
  have hit : ∀ (n : ℕ) (c : HE.Cl K), (frobenius (HE.Cl K) p)^[n] c = c ^ p ^ n := fun n c => iterate_frobenius p n c
  have hg : ∀ c : HE.Cl K, c ^ p ^ u = c → c ^ p ^ g = c := by
    intro c hc
    have h1 : Function.IsPeriodicPt (frobenius (HE.Cl K) p) u c := by
      show (frobenius (HE.Cl K) p)^[u] c = c; rw [hit]; exact hc
    have h2 : Function.IsPeriodicPt (frobenius (HE.Cl K) p) v c := by
      show (frobenius (HE.Cl K) p)^[v] c = c; rw [hit]; exact h c hc
    have h3 : Function.minimalPeriod (frobenius (HE.Cl K) p) c ∣ g :=
      Nat.dvd_gcd h1.minimalPeriod_dvd h2.minimalPeriod_dvd
    obtain ⟨k, hk⟩ := h3
    have h4 : Function.IsPeriodicPt (frobenius (HE.Cl K) p) g c := by
      rw [hk]; exact (Function.isPeriodicPt_minimalPeriod _ c).mul_const k
    have h5 : (frobenius (HE.Cl K) p)^[g] c = c := h4
    rwa [hit] at h5
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ hu
  have h1u : 1 < p ^ u := lt_of_lt_of_le hp (Nat.le_self_pow (by omega) p)
  have h1g : 1 < p ^ g := lt_of_lt_of_le hp (Nat.le_self_pow (by omega) p)
  open Polynomial in
  have hsep : (X ^ p ^ u - X : (HE.Cl K)[X]).Separable :=
    galois_poly_separable p (p ^ u) (dvd_pow_self p (by omega))
  have hdegP : (X ^ p ^ u - X : (HE.Cl K)[X]).natDegree = p ^ u := by
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp [h1u, h1g]
  have hdegQ : (X ^ p ^ g - X : (HE.Cl K)[X]).natDegree = p ^ g := by
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp [h1u, h1g]
  have hQ0 : (X ^ p ^ g - X : (HE.Cl K)[X]) ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hdegQ; omega
  have hsub : (X ^ p ^ u - X : (HE.Cl K)[X]).roots.toFinset ⊆ (X ^ p ^ g - X : (HE.Cl K)[X]).roots.toFinset := by
    intro c hc
    have hP0 : (X ^ p ^ u - X : (HE.Cl K)[X]) ≠ 0 := hsep.ne_zero
    simp only [Multiset.mem_toFinset, mem_roots hP0, IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero] at hc
    simp only [Multiset.mem_toFinset, mem_roots hQ0, IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero]
    exact hg c hc
  have hc1 := Finset.card_le_card hsub
  rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep), IsAlgClosed.card_roots_eq_natDegree, hdegP] at hc1
  have hc2 := (Multiset.toFinset_card_le _).trans (card_roots' (X ^ p ^ g - X : (HE.Cl K)[X]))
  rw [hdegQ] at hc2
  have hle : u ≤ g := (Nat.pow_le_pow_iff_right hp).1 (hc1.trans hc2)
  have hgu : g ≤ u := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left u v)
  have : g = u := le_antisymm hgu hle
  rw [← this]; exact Nat.gcd_dvd_right u v

theorem geometricProLKernelSet_congr {K : Type} [Field K] (p l : ℕ) (X Z : Cv K) (hF : X.F = Z.F)
    (hGd : ∀ w, Gd X.F X.S w ↔ Gd Z.F Z.S w) : GeometricProLKernelSet p l X = GeometricProLKernelSet p l Z := by
  obtain ⟨F, S⟩ := X
  obtain ⟨F', S'⟩ := Z
  simp only at hF
  subst hF
  simp only at hGd
  ext g
  simp only [GeometricProLKernelSet, hGd]

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

theorem field_le_of_isConstantFieldExtension {X X' : Cv K} {a : ℕ} (h : IsConstantFieldExtension₃ p X a X') : X.F ≤ X'.F := by
  intro x hx
  show x ∈ X'.F.toSubfield
  rw [h.1]; exact Subfield.subset_closure (Or.inl hx)

theorem constant_mem_of_isConstantFieldExtension {X X' : Cv K} {a : ℕ} (h : IsConstantFieldExtension₃ p X a X') (c : HE.Cl K) (hc : c ^ p ^ a = c) : c ∈ X'.F := by
  show c ∈ X'.F.toSubfield
  rw [h.1]; exact Subfield.subset_closure (Or.inr hc)

theorem mem_group_of_isConstantFieldExtension {X X' : Cv K} {a : ℕ} (h : IsConstantFieldExtension₃ p X a X') (g : HE.GK K) (hg : g ∈ X.G)
    (hc : ∀ c : HE.Cl K, c ^ p ^ a = c → g c = c) : g ∈ X'.G := by
  rw [IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
  intro x hx
  have hx' : x ∈ X'.F.toSubfield := hx
  rw [h.1] at hx'
  refine fixes_subfield_closure g _ ?_ x hx'
  rintro z (hz | hz)
  · exact hg z hz
  · exact hc z hz

theorem group_le_of_isConstantFieldExtension {X X' : Cv K} {a : ℕ} (h : IsConstantFieldExtension₃ p X a X') : X'.G ≤ X.G := by
  intro g hg
  rw [IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
  exact fun x hx => hg x (field_le_of_isConstantFieldExtension p h hx)

theorem geometricProLKernelSet_eq_of_isConstantFieldExtension (l : ℕ) [Fact l.Prime] (hpl : p ≠ l) (ka : Type) [Field ka] [Finite ka] [Algebra ka K]
    (hFF : IsFunField ka K) (Y Y' : Cv K) (a₁ a : ℕ) (hY : Y.IsAdmissibleCurve p a₁) (hE : IsConstantFieldExtension₃ p Y a Y') : GeometricProLKernelSet p l Y' = GeometricProLKernelSet p l Y := by
  obtain ⟨a₀, ha₀, hc, hall⟩ := cx_holds₄ p l hpl ka K hFF Y hY.1
  have hdvd : a₀ ∣ a := by
    refine dvd_of_fixed_frobenius_pow_imp (K := K) p ha₀ fun c hc0 => ?_
    have hk : c ∈ HE.kSet (K := K) p := ⟨a₀, ha₀, hc0⟩
    exact (hE.2.1.2.2.2.1 c hk).1 (field_le_of_isConstantFieldExtension p hE ((hc c hk).2 hc0))
  obtain ⟨Y'', hF, hGd, hNn, -⟩ := hall a hE.2.1.2.2.1 hdvd
  rw [← hNn]
  refine geometricProLKernelSet_congr p l Y' Y'' (IntermediateField.toSubfield_injective (hE.1.trans hF.symm)) fun w => ?_
  rw [hGd w, hE.2.2 w]

end AffineCurveCorrespondences
end G
end PadicSections

end
