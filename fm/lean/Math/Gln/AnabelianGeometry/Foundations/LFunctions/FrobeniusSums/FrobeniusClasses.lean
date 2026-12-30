import Gln.AnabelianGeometry.Foundations.LFunctions.Duality.CosetSums
import Gln.AnabelianGeometry.Foundations.Valuations.RamificationBound.FieldOfCover
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.FrobeniusClasses₂
open HE HR CosetSums LocalFrobenius ComapCoprimePartFixed
variable {l p : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {H N : Subgroup (GK K)} [hN : N.Normal] {n : ℕ} {s : ClosureValuationSubring K}
  {z : GK K → PadicAlgClosure₃ l} {a : GK K}
variable (p N n) in
def ss (s : ClosureValuationSubring K) (z : GK K → PadicAlgClosure₃ l) : PadicAlgClosure₃ l := ∑ᶠ q : GK K ⧸ N, if ∃ g : GK K, g = q ∧ Fr p g⁻¹ s n then z q.out else 0
omit hN in
theorem apply_quotient_out_eq_of_right_invariant (h : ∀ g, ∀ b ∈ N, z (g * b) = z g) (g : GK K) : z (g : GK K ⧸ N).out = z g := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul N g
  rw [hu, h _ _ u.2]
theorem frobeniusSum_act_eq_conj (h : ∀ g, ∀ b ∈ N, z (g * b) = z g) : ss p N n (act a s) z = ss p N n s fun g => z (a * g * a⁻¹) := by
  symm
  refine finsum_eq_of_bijective (M := PadicAlgClosure₃ l) _ (MulAut.conj (a : GK K ⧸ N)).bijective fun q => if_congr ⟨?_, ?_⟩ ?_ rfl
  · rintro ⟨g, rfl, e⟩
    exact ⟨a * g * a⁻¹, rfl, by simpa [mul_assoc] using fr_conj p a e⟩
  · rintro ⟨g, e, f⟩
    refine ⟨a⁻¹ * g * a, by simp [e, mul_assoc], ?_⟩
    have := fr_conj p a⁻¹ f
    rw [act_inv] at this
    simpa [mul_assoc] using this
  · refine (apply_quotient_out_eq_of_right_invariant h (a * q.out * a⁻¹)).symm.trans ?_; simp
theorem frobeniusDegree_act_of_normal : dg p N (act a s) = dg p N s := by
  unfold dg; congr 1; ext n
  refine ⟨fun ⟨g, ha, h⟩ => ⟨_, hN.conj_mem _ ha a⁻¹, ?_⟩, fun ⟨g, ha, h⟩ => ⟨_, hN.conj_mem _ ha a, fr_conj p a h⟩⟩
  have := fr_conj p a⁻¹ h
  rwa [act_inv] at this
theorem ramificationIdx_act_of_normal : ee N (act a s) = ee N s := by
  have e : N.comap (MulAut.conj a).toMonoidHom = N := by
    ext g; exact ⟨fun h => by simpa [mul_assoc] using hN.conj_mem _ h a⁻¹, fun h => hN.conj_mem _ h a⟩
  unfold ee
  conv_rhs => rw [← e, Subgroup.relIndex_comap, InertiaGroupAt, MonoidHom.map_closure]
  unfold InertiaGroupAt; congr 2; ext g
  refine ⟨fun h => ⟨a⁻¹ * g * a⁻¹⁻¹, ?_, by simp [mul_assoc]⟩, ?_⟩
  · have := inert_conj a⁻¹ h
    rwa [act_inv] at this
  · rintro ⟨g, h, rfl⟩
    exact inert_conj a h
theorem sh (ψ : ClosureValuationSubring K → PadicAlgClosure₃ l) (h : ∀ g ∈ N, ∀ s, ψ (act g s) = ψ s) (a : GK K) : ∑ᶠ o : PlaceOrbitQuotient N, ψ (act a o.out) = ∑ᶠ o : PlaceOrbitQuotient N, ψ o.out := by
  have e : ∀ (a : GK K) (o : PlaceOrbitQuotient N), mk N (act a⁻¹ (mk N (act a o.out)).out) = o := fun a o => by
    obtain ⟨g, hg, e⟩ := (mk_eq (mk N (act a o.out))).1 rfl
    exact (mk_eq' o).2 ⟨_, hN.conj_mem _ hg a⁻¹, by rw [← e, inv_inv, act_mul, act_mul]⟩
  refine finsum_eq_of_bijective (fun o => mk N (act a o.out)) (Function.bijective_iff_has_inverse.2
    ⟨fun o => mk N (act a⁻¹ o.out), e a, fun o => by simpa using e a⁻¹ o⟩) fun o => ?_
  obtain ⟨g, hg, e⟩ := (mk_eq (mk N (act a o.out))).1 rfl
  rw [← e, h g hg]
omit hN in
theorem fa (H : Subgroup (GK K)) (ψ : PlaceOrbitQuotient N → PadicAlgClosure₃ l) (h : (Function.support ψ).Finite) :
    ∑ᶠ o, ψ o = ∑ᶠ o : PlaceOrbitQuotient H, ∑ᶠ (o' : PlaceOrbitQuotient N) (_ : ∃ g ∈ H, act g o.out = o'.out), ψ o' := by
  have e : ∀ o : PlaceOrbitQuotient H, ∑ᶠ (o' : PlaceOrbitQuotient N) (_ : ∃ g ∈ H, act g o.out = o'.out), ψ o' =
      ∑ o' ∈ h.toFinset, if mk H o'.out = o then ψ o' else 0 := fun o => by
    simp only [← mk_eq', finsum_eq_if]
    refine finsum_eq_sum_of_support_subset _ fun x hx => ?_
    rw [Set.Finite.coe_toFinset]
    intro h0; apply hx; simp [h0]
  simp only [e]
  rw [finsum_sum_comm, finsum_eq_sum _ h]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [finsum_eq_single _ (mk H x.out) fun y hy => if_neg (Ne.symm hy), if_pos rfl]
  · intro x _
    refine (Set.finite_singleton (mk H x.out)).subset fun y hy => ?_
    by_contra h0; exact hy (if_neg (Ne.symm h0))
variable (h1 : E1) (hB : IsFunctionFieldCharPrimeToEll l p ka K) (ho : IsOpenGaloisSubgroup₂ N) (hl : N ≤ H) (hn : 1 ≤ n) (z0 : ∀ g ∉ H, z g = 0) (z1 : ∀ g, ∀ b ∈ N, z (g * b) = z g)
include h1 hB ho hl hn z0 z1
omit hN in
theorem loc (hs : s ≠ ⊤) : ss p N n s z = if dg p H s ∣ n then cs (H ⊓ InertiaGroupAt s) N fun x => z ((fr p H s)⁻¹ ^ (n / dg p H s) * x) else 0 := by
  have hH : IsOpenGaloisSubgroup₂ H := Subgroup.isOpen_mono hl ho
  obtain ⟨f1, f2, -, e1, e2, -⟩ := (h1 l p ka K hB H hH).2 s hs
  split_ifs with h
  · have a1 := H.pow_mem f1 (n / dg p H s)
    have a2 := FunctionFieldLFunctionRoots₂.isFrobenius_pow f2 _ (Nat.div_pos (Nat.le_of_dvd hn h) f2.1)
    rw [Nat.mul_div_cancel' h] at a2
    have e3 := fun g hg hf => (e2 g hg n hf).2
    rw [inv_pow]
    generalize fr p H s ^ (n / dg p H s) = a at a1 a2 e3
    have := fi ho
    have := Fintype.ofFinite (GK K ⧸ N)
    have := Fintype.ofFinite (↥(H ⊓ InertiaGroupAt s) ⧸ N.subgroupOf (H ⊓ InertiaGroupAt s))
    rw [ss, cs, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    refine (Fintype.sum_of_injective (fun c => ((a⁻¹ * c.out.1 : GK K) : GK K ⧸ N)) (fun c c' e => ?_) _ _ (fun q hq => ?_) fun c => ?_).symm
    · rw [← c.out_eq', ← c'.out_eq']
      exact QuotientGroup.eq.2 (show c.out.1⁻¹ * c'.out.1 ∈ N by simpa [mul_assoc] using QuotientGroup.eq.1 e)
    · refine ite_eq_right_iff.2 ?_
      rintro ⟨g, rfl, e⟩
      rw [apply_quotient_out_eq_of_right_invariant z1]
      refine z0 g fun hg => hq ?_
      have m : a * g ∈ H ⊓ InertiaGroupAt s := ⟨H.mul_mem a1 hg, by simpa using inv_mem ((e1 _).2 (e3 _ (inv_mem hg) e))⟩
      obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (N.subgroupOf (H ⊓ InertiaGroupAt s)) ⟨_, m⟩
      refine ⟨(⟨_, m⟩ : ↥(H ⊓ InertiaGroupAt s)), (QuotientGroup.eq.2 ?_).symm⟩
      rw [hu]
      convert (show u.1.1 ∈ N from u.2) using 1
      simp only [Subgroup.coe_mul]; group
    · rw [apply_quotient_out_eq_of_right_invariant z1]
      refine (if_pos ⟨_, rfl, ?_⟩).symm
      have := inert_conj a⁻¹ ((e1 _).1 (inv_mem c.out.2.2))
      rw [show act a⁻¹ s = s by simpa using act_fr a2 (-1)] at this
      convert fr_mul_inert p a2 this using 1; group
  · refine finsum_eq_zero_of_forall_eq_zero fun q => ite_eq_right_iff.2 ?_
    rintro ⟨g, rfl, e⟩
    rw [apply_quotient_out_eq_of_right_invariant z1]
    exact z0 g fun hg => h (e2 _ (inv_mem hg) n e).1
omit z0 z1 hN in
theorem fn : {o : PlaceOrbitQuotient N | o.out ≠ ⊤ ∧ dg p H o.out ∣ n}.Finite :=
  have hH : IsOpenGaloisSubgroup₂ H := Subgroup.isOpen_mono hl ho
  fin_lift (fun H h => (h1 l p ka K hB H h).2) hH ho hl (fun s => s ≠ ⊤ ∧ dg p H s ∣ n)
    (fun g hg s h => ⟨act_ne g h.1, by rw [frobeniusDegree_act_eq hg]; exact h.2⟩) (fun _ h => h.1) (fin (h1 l p ka K hB H hH).1 hn)
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.FrobeniusClasses₂
