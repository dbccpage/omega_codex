import Gln.AutomorphicForms.GeneralLinear.TemperedProducts.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.ShiftBounds.NegatedShifts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped ComplexConjugate Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.TemperedProductsLemma
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LargePlaceSets GeneralLinearForms.DirichletMeans GeneralLinearForms.LogDerivativeDefs GeneralLinearForms.PairGroupings GeneralLinearForms.Proofs₂.PairGroupingShift GeneralLinearForms.Proofs₂.NegatedShiftBounds

theorem mul_self_le_one_of_mul_le_of_mul_le (A R P : ℝ) (hA : 0 < A) (hR : 0 < R) (hP : 0 ≤ P) (h1 : R * P ≤ A) (h2 : A * P ≤ R) : P * P ≤ 1 := by
  have h : (R * P) * (A * P) ≤ A * R := mul_le_mul h1 h2 (by positivity) (by positivity)
  refine le_of_mul_le_mul_left ?_ (mul_pos hA hR)
  calc A * R * (P * P) = (R * P) * (A * P) := by ring
    _ ≤ A * R := h
    _ = A * R * 1 := by ring

section
variable {k : Type} [Field k] [NumberField k]

theorem up0 (hq : NumberFieldPlaces.St_q1) (ht : PairGroupings.MultisetTensorRulesAllFields) (hp : PairGroupings.St_pole) (hs : PairGroupings.St_sh) (Θ : CuspFormTheory) (ok : Θ.Ok) (S : Finset (Pl k)) (a b : Sys k) m
    (pr : ProdOff Θ S) (ha : Θ.Cusp S a) (hb : Θ.Cusp S b) (hm : Tm Θ S a b m) (h1 : ∀ v ∉ S, ∀ z ∈ b v, ‖z‖ = 1) : ∀ x ∈ m, x.1 ≤ 0 := by
  obtain ⟨hq2, hinf, -⟩ := hq k
  obtain ⟨v, hv⟩ : ∃ v, v ∉ S := Infinite.exists_notMem_finset S
  have api := ok.api k
  obtain ⟨-, ⟨Y, ρ⟩, hx, hY0, htop⟩ := hs Θ k api S a b m ha hb hm
  have hρ := hm.1 _ hx
  have hcρ := api.cj S ρ hρ
  obtain ⟨m2, hm2c, hm2⟩ := pr b (cj ρ) hb hcρ
  have sh2 := (hs Θ k api S b (cj ρ) m2 hb hcρ ⟨hm2c, hm2⟩).1
  have T := ht k
  have two : Two Θ S (m.map fun x => (x.1, x.2, cj ρ)) (m2.map fun x => (x.1, a, x.2)) := by
    refine ⟨fun x hx => ?_, fun w hw => ?_⟩
    · rcases Multiset.mem_add.1 hx with h | h
      · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 h; exact ⟨hm.1 y hy, hcρ⟩
      · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 h; exact ⟨ha, hm2c y hy⟩
    · rw [T.left S a b (cj ρ) m hm.2 w hw, T.right S a b (cj ρ) m2 hm2 w hw, T.assoc]
  obtain ⟨x, hx2, hxY, hxe⟩ := hp Θ ok k S _ _ Y two
    (fun x hx => by obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx; exact htop y hy)
    ⟨(Y, ρ, cj ρ), Multiset.mem_map.2 ⟨(Y, ρ), hx, rfl⟩, rfl, fun _ _ => rfl⟩
    (fun x hx => by obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx; have := sh2 y hy; simp only at hY0 ⊢; linarith)
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx2
  simp only at hxY hxe hY0 htop
  have ne : ∀ c : Sys k, Θ.Cusp S c → c v ≠ 0 := fun c hc h0 => by
    obtain ⟨n, hn, h⟩ := api.card S c hc
    have := h v hv; rw [h0] at this; simp at this; omega
  obtain ⟨zA, hzA, mA⟩ := Multiset.exists_max_image (fun z : ℂ => ‖z‖) (ne a ha)
  obtain ⟨zR, hzR, mR⟩ := Multiset.exists_max_image (fun z : ℂ => ‖z‖) (ne ρ hρ)
  obtain ⟨z1, hz1, z2, hz2, e1⟩ := mem_multisetTensor_iff.1 (mem_terms hm.2 hv hx hzR)
  have hcA : conj zA ∈ y.2 v := by rw [hxe v hv]; exact Multiset.mem_map_of_mem _ hzA
  obtain ⟨w1, hw1, w2', hw2', e2⟩ := mem_multisetTensor_iff.1 (mem_terms hm2 hv hy hcA)
  obtain ⟨w2, hw2, rfl⟩ := Multiset.mem_map.1 hw2'
  have hQ : 0 < q v := by linarith [hq2 v]
  have n1 := congrArg norm e1
  have n2 := congrArg norm e2
  rw [norm_mul, norm_mul, norm_ofReal_rpow_eq _ _ hQ] at n1 n2
  rw [RCLike.norm_conj, RCLike.norm_conj, hxY] at n2
  simp only at n1
  rw [h1 v hv z2 hz2, mul_one] at n1
  rw [h1 v hv w1 hw1, one_mul] at n2
  have key := mul_self_le_one_of_mul_le_of_mul_le ‖zA‖ ‖zR‖ (q v ^ Y) (norm_pos_iff.2 ((api.nrm S a ha v hv).2 zA hzA)) (norm_pos_iff.2 ((api.nrm S ρ hρ v hv).2 zR hzR))
    (Real.rpow_nonneg hQ.le _) (by rw [← n1]; exact mA z1 hz1) (by rw [← n2]; exact mR w2 hw2)
  rw [← Real.rpow_add hQ] at key
  have k2 : q v ^ (Y + Y) ≤ q v ^ (0 : ℝ) := by rwa [Real.rpow_zero]
  have k3 := (Real.rpow_le_rpow_left_iff (by linarith [hq2 v])).1 k2
  intro x hx
  have := htop x hx
  linarith

end

theorem main : NumberFieldPlaces.St_q1 → PairGroupings.MultisetTensorRulesAllFields → PairGroupings.St_pole → PairGroupings.St_sh → TemperedProducts.St_h0 := by
  intro hq ht hp hs Θ ok k _ _ S a b m pr ha hb hm h1 x hx
  have u1 := up0 hq ht hp hs Θ ok S a b m pr ha hb hm h1 x hx
  have u2 := up0 hq ht hp hs Θ ok S a b _ pr ha hb (neg Θ (ok.api k) (hq k).1 S a b m ha hb hm) h1 (-x.1, x.2) (Multiset.mem_map.2 ⟨x, hx, rfl⟩)
  simp only at u2
  linarith

end GeneralLinearForms.Proofs₂.TemperedProductsLemma
