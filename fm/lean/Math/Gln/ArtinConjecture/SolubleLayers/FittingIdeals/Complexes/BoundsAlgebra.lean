import Mathlib
namespace ArtinSoluble.R.Bounds
open Polynomial

section Upper
variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem exists_central_eigen [Finite G] (P N : Subgroup G) [hPn : P.Normal] [hNn : N.Normal] (hP : IsPGroup p P)
    (hNP : N ≤ P) (hN : N ≠ ⊥) (h2 : ∀ g : G, g * g ∈ P) :
    ∃ x ∈ N, x ≠ 1 ∧ (∀ g ∈ P, g * x * g⁻¹ = x) ∧ ∀ g, g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x⁻¹ := by
  classical
  have := Fintype.ofFinite G
  suffices h : ∀ s : Finset G, ∃ x ∈ N, x ≠ 1 ∧ (∀ g ∈ P, g * x * g⁻¹ = x) ∧
      ∀ g ∈ s, g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x⁻¹ by simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    let _ : MulAction P N := MulAction.compHom N ((MulAut.conjNormal : G →* MulAut N).comp P.subtype)
    have hd : p ∣ Nat.card N := (hP.to_le hNP).card_eq_or_dvd.resolve_left (by rwa [Subgroup.card_eq_one])
    obtain ⟨x, hx, h1⟩ := hP.exists_fixed_point_of_prime_dvd_card_of_fixed_point N hd (a := 1)
      (fun g => map_one (MulAut.conjNormal (g : G) : MulAut N))
    exact ⟨x, x.2, fun h => h1 (Subtype.ext h.symm), fun g hg => congrArg Subtype.val (hx ⟨g, hg⟩), by simp⟩
  | insert c s _ ih =>
    obtain ⟨x, hxN, hx1, hxP, hxs⟩ := ih
    have hcN := hNn.conj_mem x hxN c
    have hcomm : (c * x * c⁻¹) * x = x * (c * x * c⁻¹) := mul_inv_eq_iff_eq_mul.1 (hxP _ (hNP hcN))
    have key (g : G) : g * (x * (c * x * c⁻¹)) * g⁻¹ = (g * x * g⁻¹) * (c * (g * x * g⁻¹) * c⁻¹) := by
      have hm : g⁻¹ * c⁻¹ * g * c ∈ P := by
        convert P.mul_mem (P.mul_mem (h2 g⁻¹) (h2 (g * c⁻¹))) (P.mul_mem (hPn.conj_mem _ (P.one_mem) c) (h2 c)) using 1
        simp [mul_assoc]
      calc _ = (g * x * g⁻¹) * (c * (g * ((g⁻¹ * c⁻¹ * g * c) * x * (g⁻¹ * c⁻¹ * g * c)⁻¹) * g⁻¹) * c⁻¹) := by group
        _ = _ := by rw [hxP _ hm]
    by_cases hy : x * (c * x * c⁻¹) = 1
    · exact ⟨x, hxN, hx1, hxP, Finset.forall_mem_insert _ _ _ |>.2 ⟨.inr (eq_inv_of_mul_eq_one_right hy), hxs⟩⟩
    refine ⟨_, N.mul_mem hxN hcN, hy, fun g hg => by rw [key, hxP g hg], Finset.forall_mem_insert _ _ _ |>.2 ⟨.inl ?_, fun g hg => ?_⟩⟩
    · rw [key, ← hcomm]; congr 1
      simpa [mul_assoc] using hxP _ (h2 c)
    · rw [key]
      rcases hxs g hg with h | h <;> rw [h]
      · exact .inl rfl
      · right; rw [← hcomm]; group

theorem exists_central_eigen_mod (L P N : Subgroup G) [L.Normal] [Finite (G ⧸ L)] [hPn : P.Normal] [hNn : N.Normal]
    (hP : ∀ g ∈ P, ∃ n, g ^ p ^ n ∈ L) (hNP : N ≤ P) (hN : ¬ N ≤ L) (h2 : ∀ g : G, g * g ∈ P) :
    ∃ x ∈ N, x ∉ L ∧ (∀ g ∈ P, ((g * x * g⁻¹ : G) : G ⧸ L) = x) ∧
      ∀ g, ((g * x * g⁻¹ : G) : G ⧸ L) = x ∨ ((g * x * g⁻¹ : G) : G ⧸ L) = (x⁻¹ : G) := by
  have hs := QuotientGroup.mk'_surjective L
  have := hPn.map _ hs
  have := hNn.map _ hs
  obtain ⟨_, ⟨x, hx, rfl⟩, h1, h3, h4⟩ := exists_central_eigen (p := p) (P.map (QuotientGroup.mk' L)) (N.map (QuotientGroup.mk' L))
    (by
      rintro ⟨_, g, hg, rfl⟩
      obtain ⟨n, hn⟩ := hP g hg
      exact ⟨n, Subtype.ext ((QuotientGroup.eq_one_iff _).2 hn)⟩)
    (Subgroup.map_mono hNP) (by rwa [Ne, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'])
    (hs.forall.2 fun g => ⟨_, h2 g, rfl⟩)
  exact ⟨x, hx, fun h => h1 ((QuotientGroup.eq_one_iff _).2 h), fun g hg => h3 _ ⟨g, hg, rfl⟩, fun g => h4 g⟩
end Upper

section Lower
variable {p : ℕ} [hp : Fact p.Prime] {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]

theorem geom_eq [CharP k p] (r : Module.End k V) : ∑ i ∈ Finset.range p, r ^ i = (r - 1) ^ (p - 1) := by
  have h : ∑ i ∈ Finset.range p, (X : k[X]) ^ i = (X - 1) ^ (p - 1) := by
    apply (monic_X_sub_C (1 : k)).isRegular.right
    simp only [map_one]
    rw [geom_sum_mul, ← pow_succ, Nat.sub_add_cancel hp.out.pos, sub_pow_char, one_pow]
  simpa using congrArg (aeval r) h

theorem exists_cocycle (r : Module.End k V) (v : V) (hv : ∑ i ∈ Finset.range p, (r ^ i) v = 0) :
    ∃ h : ZMod p → V, h 1 = v ∧ ∀ i j, h (i + j) = h i + (r ^ i.val) (h j) := by
  let f : ℕ → V := fun n => ∑ i ∈ Finset.range n, (r ^ i) v
  have hf (m n : ℕ) : f (m + n) = f m + (r ^ m) (f n) := by
    simp [f, Finset.sum_range_add, pow_add]
  have hper : Function.Periodic f p := fun m => by rw [hf, show f p = 0 from hv]; simp
  refine ⟨fun i => f i.val, by simp [f, ZMod.val_one], fun i j => ?_⟩
  simp only [ZMod.val_add, hper.map_mod_nat, hf]

theorem basis_of_norm [CharP k p] (r : Module.End k V) (hr : r ^ p = 1) (v v₀ : V) (hv : ((r - 1) ^ (p - 1)) v = v₀)
    (hspan : ∀ x, r x = x → ∃ a : k, a • v₀ = x) (hfree : ∀ a : k, a • v₀ = 0 → a = 0) :
    ∃ b : Module.Basis (ZMod p) k V, ∀ j, b j = (r ^ j.val) v := by
  have ht : (r - 1) ^ p = 0 := by
    simpa [hr] using congrArg (aeval r) (sub_pow_char (X : k[X]) 1 (p := p))
  have hfix (i : ℕ) (x : V) (h : ((r - 1) ^ (i + 1)) x = 0) : r (((r - 1) ^ i) x) = ((r - 1) ^ i) x := by
    rw [pow_succ'] at h; exact sub_eq_zero.1 h
  have h0 : r v₀ = v₀ := hv ▸ hfix _ _ (by rw [Nat.sub_add_cancel hp.out.pos, ht]; rfl)
  have hdvd (f : k[X]) (hf : aeval r f v = 0) : ∀ i ≤ p, (X - C 1) ^ i ∣ f := by
    intro i; induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      obtain ⟨g, rfl⟩ := ih (by omega)
      rw [pow_succ]
      refine mul_dvd_mul_left _ (dvd_iff_isRoot.2 (hfree _ ?_))
      have h1 : aeval r (g * (X - C 1) ^ (p - 1)) v = 0 := by
        rw [show g * (X - C 1) ^ (p - 1) = (X - C 1) ^ (p - 1 - i) * ((X - C 1) ^ i * g) by
          rw [← mul_assoc, ← pow_add, mul_comm]; congr 2; omega, map_mul, Module.End.mul_apply, hf, map_zero]
      have h2 : aeval r g v₀ = 0 := by simpa [hv] using h1
      rw [← h2, Module.End.aeval_apply_of_mem_apply_eq_smul (μ := 1) (by simpa using h0)]
  have hli : LinearIndependent k fun j : ZMod p => (r ^ j.val) v := by
    have : Nontrivial k := CharP.nontrivial_of_char_ne_one hp.out.ne_one
    rw [Fintype.linearIndependent_iff]
    intro a ha j
    have hz : ∑ j : ZMod p, monomial j.val (a j) = 0 := by
      by_contra hne
      refine ((monic_X_sub_C (1 : k)).pow p).not_dvd_of_natDegree_lt hne ?_ (hdvd _ (by simpa using ha) p le_rfl)
      rw [(monic_X_sub_C (1 : k)).natDegree_pow, natDegree_X_sub_C, mul_one]
      exact (natDegree_sum_le_of_forall_le _ _ (n := p - 1) fun j _ =>
        (natDegree_monomial_le _).trans (Nat.le_sub_one_of_lt j.val_lt)).trans_lt (Nat.sub_one_lt hp.out.ne_zero)
    simpa [coeff_monomial, (ZMod.val_injective p).eq_iff] using congrArg (coeff · j.val) hz
  set S := Submodule.span k (Set.range fun j : ZMod p => (r ^ j.val) v)
  have hS (f : k[X]) : aeval r f v ∈ S := by
    induction f using Polynomial.induction_on' with
    | add f g hf hg => simpa using S.add_mem hf hg
    | monomial n a =>
      have : (r ^ n) v ∈ S := Submodule.subset_span ⟨n, by simp only [ZMod.val_natCast, ← pow_eq_pow_mod n hr]⟩
      simpa using S.smul_mem a this
  have hall : ∀ i ≤ p, ∀ x, ((r - 1) ^ i) x = 0 → x ∈ S := by
    intro i; induction i with
    | zero => intro _ x hx; rw [show x = 0 from hx]; exact S.zero_mem
    | succ i ih =>
      intro hi x hx
      obtain ⟨a, ha⟩ := hspan _ (hfix i x hx)
      have h1 : a • ((r - 1) ^ (p - 1 - i)) v ∈ S := S.smul_mem a (by have := hS ((X - 1) ^ (p - 1 - i)); rwa [map_pow, map_sub, aeval_X, map_one] at this)
      refine (S.sub_mem_iff_left h1).1 (ih (by omega) _ ?_)
      rw [map_sub, map_smul, ← Module.End.mul_apply, ← pow_add, show i + (p - 1 - i) = p - 1 by omega, hv, ha, sub_self]
  exact ⟨.mk hli fun x _ => hall p le_rfl x (by rw [ht]; rfl), by simp⟩

theorem exists_perm_basis [CharP k p] (h2 : p ≠ 2) (r s : Module.End k V) (hr : r ^ p = 1) (hs : s * s = 1)
    (hsr : r * s * r = s) (v₀ : V) (h0 : r v₀ = v₀) (hs0 : s v₀ = v₀)
    (hspan : ∀ x, r x = x → ∃ a : k, a • v₀ = x) (hfree : ∀ a : k, a • v₀ = 0 → a = 0)
    (hH1 : ∀ h : ZMod p → V, (∀ i j, h (i + j) = h i + (r ^ i.val) (h j)) → ∃ y, r y - y = h 1) :
    ∃ b : Module.Basis (ZMod p) k V, (∀ j, b j = (r ^ j.val) (b 0)) ∧ s (b 0) = b 0 := by
  have him : ∀ i ≤ p - 1, ∃ v, ((r - 1) ^ i) v = v₀ := by
    intro i; induction i with
    | zero => exact fun _ => ⟨v₀, rfl⟩
    | succ i ih =>
      intro hi
      obtain ⟨v, hv⟩ := ih (by omega)
      obtain ⟨h, h1, hh⟩ := exists_cocycle (p := p) r v (by
        rw [← LinearMap.sum_apply, geom_eq]
        exact Module.End.pow_map_zero_of_le hi (by rw [pow_succ', Module.End.mul_apply, hv]; exact sub_eq_zero.2 h0))
      obtain ⟨y, hy⟩ := hH1 h hh
      exact ⟨y, by rw [pow_succ, ← hv, ← h1, ← hy]; rfl⟩
  obtain ⟨v, hv⟩ := him _ le_rfl
  have hsv : ((r - 1) ^ (p - 1)) (s v) = v₀ := by
    have e1 : SemiconjBy s (-(r ^ (p - 1) * (r - 1))) (r - 1) := by
      have a1 : r ^ (p - 1) * r = 1 := by rw [← pow_succ, Nat.sub_add_cancel hp.out.pos, hr]
      have a2 : s * r ^ (p - 1) = r * s := by
        conv_lhs => rw [← hsr, mul_assoc, ← pow_succ', Nat.sub_add_cancel hp.out.pos, hr, mul_one]
      simp [SemiconjBy, mul_sub, sub_mul, a1, a2]
    have e2 := (e1.pow_right (p - 1)).eq
    rw [(hp.out.even_sub_one h2).neg_pow, (((Commute.refl r).sub_right (.one_right r)).pow_left _).mul_pow, ← pow_mul] at e2
    rw [← Module.End.mul_apply, ← e2, Module.End.mul_apply, Module.End.mul_apply, hv, Module.End.pow_apply,
      Function.iterate_fixed h0, hs0]
  obtain ⟨u, hu⟩ : ∃ u : k, u * 2 = 1 := by
    obtain ⟨m, hm⟩ := hp.out.odd_of_ne_two h2
    have := CharP.cast_eq_zero k p
    rw [hm] at this; push_cast at this
    exact ⟨-m, by linear_combination -this⟩
  obtain ⟨b, hb⟩ := basis_of_norm r hr (u • (v + s v)) v₀
    (by rw [map_smul, map_add, hv, hsv, ← two_smul k, smul_smul, hu, one_smul]) hspan hfree
  have hb0 : b 0 = u • (v + s v) := by rw [hb, ZMod.val_zero]; rfl
  refine ⟨b, fun j => by rw [hb0, hb], ?_⟩
  rw [hb0, map_smul, map_add, ← Module.End.mul_apply, hs, add_comm]; rfl
end Lower
end ArtinSoluble.R.Bounds
