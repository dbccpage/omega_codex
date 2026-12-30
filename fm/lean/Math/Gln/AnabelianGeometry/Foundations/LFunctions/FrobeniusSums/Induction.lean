import Gln.AnabelianGeometry.Foundations.LFunctions.FrobeniusSums.FrobeniusClasses
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.Induction₅
open HE HR CosetSums LocalFrobenius ComapCoprimePartFixed FrobeniusClasses₂
variable {l p : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {H H' N : Subgroup (GK K)} {n : ℕ} {s : ClosureValuationSubring K}
  {z y y' : GK K → PadicAlgClosure₃ l} {a : GK K} {Z : ValuationSubringSet K}
variable (p H N Z y n) in
def sz : PadicAlgClosure₃ l := ∑ᶠ (o : PlaceOrbitQuotient H) (_ : IsPlaceOff Z o.out ∧ dg p H o.out ∣ n), dg p H o.out * mn H N y o.out ((fr p H o.out)⁻¹ ^ (n / dg p H o.out))
theorem sz_cg (hf : ∀ s ≠ ⊤, fr p H s ∈ H) (h : ∀ x ∈ H, y x = y' x) : sz p H N n y Z = sz p H N n y' Z :=
  finsum_congr fun _ => finsum_congr fun ho => by rw [mn_congr₂ (H.pow_mem (H.inv_mem (hf _ ho.1.1)) _) h]
theorem frobeniusSum_off_eq_of_inertia_invariant [N.FiniteIndex] (E : LocalFrobeniusFacts p K) (hH : IsOpenGaloisSubgroup₂ H) (h : ∀ g ∈ H, ∀ x ∈ H, x ∈ InertiaOff₂ Z → y (g * x) = y g) : sz p H N n y Z = sn p H Z y n :=
  finsum_congr fun _ => finsum_congr fun ho => by
    rw [inertiaMean_eq_of_invariant fun x hx => h _ (H.pow_mem (H.inv_mem (E H hH _ ho.1.1).1) _) x hx.1 ⟨_, ho.1, ((E H hH _ ho.1.1).2.2.2.1 x).1 hx.2⟩]
variable (p N n) in
def wz (Z : ValuationSubringSet K) (z : GK K → PadicAlgClosure₃ l) (s : ClosureValuationSubring K) : PadicAlgClosure₃ l := if IsPlaceOff Z s then dg p N s * ss p N n s z else 0
theorem wz_act_eq_wz_conj [N.Normal] (h : ∀ g, ∀ b ∈ N, z (g * b) = z g) : wz p N n Z z (act a s) = wz p N n Z (fun g => z (a * g * a⁻¹)) s :=
  if_congr ⟨fun h => by simpa [act_inv] using of_act a⁻¹ h, of_act a⟩ (by rw [frobeniusDegree_act_of_normal, frobeniusSum_act_eq_conj h]) rfl
section
variable (h1 : E1) (hB : IsFunctionFieldCharPrimeToEll l p ka K) (ho : IsOpenGaloisSubgroup₂ N) (hl : N ≤ H) (hn : 1 ≤ n) (z0 : ∀ g ∉ H, z g = 0) (z1 : ∀ g, ∀ b ∈ N, z (g * b) = z g)
include h1 hB ho hl hn z0 z1
theorem sup' : (Function.support fun o : PlaceOrbitQuotient N => wz p N n Z z o.out) ⊆ {o | o.out ≠ ⊤ ∧ dg p H o.out ∣ n} := fun o h => by
  by_cases hs : IsPlaceOff Z o.out
  swap
  · simp [wz, hs] at h
  refine ⟨hs.1, by_contra fun e => h ?_⟩
  simp [wz, FrobeniusClasses₂.loc h1 hB ho hl hn z0 z1 hs.1, e]
variable [N.Normal]
theorem main' (z2 : ∀ g, ∀ a ∈ H, z (a * g * a⁻¹) = z g) : ∑ᶠ o : PlaceOrbitQuotient N, wz p N n Z z o.out = N.relIndex H * sz p H N n z Z := by
  have hH : IsOpenGaloisSubgroup₂ H := Subgroup.isOpen_mono hl ho
  have E : LocalFrobeniusFacts p K := fun H h => (h1 l p ka K hB H h).2
  have := fi ho
  rw [sz, mul_finsum]
  have f : ∑ᶠ o : PlaceOrbitQuotient N, wz p N n Z z o.out = ∑ᶠ (o : PlaceOrbitQuotient H) (o' : PlaceOrbitQuotient N) (_ : ∃ g ∈ H, act g o.out = o'.out), wz p N n Z z o'.out :=
    (fa H (fun o : PlaceOrbitQuotient N => wz p N n Z z o.out) ((fn h1 hB ho hl hn).subset (sup' h1 hB ho hl hn z0 z1)))
  refine f.trans (finsum_congr fun o => ?_)
  generalize o.out = s
  have e : ∀ o' : PlaceOrbitQuotient N, (∃ g ∈ H, act g s = o'.out) → wz p N n Z z o'.out = wz p N n Z z s ∧ ee N o'.out * dg p N o'.out = ee N s * dg p N s := by
    rintro o' ⟨g, hg, e⟩
    rw [← e, wz_act_eq_wz_conj z1, ramificationIdx_act_of_normal, frobeniusDegree_act_of_normal]
    simp only [z2 _ g hg, and_self]
  rw [finsum_congr fun o' => finsum_congr fun h => (e o' h).1]
  by_cases hz : IsPlaceOff Z s
  swap
  · simp [wz, hz]
  have hs := hz.1
  obtain ⟨T, t1, t2⟩ := fib E hH ho hl hs
  rw [Finset.sum_congr rfl fun o' h => (e o' ((t1 o').1 h)).2, Finset.sum_const, FieldOfCover.ramificationIdx_eq_relIndex_mul hl, smul_eq_mul] at t2
  simp only [← t1]
  rw [finsum_mem_finset_eq_sum, Finset.sum_const, finsum_eq_if, wz, if_pos hz, FrobeniusClasses₂.loc h1 hB ho hl hn z0 z1 hs, inertiaMean_eq_cosetSum_div]
  by_cases h : dg p H s ∣ n
  · rw [if_pos h, if_pos ⟨hz, h⟩, nsmul_eq_mul]
    have a : (N.relIndex (H ⊓ InertiaGroupAt s) : PadicAlgClosure₃ l) ≠ 0 := Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero
    have b : (T.card * dg p N s * N.relIndex (H ⊓ InertiaGroupAt s) : PadicAlgClosure₃ l) = N.relIndex H * dg p H s := by
      norm_cast
      exact mul_left_cancel₀ (E H hH s hs).2.2.1 (by linear_combination t2)
    rw [← mul_assoc, ← mul_assoc, ← b]; field_simp
  · simp [h]
end
theorem ind (h1 : E1) (hB : IsFunctionFieldCharPrimeToEll l p ka K) (ho : IsOpenGaloisSubgroup₂ N) [hN : N.Normal] (hl : N ≤ H') (h2 : H' ≤ H) (hn : 1 ≤ n)
    (hy : ∀ g ∈ H', ∀ h ∈ H', y (h * g * h⁻¹) = y g ∧ (h ∈ N → y (g * h) = y g)) : sz p H N n (iy H y H') Z = sz p H' N n y Z := by
  have := fi ho
  have := Subgroup.finiteIndex_of_le hl
  have y2 := fun g hg h hh => (hy g hg h hh).1
  have y1 : ∀ g, ∀ b ∈ N, zx H' y (g * b) = zx H' y g := fun g b hb => by
    by_cases hg : g ∈ H'
    · rw [zx_of_mem hg, zx_of_mem (H'.mul_mem hg (hl hb)), (hy g hg b (hl hb)).2 hb]
    · rw [zx_of_not_mem hg, zx_of_not_mem (mt (H'.mul_mem_cancel_right (hl hb)).1 hg)]
  have y3 : ∀ x g, ∀ b ∈ N, zx H' y (x⁻¹ * (g * b) * x) = zx H' y (x⁻¹ * g * x) := fun x g b hb => by
    rw [← y1 (x⁻¹ * g * x) _ (hN.conj_mem _ hb x⁻¹)]; congr 1; group
  have m1 := main' (Z := Z) h1 hB ho hl hn (fun g => zx_of_not_mem) y1 fun g a ha => zx_conj y2 g ha
  have m2 := main' (Z := Z) h1 hB ho (hl.trans h2) hn (z := iy H y H') (fun g => iy_eq_zero_of_not_mem h2) (fun g b hb => by simp only [iy_eq_cs_zx_conj, y3 _ _ _ hb]) fun g a ha => by
    rw [iy_eq_cs_zx_conj, iy_eq_cs_zx_conj, ← cs_sh (fun x _ b _ hb => zx_conj_mul_right y2 _ x hb) ha]
    exact cs_cg fun x _ => congrArg (zx H' y) (by group)
  have := Fintype.ofFinite (H ⧸ H'.subgroupOf H)
  have := Fintype.ofFinite (GK K ⧸ N)
  have e : ∀ s, wz p N n Z (iy H y H') s = ∑ c : H ⧸ H'.subgroupOf H, wz p N n Z (fun g => zx H' y (c.out.1⁻¹ * g * c.out.1)) s := fun s => by
    unfold wz; split_ifs
    · simp only [ss, iy_eq_cs_zx_conj, cs, finsum_eq_sum_of_fintype]
      rw [← Finset.mul_sum, Finset.sum_comm]
      exact congrArg _ (Finset.sum_congr rfl fun q _ => by split_ifs <;> simp)
    · simp
  have e2 : ∀ a : GK K, ∑ᶠ o : PlaceOrbitQuotient N, wz p N n Z (fun g => zx H' y (a⁻¹ * g * a)) o.out = ∑ᶠ o : PlaceOrbitQuotient N, wz p N n Z (zx H' y) o.out := fun a => by
    rw [← FrobeniusClasses₂.sh (wz p N n Z (zx H' y)) (fun g hg s => by simp only [wz_act_eq_wz_conj y1, zx_conj y2 _ (hl hg)]) a⁻¹]
    simp only [wz_act_eq_wz_conj y1, inv_inv]
  simp only [e] at m2
  rw [finsum_sum_comm _ _ fun c _ => (fn h1 hB ho (hl.trans h2) hn).subset (sup' h1 hB ho (hl.trans h2) hn (fun g hg => zx_of_not_mem fun h =>
    hg ((conj_mem_iff_of_mem_subgroup (H.inv_mem c.out.2)).1 (by rw [inv_inv]; exact h2 h))) (y3 _))] at m2
  simp only [e2, m1, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul] at m2
  rw [sz_cg (fun s hs => ((h1 l p ka K hB H' (Subgroup.isOpen_mono hl ho)).2 s hs).1) fun x hx => zx_of_mem hx, ← mul_assoc, ← Nat.cast_mul, mul_comm _ (N.relIndex H'),
    show N.relIndex H' * Nat.card (H ⧸ H'.subgroupOf H) = _ from Subgroup.relIndex_mul_relIndex _ _ _ hl h2] at m2
  exact (mul_left_cancel₀ (Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero) m2).symm
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.Induction₅
