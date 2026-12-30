import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThickLeaves.Defs

namespace AbsoluteGrothendieck.OpenSubgroupModule.ConjugationAction₂
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {h : ℕ} {ab : F → Fin h → ℤ_[p]}

theorem isHom_map_one₆ {l : F → ℤ_[p]} (hl : IsHom p V l) : l 1 = 0 := by
  have h1 := hl.2 1 V.one_mem 1 V.one_mem
  rw [mul_one] at h1
  exact add_left_cancel (h1.symm.trans (add_zero _).symm)

theorem isHom_map_pow₄ {l : F → ℤ_[p]} (hl : IsHom p V l) {x : F} (hx : x ∈ V) (n : ℕ) :
    l (x ^ n) = (n : ℤ_[p]) * l x := by
  induction n with
  | zero => simp [isHom_map_one₆ hl]
  | succ n ih =>
    rw [pow_succ, hl.2 _ (V.pow_mem hx n) _ hx, ih]
    push_cast; ring

theorem isHom_map_mul_inv {l : F → ℤ_[p]} (hl : IsHom p V l) {x y : F} (hx : x ∈ V) (hy : y ∈ V) :
    l (x * y⁻¹) = l x - l y := by
  have h1 := hl.2 _ (V.mul_mem hx (V.inv_mem hy)) _ hy
  rw [inv_mul_cancel_right] at h1
  rw [h1]; ring

theorem abelianisation_mul (hab : ∀ i, IsHom p V fun y => ab y i) {x y : F} (hx : x ∈ V) (hy : y ∈ V) :
    ab (x * y) = ab x + ab y := funext fun i => (hab i).2 x hx y hy

theorem isHom_eq_of_abelianisation_eq (hab : ∀ i, IsHom p V fun y => ab y i)
    (hfull : ∀ v ∈ V, ab v = 0 → ∀ l, IsHom p V l → l v = 0) {l : F → ℤ_[p]} (hl : IsHom p V l)
    {x y : F} (hx : x ∈ V) (hy : y ∈ V) (he : ab x = ab y) : l x = l y := by
  have h0 : ab (x * y⁻¹) = 0 := funext fun i => by
    rw [isHom_map_mul_inv (hab i) hx hy, congrFun he i, sub_self]; rfl
  have := hfull _ (V.mul_mem hx (V.inv_mem hy)) h0 l hl
  rw [isHom_map_mul_inv hl hx hy] at this
  exact sub_eq_zero.1 this

theorem padicInt_eq_zero_of_forall_pow_dvd₁₂ {x : ℤ_[p]} (H : ∀ k : ℕ, ∃ c : ℤ_[p], x = (p : ℤ_[p]) ^ k * c) : x = 0 := by
  by_contra hx
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (mod_cast (Fact.out : p.Prime).one_lt)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hpos hp1
  obtain ⟨c, rfl⟩ := H k
  have : ‖(p : ℤ_[p]) ^ k * c‖ ≤ ((p : ℝ)⁻¹) ^ k := by
    rw [norm_mul, norm_pow, PadicInt.norm_p]
    exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one c)
  exact absurd hk (not_lt.2 this)

theorem isHom_linear_in_abelianisation (hab : ∀ i, IsHom p V fun y => ab y i) (hs : ∀ a, ∃ v ∈ V, ab v = a)
    (hfull : ∀ v ∈ V, ab v = 0 → ∀ l, IsHom p V l → l v = 0) {l : F → ℤ_[p]} (hl : IsHom p V l) :
    ∃ π : Fin h → ℤ_[p], ∀ z ∈ V, l z = ∑ i, ab z i * π i := by
  classical
  choose w hwV hw using fun i : Fin h => hs (Pi.single i 1)
  refine ⟨fun i => l (w i), ?_⟩
  let S : (Fin h → ℤ_[p]) → Prop := fun a => ∀ z ∈ V, ab z = a → l z = ∑ i, a i * l (w i)
  have hadd : ∀ a b, S a → S b → S (a + b) := fun a b ha hb z hz hzab => by
    obtain ⟨x, hx, rfl⟩ := hs a
    obtain ⟨y, hy, rfl⟩ := hs b
    rw [isHom_eq_of_abelianisation_eq hab hfull hl hz (V.mul_mem hx hy) (hzab.trans (abelianisation_mul hab hx hy).symm),
      hl.2 x hx y hy, ha x hx rfl, hb y hy rfl]
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hsingle : ∀ i, S (Pi.single i 1) := fun i z hz hzi => by
    rw [isHom_eq_of_abelianisation_eq hab hfull hl hz (hwV i) (hzi.trans (hw i).symm)]
    simp [Pi.single_apply]
  have hzero : S 0 := fun z hz hz0 => by rw [hfull z hz hz0 l hl]; simp
  have hnat : ∀ n : Fin h → ℕ, S (fun i => (n i : ℤ_[p])) := by
    intro n
    have he : (fun i => (n i : ℤ_[p])) = ∑ i, n i • Pi.single i (1 : ℤ_[p]) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [he]
    refine Finset.sum_induction _ S hadd hzero fun i _ => ?_
    generalize n i = m
    induction m with
    | zero => simpa using hzero
    | succ m ih => rw [succ_nsmul]; exact hadd _ _ ih (hsingle i)
  intro z hz
  refine sub_eq_zero.1 (padicInt_eq_zero_of_forall_pow_dvd₁₂ fun k => ?_)
  have hd : ∃ (q : Fin h → ℕ) (c : Fin h → ℤ_[p]), ∀ i, ab z i = (q i : ℤ_[p]) + (p : ℤ_[p]) ^ k * c i := by
    have : ∀ i, ∃ c, ab z i = (PadicInt.appr (ab z i) k : ℤ_[p]) + (p : ℤ_[p]) ^ k * c := fun i => by
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (PadicInt.appr_spec k (ab z i))
      exact ⟨c, by rw [mul_comm, hc]; ring⟩
    choose c hc using this
    exact ⟨_, c, hc⟩
  obtain ⟨q, c, hc⟩ := hd
  obtain ⟨x, hx, hxn⟩ := hs (fun i => ((q i : ℕ) : ℤ_[p]))
  obtain ⟨y, hy, hyc⟩ := hs c
  have hyk : y ^ (p ^ k) ∈ V := V.pow_mem hy _
  have hxy : ab z = ab (x * y ^ (p ^ k)) := funext fun i => by
    rw [abelianisation_mul hab hx hyk, Pi.add_apply, isHom_map_pow₄ (hab i) hy, hxn, hyc, hc i]
    push_cast; ring
  rw [isHom_eq_of_abelianisation_eq hab hfull hl hz (V.mul_mem hx hyk) hxy, hl.2 _ hx _ hyk, isHom_map_pow₄ hl hy,
    hnat _ x hx hxn]
  refine ⟨l y - ∑ i, c i * l (w i), ?_⟩
  have e : ∑ i, ab z i * l (w i) = ∑ i, (q i : ℤ_[p]) * l (w i) + (p : ℤ_[p]) ^ k * ∑ i, c i * l (w i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hc i]; ring
  rw [e]; push_cast; ring

end
end AbsoluteGrothendieck.OpenSubgroupModule.ConjugationAction₂
