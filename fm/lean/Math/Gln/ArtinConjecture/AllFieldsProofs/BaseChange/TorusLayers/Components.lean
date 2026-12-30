import Gln.ArtinConjecture.AllFields.BaseChange.Main.InitialPointDefs
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.AllFields.Monodromy.FiniteGeneration
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TorusHomComponents
open ArtinAllFields ArtinAllFields.BaseChange₃ ArtinSoluble Fld
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S : F.Lev} {A : Type} [CommRing A] {η : F.G → A} {w : Place p}

theorem hom_one (hη : η ∈ S.homs A) : η 1 = 0 := by simpa using hη.1 1 1

theorem hom_inv (hη : η ∈ S.homs A) (g : F.G) : η g⁻¹ = -η g := by
  have := hη.1 g⁻¹ g
  rw [inv_mul_cancel, hom_one hη] at this
  linear_combination -this

theorem hom_pow (hη : η ∈ S.homs A) (g : F.G) (k : ℕ) : η (g ^ k) = k * η g := by
  induction k with
  | zero => simp [hom_one hη]
  | succ k ih => rw [pow_succ, hη.1, ih]; push_cast; ring

theorem hom_conj (hη : η ∈ S.homs A) (x g : F.G) : η (x * g * x⁻¹) = η g := by
  rw [hη.1, hη.1, hom_inv hη]; ring

theorem hom_out (hη : η ∈ S.homs A) (g : F.G) : η (S.out (S.toCl g)) = η g := by
  obtain ⟨f, hf⟩ := S.mem_homs_iff.1 hη
  rw [hf, hf, Lev.toCl_out]

theorem deep_smul {K : Subgroup (𝔾 p)} {g : 𝔾 p} (hg : g ∈ K) (h : w.IsDeep K) : (g • w).IsDeep K := by
  refine ⟨Place.isMoving_smul.2 h.1, fun x hx => ?_⟩
  have h1 := h.2 (show g⁻¹ * x * g ∈ w.D ⊓ K from
    ⟨Place.mem_D_smul.1 hx.1, K.mul_mem (K.mul_mem (K.inv_mem hg) hx.2) hg⟩)
  rw [mem_epsKer] at h1 ⊢
  simpa using h1

theorem deep_smul_iff {K : Subgroup (𝔾 p)} {g : 𝔾 p} (hg : g ∈ K) : (g • w).IsDeep K ↔ w.IsDeep K :=
  ⟨fun h => by simpa using deep_smul (inv_mem hg) h, deep_smul hg⟩

theorem van_smul (hη : η ∈ S.homs A) {g : 𝔾 p} (hg : g ∈ F.G) (h : Van η w) : Van η (g • w) := fun x hx => by
  rw [← hom_conj hη ⟨g, hg⟩⁻¹ x]
  refine h _ ?_
  simpa using Place.mem_D_smul.1 hx

theorem van_smul_iff (hη : η ∈ S.homs A) {g : 𝔾 p} (hg : g ∈ F.G) : Van η (g • w) ↔ Van η w :=
  ⟨fun h => by simpa using van_smul hη (inv_mem hg) h, van_smul hη hg⟩

theorem deep_place_iff (w : Place p) : (F.prime w).place.IsDeep F.G ↔ w.IsDeep F.G := by
  rw [← F.mover_smul, deep_smul_iff (F.mover_mem w)]

theorem van_place_iff (hη : η ∈ S.homs A) (w : Place p) : Van η (F.prime w).place ↔ Van η w := by
  rw [← F.mover_smul, van_smul_iff hη (F.mover_mem w)]

theorem part_singleton (v : S.primes) (h : S.H) : S.part {v} h = S.incl v (S.proj v h) := S.ext_proj fun u => by
  rw [Lev.proj_part]
  by_cases e : u = v
  · subst e; rw [if_pos (Set.mem_singleton u), Lev.proj_incl]
  · rw [if_neg (fun k => e (Set.mem_singleton_iff.1 k)), Lev.proj_incl_of_ne _ (Subtype.coe_ne_coe.2 e)]

omit [CommRing A] in
theorem comp_congr (v : S.primes) {a b : S.H} (e : S.proj v a = S.proj v b) : comp S η v a = comp S η v b := by
  rw [comp, comp, part_singleton, part_singleton, e]

theorem exists_compHom (hη : η ∈ S.homs A) (v : S.primes) :
    ∃ f : S.H →* Multiplicative A, ∀ h, (f h).toAdd = comp S η v h := by
  obtain ⟨f, hf⟩ := S.mem_homs_iff.1 hη
  exact ⟨f.comp (S.art.toMonoidHom.comp (S.part {v}).toMonoidHom), fun h => by
    rw [comp, hf, Lev.toCl_out]; rfl⟩

theorem comp_mul' (hη : η ∈ S.homs A) (v : S.primes) (a b : S.H) :
    comp S η v (a * b) = comp S η v a + comp S η v b := by
  obtain ⟨f, hf⟩ := exists_compHom hη v
  rw [← hf, ← hf, ← hf, map_mul, toAdd_mul]

theorem comp_one (hη : η ∈ S.homs A) (v : S.primes) : comp S η v 1 = 0 := by
  obtain ⟨f, hf⟩ := exists_compHom hη v
  rw [← hf, map_one, toAdd_one]

theorem comp_div (hη : η ∈ S.homs A) (v : S.primes) (a b : S.H) :
    comp S η v (a / b) = comp S η v a - comp S η v b := by
  obtain ⟨f, hf⟩ := exists_compHom hη v
  rw [← hf, ← hf, ← hf, map_div, toAdd_div]

theorem comp_pow (hη : η ∈ S.homs A) (v : S.primes) (a : S.H) (k : ℕ) :
    comp S η v (a ^ k) = k * comp S η v a := by
  obtain ⟨f, hf⟩ := exists_compHom hη v
  rw [← hf, ← hf, map_pow, toAdd_pow, nsmul_eq_mul]

theorem comp_prod (hη : η ∈ S.homs A) (v : S.primes) {ι : Type} (s : Finset ι) (a : ι → S.H) :
    comp S η v (∏ i ∈ s, a i) = ∑ i ∈ s, comp S η v (a i) := by
  obtain ⟨f, hf⟩ := exists_compHom hη v
  simp only [← hf, map_prod, toAdd_prod]

theorem proj_loc_of_ne (u : S.primes) {a : 𝔾 p} (h : u.1 ≠ F.prime w) : S.proj u (S.loc w a) = 1 :=
  Lev.proj_incl_of_ne _ h _

theorem comp_loc_self (hη : η ∈ S.homs A) (v : S.primes) (hv : v.1 = F.prime w) {g : F.G} (hg : ↑g ∈ w.D) :
    comp S η v (S.loc w g) = η g := by
  have hw : w ∈ S := S.prime_mem_primes.1 (hv ▸ v.2)
  have e : S.part {v} (S.loc w g) = S.loc w g := S.ext_proj fun u => by
    rw [Lev.proj_part]
    split_ifs with h
    · rfl
    · exact (proj_loc_of_ne u fun k => h (Subtype.ext (k.trans hv.symm))).symm
  rw [comp, e, S.artin_loc hw g hg, hom_out hη]

theorem comp_loc_of_ne (hη : η ∈ S.homs A) (v : S.primes) (hv : v.1 ≠ F.prime w) (a : 𝔾 p) :
    comp S η v (S.loc w a) = 0 := by
  rw [comp_congr v (b := 1) (by rw [proj_loc_of_ne v hv, map_one]), comp_one hη]

theorem exists_rep (v : S.primes) (h : S.H) :
    ∃ c : F.G, ↑c ∈ v.1.place.D ∧ S.proj v h = S.proj v (S.loc v.1.place c) := by
  obtain ⟨a, ha⟩ := toCl_surjective _ _ (S.proj v h)
  refine ⟨⟨a, a.2.2⟩, a.2.1, ?_⟩
  rw [Lev.loc_place, Lev.proj_incl, cl_coe, ha]

theorem comp_of_van (hη : η ∈ S.homs A) (v : S.primes) (hv : Van η v.1.place) (h : S.H) : comp S η v h = 0 := by
  obtain ⟨c, hc, e⟩ := exists_rep v h
  rw [comp_congr v e, comp_loc_self hη v (F.prime_place _).symm hc]
  exact hv c hc

theorem loc_one (w : Place p) : S.loc w 1 = 1 := by
  have := S.loc_mul (w := w) (Subgroup.one_mem _) (Subgroup.one_mem _)
  rw [one_mul] at this
  exact mul_eq_left.1 this.symm

theorem loc_pow (w : Place p) {a : 𝔾 p} (ha : a ∈ w.D ⊓ F.G) (k : ℕ) : S.loc w (a ^ k) = S.loc w a ^ k := by
  induction k with
  | zero => simp [loc_one]
  | succ k ih => rw [pow_succ, S.loc_mul (pow_mem ha k) ha, ih, pow_succ]

theorem toZMod_eq_zero {x : ℤ_[p]} : PadicInt.toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]

variable {ψ ξ : F.G → ℤ_[p]}

theorem exists_prescribed (h : IsTwin S ψ ξ) (a b : S.primes → ℤ_[p]) :
    ∃ x : S.H, ∀ v : S.primes, ¬ Van ψ v.1.place → comp S ψ v x = a v ∧ comp S ξ v x = b v := by
  classical
  have : ∀ v : S.primes, ∃ g : F.G, ↑g ∈ v.1.place.D ∧ (¬ Van ψ v.1.place → ψ g = a v ∧ ξ g = b v) := fun v => by
    by_cases hv : Van ψ v.1.place
    · exact ⟨1, one_mem _, fun k => (k hv).elim⟩
    · obtain ⟨g, h1, h2, h3⟩ := h.onto _ (S.mem_primes.1 v.2) hv (a v) (b v)
      exact ⟨g, h1, fun _ => ⟨h2, h3⟩⟩
  choose g hg hgv using this
  refine ⟨∏ u : S.primes, S.loc u.1.place (g u), fun v hv => ?_⟩
  have key : ∀ {θ : F.G → ℤ_[p]}, θ ∈ S.homs ℤ_[p] →
      comp S θ v (∏ u : S.primes, S.loc u.1.place (g u)) = θ (g v) := fun hθ => by
    rw [comp_prod hθ, Fintype.sum_eq_single v fun u ne => comp_loc_of_ne hθ v
      (by rw [F.prime_place]; exact Subtype.coe_ne_coe.2 ne.symm) _,
      comp_loc_self hθ v (F.prime_place _).symm (hg v)]
  exact ⟨(key h.hom).trans (hgv v hv).1, (key h.hom').trans (hgv v hv).2⟩

theorem exists_div_p (h : IsTwin S ψ ξ) (t : S.H) : ∃ b : S.H, ∀ v : S.primes,
    ((p : ℤ_[p]) ∣ comp S ψ v t → comp S ψ v (t / b ^ p) = 0) ∧
    ((p : ℤ_[p]) ∣ comp S ξ v t → comp S ξ v (t / b ^ p) = 0) := by
  classical
  let d : ℤ_[p] → ℤ_[p] := fun x => if hx : (p : ℤ_[p]) ∣ x then hx.choose else 0
  have hd : ∀ x, (p : ℤ_[p]) ∣ x → x = p * d x := fun x hx => by
    simp only [d, dif_pos hx]; exact hx.choose_spec
  obtain ⟨b, hb⟩ := exists_prescribed h (fun v => d (comp S ψ v t)) (fun v => d (comp S ξ v t))
  refine ⟨b, fun v => ?_⟩
  by_cases hv : Van ψ v.1.place
  · exact ⟨fun _ => comp_of_van h.hom v hv _,
      fun _ => comp_of_van h.hom' v (h.split _ (S.mem_primes.1 v.2) hv) _⟩
  · rw [comp_div h.hom, comp_div h.hom', comp_pow h.hom, comp_pow h.hom', (hb v hv).1, (hb v hv).2]
    exact ⟨fun hx => sub_eq_zero.2 (hd _ hx), fun hx => sub_eq_zero.2 (hd _ hx)⟩

end ArtinAllFieldsProofs.TorusHomComponents
