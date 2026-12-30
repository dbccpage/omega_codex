import Gln.Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.Defs
import Gln.Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.Statements
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Isogenies
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.ValuationRingHomomorphisms
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.FiniteAlgebras
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.UnramifiedAlgebraPoints
section
noncomputable section
namespace MiddleDegreeVanishing.PlacesAboveResidueChar
open Ideal
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] (L : SplitPlaceIdempotents₂ O W)
def place (w : W) : Ideal O := span {(L.l : O)} ⊔ span {1 - L.e w}
theorem l_mem (w : W) : (L.l : O) ∈ place L w := mem_sup_left (mem_span_singleton_self _)
theorem e_mem (w : W) : 1 - L.e w ∈ place L w := mem_sup_right (mem_span_singleton_self _)
omit [StarRing O] in
theorem mem_two {a b x : O} : x ∈ span {a} ⊔ span {b} ↔ ∃ c d, x = a * c + b * d := by
  constructor
  · intro h
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 h
    obtain ⟨c, rfl⟩ := mem_span_singleton'.1 hy
    obtain ⟨d, rfl⟩ := mem_span_singleton'.1 hz
    exact ⟨c, d, by ring⟩
  · rintro ⟨c, d, rfl⟩
    exact add_mem (mem_sup_left (mul_mem_right _ _ (mem_span_singleton_self _)))
      (mem_sup_right (mul_mem_right _ _ (mem_span_singleton_self _)))
theorem mem_place {w : W} {x : O} : x ∈ place L w ↔ ∃ a b, x = (L.l : O) * a + (1 - L.e w) * b := mem_two
theorem idem_dvd (w : W) : (L.l : O) ∣ L.e w * (1 - L.e w) := by
  classical
  obtain ⟨b, hb⟩ := L.e_sum
  have h1 : (L.l : O) ∣ ∑ u ∈ Finset.univ.erase w, L.e w * L.e u := Finset.dvd_sum fun u hu => by
    obtain ⟨c, hc⟩ := L.e_orth w u (Finset.ne_of_mem_erase hu).symm
    exact ⟨c, hc⟩
  obtain ⟨c, hc⟩ := h1
  have h2 : L.e w * ∑ u, L.e u = L.e w * L.e w + ∑ u ∈ Finset.univ.erase w, L.e w * L.e u := by
    rw [Finset.mul_sum, Finset.add_sum_erase _ (fun u => L.e w * L.e u) (Finset.mem_univ w)]
  rw [hb, hc] at h2
  exact ⟨c - L.e w * b, by linear_combination h2⟩
theorem coprime_place {u w : W} (h : u ≠ w) : IsCoprime (place L u) (place L w) := by
  obtain ⟨b, hb⟩ := L.e_orth u w h
  rw [isCoprime_iff_exists]
  refine ⟨(1 - L.e u) + (L.l : O) * b, add_mem (e_mem L u) (mul_mem_right _ _ (l_mem L u)),
    L.e u * (1 - L.e w), mul_mem_left _ _ (e_mem L w), by linear_combination -hb⟩
theorem prod_dvd : (L.l : O) ∣ ∏ u, (1 - L.e u) := by
  classical
  obtain ⟨b, hb⟩ := L.e_sum
  have h1 : (L.l : O) ∣ (∏ u, (1 - L.e u)) * ∑ v, L.e v := by
    rw [Finset.mul_sum]
    refine Finset.dvd_sum fun v _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v)]
    obtain ⟨c, hc⟩ := idem_dvd L v
    exact ⟨c * ∏ u ∈ Finset.univ.erase v, (1 - L.e u), by linear_combination (∏ u ∈ Finset.univ.erase v, (1 - L.e u)) * hc⟩
  obtain ⟨c, hc⟩ := h1
  rw [hb] at hc
  exact ⟨c - (∏ u, (1 - L.e u)) * b, by linear_combination hc⟩
theorem prod_aux (S : Finset W) : ∏ u ∈ S, place L u ≤ span {(L.l : O)} ⊔ span {∏ u ∈ S, (1 - L.e u)} := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Ideal.one_eq_top]
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    refine (Ideal.mul_mono_right ih).trans (Ideal.mul_le.2 fun r hr s hs => ?_)
    obtain ⟨p, q, rfl⟩ := (mem_place L).1 hr
    obtain ⟨c, d, rfl⟩ := mem_two.1 hs
    exact mem_two.2 ⟨p * (L.l * c + (∏ u ∈ S, (1 - L.e u)) * d) + (1 - L.e a) * q * c, q * d, by ring⟩
theorem prod_le : ∏ u, place L u ≤ span {(L.l : O)} := by
  refine (prod_aux L _).trans (sup_le le_rfl ?_)
  exact (span_singleton_le_iff_mem _).2 ((mem_span_singleton).2 (prod_dvd L))
theorem prod_pow_le (n : ℕ) : ∏ u, place L u ^ n ≤ span {(L.l : O) ^ n} := by
  rw [Finset.prod_pow, ← span_singleton_pow]
  exact Ideal.pow_right_mono (prod_le L) n
theorem pow_le (w : W) (n : ℕ) : place L w ^ (n + n) ≤ span {(L.l : O) ^ n} ⊔ span {(1 - L.e w) ^ n} := by
  rw [← span_singleton_pow, ← span_singleton_pow]
  exact Ideal.sup_pow_add_le_pow_sup_pow
theorem unitAt_iff_isCoprime_place (w : W) (b : O) : L.IsUnitAtPlace₂ w b ↔ IsCoprime (span {b}) (place L w) := by
  constructor
  · intro h
    obtain ⟨m, y, hy⟩ := L.split w b
    have hm : IsCoprime m (L.l : ℤ) := by
      refine (Int.isCoprime_iff_gcd_eq_one.2 ?_)
      refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd L.prime).2 fun hd => ?_)
      obtain ⟨k, hk⟩ := Int.natCast_dvd.2 hd
      exact h (k * L.e w + y) (by rw [hy, hk]; push_cast; ring)
    obtain ⟨u, v, huv⟩ := hm
    have h1 : (u : O) * m + v * L.l = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → O) huv
    rw [isCoprime_iff_exists]
    refine ⟨b * (u * L.e w), mul_mem_right _ _ (mem_span_singleton_self _),
      (L.l : O) * (v * L.e w - u * y) + (1 - L.e w), add_mem (mul_mem_right _ _ (l_mem L w)) (e_mem L w), ?_⟩
    linear_combination (u : O) * hy + L.e w * h1
  · intro h b' hb
    obtain ⟨i, hi, j, hj, hij⟩ := isCoprime_iff_exists.1 h
    obtain ⟨a, rfl⟩ := mem_span_singleton'.1 hi
    obtain ⟨p, q, rfl⟩ := (mem_place L).1 hj
    obtain ⟨c, hc⟩ := idem_dvd L w
    refine L.e_ne w (a * b' + p * L.e w + q * c) ?_
    linear_combination (-L.e w) * hij + a * hb + q * hc
theorem unitAt_idempotent₂ (w : W) : L.IsUnitAtPlace₂ w (L.e w) := by
  intro b' hb
  obtain ⟨c, hc⟩ := idem_dvd L w
  exact L.e_ne w (b' + c) (by linear_combination hb + hc)
theorem unitAt_one₃ (w : W) : L.IsUnitAtPlace₂ w 1 := fun b' hb => L.e_ne w b' (by rwa [one_mul] at hb)
theorem unitAt_mul₃ (w : W) {b b' : O} (h : L.IsUnitAtPlace₂ w b) (h' : L.IsUnitAtPlace₂ w b') : L.IsUnitAtPlace₂ w (b * b') := by
  rw [unitAt_iff_isCoprime_place] at h h' ⊢
  rw [← span_singleton_mul_span_singleton]
  exact IsCoprime.mul_left h h'
theorem unitAt_conj_star (w : W) (b : O) (h : L.IsUnitAtPlace₂ w b) : L.IsUnitAtPlace₂ (L.c w) (star b) := by
  intro b' hb
  obtain ⟨y, hy⟩ := L.e_star (L.c w)
  rw [L.cc] at hy
  have h1 := congrArg star hb
  simp only [star_mul', star_star, star_natCast] at h1
  rw [hy] at h1
  exact h (star b' - b * y) (by linear_combination h1)
theorem unitAt_iff_conj_star (w : W) (b : O) : L.IsUnitAtPlace₂ w b ↔ L.IsUnitAtPlace₂ (L.c w) (star b) :=
  ⟨unitAt_conj_star L w b, fun h => by simpa [L.cc] using unitAt_conj_star L (L.c w) _ h⟩
theorem ne_zero_of_unitAt₂ (w : W) {b : O} (h : L.IsUnitAtPlace₂ w b) : b ≠ 0 := by
  rintro rfl
  exact h 0 (by simp)
theorem unitAt_natCast_of_not_dvd₂ (w : W) {n : ℕ} (h : ¬ L.l ∣ n) : L.IsUnitAtPlace₂ w n := by
  intro b' hb
  have hc : IsCoprime (n : ℤ) (L.l : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.2 (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd L.prime).2 h))
  obtain ⟨u, v, huv⟩ := hc
  have h1 : (u : O) * n + v * L.l = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → O) huv
  exact L.e_ne w (u * b' + v * L.e w) (by linear_combination (-L.e w) * h1 + (u : O) * hb)
theorem core (w : W) (n : ℕ) : ∃ b, L.IsUnitAtPlace₂ w b ∧ b - 1 ∈ place L w ^ (n + 1) ∧
    (∃ z, (1 - L.e w) ^ (n + 1) * b = (L.l : O) ^ (n + 1) * z) ∧ ∀ u, u ≠ w → b ∈ place L u ^ (n + 1) := by
  classical
  have hc : IsCoprime (place L w ^ (n + 1)) (∏ u ∈ Finset.univ.erase w, place L u ^ (n + 1)) :=
    IsCoprime.prod_right fun u hu => IsCoprime.pow (coprime_place L (Finset.ne_of_mem_erase hu).symm)
  obtain ⟨i, hi, j, hj, hij⟩ := isCoprime_iff_exists.1 hc
  have h1 : j - 1 ∈ place L w ^ (n + 1) := by
    have : j - 1 = -i := by linear_combination hij
    rw [this]; exact neg_mem hi
  refine ⟨j, ?_, h1, ?_, fun u hu => ?_⟩
  · rw [unitAt_iff_isCoprime_place, isCoprime_iff_exists]
    refine ⟨j, mem_span_singleton_self _, 1 - j, ?_, by ring⟩
    have := Ideal.pow_le_self (I := place L w) (Nat.succ_ne_zero n) h1
    rw [← neg_sub]; exact neg_mem this
  · have h2 : (1 - L.e w) ^ (n + 1) * j ∈ ∏ u, place L u ^ (n + 1) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
      exact mul_mem_mul (pow_mem_pow (e_mem L w) _) hj
    obtain ⟨z, hz⟩ := mem_span_singleton'.1 (prod_pow_le L _ h2)
    exact ⟨z, by rw [← hz]; ring⟩
  · exact Ideal.le_of_dvd (Finset.dvd_prod_of_mem (fun u => place L u ^ (n + 1))
      (Finset.mem_erase.2 ⟨hu, Finset.mem_univ u⟩)) hj
theorem mem_pow {w : W} {n : ℕ} {x : O} (h : x ∈ place L w ^ (n + n + 1)) :
    ∃ a c, x = (L.l : O) ^ n * a + (1 - L.e w) ^ n * c :=
  mem_two.1 (by
    have := pow_le L w n (Ideal.pow_le_pow_right (Nat.le_succ _) h)
    exact this)
theorem exists_inv_mod_pow_of_unitAt {w : W} {b : O} (h : L.IsUnitAtPlace₂ w b) (n : ℕ) :
    ∃ b' a c, b * b' = 1 + (L.l : O) ^ n * a + (1 - L.e w) ^ n * c := by
  have h1 : IsCoprime (span {b}) (place L w ^ (n + n + 1)) := IsCoprime.pow_right ((unitAt_iff_isCoprime_place L w b).1 h)
  obtain ⟨i, hi, j, hj, hij⟩ := isCoprime_iff_exists.1 h1
  obtain ⟨d, rfl⟩ := mem_span_singleton'.1 hi
  obtain ⟨a, c, rfl⟩ := mem_pow L hj
  exact ⟨d, -a, -c, by linear_combination hij⟩
theorem top_of (I : Ideal O) (r : ℕ) (h : (L.l : O) ^ r ∈ I) (hu : ∀ u, ∃ b ∈ I, L.IsUnitAtPlace₂ u b) : (1 : O) ∈ I := by
  have h1 : IsCoprime I (∏ u, place L u ^ r) := IsCoprime.prod_right fun u _ => by
    obtain ⟨b, hb, hU⟩ := hu u
    obtain ⟨i, hi, j, hj, hij⟩ := isCoprime_iff_exists.1 ((unitAt_iff_isCoprime_place L u b).1 hU)
    exact IsCoprime.pow_right (isCoprime_iff_exists.2 ⟨i, (span_singleton_le_iff_mem _).2 hb hi, j, hj, hij⟩)
  obtain ⟨i, hi, j, hj, hij⟩ := isCoprime_iff_exists.1 h1
  rw [← hij]
  exact add_mem hi ((span_singleton_le_iff_mem _).2 h (prod_pow_le L r hj))
theorem ring_clause (w : W) : L.IsUnitAtPlace₂ w 1 ∧ L.IsUnitAtPlace₂ w (L.e w) ∧ (∀ b b', L.IsUnitAtPlace₂ w b → L.IsUnitAtPlace₂ w b' → L.IsUnitAtPlace₂ w (b * b')) ∧
    (∀ b, L.IsUnitAtPlace₂ w b ↔ L.IsUnitAtPlace₂ (L.c w) (star b)) ∧ (∀ b, L.IsUnitAtPlace₂ w b → b ≠ 0) ∧ (∀ n : ℕ, ¬ L.l ∣ n → L.IsUnitAtPlace₂ w n) ∧
    ∀ n : ℕ, ∃ b, L.IsUnitAtPlace₂ w b ∧ (∃ b' b'', b - 1 = (L.l : O) ^ n * b' + (1 - L.e w) ^ n * b'') ∧
      ∀ u, u ≠ w → ∃ b' b'', b = (L.l : O) ^ n * b' + (1 - L.e u) ^ n * b'' := by
  refine ⟨unitAt_one₃ L w, unitAt_idempotent₂ L w, fun _ _ => unitAt_mul₃ L w, unitAt_iff_conj_star L w, fun _ => ne_zero_of_unitAt₂ L w, fun _ => unitAt_natCast_of_not_dvd₂ L w, fun n => ?_⟩
  obtain ⟨b, hU, h1, -, h2⟩ := core L w (n + n)
  exact ⟨b, hU, mem_pow L h1, fun u hu => mem_pow L (h2 u hu)⟩
end MiddleDegreeVanishing.PlacesAboveResidueChar
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.OrderActionQuasiInverse
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.PlacesAboveResidueChar
variable {O : Type} [CommRing O] {R : Type} [CommRing R] {g : ℕ}
theorem act_mul {X : AbS R g} (i : O →+* End X) (a b : O) : End.h (i (a * b)) = Hom.comp (End.h (i a)) (End.h (i b)) := by
  rw [map_mul]; rfl
theorem act_comm {X : AbS R g} (i : O →+* End X) (a b : O) :
    Hom.comp (End.h (i a)) (End.h (i b)) = Hom.comp (End.h (i b)) (End.h (i a)) := by
  rw [← act_mul, ← act_mul, mul_comm]
theorem act_one {X : AbS R g} (i : O →+* End X) : End.h (i 1) = Hom.id X := by rw [map_one]; rfl
theorem act_add {X : AbS R g} (i : O →+* End X) (a b : O) : End.h (i (a + b)) = End.h (i a) + End.h (i b) := by
  rw [map_add]; rfl
theorem act_zero {X : AbS R g} (i : O →+* End X) : End.h (i 0) = 0 := by rw [map_zero]; rfl
theorem act_nat {X : AbS R g} (i : O →+* End X) (n : ℕ) : End.h (i (n : O)) = n • Hom.id X := by
  rw [map_natCast, ← nsmul_one]; rfl
theorem pt_mul {X : AbS R g} (i : O →+* End X) (a b : O) {S : SmallScheme₄} {t : S ⟶ Sp R} (x : X.Pt t) :
    orderActionOnPoints i (a * b) x = orderActionOnPoints i a (orderActionOnPoints i b x) := by
  simp only [orderActionOnPoints]; rw [act_mul, Hom.comp_app]
theorem pt_add {X : AbS R g} (i : O →+* End X) (a b : O) {S : SmallScheme₄} {t : S ⟶ Sp R} (x : X.Pt t) :
    orderActionOnPoints i (a + b) x = orderActionOnPoints i a x + orderActionOnPoints i b x := by
  simp only [orderActionOnPoints]; rw [act_add, Hom.add_app]
theorem pt_one {X : AbS R g} (i : O →+* End X) {S : SmallScheme₄} {t : S ⟶ Sp R} (x : X.Pt t) : orderActionOnPoints i 1 x = x := by
  simp only [orderActionOnPoints]; rw [act_one]; exact Subtype.ext (Category.comp_id _)
theorem pt_nat {X : AbS R g} (i : O →+* End X) (n : ℕ) {S : SmallScheme₄} {t : S ⟶ Sp R} (x : X.Pt t) :
    orderActionOnPoints i (n : O) x = n • x := by
  induction n with
  | zero => 
    have : (((0 : ℕ) : O)) = 0 := Nat.cast_zero
    rw [this, zero_nsmul]; simp only [orderActionOnPoints]; rw [act_zero]
    exact Hom.app_zero _ _
  | succ n ih => rw [Nat.cast_succ, pt_add, pt_one, ih, succ_nsmul]
theorem pt_kill {X : AbS R g} (i : O →+* End X) (c : O) (N : ℕ) {S : SmallScheme₄} {t : S ⟶ Sp R} (x : X.Pt t)
    (h : N • x = 0) : orderActionOnPoints i (c * N) x = 0 := by
  rw [pt_mul, pt_nat, h]; exact map_zero _
theorem cancel {X Y : AbS R g} {g'' : ℕ} {Z : AbS R g''} [IsNoetherianRing R] {f : Hom X Y} (hf : HasQuasiInverse f) {ρ ρ' : Hom Y Z}
    (h : Hom.comp ρ f = Hom.comp ρ' f) : ρ = ρ' := by
  obtain ⟨ψ, n, hn, hψ⟩ := hf
  have hi := (isogOf_holds R g X Y f ψ n hn hψ).1
  refine (factor_holds R g g g'' X Y Z f (Hom.comp ρ f) hi fun T _ _ x hx => ?_).unique rfl h.symm
  rw [Hom.comp_app, hx, map_zero]
theorem quasiInverse_nsmul_id {X : AbS R g} {n : ℕ} (hn : 0 < n) : HasQuasiInverse (n • Hom.id X) :=
  ⟨Hom.id X, n, hn, Hom.id_comp _⟩
theorem tors_free {g'' : ℕ} {Y : AbS R g} {Z : AbS R g''} [IsNoetherianRing R] {ρ ρ' : Hom Y Z} {n : ℕ} (hn : 0 < n)
    (h : n • ρ = n • ρ') : ρ = ρ' :=
  cancel (quasiInverse_nsmul_id hn) (by rw [Hom.comp_nsmul_id, Hom.comp_nsmul_id, h])
section
variable {W : Type} [Fintype W] [StarRing O] (L : SplitPlaceIdempotents₂ O W) [IsNoetherianRing R]
theorem lin_cancel {X Y Z : AbelianSchemeWithAction₂ O R g} {f : Hom X.X Y.X} {ρ : Hom Y.X Z.X} (hf : IsLinearWithQuasiInverse f)
    (h : IsOrderLinearHom X.i Z.i (Hom.comp ρ f)) : IsOrderLinearHom Y.i Z.i ρ := fun b => cancel hf.2 (by
  rw [Hom.comp_assoc, ← hf.1 b, ← Hom.comp_assoc, h b, Hom.comp_assoc])
theorem q_cancel {X Y Z : AbelianSchemeWithAction₂ O R g} {f : Hom X.X Y.X} {ρ : Hom Y.X Z.X} (hf : IsLinearWithQuasiInverse f)
    (h : IsLinearWithQuasiInverse (Hom.comp ρ f)) : IsLinearWithQuasiInverse ρ := by
  refine ⟨lin_cancel hf h.1, ?_⟩
  obtain ⟨ψ, n, hn, hψ⟩ := h.2
  refine ⟨Hom.comp f ψ, n, hn, cancel hf.2 ?_⟩
  rw [Hom.comp_assoc, Hom.comp_assoc, hψ, Hom.comp_nsmul_id, Hom.nsmul_id_comp]
theorem q_comp {X Y Z : AbelianSchemeWithAction₂ O R g} {f : Hom X.X Y.X} {f' : Hom Y.X Z.X} (hf : IsLinearWithQuasiInverse f) (hf' : IsLinearWithQuasiInverse f') :
    IsLinearWithQuasiInverse (Hom.comp f' f) := by
  obtain ⟨l, ψ, n, hn, hψ⟩ := hf
  obtain ⟨l', ψ', n', hn', hψ'⟩ := hf'
  refine ⟨fun b => ?_, Hom.comp ψ ψ', n * n', Nat.mul_pos hn hn', ?_⟩
  · rw [Hom.comp_assoc, l b, ← Hom.comp_assoc, l' b, Hom.comp_assoc]
  · rw [Hom.comp_assoc, ← Hom.comp_assoc ψ', hψ', Hom.nsmul_id_comp, Hom.comp_nsmul, hψ, smul_smul, mul_comm]
theorem q_flip {X Y : AbelianSchemeWithAction₂ O R g} {f : Hom X.X Y.X} {f' : Hom Y.X X.X} {n : ℕ} (hn : 0 < n) (hl : IsOrderLinearHom X.i Y.i f)
    (h : Hom.comp f' f = n • Hom.id X.X) : IsLinearWithQuasiInverse f' ∧ Hom.comp f f' = n • Hom.id Y.X := by
  have h2 := (isogOf_holds R g X.X Y.X f f' n hn h).2
  refine ⟨⟨fun b => cancel (f := f) ⟨f', n, hn, h⟩ ?_, f, n, hn, h2⟩, h2⟩
  rw [Hom.comp_assoc, ← hl b, ← Hom.comp_assoc, h, Hom.comp_assoc, h, Hom.nsmul_id_comp, Hom.comp_nsmul_id]
theorem q_act [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (X : AbelianSchemeWithAction₂ O R g) {b : O} (hb : b ≠ 0) :
    IsLinearWithQuasiInverse (X := X) (Y := X) (End.h (X.i b)) := by
  obtain ⟨β, N, hN, h⟩ := Md.ex_mul hb
  exact ⟨fun a => act_comm _ _ _, End.h (X.i β), N, hN, by rw [← act_mul, h, act_nat]⟩
theorem kernelAt_le_of_dividesAt₂ {w : W} {X Y₁ Y₂ : AbelianSchemeWithAction₂ O R g} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} (hl : IsOrderLinearHom X.i Y₂.i f₂)
    (h : L.DividesAtPlace₂ w f₁ f₂) : (L.KernelAtPlace₂ w f₁).le (L.KernelAtPlace₂ w f₂) := by
  rintro T _ _ x ⟨h1, hP⟩
  refine ⟨?_, hP⟩
  obtain ⟨b, ρ, hU, he⟩ := h
  obtain ⟨n, hn, hp⟩ := hP
  obtain ⟨b', a, c, hb⟩ := exists_inv_mod_pow_of_unitAt L hU n
  have h2 : orderActionOnPoints X.i (b' * b) x = x := by
    rw [mul_comm b' b, hb, pt_add, pt_add, pt_one, mul_comm _ a, ← Nat.cast_pow, pt_kill _ _ _ _ hn, mul_comm _ c,
      pt_mul _ c, hp]
    simp only [add_zero]; exact (add_eq_left).2 (map_zero _)
  have h3 : Hom.app f₂ _ (orderActionOnPoints X.i b x) = 0 := by
    have := congrArg (fun φ => Hom.app φ _ x) he
    simp only [Hom.comp_app] at this
    rw [this, h1]; exact map_zero _
  rw [← h2, pt_mul]
  have := congrArg (fun φ => Hom.app φ _ (orderActionOnPoints X.i b x)) (hl b')
  simp only [Hom.comp_app] at this
  rw [this, h3]; exact map_zero _
theorem dividesAt_of_kernelAt_le₂ {w : W} {X Y₁ Y₂ : AbelianSchemeWithAction₂ O R g} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} (hq : IsLinearWithQuasiInverse f₁)
    (h : (L.KernelAtPlace₂ w f₁).le (L.KernelAtPlace₂ w f₂)) : L.DividesAtPlace₂ w f₁ f₂ := by
  obtain ⟨lin, ψ, N, hN, hψ⟩ := hq
  obtain ⟨n, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN.ne' L.l L.prime.ne_one
  obtain ⟨b₀, hU, -, ⟨z, hz⟩, -⟩ := core L w n
  have hi := (isogOf_holds R g X.X Y₁.X f₁ ψ _ hN hψ).1
  obtain ⟨ρ, hρ, -⟩ := factor_holds R g g g X.X Y₁.X Y₂.X f₁ (Hom.comp f₂ (End.h (X.i (b₀ * m)))) hi fun T _ _ x hx => by
    have hk : (L.l ^ n * m) • x = 0 := by
      have := congrArg (fun φ => Hom.app φ _ x) hψ
      simp only [Hom.comp_app] at this
      rw [hx, map_zero] at this
      refine Eq.trans ?_ this.symm
      rw [Hom.app_nsmul]; exact congrArg _ (Subtype.ext (Category.comp_id _)).symm
    rw [Hom.comp_app]
    refine (h T _ ⟨?_, n + 1, ?_, ?_⟩).1
    · have := congrArg (fun φ => Hom.app φ _ x) (lin (b₀ * m))
      simp only [Hom.comp_app] at this
      rw [this, hx]; exact map_zero _
    · rw [← pt_nat X.i, ← pt_mul]
      have : (((L.l ^ (n + 1) : ℕ) : O)) * (b₀ * m) = (L.l * b₀) * ((L.l ^ n * m : ℕ) : O) := by push_cast; ring
      rw [this]; exact pt_kill _ _ _ _ hk
    · rw [← pt_mul]
      have : (1 - L.e w) ^ (n + 1) * (b₀ * m) = (L.l * z) * ((L.l ^ n * m : ℕ) : O) := by
        rw [← mul_assoc, hz]; push_cast; ring
      rw [this]; exact pt_kill _ _ _ _ hk
  exact ⟨b₀ * m, ρ, unitAt_mul₃ L w hU (unitAt_natCast_of_not_dvd₂ L w hm), hρ.symm⟩
theorem dividesAt_comp_right₂ {u : W} {X Y Y₁ Y₂ : AbelianSchemeWithAction₂ O R g} {f : Hom X.X Y.X} {g₁ : Hom Y.X Y₁.X} {g₂ : Hom Y.X Y₂.X} (hf : IsOrderLinearHom X.i Y.i f)
    (h : L.DividesAtPlace₂ u g₁ g₂) : L.DividesAtPlace₂ u (Hom.comp g₁ f) (Hom.comp g₂ f) := by
  obtain ⟨b, ρ, hU, he⟩ := h
  refine ⟨b, ρ, hU, ?_⟩
  rw [Hom.comp_assoc, hf b, ← Hom.comp_assoc, he, Hom.comp_assoc]
theorem dividesAt_comp_right_iff₂ {u : W} {X Y Y₁ Y₂ : AbelianSchemeWithAction₂ O R g} {f : Hom X.X Y.X} {g₁ : Hom Y.X Y₁.X} {g₂ : Hom Y.X Y₂.X} (hf : IsLinearWithQuasiInverse f) :
    L.DividesAtPlace₂ u (Hom.comp g₁ f) (Hom.comp g₂ f) ↔ L.DividesAtPlace₂ u g₁ g₂ := by
  refine ⟨?_, dividesAt_comp_right₂ L hf.1⟩
  rintro ⟨b, ρ, hU, he⟩
  refine ⟨b, ρ, hU, cancel hf.2 ?_⟩
  rw [Hom.comp_assoc, ← hf.1 b, ← Hom.comp_assoc, he, Hom.comp_assoc]
theorem dividesAt_nsmul_iff₂ {u : W} {X Y₁ Y₂ : AbelianSchemeWithAction₂ O R g} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} {n : ℕ} (hn : 0 < n) :
    L.DividesAtPlace₂ u (n • f₁) (n • f₂) ↔ L.DividesAtPlace₂ u f₁ f₂ := by
  constructor
  · rintro ⟨b, ρ, hU, he⟩
    refine ⟨b, ρ, hU, tors_free hn ?_⟩
    rw [Hom.comp_nsmul, Hom.nsmul_comp] at he
    exact he
  · rintro ⟨b, ρ, hU, he⟩
    exact ⟨b, ρ, hU, by rw [Hom.comp_nsmul, Hom.nsmul_comp, he]⟩
theorem dividesAt_trans₃ {u : W} {X Y₁ Y₂ Y₃ : AbelianSchemeWithAction₂ O R g} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} {f₃ : Hom X.X Y₃.X}
    (h : L.DividesAtPlace₂ u f₁ f₂) (h' : L.DividesAtPlace₂ u f₂ f₃) : L.DividesAtPlace₂ u f₁ f₃ := by
  obtain ⟨b, ρ, hU, he⟩ := h
  obtain ⟨b', ρ', hU', he'⟩ := h'
  refine ⟨b' * b, Hom.comp ρ' ρ, unitAt_mul₃ L u hU' hU, ?_⟩
  rw [act_mul, ← Hom.comp_assoc, he', Hom.comp_assoc, he, Hom.comp_assoc]
theorem dividesAt_refl₂ (u : W) {X Y : AbelianSchemeWithAction₂ O R g} (f : Hom X.X Y.X) : L.DividesAtPlace₂ u f f :=
  ⟨1, Hom.id _, unitAt_one₃ L u, by rw [act_one, Hom.comp_id, Hom.id_comp]⟩
theorem factor_all {X Y₁ Y₂ : AbelianSchemeWithAction₂ O R g} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} (hl : IsOrderLinearHom X.i Y₁.i f₁) {r : ℕ}
    {f' : Hom Y₁.X X.X} (h : Hom.comp f' f₁ = L.mul X r) (hd : ∀ u, L.DividesAtPlace₂ u f₁ f₂) : ∃ ρ, Hom.comp ρ f₁ = f₂ := by
  let I : Ideal O :=
    { carrier := {b | ∃ ρ, Hom.comp f₂ (End.h (X.i b)) = Hom.comp ρ f₁}
      zero_mem' := ⟨0, by rw [act_zero, Hom.comp_zero, Hom.zero_comp]⟩
      add_mem' := by
        rintro a b ⟨ρ, h1⟩ ⟨ρ', h2⟩
        exact ⟨ρ + ρ', by rw [act_add, Hom.comp_add, Hom.add_comp, h1, h2]⟩
      smul_mem' := by
        rintro c b ⟨ρ, h1⟩
        refine ⟨Hom.comp ρ (End.h (Y₁.i c)), ?_⟩
        rw [smul_eq_mul, mul_comm, act_mul, ← Hom.comp_assoc, h1, Hom.comp_assoc, hl c, Hom.comp_assoc] }
  have h1 : (1 : O) ∈ I := top_of L I r ⟨Hom.comp f₂ f', by
      rw [← Nat.cast_pow, act_nat, Hom.comp_assoc, h]⟩ fun u => by
    obtain ⟨b, ρ, hU, he⟩ := hd u
    exact ⟨b, ⟨ρ, he⟩, hU⟩
  obtain ⟨ρ, hρ⟩ := h1
  exact ⟨ρ, by rw [← hρ, act_one, Hom.comp_id]⟩
end
end MiddleDegreeVanishing.OrderActionQuasiInverse
namespace MiddleDegreeVanishing
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.PlacesAboveResidueChar MiddleDegreeVanishing.OrderActionQuasiInverse
theorem divisibilityAtPlaceCalculus_holds₂ : DivisibilityAtPlaceCalculus := by
  intro O _ _ _ _ _ W _ L g R _ _
  have hl : 0 < L.l := L.prime.pos
  refine ⟨ring_clause L, fun X b hb => q_act X hb, fun X Y Z f f' => q_comp, fun X Y f f' n hn hf h => q_flip hn hf h,
    fun X Y Z f ρ ρ' hf => ⟨cancel hf.2, lin_cancel hf, q_cancel hf, fun n hn h => tors_free hn h⟩,
    fun w X Y₁ Y₂ f₁ f₂ hq hl₂ => ⟨⟨kernelAt_le_of_dividesAt₂ L hl₂, dividesAt_of_kernelAt_le₂ L hq⟩, fun Z h hh => dividesAt_comp_right_iff₂ L hh,
      fun r => dividesAt_nsmul_iff₂ L (pow_pos hl r), fun r f' he hd => factor_all L hq.1 he hd⟩⟩
end MiddleDegreeVanishing
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.IsogenyAtPlaceCancellation
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.PlacesAboveResidueChar MiddleDegreeVanishing.OrderActionQuasiInverse
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] (L : SplitPlaceIdempotents₂ O W) {R : Type} [CommRing R]
  [IsNoetherianRing R] {g : ℕ} {w : W} {X Y Z : AbelianSchemeWithAction₂ O R g} {c : Cl.Pic X.X.A} {c' : Cl.Pic Y.X.A} {c'' : Cl.Pic Z.X.A}
theorem l_pos : 0 < L.l := L.prime.pos
theorem mul_lin (X : AbelianSchemeWithAction₂ O R g) (r : ℕ) : IsOrderLinearHom X.i X.i (L.mul X r) := fun b => by
  rw [Hom.nsmul_id_comp, Hom.comp_nsmul_id]
theorem smul_lin {f : Hom X.X Y.X} (hf : IsOrderLinearHom X.i Y.i f) (n : ℕ) : IsOrderLinearHom X.i Y.i (n • f) := fun b => by
  rw [Hom.nsmul_comp, Hom.comp_nsmul, hf b]
theorem mul_add' (X : AbelianSchemeWithAction₂ O R g) (s r : ℕ) : L.mul X (s + r) = L.l ^ s • L.mul X r := by
  simp only [SplitPlaceIdempotents₂.mul, pow_add, mul_smul]
theorem mul_eq (X : AbelianSchemeWithAction₂ O R g) {a b d : ℕ} (h : a + b = d) : L.l ^ a • L.mul X b = L.mul X d := by
  rw [← h, mul_add']
theorem mul_mul' (X : AbelianSchemeWithAction₂ O R g) (r s : ℕ) : Hom.comp (L.mul X r) (L.mul X s) = L.mul X (r + s) := by
  rw [Hom.nsmul_id_comp, mul_add']
theorem two_mul' (X : AbelianSchemeWithAction₂ O R g) (r : ℕ) : L.mul X (2 * r) = L.mul X (r + r) := by rw [two_mul]
theorem mult_nsmul {f : Hom X.X Y.X} {m : ℕ} (h : Mult c c' f m) (n : ℕ) : Mult c c' (n • f) (n ^ 2 * m) := by
  intro T s x y
  rw [Hom.app_nsmul, Hom.app_nsmul, Cl.bil_nsmul_left, Cl.bil_nsmul_right, h, smul_smul, smul_smul]
  congr 1; ring
theorem mult_comp {f : Hom X.X Y.X} {f' : Hom Y.X Z.X} {m n : ℕ} (h : Mult c c' f m) (h' : Mult c' c'' f' n) :
    Mult c c'' (Hom.comp f' f) (n * m) := by
  intro T s x y
  rw [Hom.comp_app, Hom.comp_app, h', h, smul_smul]
theorem mult_mul (X : AbelianSchemeWithAction₂ O R g) (c : Cl.Pic X.X.A) (r : ℕ) : Mult c c (L.mul X r) (L.l ^ (2 * r)) := by
  intro T s x y
  rw [Hom.app_nsmul_id, Hom.app_nsmul_id, Cl.bil_nsmul_left, Cl.bil_nsmul_right, smul_smul]
  congr 1; ring
theorem isogenyAt_mul₂ (X : AbelianSchemeWithAction₂ O R g) (c : Cl.Pic X.X.A) (r : ℕ) : L.AtW w r c c (L.mul X r) :=
  ⟨mul_lin L X r, ⟨L.mul X r, by rw [mul_mul', two_mul']⟩, mult_mul L X c r,
    fun u _ _ => ⟨dividesAt_refl₂ L u _, dividesAt_refl₂ L u _⟩⟩
variable {L}
theorem quasiInverse_of_isogenyAtPlace {r : ℕ} {f : Hom X.X Y.X} (h : L.AtW w r c c' f) : IsLinearWithQuasiInverse f := by
  obtain ⟨f', e⟩ := h.qi
  exact ⟨h.lin, f', _, pow_pos (l_pos L) _, e⟩
theorem atPlace_conj {r : ℕ} {f : Hom X.X Y.X} (h : L.AtW w r c c' f) : L.AtW (L.c w) r c c' f :=
  ⟨h.lin, h.qi, h.mult, fun u h1 h2 => h.off u (by rwa [L.cc] at h2) h1⟩
theorem isogenyAt_pow_smul₂ {r : ℕ} {f : Hom X.X Y.X} (h : L.AtW w r c c' f) (s : ℕ) : L.AtW w (s + r) c c' (L.l ^ s • f) := by
  obtain ⟨f', e⟩ := h.qi
  refine ⟨smul_lin h.lin _, ⟨L.l ^ s • f', ?_⟩, ?_, fun u h1 h2 => ?_⟩
  · rw [Hom.nsmul_comp, Hom.comp_nsmul, e, smul_smul, ← pow_add]; exact mul_eq L X (by omega)
  · have := mult_nsmul h.mult (L.l ^ s)
    have e2 : L.l ^ (2 * (s + r)) = (L.l ^ s) ^ 2 * L.l ^ (2 * r) := by ring
    rwa [e2]
  · have := h.off u h1 h2
    rw [mul_add']
    exact ⟨(dividesAt_nsmul_iff₂ L (pow_pos (l_pos L) _)).2 this.1, (dividesAt_nsmul_iff₂ L (pow_pos (l_pos L) _)).2 this.2⟩
theorem isogenyAt_comp₂ {r s : ℕ} {f : Hom X.X Y.X} {f' : Hom Y.X Z.X} (h : L.AtW w r c c' f) (h' : L.AtW w s c' c'' f') :
    L.AtW w (r + s) c c'' (Hom.comp f' f) := by
  obtain ⟨k, e⟩ := h.qi
  obtain ⟨k', e'⟩ := h'.qi
  have lp := pow_pos (l_pos L) s
  refine ⟨fun b => ?_, ⟨Hom.comp k k', ?_⟩, ?_, fun u h1 h2 => ?_⟩
  · rw [Hom.comp_assoc, h.lin b, ← Hom.comp_assoc, h'.lin b, Hom.comp_assoc]
  · rw [Hom.comp_assoc, ← Hom.comp_assoc k', e', Hom.nsmul_id_comp, Hom.comp_nsmul, e]
    exact mul_eq L X (by omega)
  · have := mult_comp h.mult h'.mult
    have e2 : L.l ^ (2 * (r + s)) = L.l ^ (2 * s) * L.l ^ (2 * r) := by ring
    rwa [e2]
  · have a := h.off u h1 h2
    have b := h'.off u h1 h2
    have t1 := dividesAt_comp_right₂ L h.lin b.1
    have t2 := dividesAt_comp_right₂ L h.lin b.2
    rw [Hom.nsmul_id_comp] at t1 t2
    rw [add_comm r s, mul_add']
    exact ⟨dividesAt_trans₃ L t1 ((dividesAt_nsmul_iff₂ L lp).2 a.1), dividesAt_trans₃ L ((dividesAt_nsmul_iff₂ L lp).2 a.2) t2⟩
theorem isogenyAt_of_comp_eq_mul (hA : AdjCalc) {r : ℕ} {f : Hom X.X Y.X} {f' : Hom Y.X X.X} (h : L.AtW w r c c' f)
    (e : Hom.comp f' f = L.mul X (2 * r)) : L.AtW w r c' c f' := by
  have lp := pow_pos (l_pos L) (2 * r)
  obtain ⟨hq, e'⟩ := q_flip lp h.lin e
  refine ⟨hq.1, ⟨f, e'⟩, ((hA R g X.X Y.X c c').1 f f' _ lp h.mult e).2, fun u h1 h2 => ?_⟩
  obtain ⟨⟨b, ρ, hU, he⟩, ⟨b', σ, hU', he'⟩⟩ := h.off u h1 h2
  have hr := pow_pos (l_pos L) r
  refine ⟨⟨b', σ, hU', cancel (quasiInverse_of_isogenyAtPlace h).2 ?_⟩, ⟨b, ρ, hU, cancel (quasiInverse_of_isogenyAtPlace h).2 ?_⟩⟩
  · rw [Hom.comp_assoc, Hom.comp_assoc, ← h.lin b', he', e, Hom.comp_nsmul_id, Hom.nsmul_id_comp, Hom.comp_nsmul_id, two_mul, pow_add, mul_smul]
  · rw [Hom.comp_assoc, Hom.comp_assoc, ← h.lin b, ← Hom.comp_assoc, e, Hom.nsmul_id_comp, Hom.nsmul_id_comp,
      Hom.comp_nsmul, ← he, Hom.nsmul_id_comp, two_mul, pow_add, mul_smul]
theorem cop_pow {t : ℕ} (ht : ¬ L.l ∣ t) (n : ℕ) : Nat.Coprime t (L.l ^ n) :=
  Nat.Coprime.pow_right n ((Nat.Prime.coprime_iff_not_dvd L.prime).2 ht).symm
theorem isogenyAt_cancel (hA : AdjCalc) {r s t : ℕ} {f : Hom X.X Y.X} {f' : Hom Y.X Z.X} (h : L.AtW w r c c' f) (ht : ¬ L.l ∣ t)
    (hP : IsPol Y c' t) (h2 : L.AtW w (r + s) c c'' (Hom.comp f' f)) : L.AtW w s c' c'' f' := by
  have hq := quasiInverse_of_isogenyAtPlace h
  have hq2 := quasiInverse_of_isogenyAtPlace h2
  have hM := pow_pos (l_pos L) (2 * r)
  have hS := pow_pos (l_pos L) (2 * (r + s))
  have lp := pow_pos (l_pos L) s
  obtain ⟨k₁, e₁⟩ := h.qi
  obtain ⟨k₂, e₂⟩ := h2.qi
  have em : L.l ^ (2 * r) * L.l ^ (2 * s) = L.l ^ (2 * (r + s)) := by ring
  have hmul : Mult c' c'' f' (L.l ^ (2 * s)) := (hA R g X.X Y.X c c').2.2.1 Z.X c'' f k₁ f' _ _ _ hM hM e₁ h.mult (by rw [em]; exact h2.mult)
  have hlin := lin_cancel hq h2.lin
  have a₁ := (hA R g X.X Y.X c c').1 f k₁ _ hM h.mult e₁
  have a₂ := (hA R g X.X Z.X c c'').1 _ k₂ _ hS h2.mult e₂
  have fl₁ := (q_flip hM h.lin e₁).2
  have fl₂ := (q_flip hS h2.lin e₂).2
  have a₃ := (hA R g Z.X X.X c'' c).1 k₂ _ _ hS a₂.2 fl₂
  have hadj : Adj c'' c' (Hom.comp f k₂) (L.l ^ (2 * r) • f') := by
    intro T σ z y
    have e3 : Hom.app f σ (Hom.app k₁ σ y) = L.l ^ (2 * r) • y := by
      rw [← Hom.comp_app, fl₁, Hom.app_nsmul_id]
    rw [Hom.comp_app, a₁.1, a₃.1, Hom.comp_app, e3, map_nsmul, Hom.app_nsmul]
  obtain ⟨k, hk⟩ := (hA R g Z.X Y.X c'' c').2.2.2 O Y.i t _ _ _ f' hP hM (cop_pow ht _) hadj rfl
  have e4 : Hom.comp (Hom.comp f k₂) f' = L.l ^ (2 * (r + s)) • Hom.id Y.X := cancel hq.2 (by
    rw [Hom.comp_assoc, Hom.comp_assoc, e₂, Hom.comp_nsmul_id, Hom.nsmul_id_comp])
  refine ⟨hlin, ⟨k, tors_free hM ?_⟩, hmul, fun u h1 h3 => ?_⟩
  · rw [← Hom.nsmul_comp, ← hk, e4, ← em, mul_smul]
  · have a := h.off u h1 h3
    have b := h2.off u h1 h3
    rw [add_comm r s, mul_add'] at b
    have hp := dividesAt_nsmul_iff₂ L (f₁ := f) (f₂ := L.mul X r) (u := u) lp
    have hp' := dividesAt_nsmul_iff₂ L (f₁ := L.mul X r) (f₂ := f) (u := u) lp
    refine ⟨(dividesAt_comp_right_iff₂ L hq).1 ?_, (dividesAt_comp_right_iff₂ L hq).1 ?_⟩
    · rw [Hom.nsmul_id_comp]; exact dividesAt_trans₃ L b.1 (hp'.2 a.2)
    · rw [Hom.nsmul_id_comp]; exact dividesAt_trans₃ L (hp.2 a.1) b.2
theorem isogenyAt_of_pow_smul₂ (hA : AdjCalc) {s t d : ℕ} {f₀ : Hom X.X Y.X} (ht : ¬ L.l ∣ t) (hP : IsPol X c t)
    (h : L.AtW w (s + d) c c' (L.l ^ s • f₀)) : L.AtW w d c c' f₀ := by
  have lp := pow_pos (l_pos L) s
  have hM := pow_pos (l_pos L) (2 * (s + d))
  obtain ⟨k, e⟩ := h.qi
  have a₁ := (hA R g X.X Y.X c c').1 _ k _ hM h.mult e
  have fl := (q_flip hM h.lin e).2
  have a₂ := (hA R g Y.X X.X c' c).1 k _ _ hM a₁.2 fl
  obtain ⟨k₀, hk⟩ := (hA R g Y.X X.X c' c).2.2.2 O X.i t _ _ _ f₀ hP lp (cop_pow ht _) a₂.1 rfl
  refine ⟨fun b => tors_free lp ?_, ⟨k₀, tors_free lp (tors_free lp ?_)⟩, ?_, fun u h1 h2 => ?_⟩
  · have := h.lin b
    rwa [Hom.nsmul_comp, Hom.comp_nsmul] at this
  · rw [hk, Hom.nsmul_comp, Hom.comp_nsmul] at e
    rw [e]
    simp only [SplitPlaceIdempotents₂.mul, smul_smul, ← pow_add]
    congr 2; omega
  · refine (hA R g X.X Y.X c c').2.1 f₀ _ _ lp ?_
    have e2 : (L.l ^ s) ^ 2 * L.l ^ (2 * d) = L.l ^ (2 * (s + d)) := by ring
    rw [e2]; exact h.mult
  · have a := h.off u h1 h2
    rw [mul_add'] at a
    exact ⟨(dividesAt_nsmul_iff₂ L lp).1 a.1, (dividesAt_nsmul_iff₂ L lp).1 a.2⟩
end MiddleDegreeVanishing.IsogenyAtPlaceCancellation
namespace MiddleDegreeVanishing
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.IsogenyAtPlaceCancellation
theorem isogenyAtCalculus_of_adjointCalculus (hA : AdjCalc) : AtCalc := by
  intro O _ _ _ _ _ W _ L g R _ _ w X Y Z c c' c''
  refine ⟨isogenyAt_mul₂ L X c, fun r f h => ⟨quasiInverse_of_isogenyAtPlace h, atPlace_conj h, isogenyAt_pow_smul₂ h, fun s f' => isogenyAt_comp₂ h,
    fun s t f' ht hP => isogenyAt_cancel hA h ht hP, fun f' => isogenyAt_of_comp_eq_mul hA h, fun s t f₀ ht hP he hs => ?_⟩⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [Nat.add_sub_cancel_left]
  subst he
  exact isogenyAt_of_pow_smul₂ hA ht hP h
end MiddleDegreeVanishing
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.IsogenyDegreeFrobenius
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.PlacesAboveResidueChar MiddleDegreeVanishing.OrderActionQuasiInverse
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents₂ O W) {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]
theorem lin_mul {R : Type} [CommRing R] (X : AbelianSchemeWithAction₂ O R g) (r : ℕ) : IsOrderLinearHom X.i X.i (L.mul X r) := fun b => by
  unfold SplitPlaceIdempotents₂.mul; rw [Hom.nsmul_id_comp, Hom.comp_nsmul_id]
theorem q_mul {R : Type} [CommRing R] (X : AbelianSchemeWithAction₂ O R g) (r : ℕ) : IsLinearWithQuasiInverse (L.mul X r) :=
  ⟨lin_mul L X r, quasiInverse_nsmul_id (pow_pos L.prime.pos r)⟩
theorem mul_comp {R : Type} [CommRing R] (X : AbelianSchemeWithAction₂ O R g) (a b : ℕ) :
    Hom.comp (L.mul X a) (L.mul X b) = L.mul X (b + a) := by
  unfold SplitPlaceIdempotents₂.mul; rw [Hom.comp_nsmul_id, smul_smul, pow_add]
theorem mul_left {R : Type} [CommRing R] {X Y : AbelianSchemeWithAction₂ O R g} (f : Hom X.X Y.X) (r : ℕ) :
    Hom.comp (L.mul Y r) f = Hom.comp f (L.mul X r) := by
  unfold SplitPlaceIdempotents₂.mul; rw [Hom.nsmul_id_comp, Hom.comp_nsmul_id]
variable (K : LocalIsogenyCalculus₂)
include K
theorem exists_degreeAt_field (w : W) {X Y : AbelianSchemeWithAction₂ O κ g} (f : Hom X.X Y.X) (hf : IsLinearWithQuasiInverse f) : ∃ d, L.HasDegreeAtPlace w f d :=
  (K.dg O W L g κ w X Y X f hf).1
theorem degreeAt_unique_field (w : W) {X Y : AbelianSchemeWithAction₂ O κ g} {f : Hom X.X Y.X} (hf : IsLinearWithQuasiInverse f) {d d' : ℕ} (h : L.HasDegreeAtPlace w f d)
    (h' : L.HasDegreeAtPlace w f d') : d = d' := (K.dg O W L g κ w X Y X f hf).2.1 d d' h h'
theorem degreeAt_comp_field (w : W) {X Y Z : AbelianSchemeWithAction₂ O κ g} {f : Hom X.X Y.X} {f' : Hom Y.X Z.X} (hf : IsLinearWithQuasiInverse f) (hf' : IsLinearWithQuasiInverse f')
    {d d' : ℕ} (h : L.HasDegreeAtPlace w f d) (h' : L.HasDegreeAtPlace w f' d') : L.HasDegreeAtPlace w (Hom.comp f' f) (d + d') :=
  (K.dg O W L g κ w X Y Z f hf).2.2.1 f' d d' hf' h h'
theorem degreeAt_id₂ (w : W) (X : AbelianSchemeWithAction₂ O κ g) : L.HasDegreeAtPlace w (Hom.id X.X) 0 := by
  have hq : IsLinearWithQuasiInverse (Hom.id X.X) := by simpa [SplitPlaceIdempotents₂.mul] using q_mul L X 0
  exact ((K.dg O W L g κ w X X X _ hq).2.2.2.2.1).2 (dividesAt_refl₂ L w _)
theorem degreeAt_add_eq_of_comm_square (w : W) {X Y Y' Z : AbelianSchemeWithAction₂ O κ g} {p : Hom X.X Y.X} {q : Hom Y.X Z.X} {r : Hom X.X Y'.X}
    {s : Hom Y'.X Z.X} (hp : IsLinearWithQuasiInverse p) (hq : IsLinearWithQuasiInverse q) (hr : IsLinearWithQuasiInverse r) (hs : IsLinearWithQuasiInverse s) (he : Hom.comp q p = Hom.comp s r)
    {a b c d : ℕ} (ha : L.HasDegreeAtPlace w p a) (hb : L.HasDegreeAtPlace w q b) (hc : L.HasDegreeAtPlace w r c) (hd : L.HasDegreeAtPlace w s d) : a + b = c + d := by
  have h1 := degreeAt_comp_field L K w hp hq ha hb
  have h2 := degreeAt_comp_field L K w hr hs hc hd
  rw [he] at h1
  exact degreeAt_unique_field L K w (q_comp hr hs) h1 h2
theorem degreeAt_of_mutual_factorisation₂ (w : W) {X Y₁ Y₂ : AbelianSchemeWithAction₂ O κ g} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} (h₁ : IsLinearWithQuasiInverse f₁) (h₂ : IsLinearWithQuasiInverse f₂)
    {θ : Hom Y₁.X Y₂.X} {θ' : Hom Y₂.X Y₁.X} (e : Hom.comp θ f₁ = f₂) (e' : Hom.comp θ' f₂ = f₁) {d : ℕ}
    (hd : L.HasDegreeAtPlace w f₁ d) : L.HasDegreeAtPlace w f₂ d := by
  obtain ⟨d', hd'⟩ := exists_degreeAt_field L K w f₂ h₂
  have a := ((K.dg O W L g κ w X Y₁ Y₂ f₁ h₁).2.2.2.1 f₂ d d' h₂ hd hd'
    ⟨1, θ, unitAt_one₃ L w, by rw [act_one, Hom.comp_id, e]⟩).1
  have b := ((K.dg O W L g κ w X Y₂ Y₁ f₂ h₂).2.2.2.1 f₁ d' d h₁ hd' hd
    ⟨1, θ', unitAt_one₃ L w, by rw [act_one, Hom.comp_id, e']⟩).1
  rwa [le_antisymm a b]
theorem twist_isActionBaseChange {R : Type} [CommRing R] {n : ℕ} {X X' : AbelianSchemeWithAction₂ O R g} (τ : L.FrobeniusTwist₂ n X X') (σ : R →+* R)
    (hσ : ∀ y, σ y = y ^ L.l ^ n) : IsActionBaseChange₂ σ X X' τ.gA := by
  have : σ = τ.σ := RingHom.ext fun y => by rw [hσ, τ.hσ]
  subst this; exact ⟨τ.bc, τ.lin⟩
theorem degreeAt_twist₂ (w : W) {n : ℕ} {X X' Y Y' : AbelianSchemeWithAction₂ O κ g} (τ : L.FrobeniusTwist₂ n X X') (τ' : L.FrobeniusTwist₂ n Y Y') {f : Hom X.X Y.X}
    {f' : Hom X'.X Y'.X} (hm : τ.Map τ' f f') (hf : IsLinearWithQuasiInverse f) {d : ℕ} (hd : L.HasDegreeAtPlace w f d) : IsLinearWithQuasiInverse f' ∧ L.HasDegreeAtPlace w f' d := by
  have H := ((K.bc O W L g κ κ τ.σ).2 X Y X X' Y' X' τ.gA τ'.gA τ.gA ⟨τ.bc, τ.lin⟩ (twist_isActionBaseChange L K τ' τ.σ τ.hσ)
    ⟨τ.bc, τ.lin⟩).2.2 f f' hm
  exact ⟨H.2.1 hf, H.2.2.2.1 w d inferInstance hd⟩
theorem degreeAt_iff_of_comm_square (w : W) {A B C D : AbelianSchemeWithAction₂ O κ g} {p : Hom A.X B.X} {q : Hom B.X D.X} {r : Hom A.X C.X}
    {s : Hom C.X D.X} (hp : IsLinearWithQuasiInverse p) (hq : IsLinearWithQuasiInverse q) (hr : IsLinearWithQuasiInverse r) (hs : IsLinearWithQuasiInverse s) (he : Hom.comp q p = Hom.comp s r)
    {b : ℕ} (hb : L.HasDegreeAtPlace w q b) (hb' : L.HasDegreeAtPlace w r b) (e : ℕ) : L.HasDegreeAtPlace w p e ↔ L.HasDegreeAtPlace w s e := by
  obtain ⟨a, ha⟩ := exists_degreeAt_field L K w p hp
  obtain ⟨c, hc⟩ := exists_degreeAt_field L K w s hs
  have := degreeAt_add_eq_of_comm_square L K w hp hq hr hs he ha hb hb' hc
  have hac : a = c := by omega
  subst hac
  exact ⟨fun h => (degreeAt_unique_field L K w hp ha h) ▸ hc, fun h => (degreeAt_unique_field L K w hs hc h) ▸ ha⟩
theorem rk_of_q (hl : (L.l : κ) = 0) {X Y : AbelianSchemeWithAction₂ O κ g} (f : Hom X.X Y.X) (hf : IsLinearWithQuasiInverse f) (w : W) (e : ℕ) :
    (L.HasDegreeAtPlace w (L.mul X 1) e ↔ L.HasDegreeAtPlace w (L.mul Y 1) e) ∧
    ∀ X' Y' (τ : L.FrobeniusTwist₂ 1 X X') (τ' : L.FrobeniusTwist₂ 1 Y Y'), (L.HasDegreeAtPlace w τ.F e ↔ L.HasDegreeAtPlace w τ'.F e) := by
  obtain ⟨d, hd⟩ := exists_degreeAt_field L K w f hf
  refine ⟨degreeAt_iff_of_comm_square L K w (q_mul L X 1) hf hf (q_mul L Y 1) (mul_left L f 1).symm hd hd e, fun X' Y' τ τ' => ?_⟩
  obtain ⟨f', hm⟩ := (((K.tw O W L g κ hl).2.2 1 X X' τ).2.2.2.2.2.2.2 Y Y' τ').1 f
  have he := ((((K.tw O W L g κ hl).2.2 1 X X' τ).2.2.2.2.2.2.2 Y Y' τ').2.2 f f' hm).1
  obtain ⟨hq', hd'⟩ := degreeAt_twist₂ L K w τ τ' hm hf hd
  exact degreeAt_iff_of_comm_square L K w ((K.tw O W L g κ hl).2.2 1 X X' τ).1 hq' hf ((K.tw O W L g κ hl).2.2 1 Y Y' τ').1
    he.symm hd' hd e
theorem rk_iff (hl : (L.l : κ) = 0) {X Y : AbelianSchemeWithAction₂ O κ g} (f : Hom X.X Y.X) (hf : IsLinearWithQuasiInverse f) : L.HasHeightFourDimensionTwo X ↔ L.HasHeightFourDimensionTwo Y := by
  constructor
  · intro h w
    refine ⟨(rk_of_q L K hl f hf w 4).1.1 (h w).1, fun Y' τ' => ?_⟩
    obtain ⟨X', ⟨τ⟩⟩ := (K.tw O W L g κ hl).1 1 X
    exact ((rk_of_q L K hl f hf w 2).2 X' Y' τ τ').1 ((h w).2 X' τ)
  · intro h w
    refine ⟨(rk_of_q L K hl f hf w 4).1.2 (h w).1, fun X' τ => ?_⟩
    obtain ⟨Y', ⟨τ'⟩⟩ := (K.tw O W L g κ hl).1 1 Y
    exact ((rk_of_q L K hl f hf w 2).2 X' Y' τ τ').2 ((h w).2 Y' τ')
theorem degreeAt_mul_eq_four_mul (w : W) (X : AbelianSchemeWithAction₂ O κ g) (h : L.HasDegreeAtPlace w (L.mul X 1) 4) (n : ℕ) : L.HasDegreeAtPlace w (L.mul X n) (4 * n) := by
  induction n with
  | zero => simpa [SplitPlaceIdempotents₂.mul] using degreeAt_id₂ L K w X
  | succ n ih =>
    have := degreeAt_comp_field L K w (q_mul L X n) (q_mul L X 1) ih h
    rw [mul_comp] at this
    rwa [show 4 * (n + 1) = 4 * n + 4 by ring]
theorem degreeAt_frobenius₂ (hl : (L.l : κ) = 0) (w : W) (n : ℕ) : ∀ (X X' : AbelianSchemeWithAction₂ O κ g) (τ : L.FrobeniusTwist₂ n X X'), L.HasHeightFourDimensionTwo X →
    L.HasDegreeAtPlace w τ.F (2 * n) := by
  induction n with
  | zero =>
    intro X X' τ _
    have hF := ((K.tw O W L g κ hl).2.2 0 X X' τ).1
    have hV := ((K.tw O W L g κ hl).2.2 0 X X' τ).2.1
    obtain ⟨a, ha⟩ := exists_degreeAt_field L K w τ.F hF
    obtain ⟨b, hb⟩ := exists_degreeAt_field L K w τ.V hV
    have h1 := degreeAt_comp_field L K w hF hV ha hb
    rw [τ.VF] at h1
    have h0 : L.HasDegreeAtPlace w (L.mul X 0) 0 := by simpa [SplitPlaceIdempotents₂.mul] using degreeAt_id₂ L K w X
    have := degreeAt_unique_field L K w (q_mul L X 0) h1 h0
    have ha0 : a = 0 := by omega
    simpa [ha0] using ha
  | succ n ih =>
    intro X X'' τ hR
    obtain ⟨X₁, ⟨τn⟩⟩ := (K.tw O W L g κ hl).1 n X
    have hn := ih X X₁ τn hR
    have hq := ((K.tw O W L g κ hl).2.2 n X X₁ τn).1
    have hR₁ := (rk_iff L K hl τn.F hq).1 hR
    obtain ⟨X₂, ⟨τ₁⟩⟩ := (K.tw O W L g κ hl).1 1 X₁
    have h₁ := (hR₁ w).2 X₂ τ₁
    have hq₁ := ((K.tw O W L g κ hl).2.2 1 X₁ X₂ τ₁).1
    obtain ⟨τc, -, hF, -⟩ := ((K.tw O W L g κ hl).2.2 n X X₁ τn).2.2.2.2.2.1 1 X₂ τ₁
    have hc : L.HasDegreeAtPlace w τc.F (2 * n + 2) := by rw [hF]; exact degreeAt_comp_field L K w hq hq₁ hn h₁
    obtain ⟨θ, -, -, -, e, -⟩ := ((K.tw O W L g κ hl).2.2 (n + 1) X X₂ τc).2.2.2.2.1 X'' τ
    obtain ⟨θ', -, -, -, e', -⟩ := ((K.tw O W L g κ hl).2.2 (n + 1) X X'' τ).2.2.2.2.1 X₂ τc
    have := degreeAt_of_mutual_factorisation₂ L K w ((K.tw O W L g κ hl).2.2 (n + 1) X X₂ τc).1 ((K.tw O W L g κ hl).2.2 (n + 1) X X'' τ).1
      e e' hc
    rwa [show 2 * (n + 1) = 2 * n + 2 by ring]
end MiddleDegreeVanishing.IsogenyDegreeFrobenius
namespace MiddleDegreeVanishing
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.OrderActionQuasiInverse MiddleDegreeVanishing.IsogenyDegreeFrobenius
theorem rankCalculus_of_localIsogenyCalculus (K : LocalIsogenyCalculus₂) : RkCalc := by
  intro O _ _ _ _ _ W _ L g κ _ _ hl X
  refine ⟨fun d hm => ⟨fun h w => ⟨hm w, fun X' τ => ?_⟩, fun hR w => ?_⟩, fun hR => ⟨fun Y f hf => ?_, fun Y f hf => ?_,
    fun w n X' τ => ?_⟩⟩
  · have := (K.dz O W L g κ hl w X X' τ d).1; rwa [h w] at this
  · obtain ⟨X', ⟨τ⟩⟩ := (K.tw O W L g κ hl).1 1 X
    exact degreeAt_unique_field L K w ((K.tw O W L g κ hl).2.2 1 X X' τ).1 (K.dz O W L g κ hl w X X' τ d).1 ((hR w).2 X' τ)
  · exact (rk_iff L K hl f hf).1 hR
  · exact (rk_iff L K hl f hf).2 hR
  · have hF := degreeAt_frobenius₂ L K hl w n X X' τ hR
    have hm := degreeAt_mul_eq_four_mul L K w X (hR w).1 n
    refine ⟨hF, ?_, hm⟩
    have hV := ((K.tw O W L g κ hl).2.2 n X X' τ).2.1
    obtain ⟨b, hb⟩ := exists_degreeAt_field L K w τ.V hV
    have h1 := degreeAt_comp_field L K w ((K.tw O W L g κ hl).2.2 n X X' τ).1 hV hF hb
    rw [τ.VF] at h1
    have := degreeAt_unique_field L K w (q_mul L X n) h1 hm
    have hb' : b = 2 * n := by omega
    rwa [hb'] at hb
end MiddleDegreeVanishing
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace MiddleDegreeVanishing
namespace FrobeniusTypeIsogeny
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.PlacesAboveResidueChar MiddleDegreeVanishing.OrderActionQuasiInverse MiddleDegreeVanishing.IsogenyAtPlaceCancellation
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents₂ O W} {R : Type} [CommRing R] [IsNoetherianRing R] {g : ℕ} {u w : W}

theorem eqv_trans {X Y₁ Y₂ Y₃ : AbelianSchemeWithAction₂ O R g} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} {f₃ : Hom X.X Y₃.X}
    (h : L.Eqv u f₁ f₂) (h' : L.Eqv u f₂ f₃) : L.Eqv u f₁ f₃ :=
  ⟨dividesAt_trans₃ L h.1 h'.1, dividesAt_trans₃ L h'.2 h.2⟩
theorem eqv_symm {X Y₁ Y₂ : AbelianSchemeWithAction₂ O R g} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} (h : L.Eqv u f₁ f₂) : L.Eqv u f₂ f₁ :=
  ⟨h.2, h.1⟩
theorem eqv_pre {X Y Y₁ Y₂ : AbelianSchemeWithAction₂ O R g} {f : Hom X.X Y.X} {g₁ : Hom Y.X Y₁.X} {g₂ : Hom Y.X Y₂.X} (hf : IsOrderLinearHom X.i Y.i f)
    (h : L.Eqv u g₁ g₂) : L.Eqv u (Hom.comp g₁ f) (Hom.comp g₂ f) :=
  ⟨dividesAt_comp_right₂ L hf h.1, dividesAt_comp_right₂ L hf h.2⟩
theorem eqv_smul {X Y₁ Y₂ : AbelianSchemeWithAction₂ O R g} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} {n : ℕ} (hn : 0 < n)
    (h : L.Eqv u f₁ f₂) : L.Eqv u (n • f₁) (n • f₂) :=
  ⟨(dividesAt_nsmul_iff₂ L hn).2 h.1, (dividesAt_nsmul_iff₂ L hn).2 h.2⟩
theorem dividesAt_comp_left {X Y₁ Y₂ Y₃ : AbelianSchemeWithAction₂ O R g} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} (k : Hom Y₂.X Y₃.X)
    (h : L.DividesAtPlace₂ u f₁ f₂) : L.DividesAtPlace₂ u f₁ (Hom.comp k f₂) := by
  obtain ⟨b, ρ, hU, he⟩ := h
  exact ⟨b, Hom.comp k ρ, hU, by rw [Hom.comp_assoc, he, Hom.comp_assoc]⟩
theorem dividesAt_comp_self {X Y Y₁ : AbelianSchemeWithAction₂ O R g} (f : Hom X.X Y.X) (k : Hom Y.X Y₁.X) : L.DividesAtPlace₂ u f (Hom.comp k f) :=
  dividesAt_comp_left k (dividesAt_refl₂ L u f)

section twist
variable (hT : TwCalc) (hl : (L.l : R) = 0)
include hT hl
theorem tw_ex (n : ℕ) (X : AbelianSchemeWithAction₂ O R g) : ∃ X', Nonempty (L.FrobeniusTwist₂ n X X') := (hT O W L g R hl).1 n X
theorem tw_q {n : ℕ} {X X' : AbelianSchemeWithAction₂ O R g} (τ : L.FrobeniusTwist₂ n X X') : IsLinearWithQuasiInverse τ.F := ((hT O W L g R hl).2.2 n X X' τ).1
theorem tw_map {n : ℕ} {X X' Y Y' : AbelianSchemeWithAction₂ O R g} (τ : L.FrobeniusTwist₂ n X X') (τ' : L.FrobeniusTwist₂ n Y Y') (f : Hom X.X Y.X) :
    ∃ f', Hom.comp τ'.F f = Hom.comp f' τ.F := by
  have h := ((hT O W L g R hl).2.2 n X X' τ).2.2.2.2.2.2.2 Y Y' τ'
  obtain ⟨f', hf⟩ := h.1 f
  exact ⟨f', (h.2.2 f f' hf).1⟩
theorem dividesAt_twist {n : ℕ} {X X' Y₁ Y₁' Y₂ Y₂' : AbelianSchemeWithAction₂ O R g} (τ : L.FrobeniusTwist₂ n X X') (τ₁ : L.FrobeniusTwist₂ n Y₁ Y₁') (τ₂ : L.FrobeniusTwist₂ n Y₂ Y₂')
    {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} {f₁' : Hom X'.X Y₁'.X} {f₂' : Hom X'.X Y₂'.X}
    (h₁ : Hom.comp τ₁.F f₁ = Hom.comp f₁' τ.F) (h₂ : Hom.comp τ₂.F f₂ = Hom.comp f₂' τ.F)
    (hd : L.DividesAtPlace₂ u f₁ f₂) : L.DividesAtPlace₂ u f₁' f₂' := by
  obtain ⟨b, ρ, hU, he⟩ := hd
  obtain ⟨ρ', hρ⟩ := tw_map hT hl τ₁ τ₂ ρ
  have hq := tw_q hT hl τ
  refine ⟨b, ρ', hU, cancel hq.2 ?_⟩
  rw [Hom.comp_assoc, ← hq.1 b, ← Hom.comp_assoc, ← h₂, Hom.comp_assoc, he, ← Hom.comp_assoc, hρ,
    Hom.comp_assoc, h₁, Hom.comp_assoc]
theorem eqv_tw {n : ℕ} {X X' Y₁ Y₁' Y₂ Y₂' : AbelianSchemeWithAction₂ O R g} (τ : L.FrobeniusTwist₂ n X X') (τ₁ : L.FrobeniusTwist₂ n Y₁ Y₁') (τ₂ : L.FrobeniusTwist₂ n Y₂ Y₂')
    {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} {f₁' : Hom X'.X Y₁'.X} {f₂' : Hom X'.X Y₂'.X}
    (h₁ : Hom.comp τ₁.F f₁ = Hom.comp f₁' τ.F) (h₂ : Hom.comp τ₂.F f₂ = Hom.comp f₂' τ.F)
    (hd : L.Eqv u f₁ f₂) : L.Eqv u f₁' f₂' :=
  ⟨dividesAt_twist hT hl τ τ₁ τ₂ h₁ h₂ hd.1, dividesAt_twist hT hl τ τ₂ τ₁ h₂ h₁ hd.2⟩
theorem eqv_F {n : ℕ} {X X' X'' : AbelianSchemeWithAction₂ O R g} (τ : L.FrobeniusTwist₂ n X X') (τ' : L.FrobeniusTwist₂ n X X'') : L.Eqv u τ.F τ'.F := by
  obtain ⟨θ, -, -, -, e, -⟩ := ((hT O W L g R hl).2.2 n X X' τ).2.2.2.2.1 X'' τ'
  obtain ⟨θ', -, -, -, e', -⟩ := ((hT O W L g R hl).2.2 n X X'' τ').2.2.2.2.1 X' τ
  exact ⟨e ▸ dividesAt_comp_self _ _, e' ▸ dividesAt_comp_self _ _⟩
theorem eqv_F2 {X X₁ X₂ X' : AbelianSchemeWithAction₂ O R g} (τ₁ : L.FrobeniusTwist₂ 1 X X₁) (τ₂ : L.FrobeniusTwist₂ 1 X₁ X₂) (τ : L.FrobeniusTwist₂ 2 X X') :
    L.Eqv u (Hom.comp τ₂.F τ₁.F) τ.F := by
  obtain ⟨τ', -, e, -⟩ := ((hT O W L g R hl).2.2 1 X X₁ τ₁).2.2.2.2.2.1 1 X₂ τ₂
  rw [← e]
  exact eqv_F hT hl (n := 2) τ' τ
end twist

section unique
variable {t : ℕ} {X Y₁ Y₂ : AbelianSchemeWithAction₂ O R g} {c : Cl.Pic X.X.A} {c₁ : Cl.Pic Y₁.X.A} {c₂ : Cl.Pic Y₂.X.A}
theorem id_dividesAt {X Y : AbelianSchemeWithAction₂ O R g} (f : Hom X.X Y.X) : L.DividesAtPlace₂ u (Hom.id X.X) f := by
  have := dividesAt_comp_self (L := L) (u := u) (X := X) (Y := X) (Hom.id X.X) f
  rwa [Hom.comp_id] at this
theorem dividesAt_id_of_type_four₂ (K : LocalIsogenyCalculus₂) [IsLocalRing R] {f : Hom X.X Y₁.X} (h : L.IsHeckeTypeIsogeny w 4 c c₁ f) : L.DividesAtPlace₂ w f (Hom.id X.X) :=
  ((K.dg O W L g R w X Y₁ Y₁ f (quasiInverse_of_isogenyAtPlace h.toAtW)).2.2.2.2.1).1 h.dg
theorem isoBy_of_isFT (K : LocalIsogenyCalculus₂) (hl : (L.l : R) = 0) (ht : ¬ L.l ∣ t) (p₁ : IsPol Y₁ c₁ t) (p₂ : IsPol Y₂ c₂ t)
    {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} (h₁ : L.IsFrobeniusType₂ w c c₁ f₁) (h₂ : L.IsFrobeniusType₂ w c c₂ f₂) : IsoBy c₁ c₂ f₁ f₂ := by
  obtain ⟨X', ⟨τ⟩⟩ := tw_ex K.tw hl 1 X
  exact (K.fw O W L g R w 1 t X Y₁ Y₂ c c₁ c₂ f₁ f₂ ht p₁ p₂).2 h₁.1.toAtW h₂.1.toAtW
    (Or.inl (eqv_trans (h₁.2 X' τ) (eqv_symm (h₂.2 X' τ))))
theorem phi_unique (K : LocalIsogenyCalculus₂) (hl : (L.l : R) = 0) (ht : ¬ L.l ∣ t) (p₁ : IsPol Y₁ c₁ t) (p₂ : IsPol Y₂ c₂ t)
    {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} (h₁ : L.IsPhi w c c₁ f₁) (h₂ : L.IsPhi w c c₂ f₂) : IsoBy c₁ c₂ f₁ f₂ := by
  obtain ⟨X', ⟨τ⟩⟩ := tw_ex K.tw hl 2 X
  exact (K.fw O W L g R w 1 t X Y₁ Y₂ c c₁ c₂ f₁ f₂ ht p₁ p₂).2 h₁.1 h₂.1
    (Or.inl (eqv_trans (h₁.2 X' τ) (eqv_symm (h₂.2 X' τ))))
theorem isoBy_of_type_four (K : LocalIsogenyCalculus₂) [IsLocalRing R] (ht : ¬ L.l ∣ t) (p₁ : IsPol Y₁ c₁ t) (p₂ : IsPol Y₂ c₂ t)
    {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} (h₁ : L.IsHeckeTypeIsogeny w 4 c c₁ f₁) (h₂ : L.IsHeckeTypeIsogeny w 4 c c₂ f₂) : IsoBy c₁ c₂ f₁ f₂ :=
  (K.fw O W L g R w 1 t X Y₁ Y₂ c c₁ c₂ f₁ f₂ ht p₁ p₂).2 h₁.toAtW h₂.toAtW
    (Or.inl ⟨dividesAt_trans₃ L (dividesAt_id_of_type_four₂ K h₁) (id_dividesAt f₂), dividesAt_trans₃ L (dividesAt_id_of_type_four₂ K h₂) (id_dividesAt f₁)⟩)
theorem mul_dividesAt_of_ne_place (K : LocalIsogenyCalculus₂) (ht : ¬ L.l ∣ t) (pX : IsPol X c t) (p₁ : IsPol Y₁ c₁ t) {a : Hom X.X Y₁.X}
    (A : L.AtW w 1 c c₁ a) (hd : L.DividesAtPlace₂ w a (L.mul X 1)) (hu : u ≠ w) : L.DividesAtPlace₂ u (L.mul X 1) a := by
  by_cases h : u = L.c w
  · subst h
    obtain ⟨a', e⟩ := A.qi
    exact ((K.fw O W L g R w (2 * 1) t X Y₁ X c c₁ c a (L.mul X 1) ht p₁ pX).1 a' (L.mul X 1) A.lin (mul_lin L X 1) e
      (by rw [mul_mul', two_mul']) A.mult (mult_mul L X c 1)).1.1 hd
  · exact (A.off u hu h).2
end unique
end FrobeniusTypeIsogeny
namespace FrobeniusTypeIsogeny
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.PlacesAboveResidueChar MiddleDegreeVanishing.OrderActionQuasiInverse MiddleDegreeVanishing.IsogenyAtPlaceCancellation MiddleDegreeVanishing.FrobeniusTypeIsogeny
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents₂ O W} {R : Type} [CommRing R] [IsNoetherianRing R] {g : ℕ} {u w : W} {t : ℕ}
  {X Y₁ Y₂ Y₃ : AbelianSchemeWithAction₂ O R g} {c : Cl.Pic X.X.A} {c₁ : Cl.Pic Y₁.X.A} {c₂ : Cl.Pic Y₂.X.A} {c₃ : Cl.Pic Y₃.X.A}

theorem mul_two_dividesAt_comp {a₁ : Hom X.X Y₁.X} {a₂ : Hom Y₁.X Y₂.X} (hl₁ : IsOrderLinearHom X.i Y₁.i a₁) (d₁ : L.DividesAtPlace₂ u (L.mul X 1) a₁)
    (d₂ : L.DividesAtPlace₂ u (L.mul Y₁ 1) a₂) : L.DividesAtPlace₂ u (L.mul X 2) (Hom.comp a₂ a₁) := by
  have e1 := (dividesAt_nsmul_iff₂ L (pow_pos (l_pos L) 1)).2 d₁
  rw [mul_eq L X (a := 1) (b := 1) (d := 2) rfl] at e1
  have e2 := dividesAt_comp_right₂ L hl₁ d₂
  rw [Hom.nsmul_id_comp] at e2
  exact dividesAt_trans₃ L e1 e2

theorem mul_two_dividesAt_comp_of_dividesAt_id {s : Hom Y₃.X Y₂.X} {s' : Hom Y₂.X Y₃.X} {P : Hom X.X Y₂.X} (hs : IsLinearWithQuasiInverse s) (hP : IsOrderLinearHom X.i Y₂.i P)
    (e : Hom.comp s' s = L.mul Y₃ 2) (hd : L.DividesAtPlace₂ w s (Hom.id Y₃.X)) : L.DividesAtPlace₂ w (L.mul X 2) (Hom.comp s' P) := by
  obtain ⟨b, ρ, hU, he⟩ := hd
  rw [Hom.id_comp] at he
  have h1 : Hom.comp s ρ = End.h (Y₂.i b) := cancel hs.2 (by rw [Hom.comp_assoc, ← he, hs.1 b])
  refine ⟨b, Hom.comp ρ P, hU, ?_⟩
  rw [Hom.comp_assoc, hP b, ← h1, Hom.comp_assoc, ← Hom.comp_assoc s', e, Hom.nsmul_id_comp, Hom.comp_nsmul_id]

theorem phi_F (K : LocalIsogenyCalculus₂) (hl : (L.l : R) = 0) {a₁ : Hom X.X Y₁.X} {a₂ : Hom Y₁.X Y₂.X}
    (h₁ : L.IsFrobeniusType₂ w c c₁ a₁) (h₂ : L.IsFrobeniusType₂ w c₁ c₂ a₂) {X' : AbelianSchemeWithAction₂ O R g} (τ : L.FrobeniusTwist₂ 2 X X') :
    L.Eqv w (Hom.comp a₂ a₁) τ.F := by
  obtain ⟨X₁, ⟨τ₁⟩⟩ := tw_ex K.tw hl 1 X
  obtain ⟨X₂, ⟨τ₂⟩⟩ := tw_ex K.tw hl 1 X₁
  obtain ⟨Y', ⟨τY⟩⟩ := tw_ex K.tw hl 1 Y₁
  obtain ⟨a', ha'⟩ := tw_map K.tw hl τ₁ τY a₁
  have e2 := eqv_pre h₁.1.lin (h₂.2 Y' τY)
  have e4 := eqv_tw K.tw hl τ₁ τY τ₂ ha' rfl (h₁.2 X₁ τ₁)
  have e5 := eqv_pre (tw_q K.tw hl τ₁).1 e4
  rw [ha'] at e2
  exact eqv_trans e2 (eqv_trans e5 (eqv_F2 K.tw hl τ₁ τ₂ τ))

theorem phi_exists (K : LocalIsogenyCalculus₂) [IsLocalRing R] (hl : (L.l : R) = 0) (ht : ¬ L.l ∣ t) (pX : IsPol X c t)
    (p₁ : IsPol Y₁ c₁ t) (p₂ : IsPol Y₂ c₂ t) {a₁ : Hom X.X Y₁.X} {a₂ : Hom Y₁.X Y₂.X} {s : Hom Y₃.X Y₂.X}
    (h₁ : L.IsFrobeniusType₂ w c c₁ a₁) (h₂ : L.IsFrobeniusType₂ w c₁ c₂ a₂) (hs : L.IsHeckeTypeIsogeny w 4 c₃ c₂ s) :
    ∃ h, L.IsPhi w c c₃ h ∧ Hom.comp s h = Hom.comp a₂ a₁ := by
  have A₁ := h₁.1.toAtW
  have A₂ := h₂.1.toAtW
  have S := hs.toAtW
  have hsq := quasiInverse_of_isogenyAtPlace S
  have lp : ∀ r, 0 < L.l ^ r := fun r => pow_pos (l_pos L) r
  obtain ⟨s', e⟩ := S.qi
  have S' := isogenyAt_of_comp_eq_mul K.adj S e
  have e' : Hom.comp s s' = L.mul Y₂ 2 := (q_flip (lp 2) S.lin e).2
  have AP := isogenyAt_comp₂ A₁ A₂
  have AG := isogenyAt_comp₂ AP S'
  have hdv : ∀ v, L.DividesAtPlace₂ v (L.mul X 2) (Hom.comp s' (Hom.comp a₂ a₁)) := fun v => by
    by_cases hv : v = w
    · subst hv
      exact mul_two_dividesAt_comp_of_dividesAt_id hsq AP.lin e (dividesAt_id_of_type_four₂ K hs)
    · exact dividesAt_comp_left s' (mul_two_dividesAt_comp A₁.lin (mul_dividesAt_of_ne_place K ht pX p₁ A₁ h₁.1.dv hv) (mul_dividesAt_of_ne_place K ht p₁ p₂ A₂ h₂.1.dv hv))
  obtain ⟨h, hh⟩ := factor_all L (mul_lin L X 2) (f' := Hom.id X.X) (r := 2) (Hom.id_comp _) hdv
  rw [Hom.comp_nsmul_id] at hh
  have AH : L.AtW w 1 c c₃ h := isogenyAt_of_pow_smul₂ K.adj (s := 2) (d := 1) ht pX (by rw [hh]; exact AG)
  have hc : Hom.comp s h = Hom.comp a₂ a₁ := tors_free (lp 2) (by
    rw [← Hom.comp_nsmul, hh, ← Hom.comp_assoc, e', Hom.nsmul_id_comp])
  refine ⟨h, ⟨AH, fun X' τ => ?_⟩, hc⟩
  obtain ⟨b, ρ, hU, he⟩ := dividesAt_id_of_type_four₂ K hs
  rw [Hom.id_comp] at he
  have e1 : L.Eqv w h (Hom.comp a₂ a₁) := by
    rw [← hc]
    exact ⟨dividesAt_comp_self _ _, ⟨b, ρ, hU, by rw [← Hom.comp_assoc, ← he, AH.lin b]⟩⟩
  exact eqv_trans e1 (phi_F K hl h₁ h₂ τ)

end FrobeniusTypeIsogeny

theorem frobeniusAtPlaceCalculus_of_calculus (K : LocalIsogenyCalculus₂) : FrobeniusAtPlaceCalculus := by
  intro O _ _ _ _ _ W _ L g R _ _ hl w t X Y₁ Y₂ c c₁ c₂ ht pX p₁ p₂
  refine ⟨fun f₁ f₂ => FrobeniusTypeIsogeny.isoBy_of_isFT K hl ht p₁ p₂, fun f₁ f₂ => FrobeniusTypeIsogeny.phi_unique K hl ht p₁ p₂,
    fun hR f₁ f₂ => ?_, fun hR Y₃ c₃ a₁ a₂ s p₃ h₁ h₂ hs => ?_⟩
  · exact FrobeniusTypeIsogeny.isoBy_of_type_four K ht p₁ p₂
  · exact FrobeniusTypeIsogeny.phi_exists K hl ht pX p₁ p₂ h₁ h₂ hs
end MiddleDegreeVanishing
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace MiddleDegreeVanishing
namespace IsogenyChainInvariant
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.PlacesAboveResidueChar MiddleDegreeVanishing.OrderActionQuasiInverse MiddleDegreeVanishing.IsogenyAtPlaceCancellation MiddleDegreeVanishing.FrobeniusTypeIsogeny
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents₂ O W} {R : Type} [CommRing R] [IsNoetherianRing R] {g : ℕ} {t : ℕ} {X : AbelianSchemeWithAction₂ O R g} {c : Cl.Pic X.X.A}

structure ChainCompositeInvariant (L : SplitPlaceIdempotents₂ O W) (X : AbelianSchemeWithAction₂ O R g) (c : Cl.Pic X.X.A) (ws : List W) (y : Tgt X t) : Prop where
  lin : IsOrderLinearHom X.i y.Y.i y.f
  qi : ∃ k : Hom y.Y.X X.X, Hom.comp k y.f = L.mul X (2 * ws.length)
  mult : Mult c y.c y.f (L.l ^ (2 * ws.length))
  off : ∀ u, u ∉ ws → L.c u ∉ ws → L.Eqv u y.f (L.mul X ws.length)
  old : ∀ u, u ∈ ws → ∀ (X' : AbelianSchemeWithAction₂ O R g) (τ : L.FrobeniusTwist₂ 2 X X'), L.Eqv u y.f (L.l ^ (ws.length - 1) • τ.F)

theorem mul_zero' (X : AbelianSchemeWithAction₂ O R g) : L.mul X 0 = Hom.id X.X := by simp [SplitPlaceIdempotents₂.mul]

theorem inv_nil (h : IsPol X c t) : ChainCompositeInvariant L X c [] (⟨X, c, h, Hom.id X.X⟩ : Tgt X t) := by
  refine ⟨fun b => by rw [Hom.id_comp, Hom.comp_id], ⟨L.mul X 0, by simp only [List.length_nil, Nat.mul_zero, Hom.comp_id]⟩,
    ?_, fun u _ _ => ?_, fun u hu => absurd hu (by simp)⟩
  · have := mult_mul L X c 0
    rwa [mul_zero'] at this
  · simp only [List.length_nil, mul_zero']
    exact ⟨dividesAt_refl₂ L u _, dividesAt_refl₂ L u _⟩

theorem inv_cons (hT : TwCalc) (hl : (L.l : R) = 0) {w : W} {ws : List W} {y : Tgt X t} {Z : AbelianSchemeWithAction₂ O R g}
    {c' : Cl.Pic Z.X.A} {hp : IsPol Z c' t} {h : Hom y.Y.X Z.X} (I : ChainCompositeInvariant L X c ws y) (hφ : L.IsPhi w y.c c' h)
    (hnd : (w :: ws).Nodup) (hc : ∀ v ∈ w :: ws, L.c v ∉ w :: ws) :
    ChainCompositeInvariant L X c (w :: ws) (⟨Z, c', hp, Hom.comp h y.f⟩ : Tgt X t) := by
  have lp : ∀ r, 0 < L.l ^ r := fun r => pow_pos (l_pos L) r
  have hw : w ∉ ws := (List.nodup_cons.1 hnd).1
  have hcw : L.c w ∉ ws := fun hm => hc w (by simp) (List.mem_cons_of_mem _ hm)
  have hlen : (w :: ws).length = ws.length + 1 := rfl
  have hnear : ∀ u, u ≠ w → u ≠ L.c w → L.Eqv u (Hom.comp h y.f) (L.l ^ 1 • y.f) := fun u h1 h2 => by
    have := eqv_pre I.lin (hφ.1.off u h1 h2)
    rwa [Hom.nsmul_id_comp] at this
  refine ⟨fun b => ?_, ?_, ?_, fun u h1 h2 => ?_, fun u hu X' τ => ?_⟩
  · show Hom.comp (Hom.comp h y.f) _ = Hom.comp _ (Hom.comp h y.f)
    rw [Hom.comp_assoc, I.lin b, ← Hom.comp_assoc, hφ.1.lin b, Hom.comp_assoc]
  · obtain ⟨k, hk⟩ := I.qi
    obtain ⟨k', hk'⟩ := hφ.1.qi
    refine ⟨Hom.comp k k', ?_⟩
    show Hom.comp (Hom.comp k k') (Hom.comp h y.f) = _
    rw [Hom.comp_assoc, ← Hom.comp_assoc k', hk', Hom.nsmul_id_comp, Hom.comp_nsmul, hk,
      mul_eq L X (a := 2 * 1) (b := 2 * ws.length) (d := 2 * (w :: ws).length) (by rw [hlen]; ring)]
  · have := mult_comp I.mult hφ.1.mult
    rw [← pow_add] at this
    rwa [show 2 * 1 + 2 * ws.length = 2 * (w :: ws).length by rw [hlen]; ring] at this
  · have hu₁ : u ≠ w := fun e => h1 (e ▸ List.mem_cons_self)
    have hu₂ : u ≠ L.c w := fun e => h2 (by rw [e, L.cc]; exact List.mem_cons_self)
    have e1 := eqv_smul (lp 1) (I.off u (fun m => h1 (List.mem_cons_of_mem _ m)) (fun m => h2 (List.mem_cons_of_mem _ m)))
    rw [mul_eq L X (a := 1) (b := ws.length) (d := (w :: ws).length) (by rw [hlen]; ring)] at e1
    exact eqv_trans (hnear u hu₁ hu₂) e1
  · rw [hlen, Nat.add_sub_cancel]
    rcases List.mem_cons.1 hu with rfl | hm
    · obtain ⟨Y', ⟨τY⟩⟩ := tw_ex hT hl 2 y.Y
      obtain ⟨f', hf'⟩ := tw_map hT hl τ τY y.f
      have e1 := eqv_pre I.lin (hφ.2 Y' τY)
      rw [hf'] at e1
      have e2 := eqv_tw hT hl τ τY τ hf' (f₂ := L.mul X ws.length) (f₂' := L.mul X' ws.length)
        (by rw [Hom.comp_nsmul_id, Hom.nsmul_id_comp]) (I.off u hw hcw)
      have e3 := eqv_pre (tw_q hT hl τ).1 e2
      rw [Hom.nsmul_id_comp] at e3
      exact eqv_trans e1 e3
    · have hu₁ : u ≠ w := fun e => hw (e ▸ hm)
      have hu₂ : u ≠ L.c w := fun e => hcw (e ▸ hm)
      have e1 := eqv_smul (lp 1) (I.old u hm X' τ)
      have hpos : 0 < ws.length := List.length_pos_of_mem hm
      rw [smul_smul, ← pow_add, show 1 + (ws.length - 1) = ws.length by omega] at e1
      exact eqv_trans (hnear u hu₁ hu₂) e1

theorem chain_inv (hT : TwCalc) (hl : (L.l : R) = 0) {ws : List W} {y : Tgt X t} (h : PhiIsogenyChain L t X c ws y) :
    ws.Nodup → (∀ v ∈ ws, L.c v ∉ ws) → ChainCompositeInvariant L X c ws y := by
  induction h with
  | nil hp => exact fun _ _ => inv_nil hp
  | cons w ws y Z c' hp h _ hφ ih =>
    intro hnd hc
    refine inv_cons hT hl (ih (List.nodup_cons.1 hnd).2 fun v hv hm => ?_) hφ hnd hc
    exact hc v (List.mem_cons_of_mem _ hv) (List.mem_cons_of_mem _ hm)
end IsogenyChainInvariant
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS

theorem allPhi_of_calculus (K : LocalIsogenyCalculus₂) : AllPhi := by
  intro O _ _ _ _ _ W _ L g R _ _ hl t X X' c ws y τ ht pX hne hnd hiff hch
  have lp : ∀ r, 0 < L.l ^ r := fun r => pow_pos (IsogenyAtPlaceCancellation.l_pos L) r
  have I := IsogenyChainInvariant.chain_inv K.tw hl hch hnd (fun v hv => (hiff v).1 hv)
  have hpos : 0 < ws.length := List.length_pos_iff.2 hne
  obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil ws hne
  have hq := FrobeniusTypeIsogeny.tw_q K.tw hl τ
  have hM := (((K.tw O W L g R hl).2.2 2 X X' τ).2.2.2.1 c).1
  have p' : IsPol X' (Cl.pbc τ.gA c) t :=
    ((K.bc O W L g R R τ.σ).2 X X X X' X' X' τ.gA τ.gA τ.gA ⟨τ.bc, τ.lin⟩ ⟨τ.bc, τ.lin⟩ ⟨τ.bc, τ.lin⟩).1 c t pX
  obtain ⟨k, hk⟩ := I.qi
  have hk₂ : Hom.comp (L.l ^ (ws.length - 1) • τ.V) (L.l ^ (ws.length - 1) • τ.F) = L.mul X (2 * ws.length) := by
    rw [Hom.comp_nsmul, Hom.nsmul_comp, τ.VF, IsogenyAtPlaceCancellation.mul_eq L X (a := ws.length - 1) (b := 2) (d := ws.length + 1) (by omega),
      IsogenyAtPlaceCancellation.mul_eq L X (a := ws.length - 1) (b := ws.length + 1) (d := 2 * ws.length) (by omega)]
  have hm₂ : Mult c (Cl.pbc τ.gA c) (L.l ^ (ws.length - 1) • τ.F) (L.l ^ (2 * ws.length)) := by
    have := IsogenyAtPlaceCancellation.mult_nsmul hM (L.l ^ (ws.length - 1))
    rwa [← pow_mul, ← pow_add, show (ws.length - 1) * 2 + 2 = 2 * ws.length by omega] at this
  refine ((K.fw O W L g R w (2 * ws.length) t X y.Y X' c y.c (Cl.pbc τ.gA c) y.f (L.l ^ (ws.length - 1) • τ.F) ht y.pol p').1
    k _ I.lin (IsogenyAtPlaceCancellation.smul_lin hq.1 _) hk hk₂ I.mult hm₂).2 fun u => ?_
  by_cases hu : u ∈ ws
  · exact Or.inl (I.old u hu X' τ)
  · refine Or.inr (I.old (L.c u) ((hiff _).2 ?_) X' τ)
    rwa [L.cc]
end MiddleDegreeVanishing
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.DifferentialTangentAction
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
variable {κ : Type} [Field κ] {g g' g'' : ℕ}
theorem isDifferential_comp₆ {X : AbS κ g} {Y : AbS κ g'} {Z : AbS κ g''} {d : X.Lie} {d' : Y.Lie} {d'' : Z.Lie}
    {φ : Hom X Y} {ψ : Hom Y Z} {D : d.V →ₗ[κ] d'.V} {E : d'.V →ₗ[κ] d''.V} (h1 : Lie.IsDifferentialOf d d' φ D)
    (h2 : Lie.IsDifferentialOf d' d'' ψ E) : Lie.IsDifferentialOf d d'' (Hom.comp ψ φ) (E ∘ₗ D) := fun T _ _ I h a v => by
  rw [Hom.comp_app, h1, h2]; rfl
theorem isDifferential_add₃ {X : AbS κ g} {Y : AbS κ g'} {d : X.Lie} {d' : Y.Lie} {φ ψ : Hom X Y} {D E : d.V →ₗ[κ] d'.V}
    (h1 : Lie.IsDifferentialOf d d' φ D) (h2 : Lie.IsDifferentialOf d d' ψ E) : Lie.IsDifferentialOf d d' (φ + ψ) (D + E) := fun T _ _ I h a v => by
  rw [Hom.add_app, h1, h2, LinearMap.add_apply, TensorProduct.tmul_add, map_add]
theorem isDifferential_id₄ {X : AbS κ g} (d : X.Lie) : Lie.IsDifferentialOf d d (Hom.id X) LinearMap.id := fun _ _ _ _ _ _ _ =>
  Hom.app_id _ _
theorem isDifferential_zero₂ {X : AbS κ g} {Y : AbS κ g'} (d : X.Lie) (d' : Y.Lie) : Lie.IsDifferentialOf d d' 0 0 := fun T _ _ I h a v => by
  rw [LinearMap.zero_apply, TensorProduct.tmul_zero, map_zero]; exact Hom.app_zero _ _
theorem isDifferential_unique₄ {X : AbS κ g} {Y : AbS κ g'} {d : X.Lie} {d' : Y.Lie} {φ : Hom X Y} {D E : d.V →ₗ[κ] d'.V}
    (h1 : Lie.IsDifferentialOf d d' φ D) (h2 : Lie.IsDifferentialOf d d' φ E) : D = E :=
  (UnitaryShimuraModels.lieD_holds κ g g' X Y d d' φ).unique h1 h2
theorem exists_isDifferential₃ {X : AbS κ g} {Y : AbS κ g'} (d : X.Lie) (d' : Y.Lie) (φ : Hom X Y) :
    ∃ D : d.V →ₗ[κ] d'.V, Lie.IsDifferentialOf d d' φ D := (UnitaryShimuraModels.lieD_holds κ g g' X Y d d' φ).exists
variable {O : Type} [CommRing O]
def actionDifferential₂ {X : AbS κ g} (i : O →+* End X) (d : X.Lie) : O →+* Module.End κ d.V where
  toFun b := Classical.choose (exists_isDifferential₃ d d (End.h (i b)))
  map_one' := isDifferential_unique₄ (Classical.choose_spec (exists_isDifferential₃ d d (End.h (i 1))))
    (by rw [OrderActionQuasiInverse.act_one]; exact isDifferential_id₄ d)
  map_mul' a b := by
    have h1 := Classical.choose_spec (exists_isDifferential₃ d d (End.h (i a)))
    have h2 := Classical.choose_spec (exists_isDifferential₃ d d (End.h (i b)))
    refine isDifferential_unique₄ (Classical.choose_spec (exists_isDifferential₃ d d (End.h (i (a * b))))) ?_
    rw [OrderActionQuasiInverse.act_mul]; exact isDifferential_comp₆ h2 h1
  map_zero' := isDifferential_unique₄ (Classical.choose_spec (exists_isDifferential₃ d d (End.h (i 0))))
    (by rw [OrderActionQuasiInverse.act_zero]; exact isDifferential_zero₂ d d)
  map_add' a b := by
    have h1 := Classical.choose_spec (exists_isDifferential₃ d d (End.h (i a)))
    have h2 := Classical.choose_spec (exists_isDifferential₃ d d (End.h (i b)))
    refine isDifferential_unique₄ (Classical.choose_spec (exists_isDifferential₃ d d (End.h (i (a + b))))) ?_
    rw [OrderActionQuasiInverse.act_add]; exact isDifferential_add₃ h1 h2
theorem isDifferential_actionDifferential₂ {X : AbS κ g} (i : O →+* End X) (d : X.Lie) (b : O) : Lie.IsDifferentialOf d d (End.h (i b)) (actionDifferential₂ i d b) :=
  Classical.choose_spec (exists_isDifferential₃ d d (End.h (i b)))
section proj
variable {W : Type} [Fintype W] [StarRing O] (L : SplitPlaceIdempotents₂ O W) {V : Type} [AddCommGroup V] [Module κ V]
  (hl : (L.l : κ) = 0) (D : O →+* Module.End κ V)
include hl
theorem differential_prime_eq_zero₂ : D (L.l : O) = 0 := by
  rw [map_natCast]; ext v; rw [Module.End.natCast_apply, ← Nat.cast_smul_eq_nsmul κ, hl, zero_smul]; rfl
theorem differential_prime_mul_eq_zero₂ (b : O) : D ((L.l : O) * b) = 0 := by rw [map_mul, differential_prime_eq_zero₂ L hl D, zero_mul]
theorem proj_sum : ∑ u, D (L.e u) = 1 := by
  obtain ⟨b, hb⟩ := L.e_sum
  rw [← map_sum, hb, map_add, map_one, differential_prime_mul_eq_zero₂ L hl D, add_zero]
theorem proj_orth {w u : W} (h : w ≠ u) : D (L.e w) * D (L.e u) = 0 := by
  obtain ⟨b, hb⟩ := L.e_orth w u h
  rw [← map_mul, hb, differential_prime_mul_eq_zero₂ L hl D]
theorem proj_idem (w : W) : D (L.e w) * D (L.e w) = D (L.e w) := by
  have h := congrArg (fun E => D (L.e w) * E) (proj_sum L hl D)
  simp only [mul_one, Finset.mul_sum] at h
  exact (Finset.sum_eq_single w (fun u _ hu => proj_orth L hl D (Ne.symm hu)) (by simp)).symm.trans h
theorem proj_unit {w : W} {b : O} (hb : L.IsUnitAtPlace₂ w b) : ∃ c : κ, c ≠ 0 ∧ D b * D (L.e w) = c • D (L.e w) := by
  obtain ⟨n, b', h⟩ := L.split w b
  have : Nontrivial κ := inferInstance
  have hc : CharP κ L.l := (CharP.charP_iff_prime_eq_zero L.prime).2 hl
  refine ⟨(n : κ), fun h0 => ?_, ?_⟩
  · obtain ⟨k, hk⟩ := (CharP.intCast_eq_zero_iff κ L.l n).1 h0
    exact hb (k * L.e w + b') (by rw [h, hk]; push_cast; ring)
  · rw [← map_mul, h, map_add, differential_prime_mul_eq_zero₂ L hl D, add_zero, map_mul, map_intCast]
    ext v; simp [Module.End.intCast_apply, Int.cast_smul_eq_zsmul]
end proj
section tang
open UnitaryShimuraModels.FiniteAlgebraDimension
variable {W : Type} [Fintype W] [StarRing O] (L : SplitPlaceIdempotents₂ O W) (hl : (L.l : κ) = 0)
theorem span_sq : Ideal.span {(DualNumber.eps : DualNumber κ)} * Ideal.span {DualNumber.eps} = ⊥ := by
  rw [Ideal.span_singleton_mul_span_singleton, DualNumber.eps_mul_eps, Ideal.span_singleton_eq_bot]
theorem tan_eq {X : AbS κ g} (d : X.Lie) (h : Ideal.span {(DualNumber.eps : DualNumber κ)} * Ideal.span {DualNumber.eps} = ⊥)
    (v : d.V) : d.τ (DualNumber κ) _ h (⟨DualNumber.eps, Ideal.mem_span_singleton_self _⟩ ⊗ₜ v) = tv d v := by
  rw [← map_id (d.τ (DualNumber κ) _ h _)]
  exact d.nat _ _ (AlgHom.id κ _) _ _ h dualNumberEpsIdeal_mul_self₂ _ ⟨DualNumber.eps, rfl⟩ v rfl
theorem actP_tangentVector {X : AbS κ g} (i : O →+* End X) (d : X.Lie) (b : O) (v : d.V) :
    orderActionOnPoints i b (tv d v) = tv d (actionDifferential₂ i d b v) := app_tv_eq_tv_of_isD (isDifferential_actionDifferential₂ i d b) v
include hl
theorem idem_dif {X : AbS κ g} (i : O →+* End X) (d : X.Lie) (w : W) : IsIdempotentElem (actionDifferential₂ i d (L.e w)) :=
  proj_idem L hl _ w
theorem primary_tangentVector_iff₂ (X : AbelianSchemeWithAction₂ O κ g) (d : X.X.Lie) (w : W) (v : d.V) :
    L.IsPrimaryPoint₂ X w (tv d v) ↔ actionDifferential₂ X.i d (L.e w) v = v := by
  have hP := (idem_dif L hl X.i d w).one_sub
  constructor
  · rintro ⟨n, h1, h2⟩
    cases n with
    | zero =>
      rw [pow_zero, one_smul, ← map_zero (tv d)] at h1
      rw [tangentVector_injective d h1, map_zero]
    | succ n =>
      rw [actP_tangentVector, ← map_zero (tv d)] at h2
      have h3 := tangentVector_injective d h2
      rw [map_pow, map_sub, map_one, hP.pow_succ_eq n, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at h3
      exact h3.symm
  · intro h
    refine ⟨1, ?_, ?_⟩
    · rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul κ, pow_one, hl, zero_smul, map_zero]
    · rw [actP_tangentVector, pow_one, map_sub, map_one, LinearMap.sub_apply, Module.End.one_apply, h, sub_self, map_zero]
end tang
section lieW
open UnitaryShimuraModels.FiniteAlgebraDimension
variable {W : Type} [Fintype W] [StarRing O] (L : SplitPlaceIdempotents₂ O W)
theorem lieAtPlace_eq_range₂ (X : AbelianSchemeWithAction₂ O κ g) (d : X.X.Lie) (w : W) (D : O →+* Module.End κ d.V)
    (hD : ∀ b, Lie.IsDifferentialOf d d (End.h (X.i b)) (D b)) : L.LieAtPlace w X d = LinearMap.range (D (L.e w)) :=
  le_antisymm (iSup₂_le fun D' hD' => by rw [isDifferential_unique₄ hD' (hD _)])
    (le_iSup₂_of_le (D (L.e w)) (hD _) le_rfl)
variable (hl : (L.l : κ) = 0)
include hl
theorem mem_lieAtPlace_iff (X : AbelianSchemeWithAction₂ O κ g) (d : X.X.Lie) (w : W) (D : O →+* Module.End κ d.V)
    (hD : ∀ b, Lie.IsDifferentialOf d d (End.h (X.i b)) (D b)) (v : d.V) : v ∈ L.LieAtPlace w X d ↔ D (L.e w) v = v := by
  rw [lieAtPlace_eq_range₂ L X d w D hD]
  refine ⟨?_, fun h => ⟨v, h⟩⟩
  rintro ⟨u, rfl⟩
  exact LinearMap.congr_fun (proj_idem L hl D w) u
theorem mem_tangentKernel_iff_tanIn (X : AbelianSchemeWithAction₂ O κ g) {Y : AbS κ g} (d : X.X.Lie) (h : Hom X.X Y) (w : W) (v : d.V) :
    v ∈ L.TangentKernelAtPlace₂ w X d h ↔ TanIn d (L.KernelAtPlace₂ w h) v := by
  have key : TanIn d (L.KernelAtPlace₂ w h) v ↔ Hom.app h _ (tv d v) = 0 ∧ L.IsPrimaryPoint₂ X w (tv d v) := by
    constructor
    · intro H
      have := H span_sq
      simp only [SplitPlaceIdempotents₂.KernelAtPlace₂, tan_eq] at this
      exact this
    · intro H hh
      simp only [SplitPlaceIdempotents₂.KernelAtPlace₂, tan_eq]
      exact H
  rw [key, primary_tangentVector_iff₂ L hl, ← mem_lieAtPlace_iff L hl X d w (actionDifferential₂ X.i d) (isDifferential_actionDifferential₂ X.i d)]
  simp only [SplitPlaceIdempotents₂.TangentKernelAtPlace₂, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h1⟩
    obtain ⟨d'⟩ := (UnitaryShimuraModels.lieEx_holds κ g Y).1
    obtain ⟨D, hD⟩ := exists_isDifferential₃ d d' h
    rw [app_tv_eq_tv_of_isD hD, h2 d' D hD, map_zero]
  · rintro ⟨h1, h2⟩
    refine ⟨h2, fun d' D hD => tangentVector_injective d' ?_⟩
    rw [← app_tv_eq_tv_of_isD hD, h1, map_zero]
end lieW
end MiddleDegreeVanishing.DifferentialTangentAction
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.DualNumberTangentRankBound
variable {κ : Type} [Field κ]
section sqz
variable {Q : Type} [CommRing Q] [Algebra κ Q] (e : Q →ₐ[κ] κ) (I : Ideal Q)
  (he : ∀ q, q - algebraMap κ Q (e q) ∈ I)
def proj : Q →ₗ[κ] I where
  toFun q := ⟨q - algebraMap κ Q (e q), he q⟩
  map_add' a b := Subtype.ext (by simp only [map_add, Submodule.coe_add]; ring)
  map_smul' c a := Subtype.ext (by simp [Algebra.smul_def]; ring)
theorem proj_alg (c : κ) : proj e I he (algebraMap κ Q c) = 0 := Subtype.ext (by simp [proj])
theorem proj_mem (hIe : ∀ q ∈ I, e q = 0) (a : I) : proj e I he a = a := Subtype.ext (by simp [proj, hIe a a.2])
theorem proj_mul (hI : I * I = ⊥) (a b : Q) : proj e I he (a * b) = e a • proj e I he b + e b • proj e I he a := by
  have h0 : (a - algebraMap κ Q (e a)) * (b - algebraMap κ Q (e b)) = 0 := by
    have := Ideal.mul_mem_mul (he a) (he b)
    rwa [hI, Ideal.mem_bot] at this
  apply Subtype.ext
  simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, map_mul, Submodule.coe_add, Submodule.coe_smul_of_tower, Algebra.smul_def]
  linear_combination h0
def dualMap (hI : I * I = ⊥) (μ : I →ₗ[κ] κ) : Q →ₐ[κ] DualNumber κ where
  toFun q := TrivSqZeroExt.inl (e q) + TrivSqZeroExt.inr (μ (proj e I he q))
  map_one' := by
    have : proj e I he 1 = 0 := by rw [← map_one (algebraMap κ Q)]; exact proj_alg e I he 1
    ext <;> simp [this]
  map_mul' a b := by
    ext
    · simp
    · simp [proj_mul e I he hI, TrivSqZeroExt.snd_mul]; ring
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp
  commutes' c := by ext <;> simp [proj_alg, TrivSqZeroExt.algebraMap_eq_inl]
theorem dualMap_mem (hI : I * I = ⊥) (hIe : ∀ q ∈ I, e q = 0) (μ : I →ₗ[κ] κ) (a : I) :
    dualMap e I he hI μ a = TrivSqZeroExt.inr (μ a) := by
  simp [dualMap, hIe a a.2, proj_mem e I he hIe]
end sqz
theorem tensor_decomp {M N ι : Type} [AddCommGroup M] [Module κ M] [AddCommGroup N] [Module κ N] [Fintype ι]
    (b : Module.Basis ι κ N) (z : M ⊗[κ] N) : ∃ a : ι → M, z = ∑ j, a j ⊗ₜ b j := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul m n =>
    refine ⟨fun j => b.repr n j • m, ?_⟩
    conv_lhs => rw [← b.sum_repr n]
    rw [TensorProduct.tmul_sum]
    simp [TensorProduct.smul_tmul]
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨a', rfl⟩ := hy
    exact ⟨a + a', by simp [TensorProduct.add_tmul, Finset.sum_add_distrib]⟩
section mono
variable {A : Type} [CommRing A] [Algebra κ A]
theorem finrank_le_pow [Module.Finite κ A] {n q : ℕ} (y : Fin n → A) (hy : ∀ k, y k ^ q = 0)
    (htop : Algebra.adjoin κ (Set.range y) = ⊤) : Module.finrank κ A ≤ q ^ n := by
  classical
  let s : Finset A := Finset.univ.image (fun a : Fin n → Fin q => ∏ k, y k ^ (a k : ℕ))
  have hs : Submodule.span κ (s : Set A) = ⊤ := by
    refine eq_top_iff.2 fun x hxt => ?_
    clear hxt
    have hx : x ∈ Algebra.adjoin κ (Set.range y) := htop ▸ Algebra.mem_top
    rw [Algebra.adjoin_range_eq_range_aeval] at hx
    obtain ⟨p, rfl⟩ := hx
    change MvPolynomial.aeval y p ∈ _
    induction p using MvPolynomial.induction_on' with
    | monomial u c =>
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp),
        ← Algebra.smul_def]
      refine Submodule.smul_mem _ _ ?_
      by_cases h : ∀ k, u k < q
      · exact Submodule.subset_span (Finset.mem_image.2 ⟨fun k => ⟨u k, h k⟩, Finset.mem_univ _, rfl⟩)
      · push_neg at h
        obtain ⟨k, hk⟩ := h
        rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [← Nat.sub_add_cancel hk, pow_add, hy, mul_zero])]
        exact Submodule.zero_mem _
    | add p p' hp hp' => rw [map_add]; exact Submodule.add_mem _ hp hp'
  calc Module.finrank κ A = Module.finrank κ (Submodule.span κ (s : Set A)) := by rw [hs, finrank_top]
    _ ≤ s.card := finrank_span_finset_le_card s
    _ ≤ _ := Finset.card_image_le.trans (by simp)
theorem adjoin_top {n N : ℕ} (ε : A →ₐ[κ] κ) (y : Fin n → A) (hym : ∀ k, y k ∈ RingHom.ker ε)
    (hgen : ∀ x ∈ RingHom.ker ε, ∃ c : Fin n → κ, x - ∑ k, c k • y k ∈ RingHom.ker ε ^ 2)
    (hN : RingHom.ker ε ^ N = ⊥) : Algebra.adjoin κ (Set.range y) = ⊤ := by
  set m := RingHom.ker ε
  set B := Algebra.adjoin κ (Set.range y)
  have P0 : ∀ x ∈ m, ∃ b ∈ B, b ∈ m ∧ x - b ∈ m ^ 2 := fun x hx => by
    obtain ⟨c, hc⟩ := hgen x hx
    exact ⟨∑ k, c k • y k, Subalgebra.sum_mem _ fun k _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self k)) _,
      Ideal.sum_mem _ fun k _ => Submodule.smul_of_tower_mem _ _ (hym k), hc⟩
  have P : ∀ k, ∀ x ∈ m ^ (k + 1), ∃ b ∈ B, b ∈ m ^ (k + 1) ∧ x - b ∈ m ^ (k + 2) := by
    intro k
    induction k with
    | zero => intro x hx; rw [zero_add, pow_one] at hx ⊢; exact P0 x hx
    | succ k ih =>
      intro x hx
      rw [pow_succ] at hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro a ha c hc
        obtain ⟨b, hbB, hbm, hr⟩ := ih a ha
        obtain ⟨b', hb'B, hb'm, hr'⟩ := P0 c hc
        refine ⟨b * b', Subalgebra.mul_mem _ hbB hb'B, by rw [pow_succ]; exact Ideal.mul_mem_mul hbm hb'm, ?_⟩
        have e : a * c - b * b' = (a - b) * c + b * (c - b') := by ring
        rw [e]
        refine Ideal.add_mem _ ?_ ?_
        · rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ]; exact Ideal.mul_mem_mul hr hc
        · rw [show k + 1 + 2 = (k + 1) + 2 by omega, pow_add]; exact Ideal.mul_mem_mul hbm hr'
      · rintro x y ⟨b, hb, hbm, hr⟩ ⟨b', hb', hb'm, hr'⟩
        exact ⟨b + b', Subalgebra.add_mem _ hb hb', Ideal.add_mem _ hbm hb'm, by
          rw [add_sub_add_comm]; exact Ideal.add_mem _ hr hr'⟩
  have Qj : ∀ j x, ∃ b ∈ B, x - b ∈ m ^ (j + 1) := by
    intro j
    induction j with
    | zero => intro x; exact ⟨algebraMap κ A (ε x), Subalgebra.algebraMap_mem _ _, by simp [m]⟩
    | succ j ih =>
      intro x
      obtain ⟨b, hb, hr⟩ := ih x
      obtain ⟨b'', hb'', -, hr'⟩ := P j _ hr
      exact ⟨b + b'', Subalgebra.add_mem _ hb hb'', by rw [← sub_sub]; exact hr'⟩
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨b, hb, hr⟩ := Qj N x
  have : x - b = 0 := by
    have := Ideal.pow_le_pow_right (I := m) N.le_succ hr
    rwa [hN, Ideal.mem_bot] at this
  rwa [sub_eq_zero.1 this]
end mono
end MiddleDegreeVanishing.DualNumberTangentRankBound
namespace MiddleDegreeVanishing.DualNumberTangentRankBound
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS UnitaryShimuraModels.FiniteAlgebraDimension
variable {κ : Type} [Field κ] {g : ℕ} {X : AbS κ g}
theorem tau_smul_eps_tmul_eq_tv_smul (d : X.Lie) (c : κ) (v : d.V) (h : c • DualNumber.eps ∈ dualNumberEpsIdeal κ) :
    d.τ _ (dualNumberEpsIdeal κ) dualNumberEpsIdeal_mul_self₂ (⟨c • DualNumber.eps, h⟩ ⊗ₜ v) = tv d (c • v) := by
  rw [tangentVector_smul]
  exact (d.nat _ _ (sc c) _ _ dualNumberEpsIdeal_mul_self₂ dualNumberEpsIdeal_mul_self₂ ⟨DualNumber.eps, rfl⟩ _ v
    (TrivSqZeroExt.ext (by simp [sc]) (by simp [sc]))).symm
theorem upper (d : X.Lie) {S : Fn X} {A : Type} [CommRing A] [Algebra κ A] [Module.Finite κ A] {x₀ : X.P A}
    (r : Rep X S A x₀) (ε : A →ₐ[κ] κ) (hε : P.map X ε x₀ = 0) {q : ℕ} (hq0 : 0 < q)
    (hq : ∀ u, ε u = 0 → u ^ q = 0) (U : Submodule κ d.V) (hU : ∀ v, S (DualNumber κ) (tv d v) → v ∈ U) :
    Module.finrank κ A ≤ q ^ Module.finrank κ U := by
  set m := RingHom.ker ε with hm
  let mk := Ideal.Quotient.mkₐ κ (m ^ 2)
  let I : Ideal (A ⧸ m ^ 2) := m.map (Ideal.Quotient.mk (m ^ 2))
  have hI : I * I = ⊥ := by rw [← Ideal.map_mul, ← pow_two, Ideal.map_quotient_self]
  let e : (A ⧸ m ^ 2) →ₐ[κ] κ := Ideal.Quotient.liftₐ (m ^ 2) ε (fun a ha => Ideal.pow_le_self two_ne_zero ha)
  have he : ∀ q, q - algebraMap κ _ (e q) ∈ I := by
    intro q
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    have : Ideal.Quotient.mk (m ^ 2) a - algebraMap κ _ (e (Ideal.Quotient.mk _ a)) =
        Ideal.Quotient.mk _ (a - algebraMap κ A (ε a)) := by simp [e]; rfl
    rw [this]; exact Ideal.mem_map_of_mem _ (by simp [m])
  have hIe : ∀ q ∈ I, e q = 0 := fun q hq =>
    (Ideal.map_le_iff_le_comap.2 (fun a ha => by rw [Ideal.mem_comap, RingHom.mem_ker]; exact ha) :
      I ≤ RingHom.ker e) hq
  have hx1 : P.map X (Ideal.Quotient.mkₐ κ I) (P.map X mk x₀) = 0 := by
    rw [map_map]
    have : (Ideal.Quotient.mkₐ κ I).comp mk = (Algebra.ofId κ _).comp ε := by
      ext a
      change Ideal.Quotient.mk I (Ideal.Quotient.mk (m ^ 2) a) = Ideal.Quotient.mk I (algebraMap κ _ (ε a))
      exact Ideal.Quotient.eq.2 (he _)
    rw [this, ← map_map, hε, map_zero]
  obtain ⟨z, hz⟩ := (d.range _ I hI (P.map X mk x₀)).2 hx1
  let b := Module.Free.chooseBasis κ d.V
  obtain ⟨a, rfl⟩ := DualNumberTangentRankBound.tensor_decomp b z
  have key : ∀ μ : Module.Dual κ I, P.map X ((DualNumberTangentRankBound.dualMap e I he hI μ).comp mk) x₀ =
      tv d (∑ j, μ (a j) • b j) := by
    intro μ
    rw [← map_map, ← hz, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmem : μ (a j) • DualNumber.eps ∈ dualNumberEpsIdeal κ := by simp [dualNumberEpsIdeal]
    rw [d.nat _ _ (DualNumberTangentRankBound.dualMap e I he hI μ) I (dualNumberEpsIdeal κ) hI dualNumberEpsIdeal_mul_self₂ (a j) ⟨_, hmem⟩ (b j)
      (by rw [DualNumberTangentRankBound.dualMap_mem e I he hI hIe]; ext <;> simp)]
    exact tau_smul_eps_tmul_eq_tv_smul d _ _ hmem
  let Ψ : Module.Dual κ I →ₗ[κ] U :=
    { toFun := fun μ => ⟨∑ j, μ (a j) • b j, hU _ (key μ ▸ r.mem _)⟩
      map_add' := fun μ μ' => Subtype.ext (by simp [add_smul, Finset.sum_add_distrib])
      map_smul' := fun c μ => Subtype.ext (by simp [Finset.smul_sum, smul_smul]) }
  have hΨ : Function.Injective Ψ := by
    refine (injective_iff_map_eq_zero Ψ).2 fun μ hμ => ?_
    have h0 : ∑ j, μ (a j) • b j = 0 := congrArg Subtype.val hμ
    have e1 := key μ
    have e2 := key 0
    rw [h0] at e1
    simp only [LinearMap.zero_apply, zero_smul, Finset.sum_const_zero] at e2
    have := r.inj (e1.trans e2.symm)
    ext i
    obtain ⟨a', ha'⟩ := Ideal.Quotient.mk_surjective (i : A ⧸ m ^ 2)
    have h3 := congrArg (fun f : A →ₐ[κ] DualNumber κ => TrivSqZeroExt.snd (f a')) this
    simp only [AlgHom.comp_apply] at h3
    change TrivSqZeroExt.snd (DualNumberTangentRankBound.dualMap e I he hI μ (Ideal.Quotient.mk _ a')) =
      TrivSqZeroExt.snd (DualNumberTangentRankBound.dualMap e I he hI 0 (Ideal.Quotient.mk _ a')) at h3
    have hi : (⟨Ideal.Quotient.mk _ a', ha' ▸ i.2⟩ : I) = i := Subtype.ext ha'
    rw [← hi]
    have := DualNumberTangentRankBound.dualMap_mem e I he hI hIe μ ⟨_, ha' ▸ i.2⟩
    have h4 := DualNumberTangentRankBound.dualMap_mem e I he hI hIe 0 ⟨_, ha' ▸ i.2⟩
    rw [this, h4] at h3
    simpa using h3
  have hfin : Module.Finite κ I :=
    Module.Finite.of_injective ((Submodule.subtype I).restrictScalars κ) Subtype.val_injective
  have hdim : Module.finrank κ I ≤ Module.finrank κ U := by
    rw [← Subspace.dual_finrank_eq]
    exact LinearMap.finrank_le_finrank_of_injective hΨ
  let bI := Module.finBasis κ I
  have hlift : ∀ k, ∃ y ∈ m, Ideal.Quotient.mk (m ^ 2) y = (bI k : A ⧸ m ^ 2) := fun k =>
    (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 (bI k).2
  choose y hym hy using hlift
  have hgen : ∀ x ∈ m, ∃ c : Fin (Module.finrank κ I) → κ, x - ∑ k, c k • y k ∈ m ^ 2 := by
    intro x hx
    have hxI : Ideal.Quotient.mk (m ^ 2) x ∈ I := Ideal.mem_map_of_mem _ hx
    have h1 := congrArg Subtype.val (bI.sum_repr ⟨_, hxI⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at h1
    obtain ⟨c, this⟩ : ∃ c : Fin (Module.finrank κ I) → κ,
        ∑ k, c k • (bI k : A ⧸ m ^ 2) = Ideal.Quotient.mk _ x := ⟨_, h1⟩
    refine ⟨c, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk κ, map_sub, map_sum]
    simp only [map_smul, Ideal.Quotient.mkₐ_eq_mk, hy]
    exact sub_eq_zero.2 this.symm
  have hnoeth : IsNoetherianRing A := isNoetherian_of_tower κ inferInstance
  have hnil : IsNilpotent m := (Ideal.FG.isNilpotent_iff_le_nilradical (IsNoetherian.noetherian m)).2
    (fun u hu => mem_nilradical.2 ⟨q, hq u hu⟩)
  obtain ⟨N, hN⟩ := hnil
  have htop := DualNumberTangentRankBound.adjoin_top ε y hym hgen hN
  calc Module.finrank κ A ≤ q ^ Module.finrank κ I := DualNumberTangentRankBound.finrank_le_pow y (fun k => hq _ (hym k)) htop
    _ ≤ q ^ Module.finrank κ U := Nat.pow_le_pow_right hq0 hdim
end MiddleDegreeVanishing.DualNumberTangentRankBound
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace MiddleDegreeVanishing.KernelSplittingProjector
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.FiniteSubgroupOrder MiddleDegreeVanishing.OrderActionQuasiInverse

variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] (L : SplitPlaceIdempotents₂ O W)

structure Proj (w : W) (n : ℕ) (c : O) : Prop where
  sq : ∃ e : O, c * c - c = e * n
  one : ∃ (j : ℕ) (u v : O), 0 < j ∧ 1 - c = u * (1 - L.e w) ^ j + v * (L.l : O) ^ j
  top : ∃ j : ℕ, (∃ u : O, (1 - L.e w) ^ j * c = u * n) ∧ ∃ u : O, (L.l : O) ^ j * c = u * n

theorem exists_proj [Module.Free ℤ O] [Module.Finite ℤ O] (w : W) {n : ℕ} (hn : 0 < n) : ∃ c, Proj L w n c := by
  let x : Subring.center O := ⟨1 - L.e w, Subring.mem_center_iff.2 fun a => mul_comm _ _⟩
  obtain ⟨j₀, h⟩ := idem_gen x L.l L.prime n hn
  obtain ⟨c, h1, ⟨u, v, h2⟩, h3, h4⟩ := h (j₀ + 1) (Nat.le_succ _)
  exact ⟨c, ⟨h1, ⟨j₀ + 1, u, v, Nat.succ_pos _, h2⟩, ⟨j₀ + 1, h3, h4⟩⟩⟩

variable {R : Type} [CommRing R] {g : ℕ}

def pointAnnihilator₃ {X : AbS R g} (i : O →+* End X) {S : SmallScheme₄} {t : S ⟶ Sp R} (x : X.Pt t) : Ideal O where
  carrier := {b | orderActionOnPoints i b x = 0}
  add_mem' := fun {a b} ha hb => by
    show orderActionOnPoints i (a + b) x = 0
    rw [pt_add, show orderActionOnPoints i a x = 0 from ha, show orderActionOnPoints i b x = 0 from hb, add_zero]
  zero_mem' := by
    show orderActionOnPoints i 0 x = 0
    simp only [orderActionOnPoints]; rw [act_zero]; exact Hom.app_zero _ _
  smul_mem' := fun a b hb => by
    show orderActionOnPoints i (a * b) x = 0
    rw [pt_mul, show orderActionOnPoints i b x = 0 from hb]; exact map_zero _

theorem pt_add' {X : AbS R g} (i : O →+* End X) (c : O) {S : SmallScheme₄} {t : S ⟶ Sp R} (x y : X.Pt t) :
    orderActionOnPoints i c (x + y) = orderActionOnPoints i c x + orderActionOnPoints i c y := by
  simp only [orderActionOnPoints]; exact map_add _ _ _

theorem pt_sub1 {X : AbS R g} (i : O →+* End X) (c : O) {S : SmallScheme₄} {t : S ⟶ Sp R} (x : X.Pt t) :
    orderActionOnPoints i (1 - c) x = x - orderActionOnPoints i c x := by
  have h : orderActionOnPoints i 1 x = orderActionOnPoints i (1 - c) x + orderActionOnPoints i c x := by rw [← pt_add]; congr 1; ring
  rw [pt_one] at h
  rw [eq_sub_iff_add_eq]; exact h.symm

theorem pt_idem {X : AbS R g} (i : O →+* End X) {c e : O} {n : ℕ} (he : c * c - c = e * n) {S : SmallScheme₄} {t : S ⟶ Sp R}
    (x : X.Pt t) (hn : n • x = 0) : orderActionOnPoints i c (orderActionOnPoints i c x) = orderActionOnPoints i c x := by
  have h : orderActionOnPoints i (c * c) x = orderActionOnPoints i (c + e * n) x := by congr 1; linear_combination he
  rw [pt_mul, pt_add, pt_kill _ _ _ _ hn, add_zero] at h
  exact h

theorem primary_iff_projector_fixed {w : W} {n : ℕ} {c : O} (hc : Proj L w n c) (X : AbelianSchemeWithAction₂ O R g) {S : SmallScheme₄} {t : S ⟶ Sp R}
    (x : X.X.Pt t) (hn : n • x = 0) : L.IsPrimaryPoint₂ X w x ↔ orderActionOnPoints X.i c x = x := by
  have hnI : (n : O) ∈ pointAnnihilator₃ X.i x := by
    show orderActionOnPoints _ _ _ = 0
    rw [pt_nat, hn]
  constructor
  · rintro ⟨m, h1, h2⟩
    obtain ⟨j, u, v, hj, e⟩ := hc.one
    obtain ⟨e', he⟩ := hc.sq
    have hl : (L.l : O) ∈ (pointAnnihilator₃ X.i x).radical := ⟨m, by
      show orderActionOnPoints _ _ _ = 0
      rw [← Nat.cast_pow, pt_nat, h1]⟩
    have hy : 1 - L.e w ∈ (pointAnnihilator₃ X.i x).radical := ⟨m, h2⟩
    have hd : 1 - c ∈ (pointAnnihilator₃ X.i x).radical := by
      rw [e]
      exact add_mem (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hy j hj))
        (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hl j hj))
    obtain ⟨K, hK⟩ := hd
    have idem : IsIdempotentElem (Ideal.Quotient.mk (pointAnnihilator₃ X.i x) (1 - c)) := by
      show _ * _ = _
      rw [← map_mul, Ideal.Quotient.eq]
      have h3 : (1 - c) * (1 - c) - (1 - c) = e' * n := by linear_combination he
      rw [h3]; exact Ideal.mul_mem_left _ _ hnI
    have h0 : Ideal.Quotient.mk (pointAnnihilator₃ X.i x) (1 - c) = 0 := by
      rw [← idem.pow_succ_eq K, pow_succ, ← map_pow, Ideal.Quotient.eq_zero_iff_mem.2 hK, zero_mul]
    have h1c : orderActionOnPoints X.i (1 - c) x = 0 := Ideal.Quotient.eq_zero_iff_mem.1 h0
    rw [pt_sub1, sub_eq_zero] at h1c
    exact h1c.symm
  · intro h
    obtain ⟨j, ⟨u, hu⟩, u', hu'⟩ := hc.top
    refine ⟨j, ?_, ?_⟩
    · have h3 : orderActionOnPoints X.i ((L.l : O) ^ j * c) x = 0 := by rw [hu', pt_kill _ _ _ _ hn]
      rw [pt_mul, h, ← Nat.cast_pow, pt_nat] at h3
      exact h3
    · have h3 : orderActionOnPoints X.i ((1 - L.e w) ^ j * c) x = 0 := by rw [hu, pt_kill _ _ _ _ hn]
      rwa [pt_mul, h] at h3

theorem app_act {X Y : AbelianSchemeWithAction₂ O R g} {f : Hom X.X Y.X} (hf : IsOrderLinearHom X.i Y.i f) (b : O) {S : SmallScheme₄} {t : S ⟶ Sp R}
    (x : X.X.Pt t) : Hom.app f _ (orderActionOnPoints X.i b x) = orderActionOnPoints Y.i b (Hom.app f _ x) := by
  simp only [orderActionOnPoints]
  rw [← Hom.comp_app, hf b, Hom.comp_app]

def KernelAwayFromPlace₂ (c : O) {X : AbelianSchemeWithAction₂ O R g} {Y : AbS R g} (φ : Hom X.X Y) : PointSubfunctor₂ X.X :=
  fun _ _ _ x => Hom.app φ _ x = 0 ∧ orderActionOnPoints X.i (1 - c) x = x

theorem kernelAt_iff_projector_fixed {w : W} {n : ℕ} {c : O} (hc : Proj L w n c) {X : AbelianSchemeWithAction₂ O R g} {Y : AbS R g} {φ : Hom X.X Y}
    (hk : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.X.P T), Hom.app φ _ x = 0 → n • x = 0)
    (T : Type) [CommRing T] [Algebra R T] (x : X.X.P T) :
    L.KernelAtPlace₂ w φ T x ↔ Hom.app φ _ x = 0 ∧ orderActionOnPoints X.i c x = x :=
  and_congr_right fun h => primary_iff_projector_fixed L hc X x (hk T x h)

theorem ord_dec [Nontrivial R] {X : AbelianSchemeWithAction₂ O R g} {c e : O} {n : ℕ} (he : c * c - c = e * n) {A B C : PointSubfunctor₂ X.X} {d a b : ℕ}
    (hA : Ord X.X A d) (hB : Ord X.X B a) (hC : Ord X.X C b)
    (hn : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.X.P T), A T x → n • x = 0)
    (hAB : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.X.P T), A T x → B T (orderActionOnPoints X.i c x))
    (hAC : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.X.P T), A T x → C T (orderActionOnPoints X.i (1 - c) x))
    (hBA : ∀ (T : Type) [CommRing T] [Algebra R T] (x y : X.X.P T), B T x → C T y → A T (x + y))
    (hBc : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.X.P T), B T x → orderActionOnPoints X.i c x = x)
    (hC' : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.X.P T), C T x → orderActionOnPoints X.i (1 - c) x = x) : d = a * b := by
  refine ord_mul X.X hA hB hC hBA (fun T _ _ x hx => ⟨_, _, hAB T x hx, hAC T x hx, ?_⟩) ?_
  · rw [pt_sub1]; abel
  · intro T _ _ y z y' z' hy hz hy' hz' eq
    have h0 : ∀ u : X.X.P T, C T u → orderActionOnPoints X.i c u = 0 := by
      intro u hu
      have := hC' T u hu
      rw [pt_sub1, sub_eq_self] at this
      exact this
    have h1 := congrArg (orderActionOnPoints X.i c) eq
    simp only [pt_add'] at h1
    rw [hBc T y hy, hBc T y' hy', h0 z hz, h0 z' hz', add_zero, add_zero] at h1
    exact ⟨h1, by rw [h1] at eq; exact add_left_cancel eq⟩

variable [IsNoetherianRing R] [IsLocalRing R]

theorem ord_fix {X Y : AbelianSchemeWithAction₂ O R g} {φ : Hom X.X Y.X} (hφ : IsLinearWithQuasiInverse φ) {n : ℕ}
    (hn : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.X.P T), Hom.app φ _ x = 0 → n • x = 0)
    {c e : O} (he : c * c - c = e * n) : ∃ d, Ord X.X (fun _ _ _ x => Hom.app φ _ x = 0 ∧ orderActionOnPoints X.i c x = x) d := by
  obtain ⟨hl, ψ, m, hm, hψ⟩ := hφ
  obtain ⟨𝒦, _, _, k₀, hf, hfr, hrep, hu⟩ := KerRep_of isogOf_holds R g X.X Y.X φ ψ m hm hψ
  haveI := hf
  haveI := hfr
  have hk₀ : Hom.app φ _ k₀ = 0 := (hrep 𝒦 k₀).2 ⟨AlgHom.id R 𝒦, pmap_id X.X k₀⟩
  obtain ⟨ε, hε⟩ := (hrep 𝒦 (orderActionOnPoints X.i c k₀)).1 (by rw [app_act hl, hk₀]; exact map_zero _)
  have hnat : ∀ (T : Type) [CommRing T] [Algebra R T] (h : 𝒦 →ₐ[R] T),
      P.map X.X (h.comp ε) k₀ = orderActionOnPoints X.i c (P.map X.X h k₀) := by
    intro T _ _ h
    rw [← pmap_comp, hε]
    exact (Hom.app_res _ _ _ _).symm
  refine ord_of_idem X.X _ 𝒦 k₀ ε ?_ (fun T _ _ x => ?_) hu
  · apply hu 𝒦
    rw [hnat, hε, pt_idem X.i he k₀ (hn _ _ hk₀)]
  · constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨h, rfl⟩ := (hrep T x).1 h1
      exact ⟨h, hu T _ _ (by rw [hnat, h2]), rfl⟩
    · rintro ⟨h, hh, rfl⟩
      exact ⟨(hrep T _).2 ⟨h, rfl⟩, by rw [← hnat, hh]⟩

theorem ord_ker {X Y : AbelianSchemeWithAction₂ O R g} {φ : Hom X.X Y.X} (hφ : IsLinearWithQuasiInverse φ) : ∃ d, Ord X.X (fun _ _ _ x => Hom.app φ _ x = 0) d := by
  obtain ⟨hl, ψ, m, hm, hψ⟩ := hφ
  obtain ⟨𝒦, _, _, k₀, hf, hfr, hrep, hu⟩ := KerRep_of isogOf_holds R g X.X Y.X φ ψ m hm hψ
  exact ⟨_, 𝒦, inferInstance, inferInstance, k₀, hf, hfr, rfl, fun T _ _ x => ⟨hrep T x, hu T⟩⟩

theorem ker_kill {X Y : AbelianSchemeWithAction₂ O R g} {φ : Hom X.X Y.X} {ψ : Hom Y.X X.X} {n : ℕ} (h : Hom.comp ψ φ = n • Hom.id X.X)
    (T : Type) [CommRing T] [Algebra R T] (x : X.X.P T) (hx : Hom.app φ _ x = 0) : n • x = 0 := by
  rw [← Hom.app_nsmul_id, ← h, Hom.comp_app, hx, map_zero]

theorem exists_order_kernelAt₂ [Module.Free ℤ O] [Module.Finite ℤ O] (w : W) {X Y : AbelianSchemeWithAction₂ O R g} {φ : Hom X.X Y.X} (hφ : IsLinearWithQuasiInverse φ) : ∃ d, Ord X.X (L.KernelAtPlace₂ w φ) d := by
  obtain ⟨ψ, m, hm, hψ⟩ := hφ.2
  obtain ⟨c, hc⟩ := exists_proj L w hm
  obtain ⟨e, he⟩ := hc.sq
  obtain ⟨d, hd⟩ := ord_fix hφ (ker_kill hψ) he
  exact ⟨d, ord_congr X.X (fun T _ _ x => (kernelAt_iff_projector_fixed L hc (ker_kill hψ) T x).symm) hd⟩

theorem ker_split {w : W} {n : ℕ} {c : O} (hc : Proj L w n c) {X Y : AbelianSchemeWithAction₂ O R g} {φ : Hom X.X Y.X} (hl : IsOrderLinearHom X.i Y.i φ)
    (hk : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.X.P T), Hom.app φ _ x = 0 → n • x = 0) {D N H : ℕ}
    (hD : Ord X.X (fun _ _ _ x => Hom.app φ _ x = 0) D) (hN : Ord X.X (L.KernelAtPlace₂ w φ) N) (hH : Ord X.X (KernelAwayFromPlace₂ c φ) H) :
    D = N * H := by
  obtain ⟨e, he⟩ := hc.sq
  have e2 : (1 - c) * (1 - c) - (1 - c) = e * n := by linear_combination he
  refine ord_dec he hD hN hH hk (fun T _ _ x hx => ?_) (fun T _ _ x hx => ?_) (fun T _ _ x y hx hy => ?_)
    (fun T _ _ x hx => ((kernelAt_iff_projector_fixed L hc hk T x).1 hx).2) (fun T _ _ x hx => hx.2)
  · exact (kernelAt_iff_projector_fixed L hc hk T _).2 ⟨by rw [app_act hl, hx]; exact map_zero _, pt_idem X.i he x (hk T x hx)⟩
  · exact ⟨by rw [app_act hl, hx]; exact map_zero _, pt_idem X.i e2 x (hk T x hx)⟩
  · show Hom.app φ _ (x + y) = 0
    rw [map_add, hx.1, hy.1, add_zero]

theorem pre_split {w : W} {n : ℕ} {c : O} (hc : Proj L w n c) {X Y Z : AbelianSchemeWithAction₂ O R g} {f : Hom X.X Y.X} {f' : Hom Y.X Z.X}
    (hl : IsOrderLinearHom X.i Y.i f)
    (hk : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.X.P T), Hom.app (Hom.comp f' f) _ x = 0 → n • x = 0)
    (hk' : ∀ (T : Type) [CommRing T] [Algebra R T] (x : Y.X.P T), Hom.app f' _ x = 0 → n • x = 0) {D N H : ℕ}
    (hD : Ord X.X (fun T _ _ x => L.KernelAtPlace₂ w f' T (Hom.app f _ x)) D) (hN : Ord X.X (L.KernelAtPlace₂ w (Hom.comp f' f)) N)
    (hH : Ord X.X (KernelAwayFromPlace₂ c f) H) : D = N * H := by
  obtain ⟨e, he⟩ := hc.sq
  have e2 : (1 - c) * (1 - c) - (1 - c) = e * n := by linear_combination he
  have hcf : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.X.P T), Hom.app f _ x = 0 → n • x = 0 :=
    fun T _ _ x hx => hk T x (by rw [Hom.comp_app, hx]; exact map_zero _)
  have hA : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.X.P T), L.KernelAtPlace₂ w f' T (Hom.app f _ x) →
      Hom.app (Hom.comp f' f) _ x = 0 := fun T _ _ x hx => by rw [Hom.comp_app]; exact hx.1
  refine ord_dec he hD hN hH (fun T _ _ x hx => hk T x (hA T x hx)) (fun T _ _ x hx => ?_) (fun T _ _ x hx => ?_)
    (fun T _ _ x y hx hy => ?_) (fun T _ _ x hx => ((kernelAt_iff_projector_fixed L hc hk T x).1 hx).2) (fun T _ _ x hx => hx.2)
  · refine (kernelAt_iff_projector_fixed L hc hk T _).2 ⟨?_, pt_idem X.i he x (hk T x (hA T x hx))⟩
    rw [Hom.comp_app, app_act hl]
    have h1 := (kernelAt_iff_projector_fixed L hc hk' T _).1 hx
    rw [h1.2, h1.1]
  · have h1 := (kernelAt_iff_projector_fixed L hc hk' T _).1 hx
    refine ⟨?_, pt_idem X.i e2 x (hk T x (hA T x hx))⟩
    rw [app_act hl, pt_sub1, h1.2, sub_self]
  · have hx' := (kernelAt_iff_projector_fixed L hc hk T x).1 hx
    show L.KernelAtPlace₂ w f' T (Hom.app f _ (x + y))
    rw [map_add, hy.1, add_zero]
    refine (kernelAt_iff_projector_fixed L hc hk' T _).2 ⟨by rw [← Hom.comp_app]; exact hx'.1, ?_⟩
    rw [← app_act hl, hx'.2]
end MiddleDegreeVanishing.KernelSplittingProjector
end
end
