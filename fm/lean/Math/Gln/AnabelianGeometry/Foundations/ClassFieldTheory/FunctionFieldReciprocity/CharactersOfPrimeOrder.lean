import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.FunctionFieldReciprocity.DerivationPoleOrder
import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.Derivations
import Gln.AnabelianGeometry.Foundations.Curves.RepartitionDuality.Duality
import Gln.AnabelianGeometry.Foundations.LFunctions.GaussSums.Nonvanishing
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.FunctionFieldCharacters.DegreeCharacter
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.HeckeCharacterPullback.Main
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.CharactersOfPrimeOrder
open HE HR FieldOfCover IntegralDerivations FunctionFieldLFunctionRoots FunctionFieldLFunctionRoots₂ PoleOrderOfDerivation
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {pi : B.HPlace ka K → Kˣ}
theorem hk {R : Type} [CommMonoid R] (hpi : ∀ V, B.IsUnif V (pi V : K))
    {f D : B.HDiv ka K} {ch : Ide ka K →* Rˣ} (h : IsHeckeCharacterModDivisor f ch) {a : K} (a0 : a ≠ 0) (hD : B.IsDivOf ka K a D) {u : Ide ka K} (hU : IsUnitAtAllPlaces u)
    (h1 : ∀ v ∈ f.support, D v = 0 ∧ Og v (a - ideleComponentFamily u v) (f v)) : ch (piE pi D) * ch u = 1 := by
  let x : Ide ka K := ⟨fun _ => Units.mk0 a a0, D.finite_support.subset fun v hv e => hv (by simp [hD v _ (hpi v), e])⟩
  have hu : IsUnitAtAllPlaces (x * (piE pi D * u)⁻¹) := fun v => by
    have := B.Voc_unif_ne_zero v (hpi v)
    simp [x, piE, hD v _ (hpi v), zpow_ne_zero _ this, hU v]
  have := h.2.2.2 (x * (piE pi D * u)⁻¹) (Subgroup.subset_closure ⟨hu, fun v => by
    by_cases e : f v = 0
    · rw [e]; exact BoundedPoleProjection.of_mem (sub_mem ((v.1.valuation_le_one_iff _).1 (hu v).le) (one_mem _))
    · have := h1 v (Finsupp.mem_support_iff.2 e)
      have h2 := BoundedPoleProjection.mul this.2 (BoundedPoleProjection.of_mem (v := v) (x := (ideleComponentFamily u v)⁻¹)
        ((v.1.valuation_le_one_iff _).1 (by rw [map_inv₀]; exact (inv_eq_one.2 (hU v)).le)))
      rw [sub_mul, mul_inv_cancel₀ (show ideleComponentFamily u v ≠ 0 from Units.ne_zero _), add_zero] at h2
      simpa [ideleComponentFamily, x, piE, this.1] using h2⟩)
  rwa [map_mul, h.2.2.1 x ⟨_, fun _ => rfl⟩, one_mul, map_inv, inv_eq_one, map_mul] at this
theorem agree {ι G : Type} [CommGroup G] (h h' : (ι →₀ ℤ) → G) (a : ∀ D E, h (D + E) = h D * h E) (a' : ∀ D E, h' (D + E) = h' D * h' E)
    (D : ι →₀ ℤ) (e : ∀ v, D v ≠ 0 → h (Finsupp.single v 1) = h' (Finsupp.single v 1)) : h D = h' D := by
  let H : (ι →₀ ℤ) →+ Additive G := AddMonoidHom.mk' (fun D => Additive.ofMul (h D)) a
  let H' : (ι →₀ ℤ) →+ Additive G := AddMonoidHom.mk' (fun D => Additive.ofMul (h' D)) a'
  change H D = H' D
  rw [← Finsupp.sum_single D, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [← Finsupp.smul_single_one, map_zsmul, map_zsmul]
  congr 1
  exact e v (Finsupp.mem_support_iff.1 hv)
theorem bd {ι : Type} (S : Finset ι) (N : ι → ℤ) : ∃ n : ℕ, ∀ v ∈ S, N v ≤ n :=
  ⟨S.sup fun v => (N v).toNat, fun v hv => by
    have := Finset.le_sup (f := fun v => (N v).toNat) hv
    omega⟩
theorem cmp {R : Type} [CommMonoid R] (hB : FunctionFieldBasicProperties ka K) (hpi : ∀ V, B.IsUnif V (pi V : K)) {f : B.HDiv ka K} {c : Ide ka K →* Rˣ} (hc : IsHeckeCharacterModDivisor f c)
    (S : Finset (B.HPlace ka K)) (x : B.HPlace ka K) (hx : x ∈ S) (hf : f.support ⊆ S) (h : B.HDiv ka K → Rˣ) (a : ∀ D E, h (D + E) = h D * h E)
    (e : ∀ v ∉ S, h (Finsupp.single v 1) = c (piE pi (Finsupp.single v 1))) (N : B.HPlace ka K → ℤ)
    (k : ∀ a D, a ≠ 0 → B.IsDivOf ka K a D → (∀ v ∈ S, v ≠ x → Og v (a - 1) (N v)) → h D = 1)
    (u : Ide ka K) (hU : IsUnitAtAllPlaces u) (hu : ∀ v, v ≠ x → ideleComponentFamily u v = 1) : c u = 1 := by
  obtain ⟨n, hn⟩ := bd S fun v => max 1 (max (f v) (N v))
  obtain ⟨b, hb⟩ := hB.2.2.2.2.2.2.2.1 S (ideleComponentFamily u) (fun v => pi v) n fun v _ => hpi v
  have hb' : ∀ v ∈ S, Og v (b - ideleComponentFamily u v) n := fun v hv => (og_iff_valuation_le_unif_zpow v (hpi v) _ _).2 (hb v hv)
  have b1 : ∀ v ∈ S, v.1.valuation b = 1 := fun v hv => by
    have := BoundedPoleProjection.lt ⟨_, hpi v⟩ (BoundedPoleProjection.mono (hb' v hv) (n := 1) (by have := hn v hv; omega))
    rw [← hU v] at this ⊢
    exact Valuation.map_eq_of_sub_lt _ this
  have b0 : b ≠ 0 := fun z => by simpa [z] using b1 x hx
  obtain ⟨D, hD⟩ := hB.2.2.2.2.1 b b0
  have D0 : ∀ v ∈ S, D v = 0 := fun v hv => divisor_apply_eq_zero_of_valuation_eq_one₂ pi hpi hD (b1 v hv)
  have h1 := hk hpi hc b0 hD hU fun v hv => ⟨D0 v (hf hv), BoundedPoleProjection.mono (hb' v (hf hv)) (by have := hn v (hf hv); omega)⟩
  have h2 := k b D b0 hD fun v hv hvx => by
    rw [← hu v hvx]; exact BoundedPoleProjection.mono (hb' v hv) (by have := hn v hv; omega)
  have h3 := agree h (fun D => c (piE pi D)) a (fun D E => by rw [uniformizerIdele_add, map_mul]) D fun v hv => e v fun hS => hv (D0 v hS)
  rwa [← h3, h2, one_mul] at h1
theorem wild (hD : DD) (hI : FieldOfCoverExists) (hA : A0) {l p : ℕ} [Fact l.Prime] (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hpi : ∀ V, B.IsUnif V (pi V : K))
    (et : GK K →* (ProductFormulaTraceTheory.PadicAlgClosure₃ l)ˣ) (ho : IsOpen (et.ker : Set (GK K))) (hp : ∀ g, et g ^ p = 1) (M : Finset (B.HPlace ka K)) (x : B.HPlace ka K)
    (h : B.HDiv ka K → (ProductFormulaTraceTheory.PadicAlgClosure₃ l)ˣ) (a : ∀ D E, h (D + E) = h D * h E) (e : ∀ v ∉ M, ∀ g, IsFrobeniusOverPlace v g → et g = h (Finsupp.single v 1))
    (N : B.HPlace ka K → ℤ) (k : ∀ a D, a ≠ 0 → B.IsDivOf ka K a D → (∀ v ∈ M, v ≠ x → Og v (a - 1) (N v)) → h D = 1)
    (s : ClosureValuationSubring K) (hs : below s = x.1) (i : GK K) (hi : InertAt i s) : et i = 1 := by
  by_contra hne
  have ⟨pp, _, _, _, hK⟩ := hB
  have : Fact p.Prime := ⟨pp⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (Cl K) p := charP_of_injective_algebraMap (algebraMap K _).injective p
  have hb := base_holds ka K hK
  obtain ⟨φ₀, y₀, h1, h2, h3⟩ := root p (lk hI hB) et ho hp i hne
  obtain ⟨E₀, hE0, hE1⟩ := BoundedPoleProjection.pole hb φ₀
  obtain ⟨b, hr⟩ := red p hb x (E₀ x).toNat φ₀ (by rw [Int.toNat_of_nonneg (hE0 x)]; exact hE1 x)
  have h1' : (y₀ + algebraMap K _ b) ^ p - (y₀ + algebraMap K _ b) = algebraMap K _ (φ₀ + (b ^ p - b)) := by
    rw [add_pow_char, map_add, map_sub, map_pow, ← h1]; ring
  have h2' : ∀ g : GK K, g (y₀ + algebraMap K _ b) - (y₀ + algebraMap K _ b) = g y₀ - y₀ := fun g => by
    rw [map_add, g.commutes]; ring
  generalize y₀ + algebraMap K (Cl K) b = y at h1' h2'
  generalize φ₀ + (b ^ p - b) = φ at hr h1'
  rcases hr with hr | ⟨m, hm, hr, hr'⟩
  · have hy : y ∈ s := by
      by_contra hy
      rw [← s.valuation_le_one_iff, not_le] at hy
      have h4 := lt_self_pow₀ hy pp.one_lt
      rw [← map_pow] at h4
      have h5 : algebraMap K (Cl K) φ ∈ s := by rw [← hs] at hr; exact hr
      rw [← h1', ← s.valuation_le_one_iff, Valuation.map_sub_eq_of_lt_left _ h4] at h5
      exact absurd (hy.trans h4) (not_lt.2 h5)
    have := hi.2 y hy
    rw [h2', h2] at this
    simp at this
  have m1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 fun z => hm (z ▸ dvd_zero p)
  obtain ⟨δ, d1, d2, -⟩ := hD l p ka K hB x _ (hpi x)
  have d3 := der p (hpi x) hm hr hr' δ d1 d2
  obtain ⟨E, hE0, hE1⟩ := BoundedPoleProjection.pole hb φ
  obtain ⟨ψ₀, hψ⟩ := psi p (Cl K) (ProductFormulaTraceTheory.PadicAlgClosure₃ l) (et i) (by rw [← Units.val_pow_eq_pow_val, hp, Units.val_one])
  have hM : ∀ V, V ∈ E.support.filter (fun V => φ ∉ V.1) ↔ φ ∉ V.1 := fun V => by
    rw [Finset.mem_filter, and_iff_right_iff_imp, Finsupp.mem_support_iff]
    exact fun hn z => hn (BoundedPoleProjection.mem ⟨_, hpi V⟩ (by simpa [z] using hE1 V))
  have hx := (hM x).2 fun z => hr' (BoundedPoleProjection.mono (BoundedPoleProjection.of_mem z) (by omega))
  obtain ⟨g, K0, om, ψ, f, c, hE, hK0, hc, hf, hG, hu⟩ := hA l p ka K hB pi _ φ y ψ₀ et hpi hM
    ⟨δ, fun z => d3 (z ▸ BoundedPoleProjection.zero)⟩ h1' (by have := hψ 1; rw [Nat.cast_one, pow_one] at this; rw [this]; simpa using hne) fun g => by
      obtain ⟨n, hn, hn'⟩ := h3 g
      rw [h2', hn, add_sub_cancel_left, hψ, hn', Units.val_pow_eq_pow_val]
  generalize E.support.filter (fun V => φ ∉ V.1) = M' at hx hf hG hu
  have k0 : K0 x < -m := not_le.1 fun z => d3 (BoundedPoleProjection.mono ((og_iff_valuation_le_unif_zpow x (hpi x) _ _).2 (hK0 x δ d1).le) z)
  obtain ⟨w, hw, hw'⟩ := LocalFunctionalDuality.exists_weilDifferentialLocalForm_ne_zero hE.2.1 pi hpi x
  obtain ⟨r, hr1⟩ := AddChar.ne_one_iff.1 hE.2.2.1
  have z1 := weilDifferentialLocalForm_smul om pi K0 x (r / weilDifferentialLocalForm om pi K0 x w) w
  rw [div_mul_cancel₀ _ hw'] at z1
  have z2 := BoundedPoleProjection.mono (BoundedPoleProjection.mul (BoundedPoleProjection.pw (hpi x) (-(K0 x) - 1)) (BoundedPoleProjection.of_mem (mul_mem (x.2.1 (r / weilDifferentialLocalForm om pi K0 x w)) hw))) (n := m) (by omega)
  generalize algebraMap ka K (r / weilDifferentialLocalForm om pi K0 x w) * w = w' at z1 z2
  unfold weilDifferentialLocalForm at z1
  generalize (pi x : K) ^ (-(K0 x) - 1) * w' = z at z1 z2
  have z3 : x.1.valuation (1 + z) = 1 := Valuation.map_one_add_of_lt _ (BoundedPoleProjection.lt ⟨_, hpi x⟩ (BoundedPoleProjection.mono z2 (by omega)))
  have z0 : 1 + z ≠ 0 := fun q => by simp [q] at z3
  let u : Ide ka K := ⟨Function.update 1 x (Units.mk0 _ z0), (Set.finite_singleton x).subset fun v hv => by
    by_contra q; exact hv (by simp [Function.update_of_ne q])⟩
  have u1 : ∀ v, v ≠ x → ideleComponentFamily u v = 1 := fun v q => by simp [ideleComponentFamily, u, Function.update_of_ne q]
  have u2 : ideleComponentFamily u x = 1 + z := by simp [ideleComponentFamily, u]
  have c1 := cmp hb hpi hc (M ∪ M') x (Finset.mem_union_right _ hx) (hf.trans Finset.subset_union_right) h a (fun v hv => by
    obtain ⟨g, hg⟩ := IdeleDegreeCharacter.exists_isFrobeniusOverPlace hK v
    rw [Finset.mem_union, not_or] at hv
    rw [← e v hv.1 g hg, hG.2.2 v hv.2 g hg]) N (fun a D a0 hD q => k a D a0 hD fun v hv => q v (Finset.mem_union_left _ hv)) u (fun v => by
      change v.1.valuation (ideleComponentFamily u v) = 1
      by_cases q : v = x
      · rw [q, u2, z3]
      · rw [u1 v q, map_one]) u1
  have c2 := hu u (fun v => if v = x then m else E v + 1) fun v => by
    by_cases q : v = x
    · rw [q, if_pos hx, if_pos rfl, u2, add_sub_cancel_left]
      exact ⟨z2, BoundedPoleProjection.mono hr (by omega)⟩
    · rw [if_neg q, u1 v q, sub_self]
      split_ifs
      · exact ⟨BoundedPoleProjection.zero, BoundedPoleProjection.mono (hE1 v) (by have := hE0 v; omega)⟩
      · rfl
  have c3 : (fun v => ideleComponentFamily u v - 1) = Function.update (0 : B.HPlace ka K → K) x z := funext fun v => by
    by_cases q : v = x
    · rw [q, u2]; simp
    · rw [u1 v q, Function.update_of_ne q]; simp
  rw [c1, c3, z1] at c2
  exact hr1 c2.symm
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.CharactersOfPrimeOrder
