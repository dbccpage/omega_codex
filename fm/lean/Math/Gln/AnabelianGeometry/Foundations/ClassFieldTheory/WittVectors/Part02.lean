import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.WittVectors.TraceOneElement
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR
theorem exists_witt_of_cocycle {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [CharP K p] (H : Subgroup (GK K)) [Fintype (GK K ⧸ H)] (j : ℕ)
    (R : Subring (Cl K)) (b : Cl K) (b1 : ∀ h ∈ H, h b = b) (b2 : ∀ g : GK K, g b ∈ R) (b3 : ∑ q : GK K ⧸ H, q.out b = 1)
    (n : GK K ⧸ H → ℕ) (hn : ∀ (g : GK K) q, n (g • q) ≡ n g + n q [MOD p ^ j]) :
    ∃ y ∈ (WittVector.map (p := p) R.subtype).range, ∀ g : GK K,
      (p : WittVector p (Cl K)) ^ j ∣ WittVector.map (g : Cl K →+* Cl K) y - y - n g := by
  let β : GK K ⧸ H → WittVector p (Cl K) := fun q => WittVector.teichmuller p (q.out b)
  have hβ : ∀ (g : GK K) q, WittVector.map (g : Cl K →+* Cl K) (β q) = β (g • q) := fun g q => by
    simp only [β, WittVector.map_teichmuller, smul_out_apply_of_fixed H b1]; rfl
  have hR : ∀ q, β q ∈ (WittVector.map (p := p) R.subtype).range := fun q =>
    ⟨WittVector.teichmuller p ⟨_, b2 q.out⟩, by rw [WittVector.map_teichmuller]; rfl⟩
  set z := 1 - ∑ q, β q with hz
  have hz1 : (p : WittVector p (Cl K)) ^ j ∣ z ^ j := pow_dvd_pow_of_dvd (witt_dvd_iff_constantCoeff_eq_zero.2 (by
    rw [hz, map_sub, map_one, map_sum, sub_eq_zero]; exact b3.symm)) j
  have hzR : z ∈ (WittVector.map (p := p) R.subtype).range := sub_mem (one_mem _) (sum_mem fun q _ => hR q)
  have hg := geom_sum_mul z j
  set u := ∑ i ∈ Finset.range j, z ^ i with hu
  refine ⟨-u * ∑ q, (n q : WittVector p (Cl K)) * β q, mul_mem (neg_mem (sum_mem fun i _ => pow_mem hzR i))
    (sum_mem fun q _ => mul_mem (natCast_mem _ _) (hR q)), fun g => ?_⟩
  have e1 : ∑ q, β (g • q) = ∑ q, β q := Equiv.sum_comp (MulAction.toPerm g) β
  have e2 : ∑ q, (n (g • q) : WittVector p (Cl K)) * β (g • q) = ∑ q, (n q : WittVector p (Cl K)) * β q :=
    Equiv.sum_comp (MulAction.toPerm g) fun q => (n q : WittVector p (Cl K)) * β q
  have e3 : WittVector.map (g : Cl K →+* Cl K) z = z := by simp only [hz, map_sub, map_one, map_sum, hβ, e1]
  have e4 : WittVector.map (g : Cl K →+* Cl K) u = u := by simp only [hu, map_sum, map_pow, e3]
  have h1 : (p : WittVector p (Cl K)) ^ j ∣ ∑ q, ((n g : WittVector p (Cl K)) + n q - n (g • q)) * β (g • q) :=
    Finset.dvd_sum fun q _ => Dvd.dvd.mul_right (by
      have := map_dvd (Int.castRingHom (WittVector p (Cl K))) (hn g q).dvd
      simpa using this) _
  simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, e1, e2] at h1
  simp only [map_mul, map_neg, e4, map_sum, map_natCast, hβ]
  have := dvd_sub (h1.mul_left (-u)) (hz1.mul_left (n g))
  convert this using 1
  linear_combination (-(n g : WittVector p (Cl K))) * hg + (n g : WittVector p (Cl K)) * u * hz
theorem wittVector_lemma_two_holds : W2 := by
  intro l p _ hp ka K _ _ _ hB M et j ho hj hI
  obtain ⟨_, _⟩ := charP_and_charP_closure hB
  obtain ⟨-, -, _, _, hK⟩ := hB
  have : NeZero (p ^ j) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  obtain ⟨ζ0, h0⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgClosure₃ l) (p ^ j)
  obtain ⟨ζ, rfl⟩ := h0.isUnit (NeZero.ne _)
  have hζ : IsPrimitiveRoot ζ (p ^ j) := IsPrimitiveRoot.coe_units_iff.1 h0
  have h1 : ∀ q : GK K ⧸ et.ker, ∃ i < p ^ j, ζ ^ i = QuotientGroup.kerLift et q := fun q => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact hζ.eq_pow_of_mem_rootsOfUnity ((mem_rootsOfUnity _ _).2 (hj g))
  choose n hn1 hn using h1
  have : Finite (GK K ⧸ et.ker) := Finite.of_injective (fun q => (⟨n q, hn1 q⟩ : Fin (p ^ j))) fun q q' h =>
    QuotientGroup.kerLift_injective et (by rw [← hn, ← hn, Fin.mk.inj h])
  have := Fintype.ofFinite (GK K ⧸ et.ker)
  obtain ⟨b, b1, b2, b3⟩ := exists_integral_trace_eq_one (p := p) hK M et.ker ho hI
  let R : Subring (Cl K) := ⨅ (s : ClosureValuationSubring K) (_ : ∃ x ∈ M, below s = x.1), s.toSubring
  have hR : ∀ a, a ∈ R ↔ ∀ s : ClosureValuationSubring K, (∃ x ∈ M, below s = x.1) → a ∈ s := fun a => by
    simp only [R, Subring.mem_iInf]; rfl
  obtain ⟨y, ⟨y0, hy0⟩, hy⟩ := exists_witt_of_cocycle (p := p) et.ker j R b b1 (fun g => (hR _).2 fun s ⟨x, hx, hs⟩ =>
    b2 x hx _ ((below_comap_galois g s).trans hs)) b3 n (fun g q => by
      rw [hζ.eq_orderOf, ← pow_eq_pow_iff_modEq, pow_add, hn, hn, hn, ← map_mul]
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
      rfl)
  have hfix : ∀ i < j, ∃ e : ℕ, (WittVector.frobenius y - y).coeff i ^ p ^ e ∈ (algebraMap K (Cl K)).range := fun i hi =>
    exists_pow_pow_mem_range_of_galois_fixed _ fun g => by
      have a1 := map_dvd WittVector.frobenius (hy g)
      simp only [map_pow, map_natCast, map_sub] at a1
      have a2 : Ej j (WittVector.map (g : Cl K →+* Cl K) (WittVector.frobenius y - y)) (WittVector.frobenius y - y) := by
        rw [wittVector_congr_iff_pow_dvd_sub, map_sub, wittVector_map_frobenius]
        convert dvd_sub a1 (hy g) using 1; ring
      have := a2 i hi
      rwa [WittVector.map_coeff] at this
  choose! e he using hfix
  let E := (Finset.range j).sup e
  have hE : ∀ i < j, ∃ k : K, algebraMap K (Cl K) k = (WittVector.frobenius y - y).coeff i ^ p ^ E := fun i hi => by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := e) (Finset.mem_range.2 hi))
    have := pow_mem (he i hi) (p ^ d)
    rwa [← pow_mul, ← pow_add, ← hd] at this
  choose! k hk using hE
  refine ⟨WittVector.mk p fun i => if i < j then k i else 0, WittVector.map (iterateFrobenius _ p E) y, ζ,
    ⟨hζ.pow_eq_one, fun i hi => ?_, fun g => ⟨n g, ?_, (hn g).symm⟩⟩, fun x hx i => ?_⟩
  · rw [← wittVector_map_frobenius, ← map_sub]
    simp only [WittVector.map_coeff, WittVector.coeff_mk, if_pos hi, hk i hi, iterateFrobenius_def]
  · have a1 := wittVector_congr_map (iterateFrobenius _ p E) (wittVector_congr_iff_pow_dvd_sub.2 (hy g))
    rw [map_sub, map_natCast] at a1
    convert a1 using 2
    ext i; simp [WittVector.map_coeff, iterateFrobenius_def]
  · simp only [WittVector.coeff_mk]
    split_ifs with hi
    · obtain ⟨s, hs⟩ := FunctionFieldLFunctionRoots.liftEx_holds K x.1
      rw [← hs]
      show algebraMap K (Cl K) _ ∈ s
      rw [hk i hi, ← hy0, ← wittVector_map_frobenius, ← map_sub, WittVector.map_coeff]
      exact pow_mem ((hR _).1 (Subtype.prop _) s ⟨x, hx, hs⟩) _
    · exact zero_mem _

end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
