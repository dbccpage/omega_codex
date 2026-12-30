import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.WittVectors.Characteristic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.AlgebraicClosure
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR
theorem wittVector_lemma_one_holds : W1 := by
  intro l p _ hp ka K _ _ _ hB j w ζ hζ
  obtain ⟨_, _⟩ := charP_and_charP_closure hB
  obtain ⟨y, hy⟩ := exists_pow_dvd_frobenius_sub_self_sub (exists_artinSchreier_root₃ hp.out) (WittVector.map (algebraMap K (Cl K)) w) j
  have hw : ∀ g : GK K, WittVector.map (g : Cl K →+* Cl K) (WittVector.map (algebraMap K (Cl K)) w) =
      WittVector.map (algebraMap K (Cl K)) w := fun g => by ext i; simp [WittVector.map_coeff]
  have h : ∀ g : GK K, ∃ n : ℕ, (p : WittVector p (Cl K)) ^ j ∣ WittVector.map (g : Cl K →+* Cl K) y - y - n := by
    intro g
    apply exists_pow_dvd_sub_natCast_of_frobenius
    have h1 := map_dvd (WittVector.map (p := p) (g : Cl K →+* Cl K)) hy
    simp only [map_pow, map_natCast, map_sub, hw, wittVector_map_frobenius] at h1
    have := dvd_sub h1 hy
    rw [map_sub]
    convert this using 1; ring
  choose n hn using h
  have hmul : ∀ g h : GK K, ζ ^ n (g * h) = ζ ^ n g * ζ ^ n h := by
    intro g h
    rw [← pow_add]
    apply pow_eq_pow_of_wittVector_pow_dvd_sub (k := Cl K) hζ
    have h1 := map_dvd (WittVector.map (p := p) (g : Cl K →+* Cl K)) (hn h)
    simp only [map_pow, map_natCast, map_sub] at h1
    have e : WittVector.map ((g * h : GK K) : Cl K →+* Cl K) y =
        WittVector.map (g : Cl K →+* Cl K) (WittVector.map (h : Cl K →+* Cl K) y) := by
      ext i; simp [WittVector.map_coeff]
    have h2 := hn (g * h)
    rw [e] at h2
    have := dvd_sub (dvd_add h1 (hn g)) h2
    convert this using 1; push_cast; ring
  refine ⟨y, MonoidHom.mk' (fun g => ζ ^ n g) hmul, ⟨hζ, wittVector_congr_iff_pow_dvd_sub.2 hy, fun g => ⟨n g, wittVector_congr_iff_pow_dvd_sub.2 (hn g), rfl⟩⟩, ?_⟩
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset
    (setOf_fixes_finite_family_mem_nhds_one K (Cl K) (fun i : Fin j => y.coeff i)) fun g hg => ?_)
  show ζ ^ n g = 1
  rw [← pow_zero ζ]
  apply pow_eq_pow_of_wittVector_pow_dvd_sub (k := Cl K) hζ
  have h1 : Ej j (WittVector.map (g : Cl K →+* Cl K) y) y := fun i hi => by
    rw [WittVector.map_coeff]; exact hg ⟨i, hi⟩
  have := dvd_sub (wittVector_congr_iff_pow_dvd_sub.1 h1) (hn g)
  convert this using 1; push_cast; ring

end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
