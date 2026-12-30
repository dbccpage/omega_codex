import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.CriticalTwists.Level
noncomputable section
namespace ArtinSoluble.C.Mix.UnitEquationBranches
open Wt0 System
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K : LimitField p} {T T₀ T₀' : Set (Place p)} {fr : Frame t K} {z : P.Roots p}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Coef p W]
  {fr' : Frame t.bar K} {u u' : (GQ → ℤ) → ℂ_[p]} {F Δ : fr.Form T W} {d δ : Iwasawa W (Cl K.toSubgroup T)}

theorem unitEq (I : Imports W fr z u T₀) (I' : Imports W fr' z u' T₀') (wide : Wide t K T₀) (hT : IsLevel K T) (k : T₀ ⊆ T) (hδ : IsUnit δ)
    (form : fr.IsForm F) (hF : fr.IsZeta z u d (δ • F)) (xi : fr.IsXi Δ) (reg : d ∈ nonZeroDivisors _) (χ₀) (h : IsPt T χ₀) (fin : IsOfFinOrder χ₀) :
    UnitEq χ₀ F (d • Δ) := by
  have E := I.setup wide le_rfl
  have := zpFinite hT
  have et := (wide_mono wide hT k).et
  obtain ⟨Δ, hΔ, rfl⟩ : ∃ Δ' : ∀ T, fr.Form T W, AllXi Δ' ∧ Δ' T = Δ := by
    classical
    choose! Δ' hΔ using fun T => fr.exists_isXi (T := T) W I.odd I.good I.le
    refine ⟨Function.update Δ' T Δ, fun S a b => ?_, by simp⟩
    obtain rfl | n := eq_or_ne S T
    exacts [by simpa, by simpa [n] using hΔ S a b]
  obtain ⟨_, e, -, he, -, -, ue, -⟩ := exists_eta fr I.good I.le I.fixed I.mu fr'
  choose α αD α1 using fun i => exists_eps K (E.place i)
  have inf : ∀ i, ¬ IsOfFinOrder (toCl _ T (α i)) := fun i f => by
    obtain ⟨n, n0, k⟩ := f.exists_pow_eq_one
    have := pt_congr (pt_mono he hT.pPlaces_subset) (g := α i ^ n) (g' := 1) (by simpa)
    rw [map_one, ← up_one, ue] at this
    exact α1 i n n0.ne' (padic_injective (Z.ofZp p) (by simpa using this))
  obtain ⟨N, F', hF'⟩ := E.zeta α α fun i => ⟨αD i, αD i⟩
  obtain ⟨𝔽, _, tw, b, G⟩ := E.gen hT k h fin
  refine (G.transfer form (isForm_smul (E.form hΔ hT k) d) hT le_rfl (Crit.hasEq I I' wide hΔ hF' hT k h fin)
    (G.regular (mul_mem reg (pow_mem (den_regular hT inf inf) N))) hδ.unit⁻¹.isUnit fun χ c a n => ?_).imp fun μ h => ⟨h.1, h.2.1 trivial, h.2.2⟩
  rw [map_mul, mul_ne_zero_iff] at n
  have v := hF.at_zero I.zeta.unit I.good I.uniform (E.H.zero ⟨.one hT, I.le, et⟩) I.le I.fixed hT et a.toIsPt a.fin n.1 a.sen
  rw [Wt0.val_smul, ← eq_inv_mul_iff_mul_eq₀ (hδ.map (ev T W χ)).ne_zero] at v
  rw [Wt0.val_smul, Wt0.val_smul, hF'.val T hT k χ c a, map_units_inv, hδ.unit_spec, v]
  have : ∀ {w a b u x y : 𝕌 p}, b ≠ 0 → ∃ r, w * (u * a * x) = r * (u * b * x) ∧ w * (a * y) = r * (b * y) := fun {w a b _ _ _} n =>
    ⟨w * a / b, by clear * - n; constructor <;> field_simp⟩
  exact this n.2

theorem eval_homogenize {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (μ : Polynomial R) (v) :
    (μ.homogenize μ.natDegree).eval₂ f v = hm f μ (v 0) (v 1) := by
  simp [Polynomial.homogenize, hm, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finsupp.prod_fintype, mul_assoc]

theorem all_branches (hT : IsLevel K T) (h : ∀ χ₀, IsPt T χ₀ → IsOfFinOrder χ₀ → UnitEq χ₀ F Δ) : ∃ μ : Polynomial _, μ.Monic ∧ IsUnit (μ.coeff 0) ∧
    ∀ I χ c, IsPt T χ → fr.BK I χ c → (μ.homogenize μ.natDegree).eval₂ (ev T W χ).toRingHom ![val F χ c, val Δ χ c] = 0 := by
  classical
  have := zpFinite hT
  let G := CommGroup.torsion (Cl K.toSubgroup T)
  have := Fintype.ofFinite (G →* (Qp p)ˣ)
  let On (b : G →* (Qp p)ˣ) (χ : Z.Twist K) := IsPt T χ ∧ ∀ g m, b ⟨toCl _ T g, m⟩ = χ g
  have : ∀ b, ∃ μ : Polynomial _, μ.Monic ∧ IsUnit (μ.coeff 0) ∧
      ∀ I χ c, On b χ → fr.BK I χ c → hm (ev T W χ).toRingHom μ (val F χ c) (val Δ χ c) = 0 := fun b => by
    by_cases ex : ∃ χ, On b χ
    swap; exact ⟨1, Polynomial.monic_one, by simp, fun _ χ _ o => (ex ⟨χ, o⟩).elim⟩
    obtain ⟨ψ, pt, o⟩ := ex
    obtain ⟨χ₀, p0, fin, br⟩ := exists_fin_branch hT pt
    exact (h χ₀ p0 fin).imp fun μ k => ⟨k.1, k.2.1, fun I χ c a => k.2.2 I χ c ⟨a.1, fun g m => (a.2 g m).symm.trans ((o g m).trans (br.eq g m))⟩⟩
  choose μ mo un root using this
  have mp := fun s => Polynomial.monic_prod_of_monic s μ fun b _ => mo b
  refine ⟨∏ b, μ b, mp _, by rw [Polynomial.coeff_zero_prod]; exact IsUnit.prod_univ_iff.2 un, fun I χ c pt bk => ?_⟩
  obtain ⟨f, hf⟩ := PointsOnArcs.descend pt
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (f.toMonoidHom.comp G.subtype)), (mo _).natDegree_mul (mp _),
    Polynomial.homogenize_mul _ _ le_rfl le_rfl, MvPolynomial.eval₂_mul, eval_homogenize]
  exact mul_eq_zero_of_left (root _ I χ c ⟨pt, fun g _ => hf g⟩ bk) _

end ArtinSoluble.C.Mix.UnitEquationBranches
