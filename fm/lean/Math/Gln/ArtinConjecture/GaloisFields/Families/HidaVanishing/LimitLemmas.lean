import Gln.ArtinConjecture.GaloisFields.Families.AxisMap.CompletedGroupRings
import Gln.ArtinConjecture.GaloisFields.Families.CompletedUltrapower.FiniteOrderCharacters
import Gln.ArtinConjecture.GaloisFields.Families.Statements.Defs
set_option autoImplicit false
set_option maxHeartbeats 800000
open Filter Polynomial Topology
noncomputable section
namespace ArtinGaloisProofs.HidaNearRoots
open ArtinGalois.Fam ArtinSoluble
open DworkFamily.St (Ql)

theorem near_root {K : Type} [NormedField K] [IsAlgClosed K] (f : K[X]) (hf : f.Monic) (hd : 0 < f.natDegree)
    (r : K) : ∃ ρ, f.IsRoot ρ ∧ ‖r - ρ‖ ^ f.natDegree ≤ ‖f.eval r‖ := by
  classical
  have hcard : Multiset.card f.roots = f.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hne : f.roots ≠ 0 := by
    intro h; rw [h, Multiset.card_zero] at hcard; omega
  obtain ⟨ρ, hρ, hmin⟩ := Multiset.exists_min_image (fun ρ => ‖r - ρ‖₊) hne
  refine ⟨ρ, (mem_roots hf.ne_zero).1 hρ, ?_⟩
  have hprod : f.eval r = (f.roots.map fun a => r - a).prod := by
    conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hf hcard]
    rw [eval_multiset_prod, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro a _
    simp
  have key : ‖r - ρ‖₊ ^ f.natDegree ≤ ‖f.eval r‖₊ := by
    rw [hprod, ← hcard, show ‖(Multiset.map (fun a => r - a) f.roots).prod‖₊ =
      nnnormHom (α := K) (Multiset.map (fun a => r - a) f.roots).prod from rfl,
      map_multiset_prod (nnnormHom (α := K)), Multiset.map_map]
    have h2 := Multiset.pow_card_le_prod (s := f.roots.map ((nnnormHom (α := K)) ∘ fun a => r - a)) (a := ‖r - ρ‖₊)
      (by
        intro x hx
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
        exact hmin a ha)
    rwa [Multiset.card_map] at h2
  exact_mod_cast key

theorem eval_sum_le {A K : Type} [CommRing A] [CommRing K] (x : A →+* K) (Q : A[X]) (d : ℕ)
    (hd : Q.natDegree ≤ d) (z : K) :
    (Q.map x).eval z = ∑ i ∈ Finset.range (d + 1), x (Q.coeff i) * z ^ i := by
  rw [eval_eq_sum_range' (n := d + 1)]
  · simp [coeff_map]
  · exact Nat.lt_succ_of_le (natDegree_map_le.trans hd)

theorem tendsto_eval_var {A K : Type} [CommRing A] [NormedField K] (x : A →+* K) (m : ℕ → A[X]) (P : A[X])
    (F : Filter ℕ) (hc : ∀ i, Tendsto (fun n => x ((m n).coeff i)) F (𝓝 (x (P.coeff i))))
    (hd : ∀ᶠ n in F, (m n).natDegree ≤ P.natDegree) (β : ℕ → K) (r : K) (hβ : Tendsto β F (𝓝 r)) :
    Tendsto (fun n => ((m n).map x).eval (β n)) F (𝓝 ((P.map x).eval r)) := by
  rw [eval_sum_le x P P.natDegree le_rfl]
  have h : Tendsto (fun n => ∑ i ∈ Finset.range (P.natDegree + 1), x ((m n).coeff i) * β n ^ i) F
      (𝓝 (∑ i ∈ Finset.range (P.natDegree + 1), x (P.coeff i) * r ^ i)) :=
    tendsto_finsetSum _ fun i _ => (hc i).mul (hβ.pow i)
  refine h.congr' ?_
  filter_upwards [hd] with n hn
  rw [eval_sum_le x (m n) P.natDegree hn]

theorem norm_O' {B : Base} (c : Coef B) (o : c.O) : ‖(o : Ql B.p)‖ ≤ 1 := by
  have h := o.2.2
  exact (Valuation.mem_valuationSubring_iff _ _).1 h

theorem norm_p' (B : Base) : ‖(B.p : Ql B.p)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[B.p] (Ql B.p)), norm_algebraMap']
  exact Padic.norm_p_lt_one

theorem cont_of_fin {p : ℕ} [Fact p.Prime] {O : Subring (PadicAlgCl p)} {G : Type} [CommGroup G] [TopologicalSpace G]
    [IsFiniteZpModule p G] [PComplete p O] {d : ℕ} (e : G ≃ₜ* Multiplicative (Fin d → ℤ_[p]))
    (F : Iwasawa O G →+* PadicAlgCl p) (hA : ∀ o : O, F (algebraMap O _ o) = o)
    (hG : ∀ g, IsOfFinOrder (F (Iwasawa.of O g))) :
    ∃ (η : G →* (PadicAlgCl p)ˣ) (U : OpenSubgroup G) (hU : ∀ g ∈ U, η g = 1),
      IsOfFinOrder η ∧ (∀ g, (η g : PadicAlgCl p) = F (Iwasawa.of O g)) ∧ F = ArtinGaloisProofs.CharFieldExtFamilyAxis.evU η U hU := by
  obtain ⟨η, hηf, hη⟩ := ArtinGaloisProofs.F8_zero.exists_fin_char (RingHom.id (PadicAlgCl p)) e F hG
  obtain ⟨M, hM, hMe⟩ := isOfFinOrder_iff_pow_eq_one.1 hηf
  have hopen := ArtinGaloisProofs.F8_zero.isOpen_ker_of_pow e hM η hMe
  let U : OpenSubgroup G := ArtinGaloisProofs.F8_zero.kerOpenSubgroup η hopen
  have hU : ∀ g ∈ U, η g = 1 := fun g hg => hg
  refine ⟨η, U, hU, hηf, fun g => hη g, ?_⟩
  refine ArtinGaloisProofs.F8_zero.ringHom_ext_open (p := p) U ?_ ?_ ?_
  · intro g hg; rw [← hη g, hU g hg]; rfl
  · intro a; rw [ArtinGaloisProofs.CharFieldExtFamilyAxis.evU_algebraMap]; exact hA a
  · intro g; rw [ArtinGaloisProofs.CharFieldExtFamilyAxis.evU_of]; exact (hη g).symm

theorem tendsto_of_pow {F : Filter ℕ} (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) {d : ℕ} (hd : 0 < d)
    (h : Tendsto (fun n => a n ^ d) F (𝓝 0)) : Tendsto a F (𝓝 0) := by
  have hd' : (d : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hd.ne')
  have h2 := h.rpow_const (p := (d : ℝ)⁻¹) (Or.inr (by positivity))
  rw [Real.zero_rpow hd'] at h2
  refine h2.congr fun n => ?_
  exact Real.pow_rpow_inv_natCast (ha n) hd.ne'

end ArtinGaloisProofs.HidaNearRoots
