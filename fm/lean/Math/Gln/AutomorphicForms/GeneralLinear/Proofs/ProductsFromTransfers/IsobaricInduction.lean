import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.IsobaricSums
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.PlacesInTowers
import Gln.AutomorphicForms.GeneralLinear.Proofs.AlgebraicNumberTheory.PlacesAbove

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.IsobaricInduction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers

theorem q_pos {k : Type} [Field k] [NumberField k] (v : Pl k) : 0 < q v := by
  have := HeightOneSpectrum.one_lt_absNorm v
  simp only [q]; exact_mod_cast (by omega : 0 < Ideal.absNorm v.asIdeal)

theorem roots_scale (f : ℕ) (hf : 0 < f) (z t : ℂ) :
    Polynomial.nthRoots f (z * t ^ f) = (Polynomial.nthRoots f z).map (· * t) := by
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq z hf
  have hζ := Complex.isPrimitiveRoot_exp f hf.ne'
  rw [hζ.nthRoots_eq hα, hζ.nthRoots_eq (α := α * t) (by rw [mul_pow, hα]), Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ => by simp [mul_assoc]

theorem bind_scale (f : ℕ) (hf : 0 < f) (a : Multiset ℂ) (t : ℂ) :
    (a.map (· * t ^ f)).bind (Polynomial.nthRoots f) = (a.bind (Polynomial.nthRoots f)).map (· * t) := by
  rw [Multiset.bind_map, Multiset.map_bind]
  exact Multiset.bind_congr fun z _ => roots_scale f hf z t

section
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]

theorem hfin (v : Pl k) : {w : Pl K | w.under (𝓞 k) = v}.Finite :=
  (PlacesAbove₅.finite_over ({v} : Finset (Pl k))).subset fun w hw => by simpa using hw

theorem ind_eq (b : Sys K) (v : Pl k) : ind K b v =
    ∑ w ∈ (hfin (K := K) v).toFinset, (b w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 k))) := by
  unfold ind
  rw [finsum_mem_eq_finite_toFinset_sum _ (hfin v)]

theorem ind_add (b c : Sys K) : ind (k := k) K (b + c) = ind K b + ind K c := by
  funext v
  rw [Pi.add_apply, ind_eq, ind_eq, ind_eq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun w _ => by rw [Pi.add_apply, Multiset.add_bind]

theorem ind_sh (hpt : RecurrencesAndSeparation.St_pt) (b : Sys K) (y : ℝ) :
    ind (k := k) K (fun w => (b w).map (· * ((q w ^ y : ℝ) : ℂ))) = fun v => (ind K b v).map (· * ((q v ^ y : ℝ) : ℂ)) := by
  funext v
  rw [ind_eq, ind_eq]
  rw [show ∀ m : Multiset ℂ, m.map (· * ((q v ^ y : ℝ) : ℂ)) = Multiset.mapAddMonoidHom (· * ((q v ^ y : ℝ) : ℂ)) m from fun _ => rfl, map_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hw' : w.under (𝓞 k) = v := by simpa using hw
  obtain ⟨hq, hf⟩ := (hpt k K).2.1 w
  have hc : ((q w ^ y : ℝ) : ℂ) = ((q v ^ y : ℝ) : ℂ) ^ w.asIdeal.inertiaDeg (𝓞 k) := by
    have h1 : q w = q v ^ w.asIdeal.inertiaDeg (𝓞 k) := by
      simp only [q]; rw [hq, hw']; push_cast; rfl
    rw [← Complex.ofReal_pow, h1, ← Real.rpow_natCast, ← Real.rpow_mul (q_pos v).le, mul_comm,
      Real.rpow_mul (q_pos v).le, Real.rpow_natCast]
  rw [hc, bind_scale _ hf]; rfl
end

theorem aut_sh {k : Type} [Field k] [NumberField k] (S : Finset (Pl k)) (γ : Sys k) (y : ℝ) (h : Aut S γ) :
    Aut S fun v => (γ v).map (· * ((q v ^ y : ℝ) : ℂ)) := by
  obtain ⟨m, hm, he⟩ := h
  refine ⟨m.map fun x => (x.1 + y, x.2), ?_, fun v hv => ?_⟩
  · intro x hx
    obtain ⟨x', hx', rfl⟩ := Multiset.mem_map.1 hx
    exact hm x' hx'
  · show _ = (γ v).map _
    rw [← he v hv]
    unfold ev
    rw [Multiset.bind_map, Multiset.map_bind]
    refine Multiset.bind_congr fun x _ => ?_
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun z _ => ?_
    simp only [Function.comp]
    rw [Real.rpow_add (q_pos v)]; push_cast; ring

theorem main : RecurrencesAndSeparation.St_pt → St_a0 → AutomorphicSumClosureProperties → InductionsOfSumsAreSums := by
  intro hpt h0 hr k K _ _ _ _ _ S S' γ hst hov ⟨m, hm, he⟩
  have key : ∀ m : Multiset (ℝ × Sys K), IsSum satakeSystemTheory S' m → Aut S (ind K (ev m)) := by
    intro m
    induction m using Multiset.induction_on with
    | empty =>
      intro _
      refine ⟨0, by intro x hx; simp at hx, fun v _ => ?_⟩
      rw [ind_eq]; simp [ev]
    | cons x m ih =>
      intro hm
      have h1 : ev (x ::ₘ m) = (fun w => (x.2 w).map (· * ((q w ^ x.1 : ℝ) : ℂ))) + ev m := by
        funext w; simp [ev, Multiset.cons_bind]
      rw [h1, ind_add, ind_sh hpt]
      obtain ⟨f, hf⟩ := (hm x (Multiset.mem_cons_self x m)).1
      exact (hr k S).2.1 _ _ (aut_sh S _ _ ((h0 k S _).2 (hst.2 f x.2 hf)))
        (ih fun z hz => hm z (Multiset.mem_cons_of_mem hz))
  refine (hr k S).2.2.2.1 _ _ (fun v hv => ?_) (key m hm)
  rw [ind_eq, ind_eq]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hw' : w.under (𝓞 k) = v := by simpa using hw
  rw [he w fun h => hv (hw' ▸ (hov w).1 h)]

end GeneralLinearForms.Proofs₂.IsobaricInduction
