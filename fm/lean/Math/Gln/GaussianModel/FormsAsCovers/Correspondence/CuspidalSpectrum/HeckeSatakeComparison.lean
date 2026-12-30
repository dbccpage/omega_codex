import Gln.GaussianModel.FormsAsCovers.Correspondence.CuspidalSpectrum.AdelicComparison
import Gln.GaussianModel.FormsAsCovers.Correspondence.CuspidalSpectrum.Tamagawa
import Gln.GaussianModel.Ramanujan.BaseChange.Whittaker.NormsToLattices

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Close.Spectrum
open NumberField AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Family
open RamanujanBound.Cusp (GA LatAt latFun)
open RamanujanBound.Statement (matrixAt HasSatake maximalCompact)
open RamanujanBound.Lat (std)
open scoped Pointwise

variable {k : Type} [Field k] [NumberField k] {n j : ℕ} {v : Place k} {g : G k n} {φ : G k n → ℂ} {α : Fin n → ℂ}

theorem hasOrder_iff : HasOrder g v j ↔ locPart v g • std _ _ n ∈ subs j (std _ _ n : LatAt n v) := by
  rw [mem_sublattices, SteinbergForms.Analysis.Standard.le_std, RamanujanBound.Lat.level_std, zero_sub]
  refine and_congr (forall₂_congr fun _ _ => Grp.divides_zero) ?_
  obtain ⟨a, e⟩ : ∃ a : ℤ, Valued.v (locPart v g).1.det = WithZero.exp a :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff _).2 (locPart v g).det.ne_zero)).symm⟩
  have h := GaussianFoundations.Ideles.one_lt_pnorm' v
  rw [show g.1.det.2 v = (locPart v g).1.det from (compAt v).map_det _, e, WithZero.exp_inj,
    zpow_right_injective₀ (one_pos.trans h) h.ne' ((GaussianFoundations.Ideles.norm_eq_zpow e).symm.trans (RamanujanBound.Change.Whittaker.norm_det _))]

theorem mem_congruence : g ∈ congruence n {v} 0 ↔ g ∈ SubgroupAtPlaces k n {some v} ∧ locPart v g ∈ maximalCompact n v :=
  mem_Cong_single.trans (.and .rfl (hasOrder_iff.trans (mem_sublattices_zero.trans RamanujanBound.Lat.smul_std_eq)))

variable [IsImaginaryQuadratic k]

theorem mem_At (a : GL (Fin n) (v.adicCompletion k)) : toG (matrixAt v a) ∈ SubgroupAtPlaces k n {some v}
  | none, _ => agree_none_iff.2 (by simp [infPart_toG])
  | some w, ne => agree_some_iff.2 (by simp [show w ≠ v by simpa using ne])

theorem toG_locPart (m : g ∈ SubgroupAtPlaces k n {some v}) : toG (matrixAt v (locPart v g)) = g := ext_agree fun w => by
  obtain rfl | ne := eq_or_ne w (some v)
  exacts [agree_some_iff.2 (by simp), (mem_At _ w ne).trans (m w ne).symm]

theorem fixed (u : RamanujanBound.Statement.IsUnramified v fun g => φ (toG g)) : Fixed (congruence n {v} 0) φ := fun a m g => by
  have m := mem_congruence.1 m
  simpa only [map_mul, toG_locPart m.1, toG_ofG] using u _ m.2 (ofG g)

theorem hecke_eq (u : Fixed (congruence n {v} 0) φ) : hecke v j φ g = ∑ A ∈ subs j (std _ _ n : LatAt n v), φ (g * toG (matrixAt v A.rep)) := by
  have same (a b : GL (Fin n) (v.adicCompletion k)) : toG (matrixAt v a) • congruence n {v} 0 = toG (matrixAt v b) • congruence n {v} 0 ↔ a • (std _ _ n : LatAt n v) = b • std _ _ n := by
    refine (leftCoset_eq_iff (Cong k n {v} 0)).trans (mem_congruence.trans ?_)
    rw [and_iff_right (mul_mem (inv_mem (mem_At a)) (mem_At b)), RamanujanBound.Cusp.smul_std_eq_iff, QuotientGroup.eq]; simp
  rw [← finsum_mem_coe_finset, hecke, cosetSum]
  refine .symm (finsum_mem_eq_of_bijOn (fun A : LatAt n v => toG (matrixAt v A.rep) • congruence n {v} 0)
    ⟨fun A m => ⟨toG (matrixAt v A.rep), And.intro (mem_At _) (?_ : HasOrder _ v j), rfl⟩, fun A _ B _ e => ?_, ?_⟩ fun A _ => ?_)
  · rwa [hasOrder_iff, locPart_toG, RamanujanBound.Cusp.comp_matrixAt, RamanujanBound.Lat.rep_smul]
  · simpa only [RamanujanBound.Lat.rep_smul] using (same ..).1 e
  · rintro _ ⟨a, m, rfl⟩
    exact ⟨_, hasOrder_iff.1 m.2, ((same ..).2 RamanujanBound.Lat.rep_smul).trans (by rw [toG_locPart m.1])⟩
  · generalize toG (matrixAt v A.rep) = a
    obtain ⟨b, m, e⟩ := Classical.epsilon_spec (p := (· ∈ a • congruence n {v} 0)) ⟨a * 1, 1, (Cong k n _ _).one_mem, rfl⟩
    exact (u b m _).symm.trans (congrArg φ ((mul_assoc ..).trans (congrArg _ e)))

theorem params_eq [NeZero n] (s : HasSatake v (fun g => φ (toG g)) α) (ne : φ ≠ 0) {β : Multiset ℂ} (card : β.card = n)
    (h : ∀ j, hecke v j φ = heckeValue n v j β • φ) : β = Finset.univ.val.map α := by
  obtain ⟨g, ne⟩ := Function.ne_iff.1 ne
  have := sum_eigen (u := (latFun v (fun g => φ (toG g)) · (ofG g))) (B := std _ _ n) (e := RamanujanBound.heckeValue v.asIdeal.absNorm α)
    (t := (heckeValue n v · β)) (by simpa [RamanujanBound.Cusp.latFun_std s.1] using ne)
    (fun j A => by simpa [RamanujanBound.Cusp.residues_eq] using congrFun (RamanujanBound.Cusp.sum_down s j A) (ofG g)) fun j A => by
      refine .trans ?_ ((hecke_eq (fixed s.1)).symm.trans (congrFun (h j) _))
      refine (Finset.sum_equiv (MulAction.toPerm A.rep) (fun B => ?_) fun B _ => ?_).symm
      · rw [← smul_mem_sublattices_iff A.rep, RamanujanBound.Lat.rep_smul]; rfl
      · rw [← map_mul]; exact (RamanujanBound.Cusp.latFun_smul s.1 ..).symm
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 (NeZero.pos n)
  exact eq_of_inverse (GaussianFoundations.Ideles.one_lt_pnorm v).ne_bot card this

end FormsAsCovers.Close.Spectrum
