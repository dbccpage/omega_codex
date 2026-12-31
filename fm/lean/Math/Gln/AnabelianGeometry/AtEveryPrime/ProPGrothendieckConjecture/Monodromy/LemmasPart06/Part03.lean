import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart06.Part03
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.FoxCalculus
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.Basic
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart06.Statement


noncomputable section

namespace ProPGrothendieck.MonodromyTensorLemmas.P
open Finset Matrix Function AbsoluteGrothendieck.MultivariableSenOperator.Stmt ProPGrothendieck.CharacterVariety ProPGrothendieck.IR MvPowerSeries Multiplicative ProPGrothendieck.SurfaceGroupOuterActions.A
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [hp : Fact p.Prime]

theorem lattice_statement_of_formsOnDisc_atEveryPrime (fa : FormsOnDisc) (ta : TAAtEveryPrime) : LAAtEveryPrime := by
  intro p hp Y U g x oU sf e S c ⟨ce, se, iso⟩
  refine ⟨c * #S, fun n O g' h x' τ ⟨le, hO, cτ, sτ, kτ⟩ _ u nu => ?_⟩
  obtain ⟨i, j, q, ij, e1, e2⟩ : ∃ i j q, i ≠ j ∧ (e u).toAdd j = (e u).toAdd i * q ∧ ¬ (p : ℤ_[p]) ^ (n - c * #S) ∣ (e u).toAdd i := by
    rw [Fin.forall_fin_two] at nu
    rcases ValuationRing.dvd_total ((e u).toAdd 0) ((e u).toAdd 1) with ⟨q, o⟩ | ⟨q, o⟩
    exacts [⟨0, 1, q, by simp, o, fun t => nu ⟨t, o ▸ t.mul_right q⟩⟩, ⟨1, 0, q, by simp, o, fun t => nu ⟨o ▸ t.mul_right q, t⟩⟩]
  obtain ⟨χ, uv⟩ := (ta p Y U g x oU sf).1
  obtain ⟨f1, f2, -, f4⟩ := VirtuallySolubleAction.conj_range_of_forallSurfaceLayer_atEveryPrime IR.foxVectorStatement_holds_atEveryPrime Y.odd (fun N o _ => Y.pro ⟨N, o⟩) uv
  obtain ⟨s, hs⟩ : ∃ s : U → ℤ_[p], ∀ y, s y = (e y).toAdd j - (e y).toAdd i * q := ⟨_, fun _ => rfl⟩
  have cc := fun k => (continuous_apply k).comp (continuous_toAdd.comp ce)
  have cs : Continuous s := funext hs ▸ (cc j).sub ((cc i).mul continuous_const)
  have sa : ∀ y z, s (y * z) = s y + s z := fun y z => by simp [hs]; ring
  obtain ⟨ψ, hψ⟩ : ∃ ψ : U →* padicIntMvPowerSeries p 1, ∀ y, ψ y = th p fun _ => s y := ⟨(ktH p 1).comp (.mk' (fun y => ofAdd fun _ => s y) fun y z => funext fun _ => sa y z), fun _ => rfl⟩
  have fx : ∀ y, ∃ β : _ → ℤ_[p], ∀ d : U → ℤ_[p], Continuous d → (∀ y z, d (y * z) = d y + d z) → d y = ∑ k, β k * d (x k) := fun y => (f1 ⟨y, trivial⟩).elim fun α a => ⟨_, fun d c o =>
    a.1 _ constantCoeff (WithPiTopology.continuous_constantCoeff _) (d ∘ Subtype.val) (mem_continuousTwistedCocycles_iff₂.2 ⟨c.comp continuous_subtype_val, fun y z => (f1 y).elim fun α a => by
      have := congrArg constantCoeff a.2
      simp only [map_sum, map_mul, constantCoeff_X, mul_zero, sum_const_zero, map_sub, map_one] at this
      exact (o ..).trans (congrArg _ ((congrArg (· * _) (sub_eq_zero.1 this.symm)).trans (one_mul _)).symm)⟩)⟩
  obtain ⟨y₁, y1⟩ := se (ofAdd (Pi.single j 1))
  replace y1 : s y₁ = 1 := by simp [hs, y1, ij]
  obtain ⟨β, hβ⟩ := fx y₁
  choose b b1 b2 using fun k => exists_groupLike_sub_one_eq_X_mul fun _ => s (x k)
  obtain ⟨E, cE, eE⟩ := (f4 _ (ψ.comp (Subgroup.subtype ⊤)) ((continuous_th.comp (continuous_pi fun _ => cs.comp continuous_subtype_val)).congr fun y => (hψ _).symm) fun _ => (congrArg _ (hψ _)).trans (constantCoeff_groupLike₂ _)).exists
  let m : _ → padicIntMvPowerSeries p 1 := C ∘ Sum.elim (fun k => -β (.inr k)) fun k => β (.inl k)
  let t : _ → padicIntMvPowerSeries p 1 := fun k => C ((e (x k)).toAdd i)
  obtain ⟨d, dz, dx⟩ := (f2 _ E cE (mu b m • t - mu b t • m)).1 (by
    rw [show E ∘ X = (X 0 : padicIntMvPowerSeries p 1) • b from funext fun k => .trans (by simpa [uv.2.2.2, eq_sub_iff_add_eq', hψ] using DFunLike.congr_fun eE ⟨x k, trivial⟩) (b1 k), sz_mu_smul_left, sz_mu_sub_right, sz_mu_smul_right, sz_mu_smul_right]; ring)
  rw [eE] at dz
  obtain ⟨cd, ad⟩ := mem_continuousTwistedCocycles_iff₂.1 dz
  replace cd : Continuous fun y : U => d ⟨y, trivial⟩ := cd.comp (continuous_id.subtype_mk _)
  replace ad : ∀ y z : U, d ⟨y * z, trivial⟩ = d ⟨y, trivial⟩ + ψ y * d ⟨z, trivial⟩ := fun y z => ad ⟨y, trivial⟩ ⟨z, trivial⟩
  have d0 : ∀ y, constantCoeff (d ⟨y, trivial⟩) = (e y).toAdd i := fun y => by
    obtain ⟨γ, o⟩ := fx y
    have m1 : constantCoeff (mu b m) = 1 := by simpa [mu, m, b2, y1, mul_comm, sum_add_distrib] using (hβ s cs sa).symm
    have m2 : constantCoeff (mu b t) = 0 := by
      have : mu (fun k => (e (x k)).toAdd j) (fun k => (e (x k)).toAdd i) = 0 := by
        fin_cases i <;> fin_cases j
        exacts [(ij rfl).elim, (sz_mu_comm ..).trans (neg_eq_zero.2 iso), iso, (ij rfl).elim]
      rw [← this]; simp only [mu, map_sum, map_sub, map_mul, b2, t, constantCoeff_C, hs]; exact sum_congr rfl fun _ _ => by ring
    rw [o _ ((WithPiTopology.continuous_constantCoeff _).comp cd) (fun y z => by simp [ad, hψ, constantCoeff_groupLike₂]) |>.trans (sum_congr rfl fun k _ => congrArg _ (show _ = (e (x k)).toAdd i by
      simpa [m1, m2, t] using congrArg constantCoeff (congrFun dx k))) |> fun o => show constantCoeff (d ⟨y, trivial⟩) = _ from o]
    exact (o _ (cc i) (by simp)).symm
  obtain ⟨ev, l, hκ⟩ := exists_level_points_on_line (p := p) n
  let f := ∏ a ∈ S, ∑ k ∈ range (p ^ c), ψ a ^ k
  obtain ⟨F, hF⟩ : ∃ F : U → ℂ_[p], ∀ y, F y = ∑ k ∈ range (p ^ n - 1), ev k f * ev k (d ⟨y, trivial⟩) := ⟨_, fun _ => rfl⟩
  have F1 : ∀ y, ∃ κ, F y = zC p (p ^ n * κ - p ^ (c * #S) * (e y).toAdd i) := fun y => (hκ (f * d ⟨y, trivial⟩)).imp fun κ o => by simpa [hF, d0, f, hψ, constantCoeff_groupLike₂, pow_mul, -map_prod, map_prod constantCoeff] using o
  have k1 : ∀ k y, (p : ℤ_[p]) ^ n ∣ s y → ev k (ψ y) = 1 := fun k y o => hψ y ▸ (ev_th_eq_of_pow_dvd_sub (l k).1 (b := 0) fun _ => by simpa using o).trans (by rw [groupElement_zero, map_one])
  have F2 : ∀ y z, (p : ℤ_[p]) ^ n ∣ s y → F (y * z) = F y + F z := fun y z o => by simp [hF, ad, k1 _ y o, mul_add, sum_add_distrib]
  have sO : ∀ y : U, y.1 ∈ O → (p : ℤ_[p]) ^ n ∣ s y := fun y o => hs y ▸ dvd_sub ((hO y).1 o j) (((hO y).1 o i).mul_right q)
  have su : s u = 0 := by rw [hs, e1, sub_self]
  have p0 : (p : ℂ_[p]) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.1.ne_zero)
  have : CompactSpace O := isCompact_iff_compactSpace.1 (by
    have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen oU).isCompact
    rw [← Subgroup.map_subgroupOf_eq_of_le le]
    refine (IsClosed.isCompact ?_).image continuous_subtype_val
    rw [show (O.subgroupOf U : Set U) = ⋂ k, {y | ‖(e y).toAdd k‖ ≤ (p : ℝ) ^ (-n : ℤ)} from Set.ext fun y => (hO y).trans (by simp only [Set.mem_iInter, Set.mem_ofPred_eq, PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton])]
    exact isClosed_iInter fun k => isClosed_le (cc k).norm continuous_const)
  obtain ⟨ξ, hξ⟩ := (fa p h O τ (fun y => F ⟨y, le y.2⟩ / p ^ n) cτ sτ).2 ⟨mem_continuousTwistedCocycles_iff₂.2 ⟨((funext hF ▸ continuous_finsetSum _ fun k _ => continuous_const.mul ((l k).1.1.comp cd) : Continuous F).comp (continuous_inclusion le)).div_const _,
    fun y z => by rw [MonoidHom.one_apply, one_mul, ← add_div, ← F2 _ _ (sO _ y.2)]; rfl⟩, fun y o => div_eq_zero_iff.2 (.inl ((hF _).trans (sum_eq_zero fun k r => mul_eq_zero.2 (or_iff_not_imp_left.2 fun z =>
      (kτ y _ rfl).1 o ((ev k).toMonoidHom.comp ψ) (fun y o => k1 k y (sO y o)) ⟨fun o => (l k).2 (by simpa [Nat.lt_sub_iff_add_lt] using r) (by simpa [hψ, y1, Pi.one_def] using DFunLike.congr_fun o y₁), fun a r o => by_contra fun v => z (by
        rw [map_prod]; exact prod_eq_zero r (by simpa using geom_sum_eq_zero_of_pow_eq_one₂ o v))⟩ (fun y => ev k (d ⟨y, trivial⟩)) (mem_continuousTwistedCocycles_iff₂.2 ⟨(l k).1.1.comp cd, by simp [ad]⟩)))))⟩ (by
    rintro _ ⟨y, rfl⟩
    obtain ⟨⟨κ, o⟩, w, r⟩ := And.intro (F1 ⟨y, le y.2⟩) ((hO ⟨y, le y.2⟩).1 y.2 i)
    exact ⟨κ - p ^ (c * #S) * w, eq_div_of_mul_eq p0 (by rw [o, r]; simp; ring)⟩)
  refine ⟨ξ, fun y z o => padicInt_to_padicComplex_injective ?_, fun y o r => e2 ?_⟩
  · have := F2 ⟨z, le z.2⟩ u (sO _ z.2)
    rw [show ⟨z, le z.2⟩ * u = u * ⟨y, le y.2⟩ from Subtype.ext (by simp [o]), F2 _ _ (by simp [su]), add_comm, add_left_inj] at this
    rw [← hξ, ← hξ, this]
  have pw : ∀ k : ℕ, F (u ^ k) = k * F u := fun k => k.rec (by simpa using F2 1 1 (sO 1 O.one_mem)) fun k o => by rw [pow_succ', F2 _ _ (by simp [su]), o]; push_cast; ring
  obtain ⟨κ, w⟩ := F1 u
  have := hξ y
  rw [show (⟨y, le y.2⟩ : U) = u ^ p ^ n from Subtype.ext o, pw, Nat.cast_pow, mul_div_cancel_left₀ _ p0, w] at this
  rw [← padicInt_to_padicComplex_injective this, dvd_sub_right (dvd_mul_right ..)] at r
  exact (mul_dvd_mul_iff_left (pow_ne_zero (c * #S) (Nat.cast_ne_zero.2 hp.1.ne_zero : (p : ℤ_[p]) ≠ 0))).1 (by
    rcases le_total n (c * #S) with t | t
    exacts [by simp [t], by rwa [← pow_add, Nat.add_sub_cancel' t]])

end ProPGrothendieck.MonodromyTensorLemmas.P
