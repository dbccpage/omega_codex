import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.LiftableForms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.PluckerSpace
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles
open Charts Function

variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {A A' K K' : Type} [CommRing A] [CommRing A'] [Field K] [Field K']
  {L : D.Layer} {Q : Finset D.Probe} {lam : ℤ_[p]ˣ}

theorem Solves.isLagrangianPlucker_of_solves {F : Forms D K} {w} (h : Solves L Q F lam w) (t) : IsLagrangianPlucker (cPl L Q) (w L Q t) := 
  ⟨h.pluck t, fun z => Prod.ext rfl (L.cGal_cGal _), fun a i j => h.iso t _ (TorusRestriction.gen_mem _ (a, i)) _ (TorusRestriction.gen_mem _ (a, j)),
    fun z => ⟨.prodCongr (.refl _) (.mulLeft (L.cGal z.2 * z.2⁻¹)), Prod.ext rfl (inv_mul_cancel_right ..), h.inv t _⟩⟩

theorem isIntegral_of_isLagr {ι : Type} [Fintype ι] [DecidableEq ι] {c : ι → ι} {w : (ι → ι ⊕ ι) → K} (h : IsLagrangianPlucker c w) (j : A →+* K)
    (k : ∀ J, w (sel J) ∈ Set.range j) (a) : j.IsIntegralElem (w a) := by
  let _ := j.toAlgebra
  by_contra hx
  have : IsIntegrallyClosedIn (integralClosure A K).toSubring K := inferInstanceAs (IsIntegrallyClosedIn (integralClosure A K) K)
  obtain ⟨V, hV, n⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (integralClosure A K).toSubring) (x := w a) hx
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors V) w
  choose v hv using hd
  replace hv : ∀ a, (v a).1 = d.1.1 * w a := hv
  obtain ⟨J, hJ⟩ := (IsLagrangianPlucker.of_map (f := V.subtype) (by rw [show V.subtype ∘ v = d.1.1 • w from funext hv]; exact h.smul _) Subtype.val_injective : IsLagrangianPlucker c v).exists_dvd
  obtain ⟨u, hu⟩ := hJ a
  obtain ⟨b, hb⟩ := k J
  have e : w a = j b * u := mul_left_cancel₀ (a := d.1.1) (by simp) (by rw [← mul_assoc, hb, ← hv, ← hv, hu]; rfl)
  exact n (e ▸ mul_mem (hV ((integralClosure A K).algebraMap_mem b)) u.2)

variable [IsAlgClosed K] [CharZero K] {F : Forms D A} {w : Lifts D A} {i : A →+* K} (hi : Injective i) (r : A →+* K')
include hi

theorem Solves.hasBlock (h : Solves L Q (F.map i) lam (w.map i)) (hL : L.Abelian) (t) (f : K' →+* A') (η) :
    HasBlock lam ((F.map r).blk L Q t) (space (w.map r L Q t)) f η := by
  intro v hv J J'
  simp only [TorusRestriction.space_span, Submodule.mem_span_range_iff_exists_fun] at hv
  choose c hc using hv
  have e (j k) : project f η (v j) k = ∑ x, f (c j x) * project (f.comp r) η (TorusRestriction.gen (w L Q t) x) k := by
    simp only [← hc, project, Finset.sum_apply, map_sum, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, map_mul]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..)
  simp only [e]
  rw [TorusRestriction.pluck_sum, TorusRestriction.pluck_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => (mul_assoc ..).trans ((congrArg _ ?_).trans (mul_assoc ..).symm)
  obtain ⟨B, _, f₀, η₀, sep, un⟩ := TorusRestriction.exists_univ (A' := A') hi hL.mul_comm
  let E (J J') := Charts.pluckerVector₂ (.of fun k j => project f₀ η₀ (TorusRestriction.gen (w L Q t) (x j)) k) (sel J) * ∑ g, f₀ (F.blk L Q t J' g) * η₀ g ^ expOf lam L
  obtain ⟨φ, a, b⟩ := un (f.comp r) η
  have := congrArg φ (sep (E J J') (E J' J) fun φ e => by
    simp only [E, map_mul, TorusRestriction.map_pluck, project, map_sum, map_pow, e]
    exact h.block hL t (φ.toMonoidHom.comp η₀) _ (fun j => TorusRestriction.gen_mem _ (x j)) J J')
  simp only [E, map_mul, TorusRestriction.map_pluck, project, map_sum, map_pow, a, b] at this
  exact this

theorem Solves.specialise (h : Solves L Q (F.map i) lam (w.map i)) (k : ∀ Q' ⊆ Q, ∀ t, IsPluckerVector (w.map i L Q' t)) :
    Solves L Q (F.map r) lam (w.map r) := by
  have pl (t) := ((h.pluck t).of_map hi).map r
  refine ⟨⟨pl, fun t J => congrArg r (hi (h.form t J)), le_trans ?_ h.rank⟩, fun t u hu v hv => TorusRestriction.form_zero hv fun x => TorusRestriction.form_zero hu fun y => ?_,
    fun t g a => congrArg r (hi (h.inv t g a)), fun t B le n => ?_, fun t Q' le n ⟨J, hJ⟩ v hv z => ?_, fun ab t η => h.hasBlock hi r ab t _ η⟩
  · rw [TorusRestriction.rank_flag, TorusRestriction.rank_flag]
    exact rank_map_le_rank_map hi r (.of fun k (x : Bool × _) => TorusRestriction.gen (w L Q x.1) x.2 k)
  · have := h.iso t _ (TorusRestriction.gen_mem _ y) _ (TorusRestriction.gen_mem _ x)
    simp only [TorusRestriction.gen_map, form_map] at this ⊢
    exact not_imp_not.1 (TorusRestriction.ne_up hi r) this
  · exact TorusRestriction.space_le ((space (w.map r L Q t)).comap (LinearMap.funLeft K' K' (two (under le)))) fun x =>
      TorusRestriction.mem_down hi r (v := TorusRestriction.gen (w B Q t) x ∘ two (under le)) (h.pluck t) n fun n => h.pull t B le n _ (TorusRestriction.gen_mem _ x)
  have s (y : L.Places Q) (m : y.1.1 ∉ Q') : sel (J.image (placesInclusion le)) y = .inl y := if_neg fun e => by
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 e; exact m y.1.2
  change v ∈ (space (w.map r L Q' t)).comap (LinearMap.funLeft K' K' (two (placesInclusion le)))
  rw [← Submodule.smul_mem_iff _ hJ, TorusRestriction.cramer (w := w.map r L Q t) (pl t) hJ hv]
  refine sum_mem fun x _ => ?_
  by_cases m : x.1.1 ∈ Q'
  · refine Submodule.smul_mem _ _ (TorusRestriction.mem_down hi r (v := TorusRestriction.gen (w L Q t) (_, x) ∘ two (placesInclusion le)) (k Q' le t) n fun n =>
      h.drop t Q' le n ⟨J, TorusRestriction.ne_up hi r hJ⟩ _ (TorusRestriction.gen_mem _ (_, x)) fun y hy => ?_)
    rw [← s y hy]; exact (h.pluck t).alt _ y x fun e => hy (e ▸ m)
  · rw [s x m, z x m, zero_smul]; exact zero_mem _

end ArtinSoluble.L.LagrangianBundles
