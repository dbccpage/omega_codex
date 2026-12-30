import Gln.ArtinConjecture.SolubleLayers.Lagrangians.SecondIdentityFromFirst
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Measure
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.TripleSequences
noncomputable section
namespace ArtinSoluble.T.KatzSeriesTwists
open Filter Iwasawa Topology Z
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {G A ι : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommRing A]

def padicAlgClToUltrapower : PadicAlgCl p →+* Ultra ℂ_[p] := (algebraMap ℂ_[p] _).comp (algebraMap _ ℂ_[p])

@[simp] theorem norm_padicAlgClToUltrapower (a : PadicAlgCl p) : ‖padicAlgClToUltrapower a‖ = ‖a‖ := (norm_algebraMap' _ _).trans (norm_algebraMap' ℂ_[p] a)

theorem continuous_padicAlgClToUltrapower : Continuous (padicAlgClToUltrapower (p := p)) := (AddMonoidHomClass.isometry_of_norm _ norm_padicAlgClToUltrapower).continuous

theorem qu_zq_eq_ofZp (a : ℤ_[p]) : padicAlgClToUltrapower (D.zq a) = ofZp p a := rfl

theorem le_one_of_bdd {r M : ℝ} (h : ∀ n : ℕ, r ^ n ≤ M) : r ≤ 1 :=
  not_lt.1 fun k => (pow_unbounded_of_one_lt M k).elim fun n e => (h n).not_gt e

theorem norm_char_le {G F : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [NormedField F] (χ : G →* Fˣ)
    (c : Continuous χ) (g) : ‖(χ g : F)‖ ≤ 1 :=
  let ⟨M, h⟩ := (isCompact_range (Units.continuous_val.comp c).norm).bddAbove
  le_one_of_bdd (M := M) fun n => by simpa using h ⟨g ^ n, rfl⟩

variable (p) in
theorem exists_open [IsFiniteZpModule p G] {P : G → Prop} (h : ∀ᶠ g in 𝓝 1, P g) : ∃ U : OpenSubgroup G, ∀ g ∈ U, P g := by
  obtain ⟨O, s, o, m⟩ := eventually_nhds_iff.1 h
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o m
  exact ⟨U.toOpenSubgroup, fun g hg => s g (hU hg)⟩

local instance fin [IsTopologicalGroup G] [CompactSpace G] (U : OpenSubgroup G) : Fintype (G ⧸ U.toSubgroup) := .ofFinite _

theorem norm_ev_le (ψ : FiniteOrderCharacter p G) (Θ : Iwasawa (UltrapowerIntegers p) G) : ‖ψ.ev (Ball _).subtype Θ‖ ≤ 1 := by
  obtain ⟨U, hU⟩ := adicCont_bot.1 ψ.adicCont
  rw [FiniteOrderCharacter.ev, eval_eq_sum _ _ _ U (fun c => QuotientGroup.lift _ ψ.u hU c) fun _ => rfl]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one ?_
  rintro ⟨g⟩ -
  exact (norm_mul_le_of_le ((norm_algebraMap' _ _).trans_le (norm_char_le ψ.hom (isLocallyConstant_of_ker ψ.ker).continuous g))
    (Ball.norm_le _)).trans_eq (one_mul _)

theorem hom_eq_lim [PComplete p A] {B : Base p} {L : LimitField p} {π S star η} {γ : L.toSubgroup →ₜ* G} {x : A →+* Ultra ℂ_[p]} {Θ}
    (h : Z.Seq B L π S) (hη : IsLimFn S η) (bd : ∀ g, ‖η g‖ ≤ 1) (hγ : UnrOut S γ) (k : B.IsMeas star π S x η γ Θ)
    (F : Iwasawa A G →+* Ultra ℂ_[p]) (le : ∀ r, ‖F r‖ ≤ 1) (alg : ∀ a, F (algebraMap _ _ a) = x a)
    (c : Continuous fun g => F (of A g)) : F Θ = B.lim star π S fun g => η g * F (of A (γ g)) := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨U, hU⟩ := exists_open p (Metric.tendsto_nhds.1 (c.tendsto 1) ε hε)
  have near : ∀ a b, proj U a = proj U b → ‖F a - F b‖ ≤ ε := fun a b e => by
    have m : a - b ∈ augIdeal A (U : Set G) := by rw [← ker_proj, RingHom.mem_ker, map_sub, e, sub_self]
    rw [← map_sub]
    refine Submodule.span_induction ?_ (by simpa using hε.le) (fun a b _ _ u v => ?_) (fun a b _ u => ?_) m
    · rintro _ ⟨g, hg, rfl⟩; simpa [dist_eq_norm] using (hU g hg).le
    · rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le u v)
    · simpa using norm_mul_le_of_le (le a) u
  refine (dist_triangle_max _ (B.lim star π S fun g => η g * F (of A (γ g : G ⧸ U.toSubgroup).out)) _).trans (max_le ?_ ?_)
  · rw [dist_eq_norm, h.lim_eq_sum hη hγ U fun c => F (of A c.out)]
    refine le_of_eq_of_le ?_ (near Θ (∑ c, (proj U Θ).coeff c • of A c.out) (by ext; simp [Finsupp.single_apply]))
    simp only [map_sum, Algebra.smul_def, F.map_mul, alg, (h.isMeas_iff_coeff hη hγ).1 k, mul_comm]
  · have a := hη.mul (hγ.isLimFn.comp ((isLocallyConstant_mk U).comp fun c => F (of A c.out)).continuous)
    have b := hη.mul (hγ.isLimFn.comp c)
    simp only [Function.comp_apply] at a
    rw [dist_eq_norm, ← h.sub a b]
    refine h.norm_le (a.comp₂ b _ continuous_sub) fun g => ?_
    rw [← mul_sub]
    exact (norm_mul_le_of_le (bd g) (near _ _ (by simp))).trans_eq (one_mul _)

variable (μ : (G → PadicAlgCl p) →ₛₗ[padicAlgClToUltrapower (p := p)] Ultra ℂ_[p])

def Represents (Θ : Iwasawa (UltrapowerIntegers p) G) : Prop :=
  ∀ (U : OpenSubgroup G) (F : G ⧸ U.toSubgroup → PadicAlgCl p), (μ fun g => F g) = ∑ c, padicAlgClToUltrapower (F c) * ((proj U Θ).coeff c).1

variable {μ} (bd : ∀ F, Continuous F → (∀ g, ‖F g‖ ≤ 1) → ‖μ F‖ ≤ 1)

include bd in
theorem exists_represents : ∃ Θ, Represents μ Θ := by
  have : ∀ U : OpenSubgroup G, ∃ a : G ⧸ U.toSubgroup → UltrapowerIntegers p, ∀ F : G ⧸ U.toSubgroup → PadicAlgCl p,
      (μ fun g => F g) = ∑ c, padicAlgClToUltrapower (F c) * (a c).1 := fun U =>
    ⟨fun c => ⟨_, mem_ball.2 (bd _ ((isLocallyConstant_mk U).comp fun d => if d = c then 1 else 0).continuous fun g => by
      dsimp; split_ifs <;> simp)⟩, fun F => by
      simp only [← smul_eq_mul, ← μ.map_smulₛₗ, ← map_sum]; congr 1; ext; simp⟩
  choose a ha using this
  refine ⟨mk (fun U => ∑ c, MonoidAlgebra.single c (a U c)) fun U V le => ?_, fun U F => by simpa [Finsupp.single_apply] using ha U F⟩
  let t := QuotientGroup.map U.toSubgroup V.toSubgroup (.id G) le
  have e : ∀ c r, transition (UltrapowerIntegers p) le (MonoidAlgebra.single c r) = MonoidAlgebra.single (t c) r := by
    rintro ⟨g⟩ r; exact transition_single _ le g r
  ext d
  have := (ha U fun c => if t c = d then 1 else 0).symm.trans (ha V fun c => if c = d then 1 else 0)
  simpa [e, Finsupp.single_apply, apply_ite Subtype.val] using this

theorem sum_diff {Δ R : Type} [CommGroup Δ] [Fintype Δ] [CommRing R] (f : A →+* R) (x : ι → Δ → R) (τ : ι → Δ)
    (h : ∀ i j c, x i (c * τ j) = x i c + if i = j then 1 else 0) (y : MonoidAlgebra A Δ) (J : Finset ι) :
    ∑ c, (∏ i ∈ J, x i c) * f ((y * ∏ i ∈ J, (.single (τ i) 1 - 1)).coeff c) = ∑ c, f (y.coeff c) := by
  induction J using Finset.induction with
  | empty => simp
  | insert j J hj ih =>
    rw [← ih, Finset.prod_insert hj, mul_comm (_ - 1), ← mul_assoc, mul_sub_one]
    generalize y * _ = z
    simp only [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, map_sub, mul_sub, Finset.sum_sub_distrib]
    rw [← Equiv.sum_comp (Equiv.mulRight (τ j)), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.prod_congr rfl (g := (x · c)) fun i hi => by simp [h, ne_of_mem_of_not_mem hi hj]]
    simp [h]; ring

theorem sum_coeff (U : OpenSubgroup G) (y : Iwasawa A G) : ∑ c, (proj U y).coeff c = aug A G y := by
  rw [aug_eq U]
  induction proj U y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b u v => simp [Finset.sum_add_distrib, u, v]
  | single c a => obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c; simp [Finsupp.single_apply]

include bd in
theorem Represents.moment [Fintype ι] {τ : ι → G} {Θ} (h : Represents μ (Θ * ∏ i, (of _ (τ i) - 1)))
    (x : G →ₜ* Multiplicative (ι → ℤ_[p])) (hx : ∀ i j, (x (τ j)).toAdd i = if i = j then 1 else 0) :
    (μ fun g => D.zq (∏ i, (x g).toAdd i)) = (aug _ _ Θ).1 := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (norm_p_lt (p := p))
  have cx : ∀ i, Continuous fun g => (x g).toAdd i := fun i => (continuous_apply i).comp x.continuous
  obtain ⟨U, hU⟩ := exists_open p (P := fun g => ∀ i, (p : ℤ_[p]) ^ n ∣ (x g).toAdd i) (eventually_all.2 fun i =>
    ((IsFiniteZpModule.isClopen_dvd n).2.preimage (cx i)).mem_nhds (by simp))
  have out : ∀ (g : G) i, red (p ^ n) ((x (g : G ⧸ U.toSubgroup).out).toAdd i) = red (p ^ n) ((x g).toAdd i) := fun g i => by
    obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup g
    rw [← sub_eq_zero, ← map_sub, red_eq_zero, e]; simpa using hU u u.2 i
  refine (dist_triangle_max _ (μ fun g => D.zq (∏ i, (x (g : G ⧸ U.toSubgroup).out).toAdd i)) _).trans ((max_le ?_ ?_).trans hn.le)
  · have p0 : (p : PadicAlgCl p) ^ n ≠ 0 := NeZero.ne _
    have cz : Continuous (D.zq (p := p)) := (AddMonoidHomClass.isometry_of_norm _ D.norm_padicIntEmbedding₅).continuous
    rw [dist_eq_norm, ← map_sub, ← norm_pow, ← map_natCast padicAlgClToUltrapower, ← map_pow, ← inv_mul_le_one₀ (by rwa [norm_padicAlgClToUltrapower, norm_pos_iff]),
      ← norm_inv, ← norm_mul, ← map_inv₀, ← smul_eq_mul, ← μ.map_smulₛₗ]
    refine bd _ (((cz.comp (continuous_finset_prod _ fun i _ => cx i)).sub
      ((isLocallyConstant_mk U).comp fun c => D.zq (∏ i, (x c.out).toAdd i)).continuous).const_smul ((p : PadicAlgCl p) ^ n)⁻¹) fun g => ?_
    obtain ⟨c, e⟩ := red_eq_zero.1 (show red (p ^ n) (∏ i, (x g).toAdd i - ∏ i, (x (g : G ⧸ U.toSubgroup).out).toAdd i) = 0 by
      simp only [map_sub, map_prod, out, sub_self])
    rw [Pi.smul_apply, Pi.sub_apply, ← map_sub, e, map_mul, map_natCast, Nat.cast_pow, smul_eq_mul, inv_mul_cancel_left₀ p0, D.norm_padicIntEmbedding₅]
    exact c.2
  · obtain ⟨j, hj⟩ : ∃ j : ℤ_[p] →+* UltrapowerIntegers p, ∀ a, (j a).1 = padicAlgClToUltrapower (D.zq a) :=
      ⟨(padicAlgClToUltrapower.comp D.zq).codRestrict _ fun a => mem_ball.2 (by simpa using a.norm_le_one), fun _ => rfl⟩
    have out' : ∀ (g : G) i, red (p ^ n) (j ((x (g : G ⧸ U.toSubgroup).out).toAdd i)) = red (p ^ n) (j ((x g).toAdd i)) :=
      fun g i => congrArg (redMap _ j) (out g i)
    have := sum_diff (red (p ^ n)) (fun i (c : G ⧸ U.toSubgroup) => red (p ^ n) (j ((x c.out).toAdd i))) (τ ·)
      (fun i k => QuotientGroup.mk_surjective.forall.2 fun g => by simp only [← QuotientGroup.mk_mul, out']; simp [hx]) (proj U Θ) .univ
    simp only [← map_prod (red _), ← map_mul (red _), ← map_sum (red _)] at this
    rw [sum_coeff, ← sub_eq_zero, ← map_sub, red_eq_zero, Ball.dvd_iff] at this
    rw [dist_eq_norm, h U fun c => D.zq (∏ i, (x c.out).toAdd i)]
    simpa [hj] using this

end ArtinSoluble.T.KatzSeriesTwists
