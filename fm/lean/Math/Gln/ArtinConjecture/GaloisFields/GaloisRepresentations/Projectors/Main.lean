import Gln.ArtinConjecture.GaloisFields.Statements.GaloisDeformations.TwistedGroupLifts
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Projectors.IdempotentTrace
set_option autoImplicit false
open scoped Matrix Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift
noncomputable section
namespace ArtinGaloisProofs.B3proj

theorem mem_gal_quadraticExtension_iff {δ : Qb} {F : Fld} {g : G} : g ∈ Gal (kF δ F) ↔ g ∈ Gal F ∧ g δ = δ := by
  constructor
  · intro h
    exact ⟨fun x => h ⟨x.1, (le_sup_left : F ≤ kF δ F) x.2⟩,
      h ⟨δ, (le_sup_right : _ ≤ kF δ F) (IntermediateField.mem_adjoin_simple_self ℚ δ)⟩⟩
  · rintro ⟨h1, h2⟩
    have h : kF δ F ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
      refine sup_le (IntermediateField.le_iff_le _ _ |>.mpr (Subgroup.zpowers_le.mpr h1)) ?_
      rw [IntermediateField.adjoin_simple_le_iff, IntermediateField.mem_fixedField_iff]
      intro k hk
      have : Subgroup.zpowers g ≤ MulAction.stabilizer G δ := Subgroup.zpowers_le.mpr h2
      exact this hk
    exact (IntermediateField.le_iff_le _ _).mp h (Subgroup.mem_zpowers g)

theorem sqrt_or {x : Qb} {l : ℚ} (hx : x ^ 2 = (l : Qb)) (g : G) : g x = x ∨ g x = -x := by
  have h : g x ^ 2 = x ^ 2 := by rw [← map_pow, hx, map_ratCast]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp h

theorem exists_refl {δ s : Qb} {F : Fld} (ok : Ok δ s F) : ∃ g ∈ Gal (kF δ F), g s ≠ s := by
  obtain ⟨g₀, hg₀, hgs⟩ : ∃ g ∈ Gal F, g s ≠ s := by
    by_contra! h
    apply ok.out
    rw [← InfiniteGalois.fixedField_fixingSubgroup F, IntermediateField.mem_fixedField_iff]
    exact h
  obtain ⟨d, hd, hδ⟩ := ok.im
  obtain ⟨l, hl, hs⟩ := ok.re
  have hδ' : δ ^ 2 = ((-d : ℚ) : Qb) := by push_cast; exact hδ
  by_cases hgd : g₀ δ = δ
  · exact ⟨g₀, mem_gal_quadraticExtension_iff.mpr ⟨hg₀, hgd⟩, hgs⟩
  have hgd' := (sqrt_or hδ' g₀).resolve_left hgd
  let ι : Qb →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let alg : Algebra Qb ℂ := ι.toRingHom.toAlgebra
  have : IsScalarTower ℚ Qb ℂ := IsScalarTower.of_algebraMap_eq fun x => (ι.commutes x).symm
  let c : G := (Complex.conjAe.restrictScalars ℚ).restrictNormal Qb
  have hc : ∀ x, ι (c x) = starRingEnd ℂ (ι x) := fun x =>
    AlgEquiv.restrictNormal_commutes (Complex.conjAe.restrictScalars ℚ) Qb x
  have hcF : c ∈ Gal F := by
    intro x
    apply ι.toRingHom.injective
    show ι (c x) = ι x
    rw [hc]
    have := ok.tr.2.isReal (NumberField.InfinitePlace.mk (ι.toRingHom.comp F.val.toRingHom))
    rw [NumberField.InfinitePlace.isReal_mk_iff] at this
    exact RingHom.congr_fun (NumberField.ComplexEmbedding.isReal_iff.mp this) x
  have sq : ∀ x : Qb, ∀ q : ℚ, x ^ 2 = (q : Qb) → ι x ^ 2 = ((q : ℝ) : ℂ) := by
    intro x q h
    rw [← map_pow, h, map_ratCast]; simp
  have hcs : c s = s := by
    apply ι.toRingHom.injective
    show ι (c s) = ι s
    have h := sq s l hs
    rw [hc, Complex.conj_eq_iff_im]
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    simp [pow_two, Complex.mul_re, Complex.mul_im] at hr hi
    have : (0 : ℝ) < l := by exact_mod_cast hl
    by_contra him
    have hre : (ι s).re = 0 := mul_right_cancel₀ him (by linarith : (ι s).re * (ι s).im = 0 * (ι s).im)
    rw [hre] at hr
    nlinarith [mul_self_nonneg (ι s).im]
  have hcd : c δ = -δ := (sqrt_or hδ' c).resolve_left fun h => by
    have h1 := congrArg ι h
    rw [hc, Complex.conj_eq_iff_im] at h1
    have hr := congrArg Complex.re (sq δ (-d) hδ')
    simp [pow_two, Complex.mul_re, h1] at hr
    have : (0 : ℝ) < d := by exact_mod_cast hd
    nlinarith
  refine ⟨g₀ * c, mem_gal_quadraticExtension_iff.mpr ⟨mul_mem hg₀ hcF, ?_⟩, ?_⟩
  · simp [hcd, hgd']
  · simp [hcs, hgs]

variable {p : ℕ} [Fact p.Prime] {δ s : Qb} {F : Fld} {A : Type} [CommRing A] {r : Rep p A}

theorem quadraticChar_eq_one_of_mem_gal {g : G} (hg : g ∈ Gal (kF δ F)) : chi δ g = 1 := if_pos (mem_gal_quadraticExtension_iff.mp hg).2

def res (h : IsLift δ s F r) : Gal (kF δ F) →* GL (Fin p) A :=
  MonoidHom.mk' (fun g => r g.1) fun a b => by
    show r (a.1 * b.1) = _
    rw [h.hom _ (mem_gal_quadraticExtension_iff.mp a.2).1 _ (mem_gal_quadraticExtension_iff.mp b.2).1, th, if_pos (quadraticChar_eq_one_of_mem_gal a.2)]

theorem r_mul (h : IsLift δ s F r) {a b : G} (ha : a ∈ Gal (kF δ F)) (hb : b ∈ Gal (kF δ F)) :
    r (a * b) = r a * r b := map_mul (res h) ⟨a, ha⟩ ⟨b, hb⟩

theorem r_pow (h : IsLift δ s F r) {a : G} (ha : a ∈ Gal (kF δ F)) (m : ℕ) : r (a ^ m) = r a ^ m :=
  map_pow (res h) ⟨a, ha⟩ m

theorem r_inv (h : IsLift δ s F r) {a : G} (ha : a ∈ Gal (kF δ F)) : r a⁻¹ = (r a)⁻¹ :=
  map_inv (res h) ⟨a, ha⟩

theorem lim (h : IsLift δ s F r) {K : Fld} (hK : Gal K ≤ Gal (kF δ F)) {a : ℕ → G} (ha : ∀ m, a m ∈ Gal K) :
    ∃ u ∈ Gal K, ∀ N M : ℕ, ∃ m ≥ M, red (Ring.jacobson A) N (r (a m)) = red (Ring.jacobson A) N (r u) := by
  have hcl : IsClosed (Gal K : Set G) := InfiniteGalois.fixingSubgroup_isClosed K
  obtain ⟨u, hu, hcp⟩ := hcl.isCompact (f := Filter.map a Filter.atTop)
    (Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Filter.Eventually.of_forall ha)))
  refine ⟨u, hu, fun N M => ?_⟩
  obtain ⟨U, hU, hUi⟩ := h.cont N
  have hU' : (fun x => u⁻¹ * x) ⁻¹' U ∈ 𝓝 u := by
    refine (continuous_const_mul u⁻¹).continuousAt.preimage_mem_nhds ?_
    simpa using hU
  have hcp' : MapClusterPt u Filter.atTop a := hcp
  obtain ⟨m, hm, hmU⟩ := Filter.frequently_atTop.mp (mapClusterPt_iff_frequently.mp hcp' _ hU') M
  refine ⟨m, hm, ?_⟩
  have hv : u⁻¹ * a m ∈ Gal (kF δ F) := mul_mem (inv_mem (hK hu)) (hK (ha m))
  have h1 : red (Ring.jacobson A) N (r (u⁻¹ * a m)) = 1 :=
    red_one.mpr (hUi _ hmU (mem_gal_quadraticExtension_iff.mp hv).1)
  rw [show a m = u * (u⁻¹ * a m) by group, r_mul h (hK hu) hv, map_mul, h1, mul_one]

theorem chi_neg {g : G} (hg : g s ≠ s) : chi s g = -1 := if_neg hg

theorem near (h : IsLift δ s F r) {g : G} (hg : g ∈ Gal (kF δ F)) (hgs : g s ≠ s) :
    EntriesInIdealPow (Ring.jacobson A) 1 ((r g).val - (1 - (2 : A) • eb p A)) := by
  have := cong_iff.mp (h.red g (mem_gal_quadraticExtension_iff.mp hg).1)
  rwa [chi_neg hgs, signMatrix_neg_one] at this

theorem red_sq (h : IsLift δ s F r) {g : G} (hg : g ∈ Gal (kF δ F)) (hgs : g s ≠ s) :
    red (Ring.jacobson A) 1 (r g * r g) = 1 := by
  rw [red_one, Units.val_mul]
  have hd := near h hg hgs
  have := (hd.mul_right (r g).val).add (hd.mul_left (1 - (2 : A) • eb p A))
  have hD : (1 - (2 : A) • eb p A) * (1 - (2 : A) • eb p A) = 1 := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, blockIdempotent_mul_self]
    module
  convert this using 1
  simp only [sub_mul, mul_sub, hD]
  noncomm_ring

theorem red_refl (h : IsLift δ s F r) {g g' : G} (hg : g ∈ Gal (kF δ F)) (hgs : g s ≠ s)
    (hg' : g' ∈ Gal (kF δ F)) (hgs' : g' s ≠ s) :
    red (Ring.jacobson A) 1 (r g) = red (Ring.jacobson A) 1 (r g') := by
  refine red_eq.mpr ?_
  simpa using (near h hg hgs).sub (near h hg' hgs')

variable [IsNoetherianRing A] [IsLocalRing A]

theorem invol (h : IsLift δ s F r) (ho : Odd p) (hp : (p : A) ∈ Ring.jacobson A) {K : Fld}
    (hK : Gal K ≤ Gal (kF δ F)) {g : G} (hg : g ∈ Gal K) (hgs : g s ≠ s) :
    ∃ u ∈ Gal K, r u * r u = 1 ∧ Commute (r u) (r g) ∧
      EntriesInIdealPow (Ring.jacobson A) 1 ((r u).val - (1 - (2 : A) • eb p A)) := by
  set J := Ring.jacobson A
  obtain ⟨u, hu, hlim⟩ := lim h hK (a := fun m => g ^ p ^ m) fun m => pow_mem hg _
  have hy := red_sq h (hK hg) hgs
  refine ⟨u, hu, eq_of_red fun N => ?_, eq_of_red fun N => ?_, ?_⟩
  · obtain ⟨m, hm, e⟩ := hlim N N
    rw [map_mul, ← e, r_pow h (hK hg), ← map_mul, ← (Commute.refl (r g)).mul_pow, map_one]
    have := red_mono (Y := 1) ((pow_red hp hy m).trans (map_one _).symm) (show N ≤ m + 1 by omega)
    rwa [map_one] at this
  · obtain ⟨m, -, e⟩ := hlim N 0
    rw [map_mul, map_mul, ← e, r_pow h (hK hg), ← map_mul, ← map_mul, (Commute.self_pow (r g) (p ^ m)).eq]
  · obtain ⟨m, -, e⟩ := hlim 1 0
    obtain ⟨k, hk⟩ := ho.pow (n := m)
    have h1 : red J 1 (r u) = red J 1 (r g) := by
      rw [← e, r_pow h (hK hg), hk, show r g ^ (2 * k + 1) = (r g * r g) ^ k * r g by
        rw [pow_succ, pow_mul, pow_two], map_mul, map_pow, hy, one_pow, one_mul]
    simpa using (red_eq.mp h1).add (near h (hK hg) hgs)

theorem conj_invol (h : IsLift δ s F r) (ho : Odd p) (hp : (p : A) ∈ Ring.jacobson A) {g g' : G}
    (hg : g ∈ Gal (kF δ F)) (hgs : g s ≠ s) (hg' : g' ∈ Gal (kF δ F)) (hgs' : g' s ≠ s)
    (h2 : r g * r g = 1) (h2' : r g' * r g' = 1) :
    ∃ u ∈ Gal (kF δ F), r u * r g = r g' * r u := by
  set J := Ring.jacobson A
  have hv := mul_mem hg hg'
  obtain ⟨u, hu, hlim⟩ := lim h le_rfl (a := fun m => (g * g') ^ ((p ^ m - 1) / 2)) fun m => pow_mem hv _
  refine ⟨u, hu, eq_of_red fun N => ?_⟩
  obtain ⟨m, hm, e⟩ := hlim N N
  obtain ⟨k, hk⟩ := ho.pow (n := m)
  rw [show (p ^ m - 1) / 2 = k by omega, r_pow h hv, r_mul h hg hg', map_pow, map_mul] at e
  rw [map_mul, map_mul, ← e]
  have hy : red J 1 (r g * r g') = 1 := by
    rw [map_mul, red_refl h hg' hgs' hg hgs, ← map_mul, h2, map_one]
  have hN := red_mono (Y := 1) ((pow_red hp hy m).trans (map_one _).symm) (show N ≤ m + 1 by omega)
  rw [map_one, hk, map_pow, map_mul] at hN
  have q : red J N (r g) * red J N (r g) = 1 := by rw [← map_mul, h2, map_one]
  have q' : red J N (r g') * red J N (r g') = 1 := by rw [← map_mul, h2', map_one]
  revert hN q q'
  generalize red J N (r g) = a
  generalize red J N (r g') = b
  intro hN q q'
  have h3 : SemiconjBy a (a * b) (b * a) := by
    show a * (a * b) = b * a * a
    rw [← mul_assoc, q, one_mul, mul_assoc, q, mul_one]
  have h4 : b * a = (a * b)⁻¹ := by rw [mul_inv_rev, inv_eq_of_mul_eq_one_right q, inv_eq_of_mul_eq_one_right q']
  have h5 : b = a * (a * b) := by rw [← mul_assoc, q, one_mul]
  calc (a * b) ^ k * a = ((a * b) ^ (k + 1))⁻¹ * a := by
        congr 1
        refine eq_inv_of_mul_eq_one_left ?_
        rw [← pow_add, show k + (k + 1) = 2 * k + 1 by omega, hN]
    _ = a * (a * b) ^ (k + 1) := by rw [← inv_pow, ← h4]; exact (h3.pow_right (k + 1)).symm
    _ = b * (a * b) ^ k := by rw [pow_succ', ← mul_assoc, ← h5]

theorem invol_proj {c : A} (hc : c * 2 = 1) {σ x : GL (Fin p) A} (h2 : σ * σ = 1) (hx : Commute σ x)
    (hn : EntriesInIdealPow (Ring.jacobson A) 1 (σ.val - (1 - (2 : A) • eb p A))) :
    (2 : A) • (c • (1 - σ.val)) = 1 - σ.val ∧ IsProj x (c • (1 - σ.val)) := by
  have h22 : σ.val * σ.val = 1 := by rw [← Units.val_mul, h2, Units.val_one]
  refine ⟨by rw [smul_smul, mul_comm, hc, one_smul], ?_, ?_, cong_iff.mpr ?_⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp only [sub_mul, mul_sub, one_mul, mul_one, h22]
    linear_combination (norm := module) congrArg (fun t : A => (c * t) • (1 - σ.val)) hc
  · exact ((Commute.one_left x.val).sub_left (congrArg Units.val hx.eq)).smul_left c
  · intro i j
    have h1 : c • (1 - σ.val) - eb p A = (-c) • (σ.val - (1 - (2 : A) • eb p A)) := by
      linear_combination (norm := module) congrArg (fun t : A => t • eb p A) hc
    rw [h1]
    exact Ideal.mul_mem_left _ _ (hn i j)

theorem last_entry (hp2 : 3 ≤ p) {c : A} (hc : c * 2 = 1) :
    ¬ EntriesInIdealPow (Ring.jacobson A) 1 ((1 : Matrix (Fin p) (Fin p) A) - (1 - (2 : A) • eb p A)) := by
  intro h
  have h1 := h ⟨p - 1, by omega⟩ ⟨p - 1, by omega⟩
  simp [eb, show ¬ p - 1 ≤ p / 2 by omega] at h1
  have h3 := Ideal.mul_mem_left _ c h1
  rw [hc, IsLocalRing.ringJacobson_eq_maximalIdeal] at h3
  exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).mpr h3)

theorem projs_refl (h : IsLift δ s F r) {c : A} (hc : c * 2 = 1) {e : Matrix (Fin p) (Fin p) A}
    (he : e ∈ InvolutionProjectors (Gal (kF δ F)) r) :
    ∃ g ∈ Gal (kF δ F), g s ≠ s ∧ r g * r g = 1 ∧ (2 : A) • e = 1 - (r g).val ∧ IsProj (r g) e := by
  obtain ⟨g, hg, h2, hne, h2e⟩ := he
  have hgs : g s ≠ s := by
    intro hs
    apply hne
    have h1 := cong_iff.mp (h.red g (mem_gal_quadraticExtension_iff.mp hg).1)
    rw [chi, if_pos hs, signMatrix_one_eq_one] at h1
    refine Units.ext (sub_eq_zero.mp (van fun k hk => ?_))
    rw [Units.val_one] at hk ⊢
    have h3 : ((r g).val - 1) * ((r g).val - 1) = (-2 : A) • ((r g).val - 1) := by
      have : (r g).val * (r g).val = 1 := by rw [← Units.val_mul, h2, Units.val_one]
      simp only [sub_mul, mul_sub, one_mul, mul_one, this]
      module
    have h4 := hk.mul h1
    rw [h3] at h4
    intro i j
    have := Ideal.mul_mem_left _ (-c) (h4 i j)
    simpa [Matrix.smul_apply, ← mul_assoc, hc] using this
  obtain ⟨q1, q2⟩ := invol_proj hc h2 (Commute.refl _) (near h hg hgs)
  have : e = c • (1 - (r g).val) := by rw [← h2e, smul_smul, hc, one_smul]
  exact ⟨g, hg, hgs, h2, h2e, this ▸ q2⟩

end ArtinGaloisProofs.B3proj
open ArtinGaloisProofs.B3proj

theorem ArtinGalois.Lift.projFacts_holds : ArtinGalois.Lift.ProjFacts := by
  intro p _ δ s F A _ r hp7 ok cpl lift
  have := cpl.noeth
  have := cpl.loc
  have ho : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  obtain ⟨c, hc⟩ := half ho cpl.ch
  have cj : ∀ e ∈ InvolutionProjectors (Gal (kF δ F)) r, ∀ g' ∈ Gal (kF δ F), g' s ≠ s → r g' * r g' = 1 →
      ∃ u ∈ Gal (kF δ F), r g' = r u * (1 - (2 : A) • e) * (r u)⁻¹ := fun e he g' hg' hgs' h2' => by
    obtain ⟨g, hg, hgs, h2, h2e, -⟩ := projs_refl lift hc he
    obtain ⟨u, hu, hug⟩ := conj_invol lift ho cpl.ch hg hgs hg' hgs' h2 h2'
    refine ⟨u, hu, ?_⟩
    rw [h2e, sub_sub_cancel, ← Units.val_mul, hug, ← Units.val_mul, mul_inv_cancel_right]
  refine ⟨fun g hg hgs => ?_, fun e he => ⟨?_, fun e' he' => ?_⟩, fun F' F'' h1 h2 hgal hvalidTop => ?_⟩
  · obtain ⟨u, hu, u2, ux, un⟩ := invol lift ho cpl.ch le_rfl hg hgs
    obtain ⟨q1, q2⟩ := invol_proj hc u2 ux un
    refine ⟨_, ⟨u, hu, u2, fun h => ?_, q1⟩, q2, fun e' he' => proj_unique hc (near lift hg hgs) q2 he'⟩
    rw [h, Units.val_one] at un
    exact last_entry (by omega) hc un
  · obtain ⟨g, -, -, -, -, q⟩ := projs_refl lift hc he
    obtain ⟨b, hb⟩ := id ho
    rw [trace_proj hb q.1 q.2.2, show p / 2 = b by omega]
  · obtain ⟨g', hg', hgs', h2', h2e', -⟩ := projs_refl lift hc he'
    obtain ⟨u, hu, hug⟩ := cj e he g' hg' hgs' h2'
    refine ⟨u, hu, ?_⟩
    rw [hug] at h2e'
    have := congrArg (fun X => c • X) h2e'
    simp only [mul_sub, sub_mul, mul_one, Units.mul_inv, sub_sub_cancel, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, hc, one_smul] at this
    exact this
  · have hle : ∀ {K L : Fld}, K ≤ L → Gal (kF δ L) ≤ Gal (kF δ K) := fun hKL g hg =>
      mem_gal_quadraticExtension_iff.mpr ⟨fun x => (mem_gal_quadraticExtension_iff.mp hg).1 ⟨x.1, hKL x.2⟩, (mem_gal_quadraticExtension_iff.mp hg).2⟩
    apply Set.Subset.antisymm
    · rintro e ⟨g, hg, h⟩
      exact ⟨g, hle h1 hg, h⟩
    intro e he
    obtain ⟨g₀, hg₀, hgs₀⟩ := exists_refl hvalidTop
    have hsub := hle (h1.trans h2)
    obtain ⟨u, hu, u2, -, un⟩ := invol lift ho cpl.ch hsub hg₀ hgs₀
    have hus : u s ≠ s := fun hs => by
      have h := cong_iff.mp (lift.red u (mem_gal_quadraticExtension_iff.mp (hsub hu)).1)
      rw [chi, if_pos hs, signMatrix_one_eq_one] at h
      have := un.sub h
      rw [sub_sub_sub_cancel_left] at this
      exact last_entry (by omega) hc this
    obtain ⟨g, hg, hgs, g2, g2e, -⟩ := projs_refl lift hc he
    obtain ⟨a, ha, hau⟩ := conj_invol lift ho cpl.ch (hsub hu) hus hg hgs u2 g2
    have hr : r (a * u * a⁻¹) = r g := by
      rw [r_mul lift (mul_mem ha (hsub hu)) (inv_mem ha), r_mul lift ha (hsub hu), r_inv lift ha, hau,
        mul_inv_cancel_right]
    obtain ⟨g', hg', h2', hne, -⟩ := he
    refine ⟨a * u * a⁻¹, hle h2 (mem_gal_quadraticExtension_iff.mpr ⟨hgal.2 a (mem_gal_quadraticExtension_iff.mp ha).1 u (mem_gal_quadraticExtension_iff.mp hu).1, ?_⟩), ?_, ?_, ?_⟩
    · exact (mem_gal_quadraticExtension_iff.mp (mul_mem (mul_mem ha (hsub hu)) (inv_mem ha))).2
    · rw [hr, g2]
    · rw [hr]
      intro h
      have := near lift hg hgs
      rw [h, Units.val_one] at this
      exact last_entry (by omega) hc this
    · rw [hr, g2e]
