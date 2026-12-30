import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CriticalPoints.GeneralPoints.Cocycles
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelLoci.Local
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.CriticalPoints₂.Pn
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ IsLocalRing Function Filter
open ArtinSoluble.L (PField PadicAbsoluteGaloisGroup₂)
open ArtinSoluble.L.Blk (gal weilToGalois weil)
open EveryFieldAutomorphy (IntegerSubring₂)
variable {p n : ℕ} [Fact p.Prime] {R C : Type} [CommRing R] {D : Setting p} {v : WildPrime D.K} {E : PField p} [FiniteDimensional ℚ_[p] E] {Z : Set ℕ}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] {g₀ : 𝔾 p}

scoped instance algebra_padicInt_ints : Algebra ℤ_[p] (IntegerSubring₂ E) := (EveryFieldAutomorphy.DomainFamilyAlgebra.zp E).toAlgebra

theorem val_algebraMap_padicIntHom (a) : (algebraMap ℤ_[p] (IntegerSubring₂ E) (padicIntHom p ℤ_[p] a)).1 = algebraMap ℤ_[p] _ a := by rw [← padicIntHom_unique (.id _)]; rfl

theorem cont_iff {T : Type} [TopologicalSpace T] {u : T → IntegerSubring₂ E} : IsCont (IntegerSubring₂ E) u ↔ Continuous fun t => (u t).1 := by
  have : IsLocalHom (algebraMap (IntegerSubring₂ E) (IntegerSubring₂ E)) := ⟨fun _ => id⟩
  refine ⟨EveryFieldAutomorphy.Dom.Pt.cont (E := E) (B := ⟨IntegerSubring₂ E⟩) ⟨(IntegerSubring₂ E).subtype, fun _ => rfl, (·.2.2), fun _ => IntegerSubring₂.not_isUnit.1⟩, fun c => isCont_self_iff.2 fun j t => ?_⟩
  filter_upwards [Metric.tendsto_nhds.1 (c.tendsto t) ‖(p : PadicAlgCl p) ^ j‖ (norm_pos_iff.2 (NeZero.ne _))] with s h
  exact Ideal.mem_of_dvd _ (EveryFieldAutomorphy.DomainFamilyAlgebra.dvd_iff.2 (by simpa [dist_eq_norm] using h.le)) (Ideal.pow_mem_pow ((mem_maximalIdeal _).2 (EveryFieldAutomorphy.DomainFamilyAlgebra.p_nonunit E)) j)

theorem exists_pin (h : D.B.place g₀ = v.1.place) : ∃ e : (D.𝒦 g₀).fixingSubgroup ≃ₜ* Dec v.1, ∀ s, (e s).1.1 = D.B.dec g₀ s := by
  have : CompactSpace (D.𝒦 g₀).fixingSubgroup := isCompact_iff_compactSpace.1 (D.𝒦 g₀).fixingSubgroup_isClosed.isCompact
  let f := (D.loc g₀).toMonoidHom.codRestrict (Dec v.1) fun s => (congrArg Place.D h).le (D.loc_mem s)
  have c : Continuous f := (D.loc g₀).continuous.subtype_mk _
  let e := MulEquiv.ofBijective f ⟨fun a b e => Subtype.ext (D.B.dec_injective g₀ (congrArg (·.1.1) e)),
    fun x => (D.exists_loc ((congrArg Place.D h).ge x.2) (D.K_le_F x.1.2)).imp fun s e => Subtype.ext (Subtype.ext e)⟩
  exact ⟨⟨e, c, c.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv)⟩, fun _ => rfl⟩

def LocalConditionAtAllEmbeddings (y : Dec v.1 → Mat n C) (l : Fin (n + 1)) (k : ℤ) : Prop := ∀ (g) (K : PField p) [FiniteDimensional ℚ_[p] K] (e : K.fixingSubgroup → Dec v.1),
  D.B.place g = v.1.place → (∀ s, (e s).1.1 = D.B.dec g s) → V2 (fun s => y (e s)) l k

theorem localConditionAtAllEmbeddings_of_one (h : D.B.place g₀ = v.1.place) {e₀ : (D.𝒦 g₀).fixingSubgroup → Dec v.1} (he₀ : ∀ s, (e₀ s).1.1 = D.B.dec g₀ s) (ρ : Dec v.1 →* Mat n C) {l k}
    (dg : ∀ a b, ρ (a * b) l l = ρ (b * a) l l) (H : V2 (fun s => ρ (e₀ s)) l k) : LocalConditionAtAllEmbeddings ρ l k := by
  intro g K _ e pl he
  obtain ⟨a, rfl⟩ := D.B.place_eq_iff.1 (pl.trans h.symm)
  obtain ⟨s, t, rfl⟩ : ∃ (s : _) (t : (D.𝒦 g₀).fixingSubgroup), gal s * t.1 = a := by
    obtain ⟨s, hs⟩ := L.Blk.exists_weil_emb (a.toAlgHom.comp (D.𝒦 g₀).val)
    exact ⟨s, ⟨(gal s)⁻¹ * a, fun x => (gal s).symm_apply_eq.2 (hs x).symm⟩, mul_inv_cancel_left ..⟩
  refine v2_conj H s ((Group.isUnit (e₀ t)⁻¹).map ρ) fun w => ?_
  have k : (e₀ t * (e (weilToGalois w) * (e₀ t)⁻¹)).1.1 = D.B.dec g₀ (gal (s⁻¹ * (w.1 * s))) := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, he, he₀, D.B.dec_apply, map_mul, map_inv, show (weilToGalois w).1 = gal w.1 from rfl]
    group
  let x : weil (D.𝒦 g₀) := ⟨s⁻¹ * (w.1 * s), (D.mem_𝒦 (s := gal _)).2 (k ▸ D.K_le_F (Subtype.property _))⟩
  refine ⟨x, (mul_inv_cancel_left ..).symm, ?_⟩
  rw [show e₀ (weilToGalois x) = _ from Subtype.ext (Subtype.ext ((he₀ _).trans k.symm)), ← map_mul, ← map_mul, inv_mul_cancel_left, dg, inv_mul_cancel_right]
  exact ⟨rfl, rfl⟩

theorem corner_at [Algebra ℤ_[p] R] {y : Dec v.1 → Mat n R} (h : Lo.At { blk D 0 with zero := Z } v ℤ_[p] R y) (u : up v.1) (ne : 0 ≠ Fin.last n) {c : Dec v.1 → R}
    (co : IsCont R c) (m : ∀ a b, c (a * b) = c a * y b (.last n) (.last n) + y a 0 0 * c b) (x : R) :
    Lo.At { blk D 0 with zero := Z } v ℤ_[p] R fun g => y g + x • .single 0 (.last n) (c g) := by
  have tr (g) {i k} (l : k < i) : y g i k = 0 := h.tri g i k (by simpa [Out, u])
  have lo (g) {i k} (l : k ≤ i) : (y g + x • .single 0 (.last n) (c g) : Mat n R) i k = y g i k := by
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply_of_ne, smul_zero, add_zero]
    rintro ⟨rfl, rfl⟩; exact ne (le_antisymm (Fin.zero_le _) l)
  refine ⟨fun g i k o => ?_, ?_, fun a b => ?_, fun i k => (h.cont i k).add ((IsCont.const x).mul ?_), fun g i t => (lo g le_rfl).trans (h.tors g i t),
    fun g i k a b => (lo g le_rfl).trans (h.wt g i k a b), fun _ _ _ ⟨_, a, _⟩ => a.elim, fun _ _ _ a => a.elim, fun _ _ _ a => a.elim⟩
  · have l : k < i := by simpa [Out, u] using o
    exact (lo g l.le).trans (tr g l)
  · simp [h.one, show c 1 = 0 by simpa [h.one] using m 1 1]
  · have l (r) : y a * .single 0 (Fin.last n) r = .single 0 (Fin.last n) (y a 0 0 * r) := by
      ext i k
      obtain rfl | o := (Fin.zero_le i).eq_or_lt
      · simp [Matrix.mul_apply, Matrix.single_apply, ite_and]
      · simp [Matrix.mul_apply, Matrix.single_apply, ite_and, tr _ o, o.ne]
    have r (r) : (.single 0 (Fin.last n) r : Mat n R) * y b = .single 0 (Fin.last n) (r * y b (.last n) (.last n)) := by
      ext i k
      obtain rfl | o := (Fin.le_last k).eq_or_lt
      · simp [Matrix.mul_apply, Matrix.single_apply, ite_and]
      · simp [Matrix.mul_apply, Matrix.single_apply, ite_and, tr _ o, o.ne']
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, l, r, Matrix.single_mul_single_of_ne _ _ _ _ ne.symm, h.mul, m, Matrix.single_add, smul_add, smul_zero]
    abel
  · simp only [Matrix.single_apply]; split_ifs
    exacts [co, .const _]

variable (D) in
theorem anti_h : Antitone D.h := antitone_iff_forall_lt.2 fun i j l => by have := D.h_gap l; omega

theorem isOrd {y : Dec v.1 → Mat (2 * D.b) (IntegerSubring₂ E)} (h : Lo.At { blk D 0 with zero := Z } v ℤ_[p] (IntegerSubring₂ E) y) (hv : up v.1 ∧ v ∈ DistinguishedWildPrimes D) (pl : D.B.place g₀ = v.1.place)
    {e : (D.𝒦 g₀).fixingSubgroup ≃ₜ* Dec v.1} (he : ∀ s, (e s).1.1 = D.B.dec g₀ s) {V : MatRep (D.𝒦 g₀).fixingSubgroup (Fin (2 * D.b + 1)) C}
    (hV : ∀ s i k, V s i k = algebraMap _ C (y (e s) i k).1) : LocalAtP.IsOrd V D.h := by
  have an := anti_h D
  refine ⟨continuous_matrix fun i k => ?_, fun i k ne => ?_, fun g i k l => ?_, fun w d i => ?_⟩
  · simp only [hV]; exact (continuous_algebraMap _ C).comp ((cont_iff.1 (h.cont i k)).comp e.continuous)
  · have := D.two_le_κ
    refine le_abs.2 (ne.lt_or_gt.imp ?_ ?_) <;> exact fun l => by have := D.h_gap l; omega
  · rw [hV, h.tri _ i k (by simpa [Out, hv.1] using an.reflect_lt l)]; exact map_zero (algebraMap (PadicAlgCl p) C)
  · have ε : D.K.ε (e (weilToGalois w)).1 = L.Blk.cyc w.1 := (congrArg (eps p) (he _)).trans D.B.eps_dec
    rw [hV, h.wt _ i (D.h i) (Lo.blk_wt.2 ⟨⟨hv.2, by omega⟩, by simp [hv.1, Const.h]⟩)
      (by rw [he, ← pl, D.B.dec_mem_I]; exact (L.Blk.exists_weil_iff _ 0).1 ⟨w.1, rfl, d⟩), epow, val_algebraMap_padicIntHom, ε, nrm_eq, d, zpow_zero, mul_one, ← map_zpow₀]
    exact congrArg _ ((congrArg Units.val (map_zpow (Units.map (algebraMap ℤ_[p] (PadicAlgCl p)).toMonoidHom) (L.Blk.cyc w.1) _)).trans (Units.val_zpow_eq_zpow_val ..))

section
variable {K : PField p} [FiniteDimensional ℚ_[p] K] [L.HasQuad K] (p2 : p ≠ 2) {s : Set K.fixingSubgroup} [Finite s] (gen : RankInduction₂.Rep.Gens p s)
  {V : MatRep K.fixingSubgroup (Fin (n + 1)) C} {h : Fin (n + 1) → ℤ} (o : LocalAtP.IsOrd V h) {i l : Fin (n + 1)} (ne : i ≠ l) (ext : ∀ j, h l ≤ h j ∧ h j ≤ h i)
include p2 gen o ne ext

set_option maxHeartbeats 400000 in
theorem corner_field (χ : K.fixingSubgroup → PadicAlgCl p) (m : ∀ g, χ g ∈ E) (sm : ∀ g, ‖χ g - 1‖ < 1) (hr : ∀ g, V g i i / V g l l = algebraMap _ C (χ g)) :
    ∃ c : K.fixingSubgroup → IntegerSubring₂ E, Continuous (fun g => (c g).1) ∧ (∀ a b, (c (a * b)).1 = (c a).1 + χ a * (c b).1) ∧
      ∀ᶠ x : IntegerSubring₂ E in cofinite, V2 (fun g => V g + .single i l (algebraMap (PadicAlgCl p) C (x.1 * (c g).1) * V g l l)) l (h i - h l) := by
  have hp : ‖(p : E)‖ < 1 := EveryFieldAutomorphy.DomainFamilyAlgebra.norm_p
  have inj : Injective fun x : IntegerSubring₂ E => (⟨x.1, x.2.1⟩ : E) := fun a b e => Subtype.ext (Subtype.mk.inj e)
  have : CompleteSpace E := FiniteDimensional.complete ℚ_[p] E
  let : NontriviallyNormedField E := .ofNormNeOne ⟨p, NeZero.ne _, hp.ne⟩
  let : NormedAlgebra E C := { norm_smul_le := fun r x => norm_smul_le r.1 x }
  obtain ⟨c, ⟨co, mul⟩, le, ev⟩ := exists_corner (F := E) p2 gen hp o ne ext (fun g => ⟨χ g, m g⟩) sm hr
  have := inj.tendsto_cofinite.eventually ev
  exact ⟨fun g => ⟨c g, (c g).2, le g⟩, co.subtype_val, fun a b => congrArg Subtype.val (mul a b), this⟩

theorem exists_corner_cocycle_eventually_cofinite (y : K.fixingSubgroup → Fin (n + 1) → IntegerSubring₂ E) (sm : ∀ g i, ¬ IsUnit (y g i - 1)) (dg : ∀ a b, y (a * b) l = y a l * y b l)
    (φ : IntegerSubring₂ E →+* C) (hφ : ∀ a, φ a = algebraMap _ C a.1) (hV : ∀ g i, V g i i = φ (y g i)) :
    ∃ d : K.fixingSubgroup → IntegerSubring₂ E, (Continuous (fun g => (y g l).1) → Continuous fun g => (d g).1) ∧ (∀ a b, d (a * b) = d a * y b l + y a i * d b) ∧
      ∀ᶠ x in cofinite, V2 (fun g => V g + .single i l (φ (x * d g))) l (h i - h l) := by
  have lt (g i) : ‖(y g i).1 - 1‖ < 1 := by
    have := (IntegerSubring₂.not_isUnit (E := E)).1 (sm g i)
    simpa using this
  have one (g i) := L.Blk.BlockBundleRank.EulerCharacteristicDuality.norm_of_near (lt g i)
  have y0 (g i) : (y g i).1 ≠ 0 := norm_pos_iff.1 (one_pos.trans_eq (one g i).symm)
  obtain ⟨c, co, mul, ev⟩ := corner_field (E := E) p2 gen o ne ext (fun g => (y g i).1 / (y g l).1) (fun g => E.div_mem (y g i).2.1 (y g l).2.1) (fun g => by
    rw [div_sub_one (y0 g l), norm_div, one, div_one, ← dist_eq_norm]
    simp only [← dist_eq_norm] at lt
    exact (dist_triangle_max _ 1 _).trans_lt (max_lt (lt g i) ((dist_comm ..).trans_lt (lt g l)))) fun s => by rw [hV, hV, hφ, hφ, map_div₀]
  refine ⟨fun g => c g * y g l, co.mul, fun a b => Subtype.ext ?_, by simpa only [map_mul, hV, ← hφ, mul_assoc] using ev⟩
  simp only [Subring.coe_add, Subring.coe_mul, mul, dg]
  have := y0 a l
  field_simp
end

theorem at_v2 [Algebra ℤ_[p] R] {𝔠} {y : Dec v.1 → Mat n R} (k : Lo.At 𝔠 v ℤ_[p] R y) (pl : D.B.place g₀ = v.1.place) {e : (D.𝒦 g₀).fixingSubgroup → Dec v.1}
    (he : ∀ s, (e s).1.1 = D.B.dec g₀ s) (φ : R →+* C) {l m} (H : V2 (fun s => (y (e s)).map φ) l m) : LocalConditionAtAllEmbeddings (fun g => (y g).map φ) l m :=
  localConditionAtAllEmbeddings_of_one pl he (φ.mapMatrix.toMonoidHom.comp ⟨⟨y, k.one⟩, k.mul⟩) (fun a b => congrArg φ ((k.diag a b _).trans ((mul_comm ..).trans (k.diag b a _).symm))) H

theorem map_corner (φ : R →+* C) (y : Mat n R) (i l) (x d : R) : (y + x • .single i l d : Mat n R).map φ = y.map φ + .single i l (φ (x * d)) := by
  ext; simp [Matrix.single_apply, apply_ite φ]

set_option maxHeartbeats 400000 in
theorem exists_dir {y : Dec v.1 → Mat (2 * D.b) (IntegerSubring₂ E)} (h : Lo.At { blk D 0 with zero := Z } v ℤ_[p] (IntegerSubring₂ E) y) (sm : ∀ g i, ¬ IsUnit (y g i i - 1))
    (φ : IntegerSubring₂ E →+* C) (hφ : ∀ a, φ a = algebraMap _ C a.1) :
    ∃ c : Dec v.1 → Mat (2 * D.b) (IntegerSubring₂ E), (∀ x : IntegerSubring₂ E, Lo.At { blk D 0 with zero := Z } v ℤ_[p] (IntegerSubring₂ E) fun g => y g + x • c g) ∧
      ∀ᶠ x : IntegerSubring₂ E in cofinite, up v.1 ∧ v ∈ DistinguishedWildPrimes D → LocalConditionAtAllEmbeddings (fun g => (y g + x • c g).map φ) (.last _) (D.h 0 - D.h (.last _)) := by
  by_cases hv : up v.1 ∧ v ∈ DistinguishedWildPrimes D
  swap; · exact ⟨0, fun _ => by simpa using h, .of_forall fun _ k => (hv k).elim⟩
  obtain ⟨g₀, -, pl⟩ := hv.2
  obtain ⟨e, he⟩ := exists_pin pl
  have ne : 0 ≠ Fin.last (2 * D.b) := Fin.ne_of_val_ne (by have := D.two_le; show 0 ≠ 2 * D.b; omega)
  obtain ⟨V, hV⟩ : ∃ V : MatRep (D.𝒦 g₀).fixingSubgroup (Fin (2 * D.b + 1)) C, ∀ s, V s = (y (e s)).map φ :=
    ⟨φ.mapMatrix.toMonoidHom.comp (.comp ⟨⟨y, h.one⟩, h.mul⟩ e.toMonoidHom), fun _ => rfl⟩
  obtain ⟨s, _, gen⟩ := RankInduction₂.Rep.gens_dec v.1
  replace gen : RankInduction₂.Rep.Gens p (e.symm '' s) := fun u m c z => e.symm.surjective.forall.2 (gen (u ∘ e.symm) (by simp [m]) (c.comp e.symm.continuous) fun g k => z _ ⟨g, k, rfl⟩)
  obtain ⟨d, co, mul, ev⟩ := exists_corner_cocycle_eventually_cofinite (by have := D.B.seven_le; omega) gen (isOrd h hv pl he (V := V) fun s i k => by rw [hV, Matrix.map_apply, hφ]) ne
    (fun j => ⟨anti_h D j.le_last, anti_h D j.zero_le⟩) (fun s i => y (e s) i i) (fun s => sm _) (fun a b => by rw [map_mul, h.diag]) φ hφ fun s i => by rw [hV, Matrix.map_apply]
  replace co := (co ((cont_iff.1 (h.cont _ _)).comp e.continuous)).comp e.symm.continuous
  have k := corner_at h hv.1 ne (c := fun g => d (e.symm g)) (cont_iff.2 co) fun a b => by simp only [map_mul, mul, e.apply_symm_apply]
  refine ⟨_, k, ev.mono fun x H _ => at_v2 (k x) pl he φ ?_⟩
  simpa only [map_corner, hV, e.symm_apply_apply] using H

end ArtinAllFields.EF.LocalAtP.CriticalPoints₂.Pn
