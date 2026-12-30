import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CriticalPoints.GeneralPoints.CornerEntry

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ArcExistence.Corner
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinAllFields.EF.LocalAtP.CriticalPoints₂.Pn ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ IsLocalRing Function Filter
open ArtinSoluble.L (PField PadicAbsoluteGaloisGroup₂)
open ArtinSoluble.L.Blk (gal weilToGalois weil)
variable {p n : ℕ} [Fact p.Prime] {R C : Type} [CommRing R] [Algebra ℤ_[p] R] {D : Setting p} {v : WildPrime D.K} {Z : Set ℕ}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] {g₀ : 𝔾 p}

theorem norm_p : ‖(p : C)‖ < 1 := by
  rw [← map_natCast (algebraMap (PadicAlgCl p) C) p, norm_algebraMap', ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p, norm_algebraMap']
  exact Padic.norm_p_lt_one

section
variable (φ : R →+* C) (zc : ∀ a : ℤ_[p], φ (algebraMap ℤ_[p] R a) = algebraMap (PadicAlgCl p) C (algebraMap ℤ_[p] _ a))
include zc

theorem isOrd {y : Dec v.1 → Mat (2 * D.b) R} (h : Lo.At { blk D 0 with zero := Z } v ℤ_[p] R y) (hv : up v.1 ∧ v ∈ DistinguishedWildPrimes D) (pl : D.B.place g₀ = v.1.place)
    (cont : ∀ i k, Continuous fun g => φ (y g i k))
    {e : (D.𝒦 g₀).fixingSubgroup ≃ₜ* Dec v.1} (he : ∀ s, (e s).1.1 = D.B.dec g₀ s) {V : MatRep (D.𝒦 g₀).fixingSubgroup (Fin (2 * D.b + 1)) C}
    (hV : ∀ s, V s = (y (e s)).map φ) : LocalAtP.IsOrd V D.h := by
  have an := anti_h D
  refine ⟨continuous_matrix fun i k => ?_, fun i k ne => ?_, fun g i k l => ?_, fun w d i => ?_⟩
  · simp only [hV, Matrix.map_apply]; exact (cont i k).comp e.continuous
  · have := D.two_le_κ
    refine le_abs.2 (ne.lt_or_gt.imp ?_ ?_) <;> exact fun l => by have := D.h_gap l; omega
  · rw [hV, Matrix.map_apply, h.tri _ i k (by simpa [Out, hv.1] using an.reflect_lt l)]; exact map_zero φ
  · have ε : D.K.ε (e (weilToGalois w)).1 = L.Blk.cyc w.1 := (congrArg (eps p) (he _)).trans D.B.eps_dec
    rw [hV, Matrix.map_apply, h.wt _ i (D.h i) (Lo.blk_wt.2 ⟨⟨hv.2, by omega⟩, by simp [hv.1, Const.h]⟩)
      (by rw [he, ← pl, D.B.dec_mem_I]; exact (L.Blk.exists_weil_iff _ 0).1 ⟨w.1, rfl, d⟩), epow, ← padicIntHom_unique (.id ℤ_[p]), RingHom.id_apply, zc, ε, nrm_eq, d, zpow_zero, mul_one, ← map_zpow₀]
    exact congrArg _ ((congrArg Units.val (map_zpow (Units.map (algebraMap ℤ_[p] (PadicAlgCl p)).toMonoidHom) (L.Blk.cyc w.1) _)).trans (Units.val_zpow_eq_zpow_val ..))

set_option maxHeartbeats 400000 in
theorem exists_dir (φi : Injective φ) (F : Subfield C) [CompleteSpace F] (hF : ∀ r, φ r ∈ F) (ball : ∀ x ∈ F, ‖x‖ ≤ 1 → ∃ r, φ r = x)
    (cont_iff : ∀ {T : Type} [TopologicalSpace T] (u : T → R), IsCont R u ↔ Continuous fun t => φ (u t))
    {y : Dec v.1 → Mat (2 * D.b) R} (h : Lo.At { blk D 0 with zero := Z } v ℤ_[p] R y) (sm : ∀ g i, ‖φ (y g i i) - 1‖ < 1) :
    ∃ c : Dec v.1 → Mat (2 * D.b) R, (∀ x : R, Lo.At { blk D 0 with zero := Z } v ℤ_[p] R fun g => y g + x • c g) ∧
      ∀ᶠ x : R in cofinite, up v.1 ∧ v ∈ DistinguishedWildPrimes D → LocalConditionAtAllEmbeddings (fun g => (y g + x • c g).map φ) (.last _) (D.h 0 - D.h (.last _)) := by
  by_cases hv : up v.1 ∧ v ∈ DistinguishedWildPrimes D
  swap; · exact ⟨0, fun _ => by simpa using h, .of_forall fun _ k => (hv k).elim⟩
  obtain ⟨g₀, -, pl⟩ := hv.2
  obtain ⟨e, he⟩ := exists_pin pl
  have ne : 0 ≠ Fin.last (2 * D.b) := Fin.ne_of_val_ne (by have := D.two_le; show 0 ≠ 2 * D.b; omega)
  obtain ⟨V, hV⟩ : ∃ V : MatRep (D.𝒦 g₀).fixingSubgroup (Fin (2 * D.b + 1)) C, ∀ s, V s = (y (e s)).map φ :=
    ⟨φ.mapMatrix.toMonoidHom.comp (.comp ⟨⟨y, h.one⟩, h.mul⟩ e.toMonoidHom), fun _ => rfl⟩
  obtain ⟨s, _, gen⟩ := RankInduction₂.Rep.gens_dec v.1
  replace gen : RankInduction₂.Rep.Gens p (e.symm '' s) := fun u m c z => e.symm.surjective.forall.2 (gen (u ∘ e.symm) (by simp [m]) (c.comp e.symm.continuous) fun g k => z _ ⟨g, k, rfl⟩)
  have ct (i k) : Continuous fun g => φ (y g i k) := (cont_iff _).1 (h.cont i k)
  have o := isOrd φ zc h hv pl ct he hV
  set l := Fin.last (2 * D.b)
  have one (g i) : ‖φ (y g i i)‖ = 1 := L.Blk.BlockBundleRank.EulerCharacteristicDuality.norm_of_near (sm g i)
  have y0 (g i) : φ (y g i i) ≠ 0 := norm_pos_iff.1 (one_pos.trans_eq (one g i).symm)
  have hp : ‖(p : F)‖ < 1 := by
    change ‖((p : F) : C)‖ < 1
    rw [show ((p : F) : C) = (p : C) from map_natCast F.subtype p]; exact norm_p
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap (PadicAlgCl p) C).injective
  have pne : (p : F) ≠ 0 := fun z => NeZero.ne (p : C) (by simpa using congrArg Subtype.val z)
  let : NontriviallyNormedField F := .ofNormNeOne ⟨p, pne, hp.ne⟩
  let : NormedAlgebra F C := { norm_smul_le := fun r x => norm_smul_le r.1 x }
  obtain ⟨c, ⟨co, mul⟩, le, ev⟩ := exists_corner (F := F) (by have := D.B.seven_le; omega) gen hp o ne
    (fun j => ⟨anti_h D j.le_last, anti_h D j.zero_le⟩) (fun g => ⟨φ (y (e g) 0 0) / φ (y (e g) l l), F.div_mem (hF _) (hF _)⟩)
    (fun g => by
      change ‖φ (y (e g) 0 0) / φ (y (e g) l l) - 1‖ < 1
      rw [div_sub_one (y0 _ _), norm_div, one, div_one, ← dist_eq_norm]
      refine (dist_triangle_max _ 1 _).trans_lt (max_lt ?_ ?_)
      · rw [dist_eq_norm]; exact sm _ _
      · rw [dist_comm, dist_eq_norm]; exact sm _ _)
    fun g => by rw [hV]; rfl
  choose d hd using fun g => ball _ (c g).2 (le g)
  have k : ∀ x : R, Lo.At { blk D 0 with zero := Z } v ℤ_[p] R fun g => y g + x • .single 0 l (d (e.symm g) * y g l l) := by
    refine corner_at h hv.1 ne ?_ ?_
    · refine (cont_iff _).2 ?_
      simp only [map_mul, hd]
      exact ((co.subtype_val).comp e.symm.continuous).mul (ct _ _)
    · intro a b
      refine φi ?_
      have k := congrArg Subtype.val (mul (e.symm a) (e.symm b))
      simp only [Subfield.coe_add, Subfield.coe_mul, e.apply_symm_apply] at k
      simp only [map_mul, map_add, h.diag, hd, k]
      have := y0 a l
      field_simp
      change _ = _ * _ * φ (y b l l) + _
      ring
  have inj : Injective fun x : R => (⟨φ x, hF x⟩ : F) := fun a b k => φi (congrArg Subtype.val k)
  refine ⟨fun g => .single 0 l (d (e.symm g) * y g l l), k, (inj.tendsto_cofinite.eventually ev).mono fun x H _ => at_v2 (k x) pl he φ ?_⟩
  simp only [map_corner, e.symm_apply_apply, map_mul, hd]
  simp only [hV, Matrix.map_apply, map_mul, mul_assoc] at H
  exact H

end
end ArtinAllFieldsProofs.ArcExistence.Corner
