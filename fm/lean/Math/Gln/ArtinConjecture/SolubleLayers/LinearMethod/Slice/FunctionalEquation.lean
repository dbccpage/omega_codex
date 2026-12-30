import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.FunctionalEquation.GaloisInvariance
noncomputable section
namespace ArtinSoluble.L.SliceTheory
open Function Charts
open G (Spec Full SkewPair polys rk deg Distinct)
open G.Can (BundledLayer Case Ker)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} {O O' ι κ σ : Type} [CommRing O] [CommRing O']
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ] {M : Meas X} {Q : Finset D.Probe}
  {x : Pt X O} {W : ι → PlaceAboveAuxiliaryPrime D} {L : BundledLayer D.toR} [IsLocalRing O]

namespace SliceFunctionalEquation

theorem w_mul (g : D.GK) (z : PlaceAboveAuxiliaryPrime D) : PlaceAboveAuxiliaryPrime.w (z.1, g * z.2) = g.1 • z.w := mul_smul ..

theorem mark_mul (g : D.GK) (z : PlaceAboveAuxiliaryPrime D) : PlaceAboveAuxiliaryPrime.mark L.U (z.1, g * z.2) = g.1 • z.mark L.U := by
  rw [PlaceAboveAuxiliaryPrime.mark, w_mul, (G.Fld.nm_of_mem_Kc₂ (D.setting_le_conjugationFixedField g.2)).deg (G.Fld.nm L.gal g.2)]; exact mul_smul ..

theorem at_mul (h : At false (.of L) x 1 W) (g : D.GK) : At false (.of L) x 1 fun i => ((W i).1, g * (W i).2) :=
  ⟨h.1, h.2, h.3, h.4, fun i j m => h.5 i j (by simpa only [w_mul, inv_smul_smul] using (G.Fld.nm L.gal (inv_mem g.2)).prime m)⟩

theorem exists_complete (h : At false (.of L) x 1 W) : ∃ (n : ℕ) (V : Fin n → PlaceAboveAuxiliaryPrime D), At false (.of L) x 1 (Sum.elim W V) ∧
    IsStable D.K (⋃ i, (Sum.elim W V i).w.prime L.U) := by
  have P (H) := System.isPrimeSet_iUnion (K := H) fun i => (W i).w
  obtain ⟨n, v, r⟩ := (((P D.K).mono (L := L.U) L.le_K).diff (P L.U).stable).exists_reps
  have ex (k) : ∃ z : PlaceAboveAuxiliaryPrime D, x.tw.ch z.1.φ = 1 ∧ z.w = v k :=
    let ⟨i, g, m, e⟩ := Set.mem_iUnion.1 (r.mem k).1; ⟨((W i).1, ⟨g, m⟩ * (W i).2), h.thru i, (w_mul ..).trans e⟩
  choose V th e using ex
  obtain rfl : _ = v := funext e
  refine ⟨n, V, ⟨h.1, h.2, h.3, Sum.forall.2 ⟨h.4, th⟩, ?_⟩, fun g hg w m => ?_⟩
  · rintro (i | i) (j | j) m
    exacts [congrArg _ (h.5 i j m), ((r.mem j).2 (Set.mem_iUnion.2 ⟨i, m⟩)).elim, ((r.mem i).2 (Set.mem_iUnion.2 ⟨j, G.Fld.sy m⟩)).elim,
      m.elim fun g m => congrArg _ (r.inj i j g m.1 m.2)]
  rw [Set.iUnion_sum]
  refine or_iff_not_imp_left.2 fun k => Set.mem_iUnion.2 (r.surj _ ⟨(P _).stable g hg w ?_, k⟩)
  obtain ⟨i | i, m⟩ := Set.mem_iUnion.1 m
  exacts [Set.mem_iUnion.2 ⟨i, G.Fld.up L.le_K m⟩, System.prime_subset (P _).stable (r.mem i).1 (G.Fld.up L.le_K m)]

theorem cGal_invol (L : BundledLayer D.toR) : Involutive L.cGal := L.toGal_surjective.forall.2 fun g => by
  let n : D.GK := ⟨_, D.N_le_K D.c_sq⟩
  rw [← L.toGal_conj, ← L.toGal_conj, show D.cK (D.cK g) = n * g * n⁻¹ from Subtype.ext (by simp [n, mul_assoc])]
  simp [(L.toGal_eq_one (g := n)).2 (L.is.isFld.reached.N_le D.c_sq)]

theorem cl_c (T : KuriharaNumbers.KuriharaLevel L.U) {a b : D.GK} (e : L.toGal (D.cK a) = L.toGal b) {u v} (hv : v ∈ L.U.toSubgroup) (h : D.c * u * D.c⁻¹ * v⁻¹ ∈ D.N) :
    cl L.U.toSubgroup T.S (D.c * (a.1 * u * a.1⁻¹) * D.c⁻¹) = cl _ T.S (b.1 * v * b.1⁻¹) := by
  have N := L.is.isFld.reached.N_le
  have n := D.conj_mem_N (D.K_le_F (D.cK a).2) h
  have k := cl_mul (S := T.S) (N n) (L.gal.2 _ (D.cK a).2 v hv)
  rw [cl_of_mem (N n), D.map_N_of_le N _ n, one_mul] at k
  rw [← System.cl_conj (K := L.U.toSubgroup) ((L.toGal_eq_one (g := D.cK a * b⁻¹)).1 (by rw [map_mul, map_inv, e, mul_inv_cancel])) (b.1 * v * _)]
  simpa [mul_assoc] using k

end SliceFunctionalEquation

namespace Meas.Laws
variable (hM : M.Laws) (n : x.Near) (t : Bool) (u : IsUnit ((M.sys t false (.of L)).val (x.to (.of L) 1)))
include hM n u

theorem A_conj (h : At false (.of L) x 1 W) (g : D.GK) :
    M.A t false (.of L) x 1 (fun i => ((W i).1, g * (W i).2)) = M.A t false (.of L) x 1 W := by
  obtain ⟨_, V, k, st⟩ := SliceFunctionalEquation.exists_complete h
  have k' := SliceFunctionalEquation.at_mul k g
  refine (hM.A_comp n k' t Sum.inl_injective).trans (.trans (congrArg _ ?_) (hM.A_comp n k t Sum.inl_injective).symm)
  have a := hM.through n k t fun _ => rfl
  have b := hM.through n k' t fun _ => rfl
  rw [hM.A_eq n k t fun _ => rfl, hM.A_eq n k' t fun _ => rfl]
  rw [Pt.to, KuriharaNumbers.BoundaryTwist.mul_one] at a b u ⊢
  simp only [SliceFunctionalEquation.mark_mul] at b ⊢
  exact funext (SliceFunctionalEquation.poly_conj hM (L := .of L) L.gal g.2 a b u st fun i => (Sum.elim W V i).1.isDeep.deep.smul (Subtype.prop _))

variable (s : L.Splits Q) (un : UnramOutside D.K L.U x.T.S)
include s un

theorem AL_galois_invariant (h : x.Thru Q) (g : L.Gal) : G.part (Prod.map id (g * ·)) (M.LayerPolynomials L x Q t) = M.LayerPolynomials L x Q t :=
  have k := at_L s h un
  (hM.A_comp n k t (injective_id.prodMap (mul_right_injective g))).symm.trans <|
    (hM.A_congr n (SliceFunctionalEquation.at_mul k (L.lift g)) t (W' := layerLine L Q ∘ Prod.map id (g * ·)) (fun _ _ => rfl) fun i =>
      ⟨rfl, G.Fld.sy ((s.mem_prime (L.lift g * L.lift i.2) i.1 (i.1, g * i.2)).2 (by simp))⟩).trans (hM.A_conj n t u k _)

theorem AL_image_cGal_eq_neg_one_pow_mul (a : x.Anti) (J) : M.LayerPolynomials L x Q t (Finset.image (Prod.map id L.cGal) J) = (-1) ^ J.card * M.LayerPolynomials L x Q t J := by
  have k := at_L s (a.thru Q) un
  have h := hM.through n k t fun _ => rfl
  obtain ⟨S, le, j, e⟩ := SliceFunctionalEquation.anti_iff.1 a
  have e : x.to (.of L) 1 = SliceFunctionalEquation.tw (T := x.T.lv.res L.le_K) L.le_K le j :=
    (KuriharaNumbers.BoundaryTwist.mul_one _).trans ((congrArg (KuriharaNumbers.BoundaryTwist.res ⟨x.T.lv, ·⟩ L.le_K) e).trans (SliceFunctionalEquation.tw_res ..))
  rw [Meas.LayerPolynomials, hM.A_eq n k t fun _ => rfl]
  rw [e] at h u ⊢
  have st : ⋃ i, ((layerLine L Q i).mark L.U).w.prime L.U = R.Setting.primesUnderProbes Q := subset_antisymm
    (Set.iUnion_subset fun i => System.prime_subset ((D.isPrimeSet_primesUnderProbes Q).stable.mono (L.le_K.trans D.setting_le_conjugationFixedField)) (L.place_mem_primesUnderProbes i))
    fun _ m => Set.mem_iUnion.2 (s.exists_mem_prime_of_mem_primesUnderProbes m)
  refine .trans (by rw [Finset.map_eq_image]; rfl) (SliceFunctionalEquation.poly_flip hM (L := .of L) (U := x.T.lv.res L.le_K) le j x.T.R_subset k.1 L.is.conj_mem (hM.fe t _) h u
    (st ▸ (D.isPrimeSet_primesUnderProbes Q).stable) (fun i => i.1.1.isDeep.deep.smul (Subtype.prop _))
    ⟨_, injective_id.prodMap (SliceFunctionalEquation.cGal_invol L).injective⟩ (fun T i => ?_) J)
  have m (i) := PlaceAboveAuxiliaryPrime.mark_of_split (z := layerLine L Q i) (s.split' (L.place_mem_primesUnderProbes i))
  have c : L.toGal (D.cK (L.lift (L.cGal i.2))) = L.toGal (L.lift i.2) := by simpa using SliceFunctionalEquation.cGal_invol L i.2
  have d := i.1.1.isDeep
  rw [m, m, Marked.smul_τ, Marked.smul_τ, conj_inv]
  exact ⟨SliceFunctionalEquation.cl_c T c (inv_mem (s.split _ i.1.2 ⟨Place.I_le_D _ d.isTau.1.1, d.isTau.1.2⟩)) (by rw [inv_inv]; exact i.1.1.c_τ),
    SliceFunctionalEquation.cl_c T c (s.split _ i.1.2 ⟨d.isFrob.mem_D, d.isFrob.1⟩) i.1.1.c_φ⟩

end Meas.Laws
end ArtinSoluble.L.SliceTheory
